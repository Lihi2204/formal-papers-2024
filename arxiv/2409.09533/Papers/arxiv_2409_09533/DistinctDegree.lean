module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, "Towards Verified
   Polynomial Factorisation", arXiv:2409.09533, https://arxiv.org/abs/2409.09533. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Ring

/-!
# Distinct-Degree Factorisation and Irreducibility Modulo `p`

This module formalizes Section 4 ("Irreducibility Modulo `p`") of James H. Davenport,
*"Towards Verified Polynomial Factorisation"* (`arXiv:2409.09533`, `main.tex:155-193`).

## Main definitions

* `Papers.arxiv_2409_09533.monicGcd` — the monic greatest common divisor
  `normalize (EuclideanDomain.gcd f g)` in `K[X]`.
* `Papers.arxiv_2409_09533.ddfRem`, `Papers.arxiv_2409_09533.ddfFactor` — the sequences
  `f_j` and `u_j` of Cantor–Zassenhaus Distinct-Degree Factorisation (Algorithm 1, `CZ1`,
  `main.tex:166-176`).
* `Papers.arxiv_2409_09533.powMod` — binary repeated squaring modulo `f`, reducing after every
  multiplication (Remark 1, `R1`/`CZ2`, `main.tex:177-183,191`).

## Main results

* `Papers.arxiv_2409_09533.X_pow_card_pow_sub_X_eq_prod_monicIrreducible` — Theorem 1 (`Thm:DD`,
  `main.tex:158-164`): for `i ≥ 1`, `X ^ (q ^ i) - X ∈ 𝔽_q[X]` equals the product of all monic
  irreducible polynomials in `𝔽_q[X]` whose degree divides `i`.
* `Papers.arxiv_2409_09533.ddfFactor_eq_prod_monicIrreducible_of_degree`,
  `Papers.arxiv_2409_09533.ddfRem_eq_C_leadingCoeff_of_natDegree_le`, and
  `Papers.arxiv_2409_09533.ddf_full_factorization` — correctness and termination of
  Algorithm 1 (`CZ1`, `main.tex:166-176`).
* `Papers.arxiv_2409_09533.ddfFactor_eq_monicGcd_mod`,
  `Papers.arxiv_2409_09533.powMod_eq_pow_mod`, and
  `Papers.arxiv_2409_09533.monicGcd_powMod_sub_X_eq` — Remark 1 (`R1`/`CZ2`, `main.tex:177-183`).
* `Papers.arxiv_2409_09533.irreducible_iff_forall_monicGcd_mod_eq_one` and
  `Papers.arxiv_2409_09533.irreducible_zmod_iff_forall_monicGcd_mod_eq_one` — Corollary to
  Theorem 1 (`main.tex:187-190`): a polynomial `f` of degree `n ≥ 1` is irreducible modulo `p`
  (or over any finite field `𝔽_q`) iff `gcd(f(t), t^{p^j} - t mod f(t)) = 1` for all
  `1 ≤ j ≤ ⌊n / 2⌋`, with no square-free hypothesis.
* `Papers.arxiv_2409_09533.irreducible_of_bezout_powMod` — Bézout-certificate verification of
  irreducibility over a finite field (`main.tex:191`).
-/

public section

namespace Papers.arxiv_2409_09533

open Polynomial UniqueFactorizationMonoid

/-! ### Monic Polynomial GCD -/

section MonicGcd

variable {K : Type*} [Field K] [DecidableEq K]

/-- Monic greatest common divisor of two polynomials over a field `K`.
Returns `0` when both inputs are `0`, and otherwise the unique monic associate of
`EuclideanDomain.gcd f g`. -/
noncomputable def monicGcd (f g : K[X]) : K[X] :=
  normalize (EuclideanDomain.gcd f g)

/-- `monicGcd f g` divides `f`. -/
theorem monicGcd_dvd_left (f g : K[X]) : monicGcd f g ∣ f :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f g)

/-- `monicGcd f g` divides `g`. -/
theorem monicGcd_dvd_right (f g : K[X]) : monicGcd f g ∣ g :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f g)

/-- Any common divisor of `f` and `g` divides `monicGcd f g`. -/
theorem dvd_monicGcd {f g h : K[X]} (hf : h ∣ f) (hg : h ∣ g) : h ∣ monicGcd f g :=
  dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hf hg)

/-- `monicGcd f g` is normalized (`normalize (monicGcd f g) = monicGcd f g`). -/
@[simp]
theorem normalize_monicGcd (f g : K[X]) : normalize (monicGcd f g) = monicGcd f g :=
  normalize_idem _

/-- `monicGcd f g ≠ 0` whenever `f ≠ 0` or `g ≠ 0`. -/
theorem monicGcd_ne_zero {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) : monicGcd f g ≠ 0 := by
  rw [monicGcd, ne_eq, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]
  rintro ⟨rfl, rfl⟩
  exact h.elim (fun h0 ↦ h0 rfl) (fun h0 ↦ h0 rfl)

/-- `monicGcd f g` is monic whenever `f ≠ 0` or `g ≠ 0`. -/
theorem monicGcd_monic {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) : (monicGcd f g).Monic := by
  have hne : EuclideanDomain.gcd f g ≠ 0 := by
    rw [ne_eq, EuclideanDomain.gcd_eq_zero_iff]
    rintro ⟨rfl, rfl⟩
    exact h.elim (fun h0 ↦ h0 rfl) (fun h0 ↦ h0 rfl)
  exact Polynomial.monic_normalize hne

/-- `monicGcd f g = 1` iff `f` and `g` are coprime. -/
theorem monicGcd_eq_one_iff {f g : K[X]} : monicGcd f g = 1 ↔ IsCoprime f g := by
  rw [monicGcd, normalize_eq_one, EuclideanDomain.gcd_isUnit_iff]

/-- Reducing the second argument modulo `f` does not change `monicGcd`. -/
theorem monicGcd_mod_right (f g : K[X]) : monicGcd f (g % f) = monicGcd f g := by
  refine dvd_antisymm_of_normalize_eq (normalize_monicGcd _ _) (normalize_monicGcd _ _) ?_ ?_
  · refine dvd_monicGcd (monicGcd_dvd_left _ _) ?_
    exact (EuclideanDomain.dvd_mod_iff (monicGcd_dvd_left f (g % f))).mp
      (monicGcd_dvd_right f (g % f))
  · refine dvd_monicGcd (monicGcd_dvd_left _ _) ?_
    exact (EuclideanDomain.dvd_mod_iff (monicGcd_dvd_left f g)).mpr
      (monicGcd_dvd_right f g)

/-- A Bézout witness `lam * f + mu * g = 1` certifies `monicGcd f g = 1`. -/
theorem monicGcd_eq_one_of_bezout {f g lam mu : K[X]} (h : lam * f + mu * g = 1) :
    monicGcd f g = 1 :=
  monicGcd_eq_one_iff.mpr ⟨lam, mu, h⟩

/-- A modular Bézout witness `lam * f + mu * (g % f) = 1` certifies `monicGcd f (g % f) = 1`. -/
theorem monicGcd_mod_eq_one_of_bezout {f g lam mu : K[X]} (h : lam * f + mu * (g % f) = 1) :
    monicGcd f (g % f) = 1 :=
  monicGcd_eq_one_of_bezout h

end MonicGcd

/-! ### Theorem 1 (`Thm:DD`): Product of Monic Irreducibles Dividing `X^{q^i} - X` -/

private lemma X_pow_card_pow_sub_X_ne_zero' {K : Type*} [Field K] [Fintype K]
    {i : ℕ} (hi : 1 ≤ i) :
    (X ^ (Fintype.card K) ^ i - X : K[X]) ≠ 0 :=
  Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow (by omega) Fintype.one_lt_card)

private lemma X_pow_card_pow_sub_X_monic {K : Type*} [Field K] [Fintype K]
    {i : ℕ} (hi : 1 ≤ i) :
    (X ^ (Fintype.card K) ^ i - X : K[X]).Monic := by
  have hlt : 1 < (Fintype.card K) ^ i := Nat.one_lt_pow (by omega) Fintype.one_lt_card
  refine (Polynomial.monic_X_pow _).sub_of_left ?_
  rw [Polynomial.degree_X, Polynomial.degree_X_pow]
  exact_mod_cast hlt

private lemma X_pow_card_pow_sub_X_squarefree {K : Type*} [Field K] [Fintype K]
    {i : ℕ} (hi : 1 ≤ i) :
    Squarefree (X ^ (Fintype.card K) ^ i - X : K[X]) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨n, _, hcard⟩ := FiniteField.card K p
  have hp_dvd_q : p ∣ Fintype.card K := by
    rw [hcard]
    exact dvd_pow_self p (PNat.ne_zero n)
  have hp_dvd : p ∣ (Fintype.card K) ^ i := dvd_pow hp_dvd_q (by omega)
  exact (galois_poly_separable p ((Fintype.card K) ^ i) hp_dvd).squarefree

/-- Over a finite field `K`, the set of monic irreducible polynomials whose degree divides `i`
is finite for every `i ≥ 1`. -/
theorem finite_monicIrreducibleOfDvd (K : Type*) [Field K] [Finite K] {i : ℕ} (hi : 1 ≤ i) :
    { g : K[X] | g.Monic ∧ Irreducible g ∧ g.natDegree ∣ i }.Finite := by
  classical
  have : Fintype K := Fintype.ofFinite K
  set P : K[X] := X ^ (Fintype.card K) ^ i - X
  have hP0 : P ≠ 0 := X_pow_card_pow_sub_X_ne_zero' hi
  refine (normalizedFactors P).toFinset.finite_toSet.subset ?_
  rintro g ⟨hg_monic, hg_irr, hdeg_dvd⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hP0]
  refine ⟨hg_irr, hg_monic, ?_⟩
  have hdvd := hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdeg_dvd
  simpa only [Nat.card_eq_fintype_card] using hdvd

private lemma squarefree_prod_monic_factors {K : Type*} [Field K] [DecidableEq K]
    {P : K[X]} (hP_monic : P.Monic) (hP_sq : Squarefree P) :
    P = ∏ g ∈ (normalizedFactors P).toFinset, g := by
  have hP0 : P ≠ 0 := hP_monic.ne_zero
  have hnodup : (normalizedFactors P).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro g
    by_contra hgt
    have h2 : 2 ≤ (normalizedFactors P).count g := by omega
    have hg_mem : g ∈ normalizedFactors P := Multiset.count_pos.mp (by omega)
    have hg_irr : Irreducible g := (Polynomial.mem_normalizedFactors_iff hP0).mp hg_mem |>.1
    have hrep : Multiset.replicate 2 g ≤ normalizedFactors P :=
      Multiset.le_iff_count.mpr fun x ↦ by
        by_cases hx : x = g
        · subst hx; simp [h2]
        · simp [hx]
    have hsq_dvd : g * g ∣ P := by
      have hprod_dvd : (Multiset.replicate 2 g).prod ∣ (normalizedFactors P).prod :=
        Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate, sq] at hprod_dvd
      exact hprod_dvd.trans ⟨C P.leadingCoeff, by
        rw [mul_comm, Polynomial.leadingCoeff_mul_prod_normalizedFactors P]⟩
    exact hg_irr.not_isUnit (hP_sq g hsq_dvd)
  have hprod_eq : (normalizedFactors P).prod = P := by
    simpa [hP_monic.leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors P
  calc P = (normalizedFactors P).prod := hprod_eq.symm
    _ = (normalizedFactors P).toFinset.val.prod := by rw [Multiset.toFinset_val, hnodup.dedup]
    _ = ∏ g ∈ (normalizedFactors P).toFinset, g := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']

/-- **Theorem 1 (`Thm:DD`, `main.tex:158-164`)**: for `i ≥ 1` and any finite field `K` of
cardinality `q = Fintype.card K`, the polynomial `X ^ (q ^ i) - X ∈ K[X]` is the product of all
monic irreducible polynomials in `K[X]` whose degree divides `i`. -/
theorem X_pow_card_pow_sub_X_eq_prod_monicIrreducible {K : Type*} [Field K] [Fintype K]
    {i : ℕ} (hi : 1 ≤ i) :
    (X ^ (Fintype.card K) ^ i - X : K[X]) =
      ∏ g ∈ (finite_monicIrreducibleOfDvd K hi).toFinset, g := by
  classical
  set P : K[X] := X ^ (Fintype.card K) ^ i - X
  have hP0 : P ≠ 0 := X_pow_card_pow_sub_X_ne_zero' hi
  have hset : (normalizedFactors P).toFinset = (finite_monicIrreducibleOfDvd K hi).toFinset := by
    ext g
    simp only [Multiset.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Polynomial.mem_normalizedFactors_iff hP0]
    constructor
    · rintro ⟨hg_irr, hg_monic, hg_dvd⟩
      refine ⟨hg_monic, hg_irr, ?_⟩
      exact hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
        (by simpa only [Nat.card_eq_fintype_card] using hg_dvd)
    · rintro ⟨hg_monic, hg_irr, hdeg_dvd⟩
      refine ⟨hg_irr, hg_monic, ?_⟩
      simpa only [Nat.card_eq_fintype_card] using
        hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdeg_dvd
  rw [← hset]
  exact squarefree_prod_monic_factors (X_pow_card_pow_sub_X_monic hi)
    (X_pow_card_pow_sub_X_squarefree hi)

/-! ### Algorithm 1 (`CZ1`): Distinct-Degree Factorisation -/

/-- For a nonzero polynomial `f ∈ K[X]`, the set of monic irreducible factors of `f` of degree `j`
is finite. -/
theorem finite_monicIrreducibleFactorsOfDeg {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    (j : ℕ) :
    { g : K[X] | g.Monic ∧ Irreducible g ∧ g ∣ f ∧ g.natDegree = j }.Finite := by
  classical
  refine (normalizedFactors f).toFinset.finite_toSet.subset ?_
  rintro g ⟨hg_monic, hg_irr, hg_dvd, _⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  exact ⟨hg_irr, hg_monic, hg_dvd⟩

section DistinctDegreeAlgorithm

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def ddfRemAux (f : K[X]) : ℕ → K[X]
  | 0 => f
  | j + 1 =>
    let cur := ddfRemAux f j
    cur / monicGcd cur (X ^ (Fintype.card K) ^ (j + 1) - X)

/-- The `j`-th remaining polynomial `f_j` (`j ≥ 1`) in Algorithm 1 (`CZ1`, `main.tex:166-176`),
defined inductively by `f_1 = f` and `f_{j+1} = f_j / u_j`. -/
noncomputable def ddfRem (f : K[X]) (j : ℕ) : K[X] :=
  ddfRemAux f (j - 1)

/-- The `j`-th distinct-degree factor `u_j = gcd(f_j, X^{q^j} - X)` (`j ≥ 1`) in Algorithm 1
(`CZ1`, `main.tex:166-176`). -/
noncomputable def ddfFactor (f : K[X]) (j : ℕ) : K[X] :=
  monicGcd (ddfRem f j) (X ^ (Fintype.card K) ^ j - X)

/-- Base equation of Algorithm 1: `f_1 = f`. -/
@[simp]
theorem ddfRem_one (f : K[X]) : ddfRem f 1 = f := by
  simp [ddfRem, ddfRemAux]

/-- Step equation of Algorithm 1: `f_{j+1} = f_j / u_j` for all `j ≥ 1`. -/
theorem ddfRem_succ (f : K[X]) {j : ℕ} (hj : 1 ≤ j) :
    ddfRem f (j + 1) = ddfRem f j / ddfFactor f j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [ddfRem, ddfFactor, ddfRemAux]

private lemma ddf_invariant {f : K[X]} (hsq : Squarefree f) :
    ∀ j : ℕ, 1 ≤ j →
      Squarefree (ddfRem f j) ∧
      ddfRem f j ∣ f ∧
      (ddfRem f j).leadingCoeff = f.leadingCoeff ∧
      (∀ g : K[X], g.Monic → Irreducible g →
        (g ∣ ddfRem f j ↔ g ∣ f ∧ j ≤ g.natDegree)) := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero =>
    refine ⟨hsq, dvd_rfl, rfl, fun g _ hg_irr ↦ ?_⟩
    exact ⟨fun hd ↦ ⟨hd, hg_irr.natDegree_pos⟩, fun ⟨hd, _⟩ ↦ hd⟩
  | succ k ih =>
    set m : ℕ := k + 1
    have hm : 1 ≤ m := by omega
    obtain ⟨hsq_m, hdvd_m, hlc_m, hfac_m⟩ := ih (by omega)
    set fm := ddfRem f m
    set um := ddfFactor f m
    have hfm0 : fm ≠ 0 := hsq_m.ne_zero
    have hum_dvd : um ∣ fm := monicGcd_dvd_left _ _
    have hum_monic : um.Monic := monicGcd_monic (Or.inl hfm0)
    have hum0 : um ≠ 0 := hum_monic.ne_zero
    have hmul : um * ddfRem f (m + 1) = fm := by
      rw [ddfRem_succ f hm]
      exact EuclideanDomain.mul_div_cancel' hum0 hum_dvd
    have hfm1_dvd_fm : ddfRem f (m + 1) ∣ fm := ⟨um, by rw [mul_comm]; exact hmul.symm⟩
    have hsq_next : Squarefree (ddfRem f (m + 1)) := hsq_m.squarefree_of_dvd hfm1_dvd_fm
    have hdvd_next : ddfRem f (m + 1) ∣ f := hfm1_dvd_fm.trans hdvd_m
    have hlc_next : (ddfRem f (m + 1)).leadingCoeff = f.leadingCoeff := by
      have := congrArg Polynomial.leadingCoeff hmul
      rw [Polynomial.leadingCoeff_mul, hum_monic.leadingCoeff, one_mul] at this
      exact this.trans hlc_m
    refine ⟨hsq_next, hdvd_next, hlc_next, fun g hg_monic hg_irr ↦ ?_⟩
    have hg_prime : Prime g := hg_irr.prime
    constructor
    · intro hg_next
      have hg_fm : g ∣ fm := hg_next.trans hfm1_dvd_fm
      obtain ⟨hg_f, hdeg_ge⟩ := (hfac_m g hg_monic hg_irr).mp hg_fm
      refine ⟨hg_f, ?_⟩
      by_contra hlt
      have hdeg_eq : g.natDegree = m := by omega
      have hg_dvd_P : g ∣ X ^ (Fintype.card K) ^ m - X := by
        simpa only [Nat.card_eq_fintype_card] using
          hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg_eq ▸ dvd_rfl)
      have hg_um : g ∣ um := dvd_monicGcd hg_fm hg_dvd_P
      have hgg : g * g ∣ fm := by
        rw [← hmul]
        exact mul_dvd_mul hg_um hg_next
      exact hg_irr.not_isUnit (hsq_m g hgg)
    · rintro ⟨hg_f, hdeg_ge⟩
      have hg_fm : g ∣ fm := (hfac_m g hg_monic hg_irr).mpr ⟨hg_f, by omega⟩
      have hmul_dvd : g ∣ um * ddfRem f (m + 1) := hmul ▸ hg_fm
      rcases hg_prime.dvd_or_dvd hmul_dvd with hg_um | hg_next
      · exfalso
        have hg_dvd_P : g ∣ X ^ (Fintype.card K) ^ m - X :=
          hg_um.trans (monicGcd_dvd_right _ _)
        have hdvd_m' : g.natDegree ∣ m :=
          hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
            (by simpa only [Nat.card_eq_fintype_card] using hg_dvd_P)
        have hle : g.natDegree ≤ m := Nat.le_of_dvd (by omega) hdvd_m'
        omega
      · exact hg_next

/-- **Algorithm 1 (`CZ1`, `main.tex:166-176`) factor correctness**: for any square-free polynomial
`f ∈ K[X]` and any `j ≥ 1`, `u_j = ddfFactor f j` is the product of all monic irreducible factors
of `f` of degree `j`. -/
theorem ddfFactor_eq_prod_monicIrreducible_of_degree {f : K[X]} (hsq : Squarefree f)
    {j : ℕ} (hj : 1 ≤ j) :
    ddfFactor f j =
      ∏ g ∈ (finite_monicIrreducibleFactorsOfDeg hsq.ne_zero j).toFinset, g := by
  obtain ⟨hsq_j, _, _, hfac_j⟩ := ddf_invariant hsq j hj
  set u := ddfFactor f j
  have hu_monic : u.Monic := monicGcd_monic (Or.inl hsq_j.ne_zero)
  have hu_sq : Squarefree u := hsq_j.squarefree_of_dvd (monicGcd_dvd_left _ _)
  have hu0 : u ≠ 0 := hu_monic.ne_zero
  have hset :
      (normalizedFactors u).toFinset =
        (finite_monicIrreducibleFactorsOfDeg hsq.ne_zero j).toFinset := by
    ext g
    simp only [Multiset.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Polynomial.mem_normalizedFactors_iff hu0]
    constructor
    · rintro ⟨hg_irr, hg_monic, hg_u⟩
      have hg_fj : g ∣ ddfRem f j := hg_u.trans (monicGcd_dvd_left _ _)
      have hg_P : g ∣ X ^ (Fintype.card K) ^ j - X := hg_u.trans (monicGcd_dvd_right _ _)
      obtain ⟨hg_f, hge⟩ := (hfac_j g hg_monic hg_irr).mp hg_fj
      have hdvd_j : g.natDegree ∣ j :=
        hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
          (by simpa only [Nat.card_eq_fintype_card] using hg_P)
      have hle : g.natDegree ≤ j := Nat.le_of_dvd (by omega) hdvd_j
      exact ⟨hg_monic, hg_irr, hg_f, by omega⟩
    · rintro ⟨hg_monic, hg_irr, hg_f, hdeg_eq⟩
      refine ⟨hg_irr, hg_monic, ?_⟩
      have hg_fj : g ∣ ddfRem f j := (hfac_j g hg_monic hg_irr).mpr ⟨hg_f, by omega⟩
      have hg_P : g ∣ X ^ (Fintype.card K) ^ j - X := by
        simpa only [Nat.card_eq_fintype_card] using
          hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg_eq ▸ dvd_rfl)
      exact dvd_monicGcd hg_fj hg_P
  rw [← hset]
  exact squarefree_prod_monic_factors hu_monic hu_sq

/-- Product invariant of Algorithm 1: for any square-free `f` and any `m`,
`f = f_{m+1} * ∏_{j=1}^m u_j`. -/
theorem ddf_prod_eq {f : K[X]} (hsq : Squarefree f) (m : ℕ) :
    f = ddfRem f (m + 1) * ∏ j ∈ Finset.Icc 1 m, ddfFactor f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotmem]
    have hsq_m := (ddf_invariant hsq (m + 1) (by omega)).1
    have hum_dvd : ddfFactor f (m + 1) ∣ ddfRem f (m + 1) := monicGcd_dvd_left _ _
    have hum0 : ddfFactor f (m + 1) ≠ 0 :=
      (monicGcd_monic (Or.inl hsq_m.ne_zero)).ne_zero
    have hstep : ddfRem f (m + 1 + 1) * ddfFactor f (m + 1) = ddfRem f (m + 1) := by
      rw [ddfRem_succ f (by omega), mul_comm]
      exact EuclideanDomain.mul_div_cancel' hum0 hum_dvd
    calc f = ddfRem f (m + 1) * ∏ j ∈ Finset.Icc 1 m, ddfFactor f j := ih
      _ = ddfRem f (m + 1 + 1) * ddfFactor f (m + 1) *
            ∏ j ∈ Finset.Icc 1 m, ddfFactor f j := by rw [hstep]
      _ = ddfRem f (m + 1 + 1) *
            (ddfFactor f (m + 1) * ∏ j ∈ Finset.Icc 1 m, ddfFactor f j) := by ring

/-- Termination of Algorithm 1 (`main.tex:173`): once `m ≥ f.natDegree`, the remainder `f_{m+1}`
is the constant polynomial `C f.leadingCoeff` (hence of degree `0`). -/
theorem ddfRem_eq_C_leadingCoeff_of_natDegree_le {f : K[X]} (hsq : Squarefree f)
    {m : ℕ} (hm : f.natDegree ≤ m) :
    ddfRem f (m + 1) = C f.leadingCoeff := by
  obtain ⟨_, _, hlc_m, hfac_m⟩ := ddf_invariant hsq (m + 1) (by omega)
  have hunit : IsUnit (ddfRem f (m + 1)) := by
    by_contra hnu
    obtain ⟨g, hg_monic, hg_irr, hg_dvd⟩ := Polynomial.exists_monic_irreducible_factor _ hnu
    obtain ⟨hg_f, hge⟩ := (hfac_m g hg_monic hg_irr).mp hg_dvd
    have hle : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg_f hsq.ne_zero
    omega
  rw [Polynomial.isUnit_iff_degree_eq_zero] at hunit
  have hnat : (ddfRem f (m + 1)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hunit)
  have hcoeff0 : (ddfRem f (m + 1)).coeff 0 = (ddfRem f (m + 1)).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hnat]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hnat, hcoeff0, hlc_m]

/-- Full factorisation theorem for Algorithm 1 (`CZ1`, `main.tex:166-176`):
for any square-free polynomial `f ∈ K[X]`,
`f = C f.leadingCoeff * ∏_{j=1}^{deg f} u_j`. -/
theorem ddf_full_factorization {f : K[X]} (hsq : Squarefree f) :
    f = C f.leadingCoeff * ∏ j ∈ Finset.Icc 1 f.natDegree, ddfFactor f j := by
  rw [← ddfRem_eq_C_leadingCoeff_of_natDegree_le hsq le_rfl]
  exact ddf_prod_eq hsq f.natDegree

/-- Equation `(CZ2)` (`main.tex:177-183`): each distinct-degree factor `u_j` equals
`monicGcd f_j ((X^{q^j} - X) % f_j)`. -/
theorem ddfFactor_eq_monicGcd_mod (f : K[X]) (j : ℕ) :
    ddfFactor f j = monicGcd (ddfRem f j) ((X ^ (Fintype.card K) ^ j - X) % ddfRem f j) :=
  (monicGcd_mod_right _ _).symm

end DistinctDegreeAlgorithm

/-! ### Remark 1 (`R1`, `CZ2`): Binary Repeated Squaring Modulo `f` -/

section PowMod

variable {K : Type*} [Field K]

private lemma poly_mod_mod (a f : K[X]) : a % f % f = a % f := by
  refine Polynomial.mod_eq_of_dvd_sub ?_
  rw [EuclideanDomain.mod_eq_sub_mul_div a f]
  exact ⟨-(a / f), by ring⟩

/-- Binary exponentiation modulo a polynomial `f`, reducing modulo `f` after every squaring and
multiplication as described in Remark 1 (`main.tex:182,191`). -/
noncomputable def powMod (a : K[X]) (e : ℕ) (f : K[X]) : K[X] :=
  if e = 0 then
    1 % f
  else
    let half := powMod a (e / 2) f
    let sq := (half * half) % f
    if e % 2 = 0 then sq else (sq * a) % f

/-- Correctness of `powMod` (`main.tex:182,191`): `powMod a e f = a ^ e % f`. -/
theorem powMod_eq_pow_mod (a f : K[X]) (e : ℕ) : powMod a e f = a ^ e % f := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    unfold powMod
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      dsimp only
      rw [ih (e / 2) hlt, ← Polynomial.mul_mod, ← pow_add]
      have heq : e / 2 + e / 2 = e := by omega
      rw [heq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      dsimp only
      rw [ih (e / 2) hlt, ← Polynomial.mul_mod, ← pow_add]
      have hmul_mod : (a ^ (e / 2 + e / 2) % f * a) % f = (a ^ (e / 2 + e / 2) * a) % f := by
        rw [Polynomial.mul_mod, poly_mod_mod, ← Polynomial.mul_mod]
      rw [hmul_mod, ← pow_succ]
      have heq : e / 2 + e / 2 + 1 = e := by omega
      rw [heq]

/-- Correctness of computing `X^e - X (mod f)` via `powMod`. -/
theorem powMod_sub_X_mod_eq (f : K[X]) (e : ℕ) :
    (powMod X e f - X) % f = (X ^ e - X) % f := by
  rw [powMod_eq_pow_mod, Polynomial.sub_mod, poly_mod_mod, ← Polynomial.sub_mod]

/-- Computing `monicGcd` via `powMod` agrees with the unreduced `monicGcd` (`main.tex:180-182`). -/
theorem monicGcd_powMod_sub_X_eq [DecidableEq K] (f : K[X]) (e : ℕ) :
    monicGcd f ((powMod X e f - X) % f) = monicGcd f (X ^ e - X) := by
  rw [powMod_sub_X_mod_eq, monicGcd_mod_right]

end PowMod

/-! ### Corollary to Theorem 1: Irreducibility Criterion Over Finite Fields -/

/-- Coprimality form of the Corollary to Theorem 1 (`main.tex:187-190`) over any finite field `K`,
with no square-free hypothesis: a polynomial `f ∈ K[X]` of degree `n ≥ 1` is irreducible iff
`f` is coprime to `X^{|K|^j} - X` for all `1 ≤ j ≤ ⌊n / 2⌋`. -/
theorem irreducible_iff_forall_isCoprime_X_pow_sub_X {K : Type*} [Field K] [Fintype K]
    {f : K[X]} (hdeg : 1 ≤ f.natDegree) :
    Irreducible f ↔
      ∀ j ∈ Finset.Icc 1 (f.natDegree / 2),
        IsCoprime f (X ^ (Fintype.card K) ^ j - X) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hfu : ¬ IsUnit f := by
    intro hu
    have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  constructor
  · intro hf_irr j hj
    simp only [Finset.mem_Icc] at hj
    rw [hf_irr.coprime_iff_not_dvd]
    intro hdvd
    have hdeg_dvd : f.natDegree ∣ j :=
      hf_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
        (by simpa only [Nat.card_eq_fintype_card] using hdvd)
    have hle : f.natDegree ≤ j := Nat.le_of_dvd (by omega) hdeg_dvd
    omega
  · intro hcop
    rw [Polynomial.irreducible_iff_lt_natDegree_lt hf0 hfu]
    intro q hq_monic hq_deg hq_dvd
    simp only [Finset.mem_Ioc] at hq_deg
    have hqu : ¬ IsUnit q := by
      intro hu
      have h0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨r, _, hr_irr, hr_dvd_q⟩ := Polynomial.exists_monic_irreducible_factor q hqu
    have hr_dvd_f : r ∣ f := hr_dvd_q.trans hq_dvd
    have hr_pos : 1 ≤ r.natDegree := hr_irr.natDegree_pos
    have hr_le : r.natDegree ≤ q.natDegree :=
      Polynomial.natDegree_le_of_dvd hr_dvd_q hq_monic.ne_zero
    have hr_mem : r.natDegree ∈ Finset.Icc 1 (f.natDegree / 2) :=
      Finset.mem_Icc.mpr ⟨hr_pos, hr_le.trans hq_deg.2⟩
    have hr_dvd_P : r ∣ X ^ (Fintype.card K) ^ r.natDegree - X := by
      simpa only [Nat.card_eq_fintype_card] using
        hr_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    exact hr_irr.not_isUnit ((hcop r.natDegree hr_mem).isUnit_of_dvd' hr_dvd_f hr_dvd_P)

/-- **Corollary to Theorem 1 (`main.tex:187-190`)** over an arbitrary finite field `K`,
with no square-free hypothesis: a polynomial `f` of degree `n ≥ 1` is irreducible over `K` iff
`monicGcd f ((X^{|K|^j} - X) % f) = 1` for all `1 ≤ j ≤ ⌊n / 2⌋`. -/
theorem irreducible_iff_forall_monicGcd_mod_eq_one {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {f : K[X]} (hdeg : 1 ≤ f.natDegree) :
    Irreducible f ↔
      ∀ j ∈ Finset.Icc 1 (f.natDegree / 2),
        monicGcd f ((X ^ (Fintype.card K) ^ j - X) % f) = 1 := by
  rw [irreducible_iff_forall_isCoprime_X_pow_sub_X hdeg]
  refine forall₂_congr fun j _ ↦ ?_
  rw [monicGcd_mod_right, monicGcd_eq_one_iff]

/-- **Corollary to Theorem 1 (`main.tex:187-190`)** over `𝔽_p = ZMod p`,
with no square-free hypothesis: a polynomial `f` of degree `n ≥ 1` is irreducible modulo `p` iff
`monicGcd f ((X^{p^j} - X) % f) = 1` for all `1 ≤ j ≤ ⌊n / 2⌋`. -/
theorem irreducible_zmod_iff_forall_monicGcd_mod_eq_one {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hdeg : 1 ≤ f.natDegree) :
    Irreducible f ↔
      ∀ j ∈ Finset.Icc 1 (f.natDegree / 2),
        monicGcd f ((X ^ p ^ j - X) % f) = 1 := by
  simpa only [ZMod.card] using irreducible_iff_forall_monicGcd_mod_eq_one (K := ZMod p) hdeg

/-- Computational repeated-squaring form of the Corollary to Theorem 1 (`main.tex:182,187-191`):
a polynomial `f ∈ (ZMod p)[X]` of degree `n ≥ 1` is irreducible iff
`monicGcd f ((powMod X (p ^ j) f - X) % f) = 1` for all `1 ≤ j ≤ ⌊n / 2⌋`. -/
theorem irreducible_zmod_iff_forall_monicGcd_powMod_eq_one {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hdeg : 1 ≤ f.natDegree) :
    Irreducible f ↔
      ∀ j ∈ Finset.Icc 1 (f.natDegree / 2),
        monicGcd f ((powMod X (p ^ j) f - X) % f) = 1 := by
  rw [irreducible_zmod_iff_forall_monicGcd_mod_eq_one hdeg]
  refine forall₂_congr fun j _ ↦ ?_
  rw [powMod_sub_X_mod_eq]

/-- Bézout-verified irreducibility modulo `p` (`main.tex:191`): if `deg f ≥ 1` and for each
`1 ≤ j ≤ ⌊deg f / 2⌋` there exist `λ, μ` with `λ f + μ ((powMod X (q^j) f - X) % f) = 1`, then
`f` is irreducible over `K`. -/
theorem irreducible_of_bezout_powMod {K : Type*} [Field K] [Fintype K]
    {f : K[X]} (hdeg : 1 ≤ f.natDegree)
    (h : ∀ j ∈ Finset.Icc 1 (f.natDegree / 2),
      ∃ lam mu : K[X], lam * f + mu * ((powMod X ((Fintype.card K) ^ j) f - X) % f) = 1) :
    Irreducible f := by
  classical
  rw [irreducible_iff_forall_monicGcd_mod_eq_one hdeg]
  intro j hj
  obtain ⟨lam, mu, hbez⟩ := h j hj
  rw [← powMod_sub_X_mod_eq]
  exact monicGcd_eq_one_of_bezout hbez

end Papers.arxiv_2409_09533
