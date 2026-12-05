module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thaynara Arielly de Lima, Andréia Borges
   Avelar, André Luiz Galdino, Mauricio Ayala-Rincón, "Formalizing Factorization on Euclidean
   Domains and Abstract Euclidean Algorithms", arXiv:2404.14920 (v1),
   https://arxiv.org/abs/2404.14920v1, DOI: https://doi.org/10.4204/EPTCS.402.5. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2404_14920.Divisibility

/-!
# Euclidean Rings, Principal Ideal Rings with Identity, and Abstract Euclidean Algorithms

This module formalizes Euclidean norms, not-necessarily-unital Euclidean rings, and Euclidean
domains; proves that every Euclidean ring has a two-sided multiplicative identity and that all of
its ideals are principal (hence every commutative unital Euclidean ring is a principal ideal ring);
establishes that arbitrary fields and the ring of integers $\mathbb{Z}$ are Euclidean domains; and
formalizes division-remainder functions, greatest common divisor relations in rings, and the
termination and correctness of the abstract recursive Euclidean greatest common divisor algorithm,
under standard Lean axioms.

## Main declarations

* Euclidean norms, Euclidean rings, and Euclidean domains:
  `IsEuclideanPair`, `isEuclideanPair_def`, `isEuclideanPair_iff`, `IsEuclideanPair.le_mul`,
  `IsEuclideanPair.exists_div_rem`, `IsEuclideanRing`, `isEuclideanRing_def`,
  `isEuclideanRing_iff`, `IsEuclideanDomain`, `isEuclideanDomain_def`, `isEuclideanDomain_iff`,
  `IsEuclideanDomain.isEuclideanRing`, `IsEuclideanDomain.isDomain`,
  `isEuclideanDomain_iff_exists_isEuclideanFunction`,
  `IsEuclideanDomain.toMathlibEuclideanDomain`.
* Principal ideals, existence of multiplicative identity, and concrete Euclidean domains:
  `exists_generator_twoSidedIdeal_of_isEuclideanRing`,
  `exists_identity_and_principal_of_isEuclideanRing`,
  `isPrincipalIdealRing_of_isEuclideanRing`, `field_isEuclideanDomain`, `int_isEuclideanDomain`.
* Division-remainder functions and greatest common divisors in rings:
  `IsEuclideanFPhi`, `isEuclideanFPhi_def`, `isEuclideanFPhi_iff`, `isEuclideanFPhi_iff_ite`,
  `IsEuclideanFPhi.isEuclideanPair`, `IsEuclideanFPhi.apply_zero`, `IsEuclideanFPhi.div_add_rem`,
  `IsEuclideanFPhi.rem_zero_or_lt`, `IsEuclideanFPhi.rem_lt`,
  `exists_isEuclideanFPhi_of_isEuclideanPair`, `IsRingGcd`, `isRingGcd_def`, `isRingGcd_iff`,
  `IsRingGcd.nonempty`, `IsRingGcd.ringDivides`, `IsRingGcd.greatest`,
  `ringAssociates_of_isRingGcd`, `associated_of_isRingGcd`.
* Abstract recursive Euclidean greatest common divisor algorithm and correctness:
  `euclideanGcdMeasure`, `euclideanGcdMeasure_def`, `euclideanGcdMeasure_zero_left`,
  `euclideanGcdMeasure_of_ne_zero`, `euclideanGcdAlgorithm`, `euclideanGcdAlgorithm_zero_left`,
  `euclideanGcdAlgorithm_of_ge_of_rem_eq_zero`, `euclideanGcdAlgorithm_of_ge_of_rem_ne_zero`,
  `euclideanGcdAlgorithm_of_lt`, `euclid_theorem`, `euclidean_gcd_alg_correctness`.

## Source correspondence

* `PostProc_LSFA2023Eucl_Domains.tex`, Section 2.3 ("Euclidean Rings"):
  - Specification 5 (`code:euclidean_ring_domain_def`, lines 336–345):
    `IsEuclideanRing`, `IsEuclideanDomain`, plus bridges
    `isEuclideanDomain_iff_exists_isEuclideanFunction` and
    `IsEuclideanDomain.toMathlibEuclideanDomain`.
  - Principal ideal ring with identity theorem (`theo:Euclidean_ring_principal_ideal`, part 1,
    lines 352–356): `exists_generator_twoSidedIdeal_of_isEuclideanRing`,
    `exists_identity_and_principal_of_isEuclideanRing`,
    `isPrincipalIdealRing_of_isEuclideanRing`.
  - Concrete Euclidean domain instances (`integers_is_euclidean_domain` and
    `field_is_euclidean_domain`, line 358): `int_isEuclideanDomain`, `field_isEuclideanDomain`.
* `PostProc_LSFA2023Eucl_Domains.tex`, Section 3 ("Formalization of gcd Algorithm for Euclidean
  Domains"):
  - Specification 6 (`code:EuclideanRingFunctions`, lines 370 & 373–389):
    `IsEuclideanPair`, `IsEuclideanFPhi`, `exists_isEuclideanFPhi_of_isEuclideanPair`.
  - Greatest common divisor relation (`code:ring_gcd`, lines 463–469):
    `IsRingGcd`, `ringAssociates_of_isRingGcd`, `associated_of_isRingGcd`.
  - Specification 7 (`code:EuclideanAlgorithm`, lines 426–459):
    `euclideanGcdMeasure`, `euclideanGcdAlgorithm`, `euclid_theorem`,
    `euclidean_gcd_alg_correctness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14920

/-! ### Euclidean Norms, Euclidean Rings, and Euclidean Domains -/

/-- Predicate that `phi : {x : R // x ≠ 0} → ℕ` is a Euclidean norm on a not-necessarily-unital
commutative ring `R`: `phi(a) ≤ phi(a * b)` whenever `a * b ≠ 0`, and every dividend `a : R` admits
division with remainder by any nonzero divisor `b : R`. -/
def IsEuclideanPair {R : Type*} [NonUnitalCommRing R] (phi : {x : R // x ≠ 0} → ℕ) : Prop :=
  ∀ a b : R,
    (∀ hab : a * b ≠ 0, phi ⟨a, left_ne_zero_of_mul hab⟩ ≤ phi ⟨a * b, hab⟩) ∧
    (∀ hb : b ≠ 0, ∃ q r : R, a = q * b + r ∧
      (r = 0 ∨ ∃ hr : r ≠ 0, phi ⟨r, hr⟩ < phi ⟨b, hb⟩))

/-- Definitional unfolding of `IsEuclideanPair`. -/
lemma isEuclideanPair_def {R : Type*} [NonUnitalCommRing R] (phi : {x : R // x ≠ 0} → ℕ) :
    IsEuclideanPair phi =
      (∀ a b : R,
        (∀ hab : a * b ≠ 0, phi ⟨a, left_ne_zero_of_mul hab⟩ ≤ phi ⟨a * b, hab⟩) ∧
        (∀ hb : b ≠ 0, ∃ q r : R, a = q * b + r ∧
          (r = 0 ∨ ∃ hr : r ≠ 0, phi ⟨r, hr⟩ < phi ⟨b, hb⟩))) := by
  rfl

/-- Logical characterization of `IsEuclideanPair`. -/
@[simp, grind =]
theorem isEuclideanPair_iff {R : Type*} [NonUnitalCommRing R] {phi : {x : R // x ≠ 0} → ℕ} :
    IsEuclideanPair phi ↔
      ∀ a b : R,
        (∀ hab : a * b ≠ 0, phi ⟨a, left_ne_zero_of_mul hab⟩ ≤ phi ⟨a * b, hab⟩) ∧
        (∀ hb : b ≠ 0, ∃ q r : R, a = q * b + r ∧
          (r = 0 ∨ ∃ hr : r ≠ 0, phi ⟨r, hr⟩ < phi ⟨b, hb⟩)) := by
  rfl

/-- Monotonicity of a Euclidean norm under nonzero right multiplication: `phi(a) ≤ phi(a * b)`
whenever `a * b ≠ 0`. -/
theorem IsEuclideanPair.le_mul {R : Type*} [NonUnitalCommRing R] {phi : {x : R // x ≠ 0} → ℕ}
    (hphi : IsEuclideanPair phi) {a b : R} (hab : a * b ≠ 0) :
    phi ⟨a, left_ne_zero_of_mul hab⟩ ≤ phi ⟨a * b, hab⟩ :=
  (hphi a b).1 hab

/-- Euclidean division with remainder for a norm satisfying `IsEuclideanPair`. -/
theorem IsEuclideanPair.exists_div_rem {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} (hphi : IsEuclideanPair phi) (a : R) {b : R} (hb : b ≠ 0) :
    ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ ∃ hr : r ≠ 0, phi ⟨r, hr⟩ < phi ⟨b, hb⟩) :=
  (hphi a b).2 hb

/-- A not-necessarily-unital commutative ring `R` is a Euclidean ring if it admits a Euclidean
norm `phi : {x : R // x ≠ 0} → ℕ` satisfying `IsEuclideanPair phi`. -/
def IsEuclideanRing (R : Type*) [NonUnitalCommRing R] : Prop :=
  ∃ phi : {x : R // x ≠ 0} → ℕ, IsEuclideanPair phi

/-- Definitional unfolding of `IsEuclideanRing`. -/
lemma isEuclideanRing_def (R : Type*) [NonUnitalCommRing R] :
    IsEuclideanRing R = ∃ phi : {x : R // x ≠ 0} → ℕ, IsEuclideanPair phi := by
  rfl

/-- Logical characterization of `IsEuclideanRing`. -/
@[simp, grind =]
theorem isEuclideanRing_iff {R : Type*} [NonUnitalCommRing R] :
    IsEuclideanRing R ↔ ∃ phi : {x : R // x ≠ 0} → ℕ, IsEuclideanPair phi := by
  rfl

/-- A commutative ring with identity `R` is a Euclidean domain if it is both a Euclidean ring and
an integral domain. -/
def IsEuclideanDomain (R : Type*) [CommRing R] : Prop :=
  IsEuclideanRing R ∧ IsDomain R

/-- Definitional unfolding of `IsEuclideanDomain`. -/
lemma isEuclideanDomain_def (R : Type*) [CommRing R] :
    IsEuclideanDomain R = (IsEuclideanRing R ∧ IsDomain R) := by
  rfl

/-- Logical characterization of `IsEuclideanDomain`. -/
@[simp, grind =]
theorem isEuclideanDomain_iff {R : Type*} [CommRing R] :
    IsEuclideanDomain R ↔ IsEuclideanRing R ∧ IsDomain R := by
  rfl

/-- Every `IsEuclideanDomain` is an `IsEuclideanRing`. -/
theorem IsEuclideanDomain.isEuclideanRing {R : Type*} [CommRing R] (h : IsEuclideanDomain R) :
    IsEuclideanRing R :=
  h.1

/-- Every `IsEuclideanDomain` is an integral domain (`IsDomain`). -/
theorem IsEuclideanDomain.isDomain {R : Type*} [CommRing R] (h : IsEuclideanDomain R) :
    IsDomain R :=
  h.2

/-- Over an integral domain `R`, `IsEuclideanDomain R` holds if and only if `R` admits an
`ℕ`-valued Euclidean function `EuclideanDomain.IsEuclideanFunction`, via multiplicative
normalization `EuclideanDomain.mulNorm`. -/
theorem isEuclideanDomain_iff_exists_isEuclideanFunction {R : Type*} [CommRing R] [IsDomain R] :
    IsEuclideanDomain R ↔ ∃ f : R → ℕ, EuclideanDomain.IsEuclideanFunction f := by
  constructor
  · intro h
    obtain ⟨phi, hphi⟩ := h.isEuclideanRing
    classical
    refine ⟨fun x ↦ if hx : x = 0 then 0 else phi ⟨x, hx⟩, ?_⟩
    rw [EuclideanDomain.isEuclideanFunction_iff]
    intro a b _ hb
    obtain ⟨q, r, hqr, rfl | ⟨hr, hlt⟩⟩ := hphi.exists_div_rem a hb
    · exact ⟨q, 0, hqr, Or.inl rfl⟩
    · refine ⟨q, r, hqr, Or.inr ?_⟩
      simp only [hr, hb, ↓reduceDIte]
      exact hlt
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun x ↦ EuclideanDomain.mulNorm f x.1, fun a b ↦ ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩⟩,
      inferInstance⟩
    · exact EuclideanDomain.mulNorm_le_mul_right f a (right_ne_zero_of_mul hab)
    · obtain ⟨q, r, hqr, rfl | hlt⟩ := hf.mulNorm.exists_div_mod a hb
      · exact ⟨q, 0, hqr, Or.inl rfl⟩
      · rcases eq_or_ne r 0 with rfl | hr
        · exact ⟨q, 0, hqr, Or.inl rfl⟩
        · exact ⟨q, r, hqr, Or.inr ⟨hr, hlt⟩⟩

/-- Canonical promotion of `IsEuclideanDomain R` to Mathlib's `EuclideanDomain R` structure. -/
@[instance_reducible]
noncomputable def IsEuclideanDomain.toMathlibEuclideanDomain {R : Type*} [CommRing R]
    (h : IsEuclideanDomain R) : EuclideanDomain R := by
  have : IsDomain R := h.isDomain
  exact (isEuclideanDomain_iff_exists_isEuclideanFunction.mp h).choose_spec.toEuclideanDomain

/-! ### Principal Ideals, Multiplicative Identity, and Concrete Euclidean Domains -/

/-- Every two-sided ideal `I` of a not-necessarily-unital Euclidean ring `R` contains an element
`a ∈ I` whose left `R`-multiples exhaust `I`: `b ∈ I ↔ ∃ q : R, b = q * a`. -/
theorem exists_generator_twoSidedIdeal_of_isEuclideanRing {R : Type*} [NonUnitalCommRing R]
    (hR : IsEuclideanRing R) (I : TwoSidedIdeal R) :
    ∃ a ∈ I, ∀ b : R, b ∈ I ↔ ∃ q : R, b = q * a := by
  obtain ⟨phi, hphi⟩ := hR
  by_cases hzero : ∀ x ∈ I, x = 0
  · refine ⟨0, I.zero_mem, fun b ↦ ⟨fun hb ↦ ⟨0, ?_⟩, ?_⟩⟩
    · rw [hzero b hb, zero_mul]
    · rintro ⟨q, rfl⟩
      rw [mul_zero]
      exact I.zero_mem
  · push Not at hzero
    obtain ⟨x₀, hx₀I, hx₀⟩ := hzero
    let S : Set ℕ := {n : ℕ | ∃ x ∈ I, ∃ hx : x ≠ 0, phi ⟨x, hx⟩ = n}
    have hSne : S.Nonempty := ⟨phi ⟨x₀, hx₀⟩, x₀, hx₀I, hx₀, rfl⟩
    obtain ⟨a, haI, ha, hmin⟩ := Nat.sInf_mem hSne
    refine ⟨a, haI, fun b ↦ ⟨fun hbI ↦ ?_, ?_⟩⟩
    · obtain ⟨q, r, hbqr, rfl | ⟨hr, hlt⟩⟩ := hphi.exists_div_rem b ha
      · exact ⟨q, by rw [hbqr, add_zero]⟩
      · have hr_eq : r = b - q * a := eq_sub_of_add_eq' hbqr.symm
        have hrI : r ∈ I := hr_eq ▸ I.sub_mem hbI (I.mul_mem_left q a haI)
        have hle : phi ⟨a, ha⟩ ≤ phi ⟨r, hr⟩ := by
          rw [hmin]
          exact Nat.sInf_le ⟨r, hrI, hr, rfl⟩
        exact absurd hlt (not_lt_of_ge hle)
    · rintro ⟨q, rfl⟩
      exact I.mul_mem_left q a haI

/-- Every not-necessarily-unital Euclidean ring `R` possesses a two-sided multiplicative identity
`e : R` and every two-sided ideal of `R` is principal. -/
theorem exists_identity_and_principal_of_isEuclideanRing {R : Type*} [NonUnitalCommRing R]
    (hR : IsEuclideanRing R) :
    (∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) ∧
      ∀ I : TwoSidedIdeal R, ∃ a : R, I = TwoSidedIdeal.span {a} := by
  constructor
  · obtain ⟨a, -, htop⟩ := exists_generator_twoSidedIdeal_of_isEuclideanRing hR ⊤
    obtain ⟨e, hea⟩ := (htop a).mp (TwoSidedIdeal.mem_top R)
    refine ⟨e, fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (htop x).mp (TwoSidedIdeal.mem_top R)
    have hex : e * (c * a) = c * a := by
      calc
        e * (c * a) = (e * c) * a := (mul_assoc e c a).symm
        _ = (c * e) * a := by rw [mul_comm e c]
        _ = c * (e * a) := mul_assoc c e a
        _ = c * a := by rw [← hea]
    exact ⟨hex, (mul_comm (c * a) e).trans hex⟩
  · intro I
    obtain ⟨a, haI, hgen⟩ := exists_generator_twoSidedIdeal_of_isEuclideanRing hR I
    refine ⟨a, le_antisymm ?_ (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr haI))⟩
    intro b hb
    obtain ⟨q, rfl⟩ := (hgen b).mp hb
    exact (TwoSidedIdeal.span {a}).mul_mem_left q a (TwoSidedIdeal.subset_span rfl)

/-- Every commutative unital Euclidean ring is a principal ideal ring (`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_isEuclideanRing {R : Type*} [CommRing R]
    (hR : IsEuclideanRing R) : IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  let J : TwoSidedIdeal R := TwoSidedIdeal.orderIsoIdeal.symm I
  have hmem : ∀ x : R, x ∈ J ↔ x ∈ I := by
    intro x
    change x ∈ TwoSidedIdeal.asIdeal J ↔ x ∈ I
    have hJI : TwoSidedIdeal.asIdeal J = I := TwoSidedIdeal.orderIsoIdeal.apply_symm_apply I
    rw [hJI]
  obtain ⟨a, -, hgen⟩ := exists_generator_twoSidedIdeal_of_isEuclideanRing hR J
  refine ⟨a, Ideal.ext fun b ↦ ?_⟩
  rw [← hmem b, hgen b, Ideal.mem_span_singleton']
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩

/-- Every field `F` is a Euclidean domain. -/
theorem field_isEuclideanDomain (F : Type*) [Field F] : IsEuclideanDomain F :=
  ⟨⟨fun _ ↦ 0, fun a b ↦
    ⟨fun _ ↦ le_rfl, fun hb ↦ ⟨a * b⁻¹, 0, by simp [hb], Or.inl rfl⟩⟩⟩, inferInstance⟩

/-- The ring of integers `ℤ` is a Euclidean domain. -/
theorem int_isEuclideanDomain : IsEuclideanDomain ℤ := by
  refine ⟨⟨fun x ↦ x.1.natAbs, fun a b ↦ ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩⟩, inferInstance⟩
  · dsimp only
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr (right_ne_zero_of_mul hab))
  · refine ⟨a / b, a % b, (Int.ediv_mul_add_emod a b).symm, ?_⟩
    rcases eq_or_ne (a % b) 0 with hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      dsimp only
      have h1 := Int.emod_nonneg a hb
      have h2 := Int.emod_lt a hb
      omega

/-! ### Division-Remainder Functions and Greatest Common Divisors in Rings -/

/-- Predicate that `fPhi : R → {x : R // x ≠ 0} → R × R` is an admissible division-remainder
function associated to a Euclidean norm `phi` on a not-necessarily-unital commutative ring `R`:
`IsEuclideanPair phi` holds, `fPhi 0 b = (0, 0)`, and for `a ≠ 0` the pair `(div, rem) = fPhi a b`
satisfies `a = div * b + rem` with `rem = 0` or `phi(rem) < phi(b)`. -/
def IsEuclideanFPhi {R : Type*} [NonUnitalCommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R) : Prop :=
  IsEuclideanPair phi ∧
    ∀ (a : R) (b : {x : R // x ≠ 0}),
      (a = 0 → fPhi a b = (0, 0)) ∧
        (a ≠ 0 →
          a = (fPhi a b).1 * b.1 + (fPhi a b).2 ∧
            ((fPhi a b).2 = 0 ∨ ∃ hr : (fPhi a b).2 ≠ 0, phi ⟨(fPhi a b).2, hr⟩ < phi b))

/-- Definitional unfolding of `IsEuclideanFPhi`. -/
lemma isEuclideanFPhi_def {R : Type*} [NonUnitalCommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R) :
    IsEuclideanFPhi phi fPhi =
      (IsEuclideanPair phi ∧
        ∀ (a : R) (b : {x : R // x ≠ 0}),
          (a = 0 → fPhi a b = (0, 0)) ∧
            (a ≠ 0 →
              a = (fPhi a b).1 * b.1 + (fPhi a b).2 ∧
                ((fPhi a b).2 = 0 ∨ ∃ hr : (fPhi a b).2 ≠ 0, phi ⟨(fPhi a b).2, hr⟩ < phi b))) := by
  rfl

/-- Logical characterization of `IsEuclideanFPhi`. -/
@[simp, grind =]
theorem isEuclideanFPhi_iff {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R} :
    IsEuclideanFPhi phi fPhi ↔
      IsEuclideanPair phi ∧
        ∀ (a : R) (b : {x : R // x ≠ 0}),
          (a = 0 → fPhi a b = (0, 0)) ∧
            (a ≠ 0 →
              a = (fPhi a b).1 * b.1 + (fPhi a b).2 ∧
                ((fPhi a b).2 = 0 ∨ ∃ hr : (fPhi a b).2 ≠ 0, phi ⟨(fPhi a b).2, hr⟩ < phi b)) := by
  rfl

/-- Over a ring with decidable equality, `IsEuclideanFPhi phi fPhi` is equivalent to its
conditional `if a = 0 then ... else ...` formulation. -/
theorem isEuclideanFPhi_iff_ite {R : Type*} [NonUnitalCommRing R] [DecidableEq R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R} :
    IsEuclideanFPhi phi fPhi ↔
      IsEuclideanPair phi ∧
        ∀ (a : R) (b : {x : R // x ≠ 0}),
          if a = 0 then fPhi a b = (0, 0)
          else
            a = (fPhi a b).1 * b.1 + (fPhi a b).2 ∧
              ((fPhi a b).2 = 0 ∨ ∃ hr : (fPhi a b).2 ≠ 0, phi ⟨(fPhi a b).2, hr⟩ < phi b) := by
  rw [isEuclideanFPhi_iff]
  refine and_congr_right' (forall_congr' fun a ↦ forall_congr' fun b ↦ ?_)
  split_ifs with ha
  · simp [ha]
  · simp [ha]

/-- Extraction of `IsEuclideanPair phi` from `IsEuclideanFPhi phi fPhi`. -/
theorem IsEuclideanFPhi.isEuclideanPair {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) : IsEuclideanPair phi :=
  hf.1

/-- An admissible division-remainder function maps `a = 0` to `(0, 0)`. -/
theorem IsEuclideanFPhi.apply_zero {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) (b : {x : R // x ≠ 0}) : fPhi 0 b = (0, 0) :=
  (hf.2 0 b).1 rfl

/-- Division-with-remainder identity `a = (fPhi a b).1 * b + (fPhi a b).2` for all dividends
`a : R` (including `a = 0`). -/
theorem IsEuclideanFPhi.div_add_rem {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) (a : R) (b : {x : R // x ≠ 0}) :
    a = (fPhi a b).1 * b.1 + (fPhi a b).2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hf.apply_zero b]
  · exact ((hf.2 a b).2 ha).1

/-- Remainder disjunction `(fPhi a b).2 = 0 ∨ phi((fPhi a b).2) < phi(b)` for nonzero `a`. -/
theorem IsEuclideanFPhi.rem_zero_or_lt {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0}) :
    (fPhi a b).2 = 0 ∨ ∃ hr : (fPhi a b).2 ≠ 0, phi ⟨(fPhi a b).2, hr⟩ < phi b :=
  ((hf.2 a b).2 ha).2

/-- Strict norm decrease `phi((fPhi a b).2) < phi(b)` whenever `a ≠ 0` and `(fPhi a b).2 ≠ 0`. -/
theorem IsEuclideanFPhi.rem_lt {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0})
    (hr : (fPhi a b).2 ≠ 0) : phi ⟨(fPhi a b).2, hr⟩ < phi b := by
  rcases hf.rem_zero_or_lt ha b with h0 | ⟨_, hlt⟩
  · exact absurd h0 hr
  · exact hlt

/-- Every Euclidean norm `phi` satisfying `IsEuclideanPair phi` admits an associated
division-remainder function `fPhi` satisfying `IsEuclideanFPhi phi fPhi`. -/
theorem exists_isEuclideanFPhi_of_isEuclideanPair {R : Type*} [NonUnitalCommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} (hphi : IsEuclideanPair phi) :
    ∃ fPhi : R → {x : R // x ≠ 0} → R × R, IsEuclideanFPhi phi fPhi := by
  classical
  let fPhi : R → {x : R // x ≠ 0} → R × R := fun a b ↦
    if a = 0 then (0, 0)
    else
      let hdiv := hphi.exists_div_rem a b.2
      (hdiv.choose, hdiv.choose_spec.choose)
  refine ⟨fPhi, hphi, fun a b ↦ ⟨fun ha ↦ by simp [fPhi, ha], fun ha ↦ ?_⟩⟩
  simp only [fPhi, ha, ↓reduceIte]
  exact (hphi.exists_div_rem a b.2).choose_spec.choose_spec

/-- Relational greatest common divisor predicate in a not-necessarily-commutative or unital ring:
`d : {x : R // x ≠ 0}` is a greatest common divisor of a subset `X ⊆ R` if `X` is nonempty, `d`
divides every element of `X` in the sense of `RingDivides`, and every nonzero common divisor `c` of
`X` divides `d`. -/
def IsRingGcd {R : Type*} [NonUnitalRing R] (X : Set R) (d : {x : R // x ≠ 0}) : Prop :=
  X.Nonempty ∧
    (∀ a ∈ X, RingDivides d.1 a) ∧
    ∀ c : {x : R // x ≠ 0}, (∀ a ∈ X, RingDivides c.1 a) → RingDivides c.1 d.1

/-- Definitional unfolding of `IsRingGcd`. -/
lemma isRingGcd_def {R : Type*} [NonUnitalRing R] (X : Set R) (d : {x : R // x ≠ 0}) :
    IsRingGcd X d =
      (X.Nonempty ∧
        (∀ a ∈ X, RingDivides d.1 a) ∧
        ∀ c : {x : R // x ≠ 0}, (∀ a ∈ X, RingDivides c.1 a) → RingDivides c.1 d.1) := by
  rfl

/-- Logical characterization of `IsRingGcd`. -/
@[simp, grind =]
theorem isRingGcd_iff {R : Type*} [NonUnitalRing R] {X : Set R} {d : {x : R // x ≠ 0}} :
    IsRingGcd X d ↔
      X.Nonempty ∧
        (∀ a ∈ X, RingDivides d.1 a) ∧
        ∀ c : {x : R // x ≠ 0}, (∀ a ∈ X, RingDivides c.1 a) → RingDivides c.1 d.1 := by
  rfl

/-- If `IsRingGcd X d` holds, then `X` is nonempty. -/
theorem IsRingGcd.nonempty {R : Type*} [NonUnitalRing R] {X : Set R} {d : {x : R // x ≠ 0}}
    (h : IsRingGcd X d) : X.Nonempty :=
  h.1

/-- Every greatest common divisor `d` of `X` divides every element of `X`. -/
theorem IsRingGcd.ringDivides {R : Type*} [NonUnitalRing R] {X : Set R} {d : {x : R // x ≠ 0}}
    (h : IsRingGcd X d) {a : R} (ha : a ∈ X) : RingDivides d.1 a :=
  h.2.1 a ha

/-- Every nonzero common divisor `c` of `X` divides any greatest common divisor `d` of `X`. -/
theorem IsRingGcd.greatest {R : Type*} [NonUnitalRing R] {X : Set R} {d : {x : R // x ≠ 0}}
    (h : IsRingGcd X d) (c : {x : R // x ≠ 0}) (hc : ∀ a ∈ X, RingDivides c.1 a) :
    RingDivides c.1 d.1 :=
  h.2.2 c hc

/-- Any two greatest common divisors of the same subset `X` are associates in the sense of
`RingAssociates`. -/
theorem ringAssociates_of_isRingGcd {R : Type*} [NonUnitalRing R] {X : Set R}
    {d₁ d₂ : {x : R // x ≠ 0}} (hd₁ : IsRingGcd X d₁) (hd₂ : IsRingGcd X d₂) :
    RingAssociates d₁.1 d₂.1 :=
  ringAssociates_iff.mpr
    ⟨hd₂.greatest d₁ fun _ ha ↦ hd₁.ringDivides ha,
      hd₁.greatest d₂ fun _ ha ↦ hd₂.ringDivides ha⟩

/-- Over an integral domain, any two greatest common divisors of the same subset `X` are associated
up to unit multiplication (`Associated`). -/
theorem associated_of_isRingGcd {R : Type*} [CommRing R] [IsDomain R] {X : Set R}
    {d₁ d₂ : {x : R // x ≠ 0}} (hd₁ : IsRingGcd X d₁) (hd₂ : IsRingGcd X d₂) :
    Associated d₁.1 d₂.1 :=
  (ringAssociates_iff_associated.mp (ringAssociates_of_isRingGcd hd₁ hd₂)).2

/-! ### Abstract Recursive Euclidean Greatest Common Divisor Algorithm -/

/-- Lexicographic termination measure `(phi b, if a = 0 then 0 else phi a)` in `ℕ ×ₗ ℕ` for the
abstract Euclidean greatest common divisor algorithm. -/
noncomputable def euclideanGcdMeasure {R : Type*} [Zero R] (phi : {x : R // x ≠ 0} → ℕ)
    (a : R) (b : {x : R // x ≠ 0}) : ℕ ×ₗ ℕ :=
  toLex (phi b, @dite ℕ (a = 0) (Classical.propDecidable (a = 0)) (fun _ ↦ 0)
    (fun ha ↦ phi ⟨a, ha⟩))

/-- Definitional unfolding of `euclideanGcdMeasure`. -/
lemma euclideanGcdMeasure_def {R : Type*} [Zero R] (phi : {x : R // x ≠ 0} → ℕ)
    (a : R) (b : {x : R // x ≠ 0}) :
    euclideanGcdMeasure phi a b =
      toLex (phi b, @dite ℕ (a = 0) (Classical.propDecidable (a = 0)) (fun _ ↦ 0)
        (fun ha ↦ phi ⟨a, ha⟩)) := by
  rfl

/-- Evaluation of `euclideanGcdMeasure` when `a = 0`. -/
@[simp]
theorem euclideanGcdMeasure_zero_left {R : Type*} [Zero R] (phi : {x : R // x ≠ 0} → ℕ)
    (b : {x : R // x ≠ 0}) :
    euclideanGcdMeasure phi 0 b = toLex (phi b, 0) := by
  simp [euclideanGcdMeasure]

/-- Evaluation of `euclideanGcdMeasure` when `a ≠ 0`. -/
theorem euclideanGcdMeasure_of_ne_zero {R : Type*} [Zero R] (phi : {x : R // x ≠ 0} → ℕ)
    {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0}) :
    euclideanGcdMeasure phi a b = toLex (phi b, phi ⟨a, ha⟩) := by
  simp [euclideanGcdMeasure, ha]

/-- Abstract recursive Euclidean greatest common divisor algorithm parameterized by a Euclidean
norm `phi` and an associated division-remainder function `fPhi` satisfying
`IsEuclideanFPhi phi fPhi`. -/
noncomputable def euclideanGcdAlgorithm {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) (a : R) (b : {x : R // x ≠ 0}) : {x : R // x ≠ 0} :=
  @dite _ (a = 0) (Classical.propDecidable _)
    (fun _ ↦ b)
    (fun ha ↦
      if phi b ≤ phi ⟨a, ha⟩ then
        @dite _ ((fPhi a b).2 = 0) (Classical.propDecidable _)
          (fun _ ↦ b)
          (fun hrem ↦ euclideanGcdAlgorithm phi fPhi hf b.1 ⟨(fPhi a b).2, hrem⟩)
      else
        euclideanGcdAlgorithm phi fPhi hf b.1 ⟨a, ha⟩)
termination_by euclideanGcdMeasure phi a b
decreasing_by
  · exact Prod.Lex.left _ _ (hf.rem_lt ha b hrem)
  · exact Prod.Lex.left _ _ (lt_of_not_ge ‹¬phi b ≤ phi ⟨a, ha⟩›)

/-- Base case of `euclideanGcdAlgorithm` when `a = 0`. -/
@[simp]
theorem euclideanGcdAlgorithm_zero_left {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) (b : {x : R // x ≠ 0}) :
    euclideanGcdAlgorithm phi fPhi hf 0 b = b := by
  rw [euclideanGcdAlgorithm]
  simp

/-- Exact-division termination branch of `euclideanGcdAlgorithm`: when `a ≠ 0`, `phi b ≤ phi a`,
and `(fPhi a b).2 = 0`, the algorithm returns `b`. -/
theorem euclideanGcdAlgorithm_of_ge_of_rem_eq_zero {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0})
    (hge : phi b ≤ phi ⟨a, ha⟩) (hrem : (fPhi a b).2 = 0) :
    euclideanGcdAlgorithm phi fPhi hf a b = b := by
  rw [euclideanGcdAlgorithm]
  simp [ha, hge, hrem]

/-- Remainder-step recursive equation of `euclideanGcdAlgorithm`: when `a ≠ 0`, `phi b ≤ phi a`,
and `(fPhi a b).2 ≠ 0`, the algorithm recurses on `(b, (fPhi a b).2)`. -/
theorem euclideanGcdAlgorithm_of_ge_of_rem_ne_zero {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0})
    (hge : phi b ≤ phi ⟨a, ha⟩) (hrem : (fPhi a b).2 ≠ 0) :
    euclideanGcdAlgorithm phi fPhi hf a b =
      euclideanGcdAlgorithm phi fPhi hf b.1 ⟨(fPhi a b).2, hrem⟩ := by
  rw [euclideanGcdAlgorithm]
  simp [ha, hge, hrem]

/-- Swap-step recursive equation of `euclideanGcdAlgorithm`: when `a ≠ 0` and `phi a < phi b`, the
algorithm recurses on `(b, a)`. -/
theorem euclideanGcdAlgorithm_of_lt {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) {a : R} (ha : a ≠ 0) (b : {x : R // x ≠ 0})
    (hlt : phi ⟨a, ha⟩ < phi b) :
    euclideanGcdAlgorithm phi fPhi hf a b = euclideanGcdAlgorithm phi fPhi hf b.1 ⟨a, ha⟩ := by
  have hnge : ¬phi b ≤ phi ⟨a, ha⟩ := not_le_of_gt hlt
  rw [euclideanGcdAlgorithm]
  simp [ha, hnge]

private lemma ringDivides_pair_fPhi_iff {R : Type*} [CommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) (a : R) (b : {x : R // x ≠ 0}) (d : R) :
    (∀ x ∈ {x : R | x = a ∨ x = b.1}, RingDivides d x) ↔
      (∀ x ∈ {x : R | x = (fPhi a b).2 ∨ x = b.1}, RingDivides d x) := by
  have hdiv : a = (fPhi a b).1 * b.1 + (fPhi a b).2 := hf.div_add_rem a b
  have hrem : (fPhi a b).2 = a - (fPhi a b).1 * b.1 := eq_sub_of_add_eq' hdiv.symm
  constructor
  · intro hd x hx
    rcases hx with hxr | hxb
    · rw [hxr, hrem]
      have hda : RingDivides d a := hd a (Or.inl rfl)
      have hdb : RingDivides d b.1 := hd b.1 (Or.inr rfl)
      have hdqb : RingDivides d ((fPhi a b).1 * b.1) := by
        rw [mul_comm]
        exact ringDivides_mul_right hdb (fPhi a b).1
      exact ringDivides_sub hda hdqb
    · rw [hxb]
      exact hd b.1 (Or.inr rfl)
  · intro hd x hx
    rcases hx with hxa | hxb
    · rw [hxa, hdiv]
      have hdr : RingDivides d (fPhi a b).2 := hd (fPhi a b).2 (Or.inl rfl)
      have hdb : RingDivides d b.1 := hd b.1 (Or.inr rfl)
      have hdqb : RingDivides d ((fPhi a b).1 * b.1) := by
        rw [mul_comm]
        exact ringDivides_mul_right hdb (fPhi a b).1
      exact ringDivides_add hdqb hdr
    · rw [hxb]
      exact hd b.1 (Or.inr rfl)

/-- Euclid's greatest common divisor reduction step: for any admissible division-remainder function
`fPhi` associated to `phi`, `g` is a greatest common divisor of `{a, b}` if and only if `g` is a
greatest common divisor of `{(fPhi a b).2, b}`. -/
theorem euclid_theorem {R : Type*} [CommRing R]
    {phi : {x : R // x ≠ 0} → ℕ} {fPhi : R → {x : R // x ≠ 0} → R × R}
    (hf : IsEuclideanFPhi phi fPhi) (a : R) (b g : {x : R // x ≠ 0}) :
    IsRingGcd {x : R | x = a ∨ x = b.1} g ↔
      IsRingGcd {x : R | x = (fPhi a b).2 ∨ x = b.1} g := by
  have hne₁ : {x : R | x = a ∨ x = b.1}.Nonempty := ⟨b.1, Or.inr rfl⟩
  have hne₂ : {x : R | x = (fPhi a b).2 ∨ x = b.1}.Nonempty := ⟨b.1, Or.inr rfl⟩
  rw [isRingGcd_iff, isRingGcd_iff]
  refine ⟨fun ⟨_, hg, hc⟩ ↦ ⟨hne₂, (ringDivides_pair_fPhi_iff hf a b g.1).mp hg,
      fun c hcd ↦ hc c ((ringDivides_pair_fPhi_iff hf a b c.1).mpr hcd)⟩,
    fun ⟨_, hg, hc⟩ ↦ ⟨hne₁, (ringDivides_pair_fPhi_iff hf a b g.1).mpr hg,
      fun c hcd ↦ hc c ((ringDivides_pair_fPhi_iff hf a b c.1).mp hcd)⟩⟩

private lemma isRingGcd_zero_pair {R : Type*} [CommRing R] (b : {x : R // x ≠ 0}) :
    IsRingGcd {x : R | x = 0 ∨ x = b.1} b := by
  refine ⟨⟨b.1, Or.inr rfl⟩, fun x hx ↦ ?_, fun c hc ↦ hc b.1 (Or.inr rfl)⟩
  rcases hx with rfl | rfl
  · exact ringDivides_zero_right b.2
  · exact ringDivides_self b.2

private lemma isRingGcd_pair_comm {R : Type*} [NonUnitalRing R] (a b : R)
    (g : {x : R // x ≠ 0}) :
    IsRingGcd {x : R | x = a ∨ x = b} g ↔ IsRingGcd {x : R | x = b ∨ x = a} g := by
  have hset : {x : R | x = a ∨ x = b} = {x : R | x = b ∨ x = a} := by
    ext x
    exact or_comm
  rw [hset]

/-- Correctness of the abstract recursive Euclidean algorithm: for any admissible pair `(phi, fPhi)`
satisfying `IsEuclideanFPhi phi fPhi`, any `a : R`, and any nonzero `b`,
`euclideanGcdAlgorithm phi fPhi hf a b` is a greatest common divisor of `{a, b}` in the sense of
`IsRingGcd`. -/
theorem euclidean_gcd_alg_correctness {R : Type*} [CommRing R]
    (phi : {x : R // x ≠ 0} → ℕ) (fPhi : R → {x : R // x ≠ 0} → R × R)
    (hf : IsEuclideanFPhi phi fPhi) (a : R) (b : {x : R // x ≠ 0}) :
    IsRingGcd {x : R | x = a ∨ x = b.1} (euclideanGcdAlgorithm phi fPhi hf a b) := by
  induction a, b using euclideanGcdAlgorithm.induct phi fPhi hf with
  | case1 b =>
    rw [euclideanGcdAlgorithm_zero_left]
    exact isRingGcd_zero_pair b
  | case2 a b ha hge hrem =>
    rw [euclideanGcdAlgorithm_of_ge_of_rem_eq_zero phi fPhi hf ha b hge hrem,
      euclid_theorem hf a b b, hrem]
    exact isRingGcd_zero_pair b
  | case3 a b ha hge hrem ih =>
    rw [euclideanGcdAlgorithm_of_ge_of_rem_ne_zero phi fPhi hf ha b hge hrem,
      euclid_theorem hf a b, isRingGcd_pair_comm]
    exact ih
  | case4 a b ha hnge ih =>
    have hlt : phi ⟨a, ha⟩ < phi b := lt_of_not_ge hnge
    rw [euclideanGcdAlgorithm_of_lt phi fPhi hf ha b hlt, isRingGcd_pair_comm]
    exact ih

end Papers.arxiv_2404_14920
