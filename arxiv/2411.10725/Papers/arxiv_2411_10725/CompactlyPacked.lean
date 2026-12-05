module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice
public import Papers.arxiv_2411_10725.Defs
public import Papers.arxiv_2411_10725.PrimeAvoidance
public import Papers.arxiv_2411_10725.SemiringIdeals
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.TFAE

/-!
# Compactly Packed Semirings

This module formalizes Section 5 of Peyman Nasehpour's paper *"Covering conditions for ideals in
semirings"* (`arXiv:2411.10725`), investigating the arbitrary prime avoidance covering condition
(`IsCompactlyPacked`) for unital and commutative semirings. We establish sufficient conditions via
weak Gaussian semirings with finitely many prime ideals and principal ideal semirings, prove that
`ℕ` is not compactly packed via its unique maximal ideal `ℕ \ {1}`, prove the five-way equivalence
characterizing compactly packed commutative semirings by radicals of principal ideals, construct
proper compactly packed semiring families from bounded distributive lattices and bounded chains with
null interior multiplication, and prove the Zariski-topological principal-open separation theorem on
`TwoSidedPrimeSpectrum S`. All results are proved under standard Lean axioms.

## Main declarations

* `isCompactlyPacked_commSemiring_iff`, `IsCompactlyPacked.exists_le_of_subset_iUnion`,
  `IsCompactlyPacked.exists_le_of_subset_iUnion_commSemiring`: commutative and indexed-family
  specializations of `IsCompactlyPacked`.
* `isCompactlyPacked_of_isWeakGaussian_finite_primes`: weak Gaussian commutative semirings with
  finitely many prime ideals are compactly packed.
* `isPrincipalIdealSemiring_iff_twoSidedSpan`, `isPrincipalIdealSemiring_iff_ringoid`,
  `isCompactlyPacked_of_isPrincipalIdealSemiring`: principal ideal semirings are compactly packed.
* `mNat`, `mNat_isMaximal`, `span_natPrime_isPrime`, `span_nat_isSubtractive`,
  `span_natPrime_isPrime_and_isSubtractive`, `mNat_subset_iUnion_span_prime`,
  `not_mNat_le_span_natPrime`, `not_isCompactlyPacked_nat`: `ℕ` is not compactly packed.
* `compactlyPacked_tfae`, `isCompactlyPacked_iff_prime_eq_radical_span_singleton`,
  `isCompactlyPacked_iff_radical_eq_radical_span_singleton`: five-way equivalence characterizing
  compactly packed commutative semirings via radicals of principal ideals.
* `LatticeSemiring`, `latticeSemiring_isZeroSumFree`, `latticeSemiring_isSubtractiveSemiring`,
  `latticeSemiring_isWeakGaussian`, `latticeSemiring_isCompactlyPacked`,
  `latticeSemiring_bool_proper_compactlyPacked`: bounded distributive lattice semirings and
  concrete proper witness on `Bool`.
* `ChainNullSemiring`, `mem_prime_chainNullSemiring_iff`, `chainNullSemiring_isWeakGaussian`,
  `chainNullSemiring_isCompactlyPacked`, `chainNullSemiring_isCompactlyPacked_of_linearOrder`,
  `chainNullSemiring_fin3_proper_compactlyPacked`: bounded chain semirings with null interior
  multiplication and concrete proper witness on `Fin 3`.
* `compactlyPacked_topology`, `compactlyPacked_topology_primeSpectrum`: Zariski-topological
  principal-open separation on `TwoSidedPrimeSpectrum S` and `PrimeSpectrum S`.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`), Section 5
  (`\label{sec:compactlypackedsemirings}`, lines 615–693):
  * Definition `\label{compactlypackedsemirings}` (lines 617–624): `IsCompactlyPacked` (in
    `Defs.lean`), `isCompactlyPacked_commSemiring_iff`.
  * Example `\label{examplescompactlypacked}` (lines 626–637):
    * Part (1) (line 629): `isCompactlyPacked_of_isWeakGaussian_finite_primes`.
    * Part (2) (line 631): `isCompactlyPacked_of_isPrincipalIdealSemiring`.
    * Part (3) (line 633): `mNat`, `mNat_isMaximal`, `span_natPrime_isPrime`,
      `span_nat_isSubtractive`, `span_natPrime_isPrime_and_isSubtractive`,
      `mNat_subset_iUnion_span_prime`, `not_mNat_le_span_natPrime`,
      `not_isCompactlyPacked_nat`.
  * Theorem `\label{generalizedpal}` (lines 639–662): `compactlyPacked_tfae`.
  * Proposition `\label{examplecompactlypacked2}` (lines 668–674): `LatticeSemiring`,
    `latticeSemiring_isZeroSumFree`, `latticeSemiring_isSubtractiveSemiring`,
    `latticeSemiring_isCompactlyPacked`.
  * Proposition `\label{examplecompactlypacked3}` (lines 676–682): `ChainNullSemiring`,
    `chainNullSemiring_isWeakGaussian`, `chainNullSemiring_isCompactlyPacked`.
  * Theorem (lines 686–692): `compactlyPacked_topology`, `compactlyPacked_topology_primeSpectrum`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Commutative and indexed-family characterizations of compactly packed semirings -/

section BasicCharacterizations

/-- Over a commutative semiring `S`, `IsCompactlyPacked S` holds if and only if every ideal `I`
contained in a union of an arbitrary set `C` of prime ideals is contained in some `P ∈ C`. -/
theorem isCompactlyPacked_commSemiring_iff {S : Type*} [CommSemiring S] :
    IsCompactlyPacked S ↔
      ∀ (C : Set (Ideal S)), (∀ P ∈ C, P.IsPrime) →
        ∀ I : Ideal S, (I : Set S) ⊆ ⋃ P ∈ C, (P : Set S) → ∃ P ∈ C, I ≤ P := by
  rw [isCompactlyPacked_iff]
  constructor
  · intro h C hC I hsub
    exact h C (fun P hP ↦ Ideal.isTwoSidedPrime_iff_isPrime.mpr (hC P hP)) I inferInstance hsub
  · intro h C hC I _ hsub
    exact h C (fun P hP ↦ Ideal.isTwoSidedPrime_iff_isPrime.mp (hC P hP)) I hsub

/-- Indexed-family covering property for a compactly packed semiring `S`: if a two-sided ideal `I`
is contained in `⋃ α, P α` for an indexed family of two-sided prime ideals `P`, then `I ≤ P α` for
some index `α`. -/
theorem IsCompactlyPacked.exists_le_of_subset_iUnion {S ι : Type*} [Semiring S]
    (hcp : IsCompactlyPacked S) {P : ι → Ideal S} (hP : ∀ α : ι, (P α).IsTwoSidedPrime)
    {I : Ideal S} [I.IsTwoSided] (hsub : (I : Set S) ⊆ ⋃ α : ι, (P α : Set S)) :
    ∃ α : ι, I ≤ P α := by
  have hsub' : (I : Set S) ⊆ ⋃ Q ∈ Set.range P, (Q : Set S) := by
    intro x hx
    obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp (hsub hx)
    exact Set.mem_iUnion₂.mpr ⟨P α, ⟨α, rfl⟩, hxα⟩
  obtain ⟨Q, ⟨α, rfl⟩, hle⟩ := isCompactlyPacked_iff.mp hcp (Set.range P)
    (fun _ ⟨α, hα⟩ ↦ hα ▸ hP α) I inferInstance hsub'
  exact ⟨α, hle⟩

/-- Indexed-family covering property for a compactly packed commutative semiring `S`. -/
theorem IsCompactlyPacked.exists_le_of_subset_iUnion_commSemiring {S ι : Type*} [CommSemiring S]
    (hcp : IsCompactlyPacked S) {P : ι → Ideal S} (hP : ∀ α : ι, (P α).IsPrime)
    {I : Ideal S} (hsub : (I : Set S) ⊆ ⋃ α : ι, (P α : Set S)) :
    ∃ α : ι, I ≤ P α :=
  hcp.exists_le_of_subset_iUnion (fun α ↦ Ideal.isTwoSidedPrime_iff_isPrime.mpr (hP α)) hsub

end BasicCharacterizations

/-! ### Weak Gaussian semirings, principal ideal semirings, and the non-example `ℕ` -/

section ExamplesAndNatCounterexample

/-- Every weak Gaussian commutative semiring with finitely many prime ideals is compactly packed. -/
theorem isCompactlyPacked_of_isWeakGaussian_finite_primes {S : Type*} [CommSemiring S]
    (hwg : IsWeakGaussian S) (hfin : {P : Ideal S | P.IsPrime}.Finite) :
    IsCompactlyPacked S := by
  rw [isCompactlyPacked_commSemiring_iff]
  intro C hC I hsub
  have hCfin : C.Finite := hfin.subset hC
  have hsub' : (I : Set S) ⊆ ⋃ P ∈ hCfin.toFinset, (P : Set S) := by
    intro x hx
    obtain ⟨P, hPC, hxP⟩ := Set.mem_iUnion₂.mp (hsub hx)
    exact Set.mem_iUnion₂.mpr ⟨P, hCfin.mem_toFinset.mpr hPC, hxP⟩
  obtain ⟨P, hPs, hIP⟩ := prime_avoidance_commSemiring_of_isPrime hCfin.toFinset id
    (fun P hP ↦
      let hPC := hCfin.mem_toFinset.mp hP
      ⟨isWeakGaussian_iff.mp hwg P (hC P hPC), hC P hPC⟩) I hsub'
  exact ⟨P, hCfin.mem_toFinset.mp hPs, hIP⟩

/-- A semiring `S` is a principal ideal semiring if and only if every two-sided ideal of `S` has
the form `twoSidedSpan {x}` for some `x : S`. -/
theorem isPrincipalIdealSemiring_iff_twoSidedSpan {S : Type*} [Semiring S] :
    IsPrincipalIdealSemiring S ↔
      ∀ I : Ideal S, I.IsTwoSided → ∃ x : S, I = twoSidedSpan ({x} : Set S) := by
  rw [isPrincipalIdealSemiring_iff]
  constructor
  · intro h I hI2
    obtain ⟨x, hxI, hxle⟩ := h I hI2
    have h2 : (twoSidedSpan ({x} : Set S)).IsTwoSided := twoSidedSpan_isTwoSided {x}
    exact ⟨x, le_antisymm (hxle _ h2 (mem_twoSidedSpan_singleton_self x))
      (twoSidedSpan_singleton_le_iff.mpr hxI)⟩
  · intro h I hI2
    obtain ⟨x, rfl⟩ := h I hI2
    exact ⟨x, mem_twoSidedSpan_singleton_self x,
      fun J hJ2 hxJ ↦ @twoSidedSpan_singleton_le_iff S _ x J hJ2 |>.mpr hxJ⟩

/-- For a unital semiring `S`, `IsPrincipalIdealSemiring S` agrees with the ringoid principal-ideal
predicate `IsPrincipalIdealRingoid S`. -/
theorem isPrincipalIdealSemiring_iff_ringoid {S : Type*} [Semiring S] :
    IsPrincipalIdealSemiring S ↔ IsPrincipalIdealRingoid S := by
  rw [isPrincipalIdealSemiring_iff_twoSidedSpan, isPrincipalIdealRingoid_iff]
  constructor
  · intro h K
    obtain ⟨x, hx⟩ := h (ringoidIdealToIdeal K) (ringoidIdealToIdeal_isTwoSided K)
    refine ⟨x, RingoidIdeal.ext fun y ↦ ?_⟩
    change y ∈ (K : Set S) ↔ y ∈ (RingoidIdeal.principal x : Set S)
    rw [← coe_ringoidIdealToIdeal K, hx, twoSidedSpan_singleton_eq_ringoidPrincipal]
  · intro h I hI2
    obtain ⟨x, hx⟩ := h (idealToRingoidIdeal I)
    refine ⟨x, SetLike.ext' ?_⟩
    rw [← coe_idealToRingoidIdeal I, hx, ← twoSidedSpan_singleton_eq_ringoidPrincipal]

/-- Over a commutative semiring `S`, `IsPrincipalIdealSemiring S` holds if and only if every ideal
of `S` is generated by a single element (`Ideal.span {x}`). -/
theorem isPrincipalIdealSemiring_commSemiring_iff {S : Type*} [CommSemiring S] :
    IsPrincipalIdealSemiring S ↔ ∀ I : Ideal S, ∃ x : S, I = Ideal.span ({x} : Set S) := by
  rw [isPrincipalIdealSemiring_iff_twoSidedSpan]
  have hspan : ∀ x : S, twoSidedSpan ({x} : Set S) = Ideal.span ({x} : Set S) := fun x ↦ by
    rw [twoSidedSpan_def, Ideal.mul_top]
  constructor
  · intro h I
    obtain ⟨x, hx⟩ := h I inferInstance
    exact ⟨x, hx.trans (hspan x)⟩
  · intro h I _
    obtain ⟨x, hx⟩ := h I
    exact ⟨x, hx.trans (hspan x).symm⟩

/-- Every principal ideal semiring is compactly packed. -/
theorem isCompactlyPacked_of_isPrincipalIdealSemiring {S : Type*} [Semiring S]
    (hpir : IsPrincipalIdealSemiring S) : IsCompactlyPacked S := by
  rw [isCompactlyPacked_iff]
  intro C hC I hI2 hsub
  obtain ⟨x, hxI, hxle⟩ := isPrincipalIdealSemiring_iff.mp hpir I hI2
  obtain ⟨P, hPC, hxP⟩ := Set.mem_iUnion₂.mp (hsub hxI)
  exact ⟨P, hPC, hxle P (hC P hPC).toIsTwoSided hxP⟩

/-- The unique maximal ideal `ℕ \ {1}` of the commutative semiring `ℕ`. -/
def mNat : Ideal ℕ where
  carrier := {n : ℕ | n ≠ 1}
  zero_mem' := by decide
  add_mem' {a b} ha hb := by
    change a ≠ 1 at ha
    change b ≠ 1 at hb
    change a + b ≠ 1
    omega
  smul_mem' r {a} ha := by
    change a ≠ 1 at ha
    change r * a ≠ 1
    intro h
    exact ha (Nat.dvd_one.mp ⟨r, ((mul_comm a r).trans h).symm⟩)

/-- Carrier equation for `mNat`. -/
theorem coe_mNat : (mNat : Set ℕ) = {n : ℕ | n ≠ 1} :=
  (rfl)

/-- An element `n : ℕ` belongs to `mNat` if and only if `n ≠ 1`. -/
@[simp, grind =]
theorem mem_mNat_iff {n : ℕ} : n ∈ mNat ↔ n ≠ 1 :=
  Iff.rfl

/-- The ideal `mNat = ℕ \ {1}` is a maximal ideal of `ℕ`. -/
theorem mNat_isMaximal : mNat.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp, fun J x _ hxnot hxJ ↦ ?_⟩
  have hx1 : x = 1 := not_ne_iff.mp (mt mem_mNat_iff.mpr hxnot)
  exact hx1 ▸ hxJ

/-- For every prime number `p : ℕ`, the principal ideal `pℕ` is a prime ideal of `ℕ`. -/
theorem span_natPrime_isPrime {p : ℕ} (hp : Nat.Prime p) :
    (Ideal.span ({p} : Set ℕ)).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : ℕ) ∈ Ideal.span ({p} : Set ℕ) := htop ▸ Submodule.mem_top
    exact hp.not_dvd_one (Ideal.mem_span_singleton.mp h1)
  · simp only [Ideal.mem_span_singleton] at hab ⊢
    exact hp.dvd_mul.mp hab

/-- Every principal ideal `nℕ` of `ℕ` is subtractive. -/
theorem span_nat_isSubtractive (n : ℕ) : (Ideal.span ({n} : Set ℕ)).IsSubtractive := by
  rw [Ideal.isSubtractive_iff]
  intro x y hxy hy
  rw [Ideal.mem_span_singleton] at hxy hy ⊢
  exact (Nat.dvd_add_iff_left hy).mpr hxy

/-- For every prime number `p : ℕ`, `pℕ` is both prime and subtractive in `ℕ`. -/
theorem span_natPrime_isPrime_and_isSubtractive {p : ℕ} (hp : Nat.Prime p) :
    (Ideal.span ({p} : Set ℕ)).IsPrime ∧ (Ideal.span ({p} : Set ℕ)).IsSubtractive :=
  ⟨span_natPrime_isPrime hp, span_nat_isSubtractive p⟩

/-- The maximal ideal `mNat = ℕ \ {1}` is contained in the union `⋃_{p prime} pℕ` of all principal
prime ideals of `ℕ`. -/
theorem mNat_subset_iUnion_span_prime :
    (mNat : Set ℕ) ⊆ ⋃ p ∈ {p : ℕ | Nat.Prime p}, (Ideal.span ({p} : Set ℕ) : Set ℕ) := by
  intro n hn
  rw [SetLike.mem_coe, mem_mNat_iff] at hn
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  exact Set.mem_iUnion₂.mpr ⟨p, hp, Ideal.mem_span_singleton.mpr hpn⟩

/-- For every prime number `p : ℕ`, the maximal ideal `mNat` is not contained in `pℕ`. -/
theorem not_mNat_le_span_natPrime {p : ℕ} (hp : Nat.Prime p) :
    ¬ mNat ≤ Ideal.span ({p} : Set ℕ) := by
  intro hle
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hqm : q ∈ mNat := mem_mNat_iff.mpr hq.ne_one
  have hdvd : p ∣ q := Ideal.mem_span_singleton.mp (hle hqm)
  rcases (Nat.dvd_prime hq).mp hdvd with rfl | rfl
  · exact hp.ne_one rfl
  · omega

/-- The commutative semiring `ℕ` of non-negative integers is not compactly packed. -/
theorem not_isCompactlyPacked_nat : ¬ IsCompactlyPacked ℕ := by
  intro hcp
  let C : Set (Ideal ℕ) := {P : Ideal ℕ | ∃ p : ℕ, Nat.Prime p ∧ P = Ideal.span ({p} : Set ℕ)}
  have hCprime : ∀ P ∈ C, P.IsPrime := by
    rintro _ ⟨p, hp, rfl⟩
    exact span_natPrime_isPrime hp
  have hsub : (mNat : Set ℕ) ⊆ ⋃ P ∈ C, (P : Set ℕ) := by
    intro n hn
    obtain ⟨p, hp, hnp⟩ := Set.mem_iUnion₂.mp (mNat_subset_iUnion_span_prime hn)
    exact Set.mem_iUnion₂.mpr ⟨Ideal.span {p}, ⟨p, hp, rfl⟩, hnp⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hle⟩ := isCompactlyPacked_commSemiring_iff.mp hcp C hCprime mNat hsub
  exact not_mNat_le_span_natPrime hp hle

end ExamplesAndNatCounterexample

/-! ### Equivalent characterizations of compactly packed commutative semirings -/

section GeneralizedPAL

private theorem span_singleton_le_iff_mem {S : Type*} [Semiring S] {x : S} {I : Ideal S} :
    Ideal.span ({x} : Set S) ≤ I ↔ x ∈ I :=
  Ideal.span_le.trans Set.singleton_subset_iff

/-- Five-way characterization of compactly packed commutative semirings: for a commutative semiring
`S`, compactly packedness is equivalent to prime covering of prime ideals, and to every prime,
semiprime, or radical ideal being the radical of a principal ideal. -/
theorem compactlyPacked_tfae (S : Type*) [CommSemiring S] :
    List.TFAE
      [ IsCompactlyPacked S,
        ∀ (C : Set (Ideal S)), (∀ P ∈ C, P.IsPrime) →
          ∀ Q : Ideal S, Q.IsPrime → (Q : Set S) ⊆ ⋃ P ∈ C, (P : Set S) → ∃ P ∈ C, Q ≤ P,
        ∀ P : Ideal S, P.IsPrime → ∃ s : S, P = (Ideal.span ({s} : Set S)).radical,
        ∀ P : Ideal S, IsSemiprimeIdeal P → ∃ s : S, P = (Ideal.span ({s} : Set S)).radical,
        ∀ I : Ideal S, I.IsRadical → ∃ s : S, I = (Ideal.span ({s} : Set S)).radical ] := by
  tfae_have 1 → 2 := by
    intro hcp C hC Q _ hsub
    exact isCompactlyPacked_commSemiring_iff.mp hcp C hC Q hsub
  tfae_have 2 → 3 := by
    intro hcov Q hQ
    by_contra! hno
    have hex : ∀ x : Q, ∃ P : Ideal S, P.IsPrime ∧ (x : S) ∈ P ∧ ¬ Q ≤ P := by
      intro x
      by_contra! hall
      have hQle : Q ≤ (Ideal.span ({(x : S)} : Set S)).radical := by
        rw [Ideal.radical_eq_sInf]
        refine le_sInf ?_
        rintro P ⟨hxP, hPprime⟩
        exact hall P hPprime (span_singleton_le_iff_mem.mp hxP)
      have hleQ : (Ideal.span ({(x : S)} : Set S)).radical ≤ Q :=
        hQ.radical_le_iff.mpr (span_singleton_le_iff_mem.mpr x.2)
      exact hno (x : S) (le_antisymm hQle hleQ)
    classical
    choose P hPprime hxP hnotQP using hex
    have hsub : (Q : Set S) ⊆ ⋃ R ∈ Set.range P, (R : Set S) := fun s hs ↦
      Set.mem_iUnion₂.mpr ⟨P ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, hxP ⟨s, hs⟩⟩
    obtain ⟨_, ⟨x, rfl⟩, hle⟩ := hcov (Set.range P) (fun _ ⟨y, hy⟩ ↦ hy ▸ hPprime y) Q hQ hsub
    exact hnotQP x hle
  tfae_have 3 → 1 := by
    intro hprin
    rw [isCompactlyPacked_commSemiring_iff]
    intro C hC I hsub
    have hprime_case : ∀ Q : Ideal S, Q.IsPrime → (Q : Set S) ⊆ ⋃ P ∈ C, (P : Set S) →
        ∃ P ∈ C, Q ≤ P := by
      intro Q hQ hQsub
      obtain ⟨s, hQs⟩ := hprin Q hQ
      have hsQ : s ∈ Q := by
        rw [hQs]
        exact Ideal.le_radical (Ideal.mem_span_singleton_self s)
      obtain ⟨P, hPC, hsP⟩ := Set.mem_iUnion₂.mp (hQsub hsQ)
      refine ⟨P, hPC, ?_⟩
      rw [hQs]
      exact (hC P hPC).radical_le_iff.mpr (span_singleton_le_iff_mem.mpr hsP)
    let U : Set S := ⋃ P ∈ C, (P : Set S)
    let T : Submonoid S :=
      { carrier := Uᶜ
        one_mem' := by
          intro h1
          obtain ⟨P, hPC, h1P⟩ := Set.mem_iUnion₂.mp h1
          exact (hC P hPC).ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
        mul_mem' := by
          intro a b ha hb hab
          obtain ⟨P, hPC, habP⟩ := Set.mem_iUnion₂.mp hab
          rcases (hC P hPC).mem_or_mem habP with haP | hbP
          · exact ha (Set.mem_iUnion₂.mpr ⟨P, hPC, haP⟩)
          · exact hb (Set.mem_iUnion₂.mpr ⟨P, hPC, hbP⟩) }
    have hdisj : Disjoint (I : Set S) (T : Set S) :=
      Set.disjoint_compl_right_iff_subset.mpr hsub
    obtain ⟨Q, hIQ, hQmax, hQprime⟩ := exists_maximal_disjoint_isPrime hdisj
    have hQsub : (Q : Set S) ⊆ U := Set.disjoint_compl_right_iff_subset.mp hQmax.prop
    obtain ⟨P, hPC, hQP⟩ := hprime_case Q hQprime hQsub
    exact ⟨P, hPC, hIQ.trans hQP⟩
  tfae_have 1 → 5 := by
    intro hcp I hIrad
    let D : Set (Ideal S) := {P : Ideal S | P.IsPrime ∧ ¬ I ≤ P}
    have hnot_sub : ¬ (I : Set S) ⊆ ⋃ P ∈ D, (P : Set S) := by
      intro hsub
      obtain ⟨P, hPD, hIP⟩ :=
        isCompactlyPacked_commSemiring_iff.mp hcp D (fun _ hP ↦ hP.1) I hsub
      exact hPD.2 hIP
    obtain ⟨x, hxI, hxnot⟩ := Set.not_subset.mp hnot_sub
    refine ⟨x, ?_⟩
    rw [← hIrad.radical, Ideal.radical_eq_sInf I, Ideal.radical_eq_sInf (Ideal.span {x})]
    congr 1
    ext P
    refine ⟨fun ⟨hIP, hP⟩ ↦ ⟨span_singleton_le_iff_mem.mpr (hIP hxI), hP⟩,
      fun ⟨hxP, hP⟩ ↦ ⟨?_, hP⟩⟩
    by_contra hnotIP
    exact hxnot (Set.mem_iUnion₂.mpr ⟨P, ⟨hP, hnotIP⟩, span_singleton_le_iff_mem.mp hxP⟩)
  tfae_have 5 → 4 := by
    intro hrad P hP
    exact hrad P (isSemiprimeIdeal_iff_ne_top_and_isRadical.mp hP).2
  tfae_have 4 → 3 := by
    intro hsemi P hP
    exact hsemi P (isSemiprimeIdeal_iff_ne_top_and_isRadical.mpr ⟨hP.ne_top, hP.isRadical⟩)
  tfae_finish

/-- A commutative semiring `S` is compactly packed if and only if every prime ideal of `S` is the
radical of a principal ideal. -/
theorem isCompactlyPacked_iff_prime_eq_radical_span_singleton {S : Type*} [CommSemiring S] :
    IsCompactlyPacked S ↔
      ∀ P : Ideal S, P.IsPrime → ∃ s : S, P = (Ideal.span ({s} : Set S)).radical :=
  (compactlyPacked_tfae S).out 1 3

/-- A commutative semiring `S` is compactly packed if and only if every radical ideal of `S` is the
radical of a principal ideal. -/
theorem isCompactlyPacked_iff_radical_eq_radical_span_singleton {S : Type*} [CommSemiring S] :
    IsCompactlyPacked S ↔
      ∀ I : Ideal S, I.IsRadical → ∃ s : S, I = (Ideal.span ({s} : Set S)).radical :=
  (compactlyPacked_tfae S).out 1 5

end GeneralizedPAL

/-! ### Bounded distributive lattice semirings -/

section BoundedDistribLatticeSemiring

/-- Semiring wrapper around a bounded distributive lattice `L`, where addition is join `⊔`,
multiplication is meet `⊓`, `0` is `⊥`, and `1` is `⊤`. -/
@[ext]
structure LatticeSemiring (L : Type*) where
  /-- The underlying lattice element. -/
  val : L

/-- Wrap an element of `L` into `LatticeSemiring L`. -/
def LatticeSemiring.of {L : Type*} (x : L) : LatticeSemiring L := ⟨x⟩

/-- Unfolding lemma for `LatticeSemiring.of`. -/
theorem LatticeSemiring.of_def {L : Type*} (x : L) : LatticeSemiring.of x = ⟨x⟩ := (rfl)

/-- Underlying value of `LatticeSemiring.of x`. -/
@[simp, grind =]
theorem LatticeSemiring.val_of {L : Type*} (x : L) : (LatticeSemiring.of x).val = x := (rfl)

/-- Re-wrapping `a.val` recovers `a`. -/
@[simp, grind =]
theorem LatticeSemiring.of_val {L : Type*} (a : LatticeSemiring L) :
    LatticeSemiring.of a.val = a := (rfl)

/-- Equivalence between `LatticeSemiring L` and `L`. -/
def LatticeSemiring.equiv (L : Type*) : LatticeSemiring L ≃ L :=
  ⟨LatticeSemiring.val, LatticeSemiring.of, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Zero element `⊥` on `LatticeSemiring L`. -/
instance instZeroLatticeSemiring {L : Type*} [Bot L] : Zero (LatticeSemiring L) := ⟨⟨⊥⟩⟩

/-- Multiplicative identity `⊤` on `LatticeSemiring L`. -/
instance instOneLatticeSemiring {L : Type*} [Top L] : One (LatticeSemiring L) := ⟨⟨⊤⟩⟩

/-- Join-addition on `LatticeSemiring L`. -/
instance instAddLatticeSemiring {L : Type*} [Max L] : Add (LatticeSemiring L) :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

/-- Meet-multiplication on `LatticeSemiring L`. -/
instance instMulLatticeSemiring {L : Type*} [Min L] : Mul (LatticeSemiring L) :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

/-- The zero element of `LatticeSemiring L` has underlying value `⊥`. -/
@[simp, grind =]
theorem LatticeSemiring.val_zero {L : Type*} [Bot L] : (0 : LatticeSemiring L).val = ⊥ := (rfl)

/-- The identity element of `LatticeSemiring L` has underlying value `⊤`. -/
@[simp, grind =]
theorem LatticeSemiring.val_one {L : Type*} [Top L] : (1 : LatticeSemiring L).val = ⊤ := (rfl)

/-- Addition in `LatticeSemiring L` is join `⊔`. -/
@[simp, grind =]
theorem LatticeSemiring.val_add {L : Type*} [Max L] (a b : LatticeSemiring L) :
    (a + b).val = a.val ⊔ b.val := (rfl)

/-- Multiplication in `LatticeSemiring L` is meet `⊓`. -/
@[simp, grind =]
theorem LatticeSemiring.val_mul {L : Type*} [Min L] (a b : LatticeSemiring L) :
    (a * b).val = a.val ⊓ b.val := (rfl)

/-- Commutative semiring structure on a bounded distributive lattice `(L, ⊔, ⊓, ⊥, ⊤)`. -/
instance instCommSemiringLatticeSemiring {L : Type*} [DistribLattice L] [BoundedOrder L] :
    CommSemiring (LatticeSemiring L) where
  add_assoc a b c := LatticeSemiring.ext (sup_assoc a.val b.val c.val)
  zero_add a := LatticeSemiring.ext (bot_sup_eq a.val)
  add_zero a := LatticeSemiring.ext (sup_bot_eq a.val)
  add_comm a b := LatticeSemiring.ext (sup_comm a.val b.val)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  mul_assoc a b c := LatticeSemiring.ext (inf_assoc a.val b.val c.val)
  one_mul a := LatticeSemiring.ext (top_inf_eq a.val)
  mul_one a := LatticeSemiring.ext (inf_top_eq a.val)
  zero_mul a := LatticeSemiring.ext (bot_inf_eq a.val)
  mul_zero a := LatticeSemiring.ext (inf_bot_eq a.val)
  left_distrib a b c := LatticeSemiring.ext (inf_sup_left a.val b.val c.val)
  right_distrib a b c := LatticeSemiring.ext (inf_sup_right a.val b.val c.val)
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm a b := LatticeSemiring.ext (inf_comm a.val b.val)

/-- Every bounded distributive lattice semiring is zerosumfree (`a + b = 0 → a = 0 ∧ b = 0`). -/
instance instIsZeroSumFreeLatticeSemiring {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsZeroSumFree (LatticeSemiring L) :=
  IsZeroSumFree.of_comm fun {a b} hab ↦ by
    have hsup : a.val ⊔ b.val = ⊥ := congrArg LatticeSemiring.val hab
    exact LatticeSemiring.ext (sup_eq_bot_iff.mp hsup).1

/-- Every bounded distributive lattice semiring is zerosumfree (`IsZeroSumFree`). -/
theorem latticeSemiring_isZeroSumFree {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsZeroSumFree (LatticeSemiring L) :=
  inferInstance

/-- Every ideal of a bounded distributive lattice semiring is subtractive: if `x + y ∈ I`, then
`x = x * (x + y) ∈ I` by the absorption law `x ⊓ (x + y) = x`. -/
theorem latticeSemiring_isSubtractiveSemiring {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsSubtractiveSemiring (LatticeSemiring L) := by
  rw [isSubtractiveSemiring_iff]
  intro I _
  rw [Ideal.isSubtractive_iff]
  intro x y hxy _
  have habs : x * (x + y) = x := LatticeSemiring.ext inf_sup_self
  exact habs ▸ I.mul_mem_left x hxy

/-- Every bounded distributive lattice semiring is weak Gaussian. -/
theorem latticeSemiring_isWeakGaussian {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsWeakGaussian (LatticeSemiring L) := by
  rw [isWeakGaussian_iff]
  intro P _
  exact isSubtractiveSemiring_iff.mp latticeSemiring_isSubtractiveSemiring P inferInstance

/-- Every bounded distributive lattice with finitely many prime ideals is a compactly packed
semiring. -/
theorem latticeSemiring_isCompactlyPacked {L : Type*} [DistribLattice L] [BoundedOrder L]
    (hfin : {P : Ideal (LatticeSemiring L) | P.IsPrime}.Finite) :
    IsCompactlyPacked (LatticeSemiring L) :=
  isCompactlyPacked_of_isWeakGaussian_finite_primes latticeSemiring_isWeakGaussian hfin

/-- Every finite bounded distributive lattice is a compactly packed semiring. -/
theorem latticeSemiring_isCompactlyPacked_of_finite {L : Type*} [DistribLattice L]
    [BoundedOrder L] [Finite L] : IsCompactlyPacked (LatticeSemiring L) := by
  have hfinS : Finite (LatticeSemiring L) := Finite.of_equiv L (LatticeSemiring.equiv L).symm
  have hfinIdeal : Finite (Ideal (LatticeSemiring L)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  exact latticeSemiring_isCompactlyPacked (Set.toFinite _)

/-- Concrete witness: `LatticeSemiring Bool` is a nontrivial, proper (non-ring) compactly packed
commutative semiring (`1` admits no additive inverse). -/
theorem latticeSemiring_bool_proper_compactlyPacked :
    Nontrivial (LatticeSemiring Bool) ∧
      (∀ b : LatticeSemiring Bool, (1 : LatticeSemiring Bool) + b ≠ 0) ∧
      IsCompactlyPacked (LatticeSemiring Bool) := by
  refine ⟨⟨0, 1, fun h ↦ Bool.noConfusion (congrArg LatticeSemiring.val h)⟩, fun b hb ↦ ?_,
    latticeSemiring_isCompactlyPacked_of_finite⟩
  have h1 := (IsZeroSumFree.eq_zero_of_add_eq_zero (M := LatticeSemiring Bool) hb).1
  exact Bool.noConfusion (congrArg LatticeSemiring.val h1)

end BoundedDistribLatticeSemiring

/-! ### Bounded chains with null interior multiplication -/

section ChainNullSemiringSection

/-- Semiring wrapper around a bounded chain `(T, ≤, ⊥, ⊤)`, where addition is `⊔` (`max`) and
multiplication is `0` (`⊥`) except when one of the factors is `1` (`⊤`), in which case `1` acts as
multiplicative identity. -/
@[ext]
structure ChainNullSemiring (T : Type*) where
  /-- The underlying chain element. -/
  val : T

/-- Wrap an element of `T` into `ChainNullSemiring T`. -/
def ChainNullSemiring.of {T : Type*} (x : T) : ChainNullSemiring T := ⟨x⟩

/-- Unfolding lemma for `ChainNullSemiring.of`. -/
theorem ChainNullSemiring.of_def {T : Type*} (x : T) : ChainNullSemiring.of x = ⟨x⟩ := (rfl)

/-- Underlying value of `ChainNullSemiring.of x`. -/
@[simp, grind =]
theorem ChainNullSemiring.val_of {T : Type*} (x : T) : (ChainNullSemiring.of x).val = x := (rfl)

/-- Re-wrapping `a.val` recovers `a`. -/
@[simp, grind =]
theorem ChainNullSemiring.of_val {T : Type*} (a : ChainNullSemiring T) :
    ChainNullSemiring.of a.val = a := (rfl)

/-- Equivalence between `ChainNullSemiring T` and `T`. -/
def ChainNullSemiring.equiv (T : Type*) : ChainNullSemiring T ≃ T :=
  ⟨ChainNullSemiring.val, ChainNullSemiring.of, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Zero element `⊥` on `ChainNullSemiring T`. -/
instance instZeroChainNullSemiring {T : Type*} [Bot T] : Zero (ChainNullSemiring T) := ⟨⟨⊥⟩⟩

/-- Multiplicative identity `⊤` on `ChainNullSemiring T`. -/
instance instOneChainNullSemiring {T : Type*} [Top T] : One (ChainNullSemiring T) := ⟨⟨⊤⟩⟩

/-- Join-addition on `ChainNullSemiring T`. -/
instance instAddChainNullSemiring {T : Type*} [Max T] : Add (ChainNullSemiring T) :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

/-- Null-interior multiplication on `ChainNullSemiring T`. -/
noncomputable instance instMulChainNullSemiring {T : Type*} [LinearOrder T] [BoundedOrder T] :
    Mul (ChainNullSemiring T) where
  mul a b :=
    @ite _ (a.val = ⊤) (Classical.propDecidable _) b
      (@ite _ (b.val = ⊤) (Classical.propDecidable _) a ⟨⊥⟩)

/-- The zero element of `ChainNullSemiring T` has underlying value `⊥`. -/
@[simp, grind =]
theorem ChainNullSemiring.val_zero {T : Type*} [Bot T] : (0 : ChainNullSemiring T).val = ⊥ := (rfl)

/-- The identity element of `ChainNullSemiring T` has underlying value `⊤`. -/
@[simp, grind =]
theorem ChainNullSemiring.val_one {T : Type*} [Top T] : (1 : ChainNullSemiring T).val = ⊤ := (rfl)

/-- Addition in `ChainNullSemiring T` is `⊔`. -/
@[simp, grind =]
theorem ChainNullSemiring.val_add {T : Type*} [Max T] (a b : ChainNullSemiring T) :
    (a + b).val = a.val ⊔ b.val := (rfl)

/-- Multiplication formula in `ChainNullSemiring T`. -/
theorem ChainNullSemiring.val_mul {T : Type*} [LinearOrder T] [BoundedOrder T]
    [DecidableEq T] (a b : ChainNullSemiring T) :
    (a * b).val = if a.val = ⊤ then b.val else if b.val = ⊤ then a.val else ⊥ := by
  change (@ite _ (a.val = ⊤) (Classical.propDecidable _) b
      (@ite _ (b.val = ⊤) (Classical.propDecidable _) a ⟨⊥⟩)).val = _
  by_cases ha : a.val = ⊤ <;> by_cases hb : b.val = ⊤ <;> simp [ha, hb]

private theorem sup_eq_top_iff_linearOrder {T : Type*} [LinearOrder T] [BoundedOrder T]
    {a b : T} : a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_total a b with hab | hba
    · exact Or.inr ((sup_eq_right.mpr hab).symm.trans h)
    · exact Or.inl ((sup_eq_left.mpr hba).symm.trans h)
  · rintro (rfl | rfl)
    · exact top_sup_eq _
    · exact sup_top_eq _

private theorem mul_comm_chainNull {T : Type*} [LinearOrder T] [BoundedOrder T]
    (a b : ChainNullSemiring T) : a * b = b * a := by
  classical
  ext; rw [ChainNullSemiring.val_mul, ChainNullSemiring.val_mul]
  by_cases ha : a.val = ⊤ <;> by_cases hb : b.val = ⊤ <;> simp [ha, hb]

private theorem one_mul_chainNull {T : Type*} [LinearOrder T] [BoundedOrder T]
    (a : ChainNullSemiring T) : 1 * a = a := by
  classical
  ext; simp [ChainNullSemiring.val_mul]

private theorem zero_mul_chainNull {T : Type*} [LinearOrder T] [BoundedOrder T]
    (a : ChainNullSemiring T) : 0 * a = 0 := by
  classical
  ext; rw [ChainNullSemiring.val_mul]
  by_cases hbot : (⊥ : T) = ⊤
  · have ha_top : a.val = ⊤ := le_antisymm le_top (hbot ▸ (bot_le : ⊥ ≤ a.val))
    simp [hbot, ha_top]
  · by_cases ha : a.val = ⊤ <;> simp [hbot, ha]

private theorem left_distrib_chainNull {T : Type*} [LinearOrder T] [BoundedOrder T]
    (a b c : ChainNullSemiring T) : a * (b + c) = a * b + a * c := by
  classical
  ext
  by_cases ha : a.val = ⊤
  · simp [ChainNullSemiring.val_mul, ha]
  · by_cases hb : b.val = ⊤ <;> by_cases hc : c.val = ⊤
    · simp [ChainNullSemiring.val_mul, ha, hb, hc]
    · simp [ChainNullSemiring.val_mul, ha, hb, hc]
    · simp [ChainNullSemiring.val_mul, ha, hb, hc]
    · have hbc : b.val ⊔ c.val ≠ ⊤ :=
        mt sup_eq_top_iff_linearOrder.mp (by push Not; exact ⟨hb, hc⟩)
      simp [ChainNullSemiring.val_mul, ha, hb, hc, hbc]

/-- Commutative semiring structure on a bounded chain `T` with `a + b = a ⊔ b`, `0 = ⊥`, `1 = ⊤`,
and `a * b = 0` whenever `a ≠ 1` and `b ≠ 1`. -/
noncomputable instance instCommSemiringChainNullSemiring {T : Type*} [LinearOrder T]
    [BoundedOrder T] : CommSemiring (ChainNullSemiring T) where
  add_assoc a b c := by exact ChainNullSemiring.ext (sup_assoc a.val b.val c.val)
  zero_add a := by exact ChainNullSemiring.ext (bot_sup_eq a.val)
  add_zero a := by exact ChainNullSemiring.ext (sup_bot_eq a.val)
  add_comm a b := by exact ChainNullSemiring.ext (sup_comm a.val b.val)
  nsmul := nsmulRec
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  mul_comm a b := by exact mul_comm_chainNull a b
  one_mul a := by exact one_mul_chainNull a
  mul_one a := by exact (mul_comm_chainNull a 1).trans (one_mul_chainNull a)
  zero_mul a := by exact zero_mul_chainNull a
  mul_zero a := by exact (mul_comm_chainNull a 0).trans (zero_mul_chainNull a)
  mul_assoc a b c := by
    classical
    by_cases ha : a.val = ⊤
    · rw [(ChainNullSemiring.ext ha : a = 1), one_mul_chainNull, one_mul_chainNull]
    · by_cases hb : b.val = ⊤
      · rw [(ChainNullSemiring.ext hb : b = 1), mul_comm_chainNull a 1, one_mul_chainNull,
          one_mul_chainNull]
      · by_cases hc : c.val = ⊤
        · rw [(ChainNullSemiring.ext hc : c = 1), mul_comm_chainNull (a * b) 1, one_mul_chainNull,
            mul_comm_chainNull b 1, one_mul_chainNull]
        · have hab0 : a * b = 0 := by ext; simp [ChainNullSemiring.val_mul, ha, hb]
          have hbc0 : b * c = 0 := by ext; simp [ChainNullSemiring.val_mul, hb, hc]
          rw [hab0, hbc0, zero_mul_chainNull, mul_comm_chainNull a 0, zero_mul_chainNull]
  left_distrib a b c := by exact left_distrib_chainNull a b c
  right_distrib a b c := by
    rw [mul_comm_chainNull (a + b) c, left_distrib_chainNull,
      mul_comm_chainNull c a, mul_comm_chainNull c b]
  npow := npowRec
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl

/-- If `a.val ≠ ⊤` and `b.val ≠ ⊤`, their product in `ChainNullSemiring T` is `0`. -/
theorem ChainNullSemiring.mul_eq_zero_of_ne_top {T : Type*} [LinearOrder T] [BoundedOrder T]
    {a b : ChainNullSemiring T} (ha : a.val ≠ ⊤) (hb : b.val ≠ ⊤) : a * b = 0 := by
  classical
  ext; simp [ChainNullSemiring.val_mul, ha, hb]

/-- Every prime ideal of `ChainNullSemiring T` consists precisely of the non-top elements
`{x | x.val ≠ ⊤}`: if `x.val ≠ ⊤`, then `x * x = 0 ∈ P`, so primality forces `x ∈ P`. -/
theorem mem_prime_chainNullSemiring_iff {T : Type*} [LinearOrder T] [BoundedOrder T]
    {P : Ideal (ChainNullSemiring T)} (hP : P.IsPrime) {x : ChainNullSemiring T} :
    x ∈ P ↔ x.val ≠ ⊤ := by
  refine ⟨fun hx htop ↦ hP.ne_top ((Ideal.eq_top_iff_one P).mpr
    ((ChainNullSemiring.ext htop : x = 1) ▸ hx)), fun hxne ↦ ?_⟩
  have hsq : x * x ∈ P := (ChainNullSemiring.mul_eq_zero_of_ne_top hxne hxne).symm ▸ P.zero_mem
  exact (hP.mem_or_mem hsq).elim id id

/-- Every bounded chain with null interior multiplication is a weak Gaussian semiring: each of its
prime ideals has carrier `{x | x.val ≠ ⊤}` and is therefore subtractive. -/
theorem chainNullSemiring_isWeakGaussian {T : Type*} [LinearOrder T] [BoundedOrder T] :
    IsWeakGaussian (ChainNullSemiring T) := by
  rw [isWeakGaussian_iff]
  intro P hP
  rw [Ideal.isSubtractive_iff]
  intro x y hxy _
  rw [mem_prime_chainNullSemiring_iff hP] at hxy ⊢
  exact fun hxtop ↦ hxy (by rw [ChainNullSemiring.val_add, hxtop, top_sup_eq])

/-- `ChainNullSemiring T` has at most one prime ideal. -/
theorem chainNullSemiring_primes_subsingleton {T : Type*} [LinearOrder T] [BoundedOrder T] :
    {P : Ideal (ChainNullSemiring T) | P.IsPrime}.Subsingleton := fun _ hP _ hQ ↦
  Ideal.ext fun _ ↦ (mem_prime_chainNullSemiring_iff hP).trans
    (mem_prime_chainNullSemiring_iff hQ).symm

/-- Every finite bounded chain with `⊔` as addition and null interior multiplication is a compactly
packed semiring. -/
theorem chainNullSemiring_isCompactlyPacked {T : Type*} [LinearOrder T] [BoundedOrder T]
    [Finite T] : IsCompactlyPacked (ChainNullSemiring T) := by
  have hfinS : Finite (ChainNullSemiring T) :=
    Finite.of_equiv T (ChainNullSemiring.equiv T).symm
  have hfinIdeal : Finite (Ideal (ChainNullSemiring T)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  exact isCompactlyPacked_of_isWeakGaussian_finite_primes
    chainNullSemiring_isWeakGaussian (Set.toFinite _)

/-- Unconditional strengthening: for any bounded linear order `T` (not necessarily finite),
`ChainNullSemiring T` has at most one prime ideal and is therefore compactly packed. -/
theorem chainNullSemiring_isCompactlyPacked_of_linearOrder {T : Type*} [LinearOrder T]
    [BoundedOrder T] : IsCompactlyPacked (ChainNullSemiring T) :=
  isCompactlyPacked_of_isWeakGaussian_finite_primes
    chainNullSemiring_isWeakGaussian chainNullSemiring_primes_subsingleton.finite

/-- Concrete witness: `ChainNullSemiring (Fin 3)` is a nontrivial, proper (non-ring) compactly
packed commutative semiring with a non-idempotent interior element (`1 * 1 = 0` in `Fin 3`). -/
theorem chainNullSemiring_fin3_proper_compactlyPacked :
    Nontrivial (ChainNullSemiring (Fin 3)) ∧
      (∀ b : ChainNullSemiring (Fin 3), (1 : ChainNullSemiring (Fin 3)) + b ≠ 0) ∧
      (ChainNullSemiring.of (1 : Fin 3) * ChainNullSemiring.of (1 : Fin 3) = 0) ∧
      IsCompactlyPacked (ChainNullSemiring (Fin 3)) := by
  refine ⟨⟨0, 1, fun h ↦ by have hv : (0 : Fin 3) = 2 := congrArg ChainNullSemiring.val h; omega⟩,
    fun b hb ↦ ?_, ChainNullSemiring.mul_eq_zero_of_ne_top (by decide) (by decide),
    chainNullSemiring_isCompactlyPacked⟩
  have hv : (2 : Fin 3) ⊔ b.val = 0 := congrArg ChainNullSemiring.val hb
  have hle : (2 : Fin 3) ≤ 0 := hv ▸ le_sup_left
  omega

end ChainNullSemiringSection

/-! ### Topological interpretation on the prime spectrum -/

section CompactlyPackedTopology

/-- Topological interpretation of compactly packed semirings: in the Zariski topology on
`TwoSidedPrimeSpectrum S`, if an arbitrary subset `Y` of points is contained in an open set `U`,
then `Y` is contained in a principal open subset `principalOpen x ⊆ U`. -/
theorem compactlyPacked_topology {S : Type*} [Semiring S] (hcp : IsCompactlyPacked S)
    (Y : Set (TwoSidedPrimeSpectrum S)) {U : Set (TwoSidedPrimeSpectrum S)}
    (hU : IsOpen U) (hYU : Y ⊆ U) :
    ∃ x : S, Y ⊆ principalOpen x ∧ principalOpen x ⊆ U := by
  obtain ⟨I, hI2, hUc⟩ := TwoSidedPrimeSpectrum.isOpen_iff.mp hU
  let C : Set (Ideal S) := {Q : Ideal S | ∃ P ∈ Y, Q = P.asIdeal}
  have hnot_sub : ¬ (I : Set S) ⊆ ⋃ Q ∈ C, (Q : Set S) := by
    intro hsub
    obtain ⟨_, ⟨P, hPY, rfl⟩, hIP⟩ := isCompactlyPacked_iff.mp hcp C
      (fun _ ⟨P, _, hQP⟩ ↦ hQP ▸ P.isTwoSidedPrime) I hI2 hsub
    have hPUc : P ∈ Uᶜ := hUc ▸ TwoSidedPrimeSpectrum.mem_zeroLocus_iff.mpr hIP
    exact hPUc (hYU hPY)
  obtain ⟨x, hxI, hxnot⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x, fun P hPY ↦ mem_principalOpen_iff.mpr fun hxP ↦
      hxnot (Set.mem_iUnion₂.mpr ⟨P.asIdeal, ⟨P, hPY, rfl⟩, hxP⟩), fun Q hQ ↦ ?_⟩
  by_contra hQU
  have hQUc : Q ∈ TwoSidedPrimeSpectrum.zeroLocus (I : Set S) := hUc ▸ hQU
  exact mem_principalOpen_iff.mp hQ (TwoSidedPrimeSpectrum.mem_zeroLocus_iff.mp hQUc hxI)

/-- Commutative `PrimeSpectrum` specialization: for a compactly packed commutative semiring `S`,
any subset `Y ⊆ PrimeSpectrum S` contained in an open set `U` is contained in a basic open subset
`PrimeSpectrum.basicOpen x ⊆ U`. -/
theorem compactlyPacked_topology_primeSpectrum {S : Type*} [CommSemiring S]
    (hcp : IsCompactlyPacked S) (Y : Set (PrimeSpectrum S)) {U : Set (PrimeSpectrum S)}
    (hU : IsOpen U) (hYU : Y ⊆ U) :
    ∃ x : S, Y ⊆ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum S)) ∧
      (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum S)) ⊆ U := by
  let e := TwoSidedPrimeSpectrum.homeomorphPrimeSpectrum S
  have hU' : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hYU' : e ⁻¹' Y ⊆ e ⁻¹' U := Set.preimage_mono hYU
  obtain ⟨x, hYx, hxU⟩ := compactlyPacked_topology hcp (e ⁻¹' Y) hU' hYU'
  refine ⟨x, fun P hPY ↦ ?_, fun P hPx ↦ ?_⟩
  · have hmem : e.symm P ∈ principalOpen x := hYx (by simpa [e] using hPY)
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    simpa [e, mem_principalOpen_iff] using hmem
  · rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hPx
    have hmem : e.symm P ∈ principalOpen x := by simpa [e, mem_principalOpen_iff] using hPx
    simpa [e] using hxU hmem

end CompactlyPackedTopology

end Papers.arxiv_2411_10725
