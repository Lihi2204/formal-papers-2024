module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/-!
# Associated Primes under Restriction of Scalars

This module formalizes Matsumura Exercise 6.7 (Proposition 6.2 of Tony J. Puthenpurakal,
*A convenient category to study asymptotic primes and related questions*, `arXiv:2401.02751`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.02751».associatedPrimes_restrictScalars_eq_image`:
  For a ring homomorphism `R →+* S` of Noetherian commutative rings and a finitely generated
  `S`-module `M`, `associatedPrimes R M = (Ideal.comap (algebraMap R S)) '' (associatedPrimes S M)`.
* `Papers.«arxiv-2401.02751».associatedPrimes_restrictScalars_finite`:
  Finiteness of `associatedPrimes R M` in the same setting.

## Source correspondence

* `main.tex`:
  * Section 6, Proposition 6.2 (`\label{ex-m}`, lines 612–616):
    `associatedPrimes_restrictScalars_eq_image`, `associatedPrimes_restrictScalars_finite`.
-/

public section

namespace Papers.arxiv_2401_02751

private lemma prod_mem_ideal_of_mem {ι S : Type*} [CommRing S] (s : Finset ι) (f : ι → S)
    (I : Ideal S) {i : ι} (hi : i ∈ s) (hfi : f i ∈ I) :
    ∏ j ∈ s, f j ∈ I := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  exact Ideal.mul_mem_right _ I hfi

private lemma isAssociatedPrime_comap_of_isAssociatedPrime {R S M : Type*}
    [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {P : Ideal S} (hP : IsAssociatedPrime P M) :
    IsAssociatedPrime (P.comap (algebraMap R S)) M := by
  rw [isAssociatedPrime_iff] at hP ⊢
  obtain ⟨hP_prime, x, hPx⟩ := hP
  refine ⟨hP_prime.comap (algebraMap R S), x, ?_⟩
  ext r
  simp only [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, hPx,
    algebraMap_smul S r x]

/-- **Matsumura Exercise 6.7 / Proposition 6.2 (`\label{ex-m}`).** Let `R →+* S` be a ring
homomorphism of Noetherian commutative rings and let `M` be an `S`-module (in particular, finitely
generated as in Proposition 6.2). Then `associatedPrimes R M` is the image of `associatedPrimes S M`
under contraction `Ideal.comap (algebraMap R S)`. -/
theorem associatedPrimes_restrictScalars_eq_image {R S M : Type*}
    [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] :
    associatedPrimes R M = (Ideal.comap (algebraMap R S)) '' (associatedPrimes S M) := by
  classical
  ext p
  simp only [Set.mem_image, AssociatedPrimes.mem_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨hp_prime, x, hpx⟩ := (isAssociatedPrime_iff).mp hp
    have hx_ne : x ≠ 0 := by
      rintro rfl
      apply hp_prime.ne_top
      rw [hpx]
      ext r
      simp
    let N : Submodule S M := Submodule.span S ({x} : Set M)
    have hN_fg : Module.Finite S N := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
    let x₀ : N := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx_ne (congr_arg Subtype.val h)
    have hN_nontriv : Nontrivial N := ⟨⟨x₀, 0, hx₀_ne⟩⟩
    have hsub_ass : associatedPrimes S N ⊆ associatedPrimes S M :=
      associatedPrimes.subset_of_injective (Submodule.subtype_injective N)
    have hp_le : ∀ P ∈ associatedPrimes S N, p ≤ P.comap (algebraMap R S) := by
      intro P hP
      obtain ⟨_, y, hPy⟩ := (isAssociatedPrime_iff).mp hP
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp y.2
      intro r hr
      have hrx : r • x = 0 := by
        have hr' : r ∈ (⊥ : Submodule R M).colon {x} := hpx ▸ hr
        simpa [Submodule.mem_colon_singleton] using hr'
      rw [Ideal.mem_comap, hPy, Submodule.mem_colon_singleton, Submodule.mem_bot]
      apply Subtype.ext
      change (algebraMap R S r) • (y : M) = 0
      rw [← hs, smul_comm, algebraMap_smul S r x, hrx, smul_zero]
    by_contra! hnot
    let ℱ : Finset (Ideal S) := (associatedPrimes.finite S N).toFinset
    have hlt : ∀ P : ℱ, ∃ a : R, a ∈ P.1.comap (algebraMap R S) ∧ a ∉ p := by
      intro P
      have hP_mem : P.1 ∈ associatedPrimes S N :=
        (associatedPrimes.finite S N).mem_toFinset.mp P.2
      have hP_M : IsAssociatedPrime P.1 M := AssociatedPrimes.mem_iff.mp (hsub_ass hP_mem)
      have hne : p ≠ P.1.comap (algebraMap R S) := fun h ↦ hnot P.1 hP_M h.symm
      exact (IsConcreteLE.lt_iff_le_and_exists.mp (lt_of_le_of_ne (hp_le P.1 hP_mem) hne)).2
    choose a ha_mem ha_not_mem using hlt
    let r₀ : R := ∏ P : ℱ, a P
    have hr₀_not_mem : r₀ ∉ p :=
      (p.primeCompl).prod_mem (fun P _ ↦ ha_not_mem P)
    let ann : Ideal S := (⊥ : Submodule S N).colon {x₀}
    have hr₀_mem_min : ∀ P ∈ ann.minimalPrimes, algebraMap R S r₀ ∈ P := by
      intro P hP
      obtain ⟨y, hPy⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hP
      have hP_ass : P ∈ associatedPrimes S N :=
        (isAssociatedPrime_iff).mpr ⟨hP.isPrime, y, hPy⟩
      have hP_fin : P ∈ ℱ := (associatedPrimes.finite S N).mem_toFinset.mpr hP_ass
      rw [map_prod]
      exact prod_mem_ideal_of_mem Finset.univ (fun Q : ℱ ↦ algebraMap R S (a Q)) P
        (Finset.mem_univ ⟨P, hP_fin⟩) (Ideal.mem_comap.mp (ha_mem ⟨P, hP_fin⟩))
    have hr₀_rad : algebraMap R S r₀ ∈ ann.radical := by
      rw [← ann.sInf_minimalPrimes, Ideal.mem_sInf]
      exact hr₀_mem_min
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr₀_rad
    have hpow_zero : (r₀ ^ k) • x = 0 := by
      have hk' : ((algebraMap R S r₀) ^ k) • x₀ = 0 := by
        simpa [ann, Submodule.mem_colon_singleton] using hk
      have hk_val := congr_arg Subtype.val hk'
      change ((algebraMap R S r₀) ^ k) • x = 0 at hk_val
      rwa [← map_pow, algebraMap_smul S (r₀ ^ k) x] at hk_val
    have hr₀_pow_mem : r₀ ^ k ∈ p := by
      rw [hpx, Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hpow_zero
    exact hr₀_not_mem (hp_prime.mem_of_pow_mem k hr₀_pow_mem)
  · rintro ⟨P, hP, rfl⟩
    exact isAssociatedPrime_comap_of_isAssociatedPrime hP

/-- **Proposition 6.2 (`\label{ex-m}`), finiteness corollary.** If `R →+* S` is a homomorphism of
Noetherian commutative rings and `M` is a finitely generated `S`-module, then `associatedPrimes R M`
is finite. -/
theorem associatedPrimes_restrictScalars_finite {R S M : Type*}
    [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] :
    (associatedPrimes R M).Finite := by
  rw [associatedPrimes_restrictScalars_eq_image (S := S)]
  exact (associatedPrimes.finite S M).image _

end Papers.arxiv_2401_02751
