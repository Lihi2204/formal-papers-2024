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

public import Papers.arxiv_2411_10725.CompactlyPacked
public import Papers.arxiv_2411_10725.Defs
public import Papers.arxiv_2411_10725.McCoyMonoid
public import Papers.arxiv_2411_10725.ZeroDivisors

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Zero-Divisors of Monoid Semimodules over Compactly Packed Semirings

This file formalizes the final two main theorems of Section 6 (`\label{sec:zerodivisors}`,
lines 806–829) of Peyman Nasehpour's paper *"Covering conditions for ideals in semirings"*
(`arXiv:2411.10725`), computing the set of zero-divisors of a monoid semimodule `M[G]` over a
compactly packed commutative semiring `S`, together with a concrete intended-domain witness on a
finite chain semiring.

## Main declarations

* `zeroDivisors_monoidSemimodule_of_propertyA`: if `S` is a compactly packed commutative semiring,
  `M` is an `S`-semimodule with Property (A) and `Z(M) = ⋃ α, P α` for prime ideals `P α`, and `G`
  is a cancellative torsion-free commutative monoid, then `Z(M[G]) = ⋃ α, P α[G]`.
* `zeroDivisors_monoidSemimodule_of_isNoetherianRing`: if `S` is a compactly packed Noetherian
  commutative semiring, `M` is an `S`-semimodule, and `G` is a cancellative torsion-free
  commutative monoid, then `Z(M[G]) = ⋃ P ∈ Ass(M), P[G]`.
* `monoidSemimodule_chainNull_fin3_witness`: joint intended-domain non-vacuity witness instantiating
  both theorems on the proper compactly packed Noetherian semiring `ChainNullSemiring (Fin 3)` and
  the cancellative torsion-free commutative monoid `Multiplicative ℕ`.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`, Section 6):
  * Theorem `\label{zerodivisorsmonoidsemimodule1}` (lines 808–816):
    `zeroDivisors_monoidSemimodule_of_propertyA`.
  * Theorem `\label{zerodivisorsmonoidsemimodule2}` (lines 818–828):
    `zeroDivisors_monoidSemimodule_of_isNoetherianRing`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2411_10725

/-- Zero-divisors of a monoid semimodule `M[G]` over a compactly packed commutative semiring `S`
when `M` satisfies Property (A) and `Z(M) = ⋃ α, P α` for a family of prime ideals `P α`. -/
theorem zeroDivisors_monoidSemimodule_of_propertyA {S M G ι : Type*} [CommSemiring S]
    [AddCommMonoid M] [Module S M] [CancelCommMonoid G] [IsMulTorsionFree G]
    (hcp : IsCompactlyPacked S) (hA : HasPropertyA S M) (P : ι → Ideal S)
    (hP : ∀ α : ι, (P α).IsPrime) (hZ : zeroDivisors S M = ⋃ α : ι, (P α : Set S)) :
    zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G) =
      ⋃ α : ι, (idealExtension (P α) G : Set (MonoidAlgebra S G)) := by
  ext f
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hf
    obtain ⟨b, hb0, hcb⟩ := mccoy_monoidSemimodule_content hf
    have hsub : (content f : Set S) ⊆ ⋃ α : ι, (P α : Set S) := by
      rw [← hZ]
      intro s hs
      exact mem_zeroDivisors_iff.mpr ⟨b, hb0, hcb s hs⟩
    obtain ⟨α, hα⟩ := hcp.exists_le_of_subset_iUnion_commSemiring hP hsub
    exact ⟨α, mem_idealExtension_iff_content_le.mpr hα⟩
  · rintro ⟨α, hfα⟩
    have hle : content f ≤ P α := mem_idealExtension_iff_content_le.mp hfα
    have hsub : (content f : Set S) ⊆ zeroDivisors S M := by
      rw [hZ]
      exact fun s hs ↦ Set.mem_iUnion.mpr ⟨α, hle hs⟩
    obtain ⟨b, hb0, hcb⟩ := (hasPropertyA_iff.mp hA) (content f) (content_fg f) hsub
    exact mem_zeroDivisors_monoidSemimodule_iff_content.mpr ⟨b, hb0, hcb⟩

/-- Zero-divisors of a monoid semimodule `M[G]` over a compactly packed Noetherian commutative
semiring `S` for any `S`-semimodule `M` and cancellative torsion-free commutative monoid `G`. -/
theorem zeroDivisors_monoidSemimodule_of_isNoetherianRing {S M G : Type*} [CommSemiring S]
    [IsNoetherianRing S] [AddCommMonoid M] [Module S M] [CancelCommMonoid G]
    [IsMulTorsionFree G] (hcp : IsCompactlyPacked S) :
    zeroDivisors (MonoidAlgebra S G) (MonoidSemimodule M G) =
      ⋃ P ∈ classicalAss S M, (idealExtension P G : Set (MonoidAlgebra S G)) := by
  have hZ : zeroDivisors S M = ⋃ P ∈ classicalAss S M, (P : Set S) :=
    zeroDivisors_eq_biUnion_classicalAss_of_isNoetherianRing
  ext f
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · intro hf
    obtain ⟨b, hb0, hcb⟩ := mccoy_monoidSemimodule_content hf
    have hsub : (content f : Set S) ⊆ ⋃ P ∈ classicalAss S M, (P : Set S) := by
      rw [← hZ]
      intro s hs
      exact mem_zeroDivisors_iff.mpr ⟨b, hb0, hcb s hs⟩
    obtain ⟨P, hPass, hle⟩ := (isCompactlyPacked_commSemiring_iff.mp hcp) (classicalAss S M)
      (fun Q hQ ↦ (mem_classicalAss_iff.mp hQ).1) (content f) hsub
    exact ⟨P, hPass, mem_idealExtension_iff_content_le.mpr hle⟩
  · rintro ⟨P, hPass, hfP⟩
    obtain ⟨b, hb0, hPb⟩ := exists_ne_zero_colon_eq_of_mem_classicalAss hPass
    have hle : content f ≤ P := mem_idealExtension_iff_content_le.mp hfP
    refine mem_zeroDivisors_monoidSemimodule_iff_content.mpr ⟨b, hb0, fun s hs ↦ ?_⟩
    have hsP : s ∈ P := hle hs
    rw [hPb, Submodule.mem_colon_singleton, Submodule.mem_bot] at hsP
    exact hsP

/-- Joint non-vacuity witness instantiating the hypotheses of both monoid-semimodule zero-divisor
theorems on the proper compactly packed Noetherian commutative semiring `ChainNullSemiring (Fin 3)`
and the cancellative torsion-free commutative monoid `Multiplicative ℕ`. -/
theorem monoidSemimodule_chainNull_fin3_witness :
    IsCompactlyPacked (ChainNullSemiring (Fin 3)) ∧
      IsNoetherianRing (ChainNullSemiring (Fin 3)) ∧
      HasPropertyA (ChainNullSemiring (Fin 3)) (ChainNullSemiring (Fin 3)) ∧
      (∃ P : Ideal (ChainNullSemiring (Fin 3)),
        P ∈ classicalAss (ChainNullSemiring (Fin 3)) (ChainNullSemiring (Fin 3)) ∧
        zeroDivisors (MonoidAlgebra (ChainNullSemiring (Fin 3)) (Multiplicative ℕ))
          (MonoidSemimodule (ChainNullSemiring (Fin 3)) (Multiplicative ℕ)) =
          (idealExtension P (Multiplicative ℕ) :
            Set (MonoidAlgebra (ChainNullSemiring (Fin 3)) (Multiplicative ℕ)))) := by
  let S := ChainNullSemiring (Fin 3)
  have hfinS : Finite S := Finite.of_equiv (Fin 3) (ChainNullSemiring.equiv (Fin 3)).symm
  have hcp : IsCompactlyPacked S := chainNullSemiring_isCompactlyPacked
  have hnoeth : IsNoetherianRing S := by
    refine ⟨fun I ↦ ?_⟩
    classical
    refine ⟨(Set.toFinite (I : Set S)).toFinset, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      simpa using hx
    · intro x hx
      exact Submodule.subset_span (by simpa using hx)
  have hacc : AccOnMAnnihilators S S := accOnMAnnihilators_of_isNoetherianRing S S
  have hdcc : DccOnMAnnihilators S S := dccOnAnnihilators_of_accOnAnnihilators hacc
  have hA : HasPropertyA S S := hasPropertyA_of_acc_dcc hacc hdcc
  have h1ne : (ChainNullSemiring.of (1 : Fin 3) : S) ≠ 0 := by
    intro h
    have hv : (1 : Fin 3) = ⊥ := by
      simpa [ChainNullSemiring.val_of, ChainNullSemiring.val_zero] using
        congrArg ChainNullSemiring.val h
    exact absurd hv (by decide)
  have h1mul : ∀ s : S, s.val ≠ ⊤ → s * ChainNullSemiring.of (1 : Fin 3) = 0 := by
    intro s hs
    have h1top : (1 : Fin 3) ≠ ⊤ := by decide
    apply ChainNullSemiring.ext
    rw [ChainNullSemiring.val_mul, ChainNullSemiring.val_of, ChainNullSemiring.val_zero]
    simp [hs, h1top]
  let P : Ideal S := Submodule.colon (⊥ : Submodule S S) {ChainNullSemiring.of (1 : Fin 3)}
  have hPmem : ∀ s : S, s ∈ P ↔ s.val ≠ ⊤ := by
    intro s
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    constructor
    · intro hs htop
      have hs1 : s = 1 := ChainNullSemiring.ext (htop.trans ChainNullSemiring.val_one.symm)
      rw [hs1, one_mul] at hs
      exact h1ne hs
    · exact h1mul s
  have hPprime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1P : (1 : S) ∈ P := htop ▸ Submodule.mem_top
      exact (hPmem 1).mp h1P ChainNullSemiring.val_one
    · intro a b hab
      by_contra hnot
      push Not at hnot
      have ha : a.val = ⊤ := not_not.mp ((hPmem a).not.mp hnot.1)
      have hb : b.val = ⊤ := not_not.mp ((hPmem b).not.mp hnot.2)
      have ha1 : a = 1 := ChainNullSemiring.ext (ha.trans ChainNullSemiring.val_one.symm)
      have hb1 : b = 1 := ChainNullSemiring.ext (hb.trans ChainNullSemiring.val_one.symm)
      rw [ha1, hb1, mul_one] at hab
      exact (hPmem 1).mp hab ChainNullSemiring.val_one
  have hPass : P ∈ classicalAss S S :=
    mem_classicalAss_iff.mpr ⟨hPprime, ChainNullSemiring.of (1 : Fin 3), rfl⟩
  have hZ : zeroDivisors S S = (P : Set S) := by
    ext s
    rw [mem_zeroDivisors_iff, SetLike.mem_coe, hPmem]
    constructor
    · rintro ⟨m, hm0, hsm⟩ htop
      have hs1 : s = 1 := ChainNullSemiring.ext (htop.trans ChainNullSemiring.val_one.symm)
      rw [hs1, one_smul] at hsm
      exact hm0 hsm
    · intro hs
      exact ⟨ChainNullSemiring.of (1 : Fin 3), h1ne, h1mul s hs⟩
  have hmon := zeroDivisors_monoidSemimodule_of_propertyA (G := Multiplicative ℕ) hcp hA
    (fun _ : Unit ↦ P) (fun _ ↦ hPprime) (by rw [Set.iUnion_const]; exact hZ)
  refine ⟨hcp, hnoeth, hA, P, hPass, ?_⟩
  rw [Set.iUnion_const] at hmon
  exact hmon

end Papers.arxiv_2411_10725
