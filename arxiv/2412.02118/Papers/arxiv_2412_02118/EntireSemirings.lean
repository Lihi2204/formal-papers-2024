module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.ContinuousMap.T0Sierpinski

/-!
# Entire Semirings, Information Algebras, and Zariski Spectra

Formalization of Sections 0 and 1 of Behzadipour, Koppelaar, and Nasehpour,
*Algebraic properties of Indigenous semirings* (`arXiv:2412.02118`).

## Main declarations

* `Papers.arxiv_2412_02118.IsInformationAlgebra`: predicate expressing that a semiring is both
  entire (`NoZeroDivisors`) and zero-sum-free (`IsZeroSumFree`).
* `Papers.arxiv_2412_02118.zariskiTopology_homeomorph_sierpinski`: the Zariski topology of an
  entire commutative semiring with a unique nonzero prime ideal is homeomorphic to the
  Sierpiński space.
* `Papers.arxiv_2412_02118.isInformationAlgebra_nat` and
  `Papers.arxiv_2412_02118.isInformationAlgebra_minTropical_withTop_real`: classical examples of
  information algebras ($\mathbb{N}_0$ and the min-plus semiring).
* `Papers.arxiv_2412_02118.IsLocalization.noZeroDivisors_of_zero_notMem`,
  `Papers.arxiv_2412_02118.IsLocalization.isInformationAlgebra`, and
  `Papers.arxiv_2412_02118.isInformationAlgebra_localization`: localizing an entire semiring or
  an information algebra at a multiplicatively closed subset avoiding $0$ preserves the property.
* `Papers.arxiv_2412_02118.ideal_isOrderedRing`,
  `Papers.arxiv_2412_02118.ideal_isZeroSumFree`, `Papers.arxiv_2412_02118.ideal_add_self`, and
  `Papers.arxiv_2412_02118.isInformationAlgebra_ideal_iff`: ideal semiring properties and the
  equivalence characterizing when $\mathrm{Id}(S)$ is an information algebra.

## Source correspondence

* Section 0 (`\section{Introduction}`): `IsInformationAlgebra` (built on `NoZeroDivisors` and
  `IsZeroSumFree`).
* Section 1:
  `zariskiTopology_homeomorph_sierpinski`.
* Section 1:
  `isInformationAlgebra_nat`, `isInformationAlgebra_minTropical_withTop_real`.
* Section 1:
  `IsLocalization.noZeroDivisors_of_zero_notMem`, `IsLocalization.isInformationAlgebra`,
  `isInformationAlgebra_localization`.
* Section 1:
  `ideal_isOrderedRing`, `ideal_isZeroSumFree`, `ideal_add_self`, `isInformationAlgebra_ideal_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

open Topology

/-! ### Information algebras -/

/-- A semiring is an *information algebra* if it is both entire (`NoZeroDivisors`) and
zero-sum-free (`IsZeroSumFree`). -/
def IsInformationAlgebra (S : Type*) [Semiring S] : Prop :=
  NoZeroDivisors S ∧ IsZeroSumFree S

lemma isInformationAlgebra_def {S : Type*} [Semiring S] :
    IsInformationAlgebra S = (NoZeroDivisors S ∧ IsZeroSumFree S) :=
  (rfl)

@[simp]
lemma isInformationAlgebra_iff {S : Type*} [Semiring S] :
    IsInformationAlgebra S ↔ NoZeroDivisors S ∧ IsZeroSumFree S :=
  Iff.rfl

lemma IsInformationAlgebra.noZeroDivisors {S : Type*} [Semiring S]
    (h : IsInformationAlgebra S) : NoZeroDivisors S :=
  h.1

lemma IsInformationAlgebra.isZeroSumFree {S : Type*} [Semiring S]
    (h : IsInformationAlgebra S) : IsZeroSumFree S :=
  h.2

/-- The canonical two-element Boolean semifield $\mathbb{B} = \{0, 1\}$ is an information
algebra. -/
theorem isInformationAlgebra_boolSemifield : IsInformationAlgebra BoolSemifield :=
  ⟨inferInstance, inferInstance⟩

/-! ### Zariski topology of an entire semiring with one nonzero prime ideal -/

private lemma bot_isPrime_of_noZeroDivisors {S : Type*} [CommSemiring S] [Nontrivial S]
    [NoZeroDivisors S] : (⊥ : Ideal S).IsPrime where
  ne_top' := bot_ne_top
  mem_or_mem' {x y} hxy := by
    rw [Ideal.mem_bot, mul_eq_zero] at hxy
    exact hxy.imp Ideal.mem_bot.mpr Ideal.mem_bot.mpr

/-- In an entire commutative semiring with a unique nonzero prime ideal $\mathfrak{m}$, the
Zariski closed set $V(I)$ of any nonzero proper ideal $I$ is the singleton $\{\mathfrak{m}\}$. -/
theorem zeroLocus_eq_singleton_of_unique_nonzero_prime {S : Type*} [CommSemiring S]
    {𝔪 : Ideal S} (h𝔪 : 𝔪.IsPrime)
    (huniq : ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → P = 𝔪)
    {I : Ideal S} (hI_ne : I ≠ ⊥) (hI_top : I ≠ ⊤) :
    PrimeSpectrum.zeroLocus (I : Set S) = {⟨𝔪, h𝔪⟩} := by
  have hle : I ≤ 𝔪 := by
    obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_top
    have hM_ne : M ≠ ⊥ := fun h ↦ hI_ne (le_bot_iff.mp (h ▸ hIM))
    exact huniq M hM_max.isPrime hM_ne ▸ hIM
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
  constructor
  · intro hp
    have hp_ne : p.asIdeal ≠ ⊥ := fun h ↦ hI_ne (le_bot_iff.mp (h ▸ hp))
    exact PrimeSpectrum.ext (huniq p.asIdeal p.isPrime hp_ne)
  · rintro rfl
    exact hle

/-- The Zariski topology of an entire commutative semiring with exactly one nonzero prime ideal
is homeomorphic to the Sierpiński space `Prop`. -/
theorem zariskiTopology_homeomorph_sierpinski {S : Type*} [CommSemiring S]
    [NoZeroDivisors S] (hP : ∃! P : Ideal S, P.IsPrime ∧ P ≠ ⊥) :
    Nonempty (PrimeSpectrum S ≃ₜ Prop) := by
  classical
  obtain ⟨𝔪, ⟨h𝔪_prime, h𝔪_ne⟩, h𝔪_uniq⟩ := hP
  have hNontriv : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 ↦ h𝔪_prime.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one, ← h01]
    exact 𝔪.zero_mem
  have hbot_prime : (⊥ : Ideal S).IsPrime := bot_isPrime_of_noZeroDivisors
  let p₀ : PrimeSpectrum S := ⟨⊥, hbot_prime⟩
  let p₁ : PrimeSpectrum S := ⟨𝔪, h𝔪_prime⟩
  have hp_ne : p₀ ≠ p₁ := fun h ↦ h𝔪_ne (congrArg PrimeSpectrum.asIdeal h).symm
  have hp_cases : ∀ x : PrimeSpectrum S, x = p₀ ∨ x = p₁ := by
    intro x
    by_cases hx : x.asIdeal = ⊥
    · left; exact PrimeSpectrum.ext hx
    · right; exact PrimeSpectrum.ext (h𝔪_uniq x.asIdeal ⟨x.isPrime, hx⟩)
  have h_open_p₀ : IsOpen ({p₀} : Set (PrimeSpectrum S)) := by
    have hcomp : ({p₀} : Set (PrimeSpectrum S))ᶜ = PrimeSpectrum.zeroLocus (𝔪 : Set S) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe]
      rcases hp_cases x with rfl | rfl
      · refine ⟨fun h ↦ (h rfl).elim, fun h ↦ ?_⟩
        exact (h𝔪_ne (le_bot_iff.mp h)).elim
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hp_ne.symm⟩
    rw [← isClosed_compl_iff, hcomp]
    exact PrimeSpectrum.isClosed_zeroLocus _
  have h_not_open_p₁ : ¬ IsOpen ({p₁} : Set (PrimeSpectrum S)) := by
    intro hopen
    rw [← isClosed_compl_iff, PrimeSpectrum.isClosed_iff_zeroLocus] at hopen
    obtain ⟨s, hs⟩ := hopen
    have hp₀_mem : p₀ ∈ PrimeSpectrum.zeroLocus s := by
      rw [← hs]; simp [hp_ne]
    have hp₁_mem : p₁ ∈ PrimeSpectrum.zeroLocus s := by
      rw [PrimeSpectrum.mem_zeroLocus] at hp₀_mem ⊢
      exact hp₀_mem.trans (SetLike.coe_subset_coe.mpr bot_le)
    rw [← hs] at hp₁_mem
    simp at hp₁_mem
  let toProp : PrimeSpectrum S → Prop := fun x ↦ x = p₀
  let ofProp : Prop → PrimeSpectrum S := fun b ↦ if b then p₀ else p₁
  have h_left : Function.LeftInverse ofProp toProp := by
    intro x
    rcases hp_cases x with rfl | rfl
    · simp [toProp, ofProp]
    · simp [toProp, ofProp, hp_ne.symm]
  have h_right : Function.RightInverse ofProp toProp := by
    intro b
    by_cases hb : b
    · have hbt : b = True := eq_true hb
      subst hbt; simp [toProp, ofProp]
    · have hbf : b = False := eq_false hb
      subst hbf; simp [toProp, ofProp, hp_ne.symm]
  refine ⟨⟨⟨toProp, ofProp, h_left, h_right⟩, ?_, ?_⟩⟩
  · rw [continuous_Prop]
    change IsOpen {x : PrimeSpectrum S | x = p₀}
    simpa only [Set.ofPred_eq_eq_singleton] using h_open_p₀
  · rw [continuous_def]
    intro U hU
    by_cases h0 : p₀ ∈ U <;> by_cases h1 : p₁ ∈ U
    · have huniv : U = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        rcases hp_cases x with rfl | rfl <;> assumption
      subst huniv; simp
    · have hU_eq : U = {p₀} := by
        ext x
        rcases hp_cases x with rfl | rfl <;> simp [h0, h1, hp_ne.symm]
      subst hU_eq
      have hpre : ofProp ⁻¹' {p₀} = {True} := by
        ext b
        by_cases hb : b
        · have hbt : b = True := eq_true hb
          subst hbt; simp [ofProp]
        · have hbf : b = False := eq_false hb
          subst hbf; simp [ofProp, hp_ne.symm]
      rw [hpre]
      exact isOpen_singleton_true
    · have hU_eq : U = {p₁} := by
        ext x
        rcases hp_cases x with rfl | rfl <;> simp [h0, h1, hp_ne]
      subst hU_eq
      exact (h_not_open_p₁ hU).elim
    · have hemp : U = ∅ := by
        ext x
        rcases hp_cases x with rfl | rfl <;> simp [h0, h1]
      subst hemp; simp

/-! ### Classical examples of information algebras -/

/-- The semiring of natural numbers $\mathbb{N}_0$ is an information algebra. -/
theorem isInformationAlgebra_nat : IsInformationAlgebra ℕ :=
  ⟨inferInstance, inferInstance⟩

/-- The min-plus semiring $(\mathbb{R} \cup \{+\infty\}, \min, +)$ is an information algebra. -/
theorem isInformationAlgebra_minTropical_withTop_real :
    IsInformationAlgebra (MinTropical (WithTop ℝ)) := by
  refine ⟨inferInstance, ?_⟩
  refine IsZeroSumFree.of_add_idem (fun x ↦ ?_)
  exact IdempotentSemiring.add_self x

/-! ### Localization of entire semirings and information algebras -/

/-- If $S$ is an entire commutative semiring and $U \subseteq S \setminus \{0\}$ is a
multiplicatively closed subset, then any localization $U^{-1}S$ is entire. -/
theorem IsLocalization.noZeroDivisors_of_zero_notMem {S : Type*} [CommSemiring S]
    [NoZeroDivisors S] (U : Submonoid S) (hU : (0 : S) ∉ U) (S' : Type*) [CommSemiring S']
    [Algebra S S'] [IsLocalization U S'] : NoZeroDivisors S' where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    obtain ⟨⟨a, u⟩, hxu⟩ := IsLocalization.surj U x
    obtain ⟨⟨b, v⟩, hyv⟩ := IsLocalization.surj U y
    have hmul : algebraMap S S' (a * b) = 0 := by
      calc
        algebraMap S S' (a * b) = algebraMap S S' a * algebraMap S S' b := map_mul _ _ _
        _ = (x * algebraMap S S' u) * (y * algebraMap S S' v) := by rw [hxu, hyv]
        _ = (x * y) * (algebraMap S S' u * algebraMap S S' v) := by ring
        _ = 0 := by rw [hxy, zero_mul]
    rw [← map_zero (algebraMap S S')] at hmul
    obtain ⟨c, hc⟩ := IsLocalization.eq_iff_exists U S' |>.mp hmul
    rw [mul_zero] at hc
    have hc0 : (c : S) ≠ 0 := fun h ↦ hU (h ▸ c.2)
    rcases mul_eq_zero.mp hc with h | hab
    · exact (hc0 h).elim
    · rcases mul_eq_zero.mp hab with ha | hb
      · left
        have hxu0 : x * algebraMap S S' u = 0 := by rw [hxu, ha, map_zero]
        exact (IsLocalization.map_units S' u).mul_left_eq_zero.mp hxu0
      · right
        have hyv0 : y * algebraMap S S' v = 0 := by rw [hyv, hb, map_zero]
        exact (IsLocalization.map_units S' v).mul_left_eq_zero.mp hyv0

/-- If $S$ is an information algebra and $U \subseteq S \setminus \{0\}$ is a multiplicatively
closed subset, then any localization $U^{-1}S$ is an information algebra. -/
theorem IsLocalization.isInformationAlgebra {S : Type*} [CommSemiring S]
    (hS : IsInformationAlgebra S) (U : Submonoid S) (hU : (0 : S) ∉ U)
    (S' : Type*) [CommSemiring S'] [Algebra S S'] [IsLocalization U S'] :
    IsInformationAlgebra S' := by
  have _ : NoZeroDivisors S := hS.noZeroDivisors
  have _ : IsZeroSumFree S := hS.isZeroSumFree
  refine ⟨IsLocalization.noZeroDivisors_of_zero_notMem U hU S', ?_⟩
  refine IsZeroSumFree.of_comm fun {x y} hxy ↦ ?_
  obtain ⟨⟨a, u⟩, hxu⟩ := IsLocalization.surj U x
  obtain ⟨⟨b, v⟩, hyv⟩ := IsLocalization.surj U y
  have hsum : algebraMap S S' (v * a + u * b) = 0 := by
    calc
      algebraMap S S' (v * a + u * b)
          = algebraMap S S' v * algebraMap S S' a + algebraMap S S' u * algebraMap S S' b := by
            simp only [map_add, map_mul]
      _ = algebraMap S S' v * (x * algebraMap S S' u) +
            algebraMap S S' u * (y * algebraMap S S' v) := by rw [hxu, hyv]
      _ = (x + y) * (algebraMap S S' u * algebraMap S S' v) := by ring
      _ = 0 := by rw [hxy, zero_mul]
  rw [← map_zero (algebraMap S S')] at hsum
  obtain ⟨c, hc⟩ := IsLocalization.eq_iff_exists U S' |>.mp hsum
  rw [mul_zero] at hc
  have hc0 : (c : S) ≠ 0 := fun h ↦ hU (h ▸ c.2)
  have hvanish : (v : S) * a + (u : S) * b = 0 :=
    (mul_eq_zero.mp hc).resolve_left hc0
  have hva : (v : S) * a = 0 := IsZeroSumFree.eq_zero_of_add_eq_zero_left hvanish
  have hv0 : (v : S) ≠ 0 := fun h ↦ hU (h ▸ v.2)
  have ha0 : a = 0 := (mul_eq_zero.mp hva).resolve_left hv0
  have hxu0 : x * algebraMap S S' u = 0 := by rw [hxu, ha0, map_zero]
  exact (IsLocalization.map_units S' u).mul_left_eq_zero.mp hxu0

/-- For a multiplicatively closed subset $U \subseteq S \setminus \{0\}$ of an information
algebra $S$, the canonical localization `Localization U` is an information algebra. -/
theorem isInformationAlgebra_localization {S : Type*} [CommSemiring S]
    (hS : IsInformationAlgebra S) (U : Submonoid S) (hU : (0 : S) ∉ U) :
    IsInformationAlgebra (Localization U) :=
  IsLocalization.isInformationAlgebra hS U hU (Localization U)

/-! ### The ideal semiring $\mathrm{Id}(S)$ -/

/-- For any commutative semiring $S$, the semiring $\mathrm{Id}(S)$ of ideals ordered by
inclusion is a partially ordered semiring. -/
theorem ideal_isOrderedRing (S : Type*) [CommSemiring S] : IsOrderedRing (Ideal S) where
  add_le_add_left _ _ h c := sup_le_sup_right h c
  zero_le_one := bot_le
  mul_le_mul_of_nonneg_left _ _ _ _ hbc := Ideal.mul_mono_right hbc
  mul_le_mul_of_nonneg_right _ _ _ _ hbc := Ideal.mul_mono_left hbc

/-- For any commutative semiring $S$, the semiring $\mathrm{Id}(S)$ of ideals is
zero-sum-free. -/
theorem ideal_isZeroSumFree (S : Type*) [CommSemiring S] : IsZeroSumFree (Ideal S) :=
  IsZeroSumFree.of_add_idem (fun I ↦ add_idem I)

/-- Addition of ideals in a commutative semiring is idempotent. -/
theorem ideal_add_self {S : Type*} [CommSemiring S] (I : Ideal S) : I + I = I :=
  add_idem I

/-- The ideal semiring $\mathrm{Id}(S)$ of a commutative semiring $S$ is an information algebra if
and only if $S$ is entire. -/
theorem isInformationAlgebra_ideal_iff (S : Type*) [CommSemiring S] :
    IsInformationAlgebra (Ideal S) ↔ NoZeroDivisors S := by
  refine ⟨fun hI ↦ ⟨fun {a b} hab ↦ ?_⟩, fun hS ↦ ⟨⟨fun {I J} hIJ ↦ ?_⟩, ideal_isZeroSumFree S⟩⟩
  · have hspan : Ideal.span ({a} : Set S) * Ideal.span ({b} : Set S) = ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton, hab, Ideal.span_singleton_eq_bot]
    rcases hI.noZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hspan with ha | hb
    · left; exact Ideal.span_singleton_eq_bot.mp ha
    · right; exact Ideal.span_singleton_eq_bot.mp hb
  · by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      rw [Ideal.zero_eq_bot, eq_bot_iff]
      intro b hb
      obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
      have hab : a * b ∈ I * J := Ideal.mul_mem_mul haI hb
      rw [hIJ, Ideal.zero_eq_bot, Ideal.mem_bot] at hab
      rw [Ideal.mem_bot]
      exact (mul_eq_zero.mp hab).resolve_left ha0

end Papers.arxiv_2412_02118
