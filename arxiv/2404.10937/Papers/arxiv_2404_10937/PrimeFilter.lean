module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bernardoni, "A Universal Property
   of the Spectrum of a Ring and the Semiring of its Ideals", arXiv:2404.10937,
   https://arxiv.org/abs/2404.10937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Order.Irreducible
public import Mathlib.Order.PrimeIdeal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prime
public import Papers.arxiv_2404_10937.SemiringValuation

import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical

/-!
# Prime Elements and Filters of Idempotent Semirings

This module formalizes the second half of Section 4 ("Prime Elements and Filters of Idempotent
Semirings", lines 844–893) of William Bernardoni, *"A Universal Property of the Spectrum of a Ring
and the Semiring of its Ideals"* (`arXiv:2404.10937v1`), under standard Lean axioms: prime
elements (`IsSemiringPrimeElem`), Krull's prime ideal characterizations on `(TwoSidedIdeal R)ᵒᵈ` and
`(Ideal R)ᵒᵈ`, semiring filters (`IsSemiringFilter`, `IsProperFilter`, `IsPrimeFilter`,
`IsRadicalFilter`, `principalFilter`, `IsPrincipalFilter`, `IsMaximalFilter`), principal
prime/maximal/radical filter theorems, coframe/distributive-lattice compatibility (`SupPrime`,
`Order.IsPFilter`, `Order.PFilter.IsPrime`), semiring isomorphism invariance, and `ℤ`/`𝔹` witnesses.

## Main declarations

* `IsSemiringPrimeElem`, `isSemiringPrimeElem_iff`, `IsWeakSemiringPrimeElem`,
  `isWeakSemiringPrimeElem_top_int`, `isSemiringPrimeElem_twoSidedIdeal_iff`,
  `isSemiringPrimeElem_ideal_iff`, `IsSemiringPrimeElem.le_of_le_pow`
* `IsSemiringFilter`, `add_mem_of_isSemiringFilter`, `isSemiringFilter_iff_zero_and_add_mem`,
  `isSemiringFilter_sInter`, `IsProperFilter`, `IsPrimeFilter`, `mem_of_pow_mem_of_isPrimeFilter`,
  `IsRadicalFilter`, `principalFilter`, `isSemiringFilter_principalFilter`, `IsPrincipalFilter`,
  `IsMaximalFilter`, `isPrimeFilter_principalFilter_iff`
* `isSemiringPrimeElem_coframeSemiring_iff`, `isPrimeFilter_coframeSemiring_iff`,
  `isPrimeFilter_coframeSemiring_iff_pfilter_isPrime`,
  `ideal_isRadical_iff_isRadicalFilter_principal`,
  `twoSidedIdeal_isSemiprime_iff_isRadicalFilter_principal`
* `ringEquiv_isSemiringPrimeElem_iff`, `ringEquiv_image_isSemiringFilter_iff`,
  `ringEquiv_image_isPrimeFilter_iff`, `ringEquiv_image_isRadicalFilter_iff`,
  `ringEquiv_image_isPrincipalFilter_iff`, `ringEquiv_image_isMaximalFilter_iff`

## Source correspondence

* `template.tex` (Section 4, lines 844–893):
  * Definition 4.24 (lines 846–850): `IsSemiringPrimeElem`, `IsWeakSemiringPrimeElem`.
  * Proposition 4.25 (`\label{thm:KrullsDef}`, lines 852–855):
    `isSemiringPrimeElem_twoSidedIdeal_iff`, `isSemiringPrimeElem_ideal_iff`.
  * Definition 4.26 & remarks (lines 857–877): `IsSemiringFilter`, `add_mem_of_isSemiringFilter`,
    `isSemiringFilter_iff_zero_and_add_mem`, `IsProperFilter`, `IsPrimeFilter`, `IsRadicalFilter`,
    `principalFilter`, `IsPrincipalFilter`, `IsMaximalFilter`,
    `isSemiringPrimeElem_coframeSemiring_iff`, `isPrimeFilter_coframeSemiring_iff_pfilter_isPrime`.
  * Proposition 4.27 (`\label{thm:PrincipalPrimeisPrime}`, lines 878–880):
    `isPrimeFilter_principalFilter_iff`.
  * Proposition 4.28 (lines 882–890): `ideal_isRadical_iff_isRadicalFilter_principal`,
    `twoSidedIdeal_isSemiprime_iff_isRadicalFilter_principal`.
  * Invariance remark (line 892): `ringEquiv_isSemiringPrimeElem_iff`,
    `ringEquiv_image_principalFilter`, `ringEquiv_image_isSemiringFilter_iff`,
    `ringEquiv_image_isProperFilter_iff`, `ringEquiv_image_isPrimeFilter_iff`,
    `ringEquiv_image_isRadicalFilter_iff`, `ringEquiv_image_isPrincipalFilter_iff`,
    `ringEquiv_image_isMaximalFilter_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10937

/-! ### 1. Prime elements of Baker semirings and Krull's characterization -/

/-- An element `p` of an ordered semiring `Γ` is a *prime element* if `¬ (p ≤ 1)` and
`p ≤ a * b → p ≤ a ∨ p ≤ b` for all `a, b : Γ`. -/
def IsSemiringPrimeElem {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    (p : Γ) : Prop :=
  ¬ (p ≤ 1) ∧ ∀ ⦃a b : Γ⦄, p ≤ a * b → p ≤ a ∨ p ≤ b

/-- Unfolding characterization of `IsSemiringPrimeElem`. -/
@[grind =]
theorem isSemiringPrimeElem_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    {p : Γ} :
    IsSemiringPrimeElem p ↔ ¬ (p ≤ 1) ∧ ∀ ⦃a b : Γ⦄, p ≤ a * b → p ≤ a ∨ p ≤ b := Iff.rfl

/-- The multiplicative identity `1` of an ordered semiring is never a prime element. -/
@[simp]
theorem not_isSemiringPrimeElem_one {Γ : Type*} [Semiring Γ] [PartialOrder Γ] :
    ¬ IsSemiringPrimeElem (1 : Γ) := fun h ↦ h.1 le_rfl

/-- If `p` is a prime element of an ordered semiring and `p ≤ a ^ n` for any `n : ℕ` (including
`n = 0`), then `p ≤ a`. -/
theorem IsSemiringPrimeElem.le_of_le_pow {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    {p a : Γ} (hp : IsSemiringPrimeElem p) : ∀ {n : ℕ}, p ≤ a ^ n → p ≤ a
  | 0, h => False.elim (hp.1 (by simpa only [pow_zero] using h))
  | n + 1, h => by
    rw [pow_succ] at h; exact (hp.2 h).elim (fun hpow ↦ hp.le_of_le_pow hpow) id

/-- When `1 ≤ a` and `n ≠ 0`, a prime element `p` satisfies `p ≤ a ^ n` if and only if `p ≤ a`. -/
theorem IsSemiringPrimeElem.le_pow_iff_of_one_le {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {p a : Γ} (hp : IsSemiringPrimeElem p) (ha : 1 ≤ a) {n : ℕ}
    (hn : n ≠ 0) : p ≤ a ^ n ↔ p ≤ a := by
  refine ⟨hp.le_of_le_pow, fun hpa ↦ hpa.trans ?_⟩
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ k =>
    clear hn; induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      exact ih.trans (by simpa only [mul_one] using
        IsBakerSemiring.mul_le_mul_left' ha (a ^ (m + 1)))

/-- Literal unguarded multiplicatively prime predicate `∀ a b, p ≤ a * b → p ≤ a ∨ p ≤ b`, omitting
the non-unit condition `¬ (p ≤ 1)`. -/
def IsWeakSemiringPrimeElem {Γ : Type*} [Semiring Γ] [PartialOrder Γ] (p : Γ) : Prop :=
  ∀ ⦃a b : Γ⦄, p ≤ a * b → p ≤ a ∨ p ≤ b

/-- Unfolding characterization of `IsWeakSemiringPrimeElem`. -/
@[grind =]
theorem isWeakSemiringPrimeElem_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] {p : Γ} :
    IsWeakSemiringPrimeElem p ↔ ∀ ⦃a b : Γ⦄, p ≤ a * b → p ≤ a ∨ p ≤ b := Iff.rfl

/-- Concrete witness on `R = ℤ` that `OrderDual.toDual (⊤ : Ideal ℤ)` satisfies the unguarded
predicate `IsWeakSemiringPrimeElem` even though `(⊤ : Ideal ℤ)` is not a prime ideal. -/
theorem isWeakSemiringPrimeElem_top_int :
    IsWeakSemiringPrimeElem (OrderDual.toDual (⊤ : Ideal ℤ)) ∧ ¬ (⊤ : Ideal ℤ).IsPrime :=
  ⟨fun a _ _ ↦ Or.inl (le_top : OrderDual.ofDual a ≤ ⊤), fun h ↦ h.ne_top rfl⟩

/-- **Krull's prime ideal characterization (noncommutative version)**: for any associative unital
ring `R` and two-sided ideal `J : TwoSidedIdeal R`, `OrderDual.toDual J` is a prime element of the
Baker ideal semiring `(TwoSidedIdeal R)ᵒᵈ` if and only if `J` is a prime two-sided ideal. -/
theorem isSemiringPrimeElem_twoSidedIdeal_iff {R : Type*} [Ring R] (J : TwoSidedIdeal R) :
    IsSemiringPrimeElem (OrderDual.toDual J) ↔ J.IsPrime := by
  rw [isSemiringPrimeElem_iff, TwoSidedIdeal.isPrime_iff]
  have h1 : (OrderDual.toDual J ≤ (1 : (TwoSidedIdeal R)ᵒᵈ)) ↔ J = ⊤ := by
    change (⊤ : TwoSidedIdeal R) ≤ J ↔ J = ⊤; exact top_le_iff
  refine and_congr h1.not ⟨fun h I K hIK ↦ h (a := OrderDual.toDual I)
    (b := OrderDual.toDual K) hIK, fun h a b hab ↦ ?_⟩
  induction a using OrderDual.rec with | toDual I =>
    induction b using OrderDual.rec with | toDual K => exact h hab

/-- **Krull's prime ideal characterization (commutative version)**: for any commutative ring `R`
and ideal `J : Ideal R`, `OrderDual.toDual J` is a prime element of the Baker ideal semiring
`(Ideal R)ᵒᵈ` if and only if `J` is a prime ideal. -/
theorem isSemiringPrimeElem_ideal_iff {R : Type*} [CommRing R] (J : Ideal R) :
    IsSemiringPrimeElem (OrderDual.toDual J) ↔ J.IsPrime := by
  rw [isSemiringPrimeElem_iff]
  have h1 : (OrderDual.toDual J ≤ (1 : (Ideal R)ᵒᵈ)) ↔ J = ⊤ := by
    change (1 : Ideal R) ≤ J ↔ J = ⊤; rw [Ideal.one_eq_top, top_le_iff]
  refine ⟨fun ⟨hne, hmul⟩ ↦ ?_, fun hJ ↦ ⟨h1.not.mpr hJ.ne_top, fun a b hab ↦ ?_⟩⟩
  · rw [Ideal.isPrime_iff]
    refine ⟨h1.not.mp hne, fun {x y} hxy ↦ ?_⟩
    have hspan : Ideal.span ({x} : Set R) * Ideal.span {y} ≤ J := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]; exact hxy
    rcases hmul (a := OrderDual.toDual (Ideal.span {x}))
        (b := OrderDual.toDual (Ideal.span {y})) hspan with hx | hy
    · exact Or.inl ((Ideal.span_singleton_le_iff_mem J).mp hx)
    · exact Or.inr ((Ideal.span_singleton_le_iff_mem J).mp hy)
  · induction a using OrderDual.rec with | toDual A =>
      induction b using OrderDual.rec with | toDual B => exact hJ.mul_le.mp hab

/-! ### 2. Semiring filters: proper, prime, radical, principal, and maximal -/

/-- A subset `F ⊆ Γ` of a Baker semiring `Γ` is a *filter* if it is nonempty, upward closed, and
downward directed. -/
structure IsSemiringFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (F : Set Γ) : Prop where
  /-- A semiring filter is nonempty. -/
  nonempty : F.Nonempty
  /-- A semiring filter is upward closed: `x ∈ F` and `x ≤ y` imply `y ∈ F`. -/
  upper : ∀ ⦃x y : Γ⦄, x ∈ F → x ≤ y → y ∈ F
  /-- A semiring filter is downward directed: any `x, y ∈ F` admit `z ∈ F` below both. -/
  directed : ∀ ⦃x y : Γ⦄, x ∈ F → y ∈ F → ∃ z ∈ F, z ≤ x ∧ z ≤ y

/-- Unfolding characterization of `IsSemiringFilter`. -/
@[grind =]
theorem isSemiringFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} :
    IsSemiringFilter F ↔
      F.Nonempty ∧ (∀ ⦃x y : Γ⦄, x ∈ F → x ≤ y → y ∈ F) ∧
        ∀ ⦃x y : Γ⦄, x ∈ F → y ∈ F → ∃ z ∈ F, z ≤ x ∧ z ≤ y :=
  ⟨fun h ↦ ⟨h.nonempty, h.upper, h.directed⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- `IsSemiringFilter F` agrees with the order-theoretic filter predicate `Order.IsPFilter F`. -/
theorem isSemiringFilter_iff_isPFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} : IsSemiringFilter F ↔ Order.IsPFilter F :=
  ⟨fun hF ↦ Order.IsPFilter.of_def hF.nonempty
      (fun _ hx _ hy ↦ hF.directed hx hy) (fun hxy hx ↦ hF.upper hx hxy),
    fun hF ↦ ⟨hF.Nonempty, fun _ _ hx hxy ↦ hF.IsLowerSet hxy hx,
      fun _ _ hx hy ↦ hF.Directed _ hx _ hy⟩⟩

/-- Every filter on a Baker semiring contains `0` (the top element of the Baker order). -/
theorem IsSemiringFilter.zero_mem {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} (hF : IsSemiringFilter F) : (0 : Γ) ∈ F :=
  let ⟨x, hx⟩ := hF.nonempty; hF.upper hx (IsBakerSemiring.le_zero x)

/-- Downward directedness and upward closure of a filter `F` on a Baker semiring imply closure
under semiring addition: `x ∈ F` and `y ∈ F` imply `x + y ∈ F`. -/
theorem add_mem_of_isSemiringFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} (hF : IsSemiringFilter F) {x y : Γ} (hx : x ∈ F) (hy : y ∈ F) : x + y ∈ F :=
  let ⟨_, hz, hzx, hzy⟩ := hF.directed hx hy; hF.upper hz (IsBakerSemiring.le_add hzx hzy)

/-- Algebraic characterization of filters on a Baker semiring: `F` is a filter if and only if
`0 ∈ F`, `F` is upward closed, and `F` is closed under `+`. -/
theorem isSemiringFilter_iff_zero_and_add_mem {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} :
    IsSemiringFilter F ↔
      (0 : Γ) ∈ F ∧ (∀ ⦃x y : Γ⦄, x ∈ F → x ≤ y → y ∈ F) ∧
        ∀ ⦃x y : Γ⦄, x ∈ F → y ∈ F → x + y ∈ F :=
  ⟨fun hF ↦ ⟨hF.zero_mem, hF.upper, fun _ _ hx hy ↦ add_mem_of_isSemiringFilter hF hx hy⟩,
    fun ⟨h0, hup, hadd⟩ ↦ ⟨⟨0, h0⟩, hup, fun x y hx hy ↦
      ⟨x + y, hadd hx hy, IsBakerSemiring.add_le_left x y, IsBakerSemiring.add_le_right x y⟩⟩⟩

/-- The improper subset `Set.univ` is always a filter on a Baker semiring. -/
theorem isSemiringFilter_univ (Γ : Type*) [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ] :
    IsSemiringFilter (Set.univ : Set Γ) :=
  isSemiringFilter_iff_zero_and_add_mem.mpr ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection `⋂₀ S` of filters on a Baker semiring is again a filter. -/
theorem isSemiringFilter_sInter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {S : Set (Set Γ)} (hS : ∀ G ∈ S, IsSemiringFilter G) : IsSemiringFilter (⋂₀ S) :=
  isSemiringFilter_iff_zero_and_add_mem.mpr
    ⟨Set.mem_sInter.mpr fun G hG ↦ (hS G hG).zero_mem,
      fun _ _ hx hxy ↦ Set.mem_sInter.mpr fun G hG ↦
        (hS G hG).upper (Set.mem_sInter.mp hx G hG) hxy,
      fun _ _ hx hy ↦ Set.mem_sInter.mpr fun G hG ↦
        add_mem_of_isSemiringFilter (hS G hG) (Set.mem_sInter.mp hx G hG)
          (Set.mem_sInter.mp hy G hG)⟩

/-- A filter `F` on a Baker semiring `Γ` is *proper* if `F ≠ Set.univ`. -/
def IsProperFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (F : Set Γ) : Prop := IsSemiringFilter F ∧ F ≠ Set.univ

/-- Unfolding characterization of `IsProperFilter`. -/
@[grind =]
theorem isProperFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} : IsProperFilter F ↔ IsSemiringFilter F ∧ F ≠ Set.univ := Iff.rfl

/-- In a Baker semiring where `1` is the least element (`∀ y, 1 ≤ y`), a filter `F` omits `1` if
and only if `F` is proper (`F ≠ Set.univ`). -/
theorem notMem_one_iff_ne_univ_of_one_le {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (hpos : ∀ y : Γ, (1 : Γ) ≤ y) {F : Set Γ} (hF : IsSemiringFilter F) :
    (1 : Γ) ∉ F ↔ F ≠ Set.univ :=
  not_congr ⟨fun h1 ↦ Set.eq_univ_iff_forall.mpr fun y ↦ hF.upper h1 (hpos y),
    fun huniv ↦ huniv ▸ Set.mem_univ 1⟩

/-- A filter `F` on a Baker semiring `Γ` is a *prime filter* if `(1 : Γ) ∉ F` and
`x * y ∈ F → x ∈ F ∨ y ∈ F` for all `x, y : Γ`. -/
def IsPrimeFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (F : Set Γ) : Prop := IsSemiringFilter F ∧ (1 : Γ) ∉ F ∧ ∀ ⦃x y : Γ⦄, x * y ∈ F → x ∈ F ∨ y ∈ F

/-- Unfolding characterization of `IsPrimeFilter`. -/
@[grind =]
theorem isPrimeFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} :
    IsPrimeFilter F ↔
      IsSemiringFilter F ∧ (1 : Γ) ∉ F ∧ ∀ ⦃x y : Γ⦄, x * y ∈ F → x ∈ F ∨ y ∈ F := Iff.rfl

/-- Every prime filter is a proper filter. -/
theorem IsPrimeFilter.isProperFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} (hF : IsPrimeFilter F) : IsProperFilter F :=
  ⟨hF.1, fun huniv ↦ hF.2.1 (huniv ▸ Set.mem_univ 1)⟩

/-- When `1` is the least element (`∀ y : Γ, 1 ≤ y`), prime filters are precisely the proper
filters satisfying `x * y ∈ F → x ∈ F ∨ y ∈ F`. -/
theorem isPrimeFilter_iff_isProperFilter_of_one_le {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (hpos : ∀ y : Γ, (1 : Γ) ≤ y) {F : Set Γ} :
    IsPrimeFilter F ↔ IsProperFilter F ∧ ∀ ⦃x y : Γ⦄, x * y ∈ F → x ∈ F ∨ y ∈ F :=
  ⟨fun hF ↦ ⟨hF.isProperFilter, hF.2.2⟩, fun ⟨hprop, hmul⟩ ↦
    ⟨hprop.1, (notMem_one_iff_ne_univ_of_one_le hpos hprop.1).mpr hprop.2, hmul⟩⟩

/-- Prime-power membership for prime filters: for any `n : ℕ` (including `n = 0`), if `F` is a
prime filter and `a ^ n ∈ F`, then `a ∈ F`. -/
theorem mem_of_pow_mem_of_isPrimeFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} (hF : IsPrimeFilter F) {a : Γ} :
    ∀ {n : ℕ}, a ^ n ∈ F → a ∈ F
  | 0, h => False.elim (hF.2.1 (by simpa only [pow_zero] using h))
  | n + 1, h => by
    rw [pow_succ] at h
    exact (hF.2.2 h).elim (fun hp ↦ mem_of_pow_mem_of_isPrimeFilter hF hp) id

/-- A subset `F ⊆ Γ` of a Baker semiring `Γ` is a *radical filter* if it is a filter that can be
written as an intersection of prime filters. -/
def IsRadicalFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (F : Set Γ) : Prop :=
  IsSemiringFilter F ∧ ∃ S : Set (Set Γ), (∀ G ∈ S, IsPrimeFilter G) ∧ F = ⋂₀ S

/-- Unfolding characterization of `IsRadicalFilter`. -/
@[grind =]
theorem isRadicalFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} :
    IsRadicalFilter F ↔
      IsSemiringFilter F ∧ ∃ S : Set (Set Γ), (∀ G ∈ S, IsPrimeFilter G) ∧ F = ⋂₀ S := Iff.rfl

/-- Because arbitrary intersections of Baker semiring filters are automatically filters, `F` is a
radical filter if and only if `F = ⋂₀ S` for some set `S` of prime filters. -/
theorem isRadicalFilter_iff_exists_sInter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} :
    IsRadicalFilter F ↔ ∃ S : Set (Set Γ), (∀ G ∈ S, IsPrimeFilter G) ∧ F = ⋂₀ S :=
  ⟨fun h ↦ h.2, fun ⟨S, hS, hEq⟩ ↦
    ⟨hEq ▸ isSemiringFilter_sInter (fun G hG ↦ (hS G hG).1), S, hS, hEq⟩⟩

/-- Every prime filter is a radical filter. -/
theorem IsPrimeFilter.isRadicalFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} (hF : IsPrimeFilter F) : IsRadicalFilter F :=
  ⟨hF.1, {F}, by simp [hF]⟩

/-- The improper filter `Set.univ` is a radical filter (as the empty intersection `⋂₀ ∅`). -/
theorem isRadicalFilter_univ (Γ : Type*) [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ] :
    IsRadicalFilter (Set.univ : Set Γ) := ⟨isSemiringFilter_univ Γ, ∅, by simp⟩

/-- Power membership elimination for radical filters: for any `n : ℕ` (including `n = 0`), if `F`
is a radical filter and `a ^ n ∈ F`, then `a ∈ F`. -/
theorem mem_of_pow_mem_of_isRadicalFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {F : Set Γ} (hF : IsRadicalFilter F) {a : Γ} {n : ℕ} (ha : a ^ n ∈ F) :
    a ∈ F := by
  obtain ⟨_, S, hS, rfl⟩ := hF
  exact Set.mem_sInter.mpr fun G hG ↦
    mem_of_pow_mem_of_isPrimeFilter (hS G hG) (Set.mem_sInter.mp ha G hG)

/-- The principal filter `\overline{x} = {y : Γ | x ≤ y}` generated by an element `x`. -/
def principalFilter {Γ : Type*} [PartialOrder Γ] (x : Γ) : Set Γ := {y : Γ | x ≤ y}

/-- Membership in `principalFilter x`: `y ∈ principalFilter x ↔ x ≤ y`. -/
@[simp, grind =]
theorem mem_principalFilter_iff {Γ : Type*} [PartialOrder Γ] {x y : Γ} :
    y ∈ principalFilter x ↔ x ≤ y := Iff.rfl

/-- Every element `x` belongs to its own principal filter `principalFilter x`. -/
theorem self_mem_principalFilter {Γ : Type*} [PartialOrder Γ] (x : Γ) : x ∈ principalFilter x :=
  le_rfl

/-- Inclusion of principal filters reverses the order on generators:
`principalFilter x ⊆ principalFilter y ↔ y ≤ x`. -/
@[simp]
theorem principalFilter_subset_principalFilter_iff {Γ : Type*} [PartialOrder Γ] {x y : Γ} :
    principalFilter x ⊆ principalFilter y ↔ y ≤ x :=
  ⟨fun h ↦ h (self_mem_principalFilter x), fun hyx _ hxz ↦ hyx.trans hxz⟩

/-- Two principal filters in a partial order are equal if and only if their generators are equal. -/
@[simp]
theorem principalFilter_inj {Γ : Type*} [PartialOrder Γ] {x y : Γ} :
    principalFilter x = principalFilter y ↔ x = y := by
  rw [Set.Subset.antisymm_iff, principalFilter_subset_principalFilter_iff,
    principalFilter_subset_principalFilter_iff, le_antisymm_iff, and_comm]

/-- Every principal filter `\overline{x}` on a Baker semiring is a filter. -/
theorem isSemiringFilter_principalFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (x : Γ) : IsSemiringFilter (principalFilter x) :=
  ⟨⟨x, le_rfl⟩, fun _ _ hxy hyz ↦ hxy.trans hyz, fun _ _ hxa hxb ↦ ⟨x, le_rfl, hxa, hxb⟩⟩

/-- A subset `F ⊆ Γ` of a partial order is a *principal filter* if `F = principalFilter x` for
some `x : Γ`. -/
def IsPrincipalFilter {Γ : Type*} [PartialOrder Γ]
    (F : Set Γ) : Prop := ∃ x : Γ, F = principalFilter x

/-- Unfolding characterization of `IsPrincipalFilter`. -/
@[grind =]
theorem isPrincipalFilter_iff {Γ : Type*} [PartialOrder Γ]
    {F : Set Γ} : IsPrincipalFilter F ↔ ∃ x : Γ, F = principalFilter x := Iff.rfl

/-- A filter `F` on a Baker semiring `Γ` is a *maximal filter* (*ultrafilter*) if it is proper and
no strictly larger proper filter contains it. -/
def IsMaximalFilter {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (F : Set Γ) : Prop := IsProperFilter F ∧ ∀ ⦃G : Set Γ⦄, IsProperFilter G → F ⊆ G → F = G

/-- Unfolding characterization of `IsMaximalFilter`. -/
@[grind =]
theorem isMaximalFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    {F : Set Γ} :
    IsMaximalFilter F ↔ IsProperFilter F ∧ ∀ ⦃G : Set Γ⦄, IsProperFilter G → F ⊆ G → F = G :=
  Iff.rfl

/-! ### 3. Principal prime/maximal filters and distributive lattice / coframe compatibility -/

/-- A principal filter `\overline{x}` on a Baker semiring is a prime filter if and only if `x` is a
prime element. -/
theorem isPrimeFilter_principalFilter_iff {Γ : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] (x : Γ) :
    IsPrimeFilter (principalFilter x) ↔ IsSemiringPrimeElem x := by
  simp only [isPrimeFilter_iff, isSemiringFilter_principalFilter x, true_and,
    mem_principalFilter_iff, isSemiringPrimeElem_iff]

/-- Over an associative unital ring `R`, the principal filter of `J : TwoSidedIdeal R` in
`(TwoSidedIdeal R)ᵒᵈ` is a prime filter if and only if `J` is a prime two-sided ideal. -/
theorem isPrimeFilter_principalFilter_twoSidedIdeal_iff {R : Type*} [Ring R]
    (J : TwoSidedIdeal R) :
    IsPrimeFilter (principalFilter (OrderDual.toDual J)) ↔ J.IsPrime :=
  (isPrimeFilter_principalFilter_iff _).trans (isSemiringPrimeElem_twoSidedIdeal_iff J)

/-- Over a commutative ring `R`, the principal filter of `J : Ideal R` in `(Ideal R)ᵒᵈ` is a prime
filter if and only if `J` is a prime ideal. -/
theorem isPrimeFilter_principalFilter_ideal_iff {R : Type*} [CommRing R] (J : Ideal R) :
    IsPrimeFilter (principalFilter (OrderDual.toDual J)) ↔ J.IsPrime :=
  (isPrimeFilter_principalFilter_iff _).trans (isSemiringPrimeElem_ideal_iff J)

/-- Over an associative unital ring `R`, the principal filter of `M : TwoSidedIdeal R` in
`(TwoSidedIdeal R)ᵒᵈ` is a maximal filter if and only if `M` is a maximal two-sided ideal. -/
theorem isMaximalFilter_principalFilter_twoSidedIdeal_iff {R : Type*} [Ring R]
    (M : TwoSidedIdeal R) :
    IsMaximalFilter (principalFilter (OrderDual.toDual M)) ↔ M.IsMaximal := by
  have hpos : ∀ y : (TwoSidedIdeal R)ᵒᵈ, (1 : (TwoSidedIdeal R)ᵒᵈ) ≤ y := fun y ↦
    OrderDual.rec (fun I ↦ (le_top : I ≤ ⊤)) y
  have hprop : ∀ I : TwoSidedIdeal R,
      IsProperFilter (principalFilter (OrderDual.toDual I)) ↔ I ≠ ⊤ := fun I ↦ by
    have hf := isSemiringFilter_principalFilter (OrderDual.toDual I)
    rw [isProperFilter_iff, ← notMem_one_iff_ne_univ_of_one_le hpos hf, mem_principalFilter_iff,
      and_iff_right hf]
    change ¬ ((⊤ : TwoSidedIdeal R) ≤ I) ↔ I ≠ ⊤; exact not_congr top_le_iff
  refine ⟨fun ⟨hp, hmax⟩ ↦ ⟨⟨(hprop M).mp hp, fun I hMI ↦ ?_⟩⟩, fun hM ↦ ⟨(hprop M).mpr hM.ne_top,
      fun G hG hsub ↦ Set.Subset.antisymm hsub fun y hyG ↦ ?_⟩⟩
  · by_contra hItop
    have heq := hmax ((hprop I).mpr hItop) (principalFilter_subset_principalFilter_iff.mpr hMI.le)
    exact hMI.ne (OrderDual.toDual.injective (principalFilter_inj.mp heq))
  · induction y using OrderDual.rec with | toDual I =>
      rw [mem_principalFilter_iff]; change I ≤ M; by_contra hIM
      have hsup : M ⊔ I = ⊤ :=
        hM.out.2 (M ⊔ I) (lt_of_le_of_ne le_sup_left fun hEq ↦ hIM (le_sup_right.trans hEq.symm.le))
      have hadd := add_mem_of_isSemiringFilter hG.1 (hsub (self_mem_principalFilter _)) hyG
      change OrderDual.toDual (M ⊔ I) ∈ G at hadd; rw [hsup] at hadd
      exact ((notMem_one_iff_ne_univ_of_one_le hpos hG.1).mpr hG.2) hadd

/-- Over a commutative ring `R`, the principal filter of `M : Ideal R` in `(Ideal R)ᵒᵈ` is a
maximal filter if and only if `M` is a maximal ideal. -/
theorem isMaximalFilter_principalFilter_ideal_iff {R : Type*} [CommRing R] (M : Ideal R) :
    IsMaximalFilter (principalFilter (OrderDual.toDual M)) ↔ M.IsMaximal := by
  have hpos : ∀ y : (Ideal R)ᵒᵈ, (1 : (Ideal R)ᵒᵈ) ≤ y := fun y ↦
    OrderDual.rec (fun I ↦ ((Ideal.one_eq_top (R := R)).symm ▸ le_top : I ≤ (1 : Ideal R))) y
  have hprop : ∀ I : Ideal R,
      IsProperFilter (principalFilter (OrderDual.toDual I)) ↔ I ≠ ⊤ := fun I ↦ by
    have hf := isSemiringFilter_principalFilter (OrderDual.toDual I)
    rw [isProperFilter_iff, ← notMem_one_iff_ne_univ_of_one_le hpos hf, mem_principalFilter_iff,
      and_iff_right hf]
    change ¬ ((1 : Ideal R) ≤ I) ↔ I ≠ ⊤; rw [Ideal.one_eq_top]; exact not_congr top_le_iff
  refine ⟨fun ⟨hp, hmax⟩ ↦ ⟨⟨(hprop M).mp hp, fun I hMI ↦ ?_⟩⟩, fun hM ↦ ⟨(hprop M).mpr hM.ne_top,
      fun G hG hsub ↦ Set.Subset.antisymm hsub fun y hyG ↦ ?_⟩⟩
  · by_contra hItop
    have heq := hmax ((hprop I).mpr hItop) (principalFilter_subset_principalFilter_iff.mpr hMI.le)
    exact hMI.ne (OrderDual.toDual.injective (principalFilter_inj.mp heq))
  · induction y using OrderDual.rec with | toDual I =>
      rw [mem_principalFilter_iff]; change I ≤ M; by_contra hIM
      have hsup : M ⊔ I = ⊤ :=
        hM.out.2 (M ⊔ I) (lt_of_le_of_ne le_sup_left fun hEq ↦ hIM (le_sup_right.trans hEq.symm.le))
      have hadd := add_mem_of_isSemiringFilter hG.1 (hsub (self_mem_principalFilter _)) hyG
      change OrderDual.toDual (M + I) ∈ G at hadd
      rw [Submodule.add_eq_sup, hsup, ← Ideal.one_eq_top] at hadd
      exact ((notMem_one_iff_ne_univ_of_one_le hpos hG.1).mpr hG.2) hadd

/-- In any bounded distributive-lattice Baker semiring where `1` is bottom (`∀ x, 1 ≤ x`) and
multiplication is idempotent (`∀ x, x * x = x`, hence `a * b = a ⊔ b`), semiring prime elements
coincide verbatim with lattice sup-prime elements (`SupPrime`). -/
theorem isSemiringPrimeElem_iff_supPrime_of_one_le_of_mul_idem {Γ : Type*} [Semiring Γ]
    [DistribLattice Γ] [BoundedOrder Γ] [IsBakerSemiring Γ] (hpos : ∀ x : Γ, (1 : Γ) ≤ x)
    (hidem : ∀ x : Γ, x * x = x) (p : Γ) : IsSemiringPrimeElem p ↔ SupPrime p := by
  have h1 : (1 : Γ) = ⊥ := le_antisymm (hpos ⊥) bot_le
  rw [isSemiringPrimeElem_iff, SupPrime, h1, le_bot_iff, isMin_iff_eq_bot]
  exact and_congr_right fun _ ↦ forall₂_congr fun a b ↦ by
    rw [mul_eq_sup_of_one_le_of_mul_idem hpos hidem a b]

/-- On `CoframeSemiring α`, semiring prime elements coincide with sup-prime elements `SupPrime` of
the underlying coframe `α`. -/
theorem isSemiringPrimeElem_coframeSemiring_iff {α : Type*} [Order.Coframe α]
    (x : CoframeSemiring α) :
    IsSemiringPrimeElem x ↔ SupPrime (CoframeSemiring.toCoframe x) := by
  rw [isSemiringPrimeElem_iff, SupPrime]
  have hmin : (x ≤ (1 : CoframeSemiring α)) ↔ IsMin (CoframeSemiring.toCoframe x) := by
    change CoframeSemiring.toCoframe x ≤ ⊥ ↔ IsMin (CoframeSemiring.toCoframe x)
    rw [le_bot_iff, isMin_iff_eq_bot]
  exact and_congr hmin.not Iff.rfl

/-- On `CoframeSemiring α`, semiring filters coincide with order-theoretic filters
`Order.IsPFilter` on `α`. -/
theorem isSemiringFilter_coframeSemiring_iff {α : Type*} [Order.Coframe α]
    (F : Set (CoframeSemiring α)) :
    IsSemiringFilter F ↔ Order.IsPFilter (CoframeSemiring.ofCoframe ⁻¹' F) :=
  isSemiringFilter_iff_isPFilter

/-- On `CoframeSemiring α`, semiring prime filters coincide with proper lattice filters satisfying
`a ⊔ b ∈ F → a ∈ F ∨ b ∈ F`. -/
theorem isPrimeFilter_coframeSemiring_iff {α : Type*} [Order.Coframe α]
    (F : Set (CoframeSemiring α)) :
    IsPrimeFilter F ↔
      Order.IsPFilter (CoframeSemiring.ofCoframe ⁻¹' F) ∧
        (⊥ : α) ∉ CoframeSemiring.ofCoframe ⁻¹' F ∧
        ∀ ⦃a b : α⦄, a ⊔ b ∈ CoframeSemiring.ofCoframe ⁻¹' F →
          a ∈ CoframeSemiring.ofCoframe ⁻¹' F ∨ b ∈ CoframeSemiring.ofCoframe ⁻¹' F := by
  rw [isPrimeFilter_iff, isSemiringFilter_coframeSemiring_iff]; rfl

/-- On `CoframeSemiring α`, semiring prime filters coincide with prime lattice filters
`Order.PFilter.IsPrime` (`Fᶜ` is an `Order.Ideal` of `α`). -/
theorem isPrimeFilter_coframeSemiring_iff_pfilter_isPrime {α : Type*} [Order.Coframe α]
    (F : Set (CoframeSemiring α)) :
    IsPrimeFilter F ↔
      ∃ hF : Order.IsPFilter (CoframeSemiring.ofCoframe ⁻¹' F),
        Order.PFilter.IsPrime hF.toPFilter := by
  rw [isPrimeFilter_coframeSemiring_iff]
  set F₀ : Set α := CoframeSemiring.ofCoframe ⁻¹' F
  refine ⟨fun ⟨hF, hbot, hsup⟩ ↦ ⟨hF, ⟨?_⟩⟩, fun ⟨hF, ⟨hc⟩⟩ ↦ ⟨hF, ?_, fun a b hab ↦ ?_⟩⟩
  · change Order.IsIdeal F₀ᶜ
    exact { IsLowerSet := fun _ _ hxy hy hxF ↦ hy (hF.IsLowerSet hxy hxF), Nonempty := ⟨⊥, hbot⟩,
            Directed := fun a ha b hb ↦
              ⟨a ⊔ b, fun hab ↦ (hsup hab).elim ha hb, le_sup_left, le_sup_right⟩ }
  · intro hbot; obtain ⟨z, hz⟩ : F₀ᶜ.Nonempty := hc.Nonempty; exact hz (hF.IsLowerSet bot_le hbot)
  · by_contra! hnot
    obtain ⟨z, hz, hza, hzb⟩ := hc.Directed a hnot.1 b hnot.2
    exact hz (hF.IsLowerSet (sup_le hza hzb) hab)

/-! ### 4. Radical ideals and radical principal filters -/

private lemma ideal_span_singleton_pow {R : Type*} [CommRing R] (a : R) :
    ∀ n : ℕ, (Ideal.span ({a} : Set R)) ^ n = Ideal.span ({a ^ n} : Set R)
  | 0 => by simp [Ideal.one_eq_top]
  | n + 1 => by
    rw [pow_succ, ideal_span_singleton_pow a n, Ideal.span_singleton_mul_span_singleton, pow_succ]

private lemma toDual_pow {S : Type*} [Semiring S] (x : S) :
    ∀ n : ℕ, (OrderDual.toDual x) ^ n = OrderDual.toDual (x ^ n)
  | 0 => rfl
  | n + 1 => by rw [pow_succ, pow_succ, toDual_pow x n]; rfl

/-- Over a commutative ring `R`, an ideal `J : Ideal R` is radical (`J.IsRadical`) if and only if
its principal filter `\overline{J}` in the Baker ideal semiring `(Ideal R)ᵒᵈ` is a radical filter
(`IsRadicalFilter`). -/
theorem ideal_isRadical_iff_isRadicalFilter_principal {R : Type*} [CommRing R] (J : Ideal R) :
    J.IsRadical ↔ IsRadicalFilter (principalFilter (OrderDual.toDual J)) := by
  refine ⟨fun hJ ↦ ⟨isSemiringFilter_principalFilter _, ?_⟩, fun hRad a ⟨n, han⟩ ↦ ?_⟩
  · refine ⟨(fun P : Ideal R ↦ principalFilter (OrderDual.toDual P)) ''
        {P : Ideal R | J ≤ P ∧ P.IsPrime}, ?_, ?_⟩
    · rintro _ ⟨P, ⟨-, hP⟩, rfl⟩; exact (isPrimeFilter_principalFilter_ideal_iff P).mpr hP
    · ext K; induction K using OrderDual.rec with | toDual L =>
        rw [mem_principalFilter_iff, Set.mem_sInter]
        refine ⟨fun hL G hG ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨P, ⟨hJP, -⟩, rfl⟩ := hG; change L ≤ P; exact le_trans (α := Ideal R) hL hJP
        · change L ≤ J; rw [← hJ.radical, Ideal.radical_eq_sInf J, le_sInf_iff]
          exact fun P ⟨hJP, hP⟩ ↦ h _ ⟨P, ⟨hJP, hP⟩, rfl⟩
  · obtain ⟨_, S, hS, hEq⟩ := hRad
    have hpow_le : (Ideal.span ({a} : Set R)) ^ n ≤ J := by
      rw [ideal_span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact han
    have hJ_le_pow : OrderDual.toDual J ≤ (OrderDual.toDual (Ideal.span ({a} : Set R))) ^ n := by
      rw [toDual_pow]; exact hpow_le
    have hJ_mem : OrderDual.toDual J ∈ ⋂₀ S := hEq ▸ self_mem_principalFilter _
    have ha_mem : OrderDual.toDual (Ideal.span ({a} : Set R)) ∈ ⋂₀ S :=
      Set.mem_sInter.mpr fun G hG ↦ mem_of_pow_mem_of_isPrimeFilter (hS G hG)
        ((hS G hG).1.upper (Set.mem_sInter.mp hJ_mem G hG) hJ_le_pow)
    rw [← hEq, mem_principalFilter_iff] at ha_mem
    exact (Ideal.span_singleton_le_iff_mem J).mp ha_mem

/-- Over any associative unital ring `R`, a two-sided ideal `J : TwoSidedIdeal R` is semiprime
(`J.IsSemiprime`) if and only if its principal filter `\overline{J}` in the Baker ideal semiring
`(TwoSidedIdeal R)ᵒᵈ` is a radical filter (`IsRadicalFilter`). -/
theorem twoSidedIdeal_isSemiprime_iff_isRadicalFilter_principal {R : Type*} [Ring R]
    (J : TwoSidedIdeal R) :
    J.IsSemiprime ↔ IsRadicalFilter (principalFilter (OrderDual.toDual J)) := by
  refine ⟨fun hJ ↦ ⟨isSemiringFilter_principalFilter _, ?_⟩,
    fun ⟨_, S, hS, hEq⟩ ↦ ⟨fun {K} hK ↦ ?_⟩⟩
  · refine ⟨(fun P : TwoSidedIdeal R ↦ principalFilter (OrderDual.toDual P)) ''
        {P : TwoSidedIdeal R | P.IsPrime ∧ J ≤ P}, ?_, ?_⟩
    · rintro _ ⟨P, ⟨hP, -⟩, rfl⟩; exact (isPrimeFilter_principalFilter_twoSidedIdeal_iff P).mpr hP
    · ext Q; induction Q using OrderDual.rec with | toDual L =>
        rw [mem_principalFilter_iff, Set.mem_sInter]
        refine ⟨fun hL G hG ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨P, ⟨-, hJP⟩, rfl⟩ := hG
          change L ≤ P; exact le_trans (α := TwoSidedIdeal R) hL hJP
        · change L ≤ J
          conv_rhs => rw [← TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp hJ,
            TwoSidedIdeal.primeRadical_def]
          rw [le_sInf_iff]; exact fun P ⟨hP, hJP⟩ ↦ h _ ⟨P, ⟨hP, hJP⟩, rfl⟩
  · have hJ_mem : OrderDual.toDual J ∈ ⋂₀ S := hEq ▸ self_mem_principalFilter _
    have hK_mem : OrderDual.toDual K ∈ ⋂₀ S := Set.mem_sInter.mpr fun G hG ↦
      ((hS G hG).2.2 ((hS G hG).1.upper (Set.mem_sInter.mp hJ_mem G hG) hK)).elim id id
    rwa [← hEq, mem_principalFilter_iff] at hK_mem

/-! ### 5. Invariance under semiring isomorphisms and concrete benchmarks -/

section IsomorphismInvariance

variable {Γ Γ' : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
  [Semiring Γ'] [PartialOrder Γ'] [IsBakerSemiring Γ']

omit [PartialOrder Γ] [IsBakerSemiring Γ] [PartialOrder Γ'] [IsBakerSemiring Γ'] in
private lemma symm_image_image (e : Γ ≃+* Γ') (F : Set Γ) : e.symm '' (e '' F) = F := by ext x; simp

/-- Semiring isomorphisms between Baker semirings preserve and reflect prime elements. -/
theorem ringEquiv_isSemiringPrimeElem_iff (e : Γ ≃+* Γ') {p : Γ} :
    IsSemiringPrimeElem (e p) ↔ IsSemiringPrimeElem p := by
  rw [isSemiringPrimeElem_iff, isSemiringPrimeElem_iff, ← e.map_one, ringEquiv_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h a' b' hab' ↦ ?_⟩
  · have h' : e p ≤ e a * e b := by rw [← e.map_mul, ringEquiv_le_iff]; exact hab
    exact (h h').imp (ringEquiv_le_iff e).mp (ringEquiv_le_iff e).mp
  · have h' : p ≤ e.symm a' * e.symm b' := by
      rw [← ringEquiv_le_iff e, e.map_mul, e.apply_symm_apply, e.apply_symm_apply]; exact hab'
    exact (h h').imp
      (fun ha ↦ by simpa using (ringEquiv_le_iff e).mpr ha)
      (fun hb ↦ by simpa using (ringEquiv_le_iff e).mpr hb)

/-- Semiring isomorphisms map principal filters to principal filters:
`e '' principalFilter x = principalFilter (e x)`. -/
theorem ringEquiv_image_principalFilter (e : Γ ≃+* Γ') (x : Γ) :
    e '' principalFilter x = principalFilter (e x) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨z, hxz, rfl⟩; exact (ringEquiv_le_iff e).mpr hxz
  · rw [mem_principalFilter_iff, ← ringEquiv_le_iff e, e.apply_symm_apply]; exact hy

private lemma ringEquiv_image_isSemiringFilter (e : Γ ≃+* Γ') {F : Set Γ}
    (hF : IsSemiringFilter F) : IsSemiringFilter (e '' F) := by
  rw [isSemiringFilter_iff_zero_and_add_mem] at hF ⊢
  refine ⟨⟨0, hF.1, e.map_zero⟩, ?_, ?_⟩
  · rintro _ y ⟨x, hx, rfl⟩ hxy
    refine ⟨e.symm y, hF.2.1 hx ?_, e.apply_symm_apply y⟩
    rwa [← ringEquiv_le_iff e, e.apply_symm_apply]
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, hF.2.2 hx hy, e.map_add x y⟩

/-- Semiring isomorphisms preserve and reflect `IsSemiringFilter`. -/
theorem ringEquiv_image_isSemiringFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsSemiringFilter (e '' F) ↔ IsSemiringFilter F :=
  ⟨fun h ↦ symm_image_image e F ▸ ringEquiv_image_isSemiringFilter e.symm h,
    ringEquiv_image_isSemiringFilter e⟩

/-- Semiring isomorphisms preserve and reflect `IsProperFilter`. -/
theorem ringEquiv_image_isProperFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsProperFilter (e '' F) ↔ IsProperFilter F := by
  rw [isProperFilter_iff, isProperFilter_iff, ringEquiv_image_isSemiringFilter_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x; simpa using Set.eq_univ_iff_forall.mp h (e x)
  · rw [h]; ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩

private lemma ringEquiv_image_isPrimeFilter (e : Γ ≃+* Γ') {F : Set Γ} (hF : IsPrimeFilter F) :
    IsPrimeFilter (e '' F) := by
  refine ⟨ringEquiv_image_isSemiringFilter e hF.1, ?_, fun a' b' ⟨z, hz, hzeq⟩ ↦ ?_⟩
  · rintro ⟨x, hx, hx1⟩; exact hF.2.1 (e.injective (hx1.trans e.map_one.symm) ▸ hx)
  · have hprod : e.symm a' * e.symm b' ∈ F := by
      have hz_eq : e.symm a' * e.symm b' = z := e.injective <| by
        rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply, hzeq]
      exact hz_eq ▸ hz
    exact (hF.2.2 hprod).imp
      (fun ha ↦ ⟨e.symm a', ha, e.apply_symm_apply a'⟩)
      (fun hb ↦ ⟨e.symm b', hb, e.apply_symm_apply b'⟩)

/-- Semiring isomorphisms preserve and reflect `IsPrimeFilter`. -/
theorem ringEquiv_image_isPrimeFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsPrimeFilter (e '' F) ↔ IsPrimeFilter F :=
  ⟨fun h ↦ symm_image_image e F ▸ ringEquiv_image_isPrimeFilter e.symm h,
    ringEquiv_image_isPrimeFilter e⟩

private lemma ringEquiv_image_isRadicalFilter (e : Γ ≃+* Γ') {F : Set Γ}
    (hF : IsRadicalFilter F) : IsRadicalFilter (e '' F) := by
  obtain ⟨hfilt, S, hS, rfl⟩ := hF
  refine ⟨ringEquiv_image_isSemiringFilter e hfilt, (fun G ↦ e '' G) '' S, ?_, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩; exact ringEquiv_image_isPrimeFilter e (hS G hG)
  · ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩; refine Set.mem_sInter.mpr ?_
      rintro _ ⟨G, hG, rfl⟩; exact ⟨x, Set.mem_sInter.mp hx G hG, rfl⟩
    · refine Set.mem_sInter.mpr fun G hG ↦ ?_
      obtain ⟨z, hz, hzy⟩ := Set.mem_sInter.mp hy (e '' G) ⟨G, hG, rfl⟩
      have hzeq : e.symm y = z := e.injective (by rw [e.apply_symm_apply, hzy])
      exact hzeq ▸ hz

/-- Semiring isomorphisms preserve and reflect `IsRadicalFilter`. -/
theorem ringEquiv_image_isRadicalFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsRadicalFilter (e '' F) ↔ IsRadicalFilter F :=
  ⟨fun h ↦ symm_image_image e F ▸ ringEquiv_image_isRadicalFilter e.symm h,
    ringEquiv_image_isRadicalFilter e⟩

/-- Semiring isomorphisms preserve and reflect `IsPrincipalFilter`. -/
theorem ringEquiv_image_isPrincipalFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsPrincipalFilter (e '' F) ↔ IsPrincipalFilter F := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hx, ringEquiv_image_principalFilter]⟩⟩
  have hsymm := congrArg (fun s ↦ e.symm '' s) hy
  rwa [symm_image_image, ringEquiv_image_principalFilter] at hsymm

private lemma ringEquiv_image_isMaximalFilter (e : Γ ≃+* Γ') {F : Set Γ}
    (hF : IsMaximalFilter F) : IsMaximalFilter (e '' F) := by
  refine ⟨(ringEquiv_image_isProperFilter_iff e).mpr hF.1, fun G' hG' hsub ↦ ?_⟩
  have hprop_pre : IsProperFilter (e.symm '' G') :=
    (ringEquiv_image_isProperFilter_iff e.symm).mpr hG'
  have hsub_pre : F ⊆ e.symm '' G' := fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  rw [hF.2 hprop_pre hsub_pre]; ext y; simp

/-- Semiring isomorphisms preserve and reflect `IsMaximalFilter`. -/
theorem ringEquiv_image_isMaximalFilter_iff (e : Γ ≃+* Γ') {F : Set Γ} :
    IsMaximalFilter (e '' F) ↔ IsMaximalFilter F :=
  ⟨fun h ↦ symm_image_image e F ▸ ringEquiv_image_isMaximalFilter e.symm h,
    ringEquiv_image_isMaximalFilter e⟩

end IsomorphismInvariance

section Benchmarks

private lemma isPrime_span_two_int : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
  rw [Ideal.isPrime_iff]; refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1; omega
  · simp only [Ideal.mem_span_singleton] at hab ⊢; by_contra! hnot; obtain ⟨k, hk⟩ := hab
    have ha : a = 2 * (a / 2) + 1 := by omega
    have hb : b = 2 * (b / 2) + 1 := by omega
    have hodd : (2 * (a / 2) + 1) * (2 * (b / 2) + 1) =
        2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by ring
    rw [ha, hb, hodd] at hk; omega

private lemma isMaximal_span_two_int : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsMaximal := by
  refine ⟨⟨isPrime_span_two_int.ne_top, fun I hlt ↦ (Ideal.eq_top_iff_one I).mpr ?_⟩⟩
  obtain ⟨x, hxI, hx2⟩ : ∃ x ∈ I, x ∉ Ideal.span ({(2 : ℤ)} : Set ℤ) := Set.exists_of_ssubset hlt
  rw [Ideal.mem_span_singleton] at hx2
  have h2I : (2 : ℤ) ∈ I := hlt.le (Ideal.mem_span_singleton_self 2)
  exact (by omega : x - (x / 2) * 2 = 1) ▸ I.sub_mem hxI (I.mul_mem_left (x / 2) h2I)

private lemma isRadical_span_six_int : (Ideal.span ({(6 : ℤ)} : Set ℤ)).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]; intro r hr
  rw [Ideal.mem_span_singleton] at hr ⊢; set q := r / 6; set m := r % 6
  have hrm : r = 6 * q + m := by omega
  have hm_bounds : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  have hsq : r ^ 2 = 6 * (6 * q ^ 2 + 2 * q * m) + m ^ 2 := by rw [hrm]; ring
  obtain ⟨k, hk⟩ := hr; have hmdvd : (6 : ℤ) ∣ m ^ 2 := ⟨k - (6 * q ^ 2 + 2 * q * m), by omega⟩
  have hm_eq : m = 0 := by
    rcases hm_bounds with h | h | h | h | h | h <;> simp only [h] at hmdvd ⊢ <;> omega
  exact ⟨q, by omega⟩

/-- Concrete prime-element witness: `Ideal.span {(2 : ℤ)}` is prime in `(Ideal ℤ)ᵒᵈ`. -/
theorem isSemiringPrimeElem_span_two_int :
    IsSemiringPrimeElem (OrderDual.toDual (Ideal.span ({(2 : ℤ)} : Set ℤ))) :=
  (isSemiringPrimeElem_ideal_iff _).mpr isPrime_span_two_int

/-- Concrete prime-filter witness: `\overline{(2)}` is a prime filter of `(Ideal ℤ)ᵒᵈ`. -/
theorem isPrimeFilter_principalFilter_span_two_int :
    IsPrimeFilter (principalFilter (OrderDual.toDual (Ideal.span ({(2 : ℤ)} : Set ℤ)))) :=
  (isPrimeFilter_principalFilter_ideal_iff _).mpr isPrime_span_two_int

/-- Concrete maximal-filter witness: `\overline{(2)}` is a maximal filter of `(Ideal ℤ)ᵒᵈ`. -/
theorem isMaximalFilter_principalFilter_span_two_int :
    IsMaximalFilter (principalFilter (OrderDual.toDual (Ideal.span ({(2 : ℤ)} : Set ℤ)))) :=
  (isMaximalFilter_principalFilter_ideal_iff _).mpr isMaximal_span_two_int

/-- Concrete radical-filter witness: `\overline{(6)}` is a radical filter of `(Ideal ℤ)ᵒᵈ`. -/
theorem isRadicalFilter_principalFilter_span_six_int :
    IsRadicalFilter (principalFilter (OrderDual.toDual (Ideal.span ({(6 : ℤ)} : Set ℤ)))) :=
  (ideal_isRadical_iff_isRadicalFilter_principal _).mp isRadical_span_six_int

/-- Separating witness: `\overline{(6)}` is a radical filter of `(Ideal ℤ)ᵒᵈ` but not prime. -/
theorem not_isPrimeFilter_principalFilter_span_six_int :
    ¬ IsPrimeFilter (principalFilter (OrderDual.toDual (Ideal.span ({(6 : ℤ)} : Set ℤ)))) := by
  rw [isPrimeFilter_principalFilter_ideal_iff, Ideal.isPrime_iff]; rintro ⟨-, hmul⟩
  have h23 : (2 : ℤ) * 3 ∈ Ideal.span ({(6 : ℤ)} : Set ℤ) :=
    Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  rcases hmul h23 with h | h <;> rw [Ideal.mem_span_singleton] at h <;> omega

/-- Non-radical witness: `\overline{(4)}` is not a radical filter of `(Ideal ℤ)ᵒᵈ`. -/
theorem not_isRadicalFilter_principalFilter_span_four_int :
    ¬ IsRadicalFilter (principalFilter (OrderDual.toDual (Ideal.span ({(4 : ℤ)} : Set ℤ)))) := by
  rw [← ideal_isRadical_iff_isRadicalFilter_principal]; intro hrad
  have h2 : (2 : ℤ) ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) :=
    hrad ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by ring⟩⟩
  rw [Ideal.mem_span_singleton] at h2; omega

/-- Concrete ultrafilter witness on `BoolSemiring`: `{0}` is both prime and maximal. -/
theorem isPrimeFilter_and_isMaximalFilter_singleton_zero_boolSemiring :
    IsPrimeFilter ({(0 : BoolSemiring)} : Set BoolSemiring) ∧
      IsMaximalFilter ({(0 : BoolSemiring)} : Set BoolSemiring) := by
  have hprin : ({(0 : BoolSemiring)} : Set BoolSemiring) = principalFilter (0 : BoolSemiring) := by
    ext ⟨b⟩; simp only [Set.mem_singleton_iff, mem_principalFilter_iff]; cases b <;> decide
  rw [hprin, isPrimeFilter_principalFilter_iff]
  refine ⟨⟨by decide, ?_⟩, ⟨⟨isSemiringFilter_principalFilter 0, ?_⟩, fun G hG hsub ↦ ?_⟩⟩
  · rintro ⟨a⟩ ⟨b⟩ hab; cases a <;> cases b <;> revert hab <;> decide
  · exact fun huniv ↦ BoolSemiring.one_lt_zero.not_ge
      (mem_principalFilter_iff.mp (huniv ▸ Set.mem_univ 1))
  · refine Set.Subset.antisymm hsub fun ⟨b⟩ hb ↦ ?_
    cases b
    · exact self_mem_principalFilter 0
    · exact False.elim (((notMem_one_iff_ne_univ_of_one_le BoolSemiring.one_le hG.1).mpr hG.2) hb)

end Benchmarks

end Papers.arxiv_2404_10937
