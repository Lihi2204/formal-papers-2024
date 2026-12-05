module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On semisubtractive ideals
   of semirings", arXiv:2409.16192 (v1), https://arxiv.org/abs/2409.16192. Original paper
   copyright (c) 2024 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.Order.ModularLattice
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Semisubtractive Ideals of Semirings: Closure Properties and Complete Lattice

This module formalizes the Section 2 preamble and the first half of Section 2.1 ("Basics",
`SSI.tex:100–195`) of Amartya Goswami, "On semisubtractive ideals of semirings"
(`arXiv:2409.16192v1`), under standard Lean axioms. Semiring homomorphisms and Golan closures
(`SSI.tex:196–263`, Propositions 2.6 and 2.7) are formalized in
`Papers.arxiv_2409_16192.GolanClosure`.

For a commutative semiring `S` with identity, the additive-inverse locus `addInvSet S` (`𝒱(S)` in
the source) consists of all elements admitting an additive inverse in `S`. An ideal `I` of `S` is
*semisubtractive* (`IsSemisubtractive I`) if whenever `x + y = 0` and `x ∈ I`, one also has
`y ∈ I`; equivalently, `x ∈ I ∩ 𝒱(S)` implies `-x ∈ I ∩ 𝒱(S)`. Subtractive ideals (`k`-ideals) are
represented by the canonical upstream predicate `Ideal.IsSubtractive`.

## Main declarations

- `Papers.arxiv_2409_16192.addInvSet`, `Papers.arxiv_2409_16192.addInv`,
  `Papers.arxiv_2409_16192.addInvSubmonoid`, `Papers.arxiv_2409_16192.addInvIdeal`:
  the additive-inverse locus `𝒱(S)` and its additive submonoid and ideal structures.
- `Papers.arxiv_2409_16192.IsSemisubtractive`,
  `Papers.arxiv_2409_16192.IsStronglySubtractive`: semisubtractive ideals and strongly
  subtractive ideals (`r`-ideals), paired with `Ideal.IsSubtractive` (`k`-ideals) and the strict
  hierarchy `strict_subtractive_hierarchy_nat` (`SSI.tex:83–86`).
- `Papers.arxiv_2409_16192.SemisubtractiveIdeal`: bundled semisubtractive ideals `ℐ_s(S)`
  equipped with `SetLike` and `CompleteLattice` instances.
- `Papers.arxiv_2409_16192.exists_maximal_semisubtractiveIdeal_le`: every proper semisubtractive
  ideal is contained in a maximal semisubtractive ideal.

## Source correspondence

- Section 1 hierarchy (`SSI.tex:83–86`): `IsStronglySubtractive.isSubtractive`,
  `isSemisubtractive_of_isSubtractive`, `exists_isSubtractive_not_isStronglySubtractive`,
  `strict_subtractive_hierarchy_nat`.
- Section 2 preamble & Lemma 2.1 (`\label{epvs}`, `SSI.tex:100–121`): `addInvSet`,
  `add_inv_unique`, `addInvSet_nonempty`, `addInvSubmonoid`, `mem_addInvSet_of_add_mem`,
  `forall_exists_add_eq_zero_iff_addInvSet_eq_univ`, `nonempty_commRing_iff_addInvSet_eq_univ`.
- Proposition 2.2 (`\label{bpss}`, `SSI.tex:130–172`) & Remark 2.3 (`SSI.tex:174–176`):
  `isSubtractive_iff`, `isPrime_iff_ideal_mul_le`, `isSemisubtractive_of_isPrime`,
  `isSemisubtractive_iInf`, `isSemisubtractive_iSup`,
  `exists_semisubtractive_mul_not_isSemisubtractive`,
  `IsSemisubtractive.mul_of_mem_addInvSet_or`, `IsSemisubtractive.colon`,
  `colon_colon_eq_colon_mul`, `colon_colon_comm`, `iInf_colon_eq`, `colon_iSup_ideal`,
  `isSemisubtractive_annihilator`, `isSemisubtractive_radical`,
  `IsSemisubtractive.inf_nilradical`, `natNeOneIdeal`,
  `exists_isSubtractive_add_not_isSubtractive`, `exists_isSubtractive_mul_not_isSubtractive`.
- Theorem 2.4 (`SSI.tex:180–188`): `CompleteLattice (SemisubtractiveIdeal S)`,
  `not_isModularLattice_semisubtractiveIdeal_nat`, `sup_inf_assoc_of_isSubtractive`,
  `sup_inf_assoc_of_subset_addInvSet`, `isModularLattice_semisubtractiveIdeal_of_addInvSet_eq_univ`.
- Proposition 2.5 (`\label{mxc}`, `SSI.tex:192–194`): `exists_maximal_semisubtractiveIdeal_le`,
  `exists_maximal_isSemisubtractive_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Section 2 preamble & Lemma 2.1: The additive-inverse locus `𝒱(S)` -/

/-- The additive-inverse locus `𝒱(S)` of a commutative semiring `S`, consisting of all elements
`x : S` that admit an additive inverse `y : S` satisfying `x + y = 0`. -/
def addInvSet (S : Type*) [CommSemiring S] : Set S :=
  {x : S | ∃ y : S, x + y = 0}

/-- Definitional expansion of `addInvSet S`. -/
theorem addInvSet_def (S : Type*) [CommSemiring S] :
    addInvSet S = {x : S | ∃ y : S, x + y = 0} :=
  rfl

/-- An element `x` belongs to `addInvSet S` if and only if `x + y = 0` for some `y : S`. -/
@[simp, grind =]
theorem mem_addInvSet {S : Type*} [CommSemiring S] {x : S} :
    x ∈ addInvSet S ↔ ∃ y : S, x + y = 0 :=
  Iff.rfl

/-- Additive inverses in a commutative semiring are unique whenever they exist: if `x + y₁ = 0`
and `x + y₂ = 0`, then `y₁ = y₂`. -/
theorem add_inv_unique {S : Type*} [CommSemiring S] {x y₁ y₂ : S}
    (h₁ : x + y₁ = 0) (h₂ : x + y₂ = 0) : y₁ = y₂ := by
  calc
    y₁ = y₁ + (x + y₂) := by rw [h₂, add_zero]
    _ = (x + y₁) + y₂ := by rw [← add_assoc, add_comm y₁ x]
    _ = y₂ := by rw [h₁, zero_add]

/-- The unique additive inverse `-x` of an element `x ∈ addInvSet S`. -/
noncomputable def addInv {S : Type*} [CommSemiring S] {x : S} (hx : x ∈ addInvSet S) : S :=
  hx.choose

/-- Adding `addInv hx` on the right cancels `x` to `0`. -/
@[simp]
theorem add_addInv {S : Type*} [CommSemiring S] {x : S} (hx : x ∈ addInvSet S) :
    x + addInv hx = 0 :=
  hx.choose_spec

/-- Adding `addInv hx` on the left cancels `x` to `0`. -/
@[simp]
theorem addInv_add {S : Type*} [CommSemiring S] {x : S} (hx : x ∈ addInvSet S) :
    addInv hx + x = 0 := by
  rw [add_comm, add_addInv]

/-- The additive inverse `addInv hx` of `x ∈ addInvSet S` again belongs to `addInvSet S`. -/
theorem addInv_mem_addInvSet {S : Type*} [CommSemiring S] {x : S} (hx : x ∈ addInvSet S) :
    addInv hx ∈ addInvSet S :=
  ⟨x, addInv_add hx⟩

/-- Characterization of `addInv hx` as the unique `y : S` satisfying `x + y = 0`. -/
theorem addInv_eq_of_add_eq_zero {S : Type*} [CommSemiring S] {x y : S}
    (hx : x ∈ addInvSet S) (h : x + y = 0) : addInv hx = y :=
  add_inv_unique (add_addInv hx) h

/-- Zero always belongs to the additive-inverse locus `addInvSet S`. -/
theorem zero_mem_addInvSet (S : Type*) [CommSemiring S] : (0 : S) ∈ addInvSet S :=
  ⟨0, add_zero 0⟩

/-- The additive-inverse locus `addInvSet S` is closed under addition. -/
theorem add_mem_addInvSet {S : Type*} [CommSemiring S] {x y : S}
    (hx : x ∈ addInvSet S) (hy : y ∈ addInvSet S) : x + y ∈ addInvSet S := by
  refine ⟨addInv hx + addInv hy, ?_⟩
  calc
    (x + y) + (addInv hx + addInv hy) = (x + addInv hx) + (y + addInv hy) := by
      rw [add_assoc, ← add_assoc y, add_comm y (addInv hx), add_assoc, ← add_assoc]
    _ = 0 := by rw [add_addInv hx, add_addInv hy, add_zero]

/-- Left multiplication by any element of `S` preserves `addInvSet S`. -/
theorem mul_mem_addInvSet_left {S : Type*} [CommSemiring S] (r : S) {x : S}
    (hx : x ∈ addInvSet S) : r * x ∈ addInvSet S :=
  ⟨r * addInv hx, by rw [← mul_add, add_addInv hx, mul_zero]⟩

/-- Right multiplication by any element of `S` preserves `addInvSet S`. -/
theorem mul_mem_addInvSet_right {S : Type*} [CommSemiring S] {x : S}
    (hx : x ∈ addInvSet S) (r : S) : x * r ∈ addInvSet S := by
  rw [mul_comm]
  exact mul_mem_addInvSet_left r hx

/-- The additive-inverse locus `𝒱(S)` as an additive submonoid of `(S, +)`. -/
def addInvSubmonoid (S : Type*) [CommSemiring S] : AddSubmonoid S where
  carrier := addInvSet S
  add_mem' := by intro _ _ hx hy; exact add_mem_addInvSet hx hy
  zero_mem' := by exact zero_mem_addInvSet S

/-- The underlying set of `addInvSubmonoid S` is `addInvSet S`. -/
@[simp]
theorem coe_addInvSubmonoid (S : Type*) [CommSemiring S] :
    (addInvSubmonoid S : Set S) = addInvSet S :=
  rfl

/-- Membership in `addInvSubmonoid S` coincides with membership in `addInvSet S`. -/
@[simp]
theorem mem_addInvSubmonoid {S : Type*} [CommSemiring S] {x : S} :
    x ∈ addInvSubmonoid S ↔ x ∈ addInvSet S :=
  Iff.rfl

/-- The additive-inverse locus `𝒱(S)` as an ideal of `S`. -/
def addInvIdeal (S : Type*) [CommSemiring S] : Ideal S where
  carrier := addInvSet S
  add_mem' := by intro _ _ hx hy; exact add_mem_addInvSet hx hy
  zero_mem' := by exact zero_mem_addInvSet S
  smul_mem' := by intro r _ hx; exact mul_mem_addInvSet_left r hx

/-- The underlying set of `addInvIdeal S` is `addInvSet S`. -/
@[simp]
theorem coe_addInvIdeal (S : Type*) [CommSemiring S] :
    (addInvIdeal S : Set S) = addInvSet S :=
  rfl

/-- Membership in `addInvIdeal S` coincides with membership in `addInvSet S`. -/
@[simp]
theorem mem_addInvIdeal {S : Type*} [CommSemiring S] {x : S} :
    x ∈ addInvIdeal S ↔ x ∈ addInvSet S :=
  Iff.rfl

/-- The additive-inverse locus `addInvSet S` of a commutative semiring is always nonempty. -/
theorem addInvSet_nonempty (S : Type*) [CommSemiring S] : (addInvSet S).Nonempty :=
  ⟨0, zero_mem_addInvSet S⟩

/-- If a sum `s + s'` admits an additive inverse in `S`, then both `s` and `s'` admit additive
inverses in `S` (so `addInvIdeal S` is strongly subtractive). -/
theorem mem_addInvSet_of_add_mem {S : Type*} [CommSemiring S] {s s' : S}
    (h : s + s' ∈ addInvSet S) : s ∈ addInvSet S ∧ s' ∈ addInvSet S := by
  obtain ⟨w, hw⟩ := h
  refine ⟨⟨s' + w, ?_⟩, ⟨s + w, ?_⟩⟩
  · rwa [← add_assoc]
  · rw [← add_assoc, add_comm s' s]
    exact hw

/-- Every element of `S` has an additive inverse if and only if `addInvSet S = Set.univ`. -/
theorem forall_exists_add_eq_zero_iff_addInvSet_eq_univ (S : Type*) [CommSemiring S] :
    (∀ x : S, ∃ y : S, x + y = 0) ↔ addInvSet S = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- A commutative semiring `S` extends to a `CommRing` with the same `CommSemiring` structure if
and only if `addInvSet S = Set.univ`. -/
theorem nonempty_commRing_iff_addInvSet_eq_univ (S : Type*) [cs : CommSemiring S] :
    Nonempty {inst : CommRing S // inst.toCommSemiring = cs} ↔
      addInvSet S = Set.univ := by
  constructor
  · rintro ⟨⟨inst, hinst⟩⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    have hneg : @Add.add S inst.toAdd x (@Neg.neg S inst.toNeg x) = @Zero.zero S inst.toZero :=
      @add_neg_cancel S inst.toAddGroup x
    cases hinst
    exact ⟨@Neg.neg S inst.toNeg x, hneg⟩
  · intro h
    let negFn : S → S := fun x ↦ addInv (h ▸ Set.mem_univ x)
    let zsmulFn : ℤ → S → S :=
      @zsmulRec S ⟨0⟩ ⟨(· + ·)⟩ ⟨negFn⟩ cs.nsmul
    refine ⟨⟨{ cs with
      neg := negFn
      sub := fun a b ↦ a + negFn b
      sub_eq_add_neg := fun _ _ ↦ rfl
      zsmul := zsmulFn
      zsmul_zero' := fun a ↦ cs.nsmul_zero a
      zsmul_succ' := fun n a ↦ cs.nsmul_succ n a
      zsmul_neg' := fun _ _ ↦ rfl
      intCast := fun z ↦ match z with
        | Int.ofNat n => (n : S)
        | Int.negSucc n => negFn ((n + 1 : ℕ) : S)
      intCast_ofNat := fun _ ↦ rfl
      intCast_negSucc := fun _ ↦ rfl
      neg_add_cancel := fun x ↦ addInv_add (h ▸ Set.mem_univ x) }, rfl⟩⟩

/-! ### Section 2.1: Semisubtractive, subtractive, and strongly subtractive ideals -/

/-- An ideal `I` of a commutative semiring `S` is *semisubtractive* if every element of `I` that
has an additive inverse in `S` also has that additive inverse in `I`. -/
def IsSemisubtractive {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  ∀ ⦃x y : S⦄, x + y = 0 → x ∈ I → y ∈ I

/-- Unfolding characterization of `IsSemisubtractive`. -/
theorem isSemisubtractive_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsSemisubtractive I ↔ ∀ ⦃x y : S⦄, x + y = 0 → x ∈ I → y ∈ I :=
  Iff.rfl

/-- `I` is semisubtractive if and only if `addInv hx ∈ I` for every `x ∈ I` with
`hx : x ∈ addInvSet S`. -/
theorem isSemisubtractive_iff_addInv {S : Type*} [CommSemiring S] {I : Ideal S} :
    IsSemisubtractive I ↔ ∀ (x : S) (hx : x ∈ addInvSet S), x ∈ I → addInv hx ∈ I := by
  constructor
  · intro h x hx hxI
    exact h (add_addInv hx) hxI
  · intro h x y hxy hxI
    have hx : x ∈ addInvSet S := ⟨y, hxy⟩
    exact addInv_eq_of_add_eq_zero hx hxy ▸ h x hx hxI

/-- `I` is semisubtractive if and only if `x ∈ I ∩ addInvSet S` implies
`addInv _ ∈ I ∩ addInvSet S`. -/
theorem isSemisubtractive_iff_inter_addInvSet {S : Type*} [CommSemiring S] {I : Ideal S} :
    IsSemisubtractive I ↔
      ∀ (x : S) (hx : x ∈ (I : Set S) ∩ addInvSet S),
        addInv hx.2 ∈ (I : Set S) ∩ addInvSet S := by
  rw [isSemisubtractive_iff_addInv]
  exact ⟨fun h x hx ↦ ⟨h x hx.2 hx.1, addInv_mem_addInvSet hx.2⟩,
    fun h x hx hxI ↦ (h x ⟨hxI, hx⟩).1⟩

/-- An ideal `I` of a commutative semiring `S` is *strongly subtractive* (an `r`-ideal) if
`x + y ∈ I` implies both `x ∈ I` and `y ∈ I`. -/
def IsStronglySubtractive {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  ∀ ⦃x y : S⦄, x + y ∈ I → x ∈ I ∧ y ∈ I

/-- Unfolding characterization of `IsStronglySubtractive`. -/
theorem isStronglySubtractive_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsStronglySubtractive I ↔ ∀ ⦃x y : S⦄, x + y ∈ I → x ∈ I ∧ y ∈ I :=
  Iff.rfl

/-- The zero ideal `⊥` of a commutative semiring is semisubtractive. -/
@[simp]
theorem isSemisubtractive_bot {S : Type*} [CommSemiring S] :
    IsSemisubtractive (⊥ : Ideal S) := by
  intro x y hxy hx
  rw [Submodule.mem_bot] at hx ⊢
  subst hx
  simpa using hxy

/-- The unit ideal `⊤` of a commutative semiring is semisubtractive. -/
@[simp]
theorem isSemisubtractive_top {S : Type*} [CommSemiring S] :
    IsSemisubtractive (⊤ : Ideal S) :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- In a zerosumfree semiring (`addInvSet S = {0}`), every ideal is semisubtractive. -/
theorem isSemisubtractive_of_addInvSet_eq_zero {S : Type*} [CommSemiring S]
    (h : addInvSet S = {0}) (I : Ideal S) : IsSemisubtractive I := by
  intro x y hxy _
  have hy : y ∈ addInvSet S := ⟨x, by rw [add_comm, hxy]⟩
  rw [h, Set.mem_singleton_iff] at hy
  exact hy ▸ I.zero_mem

/-- When `addInvSet S = Set.univ`, every ideal of `S` is semisubtractive because `-x = (-1) * x`. -/
theorem isSemisubtractive_of_addInvSet_eq_univ {S : Type*} [CommSemiring S]
    (h : addInvSet S = Set.univ) (I : Ideal S) : IsSemisubtractive I := by
  obtain ⟨e, he⟩ : (1 : S) ∈ addInvSet S := h ▸ Set.mem_univ 1
  intro x y hxy hxI
  have hex : x + e * x = 0 := by
    calc
      x + e * x = 1 * x + e * x := by rw [one_mul]
      _ = (1 + e) * x := by rw [add_mul]
      _ = 0 := by rw [he, zero_mul]
  rw [← add_inv_unique hex hxy]
  exact I.mul_mem_left e hxI

/-- Every ideal of a commutative ring is semisubtractive. -/
theorem isSemisubtractive_of_commRing {R : Type*} [CommRing R] (I : Ideal R) :
    IsSemisubtractive I := by
  intro x y hxy hxI
  exact eq_neg_of_add_eq_zero_right hxy ▸ I.neg_mem hxI

/-! ### Proposition 2.2 & Remark 2.3: Closure properties of semisubtractive ideals -/

/-- Characterization of `Ideal.IsSubtractive` matching `SSI.tex:128` (`x ∈ I` and `x + y ∈ I`
imply `y ∈ I`). -/
theorem isSubtractive_iff {S : Type*} [CommSemiring S] {I : Ideal S} :
    I.IsSubtractive ↔ ∀ ⦃x y : S⦄, x ∈ I → x + y ∈ I → y ∈ I :=
  ⟨fun h x y hx hxy ↦ h.mem_of_add_mem (add_comm x y ▸ hxy) hx,
    fun h ↦ ⟨fun {x y} hxy hy ↦ h hy (add_comm x y ▸ hxy)⟩⟩

/-- Every strongly subtractive ideal is subtractive (`Ideal.IsSubtractive`). -/
theorem IsStronglySubtractive.isSubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsStronglySubtractive I) : I.IsSubtractive :=
  ⟨fun hxy _ ↦ (h hxy).1⟩

/-- Every subtractive ideal (`Ideal.IsSubtractive`) is semisubtractive. -/
theorem isSemisubtractive_of_isSubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : I.IsSubtractive) : IsSemisubtractive I :=
  fun x y hxy hx ↦ h.mem_of_add_mem (add_comm x y ▸ hxy.symm ▸ I.zero_mem) hx

/-- Every strongly subtractive ideal is semisubtractive. -/
theorem IsStronglySubtractive.isSemisubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsStronglySubtractive I) : IsSemisubtractive I :=
  isSemisubtractive_of_isSubtractive h.isSubtractive

/-- Ideal-product characterization of prime ideals in a commutative semiring: `P` is prime if and
only if `P ≠ ⊤` and `A * B ≤ P` implies `A ≤ P` or `B ≤ P` for all ideals `A, B`. -/
theorem isPrime_iff_ideal_mul_le {S : Type*} [CommSemiring S] {P : Ideal S} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ A B : Ideal S, A * B ≤ P → A ≤ P ∨ B ≤ P := by
  constructor
  · intro hP
    refine ⟨hP.ne_top, fun A B hAB ↦ ?_⟩
    by_contra! hnot
    obtain ⟨⟨a, haA, haP⟩, ⟨b, hbB, hbP⟩⟩ := Set.not_subset.mp hnot.1, Set.not_subset.mp hnot.2
    rcases hP.mem_or_mem (hAB (Submodule.mul_mem_mul haA hbB)) with ha | hb
    · exact haP ha
    · exact hbP hb
  · rintro ⟨hne, hmul⟩
    refine ⟨hne, fun {a b} hab ↦ ?_⟩
    have hspan : Ideal.span ({a} : Set S) * Ideal.span ({b} : Set S) ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    rcases hmul _ _ hspan with ha | hb
    · exact Or.inl ((Ideal.span_singleton_le_iff_mem P).mp ha)
    · exact Or.inr ((Ideal.span_singleton_le_iff_mem P).mp hb)

/-- Every prime ideal of a commutative semiring is semisubtractive. -/
theorem isSemisubtractive_of_isPrime {S : Type*} [CommSemiring S] {P : Ideal S}
    (hP : P.IsPrime) : IsSemisubtractive P := by
  intro x y hxy hxP
  have h1 : x * y + x * x = 0 := by rw [← mul_add, add_comm y x, hxy, mul_zero]
  have h2 : x * y + y * y = 0 := by rw [← add_mul, hxy, zero_mul]
  have hyy : y * y ∈ P := add_inv_unique h2 h1 ▸ P.mul_mem_left x hxP
  exact (hP.mem_or_mem hyy).elim id id

/-- An arbitrary indexed infimum of semisubtractive ideals is semisubtractive. -/
theorem isSemisubtractive_iInf {S : Type*} [CommSemiring S] {ι : Sort*} {f : ι → Ideal S}
    (hf : ∀ i, IsSemisubtractive (f i)) : IsSemisubtractive (⨅ i, f i) := by
  intro x y hxy hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hf i hxy (hx i)

/-- The infimum `sInf s` of any set `s` of semisubtractive ideals is semisubtractive. -/
theorem isSemisubtractive_sInf {S : Type*} [CommSemiring S] {s : Set (Ideal S)}
    (hs : ∀ I ∈ s, IsSemisubtractive I) : IsSemisubtractive (sInf s) := by
  intro x y hxy hx
  rw [Submodule.mem_sInf] at hx ⊢
  exact fun I hIs ↦ hs I hIs hxy (hx I hIs)

/-- The binary intersection `I ⊓ J` of two semisubtractive ideals is semisubtractive. -/
theorem IsSemisubtractive.inf {S : Type*} [CommSemiring S] {I J : Ideal S}
    (hI : IsSemisubtractive I) (hJ : IsSemisubtractive J) : IsSemisubtractive (I ⊓ J) :=
  fun _ _ hxy ⟨hxI, hxJ⟩ ↦ ⟨hI hxy hxI, hJ hxy hxJ⟩

/-- Auxiliary characterization of `sSup s` as finite sums of elements from members of `s`. -/
private theorem mem_sSup_iff_exists_list {S : Type*} [CommSemiring S] {s : Set (Ideal S)} {x : S} :
    x ∈ sSup s ↔ ∃ l : List S, (∀ a ∈ l, ∃ I ∈ s, a ∈ I) ∧ l.sum = x := by
  have hmul_sum : ∀ (r : S) (l : List S), (l.map (r * ·)).sum = r * l.sum := fun r l ↦ by
    induction l with
    | nil => simp
    | cons a l ih => simp [mul_add, ih]
  let L : Ideal S :=
    { carrier := {x : S | ∃ l : List S, (∀ a ∈ l, ∃ I ∈ s, a ∈ I) ∧ l.sum = x}
      zero_mem' := ⟨[], by simp, rfl⟩
      add_mem' := fun ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ ↦
        ⟨l₁ ++ l₂, fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a),
          by rw [List.sum_append, h₁, h₂]⟩
      smul_mem' := fun r _ ⟨l, hl, hx⟩ ↦
        ⟨l.map (r * ·), fun b hb ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          obtain ⟨I, hIs, haI⟩ := hl a ha
          exact ⟨I, hIs, I.mul_mem_left r haI⟩, by rw [hmul_sum, hx, smul_eq_mul]⟩ }
  suffices sSup s = L by rw [this]; rfl
  refine le_antisymm (sSup_le fun I hIs y hyI ↦ ⟨[y], fun a ha ↦ ?_, List.sum_singleton⟩) ?_
  · exact ⟨I, hIs, List.mem_singleton.mp ha ▸ hyI⟩
  · rintro y ⟨l, hl, rfl⟩
    induction l with
    | nil => exact (sSup s).zero_mem
    | cons a l ih =>
      obtain ⟨I, hIs, haI⟩ := hl a List.mem_cons_self
      rw [List.sum_cons]
      exact (sSup s).add_mem (le_sSup hIs haI) (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

/-- The supremum `sSup s` of any set `s` of semisubtractive ideals is semisubtractive. -/
theorem isSemisubtractive_sSup {S : Type*} [CommSemiring S] {s : Set (Ideal S)}
    (hs : ∀ I ∈ s, IsSemisubtractive I) : IsSemisubtractive (sSup s) := by
  intro x y hxy hx
  obtain ⟨l, hl, rfl⟩ := mem_sSup_iff_exists_list.mp hx
  clear hx
  induction l generalizing y with
  | nil =>
    rw [List.sum_nil, zero_add] at hxy
    exact hxy ▸ (sSup s).zero_mem
  | cons a l ih =>
    rw [List.sum_cons] at hxy
    obtain ⟨haV, hlV⟩ := mem_addInvSet_of_add_mem (s := a) (s' := l.sum) ⟨y, hxy⟩
    obtain ⟨I, hIs, haI⟩ := hl a List.mem_cons_self
    have hcancel : (a + l.sum) + (addInv haV + addInv hlV) = 0 := by
      rw [add_assoc, ← add_assoc l.sum, add_comm l.sum (addInv haV), add_assoc, ← add_assoc,
        add_addInv haV, add_addInv hlV, add_zero]
    rw [← add_inv_unique hcancel hxy]
    exact (sSup s).add_mem (le_sSup hIs (hs I hIs (add_addInv haV) haI))
      (ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) (add_addInv hlV))

/-- An arbitrary indexed supremum `⨆ i, f i` of semisubtractive ideals is semisubtractive. -/
theorem isSemisubtractive_iSup {S : Type*} [CommSemiring S] {ι : Sort*} {f : ι → Ideal S}
    (hf : ∀ i, IsSemisubtractive (f i)) : IsSemisubtractive (⨆ i, f i) := by
  rw [iSup]
  exact isSemisubtractive_sSup fun _ ⟨i, h⟩ ↦ h ▸ hf i

/-- The binary supremum `I ⊔ J` of two semisubtractive ideals is semisubtractive. -/
theorem IsSemisubtractive.sup {S : Type*} [CommSemiring S] {I J : Ideal S}
    (hI : IsSemisubtractive I) (hJ : IsSemisubtractive J) : IsSemisubtractive (I ⊔ J) := by
  intro x y hxy hx
  obtain ⟨a, haI, b, hbJ, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨haV, hbV⟩ := mem_addInvSet_of_add_mem (s := a) (s' := b) ⟨y, hxy⟩
  have hcancel : (a + b) + (addInv haV + addInv hbV) = 0 := by
    rw [add_assoc, ← add_assoc b, add_comm b (addInv haV), add_assoc, ← add_assoc,
      add_addInv haV, add_addInv hbV, add_zero]
  rw [← add_inv_unique hcancel hxy]
  exact Submodule.add_mem_sup (hI (add_addInv haV) haI) (hJ (add_addInv hbV) hbJ)

/-- The sum `I + J` of two semisubtractive ideals is semisubtractive. -/
theorem IsSemisubtractive.add {S : Type*} [CommSemiring S] {I J : Ideal S}
    (hI : IsSemisubtractive I) (hJ : IsSemisubtractive J) : IsSemisubtractive (I + J) :=
  Submodule.add_eq_sup I J ▸ hI.sup hJ

/-- Auxiliary commutative semiring `{c₀ + c_x x + c_y y + c_{xy} x y}` with `c₀, c_x, c_y : ℕ`,
`c_{xy} : ℤ`, and relations `x^2 = y^2 = 0`, isomorphic to the subsemiring of `ℤ[x, y]/(x^2, y^2)`
with nonnegative coefficients on `1, x, y`. -/
@[ext]
private structure BivarTruncSemiring where
  c0 : ℕ
  cx : ℕ
  cy : ℕ
  cxy : ℤ
  deriving DecidableEq

private instance : Zero BivarTruncSemiring := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One BivarTruncSemiring := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add BivarTruncSemiring :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.cx + b.cx, a.cy + b.cy, a.cxy + b.cxy⟩⟩
private instance : Mul BivarTruncSemiring :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0, a.c0 * b.cx + a.cx * b.c0, a.c0 * b.cy + a.cy * b.c0,
    (a.c0 : ℤ) * b.cxy + (a.cx : ℤ) * (b.cy : ℤ) +
      (a.cy : ℤ) * (b.cx : ℤ) + a.cxy * (b.c0 : ℤ)⟩⟩

@[simp] private theorem bivar_zero_c0 : (0 : BivarTruncSemiring).c0 = 0 := rfl
@[simp] private theorem bivar_zero_cx : (0 : BivarTruncSemiring).cx = 0 := rfl
@[simp] private theorem bivar_zero_cy : (0 : BivarTruncSemiring).cy = 0 := rfl
@[simp] private theorem bivar_zero_cxy : (0 : BivarTruncSemiring).cxy = 0 := rfl
@[simp] private theorem bivar_one_c0 : (1 : BivarTruncSemiring).c0 = 1 := rfl
@[simp] private theorem bivar_one_cx : (1 : BivarTruncSemiring).cx = 0 := rfl
@[simp] private theorem bivar_one_cy : (1 : BivarTruncSemiring).cy = 0 := rfl
@[simp] private theorem bivar_one_cxy : (1 : BivarTruncSemiring).cxy = 0 := rfl
@[simp] private theorem bivar_add_c0 (a b : BivarTruncSemiring) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private theorem bivar_add_cx (a b : BivarTruncSemiring) : (a + b).cx = a.cx + b.cx := rfl
@[simp] private theorem bivar_add_cy (a b : BivarTruncSemiring) : (a + b).cy = a.cy + b.cy := rfl
@[simp] private theorem bivar_add_cxy (a b : BivarTruncSemiring) :
    (a + b).cxy = a.cxy + b.cxy := rfl
@[simp] private theorem bivar_mul_c0 (a b : BivarTruncSemiring) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private theorem bivar_mul_cx (a b : BivarTruncSemiring) :
    (a * b).cx = a.c0 * b.cx + a.cx * b.c0 := rfl
@[simp] private theorem bivar_mul_cy (a b : BivarTruncSemiring) :
    (a * b).cy = a.c0 * b.cy + a.cy * b.c0 := rfl
@[simp] private theorem bivar_mul_cxy (a b : BivarTruncSemiring) :
    (a * b).cxy = (a.c0 : ℤ) * b.cxy + (a.cx : ℤ) * (b.cy : ℤ) +
      (a.cy : ℤ) * (b.cx : ℤ) + a.cxy * (b.c0 : ℤ) := rfl

private instance : CommSemiring BivarTruncSemiring where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial BivarTruncSemiring :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg BivarTruncSemiring.c0 h⟩⟩

/-- Counterexample showing that the product `I * J` of two semisubtractive ideals in a nontrivial
commutative semiring need not be semisubtractive. -/
theorem exists_semisubtractive_mul_not_isSemisubtractive :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I J : Ideal S),
      IsSemisubtractive I ∧ IsSemisubtractive J ∧ ¬ IsSemisubtractive (I * J) := by
  let I : Ideal BivarTruncSemiring :=
    { carrier := {a | a.c0 = 0 ∧ a.cy = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
        ⟨by change a.c0 + b.c0 = 0; omega, by change a.cy + b.cy = 0; omega⟩
      smul_mem' := fun r a ⟨h1, h2⟩ ↦
        ⟨by change r.c0 * a.c0 = 0; simp [h1],
          by change r.c0 * a.cy + r.cy * a.c0 = 0; simp [h1, h2]⟩ }
  let J : Ideal BivarTruncSemiring :=
    { carrier := {b | b.c0 = 0 ∧ b.cx = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
        ⟨by change a.c0 + b.c0 = 0; omega, by change a.cx + b.cx = 0; omega⟩
      smul_mem' := fun r b ⟨h1, h2⟩ ↦
        ⟨by change r.c0 * b.c0 = 0; simp [h1],
          by change r.c0 * b.cx + r.cx * b.c0 = 0; simp [h1, h2]⟩ }
  let K : Ideal BivarTruncSemiring :=
    { carrier := {z | z.c0 = 0 ∧ z.cx = 0 ∧ z.cy = 0 ∧ 0 ≤ z.cxy}
      zero_mem' := ⟨rfl, rfl, rfl, le_rfl⟩
      add_mem' := fun {a b} ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩ ↦
        ⟨by change a.c0 + b.c0 = 0; omega, by change a.cx + b.cx = 0; omega,
          by change a.cy + b.cy = 0; omega, add_nonneg h4 g4⟩
      smul_mem' := fun r z ⟨h1, h2, h3, h4⟩ ↦ by
        refine ⟨by change r.c0 * z.c0 = 0; simp [h1],
          by change r.c0 * z.cx + r.cx * z.c0 = 0; simp [h1, h2],
          by change r.c0 * z.cy + r.cy * z.c0 = 0; simp [h1, h3], ?_⟩
        change 0 ≤ (r.c0 : ℤ) * z.cxy + (r.cx : ℤ) * (z.cy : ℤ) +
          (r.cy : ℤ) * (z.cx : ℤ) + r.cxy * (z.c0 : ℤ)
        rw [h1, h2, h3]
        simpa using mul_nonneg (Nat.cast_nonneg r.c0) h4 }
  refine ⟨BivarTruncSemiring, inferInstance, inferInstance, I, J, ?_, ?_, ?_⟩
  · intro x y hxy _
    have hc0 : x.c0 + y.c0 = 0 := congrArg BivarTruncSemiring.c0 hxy
    have hcy : x.cy + y.cy = 0 := congrArg BivarTruncSemiring.cy hxy
    exact ⟨by omega, by omega⟩
  · intro x y hxy _
    have hc0 : x.c0 + y.c0 = 0 := congrArg BivarTruncSemiring.c0 hxy
    have hcx : x.cx + y.cx = 0 := congrArg BivarTruncSemiring.cx hxy
    exact ⟨by omega, by omega⟩
  · intro hmul
    have hIJ_le_K : I * J ≤ K := Submodule.mul_le.mpr fun a ⟨ha0, hay⟩ b ⟨hb0, hbx⟩ ↦ by
      refine ⟨by change a.c0 * b.c0 = 0; simp [ha0],
        by change a.c0 * b.cx + a.cx * b.c0 = 0; simp [ha0, hb0, hbx],
        by change a.c0 * b.cy + a.cy * b.c0 = 0; simp [ha0, hay, hb0], ?_⟩
      change 0 ≤ (a.c0 : ℤ) * b.cxy + (a.cx : ℤ) * (b.cy : ℤ) +
        (a.cy : ℤ) * (b.cx : ℤ) + a.cxy * (b.c0 : ℤ)
      rw [ha0, hay, hb0, hbx]
      simpa using mul_nonneg (Nat.cast_nonneg a.cx) (Nat.cast_nonneg b.cy)
    have hprod : (⟨0, 1, 0, 0⟩ : BivarTruncSemiring) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by decide
    have huv : (⟨0, 0, 0, 1⟩ : BivarTruncSemiring) ∈ I * J :=
      hprod ▸ Submodule.mul_mem_mul (⟨rfl, rfl⟩ : ⟨0, 1, 0, 0⟩ ∈ I) (⟨rfl, rfl⟩ : ⟨0, 0, 1, 0⟩ ∈ J)
    have hsum : (⟨0, 0, 0, 1⟩ : BivarTruncSemiring) + ⟨0, 0, 0, -1⟩ = 0 := by decide
    exact absurd (hIJ_le_K (hmul hsum huv)).2.2.2 (by decide)

/-- Repaired product closure for semisubtractive ideals: if `I` and `J` are semisubtractive ideals
and every generator product `a * b ∈ addInvSet S` (`a ∈ I`, `b ∈ J`) has `a ∈ addInvSet S` or
`b ∈ addInvSet S`, then `I * J` is semisubtractive. -/
theorem IsSemisubtractive.mul_of_mem_addInvSet_or {S : Type*} [CommSemiring S] {I J : Ideal S}
    (hI : IsSemisubtractive I) (hJ : IsSemisubtractive J)
    (hV : ∀ a ∈ I, ∀ b ∈ J, a * b ∈ addInvSet S → a ∈ addInvSet S ∨ b ∈ addInvSet S) :
    IsSemisubtractive (I * J) := by
  intro z w hzw hz
  revert w
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb w habw
    rcases hV a ha b hb ⟨w, habw⟩ with haV | hbV
    · have hcancel : a * b + addInv haV * b = 0 := by
        rw [← add_mul, add_addInv haV, zero_mul]
      rw [← add_inv_unique hcancel habw]
      exact Submodule.mul_mem_mul (hI (add_addInv haV) ha) hb
    · have hcancel : a * b + a * addInv hbV = 0 := by
        rw [← mul_add, add_addInv hbV, mul_zero]
      rw [← add_inv_unique hcancel habw]
      exact Submodule.mul_mem_mul ha (hJ (add_addInv hbV) hb)
  · intro x y hx hy w hxyw
    obtain ⟨hxV, hyV⟩ := mem_addInvSet_of_add_mem (s := x) (s' := y) ⟨w, hxyw⟩
    have hcancel : (x + y) + (addInv hxV + addInv hyV) = 0 := by
      calc
        (x + y) + (addInv hxV + addInv hyV) = (x + addInv hxV) + (y + addInv hyV) := by
          rw [add_assoc, ← add_assoc y, add_comm y (addInv hxV), add_assoc, ← add_assoc]
        _ = 0 := by rw [add_addInv hxV, add_addInv hyV, add_zero]
    rw [← add_inv_unique hcancel hxyw]
    exact (I * J).add_mem (hx (add_addInv hxV)) (hy (add_addInv hyV))

/-- If `I` is a semisubtractive ideal of `S` and `X` is any subset of `S`, then the colon ideal
`I.colon X` is semisubtractive. -/
theorem IsSemisubtractive.colon {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (X : Set S) : IsSemisubtractive (I.colon X) := by
  intro x y hxy hx
  rw [Submodule.mem_colon] at hx ⊢
  intro s hs
  have hxs : x * s + y * s = 0 := by rw [← add_mul, hxy, zero_mul]
  exact hI hxs (hx s hs)

/-- Iterated colon identity `((I : B) : C) = (I : B * C)` for ideals `I, B, C` of a commutative
semiring `S`. -/
theorem colon_colon_eq_colon_mul {S : Type*} [CommSemiring S] (I B C : Ideal S) :
    (I.colon (B : Set S)).colon (C : Set S) = I.colon ((B * C : Ideal S) : Set S) := by
  ext r
  simp only [Submodule.mem_colon, smul_eq_mul]
  constructor
  · intro h z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb c hc
      have hrcb : (r * c) * b ∈ I := h c hc b hb
      have heq : (r * c) * b = r * (b * c) := by ring
      exact heq ▸ hrcb
    · intro x y hx hy
      rw [mul_add]
      exact I.add_mem hx hy
  · intro h c hc b hb
    have hrbc : r * (b * c) ∈ I := h (b * c) (Submodule.mul_mem_mul hb hc)
    have heq : r * (b * c) = (r * c) * b := by ring
    exact heq ▸ hrbc

/-- Symmetry of iterated colon ideals: `((I : B) : C) = ((I : C) : B)`. -/
theorem colon_colon_comm {S : Type*} [CommSemiring S] (I B C : Ideal S) :
    (I.colon (B : Set S)).colon (C : Set S) = (I.colon (C : Set S)).colon (B : Set S) := by
  rw [colon_colon_eq_colon_mul, mul_comm B C, ← colon_colon_eq_colon_mul]

/-- Colon ideal of an indexed infimum of ideals: `(⨅ ω, A ω : B) = ⨅ ω, (A ω : B)`. -/
theorem iInf_colon_eq {S : Type*} [CommSemiring S] {Ω : Sort*} (A : Ω → Ideal S) (B : Ideal S) :
    (⨅ ω, A ω).colon (B : Set S) = ⨅ ω, (A ω).colon (B : Set S) := by
  ext r
  simp [Submodule.mem_colon]

/-- Colon ideal with a supremum of ideals: `(I : ⨆ l, B l) = ⨅ l, (I : B l)`. -/
theorem colon_iSup_ideal {S : Type*} [CommSemiring S] {ι : Sort*} (I : Ideal S)
    (B : ι → Ideal S) :
    I.colon ((⨆ l, B l : Ideal S) : Set S) = ⨅ l, I.colon (B l : Set S) := by
  rw [Submodule.iSup_eq_span, Ideal.colon_span, Submodule.colon_iUnion]

/-- For a semisubtractive ideal `I` and an ideal `B`, `(I : B)` is semisubtractive. -/
theorem IsSemisubtractive.colon_ideal {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (B : Ideal S) : IsSemisubtractive (I.colon (B : Set S)) :=
  hI.colon (B : Set S)

/-- For a semisubtractive ideal `I` and ideals `B, C`, `((I : B) : C)` is semisubtractive. -/
theorem IsSemisubtractive.colon_colon {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (B C : Ideal S) :
    IsSemisubtractive ((I.colon (B : Set S)).colon (C : Set S)) :=
  (hI.colon (B : Set S)).colon (C : Set S)

/-- For a semisubtractive ideal `I` and ideals `B, C`, `(I : B * C)` is semisubtractive. -/
theorem IsSemisubtractive.colon_mul {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (B C : Ideal S) :
    IsSemisubtractive (I.colon ((B * C : Ideal S) : Set S)) :=
  hI.colon ((B * C : Ideal S) : Set S)

/-- For a semisubtractive ideal `I` and ideals `B, C`, `((I : C) : B)` is semisubtractive. -/
theorem IsSemisubtractive.colon_colon_swap {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (B C : Ideal S) :
    IsSemisubtractive ((I.colon (C : Set S)).colon (B : Set S)) :=
  (hI.colon (C : Set S)).colon (B : Set S)

/-- For a family `A` of semisubtractive ideals and an ideal `B`, `(⨅ ω, A ω : B)` is
semisubtractive. -/
theorem isSemisubtractive_iInf_colon {S : Type*} [CommSemiring S] {Ω : Sort*} {A : Ω → Ideal S}
    (hA : ∀ ω, IsSemisubtractive (A ω)) (B : Ideal S) :
    IsSemisubtractive ((⨅ ω, A ω).colon (B : Set S)) :=
  (isSemisubtractive_iInf hA).colon (B : Set S)

/-- For a family `A` of semisubtractive ideals and an ideal `B`, `⨅ ω, (A ω : B)` is
semisubtractive. -/
theorem isSemisubtractive_iInf_of_colon {S : Type*} [CommSemiring S] {Ω : Sort*}
    {A : Ω → Ideal S} (hA : ∀ ω, IsSemisubtractive (A ω)) (B : Ideal S) :
    IsSemisubtractive (⨅ ω, (A ω).colon (B : Set S)) :=
  isSemisubtractive_iInf fun ω ↦ (hA ω).colon (B : Set S)

/-- For a semisubtractive ideal `I` and a family `B` of ideals, `(I : ⨆ l, B l)` is
semisubtractive. -/
theorem IsSemisubtractive.colon_iSup {S : Type*} [CommSemiring S] {Λ : Sort*} {I : Ideal S}
    (hI : IsSemisubtractive I) (B : Λ → Ideal S) :
    IsSemisubtractive (I.colon ((⨆ l, B l : Ideal S) : Set S)) :=
  hI.colon ((⨆ l, B l : Ideal S) : Set S)

/-- For a semisubtractive ideal `I` and a family `B` of ideals, `⨅ l, (I : B l)` is
semisubtractive. -/
theorem IsSemisubtractive.iInf_colon_family {S : Type*} [CommSemiring S] {Λ : Sort*}
    {I : Ideal S} (hI : IsSemisubtractive I) (B : Λ → Ideal S) :
    IsSemisubtractive (⨅ l, I.colon (B l : Set S)) :=
  isSemisubtractive_iInf fun l ↦ hI.colon (B l : Set S)

/-- For any subset `X` of a commutative semiring `S`, the annihilator `(⊥ : Ideal S).colon X` is a
semisubtractive ideal. -/
theorem isSemisubtractive_annihilator {S : Type*} [CommSemiring S] (X : Set S) :
    IsSemisubtractive ((⊥ : Ideal S).colon X) :=
  isSemisubtractive_bot.colon X

/-- For every ideal `I` of a commutative semiring `S`, its radical `I.radical` is a semisubtractive
ideal. -/
theorem isSemisubtractive_radical {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsSemisubtractive I.radical := by
  rw [Ideal.radical_eq_sInf]
  exact isSemisubtractive_sInf fun _ hJ ↦ isSemisubtractive_of_isPrime hJ.2

/-- If `I` is a semisubtractive ideal of `S`, then `I ⊓ nilradical S` is semisubtractive. -/
theorem IsSemisubtractive.inf_nilradical {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) : IsSemisubtractive (I ⊓ nilradical S) :=
  hI.inf (isSemisubtractive_radical (0 : Ideal S))

/-- The ideal `ℕ \ {1}` of the commutative semiring `ℕ`. -/
def natNeOneIdeal : Ideal ℕ where
  carrier := {n : ℕ | n ≠ 1}
  add_mem' := by
    intro a b ha hb
    change a ≠ 1 at ha
    change b ≠ 1 at hb
    change a + b ≠ 1
    omega
  zero_mem' := by decide
  smul_mem' := by
    intro r a ha h
    exact ha (Nat.eq_one_of_mul_eq_one_left h)

/-- Membership in `natNeOneIdeal` holds if and only if `n ≠ 1`. -/
@[simp]
theorem mem_natNeOneIdeal {n : ℕ} : n ∈ natNeOneIdeal ↔ n ≠ 1 :=
  Iff.rfl

/-- The ideal `ℕ \ {1}` of `ℕ` is semisubtractive. -/
theorem isSemisubtractive_natNeOneIdeal : IsSemisubtractive natNeOneIdeal := by
  intro x y hxy _
  rw [mem_natNeOneIdeal]
  omega

/-- The ideal `ℕ \ {1}` of `ℕ` is not subtractive (`2 ∈ ℕ \ {1}` and `2 + 1 = 3 ∈ ℕ \ {1}`, while
`1 ∉ ℕ \ {1}`, `SSI.tex:174–175`, Remark 2.3). -/
theorem not_isSubtractive_natNeOneIdeal : ¬ natNeOneIdeal.IsSubtractive := by
  intro h
  have h2 : (2 : ℕ) ∈ natNeOneIdeal := by simp
  have h3 : (1 + 2 : ℕ) ∈ natNeOneIdeal := by simp
  exact (mem_natNeOneIdeal.mp (h.mem_of_add_mem h3 h2)) rfl

/-- For every `m : ℕ`, the principal ideal `Ideal.span {m}` of `ℕ` is subtractive. -/
theorem isSubtractive_nat_span_singleton (m : ℕ) : (Ideal.span ({m} : Set ℕ)).IsSubtractive := by
  rw [isSubtractive_iff]
  intro x y hx hxy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hxy
  refine Ideal.mem_span_singleton.mpr ⟨b - a, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp at hb ⊢
    omega
  · have hle : a ≤ b := by
      by_contra hlt
      have hmul : m * b < m * a := Nat.mul_lt_mul_of_pos_left (by omega) hmpos
      omega
    rw [Nat.mul_sub_left_distrib]
    omega

/-- In `ℕ`, the ideal `Ideal.span {2}` is subtractive (`k`-ideal) but not strongly subtractive
(`r`-ideal), witnessing `strongly subtractive ⊊ subtractive` (`SSI.tex:83–86`). -/
theorem exists_isSubtractive_not_isStronglySubtractive :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I : Ideal S),
      I.IsSubtractive ∧ ¬ IsStronglySubtractive I := by
  refine ⟨ℕ, inferInstance, inferInstance, Ideal.span ({2} : Set ℕ),
    isSubtractive_nat_span_singleton 2, fun hstr ↦ ?_⟩
  have h2 : (1 + 1 : ℕ) ∈ Ideal.span ({2} : Set ℕ) :=
    Ideal.subset_span (Set.mem_singleton 2)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hstr h2).1
  omega

/-- Strict inclusions `{strongly subtractive} ⊂ {subtractive} ⊂ {semisubtractive}` on `Ideal ℕ`
(`SSI.tex:83–86` and Remark 2.3 `SSI.tex:174–175`). -/
theorem strict_subtractive_hierarchy_nat :
    {I : Ideal ℕ | IsStronglySubtractive I} ⊂ {I : Ideal ℕ | I.IsSubtractive} ∧
      {I : Ideal ℕ | I.IsSubtractive} ⊂ {I : Ideal ℕ | IsSemisubtractive I} := by
  refine ⟨⟨fun I hI ↦ hI.isSubtractive, fun hsub ↦ ?_⟩,
    ⟨fun I hI ↦ isSemisubtractive_of_isSubtractive hI, fun hsub ↦ ?_⟩⟩
  · have hmem : Ideal.span ({2} : Set ℕ) ∈ {I : Ideal ℕ | IsStronglySubtractive I} :=
      hsub (isSubtractive_nat_span_singleton 2)
    have h2 : (1 + 1 : ℕ) ∈ Ideal.span ({2} : Set ℕ) :=
      Ideal.subset_span (Set.mem_singleton 2)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hmem h2).1
    omega
  · exact not_isSubtractive_natNeOneIdeal (hsub isSemisubtractive_natNeOneIdeal)

/-- The sum `I + J` of two subtractive ideals need not be subtractive (`SSI.tex:175–176`,
Remark 2.3 citing `[Gol99, Example 6.19]`): in `ℕ`, `3ℕ` and `2ℕ` are subtractive while
`3ℕ + 2ℕ = ℕ \ {1}` is not subtractive. -/
theorem exists_isSubtractive_add_not_isSubtractive :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I J : Ideal S),
      I.IsSubtractive ∧ J.IsSubtractive ∧ ¬ (I + J).IsSubtractive := by
  let I : Ideal ℕ := Ideal.span ({3} : Set ℕ)
  let J : Ideal ℕ := Ideal.span ({2} : Set ℕ)
  refine ⟨ℕ, inferInstance, inferInstance, I, J,
    isSubtractive_nat_span_singleton 3, isSubtractive_nat_span_singleton 2, fun hIJ ↦ ?_⟩
  have h3 : (3 : ℕ) ∈ I + J := by
    rw [Submodule.add_eq_sup]
    exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton 3))
  have h2 : (2 : ℕ) ∈ I + J := by
    rw [Submodule.add_eq_sup]
    exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton 2))
  have h1 : (1 : ℕ) ∈ I + J := hIJ.mem_of_add_mem (by simpa using h3) h2
  rw [Submodule.add_eq_sup] at h1
  obtain ⟨a, haI, b, hbJ, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨k₁, rfl⟩ := Ideal.mem_span_singleton.mp haI
  obtain ⟨k₂, rfl⟩ := Ideal.mem_span_singleton.mp hbJ
  omega

/-- Auxiliary monoid semiring `ℕ[x]/(x³ - x)` represented on `ℕ × ℕ × ℕ`, used to witness failure
of multiplicative closure for subtractive ideals (`SSI.tex:175–176`, Remark 2.3). -/
@[ext]
private structure MonoidCubeNat where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  deriving DecidableEq

private instance : Zero MonoidCubeNat := ⟨⟨0, 0, 0⟩⟩
private instance : One MonoidCubeNat := ⟨⟨1, 0, 0⟩⟩
private instance : Add MonoidCubeNat :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
private instance : Mul MonoidCubeNat :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0,
    a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1,
    a.c0 * b.c2 + a.c2 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2⟩⟩

@[simp] private theorem mcn_zero_c0 : (0 : MonoidCubeNat).c0 = 0 := rfl
@[simp] private theorem mcn_zero_c1 : (0 : MonoidCubeNat).c1 = 0 := rfl
@[simp] private theorem mcn_zero_c2 : (0 : MonoidCubeNat).c2 = 0 := rfl
@[simp] private theorem mcn_one_c0 : (1 : MonoidCubeNat).c0 = 1 := rfl
@[simp] private theorem mcn_one_c1 : (1 : MonoidCubeNat).c1 = 0 := rfl
@[simp] private theorem mcn_one_c2 : (1 : MonoidCubeNat).c2 = 0 := rfl
@[simp] private theorem mcn_add_c0 (a b : MonoidCubeNat) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private theorem mcn_add_c1 (a b : MonoidCubeNat) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private theorem mcn_add_c2 (a b : MonoidCubeNat) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private theorem mcn_mul_c0 (a b : MonoidCubeNat) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private theorem mcn_mul_c1 (a b : MonoidCubeNat) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 := rfl
@[simp] private theorem mcn_mul_c2 (a b : MonoidCubeNat) :
    (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 := rfl

private instance : CommSemiring MonoidCubeNat where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial MonoidCubeNat :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg MonoidCubeNat.c0 h⟩⟩

/-- The product `I * J` of two subtractive ideals need not be subtractive (`SSI.tex:175–176`,
Remark 2.3 citing `[Gol99, Example 6.43]`): in `ℕ[x]/(x³ - x)`, the kernel `K` of `x ↦ -1 : ℤ` is
subtractive, yet `(2, 2, 0) + (0, 2, 2) = (2, 4, 2) ∈ K * K` and `(0, 2, 2) ∈ K * K` while
`(2, 2, 0) ∉ K * K`. -/
theorem exists_isSubtractive_mul_not_isSubtractive :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I J : Ideal S),
      I.IsSubtractive ∧ J.IsSubtractive ∧ ¬ (I * J).IsSubtractive := by
  let φ : MonoidCubeNat →+* ℤ :=
    { toFun := fun a ↦ (a.c0 : ℤ) - (a.c1 : ℤ) + (a.c2 : ℤ)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp; ring
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp; ring }
  let K : Ideal MonoidCubeNat := RingHom.ker φ
  have hKsub : K.IsSubtractive := by
    refine ⟨fun {x y} hxy hy ↦ ?_⟩
    rw [RingHom.mem_ker, map_add] at hxy
    rw [RingHom.mem_ker] at hy ⊢
    omega
  refine ⟨MonoidCubeNat, inferInstance, inferInstance, K, K, hKsub, hKsub, fun hmul ↦ ?_⟩
  have hle : ∀ w ∈ K * K, w.c0 ≤ w.c2 := fun w hw ↦
    Submodule.mul_induction_on hw
      (fun a ha b hb ↦ by
        have haK : (a.c0 : ℤ) - a.c1 + a.c2 = 0 := ha
        have hbK : (b.c0 : ℤ) - b.c1 + b.c2 = 0 := hb
        have ha1 : a.c0 ≤ a.c1 := by omega
        have hb1 : b.c0 ≤ b.c1 := by omega
        have hprod : a.c0 * b.c0 ≤ a.c1 * b.c1 := Nat.mul_le_mul ha1 hb1
        change a.c0 * b.c0 ≤ a.c0 * b.c2 + a.c2 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2
        omega)
      (fun x y hx hy ↦ Nat.add_le_add hx hy)
  let u : MonoidCubeNat := ⟨1, 1, 0⟩
  let v : MonoidCubeNat := ⟨0, 1, 1⟩
  have hu : u ∈ K := by
    rw [RingHom.mem_ker]
    decide
  have hv : v ∈ K := by
    rw [RingHom.mem_ker]
    decide
  have hp : (⟨0, 2, 2⟩ : MonoidCubeNat) ∈ K * K := by
    have huv : u * v = ⟨0, 2, 2⟩ := by decide
    exact huv ▸ Submodule.mul_mem_mul hu hv
  have hhp : (⟨2, 2, 0⟩ : MonoidCubeNat) + ⟨0, 2, 2⟩ ∈ K * K := by
    have huu : u * u + u * u = (⟨2, 2, 0⟩ : MonoidCubeNat) + ⟨0, 2, 2⟩ := by decide
    exact huu ▸ (K * K).add_mem (Submodule.mul_mem_mul hu hu) (Submodule.mul_mem_mul hu hu)
  have hh : (⟨2, 2, 0⟩ : MonoidCubeNat) ∈ K * K := hmul.mem_of_add_mem hhp hp
  exact absurd (hle _ hh) (by decide)

/-! ### Theorem 2.4: Complete lattice structure and modularity analysis on `ℐ_s(S)` -/

/-- A bundled semisubtractive ideal of a commutative semiring `S`, representing an element of
`ℐ_s(S)`. -/
@[ext]
structure SemisubtractiveIdeal (S : Type*) [CommSemiring S] where
  /-- The underlying ideal of `S`. -/
  toIdeal : Ideal S
  /-- Proof that `toIdeal` is semisubtractive. -/
  isSemisubtractive' : IsSemisubtractive toIdeal

/-- The underlying ideal of a bundled `SemisubtractiveIdeal` is semisubtractive. -/
theorem SemisubtractiveIdeal.isSemisubtractive {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) : IsSemisubtractive A.toIdeal :=
  A.isSemisubtractive'

/-- `SemisubtractiveIdeal S` is a `SetLike` family of subsets of `S`. -/
instance {S : Type*} [CommSemiring S] : SetLike (SemisubtractiveIdeal S) S where
  coe A := A.toIdeal
  coe_injective _ _ h := SemisubtractiveIdeal.ext (SetLike.coe_injective h)

/-- Inclusion order on `SemisubtractiveIdeal S` induced by `SetLike`. -/
instance {S : Type*} [CommSemiring S] : PartialOrder (SemisubtractiveIdeal S) :=
  .ofSetLike (SemisubtractiveIdeal S)

/-- The projection `SemisubtractiveIdeal.toIdeal` is injective. -/
theorem toIdeal_injective {S : Type*} [CommSemiring S] :
    Function.Injective (SemisubtractiveIdeal.toIdeal (S := S)) :=
  fun _ _ ↦ SemisubtractiveIdeal.ext

/-- Membership in `A.toIdeal` agrees with membership in `A`. -/
@[simp]
theorem mem_toIdeal {S : Type*} [CommSemiring S] {A : SemisubtractiveIdeal S} {x : S} :
    x ∈ A.toIdeal ↔ x ∈ A :=
  Iff.rfl

/-- Inclusion of underlying ideals agrees with the order on `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_le_toIdeal {S : Type*} [CommSemiring S] {A B : SemisubtractiveIdeal S} :
    A.toIdeal ≤ B.toIdeal ↔ A ≤ B :=
  Iff.rfl

/-- Strict inclusion of underlying ideals agrees with `<` on `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_lt_toIdeal {S : Type*} [CommSemiring S] {A B : SemisubtractiveIdeal S} :
    A.toIdeal < B.toIdeal ↔ A < B :=
  Iff.rfl

/-- `(ℐ_s(S), ⊆)` is a complete lattice in which `⊥`, `⊤`, `⊓`, `⊔`, `sInf`, and `sSup` all agree
with the corresponding operations in `Ideal S`. -/
instance {S : Type*} [CommSemiring S] : CompleteLattice (SemisubtractiveIdeal S) where
  __ := PartialOrder.ofSetLike (SemisubtractiveIdeal S)
  bot := ⟨⊥, by exact isSemisubtractive_bot⟩
  top := ⟨⊤, by exact isSemisubtractive_top⟩
  inf A B := ⟨A.toIdeal ⊓ B.toIdeal, by exact A.isSemisubtractive.inf B.isSemisubtractive⟩
  sup A B := ⟨A.toIdeal ⊔ B.toIdeal, by exact A.isSemisubtractive.sup B.isSemisubtractive⟩
  sInf s := ⟨⨅ A ∈ s, A.toIdeal, by
    exact isSemisubtractive_iInf fun A ↦ isSemisubtractive_iInf fun _ ↦ A.isSemisubtractive⟩
  sSup s := ⟨⨆ A ∈ s, A.toIdeal, by
    exact isSemisubtractive_iSup fun A ↦ isSemisubtractive_iSup fun _ ↦ A.isSemisubtractive⟩
  le_top _ := le_top (α := Ideal S)
  bot_le _ := bot_le (α := Ideal S)
  le_sup_left A B := le_sup_left (a := A.toIdeal) (b := B.toIdeal)
  le_sup_right A B := le_sup_right (a := A.toIdeal) (b := B.toIdeal)
  sup_le _ _ _ := sup_le (α := Ideal S)
  inf_le_left A B := inf_le_left (a := A.toIdeal) (b := B.toIdeal)
  inf_le_right A B := inf_le_right (a := A.toIdeal) (b := B.toIdeal)
  le_inf _ _ _ := le_inf (α := Ideal S)
  isLUB_sSup s :=
    ⟨fun A hA ↦ le_iSup₂ (f := fun (B : SemisubtractiveIdeal S) (_ : B ∈ s) ↦ B.toIdeal) A hA,
      fun _ hB ↦ iSup₂_le (f := fun (B : SemisubtractiveIdeal S) (_ : B ∈ s) ↦ B.toIdeal)
        fun A hA ↦ hB hA⟩
  isGLB_sInf s :=
    ⟨fun A hA ↦ iInf₂_le (f := fun (B : SemisubtractiveIdeal S) (_ : B ∈ s) ↦ B.toIdeal) A hA,
      fun _ hB ↦ le_iInf₂ (f := fun (B : SemisubtractiveIdeal S) (_ : B ∈ s) ↦ B.toIdeal)
        fun A hA ↦ hB hA⟩

/-- Underlying ideal of `⊥ : SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_bot {S : Type*} [CommSemiring S] :
    (⊥ : SemisubtractiveIdeal S).toIdeal = ⊥ :=
  rfl

/-- Underlying ideal of `⊤ : SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_top {S : Type*} [CommSemiring S] :
    (⊤ : SemisubtractiveIdeal S).toIdeal = ⊤ :=
  rfl

/-- Underlying ideal of `A ⊓ B` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_inf {S : Type*} [CommSemiring S] (A B : SemisubtractiveIdeal S) :
    (A ⊓ B).toIdeal = A.toIdeal ⊓ B.toIdeal :=
  rfl

/-- Underlying ideal of `A ⊔ B` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_sup {S : Type*} [CommSemiring S] (A B : SemisubtractiveIdeal S) :
    (A ⊔ B).toIdeal = A.toIdeal ⊔ B.toIdeal :=
  rfl

/-- Underlying ideal of `sInf s` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_sInf {S : Type*} [CommSemiring S] (s : Set (SemisubtractiveIdeal S)) :
    (sInf s).toIdeal = ⨅ A ∈ s, A.toIdeal :=
  rfl

/-- Underlying ideal of `sSup s` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_sSup {S : Type*} [CommSemiring S] (s : Set (SemisubtractiveIdeal S)) :
    (sSup s).toIdeal = ⨆ A ∈ s, A.toIdeal :=
  rfl

/-- Underlying ideal of an indexed infimum `⨅ i, f i` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_iInf {S : Type*} [CommSemiring S] {ι : Sort*}
    (f : ι → SemisubtractiveIdeal S) :
    (⨅ i, f i).toIdeal = ⨅ i, (f i).toIdeal := by
  rw [iInf, toIdeal_sInf, iInf_range]

/-- Underlying ideal of an indexed supremum `⨆ i, f i` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem toIdeal_iSup {S : Type*} [CommSemiring S] {ι : Sort*}
    (f : ι → SemisubtractiveIdeal S) :
    (⨆ i, f i).toIdeal = ⨆ i, (f i).toIdeal := by
  rw [iSup, toIdeal_sSup, iSup_range]

/-- When `S` is a nontrivial commutative semiring, `SemisubtractiveIdeal S` is nontrivial. -/
instance nontrivial_semisubtractiveIdeal {S : Type*} [CommSemiring S] [Nontrivial S] :
    Nontrivial (SemisubtractiveIdeal S) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg SemisubtractiveIdeal.toIdeal h)⟩⟩

/-- Counterexample showing that `SemisubtractiveIdeal ℕ` is not a modular lattice: taking
`A = {0, 3} ∪ {n | 6 ≤ n}`, `B = {0, 3, 5} ∪ {n | 6 ≤ n}`, and `C = Ideal.span {2}`, one has
`A ≤ B` and `5 ∈ (A ⊔ C) ⊓ B`, whereas `5 ∉ A ⊔ (C ⊓ B)`. -/
theorem not_isModularLattice_semisubtractiveIdeal_nat :
    ¬ IsModularLattice (SemisubtractiveIdeal ℕ) := by
  intro hmod
  have hVnat : addInvSet ℕ = {0} := by
    ext n
    simp only [mem_addInvSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hn ↦ ⟨0, by omega⟩⟩
  let A_id : Ideal ℕ :=
    { carrier := {n : ℕ | n = 0 ∨ n = 3 ∨ 6 ≤ n}
      zero_mem' := Or.inl rfl
      add_mem' := fun {x y} hx hy ↦ by
        change x + y = 0 ∨ x + y = 3 ∨ 6 ≤ x + y
        rcases hx with rfl | rfl | hx6 <;> rcases hy with rfl | rfl | hy6 <;> omega
      smul_mem' := fun r x hx ↦ by
        change r * x = 0 ∨ r * x = 3 ∨ 6 ≤ r * x
        rcases r with _ | _ | r
        · simp
        · simpa using hx
        · rcases hx with rfl | rfl | hx6
          · simp
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inr (le_trans (by decide : 6 ≤ 2 * 6)
              (Nat.mul_le_mul (by omega) hx6))) }
  let B_id : Ideal ℕ :=
    { carrier := {n : ℕ | n = 0 ∨ n = 3 ∨ n = 5 ∨ 6 ≤ n}
      zero_mem' := Or.inl rfl
      add_mem' := fun {x y} hx hy ↦ by
        change x + y = 0 ∨ x + y = 3 ∨ x + y = 5 ∨ 6 ≤ x + y
        rcases hx with rfl | rfl | rfl | hx6 <;> rcases hy with rfl | rfl | rfl | hy6 <;> omega
      smul_mem' := fun r x hx ↦ by
        change r * x = 0 ∨ r * x = 3 ∨ r * x = 5 ∨ 6 ≤ r * x
        rcases r with _ | _ | r
        · simp
        · simpa using hx
        · rcases hx with rfl | rfl | rfl | hx6
          · simp
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inr (Or.inr (le_trans (by decide : 6 ≤ 2 * 6)
              (Nat.mul_le_mul (by omega) hx6)))) }
  let A : SemisubtractiveIdeal ℕ := ⟨A_id, isSemisubtractive_of_addInvSet_eq_zero hVnat A_id⟩
  let B : SemisubtractiveIdeal ℕ := ⟨B_id, isSemisubtractive_of_addInvSet_eq_zero hVnat B_id⟩
  let C : SemisubtractiveIdeal ℕ :=
    ⟨Ideal.span ({2} : Set ℕ), isSemisubtractive_of_addInvSet_eq_zero hVnat _⟩
  have hAB : A ≤ B := fun _ hn ↦ by
    rcases hn with rfl | rfl | hn6
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr hn6))
  have hmod_eq : (A ⊔ C) ⊓ B = A ⊔ (C ⊓ B) :=
    @sup_inf_assoc_of_le (SemisubtractiveIdeal ℕ) _ hmod A C B hAB
  have h5_lhs : (5 : ℕ) ∈ ((A ⊔ C) ⊓ B).toIdeal :=
    ⟨Submodule.add_mem_sup (s := 3) (t := 2) (Or.inr (Or.inl rfl))
      (Ideal.subset_span (Set.mem_singleton 2)), Or.inr (Or.inr (Or.inl rfl))⟩
  rw [hmod_eq, toIdeal_sup] at h5_lhs
  obtain ⟨a, haA, d, ⟨hdC, hdB⟩, had⟩ := Submodule.mem_sup.mp h5_lhs
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hdC
  have hd0 : 2 * k = 0 := by rcases hdB with h0 | h3 | h5 | h6 <;> omega
  have ha5 : a = 5 := by omega
  subst ha5
  rcases haA with h0 | h3 | h6 <;> omega

/-- Modularity identity `(A ⊔ C) ⊓ B = A ⊔ (C ⊓ B)` for semisubtractive ideals `A ≤ B` when `B` is
subtractive. -/
theorem sup_inf_assoc_of_isSubtractive {S : Type*} [CommSemiring S]
    {A B : SemisubtractiveIdeal S} (C : SemisubtractiveIdeal S) (hAB : A ≤ B)
    (hB : B.toIdeal.IsSubtractive) : (A ⊔ C) ⊓ B = A ⊔ (C ⊓ B) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le hAB inf_le_right))
  rw [← toIdeal_le_toIdeal, toIdeal_inf, toIdeal_sup, toIdeal_sup, toIdeal_inf]
  intro x ⟨hxAC, hxB⟩
  obtain ⟨s, hsA, t, htC, rfl⟩ := Submodule.mem_sup.mp hxAC
  exact Submodule.add_mem_sup hsA ⟨htC, hB.mem_of_add_mem (add_comm s t ▸ hxB) (hAB hsA)⟩

/-- Modularity identity `(A ⊔ C) ⊓ B = A ⊔ (C ⊓ B)` for semisubtractive ideals `A ≤ B` when every
element of `A` admits an additive inverse in `S`. -/
theorem sup_inf_assoc_of_subset_addInvSet {S : Type*} [CommSemiring S]
    {A B : SemisubtractiveIdeal S} (C : SemisubtractiveIdeal S) (hAB : A ≤ B)
    (hA : (A : Set S) ⊆ addInvSet S) : (A ⊔ C) ⊓ B = A ⊔ (C ⊓ B) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le hAB inf_le_right))
  rw [← toIdeal_le_toIdeal, toIdeal_inf, toIdeal_sup, toIdeal_sup, toIdeal_inf]
  intro x ⟨hxAC, hxB⟩
  obtain ⟨s, hsA, t, htC, rfl⟩ := Submodule.mem_sup.mp hxAC
  have hsV : s ∈ addInvSet S := hA hsA
  have hnegB : addInv hsV ∈ B.toIdeal := B.isSemisubtractive (add_addInv hsV) (hAB hsA)
  have htB : t ∈ B.toIdeal := by
    have hst : addInv hsV + (s + t) = t := by
      rw [← add_assoc, addInv_add hsV, zero_add]
    exact hst ▸ B.toIdeal.add_mem hnegB hxB
  exact Submodule.add_mem_sup hsA ⟨htC, htB⟩

/-- If every semisubtractive ideal of `S` is subtractive, then `SemisubtractiveIdeal S` is a modular
lattice. -/
theorem isModularLattice_semisubtractiveIdeal_of_forall_isSubtractive {S : Type*} [CommSemiring S]
    (h : ∀ B : SemisubtractiveIdeal S, B.toIdeal.IsSubtractive) :
    IsModularLattice (SemisubtractiveIdeal S) :=
  ⟨fun {A} C {B} hAB ↦ (sup_inf_assoc_of_isSubtractive (A := A) (B := B) C hAB (h B)).le⟩

/-- When `addInvSet S = Set.univ` (i.e., `S` is a ring), `SemisubtractiveIdeal S` is a modular
lattice. -/
theorem isModularLattice_semisubtractiveIdeal_of_addInvSet_eq_univ {S : Type*} [CommSemiring S]
    (h : addInvSet S = Set.univ) : IsModularLattice (SemisubtractiveIdeal S) :=
  ⟨fun {A} C {B} hAB ↦
    (sup_inf_assoc_of_subset_addInvSet (A := A) (B := B) C hAB (by simp [h])).le⟩

/-! ### Proposition 2.5: Existence of maximal semisubtractive ideals -/

/-- A bundled semisubtractive ideal `M` is maximal (`IsCoatom M`) if and only if `M ≠ ⊤` and no
proper semisubtractive ideal strictly contains `M`. -/
theorem isCoatom_semisubtractiveIdeal_iff {S : Type*} [CommSemiring S]
    {M : SemisubtractiveIdeal S} :
    IsCoatom M ↔ M ≠ ⊤ ∧ ∀ B : SemisubtractiveIdeal S, M < B → B = ⊤ :=
  Iff.rfl

/-- Every proper bundled semisubtractive ideal `A ≠ ⊤` is contained in a maximal semisubtractive
ideal `M`. -/
theorem exists_maximal_semisubtractiveIdeal_le {S : Type*} [CommSemiring S]
    {A : SemisubtractiveIdeal S} (hA : A ≠ ⊤) :
    ∃ M : SemisubtractiveIdeal S, IsCoatom M ∧ A ≤ M := by
  have hAi : A.toIdeal ≠ ⊤ := fun h ↦ hA (SemisubtractiveIdeal.ext h)
  obtain ⟨m, hmMax, hAm⟩ := Ideal.exists_le_maximal A.toIdeal hAi
  let M : SemisubtractiveIdeal S := ⟨m, isSemisubtractive_of_isPrime hmMax.isPrime⟩
  refine ⟨M, ?_, toIdeal_le_toIdeal.mp hAm⟩
  rw [isCoatom_semisubtractiveIdeal_iff]
  refine ⟨fun h ↦ hmMax.ne_top (congrArg SemisubtractiveIdeal.toIdeal h), fun B hMB ↦ ?_⟩
  exact SemisubtractiveIdeal.ext (hmMax.out.2 B.toIdeal (toIdeal_lt_toIdeal.mpr hMB))

/-- Unbundled form: every proper semisubtractive ideal `I ≠ ⊤` of `S` is contained in a proper
semisubtractive ideal `M` that is maximal among proper semisubtractive ideals of `S`. -/
theorem exists_maximal_isSemisubtractive_le {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) (hne : I ≠ ⊤) :
    ∃ M : Ideal S, IsSemisubtractive M ∧ M ≠ ⊤ ∧ I ≤ M ∧
      ∀ J : Ideal S, IsSemisubtractive J → M < J → J = ⊤ := by
  obtain ⟨M, hMco, hIM⟩ :=
    exists_maximal_semisubtractiveIdeal_le (A := ⟨I, hI⟩)
      (fun h ↦ hne (congrArg SemisubtractiveIdeal.toIdeal h))
  rw [isCoatom_semisubtractiveIdeal_iff] at hMco
  refine ⟨M.toIdeal, M.isSemisubtractive, fun h ↦ hMco.1 (SemisubtractiveIdeal.ext h),
    toIdeal_le_toIdeal.mpr hIM, ?_⟩
  intro J hJ hMJ
  exact congrArg SemisubtractiveIdeal.toIdeal (hMco.2 ⟨J, hJ⟩ (toIdeal_lt_toIdeal.mp hMJ))

end Papers.arxiv_2409_16192
