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

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2409_16192.GolanClosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subclasses of Semisubtractive Ideals: `s`-Irreducibility and `s`-Strong Irreducibility

This module formalizes Section 2.4 ("Subclasses of `ℐ_s(S)`") of Amartya Goswami,
"On semisubtractive ideals of semirings" (`arXiv:2409.16192v1`), under standard Lean axioms.

We introduce `s`-irreducible (`IsSIrreducible`) and `s`-strongly irreducible
(`IsSStronglyIrreducible`) ideals alongside ideal-lattice irreducibility (`IsIdealIrreducible`),
strong irreducibility (`IsIdealStronglyIrreducible`), and arithmetic semirings
(`IsArithmeticSemiring`). We establish the unconditional directions and sharp repaired forms of
the comparison, elementwise, Zorn representation, Noetherian finite-decomposition, minimal
overideal, and arithmetic-semiring theorems, together with explicit counterexamples on nonnegative
rational truncated polynomial semirings where unguarded claims fail.

## Main declarations

- `Papers.arxiv_2409_16192.IsSIrreducible`,
  `Papers.arxiv_2409_16192.IsSStronglyIrreducible`: `s`-irreducible and `s`-strongly
  irreducible ideals.
- `Papers.arxiv_2409_16192.IsIdealIrreducible`,
  `Papers.arxiv_2409_16192.IsIdealStronglyIrreducible`,
  `Papers.arxiv_2409_16192.IsArithmeticSemiring`: irreducibility, strong irreducibility, and
  distributivity in the full ideal lattice `Ideal S`.
- `Papers.arxiv_2409_16192.exists_isSStronglyIrreducible_not_isIdealIrreducible`,
  `Papers.arxiv_2409_16192.isSIrreducible_iff_of_golanClosure_inf`,
  `Papers.arxiv_2409_16192.isSStronglyIrreducible_iff_of_golanClosure_inf`: counterexample and
  repaired comparison theorems between `ℐ_s(S)`- and `Ideal S`-irreducibility.
- `Papers.arxiv_2409_16192.exists_not_isSStronglyIrreducible_forall_golanClosure_span_inf_le`,
  `Papers.arxiv_2409_16192.isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le`:
  elementwise Golan-closure characterization of `s`-strong irreducibility.
- `Papers.arxiv_2409_16192.exists_isSIrreducible_le_and_notMem`,
  `Papers.arxiv_2409_16192.eq_sInf_isSIrreducible`,
  `Papers.arxiv_2409_16192.eq_sInf_isSIrreducible_ne_top`: separation and intersection
  representation of semisubtractive ideals by `s`-irreducible ideals.
- `Papers.arxiv_2409_16192.exists_finset_inf_isSIrreducible_of_wellFoundedGT`,
  `Papers.arxiv_2409_16192.exists_finset_inf_isSIrreducible`: finite intersection representation
  under ascending chain condition on `SemisubtractiveIdeal S` and for `[IsNoetherianRing S]`.
- `Papers.arxiv_2409_16192.exists_minimal_isSStronglyIrreducible_le`: minimal `s`-strongly
  irreducible overideals of proper semisubtractive ideals.
- `Papers.arxiv_2409_16192.isSIrreducible_iff_isSStronglyIrreducible_of_isArithmeticSemiring`,
  the non-arithmetic `TruncDegTwoRatNonneg` counterexample,
  `Papers.arxiv_2409_16192.forall_isSIrreducible_imp_isSStronglyIrreducible_iff_distrib`,
  `Papers.arxiv_2409_16192.eq_sInf_isSStronglyIrreducible_of_isArithmeticSemiring`:
  characterization of distributivity of `SemisubtractiveIdeal S` and representation in arithmetic
  semirings.

## Source correspondence

- Section 2.4 definitions: `IsSIrreducible`, `IsSStronglyIrreducible`,
  `IsSStronglyIrreducible.isSIrreducible`, `isSStronglyIrreducible_top`, `isSIrreducible_top`,
  `isSStronglyIrreducible_of_isPrime`, `IsIdealIrreducible`, `IsIdealStronglyIrreducible`,
  `IsArithmeticSemiring`.
- Theorem 2.15: `isSIrreducible_of_isIdealIrreducible`,
  `isSStronglyIrreducible_of_isIdealStronglyIrreducible`,
  `exists_isSStronglyIrreducible_not_isIdealIrreducible`,
  `isSIrreducible_iff_of_golanClosure_inf`,
  `isSStronglyIrreducible_iff_of_golanClosure_inf`.
- Proposition 2.16:
  `exists_not_isSStronglyIrreducible_forall_golanClosure_span_inf_le`,
  `isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le`,
  `isSStronglyIrreducible_iff_isSemisubtractive_and_forall_golanClosure_span`.
- Lemma 2.17 & Proposition 2.18: `exists_isSIrreducible_le_and_notMem`,
  `eq_sInf_isSIrreducible`, `eq_sInf_isSIrreducible_ne_top`,
  `eq_sInf_isSIrreducible_of_isSubtractive`.
- Proposition 2.19: `semisubtractiveIdeal_wellFoundedGT`,
  `exists_finset_inf_isSIrreducible_of_wellFoundedGT`, `exists_finset_inf_isSIrreducible`.
- Proposition 2.20: `exists_minimal_isSStronglyIrreducible_le`.
- Theorem 2.21 & Corollary 2.22:
  `isSIrreducible_iff_isSStronglyIrreducible_of_isArithmeticSemiring`,
  `exists_forall_isSIrreducible_isSStronglyIrreducible_not_isArithmeticSemiring`,
  `forall_isSIrreducible_imp_isSStronglyIrreducible_iff_distrib`,
  `eq_sInf_isSStronglyIrreducible_of_isArithmeticSemiring`.

## Formalization Notes

Three statements in Section 2.4 of `arXiv:2409.16192v1` require clarification or additional
hypotheses for general commutative semirings:

1. **Theorem 2.15**: an `s`-strongly irreducible (hence `s`-irreducible) ideal
   need not be irreducible or strongly irreducible in `Ideal S`
   (`exists_isSStronglyIrreducible_not_isIdealIrreducible`), because `golanClosure` need not
   commute with binary intersections; repaired under binary intersection preservation of
   `golanClosure` (`isSIrreducible_iff_of_golanClosure_inf`,
   `isSStronglyIrreducible_iff_of_golanClosure_inf`).
2. **Proposition 2.16**: the elementwise `golanClosure` condition does not imply
   `IsSStronglyIrreducible C` unless `C` is assumed semisubtractive
   (`exists_not_isSStronglyIrreducible_forall_golanClosure_span_inf_le`); repaired under
   `IsSemisubtractive C` (`isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le`) and via
   `isSStronglyIrreducible_iff_isSemisubtractive_and_forall_golanClosure_span`.
3. **Theorem 2.21**: the implication `IsSIrreducible → IsSStronglyIrreducible` holds whenever
   `IsArithmeticSemiring S` (`isSIrreducible_iff_isSStronglyIrreducible_of_isArithmeticSemiring`),
   but its converse fails for general commutative semirings
   (`exists_forall_isSIrreducible_isSStronglyIrreducible_not_isArithmeticSemiring`), as it
   characterizes distributivity of the sublattice `SemisubtractiveIdeal S` rather than `Ideal S`
   (`forall_isSIrreducible_imp_isSStronglyIrreducible_iff_distrib`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Section 2.4 definitions: `s`-irreducible, `s`-strongly irreducible, and arithmetic -/

/-- A semisubtractive ideal `I` of a commutative semiring `S` is *`s`-irreducible* if whenever
`B₁ ⊓ B₂ = I` for semisubtractive ideals `B₁, B₂` of `S`, either `B₁ = I` or `B₂ = I`. -/
def IsSIrreducible {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  IsSemisubtractive I ∧
    ∀ ⦃B₁ B₂ : Ideal S⦄, IsSemisubtractive B₁ → IsSemisubtractive B₂ → B₁ ⊓ B₂ = I →
      B₁ = I ∨ B₂ = I

/-- Unfolding characterization of `IsSIrreducible`. -/
theorem isSIrreducible_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsSIrreducible I ↔ IsSemisubtractive I ∧
      ∀ ⦃B₁ B₂ : Ideal S⦄, IsSemisubtractive B₁ → IsSemisubtractive B₂ → B₁ ⊓ B₂ = I →
        B₁ = I ∨ B₂ = I :=
  Iff.rfl

/-- An `s`-irreducible ideal is semisubtractive. -/
theorem IsSIrreducible.isSemisubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsSIrreducible I) : IsSemisubtractive I :=
  h.1

/-- A semisubtractive ideal `I` of a commutative semiring `S` is *`s`-strongly irreducible* if
whenever `B₁ ⊓ B₂ ≤ I` for semisubtractive ideals `B₁, B₂` of `S`, either `B₁ ≤ I` or `B₂ ≤ I`. -/
def IsSStronglyIrreducible {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  IsSemisubtractive I ∧
    ∀ ⦃B₁ B₂ : Ideal S⦄, IsSemisubtractive B₁ → IsSemisubtractive B₂ → B₁ ⊓ B₂ ≤ I →
      B₁ ≤ I ∨ B₂ ≤ I

/-- Unfolding characterization of `IsSStronglyIrreducible`. -/
theorem isSStronglyIrreducible_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsSStronglyIrreducible I ↔ IsSemisubtractive I ∧
      ∀ ⦃B₁ B₂ : Ideal S⦄, IsSemisubtractive B₁ → IsSemisubtractive B₂ → B₁ ⊓ B₂ ≤ I →
        B₁ ≤ I ∨ B₂ ≤ I :=
  Iff.rfl

/-- An `s`-strongly irreducible ideal is semisubtractive. -/
theorem IsSStronglyIrreducible.isSemisubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsSStronglyIrreducible I) : IsSemisubtractive I :=
  h.1

/-- Every `s`-strongly irreducible ideal is `s`-irreducible. -/
theorem IsSStronglyIrreducible.isSIrreducible {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsSStronglyIrreducible I) : IsSIrreducible I := by
  refine ⟨h.1, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
  rcases h.2 hB₁ hB₂ hinf.le with h1 | h2
  · exact Or.inl (le_antisymm h1 (hinf ▸ inf_le_left))
  · exact Or.inr (le_antisymm h2 (hinf ▸ inf_le_right))

/-- The unit ideal `⊤` is `s`-strongly irreducible. -/
@[simp]
theorem isSStronglyIrreducible_top {S : Type*} [CommSemiring S] :
    IsSStronglyIrreducible (⊤ : Ideal S) :=
  ⟨isSemisubtractive_top, fun _ _ _ _ _ ↦ Or.inl le_top⟩

/-- The unit ideal `⊤` is `s`-irreducible. -/
@[simp]
theorem isSIrreducible_top {S : Type*} [CommSemiring S] :
    IsSIrreducible (⊤ : Ideal S) :=
  isSStronglyIrreducible_top.isSIrreducible

/-- Every prime ideal of a commutative semiring is `s`-strongly irreducible. -/
theorem isSStronglyIrreducible_of_isPrime {S : Type*} [CommSemiring S] {P : Ideal S}
    (hP : P.IsPrime) : IsSStronglyIrreducible P := by
  refine ⟨isSemisubtractive_of_isPrime hP, fun B₁ B₂ _ _ hinf ↦ ?_⟩
  have hmul : B₁ * B₂ ≤ P := le_trans Ideal.mul_le_inf hinf
  exact (isPrime_iff_ideal_mul_le.mp hP).2 B₁ B₂ hmul

/-- Every prime ideal of a commutative semiring is `s`-irreducible. -/
theorem isSIrreducible_of_isPrime {S : Type*} [CommSemiring S] {P : Ideal S} (hP : P.IsPrime) :
    IsSIrreducible P :=
  (isSStronglyIrreducible_of_isPrime hP).isSIrreducible

/-- An ideal `I` of a commutative semiring `S` is *irreducible* in `Ideal S` if whenever
`A ⊓ B = I` for ideals `A, B` of `S`, either `A = I` or `B = I`. -/
def IsIdealIrreducible {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  ∀ ⦃A B : Ideal S⦄, A ⊓ B = I → A = I ∨ B = I

/-- Unfolding characterization of `IsIdealIrreducible`. -/
theorem isIdealIrreducible_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsIdealIrreducible I ↔ ∀ ⦃A B : Ideal S⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- An ideal `I` of a commutative semiring `S` is *strongly irreducible* in `Ideal S` if whenever
`A ⊓ B ≤ I` for ideals `A, B` of `S`, either `A ≤ I` or `B ≤ I`. -/
def IsIdealStronglyIrreducible {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  ∀ ⦃A B : Ideal S⦄, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

/-- Unfolding characterization of `IsIdealStronglyIrreducible`. -/
theorem isIdealStronglyIrreducible_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsIdealStronglyIrreducible I ↔ ∀ ⦃A B : Ideal S⦄, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Every strongly irreducible ideal in `Ideal S` is irreducible in `Ideal S`. -/
theorem IsIdealStronglyIrreducible.isIdealIrreducible {S : Type*} [CommSemiring S] {I : Ideal S}
    (h : IsIdealStronglyIrreducible I) : IsIdealIrreducible I := by
  intro A B hinf
  rcases h hinf.le with h1 | h2
  · exact Or.inl (le_antisymm h1 (hinf ▸ inf_le_left))
  · exact Or.inr (le_antisymm h2 (hinf ▸ inf_le_right))

/-- The unit ideal `⊤` is strongly irreducible in `Ideal S`. -/
@[simp]
theorem isIdealStronglyIrreducible_top {S : Type*} [CommSemiring S] :
    IsIdealStronglyIrreducible (⊤ : Ideal S) :=
  fun _ _ _ ↦ Or.inl le_top

/-- The unit ideal `⊤` is irreducible in `Ideal S`. -/
@[simp]
theorem isIdealIrreducible_top {S : Type*} [CommSemiring S] :
    IsIdealIrreducible (⊤ : Ideal S) :=
  isIdealStronglyIrreducible_top.isIdealIrreducible

/-- Every prime ideal `P` of a commutative semiring `S` is strongly irreducible in `Ideal S`
(`SSI.tex:508`). -/
theorem isIdealStronglyIrreducible_of_isPrime {S : Type*} [CommSemiring S] {P : Ideal S}
    (hP : P.IsPrime) : IsIdealStronglyIrreducible P :=
  fun A B hinf ↦ (isPrime_iff_ideal_mul_le.mp hP).2 A B (Ideal.mul_le_inf.trans hinf)

/-- Every prime ideal `P` of a commutative semiring `S` is irreducible in `Ideal S`. -/
theorem isIdealIrreducible_of_isPrime {S : Type*} [CommSemiring S] {P : Ideal S}
    (hP : P.IsPrime) : IsIdealIrreducible P :=
  (isIdealStronglyIrreducible_of_isPrime hP).isIdealIrreducible

/-- Concrete proper-ideal witness: `natNeOneIdeal` (`ℕ \ {1}`) is strongly irreducible in
`Ideal ℕ`. -/
theorem isIdealStronglyIrreducible_natNeOneIdeal :
    IsIdealStronglyIrreducible natNeOneIdeal := by
  refine isIdealStronglyIrreducible_of_isPrime ⟨?_, fun {a b} hab ↦ ?_⟩
  · intro htop
    have h1 : (1 : ℕ) ∈ natNeOneIdeal := htop ▸ Submodule.mem_top
    exact (mem_natNeOneIdeal.mp h1) rfl
  · rw [mem_natNeOneIdeal, mem_natNeOneIdeal]
    rw [mem_natNeOneIdeal] at hab
    by_contra h1
    push Not at h1
    rw [h1.1, h1.2] at hab
    exact hab rfl

/-- A commutative semiring `S` is *arithmetic* if its lattice of ideals `Ideal S` is distributive:
`A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)` for all `A, B, C : Ideal S`. -/
def IsArithmeticSemiring (S : Type*) [CommSemiring S] : Prop :=
  ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)

/-- Unfolding characterization of `IsArithmeticSemiring`. -/
theorem isArithmeticSemiring_def (S : Type*) [CommSemiring S] :
    IsArithmeticSemiring S ↔ ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
  Iff.rfl

/-- Every commutative semifield (`IsField S`) is an arithmetic semiring, since its only ideals are
`⊥` and `⊤`. -/
theorem isArithmeticSemiring_of_isField {S : Type*} [CommSemiring S] (hS : IsField S) :
    IsArithmeticSemiring S := by
  intro A B C
  have hA : A = ⊥ ∨ A = ⊤ := by
    by_cases h : ∃ x ∈ A, x ≠ 0
    · obtain ⟨x, hxA, hx0⟩ := h
      obtain ⟨u, hu⟩ := hS.mul_inv_cancel hx0
      exact Or.inr ((Ideal.eq_top_iff_one A).mpr (hu ▸ A.mul_mem_right u hxA))
    · push Not at h
      exact Or.inl ((Submodule.eq_bot_iff A).mpr h)
  rcases hA with rfl | rfl
  · simp
  · simp

/-- Concrete ring witness: `ℚ` is an arithmetic semiring. -/
theorem isArithmeticSemiring_rat : IsArithmeticSemiring ℚ :=
  isArithmeticSemiring_of_isField (Field.toIsField ℚ)

/-- Non-ring witness: the semifield `ℚ≥0` of nonnegative rationals is a nontrivial non-ring
commutative semiring that is arithmetic. -/
theorem exists_nonRing_isArithmeticSemiring :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      addInvSet S ≠ Set.univ ∧ IsArithmeticSemiring S := by
  let P : Subsemiring ℚ :=
    { carrier := {q : ℚ | 0 ≤ q}
      zero_mem' := by change (0 : ℚ) ≤ 0; norm_num
      one_mem' := by change (0 : ℚ) ≤ 1; norm_num
      add_mem' := fun {a b} ha hb ↦ by
        change (0 : ℚ) ≤ a + b
        exact add_nonneg ha hb
      mul_mem' := fun {a b} ha hb ↦ by
        change (0 : ℚ) ≤ a * b
        exact mul_nonneg ha hb }
  have hF : IsField P :=
    { exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx0 ↦ by
        have hxne : (x : ℚ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
        have hinv : (0 : ℚ) ≤ (x : ℚ)⁻¹ := inv_nonneg.mpr x.2
        exact ⟨⟨(x : ℚ)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hxne)⟩ }
  refine ⟨P, inferInstance, hF.nontrivial, ?_, isArithmeticSemiring_of_isField hF⟩
  intro huniv
  obtain ⟨y, hy⟩ := mem_addInvSet.mp (huniv ▸ Set.mem_univ (1 : P))
  have hsum : (1 : ℚ) + (y : ℚ) = 0 := congrArg Subtype.val hy
  have hy0 : (0 : ℚ) ≤ (y : ℚ) := y.2
  linarith

/-- Bundled-lattice characterization of `IsSIrreducible`: a semisubtractive ideal `A` is
`s`-irreducible if and only if it is meet-irreducible in `SemisubtractiveIdeal S`. -/
theorem isSIrreducible_iff_semisubtractiveIdeal {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) :
    IsSIrreducible A.toIdeal ↔ ∀ B₁ B₂ : SemisubtractiveIdeal S, B₁ ⊓ B₂ = A → B₁ = A ∨ B₂ = A := by
  constructor
  · intro hIrr B₁ B₂ hinf
    rcases hIrr.2 B₁.isSemisubtractive B₂.isSemisubtractive
      (congrArg SemisubtractiveIdeal.toIdeal hinf) with h1 | h2
    · exact Or.inl (SemisubtractiveIdeal.ext h1)
    · exact Or.inr (SemisubtractiveIdeal.ext h2)
  · intro h
    refine ⟨A.isSemisubtractive, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    have hinf' : (⟨B₁, hB₁⟩ : SemisubtractiveIdeal S) ⊓ ⟨B₂, hB₂⟩ = A :=
      SemisubtractiveIdeal.ext hinf
    rcases h ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hinf' with h1 | h2
    · exact Or.inl (congrArg SemisubtractiveIdeal.toIdeal h1)
    · exact Or.inr (congrArg SemisubtractiveIdeal.toIdeal h2)

/-- Bundled-lattice characterization of `IsSStronglyIrreducible`: a semisubtractive ideal `A` is
`s`-strongly irreducible if and only if it is meet-prime in `SemisubtractiveIdeal S`. -/
theorem isSStronglyIrreducible_iff_semisubtractiveIdeal {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) :
    IsSStronglyIrreducible A.toIdeal ↔
      ∀ B₁ B₂ : SemisubtractiveIdeal S, B₁ ⊓ B₂ ≤ A → B₁ ≤ A ∨ B₂ ≤ A := by
  constructor
  · intro hStr B₁ B₂ hinf
    exact hStr.2 B₁.isSemisubtractive B₂.isSemisubtractive (toIdeal_le_toIdeal.mpr hinf)
  · intro h
    refine ⟨A.isSemisubtractive, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    exact h ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ (toIdeal_le_toIdeal.mp hinf)

/-! ### Theorem 2.15: Comparison with irreducibility in `Ideal S` -/

/-- Every semisubtractive ideal that is irreducible in `Ideal S` is `s`-irreducible. -/
theorem isSIrreducible_of_isIdealIrreducible {S : Type*} [CommSemiring S] {C : Ideal S}
    (hC : IsIdealIrreducible C) (hs : IsSemisubtractive C) : IsSIrreducible C :=
  ⟨hs, fun _ _ _ _ hinf ↦ hC hinf⟩

/-- Every semisubtractive ideal that is strongly irreducible in `Ideal S` is `s`-strongly
irreducible. -/
theorem isSStronglyIrreducible_of_isIdealStronglyIrreducible {S : Type*} [CommSemiring S]
    {C : Ideal S} (hC : IsIdealStronglyIrreducible C) (hs : IsSemisubtractive C) :
    IsSStronglyIrreducible C :=
  ⟨hs, fun _ _ _ _ hinf ↦ hC hinf⟩

/-- Auxiliary dual-number semiring `{(c₀, d) ∈ ℚ × ℚ | 0 ≤ c₀}` with multiplication
`(c₀, d) * (c₀', d') = (c₀ c₀', c₀ d' + d c₀')`. -/
@[ext]
private structure DualRatNonneg where
  c0 : ℚ
  d : ℚ
  c0_nonneg : 0 ≤ c0

private instance : Zero DualRatNonneg := ⟨⟨0, 0, le_rfl⟩⟩
private instance : One DualRatNonneg := ⟨⟨1, 0, zero_le_one⟩⟩
private instance : Add DualRatNonneg :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.d + y.d, add_nonneg x.c0_nonneg y.c0_nonneg⟩⟩
private instance : Mul DualRatNonneg :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.d + x.d * y.c0, mul_nonneg x.c0_nonneg y.c0_nonneg⟩⟩

@[simp] private theorem drn_zero_c0 : (0 : DualRatNonneg).c0 = 0 := rfl
@[simp] private theorem drn_zero_d : (0 : DualRatNonneg).d = 0 := rfl
@[simp] private theorem drn_one_c0 : (1 : DualRatNonneg).c0 = 1 := rfl
@[simp] private theorem drn_one_d : (1 : DualRatNonneg).d = 0 := rfl
@[simp] private theorem drn_add_c0 (x y : DualRatNonneg) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem drn_add_d (x y : DualRatNonneg) : (x + y).d = x.d + y.d := rfl
@[simp] private theorem drn_mul_c0 (x y : DualRatNonneg) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem drn_mul_d (x y : DualRatNonneg) :
    (x * y).d = x.c0 * y.d + x.d * y.c0 := rfl

private instance : CommSemiring DualRatNonneg where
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

private instance : Nontrivial DualRatNonneg :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg DualRatNonneg.c0 h)⟩⟩

private theorem dualRatNonneg_j2_mem_of_ne_zero {B : Ideal DualRatNonneg}
    (hB : IsSemisubtractive B) {x : DualRatNonneg} (hxB : x ∈ B) (hx0 : x ≠ 0) (y : ℚ) :
    (⟨0, y, le_rfl⟩ : DualRatNonneg) ∈ B := by
  by_cases hc0 : x.c0 = 0
  · have hd0 : x.d ≠ 0 := fun hd ↦ hx0 (by ext <;> simp [hc0, hd])
    let q : ℚ := y / x.d
    rcases le_total 0 q with hq | hq
    · let r : DualRatNonneg := ⟨q, 0, hq⟩
      have hrx : r * x = ⟨0, y, le_rfl⟩ := by
        ext
        · simp [r, hc0]
        · simp [r, hc0, q, div_mul_cancel₀ _ hd0]
      exact hrx ▸ B.mul_mem_left r hxB
    · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
      let r : DualRatNonneg := ⟨-q, 0, hnq⟩
      have hrx : r * x = ⟨0, -y, le_rfl⟩ := by
        ext
        · simp [r, hc0]
        · simp [r, hc0, q, div_mul_cancel₀ _ hd0]
      have hnegB : (⟨0, -y, le_rfl⟩ : DualRatNonneg) ∈ B := hrx ▸ B.mul_mem_left r hxB
      have hsum : (⟨0, -y, le_rfl⟩ : DualRatNonneg) + ⟨0, y, le_rfl⟩ = 0 := by ext <;> simp
      exact (isSemisubtractive_def B).mp hB hsum hnegB
  · let r : DualRatNonneg := ⟨0, y / x.c0, le_rfl⟩
    have hrx : r * x = ⟨0, y, le_rfl⟩ := by
      ext
      · simp [r]
      · simp [r, div_mul_cancel₀ _ hc0]
    exact hrx ▸ B.mul_mem_left r hxB

private def dualRatNonneg_A1 : Ideal DualRatNonneg where
  carrier := {x | x.c0 = 0 ∧ 0 ≤ x.d}
  zero_mem' := ⟨rfl, le_rfl⟩
  add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], add_nonneg hx.2 hy.2⟩
  smul_mem' := fun r x hx ↦
    ⟨by simp [hx.1], by change 0 ≤ (r * x).d; simp [hx.1, mul_nonneg r.c0_nonneg hx.2]⟩

private def dualRatNonneg_A2 : Ideal DualRatNonneg where
  carrier := {x | x.c0 = 0 ∧ x.d ≤ 0}
  zero_mem' := ⟨rfl, le_rfl⟩
  add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], add_nonpos hx.2 hy.2⟩
  smul_mem' := fun r x hx ↦
    ⟨by simp [hx.1], by
      change (r * x).d ≤ 0
      simp [hx.1, mul_nonpos_of_nonneg_of_nonpos r.c0_nonneg hx.2]⟩

/-- An `s`-strongly irreducible (hence `s`-irreducible) ideal need not be irreducible or strongly
irreducible in `Ideal S`: in `DualRatNonneg`, the zero ideal `⊥` is `s`-strongly irreducible
because every nonzero semisubtractive ideal contains `{(0, d) | d ∈ ℚ}`, yet
`{(0, d) | 0 ≤ d} ⊓ {(0, d) | d ≤ 0} = ⊥`. -/
theorem exists_isSStronglyIrreducible_not_isIdealIrreducible :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (C : Ideal S),
      IsSStronglyIrreducible C ∧ IsSIrreducible C ∧
        ¬ IsIdealIrreducible C ∧ ¬ IsIdealStronglyIrreducible C := by
  have hbot_sstr : IsSStronglyIrreducible (⊥ : Ideal DualRatNonneg) := by
    refine ⟨isSemisubtractive_bot, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    by_contra! hnot
    obtain ⟨x₁, hx₁, hx₁0⟩ := Set.not_subset.mp hnot.1
    obtain ⟨x₂, hx₂, hx₂0⟩ := Set.not_subset.mp hnot.2
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx₁0 hx₂0
    have he1 : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ B₁ :=
      dualRatNonneg_j2_mem_of_ne_zero hB₁ hx₁ hx₁0 1
    have he2 : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ B₂ :=
      dualRatNonneg_j2_mem_of_ne_zero hB₂ hx₂ hx₂0 1
    have hebot : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ (⊥ : Ideal DualRatNonneg) :=
      hinf ⟨he1, he2⟩
    rw [Submodule.mem_bot] at hebot
    exact one_ne_zero (congrArg DualRatNonneg.d hebot)
  have hinf_bot : dualRatNonneg_A1 ⊓ dualRatNonneg_A2 = ⊥ := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨⟨hc0, hd1⟩, ⟨_, hd2⟩⟩ ↦ ?_, fun hx ↦ ?_⟩
    · ext
      · exact hc0
      · exact le_antisymm hd2 hd1
    · subst hx
      exact ⟨⟨rfl, le_rfl⟩, ⟨rfl, le_rfl⟩⟩
  have hA1_ne : dualRatNonneg_A1 ≠ ⊥ := by
    intro h
    have hmem : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ (⊥ : Ideal DualRatNonneg) :=
      h ▸ (⟨rfl, zero_le_one⟩ : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ dualRatNonneg_A1)
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg DualRatNonneg.d hmem)
  have hA2_ne : dualRatNonneg_A2 ≠ ⊥ := by
    intro h
    have hmem : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ (⊥ : Ideal DualRatNonneg) :=
      h ▸ (⟨rfl, by norm_num⟩ : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ dualRatNonneg_A2)
    rw [Submodule.mem_bot] at hmem
    exact absurd (congrArg DualRatNonneg.d hmem) (by norm_num)
  have hnot_irr : ¬ IsIdealIrreducible (⊥ : Ideal DualRatNonneg) := fun h ↦
    (h hinf_bot).elim hA1_ne hA2_ne
  exact ⟨DualRatNonneg, inferInstance, inferInstance, ⊥, hbot_sstr, hbot_sstr.isSIrreducible,
    hnot_irr, fun h ↦ hnot_irr h.isIdealIrreducible⟩

/-- When `golanClosure` distributes over binary intersections, `C` is `s`-irreducible if and only
if it is both irreducible in `Ideal S` and semisubtractive. -/
theorem isSIrreducible_iff_of_golanClosure_inf {S : Type*} [CommSemiring S]
    (hG : ∀ A B : Ideal S, golanClosure (A ⊓ B) = golanClosure A ⊓ golanClosure B)
    (C : Ideal S) :
    IsSIrreducible C ↔ IsIdealIrreducible C ∧ IsSemisubtractive C := by
  refine ⟨fun hC ↦ ⟨fun A B hinf ↦ ?_, hC.1⟩,
    fun ⟨h1, h2⟩ ↦ isSIrreducible_of_isIdealIrreducible h1 h2⟩
  have hg : golanClosure A ⊓ golanClosure B = C := by
    rw [← hG A B, hinf, hC.1.golanClosure_eq]
  rcases hC.2 (isSemisubtractive_golanClosure A) (isSemisubtractive_golanClosure B) hg with
    hA | hB
  · exact Or.inl (le_antisymm (hA ▸ le_golanClosure A) (hinf ▸ inf_le_left))
  · exact Or.inr (le_antisymm (hB ▸ le_golanClosure B) (hinf ▸ inf_le_right))

/-- When `golanClosure` distributes over binary intersections, `C` is `s`-strongly irreducible if
and only if it is both strongly irreducible in `Ideal S` and semisubtractive. -/
theorem isSStronglyIrreducible_iff_of_golanClosure_inf {S : Type*} [CommSemiring S]
    (hG : ∀ A B : Ideal S, golanClosure (A ⊓ B) = golanClosure A ⊓ golanClosure B)
    (C : Ideal S) :
    IsSStronglyIrreducible C ↔ IsIdealStronglyIrreducible C ∧ IsSemisubtractive C := by
  refine ⟨fun hC ↦ ⟨fun A B hinf ↦ ?_, hC.1⟩,
    fun ⟨h1, h2⟩ ↦ isSStronglyIrreducible_of_isIdealStronglyIrreducible h1 h2⟩
  have hg : golanClosure A ⊓ golanClosure B ≤ C := by
    rw [← hG A B, ← hC.1.golanClosure_eq]
    exact golanClosure_mono hinf
  rcases hC.2 (isSemisubtractive_golanClosure A) (isSemisubtractive_golanClosure B) hg with
    hA | hB
  · exact Or.inl ((le_golanClosure A).trans hA)
  · exact Or.inr ((le_golanClosure B).trans hB)

/-! ### Proposition 2.16: Elementwise characterization of `s`-strong irreducibility -/

/-- The elementwise `golanClosure` condition does not imply `IsSStronglyIrreducible C` unless `C`
is assumed semisubtractive: in `DualRatNonneg`, `C = {(0, d) | 0 ≤ d}` satisfies the elementwise
condition vacuously on nonzero elements, yet fails to be semisubtractive. -/
theorem exists_not_isSStronglyIrreducible_forall_golanClosure_span_inf_le :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (C : Ideal S),
      (∀ x y : S, golanClosure (Ideal.span {x}) ⊓ golanClosure (Ideal.span {y}) ≤ C →
        x ∈ C ∨ y ∈ C) ∧ ¬ IsSStronglyIrreducible C := by
  refine ⟨DualRatNonneg, inferInstance, inferInstance, dualRatNonneg_A1, ?_, ?_⟩
  · intro x y hinf
    by_cases hx : x = 0
    · exact Or.inl (hx ▸ dualRatNonneg_A1.zero_mem)
    · by_cases hy : y = 0
      · exact Or.inr (hy ▸ dualRatNonneg_A1.zero_mem)
      · have hxG : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ golanClosure (Ideal.span {x}) :=
          dualRatNonneg_j2_mem_of_ne_zero (isSemisubtractive_golanClosure _)
            (le_golanClosure _ (Ideal.subset_span rfl)) hx (-1)
        have hyG : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ golanClosure (Ideal.span {y}) :=
          dualRatNonneg_j2_mem_of_ne_zero (isSemisubtractive_golanClosure _)
            (le_golanClosure _ (Ideal.subset_span rfl)) hy (-1)
        have hmem : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ dualRatNonneg_A1 := hinf ⟨hxG, hyG⟩
        exact absurd hmem.2 (by norm_num)
  · intro hstr
    have hsum : (⟨0, 1, le_rfl⟩ : DualRatNonneg) + ⟨0, -1, le_rfl⟩ = 0 := by ext <;> simp
    have h1 : (⟨0, 1, le_rfl⟩ : DualRatNonneg) ∈ dualRatNonneg_A1 := ⟨rfl, zero_le_one⟩
    have hm1 : (⟨0, -1, le_rfl⟩ : DualRatNonneg) ∈ dualRatNonneg_A1 :=
      (isSemisubtractive_def dualRatNonneg_A1).mp hstr.1 hsum h1
    exact absurd hm1.2 (by norm_num)

/-- Elementwise characterization of `s`-strong irreducibility for a semisubtractive ideal `C`:
`C` is `s`-strongly irreducible if and only if for all `x, y : S`,
`golanClosure (Ideal.span {x}) ⊓ golanClosure (Ideal.span {y}) ≤ C` implies `x ∈ C ∨ y ∈ C`. -/
theorem isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le {S : Type*} [CommSemiring S]
    {C : Ideal S} (hC : IsSemisubtractive C) :
    IsSStronglyIrreducible C ↔
      ∀ x y : S, golanClosure (Ideal.span {x}) ⊓ golanClosure (Ideal.span {y}) ≤ C →
        x ∈ C ∨ y ∈ C := by
  constructor
  · intro hstr x y hinf
    rcases hstr.2 (isSemisubtractive_golanClosure _) (isSemisubtractive_golanClosure _) hinf with
      hx | hy
    · exact Or.inl (hx (le_golanClosure _ (Ideal.subset_span rfl)))
    · exact Or.inr (hy (le_golanClosure _ (Ideal.subset_span rfl)))
  · intro hxy
    refine ⟨hC, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    by_contra! hnot
    obtain ⟨x, hxB₁, hxC⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, hyB₂, hyC⟩ := Set.not_subset.mp hnot.2
    have hGx : golanClosure (Ideal.span {x}) ≤ B₁ :=
      golanClosure_minimal ((Ideal.span_singleton_le_iff_mem B₁).mpr hxB₁) hB₁
    have hGy : golanClosure (Ideal.span {y}) ≤ B₂ :=
      golanClosure_minimal ((Ideal.span_singleton_le_iff_mem B₂).mpr hyB₂) hB₂
    rcases hxy x y (le_trans (inf_le_inf hGx hGy) hinf) with hx | hy
    · exact hxC hx
    · exact hyC hy

/-- Combined characterization of `s`-strong irreducibility for an arbitrary ideal `C`: `C` is
`s`-strongly irreducible if and only if `C` is semisubtractive and satisfies the elementwise
Golan-closure intersection condition. -/
theorem isSStronglyIrreducible_iff_isSemisubtractive_and_forall_golanClosure_span
    {S : Type*} [CommSemiring S] {C : Ideal S} :
    IsSStronglyIrreducible C ↔
      IsSemisubtractive C ∧
        ∀ x y : S, golanClosure (Ideal.span {x}) ⊓ golanClosure (Ideal.span {y}) ≤ C →
          x ∈ C ∨ y ∈ C :=
  ⟨fun h ↦ ⟨h.1, (isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le h.1).mp h⟩,
    fun ⟨hC, hxy⟩ ↦ (isSStronglyIrreducible_iff_forall_golanClosure_span_inf_le hC).mpr hxy⟩

/-! ### Lemma 2.17 & Proposition 2.18: Separation and intersection of `s`-irreducible ideals -/

/-- Every semisubtractive ideal `C` avoiding an element `x ∉ C` is contained in a proper
`s`-irreducible ideal `B` that still avoids `x`. -/
theorem exists_isSIrreducible_le_and_notMem {S : Type*} [CommSemiring S] {C : Ideal S}
    (hC : IsSemisubtractive C) {x : S} (hx : x ∉ C) :
    ∃ B : Ideal S, IsSIrreducible B ∧ B ≠ ⊤ ∧ C ≤ B ∧ x ∉ B := by
  let C₀ : SemisubtractiveIdeal S := ⟨C, hC⟩
  let P : Set (SemisubtractiveIdeal S) := {B : SemisubtractiveIdeal S | C₀ ≤ B ∧ x ∉ B}
  have hC₀P : C₀ ∈ P := ⟨le_rfl, hx⟩
  obtain ⟨M, hMmax⟩ := zorn_le₀ P fun c hcp hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨C₀, hC₀P, fun _ h ↦ h.elim⟩
    · obtain ⟨B₀, hB₀c⟩ := hcne
      let Uideal : Ideal S :=
        { carrier := {a : S | ∃ B ∈ c, a ∈ B}
          zero_mem' := ⟨B₀, hB₀c, B₀.toIdeal.zero_mem⟩
          add_mem' := fun {a b} ⟨Ba, hBac, haBa⟩ ⟨Bb, hBbc, hbBb⟩ ↦ by
            rcases hc.total hBac hBbc with hle | hle
            · exact ⟨Bb, hBbc, Bb.toIdeal.add_mem (hle haBa) hbBb⟩
            · exact ⟨Ba, hBac, Ba.toIdeal.add_mem haBa (hle hbBb)⟩
          smul_mem' := fun r a ⟨Ba, hBac, haBa⟩ ↦ ⟨Ba, hBac, Ba.toIdeal.smul_mem r haBa⟩ }
      have hUsemi : IsSemisubtractive Uideal := by
        rw [isSemisubtractive_def]
        intro a b hab ⟨Ba, hBac, haBa⟩
        exact ⟨Ba, hBac, (isSemisubtractive_def Ba.toIdeal).mp Ba.isSemisubtractive hab haBa⟩
      let U : SemisubtractiveIdeal S := ⟨Uideal, hUsemi⟩
      refine ⟨U, ⟨?_, ?_⟩, fun B hBc a haB ↦ ⟨B, hBc, haB⟩⟩
      · exact le_trans (hcp hB₀c).1 fun a haB₀ ↦ ⟨B₀, hB₀c, haB₀⟩
      · rintro ⟨B, hBc, hxB⟩
        exact (hcp hBc).2 hxB
  have hM_prop := hMmax.prop
  have hMirr : IsSIrreducible M.toIdeal := by
    refine ⟨M.isSemisubtractive, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    by_contra! hne
    let S₁ : SemisubtractiveIdeal S := ⟨B₁, hB₁⟩
    let S₂ : SemisubtractiveIdeal S := ⟨B₂, hB₂⟩
    have hMS₁ : M ≤ S₁ := toIdeal_le_toIdeal.mp (hinf ▸ inf_le_left)
    have hMS₂ : M ≤ S₂ := toIdeal_le_toIdeal.mp (hinf ▸ inf_le_right)
    have hxB₁ : x ∈ B₁ := by
      by_contra hnx
      have hS₁P : S₁ ∈ P := ⟨le_trans hM_prop.1 hMS₁, hnx⟩
      exact hne.1 (congrArg SemisubtractiveIdeal.toIdeal (hMmax.eq_of_ge hS₁P hMS₁))
    have hxB₂ : x ∈ B₂ := by
      by_contra hnx
      have hS₂P : S₂ ∈ P := ⟨le_trans hM_prop.1 hMS₂, hnx⟩
      exact hne.2 (congrArg SemisubtractiveIdeal.toIdeal (hMmax.eq_of_ge hS₂P hMS₂))
    have hxM : x ∈ M := by
      rw [← mem_toIdeal, ← hinf]
      exact ⟨hxB₁, hxB₂⟩
    exact hM_prop.2 hxM
  refine ⟨M.toIdeal, hMirr, ?_, hM_prop.1, hM_prop.2⟩
  intro htop
  have hxtop : x ∈ M.toIdeal := htop.symm ▸ Submodule.mem_top
  exact hM_prop.2 (mem_toIdeal.mp hxtop)

/-- Every semisubtractive ideal `C` of a commutative semiring equals the intersection of all
`s`-irreducible ideals containing `C`. -/
theorem eq_sInf_isSIrreducible {S : Type*} [CommSemiring S] {C : Ideal S}
    (hC : IsSemisubtractive C) :
    C = sInf {B : Ideal S | IsSIrreducible B ∧ C ≤ B} := by
  refine le_antisymm (le_sInf fun _ hB ↦ hB.2) fun x hx ↦ ?_
  by_contra hnx
  obtain ⟨B, hBirr, _, hCB, hxB⟩ := exists_isSIrreducible_le_and_notMem hC hnx
  exact hxB (sInf_le (s := {B : Ideal S | IsSIrreducible B ∧ C ≤ B}) ⟨hBirr, hCB⟩ hx)

/-- Every semisubtractive ideal `C` equals the intersection of all proper `s`-irreducible ideals
containing `C`. -/
theorem eq_sInf_isSIrreducible_ne_top {S : Type*} [CommSemiring S] {C : Ideal S}
    (hC : IsSemisubtractive C) :
    C = sInf {B : Ideal S | IsSIrreducible B ∧ B ≠ ⊤ ∧ C ≤ B} := by
  refine le_antisymm (le_sInf fun _ hB ↦ hB.2.2) fun x hx ↦ ?_
  by_contra hnx
  obtain ⟨B, hBirr, hBne, hCB, hxB⟩ := exists_isSIrreducible_le_and_notMem hC hnx
  exact hxB (sInf_le (s := {B : Ideal S | IsSIrreducible B ∧ B ≠ ⊤ ∧ C ≤ B})
    ⟨hBirr, hBne, hCB⟩ hx)

/-- Every proper subtractive ideal `C` of a commutative semiring is contained in at least one
proper `s`-irreducible ideal and equals the intersection of all proper `s`-irreducible ideals
containing `C`. -/
theorem eq_sInf_isSIrreducible_of_isSubtractive {S : Type*} [CommSemiring S] {C : Ideal S}
    (hC : C.IsSubtractive) (hne : C ≠ ⊤) :
    {B : Ideal S | IsSIrreducible B ∧ B ≠ ⊤ ∧ C ≤ B}.Nonempty ∧
      C = sInf {B : Ideal S | IsSIrreducible B ∧ B ≠ ⊤ ∧ C ≤ B} := by
  have hCs : IsSemisubtractive C := isSemisubtractive_of_isSubtractive hC
  have h1 : (1 : S) ∉ C := fun h1 ↦ hne ((Ideal.eq_top_iff_one C).mpr h1)
  obtain ⟨B₀, hB₀irr, hB₀ne, hCB₀, _⟩ := exists_isSIrreducible_le_and_notMem hCs h1
  exact ⟨⟨B₀, hB₀irr, hB₀ne, hCB₀⟩, eq_sInf_isSIrreducible_ne_top hCs⟩

/-! ### Proposition 2.19: Finite `s`-irreducible decompositions -/

/-- In a weakly Noetherian commutative semiring `S` (ascending chain condition on `Ideal S` as in
`[Nas18]`, represented in Mathlib by `[IsNoetherianRing S]`), the lattice `SemisubtractiveIdeal S`
satisfies the ascending chain condition (`WellFoundedGT`). -/
instance semisubtractiveIdeal_wellFoundedGT {S : Type*} [CommSemiring S] [IsNoetherianRing S] :
    WellFoundedGT (SemisubtractiveIdeal S) := by
  let f : SemisubtractiveIdeal S ↪o Ideal S :=
    { toFun := SemisubtractiveIdeal.toIdeal
      inj' := toIdeal_injective
      map_rel_iff' := toIdeal_le_toIdeal }
  exact OrderEmbedding.wellFoundedLT f.dual

/-- If `SemisubtractiveIdeal S` satisfies the ascending chain condition, then every semisubtractive
ideal `A` of `S` is a finite intersection of `s`-irreducible ideals. -/
theorem exists_finset_inf_isSIrreducible_of_wellFoundedGT {S : Type*} [CommSemiring S]
    [WellFoundedGT (SemisubtractiveIdeal S)] {A : Ideal S} (hA : IsSemisubtractive A) :
    ∃ F : Finset (Ideal S), (∀ B ∈ F, IsSIrreducible B) ∧ F.inf id = A := by
  refine wellFounded_gt.induction
    (C := fun X : SemisubtractiveIdeal S ↦
      ∃ F : Finset (Ideal S), (∀ B ∈ F, IsSIrreducible B) ∧ F.inf id = X.toIdeal)
    ⟨A, hA⟩ fun X ih ↦ ?_
  by_cases hX : IsSIrreducible X.toIdeal
  · exact ⟨{X.toIdeal}, fun B hB ↦ (Finset.mem_singleton.mp hB) ▸ hX, Finset.inf_singleton⟩
  · have hdecomp : ∃ B₁ B₂ : Ideal S, IsSemisubtractive B₁ ∧ IsSemisubtractive B₂ ∧
        B₁ ⊓ B₂ = X.toIdeal ∧ B₁ ≠ X.toIdeal ∧ B₂ ≠ X.toIdeal := by
      by_contra! hall
      exact hX ⟨X.isSemisubtractive, fun B₁ B₂ hB₁ hB₂ hinf ↦ by
        by_contra! hne
        exact hne.2 (hall B₁ B₂ hB₁ hB₂ hinf hne.1)⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hinf, hne1, hne2⟩ := hdecomp
    let Y₁ : SemisubtractiveIdeal S := ⟨B₁, hB₁⟩
    let Y₂ : SemisubtractiveIdeal S := ⟨B₂, hB₂⟩
    have hXY₁ : X < Y₁ := toIdeal_lt_toIdeal.mp (lt_of_le_of_ne (hinf ▸ inf_le_left) hne1.symm)
    have hXY₂ : X < Y₂ := toIdeal_lt_toIdeal.mp (lt_of_le_of_ne (hinf ▸ inf_le_right) hne2.symm)
    obtain ⟨F₁, hF₁, hinf₁⟩ := ih Y₁ hXY₁
    obtain ⟨F₂, hF₂, hinf₂⟩ := ih Y₂ hXY₂
    refine ⟨F₁ ∪ F₂, fun B hB ↦ ?_, by rw [Finset.inf_union, hinf₁, hinf₂, hinf]⟩
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · exact hF₁ B hB1
    · exact hF₂ B hB2

/-- In a weakly Noetherian commutative semiring `S` (`[IsNoetherianRing S]`), every semisubtractive
ideal `A` of `S` is a finite intersection of `s`-irreducible ideals
(`SSI.tex:484–497`, Proposition 2.19). -/
theorem exists_finset_inf_isSIrreducible {S : Type*} [CommSemiring S] [IsNoetherianRing S]
    {A : Ideal S} (hA : IsSemisubtractive A) :
    ∃ F : Finset (Ideal S), (∀ B ∈ F, IsSIrreducible B) ∧ F.inf id = A :=
  exists_finset_inf_isSIrreducible_of_wellFoundedGT hA

/-! ### Proposition 2.20: Minimal `s`-strongly irreducible overideals -/

/-- Every proper semisubtractive ideal `A ≠ ⊤` of a commutative semiring is contained in a minimal
`s`-strongly irreducible ideal `B` (which is necessarily proper). -/
theorem exists_minimal_isSStronglyIrreducible_le {S : Type*} [CommSemiring S] {A : Ideal S}
    (hA : IsSemisubtractive A) (hne : A ≠ ⊤) :
    ∃ B : Ideal S, IsSStronglyIrreducible B ∧ B ≠ ⊤ ∧ A ≤ B ∧
      ∀ B' : Ideal S, IsSStronglyIrreducible B' → A ≤ B' → B' ≤ B → B' = B := by
  let A₀ : SemisubtractiveIdeal S := ⟨A, hA⟩
  obtain ⟨M, hMmax, hAM⟩ := Ideal.exists_le_maximal A hne
  have hMstr : IsSStronglyIrreducible M := isSStronglyIrreducible_of_isPrime hMmax.isPrime
  let M₀ : SemisubtractiveIdeal S := ⟨M, hMstr.1⟩
  let E : Set (SemisubtractiveIdeal S) :=
    {B : SemisubtractiveIdeal S | IsSStronglyIrreducible B.toIdeal ∧ B ≠ ⊤ ∧ A₀ ≤ B}
  have hM₀ne : M₀ ≠ ⊤ := fun htop ↦
    hMmax.ne_top (congrArg SemisubtractiveIdeal.toIdeal htop)
  have hM₀E : M₀ ∈ E := ⟨hMstr, hM₀ne, toIdeal_le_toIdeal.mp hAM⟩
  obtain ⟨B, hBmin⟩ := zorn_ge₀ E fun c hce hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨M₀, hM₀E, fun _ h ↦ h.elim⟩
    · obtain ⟨I₀, hI₀c⟩ := hcne
      let L : SemisubtractiveIdeal S := sInf c
      have hLstr : IsSStronglyIrreducible L.toIdeal := by
        refine ⟨L.isSemisubtractive, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
        by_contra! hnot
        have hLle : ∀ I ∈ c, L.toIdeal ≤ I.toIdeal := fun I hIc ↦
          toIdeal_le_toIdeal.mpr (sInf_le hIc)
        obtain ⟨I₁, hI₁c, hB₁I₁⟩ : ∃ I₁ ∈ c, ¬ B₁ ≤ I₁.toIdeal := by
          by_contra! hall
          have hle : (⟨B₁, hB₁⟩ : SemisubtractiveIdeal S) ≤ L :=
            le_sInf fun I hIc ↦ toIdeal_le_toIdeal.mp (hall I hIc)
          exact hnot.1 (toIdeal_le_toIdeal.mpr hle)
        obtain ⟨I₂, hI₂c, hB₂I₂⟩ : ∃ I₂ ∈ c, ¬ B₂ ≤ I₂.toIdeal := by
          by_contra! hall
          have hle : (⟨B₂, hB₂⟩ : SemisubtractiveIdeal S) ≤ L :=
            le_sInf fun I hIc ↦ toIdeal_le_toIdeal.mp (hall I hIc)
          exact hnot.2 (toIdeal_le_toIdeal.mpr hle)
        rcases hc.total hI₁c hI₂c with hle | hle
        · have hB₁I₂ : ¬ B₁ ≤ I₂.toIdeal := fun h ↦
            hB₁I₁ (h.trans (toIdeal_le_toIdeal.mpr hle))
          rcases (hce hI₂c).1.2 hB₁ hB₂ (hinf.trans (hLle I₂ hI₂c)) with h1 | h2
          · exact hB₁I₂ h1
          · exact hB₂I₂ h2
        · have hB₂I₁ : ¬ B₂ ≤ I₁.toIdeal := fun h ↦
            hB₂I₂ (h.trans (toIdeal_le_toIdeal.mpr hle))
          rcases (hce hI₁c).1.2 hB₁ hB₂ (hinf.trans (hLle I₁ hI₁c)) with h1 | h2
          · exact hB₁I₁ h1
          · exact hB₂I₁ h2
      have hLne : L ≠ ⊤ := fun htop ↦
        (hce hI₀c).2.1 (top_le_iff.mp (htop ▸ sInf_le hI₀c))
      refine ⟨L, ⟨hLstr, hLne, le_sInf fun I hIc ↦ (hce hIc).2.2⟩,
        fun I hIc ↦ sInf_le hIc⟩
  have hBprop := hBmin.prop
  have hBne : B.toIdeal ≠ ⊤ := fun htop ↦ hBprop.2.1 (SemisubtractiveIdeal.ext htop)
  refine ⟨B.toIdeal, hBprop.1, hBne, toIdeal_le_toIdeal.mpr hBprop.2.2,
    fun B' hB'str hAB' hB'B ↦ ?_⟩
  let S' : SemisubtractiveIdeal S := ⟨B', hB'str.1⟩
  have hS'ne : S' ≠ ⊤ := fun htop ↦
    hBne (top_le_iff.mp (((congrArg SemisubtractiveIdeal.toIdeal htop).trans toIdeal_top) ▸ hB'B))
  have hS'E : S' ∈ E := ⟨hB'str, hS'ne, toIdeal_le_toIdeal.mp hAB'⟩
  exact congrArg SemisubtractiveIdeal.toIdeal
    (hBmin.eq_of_le hS'E (toIdeal_le_toIdeal.mp hB'B))

/-! ### Theorem 2.21 & Corollary 2.22: Arithmetic semirings and distributivity -/

/-- In an arithmetic commutative semiring, a semisubtractive ideal is `s`-irreducible if and only
if it is `s`-strongly irreducible. -/
theorem isSIrreducible_iff_isSStronglyIrreducible_of_isArithmeticSemiring {S : Type*}
    [CommSemiring S] (harith : IsArithmeticSemiring S) {I : Ideal S} (hI : IsSemisubtractive I) :
    IsSIrreducible I ↔ IsSStronglyIrreducible I := by
  refine ⟨fun hIrr ↦ ⟨hI, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩, IsSStronglyIrreducible.isSIrreducible⟩
  rw [isArithmeticSemiring_def] at harith
  have hsup_inf : (I ⊔ B₁) ⊓ (I ⊔ B₂) = I := by
    rw [harith (I ⊔ B₁) I B₂]
    have h1 : (I ⊔ B₁) ⊓ I = I := inf_of_le_right le_sup_left
    have h2 : (I ⊔ B₁) ⊓ B₂ = (B₂ ⊓ I) ⊔ (B₂ ⊓ B₁) := by rw [inf_comm, harith B₂ I B₁]
    rw [h1, h2]
    refine sup_eq_left.mpr (sup_le inf_le_right ?_)
    rw [inf_comm]
    exact hinf
  rcases hIrr.2 (hI.sup hB₁) (hI.sup hB₂) hsup_inf with h1 | h2
  · exact Or.inl (h1 ▸ le_sup_right)
  · exact Or.inr (h2 ▸ le_sup_right)

/-- Auxiliary truncated quadratic semiring `{(c₀, c₁, c₂) ∈ ℚ³ | 0 ≤ c₀ ∧ 0 ≤ c₁}` with
multiplication inherited from `ℚ[z]/(z³)`. -/
@[ext]
private structure TruncDegTwoRatNonneg where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c0_nonneg : 0 ≤ c0
  c1_nonneg : 0 ≤ c1

private instance : Zero TruncDegTwoRatNonneg := ⟨⟨0, 0, 0, le_rfl, le_rfl⟩⟩
private instance : One TruncDegTwoRatNonneg := ⟨⟨1, 0, 0, zero_le_one, le_rfl⟩⟩
private instance : Add TruncDegTwoRatNonneg :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2,
    add_nonneg x.c0_nonneg y.c0_nonneg, add_nonneg x.c1_nonneg y.c1_nonneg⟩⟩
private instance : Mul TruncDegTwoRatNonneg :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
    mul_nonneg x.c0_nonneg y.c0_nonneg,
    add_nonneg (mul_nonneg x.c0_nonneg y.c1_nonneg) (mul_nonneg x.c1_nonneg y.c0_nonneg)⟩⟩

@[simp] private theorem tdr_zero_c0 : (0 : TruncDegTwoRatNonneg).c0 = 0 := rfl
@[simp] private theorem tdr_zero_c1 : (0 : TruncDegTwoRatNonneg).c1 = 0 := rfl
@[simp] private theorem tdr_zero_c2 : (0 : TruncDegTwoRatNonneg).c2 = 0 := rfl
@[simp] private theorem tdr_one_c0 : (1 : TruncDegTwoRatNonneg).c0 = 1 := rfl
@[simp] private theorem tdr_one_c1 : (1 : TruncDegTwoRatNonneg).c1 = 0 := rfl
@[simp] private theorem tdr_one_c2 : (1 : TruncDegTwoRatNonneg).c2 = 0 := rfl
@[simp] private theorem tdr_add_c0 (x y : TruncDegTwoRatNonneg) :
    (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem tdr_add_c1 (x y : TruncDegTwoRatNonneg) :
    (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private theorem tdr_add_c2 (x y : TruncDegTwoRatNonneg) :
    (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] private theorem tdr_mul_c0 (x y : TruncDegTwoRatNonneg) :
    (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem tdr_mul_c1 (x y : TruncDegTwoRatNonneg) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] private theorem tdr_mul_c2 (x y : TruncDegTwoRatNonneg) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

private instance : CommSemiring TruncDegTwoRatNonneg where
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

private instance : Nontrivial TruncDegTwoRatNonneg :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg TruncDegTwoRatNonneg.c0 h)⟩⟩

private theorem trunc_j2_mem_of_ne_zero {A : Ideal TruncDegTwoRatNonneg}
    (hA : IsSemisubtractive A) {x : TruncDegTwoRatNonneg} (hxA : x ∈ A) (hx0 : x ≠ 0) (z₂ : ℚ) :
    (⟨0, 0, z₂, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A := by
  by_cases hc0 : x.c0 = 0
  · by_cases hc1 : x.c1 = 0
    · have hc2 : x.c2 ≠ 0 := fun h2 ↦ hx0 (by ext <;> simp [hc0, hc1, h2])
      let q : ℚ := z₂ / x.c2
      rcases le_total 0 q with hq | hq
      · let r : TruncDegTwoRatNonneg := ⟨q, 0, 0, hq, le_rfl⟩
        have hrx : r * x = ⟨0, 0, z₂, le_rfl, le_rfl⟩ := by
          ext
          · simp [r, hc0]
          · simp [r, hc0, hc1]
          · simp [r, hc0, hc1, q, div_mul_cancel₀ _ hc2]
        exact hrx ▸ A.mul_mem_left r hxA
      · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
        let r : TruncDegTwoRatNonneg := ⟨-q, 0, 0, hnq, le_rfl⟩
        have hrx : r * x = ⟨0, 0, -z₂, le_rfl, le_rfl⟩ := by
          ext
          · simp [r, hc0]
          · simp [r, hc0, hc1]
          · simp [r, hc0, hc1, q, div_mul_cancel₀ _ hc2]
        have hnegA : (⟨0, 0, -z₂, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A :=
          hrx ▸ A.mul_mem_left r hxA
        have hsum :
            (⟨0, 0, -z₂, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) + ⟨0, 0, z₂, le_rfl, le_rfl⟩ =
              0 := by
          ext <;> simp
        exact (isSemisubtractive_def A).mp hA hsum hnegA
    · let q : ℚ := z₂ / x.c1
      rcases le_total 0 q with hq | hq
      · let r : TruncDegTwoRatNonneg := ⟨0, q, 0, le_rfl, hq⟩
        have hrx : r * x = ⟨0, 0, z₂, le_rfl, le_rfl⟩ := by
          ext
          · simp [r, hc0]
          · simp [r, hc0]
          · simp [r, hc0, q, div_mul_cancel₀ _ hc1]
        exact hrx ▸ A.mul_mem_left r hxA
      · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
        let r : TruncDegTwoRatNonneg := ⟨0, -q, 0, le_rfl, hnq⟩
        have hrx : r * x = ⟨0, 0, -z₂, le_rfl, le_rfl⟩ := by
          ext
          · simp [r, hc0]
          · simp [r, hc0]
          · simp [r, hc0, q, div_mul_cancel₀ _ hc1]
        have hnegA : (⟨0, 0, -z₂, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A :=
          hrx ▸ A.mul_mem_left r hxA
        have hsum :
            (⟨0, 0, -z₂, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) + ⟨0, 0, z₂, le_rfl, le_rfl⟩ =
              0 := by
          ext <;> simp
        exact (isSemisubtractive_def A).mp hA hsum hnegA
  · let r : TruncDegTwoRatNonneg := ⟨0, 0, z₂ / x.c0, le_rfl, le_rfl⟩
    have hrx : r * x = ⟨0, 0, z₂, le_rfl, le_rfl⟩ := by
      ext
      · simp [r]
      · simp [r]
      · simp [r, div_mul_cancel₀ _ hc0]
    exact hrx ▸ A.mul_mem_left r hxA

private theorem trunc_j1_mem_of_pos {A : Ideal TruncDegTwoRatNonneg}
    (hA : IsSemisubtractive A) {x : TruncDegTwoRatNonneg} (hxA : x ∈ A)
    (hxpos : 0 < x.c0 ∨ 0 < x.c1) {z : TruncDegTwoRatNonneg} (hz0 : z.c0 = 0) : z ∈ A := by
  have hxne : x ≠ 0 := fun h ↦ by
    rcases hxpos with h0 | h1
    · have hc := congrArg TruncDegTwoRatNonneg.c0 h
      simp only [tdr_zero_c0] at hc
      linarith
    · have hc := congrArg TruncDegTwoRatNonneg.c1 h
      simp only [tdr_zero_c1] at hc
      linarith
  by_cases hc0 : x.c0 = 0
  · have hc1 : 0 < x.c1 := hxpos.resolve_left (by linarith)
    have hc1ne : x.c1 ≠ 0 := ne_of_gt hc1
    let q : ℚ := z.c1 / x.c1
    have hq : 0 ≤ q := div_nonneg z.c1_nonneg hc1.le
    let r : TruncDegTwoRatNonneg := ⟨q, 0, 0, hq, le_rfl⟩
    have hj2 : (⟨0, 0, z.c2 - q * x.c2, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A :=
      trunc_j2_mem_of_ne_zero hA hxA hxne (z.c2 - q * x.c2)
    have hsum : r * x + ⟨0, 0, z.c2 - q * x.c2, le_rfl, le_rfl⟩ = z := by
      ext
      · simp [r, hc0, hz0]
      · simp [r, hc0, q, div_mul_cancel₀ _ hc1ne]
      · simp [r, hc0]
    exact hsum ▸ A.add_mem (A.mul_mem_left r hxA) hj2
  · have hc0pos : 0 < x.c0 := lt_of_le_of_ne x.c0_nonneg (Ne.symm hc0)
    let q : ℚ := z.c1 / x.c0
    have hq : 0 ≤ q := div_nonneg z.c1_nonneg hc0pos.le
    let r : TruncDegTwoRatNonneg := ⟨0, q, 0, le_rfl, hq⟩
    have hj2 : (⟨0, 0, z.c2 - q * x.c1, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A :=
      trunc_j2_mem_of_ne_zero hA hxA hxne (z.c2 - q * x.c1)
    have hsum : r * x + ⟨0, 0, z.c2 - q * x.c1, le_rfl, le_rfl⟩ = z := by
      ext
      · simp [r, hz0]
      · simp [r, q, div_mul_cancel₀ _ hc0]
      · simp [r]
    exact hsum ▸ A.add_mem (A.mul_mem_left r hxA) hj2

private theorem trunc_mem_of_c0_pos_le {A : Ideal TruncDegTwoRatNonneg}
    (hA : IsSemisubtractive A) {x y : TruncDegTwoRatNonneg} (hxA : x ∈ A)
    (hx0 : 0 < x.c0) (hy0 : 0 < y.c0) (hslope : x.c1 * y.c0 ≤ y.c1 * x.c0) : y ∈ A := by
  have hxne : x ≠ 0 := fun h ↦ by
    have hc := congrArg TruncDegTwoRatNonneg.c0 h
    simp only [tdr_zero_c0] at hc
    linarith
  have hx0ne : x.c0 ≠ 0 := ne_of_gt hx0
  let d0 : ℚ := y.c0 / x.c0
  let d1 : ℚ := (y.c1 * x.c0 - x.c1 * y.c0) / (x.c0 * x.c0)
  have hd0 : 0 ≤ d0 := div_nonneg hy0.le hx0.le
  have hd1 : 0 ≤ d1 := div_nonneg (sub_nonneg.mpr hslope) (mul_nonneg hx0.le hx0.le)
  let r : TruncDegTwoRatNonneg := ⟨d0, d1, 0, hd0, hd1⟩
  have hj2 : (⟨0, 0, y.c2 - (r * x).c2, le_rfl, le_rfl⟩ : TruncDegTwoRatNonneg) ∈ A :=
    trunc_j2_mem_of_ne_zero hA hxA hxne (y.c2 - (r * x).c2)
  have hsum : r * x + ⟨0, 0, y.c2 - (r * x).c2, le_rfl, le_rfl⟩ = y := by
    ext
    · simp only [tdr_add_c0, tdr_mul_c0, add_zero, r, d0]
      exact div_mul_cancel₀ y.c0 hx0ne
    · simp only [tdr_add_c1, tdr_mul_c1, add_zero, r, d0, d1]
      calc
        y.c0 / x.c0 * x.c1 + (y.c1 * x.c0 - x.c1 * y.c0) / (x.c0 * x.c0) * x.c0
            = (y.c0 * x.c1) / x.c0 + (y.c1 * x.c0 - x.c1 * y.c0) / x.c0 := by
              rw [div_mul_eq_mul_div]
              congr 1
              rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hx0ne hx0ne) hx0ne]
              ring
        _ = (y.c1 * x.c0) / x.c0 := by
              rw [← add_div]
              congr 1
              ring
        _ = y.c1 := mul_div_cancel_right₀ y.c1 hx0ne
    · simp only [tdr_add_c2]
      ring
  exact hsum ▸ A.add_mem (A.mul_mem_left r hxA) hj2

private theorem trunc_semisubtractive_total (A B : Ideal TruncDegTwoRatNonneg)
    (hA : IsSemisubtractive A) (hB : IsSemisubtractive B) : A ≤ B ∨ B ≤ A := by
  by_contra! hnot
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hnot.2
  have hxne : x ≠ 0 := fun h ↦ hxB (h ▸ B.zero_mem)
  have hyne : y ≠ 0 := fun h ↦ hyA (h ▸ A.zero_mem)
  have hxpos : 0 < x.c0 ∨ 0 < x.c1 := by
    by_contra! hle
    have hc0 : x.c0 = 0 := le_antisymm hle.1 x.c0_nonneg
    have hc1 : x.c1 = 0 := le_antisymm hle.2 x.c1_nonneg
    have hx_eq : x = ⟨0, 0, x.c2, le_rfl, le_rfl⟩ := by ext <;> simp [hc0, hc1]
    exact hxB (hx_eq ▸ trunc_j2_mem_of_ne_zero hB hyB hyne x.c2)
  have hypos : 0 < y.c0 ∨ 0 < y.c1 := by
    by_contra! hle
    have hc0 : y.c0 = 0 := le_antisymm hle.1 y.c0_nonneg
    have hc1 : y.c1 = 0 := le_antisymm hle.2 y.c1_nonneg
    have hy_eq : y = ⟨0, 0, y.c2, le_rfl, le_rfl⟩ := by ext <;> simp [hc0, hc1]
    exact hyA (hy_eq ▸ trunc_j2_mem_of_ne_zero hA hxA hxne y.c2)
  have hx0 : 0 < x.c0 := by
    by_contra! hle
    exact hxB (trunc_j1_mem_of_pos hB hyB hypos (le_antisymm hle x.c0_nonneg))
  have hy0 : 0 < y.c0 := by
    by_contra! hle
    exact hyA (trunc_j1_mem_of_pos hA hxA hxpos (le_antisymm hle y.c0_nonneg))
  rcases le_total (x.c1 * y.c0) (y.c1 * x.c0) with hxy | hyx
  · exact hyA (trunc_mem_of_c0_pos_le hA hxA hx0 hy0 hxy)
  · exact hxB (trunc_mem_of_c0_pos_le hB hyB hy0 hx0 hyx)

private def trunc_I1 : Ideal TruncDegTwoRatNonneg where
  carrier := {x | x.c0 = 0 ∧ x.c1 ≤ x.c2}
  zero_mem' := ⟨rfl, le_rfl⟩
  add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], add_le_add hx.2 hy.2⟩
  smul_mem' := fun r x hx ↦ by
    refine ⟨by simp [hx.1], ?_⟩
    change (r * x).c1 ≤ (r * x).c2
    simp only [tdr_mul_c1, tdr_mul_c2, hx.1, mul_zero, add_zero]
    have h1 : r.c0 * x.c1 ≤ r.c0 * x.c2 := mul_le_mul_of_nonneg_left hx.2 r.c0_nonneg
    have h2 : 0 ≤ r.c1 * x.c1 := mul_nonneg r.c1_nonneg x.c1_nonneg
    linarith

private def trunc_I2 : Ideal TruncDegTwoRatNonneg where
  carrier := {x | x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 ≤ 0}
  zero_mem' := ⟨rfl, rfl, le_rfl⟩
  add_mem' := fun {x y} hx hy ↦
    ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], add_nonpos hx.2.2 hy.2.2⟩
  smul_mem' := fun r x hx ↦
    ⟨by simp [hx.1], by simp [hx.1, hx.2.1], by
      change (r * x).c2 ≤ 0
      simp only [tdr_mul_c2, hx.1, hx.2.1, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos r.c0_nonneg hx.2.2⟩

private def trunc_I3 : Ideal TruncDegTwoRatNonneg where
  carrier := {x | x.c0 = 0 ∧ -x.c1 ≤ x.c2}
  zero_mem' := ⟨rfl, by norm_num⟩
  add_mem' := fun {x y} hx hy ↦
    ⟨by simp [hx.1, hy.1], by
      change -(x.c1 + y.c1) ≤ x.c2 + y.c2
      linarith [hx.2, hy.2]⟩
  smul_mem' := fun r x hx ↦ by
    refine ⟨by simp [hx.1], ?_⟩
    change -(r * x).c1 ≤ (r * x).c2
    simp only [tdr_mul_c1, tdr_mul_c2, hx.1, mul_zero, add_zero]
    have h1 : r.c0 * (-x.c1) ≤ r.c0 * x.c2 := mul_le_mul_of_nonneg_left hx.2 r.c0_nonneg
    have h2 : 0 ≤ r.c1 * x.c1 := mul_nonneg r.c1_nonneg x.c1_nonneg
    linarith

/-- Equivalence of `s`-irreducibility and `s`-strong irreducibility does not imply that `S` is an
arithmetic semiring: in `TruncDegTwoRatNonneg`, the lattice of semisubtractive ideals is totally
ordered (so every `s`-irreducible ideal is `s`-strongly irreducible), yet
`Ideal TruncDegTwoRatNonneg` fails to be distributive. -/
theorem exists_forall_isSIrreducible_isSStronglyIrreducible_not_isArithmeticSemiring :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      (∀ I : Ideal S, IsSIrreducible I → IsSStronglyIrreducible I) ∧ ¬ IsArithmeticSemiring S := by
  refine ⟨TruncDegTwoRatNonneg, inferInstance, inferInstance, ?_, ?_⟩
  · intro I hIrr
    refine ⟨hIrr.1, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    rcases trunc_semisubtractive_total B₁ B₂ hB₁ hB₂ with h12 | h21
    · exact Or.inl (le_trans (le_inf le_rfl h12) hinf)
    · exact Or.inr (le_trans (le_inf h21 le_rfl) hinf)
  · intro harith
    rw [isArithmeticSemiring_def] at harith
    have heq := harith trunc_I3 trunc_I1 trunc_I2
    let z : TruncDegTwoRatNonneg := ⟨0, 1, 0, le_rfl, zero_le_one⟩
    have hz_lhs : z ∈ trunc_I3 ⊓ (trunc_I1 ⊔ trunc_I2) := by
      refine ⟨⟨rfl, by norm_num⟩, ?_⟩
      let a : TruncDegTwoRatNonneg := ⟨0, 1, 1, le_rfl, zero_le_one⟩
      let b : TruncDegTwoRatNonneg := ⟨0, 0, -1, le_rfl, le_rfl⟩
      have ha : a ∈ trunc_I1 := ⟨rfl, le_rfl⟩
      have hb : b ∈ trunc_I2 := ⟨rfl, rfl, by norm_num⟩
      have hab : a + b = z := by ext <;> norm_num [a, b, z]
      exact hab ▸ Submodule.add_mem_sup ha hb
    rw [heq] at hz_lhs
    obtain ⟨u, ⟨_, hu1⟩, v, ⟨hv3, hv2⟩, huv⟩ := Submodule.mem_sup.mp hz_lhs
    have hv_zero : v = 0 := by
      ext
      · exact hv2.1
      · exact hv2.2.1
      · have h0 : 0 ≤ v.c2 := by linarith [hv3.2, hv2.2.1]
        exact le_antisymm hv2.2.2 h0
    have huz : u = z := by simpa [hv_zero] using huv
    have hz1 : z ∈ trunc_I1 := huz ▸ hu1
    exact absurd hz1.2 (by norm_num [z])

/-- Every `s`-irreducible ideal of a commutative semiring `S` is `s`-strongly irreducible if and
only if `SemisubtractiveIdeal S` is a distributive lattice. -/
theorem forall_isSIrreducible_imp_isSStronglyIrreducible_iff_distrib
    {S : Type*} [CommSemiring S] :
    (∀ I : Ideal S, IsSIrreducible I → IsSStronglyIrreducible I) ↔
      ∀ A B C : SemisubtractiveIdeal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  constructor
  · intro h A B C
    refine le_antisymm ?_ (sup_le (inf_le_inf_left A le_sup_left) (inf_le_inf_left A le_sup_right))
    let D : SemisubtractiveIdeal S := (A ⊓ B) ⊔ (A ⊓ C)
    rw [← toIdeal_le_toIdeal, toIdeal_inf, toIdeal_sup]
    by_contra hnot
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hnot
    obtain ⟨P, hPirr, _, hDP, hxP⟩ :=
      exists_isSIrreducible_le_and_notMem D.isSemisubtractive hnx
    have hPstr : IsSStronglyIrreducible P := h P hPirr
    have hAB : A.toIdeal ⊓ B.toIdeal ≤ P :=
      le_trans (toIdeal_le_toIdeal.mpr (le_sup_left (a := A ⊓ B) (b := A ⊓ C))) hDP
    have hAC : A.toIdeal ⊓ C.toIdeal ≤ P :=
      le_trans (toIdeal_le_toIdeal.mpr (le_sup_right (a := A ⊓ B) (b := A ⊓ C))) hDP
    have hAP : ¬ A.toIdeal ≤ P := fun hle ↦ hxP (hle hx.1)
    have hBP : B.toIdeal ≤ P :=
      (hPstr.2 A.isSemisubtractive B.isSemisubtractive hAB).resolve_left hAP
    have hCP : C.toIdeal ≤ P :=
      (hPstr.2 A.isSemisubtractive C.isSemisubtractive hAC).resolve_left hAP
    exact hxP ((sup_le hBP hCP) hx.2)
  · intro hdistrib I hIrr
    refine ⟨hIrr.1, fun B₁ B₂ hB₁ hB₂ hinf ↦ ?_⟩
    let A : SemisubtractiveIdeal S := ⟨I, hIrr.1⟩
    let X₁ : SemisubtractiveIdeal S := ⟨B₁, hB₁⟩
    let X₂ : SemisubtractiveIdeal S := ⟨B₂, hB₂⟩
    have hsup_inf : (A ⊔ X₁) ⊓ (A ⊔ X₂) = A := by
      rw [hdistrib (A ⊔ X₁) A X₂]
      have h1 : (A ⊔ X₁) ⊓ A = A := inf_of_le_right le_sup_left
      have h2 : (A ⊔ X₁) ⊓ X₂ = (X₂ ⊓ A) ⊔ (X₂ ⊓ X₁) := by rw [inf_comm, hdistrib X₂ A X₁]
      rw [h1, h2]
      refine sup_eq_left.mpr (sup_le inf_le_right ?_)
      rw [inf_comm]
      exact toIdeal_le_toIdeal.mp hinf
    have hsup_inf' : (I ⊔ B₁) ⊓ (I ⊔ B₂) = I :=
      congrArg SemisubtractiveIdeal.toIdeal hsup_inf
    rcases hIrr.2 (hIrr.1.sup hB₁) (hIrr.1.sup hB₂) hsup_inf' with h1 | h2
    · exact Or.inl (h1 ▸ le_sup_right)
    · exact Or.inr (h2 ▸ le_sup_right)

/-- In an arithmetic commutative semiring `S`, every semisubtractive ideal `A` is the intersection
of all `s`-strongly irreducible ideals containing `A`. -/
theorem eq_sInf_isSStronglyIrreducible_of_isArithmeticSemiring {S : Type*} [CommSemiring S]
    (harith : IsArithmeticSemiring S) {A : Ideal S} (hA : IsSemisubtractive A) :
    A = sInf {B : Ideal S | IsSStronglyIrreducible B ∧ A ≤ B} := by
  have hset :
      {B : Ideal S | IsSStronglyIrreducible B ∧ A ≤ B} =
        {B : Ideal S | IsSIrreducible B ∧ A ≤ B} := by
    ext B
    exact ⟨fun ⟨hB, hAB⟩ ↦ ⟨hB.isSIrreducible, hAB⟩, fun ⟨hB, hAB⟩ ↦
      ⟨(isSIrreducible_iff_isSStronglyIrreducible_of_isArithmeticSemiring harith hB.1).mp hB,
        hAB⟩⟩
  rw [hset]
  exact eq_sInf_isSIrreducible hA

end Papers.arxiv_2409_16192
