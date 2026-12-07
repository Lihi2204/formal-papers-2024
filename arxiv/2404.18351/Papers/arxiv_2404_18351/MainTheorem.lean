/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Entin, "Maximal Ideals in Commutative
   Rings and the Axiom of Choice", arXiv:2404.18351v3, https://arxiv.org/abs/2404.18351v3.
   Original paper copyright (c) 2025 Alexei Entin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_18351.PolynomialOrder

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Conclusion of the Proof: Localization Maximal Ideals Imply Weak Zorn and Choice

This module formalizes Section 4 (`main.tex:186–189`) and Section 1 (`main.tex:86`, and the
equivalence `MIT ↔ AC`) of Alexei Entin, *"Maximal Ideals in Commutative Rings and the Axiom of
Choice"* (`arXiv:2404.18351v3`):

- **Proposition 7** (`main.tex:124, 188`):
  - `maximalElemOfBigLocalizationMaximal`: explicit witness-to-witness construction piping a
    maximal ideal `M` of `Localization (bigSubmonoid R X)` and a compatible-subset upper-bound
    selector `ubFn` directly to the maximal element `ubFn (variableSet (Ideal.comap _ M)) _` of
    `X`, certified by definitional equality (`maximalElemOfBigLocalizationMaximal_val`).
  - `prop_central`: any non-empty poset `X` satisfying the condition of `WZL` whose polynomial
    localizations `Localization S` (`0 ∉ S`) over a domain `R` admit maximal ideals has a maximal
    element.
- **Theorem 1** (`main.tex:86, 122`):
  - `weakZorn_of_localization_hasMaximalIdeal`: derives `WeakZornPrinciple` from the polynomial
    localization maximal-ideal hypothesis over any domain `R`.
  - `thm_main_choiceGraph`, `thm_main_zorn`, `thm_main_setFamilyChoice_of_uniqueChoice`, and
    `thm_main`: derives `AC` (both as ZF functional choice graphs via Proposition 6(i) and as
    set-family choice functions `f : I → ⋃ i, A i` matching `main.tex:64` verbatim via Unique
    Choice on the unique maximal graph) and `ZL` from polynomial localization maximal ideals over
    any domain `R`.
- **Full Equivalence `MIT ↔ WZL ↔ ZL ↔ AC`**:
  - `nontrivial_localization_of_zero_notMem`: for any domain `A` and multiplicative submonoid `S`
    with `0 ∉ S`, `Localization S` is nontrivial (`0 ≠ 1`), connecting `MaximalIdealPrinciple`
    (`main.tex:60`) to the hypothesis of Theorem 1 (`main.tex:86`).
  - `maximalIdeal_implies_weakZorn`, `maximalIdeal_implies_choiceGraph`,
    `maximalIdeal_iff_weakZorn`, `maximalIdeal_iff_zorn`, and `maximalIdeal_iff_setFamilyChoice`.
-/

public section

namespace Papers.arxiv_2404_18351

universe u v

/-! ### Section 4: Proof of Proposition 7 (`main.tex:124, 188`) -/

/-- Core poset step of Section 4 (`main.tex:188`):
If `Y ⊆ X` is maximal compatible (`IsMaximalCompatible Y`) and `x` is an upper bound on `Y` in a
poset `X`, then `x` is a maximal element of `X` (`IsMaximalElem x` and `IsMax x`), because any
`y : X` with `x < y` would make `insert y (insert x Y)` a strictly larger upward-compatible
subset of `X`. Proved without `Classical.choice`. -/
@[constructive_zf]
theorem isMaximalElem_of_isMaximalCompatible_upperBound {X : Type u} [PartialOrder X]
    {Y : Set X} (hY : IsMaximalCompatible Y) {x : X} (hx : IsPosetUpperBound Y x) :
    IsMaximalElem x := by
  rintro ⟨y, hxy⟩
  let Y' : Set X := insert y (insert x Y)
  have hY'_compat : IsUpwardCompatible Y' := by
    intro F hFY'
    refine ⟨y, fun z hzF => ?_⟩
    rcases Set.mem_insert_iff.mp (hFY' hzF) with rfl | hz'
    · exact le_refl _
    · rcases Set.mem_insert_iff.mp hz' with rfl | hzY
      · exact le_of_lt hxy
      · exact le_trans (hx hzY) (le_of_lt hxy)
  have hY_sub : Y ⊆ Y' := fun z hz => Set.mem_insert_of_mem y (Set.mem_insert_of_mem x hz)
  have hEq : Y' = Y := hY.2 hY'_compat hY_sub
  have hy_in_Y : y ∈ Y := hEq ▸ Set.mem_insert y (insert x Y)
  exact not_le_of_gt hxy (hx hy_in_Y)

/-- **Proposition 7 Witness-to-Witness Construction**
(`main.tex:124, 188`):
Given a domain `R`, a poset `X`, an explicit maximal ideal `M` of
`Localization (bigSubmonoid R X)`, and an upper-bound witness function `ubFn` for upward-compatible
subsets of `X`, directly returns the maximal element `ubFn (variableSet (Ideal.comap _ M)) _` of
`X` without invoking Zorn's lemma or Krull's theorem from `Mathlib`. -/
@[expose] noncomputable def maximalElemOfBigLocalizationMaximal {R : Type v} {X : Type u}
    [CommRing R] [IsDomain R] [PartialOrder X]
    (M : Ideal (Localization (bigSubmonoid R X))) (hM : M.IsMaximal)
    (ubFn : ∀ Y : Set X, IsUpwardCompatible Y → { x : X // IsPosetUpperBound Y x }) :
    { x : X // IsMaximalElem x } :=
  let P := localizationMaximalToMaximalSmallIdeal M hM
  let hY := isMaximalCompatible_variableSet_of_isMaximalSmallIdeal P.2
  let xUb := ubFn (variableSet P.1) hY.1
  ⟨xUb.1, isMaximalElem_of_isMaximalCompatible_upperBound hY xUb.2⟩

/-- Definitional-equality (`rfl`) certificate that `maximalElemOfBigLocalizationMaximal` computes
its output element directly from `M` via `P = Ideal.comap (algebraMap _ _) M` and `Y = P ∩ X`
rather than selecting an arbitrary element via `Classical.choice`. -/
theorem maximalElemOfBigLocalizationMaximal_val {R : Type v} {X : Type u}
    [CommRing R] [IsDomain R] [PartialOrder X]
    (M : Ideal (Localization (bigSubmonoid R X))) (hM : M.IsMaximal)
    (ubFn : ∀ Y : Set X, IsUpwardCompatible Y → { x : X // IsPosetUpperBound Y x }) :
    (maximalElemOfBigLocalizationMaximal M hM ubFn).1 =
      (ubFn
        (variableSet
          (Ideal.comap (algebraMap (MvPolynomial X R) (Localization (bigSubmonoid R X))) M))
        (isUpwardCompatible_variableSet_of_isMaximalSmallIdeal
          (localizationMaximalToMaximalSmallIdeal M hM).2)).1 :=
  rfl

/-- **Proposition 7** (`main.tex:124, 188`, sharp repaired form with
`[Nonempty X]` and `0 ∉ S`):
Let `R` be a domain and `X` a non-empty set of variables. If for every multiplicative subset `S` of
`MvPolynomial X R` with `0 ∉ S` the localization `Localization S` has a maximal ideal, then any
partial order on `X` in which every upward-compatible subset has an upper bound contains a maximal
element. -/
theorem prop_central {R : Type v} {X : Type u}
    [CommRing R] [IsDomain R] [PartialOrder X] [Nonempty X]
    (hloc : ∀ S : Submonoid (MvPolynomial X R),
      (0 : MvPolynomial X R) ∉ S → ∃ M : Ideal (Localization S), M.IsMaximal)
    (hWZL_cond : ∀ Y : Set X, IsUpwardCompatible Y → ∃ x : X, IsPosetUpperBound Y x) :
    ∃ m : X, IsMaximalElem m := by
  rcases exists_isMaximalSmallIdeal hloc with ⟨P, hP⟩
  have hY : IsMaximalCompatible (variableSet P) :=
    isMaximalCompatible_variableSet_of_isMaximalSmallIdeal hP
  rcases hWZL_cond (variableSet P) hY.1 with ⟨x, hx⟩
  exact ⟨x, isMaximalElem_of_isMaximalCompatible_upperBound hY hx⟩

/-! ### Theorem 1 (`main.tex:86`) & Full `MIT ↔ AC` Equivalence -/

/-- Localization maximal-ideal hypothesis of **Theorem 1 (`main.tex:86`)**
and **Lemma 14 (`main.tex:155`)** for a fixed domain `R` across all
variable types `X : Type u` with `(0 : MvPolynomial X R) ∉ S`. -/
@[expose] def PolynomialLocalizationMaximalFor (R : Type v) [CommRing R] : Prop :=
  ∀ (X : Type u) (S : Submonoid (MvPolynomial X R)),
    (0 : MvPolynomial X R) ∉ S → ∃ M : Ideal (Localization S), M.IsMaximal

theorem polynomialLocalizationMaximalFor_def (R : Type v) [CommRing R] :
    PolynomialLocalizationMaximalFor.{u} R ↔
      ∀ (X : Type u) (S : Submonoid (MvPolynomial X R)),
        (0 : MvPolynomial X R) ∉ S → ∃ M : Ideal (Localization S), M.IsMaximal :=
  Iff.rfl

/-- **Unique Choice** (`∃!`-comprehension from single-valued total graphs to functions):
In ZF set theory a function *is* its graph, whereas in Lean's type theory extracting a term-level
function `∀ i, A i` from `∀ i, ∃! a : A i, R i a` requires unique-witness comprehension. -/
@[expose] def UniqueChoicePrinciple : Prop :=
  ∀ {I : Type u} (A : I → Type u) (R : ∀ i : I, A i → Prop),
    (∀ i : I, ∃! a : A i, R i a) → Nonempty (∀ i : I, A i)

theorem uniqueChoicePrinciple_def :
    UniqueChoicePrinciple.{u} ↔
      ∀ {I : Type u} (A : I → Type u) (R : ∀ i : I, A i → Prop),
        (∀ i : I, ∃! a : A i, R i a) → Nonempty (∀ i : I, A i) :=
  Iff.rfl

/-- `DependentChoicePrinciple` implies `UniqueChoicePrinciple` (`0` `Classical.choice` in the
reduction!): every unique-existence witness `∃! a : A i, R i a` in particular witnesses
`Nonempty { a : A i // R i a }`, from which `DependentChoicePrinciple` selects a section. -/
@[constructive_zf]
theorem dependentChoice_implies_uniqueChoice
    (hDC : DependentChoicePrinciple.{u}) :
    UniqueChoicePrinciple.{u} := by
  intro I A R huniq
  have hne : ∀ i : I, Nonempty { a : A i // R i a } := fun i =>
    let ⟨a, ha, _⟩ := huniq i
    ⟨⟨a, ha⟩⟩
  rcases hDC (fun i => { a : A i // R i a }) hne with ⟨s⟩
  exact ⟨fun i => (s i).1⟩

/-- `ChoiceGraphPrinciple` together with `UniqueChoicePrinciple` yields `DependentChoicePrinciple`
(`0` `Classical.choice` in the reduction!). -/
@[constructive_zf]
theorem dependentChoice_of_choiceGraph_and_uniqueChoice
    (hCG : ChoiceGraphPrinciple.{u}) (hUC : UniqueChoicePrinciple.{u}) :
    DependentChoicePrinciple.{u} := by
  intro I A hne
  rcases hCG A hne with ⟨f, htot⟩
  refine hUC A (fun i a => ⟨i, a⟩ ∈ f.graph) fun i => ?_
  rcases htot i with ⟨a, ha⟩
  exact ⟨a, ha, fun b hb => f.singleValued hb ha⟩

/-- Constructive decomposition (`0` `Classical.choice` in both directions!):
`DependentChoicePrinciple` is equivalent to `ChoiceGraphPrinciple` (multi-valued selection reduced
to single-valued functional graphs) plus `UniqueChoicePrinciple` (`∃!`-comprehension). -/
@[constructive_zf]
theorem dependentChoice_iff_choiceGraph_and_uniqueChoice :
    DependentChoicePrinciple.{u} ↔ ChoiceGraphPrinciple.{u} ∧ UniqueChoicePrinciple.{u} := by
  constructor
  · intro hDC
    refine ⟨?_, dependentChoice_implies_uniqueChoice hDC⟩
    intro I A hne
    rcases hDC A hne with ⟨c⟩
    exact ⟨PartialChoiceGraph.ofChoiceFn c, PartialChoiceGraph.isTotal_ofChoiceFn c⟩
  · rintro ⟨hCG, hUC⟩
    exact dependentChoice_of_choiceGraph_and_uniqueChoice hCG hUC

/-- Deriving `WeakZornPrinciple.{u}` from `PolynomialLocalizationMaximalFor.{u} R` for any domain
`R` (`main.tex:122, 124`). -/
theorem weakZorn_of_localization_hasMaximalIdeal (R : Type v) [CommRing R] [IsDomain R]
    (hloc : PolynomialLocalizationMaximalFor.{u} R) :
    WeakZornPrinciple.{u} := by
  intro X _ _ hWZL_cond
  exact prop_central (hloc X) hWZL_cond

/-- **Theorem 1 (ZF Choice-Graph Form)** (`main.tex:86, 122`):
Let `R` be a domain and assume that for every variable set `X` and every multiplicative subset `S`
of `R[X]` with `0 ∉ S`, the localization `S⁻¹ R[X]` has a maximal ideal. Then the Axiom of Choice
holds for functional graphs (`ChoiceGraphPrinciple`), proved by combining Proposition 7
(`prop_central`) with Proposition 6(i) (`prop_wzl_implies_choiceGraph_zf`). -/
theorem thm_main_choiceGraph (R : Type v) [CommRing R] [IsDomain R]
    (hloc : PolynomialLocalizationMaximalFor.{u} R) :
    ChoiceGraphPrinciple.{u} :=
  prop_wzl_implies_choiceGraph_zf Classical.em
    (weakZorn_of_localization_hasMaximalIdeal R hloc)

/-- **Theorem 1 (Zorn's Lemma Form)** (`main.tex:86, 106, 122`):
Under the localization hypothesis of Theorem 1 for any domain `R`, Zorn's Lemma (`ZornPrinciple`)
holds, combining Proposition 7 (`prop_central`) with Proposition 6(ii) (`prop_wzl_implies_zorn_zf`).
-/
theorem thm_main_zorn (R : Type v) [CommRing R] [IsDomain R]
    (hloc : PolynomialLocalizationMaximalFor.{u} R) :
    ZornPrinciple.{u} :=
  prop_wzl_implies_zorn_zf Classical.em
    (weakZorn_of_localization_hasMaximalIdeal R hloc)

/-- **Theorem 1 (Set-Family Function Form with Explicit Unique Choice)**
(`main.tex:64, 86`):
Derives `SetFamilyChoicePrinciple` (`∃ f : I → ⋃ i, A i, ∀ i, (f i : U) ∈ A i`) from
`PolynomialLocalizationMaximalFor R` and `UniqueChoicePrinciple`, using Entin's polynomial
localization argument to narrow arbitrary multi-valued choice down to a single-valued total choice
graph `f` before applying `hUC`. -/
theorem thm_main_setFamilyChoice_of_uniqueChoice (R : Type v) [CommRing R] [IsDomain R]
    (hUC : UniqueChoicePrinciple.{u})
    (hloc : PolynomialLocalizationMaximalFor.{u} R) :
    SetFamilyChoicePrinciple.{u} :=
  dependentChoice_iff_setFamilyChoice.mp
    (dependentChoice_of_choiceGraph_and_uniqueChoice (thm_main_choiceGraph R hloc) hUC)

/-- **Theorem 1 (Headline Set-Family Choice Statement)** (`main.tex:64, 86`):
Let `R` be a domain and assume that for every set of variables `X` and any multiplicative subset
`S` of `MvPolynomial X R` with `0 ∉ S`, the localization `Localization S` has a maximal ideal.
Then `SetFamilyChoicePrinciple` (`∃ f : I → ⋃ i, A i, ∀ i, (f i : U) ∈ A i`) holds. -/
theorem thm_main (R : Type v) [CommRing R] [IsDomain R]
    (hloc : PolynomialLocalizationMaximalFor.{u} R) :
    SetFamilyChoicePrinciple.{u} := by
  intro I U A hne
  have hUC : UniqueChoicePrinciple.{u} := fun B Rel huniq =>
    ⟨fun i => Classical.choose (huniq i).exists⟩
  exact thm_main_setFamilyChoice_of_uniqueChoice R hUC hloc A hne

/-! ### Bridging `MIT` (`main.tex:60`) and `Theorem 1` (`main.tex:86`): Full Equivalence Circle -/

/-- Over any commutative ring `A`, if `S : Submonoid A` satisfies `0 ∉ S`, then `Localization S`
is a nontrivial commutative ring (`0 ≠ 1`). Proved without `Classical.choice`! -/
@[constructive_zf]
theorem nontrivial_localization_of_zero_notMem {A : Type u} [CommRing A]
    {S : Submonoid A} (h0 : (0 : A) ∉ S) :
    Nontrivial (Localization S) := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  rw [← Localization.mk_zero (1 : S), ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at h01
  rcases h01 with ⟨t, ht⟩
  have ht0 : (t : A) = 0 := by
    simpa [mul_zero, mul_one, one_mul] using ht.symm
  exact h0 (ht0 ▸ t.2)

/-- `ULift.{u} ℤ` as a universe-`u` integral domain (`0` `Classical.choice` on `ULiftInt` and
`ULiftInt.instCommRing`) so that `MaximalIdealPrinciple.{u}` at a single universe `u` instantiates
Theorem 1 at the same universe `u` via `(ULift.{u} ℤ)[X]`. -/
@[expose] def ULiftInt : Type u := ULift.{u} ℤ

namespace ULiftInt

/-- Commutative ring structure on `ULiftInt.{u}` lifted from `ℤ`. -/
@[constructive_zf]
scoped instance instCommRing : CommRing ULiftInt.{u} where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.down + b.down⟩
  mul a b := ⟨a.down * b.down⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul n a := ⟨n • a.down⟩
  npow n a := ⟨a.down ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := ULift.ext (add_assoc a.down b.down c.down)
  zero_add a := ULift.ext (zero_add a.down)
  add_zero a := ULift.ext (add_zero a.down)
  nsmul_zero a := ULift.ext (zero_smul ℕ a.down)
  nsmul_succ n a := ULift.ext (succ_nsmul a.down n)
  add_comm a b := ULift.ext (add_comm a.down b.down)
  sub_eq_add_neg a b := ULift.ext (sub_eq_add_neg a.down b.down)
  zsmul_zero' a := ULift.ext (zero_smul ℤ a.down)
  zsmul_succ' n a := ULift.ext (SubNegMonoid.zsmul_succ' n a.down)
  zsmul_neg' n a := ULift.ext (SubNegMonoid.zsmul_neg' n a.down)
  neg_add_cancel a := ULift.ext (neg_add_cancel a.down)
  mul_assoc a b c := ULift.ext (mul_assoc a.down b.down c.down)
  one_mul a := ULift.ext (one_mul a.down)
  mul_one a := ULift.ext (mul_one a.down)
  zero_mul a := ULift.ext (zero_mul a.down)
  mul_zero a := ULift.ext (mul_zero a.down)
  left_distrib a b c := ULift.ext (mul_add a.down b.down c.down)
  right_distrib a b c := ULift.ext (add_mul a.down b.down c.down)
  mul_comm a b := ULift.ext (mul_comm a.down b.down)
  npow_zero a := ULift.ext (pow_zero a.down)
  npow_succ n a := ULift.ext (pow_succ a.down n)
  natCast_zero := ULift.ext Int.cast_zero
  natCast_succ n := ULift.ext (Nat.cast_succ n)
  intCast_ofNat _ := ULift.ext rfl
  intCast_negSucc _ := ULift.ext rfl

/-- Integral domain structure on `ULiftInt.{u}` lifted from `ℤ`. -/
@[constructive_zf]
scoped instance instIsDomain : IsDomain ULiftInt.{u} where
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => Nat.noConfusion (Int.ofNat.inj (congrArg ULift.down h))⟩
  mul_left_cancel_of_ne_zero := fun {a} ha {_ _} h => by
    have ha' : a.down ≠ 0 := fun h0 => ha (ULift.ext h0)
    exact ULift.ext (Int.eq_of_mul_eq_mul_left ha' (congrArg ULift.down h))
  mul_right_cancel_of_ne_zero := fun {a} ha {_ _} h => by
    have ha' : a.down ≠ 0 := fun h0 => ha (ULift.ext h0)
    exact ULift.ext (Int.eq_of_mul_eq_mul_right ha' (congrArg ULift.down h))

end ULiftInt

open scoped ULiftInt

/-- `MaximalIdealPrinciple.{u}` implies Theorem 1's localization hypothesis over `ULiftInt.{u}`:
for every `X : Type u` and `S : Submonoid (MvPolynomial X ULiftInt.{u})` with `0 ∉ S`,
`Localization S` lies in `Type u`, is a nontrivial commutative ring, and therefore has a maximal
ideal by `MIT`. -/
theorem maximalIdeal_implies_polyLocalizationMaximal_uliftInt
    (hMIT : MaximalIdealPrinciple.{u}) :
    PolynomialLocalizationMaximalFor.{u, u} ULiftInt.{u} := by
  intro X S h0
  have : Nontrivial (Localization S) := nontrivial_localization_of_zero_notMem h0
  exact hMIT (Localization S)

/-- **`MIT ⇒ WZL`** (`main.tex:60, 86, 124`): `MaximalIdealPrinciple` implies `WeakZornPrinciple`
via Entin's localized polynomial ring construction over `ULiftInt`. -/
theorem maximalIdeal_implies_weakZorn :
    MaximalIdealPrinciple.{u} → WeakZornPrinciple.{u} := fun hMIT =>
  weakZorn_of_localization_hasMaximalIdeal ULiftInt.{u}
    (maximalIdeal_implies_polyLocalizationMaximal_uliftInt hMIT)

/-- **`MIT ⇒ AC` (Choice-Graph Form)** (`main.tex:50, 60, 64, 86`):
`MaximalIdealPrinciple` implies `ChoiceGraphPrinciple` via Entin's Theorem 1. -/
theorem maximalIdeal_implies_choiceGraph :
    MaximalIdealPrinciple.{u} → ChoiceGraphPrinciple.{u} := fun hMIT =>
  thm_main_choiceGraph ULiftInt.{u}
    (maximalIdeal_implies_polyLocalizationMaximal_uliftInt hMIT)

/-- **Full Equivalence `MIT ↔ WZL`** (`main.tex:50, 60, 102, 118`):
Combines `maximalIdeal_implies_weakZorn` (`MIT ⇒ WZL`) with `weakZorn_implies_maximalIdeal_zf`
(`WZL ⇒ MIT`). -/
theorem maximalIdeal_iff_weakZorn :
    MaximalIdealPrinciple.{u} ↔ WeakZornPrinciple.{u} :=
  ⟨maximalIdeal_implies_weakZorn, weakZorn_implies_maximalIdeal_zf Classical.em⟩

/-- **Full Equivalence `MIT ↔ ZL`** (`main.tex:50, 60, 100, 106`):
Combines `MIT ↔ WZL` with `WZL ↔ ZL` (`weakZorn_iff_zorn_zf`). -/
theorem maximalIdeal_iff_zorn :
    MaximalIdealPrinciple.{u} ↔ ZornPrinciple.{u} :=
  maximalIdeal_iff_weakZorn.trans (weakZorn_iff_zorn_zf Classical.em)

/-- **Full Equivalence `MIT ↔ AC` (`SetFamilyChoicePrinciple`)** (`main.tex:50, 60, 64, 86`):
Every nontrivial commutative ring has a maximal ideal if and only if every family of non-empty
sets admits a choice function (`dependentChoice_implies_maximalIdeal` for `AC ⇒ MIT`, and Entin's
`thm_main` over `ULiftInt` for `MIT ⇒ AC`). -/
theorem maximalIdeal_iff_setFamilyChoice :
    MaximalIdealPrinciple.{u} ↔ SetFamilyChoicePrinciple.{u} :=
  ⟨fun hMIT => thm_main ULiftInt.{u} (maximalIdeal_implies_polyLocalizationMaximal_uliftInt hMIT),
   fun hSC => dependentChoice_implies_maximalIdeal (dependentChoice_iff_setFamilyChoice.mpr hSC)⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Theorem (`R = ℤ`) -/

/-- Concrete intended-domain joint non-vacuity witness for **Theorem 1** and
**Proposition 7** on the integral domain `R = ℤ`:
1. `ℤ` is a domain satisfying `PolynomialLocalizationMaximalFor.{0} ℤ` (verified via
   `nontrivial_localization_of_zero_notMem` and Krull's theorem on nontrivial localizations);
2. Running Entin's Theorem 1 pipeline on `R = ℤ` produces an explicit choice function on the
   non-trivial infinite family `A (n : ℕ) = { k : ℤ | (n : ℤ) < k }` selecting `f n > n` for every
   `n : ℕ`. -/
theorem thm_main_joint_nonvacuity :
    PolynomialLocalizationMaximalFor.{0} ℤ ∧
      ∃ f : ℕ → ↥(⋃ n : ℕ, { k : ℤ | (n : ℤ) < k }),
        ∀ n : ℕ, (n : ℤ) < (f n : ℤ) := by
  have hloc : PolynomialLocalizationMaximalFor.{0} ℤ := by
    intro X S h0
    have : Nontrivial (Localization S) := nontrivial_localization_of_zero_notMem h0
    exact Ideal.exists_maximal (Localization S)
  have hAC : SetFamilyChoicePrinciple.{0} := thm_main ℤ hloc
  let A : ℕ → Set ℤ := fun n => { k : ℤ | (n : ℤ) < k }
  have hAne : ∀ n : ℕ, (A n).Nonempty := fun n => ⟨(n : ℤ) + 1, lt_add_one (n : ℤ)⟩
  rcases hAC A hAne with ⟨f, hf⟩
  exact ⟨hloc, f, fun n => hf n⟩

end Papers.arxiv_2404_18351
