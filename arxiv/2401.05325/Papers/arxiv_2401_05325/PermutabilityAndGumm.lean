module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Diana Rodelo,
   "Categorical aspects of congruence distributivity", Theory and Applications of Categories
   (DOI: https://doi.org/10.70930/tac/ugrides5), arXiv:2401.05325 (v1),
   https://arxiv.org/abs/2401.05325v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05325.JonssonCharacterization
public import Papers.arxiv_2401_05325.TrapezoidAndFactorPermutable

/-!
# Permutability, Equivalence Distributivity, and Gumm Categories for Jónsson Categories

This module formalizes the permutability and Gumm-category consequences of Subsection 3.1 of
Michael Hoefnagel and Diana Rodelo, *Categorical aspects of congruence distributivity*
(`arXiv:2401.05325v1`), under standard Lean axioms:

1. Connection between `n`-permutability (`IsPermutableCategory C n`, `2 ≤ n`) and binary joins of
   equivalence relations (`hasEqRelJoins_of_isPermutable`), the iterated alternating distributivity
   bound `R ⊓ (S, T)_j ≤ (R ⊓ S) ⊔ (R ⊓ T)` in `n`-permutable Jónsson categories
   (`inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson`), and the equivalence between
   `IsEquivDistributive C` and `IsJonssonCategory C (n - 1)` (or `∃ k, IsJonssonCategory C k`)
   with Mal'tsev (`n = 2`) and Goursat (`n = 3`) specializations.
2. Implication from Jónsson categories of any order to the categorical trapezoid lemma
   (`isTrapezoidCategory_of_exists_isJonssonCategory`, `IsJonssonCategory.isTrapezoidCategory`),
   Gumm's shifting lemma (`IsTrapezoidCategory.isGummCategory`, `IsJonssonCategory.isGummCategory`),
   and factor permutability (`IsJonssonCategory.isFactorPermutable`).
3. Non-distributive Mal'tsev obstructions
   (`not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive`) and concrete Gumm categories that
   are not Jónsson of any order (`ModuleCat.{u} ℤ` and `GrpCat.{u}`).

## Main declarations
- `Papers.arxiv_2401_05325.hasEqRelJoins_of_isPermutable`,
  `Papers.arxiv_2401_05325.hasEqRelJoins_sup_eq_eqRelJoin`,
  `Papers.arxiv_2401_05325.inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.inf_altRelComp_le_eqRelJoin`: binary joins and
  iterated alternating meet-over-join inequality in `n`-permutable Jónsson categories.
- `Papers.arxiv_2401_05325.isEquivDistributive_iff_isJonssonCategory_of_isPermutable`,
  `Papers.arxiv_2401_05325.isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable`,
  `Papers.arxiv_2401_05325.isEquivDistributive_iff_isJonssonCategory_one_of_isMaltsev`,
  `Papers.arxiv_2401_05325.isEquivDistributive_iff_isJonssonCategory_two_of_isGoursat`:
  equivalence between equivalence distributivity and Jónsson order `n - 1` under `n`-permutability.
- `Papers.arxiv_2401_05325.isTrapezoidCategory_of_exists_isJonssonCategory`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.isTrapezoidCategory`,
  `Papers.arxiv_2401_05325.IsTrapezoidCategory.isGummCategory`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.isGummCategory`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.isFactorPermutable`: trapezoid, Gumm, and
  factor-permutability consequences of the Jónsson property.
- `Papers.arxiv_2401_05325.not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive`,
  `Papers.arxiv_2401_05325.isGummCategory_moduleCat_int`,
  `Papers.arxiv_2401_05325.not_isJonssonCategory_moduleCat_int`,
  `Papers.arxiv_2401_05325.not_isEquivDistributive_grpCat`,
  `Papers.arxiv_2401_05325.not_isJonssonCategory_grpCat`: non-Jónsson Gumm categories.

## Source correspondence
References labels in `main.tex` (`arXiv:2401.05325v1`):
- `\label{join in n-permutable cat}`, `\label{proposition: n-permutable+Jonsson implies ...}` ↔
  `hasEqRelJoins_of_isPermutable`, `hasEqRelJoins_sup_eq_eqRelJoin`,
  `inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson`,
  `IsJonssonCategory.inf_altRelComp_le_eqRelJoin`,
  `inf_altRelComp_le_sup_of_isPermutable_of_exists_isJonsson`
- `\label{proposition: n-permutable and J_n}` ↔
  `isEquivDistributive_iff_isJonssonCategory_of_isPermutable`,
  `isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable`,
  `exists_isJonssonCategory_iff_of_isPermutable`,
  `isEquivDistributive_iff_isJonssonCategory_one_of_isMaltsev`,
  `isEquivDistributive_iff_isJonssonCategory_two_of_isGoursat`
- `\label{J_n-closed implies trapezoid lemma}` ↔
  `isTrapezoidCategory_of_exists_isJonssonCategory`, `IsJonssonCategory.isTrapezoidCategory`,
  `IsTrapezoidCategory.isGummCategory`, `isGummCategory_of_exists_isJonssonCategory`,
  `IsJonssonCategory.isGummCategory`, `isFactorPermutable_of_exists_isJonssonCategory`,
  `IsJonssonCategory.isFactorPermutable`
- `\label{Gumm not imply Jonsson}` ↔
  `not_isJonssonCategory_of_isPermutable_not_isEquivDistributive`,
  `not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive`,
  `isRegularMaltsevCategory_of_preadditive`, `isGummCategory_moduleCat_int`,
  `not_isJonssonCategory_moduleCat_int`, `not_isTrapezoidCategory_grpCat`,
  `not_isEquivDistributive_grpCat`, `not_isJonssonCategory_grpCat`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05325

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

/-! ### `n`-permutability, equivalence distributivity, and Jónsson order `n - 1` -/

section PermutableAndJonsson
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Every `n`-permutable regular category (`2 ≤ n`) admits binary joins of internal equivalence
relations, witnessed by `hPerm.eqRelJoin hn`. -/
theorem hasEqRelJoins_of_isPermutable {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) : HasEqRelJoins C :=
  fun _ R S ↦ ⟨hPerm.eqRelJoin hn R S, hPerm.isLUB_eqRelJoin hn R S⟩

/-- In an `n`-permutable regular category (`2 ≤ n`), any `HasEqRelJoins C` witness computes binary
joins via `hPerm.eqRelJoin hn`. -/
lemma HasEqRelJoins.sup_eq_eqRelJoin (h : HasEqRelJoins C) {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) {A : C} (R S : EqRel A) :
    h.sup R S = hPerm.eqRelJoin hn R S :=
  h.sup_eq_of_isLUB (hPerm.isLUB_eqRelJoin hn R S)

/-- The canonical `HasEqRelJoins` witness of an `n`-permutable regular category (`2 ≤ n`) has binary
join equal to `hPerm.eqRelJoin hn`. -/
lemma hasEqRelJoins_sup_eq_eqRelJoin {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) {A : C} (R S : EqRel A) :
    (hasEqRelJoins_of_isPermutable hn hPerm).sup R S = hPerm.eqRelJoin hn R S :=
  (hasEqRelJoins_of_isPermutable hn hPerm).sup_eq_eqRelJoin hn hPerm R S

/-- In an `n`-permutable regular category (`2 ≤ n`) that is a Jónsson category of some order, every
triple `R, S, T : EqRel A` and positive index `1 ≤ j` satisfy
`R.rel ⊓ altRelComp S.rel T.rel j ≤ (hPerm.eqRelJoin hn (R ⊓ S) (R ⊓ T)).rel`. -/
theorem inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) (hJ : ∃ k : ℕ, IsJonssonCategory C k)
    {A : C} (R S T : EqRel A) {j : ℕ} (hj : 1 ≤ j) :
    R.rel ⊓ altRelComp S.rel T.rel j ≤ (hPerm.eqRelJoin hn (R ⊓ S) (R ⊓ T)).rel := by
  obtain ⟨k, hk1, hk⟩ := exists_one_le_isJonssonCategory_iff.mp hJ
  induction hj generalizing S T with
  | refl =>
      rw [altRelComp_one]
      exact hPerm.le_eqRelJoin_left hn (R ⊓ S) (R ⊓ T)
  | @step m hm ih =>
      let J : EqRel A := hPerm.eqRelJoin hn (R ⊓ S) (R ⊓ T)
      have ihST : R.rel ⊓ altRelComp S.rel T.rel m ≤ J.rel := ih S T
      have ihTS : R.rel ⊓ altRelComp T.rel S.rel m ≤ J.rel :=
        (ih T S).trans_eq (congrArg EqRel.rel (hPerm.eqRelJoin_comm hn (R ⊓ T) (R ⊓ S)))
      rcases Nat.even_or_odd m with hpar | hpar
      · rw [altRelComp_succ_of_even S.rel T.rel hpar]
        refine (hk.inf_relComp_le_of_isReflRel hk1 R
          (S.isRefl.altRelComp T.isRefl m) S.isRefl).trans ?_
        rw [S.isSymm.opRel_altRelComp_of_even T.isSymm hpar, S.opRel_eq]
        refine altRelComp_le_of_isEquivRel J.isEquiv ?_ ?_ (k + 1)
        · exact (relComp_mono ihTS ihST).trans_eq J.relComp_self
        · have hRS : R.rel ⊓ S.rel ≤ J.rel := hPerm.le_eqRelJoin_left hn (R ⊓ S) (R ⊓ T)
          exact (relComp_mono hRS hRS).trans_eq J.relComp_self
      · rw [altRelComp_succ_of_odd S.rel T.rel hpar]
        refine (hk.inf_relComp_le_of_isReflRel hk1 R
          (S.isRefl.altRelComp T.isRefl m) T.isRefl).trans ?_
        rw [S.isSymm.opRel_altRelComp_of_odd T.isSymm hpar, T.opRel_eq]
        refine altRelComp_le_of_isEquivRel J.isEquiv ?_ ?_ (k + 1)
        · exact (relComp_mono ihST ihST).trans_eq J.relComp_self
        · have hRT : R.rel ⊓ T.rel ≤ J.rel := hPerm.le_eqRelJoin_right hn (R ⊓ S) (R ⊓ T)
          exact (relComp_mono hRT hRT).trans_eq J.relComp_self

/-- Fixed-order specialization: in an `n`-permutable regular category (`2 ≤ n`) that is a Jónsson
category of order `k`, `R.rel ⊓ altRelComp S.rel T.rel j ≤ (hPerm.eqRelJoin hn (R ⊓ S) (R ⊓ T)).rel`
holds for all `R, S, T : EqRel A` and `1 ≤ j`. -/
theorem IsJonssonCategory.inf_altRelComp_le_eqRelJoin {k n : ℕ} (hJ : IsJonssonCategory C k)
    (hn : 2 ≤ n) (hPerm : IsPermutableCategory C n) {A : C} (R S T : EqRel A)
    {j : ℕ} (hj : 1 ≤ j) :
    R.rel ⊓ altRelComp S.rel T.rel j ≤ (hPerm.eqRelJoin hn (R ⊓ S) (R ⊓ T)).rel :=
  inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson hn hPerm ⟨k, hJ⟩ R S T hj

/-- Join-form formulation of the iterated alternating distributivity bound in an `n`-permutable
Jónsson category using `(hasEqRelJoins_of_isPermutable hn hPerm).sup`. -/
theorem inf_altRelComp_le_sup_of_isPermutable_of_exists_isJonsson {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) (hJ : ∃ k : ℕ, IsJonssonCategory C k)
    {A : C} (R S T : EqRel A) {j : ℕ} (hj : 1 ≤ j) :
    R.rel ⊓ altRelComp S.rel T.rel j ≤
      ((hasEqRelJoins_of_isPermutable hn hPerm).sup (R ⊓ S) (R ⊓ T)).rel := by
  rw [hasEqRelJoins_sup_eq_eqRelJoin hn]
  exact inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson hn hPerm hJ R S T hj

private lemma isJonssonCategory_sub_one_of_isEquivDistributive {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) (hEd : IsEquivDistributive C) :
    IsJonssonCategory C (n - 1) := fun _ R S T ↦ by
  have hn1 : n - 1 + 1 = n := by omega
  have hle : relComp S.rel T.rel ≤ (hEd.hasEqRelJoins.sup S T).rel := by
    rw [hEd.hasEqRelJoins.sup_eq_eqRelJoin hn hPerm S T, IsPermutableCategory.eqRelJoin_rel,
      ← altRelComp_two]
    exact altRelComp_mono_nat hn S.isRefl T.isRefl
  rw [hn1]
  calc R.rel ⊓ relComp S.rel T.rel
    _ ≤ R.rel ⊓ (hEd.hasEqRelJoins.sup S T).rel := inf_le_inf_left R.rel hle
    _ = (R ⊓ hEd.hasEqRelJoins.sup S T).rel := rfl
    _ = (hEd.hasEqRelJoins.sup (R ⊓ S) (R ⊓ T)).rel := by rw [hEd.inf_sup_eq R S T]
    _ = altRelComp (R ⊓ S).rel (R ⊓ T).rel n := by
          rw [hEd.hasEqRelJoins.sup_eq_eqRelJoin hn hPerm (R ⊓ S) (R ⊓ T),
            IsPermutableCategory.eqRelJoin_rel]

/-- An `n`-permutable regular category (`2 ≤ n`) is equivalence distributive if and only if it is a
Jónsson category of some order. -/
theorem isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) :
    IsEquivDistributive C ↔ ∃ k : ℕ, IsJonssonCategory C k := by
  refine ⟨fun hEd ↦ ⟨n - 1, isJonssonCategory_sub_one_of_isEquivDistributive hn hPerm hEd⟩,
    fun hJ ↦ ((hasEqRelJoins_of_isPermutable hn hPerm).isEquivDistributive_iff_inf_sup_le).mpr
      fun A R S T ↦ ?_⟩
  rw [hasEqRelJoins_sup_eq_eqRelJoin hn hPerm, hasEqRelJoins_sup_eq_eqRelJoin hn hPerm,
    EqRel.le_def, EqRel.inf_rel, IsPermutableCategory.eqRelJoin_rel]
  exact inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson hn hPerm hJ R S T (by omega)

/-- An `n`-permutable regular category (`2 ≤ n`) is equivalence distributive if and only if it is a
Jónsson category of order `n - 1`. -/
theorem isEquivDistributive_iff_isJonssonCategory_of_isPermutable {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) :
    IsEquivDistributive C ↔ IsJonssonCategory C (n - 1) :=
  ⟨isJonssonCategory_sub_one_of_isEquivDistributive hn hPerm,
    fun hJ ↦ (isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable hn hPerm).mpr
      ⟨n - 1, hJ⟩⟩

/-- Order collapse for Jónsson conditions under `n`-permutability (`2 ≤ n`): an `n`-permutable
regular category is Jónsson of some order if and only if it is Jónsson of order `n - 1`. -/
theorem exists_isJonssonCategory_iff_of_isPermutable {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) :
    (∃ k : ℕ, IsJonssonCategory C k) ↔ IsJonssonCategory C (n - 1) :=
  (isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable hn hPerm).symm.trans
    (isEquivDistributive_iff_isJonssonCategory_of_isPermutable hn hPerm)

/-- A Mal'tsev (`2`-permutable) regular category is equivalence distributive if and only if it is a
Jónsson category of order `1`. -/
theorem isEquivDistributive_iff_isJonssonCategory_one_of_isMaltsev
    (hM : IsRegularMaltsevCategory C) : IsEquivDistributive C ↔ IsJonssonCategory C 1 :=
  isEquivDistributive_iff_isJonssonCategory_of_isPermutable (n := 2) le_rfl hM

/-- A Goursat (`3`-permutable) regular category is equivalence distributive if and only if it is a
Jónsson category of order `2`. -/
theorem isEquivDistributive_iff_isJonssonCategory_two_of_isGoursat
    (hG : IsGoursatCategory C) : IsEquivDistributive C ↔ IsJonssonCategory C 2 :=
  isEquivDistributive_iff_isJonssonCategory_of_isPermutable (n := 3) (by omega) hG

end PermutableAndJonsson

/-! ### Trapezoid lemma, Gumm's shifting lemma, factor permutability, and counterexamples -/

/-- Every category with binary products and pullbacks satisfying the categorical trapezoid lemma is
a Gumm category (satisfies Gumm's shifting lemma). -/
theorem IsTrapezoidCategory.isGummCategory {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [HasPullbacks C] (hC : IsTrapezoidCategory C) :
    IsGummCategory C :=
  fun _ R S T hRS _ _ _ _ _ hxu huv hyv hxy ↦
    hC R S T hRS hxu (huv.of_le inf_le_right) hyv hxy

section JonssonToTrapezoidAndGumm
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Every Jónsson regular category of any order satisfies the categorical trapezoid lemma. -/
theorem isTrapezoidCategory_of_exists_isJonssonCategory
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) : IsTrapezoidCategory C := by
  obtain ⟨n, hn, hC⟩ := exists_one_le_isJonssonCategory_iff.mp hJ
  refine isTrapezoidCategory_iff_rel.mpr fun A R S T hRS ↦ ?_
  have hPair {U V : EqRel A} (hRU : R ⊓ U ≤ T) (hRV : R ⊓ V ≤ T) :
      R.rel ⊓ relComp U.rel V.rel ≤ T.rel :=
    (hC.inf_relComp_le R U V).trans (altRelComp_le_of_isEquivRel T.isEquiv hRU hRV (n + 1))
  have hRST : R.rel ⊓ relComp S.rel T.rel ≤ T.rel := hPair hRS inf_le_right
  have hRTS : R.rel ⊓ relComp T.rel S.rel ≤ T.rel := hPair inf_le_right hRS
  refine (hC.inf_relComp_le_of_isReflRel hn R (S.isRefl.relComp T.isRefl) S.isRefl).trans ?_
  rw [opRel_relComp, T.opRel_eq, S.opRel_eq]
  refine altRelComp_le_of_isEquivRel T.isEquiv ?_ ?_ (n + 1)
  · exact (relComp_mono hRTS hRST).trans_eq T.relComp_self
  · exact (relComp_mono hRS hRS).trans_eq T.relComp_self

/-- Every Jónsson regular category of order `n` satisfies the categorical trapezoid lemma. -/
theorem IsJonssonCategory.isTrapezoidCategory {n : ℕ} (hC : IsJonssonCategory C n) :
    IsTrapezoidCategory C :=
  isTrapezoidCategory_of_exists_isJonssonCategory ⟨n, hC⟩

/-- Every Jónsson regular category of any order is a Gumm category. -/
theorem isGummCategory_of_exists_isJonssonCategory (hJ : ∃ n : ℕ, IsJonssonCategory C n) :
    IsGummCategory C :=
  (isTrapezoidCategory_of_exists_isJonssonCategory hJ).isGummCategory

/-- Every Jónsson regular category of order `n` is a Gumm category. -/
theorem IsJonssonCategory.isGummCategory {n : ℕ} (hC : IsJonssonCategory C n) :
    IsGummCategory C :=
  hC.isTrapezoidCategory.isGummCategory

/-- Every Jónsson regular category of any order is factor permutable. -/
theorem isFactorPermutable_of_exists_isJonssonCategory (hJ : ∃ n : ℕ, IsJonssonCategory C n) :
    IsFactorPermutable C :=
  (isTrapezoidCategory_of_exists_isJonssonCategory hJ).isFactorPermutable

/-- Every Jónsson regular category of order `n` is factor permutable. -/
theorem IsJonssonCategory.isFactorPermutable {n : ℕ} (hC : IsJonssonCategory C n) :
    IsFactorPermutable C :=
  hC.isTrapezoidCategory.isFactorPermutable

/-- Any `n`-permutable regular category (`2 ≤ n`) that is not equivalence distributive is not a
Jónsson category of any order `k`. -/
theorem not_isJonssonCategory_of_isPermutable_not_isEquivDistributive {n : ℕ} (hn : 2 ≤ n)
    (hPerm : IsPermutableCategory C n) (hND : ¬ IsEquivDistributive C) (k : ℕ) :
    ¬ IsJonssonCategory C k :=
  fun hk ↦ hND ((isEquivDistributive_iff_exists_isJonssonCategory_of_isPermutable hn hPerm).mpr
    ⟨k, hk⟩)

/-- Any Mal'tsev regular category that is not equivalence distributive is not a Jónsson category of
any order `n`. -/
theorem not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive
    (hM : IsRegularMaltsevCategory C) (hND : ¬ IsEquivDistributive C) (n : ℕ) :
    ¬ IsJonssonCategory C n :=
  not_isJonssonCategory_of_isPermutable_not_isEquivDistributive (n := 2) le_rfl hM hND n

end JonssonToTrapezoidAndGumm

section GummNotJonssonCounterexamples

private lemma relates_add_of_preadditive {C : Type u} [Category.{v} C] [Preadditive C]
    {A W : C} [HasBinaryProduct A A] [HasPullbacks C] (R : EqRel A)
    {x₁ y₁ x₂ y₂ : W ⟶ A} (h₁ : Relates R.rel x₁ y₁) (h₂ : Relates R.rel x₂ y₂) :
    Relates R.rel (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨u₁, h₁₁, h₁₂⟩ := (relates_iff_exists R.rel x₁ y₁).mp h₁
  obtain ⟨u₂, h₂₁, h₂₂⟩ := (relates_iff_exists R.rel x₂ y₂).mp h₂
  exact (relates_iff_exists R.rel _ _).mpr
    ⟨u₁ + u₂, by rw [Preadditive.add_comp, h₁₁, h₂₁], by rw [Preadditive.add_comp, h₁₂, h₂₂]⟩

private lemma relates_sub_of_preadditive {C : Type u} [Category.{v} C] [Preadditive C]
    {A W : C} [HasBinaryProduct A A] [HasPullbacks C] (R : EqRel A)
    {x₁ y₁ x₂ y₂ : W ⟶ A} (h₁ : Relates R.rel x₁ y₁) (h₂ : Relates R.rel x₂ y₂) :
    Relates R.rel (x₁ - x₂) (y₁ - y₂) := by
  obtain ⟨u₁, h₁₁, h₁₂⟩ := (relates_iff_exists R.rel x₁ y₁).mp h₁
  obtain ⟨u₂, h₂₁, h₂₂⟩ := (relates_iff_exists R.rel x₂ y₂).mp h₂
  exact (relates_iff_exists R.rel _ _).mpr
    ⟨u₁ - u₂, by rw [Preadditive.sub_comp, h₁₁, h₂₁], by rw [Preadditive.sub_comp, h₁₂, h₂₂]⟩

/-- Every preadditive regular category (in particular every abelian category) is a Mal'tsev
(`2`-permutable) regular category. -/
theorem isRegularMaltsevCategory_of_preadditive (C : Type u) [Category.{v} C] [Regular C]
    [Preadditive C] : IsRegularMaltsevCategory C := by
  rw [isRegularMaltsevCategory_iff]; intro A R S
  refine eqRel_relComp_comm_of_le ((rel_le_iff_relates _ _).mpr fun W x z h ↦ ?_)
  obtain ⟨E, e, he, y, hS, hR⟩ := (relates_relComp_iff S.rel R.rel x z).mp h
  let m : E ⟶ A := e ≫ x - y + e ≫ z
  have hRm : Relates R.rel (e ≫ x) m := by
    simpa only [m, sub_add_cancel] using relates_add_of_preadditive R
      (relates_sub_of_preadditive R (R.isRefl (e ≫ x)) (R.isRefl y)) hR
  have hSm : Relates S.rel m (e ≫ z) := by
    simpa only [m, sub_self, zero_add] using relates_add_of_preadditive S
      (relates_sub_of_preadditive S hS (S.isRefl y)) (S.isRefl (e ≫ z))
  exact (relates_relComp_iff R.rel S.rel x z).mpr ⟨E, e, he, m, hRm, hSm⟩

/-- The category `ModuleCat.{u} ℤ` of abelian groups is a Gumm category. -/
theorem isGummCategory_moduleCat_int : IsGummCategory (ModuleCat.{u} ℤ) :=
  (isRegularMaltsevCategory_of_preadditive (ModuleCat.{u} ℤ)).isGummCategory

/-- The category `ModuleCat.{u} ℤ` of abelian groups is not a Jónsson category of any order `n`
(despite being an abelian Mal'tsev Gumm category). -/
theorem not_isJonssonCategory_moduleCat_int (n : ℕ) : ¬ IsJonssonCategory (ModuleCat.{u} ℤ) n :=
  not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive
    (isRegularMaltsevCategory_of_preadditive (ModuleCat.{u} ℤ))
    isFactorPermutable_and_not_isTrapezoidCategory_moduleCat_int.{u}.2.2.2 n

/-- The category `GrpCat.{u}` of groups fails the categorical trapezoid lemma, witnessed on
`ULift.{u} (Multiplicative ℤ) × ULift.{u} (Multiplicative ℤ)` by the two projections and
`(a, b) ↦ a * b⁻¹`. -/
theorem not_isTrapezoidCategory_grpCat : ¬ IsTrapezoidCategory GrpCat.{u} := by
  intro hTrap
  let A := ULift.{u} (Multiplicative ℤ)
  let G : GrpCat.{u} := GrpCat.of A; let H : GrpCat.{u} := GrpCat.of (A × A)
  let p₁ : H ⟶ G := GrpCat.ofHom (MonoidHom.fst A A)
  let p₂ : H ⟶ G := GrpCat.ofHom (MonoidHom.snd A A)
  let p₃ : H ⟶ G := GrpCat.ofHom
    { toFun := fun q ↦ q.1 * q.2⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] }
  have hRS : EqRel.kerPair p₁ ⊓ EqRel.kerPair p₂ ≤ EqRel.kerPair p₃ := by
    rw [EqRel.le_def, rel_le_iff_relates]; intro W f g hfg
    rw [EqRel.inf_rel, inf_relates, EqRel.kerPair_rel, EqRel.kerPair_rel,
      relates_kerPairRel_iff, relates_kerPairRel_iff] at hfg
    refine (relates_kerPairRel_iff p₃ f g).mpr (ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    have h₁ : (f w).1 = (g w).1 := ConcreteCategory.congr_hom hfg.1 w
    have h₂ : (f w).2 = (g w).2 := ConcreteCategory.congr_hom hfg.2 w
    change (f w).1 * (f w).2⁻¹ = (g w).1 * (g w).2⁻¹; rw [h₁, h₂]
  let x : G ⟶ H := GrpCat.ofHom 1
  let v : G ⟶ H := GrpCat.ofHom { toFun := fun a ↦ (a, a), map_one' := rfl, map_mul' _ _ := rfl }
  let y : G ⟶ H := GrpCat.ofHom (MonoidHom.inr A A)
  have hTxy : Relates (EqRel.kerPair p₃).rel x y := hTrap.apply hRS
    ((relates_kerPairRel_iff p₂ x x).mpr rfl)
    ((relates_kerPairRel_iff p₃ x v).mpr
      (ConcreteCategory.hom_ext _ _ fun a ↦ by change (1 : A) * (1 : A)⁻¹ = a * a⁻¹; simp))
    ((relates_kerPairRel_iff p₂ y v).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    ((relates_kerPairRel_iff p₁ x y).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  have hxy : x ≫ p₃ = y ≫ p₃ := (relates_kerPairRel_iff p₃ x y).mp hTxy
  let g₀ : G := ULift.up (Multiplicative.ofAdd (1 : ℤ))
  have h1 : (x ≫ p₃).hom g₀ = (y ≫ p₃).hom g₀ := ConcreteCategory.congr_hom hxy g₀
  have h2 : p₃.hom (x.hom g₀) = p₃.hom (y.hom g₀) := h1
  have hval : (1 : A) = g₀⁻¹ := by
    have h2' : ((1 : A →* A × A) g₀).1 * ((1 : A →* A × A) g₀).2⁻¹ =
        (MonoidHom.inr A A g₀).1 * (MonoidHom.inr A A g₀).2⁻¹ := h2
    rw [MonoidHom.one_apply, Prod.fst_one, Prod.snd_one, inv_one, one_mul,
      MonoidHom.inr_apply, one_mul] at h2'
    exact h2'
  have hval' : (1 : Multiplicative ℤ) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ :=
    congrArg ULift.down hval
  have hInt : (0 : ℤ) = -1 := by simpa using congrArg Multiplicative.toAdd hval'
  omega

/-- The category `GrpCat.{u}` of groups is not equivalence distributive. -/
theorem not_isEquivDistributive_grpCat : ¬ IsEquivDistributive GrpCat.{u} :=
  fun hEd ↦ not_isTrapezoidCategory_grpCat.{u} hEd.isTrapezoidCategory

/-- The category `GrpCat.{u}` of groups is not a Jónsson category of any order `n` (despite being a
Mal'tsev Gumm category via `GrpCat.isGummCategory`). -/
theorem not_isJonssonCategory_grpCat (n : ℕ) : ¬ IsJonssonCategory GrpCat.{u} n :=
  not_isJonssonCategory_of_isMaltsev_not_isEquivDistributive
    GrpCat.isRegularMaltsevCategory not_isEquivDistributive_grpCat.{u} n

end GummNotJonssonCounterexamples

end Papers.arxiv_2401_05325
