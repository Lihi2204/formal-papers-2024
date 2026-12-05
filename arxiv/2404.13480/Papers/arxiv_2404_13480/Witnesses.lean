module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.Morphisms
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Concrete Conditional Algebra and t-Frame Witnesses

This module constructs concrete non-degenerate conditional algebras and ternary hybrid frames used
as positive witnesses and separating counterexamples across the formalization:

1. `TrivialCondAlgebra A`: equips any `BooleanAlgebra A` with `a ▷ b = b` (used for smoothness,
   4-element conditional spaces, duality, and subalgebra witnesses on `Bool × Bool`).
2. `NatPowCondAlgebra`: equips `Set ℕ` with `natPowCond` (used for non-smoothness and intermediate
   C-equivalence witnesses via `paritySubalgebra`).
3. `natAddRel` and `natAddTFrame`: equips `ℕ` with `natAddRel n Z m ↔ n + m ∈ Z` (used for the
   t-frame non-closedness counterexample).

## Main declarations

- `Papers.arxiv_2404_13480.trivialCond`, `trivialConditionalAlgebra`, `TrivialCondAlgebra`,
  `TrivialCondAlgebra.boolProdSwapEquiv`, `TrivialCondAlgebra.boolProdTwoElemSubalgebra`,
  `TrivialCondAlgebra.boolProd_witness`
- `evenSet`, `natPowCond`, `NatPowCondAlgebra`, `NatPowCondAlgebra.natPowCondAlgebra_witness`,
  `NatPowCondAlgebra.paritySubalgebra`
- `natAddRel`, `natAddTFrame`, `natAddTFrame_singleton_one_condi_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27):

- Section 2.2, Example 2.16 (lines 665–675): `trivialCond`, `trivialConditionalAlgebra`,
  `TrivialCondAlgebra`.
- Section 2.2, Theorem 2.17 (lines 679–702): `evenSet`, `natPowCond`, `NatPowCondAlgebra`.
- Section 4, Example 4.1 (lines 896–904): `natAddRel`, `natAddTFrame`.
- Section 5, Example 5.2 (lines 1002–1009): `TrivialCondAlgebra (Bool × Bool)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

section Witnesses

open scoped ConditionalAlgebra

/-- The trivial conditional operator `trivialCond a b := b` on any type. -/
def trivialCond {A : Type*} (_a b : A) : A := b

/-- Definitional unfolding of `trivialCond`. -/
lemma trivialCond_def {A : Type*} (a b : A) : trivialCond a b = b := rfl

/-- Every `BooleanAlgebra A` becomes a conditional algebra under `a ▷ b := b`. -/
@[instance_reducible]
def trivialConditionalAlgebra (A : Type*) [BooleanAlgebra A] : ConditionalAlgebra A where
  condi := trivialCond
  condi_top _ := rfl
  condi_inf _ _ _ := rfl
  sup_condi_le _ _ _ := le_inf le_rfl le_rfl

/-- Evaluating the conditional operator of `trivialConditionalAlgebra A` returns the second
argument. -/
lemma trivialConditionalAlgebra_condi {A : Type*} [BooleanAlgebra A] (a b : A) :
    @ConditionalAlgebra.condi A (trivialConditionalAlgebra A) a b = b := rfl

/-- Type synonym of `A` equipping any `BooleanAlgebra A` with `a ▷ b = b`. -/
def TrivialCondAlgebra (A : Type*) : Type _ := A

namespace TrivialCondAlgebra

/-- Canonical equivalence identifying `A` with `TrivialCondAlgebra A`. -/
def of {A : Type*} : A ≃ TrivialCondAlgebra A := Equiv.refl A

/-- Underlying `BooleanAlgebra` structure on `TrivialCondAlgebra A`. -/
instance instBooleanAlgebra (A : Type*) [BooleanAlgebra A] :
    BooleanAlgebra (TrivialCondAlgebra A) :=
  inferInstanceAs (BooleanAlgebra A)

/-- `TrivialCondAlgebra A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial (A : Type*) [Nontrivial A] : Nontrivial (TrivialCondAlgebra A) :=
  inferInstanceAs (Nontrivial A)

/-- Conditional algebra structure on `TrivialCondAlgebra A` with right-projection conditional
`a ▷ b = b`. -/
instance instConditionalAlgebra (A : Type*) [BooleanAlgebra A] :
    ConditionalAlgebra (TrivialCondAlgebra A) where
  condi _ b := b
  condi_top _ := rfl
  condi_inf _ _ _ := rfl
  sup_condi_le _ _ _ := le_inf le_rfl le_rfl

@[simp, grind =] lemma condi_eq {A : Type*} [BooleanAlgebra A]
    (a b : TrivialCondAlgebra A) : a ▷ b = b := rfl

/-- Any `BoundedLatticeHom A B` induces a `ConditionalHom` between `TrivialCondAlgebra`s. -/
def mapHom {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B) :
    ConditionalHom (TrivialCondAlgebra A) (TrivialCondAlgebra B) where
  toFun a := of (f (of.symm a))
  map_sup' a b := congrArg of (map_sup f (of.symm a) (of.symm b))
  map_inf' a b := congrArg of (map_inf f (of.symm a) (of.symm b))
  map_top' := congrArg of (map_top f)
  map_bot' := congrArg of (map_bot f)
  map_condi' _ _ := rfl

@[simp, grind =] lemma mapHom_apply {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) (a : TrivialCondAlgebra A) :
    mapHom f a = of (f (of.symm a)) := rfl

/-- Swap automorphism on `TrivialCondAlgebra (Bool × Bool)` as a `ConditionalEquiv`. -/
def boolProdSwapEquiv :
    ConditionalEquiv (TrivialCondAlgebra (Bool × Bool)) (TrivialCondAlgebra (Bool × Bool)) where
  toFun a := of (Equiv.prodComm Bool Bool (of.symm a))
  invFun a := of (Equiv.prodComm Bool Bool (of.symm a))
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl
  map_rel_iff' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change (a₂, a₁) ≤ (b₂, b₁) ↔ (a₁, a₂) ≤ (b₁, b₂)
    simp [Prod.le_def, and_comm]
  map_condi' _ _ := rfl

/-- The two-element subset `{⊥, ⊤}` forms a conditional subalgebra of
`TrivialCondAlgebra (Bool × Bool)`. -/
def boolProdTwoElemSubalgebra : ConditionalSubalgebra (TrivialCondAlgebra (Bool × Bool)) where
  toBooleanSubalgebra := ⊥
  condi_mem' _ hb := by simpa using hb

/-- Non-triviality and proper subalgebra witness on the 4-element conditional algebra
`TrivialCondAlgebra (Bool × Bool)`. -/
theorem boolProd_witness :
    (⊥ : TrivialCondAlgebra (Bool × Bool)) ≠ ⊤ ∧
      of (true, false) ▷ of (false, true) = of (false, true) ∧
      boolProdSwapEquiv (of (true, false)) ≠ of (true, false) ∧
      boolProdTwoElemSubalgebra < ⊤ := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) h), rfl,
    fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) h),
    lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  have hmem : of (true, false) ∈ (boolProdTwoElemSubalgebra : Set _) := by rw [htop]; trivial
  rcases hmem with hbot | htop'
  · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) hbot).symm
  · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).2) htop')

end TrivialCondAlgebra

/-- The set of even natural numbers `{n : ℕ | Even n}`. -/
def evenSet : Set ℕ := {n : ℕ | Even n}

@[simp, grind =] lemma mem_evenSet_iff {n : ℕ} : n ∈ evenSet ↔ Even n := Iff.rfl

/-- Conditional operator on `Set ℕ` defined by:
`P ▷ Q = Set.univ` if `P ⊆ Q`, `evenSet` if `¬ P ⊆ Q ∧ ¬ evenSet ⊆ P`, and `∅` otherwise. -/
noncomputable def natPowCond (P Q : Set ℕ) : Set ℕ := by
  classical
  exact if P ⊆ Q then Set.univ else if ¬ evenSet ⊆ P then evenSet else ∅

/-- Definitional unfolding of `natPowCond`. -/
lemma natPowCond_def (P Q : Set ℕ) :
    natPowCond P Q =
      (by classical exact if P ⊆ Q then Set.univ else if ¬ evenSet ⊆ P then evenSet else ∅) :=
  rfl

lemma natPowCond_of_subset {P Q : Set ℕ} (h : P ⊆ Q) : natPowCond P Q = Set.univ := by
  classical simp [natPowCond_def, h]

lemma natPowCond_of_not_subset_of_not_evenSet_subset {P Q : Set ℕ}
    (hPQ : ¬ P ⊆ Q) (hE : ¬ evenSet ⊆ P) : natPowCond P Q = evenSet := by
  classical simp [natPowCond_def, hPQ, hE]

lemma natPowCond_of_not_subset_of_evenSet_subset {P Q : Set ℕ}
    (hPQ : ¬ P ⊆ Q) (hE : evenSet ⊆ P) : natPowCond P Q = ∅ := by
  classical simp [natPowCond_def, hPQ, hE]

@[simp] lemma natPowCond_self (P : Set ℕ) : natPowCond P P = Set.univ :=
  natPowCond_of_subset Set.Subset.rfl

/-- Condition `(C1)` for `natPowCond`: `natPowCond P Set.univ = Set.univ`. -/
@[simp, grind =]
theorem natPowCond_top (P : Set ℕ) : natPowCond P Set.univ = Set.univ :=
  natPowCond_of_subset (Set.subset_univ P)

/-- Condition `(C2)` for `natPowCond`:
`natPowCond P Q ∩ natPowCond P R = natPowCond P (Q ∩ R)`. -/
@[simp, grind =]
theorem natPowCond_inter (P Q R : Set ℕ) :
    natPowCond P Q ∩ natPowCond P R = natPowCond P (Q ∩ R) := by
  by_cases hPQR : P ⊆ Q ∩ R
  · simp [natPowCond_of_subset hPQR,
      natPowCond_of_subset (hPQR.trans Set.inter_subset_left),
      natPowCond_of_subset (hPQR.trans Set.inter_subset_right)]
  · have hnot : ¬ P ⊆ Q ∨ ¬ P ⊆ R := by
      by_contra h
      push Not at h
      exact hPQR (Set.subset_inter h.1 h.2)
    by_cases hEP : evenSet ⊆ P
    · rw [natPowCond_of_not_subset_of_evenSet_subset hPQR hEP]
      rcases hnot with hPQ | hPR
      · rw [natPowCond_of_not_subset_of_evenSet_subset hPQ hEP, Set.empty_inter]
      · rw [natPowCond_of_not_subset_of_evenSet_subset hPR hEP, Set.inter_empty]
    · rw [natPowCond_of_not_subset_of_not_evenSet_subset hPQR hEP]
      rcases hnot with hPQ | hPR
      · rw [natPowCond_of_not_subset_of_not_evenSet_subset hPQ hEP]
        by_cases hPR : P ⊆ R
        · rw [natPowCond_of_subset hPR, Set.inter_univ]
        · rw [natPowCond_of_not_subset_of_not_evenSet_subset hPR hEP, Set.inter_self]
      · rw [natPowCond_of_not_subset_of_not_evenSet_subset hPR hEP]
        by_cases hPQ : P ⊆ Q
        · rw [natPowCond_of_subset hPQ, Set.univ_inter]
        · rw [natPowCond_of_not_subset_of_not_evenSet_subset hPQ hEP, Set.inter_self]

/-- Left antitonicity of `natPowCond`. -/
theorem natPowCond_anti_left {P₁ P₂ : Set ℕ} (Q : Set ℕ) (h : P₁ ⊆ P₂) :
    natPowCond P₂ Q ⊆ natPowCond P₁ Q := by
  by_cases hP₂Q : P₂ ⊆ Q
  · rw [natPowCond_of_subset (h.trans hP₂Q)]
    exact Set.subset_univ _
  · by_cases hEP₂ : evenSet ⊆ P₂
    · rw [natPowCond_of_not_subset_of_evenSet_subset hP₂Q hEP₂]
      exact Set.empty_subset _
    · have hEP₁ : ¬ evenSet ⊆ P₁ := fun hE ↦ hEP₂ (hE.trans h)
      rw [natPowCond_of_not_subset_of_not_evenSet_subset hP₂Q hEP₂]
      by_cases hP₁Q : P₁ ⊆ Q
      · rw [natPowCond_of_subset hP₁Q]
        exact Set.subset_univ _
      · rw [natPowCond_of_not_subset_of_not_evenSet_subset hP₁Q hEP₁]

/-- Condition `(C3)` for `natPowCond`. -/
theorem sup_natPowCond_le (P₁ P₂ Q : Set ℕ) :
    natPowCond (P₁ ∪ P₂) Q ⊆ natPowCond P₁ Q ∩ natPowCond P₂ Q :=
  Set.subset_inter (natPowCond_anti_left Q Set.subset_union_left)
    (natPowCond_anti_left Q Set.subset_union_right)

/-- Type synonym of `Set ℕ` carrying the conditional algebra structure `natPowCond`. -/
def NatPowCondAlgebra : Type := Set ℕ

namespace NatPowCondAlgebra

/-- Canonical equivalence identifying `Set ℕ` with `NatPowCondAlgebra`. -/
def ofSet : Set ℕ ≃ NatPowCondAlgebra := Equiv.refl (Set ℕ)

/-- Power-set `BooleanAlgebra` structure on `NatPowCondAlgebra`. -/
instance instBooleanAlgebra : BooleanAlgebra NatPowCondAlgebra :=
  inferInstanceAs (BooleanAlgebra (Set ℕ))

/-- Element membership on `NatPowCondAlgebra` inherited from `Set ℕ`. -/
instance instMembership : Membership ℕ NatPowCondAlgebra :=
  inferInstanceAs (Membership ℕ (Set ℕ))

/-- `NatPowCondAlgebra` is nontrivial. -/
instance instNontrivial : Nontrivial NatPowCondAlgebra :=
  inferInstanceAs (Nontrivial (Set ℕ))

/-- Conditional algebra structure on `NatPowCondAlgebra` induced by `natPowCond`. -/
noncomputable instance instConditionalAlgebra : ConditionalAlgebra NatPowCondAlgebra where
  condi P Q := ofSet (natPowCond (ofSet.symm P) (ofSet.symm Q))
  condi_top := natPowCond_top
  condi_inf := natPowCond_inter
  sup_condi_le := sup_natPowCond_le

@[simp, grind =] lemma condi_ofSet (P Q : Set ℕ) :
    (ofSet P ▷ ofSet Q) = ofSet (natPowCond P Q) := rfl
@[simp, grind =] lemma ofSet_symm_condi (P Q : NatPowCondAlgebra) :
    ofSet.symm (P ▷ Q) = natPowCond (ofSet.symm P) (ofSet.symm Q) := rfl

/-- Non-degeneracy witness on `NatPowCondAlgebra`: all three branches of `natPowCond` are
realized on concrete subsets (`∅`, `{1}`, and `evenSet`). -/
theorem natPowCondAlgebra_witness :
    ofSet ∅ ▷ ofSet (∅ : Set ℕ) = ⊤ ∧
      ofSet {1} ▷ ofSet (∅ : Set ℕ) = ofSet evenSet ∧
      ofSet evenSet ▷ ofSet (∅ : Set ℕ) = ⊥ := by
  refine ⟨natPowCond_of_subset (Set.Subset.refl ∅), ?_, ?_⟩
  · refine natPowCond_of_not_subset_of_not_evenSet_subset (fun h ↦ h rfl) (fun h ↦ ?_)
    have h0 : 0 = 1 := h (by decide : Even 0)
    exact absurd h0 (by decide)
  · refine natPowCond_of_not_subset_of_evenSet_subset (fun h ↦ ?_) Set.Subset.rfl
    exact h (by decide : Even 0)

/-- Concrete four-element conditional subalgebra `{⊥, ofSet evenSet, (ofSet evenSet)ᶜ, ⊤}` of
`NatPowCondAlgebra`. -/
noncomputable def paritySubalgebra : ConditionalSubalgebra NatPowCondAlgebra where
  carrier := {⊥, ofSet evenSet, (ofSet evenSet)ᶜ, ⊤}
  supClosed' := by
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;> simp
  infClosed' := by
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;> simp
  bot_mem' := Or.inl rfl
  compl_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp
  condi_mem' {a b} _ _ := by
    by_cases hab : ofSet.symm a ⊆ ofSet.symm b
    · exact Or.inr (Or.inr (Or.inr (natPowCond_of_subset hab)))
    · by_cases hE : evenSet ⊆ ofSet.symm a
      · exact Or.inl (natPowCond_of_not_subset_of_evenSet_subset hab hE)
      · exact Or.inr (Or.inl (natPowCond_of_not_subset_of_not_evenSet_subset hab hE))

end NatPowCondAlgebra

/-- Concrete ternary hybrid relation on `ℕ`: `natAddRel n Z m ↔ n + m ∈ Z`. -/
def natAddRel (n : ℕ) (Z : Set ℕ) (m : ℕ) : Prop := n + m ∈ Z

/-- Definitional unfolding of `natAddRel`. -/
lemma natAddRel_def (n : ℕ) (Z : Set ℕ) (m : ℕ) : natAddRel n Z m = (n + m ∈ Z) := rfl

/-- Concrete `TFrame ℕ` associated with `natAddRel`. -/
def natAddTFrame : TFrame ℕ := TFrame.ofRel natAddRel

/-- On `TFrame.ComplexAlgebra natAddRel`, `ofSet {1} ▷ ofSet {0} = ofSet {n | n ≠ 0}` since
`natAddRel n {1} m ↔ n + m = 1`. -/
theorem natAddTFrame_singleton_one_condi_zero :
    TFrame.ComplexAlgebra.ofSet (T := natAddRel) {1} ▷
        TFrame.ComplexAlgebra.ofSet (T := natAddRel) {0} =
      TFrame.ComplexAlgebra.ofSet (T := natAddRel) {n : ℕ | n ≠ 0} := by
  ext n
  simp only [TFrame.ComplexAlgebra.condi_ofSet, TFrame.ComplexAlgebra.mem_ofSet_iff,
    TFrame.mem_fullTCondi_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, natAddRel_def]
  refine ⟨fun h hn0 ↦ ?_, fun hn0 Z hZ m hm ↦ ?_⟩
  · subst hn0
    have h1 := h {1} Set.Subset.rfl 1 (by simp)
    omega
  · have hm1 : n + m = 1 := hZ hm
    omega

end Witnesses

end Papers.arxiv_2404_13480
