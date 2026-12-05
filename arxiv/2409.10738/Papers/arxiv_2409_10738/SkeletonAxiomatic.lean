module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10738.SkeletonClass
public import PaperLib.ModelTheory.Semantics.AxiomaticClass

import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic.FinCases

/-!
# Section 7 (Part II): Axiomaticity of Classes of Skeletons (Theorem 7.4)

Formalizes Theorem 7.4 of Christian Herrmann, *S-Glued sums of lattices* (`arXiv:2409.10738`,
translated by Dale R. Worley), using standard Lean axioms:

For every `n : ℕ`, the class `IsSkeletonOfLengthEq n` (resp. `IsSkeletonOfLengthLe n`) of
`FirstOrder.Language.lattice`-structures isomorphic to the skeleton `Skeleton M` of a bounded
finite-dimensional modular lattice `M` of length `Order.krullDim M = n` (resp. `≤ n`) is an
axiomatic class (`FirstOrder.Language.IsAxiomaticClass`):

1. **First-order definability (`covByFormula`, `starFormula`, `plusFormula`,
   `skeletonMemFormula`)**: expresses `a ⋖ b`, `y = a^*`, `y = a^+`, and `x = x^{*+}` in
   `Language.lattice`, alongside sentences `modularSentence`, `botSentence`, `topSentence`, and
   `chainExistsSentence`.
2. **Closure under isomorphisms, nonempty ultraproducts, and elementary substructures**:
   - Isomorphism closure via `Language.latticeEquivEquiv`.
   - Ultraproduct closure via Łoś's theorem (`Ultraproduct.boundedFormula_realize_cast`,
     `Ultraproduct.sentence_realize`) on `(U : Filter I).Product M_i`.
   - Elementary substructure closure by restricting `skeletonSystem M` to `S'`, gluing via
     Corollary 5.4 and Lemma 7.1, and refining covering chains via Lemma 6.3 and interval-length
     additivity (`IsUpperModularLattice.intervalLength_eq_add`).
3. **Theorem 7.4 (`isAxiomaticClass_skeleton_length_eq`,
   `isAxiomaticClass_skeleton_length_le`)**: deduced via the Frayne–Morel–Scott criterion
   (`FirstOrder.Language.isAxiomaticClass_iff_closed_of_nonempty`).

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 7 (pp. 19–20): Theorem 7.4.
-/

public section

namespace Papers.arxiv_2409_10738

universe w

open FirstOrder FirstOrder.Language FirstOrder.Lattice
open scoped SGluedSystem

section AxiomaticDefinitions

/-- A `Language.lattice`-structure `S : Type w` belongs to `IsSkeletonOfLengthEq n` if it models
`Theory.lattice` and is order-isomorphic to `Skeleton M` for some bounded finite-dimensional
modular lattice `M : Type w` of length `n`. -/
def IsSkeletonOfLengthEq (n : ℕ) (S : Type w) [Language.lattice.Structure S] : Prop :=
  ∃ hmod : S ⊨ Theory.lattice,
    let _ := @latticeOfModel S _ hmod
    ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
      (_ : FiniteDimensionalOrder M), Order.krullDim M = (n : ℕ) ∧ Nonempty (S ≃o Skeleton M)

/-- Definitional unfolding of `IsSkeletonOfLengthEq`. -/
theorem isSkeletonOfLengthEq_def (n : ℕ) (S : Type w) [Language.lattice.Structure S] :
    IsSkeletonOfLengthEq n S =
      (∃ hmod : S ⊨ Theory.lattice,
        let _ := @latticeOfModel S _ hmod
        ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
          (_ : FiniteDimensionalOrder M),
          Order.krullDim M = (n : ℕ) ∧ Nonempty (S ≃o Skeleton M)) := by
  rfl

/-- Characterization of `IsSkeletonOfLengthEq`. -/
@[simp] theorem isSkeletonOfLengthEq_iff (n : ℕ) (S : Type w) [Language.lattice.Structure S] :
    IsSkeletonOfLengthEq n S ↔
      ∃ hmod : S ⊨ Theory.lattice,
        let _ := @latticeOfModel S _ hmod
        ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
          (_ : FiniteDimensionalOrder M),
          Order.krullDim M = (n : ℕ) ∧ Nonempty (S ≃o Skeleton M) :=
  Iff.rfl

/-- A `Language.lattice`-structure `S : Type w` belongs to `IsSkeletonOfLengthLe n` if it models
`Theory.lattice` and is order-isomorphic to `Skeleton M` for some bounded finite-dimensional
modular lattice `M : Type w` of length at most `n`. -/
def IsSkeletonOfLengthLe (n : ℕ) (S : Type w) [Language.lattice.Structure S] : Prop :=
  ∃ hmod : S ⊨ Theory.lattice,
    let _ := @latticeOfModel S _ hmod
    ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
      (_ : FiniteDimensionalOrder M), Order.krullDim M ≤ (n : ℕ) ∧ Nonempty (S ≃o Skeleton M)

/-- Definitional unfolding of `IsSkeletonOfLengthLe`. -/
theorem isSkeletonOfLengthLe_def (n : ℕ) (S : Type w) [Language.lattice.Structure S] :
    IsSkeletonOfLengthLe n S =
      (∃ hmod : S ⊨ Theory.lattice,
        let _ := @latticeOfModel S _ hmod
        ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
          (_ : FiniteDimensionalOrder M),
          Order.krullDim M ≤ (n : ℕ) ∧ Nonempty (S ≃o Skeleton M)) := by
  rfl

/-- Characterization of `IsSkeletonOfLengthLe`. -/
@[simp] theorem isSkeletonOfLengthLe_iff (n : ℕ) (S : Type w) [Language.lattice.Structure S] :
    IsSkeletonOfLengthLe n S ↔
      ∃ hmod : S ⊨ Theory.lattice,
        let _ := @latticeOfModel S _ hmod
        ∃ (M : Type w) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsModularLattice M)
          (_ : FiniteDimensionalOrder M),
          Order.krullDim M ≤ (n : ℕ) ∧ Nonempty (S ≃o Skeleton M) :=
  Iff.rfl

end AxiomaticDefinitions

section FirstOrderFormulas

open BoundedFormula

private def ltVarFormula {n : ℕ} (i j : Fin n) : Language.lattice.BoundedFormula Empty n :=
  leBdFormula (&i : Language.lattice.Term (Empty ⊕ Fin n)) &j ⊓
    ∼((&i : Language.lattice.Term (Empty ⊕ Fin n)) =' &j)

private lemma realize_ltVarFormula {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    {n : ℕ} (i j : Fin n) (v : Empty → L) (xs : Fin n → L) :
    (ltVarFormula i j).Realize v xs ↔ xs i < xs j := by
  simp [ltVarFormula, lt_iff_le_and_ne]

private def covByVarFormula {n : ℕ} (i j : Fin n) : Language.lattice.BoundedFormula Empty n :=
  ltVarFormula i j ⊓ ∀' (∼(ltVarFormula i.castSucc (Fin.last n) ⊓
    ltVarFormula (Fin.last n) j.castSucc))

private lemma realize_covByVarFormula {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    {n : ℕ} (i j : Fin n) (v : Empty → L) (xs : Fin n → L) :
    (covByVarFormula i j).Realize v xs ↔ xs i ⋖ xs j := by
  simp only [covByVarFormula, BoundedFormula.realize_inf, realize_ltVarFormula, realize_all,
    realize_not, Fin.snoc_castSucc, Fin.snoc_last, CovBy, not_and]

/-- Binary `Language.lattice`-formula expressing the covering relation `x ⋖ y`. -/
def covByFormula : Language.lattice.BoundedFormula Empty 2 :=
  covByVarFormula 0 1

/-- Realization of `covByFormula` on `(x, y)` is `x ⋖ y`. -/
@[simp] theorem realize_covByFormula (L : Type*) [_root_.Lattice L] [CompatibleLattice L]
    (v : Empty → L) (xs : Fin 2 → L) : covByFormula.Realize v xs ↔ xs 0 ⋖ xs 1 :=
  realize_covByVarFormula 0 1 v xs

private def starUpperBoundPair {n : ℕ} (i j : Fin n) :
    Language.lattice.BoundedFormula Empty n :=
  leBdFormula (&i : Language.lattice.Term (Empty ⊕ Fin n)) &j ⊓
    ∀' (covByVarFormula i.castSucc (Fin.last n) ⟹
      leBdFormula (&(Fin.last n) : Language.lattice.Term (Empty ⊕ Fin (n + 1))) &j.castSucc)

private lemma realize_starUpperBoundPair {L : Type*} [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] {n : ℕ} (i j : Fin n)
    (v : Empty → L) (xs : Fin n → L) :
    (starUpperBoundPair i j).Realize v xs ↔ skeletonStar L (xs i) ≤ xs j := by
  simp only [starUpperBoundPair, BoundedFormula.realize_inf, realize_leBdFormula, realize_all,
    realize_imp, realize_covByVarFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact skeletonStar_le_iff.symm

private def starFormulaPair {n : ℕ} (i j : Fin n) : Language.lattice.BoundedFormula Empty n :=
  starUpperBoundPair i j ⊓
    ∀' (starUpperBoundPair i.castSucc (Fin.last n) ⟹
      leBdFormula (&j.castSucc : Language.lattice.Term (Empty ⊕ Fin (n + 1))) &(Fin.last n))

private lemma realize_starFormulaPair {L : Type*} [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] {n : ℕ} (i j : Fin n)
    (v : Empty → L) (xs : Fin n → L) :
    (starFormulaPair i j).Realize v xs ↔ xs j = skeletonStar L (xs i) := by
  simp only [starFormulaPair, BoundedFormula.realize_inf, realize_starUpperBoundPair, realize_all,
    realize_imp, realize_leBdFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (h2 _ le_rfl) h1, fun h ↦ ⟨h.ge, fun u hu ↦ h ▸ hu⟩⟩

/-- Binary `Language.lattice`-formula expressing `y = skeletonStar L x`. -/
def starFormula : Language.lattice.BoundedFormula Empty 2 :=
  starFormulaPair 0 1

/-- Realization of `starFormula` on `(x, y)` is `y = skeletonStar L x`. -/
@[simp] theorem realize_starFormula (L : Type*) [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] (v : Empty → L) (xs : Fin 2 → L) :
    starFormula.Realize v xs ↔ xs 1 = skeletonStar L (xs 0) :=
  realize_starFormulaPair 0 1 v xs

private def plusLowerBoundPair {n : ℕ} (i j : Fin n) :
    Language.lattice.BoundedFormula Empty n :=
  leBdFormula (&j : Language.lattice.Term (Empty ⊕ Fin n)) &i ⊓
    ∀' (covByVarFormula (Fin.last n) i.castSucc ⟹
      leBdFormula (&j.castSucc : Language.lattice.Term (Empty ⊕ Fin (n + 1))) &(Fin.last n))

private lemma realize_plusLowerBoundPair {L : Type*} [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] {n : ℕ} (i j : Fin n)
    (v : Empty → L) (xs : Fin n → L) :
    (plusLowerBoundPair i j).Realize v xs ↔ xs j ≤ skeletonPlus L (xs i) := by
  simp only [plusLowerBoundPair, BoundedFormula.realize_inf, realize_leBdFormula, realize_all,
    realize_imp, realize_covByVarFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact le_skeletonPlus_iff.symm

private def plusFormulaPair {n : ℕ} (i j : Fin n) : Language.lattice.BoundedFormula Empty n :=
  plusLowerBoundPair i j ⊓
    ∀' (plusLowerBoundPair i.castSucc (Fin.last n) ⟹
      leBdFormula (&(Fin.last n) : Language.lattice.Term (Empty ⊕ Fin (n + 1))) &j.castSucc)

private lemma realize_plusFormulaPair {L : Type*} [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] {n : ℕ} (i j : Fin n)
    (v : Empty → L) (xs : Fin n → L) :
    (plusFormulaPair i j).Realize v xs ↔ xs j = skeletonPlus L (xs i) := by
  simp only [plusFormulaPair, BoundedFormula.realize_inf, realize_plusLowerBoundPair, realize_all,
    realize_imp, realize_leBdFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (h2 _ le_rfl), fun h ↦ ⟨h.le, fun u hu ↦ h ▸ hu⟩⟩

/-- Binary `Language.lattice`-formula expressing `y = skeletonPlus L x`. -/
def plusFormula : Language.lattice.BoundedFormula Empty 2 :=
  plusFormulaPair 0 1

/-- Realization of `plusFormula` on `(x, y)` is `y = skeletonPlus L x`. -/
@[simp] theorem realize_plusFormula (L : Type*) [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] (v : Empty → L) (xs : Fin 2 → L) :
    plusFormula.Realize v xs ↔ xs 1 = skeletonPlus L (xs 0) :=
  realize_plusFormulaPair 0 1 v xs

/-- Unary `Language.lattice`-formula expressing `x ∈ Set.range (Skeleton.val)` (`x = x^{*+}`). -/
def skeletonMemFormula : Language.lattice.BoundedFormula Empty 1 :=
  ∃' (starFormulaPair (0 : Fin 2) 1 ⊓ plusFormulaPair 1 0)

/-- Realization of `skeletonMemFormula` on `x` is `x ∈ Set.range (Skeleton.val)`. -/
@[simp] theorem realize_skeletonMemFormula (L : Type*) [_root_.Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] [CompatibleLattice L] (v : Empty → L) (xs : Fin 1 → L) :
    skeletonMemFormula.Realize v xs ↔
      xs 0 ∈ Set.range (Skeleton.val : Skeleton L → L) := by
  have h0 : ∀ y : L, Fin.snoc (α := fun _ ↦ L) xs y 0 = xs 0 := fun _ ↦ by simp [Fin.snoc]
  have h1 : ∀ y : L, Fin.snoc (α := fun _ ↦ L) xs y 1 = y := fun _ ↦ by simp [Fin.snoc]
  simp only [skeletonMemFormula, realize_ex, BoundedFormula.realize_inf, realize_starFormulaPair,
    realize_plusFormulaPair, h0, h1]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨⟨xs 0, hy.symm⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨skeletonStar L (xs 0), rfl, hx ▸ x.plus_star_eq.symm⟩

private def modularSentence : Language.lattice.Sentence :=
  ∀' ∀' ∀' (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 3)) &2 ⟹
    leBdFormula (((&0 ⊔ &1) ⊓ &2) : Language.lattice.Term (Empty ⊕ Fin 3)) (&0 ⊔ (&1 ⊓ &2)))

private lemma realize_modularSentence {L : Type*} [_root_.Lattice L] [CompatibleLattice L] :
    L ⊨ modularSentence ↔ IsModularLattice L := by
  suffices h : (L ⊨ modularSentence) ↔
      (∀ x y z : L, x ≤ z → (x ⊔ y) ⊓ z ≤ x ⊔ y ⊓ z) by
    rw [h]
    exact ⟨fun h' ↦ ⟨fun {x} y {z} hxz ↦ h' x y z hxz⟩,
      fun h' x y z hxz ↦ h'.sup_inf_le_assoc_of_le y hxz⟩
  have h0 : ∀ x y z : L,
      Fin.snoc (α := fun _ ↦ L)
        (Fin.snoc (α := fun _ ↦ L)
          (Fin.snoc (α := fun _ ↦ L) (default : Fin 0 → L) x) y) z 0 = x := by
    intro _ _ _; simp [Fin.snoc]
  have h1 : ∀ x y z : L,
      Fin.snoc (α := fun _ ↦ L)
        (Fin.snoc (α := fun _ ↦ L)
          (Fin.snoc (α := fun _ ↦ L) (default : Fin 0 → L) x) y) z 1 = y := by
    intro _ _ _; simp [Fin.snoc]
  have h2 : ∀ x y z : L,
      Fin.snoc (α := fun _ ↦ L)
        (Fin.snoc (α := fun _ ↦ L)
          (Fin.snoc (α := fun _ ↦ L) (default : Fin 0 → L) x) y) z 2 = z := by
    intro _ _ _; simp [Fin.snoc]
  simp only [modularSentence, Sentence.Realize, Formula.Realize, realize_all, realize_imp,
    realize_leBdFormula, Lattice.realize_sup, Lattice.realize_inf, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, h0, h1, h2]

private lemma isMin_iff_forall_le {L : Type*} [_root_.Lattice L] {x : L} :
    IsMin x ↔ ∀ y : L, x ≤ y :=
  ⟨fun hx _ ↦ le_trans (hx inf_le_left) inf_le_right, fun h _ _ ↦ h _⟩

private lemma isMax_iff_forall_ge {L : Type*} [_root_.Lattice L] {x : L} :
    IsMax x ↔ ∀ y : L, y ≤ x :=
  ⟨fun hx _ ↦ le_trans le_sup_left (hx le_sup_right), fun h _ _ ↦ h _⟩

private def botSentence : Language.lattice.Sentence := ∃' botElementFormula
private def topSentence : Language.lattice.Sentence := ∃' topElementFormula

private lemma exists_bot_top_of_realize_bot_top {L : Type*} [_root_.Lattice L]
    [CompatibleLattice L] (hbot : L ⊨ botSentence) (htop : L ⊨ topSentence) :
    ∃ (bot top : L), (∀ a : L, bot ≤ a) ∧ (∀ a : L, a ≤ top) := by
  simp only [botSentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_botElementFormula_iff] at hbot
  simp only [topSentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_topElementFormula_iff] at htop
  obtain ⟨b, hb⟩ := hbot
  obtain ⟨t, ht⟩ := htop
  exact ⟨b, t, fun a ↦ isMin_iff_forall_le.mp hb a, fun a ↦ isMax_iff_forall_ge.mp ht a⟩

private lemma realize_bot_top_of_boundedOrder {L : Type*} [_root_.Lattice L] [BoundedOrder L]
    [CompatibleLattice L] : L ⊨ botSentence ∧ L ⊨ topSentence := by
  refine ⟨?_, ?_⟩
  · simp only [botSentence, Sentence.Realize, Formula.Realize, realize_ex,
      realize_botElementFormula_iff]
    exact ⟨⊥, isMin_bot⟩
  · simp only [topSentence, Sentence.Realize, Formula.Realize, realize_ex,
      realize_topElementFormula_iff]
    exact ⟨⊤, isMax_top⟩

private noncomputable def chainExistsSentence (k : ℕ) : Language.lattice.Sentence :=
  (BoundedFormula.iInf fun i : Fin k ↦ ltVarFormula i.castSucc i.succ).exs

private lemma realize_chainExistsSentence {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    (k : ℕ) :
    L ⊨ chainExistsSentence k ↔ ∃ f : Fin (k + 1) → L, ∀ i : Fin k, f i.castSucc < f i.succ := by
  simp only [chainExistsSentence, Sentence.Realize, realize_exs, realize_iInf, realize_ltVarFormula]

private lemma krullDim_le_iff_not_chainExists {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    (n : ℕ) :
    Order.krullDim L ≤ (n : ℕ) ↔ ¬ (L ⊨ chainExistsSentence (n + 1)) := by
  rw [realize_chainExistsSentence]
  refine ⟨fun h ⟨f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := Order.LTSeries.length_le_krullDim ⟨n + 1, f, hf⟩ |>.trans h
    have hnat : n + 1 ≤ n := by exact_mod_cast hle
    omega
  · rw [Order.krullDim, iSup_le_iff]
    intro p
    refine WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by_contra fun hgt ↦ h ?_))
    have hlt : n + 1 ≤ p.length := Nat.lt_of_not_ge hgt
    exact ⟨fun i ↦ p (Fin.castLE (Nat.succ_le_succ hlt) i),
      fun i ↦ p.step (Fin.castLE hlt i)⟩

private lemma krullDim_eq_iff_chainExists {L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    [Nonempty L] (n : ℕ) :
    Order.krullDim L = (n : ℕ) ↔
      (L ⊨ chainExistsSentence n) ∧ ¬ (L ⊨ chainExistsSentence (n + 1)) := by
  refine ⟨fun h ↦ ⟨?_, (krullDim_le_iff_not_chainExists n).mp h.le⟩, fun ⟨hge, hle⟩ ↦ ?_⟩
  · rw [realize_chainExistsSentence]
    have hle' : ((n : ℕ) : WithBot ℕ∞) ≤ Order.krullDim L := h.symm.le
    by_cases hn : n = 0
    · subst hn; obtain ⟨x⟩ := ‹Nonempty L›; exact ⟨fun _ ↦ x, fun i ↦ Fin.elim0 i⟩
    · have hex : ∃ p : LTSeries L, n ≤ p.length := by
        by_contra! hall
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact hn rfl
        · have hbound : Order.krullDim L ≤ ((n - 1 : ℕ) : WithBot ℕ∞) :=
            iSup_le fun p ↦ WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_pred_of_lt (hall p)))
          have hle2 := hle'.trans hbound
          have hnat : n ≤ n - 1 := by exact_mod_cast hle2
          omega
      obtain ⟨p, hp⟩ := hex
      exact ⟨fun i ↦ p (Fin.castLE (Nat.succ_le_succ hp) i),
        fun i ↦ p.step (Fin.castLE hp i)⟩
  · have hle' : Order.krullDim L ≤ (n : ℕ) := (krullDim_le_iff_not_chainExists n).mpr hle
    obtain ⟨f, hf⟩ := (realize_chainExistsSentence n).mp hge
    exact le_antisymm hle' (Order.LTSeries.length_le_krullDim ⟨n, f, hf⟩)

end FirstOrderFormulas

section ClosureHelpers

private lemma finiteDimensionalOrder_of_krullDim_le {α : Type*} [Preorder α] [Nonempty α]
    {k : ℕ} (hk : Order.krullDim α ≤ k) : FiniteDimensionalOrder α :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
      (lt_of_le_of_lt hk (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k))).ne⟩

private lemma finiteDimensionalOrder_of_orderEmbedding {A B : Type*} [Preorder A] [Preorder B]
    [Nonempty A] [FiniteDimensionalOrder B] (f : A ↪o B) : FiniteDimensionalOrder A := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, fun htop ↦ ?_⟩
  have hle := Order.krullDim_le_of_strictMono f f.strictMono
  rw [htop] at hle
  exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

private lemma nonempty_of_skeletonLengthLe {n : ℕ} {S : Type w} [Language.lattice.Structure S]
    (hS : IsSkeletonOfLengthLe n S) : Nonempty S := by
  obtain ⟨_, M, _, _, _, _, _, ⟨e⟩⟩ := hS
  exact ⟨e.toEquiv.symm ⊥⟩

private lemma nonempty_of_skeletonLengthEq {n : ℕ} {S : Type w} [Language.lattice.Structure S]
    (hS : IsSkeletonOfLengthEq n S) : Nonempty S := by
  obtain ⟨_, M, _, _, _, _, _, ⟨e⟩⟩ := hS
  exact ⟨e.toEquiv.symm ⊥⟩

private lemma closedUnderEquiv_aux {S₁ S₂ : Type w} [Language.lattice.Structure S₁]
    [Language.lattice.Structure S₂] (eL : S₁ ≃[Language.lattice] S₂)
    (h1 : S₁ ⊨ Theory.lattice) :
    ∃ h2 : S₂ ⊨ Theory.lattice,
      Nonempty (@OrderIso S₂ S₁ (@latticeOfModel S₂ _ h2).toLE (@latticeOfModel S₁ _ h1).toLE) := by
  have h2 : S₂ ⊨ Theory.lattice := StrongHomClass.theory_model eL
  let _ := @latticeOfModel S₁ _ h1
  let _ := @compatibleLatticeOfModel S₁ _ h1
  let _ := @latticeOfModel S₂ _ h2
  let _ := @compatibleLatticeOfModel S₂ _ h2
  exact ⟨h2, ⟨Language.latticeEquivEquiv S₂ S₁ eL.symm⟩⟩

private lemma isSkeletonOfLengthLe_closedUnderEquiv (n : ℕ) :
    Language.lattice.ClosedUnderEquiv (IsSkeletonOfLengthLe.{w} n) := by
  rw [Language.closedUnderEquiv_iff]
  intro S₁ S₂ _ _ ⟨eL⟩ h1
  obtain ⟨h1mod, M, _, _, _, _, hdim, ⟨e1⟩⟩ := h1
  obtain ⟨h2mod, ⟨e21⟩⟩ := closedUnderEquiv_aux eL h1mod
  let _ := @latticeOfModel S₁ _ h1mod
  let _ := @latticeOfModel S₂ _ h2mod
  exact ⟨h2mod, M, ‹_›, ‹_›, ‹_›, ‹_›, hdim, ⟨e21.trans e1⟩⟩

private lemma isSkeletonOfLengthEq_closedUnderEquiv (n : ℕ) :
    Language.lattice.ClosedUnderEquiv (IsSkeletonOfLengthEq.{w} n) := by
  rw [Language.closedUnderEquiv_iff]
  intro S₁ S₂ _ _ ⟨eL⟩ h1
  obtain ⟨h1mod, M, _, _, _, _, hdim, ⟨e1⟩⟩ := h1
  obtain ⟨h2mod, ⟨e21⟩⟩ := closedUnderEquiv_aux eL h1mod
  let _ := @latticeOfModel S₁ _ h1mod
  let _ := @latticeOfModel S₂ _ h2mod
  exact ⟨h2mod, M, ‹_›, ‹_›, ‹_›, ‹_›, hdim, ⟨e21.trans e1⟩⟩

private lemma ultraproduct_skeleton_aux {n : ℕ} {I : Type w} (U : Ultrafilter I)
    (S_i : I → Type w) [∀ i, Language.lattice.Structure (S_i i)] [∀ i, Nonempty (S_i i)]
    (hmod_i : ∀ i, S_i i ⊨ Theory.lattice)
    (M_i : I → Type w) (lM : ∀ i, Lattice (M_i i)) (bM : ∀ i, BoundedOrder (M_i i))
    (mM : ∀ i, @IsModularLattice (M_i i) (lM i))
    (fM : ∀ i, @FiniteDimensionalOrder (M_i i) (lM i).toPreorder)
    (hdim_le : ∀ i, @Order.krullDim (M_i i) (lM i).toPreorder ≤ (n : ℕ))
    (e_i : ∀ i, @OrderIso (S_i i) (@Skeleton (M_i i) (lM i) (bM i) (fM i))
      (@latticeOfModel (S_i i) _ (hmod_i i)).toLE _) :
    ∃ hmodP : ((U : Filter I).Product S_i) ⊨ Theory.lattice,
      ∃ (M : Type w) (lM' : Lattice M) (bM' : BoundedOrder M)
        (_ : @IsModularLattice M lM') (fM' : @FiniteDimensionalOrder M lM'.toPreorder),
        @Order.krullDim M lM'.toPreorder ≤ (n : ℕ) ∧
        ((∀ i, @Order.krullDim (M_i i) (lM i).toPreorder = (n : ℕ)) →
          @Order.krullDim M lM'.toPreorder = (n : ℕ)) ∧
        Nonempty (@OrderIso ((U : Filter I).Product S_i) (@Skeleton M lM' bM' fM')
          (@latticeOfModel _ _ hmodP).toLE _) := by
  classical
  have hmodP : ((U : Filter I).Product S_i) ⊨ Theory.lattice := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (Ultraproduct.sentence_realize (M := S_i) (u := U) σ).mpr
      (Filter.Eventually.of_forall fun i ↦ (hmod_i i).realize_of_mem σ hσ)
  let _ : ∀ i, Lattice (M_i i) := lM
  let _ : ∀ i, BoundedOrder (M_i i) := bM
  let _ : ∀ i, IsModularLattice (M_i i) := mM
  let _ : ∀ i, FiniteDimensionalOrder (M_i i) := fM
  let _ : ∀ i, Nonempty (M_i i) := fun i ↦ ⟨⊥⟩
  let _ : ∀ i, CompatibleLattice (M_i i) := fun i ↦ compatibleLatticeOfOps (M_i i)
  let M : Type w := (U : Filter I).Product M_i
  have hmodM : M ⊨ Theory.lattice := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (Ultraproduct.sentence_realize (M := M_i) (u := U) σ).mpr
      (Filter.Eventually.of_forall fun i ↦
        (instModelLatticeOfCompatibleLattice (L := M_i i)).realize_of_mem σ hσ)
  let lM' : Lattice M := latticeOfModel M
  let _ : Lattice M := lM'
  let _ : CompatibleLattice M := compatibleLatticeOfModel M
  have hmod_M : IsModularLattice M := realize_modularSentence.mp <|
    (Ultraproduct.sentence_realize (M := M_i) (u := U) modularSentence).mpr
      (Filter.Eventually.of_forall fun i ↦ realize_modularSentence.mpr (mM i))
  have hbotM : M ⊨ botSentence :=
    (Ultraproduct.sentence_realize (M := M_i) (u := U) botSentence).mpr
      (Filter.Eventually.of_forall fun i ↦ realize_bot_top_of_boundedOrder.1)
  have htopM : M ⊨ topSentence :=
    (Ultraproduct.sentence_realize (M := M_i) (u := U) topSentence).mpr
      (Filter.Eventually.of_forall fun i ↦ realize_bot_top_of_boundedOrder.2)
  obtain ⟨botM, topM, hbotM_le, hle_topM⟩ := exists_bot_top_of_realize_bot_top hbotM htopM
  let bM' : BoundedOrder M :=
    { bot := botM, bot_le := hbotM_le, top := topM, le_top := hle_topM }
  let _ : BoundedOrder M := bM'
  have hdimM_le : Order.krullDim M ≤ (n : ℕ) := by
    rw [krullDim_le_iff_not_chainExists]
    intro hsat
    have hev := (Ultraproduct.sentence_realize (M := M_i) (u := U)
      (chainExistsSentence (n + 1))).mp hsat
    obtain ⟨i₀, hi₀⟩ := U.nonempty_of_mem hev
    exact (krullDim_le_iff_not_chainExists (L := M_i i₀) n).mp (hdim_le i₀) hi₀
  let fM' : FiniteDimensionalOrder M := finiteDimensionalOrder_of_krullDim_le hdimM_le
  let _ : FiniteDimensionalOrder M := fM'
  have hdimM_eq : (∀ i, Order.krullDim (M_i i) = (n : ℕ)) → Order.krullDim M = (n : ℕ) := by
    intro heq
    rw [krullDim_eq_iff_chainExists]
    refine ⟨(Ultraproduct.sentence_realize (M := M_i) (u := U) (chainExistsSentence n)).mpr
      (Filter.Eventually.of_forall fun i ↦
        ((krullDim_eq_iff_chainExists (L := M_i i) n).mp (heq i)).1), ?_⟩
    exact (krullDim_le_iff_not_chainExists (L := M) n).mp hdimM_le
  let _ : Lattice ((U : Filter I).Product S_i) := @latticeOfModel _ _ hmodP
  let _ : CompatibleLattice ((U : Filter I).Product S_i) :=
    @compatibleLatticeOfModel _ _ hmodP
  let _ : ∀ i, Lattice (S_i i) := fun i ↦ @latticeOfModel (S_i i) _ (hmod_i i)
  let _ : ∀ i, CompatibleLattice (S_i i) := fun i ↦ @compatibleLatticeOfModel (S_i i) _ (hmod_i i)
  let raw : ((U : Filter I).Product S_i) → M := Quotient.lift
    (fun f ↦ (fun i ↦ (e_i i (f i)).val : M))
    fun f g hfg ↦ Quotient.sound' (by
      filter_upwards [hfg] with i hi
      exact congrArg (fun z : Skeleton (M_i i) ↦ z.val) (congrArg (e_i i) hi))
  have hraw_cast : ∀ f : ∀ i, S_i i,
      raw (f : (U : Filter I).Product S_i) = (fun i ↦ (e_i i (f i)).val : M) :=
    fun _ ↦ rfl
  have hex_S : ∀ a : (U : Filter I).Product S_i,
      ∃ f : ∀ i, S_i i, @Eq ((U : Filter I).Product S_i) (f : (U : Filter I).Product S_i) a :=
    fun a ↦ Quotient.exists_rep a
  have hex_M : ∀ y : M, ∃ g : ∀ i, M_i i, @Eq M (g : M) y := fun y ↦
    Quotient.exists_rep y
  have hmem_cast : ∀ g : ∀ i, M_i i,
      (show M from (g : (U : Filter I).Product M_i)) ∈
          Set.range (Skeleton.val : Skeleton M → M) ↔
        ∀ᶠ i in U, g i ∈ Set.range (Skeleton.val : Skeleton (M_i i) → M_i i) := by
    intro g
    let gM : M := (g : (U : Filter I).Product M_i)
    have h1 : gM ∈ Set.range (Skeleton.val : Skeleton M → M) ↔
        @BoundedFormula.Realize Language.lattice M _ _ _ skeletonMemFormula
          Empty.elim (fun _ : Fin 1 ↦ gM) := by
      have hfun' : (fun _ : Fin 1 ↦ gM) = ![gM] := funext fun j ↦ by fin_cases j; rfl
      rw [hfun', realize_skeletonMemFormula]
      rfl
    have hbd := Ultraproduct.boundedFormula_realize_cast (M := M_i) (u := U)
      skeletonMemFormula (fun x ↦ Empty.elim x) (fun _ ↦ g)
    refine h1.trans (hbd.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)))
    have hfun_i : (fun _ : Fin 1 ↦ g i) = ![g i] := funext fun j ↦ by fin_cases j; rfl
    rw [hfun_i, realize_skeletonMemFormula]
    exact Iff.rfl
  have hraw_mem : ∀ a : (U : Filter I).Product S_i,
      raw a ∈ Set.range (Skeleton.val : Skeleton M → M) := fun a ↦ by
    obtain ⟨f, hf⟩ := hex_S a
    rw [← hf, hraw_cast]
    exact (hmem_cast fun i ↦ (e_i i (f i)).val).mpr
      (Filter.Eventually.of_forall fun i ↦ ⟨e_i i (f i), rfl⟩)
  have hraw_le_iff : ∀ a b : (U : Filter I).Product S_i, raw a ≤ raw b ↔ a ≤ b := fun a b ↦ by
    obtain ⟨f, hf⟩ := hex_S a
    obtain ⟨g, hg⟩ := hex_S b
    let fM : M := (fun i ↦ (e_i i (f i)).val : M)
    let gM : M := (fun i ↦ (e_i i (g i)).val : M)
    let fS : (U : Filter I).Product S_i := (f : (U : Filter I).Product S_i)
    let gS : (U : Filter I).Product S_i := (g : (U : Filter I).Product S_i)
    have hraw_a : raw a = fM := by rw [← hf, hraw_cast]
    have hraw_b : raw b = gM := by rw [← hg, hraw_cast]
    rw [hraw_a, hraw_b, ← hf, ← hg]
    change fM ≤ gM ↔ fS ≤ gS
    have hM_le : fM ≤ gM ↔ ∀ᶠ i in U, (e_i i (f i)).val ≤ (e_i i (g i)).val := by
      have h1 : fM ≤ gM ↔
          @BoundedFormula.Realize Language.lattice M _ _ _
            (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1)
            Empty.elim ![fM, gM] := by
        rw [realize_leBdFormula]
        rfl
      have hbd := Ultraproduct.boundedFormula_realize_cast (M := M_i) (u := U)
        (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1)
        (fun x ↦ Empty.elim x) ![(fun i ↦ (e_i i (f i)).val), (fun i ↦ (e_i i (g i)).val)]
      refine h1.trans (hbd.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)))
      simp [realize_leBdFormula]
    have hS_le : fS ≤ gS ↔ ∀ᶠ i in U, f i ≤ g i := by
      have h1 : fS ≤ gS ↔
          @BoundedFormula.Realize Language.lattice ((U : Filter I).Product S_i) _ _ _
            (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1)
            Empty.elim ![fS, gS] := by
        rw [realize_leBdFormula]
        rfl
      have hbd := Ultraproduct.boundedFormula_realize_cast (M := S_i) (u := U)
        (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1)
        (fun x ↦ Empty.elim x) ![f, g]
      refine h1.trans (hbd.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)))
      simp [realize_leBdFormula]
    rw [hM_le, hS_le]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
    change e_i i (f i) ≤ e_i i (g i) ↔ f i ≤ g i
    exact (e_i i).le_iff_le
  have hraw_inj : Function.Injective raw := fun a b hab ↦
    le_antisymm ((hraw_le_iff a b).mp hab.le) ((hraw_le_iff b a).mp hab.ge)
  have hraw_surj : ∀ y : Skeleton M, ∃ a : (U : Filter I).Product S_i, raw a = y.val := by
    intro y
    obtain ⟨g, hy⟩ := hex_M y.val
    have hev : ∀ᶠ i in U, g i ∈ Set.range (Skeleton.val : Skeleton (M_i i) → M_i i) :=
      (hmem_cast g).mp (hy ▸ ⟨y, rfl⟩)
    let f : ∀ i, S_i i := fun i ↦
      if h : g i ∈ Set.range (Skeleton.val : Skeleton (M_i i) → M_i i) then
        (e_i i).symm ⟨g i, (Skeleton.mem_iff_exists_isMaximalAtomisticInterval (g i)).mpr
          (let ⟨s, hs⟩ := h; hs ▸ ⟨skeletonStar (M_i i) s.val, s.isMaximalAtomisticInterval⟩)⟩
      else Classical.arbitrary (S_i i)
    refine ⟨(f : (U : Filter I).Product S_i), ?_⟩
    rw [hraw_cast, ← hy]
    refine Quotient.sound' ?_
    filter_upwards [hev] with i hi
    dsimp only [f]
    split_ifs
    exact congrArg Skeleton.val ((e_i i).apply_symm_apply _)
  let toSkel : ((U : Filter I).Product S_i) → Skeleton M := fun a ↦
    ⟨raw a, by
      obtain ⟨s, hs⟩ := hraw_mem a
      rw [← hs]
      exact s.plus_star_eq⟩
  let eOut : @OrderIso ((U : Filter I).Product S_i) (Skeleton M)
      (@latticeOfModel _ _ hmodP).toLE _ :=
    { toEquiv := Equiv.ofBijective toSkel
        ⟨fun a b hab ↦ hraw_inj (congrArg Skeleton.val hab),
          fun y ↦ let ⟨a, ha⟩ := hraw_surj y; ⟨a, Skeleton.ext ha⟩⟩
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ (hraw_le_iff a b).mp h, fun h ↦ (hraw_le_iff a b).mpr h⟩ }
  exact ⟨hmodP, M, lM', bM', hmod_M, fM', hdimM_le, hdimM_eq, ⟨eOut⟩⟩

private lemma isSkeletonOfLengthLe_closedUnderNonemptyUltraproduct (n : ℕ) :
    Language.lattice.ClosedUnderNonemptyUltraproduct (IsSkeletonOfLengthLe.{w} n) := by
  rw [Language.closedUnderNonemptyUltraproduct_iff]
  intro I U S_i _ _ hSi
  have hmod_i : ∀ i, S_i i ⊨ Theory.lattice := fun i ↦ (hSi i).choose
  choose M_i lM bM mM fM hdim_le e_i using fun i ↦ (hSi i).choose_spec
  obtain ⟨hmodP, M, lM', bM', mM', fM', hdimM, _, ⟨eOut⟩⟩ :=
    ultraproduct_skeleton_aux U S_i hmod_i M_i lM bM mM fM hdim_le
      (fun i ↦ (e_i i).some)
  exact ⟨hmodP, M, lM', bM', mM', fM', hdimM, ⟨eOut⟩⟩

private lemma isSkeletonOfLengthEq_closedUnderNonemptyUltraproduct (n : ℕ) :
    Language.lattice.ClosedUnderNonemptyUltraproduct (IsSkeletonOfLengthEq.{w} n) := by
  rw [Language.closedUnderNonemptyUltraproduct_iff]
  intro I U S_i _ _ hSi
  have hmod_i : ∀ i, S_i i ⊨ Theory.lattice := fun i ↦ (hSi i).choose
  choose M_i lM bM mM fM hdim_eq e_i using fun i ↦ (hSi i).choose_spec
  obtain ⟨hmodP, M, lM', bM', mM', fM', _, hdimM_eq, ⟨eOut⟩⟩ :=
    ultraproduct_skeleton_aux U S_i hmod_i M_i lM bM mM fM
      (fun i ↦ (hdim_eq i).le) (fun i ↦ (e_i i).some)
  exact ⟨hmodP, M, lM', bM', mM', fM', hdimM_eq hdim_eq, ⟨eOut⟩⟩

private lemma exists_covBy_series_of_bounded {L : Type*} [PartialOrder L] [BoundedOrder L]
    [FiniteDimensionalOrder L] :
    ∃ c : RelSeries {(x, y) : L × L | x ⋖ y}, c.head = ⊥ ∧ c.last = ⊤ := by
  have _ : WellFoundedLT L := Order.wellFoundedLT_of_finiteDimensionalOrder
  have _ : WellFoundedGT L := Order.wellFoundedGT_of_finiteDimensionalOrder
  rcases (bot_le : (⊥ : L) ≤ ⊤).eq_or_lt with hbot | hlt
  · exact ⟨RelSeries.singleton _ ⊥, rfl, hbot⟩
  · let s0 : LTSeries L := ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact hlt⟩
    obtain ⟨c, i, hci, hi0, hilast⟩ := s0.exists_relSeries_covBy
    exact ⟨c, (congr_arg c hi0.symm).trans (congr_fun hci 0),
      (congr_arg c hilast.symm).trans (congr_fun hci (Fin.last 1))⟩

private lemma krullDim_eq_coe_intervalLength {L : Type*} [PartialOrder L] [BoundedOrder L] :
    Order.krullDim L = (Order.intervalLength (⊥ : L) ⊤ : WithBot ℕ∞) := by
  rw [Order.coe_intervalLength (bot_le : (⊥ : L) ≤ ⊤)]
  exact Order.krullDim_eq_of_orderIso
    { toFun := fun a ↦ ⟨a, bot_le, le_top⟩
      invFun := (·.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

private lemma model_le_iff {L : Type*} [Language.lattice.Structure L] (h : L ⊨ Theory.lattice)
    (x y : L) :
    @LE.le L (@latticeOfModel L _ h).toLE x y ↔
      (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1).Realize
        Empty.elim ![x, y] := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  simp [realize_leBdFormula]

private lemma model_covBy_iff {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) (x y : L) :
    @CovBy L (@latticeOfModel L _ h).toLT x y ↔ covByFormula.Realize Empty.elim ![x, y] := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  simp [realize_covByFormula]

private lemma model_sup_eq_funMap {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) (x y : L) :
    @Max.max L (@latticeOfModel L _ h).toMax x y =
      Language.Structure.funMap supFunc ![x, y] := by
  let c := @compatibleLatticeOfModel L _ h
  exact (c.funMap_sup ![x, y]).symm

private lemma model_inf_eq_funMap {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) (x y : L) :
    @Min.min L (@latticeOfModel L _ h).toMin x y =
      Language.Structure.funMap infFunc ![x, y] := by
  let c := @compatibleLatticeOfModel L _ h
  exact (c.funMap_inf ![x, y]).symm

private lemma model_isMin_iff {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) (x : L) :
    (∀ y : L, @LE.le L (@latticeOfModel L _ h).toLE x y) ↔
      botElementFormula.Realize Empty.elim ![x] := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  rw [realize_botElementFormula_iff]
  exact (isMin_iff_forall_le (L := L) (x := x)).symm

private lemma model_isMax_iff {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) (x : L) :
    (∀ y : L, @LE.le L (@latticeOfModel L _ h).toLE y x) ↔
      topElementFormula.Realize Empty.elim ![x] := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  rw [realize_topElementFormula_iff]
  exact (isMax_iff_forall_ge (L := L) (x := x)).symm

private lemma model_botSentence_iff {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) :
    L ⊨ botSentence ↔ ∃ b : L, ∀ y : L, @LE.le L (@latticeOfModel L _ h).toLE b y := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  simp only [botSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_botElementFormula_iff]
  exact exists_congr fun _ ↦ isMin_iff_forall_le

private lemma model_topSentence_iff {L : Type*} [Language.lattice.Structure L]
    (h : L ⊨ Theory.lattice) :
    L ⊨ topSentence ↔ ∃ t : L, ∀ y : L, @LE.le L (@latticeOfModel L _ h).toLE y t := by
  let _ := @latticeOfModel L _ h
  let _ := @compatibleLatticeOfModel L _ h
  simp only [topSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_topElementFormula_iff]
  exact exists_congr fun _ ↦ isMax_iff_forall_ge

private lemma orderIso_model_le_iff {S₀ M : Type*} [Language.lattice.Structure S₀]
    (hS₀ : S₀ ⊨ Theory.lattice) [PartialOrder M]
    (e : @OrderIso S₀ M (@latticeOfModel S₀ _ hS₀).toLE _) (x y : S₀) :
    e x ≤ e y ↔ @LE.le S₀ (@latticeOfModel S₀ _ hS₀).toLE x y := by
  let _ := @latticeOfModel S₀ _ hS₀
  exact e.le_iff_le

private lemma orderIso_model_map_sup {S₀ M : Type*} [Language.lattice.Structure S₀]
    (hS₀ : S₀ ⊨ Theory.lattice) [Lattice M]
    (e : @OrderIso S₀ M (@latticeOfModel S₀ _ hS₀).toLE _) (x y : S₀) :
    e (Language.Structure.funMap supFunc ![x, y]) = e x ⊔ e y := by
  let _ := @latticeOfModel S₀ _ hS₀
  rw [← model_sup_eq_funMap hS₀]
  exact e.map_sup x y

private lemma orderIso_model_map_inf {S₀ M : Type*} [Language.lattice.Structure S₀]
    (hS₀ : S₀ ⊨ Theory.lattice) [Lattice M]
    (e : @OrderIso S₀ M (@latticeOfModel S₀ _ hS₀).toLE _) (x y : S₀) :
    e (Language.Structure.funMap infFunc ![x, y]) = e x ⊓ e y := by
  let _ := @latticeOfModel S₀ _ hS₀
  rw [← model_inf_eq_funMap hS₀]
  exact e.map_inf x y

private lemma orderIso_model_covBy {S₀ M : Type*} [Language.lattice.Structure S₀]
    (hS₀ : S₀ ⊨ Theory.lattice) [PartialOrder M]
    (e : @OrderIso S₀ M (@latticeOfModel S₀ _ hS₀).toLE _) {x y : S₀}
    (hxy : @CovBy S₀ (@latticeOfModel S₀ _ hS₀).toLT x y) : e x ⋖ e y := by
  let _ := @latticeOfModel S₀ _ hS₀
  exact ⟨e.lt_iff_lt.mpr hxy.lt, fun z h1 h2 ↦
    hxy.2 (e.lt_symm_apply.mpr h1) (e.symm_apply_lt.mpr h2)⟩

private lemma elementarySubstructure_skeleton_aux {S₀ : Type w} [Language.lattice.Structure S₀]
    (S' : Language.lattice.ElementarySubstructure S₀) (hS₀ : S₀ ⊨ Theory.lattice)
    (M : Type w) [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]
    (e : @OrderIso S₀ (Skeleton M) (@latticeOfModel S₀ _ hS₀).toLE _) :
    ∃ hS' : S' ⊨ Theory.lattice,
      ∃ (U : Type w) (lU : Lattice U) (bU : BoundedOrder U)
        (_ : @IsModularLattice U lU) (fU : @FiniteDimensionalOrder U lU.toPreorder),
        @Order.krullDim U lU.toPreorder = Order.krullDim M ∧
        Nonempty (@OrderIso S' (@Skeleton U lU bU fU) (@latticeOfModel S' _ hS').toLE _) := by
  have hS' : S' ⊨ Theory.lattice :=
    @ElementarySubstructure.theory_model Language.lattice S₀ _ Theory.lattice hS₀ S'
  let _ : _root_.Lattice S' := @latticeOfModel S' _ hS'
  let _ : CompatibleLattice S' := @compatibleLatticeOfModel S' _ hS'
  have _ : Nonempty S₀ := ⟨e.toEquiv.symm ⊥⟩
  have _ : Nonempty S' := ElementarySubstructure.instNonempty
  have h0 : ⇑S'.subtype ∘ Empty.elim = Empty.elim := funext fun x ↦ Empty.elim x
  have hS'_le_M : ∀ x y : S', x ≤ y ↔ e x.1 ≤ e y.1 := fun x y ↦ by
    have hmap := S'.subtype.map_boundedFormula
      (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1) Empty.elim ![x, y]
    have hfun : S'.subtype ∘ ![x, y] = ![(x : S₀), (y : S₀)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hfun, h0] at hmap
    rw [← model_le_iff hS', ← model_le_iff hS₀, ← orderIso_model_le_iff hS₀ e] at hmap
    exact hmap.symm
  have hS'_sup : ∀ x y : S', ((x ⊔ y : S') : S₀) =
      Language.Structure.funMap supFunc ![(x : S₀), (y : S₀)] := fun x y ↦ by
    have hmap := S'.subtype.toHom.map_fun supFunc ![x, y]
    have hfun : S'.subtype.toHom ∘ ![x, y] = ![(x : S₀), (y : S₀)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hfun] at hmap
    rw [model_sup_eq_funMap hS']
    exact hmap
  have hS'_inf : ∀ x y : S', ((x ⊓ y : S') : S₀) =
      Language.Structure.funMap infFunc ![(x : S₀), (y : S₀)] := fun x y ↦ by
    have hmap := S'.subtype.toHom.map_fun infFunc ![x, y]
    have hfun : S'.subtype.toHom ∘ ![x, y] = ![(x : S₀), (y : S₀)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hfun] at hmap
    rw [model_inf_eq_funMap hS']
    exact hmap
  have hbotS' : ∃ b : S', ∀ y : S', b ≤ y := by
    have hsat₀ : S₀ ⊨ botSentence := (model_botSentence_iff hS₀).mpr
      ⟨e.toEquiv.symm ⊥, fun a ↦ (orderIso_model_le_iff hS₀ e _ _).mp (by
        change e.toEquiv (e.toEquiv.symm ⊥) ≤ e a
        rw [e.toEquiv.apply_symm_apply]
        exact bot_le)⟩
    exact (model_botSentence_iff hS').mp ((S'.realize_sentence botSentence).mpr hsat₀)
  have htopS' : ∃ t : S', ∀ y : S', y ≤ t := by
    have hsat₀ : S₀ ⊨ topSentence := (model_topSentence_iff hS₀).mpr
      ⟨e.toEquiv.symm ⊤, fun a ↦ (orderIso_model_le_iff hS₀ e _ _).mp (by
        change e a ≤ e.toEquiv (e.toEquiv.symm ⊤)
        rw [e.toEquiv.apply_symm_apply]
        exact le_top)⟩
    exact (model_topSentence_iff hS').mp ((S'.realize_sentence topSentence).mpr hsat₀)
  let bS' : BoundedOrder S' :=
    { bot := hbotS'.choose, bot_le := hbotS'.choose_spec,
      top := htopS'.choose, le_top := htopS'.choose_spec }
  let _ : BoundedOrder S' := bS'
  let f : S' ↪o Skeleton M :=
    { toFun := fun x ↦ e x.1
      inj' := fun _ _ h ↦ Subtype.ext (e.toEquiv.injective h)
      map_rel_iff' := fun {x y} ↦ (hS'_le_M x y).symm }
  have hf_sup : ∀ x y : S', f (x ⊔ y) = f x ⊔ f y := fun x y ↦ by
    change e ((x ⊔ y : S') : S₀) = e x.1 ⊔ e y.1
    rw [hS'_sup, orderIso_model_map_sup hS₀ e]
  have hf_inf : ∀ x y : S', f (x ⊓ y) = f x ⊓ f y := fun x y ↦ by
    change e ((x ⊓ y : S') : S₀) = e x.1 ⊓ e y.1
    rw [hS'_inf, orderIso_model_map_inf hS₀ e]
  have hf_cov : ∀ x y : S', x ⋖ y → f x ⋖ f y := fun x y hxy ↦ by
    have hmap := S'.subtype.map_boundedFormula covByFormula Empty.elim ![x, y]
    have hfun : S'.subtype ∘ ![x, y] = ![(x : S₀), (y : S₀)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hfun, h0] at hmap
    exact orderIso_model_covBy hS₀ e ((model_covBy_iff hS₀ _ _).mpr
      (hmap.mpr ((model_covBy_iff hS' x y).mp hxy)))
  have hf_bot : f ⊥ = ⊥ := by
    have hmap := S'.subtype.map_boundedFormula botElementFormula Empty.elim ![⊥]
    have hfun : S'.subtype ∘ ![⊥] = ![((⊥ : S') : S₀)] := funext fun i ↦ by fin_cases i; rfl
    rw [hfun, h0] at hmap
    have hmin₀ : ∀ a : S₀, @LE.le S₀ (@latticeOfModel S₀ _ hS₀).toLE ((⊥ : S') : S₀) a :=
      (model_isMin_iff hS₀ _).mpr (hmap.mpr ((model_isMin_iff hS' ⊥).mp fun _ ↦ bot_le))
    exact le_antisymm ((orderIso_model_le_iff hS₀ e _ _).mpr (hmin₀ (e.toEquiv.symm ⊥)) |>.trans_eq
      (e.toEquiv.apply_symm_apply ⊥)) bot_le
  have hf_top : f ⊤ = ⊤ := by
    have hmap := S'.subtype.map_boundedFormula topElementFormula Empty.elim ![⊤]
    have hfun : S'.subtype ∘ ![⊤] = ![((⊤ : S') : S₀)] := funext fun i ↦ by fin_cases i; rfl
    rw [hfun, h0] at hmap
    have hmax₀ : ∀ a : S₀, @LE.le S₀ (@latticeOfModel S₀ _ hS₀).toLE a ((⊤ : S') : S₀) :=
      (model_isMax_iff hS₀ _).mpr (hmap.mpr ((model_isMax_iff hS' ⊤).mp fun _ ↦ le_top))
    exact le_antisymm le_top ((e.toEquiv.apply_symm_apply ⊤).symm.le.trans
      ((orderIso_model_le_iff hS₀ e _ _).mpr (hmax₀ (e.toEquiv.symm ⊤))))
  have _ : FiniteDimensionalOrder S' := finiteDimensionalOrder_of_orderEmbedding f
  let sys : SGluedSystem S' M :=
    { carrier := fun x ↦ Set.Icc (f x).val (skeletonStar M (f x).val)
      instLattice := fun _ ↦ inferInstance
      instBoundedOrder := fun x ↦
        let _ : Fact ((f x).val ≤ skeletonStar M (f x).val) := ⟨le_skeletonStar (f x).val⟩
        inferInstance
      glued_filter_ideal := fun x y hxy hne ↦ by
        obtain ⟨w, hwx, hwy⟩ := hne
        have hxy' : (f x).val ≤ (f y).val := Skeleton.le_def.mp (f.monotone hxy)
        have hstar : skeletonStar M (f x).val ≤ skeletonStar M (f y).val :=
          skeletonStar_mono (f.monotone hxy)
        exact ⟨Order.isPFilter_of_forall_inf ⟨⟨w, hwx⟩, hwy⟩
          (fun _ b ha hab ↦ ⟨ha.1.trans hab, b.2.2.trans hstar⟩)
          (fun a b ha hb ↦ ⟨le_inf ha.1 hb.1, inf_le_left.trans (a.2.2.trans hstar)⟩),
          Order.isIdeal_of_forall_sup ⟨⟨w, hwy⟩, hwx⟩
            (fun a b hab hb ↦ ⟨hxy'.trans a.2.1, (show a.1 ≤ b.1 from hab).trans hb.2⟩)
            (fun a b ha hb ↦ ⟨hxy'.trans (a.2.1.trans le_sup_left), sup_le ha.2 hb.2⟩)⟩
      glued_order_compat := fun _ _ _ _ _ _ _ _ _ ↦ Iff.rfl
      glued_covBy_nonempty := fun x y hxy ↦
        let ⟨hlt, hstar⟩ := Skeleton.lt_and_le_star_of_covBy (hf_cov x y hxy)
        ⟨(f y).val, ⟨hlt.le, hstar⟩, ⟨le_rfl, le_skeletonStar (f y).val⟩⟩
      glued_inter_subset := fun x y a ha ↦ by
        rcases ha with ⟨⟨hxa, hax⟩, ⟨hya, hay⟩⟩
        change a ∈ Set.Icc (f (x ⊓ y)).val (skeletonStar M (f (x ⊓ y)).val) ∧
          a ∈ Set.Icc (f (x ⊔ y)).val (skeletonStar M (f (x ⊔ y)).val)
        rw [hf_inf, hf_sup, Skeleton.val_inf, Skeleton.val_sup]
        refine ⟨⟨(skeletonPlus_star_le _).trans (inf_le_left.trans hxa), ?_⟩,
          ⟨sup_le hxa hya, hax.trans (skeletonStar_mono le_sup_left)⟩⟩
        rw [skeletonStar_plus_star, skeletonStar_inf]
        exact le_inf hax hay }
  have hmono : sys.IsStronglyMonotone := by
    rw [SGluedSystem.isStronglyMonotone_iff]
    intro x y hxy
    obtain ⟨hlt, _⟩ := Skeleton.lt_and_le_star_of_covBy (hf_cov x y hxy)
    refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hmem : skeletonStar M (f y).val ∈ sys.carrier x :=
        hsub ⟨le_skeletonStar (f y).val, le_rfl⟩
      have hplus := skeletonPlus_mono hmem.2
      rw [(f x).plus_star_eq, (f y).plus_star_eq] at hplus
      exact (hf_cov x y hxy).lt.not_ge hplus
    · have hmem : (f x).val ∈ sys.carrier y := hsub ⟨le_rfl, le_skeletonStar (f x).val⟩
      exact hlt.not_ge hmem.1
  have hfin_fib : ∀ x : S',
      @FiniteDimensionalOrder (sys.carrier x) (sys.instFiberLattice x).toPreorder := fun x ↦ by
    let gfib : @OrderEmbedding (sys.carrier x) M (sys.instFiberLattice x).toLE _ :=
      { toFun := Subtype.val, inj' := Subtype.coe_injective, map_rel_iff' := Iff.rfl }
    exact @finiteDimensionalOrder_of_orderEmbedding (sys.carrier x) M
      (sys.instFiberLattice x).toPreorder _ ⟨⟨(f x).val, le_rfl, le_skeletonStar _⟩⟩ _ gfib
  have hmod_fib : ∀ x : S', @IsModularLattice (sys.carrier x) (sys.instFiberLattice x) :=
    fun x ↦ Set.Icc.instIsModularLattice
  have hat_fib : ∀ x : S', @IsAtomistic (sys.carrier x)
      (sys.instFiberLattice x).toPartialOrder (sys.instFiberBoundedOrder x).toOrderBot :=
    fun x ↦
      have _ : Fact ((f x).val ≤ skeletonStar M (f x).val) := ⟨le_skeletonStar _⟩
      isAtomistic_Icc_star (f x).val
  have hsub_ops : ∀ (x : S') (a b : sys.carrier x),
      @Subtype.val _ (· ∈ sys.carrier x) (@Max.max _
        (sys.instFiberLattice x).toSemilatticeSup.toMax a b) = a.1 ⊔ b.1 ∧
      @Subtype.val _ (· ∈ sys.carrier x) (@Min.min _
        (sys.instFiberLattice x).toSemilatticeInf.toMin a b) = a.1 ⊓ b.1 :=
    fun _ _ _ ↦ ⟨rfl, rfl⟩
  have hcompat : (∀ x y : S', sys.fiberBot x ⊔ sys.fiberBot y = sys.fiberBot (x ⊔ y)) ∧
      (∀ x y : S', sys.fiberTop x ⊓ sys.fiberTop y = sys.fiberTop (x ⊓ y)) := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [sys.fiberBot_def, sys.fiberBot_def, sys.fiberBot_def]
      change (f x).val ⊔ (f y).val = (f (x ⊔ y)).val
      rw [hf_sup, Skeleton.val_sup]
    · rw [sys.fiberTop_def, sys.fiberTop_def, sys.fiberTop_def]
      change skeletonStar M (f x).val ⊓ skeletonStar M (f y).val = skeletonStar M (f (x ⊓ y)).val
      rw [hf_inf, Skeleton.val_inf, skeletonStar_plus_star, skeletonStar_inf]
  let _ := hfin_fib
  let U : Sublattice M := sys.sublattice_total_of_sublattice hsub_ops (Or.inr hcompat)
  let eU : @OrderIso sys.Total U sys.instPartialOrderTotal.toLE _ :=
    sys.sublatticeOrderIsoTotal hsub_ops (Or.inr hcompat)
  have hmemU_iff : ∀ m : M, m ∈ U ↔ ∃ x : S', (f x).val ≤ m ∧ m ≤ skeletonStar M (f x).val := by
    intro m
    rw [SGluedSystem.mem_sublattice_total_of_sublattice, sys.mem_unionCarrier]
    rfl
  have hbotU : (⊥ : M) ∈ U := (hmemU_iff ⊥).mpr
    ⟨⊥, by rw [hf_bot, Skeleton.val_bot], bot_le⟩
  have htopU : (⊤ : M) ∈ U := (hmemU_iff ⊤).mpr
    ⟨⊤, le_top, by
      rw [hf_top, Skeleton.val_top, ← skeletonStar_top (M := M), skeletonStar_plus_star]⟩
  let bU : BoundedOrder U :=
    { bot := ⟨⊥, hbotU⟩, bot_le := fun u ↦ show (⊥ : M) ≤ u.1 from bot_le,
      top := ⟨⊤, htopU⟩, le_top := fun u ↦ show u.1 ≤ (⊤ : M) from le_top }
  have hmodU : IsModularLattice U :=
    ⟨fun {x} y {z} hxz ↦ Subtype.coe_le_coe.mp (sup_inf_le_assoc_of_le (y : M) hxz)⟩
  let lTot : Lattice sys.Total := sys.latticeTotal hfin_fib
  let _ : Lattice sys.Total := lTot
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod_fib
  let hfin_tot : @FiniteDimensionalOrder sys.Total sys.instPartialOrderTotal.toPreorder :=
    sys.finiteDimensionalOrder_total_of_isModularLattice hmod_fib
  have hfinU : FiniteDimensionalOrder U := by
    have _ : Nonempty U := ⟨⟨⊥, hbotU⟩⟩
    refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, fun htop ↦ ?_⟩
    have hle : Order.krullDim U ≤ Order.krullDim M :=
      Order.krullDim_le_of_strictMono Subtype.val fun _ _ h ↦ h
    rw [htop] at hle
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)
  let bTot : @BoundedOrder sys.Total sys.instPartialOrderTotal.toLE :=
    @BoundedOrder.mk sys.Total sys.instPartialOrderTotal.toLE
      (@OrderTop.mk sys.Total sys.instPartialOrderTotal.toLE
        ⟨(sys.exists_bot_top_total).choose_spec.choose⟩
        (sys.exists_bot_top_total).choose_spec.choose_spec.2)
      (@OrderBot.mk sys.Total sys.instPartialOrderTotal.toLE
        ⟨(sys.exists_bot_top_total).choose⟩
        (sys.exists_bot_top_total).choose_spec.choose_spec.1)
  have hiso_tot : S' ≃o @Skeleton sys.Total lTot bTot hfin_tot :=
    @SGluedSystem.skeletonOrderIso_of_isStronglyMonotone S' _ _ sys _ hfin_fib bTot hfin_tot
      hmono hat_fib hmod_fib
  have hiso_S' : @OrderIso S' (@Skeleton U _ bU hfinU) (@latticeOfModel S' _ hS').toLE _ :=
    hiso_tot.trans (@skeletonCongr sys.Total U lTot bTot hfin_tot _ bU hfinU eU)
  have hdim_eq : Order.krullDim U = Order.krullDim M := by
    let _ : BoundedOrder U := bU
    have _ : IsUpperModularLattice U := @IsModularLattice.to_isUpperModularLattice U _ hmodU
    have hlen_sub : ∀ {a b : U}, a ≤ b →
        (∃ x : S', (f x).val ≤ a.1 ∧ b.1 ≤ skeletonStar M (f x).val) →
        Order.intervalLength a b = Order.intervalLength a.1 b.1 := by
      intro a b hab ⟨x, hxa, hbx⟩
      have hkrull : Order.krullDim (Set.Icc a b) = Order.krullDim (Set.Icc a.1 b.1) :=
        Order.krullDim_eq_of_orderIso
          { toFun := fun p ↦ ⟨p.1.1, p.2.1, p.2.2⟩
            invFun := fun q ↦ ⟨⟨q.1, (hmemU_iff q.1).mpr
              ⟨x, hxa.trans q.2.1, q.2.2.trans hbx⟩⟩, q.2.1, q.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
      apply WithBot.coe_injective
      rw [Order.coe_intervalLength hab, Order.coe_intervalLength (Subtype.coe_le_coe.mpr hab),
        hkrull]
    obtain ⟨c, hc0, hclast⟩ := exists_covBy_series_of_bounded (L := S')
    let g : Fin (c.length + 1) → M := fun j ↦ (f (c j)).val
    have hg_mem : ∀ j, g j ∈ U := fun j ↦ (hmemU_iff (g j)).mpr
      ⟨c j, le_rfl, le_skeletonStar _⟩
    let u : Fin (c.length + 1) → U := fun j ↦ ⟨g j, hg_mem j⟩
    have hchain_len : ∀ j : Fin (c.length + 1),
        Order.intervalLength (⊥ : U) (u j) = Order.intervalLength (⊥ : M) (g j) := by
      intro j
      induction j using Fin.induction with
      | zero =>
        have h0 : c 0 = ⊥ := hc0
        have hu0 : u 0 = (⊥ : U) := Subtype.ext (by
          change (f (c 0)).val = (⊥ : M)
          rw [h0, hf_bot, Skeleton.val_bot])
        have hg0 : g 0 = ⊥ := by
          change (f (c 0)).val = ⊥
          rw [h0, hf_bot, Skeleton.val_bot]
        rw [hu0, hg0, Order.intervalLength_self, Order.intervalLength_self]
      | succ j ih =>
        have hcov : f (c j.castSucc) ⋖ f (c j.succ) := hf_cov _ _ (c.step j)
        obtain ⟨hlt, hstar⟩ := Skeleton.lt_and_le_star_of_covBy hcov
        have hu_step_le : u j.castSucc ≤ u j.succ := Subtype.coe_le_coe.mp hlt.le
        have hU_step : Order.intervalLength (u j.castSucc) (u j.succ) =
            Order.intervalLength (g j.castSucc) (g j.succ) :=
          hlen_sub hu_step_le ⟨c j.castSucc, le_rfl, hstar⟩
        rw [PaperLib.IsUpperModularLattice.intervalLength_eq_add (L := U) bot_le hu_step_le,
          PaperLib.IsUpperModularLattice.intervalLength_eq_add (L := M) bot_le hlt.le, ih,
          hU_step]
    have htop_seg : Order.intervalLength (u (Fin.last c.length)) (⊤ : U) =
        Order.intervalLength (g (Fin.last c.length)) (⊤ : M) := by
      refine hlen_sub le_top ⟨⊤, ?_, ?_⟩
      · have hlast : c (Fin.last c.length) = ⊤ := hclast
        change (f ⊤).val ≤ (f (c (Fin.last c.length))).val
        rw [hlast]
      · rw [hf_top, Skeleton.val_top, ← skeletonStar_top (M := M), skeletonStar_plus_star,
          skeletonStar_top]
        exact (le_top : ((⊤ : U) : M) ≤ (⊤ : M))
    have htotal_len : Order.intervalLength (⊥ : U) (⊤ : U) = Order.intervalLength (⊥ : M) ⊤ := by
      rw [PaperLib.IsUpperModularLattice.intervalLength_eq_add (L := U)
            (bot_le : (⊥ : U) ≤ u (Fin.last c.length)) le_top,
        PaperLib.IsUpperModularLattice.intervalLength_eq_add (L := M) bot_le le_top,
        hchain_len (Fin.last c.length), htop_seg]
    rw [krullDim_eq_coe_intervalLength (L := U), krullDim_eq_coe_intervalLength (L := M),
      htotal_len]
  exact ⟨hS', U, inferInstance, bU, hmodU, hfinU, hdim_eq, ⟨hiso_S'⟩⟩

private lemma isSkeletonOfLengthLe_closedUnderElementarySubstructure (n : ℕ) :
    Language.lattice.ClosedUnderElementarySubstructure (IsSkeletonOfLengthLe.{w} n) := by
  rw [Language.closedUnderElementarySubstructure_iff]
  intro S₀ _ S' ⟨hS₀, M, _, _, _, _, hdim_le, ⟨e⟩⟩
  obtain ⟨hS', U, lU, bU, mU, fU, hdim_eq, ⟨eU⟩⟩ :=
    elementarySubstructure_skeleton_aux S' hS₀ M e
  exact ⟨hS', U, lU, bU, mU, fU, hdim_eq.trans_le hdim_le, ⟨eU⟩⟩

private lemma isSkeletonOfLengthEq_closedUnderElementarySubstructure (n : ℕ) :
    Language.lattice.ClosedUnderElementarySubstructure (IsSkeletonOfLengthEq.{w} n) := by
  rw [Language.closedUnderElementarySubstructure_iff]
  intro S₀ _ S' ⟨hS₀, M, _, _, _, _, hdim_eq₀, ⟨e⟩⟩
  obtain ⟨hS', U, lU, bU, mU, fU, hdim_eq, ⟨eU⟩⟩ :=
    elementarySubstructure_skeleton_aux S' hS₀ M e
  exact ⟨hS', U, lU, bU, mU, fU, hdim_eq.trans hdim_eq₀, ⟨eU⟩⟩

end ClosureHelpers

section Theorem74

/-- **Theorem 7.4 (fixed length)** (`Herr1973a-en.v3.tex`, pp. 19–20): for every `n : ℕ`, the
class of skeletons of finite-length bounded modular lattices of length `n` is an axiomatic class
over `FirstOrder.Language.lattice`. -/
theorem isAxiomaticClass_skeleton_length_eq (n : ℕ) :
    Language.lattice.IsAxiomaticClass (IsSkeletonOfLengthEq.{w} n) :=
  (FirstOrder.Language.isAxiomaticClass_iff_closed_of_nonempty.{0, 0, w}
    (fun _ _ h ↦ nonempty_of_skeletonLengthEq h)).mpr
    ⟨isSkeletonOfLengthEq_closedUnderEquiv n,
      isSkeletonOfLengthEq_closedUnderNonemptyUltraproduct n,
      isSkeletonOfLengthEq_closedUnderElementarySubstructure n⟩

/-- **Theorem 7.4 (bounded length)** (`Herr1973a-en.v3.tex`, pp. 19–20): for every `n : ℕ`, the
class of skeletons of finite-length bounded modular lattices of length `≤ n` is an axiomatic class
over `FirstOrder.Language.lattice`. -/
theorem isAxiomaticClass_skeleton_length_le (n : ℕ) :
    Language.lattice.IsAxiomaticClass (IsSkeletonOfLengthLe.{w} n) :=
  (FirstOrder.Language.isAxiomaticClass_iff_closed_of_nonempty.{0, 0, w}
    (fun _ _ h ↦ nonempty_of_skeletonLengthLe h)).mpr
    ⟨isSkeletonOfLengthLe_closedUnderEquiv n,
      isSkeletonOfLengthLe_closedUnderNonemptyUltraproduct n,
      isSkeletonOfLengthLe_closedUnderElementarySubstructure n⟩

/-- Concrete non-vacuity witness for `IsSkeletonOfLengthEq` and `IsSkeletonOfLengthLe`:
`Fin (n + 1)` (with `structureOfLattice`) belongs to `IsSkeletonOfLengthEq (n + 1)` and
`IsSkeletonOfLengthLe m` (`n + 1 ≤ m`), and `Bool` belongs to `IsSkeletonOfLengthEq 2` and
`IsSkeletonOfLengthLe 2`. -/
theorem isSkeletonOfLengthEq_and_le_witness :
    (∀ n m : ℕ, n + 1 ≤ m →
      @IsSkeletonOfLengthEq (n + 1) (Fin (n + 1)) (structureOfLattice (Fin (n + 1))) ∧
      @IsSkeletonOfLengthLe m (Fin (n + 1)) (structureOfLattice (Fin (n + 1)))) ∧
    (@IsSkeletonOfLengthEq 2 Bool (structureOfLattice Bool) ∧
      @IsSkeletonOfLengthLe 2 Bool (structureOfLattice Bool)) := by
  have hfin : ∀ n m : ℕ, n + 1 ≤ m →
      @IsSkeletonOfLengthEq (n + 1) (Fin (n + 1)) (structureOfLattice (Fin (n + 1))) ∧
      @IsSkeletonOfLengthLe m (Fin (n + 1)) (structureOfLattice (Fin (n + 1))) := by
    intro n m hnm
    have hfinM : FiniteDimensionalOrder (Fin (n + 2)) :=
      Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
        ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
          (lt_of_le_of_lt (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le
            (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (Fintype.card (Fin (n + 2)))))).ne⟩
    let _ := hfinM
    have hmodS : @Theory.Model Language.lattice (Fin (n + 1))
        (structureOfLattice (Fin (n + 1))) Theory.lattice :=
      @instModelLatticeOfCompatibleLattice (Fin (n + 1)) _ (compatibleLatticeOfOps (Fin (n + 1)))
    let _ := @latticeOfModel (Fin (n + 1)) (structureOfLattice (Fin (n + 1))) hmodS
    have hdim : Order.krullDim (Fin (n + 2)) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      refine le_antisymm ?_ ?_
      · have hlt := Order.krullDim_lt_coe_iff.mpr (LTSeries.length_lt_card (α := Fin (n + 2)))
        rw [Fintype.card_fin] at hlt
        obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
          (Order.krullDim_ne_bot_iff.mpr (⟨0⟩ : Nonempty (Fin (n + 2))))
        have hk_lt : k < ((n + 2 : ℕ) : ℕ∞) := WithBot.coe_lt_coe.mp (hk ▸ hlt)
        have hk_nat : (k.toNat : ℕ∞) = k := ENat.natCast_toNat (ne_top_of_lt hk_lt)
        have hk_le : k.toNat ≤ n + 1 := by
          have : k.toNat < n + 2 := Nat.cast_lt.mp (hk_nat.symm ▸ hk_lt)
          omega
        rw [← hk, ← hk_nat]
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hk_le)
      · let c : LTSeries (Fin (n + 2)) := LTSeries.mk (n + 1) (fun i ↦ i) fun _ _ h ↦ h
        exact Order.LTSeries.length_le_krullDim c
    have hdim_le : Order.krullDim (Fin (n + 2)) ≤ ((m : ℕ) : WithBot ℕ∞) :=
      hdim.le.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hnm))
    have hiso : @OrderIso (Fin (n + 1)) (Skeleton (Fin (n + 2)))
        (@latticeOfModel (Fin (n + 1)) (structureOfLattice (Fin (n + 1))) hmodS).toLE _ :=
      { toEquiv := (finSuccSkeletonOrderIso n).toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change finSuccSkeletonOrderIso n a ≤ finSuccSkeletonOrderIso n b ↔ max a b = b
          rw [max_eq_right_iff, (finSuccSkeletonOrderIso n).le_iff_le] }
    exact ⟨⟨hmodS, Fin (n + 2), inferInstance, inferInstance, inferInstance, hfinM,
        hdim, ⟨hiso⟩⟩,
      ⟨hmodS, Fin (n + 2), inferInstance, inferInstance, inferInstance, hfinM,
        hdim_le, ⟨hiso⟩⟩⟩
  have hmodB : @Theory.Model Language.lattice Bool (structureOfLattice Bool) Theory.lattice :=
    @instModelLatticeOfCompatibleLattice Bool _ (compatibleLatticeOfOps Bool)
  let _ := @latticeOfModel Bool (structureOfLattice Bool) hmodB
  obtain ⟨hmod2, M, lM, bM, mM, fM, hdim2, ⟨e2⟩⟩ := (hfin 1 2 le_rfl).1
  let e2' : Fin 2 ≃o Skeleton M :=
    { toEquiv := e2.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h := e2.map_rel_iff' (a := a) (b := b)
        change e2 a ≤ e2 b ↔ max a b = b at h
        rwa [max_eq_right_iff] at h }
  have eBool : @OrderIso Bool (Skeleton M)
      (@latticeOfModel Bool (structureOfLattice Bool) hmodB).toLE _ :=
    { toFun := fun b ↦ e2' (cond b 1 0)
      invFun := fun x ↦ decide ((e2'.symm x).1 = 1)
      left_inv := fun b ↦ by cases b <;> simp [e2']
      right_inv := fun x ↦ by
        dsimp only
        have h : (e2'.symm x).1 = 0 ∨ (e2'.symm x).1 = 1 := by omega
        rcases h with h0 | h1
        · rw [h0]; exact (e2'.symm_apply_eq.mp (Fin.ext h0 : e2'.symm x = 0)).symm
        · rw [h1]; exact (e2'.symm_apply_eq.mp (Fin.ext h1 : e2'.symm x = 1)).symm
      map_rel_iff' := fun {a b} ↦ by
        change e2' (cond a 1 0) ≤ e2' (cond b 1 0) ↔ max a b = b
        rw [max_eq_right_iff, e2'.le_iff_le]
        cases a <;> cases b <;> decide }
  exact ⟨hfin, ⟨hmodB, M, lM, bM, mM, fM, hdim2, ⟨eBool⟩⟩,
    ⟨hmodB, M, lM, bM, mM, fM, hdim2.le, ⟨eBool⟩⟩⟩

end Theorem74

end Papers.arxiv_2409_10738
