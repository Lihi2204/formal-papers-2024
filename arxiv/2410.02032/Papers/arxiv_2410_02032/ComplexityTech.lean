module

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# $S$-Adic Words, Factor Complexity, and Cassaigne–Nicolas Difference Formulas

Formalization in Lean with standard axioms of Sections 3 and 5 of Thomas Garrity and Otto Vaughn
Osterman, *"On the Factor Complexity Associated with a Family of Multidimensional Continued
Fraction Algorithms"* (`arXiv:2410.02032`).

## Main declarations

* `IsFactor`, `IsPrefix`, `IsSuffix`, `IsProperPrefix`, `IsProperSuffix`: finite word relations.
* `Language`, `Language.ofFactorClosed`, `Language.IsLeftExtendable`,
  `Language.IsRightExtendable`, `Language.IsExtendable`, `languageOfLength`, `languageFinset`,
  `languageOfLengthFinset`, `factorComplexity`: factorial languages and factor complexity.
* `IsRecurrentInfWord`, `IsUniformlyRecurrentInfWord`, `wordLanguage`, `wordComplexity`,
  `biWordLanguage`, `substWord`, `SubstInfWord`, `IsSAdic`: infinite words and $S$-adic sequences.
* `leftExtensions`, `rightExtensions`, `biExtensions`, `Language.IsLeftSpecial`,
  `Language.IsRightSpecial`, `Language.IsBispecial`, `multiplicity`, `Language.IsNeutral`:
  extension sets, bispecial factors, and multiplicity.
* `factorComplexity_succ_sub_eq_left`, `factorComplexity_succ_sub_eq_right`,
  `factorComplexity_second_diff_eq`, `languageBelow`, `languageFinsetBelow`,
  `bispecialFinsetBelow`, `factorComplexity_succ_sub_eq_sum_multiplicity`,
  `factorComplexity_succ_sub_le_bispecial`, `factorComplexity_succ_sub_eq_bispecial_of_extendable`,
  `counterexample_biComplex_empty`, `counterexample_biComplex_bispecial`.

## Source correspondence

* Section 3 (`Final_Revision-Garrity-Osterman.tex`): `IsFactor`, `IsPrefix`, `IsSuffix`,
  `IsProperPrefix`, `IsProperSuffix`; `Language`, `Language.IsLeftExtendable`,
  `Language.IsRightExtendable`, `Language.IsExtendable` (`def:language`); `languageOfLength`,
  `languageFinset`, `languageOfLengthFinset`, `factorComplexity` (`def:comp-language`);
  `IsRecurrentInfWord`, `IsUniformlyRecurrentInfWord`, `wordLanguage`, `wordComplexity`,
  `biWordLanguage`; `substWord`, `SubstInfWord`, `IsSAdic` (`defSadic`).
* Section 5 (`sec:pftech`): `leftExtensions`, `rightExtensions`, `biExtensions`,
  `Language.IsLeftSpecial`, `Language.IsRightSpecial`, `Language.IsBispecial`, `multiplicity`,
  `Language.IsNeutral`; `factorComplexity_succ_sub_eq_left`,
  `factorComplexity_succ_sub_eq_right`, `factorComplexity_second_diff_eq` (`prop:l-r-complex`);
  `factorComplexity_succ_sub_eq_sum_multiplicity`, `factorComplexity_succ_sub_le_bispecial`,
  `factorComplexity_succ_sub_eq_bispecial_of_extendable` (`cor:bi-complex`).

## Formalization notes

In Corollary `cor:bi-complex` (`sec:pftech`) of `arXiv:2410.02032`, two hypotheses are omitted:
1. Equation `\ref{bi-complex}` requires $\mathcal{L}$ nonempty ($\varepsilon \in \mathcal{L}$):
   for $\mathcal{L} = \emptyset$, $p_{\mathcal{L}}(n+1) - p_{\mathcal{L}}(n) = 0 \neq -1 =
   |\mathcal{L}_1| - 1$ (`counterexample_biComplex_empty`); indexing over $\{w \in \mathcal{L} :
   |w| < n\}$ (`languageFinsetBelow L n`) also avoids subtraction truncation at $n = 0$.
2. Equation `\ref{bi-complex-2}` requires $n \ge 1$ and that every $w \in \mathcal{L}$ with $|w| \le
   n - 1$ admits at least one left or right extension. A maximal non-bispecial word $w$ with
   $E^-(w) = E^+(w) = \emptyset$ has $m(w) = 1 > 0$; for $\mathcal{L} = \{w \in \{0,1,2\}^* : |w|
   \le 1\}$ at $n = 2$, $p_{\mathcal{L}}(3) - p_{\mathcal{L}}(2) = 0$ while $|\mathcal{L}_1| - 1 +
   m(\varepsilon) = -3$ (`counterexample_biComplex_bispecial`).
-/

@[expose] public section

namespace Papers.arxiv_2410_02032

/-! ### 1. Factors, Prefixes, and Suffixes -/

section WordRelations
variable {A : Type*}

/-- A finite word `v` is a factor (contiguous subword) of `w` if `w = u₁ ++ v ++ u₂`. -/
def IsFactor (v w : List A) : Prop := v <:+: w
theorem isFactor_def (v w : List A) : IsFactor v w = (v <:+: w) := rfl
@[simp, grind =] theorem isFactor_iff {v w : List A} : IsFactor v w ↔ v <:+: w := Iff.rfl
/-- Factor relation expressed explicitly via two-sided concatenation. -/
theorem isFactor_iff_exists_append {v w : List A} :
    IsFactor v w ↔ ∃ u₁ u₂ : List A, u₁ ++ v ++ u₂ = w :=
  ⟨fun ⟨u₁, u₂, h⟩ ↦ ⟨u₁, u₂, h⟩, fun ⟨u₁, u₂, h⟩ ↦ ⟨u₁, u₂, h⟩⟩
/-- A finite word `v` is a prefix of `w` if `w = v ++ u` for some `u`. -/
def IsPrefix (v w : List A) : Prop := v <+: w
theorem isPrefix_def (v w : List A) : IsPrefix v w = (v <+: w) := rfl
@[simp, grind =] theorem isPrefix_iff {v w : List A} : IsPrefix v w ↔ v <+: w := Iff.rfl
/-- A finite word `v` is a suffix of `w` if `w = u ++ v` for some `u`. -/
def IsSuffix (v w : List A) : Prop := v <:+ w
theorem isSuffix_def (v w : List A) : IsSuffix v w = (v <:+ w) := rfl
@[simp, grind =] theorem isSuffix_iff {v w : List A} : IsSuffix v w ↔ v <:+ w := Iff.rfl
/-- A finite word `v` is a proper prefix of `w` if `v` is a prefix of `w` and `v ≠ w`. -/
def IsProperPrefix (v w : List A) : Prop := v <+: w ∧ v ≠ w
theorem isProperPrefix_def (v w : List A) : IsProperPrefix v w = (v <+: w ∧ v ≠ w) := rfl
@[simp, grind =] theorem isProperPrefix_iff {v w : List A} :
    IsProperPrefix v w ↔ v <+: w ∧ v ≠ w := Iff.rfl
/-- A prefix `v` of `w` is proper if and only if `v.length < w.length`. -/
theorem isProperPrefix_iff_length_lt {v w : List A} :
    IsProperPrefix v w ↔ v <+: w ∧ v.length < w.length :=
  ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, lt_of_le_of_ne hp.length_le fun hlen ↦ hne (hp.eq_of_length hlen)⟩,
    fun ⟨hp, hlt⟩ ↦ ⟨hp, fun heq ↦ by subst heq; omega⟩⟩
/-- A finite word `v` is a proper suffix of `w` if `v` is a suffix of `w` and `v ≠ w`. -/
def IsProperSuffix (v w : List A) : Prop := v <:+ w ∧ v ≠ w
theorem isProperSuffix_def (v w : List A) : IsProperSuffix v w = (v <:+ w ∧ v ≠ w) := rfl
@[simp, grind =] theorem isProperSuffix_iff {v w : List A} :
    IsProperSuffix v w ↔ v <:+ w ∧ v ≠ w := Iff.rfl
/-- A suffix `v` of `w` is proper if and only if `v.length < w.length`. -/
theorem isProperSuffix_iff_length_lt {v w : List A} :
    IsProperSuffix v w ↔ v <:+ w ∧ v.length < w.length :=
  ⟨fun ⟨hs, hne⟩ ↦ ⟨hs, lt_of_le_of_ne hs.length_le fun hlen ↦ hne (hs.eq_of_length hlen)⟩,
    fun ⟨hs, hlt⟩ ↦ ⟨hs, fun heq ↦ by subst heq; omega⟩⟩
/-- Every prefix of `w` is a factor of `w`. -/
theorem IsPrefix.isFactor {v w : List A} (h : IsPrefix v w) : IsFactor v w := h.isInfix
/-- Every suffix of `w` is a factor of `w`. -/
theorem IsSuffix.isFactor {v w : List A} (h : IsSuffix v w) : IsFactor v w := h.isInfix
/-- If `v` is a factor of `w`, then `v.length ≤ w.length`. -/
theorem IsFactor.length_le {v w : List A} (h : IsFactor v w) : v.length ≤ w.length :=
  List.IsInfix.length_le h
/-- The empty word `[]` is a factor of every word `w`. -/
theorem nil_isFactor (w : List A) : IsFactor [] w := List.nil_infix

end WordRelations

/-! ### 2. Languages, Extendability, and Factor Complexity -/

section Languages

/-- A factorial language over an alphabet `A`: a set of finite words closed under taking
factors. -/
structure Language (A : Type*) where
  /-- The underlying set of finite words in the language. -/
  carrier : Set (List A)
  /-- Closure under taking contiguous factors. -/
  factor_closed : ∀ ⦃u v w : List A⦄, u ++ v ++ w ∈ carrier → v ∈ carrier

namespace Language
variable {A : Type*}

instance : SetLike (Language A) (List A) where
  coe := Language.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

/-- Two languages are equal if and only if they have the same member words. -/
@[ext] theorem ext {L₁ L₂ : Language A} (h : ∀ w, w ∈ L₁ ↔ w ∈ L₂) : L₁ = L₂ := SetLike.ext h
@[simp, grind =] theorem mem_carrier {L : Language A} {w : List A} : w ∈ L.carrier ↔ w ∈ L :=
  Iff.rfl
/-- Logical characterization of membership in a language `L`. -/
theorem mem_iff {L : Language A} {w : List A} : w ∈ L ↔ w ∈ L.carrier := Iff.rfl
/-- Construct a `Language A` from a factor-closed set of finite words. -/
def ofFactorClosed (s : Set (List A))
    (hs : ∀ ⦃u v w : List A⦄, u ++ v ++ w ∈ s → v ∈ s) : Language A := ⟨s, hs⟩
theorem ofFactorClosed_def (s : Set (List A))
    (hs : ∀ ⦃u v w : List A⦄, u ++ v ++ w ∈ s → v ∈ s) : ofFactorClosed s hs = ⟨s, hs⟩ := rfl
@[simp, grind =] theorem mem_ofFactorClosed {s : Set (List A)}
    {hs : ∀ ⦃u v w : List A⦄, u ++ v ++ w ∈ s → v ∈ s} {w : List A} :
    w ∈ ofFactorClosed s hs ↔ w ∈ s := Iff.rfl

instance : EmptyCollection (Language A) := ⟨⟨∅, fun _ _ _ h ↦ False.elim h⟩⟩
@[simp, grind =] theorem mem_empty_iff (w : List A) : w ∈ (∅ : Language A) ↔ False := Iff.rfl

/-- A language is closed under taking `IsFactor`. -/
theorem isFactor_mem {L : Language A} {v w : List A} (hvw : IsFactor v w) (hw : w ∈ L) :
    v ∈ L := by obtain ⟨u₁, u₂, rfl⟩ := isFactor_iff_exists_append.1 hvw; exact L.factor_closed hw
/-- A language is closed under taking prefixes. -/
theorem isPrefix_mem {L : Language A} {v w : List A} (hvw : IsPrefix v w) (hw : w ∈ L) :
    v ∈ L := L.isFactor_mem hvw.isFactor hw
/-- A language is closed under taking suffixes. -/
theorem isSuffix_mem {L : Language A} {v w : List A} (hvw : IsSuffix v w) (hw : w ∈ L) :
    v ∈ L := L.isFactor_mem hvw.isFactor hw
/-- If `u ++ v ∈ L`, then `v ∈ L`. -/
theorem append_left_mem {L : Language A} {u v : List A} (h : u ++ v ∈ L) : v ∈ L :=
  L.isSuffix_mem ⟨u, rfl⟩ h
/-- If `u ++ v ∈ L`, then `u ∈ L`. -/
theorem append_right_mem {L : Language A} {u v : List A} (h : u ++ v ∈ L) : u ∈ L :=
  L.isPrefix_mem ⟨v, rfl⟩ h
/-- If `L` contains any word `w`, then `[] ∈ L`. -/
theorem nil_mem_of_mem {L : Language A} {w : List A} (hw : w ∈ L) : [] ∈ L :=
  L.isFactor_mem (nil_isFactor w) hw
/-- Every nonempty language contains the empty word `[]`. -/
theorem nil_mem_of_nonempty {L : Language A} (hL : (L : Set (List A)).Nonempty) : [] ∈ L :=
  let ⟨_, hw⟩ := hL; L.nil_mem_of_mem hw
/-- A language `L` is left extendable if every `w ∈ L` admits `a : A` with `[a] ++ w ∈ L`. -/
def IsLeftExtendable (L : Language A) : Prop := ∀ w ∈ L, ∃ a : A, [a] ++ w ∈ L
theorem isLeftExtendable_def (L : Language A) :
    L.IsLeftExtendable = ∀ w ∈ L, ∃ a : A, [a] ++ w ∈ L := rfl
@[simp, grind =] theorem isLeftExtendable_iff {L : Language A} :
    L.IsLeftExtendable ↔ ∀ w ∈ L, ∃ a : A, [a] ++ w ∈ L := Iff.rfl
/-- A language `L` is right extendable if every `w ∈ L` admits `b : A` with `w ++ [b] ∈ L`. -/
def IsRightExtendable (L : Language A) : Prop := ∀ w ∈ L, ∃ b : A, w ++ [b] ∈ L
theorem isRightExtendable_def (L : Language A) :
    L.IsRightExtendable = ∀ w ∈ L, ∃ b : A, w ++ [b] ∈ L := rfl
@[simp, grind =] theorem isRightExtendable_iff {L : Language A} :
    L.IsRightExtendable ↔ ∀ w ∈ L, ∃ b : A, w ++ [b] ∈ L := Iff.rfl
/-- A language `L` is extendable if it is both left extendable and right extendable. -/
def IsExtendable (L : Language A) : Prop := L.IsLeftExtendable ∧ L.IsRightExtendable
theorem isExtendable_def (L : Language A) :
    L.IsExtendable = (L.IsLeftExtendable ∧ L.IsRightExtendable) := rfl
@[simp, grind =] theorem isExtendable_iff {L : Language A} :
    L.IsExtendable ↔ L.IsLeftExtendable ∧ L.IsRightExtendable := Iff.rfl

end Language

variable {A : Type*}

private lemma mem_image_ofFn_piFinset [Fintype A] [DecidableEq A] (n : ℕ) (w : List A) :
    w ∈ (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset A)).image List.ofFn ↔
      w.length = n := by
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and]
  exact ⟨fun ⟨f, hf⟩ ↦ by rw [← hf, List.length_ofFn],
    fun hlen ↦ ⟨fun k : Fin n ↦ w[k.1]'(by omega), by subst hlen; exact List.ofFn_getElem⟩⟩

/-- The set of words of length `n` in a language `L`. -/
def languageOfLength (L : Language A) (n : ℕ) : Set (List A) := {w ∈ L | w.length = n}
theorem languageOfLength_def (L : Language A) (n : ℕ) :
    languageOfLength L n = {w ∈ L | w.length = n} := rfl
@[simp, grind =] theorem mem_languageOfLength_iff {L : Language A} {n : ℕ} {w : List A} :
    w ∈ languageOfLength L n ↔ w ∈ L ∧ w.length = n := Iff.rfl
/-- Over a finite alphabet, `languageOfLength L n` is finite for every `n`. -/
theorem languageOfLength_finite [Finite A] (L : Language A) (n : ℕ) :
    (languageOfLength L n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → A) → List A)).subset fun w ⟨_, hlen⟩ ↦
    ⟨fun k : Fin n ↦ w[k.1]'(by omega), by subst hlen; exact List.ofFn_getElem⟩
/-- The finite set of words of length `n` in `L` over any finite alphabet. -/
noncomputable def languageFinset [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    Finset (List A) :=
  @Finset.filter (List A) (· ∈ L) (Classical.decPred _)
    ((Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset A)).image List.ofFn)
theorem languageFinset_def [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    languageFinset L n = @Finset.filter (List A) (· ∈ L) (Classical.decPred _)
      ((Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset A)).image List.ofFn) := rfl
@[simp, grind =] theorem mem_languageFinset_iff [Fintype A] [DecidableEq A] {L : Language A}
    {n : ℕ} {w : List A} : w ∈ languageFinset L n ↔ w ∈ L ∧ w.length = n := by
  rw [languageFinset, @Finset.mem_filter (List A) (· ∈ L) (Classical.decPred _),
    mem_image_ofFn_piFinset, and_comm]
/-- Computable finset of length-`n` words in `L` when membership in `L` is decidable. -/
def languageOfLengthFinset [Fintype A] [DecidableEq A] (L : Language A)
    [DecidablePred (· ∈ L)] (n : ℕ) : Finset (List A) :=
  ((Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset A)).image List.ofFn).filter (· ∈ L)
theorem languageOfLengthFinset_def [Fintype A] [DecidableEq A] (L : Language A)
    [DecidablePred (· ∈ L)] (n : ℕ) :
    languageOfLengthFinset L n =
      ((Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset A)).image List.ofFn).filter
        (· ∈ L) := rfl
@[simp, grind =] theorem mem_languageOfLengthFinset_iff [Fintype A] [DecidableEq A]
    {L : Language A} [DecidablePred (· ∈ L)] {n : ℕ} {w : List A} :
    w ∈ languageOfLengthFinset L n ↔ w ∈ L ∧ w.length = n := by
  rw [languageOfLengthFinset, Finset.mem_filter, mem_image_ofFn_piFinset, and_comm]
/-- `languageOfLengthFinset L n` coincides with `languageFinset L n`. -/
theorem languageOfLengthFinset_eq_languageFinset [Fintype A] [DecidableEq A] (L : Language A)
    [DecidablePred (· ∈ L)] (n : ℕ) : languageOfLengthFinset L n = languageFinset L n := by
  ext w; simp only [mem_languageOfLengthFinset_iff, mem_languageFinset_iff]
/-- The factor complexity `p_L(n)` of a language `L`, counting words of length `n` in `L`. -/
noncomputable def factorComplexity (L : Language A) (n : ℕ) : ℕ :=
  (languageOfLength L n).ncard
theorem factorComplexity_def (L : Language A) (n : ℕ) :
    factorComplexity L n = (languageOfLength L n).ncard := rfl
@[simp, grind =] theorem factorComplexity_apply (L : Language A) (n : ℕ) :
    factorComplexity L n = (languageOfLength L n).ncard := rfl
/-- `factorComplexity L n` equals the cardinality of `languageFinset L n`. -/
theorem factorComplexity_eq_card_languageFinset [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) : factorComplexity L n = (languageFinset L n).card := by
  rw [factorComplexity_def, show languageOfLength L n = (languageFinset L n : Set (List A)) from
    Set.ext fun w ↦ by simp, Set.ncard_coe_finset]
/-- `factorComplexity L n` equals the cardinality of `languageOfLengthFinset L n`. -/
theorem factorComplexity_eq_card_languageOfLengthFinset [Fintype A] [DecidableEq A]
    (L : Language A) [DecidablePred (· ∈ L)] (n : ℕ) :
    factorComplexity L n = (languageOfLengthFinset L n).card := by
  rw [factorComplexity_eq_card_languageFinset, languageOfLengthFinset_eq_languageFinset]
/-- For any language containing `[]`, `languageOfLength L 0 = {[]}`. -/
theorem languageOfLength_zero_of_nil_mem {L : Language A} (h0 : [] ∈ L) :
    languageOfLength L 0 = {[]} := by
  ext w; simp only [mem_languageOfLength_iff, List.length_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ h0, h⟩⟩
/-- For any language containing `[]`, `factorComplexity L 0 = 1`. -/
theorem factorComplexity_zero_of_nil_mem {L : Language A} (h0 : [] ∈ L) :
    factorComplexity L 0 = 1 := by
  rw [factorComplexity_def, languageOfLength_zero_of_nil_mem h0, Set.ncard_singleton]
/-- For any nonempty language `L`, `factorComplexity L 0 = 1`. -/
theorem factorComplexity_zero_of_nonempty {L : Language A} (hL : (L : Set (List A)).Nonempty) :
    factorComplexity L 0 = 1 := factorComplexity_zero_of_nil_mem (L.nil_mem_of_nonempty hL)
/-- Factor complexity at length `n` is bounded above by `|A| ^ n`. -/
theorem factorComplexity_le_card_pow [Fintype A] (L : Language A) (n : ℕ) :
    factorComplexity L n ≤ Fintype.card A ^ n := by
  classical
  rw [factorComplexity_eq_card_languageFinset, languageFinset]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (by simp))

end Languages

/-! ### 3. Infinite Words, Recurrence, Word Languages, and $S$-Adic Words -/

section InfiniteWords
variable {A : Type*}

/-- A one-sided infinite word `u : ℕ → A` is recurrent if every factor occurs infinitely often. -/
def IsRecurrentInfWord (u : ℕ → A) : Prop := InfiniteWord.IsRecurrentOneSided u
theorem isRecurrentInfWord_def (u : ℕ → A) :
    IsRecurrentInfWord u = InfiniteWord.IsRecurrentOneSided u := rfl
@[simp, grind =] theorem isRecurrentInfWord_iff {u : ℕ → A} :
    IsRecurrentInfWord u ↔ InfiniteWord.IsRecurrentOneSided u := Iff.rfl
/-- Recurrence in terms of infinite occurrence position sets. -/
theorem isRecurrentInfWord_iff_infinite {u : ℕ → A} : IsRecurrentInfWord u ↔
    ∀ w ∈ InfiniteWord.oneSidedWordFactors u,
      Set.Infinite {i : ℕ | InfiniteWord.infSlice u i w.length = w} :=
  InfiniteWord.isRecurrentOneSided_iff_infinite
/-- A one-sided infinite word `u : ℕ → A` is uniformly recurrent if every factor occurs within
every window of some bounded length. -/
def IsUniformlyRecurrentInfWord (u : ℕ → A) : Prop := InfiniteWord.IsUniformlyRecurrentOneSided u
theorem isUniformlyRecurrentInfWord_def (u : ℕ → A) :
    IsUniformlyRecurrentInfWord u = InfiniteWord.IsUniformlyRecurrentOneSided u := rfl
@[simp, grind =] theorem isUniformlyRecurrentInfWord_iff {u : ℕ → A} :
    IsUniformlyRecurrentInfWord u ↔ InfiniteWord.IsUniformlyRecurrentOneSided u := Iff.rfl
/-- Every uniformly recurrent infinite word is recurrent. -/
theorem IsUniformlyRecurrentInfWord.isRecurrentInfWord {u : ℕ → A}
    (hu : IsUniformlyRecurrentInfWord u) : IsRecurrentInfWord u :=
  InfiniteWord.IsUniformlyRecurrentOneSided.isRecurrentOneSided hu
/-- The factorial language `L(u)` of all finite factors of a one-sided infinite word `u`. -/
def wordLanguage (u : ℕ → A) : Language A where
  carrier := InfiniteWord.oneSidedWordFactors u
  factor_closed x v y h := by
    obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.1 h
    rw [List.length_append, List.length_append, Nat.add_assoc, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_add, List.append_assoc] at hi
    obtain ⟨_, hvy⟩ := List.append_inj hi (by simp); obtain ⟨hv, _⟩ := List.append_inj hvy (by simp)
    exact ⟨i + x.length, hv⟩
theorem wordLanguage_def (u : ℕ → A) :
    (wordLanguage u : Set (List A)) = InfiniteWord.oneSidedWordFactors u := rfl
@[simp, grind =] theorem mem_wordLanguage_iff {u : ℕ → A} {w : List A} :
    w ∈ wordLanguage u ↔ ∃ i : ℕ, InfiniteWord.infSlice u i w.length = w := Iff.rfl
theorem nil_mem_wordLanguage (u : ℕ → A) : [] ∈ wordLanguage u := ⟨0, rfl⟩
/-- The language of any one-sided infinite word is right extendable. -/
theorem wordLanguage_isRightExtendable (u : ℕ → A) : (wordLanguage u).IsRightExtendable :=
  fun w ⟨i, hi⟩ ↦ ⟨u (i + w.length), ⟨i, by
    rw [List.length_append, List.length_singleton, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_one, hi]⟩⟩
/-- The language of a recurrent one-sided infinite word is extendable. -/
theorem wordLanguage_isExtendable_of_isRecurrent {u : ℕ → A} (hu : IsRecurrentInfWord u) :
    (wordLanguage u).IsExtendable := by
  refine ⟨fun w hw ↦ ?_, wordLanguage_isRightExtendable u⟩
  obtain ⟨i, hi1, hi⟩ := hu w hw 1; refine ⟨u (i - 1), ⟨i - 1, ?_⟩⟩
  rw [show ([u (i - 1)] ++ w).length = 1 + w.length from by
    rw [List.length_append, List.length_singleton], InfiniteWord.infSlice_add,
    InfiniteWord.infSlice_one, show i - 1 + 1 = i by omega, hi, List.singleton_append]
/-- The factor complexity function `p_u(n)` of a one-sided infinite word `u : ℕ → A`. -/
noncomputable def wordComplexity (u : ℕ → A) (n : ℕ) : ℕ := InfiniteWord.oneSidedComplexity u n
theorem wordComplexity_def (u : ℕ → A) (n : ℕ) :
    wordComplexity u n = InfiniteWord.oneSidedComplexity u n := rfl
@[simp, grind =] theorem wordComplexity_apply (u : ℕ → A) (n : ℕ) :
    wordComplexity u n = InfiniteWord.oneSidedComplexity u n := rfl
/-- `wordComplexity u n` equals `factorComplexity (wordLanguage u) n`. -/
theorem wordComplexity_eq_factorComplexity (u : ℕ → A) (n : ℕ) :
    wordComplexity u n = factorComplexity (wordLanguage u) n := by
  rw [wordComplexity_def, InfiniteWord.oneSidedComplexity_def, factorComplexity_def]
  congr 1; ext w; simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff,
    mem_languageOfLength_iff, mem_wordLanguage_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, by rw [← hi, InfiniteWord.length_infSlice]⟩,
    by rw [← hi, InfiniteWord.length_infSlice]⟩, fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩⟩
/-- The factorial language of all finite factors of a bi-infinite word `u : ℤ → A`. -/
def biWordLanguage (u : ℤ → A) : Language A where
  carrier := InfiniteWord.biLanguage u
  factor_closed x v y h := by
    obtain ⟨i, hi⟩ := InfiniteWord.mem_biLanguage_iff.1 h
    rw [List.length_append, List.length_append, Nat.add_assoc, InfiniteWord.biSlice_add,
      InfiniteWord.biSlice_add, List.append_assoc] at hi
    obtain ⟨_, hvy⟩ := List.append_inj hi (by simp); obtain ⟨hv, _⟩ := List.append_inj hvy (by simp)
    exact ⟨i + (x.length : ℤ), hv⟩
theorem biWordLanguage_def (u : ℤ → A) :
    (biWordLanguage u : Set (List A)) = InfiniteWord.biLanguage u := rfl
@[simp, grind =] theorem mem_biWordLanguage_iff {u : ℤ → A} {w : List A} :
    w ∈ biWordLanguage u ↔ ∃ i : ℤ, InfiniteWord.biSlice u i w.length = w := Iff.rfl
theorem nil_mem_biWordLanguage (u : ℤ → A) : [] ∈ biWordLanguage u := ⟨0, rfl⟩
/-- The language of any bi-infinite word is extendable. -/
theorem biWordLanguage_isExtendable (u : ℤ → A) : (biWordLanguage u).IsExtendable := by
  refine ⟨fun w ⟨i, hi⟩ ↦ ⟨u (i - 1), ⟨i - 1, ?_⟩⟩,
    fun w ⟨i, hi⟩ ↦ ⟨u (i + (w.length : ℤ)), ⟨i, ?_⟩⟩⟩
  · rw [show ([u (i - 1)] ++ w).length = 1 + w.length from by
      rw [List.length_append, List.length_singleton], InfiniteWord.biSlice_add,
      InfiniteWord.biSlice_one, Nat.cast_one, sub_add_cancel, hi, List.singleton_append]
  · rw [List.length_append, List.length_singleton, InfiniteWord.biSlice_add,
      InfiniteWord.biSlice_one, hi]
/-- The factor complexity of `biWordLanguage u` equals `InfiniteWord.biComplexity u`. -/
theorem factorComplexity_biWordLanguage_eq (u : ℤ → A) (n : ℕ) :
    factorComplexity (biWordLanguage u) n = InfiniteWord.biComplexity u n := by
  rw [factorComplexity_def, InfiniteWord.biComplexity_def]; congr 1; ext w
  simp only [mem_languageOfLength_iff, mem_biWordLanguage_iff,
    InfiniteWord.mem_biLanguageOfLength_iff]
  exact ⟨fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩, fun ⟨i, hi⟩ ↦
    ⟨⟨i, by rw [← hi, InfiniteWord.length_biSlice]⟩, by rw [← hi, InfiniteWord.length_biSlice]⟩⟩
/-- The factor complexity of `biWordLanguage u` equals the subshift complexity of
`Subshift.hull {u}`. -/
theorem factorComplexity_biWordLanguage_eq_hull [TopologicalSpace A] [DiscreteTopology A]
    (u : ℤ → A) (n : ℕ) : factorComplexity (biWordLanguage u) n =
      (SymbolicDynamics.FullShift.Subshift.hull ({u} : Set (ℤ → A))).biComplexity n := by
  rw [factorComplexity_biWordLanguage_eq,
    SymbolicDynamics.FullShift.Subshift.biComplexity_hull_singleton]
/-- Extension of a substitution `σ : A → List A` to finite words by concatenation. -/
def substWord (σ : A → List A) (w : List A) : List A := w.flatMap σ
theorem substWord_def (σ : A → List A) (w : List A) : substWord σ w = w.flatMap σ := rfl
@[simp, grind =] theorem substWord_apply (σ : A → List A) (w : List A) :
    substWord σ w = w.flatMap σ := rfl
theorem substWord_nil (σ : A → List A) : substWord σ [] = [] := rfl
theorem substWord_singleton (σ : A → List A) (a : A) : substWord σ [a] = σ a :=
  List.flatMap_singleton _ _
/-- Substitutions distribute over word concatenation. -/
theorem substWord_append (σ : A → List A) (v w : List A) :
    substWord σ (v ++ w) = substWord σ v ++ substWord σ w := List.flatMap_append
/-- Relation `u = σ(v)` asserting that `u : ℕ → A` is the infinite concatenation of
`σ (v 0), σ (v 1), ...`. -/
def SubstInfWord (σ : A → List A) (v u : ℕ → A) : Prop :=
  InfiniteWord.ConcatStreamsTo (fun k ↦ σ (v k)) u
theorem substInfWord_def (σ : A → List A) (v u : ℕ → A) :
    SubstInfWord σ v u = InfiniteWord.ConcatStreamsTo (fun k ↦ σ (v k)) u := rfl
@[simp, grind =] theorem substInfWord_iff {σ : A → List A} {v u : ℕ → A} :
    SubstInfWord σ v u ↔ InfiniteWord.ConcatStreamsTo (fun k ↦ σ (v k)) u := Iff.rfl
/-- An infinite word `u : ℕ → A` is `S`-adic over a finite set `S` of substitutions if there
exist infinite words `seq m` and substitutions `σ m ∈ S` with `seq 0 = u` and
`seq m = (σ m)(seq (m + 1))` for all `m`. -/
def IsSAdic (S : Set (A → List A)) (u : ℕ → A) : Prop :=
  S.Finite ∧ ∃ (seq : ℕ → ℕ → A) (σ : ℕ → A → List A),
    (∀ m : ℕ, σ m ∈ S) ∧ seq 0 = u ∧ ∀ m : ℕ, SubstInfWord (σ m) (seq (m + 1)) (seq m)
theorem isSAdic_def (S : Set (A → List A)) (u : ℕ → A) :
    IsSAdic S u = (S.Finite ∧ ∃ (seq : ℕ → ℕ → A) (σ : ℕ → A → List A),
      (∀ m : ℕ, σ m ∈ S) ∧ seq 0 = u ∧ ∀ m : ℕ, SubstInfWord (σ m) (seq (m + 1)) (seq m)) := rfl
@[simp, grind =] theorem isSAdic_iff {S : Set (A → List A)} {u : ℕ → A} :
    IsSAdic S u ↔ S.Finite ∧ ∃ (seq : ℕ → ℕ → A) (σ : ℕ → A → List A),
      (∀ m : ℕ, σ m ∈ S) ∧ seq 0 = u ∧ ∀ m : ℕ, SubstInfWord (σ m) (seq (m + 1)) (seq m) := Iff.rfl

end InfiniteWords

/-! ### 4. Extension Sets, Bispecial Factors, and Multiplicity -/

section Extensions
variable {A : Type*}

/-- The left extension set `E⁻(w) = {a ∈ A | [a] ++ w ∈ L}` of `w` in `L`. -/
def leftExtensions (L : Language A) (w : List A) : Set A := {a : A | [a] ++ w ∈ L}
theorem leftExtensions_def (L : Language A) (w : List A) :
    leftExtensions L w = {a : A | [a] ++ w ∈ L} := rfl
@[simp, grind =] theorem mem_leftExtensions_iff {L : Language A} {w : List A} {a : A} :
    a ∈ leftExtensions L w ↔ [a] ++ w ∈ L := Iff.rfl
/-- The right extension set `E⁺(w) = {b ∈ A | w ++ [b] ∈ L}` of `w` in `L`. -/
def rightExtensions (L : Language A) (w : List A) : Set A := {b : A | w ++ [b] ∈ L}
theorem rightExtensions_def (L : Language A) (w : List A) :
    rightExtensions L w = {b : A | w ++ [b] ∈ L} := rfl
@[simp, grind =] theorem mem_rightExtensions_iff {L : Language A} {w : List A} {b : A} :
    b ∈ rightExtensions L w ↔ w ++ [b] ∈ L := Iff.rfl
/-- The two-sided extension set `E(w) = {(a, b) ∈ A × A | [a] ++ w ++ [b] ∈ L}` of `w` in `L`. -/
def biExtensions (L : Language A) (w : List A) : Set (A × A) :=
  {p : A × A | [p.1] ++ w ++ [p.2] ∈ L}
theorem biExtensions_def (L : Language A) (w : List A) :
    biExtensions L w = {p : A × A | [p.1] ++ w ++ [p.2] ∈ L} := rfl
@[simp, grind =] theorem mem_biExtensions_iff {L : Language A} {w : List A} {p : A × A} :
    p ∈ biExtensions L w ↔ [p.1] ++ w ++ [p.2] ∈ L := Iff.rfl
/-- Every two-sided extension `(a, b) ∈ biExtensions L w` projects to left and right
extensions. -/
theorem biExtensions_subset_prod (L : Language A) (w : List A) :
    biExtensions L w ⊆ leftExtensions L w ×ˢ rightExtensions L w := by
  rintro ⟨a, b⟩ hab; rw [mem_biExtensions_iff] at hab
  exact ⟨L.append_right_mem hab,
    L.append_left_mem (u := [a]) (by simpa only [List.append_assoc] using hab)⟩
/-- Over a finite alphabet, `|E(w)| ≤ |E⁻(w)| * |E⁺(w)|`. -/
theorem ncard_biExtensions_le_mul [Finite A] (L : Language A) (w : List A) :
    (biExtensions L w).ncard ≤ (leftExtensions L w).ncard * (rightExtensions L w).ncard :=
  (Set.ncard_le_ncard (biExtensions_subset_prod L w) (Set.toFinite _)).trans_eq Set.ncard_prod
/-- If `leftExtensions L w = ∅`, then `biExtensions L w = ∅`. -/
theorem biExtensions_eq_empty_of_left_empty (L : Language A) (w : List A)
    (h : leftExtensions L w = ∅) : biExtensions L w = ∅ := by
  ext ⟨a, b⟩; simp only [Set.mem_empty_iff_false, iff_false]
  intro hab; have ha := (biExtensions_subset_prod L w hab).1; rw [h] at ha; exact ha
/-- If `rightExtensions L w = ∅`, then `biExtensions L w = ∅`. -/
theorem biExtensions_eq_empty_of_right_empty (L : Language A) (w : List A)
    (h : rightExtensions L w = ∅) : biExtensions L w = ∅ := by
  ext ⟨a, b⟩; simp only [Set.mem_empty_iff_false, iff_false]
  intro hab; have hb := (biExtensions_subset_prod L w hab).2; rw [h] at hb; exact hb
/-- A word `w` is left special in `L` if `|E⁻(w)| ≥ 2`. -/
def Language.IsLeftSpecial (L : Language A) (w : List A) : Prop :=
  2 ≤ (leftExtensions L w).ncard
theorem Language.isLeftSpecial_def (L : Language A) (w : List A) :
    L.IsLeftSpecial w = (2 ≤ (leftExtensions L w).ncard) := rfl
@[simp, grind =] theorem Language.isLeftSpecial_iff {L : Language A} {w : List A} :
    L.IsLeftSpecial w ↔ 2 ≤ (leftExtensions L w).ncard := Iff.rfl
/-- A word `w` is right special in `L` if `|E⁺(w)| ≥ 2`. -/
def Language.IsRightSpecial (L : Language A) (w : List A) : Prop :=
  2 ≤ (rightExtensions L w).ncard
theorem Language.isRightSpecial_def (L : Language A) (w : List A) :
    L.IsRightSpecial w = (2 ≤ (rightExtensions L w).ncard) := rfl
@[simp, grind =] theorem Language.isRightSpecial_iff {L : Language A} {w : List A} :
    L.IsRightSpecial w ↔ 2 ≤ (rightExtensions L w).ncard := Iff.rfl
/-- A word `w` is bispecial in `L` if it is both left special and right special. -/
def Language.IsBispecial (L : Language A) (w : List A) : Prop :=
  L.IsLeftSpecial w ∧ L.IsRightSpecial w
theorem Language.isBispecial_def (L : Language A) (w : List A) :
    L.IsBispecial w = (L.IsLeftSpecial w ∧ L.IsRightSpecial w) := rfl
@[simp, grind =] theorem Language.isBispecial_iff {L : Language A} {w : List A} :
    L.IsBispecial w ↔ L.IsLeftSpecial w ∧ L.IsRightSpecial w := Iff.rfl
/-- The Cassaigne–Nicolas multiplicity `m(w) = |E(w)| - |E⁻(w)| - |E⁺(w)| + 1` of `w` in `L`. -/
noncomputable def multiplicity (L : Language A) (w : List A) : ℤ :=
  ((biExtensions L w).ncard : ℤ) - ((leftExtensions L w).ncard : ℤ) -
    ((rightExtensions L w).ncard : ℤ) + 1
theorem multiplicity_def (L : Language A) (w : List A) :
    multiplicity L w = ((biExtensions L w).ncard : ℤ) - ((leftExtensions L w).ncard : ℤ) -
      ((rightExtensions L w).ncard : ℤ) + 1 := rfl
@[simp, grind =] theorem multiplicity_apply (L : Language A) (w : List A) :
    multiplicity L w = ((biExtensions L w).ncard : ℤ) - ((leftExtensions L w).ncard : ℤ) -
      ((rightExtensions L w).ncard : ℤ) + 1 := rfl
/-- A word `w` is neutral in `L` if its multiplicity `m(w)` vanishes. -/
def Language.IsNeutral (L : Language A) (w : List A) : Prop := multiplicity L w = 0
theorem Language.isNeutral_def (L : Language A) (w : List A) :
    L.IsNeutral w = (multiplicity L w = 0) := rfl
@[simp, grind =] theorem Language.isNeutral_iff {L : Language A} {w : List A} :
    L.IsNeutral w ↔ multiplicity L w = 0 := Iff.rfl

private lemma multiplicity_nonpos_of_left_lt [Finite A] {L : Language A} {w : List A}
    (hl : (leftExtensions L w).ncard < 2)
    (hne : (leftExtensions L w).Nonempty ∨ (rightExtensions L w).Nonempty) :
    multiplicity L w ≤ 0 := by
  have hmul := ncard_biExtensions_le_mul L w; rw [multiplicity_def]
  rcases (by omega : (leftExtensions L w).ncard = 0 ∨ (leftExtensions L w).ncard = 1) with h0 | h1
  · have hle : leftExtensions L w = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
    have hb0 : (biExtensions L w).ncard = 0 := by
      rw [biExtensions_eq_empty_of_left_empty L w hle, Set.ncard_empty]
    have hrpos : 1 ≤ (rightExtensions L w).ncard :=
      hne.elim (fun h ↦ False.elim (Set.not_nonempty_empty (hle ▸ h))) Set.Nonempty.ncard_pos
    omega
  · rw [h1, one_mul] at hmul; omega

/-- Any non-bispecial word admitting at least one left or right extension satisfies
`multiplicity L w ≤ 0`. -/
theorem multiplicity_nonpos_of_not_isBispecial [Finite A] {L : Language A} {w : List A}
    (hnot : ¬ L.IsBispecial w)
    (hne : (leftExtensions L w).Nonempty ∨ (rightExtensions L w).Nonempty) :
    multiplicity L w ≤ 0 := by
  rw [Language.isBispecial_iff, Language.isLeftSpecial_iff, Language.isRightSpecial_iff,
    not_and_or, not_le, not_le] at hnot
  rcases hnot with hl | hr
  · exact multiplicity_nonpos_of_left_lt hl hne
  · have hmul := ncard_biExtensions_le_mul L w; rw [multiplicity_def]
    rcases (by omega : (rightExtensions L w).ncard = 0 ∨ (rightExtensions L w).ncard = 1) with
      h0 | h1
    · have hre : rightExtensions L w = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
      have hb0 : (biExtensions L w).ncard = 0 := by
        rw [biExtensions_eq_empty_of_right_empty L w hre, Set.ncard_empty]
      have hlpos : 1 ≤ (leftExtensions L w).ncard :=
        hne.elim Set.Nonempty.ncard_pos (fun h ↦ False.elim (Set.not_nonempty_empty (hre ▸ h)))
      omega
    · rw [h1, mul_one] at hmul; omega

/-- In an extendable language `L`, every non-bispecial word `w ∈ L` is neutral
(`multiplicity L w = 0`). -/
theorem multiplicity_eq_zero_of_not_isBispecial [Finite A] {L : Language A}
    (hext : L.IsExtendable) {w : List A} (hw : w ∈ L) (hnot : ¬ L.IsBispecial w) :
    multiplicity L w = 0 := by
  rw [Language.isBispecial_iff, Language.isLeftSpecial_iff, Language.isRightSpecial_iff,
    not_and_or, not_le, not_le] at hnot
  rw [multiplicity_def]
  rcases hnot with hl | hr
  · obtain ⟨a₀, ha₀⟩ := hext.1 w hw
    have hl1 : (leftExtensions L w).ncard = 1 := by
      have := (show (leftExtensions L w).Nonempty from ⟨a₀, ha₀⟩).ncard_pos; omega
    obtain ⟨a, ha⟩ := (Set.ncard_eq_one (s := leftExtensions L w)).1 hl1
    have hbi : biExtensions L w = (fun b : A ↦ (a, b)) '' rightExtensions L w := by
      ext ⟨x, b⟩; simp only [mem_biExtensions_iff, Set.mem_image, mem_rightExtensions_iff,
        Prod.mk.injEq]
      refine ⟨fun hxb ↦ ?_, fun ⟨b', hb', hxeq, hbeq⟩ ↦ ?_⟩
      · have hx : x ∈ leftExtensions L w := L.append_right_mem hxb
        rw [ha, Set.mem_singleton_iff] at hx
        exact ⟨b, L.append_left_mem (u := [x]) (by simpa only [List.append_assoc] using hxb),
          hx.symm, rfl⟩
      · subst hxeq hbeq; obtain ⟨x, hx⟩ := hext.1 (w ++ [b']) hb'
        have hx' : x ∈ leftExtensions L w :=
          L.append_right_mem (v := [b']) (by simpa only [List.append_assoc] using hx)
        rw [ha, Set.mem_singleton_iff] at hx'; subst hx'; simpa only [List.append_assoc] using hx
    rw [(congrArg Set.ncard hbi).trans
      (Set.ncard_image_of_injective _ fun b₁ b₂ h ↦ (Prod.mk.inj h).2)]; omega
  · obtain ⟨b₀, hb₀⟩ := hext.2 w hw
    have hr1 : (rightExtensions L w).ncard = 1 := by
      have := (show (rightExtensions L w).Nonempty from ⟨b₀, hb₀⟩).ncard_pos; omega
    obtain ⟨b, hb⟩ := (Set.ncard_eq_one (s := rightExtensions L w)).1 hr1
    have hbi : biExtensions L w = (fun a : A ↦ (a, b)) '' leftExtensions L w := by
      ext ⟨a, y⟩; simp only [mem_biExtensions_iff, Set.mem_image, mem_leftExtensions_iff,
        Prod.mk.injEq]
      refine ⟨fun hay ↦ ?_, fun ⟨a', ha', haeq, hyeq⟩ ↦ ?_⟩
      · have hy : y ∈ rightExtensions L w :=
          L.append_left_mem (u := [a]) (by simpa only [List.append_assoc] using hay)
        rw [hb, Set.mem_singleton_iff] at hy
        exact ⟨a, L.append_right_mem hay, rfl, hy.symm⟩
      · subst haeq hyeq; obtain ⟨y, hy⟩ := hext.2 ([a'] ++ w) ha'
        have hy' : y ∈ rightExtensions L w :=
          L.append_left_mem (u := [a']) (by simpa only [List.append_assoc] using hy)
        rw [hb, Set.mem_singleton_iff] at hy'; subst hy'; exact hy
    rw [(congrArg Set.ncard hbi).trans
      (Set.ncard_image_of_injective _ fun a₁ a₂ h ↦ (Prod.mk.inj h).1)]; omega

end Extensions

/-! ### 5. Cassaigne–Nicolas First and Second Difference Formulas -/

section CassaigneNicolas
variable {A : Type*}

private lemma sum_ncard_toFinset [Fintype A] [DecidableEq A] {β : Type*} [Finite β]
    (L : Language A) (n : ℕ) (f : List A → Set β) :
    ∑ w ∈ languageFinset L n, (f w).ncard =
      ((languageFinset L n).sigma fun w ↦ (Set.toFinite (f w)).toFinset).card := by
  rw [Finset.card_sigma]
  exact Finset.sum_congr rfl fun w _ ↦ Set.ncard_eq_toFinset_card (f w) (Set.toFinite _)

private lemma factorComplexity_succ_eq_sum_left [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    factorComplexity L (n + 1) = ∑ w ∈ languageFinset L n, (leftExtensions L w).ncard := by
  rw [factorComplexity_eq_card_languageFinset, sum_ncard_toFinset]
  symm; refine Finset.card_bij (fun p _ ↦ [p.2] ++ p.1) ?_ ?_ ?_
  · rintro ⟨w, a⟩ hp; simp only [Finset.mem_sigma, mem_languageFinset_iff,
      Set.Finite.mem_toFinset, mem_leftExtensions_iff] at hp ⊢
    exact ⟨hp.2, by rw [List.length_append, List.length_singleton, hp.1.2, Nat.add_comm]⟩
  · rintro ⟨w₁, a₁⟩ _ ⟨w₂, a₂⟩ _ h
    simp only [List.singleton_append, List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · intro u hu; rw [mem_languageFinset_iff] at hu; rcases hu with ⟨huL, hulen⟩
    cases u with
    | nil => simp at hulen
    | cons a w =>
      exact ⟨⟨w, a⟩, Finset.mem_sigma.2 ⟨mem_languageFinset_iff.2
        ⟨L.append_left_mem (u := [a]) huL, by simpa using hulen⟩,
        (Set.Finite.mem_toFinset _).2 (mem_leftExtensions_iff.2 huL)⟩, rfl⟩

private lemma factorComplexity_succ_eq_sum_right [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    factorComplexity L (n + 1) = ∑ w ∈ languageFinset L n, (rightExtensions L w).ncard := by
  rw [factorComplexity_eq_card_languageFinset, sum_ncard_toFinset]
  symm; refine Finset.card_bij (fun p _ ↦ p.1 ++ [p.2]) ?_ ?_ ?_
  · rintro ⟨w, b⟩ hp; simp only [Finset.mem_sigma, mem_languageFinset_iff,
      Set.Finite.mem_toFinset, mem_rightExtensions_iff] at hp ⊢
    exact ⟨hp.2, by rw [List.length_append, List.length_singleton, hp.1.2]⟩
  · rintro ⟨w₁, b₁⟩ _ ⟨w₂, b₂⟩ _ h
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    rcases hrev with ⟨rfl, hw⟩; obtain rfl : w₁ = w₂ := by simpa using congrArg List.reverse hw
    rfl
  · intro u hu; rw [mem_languageFinset_iff] at hu; rcases hu with ⟨huL, hulen⟩
    have hrevlen : u.reverse.length = n + 1 := by rw [List.length_reverse, hulen]
    cases hrev : u.reverse with
    | nil => rw [hrev, List.length_nil] at hrevlen; omega
    | cons b r =>
      have hu_eq : u = r.reverse ++ [b] := by
        simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hrev
      rw [hu_eq] at huL
      exact ⟨⟨r.reverse, b⟩, Finset.mem_sigma.2 ⟨mem_languageFinset_iff.2
        ⟨L.append_right_mem huL, by simpa [hrev] using hrevlen⟩,
        (Set.Finite.mem_toFinset _).2 (mem_rightExtensions_iff.2 huL)⟩, hu_eq.symm⟩

private lemma factorComplexity_add_two_eq_sum_bi [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    factorComplexity L (n + 2) = ∑ w ∈ languageFinset L n, (biExtensions L w).ncard := by
  rw [factorComplexity_eq_card_languageFinset, sum_ncard_toFinset]
  symm; refine Finset.card_bij (fun p _ ↦ [p.2.1] ++ p.1 ++ [p.2.2]) ?_ ?_ ?_
  · rintro ⟨w, a, b⟩ hp; simp only [Finset.mem_sigma, mem_languageFinset_iff,
      Set.Finite.mem_toFinset, mem_biExtensions_iff] at hp ⊢
    exact ⟨hp.2, by rw [List.length_append, List.length_append, List.length_singleton,
      List.length_singleton, hp.1.2]; omega⟩
  · rintro ⟨w₁, a₁, b₁⟩ _ ⟨w₂, a₂, b₂⟩ _ h
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, hw⟩
    have hrev := congrArg List.reverse hw
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    rcases hrev with ⟨rfl, hw'⟩; obtain rfl : w₁ = w₂ := by simpa using congrArg List.reverse hw'
    rfl
  · intro u hu; rw [mem_languageFinset_iff] at hu; rcases hu with ⟨huL, hulen⟩
    cases u with
    | nil => simp at hulen
    | cons a u' =>
      have hrevlen : u'.reverse.length = n + 1 := by
        rw [List.length_reverse]; simp only [List.length_cons, Nat.add_right_cancel_iff] at hulen
        exact hulen
      cases hrev : u'.reverse with
      | nil => rw [hrev, List.length_nil] at hrevlen; omega
      | cons b r =>
        have hu_eq : a :: u' = [a] ++ r.reverse ++ [b] := by
          have h1 : u' = r.reverse ++ [b] := by
            simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hrev
          rw [h1, List.singleton_append, List.cons_append]
        rw [hu_eq] at huL
        exact ⟨⟨r.reverse, a, b⟩, Finset.mem_sigma.2 ⟨mem_languageFinset_iff.2
          ⟨L.factor_closed huL, by simpa [hrev] using hrevlen⟩,
          (Set.Finite.mem_toFinset _).2 (mem_biExtensions_iff.2 huL)⟩, hu_eq.symm⟩

private lemma card_languageFinset_eq_sum_one [Fintype A] [DecidableEq A] (L : Language A)
    (n : ℕ) : (factorComplexity L n : ℤ) = ∑ _w ∈ languageFinset L n, (1 : ℤ) := by
  rw [factorComplexity_eq_card_languageFinset, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Cassaigne–Nicolas left-extension first difference formula:
`p_L(n + 1) - p_L(n) = ∑ w ∈ L_n, (|E⁻(w)| - 1)`. -/
theorem factorComplexity_succ_sub_eq_left [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) =
      ∑ w ∈ languageFinset L n, (((leftExtensions L w).ncard : ℤ) - 1) := by
  rw [show (factorComplexity L (n + 1) : ℤ) = ∑ w ∈ languageFinset L n,
    ((leftExtensions L w).ncard : ℤ) from by exact_mod_cast factorComplexity_succ_eq_sum_left L n,
    card_languageFinset_eq_sum_one L n, Finset.sum_sub_distrib]

/-- Cassaigne–Nicolas right-extension first difference formula:
`p_L(n + 1) - p_L(n) = ∑ w ∈ L_n, (|E⁺(w)| - 1)`. -/
theorem factorComplexity_succ_sub_eq_right [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) =
      ∑ w ∈ languageFinset L n, (((rightExtensions L w).ncard : ℤ) - 1) := by
  rw [show (factorComplexity L (n + 1) : ℤ) = ∑ w ∈ languageFinset L n,
    ((rightExtensions L w).ncard : ℤ) from by exact_mod_cast factorComplexity_succ_eq_sum_right L n,
    card_languageFinset_eq_sum_one L n, Finset.sum_sub_distrib]

/-- Cassaigne–Nicolas second difference formula:
`p_L(n + 2) - 2 p_L(n + 1) + p_L(n) = ∑ w ∈ L_n, m(w)`. -/
theorem factorComplexity_second_diff_eq [Fintype A] [DecidableEq A]
    (L : Language A) (n : ℕ) :
    (factorComplexity L (n + 2) : ℤ) - 2 * (factorComplexity L (n + 1) : ℤ) +
        (factorComplexity L n : ℤ) =
      ∑ w ∈ languageFinset L n, multiplicity L w := by
  rw [show (factorComplexity L (n + 2) : ℤ) - 2 * (factorComplexity L (n + 1) : ℤ) +
      (factorComplexity L n : ℤ) = (factorComplexity L (n + 2) : ℤ) -
        ((factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ)) -
        (factorComplexity L (n + 1) : ℤ) by ring,
    show (factorComplexity L (n + 2) : ℤ) = ∑ w ∈ languageFinset L n,
      ((biExtensions L w).ncard : ℤ) from by exact_mod_cast factorComplexity_add_two_eq_sum_bi L n,
    factorComplexity_succ_sub_eq_left L n,
    show (factorComplexity L (n + 1) : ℤ) = ∑ w ∈ languageFinset L n,
      ((rightExtensions L w).ncard : ℤ) from
      by exact_mod_cast factorComplexity_succ_eq_sum_right L n,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [multiplicity_apply]; ring

/-- The set of words in `L` of length strictly less than `n`. -/
def languageBelow (L : Language A) (n : ℕ) : Set (List A) := {w ∈ L | w.length < n}
theorem languageBelow_def (L : Language A) (n : ℕ) :
    languageBelow L n = {w ∈ L | w.length < n} := rfl
@[simp, grind =] theorem mem_languageBelow_iff {L : Language A} {n : ℕ} {w : List A} :
    w ∈ languageBelow L n ↔ w ∈ L ∧ w.length < n := Iff.rfl
/-- The finset of words in `L` of length strictly less than `n`. -/
noncomputable def languageFinsetBelow [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    Finset (List A) := (Finset.range n).biUnion (languageFinset L)
theorem languageFinsetBelow_def [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    languageFinsetBelow L n = (Finset.range n).biUnion (languageFinset L) := rfl
@[simp, grind =] theorem mem_languageFinsetBelow_iff [Fintype A] [DecidableEq A]
    {L : Language A} {n : ℕ} {w : List A} :
    w ∈ languageFinsetBelow L n ↔ w ∈ L ∧ w.length < n := by
  simp only [languageFinsetBelow, Finset.mem_biUnion, Finset.mem_range, mem_languageFinset_iff]
  exact ⟨fun ⟨k, hk, hw, hlen⟩ ↦ ⟨hw, hlen ▸ hk⟩, fun ⟨hw, hlt⟩ ↦ ⟨w.length, hlt, hw, rfl⟩⟩
/-- For `n ≥ 1`, membership in `languageFinsetBelow L n` equals `w ∈ L ∧ w.length ≤ n - 1`. -/
theorem mem_languageFinsetBelow_iff_le [Fintype A] [DecidableEq A] {L : Language A} {n : ℕ}
    (hn : 1 ≤ n) {w : List A} : w ∈ languageFinsetBelow L n ↔ w ∈ L ∧ w.length ≤ n - 1 := by
  rw [mem_languageFinsetBelow_iff]
  exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, by omega⟩, fun ⟨hw, h⟩ ↦ ⟨hw, by omega⟩⟩
@[simp] theorem languageFinsetBelow_zero [Fintype A] [DecidableEq A] (L : Language A) :
    languageFinsetBelow L 0 = ∅ := by simp [languageFinsetBelow]
private lemma languageFinsetBelow_succ [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    languageFinsetBelow L (n + 1) = languageFinsetBelow L n ∪ languageFinset L n := by
  ext w; simp only [mem_languageFinsetBelow_iff, Finset.mem_union, mem_languageFinset_iff]
  exact ⟨fun ⟨hw, h⟩ ↦ by rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h <;> simp [hw, h],
    fun h ↦ by rcases h with ⟨hw, h⟩ | ⟨hw, h⟩ <;> exact ⟨hw, by omega⟩⟩
private lemma disjoint_languageFinsetBelow [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    Disjoint (languageFinsetBelow L n) (languageFinset L n) :=
  Finset.disjoint_left.2 fun w hw₁ hw₂ ↦ by
    rw [mem_languageFinsetBelow_iff] at hw₁; rw [mem_languageFinset_iff] at hw₂; omega
/-- The finset of bispecial words in `L` of length strictly less than `n`. -/
noncomputable def bispecialFinsetBelow [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    Finset (List A) :=
  @Finset.filter (List A) (L.IsBispecial ·) (Classical.decPred _) (languageFinsetBelow L n)
theorem bispecialFinsetBelow_def [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ) :
    bispecialFinsetBelow L n = @Finset.filter (List A) (L.IsBispecial ·) (Classical.decPred _)
      (languageFinsetBelow L n) := rfl
@[simp, grind =] theorem mem_bispecialFinsetBelow_iff [Fintype A] [DecidableEq A]
    {L : Language A} {n : ℕ} {w : List A} :
    w ∈ bispecialFinsetBelow L n ↔ w ∈ L ∧ w.length < n ∧ L.IsBispecial w := by
  rw [bispecialFinsetBelow, @Finset.mem_filter (List A) (L.IsBispecial ·) (Classical.decPred _),
    mem_languageFinsetBelow_iff, and_assoc]
@[simp] theorem bispecialFinsetBelow_zero [Fintype A] [DecidableEq A] (L : Language A) :
    bispecialFinsetBelow L 0 = ∅ := by ext w; simp
/-- When `L.IsBispecial` is decidable, `bispecialFinsetBelow L n` equals
`(languageFinsetBelow L n).filter (L.IsBispecial ·)`. -/
theorem bispecialFinsetBelow_eq_filter [Fintype A] [DecidableEq A] (L : Language A) (n : ℕ)
    [DecidablePred (L.IsBispecial ·)] :
    bispecialFinsetBelow L n = (languageFinsetBelow L n).filter (L.IsBispecial ·) := by
  ext w; simp [and_assoc]

/-- Telescoped first difference of factor complexity in terms of multiplicities:
`p_L(n + 1) - p_L(n) = p_L(1) - 1 + ∑_{w ∈ L, |w| < n} m(w)` for any language `L` with `[] ∈ L`.
-/
theorem factorComplexity_succ_sub_eq_sum_multiplicity [Fintype A] [DecidableEq A]
    {L : Language A} (h0 : [] ∈ L) (n : ℕ) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) =
      ((factorComplexity L 1 : ℤ) - 1) + ∑ w ∈ languageFinsetBelow L n, multiplicity L w := by
  induction n with
  | zero => rw [factorComplexity_zero_of_nil_mem h0]; simp
  | succ n ih =>
    rw [languageFinsetBelow_succ, Finset.sum_union (disjoint_languageFinsetBelow L n),
      ← add_assoc, ← ih, ← factorComplexity_second_diff_eq L n]; ring

/-- Bispecial upper bound on the first difference of factor complexity for `n ≥ 1` when every
word in `L` of length `≤ n - 1` admits at least one left or right extension. -/
theorem factorComplexity_succ_sub_le_bispecial [Fintype A] [DecidableEq A]
    {L : Language A} (h0 : [] ∈ L) {n : ℕ} (hn : 1 ≤ n)
    (hext : ∀ w ∈ L, w.length ≤ n - 1 →
      (leftExtensions L w).Nonempty ∨ (rightExtensions L w).Nonempty) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) ≤
      ((factorComplexity L 1 : ℤ) - 1) + ∑ w ∈ bispecialFinsetBelow L n, multiplicity L w := by
  classical
  rw [factorComplexity_succ_sub_eq_sum_multiplicity h0 n, bispecialFinsetBelow_eq_filter,
    ← Finset.sum_filter_add_sum_filter_not (languageFinsetBelow L n) (L.IsBispecial ·)]
  have hnonpos :
      ∑ w ∈ (languageFinsetBelow L n).filter (fun w ↦ ¬ L.IsBispecial w), multiplicity L w ≤ 0 :=
    Finset.sum_nonpos fun w hw ↦ by
      rw [Finset.mem_filter, mem_languageFinsetBelow_iff] at hw
      exact multiplicity_nonpos_of_not_isBispecial hw.2 (hext w hw.1.1 (by omega))
  linarith

/-- Filter-indexed variant of `factorComplexity_succ_sub_le_bispecial`. -/
theorem factorComplexity_succ_sub_le_bispecial_filter [Fintype A] [DecidableEq A]
    {L : Language A} (h0 : [] ∈ L) {n : ℕ} (hn : 1 ≤ n) [DecidablePred (L.IsBispecial ·)]
    (hext : ∀ w ∈ L, w.length ≤ n - 1 →
      (leftExtensions L w).Nonempty ∨ (rightExtensions L w).Nonempty) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) ≤
      ((factorComplexity L 1 : ℤ) - 1) +
        ∑ w ∈ (languageFinsetBelow L n).filter (L.IsBispecial ·), multiplicity L w := by
  rw [← bispecialFinsetBelow_eq_filter]; exact factorComplexity_succ_sub_le_bispecial h0 hn hext

/-- For any nonempty extendable language `L`, the first difference of factor complexity equals
`p_L(1) - 1` plus the sum of multiplicities over bispecial words of length `< n`. -/
theorem factorComplexity_succ_sub_eq_bispecial_of_extendable [Fintype A] [DecidableEq A]
    {L : Language A} (h0 : [] ∈ L) (hext : L.IsExtendable) (n : ℕ) :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) =
      ((factorComplexity L 1 : ℤ) - 1) + ∑ w ∈ bispecialFinsetBelow L n, multiplicity L w := by
  classical
  rw [factorComplexity_succ_sub_eq_sum_multiplicity h0 n, bispecialFinsetBelow_eq_filter,
    ← Finset.sum_filter_add_sum_filter_not (languageFinsetBelow L n) (L.IsBispecial ·)]
  have hzero :
      ∑ w ∈ (languageFinsetBelow L n).filter (fun w ↦ ¬ L.IsBispecial w), multiplicity L w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      rw [Finset.mem_filter, mem_languageFinsetBelow_iff] at hw
      exact multiplicity_eq_zero_of_not_isBispecial hext hw.1.1 hw.2
  rw [hzero, add_zero]

/-- Filter-indexed variant of `factorComplexity_succ_sub_eq_bispecial_of_extendable`. -/
theorem factorComplexity_succ_sub_eq_bispecial_of_extendable_filter [Fintype A] [DecidableEq A]
    {L : Language A} (h0 : [] ∈ L) (hext : L.IsExtendable) (n : ℕ)
    [DecidablePred (L.IsBispecial ·)] :
    (factorComplexity L (n + 1) : ℤ) - (factorComplexity L n : ℤ) =
      ((factorComplexity L 1 : ℤ) - 1) +
        ∑ w ∈ (languageFinsetBelow L n).filter (L.IsBispecial ·), multiplicity L w := by
  rw [← bispecialFinsetBelow_eq_filter]
  exact factorComplexity_succ_sub_eq_bispecial_of_extendable h0 hext n

/-! ### 6. Benchmark Witnesses and Source Discrepancy Counterexamples -/

section Witnesses

/-- The constant word `fun _ : ℕ ↦ (0 : Fin 3)` is uniformly recurrent. -/
theorem isUniformlyRecurrentInfWord_const_zero :
    IsUniformlyRecurrentInfWord (fun _ : ℕ ↦ (0 : Fin 3)) := fun w ⟨i, hi⟩ ↦
  ⟨w.length, fun j ↦ ⟨j, le_rfl, le_rfl,
    hi ▸ List.ext_getElem (by simp) fun k _ _ ↦ by simp⟩⟩

/-- Every word in `wordLanguage (fun _ : ℕ ↦ (0 : Fin 3))` has complexity `1`. -/
theorem wordComplexity_const_zero (n : ℕ) :
    wordComplexity (fun _ : ℕ ↦ (0 : Fin 3)) n = 1 := by
  rw [wordComplexity_def, InfiniteWord.oneSidedComplexity_def,
    show InfiniteWord.oneSidedLanguageOfLength (fun _ : ℕ ↦ (0 : Fin 3)) n =
      {List.replicate n (0 : Fin 3)} from Set.ext fun w ↦ by
      simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.ext_getElem (by simp) fun k _ _ ↦ by simp,
        fun hw ↦ ⟨0, hw ▸ List.ext_getElem (by simp) fun k _ _ ↦ by simp⟩⟩,
    Set.ncard_singleton]

/-- Counterexample showing that Equation `\ref{bi-complex}` of Corollary `cor:bi-complex` fails
for the empty language `∅ : Language (Fin 3)` (`0 ≠ -1`). -/
theorem counterexample_biComplex_empty (n : ℕ) :
    (factorComplexity (∅ : Language (Fin 3)) (n + 1) : ℤ) -
        (factorComplexity (∅ : Language (Fin 3)) n : ℤ) ≠
      ((factorComplexity (∅ : Language (Fin 3)) 1 : ℤ) - 1) +
        ∑ w ∈ languageFinsetBelow (∅ : Language (Fin 3)) n,
          multiplicity (∅ : Language (Fin 3)) w := by
  have hfc : ∀ k, factorComplexity (∅ : Language (Fin 3)) k = 0 := fun k ↦ by
    rw [factorComplexity_def, show languageOfLength (∅ : Language (Fin 3)) k = ∅ by ext; simp,
      Set.ncard_empty]
  rw [hfc (n + 1), hfc n, hfc 1,
    show languageFinsetBelow (∅ : Language (Fin 3)) n = ∅ by ext; simp, Finset.sum_empty]; omega

/-- The finite factor-closed language `{w : List (Fin 3) | w.length ≤ 1}`. -/
def shortWordLang : Language (Fin 3) :=
  Language.ofFactorClosed {w : List (Fin 3) | w.length ≤ 1} fun u v w h ↦ by
    simp only [Set.mem_ofPred_eq, List.length_append] at h ⊢; omega
theorem shortWordLang_def :
    (shortWordLang : Set (List (Fin 3))) = {w : List (Fin 3) | w.length ≤ 1} := rfl
@[simp, grind =] theorem mem_shortWordLang_iff (w : List (Fin 3)) :
    w ∈ shortWordLang ↔ w.length ≤ 1 := Iff.rfl

private instance : DecidablePred (· ∈ shortWordLang) := fun w ↦
  inferInstanceAs (Decidable (w.length ≤ 1))

/-- Counterexample showing that Equation `\ref{bi-complex-2}` of Corollary `cor:bi-complex` fails
for `L = {w : List (Fin 3) | w.length ≤ 1}` at `n = 2` (`0` is not `≤ -3`). -/
theorem counterexample_biComplex_bispecial :
    [] ∈ shortWordLang ∧
      ¬ ((factorComplexity shortWordLang 3 : ℤ) - (factorComplexity shortWordLang 2 : ℤ) ≤
        ((factorComplexity shortWordLang 1 : ℤ) - 1) +
          ∑ w ∈ bispecialFinsetBelow shortWordLang 2, multiplicity shortWordLang w) := by
  refine ⟨by decide, ?_⟩
  have hl0 : leftExtensions shortWordLang [] = Set.univ := by ext a; simp
  have hr0 : rightExtensions shortWordLang [] = Set.univ := by ext b; simp
  have hbi0 : biExtensions shortWordLang [] = ∅ := by ext ⟨a, b⟩; simp
  have hbis : bispecialFinsetBelow shortWordLang 2 = {[]} := by
    ext w; rw [mem_bispecialFinsetBelow_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hbi⟩ ↦ ?_, fun hw ↦ hw ▸ ⟨by decide, by decide,
      by simp [Language.isLeftSpecial_iff, hl0], by simp [Language.isRightSpecial_iff, hr0]⟩⟩
    cases w with
    | nil => rfl
    | cons a v =>
      have hle : leftExtensions shortWordLang (a :: v) = ∅ := by
        ext x; simp only [mem_leftExtensions_iff, mem_shortWordLang_iff, List.length_append,
          List.length_cons, Set.mem_empty_iff_false, iff_false]; omega
      have h2 := hbi.1; rw [Language.isLeftSpecial_iff, hle, Set.ncard_empty] at h2; omega
  have h1 : factorComplexity shortWordLang 1 = 3 := by
    rw [factorComplexity_eq_card_languageOfLengthFinset]; decide
  have h2 : factorComplexity shortWordLang 2 = 0 := by
    rw [factorComplexity_eq_card_languageOfLengthFinset]; decide
  have h3 : factorComplexity shortWordLang 3 = 0 := by
    rw [factorComplexity_eq_card_languageOfLengthFinset]; decide
  rw [h1, h2, h3, hbis, Finset.sum_singleton,
    show multiplicity shortWordLang [] = -5 by
      rw [multiplicity_def, hbi0, hl0, hr0, Set.ncard_empty, Set.ncard_univ, Nat.card_fin]
      norm_num]
  omega

end Witnesses

end CassaigneNicolas

end Papers.arxiv_2410_02032
