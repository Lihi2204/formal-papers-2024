module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.CountableIdeal
public import Mathlib.Data.Sym.Sym2

/-!
# Ideal Quantifiers and Pair-Coloring Saturation on Countable Subsets

This module develops the pair-coloring evaluation convention, ideal-positive and ideal-cofinite
quantifiers on countable subsets, the partial order on positive-pair conditions with varying fine
normal ideals, and weak and full color-saturation predicates together with their basic closure
properties, formalized under standard Lean axioms.

## Main declarations

- `colorAt`, `colorAt_def`, `colorAt_iff`: pair-coloring value predicate enforcing distinctness
  of endpoints, with symmetry, uniqueness, and totality off the diagonal.
- `ExistsIdeal`, `ForallIdeal`: ideal-positive (`∃^I M ∈ A`) and ideal-almost-everywhere
  (`∀^I M ∈ A`) quantifiers on `Set.CountableSubset H`, with restriction/dual-filter bridges,
  duality, set/ideal monotonicity, and countable intersection closure.
- `MemC2`, `le₂`: membership and refinement order on positive pairs over fine normal ideals.
- `IsWeaklySaturated`, `IsSaturated`: weak and full `(i, j)`-saturation of a pair `(A, B)` over an
  ideal `I`, together with symmetry, downward heredity, and the `ForallIdeal` characterization.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`, Sections 2, 3, and 5):
  - Pair-coloring evaluation convention (`main.tex:307`): `colorAt`.
  - Ideal quantifiers (`main.tex:394-398`): `ExistsIdeal`, `ForallIdeal`.
  - `\label{defC2}` (`main.tex:574-581`): `MemC2`, `le₂`.
  - `\label{defnweaksaturation}` (`main.tex:585-594`): `IsWeaklySaturated`, `IsSaturated`.
  - `\label{firstbasicproperties}` (`main.tex:596-615`): `IsSaturated.forallIdeal_left`,
    `IsSaturated.forallIdeal_right`, `IsSaturated.mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Order Set

/-! ### Pair-coloring evaluation convention -/

section ColorAt

/-- Predicate stating that `x` and `y` are distinct and `c` assigns color `i` to the unordered
pair `s(x, y)`. -/
def colorAt {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (x y : X) (i : Fin K) : Prop :=
  ∃ h : x ≠ y, c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = i

/-- Definitional unfolding of `colorAt`. -/
theorem colorAt_def {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (x y : X) (i : Fin K) :
    colorAt c x y i = (∃ h : x ≠ y, c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = i) := by
  rfl

/-- Unfolding characterization of `colorAt`. -/
@[simp, grind =]
theorem colorAt_iff {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (x y : X) (i : Fin K) :
    colorAt c x y i ↔ ∃ h : x ≠ y, c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = i := by
  exact Iff.rfl

/-- `colorAt` implies distinctness of the two endpoints. -/
theorem ne_of_colorAt {X : Type*} {K : ℕ} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {x y : X} {i : Fin K} (h : colorAt c x y i) : x ≠ y :=
  h.1

/-- No diagonal pair `(x, x)` can satisfy `colorAt`. -/
theorem not_colorAt_self {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (x : X) (i : Fin K) : ¬ colorAt c x x i :=
  fun h ↦ h.1 rfl

/-- Symmetry of `colorAt` in the two vertices. -/
theorem colorAt_symm {X : Type*} {K : ℕ} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {x y : X} {i : Fin K} (h : colorAt c x y i) : colorAt c y x i := by
  refine ⟨h.1.symm, ?_⟩
  have hsub : (⟨s(y, x), Sym2.mk_isDiag_iff.not.mpr h.1.symm⟩ : {s : Sym2 X // ¬ s.IsDiag}) =
      ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h.1⟩ :=
    Subtype.ext (Sym2.eq_swap)
  simpa only [hsub] using h.2

/-- Symmetry equivalence of `colorAt` in the two vertices. -/
theorem colorAt_comm {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (x y : X) (i : Fin K) : colorAt c x y i ↔ colorAt c y x i :=
  ⟨colorAt_symm, colorAt_symm⟩

/-- Uniqueness of the color assigned by `colorAt`. -/
theorem colorAt_unique {X : Type*} {K : ℕ} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {x y : X} {i j : Fin K} (hi : colorAt c x y i) (hj : colorAt c x y j) : i = j :=
  hi.2.symm.trans hj.2

/-- Any two distinct vertices have a color under `colorAt`. -/
theorem exists_colorAt_of_ne {X : Type*} {K : ℕ} (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    {x y : X} (h : x ≠ y) : ∃ i : Fin K, colorAt c x y i :=
  ⟨c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩, h, rfl⟩

/-- Characterization of `colorAt` under an explicit distinctness hypothesis. -/
theorem colorAt_of_ne {X : Type*} {K : ℕ} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {x y : X} {i : Fin K} (h : x ≠ y) :
    colorAt c x y i ↔ c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = i :=
  ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨h, heq⟩⟩

/-- Negation of `colorAt`: either the vertices coincide or `c` takes a different color. -/
theorem not_colorAt_iff {X : Type*} {K : ℕ} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {x y : X} {i : Fin K} :
    ¬ colorAt c x y i ↔ x = y ∨ ∃ j : Fin K, j ≠ i ∧ colorAt c x y j := by
  constructor
  · intro hnot
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩, ?_, hxy, rfl⟩
      intro heq
      exact hnot ⟨hxy, heq⟩
  · rintro (rfl | ⟨j, hji, hj⟩) h
    · exact h.1 rfl
    · exact hji (colorAt_unique hj h)

end ColorAt

/-! ### Ideal quantifiers -/

section IdealQuantifiers

variable {H : Type*}

/-- Ideal-positive quantifier: `{M ∈ A | P M} ∉ I`, i.e., `P` holds on an `I`-positive subset of
`A`. -/
def ExistsIdeal (I : Order.Ideal (Set (Set.CountableSubset H)))
    (A : Set (Set.CountableSubset H)) (P : Set.CountableSubset H → Prop) : Prop :=
  {M ∈ A | P M} ∉ I

/-- Definitional unfolding of `ExistsIdeal`. -/
theorem existsIdeal_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (A : Set (Set.CountableSubset H)) (P : Set.CountableSubset H → Prop) :
    ExistsIdeal I A P = ({M ∈ A | P M} ∉ I) := by
  rfl

/-- Unfolding characterization of `ExistsIdeal`. -/
@[simp]
theorem existsIdeal_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ExistsIdeal I A P ↔ {M ∈ A | P M} ∉ I := by
  exact Iff.rfl

/-- Equivalence between `ExistsIdeal I A P` and `(I.restrict A)`-positivity of `{M ∈ A | P M}`. -/
theorem existsIdeal_iff_restrict {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ExistsIdeal I A P ↔ {M ∈ A | P M} ∉ I.restrict A := by
  have hinter : A ∩ {M ∈ A | P M} = {M ∈ A | P M} :=
    Set.inter_eq_right.mpr (Set.sep_subset A P)
  simp only [existsIdeal_iff, Order.Ideal.mem_restrict_iff, hinter]

/-- Equivalence between `ExistsIdeal I A P` and `Filter.Frequently` along
`(I.restrict A).dualFilter`. -/
theorem existsIdeal_iff_frequently {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ExistsIdeal I A P ↔ ∃ᶠ M in (I.restrict A).dualFilter, P M := by
  rw [existsIdeal_iff, Order.Ideal.frequently_dualFilter, Order.Ideal.mem_restrict_iff]
  rfl

/-- Ideal-almost-everywhere quantifier: `{M ∈ A | P M}` belongs to the dual filter of
`I.restrict A`. -/
def ForallIdeal (I : Order.Ideal (Set (Set.CountableSubset H)))
    (A : Set (Set.CountableSubset H)) (P : Set.CountableSubset H → Prop) : Prop :=
  {M ∈ A | P M} ∈ (I.restrict A).dualFilter

/-- Definitional unfolding of `ForallIdeal`. -/
theorem forallIdeal_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (A : Set (Set.CountableSubset H)) (P : Set.CountableSubset H → Prop) :
    ForallIdeal I A P = ({M ∈ A | P M} ∈ (I.restrict A).dualFilter) := by
  rfl

private lemma inter_compl_sep_eq {α : Type*} (A : Set α) (P : α → Prop) :
    A ∩ ({x ∈ A | P x})ᶜ = {x ∈ A | ¬ P x} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sep_iff, not_and]
  exact ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun hP ↦ h hxA hP⟩, fun ⟨hxA, hnP⟩ ↦ ⟨hxA, fun _ hP ↦ hnP hP⟩⟩

/-- Ideal-difference characterization of `ForallIdeal`: `ForallIdeal I A P` holds iff
`{M ∈ A | ¬ P M} ∈ I`. -/
theorem forallIdeal_iff_diff_mem_ideal {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ForallIdeal I A P ↔ {M ∈ A | ¬ P M} ∈ I := by
  rw [forallIdeal_def, Order.Ideal.mem_dualFilter_iff, Order.Ideal.mem_restrict_iff,
    inter_compl_sep_eq]

/-- Simp characterization of `ForallIdeal`. -/
@[simp]
theorem forallIdeal_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ForallIdeal I A P ↔ {M ∈ A | ¬ P M} ∈ I :=
  forallIdeal_iff_diff_mem_ideal

/-- Equivalence between `ForallIdeal I A P` and `Filter.Eventually` along
`(I.restrict A).dualFilter`. -/
theorem forallIdeal_iff_eventually {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ForallIdeal I A P ↔ ∀ᶠ M in (I.restrict A).dualFilter, P M := by
  rw [forallIdeal_iff_diff_mem_ideal, Order.Ideal.eventually_dualFilter,
    Order.Ideal.mem_restrict_iff]
  rfl

/-- Negation of `ForallIdeal` equals `ExistsIdeal` of the negated predicate. -/
theorem not_forallIdeal_iff_existsIdeal_not {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ¬ ForallIdeal I A P ↔ ExistsIdeal I A (fun M ↦ ¬ P M) := by
  rw [forallIdeal_iff_diff_mem_ideal, existsIdeal_iff]

/-- Negation of `ExistsIdeal` equals `ForallIdeal` of the negated predicate. -/
theorem not_existsIdeal_iff_forallIdeal_not {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop} :
    ¬ ExistsIdeal I A P ↔ ForallIdeal I A (fun M ↦ ¬ P M) := by
  rw [existsIdeal_iff, forallIdeal_iff_diff_mem_ideal]
  have heq : {M ∈ A | ¬ ¬ P M} = {M ∈ A | P M} := by
    ext M
    simp only [Set.mem_sep_iff, not_not]
  rw [heq, not_not]

/-- `ForallIdeal I A P` rules out `ExistsIdeal I A (fun M ↦ ¬ P M)`. -/
theorem ForallIdeal.not_existsIdeal {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (h : ForallIdeal I A P) : ¬ ExistsIdeal I A (fun M ↦ ¬ P M) :=
  fun hex ↦ not_forallIdeal_iff_existsIdeal_not.mpr hex h

/-- Pointwise implication monotonicity for `ForallIdeal`. -/
theorem ForallIdeal.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P Q : Set.CountableSubset H → Prop}
    (hpq : ∀ M ∈ A, P M → Q M) (h : ForallIdeal I A P) : ForallIdeal I A Q := by
  rw [forallIdeal_iff_diff_mem_ideal] at h ⊢
  refine I.lower (fun M hM ↦ ?_) h
  exact ⟨hM.1, fun hP ↦ hM.2 (hpq M hM.1 hP)⟩

/-- Pointwise implication monotonicity for `ExistsIdeal`. -/
theorem ExistsIdeal.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P Q : Set.CountableSubset H → Prop}
    (hpq : ∀ M ∈ A, P M → Q M) (h : ExistsIdeal I A P) : ExistsIdeal I A Q := by
  rw [existsIdeal_iff] at h ⊢
  refine fun hQ ↦ h (I.lower (fun M hM ↦ ?_) hQ)
  exact ⟨hM.1, hpq M hM.1 hM.2⟩

/-- Antitonicity of `ForallIdeal` in the domain set `A`. -/
theorem ForallIdeal.mono_set {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hBA : B ⊆ A) (h : ForallIdeal I A P) : ForallIdeal I B P := by
  rw [forallIdeal_iff_diff_mem_ideal] at h ⊢
  refine I.lower (fun _ hM ↦ ?_) h
  exact ⟨hBA hM.1, hM.2⟩

/-- Monotonicity of `ExistsIdeal` in the domain set `A`. -/
theorem ExistsIdeal.mono_set {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hAB : A ⊆ B) (h : ExistsIdeal I A P) : ExistsIdeal I B P := by
  rw [existsIdeal_iff] at h ⊢
  refine fun hB ↦ h (I.lower (fun _ hM ↦ ?_) hB)
  exact ⟨hAB hM.1, hM.2⟩

/-- Contravariance of `ExistsIdeal` with respect to ideal inclusion `J ≤ I`. -/
theorem ExistsIdeal.mono_ideal {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hJI : J ≤ I) (h : ExistsIdeal I A P) : ExistsIdeal J A P :=
  fun hmem ↦ h (hJI hmem)

/-- Covariance of `ForallIdeal` with respect to ideal inclusion `I ≤ J`. -/
theorem ForallIdeal.mono_ideal {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hIJ : I ≤ J) (h : ForallIdeal I A P) : ForallIdeal J A P :=
  forallIdeal_iff_diff_mem_ideal.mpr (hIJ (forallIdeal_iff_diff_mem_ideal.mp h))

/-- Binary conjunction closure for `ForallIdeal`. -/
theorem ForallIdeal.and {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P Q : Set.CountableSubset H → Prop}
    (hP : ForallIdeal I A P) (hQ : ForallIdeal I A Q) :
    ForallIdeal I A (fun M ↦ P M ∧ Q M) := by
  rw [forallIdeal_iff_diff_mem_ideal] at hP hQ ⊢
  have hsub : {M ∈ A | ¬ (P M ∧ Q M)} ⊆ {M ∈ A | ¬ P M} ∪ {M ∈ A | ¬ Q M} := by
    rintro M ⟨hMA, hnot⟩
    by_cases hPM : P M
    · exact Or.inr ⟨hMA, fun hQM ↦ hnot ⟨hPM, hQM⟩⟩
    · exact Or.inl ⟨hMA, hPM⟩
  exact I.lower hsub (I.sup_mem hP hQ)

/-- Countable intersection closure for `ForallIdeal` under a countably complete ideal. -/
theorem ForallIdeal.iInter {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) {A : Set (Set.CountableSubset H)}
    {ι : Type*} [Countable ι] {P : ι → Set.CountableSubset H → Prop}
    (h : ∀ i, ForallIdeal I A (P i)) :
    ForallIdeal I A (fun M ↦ ∀ i, P i M) := by
  rw [forallIdeal_iff_diff_mem_ideal]
  have heq : {M ∈ A | ¬ ∀ i, P i M} = ⋃ i : ι, {M ∈ A | ¬ P i M} := by
    ext M
    simp only [Set.mem_sep_iff, Set.mem_iUnion, not_forall]
    exact ⟨fun ⟨hMA, i, hi⟩ ↦ ⟨i, hMA, hi⟩, fun ⟨i, hMA, hi⟩ ↦ ⟨hMA, i, hi⟩⟩
  rw [heq]
  exact hcc.iUnion_mem fun i ↦ forallIdeal_iff_diff_mem_ideal.mp (h i)

/-- `ℕ`-indexed countable intersection closure for `ForallIdeal` under a countably complete
ideal. -/
theorem ForallIdeal.iInter_nat {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete) {A : Set (Set.CountableSubset H)}
    {P : ℕ → Set.CountableSubset H → Prop}
    (h : ∀ n : ℕ, ForallIdeal I A (P n)) :
    ForallIdeal I A (fun M ↦ ∀ n : ℕ, P n M) :=
  ForallIdeal.iInter hcc h

/-- On an `I`-positive set `A ∉ I`, `ForallIdeal I A P` yields an `I`-positive set
`{M ∈ A | P M} ∉ I`. -/
theorem ForallIdeal.nonempty_setOf {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hA : A ∉ I) (h : ForallIdeal I A P) : {M ∈ A | P M} ∉ I := by
  intro hmem
  have hsub : A ⊆ {M ∈ A | P M} ∪ {M ∈ A | ¬ P M} := by
    intro M hMA
    by_cases hPM : P M
    · exact Or.inl ⟨hMA, hPM⟩
    · exact Or.inr ⟨hMA, hPM⟩
  exact hA (I.lower hsub (I.sup_mem hmem (forallIdeal_iff_diff_mem_ideal.mp h)))

/-- On an `I`-positive set `A ∉ I`, `ForallIdeal I A P` implies `ExistsIdeal I A P`. -/
theorem ForallIdeal.existsIdeal {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (hA : A ∉ I) (h : ForallIdeal I A P) : ExistsIdeal I A P :=
  h.nonempty_setOf hA

/-- From `ForallIdeal I A P`, the set difference `A \ {M ∈ A | P M}` belongs to `I`. -/
theorem ForallIdeal.sdiff_mem {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (h : ForallIdeal I A P) : A \ {M ∈ A | P M} ∈ I := by
  have heq : A \ {M ∈ A | P M} = {M ∈ A | ¬ P M} := by
    ext M
    simp only [Set.mem_sdiff, Set.mem_sep_iff, not_and]
    exact ⟨fun ⟨hMA, hn⟩ ↦ ⟨hMA, fun hP ↦ hn hMA hP⟩, fun ⟨hMA, hnP⟩ ↦ ⟨hMA, fun _ hP ↦ hnP hP⟩⟩
  rw [heq]
  exact forallIdeal_iff_diff_mem_ideal.mp h

/-- `ExistsIdeal I A P` implies `A ∉ I`. -/
theorem ExistsIdeal.notMem {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (h : ExistsIdeal I A P) : A ∉ I :=
  fun hA ↦ h (I.lower (Set.sep_subset A P) hA)

/-- `ExistsIdeal I A P` yields a witness `M ∈ A` with `P M`. -/
theorem ExistsIdeal.nonempty {I : Order.Ideal (Set (Set.CountableSubset H))}
    {A : Set (Set.CountableSubset H)} {P : Set.CountableSubset H → Prop}
    (h : ExistsIdeal I A P) : ∃ M ∈ A, P M := by
  by_contra! hall
  have hemp : {M ∈ A | P M} = ∅ := by
    ext M
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact hall M
  exact h (hemp ▸ I.bot_mem)

end IdealQuantifiers

/-! ### Positive pairs over fine normal ideals -/

section DefC2

variable {H : Type*}

/-- Membership predicate for the collection of triples `(A, B, I)` where `I` is a fine normal
ideal on `Set.CountableSubset H` and `A, B ⊆ Λ₁` are `I`-positive sets. -/
def MemC2 (Λ₁ A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : Prop :=
  Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ B ⊆ Λ₁ ∧ A ∉ I ∧ B ∉ I

/-- Definitional unfolding of `MemC2`. -/
theorem memC2_def (Λ₁ A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) :
    MemC2 Λ₁ A B I =
      (Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ B ⊆ Λ₁ ∧ A ∉ I ∧ B ∉ I) := by
  rfl

/-- Unfolding characterization of `MemC2`. -/
@[simp, grind =]
theorem memC2_iff {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} :
    MemC2 Λ₁ A B I ↔
      Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ B ⊆ Λ₁ ∧ A ∉ I ∧ B ∉ I := by
  exact Iff.rfl

/-- Symmetry of `MemC2` in its two set components. -/
theorem MemC2.symm {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC2 Λ₁ A B I) :
    MemC2 Λ₁ B A I :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Every triple satisfying `MemC2` has a fine normal ideal. -/
theorem MemC2.isFineNormalIdeal {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC2 Λ₁ A B I) :
    Set.CountableSubset.IsFineNormalIdeal I :=
  h.1

/-- Canonical witness `(Λ₁, Λ₁, nonstationaryIdeal H)` for `MemC2` when `Λ₁` is stationary. -/
theorem memC2_nonstationaryIdeal {Λ₁ : Set (Set.CountableSubset H)}
    (hΛ : Set.CountableSubset.IsStationary Λ₁) :
    MemC2 Λ₁ Λ₁ Λ₁ (Set.CountableSubset.nonstationaryIdeal H) :=
  ⟨Set.CountableSubset.nonstationaryIdeal_isFineNormalIdeal H, Subset.rfl, Subset.rfl,
    Set.CountableSubset.notMem_nonstationaryIdeal_iff_isStationary.mpr hΛ,
    Set.CountableSubset.notMem_nonstationaryIdeal_iff_isStationary.mpr hΛ⟩

/-- Refinement ordering `(C, D, J) ≤₂ (A, B, I)` on triples of subsets and ideals:
`C ⊆ A ∧ D ⊆ B ∧ I ≤ J`. -/
def le₂ (C D : Set (Set.CountableSubset H))
    (J : Order.Ideal (Set (Set.CountableSubset H)))
    (A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : Prop :=
  C ⊆ A ∧ D ⊆ B ∧ I ≤ J

/-- Definitional unfolding of `le₂`. -/
theorem le₂_def (C D : Set (Set.CountableSubset H))
    (J : Order.Ideal (Set (Set.CountableSubset H)))
    (A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) :
    le₂ C D J A B I = (C ⊆ A ∧ D ⊆ B ∧ I ≤ J) := by
  rfl

/-- Unfolding characterization of `le₂`. -/
@[simp, grind =]
theorem le₂_iff {C D : Set (Set.CountableSubset H)}
    {J : Order.Ideal (Set (Set.CountableSubset H))}
    {A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} :
    le₂ C D J A B I ↔ C ⊆ A ∧ D ⊆ B ∧ I ≤ J := by
  exact Iff.rfl

/-- Reflexivity of `le₂`. -/
theorem le₂.refl (A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : le₂ A B I A B I :=
  ⟨Subset.rfl, Subset.rfl, le_rfl⟩

/-- Transitivity of `le₂`. -/
theorem le₂.trans {E F C D A B : Set (Set.CountableSubset H)}
    {K J I : Order.Ideal (Set (Set.CountableSubset H))}
    (h₁ : le₂ E F K C D J) (h₂ : le₂ C D J A B I) : le₂ E F K A B I :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Antisymmetry of `le₂`. -/
theorem le₂.antisymm {C D A B : Set (Set.CountableSubset H)}
    {J I : Order.Ideal (Set (Set.CountableSubset H))}
    (h₁ : le₂ C D J A B I) (h₂ : le₂ A B I C D J) : C = A ∧ D = B ∧ J = I :=
  ⟨Subset.antisymm h₁.1 h₂.1, Subset.antisymm h₁.2.1 h₂.2.1, le_antisymm h₂.2.2 h₁.2.2⟩

end DefC2

/-! ### Weak saturation, full saturation, and basic properties -/

section Saturation

variable {H X : Type*} {K : ℕ}

/-- Weak `(i, j)`-saturation of `(A, B)` over an ideal `I` for coloring `c` and map `F`:
`∃^I M ∈ A, ∃^I N ∈ B, colorAt c (F M) (F N) i` and
`∃^I N ∈ B, ∃^I M ∈ A, colorAt c (F M) (F N) j`. -/
def IsWeaklySaturated (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) : Prop :=
  ExistsIdeal I A (fun M ↦ ExistsIdeal I B (fun N ↦ colorAt c (F M) (F N) i)) ∧
    ExistsIdeal I B (fun N ↦ ExistsIdeal I A (fun M ↦ colorAt c (F M) (F N) j))

/-- Definitional unfolding of `IsWeaklySaturated`. -/
theorem isWeaklySaturated_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsWeaklySaturated I F c A B i j =
      (ExistsIdeal I A (fun M ↦ ExistsIdeal I B (fun N ↦ colorAt c (F M) (F N) i)) ∧
        ExistsIdeal I B (fun N ↦ ExistsIdeal I A (fun M ↦ colorAt c (F M) (F N) j))) := by
  rfl

/-- Unfolding characterization of `IsWeaklySaturated`. -/
@[simp]
theorem isWeaklySaturated_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K} :
    IsWeaklySaturated I F c A B i j ↔
      ExistsIdeal I A (fun M ↦ ExistsIdeal I B (fun N ↦ colorAt c (F M) (F N) i)) ∧
        ExistsIdeal I B (fun N ↦ ExistsIdeal I A (fun M ↦ colorAt c (F M) (F N) j)) := by
  exact Iff.rfl

/-- Swapping `(A, B)` and `(i, j)` preserves weak saturation. -/
theorem IsWeaklySaturated.symm {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsWeaklySaturated I F c A B i j) :
    IsWeaklySaturated I F c B A j i := by
  refine ⟨h.2.mono fun N _ hN ↦ hN.mono fun M _ ↦ colorAt_symm,
    h.1.mono fun M _ hM ↦ hM.mono fun N _ ↦ colorAt_symm⟩

/-- Symmetry equivalence for `IsWeaklySaturated`. -/
theorem isWeaklySaturated_swap (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsWeaklySaturated I F c A B i j ↔ IsWeaklySaturated I F c B A j i :=
  ⟨IsWeaklySaturated.symm, IsWeaklySaturated.symm⟩

/-- Upward monotonicity of `IsWeaklySaturated` in the two set arguments. -/
theorem IsWeaklySaturated.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hCA : C ⊆ A) (hDB : D ⊆ B) (h : IsWeaklySaturated I F c C D i j) :
    IsWeaklySaturated I F c A B i j :=
  ⟨(h.1.mono_set hCA).mono fun _ _ hM ↦ hM.mono_set hDB,
    (h.2.mono_set hDB).mono fun _ _ hN ↦ hN.mono_set hCA⟩

/-- Contravariance of `IsWeaklySaturated` under ideal inclusion `I ≤ J`. -/
theorem IsWeaklySaturated.mono_ideal {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hIJ : I ≤ J) (h : IsWeaklySaturated J F c A B i j) :
    IsWeaklySaturated I F c A B i j :=
  ⟨(h.1.mono_ideal hIJ).mono fun _ _ hM ↦ hM.mono_ideal hIJ,
    (h.2.mono_ideal hIJ).mono fun _ _ hN ↦ hN.mono_ideal hIJ⟩

/-- Contravariance of `IsWeaklySaturated` along the refinement ordering `le₂`. -/
theorem IsWeaklySaturated.of_le₂ {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hle : le₂ C D J A B I) (h : IsWeaklySaturated J F c C D i j) :
    IsWeaklySaturated I F c A B i j :=
  (h.mono hle.1 hle.2.1).mono_ideal hle.2.2

/-- Full `(i, j)`-saturation of `(A, B)` over `I`: every `I`-positive pair `(C, D)` with `C ⊆ A`
and `D ⊆ B` is weakly `(i, j)`-saturated over `I`. -/
def IsSaturated (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) : Prop :=
  ∀ C ⊆ A, ∀ D ⊆ B, C ∉ I → D ∉ I → IsWeaklySaturated I F c C D i j

/-- Definitional unfolding of `IsSaturated`. -/
theorem isSaturated_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsSaturated I F c A B i j =
      (∀ C ⊆ A, ∀ D ⊆ B, C ∉ I → D ∉ I → IsWeaklySaturated I F c C D i j) := by
  rfl

/-- Unfolding characterization of `IsSaturated`. -/
@[simp]
theorem isSaturated_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K} :
    IsSaturated I F c A B i j ↔
      ∀ C ⊆ A, ∀ D ⊆ B, C ∉ I → D ∉ I → IsWeaklySaturated I F c C D i j := by
  exact Iff.rfl

/-- Full saturation implies weak saturation when both sets are `I`-positive. -/
theorem IsSaturated.isWeaklySaturated {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsSaturated I F c A B i j) (hA : A ∉ I) (hB : B ∉ I) :
    IsWeaklySaturated I F c A B i j :=
  h A Subset.rfl B Subset.rfl hA hB

/-- Swapping `(A, B)` and `(i, j)` preserves full saturation. -/
theorem IsSaturated.symm {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsSaturated I F c A B i j) :
    IsSaturated I F c B A j i :=
  fun D hDB C hCA hD hC ↦ (h C hCA D hDB hC hD).symm

/-- Symmetry equivalence for `IsSaturated`. -/
theorem isSaturated_swap (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsSaturated I F c A B i j ↔ IsSaturated I F c B A j i :=
  ⟨IsSaturated.symm, IsSaturated.symm⟩

/-- First half of `IsSaturated`: for `I`-almost every `M ∈ A`, there exist `I`-positively many
`N ∈ B` with `colorAt c (F M) (F N) i`. -/
theorem IsSaturated.forallIdeal_left {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsSaturated I F c A B i j) (hB : B ∉ I) :
    ForallIdeal I A fun M ↦ ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i := by
  by_contra hnot
  let C : Set (Set.CountableSubset H) :=
    {M ∈ A | ¬ ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i}
  have hC : C ∉ I := not_forallIdeal_iff_existsIdeal_not.mp hnot
  have hweak := (h C (Set.sep_subset A _) B Subset.rfl hC hB).1
  have hemp : {M ∈ C | ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun M ⟨hMC, hM⟩ ↦ hMC.2 hM
  rw [existsIdeal_iff, hemp] at hweak
  exact hweak I.bot_mem

/-- Second half of `IsSaturated`: for `I`-almost every `N ∈ B`, there exist `I`-positively many
`M ∈ A` with `colorAt c (F M) (F N) j`. -/
theorem IsSaturated.forallIdeal_right {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsSaturated I F c A B i j) (hA : A ∉ I) :
    ForallIdeal I B fun N ↦ ExistsIdeal I A fun M ↦ colorAt c (F M) (F N) j := by
  have hsym := h.symm.forallIdeal_left hA
  exact hsym.mono fun N _ hN ↦ hN.mono fun M _ ↦ colorAt_symm

/-- Downward heredity of full saturation to subsets `C ⊆ A` and `D ⊆ B`. -/
theorem IsSaturated.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hCA : C ⊆ A) (hDB : D ⊆ B) (h : IsSaturated I F c A B i j) :
    IsSaturated I F c C D i j :=
  fun C' hC' D' hD' hC'pos hD'pos ↦ h C' (hC'.trans hCA) D' (hD'.trans hDB) hC'pos hD'pos

/-- Left downward heredity of full saturation to `C ⊆ A`. -/
theorem IsSaturated.mono_left {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hCA : C ⊆ A) (h : IsSaturated I F c A B i j) :
    IsSaturated I F c C B i j :=
  h.mono hCA Subset.rfl

/-- Right downward heredity of full saturation to `D ⊆ B`. -/
theorem IsSaturated.mono_right {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B D : Set (Set.CountableSubset H)} {i j : Fin K}
    (hDB : D ⊆ B) (h : IsSaturated I F c A B i j) :
    IsSaturated I F c A D i j :=
  h.mono Subset.rfl hDB

end Saturation

end Papers.arxiv_2405_18431
