module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2407_02134.HuTheorem

import Mathlib.Tactic.TFAE

/-!
# Markov Random Fields in Separoids

Formalization of Section 3 (`sec:mrfs_in_separoids`), `def:conditional_partition`
(`sec:full_conditional_independences`), and `lem:equivalence_independence`
(`sec:stability_conditioning`) of Leon Lang, Clélia de Mulatier, Rick Quax, and Patrick Forré,
*Abstract Markov Random Fields* (`arXiv:2407.02134v1`, DOI `10.46298/compositionality-8-1`).

## Main declarations

- `IsSeparoid`, `IsSeparoid.symm`, `IsSeparoid.redundancy`, `IsSeparoid.one_left`,
  `IsSeparoid.one_right`, `IsSeparoid.decomp`, `IsSeparoid.decomp_left`,
  `IsSeparoid.decomp_right`, `IsSeparoid.decomp_right_left`, `IsSeparoid.weak_union`,
  `IsSeparoid.weak_union_right`, `IsSeparoid.contraction`, `IsSeparoid.contraction_right`,
  `IsSeparoid.indep_iff_mul_cond`.
- `separoidSetRel`, `separoidSetRel_finset`, `IsSeparoid.isSemiGraphoid_separoidSetRel`.
- `IsCondMutIndep`, `IsCondMutIndepOn`, `isCondMutIndep_succ_iff`, `tfae_isCondMutIndep`,
  `isCondMutIndep_iff_filter_lt`, `isCondMutIndep_iff_disjoint_finsetProd`.
- `CondPartition`, `CondPartition.LUnion`, `IsFCMI`, `complGraph`, `compFinset`, `IsCutset`,
  `cutsetCondPartition`, `IsSeparoidMRF`, `HasCutsetProp`, `hasCutsetProp_iff_condPartition`,
  `isSeparoidMRF_iff_hasCutsetProp`.
- `IsSeparoidMarkovChain`, `isSeparoidMarkovChain_three_iff`, `tfae_isSeparoidMarkovChain`,
  `isSeparoidMarkovChain_iff_future_past`, `isSeparoidMarkovChain_iff_isSeparoidMRF`,
  `isSeparoidMarkovChain_iff_forall_three`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:separoid`: `IsSeparoid`, `IsSeparoid.symm`, `.redundancy`, `.decomp`, `.weak_union`,
  `.contraction`.
- `lem:equivalence_independence`: `IsSeparoid.indep_iff_mul_cond`.
- `def:mutual_independence`, `pro:mutual_independence_characterization`: `IsCondMutIndep`,
  `isCondMutIndep_succ_iff`, `tfae_isCondMutIndep`.
- `def:conditional_partition`, `def:fcmi`: `CondPartition`, `IsFCMI`.
- `def:global_markov_property`, `def:mrf`, `pro:equivalence_global_markov`: `complGraph`,
  `compFinset`, `IsCutset`, `cutsetCondPartition`, `IsSeparoidMRF`, `HasCutsetProp`,
  `isSeparoidMRF_iff_hasCutsetProp`.
- `def:markov_chain`, `pro:characterization_markov_chain`: `IsSeparoidMarkovChain`,
  `isSeparoidMarkovChain_three_iff`, `tfae_isSeparoidMarkovChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators

section Separoids

variable {M : Type*} [CommMonoid M] {indep : M → M → M → Prop}

/-- A ternary independence relation `indep` on a commutative monoid `M` satisfies the separoid
axioms (S1)–(S5) (`def:separoid`). -/
def IsSeparoid (indep : M → M → M → Prop) : Prop :=
  (∀ ⦃X Y Z⦄, indep X Y Z → indep Y X Z) ∧
  (∀ ⦃W Y Z⦄, W * Z = Z → indep W Y Z) ∧
  (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep X Y Z) ∧
  (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep W Y (X * Z)) ∧
  (∀ ⦃W X Y Z⦄, indep W Y (X * Z) → indep X Y Z → indep (W * X) Y Z)

/-- Definitional equality for `IsSeparoid`. -/
lemma isSeparoid_def (indep : M → M → M → Prop) :
    IsSeparoid indep =
      ((∀ ⦃X Y Z⦄, indep X Y Z → indep Y X Z) ∧
      (∀ ⦃W Y Z⦄, W * Z = Z → indep W Y Z) ∧
      (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep X Y Z) ∧
      (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep W Y (X * Z)) ∧
      (∀ ⦃W X Y Z⦄, indep W Y (X * Z) → indep X Y Z → indep (W * X) Y Z)) := rfl

/-- Characterization of `IsSeparoid`. -/
@[simp, grind =] lemma isSeparoid_iff {indep : M → M → M → Prop} :
    IsSeparoid indep ↔
      (∀ ⦃X Y Z⦄, indep X Y Z → indep Y X Z) ∧
      (∀ ⦃W Y Z⦄, W * Z = Z → indep W Y Z) ∧
      (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep X Y Z) ∧
      (∀ ⦃W X Y Z⦄, indep (W * X) Y Z → indep W Y (X * Z)) ∧
      (∀ ⦃W X Y Z⦄, indep W Y (X * Z) → indep X Y Z → indep (W * X) Y Z) := Iff.rfl

/-- Symmetry (S1): `indep X Y Z → indep Y X Z`. -/
lemma IsSeparoid.symm (hsep : IsSeparoid indep) {X Y Z : M} (h : indep X Y Z) :
    indep Y X Z := hsep.1 h

/-- Equivalence form of symmetry (S1). -/
lemma IsSeparoid.comm (hsep : IsSeparoid indep) (X Y Z : M) :
    indep X Y Z ↔ indep Y X Z := ⟨hsep.symm, hsep.symm⟩

/-- Redundancy (S2): `W * Z = Z → indep W Y Z`. -/
lemma IsSeparoid.redundancy (hsep : IsSeparoid indep) {W Y Z : M} (h : W * Z = Z) :
    indep W Y Z := hsep.2.1 h

/-- Right-handed redundancy (S2): `W * Z = Z → indep X W Z`. -/
lemma IsSeparoid.redundancy_right (hsep : IsSeparoid indep) {X W Z : M} (h : W * Z = Z) :
    indep X W Z := hsep.symm (hsep.redundancy h)

/-- Left triviality `indep 1 Y Z`. -/
lemma IsSeparoid.one_left (hsep : IsSeparoid indep) (Y Z : M) : indep 1 Y Z :=
  hsep.redundancy (one_mul Z)

/-- Right triviality `indep X 1 Z`. -/
lemma IsSeparoid.one_right (hsep : IsSeparoid indep) (X Z : M) : indep X 1 Z :=
  hsep.symm (hsep.one_left X Z)

/-- Decomposition (S3): `indep (W * X) Y Z → indep X Y Z`. -/
lemma IsSeparoid.decomp (hsep : IsSeparoid indep) {W X Y Z : M} (h : indep (W * X) Y Z) :
    indep X Y Z := hsep.2.2.1 h

/-- Left-factor decomposition: `indep (W * X) Y Z → indep W Y Z`. -/
lemma IsSeparoid.decomp_left (hsep : IsSeparoid indep) {W X Y Z : M} (h : indep (W * X) Y Z) :
    indep W Y Z := hsep.decomp (mul_comm W X ▸ h)

/-- Right-handed decomposition: `indep X (W * Y) Z → indep X Y Z`. -/
lemma IsSeparoid.decomp_right (hsep : IsSeparoid indep) {X W Y Z : M} (h : indep X (W * Y) Z) :
    indep X Y Z := hsep.symm (hsep.decomp (hsep.symm h))

/-- Right-handed left-factor decomposition: `indep X (W * Y) Z → indep X W Z`. -/
lemma IsSeparoid.decomp_right_left (hsep : IsSeparoid indep) {X W Y Z : M}
    (h : indep X (W * Y) Z) : indep X W Z :=
  hsep.symm (hsep.decomp_left (hsep.symm h))

/-- Weak union (S4): `indep (W * X) Y Z → indep W Y (X * Z)`. -/
lemma IsSeparoid.weak_union (hsep : IsSeparoid indep) {W X Y Z : M} (h : indep (W * X) Y Z) :
    indep W Y (X * Z) := hsep.2.2.2.1 h

/-- Right-handed weak union: `indep X (W * Y) Z → indep X W (Y * Z)`. -/
lemma IsSeparoid.weak_union_right (hsep : IsSeparoid indep) {X W Y Z : M}
    (h : indep X (W * Y) Z) : indep X W (Y * Z) :=
  hsep.symm (hsep.weak_union (hsep.symm h))

/-- Contraction (S5): `indep W Y (X * Z) → indep X Y Z → indep (W * X) Y Z`. -/
lemma IsSeparoid.contraction (hsep : IsSeparoid indep) {W X Y Z : M}
    (h₁ : indep W Y (X * Z)) (h₂ : indep X Y Z) : indep (W * X) Y Z :=
  hsep.2.2.2.2 h₁ h₂

/-- Right-handed contraction: `indep X W (Y * Z) → indep X Y Z → indep X (W * Y) Z`. -/
lemma IsSeparoid.contraction_right (hsep : IsSeparoid indep) {X W Y Z : M}
    (h₁ : indep X W (Y * Z)) (h₂ : indep X Y Z) : indep X (W * Y) Z :=
  hsep.symm (hsep.contraction (hsep.symm h₁) (hsep.symm h₂))

/-- Conditioning absorption equivalence (`lem:equivalence_independence`): in an idempotent
commutative monoid, `indep X Y Z ↔ indep (X * Z) (Y * Z) Z`. -/
theorem IsSeparoid.indep_iff_mul_cond (hidem : ∀ m : M, IsIdempotentElem m)
    (hsep : IsSeparoid indep) (X Y Z : M) :
    indep X Y Z ↔ indep (X * Z) (Y * Z) Z := by
  refine ⟨fun h ↦ ?_, fun h ↦ hsep.decomp_right_left (hsep.decomp_left h)⟩
  have hZX : Z * (X * Z) = X * Z := by rw [mul_left_comm, (hidem Z).eq]
  have hZY : Z * (Y * Z) = Y * Z := by rw [mul_left_comm, (hidem Z).eq]
  have hXZ : indep (X * Z) Y Z := mul_comm Z X ▸ hsep.contraction (hsep.redundancy hZX) h
  exact mul_comm Z Y ▸ hsep.contraction_right (hsep.redundancy_right hZY) hXZ

/-- Ternary set-level independence relation induced by `X : Fin n → M` and `indep`. -/
noncomputable def separoidSetRel {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M)
    (A B C : Set (Fin n)) : Prop :=
  indep (finsetProd X (Set.toFinite A).toFinset)
    (finsetProd X (Set.toFinite B).toFinset)
    (finsetProd X (Set.toFinite C).toFinset)

/-- Definitional equality for `separoidSetRel`. -/
lemma separoidSetRel_def {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M)
    (A B C : Set (Fin n)) :
    separoidSetRel indep X A B C =
      indep (finsetProd X (Set.toFinite A).toFinset)
        (finsetProd X (Set.toFinite B).toFinset)
        (finsetProd X (Set.toFinite C).toFinset) := rfl

/-- Characterization of `separoidSetRel`. -/
@[simp, grind =] lemma separoidSetRel_iff {n : ℕ} {indep : M → M → M → Prop} {X : Fin n → M}
    {A B C : Set (Fin n)} :
    separoidSetRel indep X A B C ↔
      indep (finsetProd X (Set.toFinite A).toFinset)
        (finsetProd X (Set.toFinite B).toFinset)
        (finsetProd X (Set.toFinite C).toFinset) := Iff.rfl

/-- On coerced `Finset (Fin n)` arguments, `separoidSetRel` reduces to `finsetProd`. -/
lemma separoidSetRel_finset {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M)
    (A B C : Finset (Fin n)) :
    separoidSetRel indep X (A : Set (Fin n)) (B : Set (Fin n)) (C : Set (Fin n)) ↔
      indep (finsetProd X A) (finsetProd X B) (finsetProd X C) := by
  simp only [separoidSetRel_iff, Set.toFinite_toFinset, Finset.toFinset_coe]

private lemma toFinite_toFinset_union {n : ℕ} (A B : Set (Fin n)) :
    (Set.toFinite (A ∪ B)).toFinset = (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by
  ext i; simp only [Set.Finite.mem_toFinset, Set.mem_union, Finset.mem_union]

/-- Every separoid relation on an idempotent commutative monoid induces a `ProbabilityTheory`
semi-graphoid on `Set (Fin n)`. -/
theorem IsSeparoid.isSemiGraphoid_separoidSetRel {n : ℕ}
    (hidem : ∀ m : M, IsIdempotentElem m) (hsep : IsSeparoid indep) (X : Fin n → M) :
    ProbabilityTheory.IsSemiGraphoid (separoidSetRel indep X) := by
  refine ⟨fun A C ↦ ?_, fun _ _ _ h ↦ ?_, fun _ B D _ h ↦ ?_, fun _ B D C h ↦ ?_,
    fun _ B D C h₁ h₂ ↦ ?_⟩
  · simp only [separoidSetRel_iff, Set.Finite.toFinset_empty, finsetProd_empty]
    exact hsep.one_right _ _
  · exact hsep.symm h
  · rw [separoidSetRel_iff, toFinite_toFinset_union, finsetProd_union hidem] at h
    exact hsep.decomp_right_left h
  · rw [separoidSetRel_iff, toFinite_toFinset_union, finsetProd_union hidem] at h
    rw [separoidSetRel_iff, toFinite_toFinset_union, finsetProd_union hidem, mul_comm]
    exact hsep.weak_union_right h
  · rw [separoidSetRel_iff, toFinite_toFinset_union, finsetProd_union hidem] at h₂
    rw [separoidSetRel_iff, toFinite_toFinset_union, finsetProd_union hidem,
      mul_comm (finsetProd X _)]
    exact hsep.contraction_right h₂ h₁

end Separoids

section CondMutIndep

variable {M : Type*} [CommMonoid M] {indep : M → M → M → Prop}

/-- Conditional mutual independence of `X : Fin n → M` given `Y : M` (`def:mutual_independence`). -/
def IsCondMutIndep {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M) (Y : M) : Prop :=
  ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.erase i)) Y

/-- Definitional equality for `IsCondMutIndep`. -/
lemma isCondMutIndep_def {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M) (Y : M) :
    IsCondMutIndep indep X Y =
      ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.erase i)) Y := rfl

/-- Characterization of `IsCondMutIndep`. -/
@[simp, grind =] lemma isCondMutIndep_iff {n : ℕ} {indep : M → M → M → Prop}
    {X : Fin n → M} {Y : M} :
    IsCondMutIndep indep X Y ↔
      ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.erase i)) Y := Iff.rfl

/-- Applying `IsCondMutIndep` at index `i`. -/
lemma IsCondMutIndep.apply {n : ℕ} {X : Fin n → M} {Y : M} (h : IsCondMutIndep indep X Y)
    (i : Fin n) : indep (X i) (finsetProd X (Finset.univ.erase i)) Y := h i

/-- Finite-type-indexed conditional mutual independence of `X : ι → M` given `Y : M`. -/
def IsCondMutIndepOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (indep : M → M → M → Prop) (X : ι → M) (Y : M) : Prop :=
  ∀ i : ι, indep (X i) (∏ j ∈ Finset.univ.erase i, X j) Y

/-- Definitional equality for `IsCondMutIndepOn`. -/
lemma isCondMutIndepOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (indep : M → M → M → Prop) (X : ι → M) (Y : M) :
    IsCondMutIndepOn indep X Y = ∀ i : ι, indep (X i) (∏ j ∈ Finset.univ.erase i, X j) Y := rfl

/-- Characterization of `IsCondMutIndepOn`. -/
@[simp, grind =] lemma isCondMutIndepOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {indep : M → M → M → Prop} {X : ι → M} {Y : M} :
    IsCondMutIndepOn indep X Y ↔ ∀ i : ι, indep (X i) (∏ j ∈ Finset.univ.erase i, X j) Y := Iff.rfl

/-- On `Fin n`, `IsCondMutIndep` coincides with `IsCondMutIndepOn`. -/
lemma isCondMutIndep_iff_isCondMutIndepOn {n : ℕ} (X : Fin n → M) (Y : M) :
    IsCondMutIndep indep X Y ↔ IsCondMutIndepOn indep X Y := by
  simp only [isCondMutIndep_iff, isCondMutIndepOn_iff, finsetProd_def]

/-- Conditional mutual independence is invariant under reindexing by an equivalence `ι ≃ κ`. -/
lemma isCondMutIndepOn_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (X : ι → M) (Y : M) :
    IsCondMutIndepOn indep (fun k ↦ X (e.symm k)) Y ↔ IsCondMutIndepOn indep X Y := by
  have hprod : ∀ k : κ, ∏ j ∈ Finset.univ.erase k, X (e.symm j) =
      ∏ i ∈ Finset.univ.erase (e.symm k), X i := fun k ↦ by
    refine Finset.prod_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨e.symm.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact e.symm.injective h
    · intro i hi
      refine ⟨e i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.symm_apply_apply i⟩
      intro h; exact (Finset.mem_erase.mp hi).1 (by rw [← h, e.symm_apply_apply])
    · intro _ _; rfl
  refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (e i)
    dsimp only at hk
    rw [e.symm_apply_apply, hprod (e i), e.symm_apply_apply] at hk
    exact hk
  · rw [hprod k]
    exact h (e.symm k)

/-- In a separoid, `IsCondMutIndepOn` implies pairwise disjoint block product independence. -/
theorem IsCondMutIndepOn.prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hsep : IsSeparoid indep) {X : ι → M} {Y : M} (h : IsCondMutIndepOn indep X Y)
    {I₁ I₂ : Finset ι} (hdisj : Disjoint I₁ I₂) :
    indep (∏ i ∈ I₁, X i) (∏ i ∈ I₂, X i) Y := by
  induction I₁ using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hsep.one_left _ _
  | @insert i I₁ hi ih =>
    have hdisj12 : Disjoint I₁ I₂ := hdisj.mono_left (Finset.subset_insert i I₁)
    have hi2 : i ∉ I₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i I₁)
    have hsub : I₁ ∪ I₂ ⊆ Finset.univ.erase i := Finset.subset_erase.mpr
      ⟨Finset.subset_univ _, Finset.notMem_union.mpr ⟨hi, hi2⟩⟩
    have hsplit : ∏ j ∈ Finset.univ.erase i, X j =
        (∏ j ∈ Finset.univ.erase i \ (I₁ ∪ I₂), X j) *
          ((∏ j ∈ I₂, X j) * (∏ j ∈ I₁, X j)) := by
      rw [← Finset.prod_sdiff hsub, Finset.prod_union hdisj12, mul_comm (∏ j ∈ I₁, X j)]
    have hwi : indep (X i) (∏ j ∈ I₂, X j) ((∏ j ∈ I₁, X j) * Y) :=
      hsep.weak_union_right (hsep.decomp_right (hsplit ▸ h i))
    rw [Finset.prod_insert hi]
    exact hsep.contraction hwi (ih hdisj12)

private lemma isCondMutIndep_of_forall_filter_lt {n : ℕ} (hsep : IsSeparoid indep)
    {X : Fin n → M} {Y : M}
    (h2 : ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.filter (· < i))) Y) :
    IsCondMutIndep indep X Y := by
  intro i
  have hstep : ∀ k : ℕ, i.val + 1 ≤ k → k ≤ n →
      indep (X i) (finsetProd X ((Finset.univ.filter fun j : Fin n ↦ j.val < k).erase i)) Y := by
    intro k hik hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hik with heq | hik_lt
      · have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < k + 1).erase i =
            Finset.univ.filter (· < i) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff, Fin.lt_def]
          omega
        rw [hfilt]; exact h2 i
      · have hih := ih (by omega) (by omega)
        let l : Fin n := ⟨k, by omega⟩
        have hil : i < l := Fin.lt_def.mpr (by dsimp only [l]; omega)
        let S : Finset (Fin n) := (Finset.univ.filter fun j : Fin n ↦ j.val < k).erase i
        have hlS : l ∉ S := by
          simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, l]
          exact fun ⟨_, h⟩ ↦ (Nat.lt_irrefl k) h
        have hS_succ : (Finset.univ.filter fun j : Fin n ↦ j.val < k + 1).erase i =
            insert l S := by
          ext j
          simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, ne_eq, Fin.ext_iff, l]
          have : i.val < k := Nat.lt_of_succ_lt_succ hik_lt
          omega
        have hiS : i ∉ S := Finset.notMem_erase i _
        have hl_filt : Finset.univ.filter (· < l) = insert i S := by
          ext j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.lt_def, l]
          have : i.val < k := Nat.lt_of_succ_lt_succ hik_lt
          omega
        have hl_indep : indep (X l) (X i * finsetProd X S) Y := by
          have hl2 := h2 l
          rwa [hl_filt, finsetProd_insert X hiS] at hl2
        have hwu : indep (X l) (X i) (finsetProd X S * Y) :=
          hsep.weak_union_right hl_indep
        have hcon := hsep.contraction hwu (hsep.symm hih)
        rw [hS_succ, finsetProd_insert X hlS]
        exact hsep.symm hcon
  have huniv : Finset.univ.erase i =
      (Finset.univ.filter fun j : Fin n ↦ j.val < n).erase i := by
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt]
  rw [huniv]
  exact hstep n i.isLt le_rfl

private lemma filter_lt_castSucc {m : ℕ} (X : Fin (m + 1) → M) (j : Fin m) :
    finsetProd X (Finset.univ.filter (· < j.castSucc)) =
      finsetProd (Fin.init X) (Finset.univ.filter (· < j)) := by
  simp only [finsetProd_def]
  refine Finset.prod_bij (fun k hk ↦ ⟨k.val,
    lt_trans (Fin.lt_def.mp (Finset.mem_filter.mp hk).2) j.isLt⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro a ha
    refine ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    exact Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp ha).2)
  · intro k hk; rfl

private lemma filter_lt_last {m : ℕ} (X : Fin (m + 1) → M) :
    finsetProd X (Finset.univ.filter (· < Fin.last m)) =
      finsetProd (Fin.init X) Finset.univ := by
  simp only [finsetProd_def]
  refine Finset.prod_bij (fun k hk ↦ ⟨k.val,
    Fin.lt_def.mp (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro a _
    exact ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last a⟩,
      Fin.ext rfl⟩
  · intro _ _; rfl

/-- Characterization of `IsCondMutIndep` in terms of `Finset.univ.filter (· < i)`. -/
theorem isCondMutIndep_iff_filter_lt {n : ℕ} (hsep : IsSeparoid indep)
    (X : Fin n → M) (Y : M) :
    IsCondMutIndep indep X Y ↔
      ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.filter (· < i))) Y := by
  refine ⟨fun h i ↦ ?_, isCondMutIndep_of_forall_filter_lt hsep⟩
  have hsub : Finset.univ.filter (· < i) ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ _⟩
  have hprod : finsetProd X (Finset.univ.erase i) =
      finsetProd X (Finset.univ.erase i \ Finset.univ.filter (· < i)) *
        finsetProd X (Finset.univ.filter (· < i)) := by
    simp only [finsetProd_def, Finset.prod_sdiff hsub]
  exact hsep.decomp_right (hprod ▸ h i)

/-- Inductive characterization of `IsCondMutIndep` on `Fin (m + 1) → M`. -/
theorem isCondMutIndep_succ_iff (hsep : IsSeparoid indep) {m : ℕ}
    (X : Fin (m + 1) → M) (Y : M) :
    IsCondMutIndep indep X Y ↔
      IsCondMutIndep indep (Fin.init X) Y ∧
        indep (X (Fin.last m)) (finsetProd (Fin.init X) Finset.univ) Y := by
  rw [isCondMutIndep_iff_filter_lt hsep, Fin.forall_fin_succ']
  simp_rw [Fin.init_def, filter_lt_last]
  refine and_congr ?_ Iff.rfl
  rw [isCondMutIndep_iff_filter_lt hsep]
  refine forall_congr' fun j ↦ ?_
  rw [filter_lt_castSucc]
  rfl

/-- Pairwise disjoint block product characterization of `IsCondMutIndep`. -/
theorem isCondMutIndep_iff_disjoint_finsetProd {n : ℕ} (hsep : IsSeparoid indep)
    (X : Fin n → M) (Y : M) :
    IsCondMutIndep indep X Y ↔
      ∀ ⦃I₁ I₂ : Finset (Fin n)⦄, Disjoint I₁ I₂ →
        indep (finsetProd X I₁) (finsetProd X I₂) Y := by
  refine ⟨fun h I₁ I₂ hdisj ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [finsetProd_def] using
      ((isCondMutIndep_iff_isCondMutIndepOn X Y).mp h).prod hsep hdisj
  · simpa only [finsetProd_singleton] using
      h (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ))

/-- Four-way equivalence for conditional mutual independence
(`pro:mutual_independence_characterization`). -/
theorem tfae_isCondMutIndep {n : ℕ}
    (hsep : IsSeparoid indep) (X : Fin n → M) (Y : M) :
    List.TFAE [
      IsCondMutIndep indep X Y,
      ∀ i : Fin n, indep (X i) (finsetProd X (Finset.univ.filter (· < i))) Y,
      ∀ {m : ℕ} (hm : n = m + 1),
        IsCondMutIndep indep (Fin.init (hm ▸ X)) Y ∧
          indep (X ⟨m, hm ▸ Nat.lt_succ_self m⟩) (finsetProd (Fin.init (hm ▸ X)) Finset.univ) Y,
      ∀ ⦃I₁ I₂ : Finset (Fin n)⦄, Disjoint I₁ I₂ →
        indep (finsetProd X I₁) (finsetProd X I₂) Y
    ] := by
  tfae_have 1 ↔ 2 := isCondMutIndep_iff_filter_lt hsep X Y
  tfae_have 1 ↔ 4 := isCondMutIndep_iff_disjoint_finsetProd hsep X Y
  tfae_have 1 ↔ 3 := by
    cases n with
    | zero =>
      refine ⟨fun _ m hm ↦ absurd hm (Nat.zero_ne_add_one m), fun _ i ↦ Fin.elim0 i⟩
    | succ k =>
      refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
      · obtain rfl : k = m := Nat.succ.inj hm
        exact (isCondMutIndep_succ_iff hsep X Y).mp h
      · exact (isCondMutIndep_succ_iff hsep X Y).mpr (h rfl)
  tfae_finish

end CondMutIndep

section CutsetsAndMRF

variable {M : Type*} [CommMonoid M] {indep : M → M → M → Prop}

/-- A conditional partition `(J, L₀, ..., L_{q-1})` of `Fin n` (`def:conditional_partition`). -/
@[ext] structure CondPartition (n q : ℕ) where
  /-- Conditioning subset `J ⊆ Fin n`. -/
  J : Finset (Fin n)
  /-- Family of `q` pairwise disjoint subsets `L i ⊆ Fin n`. -/
  L : Fin q → Finset (Fin n)
  /-- Pairwise disjointness of the parts `L i`. -/
  disjoint_L : Pairwise fun i j ↦ Disjoint (L i) (L j)
  /-- Disjointness of `J` from each part `L i`. -/
  disjoint_J_L : ∀ i : Fin q, Disjoint J (L i)
  /-- The union of `J` and all `L i` covers `Finset.univ`. -/
  union_eq_univ : J ∪ Finset.univ.biUnion L = Finset.univ

/-- The union `LUnion = Finset.univ.biUnion K.L` of all parts of a conditional partition `K`. -/
def CondPartition.LUnion {n q : ℕ} (K : CondPartition n q) : Finset (Fin n) :=
  Finset.univ.biUnion K.L

/-- Definitional equality for `CondPartition.LUnion`. -/
lemma CondPartition.LUnion_def {n q : ℕ} (K : CondPartition n q) :
    K.LUnion = Finset.univ.biUnion K.L := rfl

/-- `K.J` is disjoint from `K.LUnion`. -/
lemma CondPartition.disjoint_J_LUnion {n q : ℕ} (K : CondPartition n q) :
    Disjoint K.J K.LUnion :=
  (Finset.disjoint_biUnion_right K.J Finset.univ K.L).mpr fun i _ ↦ K.disjoint_J_L i

/-- `K.J ∪ K.LUnion = Finset.univ`. -/
lemma CondPartition.union_LUnion_eq_univ {n q : ℕ} (K : CondPartition n q) :
    K.J ∪ K.LUnion = Finset.univ := K.union_eq_univ

/-- `K.LUnion = Finset.univ \ K.J`. -/
lemma CondPartition.LUnion_eq_sdiff {n q : ℕ} (K : CondPartition n q) :
    K.LUnion = Finset.univ \ K.J := by
  ext v
  have hv := K.union_eq_univ ▸ Finset.mem_univ v
  have hdisj := K.disjoint_J_LUnion
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨fun hvL hvJ ↦ Finset.disjoint_left.mp hdisj hvJ hvL,
    fun hvJ ↦ hv.resolve_left hvJ⟩

/-- Full conditional mutual independence (FCMI) induced by a conditional partition `K`
(`def:fcmi`). -/
def IsFCMI {n q : ℕ} (indep : M → M → M → Prop) (X : Fin n → M)
    (K : CondPartition n q) : Prop :=
  IsCondMutIndep indep (fun i ↦ finsetProd X (K.L i)) (finsetProd X K.J)

/-- Definitional equality for `IsFCMI`. -/
lemma isFCMI_def {n q : ℕ} (indep : M → M → M → Prop) (X : Fin n → M)
    (K : CondPartition n q) :
    IsFCMI indep X K =
      IsCondMutIndep indep (fun i ↦ finsetProd X (K.L i)) (finsetProd X K.J) := rfl

/-- Characterization of `IsFCMI`. -/
@[simp, grind =] lemma isFCMI_iff {n q : ℕ} {indep : M → M → M → Prop} {X : Fin n → M}
    {K : CondPartition n q} :
    IsFCMI indep X K ↔
      IsCondMutIndep indep (fun i ↦ finsetProd X (K.L i)) (finsetProd X K.J) := Iff.rfl

/-- The subgraph `G \ U` obtained by deleting vertices in `U : Finset (Fin n)`. -/
def complGraph {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    SimpleGraph ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)) :=
  G.induce ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n))

/-- Definitional equality for `complGraph`. -/
lemma complGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    complGraph G U = G.induce ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)) := rfl

/-- Adjacency in `complGraph G U` agrees with adjacency in `G`. -/
@[simp, grind =] lemma complGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (u v : ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n))) :
    (complGraph G U).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Graph isomorphism between `complGraph G U` and `G.induce (U : Set (Fin n))ᶜ`. -/
def complGraphIsoInduceCompl {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    complGraph G U ≃g G.induce (U : Set (Fin n))ᶜ where
  toEquiv := Equiv.subtypeEquivRight fun x ↦ by
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_compl_iff]
  map_rel_iff' := Iff.rfl

/-- Reachability in `complGraph G U` is equivalent to non-separation by `U` in `G`. -/
lemma complGraph_reachable_iff_not_separates {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {u v : Fin n} (hu : u ∉ U) (hv : v ∉ U) :
    (complGraph G U).Reachable ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ ↔
      ¬ G.SetSeparates {u} {v} (U : Set (Fin n)) := by
  have h1 : (SimpleGraph.induce (U : Set (Fin n))ᶜ G).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
      (complGraph G U).Reachable ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ :=
    (complGraphIsoInduceCompl G U).reachable_iff
      (u := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩)
      (v := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have h2 := G.separates_singleton_iff_not_reachable_induce_compl (C := (U : Set (Fin n))) hu hv
  rw [h1] at h2
  exact iff_not_comm.mp h2

/-- The vertex subset `V_c(U) : Finset (Fin n)` of a connected component `c` of
`complGraph G U`. -/
noncomputable def compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (c : (complGraph G U).ConnectedComponent) : Finset (Fin n) :=
  (Set.toFinite {v : Fin n |
    ∃ hv : v ∈ ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)),
      (complGraph G U).connectedComponentMk ⟨v, hv⟩ = c}).toFinset

/-- Definitional equality for `compFinset`. -/
lemma compFinset_def {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (c : (complGraph G U).ConnectedComponent) :
    compFinset G U c = (Set.toFinite {v : Fin n |
      ∃ hv : v ∈ ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)),
        (complGraph G U).connectedComponentMk ⟨v, hv⟩ = c}).toFinset := rfl

/-- Membership characterization for `compFinset`. -/
@[simp, grind =] lemma mem_compFinset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {c : (complGraph G U).ConnectedComponent} {v : Fin n} :
    v ∈ compFinset G U c ↔
      ∃ hv : v ∉ U,
        (complGraph G U).connectedComponentMk ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ =
          c := by
  simp only [compFinset_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe,
    Finset.mem_sdiff]
  exact ⟨fun ⟨hv, hc⟩ ↦ ⟨hv.2, hc⟩, fun ⟨hv, hc⟩ ↦ ⟨⟨Finset.mem_univ v, hv⟩, hc⟩⟩

/-- Every `compFinset G U c` is nonempty. -/
lemma compFinset_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (c : (complGraph G U).ConnectedComponent) : (compFinset G U c).Nonempty := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
  exact ⟨v, mem_compFinset_iff.mpr ⟨(Finset.mem_sdiff.mp hv).2, rfl⟩⟩

/-- Distinct components yield disjoint `compFinset` subsets. -/
lemma compFinset_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    {c₁ c₂ : (complGraph G U).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compFinset G U c₁) (compFinset G U c₂) := by
  rw [Finset.disjoint_left]
  rintro v hv₁ hv₂
  rw [mem_compFinset_iff] at hv₁ hv₂
  obtain ⟨_, rfl⟩ := hv₁
  obtain ⟨_, hc2⟩ := hv₂
  exact hne hc2

/-- Every `compFinset G U c` is disjoint from `U`. -/
lemma disjoint_compFinset_left {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (c : (complGraph G U).ConnectedComponent) : Disjoint U (compFinset G U c) := by
  rw [Finset.disjoint_left]
  intro v hv hvc
  exact (mem_compFinset_iff.mp hvc).1 hv

/-- The set-theoretic union of all `compFinset G U c` equals `↑(Finset.univ \ U)`. -/
lemma iUnion_compFinset_eq_sdiff {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (⋃ c : (complGraph G U).ConnectedComponent, (compFinset G U c : Set (Fin n))) =
      ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)) := by
  ext v
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_compFinset_iff, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

/-- The `Finset` union of all `compFinset G U c` equals `Finset.univ \ U`. -/
lemma biUnion_compFinset_eq_sdiff {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    [Fintype (complGraph G U).ConnectedComponent] :
    Finset.univ.biUnion (compFinset G U) = Finset.univ \ U := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compFinset_iff, Finset.mem_sdiff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

/-- Disjoint collections of components of `complGraph G U` are separated by `U` in `G`. -/
theorem separates_compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    {I₁ I₂ : Finset (complGraph G U).ConnectedComponent} (hdisj : Disjoint I₁ I₂) :
    G.SetSeparates ((I₁.biUnion (compFinset G U) : Finset (Fin n)) : Set (Fin n))
      ((I₂.biUnion (compFinset G U) : Finset (Fin n)) : Set (Fin n)) (U : Set (Fin n)) := by
  rw [SimpleGraph.setSeparates_iff]
  rintro a ha b hb p
  simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, mem_compFinset_iff] at ha hb
  obtain ⟨c₁, hc₁, haU, haC⟩ := ha
  obtain ⟨c₂, hc₂, hbU, hbC⟩ := hb
  by_contra! hp
  have hp_mem : ∀ v ∈ p.support, v ∈ ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)) :=
    fun v hv ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hp v hv⟩
  have hreach : (complGraph G U).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haU⟩⟩
      ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbU⟩⟩ :=
    ⟨p.induce _ hp_mem⟩
  have hceq : c₁ = c₂ := haC.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hbC)
  exact Finset.disjoint_left.mp hdisj hc₁ (hceq ▸ hc₂)

/-- `U : Finset (Fin n)` is a cutset of `G` if `complGraph G U` has at least `2` connected
components (`sec:graph_terminology`). -/
def IsCutset {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  1 < Nat.card (complGraph G U).ConnectedComponent

/-- Definitional equality for `IsCutset`. -/
lemma isCutset_def {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    IsCutset G U = (1 < Nat.card (complGraph G U).ConnectedComponent) := rfl

/-- Characterization of `IsCutset`. -/
@[simp, grind =] lemma isCutset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} :
    IsCutset G U ↔ 1 < Nat.card (complGraph G U).ConnectedComponent := Iff.rfl

/-- `IsCutset G U` holds iff `(complGraph G U).ConnectedComponent` has at least two elements. -/
lemma isCutset_iff_exists_ne_component {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    IsCutset G U ↔ ∃ c₁ c₂ : (complGraph G U).ConnectedComponent, c₁ ≠ c₂ := by
  rw [isCutset_iff, Finite.one_lt_card_iff_nontrivial, nontrivial_iff]

/-- `IsCutset G U` holds iff two vertices outside `U` are unreachable in `complGraph G U`. -/
lemma isCutset_iff_exists_not_reachable {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    IsCutset G U ↔
      ∃ u v : ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)),
        ¬ (complGraph G U).Reachable u v := by
  rw [isCutset_iff_exists_ne_component]
  simp only [SimpleGraph.ConnectedComponent.exists, ne_eq, SimpleGraph.ConnectedComponent.eq]

/-- `IsCutset G U` holds iff `U` separates some two vertices outside `U` in `G`. -/
lemma isCutset_iff_exists_separates {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    IsCutset G U ↔
      ∃ u v : Fin n, u ∉ U ∧ v ∉ U ∧ G.SetSeparates {u} {v} (U : Set (Fin n)) := by
  rw [isCutset_iff_exists_not_reachable]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, hnr⟩
    have hu' := (Finset.mem_sdiff.mp hu).2
    have hv' := (Finset.mem_sdiff.mp hv).2
    refine ⟨u, v, hu', hv', ?_⟩
    by_contra hns
    exact hnr ((complGraph_reachable_iff_not_separates G U hu' hv').mpr hns)
  · rintro ⟨u, v, hu, hv, hsep⟩
    exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩,
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩,
      fun hr ↦ (complGraph_reachable_iff_not_separates G U hu hv).mp hr hsep⟩

/-- Nonempty sets disjoint from `U` and separated by `U` witness that `U` is a cutset. -/
lemma isCutset_of_separates_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) {A B U : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAU : Disjoint A U) (hBU : Disjoint B U)
    (hsep : G.SetSeparates (A : Set (Fin n)) (B : Set (Fin n)) (U : Set (Fin n))) :
    IsCutset G U := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  rw [isCutset_iff_exists_separates]
  exact ⟨a, b, Finset.disjoint_left.mp hAU ha, Finset.disjoint_left.mp hBU hb,
    (hsep.mono_left (Set.singleton_subset_iff.mpr ha)).mono_right
      (Set.singleton_subset_iff.mpr hb)⟩

/-- `IsCutset G U` in terms of `Fintype.card (complGraph G U).ConnectedComponent`. -/
lemma isCutset_iff_one_lt_fintype_card {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    [Fintype (complGraph G U).ConnectedComponent] :
    IsCutset G U ↔ 1 < Fintype.card (complGraph G U).ConnectedComponent := by
  rw [isCutset_iff, Nat.card_eq_fintype_card]

/-- A cutset gives at least two connected components (`2 ≤ Nat.card ...`). -/
lemma IsCutset.two_le_nat_card {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : IsCutset G U) : 2 ≤ Nat.card (complGraph G U).ConnectedComponent := hU

/-- A cutset gives at least two connected components (`2 ≤ Fintype.card ...`). -/
lemma IsCutset.two_le_card {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    [Fintype (complGraph G U).ConnectedComponent] (hU : IsCutset G U) :
    2 ≤ Fintype.card (complGraph G U).ConnectedComponent :=
  (isCutset_iff_one_lt_fintype_card G U).mp hU

/-- Equivalence indexing the connected components of `complGraph G U` by `Fin (Nat.card ...)`. -/
noncomputable def complCompEquiv {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Fin (Nat.card (complGraph G U).ConnectedComponent) ≃
      (complGraph G U).ConnectedComponent :=
  (Finite.equivFinOfCardEq (rfl : Nat.card (complGraph G U).ConnectedComponent = _)).symm

/-- The conditional partition `(U, V₁(U), ..., V_q(U))` induced by `U : Finset (Fin n)`
in `G`. -/
noncomputable def cutsetCondPartition {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    CondPartition n (Nat.card (complGraph G U).ConnectedComponent) where
  J := U
  L i := compFinset G U (complCompEquiv G U i)
  disjoint_L _ _ hij := compFinset_disjoint G U ((complCompEquiv G U).injective.ne hij)
  disjoint_J_L _ := disjoint_compFinset_left G U _
  union_eq_univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compFinset_iff]
    by_cases hv : v ∈ U
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl hv⟩
    · refine ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ?_⟩
      let c := (complGraph G U).connectedComponentMk
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      exact ⟨(complCompEquiv G U).symm c, hv, ((complCompEquiv G U).apply_symm_apply c).symm⟩

/-- Conditioning set of `cutsetCondPartition G U` is `U`. -/
@[simp] lemma cutsetCondPartition_J {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (cutsetCondPartition G U).J = U := rfl

/-- Parts of `cutsetCondPartition G U` are `compFinset G U` reindexed via `complCompEquiv`. -/
@[simp] lemma cutsetCondPartition_L {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (i : Fin (Nat.card (complGraph G U).ConnectedComponent)) :
    (cutsetCondPartition G U).L i = compFinset G U (complCompEquiv G U i) := rfl

/-- Global Markov property for `X : Fin n → M` with respect to `G` and `indep`
(`def:global_markov_property`). -/
noncomputable def IsSeparoidMRF {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) : Prop :=
  ProbabilityTheory.IsGlobalMarkov G (separoidSetRel indep X)

/-- Definitional equality for `IsSeparoidMRF`. -/
lemma isSeparoidMRF_def {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) :
    IsSeparoidMRF G indep X = ProbabilityTheory.IsGlobalMarkov G (separoidSetRel indep X) := rfl

/-- Characterization of `IsSeparoidMRF`. -/
@[simp, grind =] lemma isSeparoidMRF_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {indep : M → M → M → Prop} {X : Fin n → M} :
    IsSeparoidMRF G indep X ↔ ProbabilityTheory.IsGlobalMarkov G (separoidSetRel indep X) :=
  Iff.rfl

/-- `Finset`-level characterization of `IsSeparoidMRF`. -/
theorem isSeparoidMRF_iff_finset {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) :
    IsSeparoidMRF G indep X ↔
      ∀ ⦃A B C : Finset (Fin n)⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        G.SetSeparates (A : Set (Fin n)) (B : Set (Fin n)) (C : Set (Fin n)) →
        indep (finsetProd X A) (finsetProd X B) (finsetProd X C) := by
  rw [isSeparoidMRF_iff, ProbabilityTheory.isGlobalMarkov_iff]
  constructor
  · intro h A B C hAB hAC hBC hsep
    exact (separoidSetRel_finset indep X A B C).mp
      (h (Finset.disjoint_coe.mpr hAB) (Finset.disjoint_coe.mpr hAC)
        (Finset.disjoint_coe.mpr hBC) hsep)
  · intro h A B C hAB hAC hBC hsep
    rw [separoidSetRel_iff]
    let Af := (Set.toFinite A).toFinset
    let Bf := (Set.toFinite B).toFinset
    let Cf := (Set.toFinite C).toFinset
    have hA : (Af : Set (Fin n)) = A := (Set.toFinite A).coe_toFinset
    have hB : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
    have hC : (Cf : Set (Fin n)) = C := (Set.toFinite C).coe_toFinset
    exact h (Finset.disjoint_coe.mp (by rwa [hA, hB]))
      (Finset.disjoint_coe.mp (by rwa [hA, hC]))
      (Finset.disjoint_coe.mp (by rwa [hB, hC]))
      (by rwa [hA, hB, hC])

/-- Cutset property (`def:mrf`): for every cutset `U` of `G`, each component product
`X_{V_c(U)}` is conditionally independent of the complement components given `X_U`. -/
noncomputable def HasCutsetProp {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) : Prop :=
  ∀ U : Finset (Fin n), IsCutset G U →
    ∀ c : (complGraph G U).ConnectedComponent,
      indep (finsetProd X (compFinset G U c))
        (finsetProd X ((Finset.univ \ U) \ compFinset G U c)) (finsetProd X U)

/-- Definitional equality for `HasCutsetProp`. -/
lemma hasCutsetProp_def {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) :
    HasCutsetProp G indep X =
      ∀ U : Finset (Fin n), IsCutset G U →
        ∀ c : (complGraph G U).ConnectedComponent,
          indep (finsetProd X (compFinset G U c))
            (finsetProd X ((Finset.univ \ U) \ compFinset G U c)) (finsetProd X U) := rfl

/-- Characterization of `HasCutsetProp`. -/
@[simp, grind =] lemma hasCutsetProp_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {indep : M → M → M → Prop} {X : Fin n → M} :
    HasCutsetProp G indep X ↔
      ∀ U : Finset (Fin n), IsCutset G U →
        ∀ c : (complGraph G U).ConnectedComponent,
          indep (finsetProd X (compFinset G U c))
            (finsetProd X ((Finset.univ \ U) \ compFinset G U c)) (finsetProd X U) := Iff.rfl

private lemma compl_sdiff_compFinset_eq_biUnion {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (i : Fin (Nat.card (complGraph G U).ConnectedComponent)) :
    (Finset.univ \ U) \ compFinset G U (complCompEquiv G U i) =
      (Finset.univ.erase i).biUnion fun j ↦ compFinset G U (complCompEquiv G U j) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase, mem_compFinset_iff]
  constructor
  · rintro ⟨hvU, hnc⟩
    let c := (complGraph G U).connectedComponentMk
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩⟩
    refine ⟨(complCompEquiv G U).symm c, ⟨fun h ↦ hnc ⟨hvU, ?_⟩, trivial⟩,
      hvU, ((complCompEquiv G U).apply_symm_apply c).symm⟩
    rw [← h, Equiv.apply_symm_apply]
  · rintro ⟨j, ⟨hne, _⟩, hvU, hc⟩
    refine ⟨hvU, fun ⟨_, heq⟩ ↦ hne ((complCompEquiv G U).injective (hc.symm.trans heq))⟩

private lemma compl_sdiff_compFinset_eq_erase {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) [Fintype (complGraph G U).ConnectedComponent]
    [DecidableEq (complGraph G U).ConnectedComponent]
    (c : (complGraph G U).ConnectedComponent) :
    (Finset.univ \ U) \ compFinset G U c = (Finset.univ.erase c).biUnion (compFinset G U) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase, mem_compFinset_iff]
  exact ⟨fun ⟨hvU, hnc⟩ ↦ ⟨_, ⟨fun h ↦ hnc ⟨hvU, h⟩, trivial⟩, hvU, rfl⟩,
    fun ⟨_, ⟨hne, _⟩, hvU, hc⟩ ↦ ⟨hvU, fun ⟨_, heq⟩ ↦ hne (hc.symm.trans heq)⟩⟩

private lemma prod_biUnion_complCompEquiv {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (X : Fin n → M)
    (I : Finset (Fin (Nat.card (complGraph G U).ConnectedComponent))) :
    finsetProd X (I.biUnion fun j ↦ compFinset G U (complCompEquiv G U j)) =
      ∏ j ∈ I, finsetProd X ((cutsetCondPartition G U).L j) := by
  simp only [finsetProd_def, cutsetCondPartition_L]
  exact Finset.prod_biUnion fun j₁ _ j₂ _ hne ↦
    compFinset_disjoint G U ((complCompEquiv G U).injective.ne hne)

/-- Bridge from `HasCutsetProp` to `IsFCMI` over `cutsetCondPartition G U`. -/
theorem hasCutsetProp_iff_condPartition {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) :
    HasCutsetProp G indep X ↔
      ∀ U : Finset (Fin n), IsCutset G U → IsFCMI indep X (cutsetCondPartition G U) := by
  refine forall₂_congr fun U _ ↦ ?_
  rw [isFCMI_iff, isCondMutIndep_iff]
  constructor
  · intro h i
    have hi := h (complCompEquiv G U i)
    rwa [compl_sdiff_compFinset_eq_biUnion, prod_biUnion_complCompEquiv] at hi
  · intro h c
    have hi := h ((complCompEquiv G U).symm c)
    rw [cutsetCondPartition_L, Equiv.apply_symm_apply, cutsetCondPartition_J] at hi
    change indep _ (∏ j ∈ Finset.univ.erase ((complCompEquiv G U).symm c),
      finsetProd X ((cutsetCondPartition G U).L j)) _ at hi
    rwa [← prod_biUnion_complCompEquiv, ← compl_sdiff_compFinset_eq_biUnion,
      Equiv.apply_symm_apply] at hi

/-- Bridge from `HasCutsetProp` to `IsCondMutIndepOn` over `ConnectedComponent`. -/
theorem hasCutsetProp_iff_isCondMutIndepOn {n : ℕ} (G : SimpleGraph (Fin n))
    (indep : M → M → M → Prop) (X : Fin n → M) :
    HasCutsetProp G indep X ↔
      ∀ (U : Finset (Fin n)) [Fintype (complGraph G U).ConnectedComponent]
        [DecidableEq (complGraph G U).ConnectedComponent],
        IsCutset G U →
          IsCondMutIndepOn indep
            (fun c : (complGraph G U).ConnectedComponent ↦ finsetProd X (compFinset G U c))
            (finsetProd X U) := by
  constructor
  · intro h U _ _ hU c
    have hc := h U hU c
    rw [compl_sdiff_compFinset_eq_erase] at hc
    have hprod : finsetProd X ((Finset.univ.erase c).biUnion (compFinset G U)) =
        ∏ d ∈ Finset.univ.erase c, finsetProd X (compFinset G U d) := by
      simp only [finsetProd_def]
      exact Finset.prod_biUnion fun d₁ _ d₂ _ hne ↦ compFinset_disjoint G U hne
    rwa [hprod] at hc
  · intro h U hU c
    classical
    let _ : Fintype (complGraph G U).ConnectedComponent := Fintype.ofFinite _
    let _ : DecidableEq (complGraph G U).ConnectedComponent := Classical.decEq _
    have hc := h U hU c
    have hprod : ∏ d ∈ Finset.univ.erase c, finsetProd X (compFinset G U d) =
        finsetProd X ((Finset.univ \ U) \ compFinset G U c) := by
      rw [compl_sdiff_compFinset_eq_erase]
      simp only [finsetProd_def]
      exact (Finset.prod_biUnion fun d₁ _ d₂ _ hne ↦ compFinset_disjoint G U hne).symm
    rwa [hprod] at hc

/-- Equivalence of the global Markov property and the cutset property
(`pro:equivalence_global_markov`). -/
theorem isSeparoidMRF_iff_hasCutsetProp {n : ℕ}
    (hsep : IsSeparoid indep) (G : SimpleGraph (Fin n)) (X : Fin n → M) :
    IsSeparoidMRF G indep X ↔ HasCutsetProp G indep X := by
  constructor
  · intro hMRF U _ c
    have hdisj_12 : Disjoint (compFinset G U c) ((Finset.univ \ U) \ compFinset G U c) :=
      disjoint_sdiff_self_right
    have hdisj_1U : Disjoint (compFinset G U c) U :=
      (disjoint_compFinset_left G U c).symm
    have hdisj_2U : Disjoint ((Finset.univ \ U) \ compFinset G U c) U := by
      rw [Finset.disjoint_left]
      intro v hv hvU
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 hvU
    have hsep_c : G.SetSeparates ((compFinset G U c : Finset (Fin n)) : Set (Fin n))
        (((Finset.univ \ U) \ compFinset G U c : Finset (Fin n)) : Set (Fin n))
        (U : Set (Fin n)) := by
      rw [SimpleGraph.setSeparates_iff]
      rintro a ha b hb p
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
        mem_compFinset_iff] at ha hb
      obtain ⟨haU, haC⟩ := ha
      obtain ⟨hbU, hnbC⟩ := hb
      by_contra! hp
      have hp_mem : ∀ v ∈ p.support, v ∈ ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n)) :=
        fun v hv ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hp v hv⟩
      have hreach : (complGraph G U).Reachable
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haU⟩⟩
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbU⟩⟩ :=
        ⟨p.induce _ hp_mem⟩
      exact hnbC ⟨hbU, (SimpleGraph.ConnectedComponent.sound hreach.symm).trans haC⟩
    exact (isSeparoidMRF_iff_finset G indep X).mp hMRF hdisj_12 hdisj_1U hdisj_2U hsep_c
  · intro hcut
    rw [isSeparoidMRF_iff_finset]
    intro A B C hAB hAC hBC hsepG
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · rw [finsetProd_empty]; exact hsep.one_left _ _
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · rw [finsetProd_empty]; exact hsep.one_right _ _
    have hC_cut : IsCutset G C := isCutset_of_separates_nonempty G hAne hBne hAC hBC hsepG
    let e := complCompEquiv G C
    let q := Nat.card (complGraph G C).ConnectedComponent
    let I₁ : Finset (Fin q) := Finset.univ.filter fun i ↦ ¬ Disjoint A (compFinset G C (e i))
    let I₂ : Finset (Fin q) := Finset.univ.filter fun i ↦ ¬ Disjoint B (compFinset G C (e i))
    have hI₁₂ : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨a, haA, hac⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi₁).2
      obtain ⟨b, hbB, hbc⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi₂).2
      rw [mem_compFinset_iff] at hac hbc
      obtain ⟨haC, ha_eq⟩ := hac
      obtain ⟨hbC, hb_eq⟩ := hbc
      have hreach : (complGraph G C).Reachable
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haC⟩⟩
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp (ha_eq.trans hb_eq.symm)
      exact (complGraph_reachable_iff_not_separates G C haC hbC).mp hreach
        ((hsepG.mono_left (Set.singleton_subset_iff.mpr haA)).mono_right
          (Set.singleton_subset_iff.mpr hbB))
    have hA_sub : A ⊆ I₁.biUnion fun i ↦ compFinset G C (e i) := by
      intro a haA
      have haC : a ∉ C := Finset.disjoint_left.mp hAC haA
      let c := (complGraph G C).connectedComponentMk
        ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haC⟩⟩
      have hac : a ∈ compFinset G C (e (e.symm c)) :=
        mem_compFinset_iff.mpr ⟨haC, (e.apply_symm_apply c).symm⟩
      exact Finset.mem_biUnion.mpr ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.not_disjoint_iff.mpr ⟨a, haA, hac⟩⟩, hac⟩
    have hB_sub : B ⊆ I₂.biUnion fun i ↦ compFinset G C (e i) := by
      intro b hbB
      have hbC : b ∉ C := Finset.disjoint_left.mp hBC hbB
      let c := (complGraph G C).connectedComponentMk
        ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩⟩
      have hbc : b ∈ compFinset G C (e (e.symm c)) :=
        mem_compFinset_iff.mpr ⟨hbC, (e.apply_symm_apply c).symm⟩
      exact Finset.mem_biUnion.mpr ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.not_disjoint_iff.mpr ⟨b, hbB, hbc⟩⟩, hbc⟩
    have hfcmi := (hasCutsetProp_iff_condPartition G indep X).mp hcut C hC_cut
    have hcm := (isCondMutIndep_iff_isCondMutIndepOn _ _).mp (isFCMI_iff.mp hfcmi)
    have hind := hcm.prod hsep hI₁₂
    rw [← prod_biUnion_complCompEquiv, ← prod_biUnion_complCompEquiv, cutsetCondPartition_J] at hind
    have hsplit₁ : finsetProd X (I₁.biUnion fun i ↦ compFinset G C (e i)) =
        finsetProd X ((I₁.biUnion fun i ↦ compFinset G C (e i)) \ A) * finsetProd X A := by
      simp only [finsetProd_def, Finset.prod_sdiff hA_sub]
    have hsplit₂ : finsetProd X (I₂.biUnion fun i ↦ compFinset G C (e i)) =
        finsetProd X ((I₂.biUnion fun i ↦ compFinset G C (e i)) \ B) * finsetProd X B := by
      simp only [finsetProd_def, Finset.prod_sdiff hB_sub]
    rw [hsplit₁, hsplit₂] at hind
    exact hsep.decomp_right (hsep.decomp hind)

end CutsetsAndMRF

section MarkovChains

variable {M : Type*} [CommMonoid M] {indep : M → M → M → Prop}

/-- Markov chain predicate for `X : Fin n → M` with respect to `indep` (`def:markov_chain`):
for every `i` with `1 ≤ i.val`, `X_i` is independent of `X_{< i - 1}` given `X_{i - 1}`. -/
def IsSeparoidMarkovChain {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M) : Prop :=
  ∀ i : Fin n, 1 ≤ i.val →
    indep (X i) (finsetProd X (Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < i.val)))
      (X ⟨i.val - 1, by omega⟩)

/-- Definitional equality for `IsSeparoidMarkovChain`. -/
lemma isSeparoidMarkovChain_def {n : ℕ} (indep : M → M → M → Prop) (X : Fin n → M) :
    IsSeparoidMarkovChain indep X =
      ∀ i : Fin n, 1 ≤ i.val →
        indep (X i) (finsetProd X (Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < i.val)))
          (X ⟨i.val - 1, by omega⟩) := rfl

/-- Characterization of `IsSeparoidMarkovChain`. -/
@[simp, grind =] lemma isSeparoidMarkovChain_iff {n : ℕ} {indep : M → M → M → Prop}
    {X : Fin n → M} :
    IsSeparoidMarkovChain indep X ↔
      ∀ i : Fin n, 1 ≤ i.val →
        indep (X i) (finsetProd X (Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < i.val)))
          (X ⟨i.val - 1, by omega⟩) := Iff.rfl

/-- Every 3-tuple `![A, B, C]` forms a separoid Markov chain iff `indep C A B`. -/
theorem isSeparoidMarkovChain_three_iff (hsep : IsSeparoid indep) (A B C : M) :
    IsSeparoidMarkovChain indep ![A, B, C] ↔ indep C A B := by
  constructor
  · intro h
    have h2 := h 2 (by decide)
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j.val + 1 < (2 : Fin 3).val) = {0} := by
      decide
    rw [hfilt, finsetProd_singleton] at h2
    exact h2
  · intro h i hi
    fin_cases i <;> dsimp only at hi ⊢
    · exact absurd hi (by decide)
    · have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j.val + 1 < 1) = ∅ := by decide
      rw [hfilt, finsetProd_empty]
      exact hsep.one_right _ _
    · have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j.val + 1 < 2) = {0} := by decide
      rw [hfilt, finsetProd_singleton]
      exact h

private lemma isSeparoidMarkovChain_forward_aux {n : ℕ} (hsep : IsSeparoid indep)
    {X : Fin n → M} (h1 : IsSeparoidMarkovChain indep X) (i : Fin n) (hi : i.val + 1 < n) :
    indep (finsetProd X (Finset.univ.filter fun j : Fin n ↦ i.val < j.val))
      (finsetProd X (Finset.univ.filter fun j : Fin n ↦ j.val < i.val)) (X i) := by
  let Past : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < i.val
  have hstep : ∀ l : ℕ, i.val + 1 ≤ l → l ≤ n →
      indep (finsetProd X (Finset.univ.filter fun j : Fin n ↦ i.val < j.val ∧ j.val < l))
        (finsetProd X Past) (X i) := by
    intro l hil hln
    induction l with
    | zero => omega
    | succ l ih =>
      rcases eq_or_lt_of_le hil with heq | hil_lt
      · have hemp : Finset.univ.filter (fun j : Fin n ↦ i.val < j.val ∧ j.val < l + 1) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]; omega
        rw [hemp, finsetProd_empty]; exact hsep.one_left _ _
      · have hih := ih (by omega) (by omega)
        let k : Fin n := ⟨l, by omega⟩
        let Mid : Finset (Fin n) :=
          Finset.univ.filter fun j : Fin n ↦ i.val < j.val ∧ j.val < l
        have hkMid : k ∉ Mid := by
          simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, not_and, k]; omega
        have hMid_succ : (Finset.univ.filter fun j : Fin n ↦ i.val < j.val ∧ j.val < l + 1) =
            insert k Mid := by
          ext j
          simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k]
          omega
        rcases eq_or_lt_of_le (show i.val + 1 ≤ l by omega) with hl_eq | hl_gt
        · have hk1 := h1 k (show 1 ≤ k.val from by dsimp only [k]; omega)
          have hprev : (⟨k.val - 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp only [k]; omega)
          have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val + 1 < k.val) = Past := by
            ext j; simp only [Past, Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
          have hMid_emp : Mid = ∅ := by
            ext j; simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]; omega
          have hMid_sing :
              (Finset.univ.filter fun j : Fin n ↦ i.val < j.val ∧ j.val < l + 1) = {k} := by
            rw [hMid_succ, hMid_emp]; rfl
          rw [hMid_sing, finsetProd_singleton]
          rwa [hprev, hfilt] at hk1
        · let prev : Fin n := ⟨l - 1, by omega⟩
          have hk1 := h1 k (show 1 ≤ k.val from by dsimp only [k]; omega)
          have hprev_eq : (⟨k.val - 1, by omega⟩ : Fin n) = prev := rfl
          have hprev_mem : prev ∈ Mid := by
            simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, prev]; omega
          let Mid' : Finset (Fin n) := Mid.erase prev
          have hMid_split : Mid = insert prev Mid' := (Finset.insert_erase hprev_mem).symm
          have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < k.val) =
              Past ∪ insert i Mid' := by
            ext j
            simp only [Past, Mid', Mid, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff, k, prev]
            omega
          have hdisj_PM : Disjoint Past (insert i Mid') := by
            rw [Finset.disjoint_left]
            intro j hjP hjM
            simp only [Past, Mid', Mid, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_erase, Fin.ext_iff] at hjP hjM
            omega
          have hiM' : i ∉ Mid' := by
            simp only [Mid', Mid, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              not_and]; omega
          have hprod_k : finsetProd X (Finset.univ.filter fun j : Fin n ↦ j.val + 1 < k.val) =
              finsetProd X Past * (X i * finsetProd X Mid') := by
            rw [hfilt_eq]
            simp only [finsetProd_def]
            rw [Finset.prod_union hdisj_PM, Finset.prod_insert hiM']
          rw [hprev_eq, hprod_k] at hk1
          have hwu := hsep.weak_union_right hk1
          have hcond_eq : (X i * finsetProd X Mid') * X prev = finsetProd X Mid * X i := by
            rw [hMid_split, finsetProd_insert X (Finset.notMem_erase prev Mid)]
            ac_rfl
          rw [hcond_eq] at hwu
          rw [hMid_succ, finsetProd_insert X hkMid]
          exact hsep.contraction hwu hih
  have hfull : Finset.univ.filter (fun j : Fin n ↦ i.val < j.val ∧ j.val < n) =
      Finset.univ.filter fun j : Fin n ↦ i.val < j.val := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, and_true]
  simpa only [hfull] using hstep n (by omega) le_rfl

private lemma compFinset_pathGraph_interval {n : ℕ} (U : Finset (Fin n))
    (c : (complGraph (SimpleGraph.pathGraph n) U).ConnectedComponent)
    {a b x : Fin n} (ha : a ∈ compFinset (SimpleGraph.pathGraph n) U c)
    (hb : b ∈ compFinset (SimpleGraph.pathGraph n) U c) (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ compFinset (SimpleGraph.pathGraph n) U c := by
  obtain ⟨haU, haC⟩ := mem_compFinset_iff.mp ha
  obtain ⟨hbU, hbC⟩ := mem_compFinset_iff.mp hb
  have hreach : (complGraph (SimpleGraph.pathGraph n) U).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haU⟩⟩
      ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbU⟩⟩ :=
    SimpleGraph.ConnectedComponent.eq.mp (haC.trans hbC.symm)
  rw [complGraph_def] at hreach
  obtain ⟨w⟩ := hreach
  have hxw' : x ∈ (w.map (SimpleGraph.Embedding.induce
      ((Finset.univ \ U : Finset (Fin n)) : Set (Fin n))).toHom).support :=
    SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin n) (w.map _) hax hxb
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hxw'
  obtain ⟨⟨y, hyU⟩, hyw, rfl⟩ := hxw'
  have hy_reach : (complGraph (SimpleGraph.pathGraph n) U).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haU⟩⟩ ⟨y, hyU⟩ := by
    rw [complGraph_def]
    exact w.reachable_of_mem_support w.start_mem_support hyw
  refine mem_compFinset_iff.mpr ⟨(Finset.mem_sdiff.mp hyU).2, ?_⟩
  exact (SimpleGraph.ConnectedComponent.sound hy_reach.symm).trans haC

private lemma hasCutsetProp_pathGraph_of_future_past {n : ℕ} (hsep : IsSeparoid indep)
    {X : Fin n → M}
    (h2 : ∀ i : Fin n, i.val + 1 < n →
      indep (finsetProd X (Finset.univ.filter fun j : Fin n ↦ i.val < j.val))
        (finsetProd X (Finset.univ.filter fun j : Fin n ↦ j.val < i.val)) (X i)) :
    HasCutsetProp (SimpleGraph.pathGraph n) indep X := by
  rw [hasCutsetProp_iff_condPartition]
  intro U _
  let G := SimpleGraph.pathGraph n
  let C := (complGraph G U).ConnectedComponent
  let q := Nat.card C
  let e₀ : Fin q ≃ C := complCompEquiv G U
  let minV : C → Fin n := fun c ↦ (compFinset G U c).min' (compFinset_nonempty G U c)
  have hminV_mem : ∀ c : C, minV c ∈ compFinset G U c := fun c ↦ Finset.min'_mem _ _
  have hminV_inj : Function.Injective minV := fun c₁ c₂ h ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (compFinset_disjoint G U hne) (hminV_mem c₁) (h ▸ hminV_mem c₂)
  let S : Finset (Fin n) := Finset.univ.image fun k : Fin q ↦ minV (e₀ k)
  have hScard : S.card = q :=
    (Finset.card_image_of_injective Finset.univ
      fun k₁ k₂ h ↦ e₀.injective (hminV_inj h)).trans (Finset.card_fin q)
  let iso : Fin q ≃o S := S.orderIsoOfFin hScard
  have hinv_ex : ∀ v ∈ S, ∃ c : C, minV c = v := fun v hv ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv; exact ⟨e₀ k, hk⟩
  let invMin : S → C := fun v ↦ (hinv_ex v.1 v.2).choose
  have hinv_spec : ∀ v : S, minV (invMin v) = v.1 := fun v ↦ (hinv_ex v.1 v.2).choose_spec
  let e : Fin q ≃ C :=
    { toFun := fun i ↦ invMin (iso i)
      invFun := fun c ↦ iso.symm ⟨minV c, Finset.mem_image.mpr
        ⟨e₀.symm c, Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩⟩
      left_inv := fun i ↦ by
        dsimp only; apply iso.injective; rw [OrderIso.apply_symm_apply]
        exact Subtype.ext (hinv_spec (iso i))
      right_inv := fun c ↦ by
        dsimp only; apply hminV_inj; rw [OrderIso.apply_symm_apply]; exact hinv_spec _ }
  have he_lt : ∀ {i j : Fin q}, i < j → minV (e i) < minV (e j) := fun {i j} hij ↦ by
    change minV (invMin (iso i)) < minV (invMin (iso j))
    rw [hinv_spec, hinv_spec]
    exact iso.strictMono hij
  have hcomp_lt : ∀ {i j : Fin q}, i < j →
      ∀ v ∈ compFinset G U (e i), ∀ w ∈ compFinset G U (e j), v < w := by
    intro i j hij v hv w hw
    by_contra hnot
    have hmem : minV (e j) ∈ compFinset G U (e i) :=
      compFinset_pathGraph_interval U (e i) (hminV_mem (e i)) hv (le_of_lt (he_lt hij))
        ((Finset.min'_le _ _ hw).trans (not_lt.mp hnot))
    exact Finset.disjoint_left.mp (compFinset_disjoint G U (e.injective.ne hij.ne))
      hmem (hminV_mem (e j))
  rw [isFCMI_iff, cutsetCondPartition_J, isCondMutIndep_iff_isCondMutIndepOn]
  rw [← isCondMutIndepOn_comp_equiv ((complCompEquiv G U).trans e.symm)
    (fun i ↦ finsetProd X ((cutsetCondPartition G U).L i)) (finsetProd X U)]
  simp_rw [cutsetCondPartition_L, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [← isCondMutIndep_iff_isCondMutIndepOn, isCondMutIndep_iff_filter_lt hsep]
  intro i
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hemp : Finset.univ.filter (· < i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def, hi0]; omega
    rw [hemp, finsetProd_empty]
    exact hsep.one_right _ _
  · let i_prev : Fin q := ⟨i.val - 1, by omega⟩
    have hiprev_lt : i_prev < i := Fin.lt_def.mpr (by simp [i_prev]; omega)
    let C_prev := compFinset G U (e i_prev)
    let C_curr := compFinset G U (e i)
    let b' : Fin n := C_prev.max' (compFinset_nonempty G U (e i_prev))
    let a' : Fin n := C_curr.min' (compFinset_nonempty G U (e i))
    have hb'_mem : b' ∈ C_prev := Finset.max'_mem _ _
    have ha'_mem : a' ∈ C_curr := Finset.min'_mem _ _
    have hba : b' < a' := hcomp_lt hiprev_lt b' hb'_mem a' ha'_mem
    have hba_succ : b'.val + 1 < a'.val := by
      by_contra hnot
      have hadj : G.Adj b' a' := SimpleGraph.pathGraph_adj.mpr (Or.inl (by omega))
      obtain ⟨hbU, hbC⟩ := mem_compFinset_iff.mp hb'_mem
      obtain ⟨haU, haC⟩ := mem_compFinset_iff.mp ha'_mem
      have hreach : (complGraph G U).Reachable
          ⟨b', Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hbU⟩⟩
          ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', haU⟩⟩ :=
        SimpleGraph.Adj.reachable hadj
      exact (e.injective.ne hiprev_lt.ne)
        (hbC.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans haC))
    let u : Fin n := ⟨b'.val + 1, by omega⟩
    have hu_lt_a' : u < a' := Fin.lt_def.mpr hba_succ
    have hb'_lt_u : b' < u := Fin.lt_def.mpr (Nat.lt_succ_self b'.val)
    have hu_mem : u ∈ U := by
      by_contra huU
      have hcomp_u : u ∈ compFinset G U ((complGraph G U).connectedComponentMk
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huU⟩⟩) :=
        mem_compFinset_iff.mpr ⟨huU, rfl⟩
      let j := e.symm ((complGraph G U).connectedComponentMk
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huU⟩⟩)
      have hu_ej : u ∈ compFinset G U (e j) := by
        rw [Equiv.apply_symm_apply]; exact hcomp_u
      rcases lt_or_ge j i with hji | hij
      · have hjle : j ≤ i_prev := Fin.le_def.mpr (by
          have := Fin.lt_def.mp hji; simp only [i_prev]; omega)
        have hle_b' : u ≤ b' := by
          rcases eq_or_lt_of_le hjle with hjeq | hjlt
          · rw [hjeq] at hu_ej; exact Finset.le_max' _ _ hu_ej
          · exact le_of_lt (hcomp_lt hjlt u hu_ej b' hb'_mem)
        exact absurd (lt_of_lt_of_le hb'_lt_u hle_b') (lt_irrefl b')
      · have ha'_le_u : a' ≤ u := by
          rcases eq_or_lt_of_le hij with hieq | hilt
          · rw [← hieq] at hu_ej; exact Finset.min'_le _ _ hu_ej
          · exact le_of_lt (hcomp_lt hilt a' ha'_mem u hu_ej)
        exact absurd (lt_of_lt_of_le hu_lt_a' ha'_le_u) (lt_irrefl u)
    have hu_future := h2 u (by simp only [u]; omega)
    let U_minus : Finset (Fin n) := U.filter fun w ↦ w.val < u.val
    let U_plus : Finset (Fin n) := U.filter fun w ↦ u.val < w.val
    let Fut : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ u.val < j.val
    let Past : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < u.val
    have hU_plus_sub : U_plus ⊆ Fut := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hU_minus_sub : U_minus ⊆ Past := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hFut_split : finsetProd X Fut = finsetProd X (Fut \ U_plus) * finsetProd X U_plus := by
      simp only [finsetProd_def, Finset.prod_sdiff hU_plus_sub]
    have hPast_split : finsetProd X Past =
        finsetProd X (Past \ U_minus) * finsetProd X U_minus := by
      simp only [finsetProd_def, Finset.prod_sdiff hU_minus_sub]
    rw [hFut_split, hPast_split] at hu_future
    have hwu2 := hsep.weak_union_right (hsep.weak_union hu_future)
    have hCcurr_sub : C_curr ⊆ Fut \ U_plus := by
      intro v hv
      have hvU : v ∉ U := Finset.disjoint_right.mp (disjoint_compFinset_left G U (e i)) hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact Fin.lt_def.mp (lt_of_lt_of_le hu_lt_a' (Finset.min'_le _ _ hv))
      · exact fun h ↦ hvU (Finset.mem_filter.mp h).1
    let PastComp : Finset (Fin n) :=
      (Finset.univ.filter (· < i)).biUnion fun j ↦ compFinset G U (e j)
    have hPastComp_sub : PastComp ⊆ Past \ U_minus := by
      intro v hv
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have hjle : j ≤ i_prev := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hji; simp only [i_prev]; omega)
      have hvb' : v ≤ b' := by
        rcases eq_or_lt_of_le hjle with hjeq | hjlt
        · rw [hjeq] at hvj; exact Finset.le_max' _ _ hvj
        · exact le_of_lt (hcomp_lt hjlt v hvj b' hb'_mem)
      have hvU : v ∉ U := Finset.disjoint_right.mp (disjoint_compFinset_left G U (e j)) hvj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact Fin.lt_def.mp (lt_of_le_of_lt hvb' hb'_lt_u)
      · exact fun h ↦ hvU (Finset.mem_filter.mp h).1
    have hsplit_L : finsetProd X (Fut \ U_plus) =
        finsetProd X ((Fut \ U_plus) \ C_curr) * finsetProd X C_curr := by
      simp only [finsetProd_def, Finset.prod_sdiff hCcurr_sub]
    have hsplit_R : finsetProd X (Past \ U_minus) =
        finsetProd X ((Past \ U_minus) \ PastComp) * finsetProd X PastComp := by
      simp only [finsetProd_def, Finset.prod_sdiff hPastComp_sub]
    have hU_eq : U = insert u (U_minus ∪ U_plus) := by
      ext w
      simp only [U_minus, U_plus, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Fin.ext_iff]
      constructor
      · intro hwU
        rcases lt_trichotomy w.val u.val with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hwU, hlt⟩)
        · exact Or.inl heq
        · exact Or.inr (Or.inr ⟨hwU, hgt⟩)
      · rintro (heq | ⟨hwU, _⟩ | ⟨hwU, _⟩)
        exacts [Fin.ext heq ▸ hu_mem, hwU, hwU]
    have hdisj_Ump : Disjoint U_minus U_plus := by
      rw [Finset.disjoint_left]
      intro w h1 h2; simp only [U_minus, U_plus, Finset.mem_filter] at h1 h2; omega
    have hu_nmem : u ∉ U_minus ∪ U_plus := by
      simp only [U_minus, U_plus, Finset.mem_union, Finset.mem_filter, not_or, not_and]
      exact ⟨fun _ ↦ lt_irrefl _, fun _ ↦ lt_irrefl _⟩
    have hU_prod : finsetProd X U_minus * (finsetProd X U_plus * X u) = finsetProd X U := by
      conv_rhs => rw [hU_eq]
      rw [finsetProd_insert X hu_nmem]
      simp only [finsetProd_def, Finset.prod_union hdisj_Ump]
      ac_rfl
    rw [hsplit_L, hsplit_R, hU_prod] at hwu2
    have hres := hsep.decomp_right (hsep.decomp hwu2)
    have hPastComp_prod : finsetProd X PastComp =
        finsetProd (fun j ↦ finsetProd X (compFinset G U (e j))) (Finset.univ.filter (· < i)) := by
      simp only [PastComp, finsetProd_def]
      exact Finset.prod_biUnion fun j₁ _ j₂ _ hne ↦ compFinset_disjoint G U (e.injective.ne hne)
    rwa [hPastComp_prod] at hres

/-- Forward vs. future-past characterization of separoid Markov chains. -/
theorem isSeparoidMarkovChain_iff_future_past {n : ℕ} (hsep : IsSeparoid indep)
    (X : Fin n → M) :
    IsSeparoidMarkovChain indep X ↔
      ∀ i : Fin n, i.val + 1 < n →
        indep (finsetProd X (Finset.univ.filter fun j : Fin n ↦ i.val < j.val))
          (finsetProd X (Finset.univ.filter fun j : Fin n ↦ j.val < i.val)) (X i) := by
  refine ⟨fun h i hi ↦ isSeparoidMarkovChain_forward_aux hsep h i hi, fun h i hi ↦ ?_⟩
  let u : Fin n := ⟨i.val - 1, by omega⟩
  have hu := h u (by simp only [u]; omega)
  have hsub_L : {i} ⊆ Finset.univ.filter (fun j : Fin n ↦ u.val < j.val) := by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u]; omega⟩
  have hfilt_R : (Finset.univ.filter fun j : Fin n ↦ j.val < u.val) =
      Finset.univ.filter fun j : Fin n ↦ j.val + 1 < i.val := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]; omega
  have hsplit_L : finsetProd X (Finset.univ.filter fun j : Fin n ↦ u.val < j.val) =
      finsetProd X ((Finset.univ.filter fun j : Fin n ↦ u.val < j.val) \ {i}) * X i := by
    simp only [finsetProd_def, ← Finset.prod_sdiff hsub_L, Finset.prod_singleton]
  rw [hsplit_L, hfilt_R] at hu
  exact hsep.decomp hu

/-- Equivalence between `IsSeparoidMarkovChain` and `IsSeparoidMRF (SimpleGraph.pathGraph n)`. -/
theorem isSeparoidMarkovChain_iff_isSeparoidMRF {n : ℕ}
    (hsep : IsSeparoid indep) (X : Fin n → M) :
    IsSeparoidMarkovChain indep X ↔ IsSeparoidMRF (SimpleGraph.pathGraph n) indep X := by
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · exact (isSeparoidMRF_iff_hasCutsetProp hsep _ X).mpr
      (hasCutsetProp_pathGraph_of_future_past hsep
        ((isSeparoidMarkovChain_iff_future_past hsep X).mp h))
  · let A : Finset (Fin n) := {i}
    let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val + 1 < i.val
    let u : Fin n := ⟨i.val - 1, by omega⟩
    let C : Finset (Fin n) := {u}
    have hAB : Disjoint A B := Finset.disjoint_singleton_left.mpr (by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    have hAC : Disjoint A C := Finset.disjoint_singleton.mpr (by
      intro hiu; have hv := congrArg Fin.val hiu; dsimp only [u] at hv; omega)
    have hBC : Disjoint B C := Finset.disjoint_singleton_right.mpr (by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, u]; omega)
    have hsepG : (SimpleGraph.pathGraph n).SetSeparates (A : Set (Fin n)) (B : Set (Fin n))
        (C : Set (Fin n)) := by
      rw [SimpleGraph.setSeparates_iff]
      rintro a ha b hb p
      simp only [A, Finset.coe_singleton, Set.mem_singleton_iff] at ha
      subst ha
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hbu : b ≤ u := Fin.le_def.mpr (by simp only [u]; omega)
      have hui : u ≤ a := Fin.le_def.mpr (by simp only [u]; omega)
      have hu_rev : u ∈ p.reverse.support :=
        SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin n) p.reverse hbu hui
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu_rev
      exact ⟨u, hu_rev, by simp [C]⟩
    simpa only [A, C, finsetProd_singleton] using
      (isSeparoidMRF_iff_finset (SimpleGraph.pathGraph n) indep X).mp h hAB hAC hBC hsepG

/-- Bridge expressing the past–present–future condition as a 3-element Markov chain
`![finsetProd X (< i), X i, finsetProd X (> i)]`. -/
theorem isSeparoidMarkovChain_iff_forall_three {n : ℕ} (hsep : IsSeparoid indep)
    (X : Fin n → M) :
    IsSeparoidMarkovChain indep X ↔
      ∀ i : Fin n, IsSeparoidMarkovChain indep
        ![finsetProd X (Finset.univ.filter (· < i)), X i,
          finsetProd X (Finset.univ.filter (i < ·))] := by
  simp_rw [isSeparoidMarkovChain_three_iff hsep, Fin.lt_def]
  rw [isSeparoidMarkovChain_iff_future_past hsep]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i.val + 1 < n
  · exact h i hi
  · have hemp : Finset.univ.filter (fun j : Fin n ↦ i.val < j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, finsetProd_empty]
    exact hsep.one_left _ _

/-- Three-way characterization of Markov chains in a separoid
(`pro:characterization_markov_chain`). -/
theorem tfae_isSeparoidMarkovChain {n : ℕ}
    (hsep : IsSeparoid indep) (X : Fin n → M) :
    List.TFAE [
      IsSeparoidMarkovChain indep X,
      ∀ i : Fin n, i.val + 1 < n →
        indep (finsetProd X (Finset.univ.filter (fun j : Fin n ↦ i.val < j.val)))
          (finsetProd X (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val))) (X i),
      IsSeparoidMRF (SimpleGraph.pathGraph n) indep X
    ] := by
  tfae_have 1 ↔ 2 := isSeparoidMarkovChain_iff_future_past hsep X
  tfae_have 1 ↔ 3 := isSeparoidMarkovChain_iff_isSeparoidMRF hsep X
  tfae_finish

end MarkovChains

end Papers.arxiv_2407_02134
