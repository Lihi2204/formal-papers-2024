module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Akalın, M. Özkoç, "On
   $e^*$-$\theta$-$D$-sets and Related Topics", arXiv:2403.01604,
   https://arxiv.org/abs/2403.01604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01604.Preliminaries
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Counterexample to Literal Theorem 2.5 (`main.tex:129-134`)

This module constructs the regular, zero-dimensional ultrafilter double-limit topology
`ultrafilterDoubleLimitTopology` on `ℕ ⊕ Bool` and proves that:

1. `(ℕ ⊕ Bool, ultrafilterDoubleLimitTopology)` is $e^*$-regular
   (`isEStarRegularSpace_ultrafilterDoubleLimit`), serving as a non-vacuity witness for
   `IsEStarRegularSpace`;
2. the literal implication `(a) → (c)` of Theorem 2.5 (`main.tex:129-134`) fails on this space
   (`not_theorem2_5_literal`), because `({Sum.inr true})ᶜ` is $e^*$-open and contains
   `Sum.inr false`, yet contains no $e^*$-regular subset containing `Sum.inr false`.

The sharp repair replacing `$U \in e^*O(X)$` with `$U \in O(X)$` is proved in
`Papers.arxiv_2403_01604.isEStarRegularSpace_tfae_repaired`.
-/

public section

namespace Papers.arxiv_2403_01604

open Set Filter TopologicalSpace

/-- Double-limit topology on `ℕ ⊕ Bool` induced by the non-principal ultrafilter
`Filter.hyperfilter ℕ`: every `Sum.inl n` is isolated, while any open set containing
`Sum.inr false` or `Sum.inr true` must contain both and intersect `ℕ` in a member of
`Filter.hyperfilter ℕ`. -/
@[instance_reducible]
def ultrafilterDoubleLimitTopology : TopologicalSpace (ℕ ⊕ Bool) where
  IsOpen U :=
    (Sum.inr false ∈ U ∨ Sum.inr true ∈ U) →
      Sum.inr false ∈ U ∧ Sum.inr true ∈ U ∧
        {n : ℕ | Sum.inl n ∈ U} ∈ (Filter.hyperfilter ℕ : Filter ℕ)
  isOpen_univ _ := ⟨mem_univ _, mem_univ _, univ_mem⟩
  isOpen_inter U V hU hV h := by
    have hU' := hU (h.imp And.left And.left)
    have hV' := hV (h.imp And.right And.right)
    exact ⟨⟨hU'.1, hV'.1⟩, ⟨hU'.2.1, hV'.2.1⟩, Filter.inter_mem hU'.2.2 hV'.2.2⟩
  isOpen_sUnion S hS h := by
    rcases h with ⟨U, hUS, hU⟩ | ⟨U, hUS, hU⟩
    · have hU' := hS U hUS (Or.inl hU)
      exact ⟨⟨U, hUS, hU'.1⟩, ⟨U, hUS, hU'.2.1⟩,
        Filter.mem_of_superset hU'.2.2 fun n hn ↦ ⟨U, hUS, hn⟩⟩
    · have hU' := hS U hUS (Or.inr hU)
      exact ⟨⟨U, hUS, hU'.1⟩, ⟨U, hUS, hU'.2.1⟩,
        Filter.mem_of_superset hU'.2.2 fun n hn ↦ ⟨U, hUS, hn⟩⟩

private lemma isOpen_ufDL_singleton_inl (n : ℕ) :
    @IsOpen (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology {Sum.inl n} := by
  intro h
  rcases h with h | h <;> cases h

private lemma isClosed_ufDL_singleton_inl (n : ℕ) :
    @IsClosed (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology {Sum.inl n} := by
  let _ : TopologicalSpace (ℕ ⊕ Bool) := ultrafilterDoubleLimitTopology
  rw [← isOpen_compl_iff]
  intro _
  refine ⟨by simp, by simp, ?_⟩
  have hmem : ({n}ᶜ : Set ℕ) ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    Filter.compl_mem_hyperfilter_of_finite (finite_singleton n)
  convert hmem using 1
  ext m
  simp

private lemma isRegularOpen_ufDL_singleton_inl (n : ℕ) :
    @IsRegularOpen (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology {Sum.inl n} :=
  @IsClopen.isRegularOpen (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology {Sum.inl n}
    ⟨isClosed_ufDL_singleton_inl n, isOpen_ufDL_singleton_inl n⟩

private lemma isOpen_ufDL_of_mem_hyperfilter {S : Set ℕ}
    (hS : S ∈ (Filter.hyperfilter ℕ : Filter ℕ)) :
    @IsOpen (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology
      (Sum.inl '' S ∪ {Sum.inr false, Sum.inr true}) := by
  intro _
  refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_⟩
  convert hS using 1
  ext n
  simp

private lemma isDeltaClosed_ufDL_union_limits (T : Set ℕ) :
    @IsDeltaClosed (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology
      (Sum.inl '' T ∪ {Sum.inr false, Sum.inr true}) := by
  let _ : TopologicalSpace (ℕ ⊕ Bool) := ultrafilterDoubleLimitTopology
  rw [isDeltaClosed_iff, isDeltaOpen_iff]
  intro x hx
  cases x with
  | inl n =>
    refine ⟨{Sum.inl n}, isRegularOpen_ufDL_singleton_inl n, rfl, ?_⟩
    exact singleton_subset_iff.mpr hx
  | inr b =>
    cases b
    · exact False.elim (hx (Or.inr (Or.inl rfl)))
    · exact False.elim (hx (Or.inr (Or.inr rfl)))

private lemma not_isEStarOpen_ufDL_of_not_mem {V : Set (ℕ ⊕ Bool)} {b : Bool}
    (hb : Sum.inr b ∈ V)
    (hT : {n : ℕ | Sum.inl n ∈ V} ∉ (Filter.hyperfilter ℕ : Filter ℕ)) :
    ¬ @IsEStarOpen (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology V := by
  let _ : TopologicalSpace (ℕ ⊕ Bool) := ultrafilterDoubleLimitTopology
  set T : Set ℕ := {n : ℕ | Sum.inl n ∈ V}
  have hTc : Tᶜ ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hT
  set F : Set (ℕ ⊕ Bool) := Sum.inl '' T ∪ {Sum.inr false, Sum.inr true}
  have hVF : V ⊆ F := fun x hx ↦ by
    cases x with
    | inl n => exact Or.inl ⟨n, hx, rfl⟩
    | inr c => cases c <;> simp [F]
  have hdcl : deltaClosure V ⊆ F :=
    deltaClosure_minimal hVF (isDeltaClosed_ufDL_union_limits T)
  have hint : interior (deltaClosure V) ⊆ Sum.inl '' T := by
    intro x hx
    have hO : IsOpen (interior (deltaClosure V)) := isOpen_interior
    have hxF : x ∈ F := hdcl (interior_subset hx)
    cases x with
    | inl n =>
      rcases hxF with ⟨m, hm, hmn⟩ | hmem
      · cases hmn
        exact ⟨n, hm, rfl⟩
      · simp at hmem
    | inr c =>
      have hmem : Sum.inr false ∈ interior (deltaClosure V) ∨
          Sum.inr true ∈ interior (deltaClosure V) := by
        cases c
        · exact Or.inl hx
        · exact Or.inr hx
      have hU := hO hmem
      have hsub : {n : ℕ | Sum.inl n ∈ interior (deltaClosure V)} ⊆ T := fun n hn ↦ by
        rcases hdcl (interior_subset hn) with ⟨m, hm, hmn⟩ | hlim
        · cases hmn; exact hm
        · simp at hlim
      exact False.elim (hT (Filter.mem_of_superset hU.2.2 hsub))
  have hGopen : IsOpen (Sum.inl '' Tᶜ ∪ {Sum.inr false, Sum.inr true}) :=
    isOpen_ufDL_of_mem_hyperfilter hTc
  have hGdisj : Disjoint (Sum.inl '' Tᶜ ∪ {Sum.inr false, Sum.inr true}) (Sum.inl '' T) := by
    rw [Set.disjoint_left]
    rintro x (⟨n, hn, rfl⟩ | hlim) ⟨m, hm, hmn⟩
    · cases hmn; exact hn hm
    · subst hmn
      simp at hlim
  have hbnotcl : Sum.inr b ∉ closure (Sum.inl '' T) := by
    intro hcl
    have hbG : Sum.inr b ∈ Sum.inl '' Tᶜ ∪ {Sum.inr false, Sum.inr true} := by
      cases b <;> simp
    obtain ⟨y, hyG, hyT⟩ := mem_closure_iff.mp hcl _ hGopen hbG
    exact Set.disjoint_left.mp hGdisj hyG hyT
  intro hV
  exact hbnotcl (closure_mono hint (isEStarOpen_iff.mp hV hb))

/-- The ultrafilter double-limit space on `ℕ ⊕ Bool` is $e^*$-regular (in fact, regular and
zero-dimensional), serving as both a non-vacuity witness for `IsEStarRegularSpace` and the
counterexample carrier for literal Theorem 2.5. -/
theorem isEStarRegularSpace_ultrafilterDoubleLimit :
    @IsEStarRegularSpace (ℕ ⊕ Bool) ultrafilterDoubleLimitTopology := by
  let _ : TopologicalSpace (ℕ ⊕ Bool) := ultrafilterDoubleLimitTopology
  refine (isEStarRegularSpace_tfae_repaired.out 3 1).mp ?_
  intro U hU x hxU
  cases x with
  | inl n =>
    exact ⟨{Sum.inl n},
      isEStarRegular_iff.mpr
        ⟨(isOpen_ufDL_singleton_inl n).isEStarOpen,
         (isClosed_ufDL_singleton_inl n).isEStarClosed⟩,
      rfl, singleton_subset_iff.mpr hxU⟩
  | inr b =>
    have hUcl : IsClosed U := by
      rw [← isOpen_compl_iff]
      intro h
      have hmem : Sum.inr false ∈ U ∨ Sum.inr true ∈ U := by
        cases b
        · exact Or.inl hxU
        · exact Or.inr hxU
      have hU' := hU hmem
      rcases h with hc | hc
      · exact False.elim (hc hU'.1)
      · exact False.elim (hc hU'.2.1)
    exact ⟨U, isEStarRegular_iff.mpr ⟨hU.isEStarOpen, hUcl.isEStarClosed⟩, hxU, Subset.rfl⟩

/-- **Disproof of literal Theorem 2.5 `(a) → (c)`** (`main.tex:129-134`, logged in
`README.md#formalization-notes`):
There exists an $e^*$-regular topological space $X$ (namely `ultrafilterDoubleLimitTopology` on
`ℕ ⊕ Bool`) admitting an $e^*$-open set $U$ and point $x \in U$ with no $e^*$-regular subset $V$
satisfying $x \in V \subseteq U$. -/
theorem not_theorem2_5_literal :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsEStarRegularSpace X ∧
      ¬ (∀ U : Set X, IsEStarOpen U → ∀ x ∈ U,
          ∃ V : Set X, IsEStarRegular V ∧ x ∈ V ∧ V ⊆ U) := by
  refine ⟨ℕ ⊕ Bool, ultrafilterDoubleLimitTopology,
    isEStarRegularSpace_ultrafilterDoubleLimit, ?_⟩
  let _ : TopologicalSpace (ℕ ⊕ Bool) := ultrafilterDoubleLimitTopology
  intro hlit
  set W : Set (ℕ ⊕ Bool) := ({Sum.inr true} : Set (ℕ ⊕ Bool))ᶜ
  have hWdense : closure W = Set.univ := by
    refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
    rw [mem_closure_iff]
    intro O hO hxO
    cases x with
    | inl n => exact ⟨Sum.inl n, hxO, by simp [W]⟩
    | inr b =>
      have hO' := hO (by cases b <;> simp [hxO])
      exact ⟨Sum.inr false, hO'.1, by simp [W]⟩
  have hWopen : IsEStarOpen W := by
    rw [isEStarOpen_iff]
    have hdcl : deltaClosure W = Set.univ :=
      Subset.antisymm (subset_univ _) (hWdense ▸ closure_subset_deltaClosure)
    rw [hdcl, interior_univ, closure_univ]
    exact subset_univ _
  obtain ⟨V, hVreg, hpV, hVW⟩ := hlit W hWopen (Sum.inr false) (by simp [W])
  have hqnotV : Sum.inr true ∉ V := fun hq ↦ hVW hq rfl
  set T : Set ℕ := {n : ℕ | Sum.inl n ∈ V}
  by_cases hT : T ∈ (Filter.hyperfilter ℕ : Filter ℕ)
  · have hTc : {n : ℕ | Sum.inl n ∈ Vᶜ} ∉ (Filter.hyperfilter ℕ : Filter ℕ) := by
      have heq : {n : ℕ | Sum.inl n ∈ Vᶜ} = Tᶜ := rfl
      rw [heq]
      exact Ultrafilter.compl_notMem_iff.mpr hT
    exact not_isEStarOpen_ufDL_of_not_mem (b := true) hqnotV hTc
      (isEStarClosed_iff.mp (isEStarRegular_iff.mp hVreg).2)
  · exact not_isEStarOpen_ufDL_of_not_mem (b := false) hpV hT (isEStarRegular_iff.mp hVreg).1

end Papers.arxiv_2403_01604
