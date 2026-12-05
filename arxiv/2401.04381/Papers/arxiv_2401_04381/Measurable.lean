module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas H. R. de Souza, "Spaces where all
   bijections are morphisms", arXiv:2401.04381 (arXiv:2401.04381v1),
   https://arxiv.org/abs/2401.04381. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04381.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Classification of Measurable Spaces Where All Bijections Are Measurable Isomorphisms

This module formalizes the measurable-space classification results of Lucas H. R. de Souza,
*"Spaces where all bijections are morphisms"* (`arXiv:2401.04381v1`), under standard Lean axioms.

Given a measurable space $(X, \Sigma)$, we establish that every self-bijection of $X$ is a
measurable isomorphism ($\mathrm{Iso}(X) = \mathrm{bij}(X)$) if and only if $(X, \Sigma)$ is
cocardinal, i.e., there exists a cardinal $\kappa$ such that a subset $M \subseteq X$ is measurable
if and only if $\#M < \kappa$ or $\#(X \setminus M) < \kappa$. As a consequence, every self-map of
$X$ is measurable ($\mathrm{Mor}(X, X) = \mathrm{Map}(X, X)$) if and only if $\Sigma$ is either the
trivial (indiscrete) $\sigma$-algebra $\bot$ or the discrete $\sigma$-algebra $\top$. Both headline
classifications are also stated directly in Mathlib vocabulary (`X ≃ᵐ X`, `Function.Bijective`,
`Measurable`, `Set.univ`), and illustrated on concrete non-degenerate spaces on $\mathbb{R}$
equipped with the countable-cocountable $\sigma$-algebra and the standard Borel $\sigma$-algebra.

## Main declarations

- `Papers.arxiv_2401_04381.IsCoCardinalMeasurableSpace.measurable_of_bijective`,
  `Papers.arxiv_2401_04381.IsCoCardinalMeasurableSpace.isMeasurableIso_of_bijective`,
  `Papers.arxiv_2401_04381.IsCoCardinalMeasurableSpace.measurableIsoSet_eq_bijSet`,
  `Papers.arxiv_2401_04381.IsCocardinalMeasurableSpace.measurableIsoSet_eq_bijSet`: every
  self-bijection on a cocardinal measurable space is a measurable isomorphism.
- `Papers.arxiv_2401_04381`
    `.measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet`,
  `Papers.arxiv_2401_04381.measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet`: invariance of
  measurability under equal cardinality and complement cardinality when
  $\mathrm{Iso}(X) = \mathrm{bij}(X)$.
- `Papers.arxiv_2401_04381.biInter_diff_singleton_union_singleton_eq_pair`,
  `Papers.arxiv_2401_04381.biInter_diff_singleton_union_singleton_ne_singleton`,
  `Papers.arxiv_2401_04381.inter_biInter_diff_singleton_union_singleton_eq_singleton`,
  `Papers.arxiv_2401_04381.biInter_diff_singleton_union_singleton_fin3_counterexample`: exact
  evaluation, repaired intersection identity, and concrete `Fin 3` witness for the finite-case
  singleton formula.
- `Papers.arxiv_2401_04381.measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet`,
  `Papers.arxiv_2401_04381.measurableSet_of_card_lt_of_card_eq_and_compl_card_eq`: downward
  cardinal closure of measurable sets below a measurable set of cardinality $< \#X$ or below a
  measurable set with both $\#F = \#X$ and $\#(X \setminus F) = \#X$.
- `Papers.arxiv_2401_04381.measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace`,
  `Papers.arxiv_2401_04381.range_measurableEquiv_eq_setOf_bijective_iff`: classification of
  measurable spaces satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$ as cocardinal measurable spaces.
- `Papers.arxiv_2401_04381.measurableEndoSet_eq_mapEndoSet_iff`,
  `Papers.arxiv_2401_04381.setOf_measurable_eq_univ_iff`: classification of measurable spaces
  satisfying $\mathrm{Mor}(X, X) = \mathrm{Map}(X, X)$ as trivial or discrete $\sigma$-algebras.
- `Papers.arxiv_2401_04381.measurableIsoSet_countableCocountable_eq_bijSet`,
  `Papers.arxiv_2401_04381.measurableIsoSet_countableCocountable_real_eq_bijSet`,
  `Papers.arxiv_2401_04381.countableCocountable_real_ne_bot`,
  `Papers.arxiv_2401_04381.countableCocountable_real_ne_top`,
  `Papers.arxiv_2401_04381.measurableEndoSet_countableCocountable_real_ne_mapEndoSet`,
  `Papers.arxiv_2401_04381.borel_real_ne_top`,
  `Papers.arxiv_2401_04381.not_isCocardinalMeasurableSpace_real`,
  `Papers.arxiv_2401_04381.measurableIsoSet_ne_bijSet_real`,
  `Papers.arxiv_2401_04381.measurableEndoSet_ne_mapEndoSet_real`: concrete separation and
  non-vacuity witnesses on $(\mathbb{R}, \bm{\Sigma}_{\mathrm{cc}}(\mathbb{R}))$ and standard Borel
  $\mathbb{R}$.

## Source correspondence

In `main.tex` (`arXiv:2401.04381v1`):

- Section 3, Lemma 4 (`\label{samecardinalityismeasurable}`, lines 192–196):
  `measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet`,
  `measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet`.
- Section 3, Lemma 5 (`\label{lesscardinalityismeasurable}`, lines 198–208):
  `measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet`, together with
  `biInter_diff_singleton_union_singleton_eq_pair`,
  `biInter_diff_singleton_union_singleton_ne_singleton`,
  `inter_biInter_diff_singleton_union_singleton_eq_singleton`, and
  `biInter_diff_singleton_union_singleton_fin3_counterexample`.
- Section 3, Lemma 6 (`\label{secondlesscardinalityismeasurable}`, lines 210–214):
  `measurableSet_of_card_lt_of_card_eq_and_compl_card_eq`.
- Section 1, Theorem 2 (lines 96–97) and Section 3, Theorem 2 (lines 216–252):
  `IsCoCardinalMeasurableSpace.isMeasurableIso_of_bijective`,
  `IsCoCardinalMeasurableSpace.measurableIsoSet_eq_bijSet`,
  `IsCocardinalMeasurableSpace.measurableIsoSet_eq_bijSet`,
  `measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace`,
  `range_measurableEquiv_eq_setOf_bijective_iff`.
- Section 1, Corollary 2 (lines 101–104) and Section 3, Corollary 2 (lines 254–258):
  `measurableIsoSet_eq_bijSet_of_measurableEndoSet_eq_mapEndoSet`,
  `measurableEndoSet_eq_mapEndoSet_iff`,
  `setOf_measurable_eq_univ_iff`.

## Formalization Notes

- Section 3, proof of Lemma 5 (`\label{lesscardinalityismeasurable}`, `arXiv:2401.04381v1`,
  `main.tex` line 203): in the finite case, for $x \in F$ and $y \in X \setminus F$, the text
  writes $\{x\} = \bigcap_{z \in F - \{x\}} (F - \{z\}) \cup \{y\}$. Whenever $F \setminus \{x\}$
  is nonempty (i.e., $\#F \ge 2$), the point $y$ belongs to every factor $(F - \{z\}) \cup \{y\}$,
  so the intersection evaluates to the two-element set $\{x, y\} \ne \{x\}$
  (`biInter_diff_singleton_union_singleton_eq_pair`,
  `biInter_diff_singleton_union_singleton_fin3_counterexample`; when $F = \{x\}$, the index set
  $F \setminus \{x\}$ is empty and the empty intersection in $X$ is $X$). Since $F \in \Sigma$ and
  $y \notin F$, intersecting with $F$ yields the exact identity
  $F \cap \bigcap_{z \in F - \{x\}} ((F - \{z\}) \cup \{y\}) = \{x\}$ for all finite $F \in \Sigma$
  (`inter_biInter_diff_singleton_union_singleton_eq_singleton`), so $\{x\} \in \Sigma$ and the
  statement of Lemma 5 holds verbatim without modification.
-/

public section

open Cardinal Set
open scoped MeasureTheory

namespace Papers.arxiv_2401_04381

universe u

/-! ### Forward cocardinal direction -/

section ForwardDirection

/-- On a measurable space carrying the $\kappa$-co-$\kappa$ $\sigma$-algebra, every bijective
self-map $f : X \to X$ is measurable. -/
theorem IsCoCardinalMeasurableSpace.measurable_of_bijective {X : Type u} [MeasurableSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalMeasurableSpace X κ) {f : X → X}
    (hf : Function.Bijective f) : Measurable f := by
  let e : X ≃ X := Equiv.ofBijective f hf
  intro M hM
  have hpre : f ⁻¹' M = e.symm '' M := by
    ext x
    simp [e, Equiv.image_symm_eq_preimage]
  have hprec : (f ⁻¹' M)ᶜ = e.symm '' Mᶜ := by
    ext x
    simp [e, Equiv.image_symm_eq_preimage]
  rw [h.measurableSet_iff] at hM ⊢
  rw [hprec, hpre, Cardinal.mk_image_eq e.symm.injective, Cardinal.mk_image_eq e.symm.injective]
  exact hM

/-- On a measurable space carrying the $\kappa$-co-$\kappa$ $\sigma$-algebra, every bijective
self-map $f : X \to X$ is a measurable isomorphism. -/
theorem IsCoCardinalMeasurableSpace.isMeasurableIso_of_bijective {X : Type u} [MeasurableSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalMeasurableSpace X κ) {f : X → X}
    (hf : Function.Bijective f) : IsMeasurableIso f := by
  let e : X ≃ X := Equiv.ofBijective f hf
  rw [isMeasurableIso_iff]
  exact ⟨e.symm, h.measurable_of_bijective hf, h.measurable_of_bijective e.symm.bijective,
    e.left_inv, e.right_inv⟩

/-- On a measurable space carrying the $\kappa$-co-$\kappa$ $\sigma$-algebra, the set of measurable
self-isomorphisms coincides with the set of all self-bijections:
$\mathrm{Iso}(X) = \mathrm{bij}(X)$. -/
theorem IsCoCardinalMeasurableSpace.measurableIsoSet_eq_bijSet {X : Type u} [MeasurableSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalMeasurableSpace X κ) :
    measurableIsoSet X = bijSet X :=
  measurableIsoSet_eq_bijSet_iff.mpr fun _ hf ↦ h.isMeasurableIso_of_bijective hf

/-- On every cocardinal measurable space $X$, $\mathrm{Iso}(X) = \mathrm{bij}(X)$. -/
theorem IsCocardinalMeasurableSpace.measurableIsoSet_eq_bijSet {X : Type u} [MeasurableSpace X]
    (h : IsCocardinalMeasurableSpace X) :
    measurableIsoSet X = bijSet X := by
  rw [isCocardinalMeasurableSpace_iff] at h
  rcases h with ⟨_, hκ⟩
  exact hκ.measurableIsoSet_eq_bijSet

end ForwardDirection

/-! ### Equicardinal and downward cardinal measurability lemmas -/

section CardinalClosureLemmas

/-- In a measurable space $(X, \Sigma)$ satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$, if
$F \in \Sigma$ and $F' \subseteq X$ satisfy $\#F = \#F'$ and
$\#(X \setminus F) = \#(X \setminus F')$, then $F' \in \Sigma$. -/
theorem measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet {X : Type u}
    [MeasurableSpace X] (hIso : measurableIsoSet X = bijSet X) {F F' : Set X}
    (hF : MeasurableSet F) (hFF' : #F = #F') (hFc : #(Fᶜ : Set X) = #(F'ᶜ : Set X)) :
    MeasurableSet F' := by
  obtain ⟨e, he_img, -⟩ := exists_equiv_image_eq_of_card_eq_and_compl_card_eq hFF' hFc
  have he_iso : IsMeasurableIso (e : X → X) := measurableIsoSet_eq_bijSet_iff.mp hIso e e.bijective
  obtain ⟨g, -, hgm, hleft, hright⟩ := isMeasurableIso_iff.mp he_iso
  have hpre : g ⁻¹' F = F' := by
    rw [← he_img]
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hy ↦ ⟨g y, hy, hright y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rwa [hleft x]
  exact hpre ▸ hgm hF

/-- In a measurable space $(X, \Sigma)$ satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$, if
$F \in \Sigma$ satisfies $\#F < \#X$ and $F' \subseteq X$ satisfies $\#F = \#F'$, then
$F' \in \Sigma$. -/
theorem measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet {X : Type u}
    [MeasurableSpace X] (hIso : measurableIsoSet X = bijSet X) {F F' : Set X}
    (hF : MeasurableSet F) (hFX : #F < #X) (hFF' : #F = #F') : MeasurableSet F' :=
  measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet hIso hF hFF'
    (card_compl_eq_of_card_eq_of_lt hFX hFF')

/-- For $x \in F$, $y \in X \setminus F$, and nonempty $F \setminus \{x\}$, the intersection
$\bigcap_{z \in F \setminus \{x\}} ((F \setminus \{z\}) \cup \{y\})$ equals the two-element set
$\{x, y\}$. -/
theorem biInter_diff_singleton_union_singleton_eq_pair {X : Type u} {F : Set X} {x y : X}
    (hx : x ∈ F) (hy : y ∈ Fᶜ) (hne : (F \ {x}).Nonempty) :
    (⋂ z ∈ F \ {x}, (F \ {z}) ∪ {y}) = {x, y} := by
  ext w
  simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨z₀, hz₀F, hz₀x⟩ := hne
    rcases hw z₀ ⟨hz₀F, hz₀x⟩ with ⟨hwF, -⟩ | rfl
    · refine Or.inl ?_
      by_contra hwx
      rcases hw w ⟨hwF, hwx⟩ with ⟨-, hww⟩ | rfl
      · exact hww rfl
      · exact hy hwF
    · exact Or.inr rfl
  · rintro (rfl | rfl) z ⟨_, hzx⟩
    · exact Or.inl ⟨hx, Ne.symm hzx⟩
    · exact Or.inr rfl

/-- Under $x \in F$, $y \in X \setminus F$, and nonempty $F \setminus \{x\}$, the un-intersected
family $\bigcap_{z \in F \setminus \{x\}} ((F \setminus \{z\}) \cup \{y\})$ never equals the
singleton $\{x\}$. -/
theorem biInter_diff_singleton_union_singleton_ne_singleton {X : Type u} {F : Set X} {x y : X}
    (hx : x ∈ F) (hy : y ∈ Fᶜ) (hne : (F \ {x}).Nonempty) :
    (⋂ z ∈ F \ {x}, (F \ {z}) ∪ {y}) ≠ {x} := by
  rw [biInter_diff_singleton_union_singleton_eq_pair hx hy hne]
  intro heq
  have hy_mem : y ∈ ({x, y} : Set X) := Set.mem_insert_of_mem x (Set.mem_singleton y)
  rw [heq, Set.mem_singleton_iff] at hy_mem
  exact hy (hy_mem ▸ hx)

/-- Repaired singleton identity: for any $x \in F$ and $y \in X \setminus F$, intersecting
$\bigcap_{z \in F \setminus \{x\}} ((F \setminus \{z\}) \cup \{y\})$ with $F$ yields $\{x\}$
(uniformly whether $F = \{x\}$ or $F \setminus \{x\}$ is nonempty). -/
theorem inter_biInter_diff_singleton_union_singleton_eq_singleton {X : Type u} {F : Set X}
    {x y : X} (hx : x ∈ F) (hy : y ∈ Fᶜ) :
    F ∩ (⋂ z ∈ F \ {x}, (F \ {z}) ∪ {y}) = {x} := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hwF, hwI⟩
    by_contra hwx
    rcases hwI w ⟨hwF, hwx⟩ with ⟨-, hww⟩ | rfl
    · exact hww rfl
    · exact hy hwF
  · rintro rfl
    exact ⟨hx, fun z ⟨_, hzx⟩ ↦ Or.inl ⟨hx, Ne.symm hzx⟩⟩

/-- Concrete non-degenerate witness on `Fin 3` (equipped with the discrete $\sigma$-algebra `⊤`)
satisfying all local hypotheses of the finite-case singleton argument — namely
$\mathrm{Iso}(\mathrm{Fin}\,3) = \mathrm{bij}(\mathrm{Fin}\,3)$, $F = \{0, 1\}$ measurable and
finite with $\#F < \#(\mathrm{Fin}\,3)$, $(F \setminus \{0\})$ nonempty, $0 \in F$, and
$2 \in F^c$ — for which
$\bigcap_{z \in F \setminus \{0\}} ((F \setminus \{z\}) \cup \{2\}) \ne \{0\}$. -/
theorem biInter_diff_singleton_union_singleton_fin3_counterexample :
    let F : Set (Fin 3) := {0, 1}
    let x : Fin 3 := 0
    let y : Fin 3 := 2
    measurableIsoSet (Fin 3) = bijSet (Fin 3) ∧
      MeasurableSet F ∧
      F.Finite ∧
      #F < #(Fin 3) ∧
      (F \ {x}).Nonempty ∧
      x ∈ F ∧
      y ∈ Fᶜ ∧
      (⋂ z ∈ F \ {x}, (F \ {z}) ∪ {y}) ≠ {x} := by
  dsimp only
  have hIso : measurableIsoSet (Fin 3) = bijSet (Fin 3) :=
    (isCocardinalMeasurableSpace_top (Fin 3)).measurableIsoSet_eq_bijSet
  have hx : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have hy : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3))ᶜ := by decide
  have hne : (({0, 1} : Set (Fin 3)) \ {0}).Nonempty := ⟨1, by decide⟩
  have hcard : #({0, 1} : Set (Fin 3)) < #(Fin 3) := by
    have hnot : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := hy
    have hssub : ({0, 1} : Set (Fin 3)) ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr fun heq ↦ hnot (heq ▸ Set.mem_univ _)
    have hncard := Set.ncard_lt_ncard hssub Set.finite_univ
    rw [Set.ncard_eq_toFinset_card', Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hncard
    rw [Cardinal.mk_fintype (Fin 3), Fintype.card_fin]
    have hmk : #({0, 1} : Set (Fin 3)) = (({0, 1} : Set (Fin 3)).toFinset.card : Cardinal) := by
      simp
    rw [hmk]
    exact_mod_cast hncard
  exact ⟨hIso, trivial, Set.toFinite _, hcard, hne, hx, hy,
    biInter_diff_singleton_union_singleton_ne_singleton hx hy hne⟩

private lemma card_diff_eq_self_of_aleph0_le_of_lt {X : Type u} {F G : Set X} (hGF : G ⊆ F)
    (hFinf : Cardinal.aleph0 ≤ #F) (hGF_lt : #G < #F) :
    #(F \ G : Set X) = #F := by
  refine le_antisymm (Cardinal.mk_le_mk_of_subset Set.sdiff_subset) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hunion : (F \ G) ∪ G = F := Set.sdiff_union_of_subset hGF
  have hsum : #F < #F := by
    calc
      #F = #((F \ G) ∪ G : Set X) := by rw [hunion]
      _ ≤ #(F \ G : Set X) + #G := Cardinal.mk_union_le (F \ G) G
      _ < #F := Cardinal.add_lt_of_lt hFinf hlt hGF_lt
  exact lt_irrefl #F hsum

private lemma swap_image_eq_diff_singleton_union_singleton {X : Type u} [DecidableEq X]
    {F : Set X} {z y : X} (hz : z ∈ F) (hy : y ∈ Fᶜ) :
    Equiv.swap z y '' F = (F \ {z}) ∪ {y} := by
  ext w
  simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, haF, rfl⟩
    by_cases haz : a = z
    · subst haz
      simp
    · have hay : a ≠ y := fun h ↦ hy (h ▸ haF)
      rw [Equiv.swap_apply_of_ne_of_ne haz hay]
      exact Or.inl ⟨haF, haz⟩
  · rintro (⟨hwF, hwz⟩ | hwy)
    · have hwy' : w ≠ y := fun h ↦ hy (h ▸ hwF)
      exact ⟨w, hwF, Equiv.swap_apply_of_ne_of_ne hwz hwy'⟩
    · rw [hwy]
      exact ⟨z, hz, Equiv.swap_apply_left z y⟩

/-- In a measurable space $(X, \Sigma)$ satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$, if
$F \in \Sigma$ satisfies $\#F < \#X$ and $F' \subseteq X$ satisfies $\#F' < \#F$, then
$F' \in \Sigma$. -/
theorem measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet {X : Type u}
    [MeasurableSpace X] (hIso : measurableIsoSet X = bijSet X) {F F' : Set X}
    (hF : MeasurableSet F) (hFX : #F < #X) (hF'F : #F' < #F) : MeasurableSet F' := by
  classical
  rcases F.finite_or_infinite with hFfin | hFinf
  · have hFc_ne : (Fᶜ : Set X).Nonempty := by
      rw [Set.nonempty_compl]
      intro hFuniv
      rw [hFuniv, Cardinal.mk_univ] at hFX
      exact lt_irrefl #X hFX
    obtain ⟨y, hy⟩ := hFc_ne
    have hsing : ∀ x ∈ F, MeasurableSet ({x} : Set X) := fun x hx ↦ by
      rw [← inter_biInter_diff_singleton_union_singleton_eq_singleton hx hy]
      refine hF.inter (MeasurableSet.biInter hFfin.sdiff.countable fun z hz ↦ ?_)
      have hcard_eq : #F = #((F \ {z}) ∪ {y} : Set X) := by
        rw [← swap_image_eq_diff_singleton_union_singleton hz.1 hy,
          Cardinal.mk_image_eq (Equiv.swap z y).injective]
      exact measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hF hFX hcard_eq
    obtain ⟨G, hGF, hGF'⟩ := exists_subset_card_eq_of_le hF'F.le
    have hG_meas : MeasurableSet G := by
      rw [← Set.biUnion_of_singleton G]
      exact MeasurableSet.biUnion (hFfin.subset hGF).countable fun x hx ↦ hsing x (hGF hx)
    exact measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hG_meas
      (hGF' ▸ hF'F.trans hFX) hGF'
  · have hFinf_card : Cardinal.aleph0 ≤ #F := Cardinal.infinite_iff.mp hFinf.to_subtype
    obtain ⟨G, hGF, hGF'⟩ := exists_subset_card_eq_of_le hF'F.le
    have hFG_card : #(F \ G : Set X) = #F :=
      card_diff_eq_self_of_aleph0_le_of_lt hGF hFinf_card (hGF' ▸ hF'F)
    obtain ⟨U', V', hdisj, hUV', hU'_card, hV'_card⟩ :=
      exists_disjoint_union_eq_and_card_eq_of_aleph0_le (hFG_card ▸ hFinf_card)
    rw [hFG_card] at hU'_card hV'_card
    let U : Set X := U' ∪ G
    let V : Set X := V' ∪ G
    have hUF : U ⊆ F :=
      Set.union_subset ((Set.subset_union_left.trans hUV'.le).trans Set.sdiff_subset) hGF
    have hVF : V ⊆ F :=
      Set.union_subset ((Set.subset_union_right.trans hUV'.le).trans Set.sdiff_subset) hGF
    have hU_card : #F = #U :=
      le_antisymm (hU'_card ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_left)
        (Cardinal.mk_le_mk_of_subset hUF)
    have hV_card : #F = #V :=
      le_antisymm (hV'_card ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_left)
        (Cardinal.mk_le_mk_of_subset hVF)
    have hU_meas : MeasurableSet U :=
      measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hF hFX hU_card
    have hV_meas : MeasurableSet V :=
      measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hF hFX hV_card
    have hUV_inter : U ∩ V = G := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, U, V]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hxG ↦ ⟨Or.inr hxG, Or.inr hxG⟩⟩
      rcases h1 with hxU | hxG
      · rcases h2 with hxV | hxG
        · exact (Set.disjoint_left.mp hdisj hxU hxV).elim
        · exact hxG
      · exact hxG
    have hG_meas : MeasurableSet G := hUV_inter ▸ hU_meas.inter hV_meas
    exact measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hG_meas
      (hGF' ▸ hF'F.trans hFX) hGF'

/-- In a measurable space $(X, \Sigma)$ satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$, if
$F \in \Sigma$ satisfies both $\#F = \#X$ and $\#(X \setminus F) = \#X$, then every subset
$F' \subseteq X$ with $\#F' < \#F$ belongs to $\Sigma$. -/
theorem measurableSet_of_card_lt_of_card_eq_and_compl_card_eq {X : Type u}
    [MeasurableSpace X] (hIso : measurableIsoSet X = bijSet X) {F F' : Set X}
    (hF : MeasurableSet F) (hFX : #F = #X) (hFcX : #(Fᶜ : Set X) = #X)
    (hF'F : #F' < #F) : MeasurableSet F' := by
  have hXinf : Cardinal.aleph0 ≤ #X := by
    by_contra hfin
    rw [not_le] at hfin
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    have hsum := Cardinal.mk_sum_compl F
    rw [hFX, hFcX, hn, ← Nat.cast_add] at hsum
    have hnn : n + n = n := Nat.cast_injective hsum
    have hn0 : n = 0 := by omega
    rw [hFX, hn, hn0, Nat.cast_zero] at hF'F
    exact not_lt_of_ge zero_le hF'F
  obtain ⟨G, hGF, hGF'⟩ := exists_subset_card_eq_of_le hF'F.le
  let G' : Set X := Fᶜ ∪ G
  have hG'_card : #G' = #X :=
    le_antisymm (Cardinal.mk_set_le G')
      (hFcX ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_left)
  have hG'c_eq : (G'ᶜ : Set X) = F \ G := by
    ext x
    simp [G']
  have hG'c_card : #(G'ᶜ : Set X) = #X := by
    rw [hG'c_eq, card_diff_eq_self_of_aleph0_le_of_lt hGF (hFX ▸ hXinf) (hGF' ▸ hF'F), hFX]
  have hG'_meas : MeasurableSet G' :=
    measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet hIso hF
      (hFX.trans hG'_card.symm) (hFcX.trans hG'c_card.symm)
  have hFG'_inter : F ∩ G' = G := by
    rw [Set.inter_union_distrib_left, Set.inter_compl_self, Set.empty_union,
      Set.inter_eq_right.mpr hGF]
  have hG_meas : MeasurableSet G := hFG'_inter ▸ hF.inter hG'_meas
  exact measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hG_meas
    (hGF' ▸ hFX ▸ hF'F) hGF'

end CardinalClosureLemmas

/-! ### Classification of measurable spaces with $\mathrm{Iso}(X) = \mathrm{bij}(X)$ -/

section MainClassification

/-- If a measurable space $(X, m)$ with $\mathrm{Iso}(X) = \mathrm{bij}(X)$ admits a measurable
subset $G$ satisfying both $\#G = \#X$ and $\#(X \setminus G) = \#X$, then $m = \top$. -/
private lemma eq_top_of_measurableIsoSet_eq_bijSet_of_exists_balanced {X : Type u}
    [m : MeasurableSpace X] (hIso : measurableIsoSet X = bijSet X) {G : Set X}
    (hG : MeasurableSet G) (hGX : #G = #X) (hGcX : #(Gᶜ : Set X) = #X) : m = ⊤ := by
  refine top_unique fun M _ ↦ ?_
  rcases lt_or_eq_of_le (Cardinal.mk_set_le M) with hMX | hMX
  · exact measurableSet_of_card_lt_of_card_eq_and_compl_card_eq hIso hG hGX hGcX (hGX ▸ hMX)
  · rcases lt_or_eq_of_le (Cardinal.mk_set_le Mᶜ) with hMcX | hMcX
    · exact MeasurableSet.of_compl
        (measurableSet_of_card_lt_of_card_eq_and_compl_card_eq hIso hG hGX hGcX (hGX ▸ hMcX))
    · exact measurableSet_of_card_eq_and_compl_card_eq_of_measurableIsoSet_eq_bijSet hIso hG
        (hGX.trans hMX.symm) (hGcX.trans hMcX.symm)

/-- Classification of measurable spaces where all self-bijections are measurable isomorphisms:
for any measurable space $X$, $\mathrm{Iso}(X) = \mathrm{bij}(X)$ if and only if $X$ is
cocardinal. -/
theorem measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace (X : Type u)
    [m : MeasurableSpace X] :
    measurableIsoSet X = bijSet X ↔ IsCocardinalMeasurableSpace X := by
  refine ⟨fun hIso ↦ ?_, fun h ↦ h.measurableIsoSet_eq_bijSet⟩
  by_cases hemp : IsEmpty X
  · have hm : m = ⊤ := top_unique fun M _ ↦ by
      rw [Set.eq_empty_of_isEmpty M]
      exact MeasurableSet.empty
    exact hm ▸ isCocardinalMeasurableSpace_top X
  · rw [not_isEmpty_iff] at hemp
    by_cases hbal : ∃ G : Set X, MeasurableSet G ∧ #G = #X ∧ #(Gᶜ : Set X) = #X
    · rcases hbal with ⟨G, hG, hGX, hGcX⟩
      have hm : m = ⊤ := eq_top_of_measurableIsoSet_eq_bijSet_of_exists_balanced hIso hG hGX hGcX
      exact hm ▸ isCocardinalMeasurableSpace_top X
    · let S : Set Cardinal.{u} := {κ' | κ' < #X ∧ ∃ F : Set X, MeasurableSet F ∧ #F = κ'}
      have hX_pos : (0 : Cardinal.{u}) < #X :=
        pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hemp)
      have h0S : (0 : Cardinal.{u}) ∈ S := ⟨hX_pos, ∅, MeasurableSet.empty, by simp⟩
      have hSne : S.Nonempty := ⟨0, h0S⟩
      have hbdd : BddAbove S := ⟨#X, fun _ h ↦ h.1.le⟩
      let κ : Cardinal.{u} := sSup S
      have h_lt_κ : ∀ {M : Set X}, #M < κ → MeasurableSet M := fun {M} hM ↦ by
        obtain ⟨κ', ⟨hκ'X, F, hF, rfl⟩, hMF⟩ := (lt_csSup_iff hbdd hSne).mp hM
        exact measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet hIso hF hκ'X hMF
      have h_mem_S : ∀ {M : Set X}, MeasurableSet M → #M ∈ S ∨ #(Mᶜ : Set X) ∈ S :=
        fun {M} hM ↦ by
          rcases lt_or_eq_of_le (Cardinal.mk_set_le M) with hMX | hMX
          · exact Or.inl ⟨hMX, M, hM, rfl⟩
          · rcases lt_or_eq_of_le (Cardinal.mk_set_le Mᶜ) with hMcX | hMcX
            · exact Or.inr ⟨hMcX, Mᶜ, hM.compl, rfl⟩
            · exact False.elim (hbal ⟨M, hM, hMX, hMcX⟩)
      rw [isCocardinalMeasurableSpace_iff]
      by_cases hκS : κ ∈ S
      · obtain ⟨hκX, F₀, hF₀, hF₀_card⟩ := hκS
        have h_le_κ : ∀ {M : Set X}, #M ≤ κ → MeasurableSet M := fun {M} hM ↦ by
          rcases lt_or_eq_of_le hM with hlt | heq
          · exact h_lt_κ hlt
          · exact measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet hIso hF₀
              (hF₀_card ▸ hκX) (hF₀_card.trans heq.symm)
        refine ⟨Order.succ κ, isCoCardinalMeasurableSpace_iff.mpr fun M ↦ ?_⟩
        rw [Order.lt_succ_iff, Order.lt_succ_iff]
        refine ⟨fun hM ↦ ?_, ?_⟩
        · rcases h_mem_S hM with hmS | hmcS
          · exact Or.inl (le_csSup hbdd hmS)
          · exact Or.inr (le_csSup hbdd hmcS)
        · rintro (hle | hcle)
          · exact h_le_κ hle
          · exact MeasurableSet.of_compl (h_le_κ hcle)
      · refine ⟨κ, isCoCardinalMeasurableSpace_iff.mpr fun M ↦ ?_⟩
        refine ⟨fun hM ↦ ?_, ?_⟩
        · rcases h_mem_S hM with hmS | hmcS
          · exact Or.inl (lt_of_le_of_ne (le_csSup hbdd hmS) fun heq ↦ hκS (heq ▸ hmS))
          · exact Or.inr (lt_of_le_of_ne (le_csSup hbdd hmcS) fun heq ↦ hκS (heq ▸ hmcS))
        · rintro (hlt | hclt)
          · exact h_lt_κ hlt
          · exact MeasurableSet.of_compl (h_lt_κ hclt)

/-- Mathlib-vocabulary statement of the automorphism classification: every bijective self-map on a
measurable space $X$ lifts to a bundled measurable equivalence `X ≃ᵐ X` if and only if there exists
a cardinal $\kappa$ such that the measurable subsets $M \subseteq X$ are precisely those satisfying
$\#M < \kappa$ or $\#(M^c) < \kappa$. -/
theorem range_measurableEquiv_eq_setOf_bijective_iff (X : Type u) [MeasurableSpace X] :
    Set.range ((⇑) : (X ≃ᵐ X) → (X → X)) = {f : X → X | Function.Bijective f} ↔
      ∃ κ : Cardinal.{u}, ∀ M : Set X, MeasurableSet M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ := by
  rw [← measurableIsoSet_eq_range_measurableEquiv, ← bijSet_def,
    measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace, isCocardinalMeasurableSpace_iff]
  exact exists_congr fun _ ↦ isCoCardinalMeasurableSpace_iff

end MainClassification

/-! ### Classification of measurable spaces with $\mathrm{Mor}(X, X) = \mathrm{Map}(X, X)$ -/

section EndomorphismClassification

/-- If every self-map on a measurable space $X$ is measurable
($\mathrm{Mor}(X, X) = \mathrm{Map}(X, X)$), then every self-bijection on $X$ is a measurable
isomorphism ($\mathrm{Iso}(X) = \mathrm{bij}(X)$). -/
theorem measurableIsoSet_eq_bijSet_of_measurableEndoSet_eq_mapEndoSet {X : Type u}
    [MeasurableSpace X] (h : measurableEndoSet X = mapEndoSet X) :
    measurableIsoSet X = bijSet X := by
  have hall : ∀ f : X → X, Measurable f := measurableEndoSet_eq_mapEndoSet_iff_forall.mp h
  refine measurableIsoSet_eq_bijSet_iff.mpr fun f hf ↦ ?_
  let e : X ≃ X := Equiv.ofBijective f hf
  exact isMeasurableIso_iff.mpr ⟨e.symm, hall f, hall e.symm, e.left_inv, e.right_inv⟩

/-- Classification of measurable spaces where all self-maps are measurable:
$\mathrm{Mor}(X, X) = \mathrm{Map}(X, X)$ holds if and only if the $\sigma$-algebra $m$ on $X$ is
trivial ($m = \bot$) or discrete ($m = \top$). -/
theorem measurableEndoSet_eq_mapEndoSet_iff (X : Type u) [m : MeasurableSpace X] :
    measurableEndoSet X = mapEndoSet X ↔ m = ⊥ ∨ m = ⊤ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hCocard : IsCocardinalMeasurableSpace X :=
      (measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace X).mp
        (measurableIsoSet_eq_bijSet_of_measurableEndoSet_eq_mapEndoSet h)
    obtain ⟨κ, hκ⟩ := isCocardinalMeasurableSpace_iff.mp hCocard
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hbot, htop⟩
    have h1κ : 1 < κ := by
      rcases lt_trichotomy κ 1 with hlt1 | rfl | hgt1
      · have hκ0 : κ = 0 :=
          by_contra fun h0 ↦ not_lt_of_ge (Cardinal.one_le_iff_ne_zero.mpr h0) hlt1
        rcases hκ.measurableSet_iff.mp MeasurableSet.empty with hneg | hneg <;>
          (rw [hκ0] at hneg; exact False.elim (not_lt_of_ge zero_le hneg))
      · exact False.elim (hbot (isCoCardinalMeasurableSpace_one_iff_eq_bot.mp hκ))
      · exact hgt1
    have hsing : ∀ x : X, MeasurableSet ({x} : Set X) := fun x ↦
      hκ.measurableSet_iff.mpr (Or.inl (by simpa using h1κ))
    have hex_nonmeas : ∃ F : Set X, ¬ MeasurableSet F := by
      by_contra hall_meas
      push Not at hall_meas
      exact htop (top_unique fun F _ ↦ hall_meas F)
    obtain ⟨F, hF_nonmeas⟩ := hex_nonmeas
    have hF_ne : F.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact hF_nonmeas MeasurableSet.empty
    have hFc_ne : (Fᶜ : Set X).Nonempty := by
      rw [Set.nonempty_compl]
      rintro rfl
      exact hF_nonmeas MeasurableSet.univ
    obtain ⟨x, hxF⟩ := hF_ne
    obtain ⟨y, hyFc⟩ := hFc_ne
    have hyx : y ≠ x := fun hxy ↦ hyFc (hxy ▸ hxF)
    classical
    let f : X → X := fun z ↦ if z ∈ F then x else y
    have hf_meas : Measurable f := measurableEndoSet_eq_mapEndoSet_iff_forall.mp h f
    have hpre : f ⁻¹' {x} = F := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      split_ifs with hz
      · simp [hz]
      · simp [hz, hyx]
    exact hF_nonmeas (hpre ▸ hf_meas (hsing x))
  · rw [measurableEndoSet_eq_mapEndoSet_iff_forall]
    rintro (hm | hm) f
    · intro M hM
      change MeasurableSet[m] M at hM
      rw [hm, MeasurableSpace.measurableSet_bot_iff] at hM ⊢
      rcases hM with rfl | rfl <;> simp
    · intro M _
      rw [hm]
      exact MeasurableSpace.measurableSet_top

/-- Mathlib-vocabulary statement of the endomorphism classification: every self-map $f : X \to X$ on
a measurable space $(X, m)$ is measurable if and only if $m = \bot$ or $m = \top$. -/
theorem setOf_measurable_eq_univ_iff (X : Type u) [m : MeasurableSpace X] :
    {f : X → X | Measurable f} = Set.univ ↔ m = ⊥ ∨ m = ⊤ := by
  rw [← measurableEndoSet_def, ← mapEndoSet_eq_univ, measurableEndoSet_eq_mapEndoSet_iff]

end EndomorphismClassification

/-! ### Concrete intended-domain non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- On any type $X$ equipped with the countable-cocountable $\sigma$-algebra, every self-bijection
is a measurable isomorphism. -/
theorem measurableIsoSet_countableCocountable_eq_bijSet (X : Type u) :
    @measurableIsoSet X (MeasurableSpace.countableCocountable X) = bijSet X := by
  let : MeasurableSpace X := MeasurableSpace.countableCocountable X
  exact (isCoCardinalMeasurableSpace_countableCocountable X).measurableIsoSet_eq_bijSet

/-- On $(\mathbb{R}, \bm{\Sigma}_{\mathrm{cc}}(\mathbb{R}))$, every self-bijection is a measurable
isomorphism ($\mathrm{Iso}(\mathbb{R}) = \mathrm{bij}(\mathbb{R})$). -/
theorem measurableIsoSet_countableCocountable_real_eq_bijSet :
    @measurableIsoSet ℝ (MeasurableSpace.countableCocountable ℝ) = bijSet ℝ :=
  measurableIsoSet_countableCocountable_eq_bijSet ℝ

/-- The countable-cocountable $\sigma$-algebra on $\mathbb{R}$ is distinct from the trivial
$\sigma$-algebra $\bot$. -/
theorem countableCocountable_real_ne_bot :
    MeasurableSpace.countableCocountable ℝ ≠ ⊥ := by
  intro heq
  have h0 : MeasurableSet[MeasurableSpace.countableCocountable ℝ] ({0} : Set ℝ) :=
    MeasurableSpace.measurableSet_countableCocountable_of_countable (Set.countable_singleton 0)
  rw [heq, MeasurableSpace.measurableSet_bot_iff] at h0
  rcases h0 with hemp | huniv
  · exact Set.singleton_ne_empty (0 : ℝ) hemp
  · have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := huniv ▸ Set.mem_univ (1 : ℝ)
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- The closed ray $[0, +\infty)$ is not measurable in `MeasurableSpace.countableCocountable ℝ`,
since both $[0, +\infty)$ and $(-\infty, 0)$ have continuum cardinality. -/
theorem not_measurableSet_countableCocountable_Ici_zero :
    ¬ MeasurableSet[MeasurableSpace.countableCocountable ℝ] (Set.Ici (0 : ℝ)) := by
  rw [MeasurableSpace.not_measurableSet_countableCocountable_iff, Set.compl_Ici,
    ← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.le_aleph0_iff_set_countable,
    Cardinal.mk_Ici_real, Cardinal.mk_Iio_real, not_le]
  exact ⟨Cardinal.aleph0_lt_continuum, Cardinal.aleph0_lt_continuum⟩

/-- The countable-cocountable $\sigma$-algebra on $\mathbb{R}$ is distinct from the discrete
$\sigma$-algebra $\top$. -/
theorem countableCocountable_real_ne_top :
    MeasurableSpace.countableCocountable ℝ ≠ ⊤ :=
  MeasurableSpace.countableCocountable_eq_top_iff.not.mpr not_countable

/-- On $(\mathbb{R}, \bm{\Sigma}_{\mathrm{cc}}(\mathbb{R}))$, not every self-map is measurable
($\mathrm{Mor}(\mathbb{R}, \mathbb{R}) \ne \mathrm{Map}(\mathbb{R}, \mathbb{R})$), witnessing a
non-trivial, non-discrete cocardinal space separating the automorphism and endomorphism
classifications. -/
theorem measurableEndoSet_countableCocountable_real_ne_mapEndoSet :
    @measurableEndoSet ℝ (MeasurableSpace.countableCocountable ℝ) ≠ mapEndoSet ℝ := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  rw [ne_eq, measurableEndoSet_eq_mapEndoSet_iff]
  rintro (hbot | htop)
  · exact countableCocountable_real_ne_bot hbot
  · exact countableCocountable_real_ne_top htop

/-- The standard Borel $\sigma$-algebra on $\mathbb{R}$ is distinct from the discrete
$\sigma$-algebra $\top$, since $\mathcal{B}(\mathbb{R})$ has cardinality at most $\mathfrak{c}$
whereas $\mathcal{P}(\mathbb{R})$ has cardinality $2^{\mathfrak{c}} > \mathfrak{c}$. -/
theorem borel_real_ne_top : (inferInstance : MeasurableSpace ℝ) ≠ ⊤ := by
  change Real.measurableSpace ≠ ⊤
  intro heq
  obtain ⟨b, hbc, hb_eq⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
  have hb_card : #b ≤ Cardinal.continuum :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hbc).trans Cardinal.aleph0_le_continuum
  have hmeas_card : #{t : Set ℝ | MeasurableSet t} ≤ Cardinal.continuum := by
    have hgen := MeasurableSpace.cardinal_measurableSet_le_continuum hb_card
    rwa [← hb_eq] at hgen
  have huniv_eq : {t : Set ℝ | MeasurableSet t} = Set.univ := by
    ext t
    change MeasurableSet[Real.measurableSpace] t ↔ True
    rw [heq]
    simp
  rw [huniv_eq, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hmeas_card
  exact not_lt_of_ge hmeas_card (Cardinal.cantor Cardinal.continuum)

/-- The standard Borel $\sigma$-algebra on $\mathbb{R}$ is distinct from the trivial
$\sigma$-algebra $\bot$. -/
theorem borel_real_ne_bot : (inferInstance : MeasurableSpace ℝ) ≠ ⊥ := by
  change Real.measurableSpace ≠ ⊥
  intro heq
  have h0 : MeasurableSet[Real.measurableSpace] ({0} : Set ℝ) := measurableSet_singleton (0 : ℝ)
  rw [heq, MeasurableSpace.measurableSet_bot_iff] at h0
  rcases h0 with hemp | huniv
  · exact Set.singleton_ne_empty (0 : ℝ) hemp
  · have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := huniv ▸ Set.mem_univ (1 : ℝ)
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- Standard Borel $\mathbb{R}$ is not a cocardinal measurable space: the ray $[0, +\infty)$ is
Borel measurable while both $[0, +\infty)$ and its complement $(-\infty, 0)$ have cardinality
$\# \mathbb{R} = \mathfrak{c}$, whereas $\mathcal{B}(\mathbb{R}) \ne \top$. -/
theorem not_isCocardinalMeasurableSpace_real : ¬ IsCocardinalMeasurableSpace ℝ := by
  intro h
  obtain ⟨κ, hκ⟩ := isCocardinalMeasurableSpace_iff.mp h
  have hIci : MeasurableSet (Set.Ici (0 : ℝ)) := isClosed_Ici.measurableSet
  have hℝκ : #ℝ < κ := by
    rcases hκ.measurableSet_iff.mp hIci with hlt | hclt
    · rwa [Cardinal.mk_Ici_real, ← Cardinal.mk_real] at hlt
    · rwa [Set.compl_Ici, Cardinal.mk_Iio_real, ← Cardinal.mk_real] at hclt
  exact borel_real_ne_top (eq_top_of_isCoCardinalMeasurableSpace_of_card_lt hℝκ hκ)

/-- On standard Borel $\mathbb{R}$, not every self-bijection is a measurable isomorphism
($\mathrm{Iso}(\mathbb{R}) \ne \mathrm{bij}(\mathbb{R})$). -/
theorem measurableIsoSet_ne_bijSet_real : measurableIsoSet ℝ ≠ bijSet ℝ :=
  mt (measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace ℝ).mp
    not_isCocardinalMeasurableSpace_real

/-- On standard Borel $\mathbb{R}$, not every self-map is Borel measurable
($\mathrm{Mor}(\mathbb{R}, \mathbb{R}) \ne \mathrm{Map}(\mathbb{R}, \mathbb{R})$). -/
theorem measurableEndoSet_ne_mapEndoSet_real : measurableEndoSet ℝ ≠ mapEndoSet ℝ := by
  rw [ne_eq, measurableEndoSet_eq_mapEndoSet_iff]
  rintro (hbot | htop)
  · exact borel_real_ne_bot hbot
  · exact borel_real_ne_top htop

end ConcreteWitnesses

end Papers.arxiv_2401_04381
