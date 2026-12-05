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

/-!
# Classification of Topological Spaces Where All Bijections Are Homeomorphisms

This module formalizes the topological classification results of Lucas H. R. de Souza, *"Spaces
where all bijections are morphisms"* (`arXiv:2401.04381v1`), under standard Lean axioms.

We prove that a topological space $X$ satisfies $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ (every
bijective self-map is a homeomorphism) if and only if $X$ is cocardinal, meaning that its open sets
are $\emptyset$ together with the subsets whose complement has cardinality strictly less than some
cardinal $\kappa$. As a consequence, we classify all topological spaces satisfying
$\mathcal{C}(X, X) = \mathrm{Map}(X, X)$ (every self-map is continuous) as precisely the indiscrete
and discrete spaces, and exhibit concrete intended-domain witnesses separating all regimes on
$\mathbb{N}$ and $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2401_04381.IsCoCardinalTopology.continuous_of_injective`,
  `Papers.arxiv_2401_04381.IsCoCardinalTopology.isHomeomorph_of_bijective`,
  `Papers.arxiv_2401_04381.IsCoCardinalTopology.homeoSet_eq_bijSet`,
  `Papers.arxiv_2401_04381.IsCocardinalTopologicalSpace.homeoSet_eq_bijSet`: forward direction
  showing that in any cocardinal topological space every injective self-map is continuous and every
  bijective self-map is a homeomorphism.
- `Papers.arxiv_2401_04381.isClosed_of_card_eq_of_homeoSet_eq_bijSet`: closedness invariance
  under equal cardinality strictly below $\#X$ when $\mathrm{Homeo}(X) = \mathrm{bij}(X)$.
- `Papers.arxiv_2401_04381.isClosed_of_card_lt_of_homeoSet_eq_bijSet`,
  `Papers.arxiv_2401_04381.isClosed_of_card_le_of_homeoSet_eq_bijSet`: downward cardinality
  heredity of closed proper subsets of cardinality strictly below $\#X$.
- `Papers.arxiv_2401_04381.exists_inter_eq_singleton_and_card_eq`: singleton intersection
  decomposition into two subsets matching the cardinalities of $X \setminus F$ and $F$ on an
  infinite type when $F \subset X$ has $\#F = \#X$.
- `Papers.arxiv_2401_04381.homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace`,
  `Papers.arxiv_2401_04381.setOf_isHomeomorph_eq_setOf_bijective_iff`: characterization of
  topological spaces where all bijections are homeomorphisms as cocardinal spaces.
- `Papers.arxiv_2401_04381.continuousEndoSet_eq_mapEndoSet_iff`,
  `Papers.arxiv_2401_04381.setOf_continuous_eq_univ_iff`: characterization of topological spaces
  where all self-maps are continuous as indiscrete or discrete spaces.
- `Papers.arxiv_2401_04381.homeoSet_cofiniteTopology_nat_eq_bijSet`,
  `Papers.arxiv_2401_04381.continuousEndoSet_cofiniteTopology_nat_ne_mapEndoSet`,
  `Papers.arxiv_2401_04381.homeoSet_cocountableTopology_real_eq_bijSet`,
  `Papers.arxiv_2401_04381.not_isCoCardinalTopology_aleph0_cocountableTopology_real`,
  `Papers.arxiv_2401_04381.continuousEndoSet_cocountableTopology_real_ne_mapEndoSet`,
  `Papers.arxiv_2401_04381.not_isCocardinalTopologicalSpace_real`,
  `Papers.arxiv_2401_04381.homeoSet_ne_bijSet_real`: concrete witnesses on cofinite $\mathbb{N}$,
  cocountable $\mathbb{R}$, and standard Euclidean $\mathbb{R}$.

## Source correspondence

In `main.tex` (`arXiv:2401.04381v1`):

- Section 1, line 73 and Section 2, line 153 (forward cocardinal direction):
  `IsCoCardinalTopology.continuous_of_injective`,
  `IsCoCardinalTopology.isHomeomorph_of_bijective`, `IsCoCardinalTopology.homeoSet_eq_bijSet`,
  `IsCocardinalTopologicalSpace.isHomeomorph_of_bijective`,
  `IsCocardinalTopologicalSpace.homeoSet_eq_bijSet`.
- Section 2, Lemma 1 (`\label{samecardinalityisclosed}`, lines 114–118):
  `isClosed_of_card_eq_of_homeoSet_eq_bijSet`.
- Section 2, Lemma 2 (`\label{lesscardinalityisclosed}`, lines 120–130):
  `isClosed_of_card_lt_of_homeoSet_eq_bijSet`, `isClosed_of_card_le_of_homeoSet_eq_bijSet`.
- Section 2, Lemma 3 (`\label{twosets}`, lines 132–148):
  `exists_inter_eq_singleton_and_card_eq`.
- Section 1, Theorem 1 (lines 75–78) and Section 2, Theorem 1 (`\label{thm1}`, lines 150–178):
  `isCocardinalTopologicalSpace_of_homeoSet_eq_bijSet`,
  `homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace`,
  `homeoSet_eq_bijSet_iff_exists_eq_coCardinalTopology`,
  `setOf_isHomeomorph_eq_setOf_bijective_iff`.
- Section 1, Corollary 1 (lines 82–85) and Section 2, Corollary 1 (`\label{firstcorollary}`,
  lines 180–188): `homeoSet_eq_bijSet_of_continuousEndoSet_eq_mapEndoSet`,
  `IndiscreteTopology.continuousEndoSet_eq_mapEndoSet`,
  `DiscreteTopology.continuousEndoSet_eq_mapEndoSet`, `continuousEndoSet_eq_mapEndoSet_iff`,
  `setOf_continuous_eq_univ_iff`.

## Formalization Notes

None.
-/

public section

open Cardinal Set
open scoped Topology

namespace Papers.arxiv_2401_04381

universe u

/-! ### Private cardinal helpers for singleton insertions and removals -/

section PrivateHelpers

private lemma card_lt_one_iff_eq_empty' {X : Type u} {S : Set X} : #S < 1 ↔ S = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
  exact not_lt_of_ge (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x, hx⟩⟩)) h

private lemma natCast_lt_aleph0' (n : ℕ) : (n : Cardinal.{u}) < Cardinal.aleph0 :=
  Cardinal.lt_aleph0.mpr ⟨n, rfl⟩

private lemma card_insert_eq_add_one_of_notMem {X : Type u} {S : Set X} {x : X} (hx : x ∉ S) :
    #(insert x S : Set X) = #S + 1 := by
  classical
  have heq : #(insert x S : Set X) = #(↥S ⊕ PUnit.{u + 1}) :=
    Cardinal.mk_congr (Equiv.Set.insert hx)
  simp [heq]

private lemma card_insert_eq_self_of_notMem_of_aleph0_le {X : Type u} {S : Set X} {x : X}
    (hx : x ∉ S) (hS : Cardinal.aleph0 ≤ #S) :
    #(insert x S : Set X) = #S := by
  rw [card_insert_eq_add_one_of_notMem hx, Cardinal.add_one_of_aleph0_le hS]

private lemma card_diff_singleton_eq_self_of_aleph0_le {X : Type u} {S : Set X} {x : X}
    (hS : Cardinal.aleph0 ≤ #S) :
    #(S \ {x} : Set X) = #S := by
  by_cases hx : x ∈ S
  · have hxnot : x ∉ S \ {x} := fun h ↦ h.2 rfl
    have hsum : #S = #(S \ {x} : Set X) + 1 := by
      conv_lhs => rw [← Set.insert_sdiff_self_of_mem hx]
      exact card_insert_eq_add_one_of_notMem hxnot
    have hinf : Cardinal.aleph0 ≤ #(S \ {x} : Set X) := by
      by_contra hlt
      have hfin : #(S \ {x} : Set X) < Cardinal.aleph0 := lt_of_not_ge hlt
      have hSfin : #S < Cardinal.aleph0 :=
        hsum ▸ Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0
      exact not_lt_of_ge hS hSfin
    rw [hsum, Cardinal.add_one_of_aleph0_le hinf]
  · rw [Set.sdiff_singleton_eq_self hx]

private lemma inter_insert_eq_singleton_of_disjoint {X : Type u} {U' V' : Set X} {x : X}
    (hdisj : Disjoint U' V') :
    insert x U' ∩ insert x V' = {x} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨Or.inl hy, Or.inl hy⟩⟩
  rintro ⟨rfl | hyU, hV⟩
  · rfl
  · rcases hV with rfl | hyV
    · rfl
    · exact False.elim (Set.disjoint_left.mp hdisj hyU hyV)

private lemma compl_insert_eq_of_disjoint_union_compl_singleton {X : Type u} {A B : Set X} {x : X}
    (hdisj : Disjoint A B) (hunion : A ∪ B = ({x}ᶜ : Set X)) :
    (insert x A)ᶜ = B := by
  have hxB : x ∉ B := fun hxB ↦ (hunion ▸ Set.mem_union_right A hxB) (Set.mem_singleton x)
  ext y
  simp only [Set.mem_compl_iff, Set.mem_insert_iff]
  refine ⟨fun hy ↦ ?_, fun hyB hy ↦ ?_⟩
  · have hyx : y ∈ ({x}ᶜ : Set X) := fun hyx ↦ hy (Or.inl (Set.mem_singleton_iff.mp hyx))
    rcases hunion ▸ hyx with hyA | hyB
    · exact False.elim (hy (Or.inr hyA))
    · exact hyB
  · rcases hy with rfl | hyA
    · exact hxB hyB
    · exact Set.disjoint_left.mp hdisj hyA hyB

private lemma isHomeomorph_of_bijective_of_continuous {X : Type u} [TopologicalSpace X]
    {f : X → X} (hf : Function.Bijective f)
    (h1 : Continuous (Equiv.ofBijective f hf))
    (h2 : Continuous (Equiv.ofBijective f hf).symm) :
    IsHomeomorph f := by
  let hHomeo : X ≃ₜ X :=
    { toEquiv := Equiv.ofBijective f hf
      continuous_toFun := h1
      continuous_invFun := h2 }
  have hcoe : (hHomeo : X → X) = f := funext (Equiv.ofBijective_apply f hf)
  exact hcoe ▸ hHomeo.isHomeomorph

private lemma not_indiscreteTopology_of_isOpen_compl_singleton {X : Type u} [TopologicalSpace X]
    {x y : X} (hxy : y ≠ x) (hopen : IsOpen (({x} : Set X)ᶜ)) :
    ¬ IndiscreteTopology X := by
  intro hIndisc
  have hco1 : IsCoCardinalTopology X 1 :=
    isCoCardinalTopology_one_iff_indiscreteTopology.mpr hIndisc
  rcases hco1.isOpen_iff.mp hopen with hemp | hcard
  · have hmem : y ∈ (({x} : Set X)ᶜ) := hxy
    rw [hemp] at hmem
    exact hmem
  · rw [compl_compl, Cardinal.mk_singleton] at hcard
    exact lt_irrefl 1 hcard

end PrivateHelpers

/-! ### Forward cocardinal direction and closed-set characterization -/

section ForwardDirection

/-- Closed-set characterization of the co-$\kappa$ topology: a topological space $X$ carries the
co-$\kappa$ topology if and only if its closed sets are precisely $X$ and the subsets
$F \subseteq X$ with $\#F < \kappa$. -/
theorem isCoCardinalTopology_iff_isClosed {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    IsCoCardinalTopology X κ ↔ ∀ F : Set X, IsClosed F ↔ F = Set.univ ∨ #F < κ := by
  rw [isCoCardinalTopology_iff]
  refine ⟨fun h F ↦ ?_, fun h U ↦ ?_⟩
  · rw [← isOpen_compl_iff, h Fᶜ, compl_compl, Set.compl_empty_iff]
  · rw [← isClosed_compl_iff, h Uᶜ, Set.compl_univ_iff]

/-- In a topological space carrying the co-$\kappa$ topology, every injective self-map
$f : X \to X$ is continuous. -/
theorem IsCoCardinalTopology.continuous_of_injective {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalTopology X κ) {f : X → X} (hf : Function.Injective f) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [h.isOpen_iff] at hU ⊢
  rcases hU with rfl | hUc
  · exact Or.inl rfl
  · refine Or.inr ((?_ : #((f ⁻¹' U)ᶜ : Set X) ≤ #(Uᶜ : Set X)).trans_lt hUc)
    let g : ↥((f ⁻¹' U)ᶜ : Set X) → ↥(Uᶜ : Set X) := fun x ↦ ⟨f x.1, x.2⟩
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (hf (congrArg Subtype.val hxy))
    exact Cardinal.mk_le_of_injective hg

/-- In a topological space carrying the co-$\kappa$ topology, every bijective self-map
$f : X \to X$ is a homeomorphism. -/
theorem IsCoCardinalTopology.isHomeomorph_of_bijective {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalTopology X κ) {f : X → X} (hf : Function.Bijective f) :
    IsHomeomorph f :=
  isHomeomorph_of_bijective_of_continuous hf
    (h.continuous_of_injective (Equiv.ofBijective f hf).injective)
    (h.continuous_of_injective (Equiv.ofBijective f hf).symm.injective)

/-- If $X$ carries the co-$\kappa$ topology, then $\mathrm{Homeo}(X) = \mathrm{bij}(X)$. -/
theorem IsCoCardinalTopology.homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalTopology X κ) :
    homeoSet X = bijSet X := by
  rw [homeoSet_eq_bijSet_iff]
  exact fun _ hf ↦ h.isHomeomorph_of_bijective hf

/-- In a cocardinal topological space, every bijective self-map is a homeomorphism. -/
theorem IsCocardinalTopologicalSpace.isHomeomorph_of_bijective {X : Type u} [TopologicalSpace X]
    (h : IsCocardinalTopologicalSpace X) {f : X → X} (hf : Function.Bijective f) :
    IsHomeomorph f := by
  rcases isCocardinalTopologicalSpace_iff.mp h with ⟨_, hκ⟩
  exact hκ.isHomeomorph_of_bijective hf

/-- For any cocardinal topological space $X$, $\mathrm{Homeo}(X) = \mathrm{bij}(X)$. -/
theorem IsCocardinalTopologicalSpace.homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    (h : IsCocardinalTopologicalSpace X) :
    homeoSet X = bijSet X := by
  rcases isCocardinalTopologicalSpace_iff.mp h with ⟨_, hκ⟩
  exact hκ.homeoSet_eq_bijSet

/-- On the constructed co-$\kappa$ space `coCardinalTopology X κ hκ`, every bijection is a
homeomorphism. -/
theorem homeoSet_coCardinalTopology_eq_bijSet (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ) :
    @homeoSet X (coCardinalTopology X κ hκ) = bijSet X := by
  let : TopologicalSpace X := coCardinalTopology X κ hκ
  exact (isCoCardinalTopology_coCardinalTopology X κ hκ).homeoSet_eq_bijSet

end ForwardDirection

/-! ### Cardinality invariance and downward heredity of closed proper subsets -/

section ClosedSetLemmas

/-- If $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ and $F \subseteq X$ is a closed subset with
$\#F < \#X$, then every subset $F' \subseteq X$ with $\#F = \#F'$ is also closed. -/
theorem isClosed_of_card_eq_of_homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    (hHomeo : homeoSet X = bijSet X) {F F' : Set X} (hF : IsClosed F) (hFX : #F < #X)
    (hFF' : #F = #F') : IsClosed F' := by
  have hcompl : #(Fᶜ : Set X) = #(F'ᶜ : Set X) := card_compl_eq_of_card_eq_of_lt hFX hFF'
  obtain ⟨e, _, hpre⟩ :=
    exists_equiv_image_eq_of_card_eq_and_compl_card_eq hFF'.symm hcompl.symm
  have he : IsHomeomorph (e : X → X) := (homeoSet_eq_bijSet_iff.mp hHomeo) e e.bijective
  rw [← hpre]
  exact hF.preimage he.continuous

/-- If $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ and $F \subseteq X$ is a closed subset with
$\#F < \#X$, then every subset $F' \subseteq X$ of strictly smaller cardinality $\#F' < \#F$ is
also closed. -/
theorem isClosed_of_card_lt_of_homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    (hHomeo : homeoSet X = bijSet X) {F F' : Set X} (hF : IsClosed F) (hFX : #F < #X)
    (hF'F : #F' < #F) : IsClosed F' := by
  rcases lt_or_ge #F Cardinal.aleph0 with hFfin | hFinf
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hFfin
    have hn1 : 1 ≤ n := by
      have hpos : (0 : Cardinal.{u}) < (n : Cardinal.{u}) :=
        hn ▸ (zero_le : 0 ≤ #F').trans_lt hF'F
      have hpos' : 0 < n := by exact_mod_cast hpos
      omega
    have hsingleton : ∀ x : X, IsClosed ({x} : Set X) := by
      intro x
      let S : Set (Set X) := {G : Set X | x ∈ G ∧ #G = #F}
      have hSclosed : IsClosed (⋂₀ S) := isClosed_sInter fun G hG ↦
        isClosed_of_card_eq_of_homeoSet_eq_bijSet hHomeo hF hFX hG.2.symm
      suffices hEq : ⋂₀ S = {x} by
        exact hEq ▸ hSclosed
      ext y
      simp only [Set.mem_sInter, Set.mem_singleton_iff, S, Set.mem_ofPred_eq]
      refine ⟨fun hy ↦ ?_, fun hy G hG ↦ hy ▸ hG.1⟩
      by_contra hyx
      have hpair_le : #({x, y} : Set X) ≤ 2 := by
        have hxy : x ∉ ({y} : Set X) := fun h ↦ hyx (Set.mem_singleton_iff.mp h).symm
        rw [card_insert_eq_add_one_of_notMem hxy, Cardinal.mk_singleton]
        norm_num
      have hlt_sum : (n : Cardinal.{u}) < 2 + #({x, y}ᶜ : Set X) := by
        have hsum := Cardinal.mk_sum_compl ({x, y} : Set X)
        calc
          (n : Cardinal.{u}) = #F := hn.symm
          _ < #X := hFX
          _ = #({x, y} : Set X) + #({x, y}ᶜ : Set X) := hsum.symm
          _ ≤ 2 + #({x, y}ᶜ : Set X) := add_le_add_left hpair_le _
      have hsub_le : ((n - 1 : ℕ) : Cardinal.{u}) ≤ #({x, y}ᶜ : Set X) := by
        rcases lt_or_ge #({x, y}ᶜ : Set X) Cardinal.aleph0 with hcompl_fin | hcompl_inf
        · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hcompl_fin
          rw [hk] at hlt_sum ⊢
          have hnk : n < 2 + k := by exact_mod_cast hlt_sum
          exact_mod_cast (by omega : n - 1 ≤ k)
        · exact (natCast_lt_aleph0' (n - 1)).le.trans hcompl_inf
      obtain ⟨H, hHsub, hHcard⟩ := exists_subset_card_eq_of_le hsub_le
      have hxH : x ∉ H := fun hxH ↦ (hHsub hxH) (Set.mem_insert x {y})
      have hyH : y ∉ H := fun hyH ↦
        (hHsub hyH) (Set.mem_insert_of_mem x (Set.mem_singleton y))
      let G : Set X := insert x H
      have hGcard : #G = #F := by
        rw [card_insert_eq_add_one_of_notMem hxH, hHcard, hn]
        exact_mod_cast (by omega : (n - 1) + 1 = n)
      have hyG : y ∈ G := hy G ⟨Set.mem_insert x H, hGcard⟩
      rcases Set.mem_insert_iff.mp hyG with rfl | hyH'
      · exact hyx rfl
      · exact hyH hyH'
    have hF'fin : F'.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hF'F.trans hFfin)
    have hF'eq : F' = ⋃ x ∈ F', ({x} : Set X) := by ext y; simp
    rw [hF'eq]
    exact hF'fin.isClosed_biUnion fun x _ ↦ hsingleton x
  · obtain ⟨G, hGF, hGF'⟩ := exists_subset_card_eq_of_le hF'F.le
    have hdiff_closed : ∀ x ∈ F \ G, IsClosed (F \ {x}) := by
      intro x _
      have hcard : #F = #(F \ {x} : Set X) :=
        (card_diff_singleton_eq_self_of_aleph0_le hFinf).symm
      exact isClosed_of_card_eq_of_homeoSet_eq_bijSet hHomeo hF hFX hcard
    have hGeq : G = F ∩ ⋂ x ∈ F \ G, (F \ {x}) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hyG ↦ ⟨hGF hyG, fun x hx ↦ ⟨hGF hyG, fun hyx ↦ hx.2 (hyx ▸ hyG)⟩⟩, ?_⟩
      rintro ⟨hyF, hall⟩
      by_contra hyG
      exact (hall y ⟨hyF, hyG⟩).2 rfl
    have hGclosed : IsClosed G := by
      rw [hGeq]
      exact hF.inter (isClosed_biInter hdiff_closed)
    have hGX : #G < #X := (hGF' ▸ hF'F).trans hFX
    exact isClosed_of_card_eq_of_homeoSet_eq_bijSet hHomeo hGclosed hGX hGF'

/-- Combined downward-and-equal cardinality closure: if $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ and
$F \subseteq X$ is closed with $\#F < \#X$, then every subset $F' \subseteq X$ with $\#F' \le \#F$
is closed. -/
theorem isClosed_of_card_le_of_homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    (hHomeo : homeoSet X = bijSet X) {F F' : Set X} (hF : IsClosed F) (hFX : #F < #X)
    (hF'F : #F' ≤ #F) : IsClosed F' := by
  rcases hF'F.lt_or_eq with hlt | heq
  · exact isClosed_of_card_lt_of_homeoSet_eq_bijSet hHomeo hF hFX hlt
  · exact isClosed_of_card_eq_of_homeoSet_eq_bijSet hHomeo hF hFX heq.symm

end ClosedSetLemmas

/-! ### Singleton intersection decomposition on infinite types -/

section TwoSetsLemma

private lemma exists_inter_eq_singleton_of_insert_card {X : Type u} [Infinite X] (x : X)
    {F : Set X} (hFX : #F = #X) (hFc_lt : #(Fᶜ : Set X) < #X) {μ : Cardinal.{u}} (hμ : μ ≤ #X)
    (hins : ∀ S : Set X, x ∉ S → #S = μ → #(insert x S : Set X) = #(Fᶜ : Set X)) :
    ∃ U V : Set X, U ∩ V = {x} ∧ #U = #(Fᶜ : Set X) ∧ #V = #(Fᶜ : Set X) ∧
      #(Uᶜ : Set X) = #F ∧ #(Vᶜ : Set X) = #F := by
  have hXinf : Cardinal.aleph0 ≤ #X := Cardinal.aleph0_le_mk X
  have hxc_card : #({x}ᶜ : Set X) = #X := card_compl_eq_self_of_lt <| by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hXinf
  obtain ⟨U', hU'sub, hU'card⟩ := exists_subset_card_eq_of_le (hxc_card ▸ hμ)
  have hxU' : x ∉ U' := fun hxU' ↦ (hU'sub hxU') (Set.mem_singleton x)
  let U : Set X := insert x U'
  have hUcard : #U = #(Fᶜ : Set X) := hins U' hxU' hU'card
  have hUc_card : #(Uᶜ : Set X) = #X := card_compl_eq_self_of_lt (hUcard.trans_lt hFc_lt)
  obtain ⟨V', hV'sub, hV'card⟩ := exists_subset_card_eq_of_le (hUc_card ▸ hμ)
  have hxV' : x ∉ V' := fun hxV' ↦ (hV'sub hxV') (Set.mem_insert x U')
  have hdisj : Disjoint U' V' := Set.disjoint_left.mpr fun _ hyU' hyV' ↦
    (hV'sub hyV') (Set.mem_insert_of_mem x hyU')
  let V : Set X := insert x V'
  have hVcard : #V = #(Fᶜ : Set X) := hins V' hxV' hV'card
  refine ⟨U, V, inter_insert_eq_singleton_of_disjoint hdisj, hUcard, hVcard,
    hUc_card.trans hFX.symm, (card_compl_eq_self_of_lt (hVcard.trans_lt hFc_lt)).trans hFX.symm⟩

/-- Let $X$ be an infinite type, $x \in X$, and $F \subset X$ a proper subset with $\#F = \#X$.
Then there exist subsets $U, V \subseteq X$ such that $U \cap V = \{x\}$,
$\#U = \#V = \#(X \setminus F)$, and $\#(X \setminus U) = \#(X \setminus V) = \#F$. -/
theorem exists_inter_eq_singleton_and_card_eq {X : Type u} [Infinite X] (x : X)
    {F : Set X} (hFproper : F ⊂ Set.univ) (hFX : #F = #X) :
    ∃ U V : Set X, U ∩ V = {x} ∧ #U = #(Fᶜ : Set X) ∧ #V = #(Fᶜ : Set X) ∧
      #(Uᶜ : Set X) = #F ∧ #(Vᶜ : Set X) = #F := by
  have hXinf : Cardinal.aleph0 ≤ #X := Cardinal.aleph0_le_mk X
  rcases lt_or_ge #(Fᶜ : Set X) Cardinal.aleph0 with hFc_fin | hFc_inf
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hFc_fin
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hFproper.ne
    have hn1 : 1 ≤ n := by
      have h1 : (1 : Cardinal.{u}) ≤ (n : Cardinal.{u}) :=
        hn ▸ Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨y, hy⟩⟩)
      exact_mod_cast h1
    refine exists_inter_eq_singleton_of_insert_card x hFX (hFc_fin.trans_le hXinf)
      ((natCast_lt_aleph0' (n - 1)).le.trans hXinf) fun S hxS hScard ↦ ?_
    rw [card_insert_eq_add_one_of_notMem hxS, hScard, hn]
    exact_mod_cast (by omega : (n - 1) + 1 = n)
  · rcases (Cardinal.mk_set_le (Fᶜ : Set X)).lt_or_eq with hFc_lt | hFc_eq
    · exact exists_inter_eq_singleton_of_insert_card x hFX hFc_lt hFc_lt.le fun S hxS hScard ↦
        (card_insert_eq_self_of_notMem_of_aleph0_le hxS (hScard ▸ hFc_inf)).trans hScard
    · have hxc_card : #({x}ᶜ : Set X) = #X := card_compl_eq_self_of_lt <| by
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le hXinf
      obtain ⟨U', V', hdisj, hunion, hU'card, hV'card⟩ :=
        exists_disjoint_union_eq_and_card_eq_of_aleph0_le (hxc_card ▸ hXinf)
      have hxU' : x ∉ U' := fun hxU' ↦ (hunion ▸ Set.mem_union_left V' hxU') (Set.mem_singleton x)
      have hxV' : x ∉ V' := fun hxV' ↦ (hunion ▸ Set.mem_union_right U' hxV') (Set.mem_singleton x)
      have hUcard : #(insert x U' : Set X) = #(Fᶜ : Set X) := by
        have hU'inf : Cardinal.aleph0 ≤ #U' := (hU'card.trans hxc_card) ▸ hXinf
        rw [card_insert_eq_self_of_notMem_of_aleph0_le hxU' hU'inf, hU'card, hxc_card, hFc_eq]
      have hVcard : #(insert x V' : Set X) = #(Fᶜ : Set X) := by
        have hV'inf : Cardinal.aleph0 ≤ #V' := (hV'card.trans hxc_card) ▸ hXinf
        rw [card_insert_eq_self_of_notMem_of_aleph0_le hxV' hV'inf, hV'card, hxc_card, hFc_eq]
      have hUc : ((insert x U')ᶜ : Set X) = V' :=
        compl_insert_eq_of_disjoint_union_compl_singleton hdisj hunion
      have hVc : ((insert x V')ᶜ : Set X) = U' :=
        compl_insert_eq_of_disjoint_union_compl_singleton hdisj.symm
          ((Set.union_comm V' U').trans hunion)
      refine ⟨insert x U', insert x V', inter_insert_eq_singleton_of_disjoint hdisj, hUcard, hVcard,
        ?_, ?_⟩
      · rw [hUc, hV'card, hxc_card, hFX]
      · rw [hVc, hU'card, hxc_card, hFX]

end TwoSetsLemma

/-! ### Classification of spaces with $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ -/

section MainTheorem

/-- Reverse direction of the topological classification: if every bijection $X \to X$ is a
homeomorphism ($\mathrm{Homeo}(X) = \mathrm{bij}(X)$), then $X$ is cocardinal. -/
theorem isCocardinalTopologicalSpace_of_homeoSet_eq_bijSet {X : Type u} [TopologicalSpace X]
    (hHomeo : homeoSet X = bijSet X) : IsCocardinalTopologicalSpace X := by
  by_cases hEmpty : IsEmpty X
  · have hdisc : DiscreteTopology X := by
      rw [discreteTopology_iff_forall_isOpen]
      intro U
      have hU : U = ∅ := Set.eq_empty_of_isEmpty U
      exact hU ▸ isOpen_empty
    exact DiscreteTopology.isCocardinalTopologicalSpace
  · have : Nonempty X := not_isEmpty_iff.mp hEmpty
    rcases finite_or_infinite X with hFin | hInf
    · by_cases hNontrivClosed : ∃ F : Set X, IsClosed F ∧ F ≠ Set.univ ∧ F.Nonempty
      · rcases hNontrivClosed with ⟨F, hFclosed, hFne, hFnonempty⟩
        have hXfin : #X < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite X
        have hFX : #F < #X := by
          obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hFne
          obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp ((Cardinal.mk_set_le F).trans_lt hXfin)
          obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp ((Cardinal.mk_set_le Fᶜ).trans_lt hXfin)
          obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.mp hXfin
          have habc : a + b = c := by
            have hsum := Cardinal.mk_sum_compl F
            rw [ha, hb, hc, ← Nat.cast_add] at hsum
            exact Nat.cast_injective hsum
          have hb1 : 1 ≤ b := by
            have h1b : (1 : Cardinal.{u}) ≤ (b : Cardinal.{u}) :=
              hb ▸ Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨y, hy⟩⟩)
            exact_mod_cast h1b
          rw [ha, hc]
          exact_mod_cast (by omega : a < c)
        have h1F : (1 : Cardinal.{u}) ≤ #F := by
          rcases hFnonempty with ⟨z, hz⟩
          exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨z, hz⟩⟩)
        have hsingleton : ∀ x : X, IsClosed ({x} : Set X) := fun x ↦ by
          have hxF : #({x} : Set X) ≤ #F := by simpa using h1F
          exact isClosed_of_card_le_of_homeoSet_eq_bijSet hHomeo hFclosed hFX hxF
        have hdisc : DiscreteTopology X := by
          rw [discreteTopology_iff_forall_isOpen]
          intro U
          rw [← isClosed_compl_iff]
          have hUc_eq : Uᶜ = ⋃ x ∈ Uᶜ, ({x} : Set X) := by ext y; simp
          rw [hUc_eq]
          exact (Set.toFinite Uᶜ).isClosed_biUnion fun x _ ↦ hsingleton x
        exact DiscreteTopology.isCocardinalTopologicalSpace
      · rw [isCocardinalTopologicalSpace_iff]
        refine ⟨1, isCoCardinalTopology_iff_isClosed.mpr fun F ↦ ⟨fun hF ↦ ?_, ?_⟩⟩
        · by_cases hFuniv : F = Set.univ
          · exact Or.inl hFuniv
          · refine Or.inr (card_lt_one_iff_eq_empty'.mpr ?_)
            by_contra hFne_emp
            exact hNontrivClosed ⟨F, hF, hFuniv, Set.nonempty_iff_ne_empty.mpr hFne_emp⟩
        · rintro (rfl | hlt1)
          · exact isClosed_univ
          · exact (card_lt_one_iff_eq_empty'.mp hlt1) ▸ isClosed_empty
    · by_cases hMaxEq : ∃ F : Set X, IsClosed F ∧ F ≠ Set.univ ∧ #F = #X
      · rcases hMaxEq with ⟨F, hFclosed, hFne, hFX⟩
        have hFproper : F ⊂ Set.univ := Set.ssubset_univ_iff.mpr hFne
        have hopen_singleton : ∀ x : X, IsOpen ({x} : Set X) := by
          intro x
          obtain ⟨U, V, hUV, hU, hV, hUc, hVc⟩ :=
            exists_inter_eq_singleton_and_card_eq x hFproper hFX
          have hFc_open : IsOpen (Fᶜ : Set X) := hFclosed.isOpen_compl
          obtain ⟨eU, _, hpreU⟩ := exists_equiv_image_eq_of_card_eq_and_compl_card_eq hU
            (by simpa [compl_compl] using hUc)
          obtain ⟨eV, _, hpreV⟩ := exists_equiv_image_eq_of_card_eq_and_compl_card_eq hV
            (by simpa [compl_compl] using hVc)
          have heU : IsHomeomorph (eU : X → X) :=
            (homeoSet_eq_bijSet_iff.mp hHomeo) eU eU.bijective
          have heV : IsHomeomorph (eV : X → X) :=
            (homeoSet_eq_bijSet_iff.mp hHomeo) eV eV.bijective
          have hUopen : IsOpen U := hpreU ▸ hFc_open.preimage heU.continuous
          have hVopen : IsOpen V := hpreV ▸ hFc_open.preimage heV.continuous
          exact hUV ▸ hUopen.inter hVopen
        have hdisc : DiscreteTopology X := by
          rw [discreteTopology_iff_forall_isOpen]
          intro U
          have hUeq : U = ⋃ x ∈ U, ({x} : Set X) := by ext y; simp
          rw [hUeq]
          exact isOpen_biUnion fun x _ ↦ hopen_singleton x
        exact DiscreteTopology.isCocardinalTopologicalSpace
      · have hProperLt : ∀ F : Set X, IsClosed F → F ≠ Set.univ → #F < #X := fun F hF hFne ↦
          lt_of_le_of_ne (Cardinal.mk_set_le F) fun hEq ↦ hMaxEq ⟨F, hF, hFne, hEq⟩
        let S : Set Cardinal.{u} :=
          {μ : Cardinal.{u} | ∃ F : Set X, IsClosed F ∧ F ≠ Set.univ ∧ #F = μ}
        have hSnonempty : S.Nonempty := ⟨0, ∅, isClosed_empty, Set.empty_ne_univ, by simp⟩
        have hSbdd : BddAbove S := by
          refine ⟨#X, ?_⟩
          rintro _ ⟨F, _, _, rfl⟩
          exact Cardinal.mk_set_le F
        let κ : Cardinal.{u} := sSup S
        rw [isCocardinalTopologicalSpace_iff]
        by_cases hκS : κ ∈ S
        · rcases hκS with ⟨G, hGclosed, hGne, hGcard⟩
          have hGX : #G < #X := hProperLt G hGclosed hGne
          refine ⟨Order.succ κ, isCoCardinalTopology_iff_isClosed.mpr fun F ↦ ⟨fun hF ↦ ?_, ?_⟩⟩
          · by_cases hFuniv : F = Set.univ
            · exact Or.inl hFuniv
            · have hFle : #F ≤ κ := le_csSup hSbdd ⟨F, hF, hFuniv, rfl⟩
              exact Or.inr (Order.lt_succ_iff.mpr hFle)
          · rintro (rfl | hFlt)
            · exact isClosed_univ
            · have hFle : #F ≤ #G := hGcard ▸ Order.lt_succ_iff.mp hFlt
              exact isClosed_of_card_le_of_homeoSet_eq_bijSet hHomeo hGclosed hGX hFle
        · refine ⟨κ, isCoCardinalTopology_iff_isClosed.mpr fun F ↦ ⟨fun hF ↦ ?_, ?_⟩⟩
          · by_cases hFuniv : F = Set.univ
            · exact Or.inl hFuniv
            · have hFmem : #F ∈ S := ⟨F, hF, hFuniv, rfl⟩
              have hFle : #F ≤ κ := le_csSup hSbdd hFmem
              have hFne_κ : #F ≠ κ := fun hEq ↦ hκS (hEq ▸ hFmem)
              exact Or.inr (lt_of_le_of_ne hFle hFne_κ)
          · rintro (rfl | hFlt)
            · exact isClosed_univ
            · obtain ⟨μ, ⟨G, hGclosed, hGne, rfl⟩, hFG⟩ :=
                (lt_csSup_iff hSbdd hSnonempty).mp hFlt
              exact isClosed_of_card_lt_of_homeoSet_eq_bijSet hHomeo hGclosed
                (hProperLt G hGclosed hGne) hFG

/-- Classification of topological spaces where all bijections are homeomorphisms: for any
topological space $X$, $\mathrm{Homeo}(X) = \mathrm{bij}(X)$ holds if and only if $X$ is
cocardinal. -/
theorem homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace (X : Type u) [TopologicalSpace X] :
    homeoSet X = bijSet X ↔ IsCocardinalTopologicalSpace X :=
  ⟨isCocardinalTopologicalSpace_of_homeoSet_eq_bijSet,
    IsCocardinalTopologicalSpace.homeoSet_eq_bijSet⟩

/-- Explicit parameter form of the topological classification: $\mathrm{Homeo}(X) = \mathrm{bij}(X)$
holds if and only if the topology on $X$ equals `coCardinalTopology X κ hκ` for some cardinal
$\kappa$ satisfying $\kappa = 1$ or $\aleph_0 \le \kappa$. -/
theorem homeoSet_eq_bijSet_iff_exists_eq_coCardinalTopology (X : Type u)
    [τ : TopologicalSpace X] :
    homeoSet X = bijSet X ↔
      ∃ (κ : Cardinal.{u}) (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ),
        τ = coCardinalTopology X κ hκ := by
  rw [homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace,
    isCocardinalTopologicalSpace_iff_exists_eq_coCardinalTopology]

/-- Pure-Mathlib-vocabulary statement of the topological classification: every bijective self-map on
a topological space $X$ is a homeomorphism if and only if there exists a cardinal $\kappa$ such that
the open subsets of $X$ are precisely $\emptyset$ and the subsets $U \subseteq X$ with
$\#(X \setminus U) < \kappa$. -/
theorem setOf_isHomeomorph_eq_setOf_bijective_iff (X : Type u) [TopologicalSpace X] :
    {f : X → X | IsHomeomorph f} = {f : X → X | Function.Bijective f} ↔
      ∃ κ : Cardinal.{u}, ∀ U : Set X, IsOpen U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ := by
  rw [← homeoSet_def, ← bijSet_def, homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace,
    isCocardinalTopologicalSpace_iff]
  simp_rw [isCoCardinalTopology_iff]

end MainTheorem

/-! ### Classification of spaces with $\mathcal{C}(X, X) = \mathrm{Map}(X, X)$ -/

section ContinuousEndomorphisms

/-- If every self-map $f : X \to X$ is continuous ($\mathcal{C}(X, X) = \mathrm{Map}(X, X)$), then
every bijective self-map is a homeomorphism ($\mathrm{Homeo}(X) = \mathrm{bij}(X)$). -/
theorem homeoSet_eq_bijSet_of_continuousEndoSet_eq_mapEndoSet {X : Type u} [TopologicalSpace X]
    (hCont : continuousEndoSet X = mapEndoSet X) : homeoSet X = bijSet X := by
  have hall : ∀ f : X → X, Continuous f := continuousEndoSet_eq_mapEndoSet_iff_forall.mp hCont
  rw [homeoSet_eq_bijSet_iff]
  exact fun f hf ↦ isHomeomorph_of_bijective_of_continuous hf (hall _) (hall _)

/-- On an indiscrete topological space, every self-map is continuous. -/
theorem IndiscreteTopology.continuousEndoSet_eq_mapEndoSet {X : Type u} [TopologicalSpace X]
    [IndiscreteTopology X] : continuousEndoSet X = mapEndoSet X := by
  rw [continuousEndoSet_eq_mapEndoSet_iff_forall]
  have hco : IsCoCardinalTopology X 1 :=
    isCoCardinalTopology_one_iff_indiscreteTopology.mpr inferInstance
  intro f
  rw [continuous_def]
  intro U hU
  rw [hco.isOpen_iff] at hU ⊢
  rcases hU with rfl | hUc
  · exact Or.inl rfl
  · have hUuniv : U = Set.univ :=
      Set.compl_empty_iff.mp (card_lt_one_iff_eq_empty'.mp hUc)
    subst hUuniv
    exact Or.inr (by simp)

/-- On a discrete topological space, every self-map is continuous. -/
theorem DiscreteTopology.continuousEndoSet_eq_mapEndoSet {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] : continuousEndoSet X = mapEndoSet X := by
  rw [continuousEndoSet_eq_mapEndoSet_iff_forall]
  intro _
  exact continuous_of_discreteTopology

/-- Classification of topological spaces where all self-maps are continuous: for any topological
space $X$, $\mathcal{C}(X, X) = \mathrm{Map}(X, X)$ holds if and only if $X$ carries the indiscrete
topology or the discrete topology. -/
theorem continuousEndoSet_eq_mapEndoSet_iff (X : Type u) [TopologicalSpace X] :
    continuousEndoSet X = mapEndoSet X ↔ IndiscreteTopology X ∨ DiscreteTopology X := by
  refine ⟨fun hCont ↦ ?_, ?_⟩
  · have hall : ∀ f : X → X, Continuous f := continuousEndoSet_eq_mapEndoSet_iff_forall.mp hCont
    have hCocard : IsCocardinalTopologicalSpace X :=
      (homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace X).mp
        (homeoSet_eq_bijSet_of_continuousEndoSet_eq_mapEndoSet hCont)
    obtain ⟨κ, hκ, hτ⟩ := (isCocardinalTopologicalSpace_iff_exists_eq_coCardinalTopology X).mp
      hCocard
    have hco : IsCoCardinalTopology X κ := by
      rw [isCoCardinalTopology_iff]
      intro U
      rw [hτ, isOpen_coCardinalTopology_iff]
    rcases hκ with rfl | hinf
    · exact Or.inl (isCoCardinalTopology_one_iff_indiscreteTopology.mp hco)
    · rcases lt_or_ge #X κ with hXlt | hκle
      · exact Or.inr (discreteTopology_of_isCoCardinalTopology_of_card_lt hXlt hco)
      · refine Or.inr ?_
        rw [discreteTopology_iff_forall_isOpen]
        intro U
        rw [← isClosed_compl_iff]
        by_contra hnotClosed
        have h1lt : (1 : Cardinal.{u}) < #X :=
          Cardinal.one_lt_aleph0.trans_le (hinf.trans hκle)
        have : Nontrivial X := Cardinal.one_lt_iff_nontrivial.mp h1lt
        obtain ⟨x, y, hxy⟩ := exists_pair_ne X
        classical
        let f : X → X := fun z ↦ if z ∈ Uᶜ then x else y
        have hsing_closed : IsClosed ({x} : Set X) := by
          rw [hco.isClosed_iff]
          refine Or.inr ?_
          rw [Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans_le hinf
        have hpre : f ⁻¹' ({x} : Set X) = Uᶜ := by
          ext z
          simp only [f, Set.mem_preimage, Set.mem_singleton_iff]
          split_ifs with hz
          · exact ⟨fun _ ↦ hz, fun _ ↦ rfl⟩
          · exact ⟨fun hyx ↦ False.elim (hxy hyx.symm), fun hz' ↦ False.elim (hz hz')⟩
        exact hnotClosed (hpre ▸ hsing_closed.preimage (hall f))
  · rintro (hIndisc | hDisc)
    · let _ := hIndisc
      exact IndiscreteTopology.continuousEndoSet_eq_mapEndoSet
    · let _ := hDisc
      exact DiscreteTopology.continuousEndoSet_eq_mapEndoSet

/-- Pure-Mathlib-vocabulary statement classifying spaces where every self-map is continuous:
$\{f : X \to X \mid \mathrm{Continuous}\ f\} = \mathrm{Set.univ}$ holds if and only if $X$ carries
the indiscrete topology or the discrete topology. -/
theorem setOf_continuous_eq_univ_iff (X : Type u) [TopologicalSpace X] :
    {f : X → X | Continuous f} = Set.univ ↔ IndiscreteTopology X ∨ DiscreteTopology X := by
  rw [← continuousEndoSet_def, ← mapEndoSet_def, continuousEndoSet_eq_mapEndoSet_iff]

end ContinuousEndomorphisms

/-! ### Concrete intended-domain non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- `CofiniteTopology X` is a cocardinal topological space for every type $X$. -/
theorem isCocardinalTopologicalSpace_cofiniteTopology (X : Type u) :
    IsCocardinalTopologicalSpace (CofiniteTopology X) :=
  isCocardinalTopologicalSpace_iff.mpr ⟨Cardinal.aleph0, isCoCardinalTopology_cofiniteTopology X⟩

/-- On `CofiniteTopology X`, every bijection is a homeomorphism. -/
theorem homeoSet_cofiniteTopology_eq_bijSet (X : Type u) :
    homeoSet (CofiniteTopology X) = bijSet (CofiniteTopology X) :=
  (isCoCardinalTopology_cofiniteTopology X).homeoSet_eq_bijSet

/-- Concrete countable infinite witness: on `CofiniteTopology ℕ`, every bijection is a
homeomorphism. -/
theorem homeoSet_cofiniteTopology_nat_eq_bijSet :
    homeoSet (CofiniteTopology ℕ) = bijSet (CofiniteTopology ℕ) :=
  homeoSet_cofiniteTopology_eq_bijSet ℕ

/-- `CofiniteTopology ℕ` is not indiscrete. -/
theorem not_indiscreteTopology_cofiniteTopology_nat :
    ¬ IndiscreteTopology (CofiniteTopology ℕ) := by
  refine not_indiscreteTopology_of_isOpen_compl_singleton (x := CofiniteTopology.of 0)
    (y := CofiniteTopology.of 1)
    (fun h ↦ Nat.one_ne_zero (CofiniteTopology.of.injective h)) ?_
  rw [(isCoCardinalTopology_cofiniteTopology ℕ).isOpen_iff, compl_compl, Cardinal.mk_singleton]
  exact Or.inr Cardinal.one_lt_aleph0

/-- `CofiniteTopology ℕ` is not discrete. -/
theorem not_discreteTopology_cofiniteTopology_nat :
    ¬ DiscreteTopology (CofiniteTopology ℕ) := by
  intro hDisc
  let U : Set (CofiniteTopology ℕ) := {CofiniteTopology.of 0}
  have hUopen : IsOpen U := isOpen_discrete U
  rcases (isCoCardinalTopology_cofiniteTopology ℕ).isOpen_iff.mp hUopen with hUemp | hUc_fin
  · have hmem : CofiniteTopology.of 0 ∈ U := Set.mem_singleton _
    rw [hUemp] at hmem
    exact hmem
  · have hcardN : #(CofiniteTopology ℕ) = Cardinal.aleph0 :=
      (Cardinal.mk_congr CofiniteTopology.of.symm).trans Cardinal.mk_nat
    have : Infinite (CofiniteTopology ℕ) := Infinite.of_injective _ CofiniteTopology.of.injective
    have hUlt : #U < #(CofiniteTopology ℕ) := by
      rw [Cardinal.mk_singleton, hcardN]
      exact Cardinal.one_lt_aleph0
    have hUc_eq : #(Uᶜ : Set (CofiniteTopology ℕ)) = Cardinal.aleph0 :=
      (card_compl_eq_self_of_lt hUlt).trans hcardN
    exact lt_irrefl Cardinal.aleph0 (hUc_eq ▸ hUc_fin)

/-- Separation witness on `CofiniteTopology ℕ`: all bijections are homeomorphisms, yet not all
self-maps are continuous. -/
theorem continuousEndoSet_cofiniteTopology_nat_ne_mapEndoSet :
    continuousEndoSet (CofiniteTopology ℕ) ≠ mapEndoSet (CofiniteTopology ℕ) := by
  rw [ne_eq, continuousEndoSet_eq_mapEndoSet_iff]
  rintro (hIndisc | hDisc)
  · exact not_indiscreteTopology_cofiniteTopology_nat hIndisc
  · exact not_discreteTopology_cofiniteTopology_nat hDisc

/-- `TopologicalSpace.cocountableTopology X` is cocardinal for every type $X$. -/
theorem isCocardinalTopologicalSpace_cocountableTopology (X : Type u) :
    @IsCocardinalTopologicalSpace X (TopologicalSpace.cocountableTopology X) := by
  let : TopologicalSpace X := TopologicalSpace.cocountableTopology X
  exact isCocardinalTopologicalSpace_iff.mpr
    ⟨Order.succ Cardinal.aleph0, isCoCardinalTopology_cocountableTopology X⟩

/-- On `TopologicalSpace.cocountableTopology X`, every bijection is a homeomorphism. -/
theorem homeoSet_cocountableTopology_eq_bijSet (X : Type u) :
    @homeoSet X (TopologicalSpace.cocountableTopology X) = bijSet X := by
  let : TopologicalSpace X := TopologicalSpace.cocountableTopology X
  exact (isCoCardinalTopology_cocountableTopology X).homeoSet_eq_bijSet

/-- Uncountable cocardinal witness: on $\mathbb{R}$ equipped with the cocountable topology, every
bijection is a homeomorphism. -/
theorem homeoSet_cocountableTopology_real_eq_bijSet :
    @homeoSet ℝ (TopologicalSpace.cocountableTopology ℝ) = bijSet ℝ :=
  homeoSet_cocountableTopology_eq_bijSet ℝ

/-- The cocountable topology on $\mathbb{R}$ is strictly finer than the cofinite (co-$\aleph_0$)
topology: it does not satisfy `IsCoCardinalTopology ℝ Cardinal.aleph0`. -/
theorem not_isCoCardinalTopology_aleph0_cocountableTopology_real :
    ¬ @IsCoCardinalTopology ℝ (TopologicalSpace.cocountableTopology ℝ) Cardinal.aleph0 := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  intro hco
  let F : Set ℝ := Set.range ((↑) : ℕ → ℝ)
  have hFcount : F.Countable := Set.countable_range ((↑) : ℕ → ℝ)
  have hFclosed : IsClosed F :=
    TopologicalSpace.isClosed_cocountableTopology_iff.mpr (Or.inr hFcount)
  rcases hco.isClosed_iff.mp hFclosed with hFuniv | hFfin
  · rw [hFuniv] at hFcount
    exact not_countable_univ hFcount
  · have hFcard : #F = Cardinal.aleph0 := by
      have hinj : Function.Injective ((↑) : ℕ → ℝ) := Nat.cast_injective
      simpa using Cardinal.mk_range_eq ((↑) : ℕ → ℝ) hinj
    exact lt_irrefl Cardinal.aleph0 (hFcard ▸ hFfin)

/-- The cocountable topology on $\mathbb{R}$ is not indiscrete. -/
theorem not_indiscreteTopology_cocountableTopology_real :
    ¬ @IndiscreteTopology ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  refine not_indiscreteTopology_of_isOpen_compl_singleton (x := (0 : ℝ)) (y := (1 : ℝ))
    one_ne_zero ?_
  rw [TopologicalSpace.isOpen_cocountableTopology_iff, compl_compl]
  exact Or.inr (Set.countable_singleton 0)

/-- The cocountable topology on $\mathbb{R}$ is not discrete. -/
theorem not_discreteTopology_cocountableTopology_real :
    ¬ @DiscreteTopology ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  intro hDisc
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
  rcases TopologicalSpace.isOpen_cocountableTopology_iff.mp hopen with hemp | hcompl_count
  · have hmem : (0 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := Set.mem_singleton 0
    rw [hemp] at hmem
    exact hmem
  · have huniv : (Set.univ : Set ℝ) = {(0 : ℝ)} ∪ ({(0 : ℝ)} : Set ℝ)ᶜ :=
      (Set.union_compl_self _).symm
    exact not_countable_univ (huniv ▸ (Set.countable_singleton 0).union hcompl_count)

/-- Separation witness on cocountable $\mathbb{R}$: all bijections are homeomorphisms, yet not all
self-maps are continuous. -/
theorem continuousEndoSet_cocountableTopology_real_ne_mapEndoSet :
    @continuousEndoSet ℝ (TopologicalSpace.cocountableTopology ℝ) ≠ mapEndoSet ℝ := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  rw [ne_eq, continuousEndoSet_eq_mapEndoSet_iff]
  rintro (hIndisc | hDisc)
  · exact not_indiscreteTopology_cocountableTopology_real hIndisc
  · exact not_discreteTopology_cocountableTopology_real hDisc

/-- Standard Euclidean $\mathbb{R}$ is not a cocardinal topological space: $[0, \infty)$ is a
proper closed infinite subset whereas $\{1 / (n + 1) \mid n \in \mathbb{N}\}$ is a countable subset
that is not closed. -/
theorem not_isCocardinalTopologicalSpace_real : ¬ IsCocardinalTopologicalSpace ℝ := by
  intro hCocard
  rcases isCocardinalTopologicalSpace_iff.mp hCocard with ⟨κ, hκ⟩
  let A : Set ℝ := Set.Ici 0
  have hAclosed : IsClosed A := isClosed_Ici
  have hAne : A ≠ Set.univ := by
    intro hEq
    have hmem : (-1 : ℝ) ∈ A := hEq ▸ Set.mem_univ (-1)
    have hnonneg : (0 : ℝ) ≤ -1 := hmem
    linarith
  have hAκ : #A < κ := by
    rcases hκ.isClosed_iff.mp hAclosed with hUniv | hlt
    · exact False.elim (hAne hUniv)
    · exact hlt
  have haleph0_le_A : Cardinal.aleph0 ≤ #A := by
    let g : ℕ → ↥A := fun n ↦ ⟨(n : ℝ), Nat.cast_nonneg n⟩
    have hg : Function.Injective g := fun m n hmn ↦
      Nat.cast_injective (congrArg Subtype.val hmn)
    simpa using Cardinal.mk_le_of_injective hg
  have haleph0_lt_κ : Cardinal.aleph0 < κ := haleph0_le_A.trans_lt hAκ
  let B : Set ℝ := Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hBcount : B.Countable := Set.countable_range _
  have hBcard : #B ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hBcount
  have hBclosed : IsClosed B := hκ.isClosed_iff.mpr (Or.inr (hBcard.trans_lt haleph0_lt_κ))
  have h0cl : (0 : ℝ) ∈ closure B := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(1 : ℝ) / ((n : ℝ) + 1), ⟨n, rfl⟩, ?_⟩
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hn
  have h0B : (0 : ℝ) ∈ B := hBclosed.closure_eq ▸ h0cl
  rcases h0B with ⟨n, hn⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

/-- On standard Euclidean $\mathbb{R}$, not every bijection $\mathbb{R} \to \mathbb{R}$ is a
homeomorphism. -/
theorem homeoSet_ne_bijSet_real : homeoSet ℝ ≠ bijSet ℝ :=
  mt (homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace ℝ).mp
    not_isCocardinalTopologicalSpace_real

/-- On standard Euclidean $\mathbb{R}$, not every self-map $\mathbb{R} \to \mathbb{R}$ is
continuous. -/
theorem continuousEndoSet_ne_mapEndoSet_real : continuousEndoSet ℝ ≠ mapEndoSet ℝ :=
  mt homeoSet_eq_bijSet_of_continuousEndoSet_eq_mapEndoSet homeoSet_ne_bijSet_real

end ConcreteWitnesses

end Papers.arxiv_2401_04381
