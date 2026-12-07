module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04665.Defs

import Mathlib.Topology.Compactness.Compact

/-!
# Compactness and Maximal-Element Criteria for Lower Spaces

This module formalizes the compactness results of Section 2 (Lemma 0.6, Proposition 0.7,
Corollary 0.8, Lemma 0.9, Proposition 0.10) of Amartya Goswami, *Lower spaces of
multiplicative lattices* (`arXiv:2407.04665v1`):

- **Lemma 0.6 (`MulLattice.LowerSpace.hull_eq_empty_iff_eq_top_iff`)**: under
  `IsMaxBounded L` and `⊤ ∉ S` (so `S ⊆ properSet L`), `hull S x = ∅ ↔ x = ⊤` holds for all
  `x : L` if and only if `maximalSet L ⊆ S` (along with the counterexample `S = univ` on
  `Set (Fin 1)` when `⊤ ∈ S`).
- **Proposition 0.7 (`MulLattice.LowerSpace.compactSpace_of_maximalSet_subset`)**:
  using Alexander's subbasis theorem (`compactSpace_generateFrom`), if `IsCompactElement (⊤ : L)`,
  `IsMaxBounded L`, and `maximalSet L ⊆ S`, then `LowerSpace L S` is compact.
- **Corollary 0.8**: compactness of `primeSet L`, `maximalSet L`, `irredSet L`,
  `stronglyIrredSet L`, `completeIrredSet L`, `radSet L`, and `primarySet L` under
  `IsCompactElement (⊤ : L)`.
- **Lemma 0.9 (`MulLattice.exists_specializes_upperBound_of_compactSpace`)**:
  every nonempty chain in the specialization order on a compact space admits an upper bound.
- **Proposition 0.10 (`MulLattice.LowerSpace.compactSpace_iff_max`)**: characterization
  of compactness of `LowerSpace L S` via boundedness by maximal elements of `S` and compactness
  of the maximal subspace.

## Main declarations

- `MulLattice.LowerSpace.hull_eq_empty_iff_eq_top_iff`,
  `MulLattice.LowerSpace.not_lfc_of_top_mem`
- `MulLattice.LowerSpace.compactSpace_of_maximalSet_subset`
- `MulLattice.LowerSpace.compactSpace_primeSet`,
  `MulLattice.LowerSpace.compactSpace_maximalSet`,
  `MulLattice.LowerSpace.compactSpace_irredSet`,
  `MulLattice.LowerSpace.compactSpace_stronglyIrredSet`,
  `MulLattice.LowerSpace.compactSpace_completeIrredSet`,
  `MulLattice.LowerSpace.compactSpace_radSet`,
  `MulLattice.LowerSpace.compactSpace_primarySet`
- `MulLattice.exists_specializes_upperBound_of_compactSpace`
- `MulLattice.LowerSpace.compactSpace_iff_max`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2:
  - Lemma 0.6: `hull_eq_empty_iff_eq_top_iff`, `not_lfc_of_top_mem`
  - Proposition 0.7: `compactSpace_of_maximalSet_subset`
  - Corollary 0.8: `compactSpace_primeSet` through `compactSpace_primarySet`
  - Lemma 0.9: `exists_specializes_upperBound_of_compactSpace`
  - Proposition 0.10: `compactSpace_iff_max`
-/

public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section SpecializationUpperBound

/-- Lemma 0.9: in any compact topological space, every nonempty chain in the
specialization order (`x ⤳ y`, i.e. `y ∈ closure {x}`) admits an upper bound. -/
theorem exists_specializes_upperBound_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {K : Set X} (hKne : K.Nonempty)
    (hKchain : ∀ x ∈ K, ∀ y ∈ K, x ⤳ y ∨ y ⤳ x) :
    ∃ u : X, ∀ x ∈ K, x ⤳ u := by
  have hfin : ∀ F : Finset K, (⋂ x ∈ F, closure ({(x : X)} : Set X)).Nonempty := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨x₀, hx₀⟩ := hKne
      exact ⟨x₀, by simp⟩
    | insert a s _ ih =>
      obtain ⟨u, hu⟩ := ih
      have hsub : ∀ b : K, ∃ m : K,
          (∀ x ∈ insert a s, closure ({(m : X)} : Set X) ⊆ closure ({(x : X)} : Set X)) := by
        intro _
        induction (insert a s) using Finset.induction_on with
        | empty => exact ⟨a, by simp⟩
        | insert c t _ iht =>
          rcases iht with ⟨m, hm⟩
          rcases hKchain c.1 c.2 m.1 m.2 with hcm | hmc
          · refine ⟨m, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxt
            · exact hcm.closure_subset
            · exact hm x hxt
          · refine ⟨c, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxt
            · exact Subset.rfl
            · exact hmc.closure_subset.trans (hm x hxt)
      obtain ⟨m, hm⟩ := hsub a
      refine ⟨m.1, mem_iInter₂.mpr fun x hx ↦ hm x hx (subset_closure (mem_singleton m.1))⟩
  obtain ⟨u, hu⟩ := CompactSpace.iInter_nonempty (t := fun x : K ↦ closure ({(x : X)} : Set X))
    (fun _ ↦ isClosed_closure) hfin
  refine ⟨u, fun x hx ↦ specializes_iff_mem_closure.mpr ?_⟩
  exact mem_iInter.mp hu ⟨x, hx⟩

end SpecializationUpperBound

namespace LowerSpace

section MaximalCriterion

variable {L : Type*} [CompleteLattice L]

/-- Every maximal element of `L` is completely meet-irreducible (`Max(L) ⊆ Irr^{++}(L)`). -/
theorem maximalSet_subset_completeIrredSet : maximalSet L ⊆ completeIrredSet L := by
  intro m hm S hmS
  by_contra hmnot
  have htop : ∀ x ∈ S, x = ⊤ := by
    intro x hx
    have hmx : m ≤ x := hmS ▸ sInf_le hx
    by_contra hxt
    exact hmnot ((hm.2 x hmx hxt) ▸ hx)
  have hsInf : sInf S = ⊤ := sInf_eq_top.mpr htop
  exact hm.1 (hmS.trans hsInf)

/-- Lemma 0.6: assuming `IsMaxBounded L` and `⊤ ∉ S` (i.e. `S ⊆ properSet L`), the
equivalence `(∀ x : L, hull S x = ∅ ↔ x = ⊤)` holds if and only if `maximalSet L ⊆ S`. -/
theorem hull_eq_empty_iff_eq_top_iff {S : Set L} (hmax : IsMaxBounded L) (htop : ⊤ ∉ S) :
    (∀ x : L, hull S x = ∅ ↔ x = ⊤) ↔ maximalSet L ⊆ S := by
  constructor
  · intro h m hm
    by_contra hmS
    have hempty : hull S m = ∅ := by
      ext ⟨s, hs⟩
      simp only [mem_hull_iff, mem_empty_iff_false, iff_false]
      intro hms
      have hst : WithLower.ofLower s ≠ ⊤ := fun htop' ↦ htop (htop' ▸ hs)
      exact hmS ((hm.2 (WithLower.ofLower s) hms hst) ▸ hs)
    exact hm.1 ((h m).mp hempty)
  · intro hsub x
    constructor
    · intro hempty
      by_contra hxt
      obtain ⟨m, hmMax, hxm⟩ := hmax x hxt
      have hmem : (⟨WithLower.toLower m, hsub hmMax⟩ : LowerSpace L S) ∈ hull S x := hxm
      rw [hempty] at hmem
      exact hmem
    · rintro rfl
      ext ⟨s, hs⟩
      simp only [mem_hull_iff, mem_empty_iff_false, iff_false]
      exact fun hle ↦ htop ((top_unique hle) ▸ hs)

/-- If `⊤ ∈ S` (e.g. `S = univ` on `Set (Fin 1)`), `hull S ⊤` is nonempty so Lemma 0.6
requires `⊤ ∉ S`. -/
theorem not_lfc_of_top_mem :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      Nontrivial L ∧ IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧
        IsMaxBounded L ∧ maximalSet L ⊆ S ∧ ¬ (∀ x : L, hull S x = ∅ ↔ x = ⊤) := by
  let _ : CommMonoid (Set (Fin 1)) := setCommMonoid (Fin 1)
  have hquant : IsQuantale (Set (Fin 1)) := isQuantale_set (Fin 1)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 1)) := isIntegral_set (Fin 1)
  have hnt : Nontrivial (Set (Fin 1)) :=
    ⟨⟨∅, univ, fun h ↦ by
      have : (0 : Fin 1) ∈ (∅ : Set (Fin 1)) := h.symm ▸ mem_univ 0
      simp at this⟩⟩
  have htop : IsCompactElement (⊤ : Set (Fin 1)) := by
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
    intro s hs
    refine ⟨s.toFinite.toFinset, fun _ hx ↦ s.toFinite.mem_toFinset.mp (Finset.mem_coe.mp hx), ?_⟩
    rw [Finset.sup_id_eq_sSup, s.toFinite.coe_toFinset]
    exact hs
  refine ⟨Set (Fin 1), inferInstance, setCommMonoid (Fin 1), hquant, hint, univ,
    hnt, inferInstance, htop, ?_, subset_univ _, ?_⟩
  · exact isMaxBounded_of_isCompactElement_top htop
  · intro h
    have hempty : hull (univ : Set (Set (Fin 1))) ⊤ = ∅ := (h ⊤).mpr rfl
    have hmem : (⟨WithLower.toLower ⊤, mem_univ _⟩ : LowerSpace (Set (Fin 1)) univ) ∈
        hull (univ : Set (Set (Fin 1))) ⊤ := by
      rw [mem_hull_iff]
      exact le_rfl
    rw [hempty] at hmem
    exact hmem

/-- Proposition 0.7: if `⊤` is compact in `L`, `L` satisfies `IsMaxBounded L`, and
`maximalSet L ⊆ S`, then `LowerSpace L S` is compact. -/
theorem compactSpace_of_maximalSet_subset {S : Set L}
    (hcompTop : IsCompactElement (⊤ : L)) (hmax : IsMaxBounded L) (hsub : maximalSet L ⊆ S) :
    CompactSpace (LowerSpace L S) := by
  refine compactSpace_generateFrom (topology_eq_generateFrom_compl_hull S) fun P hPsub hPcov ↦ ?_
  by_contra! hnofin
  let A : Set L := {x : L | (hull S x)ᶜ ∈ P}
  have hfinite_sup_ne_top : ∀ F : Finset L, ↑F ⊆ A → F.sup id ≠ ⊤ := by
    classical
    intro F hFA hFtop
    let Qfin : Finset (Set (LowerSpace L S)) := F.image (fun x ↦ (hull S x)ᶜ)
    have hQP : (Qfin : Set (Set (LowerSpace L S))) ⊆ P := by
      rintro U hU
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, Qfin] at hU
      obtain ⟨x, hxF, rfl⟩ := hU
      exact hFA hxF
    have hQfin : (Qfin : Set (Set (LowerSpace L S))).Finite := Qfin.finite_toSet
    obtain ⟨w, hw⟩ := nonempty_compl.mpr (hnofin (↑Qfin) hQP hQfin)
    simp only [mem_compl_iff, mem_sUnion, not_exists, not_and] at hw
    have hle : F.sup id ≤ WithLower.ofLower w.1 := by
      refine Finset.sup_le fun x hxF ↦ ?_
      by_contra hnot
      exact hw (hull S x)ᶜ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxF)) hnot
    have htop_le : ⊤ ≤ WithLower.ofLower w.1 := hFtop ▸ hle
    have hw_top : WithLower.ofLower w.1 = ⊤ := top_unique htop_le
    have hwP : w ∈ ⋃₀ P := hPcov ▸ mem_univ w
    obtain ⟨U, hUP, hwU⟩ := mem_sUnion.mp hwP
    obtain ⟨x, hxU⟩ := hPsub hUP
    rw [← hxU] at hwU
    exact hwU (by rw [mem_hull_iff, hw_top]; exact le_top)
  have hsSup_ne_top : sSup A ≠ ⊤ := by
    intro htop
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup] at hcompTop
    obtain ⟨F, hFA, hFtop⟩ := hcompTop A (le_of_eq htop.symm)
    exact hfinite_sup_ne_top F hFA (top_unique hFtop)
  obtain ⟨m, hmMax, hsSup_le_m⟩ := hmax (sSup A) hsSup_ne_top
  let mPt : LowerSpace L S := ⟨WithLower.toLower m, hsub hmMax⟩
  have hm_cov : mPt ∈ ⋃₀ P := hPcov ▸ mem_univ mPt
  obtain ⟨U, hUP, hmU⟩ := mem_sUnion.mp hm_cov
  obtain ⟨x, rfl⟩ := hPsub hUP
  have hxA : x ∈ A := hUP
  exact hmU ((le_sSup hxA).trans hsSup_le_m)

end MaximalCriterion

section CorollaryCompact

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- Corollary 0.8(1): `LowerSpace L (primeSet L)` is compact when `⊤` is compact. -/
theorem compactSpace_primeSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (primeSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_primeSet

omit [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] in
/-- Corollary 0.8(2): `LowerSpace L (maximalSet L)` is compact when `⊤` is compact. -/
theorem compactSpace_maximalSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (maximalSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop) Subset.rfl

/-- Corollary 0.8(3): `LowerSpace L (irredSet L)` is compact when `⊤` is compact. -/
theorem compactSpace_irredSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (irredSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_irredSet

/-- Corollary 0.8(4): `LowerSpace L (stronglyIrredSet L)` is compact when `⊤` is
compact. -/
theorem compactSpace_stronglyIrredSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (stronglyIrredSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_stronglyIrredSet

omit [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] in
/-- Corollary 0.8(5): `LowerSpace L (completeIrredSet L)` is compact when `⊤` is
compact. -/
theorem compactSpace_completeIrredSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (completeIrredSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_completeIrredSet

/-- Corollary 0.8(6): `LowerSpace L (radSet L)` is compact when `⊤` is compact. -/
theorem compactSpace_radSet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (radSet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_radSet

/-- Corollary 0.8(7): `LowerSpace L (primarySet L)` is compact when `⊤` is compact. -/
theorem compactSpace_primarySet (htop : IsCompactElement (⊤ : L)) :
    CompactSpace (LowerSpace L (primarySet L)) :=
  compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
    maximalSet_subset_primarySet

end CorollaryCompact

section CompactnessCharacterization

variable {L : Type*} [CompleteLattice L]

private lemma directedOn_exists_le_finset {P : Type*} [Preorder P] {K : Set P}
    (hdir : DirectedOn (· ≤ ·) K) {F : Finset P} (hFK : ↑F ⊆ K) (hFne : F.Nonempty) :
    ∃ m ∈ K, ∀ z ∈ F, z ≤ m := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at hFne
  | insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, hFK (Finset.mem_insert_self a ∅), fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz]⟩
    · obtain ⟨m, hmK, hmax⟩ := ih
        (Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s)) hFK) hsne
      have haK : a ∈ K := hFK (Finset.mem_insert_self a s)
      obtain ⟨u, huK, hau, hmu⟩ := hdir a haK m hmK
      refine ⟨u, huK, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hau
      · exact (hmax z hzs).trans hmu

private lemma exists_le_maximal_of_compactSpace_subtype {P : Type*} [CompleteLattice P] {S : Set P}
    (hcomp : CompactSpace (LowerSpace P S)) {x : P} (hx : x ∈ S) :
    ∃ m ∈ S, (∀ y ∈ S, m ≤ y → y = m) ∧ x ≤ m := by
  let X := LowerSpace P S
  let C : Set P := {y ∈ S | x ≤ y}
  have hCcl : IsClosed {y : X | WithLower.ofLower y.1 ∈ C} := by
    have : {y : X | WithLower.ofLower y.1 ∈ C} = hull S x := by
      ext y
      rw [mem_hull_iff]
      simp only [C, mem_ofPred_eq, and_iff_right y.2]
    rw [this]
    exact isClosed_hull S x
  have hCcomp : IsCompact {y : X | WithLower.ofLower y.1 ∈ C} := hCcl.isCompact
  have hzorn := zorn_le_nonempty₀ C (fun K hKC hKchain y hyK ↦ by
    have hfin : ∀ F : Finset P, ↑F ⊆ K →
        ({y : X | WithLower.ofLower y.1 ∈ C} ∩ ⋂ z ∈ F, hull S z).Nonempty := by
      intro F hFK
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact ⟨⟨WithLower.toLower y, (hKC hyK).1⟩, hKC hyK, by simp⟩
      · obtain ⟨m, hmK, hmmax⟩ := directedOn_exists_le_finset hKchain.directedOn hFK hFne
        refine ⟨⟨WithLower.toLower m, (hKC hmK).1⟩, hKC hmK, ?_⟩
        simp only [mem_iInter]
        intro z hzF
        rw [mem_hull_iff]
        exact hmmax z hzF
    have hfam : ∀ z : K, IsClosed (hull S z.1) := fun z ↦ isClosed_hull S z.1
    obtain ⟨u, huC, huK⟩ := hCcomp.inter_iInter_nonempty (fun z : K ↦ hull S z.1) hfam (fun F ↦ by
      classical
      let F' : Finset P := F.image Subtype.val
      have hF'K : ↑F' ⊆ K := by
        intro a ha
        simp only [Finset.coe_image, mem_image, F'] at ha
        obtain ⟨z, _, rfl⟩ := ha
        exact z.2
      obtain ⟨w, hwC, hwF'⟩ := hfin F' hF'K
      refine ⟨w, hwC, ?_⟩
      simp only [mem_iInter] at hwF' ⊢
      intro z hzF
      exact hwF' z.1 (Finset.mem_image_of_mem _ hzF))
    refine ⟨WithLower.ofLower u.1, huC, fun z hzK ↦ ?_⟩
    exact mem_iInter.mp huK ⟨z, hzK⟩) x ⟨hx, le_rfl⟩
  obtain ⟨m, hxm, hmC, hmax⟩ := hzorn
  exact ⟨m, hmC.1, fun y hyS hmy ↦ le_antisymm (hmax ⟨hyS, hmC.2.trans hmy⟩ hmy) hmy, hmC.2⟩

/-- Proposition 0.10: for any multiplicative lattice `L` (in fact any complete lattice)
and class `S : Set L`, `LowerSpace L S` is compact if and only if every `x ∈ S` lies below some
maximal element of `S` and the subspace of maximal elements of `S` is compact. -/
theorem compactSpace_iff_max (S : Set L) :
    CompactSpace (LowerSpace L S) ↔
      (∀ x ∈ S, ∃ m ∈ S, (∀ y ∈ S, m ≤ y → y = m) ∧ x ≤ m) ∧
      CompactSpace (LowerSpace L {m ∈ S | ∀ y ∈ S, m ≤ y → y = m}) := by
  let M : Set L := {m ∈ S | ∀ z ∈ S, m ≤ z → z = m}
  constructor
  · intro hcomp
    refine ⟨fun x hx ↦ exists_le_maximal_of_compactSpace_subtype hcomp hx, ⟨?_⟩⟩
    rw [isCompact_iff_finite_subcover]
    intro ι U hUop hUcov
    have hU' : ∀ i, ∃ V : Set (WithLower L), IsOpen V ∧
        (Subtype.val : LowerSpace L M → WithLower L) ⁻¹' V = U i :=
      fun i ↦ isOpen_induced_iff.mp (hUop i)
    choose V hVop hUV using hU'
    have hVcov : (univ : Set (LowerSpace L S)) ⊆ ⋃ i, Subtype.val ⁻¹' V i := by
      intro x _
      obtain ⟨m, hmS, hmmax, hxm⟩ :=
        exists_le_maximal_of_compactSpace_subtype hcomp x.2
      have hmM : (⟨WithLower.toLower m, hmS, hmmax⟩ : LowerSpace L M) ∈ univ := mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcov hmM)
      rw [← hUV i] at hi
      have hlow : IsLowerSet (V i) := IsLower.isLowerSet_of_isOpen (hVop i)
      exact mem_iUnion.mpr ⟨i, hlow hxm hi⟩
    obtain ⟨t, ht⟩ := (@CompactSpace.isCompact_univ _ _ hcomp).elim_finite_subcover
      (fun i ↦ (Subtype.val : LowerSpace L S → WithLower L) ⁻¹' V i)
      (fun i ↦ (hVop i).preimage continuous_subtype_val) hVcov
    refine ⟨t, fun m _ ↦ ?_⟩
    obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht (mem_univ ⟨m.1, m.2.1⟩))
    exact mem_iUnion₂.mpr ⟨i, hit, (hUV i).symm ▸ hi⟩
  · rintro ⟨hbound, hMcomp⟩
    refine ⟨?_⟩
    rw [isCompact_iff_finite_subcover]
    intro ι U hUop hUcov
    have hU' : ∀ i, ∃ V : Set (WithLower L), IsOpen V ∧
        (Subtype.val : LowerSpace L S → WithLower L) ⁻¹' V = U i :=
      fun i ↦ isOpen_induced_iff.mp (hUop i)
    choose V hVop hUV using hU'
    have hMcov : (univ : Set (LowerSpace L M)) ⊆ ⋃ i, Subtype.val ⁻¹' V i := by
      intro m _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcov (mem_univ ⟨m.1, m.2.1⟩))
      rw [← hUV i] at hi
      exact mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨t, ht⟩ := (@CompactSpace.isCompact_univ _ _ hMcomp).elim_finite_subcover
      (fun i ↦ (Subtype.val : LowerSpace L M → WithLower L) ⁻¹' V i)
      (fun i ↦ (hVop i).preimage continuous_subtype_val) hMcov
    refine ⟨t, fun x _ ↦ ?_⟩
    obtain ⟨m, hmS, hmmax, hxm⟩ := hbound (WithLower.ofLower x.1) x.2
    obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht (mem_univ ⟨WithLower.toLower m, hmS, hmmax⟩))
    have hlow : IsLowerSet (V i) := IsLower.isLowerSet_of_isOpen (hVop i)
    refine mem_iUnion₂.mpr ⟨i, hit, ?_⟩
    rw [← hUV i]
    exact hlow hxm hi

end CompactnessCharacterization

end LowerSpace

end MulLattice

end Papers.arxiv_2407_04665
