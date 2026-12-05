module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.FinPermReflect

/-!
# Equivalence Transport and `Alt 4` Reflection Bridges

This module provides equivalence transport lemmas for Condorcet domain properties under
`LinearOrdering.map`, maximal-width criteria for Black single-peaked domains, and reflection
bridges lifting `Fin 4` computable checks to `Alt 4`.

## Main declarations

- Transport equivalences: `satisfiesNever_image_map_apply_iff`, `isAmple_image_map_iff`,
  `isCopious_image_map_iff`, `hasMaximalWidth_image_map_iff`, `isArrowSinglePeaked_image_map_iff`,
  `isBlackSinglePeaked_image_map_iff`, `isSingleCrossing_image_map_iff`, `isBetween_map_iff`,
  `coveringGraph_image_map_adj_iff`, `encard_image_map`
- Black single-peaked criteria: `eq_blackSinglePeaked_of_isMaximal_of_subset`,
  `not_isBlackSinglePeaked_of_isMaximal_of_not_hasMaximalWidth`
- `Alt 4` constructors & reflection bridges: `mkAlt4`, `domainAlt4`, `isCondorcet_domainAlt4_iff`,
  `isMaximal_domainAlt4_iff`, `isAmple_domainAlt4_iff`, `isCopious_domainAlt4_iff`,
  `hasMaximalWidth_domainAlt4_iff`, `isArrowSP_domainAlt4_iff`,
  `isSingleCrossing_of_domainAlt4`, `satisfiesNever_domainAlt4_iff`,
  `domainAlt4_eq_inter_four_never_of_bool`, `coveringGraph_domainAlt4_exact_edges_of_bool`

## Source correspondence

Supports transport and verification across `NLjoins.tex`
(`arXiv:2412.09852v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section Transport

variable {α β : Type*}

/-- Transport of `SatisfiesNever` along `e : α ≃ β` evaluated on images. -/
theorem satisfiesNever_image_map_apply_iff (e : α ≃ β) (D : Set (LinearOrdering α))
    (x a b c : α) (k : RankPos) :
    SatisfiesNever (LinearOrdering.map e '' D) (e x) (e a) (e b) (e c) k ↔
      SatisfiesNever D x a b c k := by
  simpa using satisfiesNever_map_iff e D (e x) (e a) (e b) (e c) k

/-- Transport along an equivalence preserves ampleness. -/
theorem isAmple_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsAmple (LinearOrdering.map e '' D) ↔ IsAmple D := by
  rw [isAmple_def, isAmple_def]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := h (e a) (e b) (e.injective.ne hab)
    exact ⟨w, hw, by simpa using hlt⟩
  · obtain ⟨w, hw, hlt⟩ := h (e.symm a) (e.symm b) (e.symm.injective.ne hab)
    exact ⟨w.map e, ⟨w, hw, rfl⟩, by simpa using hlt⟩

/-- Transport along an equivalence preserves copiousness. -/
theorem isCopious_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsCopious (LinearOrdering.map e '' D) ↔ IsCopious D := by
  have himg : ∀ (S : Set α),
      (LinearOrdering.map
        { toFun := fun x : S ↦ (⟨e x.1, ⟨x.1, x.2, rfl⟩⟩ : e '' S)
          invFun := fun y : e '' S ↦ ⟨e.symm y.1, by
            rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }) ''
        restrictSet S D =
      restrictSet (e '' S) (LinearOrdering.map e '' D) := by
    intro S
    ext u
    simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w.map e, ⟨w, hw, rfl⟩, ?_⟩
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w.restrict S, ⟨w, hw, rfl⟩, ?_⟩
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt]
  have htriple : ∀ a b c : α,
      (restrictSet ({e a, e b, e c} : Set β) (LinearOrdering.map e '' D)).encard =
        (restrictSet ({a, b, c} : Set α) D).encard := by
    intro a b c
    have hs : e '' ({a, b, c} : Set α) = {e a, e b, e c} := by
      ext y; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hs, ← himg {a, b, c}, (LinearOrdering.map_injective _).encard_image]
  rw [isCopious_def, isCopious_def]
  refine ⟨fun h a b c hab hac hbc ↦ ?_, fun h a b c hab hac hbc ↦ ?_⟩
  · rw [← htriple a b c]
    exact h (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  · have h' := h (e.symm a) (e.symm b) (e.symm c) (e.symm.injective.ne hab)
      (e.symm.injective.ne hac) (e.symm.injective.ne hbc)
    have h4 := htriple (e.symm a) (e.symm b) (e.symm c)
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h4
    exact h4.trans h'

/-- Transport along an equivalence preserves maximal width. -/
theorem hasMaximalWidth_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    HasMaximalWidth (LinearOrdering.map e '' D) ↔ HasMaximalWidth D := by
  rw [hasMaximalWidth_def, hasMaximalWidth_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', hrev⟩⟩
    rw [LinearOrdering.map_reverse] at hrev
    exact ⟨w, hw, (LinearOrdering.map_injective e hrev) ▸ hw'⟩
  · rintro ⟨w, hw, hwrev⟩
    refine ⟨w.map e, ⟨w, hw, rfl⟩, ?_⟩
    rw [LinearOrdering.map_reverse]
    exact ⟨w.reverse, hwrev, rfl⟩

/-- Transport along an equivalence preserves Arrow single-peakedness. -/
theorem isArrowSinglePeaked_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsArrowSinglePeaked (LinearOrdering.map e '' D) ↔ IsArrowSinglePeaked D := by
  rw [isArrowSinglePeaked_def, isArrowSinglePeaked_def]
  refine ⟨fun h a b c hab hac hbc ↦ ?_, fun h a b c hab hac hbc ↦ ?_⟩
  · obtain ⟨y, hy, hsat⟩ :=
      h (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
    rcases hy with rfl | rfl | rfl
    · exact ⟨a, by simp, (satisfiesNever_image_map_apply_iff e D a a b c .third).mp hsat⟩
    · exact ⟨b, by simp, (satisfiesNever_image_map_apply_iff e D b a b c .third).mp hsat⟩
    · exact ⟨c, by simp, (satisfiesNever_image_map_apply_iff e D c a b c .third).mp hsat⟩
  · obtain ⟨x, hx, hsat⟩ := h (e.symm a) (e.symm b) (e.symm c)
      (e.symm.injective.ne hab) (e.symm.injective.ne hac) (e.symm.injective.ne hbc)
    refine ⟨e x, by rcases hx with rfl | rfl | rfl <;> simp, ?_⟩
    rw [satisfiesNever_map_iff]
    simpa using hsat

/-- Transport along an equivalence preserves Black single-peakedness. -/
theorem isBlackSinglePeaked_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsBlackSinglePeaked (LinearOrdering.map e '' D) ↔ IsBlackSinglePeaked D := by
  have hmem : ∀ (spec : LinearOrdering α) (w : LinearOrdering α),
      w.map e ∈ blackSinglePeaked (spec.map e) ↔ w ∈ blackSinglePeaked spec := by
    intro spec w
    simp only [mem_blackSinglePeaked, LinearOrdering.map_lt]
    refine ⟨fun h a b c hab hbc hat ↦ ?_, fun h a b c hab hbc hat ↦ ?_⟩
    · refine h (e a) (e b) (e c) (by simpa using hab) (by simpa using hbc) ?_
      rwa [atTripleRank_map_apply_iff]
    · refine h (e.symm a) (e.symm b) (e.symm c) hab hbc ?_
      rw [atTripleRank_map_iff] at hat
      exact hat
  rw [isBlackSinglePeaked_def, isBlackSinglePeaked_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨spec, hsub⟩
    refine ⟨spec.map e.symm, fun w hw ↦ ?_⟩
    have h1 := hsub ⟨w, hw, rfl⟩
    have h2 : spec = (spec.map e.symm).map e := by rw [LinearOrdering.map_trans]; simp
    rw [h2] at h1
    exact (hmem (spec.map e.symm) w).mp h1
  · rintro ⟨spec, hsub⟩
    refine ⟨spec.map e, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hmem spec w).mpr (hsub hw)

/-- Transport along an equivalence preserves single-crossingness. -/
theorem isSingleCrossing_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsSingleCrossing (LinearOrdering.map e '' D) ↔ IsSingleCrossing D := by
  let f : D ≃ (LinearOrdering.map e '' D) :=
    { toFun := fun u ↦ ⟨u.1.map e, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun u ↦ ⟨u.1.map e.symm, by
        rcases u.2 with ⟨w, hw, hweq⟩
        rw [← hweq, LinearOrdering.map_trans]; simpa using hw⟩
      left_inv := fun u ↦ Subtype.ext (by
        change (u.1.map e).map e.symm = u.1
        rw [LinearOrdering.map_trans]; simp)
      right_inv := fun u ↦ Subtype.ext (by
        change (u.1.map e.symm).map e = u.1
        rw [LinearOrdering.map_trans]; simp) }
  rw [isSingleCrossing_def, isSingleCrossing_def]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.map f.symm, fun a b hab u v w huv hvw heq ↦ ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.map f, fun a b hab u v w huv hvw heq ↦ ?_⟩⟩
  · have h' := hr (e a) (e b) (e.injective.ne hab) (f u) (f v) (f w)
      (by simpa [f] using huv) (by simpa [f] using hvw) (by simpa [f] using heq)
    simpa [f] using h'
  · have h' := hr (e.symm a) (e.symm b) (e.symm.injective.ne hab)
      (f.symm u) (f.symm v) (f.symm w)
      (by simpa [f] using huv) (by simpa [f] using hvw) (by simpa [f] using heq)
    simpa [f] using h'

/-- Transport along an equivalence preserves `IsBetween`. -/
theorem isBetween_map_iff (e : α ≃ β) (u w v : LinearOrdering α) :
    IsBetween (u.map e) (w.map e) (v.map e) ↔ IsBetween u w v := by
  rw [isBetween_def, isBetween_def]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa using h (e x) (e y) (by simpa using hxy)
  · simpa using h (e.symm x) (e.symm y) (by simpa using hxy)

/-- Adjacency in `coveringGraph (LinearOrdering.map e '' D)` matches adjacency in
`coveringGraph D`. -/
theorem coveringGraph_image_map_adj_iff (e : α ≃ β) (D : Set (LinearOrdering α))
    {u v : LinearOrdering α} (hu : u ∈ D) (hv : v ∈ D) :
    (coveringGraph (LinearOrdering.map e '' D)).Adj
      ⟨u.map e, ⟨u, hu, rfl⟩⟩ ⟨v.map e, ⟨v, hv, rfl⟩⟩ ↔
      (coveringGraph D).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [coveringGraph_adj_iff, coveringGraph_adj_iff]
  have hne : (⟨u.map e, ⟨u, hu, rfl⟩⟩ : LinearOrdering.map e '' D) ≠
      ⟨v.map e, ⟨v, hv, rfl⟩⟩ ↔ (⟨u, hu⟩ : D) ≠ ⟨v, hv⟩ := by
    simp only [ne_eq, Subtype.ext_iff, (LinearOrdering.map_injective e).eq_iff]
  refine and_congr hne ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have h' := h ⟨w.1.map e, ⟨w.1, w.2, rfl⟩⟩ ((isBetween_map_iff e u w.1 v).mpr hw)
    rcases h' with h1 | h2
    · exact Or.inl (Subtype.ext (LinearOrdering.map_injective e (congrArg Subtype.val h1)))
    · exact Or.inr (Subtype.ext (LinearOrdering.map_injective e (congrArg Subtype.val h2)))
  · rcases w with ⟨w', ⟨w₀, hw₀, rfl⟩⟩
    have h' := h ⟨w₀, hw₀⟩ ((isBetween_map_iff e u w₀ v).mp hw)
    rcases h' with h1 | h2
    · exact Or.inl (Subtype.ext (congrArg (fun x : D ↦ x.1.map e) h1))
    · exact Or.inr (Subtype.ext (congrArg (fun x : D ↦ x.1.map e) h2))

/-- Transport along an equivalence preserves cardinality. -/
theorem encard_image_map (e : α ≃ β) (D : Set (LinearOrdering α)) :
    (LinearOrdering.map e '' D).encard = D.encard :=
  (LinearOrdering.map_injective e).encard_image D

end Transport

section BlackSinglePeaked

variable {α : Type*}

/-- Any maximal Condorcet domain contained in `blackSinglePeaked spec` equals
`blackSinglePeaked spec`. -/
theorem eq_blackSinglePeaked_of_isMaximal_of_subset {D : Set (LinearOrdering α)}
    {spec : LinearOrdering α} (hmax : IsMaximal D) (hsub : D ⊆ blackSinglePeaked spec) :
    D = blackSinglePeaked spec := by
  rw [isMaximal_def] at hmax
  refine Set.Subset.antisymm hsub fun w hw ↦ hmax.2 w ?_
  exact (isCondorcet_blackSinglePeaked spec).mono (Set.insert_subset hw hsub)

/-- A maximal Condorcet domain without maximal width cannot be Black single-peaked. -/
theorem not_isBlackSinglePeaked_of_isMaximal_of_not_hasMaximalWidth
    {D : Set (LinearOrdering α)} (hmax : IsMaximal D) (hnw : ¬HasMaximalWidth D) :
    ¬IsBlackSinglePeaked D := by
  rw [isBlackSinglePeaked_def]
  rintro ⟨spec, hsub⟩
  rw [eq_blackSinglePeaked_of_isMaximal_of_subset hmax hsub] at hnw
  exact hnw (hasMaximalWidth_blackSinglePeaked spec)

end BlackSinglePeaked

section Alt4Bridge

/-- Construct a `LinearOrdering (Alt 4)` from `t : PermTuple4`. -/
def mkAlt4 (t : PermTuple4) : LinearOrdering (Alt 4) :=
  (mkOrder4 t).map (altEquivFin 4).symm

/-- Definitional unfolding of `mkAlt4`. -/
theorem mkAlt4_def (t : PermTuple4) :
    mkAlt4 t = (mkOrder4 t).map (altEquivFin 4).symm := by
  unfold mkAlt4; rfl

/-- Characterization of `AtTripleRank` on `mkAlt4 t` via `atRank4Bool`. -/
theorem atTripleRank_mkAlt4_iff (t : PermTuple4) (x a b c : Fin 4) (k : RankPos) :
    AtTripleRank (mkAlt4 t) ((altEquivFin 4).symm x) ((altEquivFin 4).symm a)
      ((altEquivFin 4).symm b) ((altEquivFin 4).symm c) k ↔ atRank4Bool t x a b c k = true := by
  rw [mkAlt4_def, atTripleRank_map_apply_iff, atRank4Bool_iff]

/-- Characterization of `lt` for `mkAlt4 t`. -/
@[simp]
theorem mkAlt4_lt_iff (t : PermTuple4) (x y : Alt 4) :
    (mkAlt4 t).lt x y ↔ pos4 t (altEquivFin 4 x) < pos4 t (altEquivFin 4 y) := by
  rw [mkAlt4_def, LinearOrdering.map_lt, Equiv.symm_symm, mkOrder4_lt_iff]

/-- `mkAlt4` is injective. -/
theorem mkAlt4_injective : Function.Injective mkAlt4 :=
  (LinearOrdering.map_injective _).comp mkOrder4_injective

/-- Injectivity equivalence for `mkAlt4`. -/
@[simp]
theorem mkAlt4_inj {t₁ t₂ : PermTuple4} : mkAlt4 t₁ = mkAlt4 t₂ ↔ t₁ = t₂ :=
  mkAlt4_injective.eq_iff

/-- Domain on `Alt 4` generated by a list of `PermTuple4`. -/
def domainAlt4 (L : List PermTuple4) : Set (LinearOrdering (Alt 4)) :=
  LinearOrdering.map (altEquivFin 4).symm '' domain4 L

/-- Membership characterization for `domainAlt4`. -/
@[simp]
theorem mem_domainAlt4_iff (L : List PermTuple4) (t : PermTuple4) :
    mkAlt4 t ∈ domainAlt4 L ↔ t ∈ L := by
  refine ⟨?_, fun ht ↦ ⟨mkOrder4 t, (mem_domain4_iff L t).mpr ht, rfl⟩⟩
  rintro ⟨w, hw, heq⟩
  have hweq : w = mkOrder4 t := LinearOrdering.map_injective _ heq
  rw [hweq, mem_domain4_iff] at hw
  exact hw

/-- Elimination rule for `domainAlt4 L`. -/
theorem mem_domainAlt4_exists (L : List PermTuple4) {w : LinearOrdering (Alt 4)} :
    w ∈ domainAlt4 L ↔ ∃ t ∈ L, mkAlt4 t = w := by
  refine ⟨?_, fun ⟨t, ht, htw⟩ ↦ htw ▸ (mem_domainAlt4_iff L t).mpr ht⟩
  rintro ⟨u, hu, rfl⟩
  obtain ⟨t, rfl⟩ := exists_mkOrder4 u
  rw [mem_domain4_iff] at hu
  exact ⟨t, hu, rfl⟩

/-- `domainAlt4 L` is a Condorcet domain iff `isCondorcet4Bool L = true`. -/
theorem isCondorcet_domainAlt4_iff (L : List PermTuple4) :
    IsCondorcet (domainAlt4 L) ↔ isCondorcet4Bool L = true := by
  rw [domainAlt4, isCondorcet_image_map_iff, isCondorcet4Bool_iff]

/-- `domainAlt4 L` is maximal iff `isMaximal4Bool L = true`. -/
theorem isMaximal_domainAlt4_iff (L : List PermTuple4) :
    IsMaximal (domainAlt4 L) ↔ isMaximal4Bool L = true := by
  rw [domainAlt4, isMaximal_image_map_iff, isMaximal4Bool_iff]

/-- `domainAlt4 L` is ample iff `isAmple4Bool L = true`. -/
theorem isAmple_domainAlt4_iff (L : List PermTuple4) :
    IsAmple (domainAlt4 L) ↔ isAmple4Bool L = true := by
  rw [domainAlt4, isAmple_image_map_iff, isAmple4Bool_iff]

/-- `domainAlt4 L` is copious iff `isCopious4Bool L = true`. -/
theorem isCopious_domainAlt4_iff (L : List PermTuple4) :
    IsCopious (domainAlt4 L) ↔ isCopious4Bool L = true := by
  rw [domainAlt4, isCopious_image_map_iff, isCopious4Bool_iff]

/-- `domainAlt4 L` has maximal width iff `hasMaximalWidth4Bool L = true`. -/
theorem hasMaximalWidth_domainAlt4_iff (L : List PermTuple4) :
    HasMaximalWidth (domainAlt4 L) ↔ hasMaximalWidth4Bool L = true := by
  rw [domainAlt4, hasMaximalWidth_image_map_iff, hasMaximalWidth4Bool_iff]

/-- `domainAlt4 L` is Arrow single-peaked iff `isArrowSP4Bool L = true`. -/
theorem isArrowSP_domainAlt4_iff (L : List PermTuple4) :
    IsArrowSinglePeaked (domainAlt4 L) ↔ isArrowSP4Bool L = true := by
  rw [domainAlt4, isArrowSinglePeaked_image_map_iff, isArrowSP4Bool_iff]

/-- If `isSingleCrossingListBool L = true`, then `domainAlt4 L` is single-crossing. -/
theorem isSingleCrossing_of_domainAlt4 {L : List PermTuple4}
    (h : isSingleCrossingListBool L = true) : IsSingleCrossing (domainAlt4 L) := by
  rw [domainAlt4, isSingleCrossing_image_map_iff]
  exact isSingleCrossing_of_listBool h

/-- Characterization of `SatisfiesNever` on `domainAlt4 L` via `satisfiesNever4Bool`. -/
theorem satisfiesNever_domainAlt4_iff (L : List PermTuple4) (x a b c : Fin 4) (k : RankPos) :
    SatisfiesNever (domainAlt4 L) ((altEquivFin 4).symm x) ((altEquivFin 4).symm a)
      ((altEquivFin 4).symm b) ((altEquivFin 4).symm c) k ↔
      satisfiesNever4Bool L x a b c k = true := by
  rw [domainAlt4, satisfiesNever_image_map_apply_iff, satisfiesNever4Bool_iff]

/-- A 4-condition specification on `Fin 4`. -/
abbrev NeverSpec4 : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4 × RankPos

/-- Boolean check that `domain4 L` equals the intersection of four `neverTripleDomain`s. -/
@[expose] def eqFourNever4Bool (L : List PermTuple4) (c₁ c₂ c₃ c₄ : NeverSpec4) : Bool :=
  allPermTuples4.all fun t ↦
    L.any (· == t) ==
      (!atRank4Bool t c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2.1 c₁.2.2.2.2 &&
       !atRank4Bool t c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2.1 c₂.2.2.2.2 &&
       !atRank4Bool t c₃.1 c₃.2.1 c₃.2.2.1 c₃.2.2.2.1 c₃.2.2.2.2 &&
       !atRank4Bool t c₄.1 c₄.2.1 c₄.2.2.1 c₄.2.2.2.1 c₄.2.2.2.2)

/-- Lift a single `NeverSpec4` to a `neverTripleDomain` on `Alt 4`. -/
def neverDomainAlt4 (c : NeverSpec4) : Set (LinearOrdering (Alt 4)) :=
  neverTripleDomain ((altEquivFin 4).symm c.1) ((altEquivFin 4).symm c.2.1)
    ((altEquivFin 4).symm c.2.2.1) ((altEquivFin 4).symm c.2.2.2.1) c.2.2.2.2

/-- If `eqFourNever4Bool L c₁ c₂ c₃ c₄ = true`, then `domainAlt4 L` equals the intersection
of the four corresponding never-triple domains. -/
theorem domainAlt4_eq_inter_four_never_of_bool (L : List PermTuple4)
    (c₁ c₂ c₃ c₄ : NeverSpec4) (h : eqFourNever4Bool L c₁ c₂ c₃ c₄ = true) :
    domainAlt4 L =
      neverDomainAlt4 c₁ ∩ neverDomainAlt4 c₂ ∩ neverDomainAlt4 c₃ ∩ neverDomainAlt4 c₄ := by
  have hmem : ∀ (c : NeverSpec4) (t : PermTuple4),
      mkAlt4 t ∈ neverDomainAlt4 c ↔ atRank4Bool t c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = false :=
    fun c t ↦ by
      simp only [neverDomainAlt4, mem_neverTripleDomain, mkAlt4, atTripleRank_map_apply_iff,
        ← atRank4Bool_iff, Bool.not_eq_true]
  ext w
  obtain ⟨t, ht_eq⟩ := exists_mkOrder4 (w.map (altEquivFin 4))
  have hw : w = mkAlt4 t := by
    have hmap : (w.map (altEquivFin 4)).map (altEquivFin 4).symm = w := by
      rw [LinearOrdering.map_trans]; simp
    rw [← hmap, ← ht_eq, mkAlt4]
  rw [hw]
  simp only [eqFourNever4Bool, List.all_eq_true, beq_iff_eq] at h
  have ht := h t (mem_allPermTuples4 t)
  simp only [Set.mem_inter_iff, mem_domainAlt4_iff, hmem]
  have hL : t ∈ L ↔ L.any (· == t) = true := by simp [List.any_eq_true]
  rw [hL, ht]
  simp [Bool.and_eq_true]

/-- Boolean check that the covering graph of `domain4 L` has the exact undirected edge list
`edges`. -/
@[expose] def hasExactEdgesBool (L : List PermTuple4)
    (edges : List (PermTuple4 × PermTuple4)) : Bool :=
  L.all fun u ↦ L.all fun v ↦
    edge4Bool L u v == (edges.any (· == (u, v)) || edges.any (· == (v, u)))

/-- Exact adjacency characterization for `coveringGraph (domainAlt4 L)` from
`hasExactEdgesBool`. -/
theorem coveringGraph_domainAlt4_exact_edges_of_bool (L : List PermTuple4)
    (edges : List (PermTuple4 × PermTuple4)) (h : hasExactEdgesBool L edges = true)
    (u v : domainAlt4 L) :
    (coveringGraph (domainAlt4 L)).Adj u v ↔
      ∃ p ∈ edges, (u.1 = mkAlt4 p.1 ∧ v.1 = mkAlt4 p.2) ∨
        (u.1 = mkAlt4 p.2 ∧ v.1 = mkAlt4 p.1) := by
  obtain ⟨tu, htu, hueq⟩ := (mem_domainAlt4_exists L).mp u.2
  obtain ⟨tv, htv, hveq⟩ := (mem_domainAlt4_exists L).mp v.2
  have hu_eq : u = ⟨(mkOrder4 tu).map (altEquivFin 4).symm,
      ⟨mkOrder4 tu, (mem_domain4_iff L tu).mpr htu, rfl⟩⟩ := Subtype.ext hueq.symm
  have hv_eq : v = ⟨(mkOrder4 tv).map (altEquivFin 4).symm,
      ⟨mkOrder4 tv, (mem_domain4_iff L tv).mpr htv, rfl⟩⟩ := Subtype.ext hveq.symm
  rw [hu_eq, hv_eq]
  change (coveringGraph (LinearOrdering.map (altEquivFin 4).symm '' domain4 L)).Adj
      ⟨(mkOrder4 tu).map (altEquivFin 4).symm, ⟨mkOrder4 tu, (mem_domain4_iff L tu).mpr htu, rfl⟩⟩
      ⟨(mkOrder4 tv).map (altEquivFin 4).symm, ⟨mkOrder4 tv, (mem_domain4_iff L tv).mpr htv, rfl⟩⟩ ↔
    _
  rw [coveringGraph_image_map_adj_iff _ _ ((mem_domain4_iff L tu).mpr htu)
      ((mem_domain4_iff L tv).mpr htv), coveringGraph_domain4_adj_iff L htu htv]
  simp only [hasExactEdgesBool, List.all_eq_true, beq_iff_eq] at h
  have he := h tu htu tv htv
  rw [he]
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Prod.ext_iff]
  change ((∃ p ∈ edges, p.1 = tu ∧ p.2 = tv) ∨ (∃ p ∈ edges, p.1 = tv ∧ p.2 = tu)) ↔
    ∃ p ∈ edges, (mkAlt4 tu = mkAlt4 p.1 ∧ mkAlt4 tv = mkAlt4 p.2) ∨
      (mkAlt4 tu = mkAlt4 p.2 ∧ mkAlt4 tv = mkAlt4 p.1)
  simp only [mkAlt4_inj]
  exact ⟨fun o ↦ o.elim (fun ⟨p, hp, h1, h2⟩ ↦ ⟨p, hp, Or.inl ⟨h1.symm, h2.symm⟩⟩)
      (fun ⟨p, hp, h1, h2⟩ ↦ ⟨p, hp, Or.inr ⟨h2.symm, h1.symm⟩⟩),
    fun ⟨p, hp, o⟩ ↦ o.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨p, hp, h1.symm, h2.symm⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨p, hp, h2.symm, h1.symm⟩)⟩

end Alt4Bridge

end Papers.arxiv_2412_09852

end
