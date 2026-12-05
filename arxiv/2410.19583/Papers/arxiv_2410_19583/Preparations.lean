module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v1, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.Defs

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Section 3.1 Preparations: Cardinality Bounds and Strongly Disjoint Subfamilies

Formalization of the cardinal path-meeting bounds and transfinite extraction of strongly disjoint
subfamilies from Section 3.1 ("Preparations") of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.finite_vertSet`, `pathsMeeting`, `finite_pathsMeeting`,
  `card_pathsMeeting_biUnion_lt`, `card_disjoint_meeting_lt`: cardinal bounds on paths in `L.P`
  intersecting a trail or family of trails.
- `Papers.arxiv_2410_19583.exists_stronglyDisjoint_of_infinite`: for every infinite cardinal `κ`,
  every `κ`-sized family `𝒯` of pairwise vertex-disjoint trails contains a `κ`-sized strongly
  disjoint subfamily `𝒯' ⊆ 𝒯`.

## Source correspondence

- Section 3.1 (`arXiv:2410.19583v1`, `obs: dis to strongly dis`):
  `exists_stronglyDisjoint_of_infinite` (generalized to arbitrary pairwise vertex-disjoint trail
  families, since the transfinite selection uses only vertex finiteness of trails).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

/-! ### 1. Cardinality Bounds and Strongly Disjoint Subfamilies -/

section StronglyDisjointExtraction

variable {V : Type u}

/-- Every trail `T` has a finite vertex set `T.vertSet`. -/
theorem finite_vertSet (T : Trail V) : T.vertSet.Finite := by
  simp [Trail.vertSet_def]

/-- The set of paths in `L.P` meeting a trail `T`. -/
def pathsMeeting (L : PartiallyLinkedWeb V) (T : Trail V) : Set (Trail V) :=
  {P ∈ L.P | (T.vertSet ∩ P.vertSet).Nonempty}

/-- Definitional unfolding of `pathsMeeting`. -/
lemma pathsMeeting_def (L : PartiallyLinkedWeb V) (T : Trail V) :
    pathsMeeting L T = {P ∈ L.P | (T.vertSet ∩ P.vertSet).Nonempty} := rfl

/-- On a pairwise disjoint trail family `L.P`, any single trail `T` meets finitely many paths
in `L.P`. -/
theorem finite_pathsMeeting (L : PartiallyLinkedWeb V) (T : Trail V) :
    (pathsMeeting L T).Finite := by
  classical
  let f : V → Set (Trail V) := fun v ↦
    if hv : v ∈ trailVertSet L.P then {(L.existsUnique_mem_of_mem_trailVertSet hv).choose} else ∅
  have hsub : pathsMeeting L T ⊆ ⋃ v ∈ T.vertSet, f v := by
    intro P ⟨hP, v, hvT, hvP⟩
    have hv : v ∈ trailVertSet L.P := mem_trailVertSet_iff.mpr ⟨P, hP, hvP⟩
    refine Set.mem_biUnion hvT ?_
    dsimp only [f]
    split_ifs
    exact Set.mem_singleton_iff.mpr
      ((L.existsUnique_mem_of_mem_trailVertSet hv).choose_spec.2 P ⟨hP, hvP⟩)
  refine Set.Finite.subset ?_ hsub
  refine (finite_vertSet T).biUnion fun v _ ↦ ?_
  dsimp only [f]; split_ifs <;> simp

/-- For a trail family `𝒯₀` with `#↥𝒯₀ < κ` and `ℵ₀ ≤ κ`, fewer than `κ` paths in `L.P` meet
some trail in `𝒯₀`. -/
theorem card_pathsMeeting_biUnion_lt {L : PartiallyLinkedWeb V} {𝒯₀ : Set (Trail V)}
    {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (hcard : #↥𝒯₀ < κ) :
    #(↥(⋃ T ∈ 𝒯₀, pathsMeeting L T)) < κ := by
  rcases eq_or_lt_of_le hinf with rfl | hlt
  · have hfin𝒯 : 𝒯₀.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hcard
    have hfinU : (⋃ T ∈ 𝒯₀, pathsMeeting L T).Finite :=
      hfin𝒯.biUnion fun T _ ↦ finite_pathsMeeting L T
    exact Cardinal.lt_aleph0_iff_set_finite.mpr hfinU
  · have hle : #(↥(⋃ T ∈ 𝒯₀, pathsMeeting L T)) ≤ #↥𝒯₀ * ℵ₀ := by
      rw [Set.biUnion_eq_iUnion]
      calc
        #(↥(⋃ T : ↥𝒯₀, pathsMeeting L T.1))
            ≤ Cardinal.sum fun T : ↥𝒯₀ ↦ #(↥(pathsMeeting L T.1)) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : ↥𝒯₀ ↦ (ℵ₀ : Cardinal.{u}) := by
          refine Cardinal.sum_le_sum _ _ fun T ↦ ?_
          exact (finite_pathsMeeting L T.1).lt_aleph0.le
        _ = #↥𝒯₀ * ℵ₀ := by simp
    exact lt_of_le_of_lt hle (Cardinal.mul_lt_of_lt hinf hcard hlt)

/-- For a trail family `𝒯₀` with `#↥𝒯₀ < κ` and `ℵ₀ ≤ κ`, fewer than `κ` trails in a pairwise
disjoint trail family `𝒯` can intersect `trailVertSet (⋃ T ∈ 𝒯₀, pathsMeeting L T)`. -/
theorem card_disjoint_meeting_lt {L : PartiallyLinkedWeb V} {𝒯 𝒯₀ : Set (Trail V)}
    (hdisj : AreDisjoint 𝒯) {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (hcard : #↥𝒯₀ < κ) :
    #(↥{R ∈ 𝒯 | (R.vertSet ∩ trailVertSet (⋃ T ∈ 𝒯₀, pathsMeeting L T)).Nonempty}) < κ := by
  classical
  let 𝒫₀ : Set (Trail V) := ⋃ T ∈ 𝒯₀, pathsMeeting L T
  have h𝒫₀ : #↥𝒫₀ < κ := card_pathsMeeting_biUnion_lt hinf hcard
  have hfin_vert : ∀ P ∈ 𝒫₀, {R ∈ 𝒯 | (R.vertSet ∩ P.vertSet).Nonempty}.Finite := by
    intro P _
    let g : V → Set (Trail V) := fun v ↦
      if hv : ∃ R ∈ 𝒯, v ∈ R.vertSet then {hv.choose} else ∅
    have hsub : {R ∈ 𝒯 | (R.vertSet ∩ P.vertSet).Nonempty} ⊆ ⋃ v ∈ P.vertSet, g v := by
      intro R ⟨hR, v, hvR, hvP⟩
      have hv : ∃ R' ∈ 𝒯, v ∈ R'.vertSet := ⟨R, hR, hvR⟩
      refine Set.mem_biUnion hvP ?_
      dsimp only [g]
      split_ifs
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj hR hv.choose_spec.1 hne) hvR) hv.choose_spec.2
    refine Set.Finite.subset ?_ hsub
    refine (finite_vertSet P).biUnion fun v _ ↦ ?_
    simp only [g]; split_ifs <;> simp
  have hsub : {R ∈ 𝒯 | (R.vertSet ∩ trailVertSet 𝒫₀).Nonempty} ⊆
      ⋃ P ∈ 𝒫₀, {R ∈ 𝒯 | (R.vertSet ∩ P.vertSet).Nonempty} := by
    intro R ⟨hR, v, hvR, hvU⟩
    rcases mem_trailVertSet_iff.mp hvU with ⟨P, hP, hvP⟩
    exact Set.mem_biUnion hP ⟨hR, v, hvR, hvP⟩
  refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
  rcases eq_or_lt_of_le hinf with rfl | hlt
  · have hfin𝒫 : 𝒫₀.Finite := Cardinal.lt_aleph0_iff_set_finite.mp h𝒫₀
    exact Cardinal.lt_aleph0_iff_set_finite.mpr
      (hfin𝒫.biUnion fun P hP ↦ hfin_vert P hP)
  · have hle : #(↥(⋃ P ∈ 𝒫₀, {R ∈ 𝒯 | (R.vertSet ∩ P.vertSet).Nonempty})) ≤ #↥𝒫₀ * ℵ₀ := by
      rw [Set.biUnion_eq_iUnion]
      calc
        #(↥(⋃ P : ↥𝒫₀, {R ∈ 𝒯 | (R.vertSet ∩ P.1.vertSet).Nonempty}))
            ≤ Cardinal.sum fun P : ↥𝒫₀ ↦
                #(↥{R ∈ 𝒯 | (R.vertSet ∩ P.1.vertSet).Nonempty}) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : ↥𝒫₀ ↦ (ℵ₀ : Cardinal.{u}) := by
          refine Cardinal.sum_le_sum _ _ fun P ↦ ?_
          exact (hfin_vert P.1 P.2).lt_aleph0.le
        _ = #↥𝒫₀ * ℵ₀ := by simp
    exact lt_of_le_of_lt hle (Cardinal.mul_lt_of_lt hinf h𝒫₀ hlt)

/-- For every infinite cardinal `κ` and every `κ`-sized family `𝒯` of pairwise vertex-disjoint
trails in `L`, there exists a `κ`-sized strongly disjoint subfamily `𝒯' ⊆ 𝒯`
(`arXiv:2410.19583v1`, Section 3.1, `obs: dis to strongly dis`). -/
theorem exists_stronglyDisjoint_of_infinite (L : PartiallyLinkedWeb V) {𝒯 : Set (Trail V)}
    (hdisj : AreDisjoint 𝒯) {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (hcard : #↥𝒯 = κ) :
    ∃ 𝒯' : Set (Trail V), 𝒯' ⊆ 𝒯 ∧ #↥𝒯' = κ ∧ AreStronglyDisjoint L 𝒯' := by
  classical
  let ι := κ.ord.ToType
  have hιcard : #ι = κ := Cardinal.mk_ord_toType κ
  have hbad_lt : ∀ (α : ι) (f : Set.Iio α → 𝒯),
      #(↥{R ∈ 𝒯 | ∃ β : Set.Iio α, ¬ StronglyDisjointPair L R (f β).1}) < κ := by
    intro α f
    let 𝒯₀ : Set (Trail V) := Set.range fun β : Set.Iio α ↦ (f β).1
    have hα_lt : #(Set.Iio α) < κ := by
      have := Cardinal.mk_Iio_lt α (by rw [Ordinal.type_toType, hιcard])
      rwa [hιcard] at this
    have h𝒯₀_lt : #↥𝒯₀ < κ :=
      (Cardinal.mk_range_le (f := fun β : Set.Iio α ↦ (f β).1)).trans_lt hα_lt
    have hbad_sub :
        {R ∈ 𝒯 | ∃ β : Set.Iio α, ¬ StronglyDisjointPair L R (f β).1} ⊆
          𝒯₀ ∪ {R ∈ 𝒯 | (R.vertSet ∩ trailVertSet (⋃ T ∈ 𝒯₀, pathsMeeting L T)).Nonempty} := by
      intro R ⟨hR, β, hnot⟩
      by_cases hRmem : R ∈ 𝒯₀
      · exact Or.inl hRmem
      · right
        refine ⟨hR, ?_⟩
        have hdisjR : Disjoint R.vertSet (f β).1.vertSet := by
          refine hdisj hR (f β).2 fun heq ↦ hRmem ⟨β, heq.symm⟩
        rw [stronglyDisjointPair_def, not_and_or, not_not] at hnot
        rcases hnot with hnd | ⟨P, hP, hRP, hβP⟩
        · exact (hnd hdisjR).elim
        · rcases hRP with ⟨v, hvR, hvP⟩
          refine ⟨v, hvR, mem_trailVertSet_iff.mpr ⟨P, ?_, hvP⟩⟩
          exact Set.mem_biUnion ⟨β, rfl⟩ ⟨hP, hβP⟩
    have hmeet_lt := card_disjoint_meeting_lt (L := L) hdisj hinf h𝒯₀_lt
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hbad_sub) ?_
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hinf h𝒯₀_lt hmeet_lt)
  have hexStep : ∀ (α : ι) (g : ∀ β : ι, β < α → 𝒯),
      (𝒯 \ {R ∈ 𝒯 | ∃ β : Set.Iio α, ¬ StronglyDisjointPair L R (g β.1 β.2).1}).Nonempty := by
    intro α g
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : #↥𝒯 ≤
        #(↥{R ∈ 𝒯 | ∃ β : Set.Iio α, ¬ StronglyDisjointPair L R (g β.1 β.2).1}) :=
      Cardinal.mk_le_mk_of_subset hemp
    rw [hcard] at hle
    exact (hbad_lt α fun β ↦ g β.1 β.2).not_ge hle
  let recStep : ∀ (α : ι), (∀ β : ι, β < α → 𝒯) → 𝒯 := fun α g ↦
    ⟨(hexStep α g).choose, (hexStep α g).choose_spec.1⟩
  let seq : ι → 𝒯 := WellFoundedLT.fix recStep
  have hseq_eq : ∀ α : ι, seq α = recStep α fun β _ ↦ seq β :=
    WellFoundedLT.fix_eq recStep
  have hstrong : ∀ α β : ι, β < α → StronglyDisjointPair L (seq α).1 (seq β).1 := by
    intro α β hβα
    rw [hseq_eq α]
    have hnot : (recStep α fun γ _ ↦ seq γ).1 ∉
        {R ∈ 𝒯 | ∃ γ : Set.Iio α, ¬ StronglyDisjointPair L R (seq γ.1).1} :=
      (hexStep α fun γ _ ↦ seq γ).choose_spec.2
    by_contra hcon
    exact hnot ⟨(recStep α fun γ _ ↦ seq γ).2, ⟨β, hβα⟩, hcon⟩
  have hseq_inj : Function.Injective seq := by
    intro α β heq
    rcases lt_trichotomy α β with h | rfl | h
    · have hs := hstrong β α h
      rw [heq] at hs
      exact (Set.disjoint_left.mp hs.1 (seq β).1.inVert_mem_vertSet
        (seq β).1.inVert_mem_vertSet).elim
    · rfl
    · have hs := hstrong α β h
      rw [heq] at hs
      exact (Set.disjoint_left.mp hs.1 (seq β).1.inVert_mem_vertSet
        (seq β).1.inVert_mem_vertSet).elim
  let 𝒯' : Set (Trail V) := Set.range fun α : ι ↦ (seq α).1
  refine ⟨𝒯', by rintro _ ⟨α, rfl⟩; exact (seq α).2, ?_, ?_⟩
  · have hval_inj : Function.Injective fun α : ι ↦ (seq α).1 :=
      fun _ _ h ↦ hseq_inj (Subtype.ext h)
    calc
      #↥𝒯' = #ι := by simpa using (Cardinal.mk_range_eq_of_injective hval_inj)
      _ = κ := hιcard
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
    rcases lt_trichotomy α β with h | rfl | h
    · exact (hstrong β α h).symm
    · exact (hne rfl).elim
    · exact hstrong α β h

end StronglyDisjointExtraction

end Papers.arxiv_2410_19583
