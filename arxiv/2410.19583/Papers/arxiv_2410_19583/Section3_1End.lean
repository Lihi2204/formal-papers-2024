module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.MengerAux

import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Section 3.1 Completion: Popular-Set Linkage and Countable / Regular Reductions

Completes the Section 3.1 ("Preparations") formalization of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v2`), and provides the
regular-cardinal reduction used at the start of Section 3.2, under standard Lean axioms:

1. **Popular-set linkage (`isHindered_of_everybody_popular`)**: if `#↥L.hatB < #↥L.hatA`,
   `ℵ₀ ≤ #↥L.hatA`, and `L.popularSet = L.hatB \ L.hatA`, then there exists a partial linkage `Q`
   in `L.toWeb` linking a proper subset of `L.A` onto `L.B` (witnessing `IsHindered L.toWeb`).
2. **Countable wasteful linkage case (`isHindered_of_wasteful_countable`)**: if `L.toWeb` admits
   a wasteful partial linkage `L.P` and `#↥L.hatA ≤ ℵ₀`, then `IsHindered L.toWeb`.
3. **Regularity reduction (`deleteHatAWeb`, `isHindered_of_wasteful_of_regular_above`)**:
   restricting `L` to an uncountable regular subset `A' ⊆ L.hatA` with `#↥L.hatB < #↥A'`.

## Main declarations

- `Papers.arxiv_2410_19583.isHindered_of_everybody_popular`
- `Papers.arxiv_2410_19583.isHindered_of_wasteful_countable`
- `Papers.arxiv_2410_19583.deleteHatAWeb`
- `Papers.arxiv_2410_19583.isHindered_of_wasteful_of_regular_above`

## Source correspondence

- Section 3.1 (`arXiv:2410.19583v2`, `lem: everybody popular`): `isHindered_of_everybody_popular`.
- Section 3.1 (`arXiv:2410.19583v2`, countable $|\widehat{A}| \le \aleph_0$ induction):
  `isHindered_of_wasteful_countable`.
- Section 3.2 (`arXiv:2410.19583v2`, reduction to regular uncountable $\kappa$): `deleteHatAWeb`,
  `isHindered_of_wasteful_of_regular_above`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

section EverybodyPopular

variable {V : Type u}

/-- The vertex union of `< κ` trails has cardinality `< κ` when `ℵ₀ ≤ κ`. -/
lemma card_vertSet_biUnion_lt {S : Set (Trail V)} {κ : Cardinal.{u}}
    (hinf : ℵ₀ ≤ κ) (hcard : #↥S < κ) :
    #(↥(trailVertSet S)) < κ := by
  rcases eq_or_lt_of_le hinf with rfl | hlt
  · have hfinS : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hcard
    exact Cardinal.lt_aleph0_iff_set_finite.mpr (hfinS.biUnion fun T _ ↦ finite_vertSet T)
  · have hle : #(↥(trailVertSet S)) ≤ #↥S * ℵ₀ := by
      rw [trailVertSet_def, Set.biUnion_eq_iUnion]
      calc
        #(↥(⋃ T : ↥S, T.1.vertSet))
            ≤ Cardinal.sum fun T : ↥S ↦ #(↥T.1.vertSet) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : ↥S ↦ (ℵ₀ : Cardinal.{u}) :=
          Cardinal.sum_le_sum _ _ fun T ↦ (finite_vertSet T.1).lt_aleph0.le
        _ = #↥S * ℵ₀ := by simp
    exact lt_of_le_of_lt hle (Cardinal.mul_lt_of_lt hinf hcard hlt)

/-- Fewer than `κ` trails in a `v`-joint family meet a set `Z` of size `< κ` not containing `v`. -/
lemma card_disjoint_from_v_joint_meeting_lt {v : V} {𝒯 : Set (Trail V)}
    (hjoint : IsVJoint v 𝒯) {Z : Set V} (hvZ : v ∉ Z) {κ : Cardinal.{u}}
    (hZ : #↥Z < κ) :
    #(↥{T ∈ 𝒯 | (T.vertSet ∩ Z).Nonempty}) < κ := by
  classical
  let f : Z → Set (Trail V) := fun z ↦
    if hz : ∃ T ∈ 𝒯, z.1 ∈ T.vertSet then {hz.choose} else ∅
  have hsub : {T ∈ 𝒯 | (T.vertSet ∩ Z).Nonempty} ⊆ ⋃ z : Z, f z := by
    intro T ⟨hT, z, hzT, hzZ⟩
    have hz : ∃ T' ∈ 𝒯, (⟨z, hzZ⟩ : Z).1 ∈ T'.vertSet := ⟨T, hT, hzT⟩
    refine Set.mem_iUnion.mpr ⟨⟨z, hzZ⟩, ?_⟩
    dsimp only [f]
    split_ifs with h
    · simp only [Set.mem_singleton_iff]
      by_contra hne
      have hmem : z ∈ T.vertSet ∩ h.choose.vertSet := ⟨hzT, h.choose_spec.2⟩
      rw [hjoint.2 hT h.choose_spec.1 hne, Set.mem_singleton_iff] at hmem
      exact hvZ (hmem ▸ hzZ)
    · exact (h hz).elim
  refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
  calc
    #(↥(⋃ z : Z, f z)) ≤ Cardinal.sum fun z : Z ↦ #(↥(f z)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : Z ↦ (1 : Cardinal.{u}) := by
      refine Cardinal.sum_le_sum _ _ fun z ↦ ?_
      dsimp only [f]; split_ifs <;> simp
    _ = #↥Z := by simp
    _ < κ := hZ

private lemma mk_sdiff_singleton_add_one {α : Type u} {s : Set α} {a : α} (ha : a ∈ s) :
    #(↥(s \ {a})) + 1 = #↥s := by
  have hdisj : Disjoint (s \ {a}) ({a} : Set α) := disjoint_sdiff_self_left
  have hunion := Cardinal.mk_union_of_disjoint hdisj
  rw [Set.sdiff_union_self, Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr ha),
    Cardinal.mk_singleton] at hunion
  exact hunion.symm

/-- If `#↥L.hatB < #↥L.hatA`, `ℵ₀ ≤ #↥L.hatA`, and `L.popularSet = L.hatB \ L.hatA`, then a proper
subset of `L.A` can be linked onto `L.B` (in particular, `IsHindered L.toWeb`;
`arXiv:2410.19583v2`, Section 3.1, `lem: everybody popular`). -/
theorem isHindered_of_everybody_popular (L : PartiallyLinkedWeb V)
    (hBA : #↥L.hatB < #↥L.hatA) (hinf : ℵ₀ ≤ #↥L.hatA)
    (hpop : L.popularSet = L.hatB \ L.hatA) :
    (∃ Q : Set (Trail V), IsPartialLinkage L.toWeb Q ∧ inSet Q ⊂ L.A ∧ terSet Q = L.B) ∧
      IsHindered L.toWeb := by
  classical
  let Bdiff : Set V := L.hatB \ L.hatA
  let Binter : Set V := L.hatB ∩ L.hatA
  let κ : Cardinal.{u} := #↥L.hatA
  let lam : Cardinal.{u} := #↥Bdiff
  have hlam_lt : lam < κ := (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt hBA
  have hBinter_lt : #↥Binter < κ :=
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hBA
  let ι := lam.ord.ToType
  have hιcard : #ι = lam := Cardinal.mk_ord_toType lam
  let e : ι ≃ ↥Bdiff := (Cardinal.eq.mp hιcard).some
  let 𝒯v : ∀ v : ↥Bdiff, Set (Trail V) := fun v ↦
    ((show v.1 ∈ L.popularSet from hpop ▸ v.2)).2.choose
  have h𝒯v_spec : ∀ v : ↥Bdiff,
      #↥(𝒯v v) = κ ∧ (∀ T ∈ 𝒯v v, IsAugmentingTrail L T) ∧ IsVJoint v.1 (𝒯v v) := fun v ↦
    ((show v.1 ∈ L.popularSet from hpop ▸ v.2)).2.choose_spec
  let ChoiceTy : ι → Type u := fun α ↦
    {T : Trail V // T ∈ 𝒯v (e α) ∧ Disjoint T.vertSet Binter}
  have hexStep : ∀ (α : ι) (g : ∀ β : ι, β < α → ChoiceTy β),
      ∃ c : ChoiceTy α, ∀ β (hβ : β < α), StronglyDisjointPair L c.1 (g β hβ).1 := by
    intro α g
    let 𝒯α : Set (Trail V) := Set.range fun β : Set.Iio α ↦ (g β.1 β.2).1
    have hα_lt : #(Set.Iio α) < lam := by
      have := Cardinal.mk_Iio_lt α (by rw [Ordinal.type_toType, hιcard])
      rwa [hιcard] at this
    have h𝒯α_lt : #↥𝒯α < κ :=
      (Cardinal.mk_range_le (f := fun β : Set.Iio α ↦ (g β.1 β.2).1)).trans_lt (hα_lt.trans hlam_lt)
    let 𝒫α : Set (Trail V) := ⋃ T ∈ 𝒯α, pathsMeeting L T
    have h𝒫α_lt : #↥𝒫α < κ := card_pathsMeeting_biUnion_lt hinf h𝒯α_lt
    let Z : Set V := trailVertSet 𝒯α ∪ trailVertSet 𝒫α ∪ Binter
    have hZ_lt : #↥Z < κ := by
      have h1 := card_vertSet_biUnion_lt hinf h𝒯α_lt
      have h2 := card_vertSet_biUnion_lt hinf h𝒫α_lt
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hinf
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hinf h1 h2)) hBinter_lt)
    let vα := (e α).1
    have hvα_notZ : vα ∉ Z := by
      rintro ((hv_𝒯 | hv_𝒫) | hv_int)
      · rcases mem_trailVertSet_iff.mp hv_𝒯 with ⟨R, ⟨β, rfl⟩, hvR⟩
        let Rβ := (g β.1 β.2).1
        change vα ∈ Rβ.vertSet at hvR
        have haugR : IsAugmentingTrail L Rβ := (h𝒯v_spec (e β.1)).2.1 _ (g β.1 β.2).2.1
        have hterR : Rβ.terVert = (e β.1).1 := (h𝒯v_spec (e β.1)).2.2.1 _ (g β.1 β.2).2.1
        rcases List.mem_iff_getElem.mp hvR with ⟨idx, hidx, hvidx⟩
        by_cases hil : idx + 1 < Rβ.verts.length
        · exact haugR.1.notMem_hatB_of_lt_last hil (hvidx ▸ (e α).2.1)
        · have heq_idx : idx = Rβ.verts.length - 1 := by omega
          have heqv : vα = (e β.1).1 := by
            rw [← hvidx, ← hterR, Trail.terVert_eq_getLast_idx]
            subst heq_idx; rfl
          exact (ne_of_lt (Set.mem_Iio.mp β.2)).symm (e.injective (Subtype.ext heqv))
      · rcases mem_trailVertSet_iff.mp hv_𝒫 with ⟨P, hP, hvP⟩
        rcases Set.mem_iUnion₂.mp hP with ⟨_, _, hP_L, _⟩
        exact Set.disjoint_left.mp L.disjoint_hatB_trailVertSet (e α).2.1
          (mem_trailVertSet_iff.mpr ⟨P, hP_L, hvP⟩)
      · exact (e α).2.2 hv_int.2
    have hbad := card_disjoint_from_v_joint_meeting_lt (h𝒯v_spec (e α)).2.2 hvα_notZ hZ_lt
    have hex : ∃ T ∈ 𝒯v (e α), Disjoint T.vertSet Z := by
      by_contra hno
      push Not at hno
      have hsub : 𝒯v (e α) ⊆ {T ∈ 𝒯v (e α) | (T.vertSet ∩ Z).Nonempty} := fun T hT ↦
        ⟨hT, Set.not_disjoint_iff_nonempty_inter.mp (hno T hT)⟩
      have hle := Cardinal.mk_le_mk_of_subset hsub
      rw [(h𝒯v_spec (e α)).1] at hle
      exact hbad.not_ge hle
    obtain ⟨T, hT, hTZ⟩ := hex
    refine ⟨⟨T, hT, hTZ.mono_right Set.subset_union_right⟩, fun β hβ ↦ ?_⟩
    have hT_𝒯 : Disjoint T.vertSet (g β hβ).1.vertSet := hTZ.mono_right
      (fun v hv ↦ Or.inl (Or.inl (mem_trailVertSet_iff.mpr
        ⟨(g β hβ).1, Set.mem_range.mpr ⟨(⟨β, hβ⟩ : Set.Iio α), rfl⟩, hv⟩)))
    have hT_𝒫 : Disjoint T.vertSet (trailVertSet 𝒫α) := hTZ.mono_right
      (Set.subset_union_of_subset_left Set.subset_union_right _)
    refine ⟨hT_𝒯, ?_⟩
    rintro ⟨P, hP, ⟨u, huT, huP⟩, ⟨w, hwR, hwP⟩⟩
    have hP_mem : P ∈ 𝒫α := by
      refine Set.mem_iUnion₂.mpr ?_
      exact ⟨(g β hβ).1, ⟨⟨β, hβ⟩, rfl⟩, hP, w, hwR, hwP⟩
    exact Set.disjoint_left.mp hT_𝒫 huT (mem_trailVertSet_iff.mpr ⟨P, hP_mem, huP⟩)
  let recStep : ∀ (α : ι), (∀ β : ι, β < α → ChoiceTy β) → ChoiceTy α := fun α g ↦
    (hexStep α g).choose
  let seq : ∀ α : ι, ChoiceTy α := WellFoundedLT.fix recStep
  have hseq_eq : ∀ α : ι, seq α = recStep α fun β _ ↦ seq β := WellFoundedLT.fix_eq recStep
  have hstrong_seq : ∀ α β : ι, β < α → StronglyDisjointPair L (seq α).1 (seq β).1 := by
    intro α β hβα
    rw [hseq_eq α]
    exact (hexStep α fun γ _ ↦ seq γ).choose_spec β hβα
  let 𝒯 : Set (Trail V) := (Trail.trivial '' Binter) ∪ Set.range fun α : ι ↦ (seq α).1
  have h𝒯_aug : ∀ T ∈ 𝒯, IsAugmentingTrail L T := by
    rintro T (⟨v, hv, rfl⟩ | ⟨α, rfl⟩)
    · exact isAugmentingTrail_trivial_iff.mpr ⟨hv.2, hv.1⟩
    · exact (h𝒯v_spec (e α)).2.1 _ (seq α).2.1
  have h𝒯_strong : AreStronglyDisjoint L 𝒯 := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases hT₁ with ⟨u, hu, rfl⟩ | ⟨α, rfl⟩ <;> rcases hT₂ with ⟨v, hv, rfl⟩ | ⟨β, rfl⟩
    · refine ⟨?_, ?_⟩
      · simp only [Trail.vertSet_trivial, Set.disjoint_singleton]
        exact fun h ↦ hne (congrArg Trail.trivial h)
      · rintro ⟨P, hP, ⟨w, hw, hwP⟩, _⟩
        rw [Trail.vertSet_trivial, Set.mem_singleton_iff] at hw
        exact Set.disjoint_left.mp L.disjoint_hatA_trailVertSet hu.2
          (mem_trailVertSet_iff.mpr ⟨P, hP, hw ▸ hwP⟩)
    · refine ⟨?_, ?_⟩
      · simp only [Trail.vertSet_trivial, Set.disjoint_singleton_left]
        exact fun hmem ↦ Set.disjoint_left.mp (seq β).2.2 hmem hu
      · rintro ⟨P, hP, ⟨w, hw, hwP⟩, _⟩
        rw [Trail.vertSet_trivial, Set.mem_singleton_iff] at hw
        exact Set.disjoint_left.mp L.disjoint_hatA_trailVertSet hu.2
          (mem_trailVertSet_iff.mpr ⟨P, hP, hw ▸ hwP⟩)
    · refine ⟨?_, ?_⟩
      · simp only [Trail.vertSet_trivial, Set.disjoint_singleton_right]
        exact fun hmem ↦ Set.disjoint_left.mp (seq α).2.2 hmem hv
      · rintro ⟨P, hP, _, ⟨w, hw, hwP⟩⟩
        rw [Trail.vertSet_trivial, Set.mem_singleton_iff] at hw
        exact Set.disjoint_left.mp L.disjoint_hatA_trailVertSet hv.2
          (mem_trailVertSet_iff.mpr ⟨P, hP, hw ▸ hwP⟩)
    · rcases lt_trichotomy α β with h | rfl | h
      · exact (hstrong_seq β α h).symm
      · exact (hne rfl).elim
      · exact hstrong_seq α β h
  obtain ⟨Q, hQ_link, hQ_in, hQ_ter⟩ := exists_partialLinkage_augmenting L h𝒯_strong h𝒯_aug
  have hter_eq : terSet Q = L.B := by
    rw [hQ_ter]
    ext v
    simp only [Set.mem_union, mem_terSet_iff]
    constructor
    · rintro (⟨P, hP, rfl⟩ | ⟨T, hT, rfl⟩)
      · exact (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.2.1
      · exact (h𝒯_aug T hT).2.1
    · intro hvB
      by_cases hvP : v ∈ terSet L.P
      · exact Or.inl hvP
      · right
        have hv_hatB : v ∈ L.hatB := ⟨hvB, hvP⟩
        by_cases hvA : v ∈ L.hatA
        · exact ⟨Trail.trivial v, Or.inl ⟨v, ⟨hv_hatB, hvA⟩, rfl⟩, rfl⟩
        · let α := e.symm ⟨v, hv_hatB, hvA⟩
          refine ⟨(seq α).1, Or.inr ⟨α, rfl⟩, ?_⟩
          have hter := (h𝒯v_spec (e α)).2.2.1 _ (seq α).2.1
          simpa [α] using hter
  have hin_ssub : inSet Q ⊂ L.A := by
    have hin_sub : inSet Q ⊆ L.A := fun v ⟨P, hP, hv⟩ ↦
      hv ▸ (isXYPath_iff.mp (hQ_link.1 P hP)).2.1
    refine ⟨hin_sub, fun hAsub ↦ ?_⟩
    have hhatA_sub : L.hatA ⊆ inSet 𝒯 := by
      intro v ⟨hvA, hvP⟩
      have hvQ : v ∈ inSet Q := hAsub hvA
      rw [hQ_in] at hvQ
      exact hvQ.resolve_left hvP
    have hle_𝒯 : κ ≤ #↥𝒯 := (Cardinal.mk_le_mk_of_subset hhatA_sub).trans
      h𝒯_strong.areDisjoint.card_inSet_eq.le
    have h𝒯_le : #↥𝒯 ≤ #↥Binter + lam := by
      calc
        #↥𝒯 ≤ #(↥(Trail.trivial '' Binter)) + #(↥(Set.range fun α : ι ↦ (seq α).1)) :=
          Cardinal.mk_union_le _ _
        _ ≤ #↥Binter + #ι := add_le_add Cardinal.mk_image_le Cardinal.mk_range_le
        _ = #↥Binter + lam := by rw [hιcard]
    have hlt_𝒯 : #↥Binter + lam < κ := Cardinal.add_lt_of_lt hinf hBinter_lt hlam_lt
    exact (hle_𝒯.trans h𝒯_le).not_gt hlt_𝒯
  refine ⟨⟨Q, hQ_link, hin_ssub, hter_eq⟩, Q, L.B, ?_, fun P hP ↦ ?_, hQ_link.2, hin_ssub, hter_eq⟩
  · intro P hP
    exact ⟨P.terVert, P.terVert_mem_vertSet, (isXYPath_iff.mp hP).2.2.1⟩
  · rcases isXYPath_iff.mp (hQ_link.1 P hP) with ⟨hpath, hinA, hterB, hint⟩
    refine isXYPath_iff.mpr ⟨hpath, hinA, hterB, fun v hv ↦ ?_⟩
    rintro (hvA | hvB)
    · exact hint v hv (Or.inl hvA)
    · exact hint v hv (Or.inr hvB)

/-- Countable case of the main theorem (`arXiv:2410.19583`, Section 3.1): if `L.toWeb` admits
a wasteful partial linkage `L.P` and `#↥L.hatA ≤ ℵ₀`, then `L.toWeb` is hindered. -/
theorem isHindered_of_wasteful_countable (L : PartiallyLinkedWeb V)
    (hwaste : IsWasteful L.toWeb L.P) (hcount : #↥L.hatA ≤ ℵ₀) :
    IsHindered L.toWeb := by
  have hfin : L.hatB.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_lt_of_le hwaste hcount)
  have hnat : ∀ n : ℕ, ∀ (L' : PartiallyLinkedWeb V), L'.toWeb = L.toWeb →
      IsWasteful L'.toWeb L'.P → #↥L'.hatB = (n : Cardinal.{u}) → IsHindered L.toWeb := by
    intro n
    induction n with
    | zero =>
      intro L' hW hwaste' hB0
      have hBempty : L'.hatB = ∅ := by
        rw [Nat.cast_zero, Cardinal.mk_eq_zero_iff] at hB0
        exact Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ (hB0.false ⟨v, hv⟩)
      have hter : terSet L'.P = L.B := by
        ext v
        constructor
        · rintro ⟨P, hP, rfl⟩
          exact hW ▸ (isXYPath_iff.mp (L'.isPartialLinkage.1 P hP)).2.2.1
        · intro hvB
          by_contra hvP
          have hv : v ∈ L'.hatB := ⟨hW.symm ▸ hvB, hvP⟩
          rw [hBempty] at hv
          exact hv
      have hin : inSet L'.P ⊂ L.A := by
        refine ⟨fun v ⟨P, hP, hv⟩ ↦ hW ▸ (hv ▸ (isXYPath_iff.mp (L'.isPartialLinkage.1 P hP)).2.1),
          fun hsub ↦ ?_⟩
        have hAempty : L'.hatA = ∅ := by
          ext v; simp only [PartiallyLinkedWeb.mem_hatA_iff, Set.mem_empty_iff_false, iff_false,
            not_and, not_not]
          intro hvA; exact hsub (hW ▸ hvA)
        have hzero : #↥L'.hatA = 0 := by rw [hAempty]; simp
        rw [isWasteful_def, ← PartiallyLinkedWeb.hatA_def, ← PartiallyLinkedWeb.hatB_def,
          hzero, hB0] at hwaste'
        exact (lt_irrefl 0) hwaste'
      refine ⟨L'.P, L.B, fun P hP ↦ ⟨P.terVert, P.terVert_mem_vertSet, (isXYPath_iff.mp hP).2.2.1⟩,
        fun P hP ↦ hW ▸ L'.isPartialLinkage.1 P hP, L'.isPartialLinkage.2, hin, hter⟩
    | succ n ih =>
      intro L' hW hwaste' hBsucc
      by_cases haug : ∃ T : Trail V, IsAugmentingTrail L' T
      · rcases haug with ⟨T, hT⟩
        have h𝒯_strong : AreStronglyDisjoint L' ({T} : Set (Trail V)) := Set.pairwise_singleton _ _
        obtain ⟨Q, hQ_link, hQ_in, hQ_ter⟩ :=
          exists_partialLinkage_augmenting L' h𝒯_strong
            (fun R hR ↦ (Set.mem_singleton_iff.mp hR) ▸ hT)
        let L'' : PartiallyLinkedWeb V :=
          { toWeb := L'.toWeb, P := Q, isPartialLinkage := hQ_link }
        have hB''_eq : L''.hatB = L'.hatB \ {T.terVert} := by
          ext v
          simp only [L'', PartiallyLinkedWeb.hatB_def, hQ_ter, Set.mem_sdiff, Set.mem_union,
            mem_terSet_iff, Set.mem_singleton_iff, exists_eq_left]
          constructor
          · rintro ⟨hvB, hnot⟩
            exact ⟨⟨hvB, fun ⟨P, hP, hPter⟩ ↦ hnot (Or.inl ⟨P, hP, hPter⟩)⟩,
              fun heq ↦ hnot (Or.inr heq.symm)⟩
          · rintro ⟨⟨hvB, hnotP⟩, hne⟩
            refine ⟨hvB, ?_⟩
            rintro (h | h)
            · exact hnotP h
            · exact hne h.symm
        have hB''_card : #↥L''.hatB = (n : Cardinal.{u}) := by
          have hfin' : L'.hatB.Finite := by
            rw [← Cardinal.lt_aleph0_iff_set_finite, hBsucc]; exact Cardinal.natCast_lt_aleph0
          have hadd := mk_sdiff_singleton_add_one hT.2
          rw [← hB''_eq, hBsucc] at hadd
          have hfin'' : L''.hatB.Finite := hfin'.subset (hB''_eq ▸ Set.sdiff_subset)
          obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_iff_set_finite.mpr hfin'')
          rw [hm] at hadd ⊢
          norm_cast at hadd ⊢
          omega
        have hA''_eq : L''.hatA = L'.hatA \ {T.inVert} := by
          ext v
          simp only [L'', PartiallyLinkedWeb.hatA_def, hQ_in, Set.mem_sdiff, Set.mem_union,
            mem_inSet_iff, Set.mem_singleton_iff, exists_eq_left]
          constructor
          · rintro ⟨hvA, hnot⟩
            exact ⟨⟨hvA, fun ⟨P, hP, hPin⟩ ↦ hnot (Or.inl ⟨P, hP, hPin⟩)⟩,
              fun heq ↦ hnot (Or.inr heq.symm)⟩
          · rintro ⟨⟨hvA, hnotP⟩, hne⟩
            refine ⟨hvA, ?_⟩
            rintro (h | h)
            · exact hnotP h
            · exact hne h.symm
        have hwaste'' : IsWasteful L''.toWeb L''.P := by
          rw [isWasteful_def, ← PartiallyLinkedWeb.hatA_def, ← PartiallyLinkedWeb.hatB_def]
          rw [hB''_card]
          by_contra hle
          rw [not_lt] at hle
          have hle_plus : #↥L''.hatA + 1 ≤ (n : Cardinal.{u}) + 1 :=
            add_le_add_left hle 1
          have hA_le : #↥L'.hatA ≤ #↥L''.hatA + 1 := by
            rw [← mk_sdiff_singleton_add_one hT.1.inVert_mem_hatA, ← hA''_eq]
          have hcontr := hA_le.trans hle_plus
          have hcast : (n : Cardinal.{u}) + 1 = ((n + 1 : ℕ) : Cardinal.{u}) := by norm_cast
          rw [hcast, ← hBsucc] at hcontr
          exact hcontr.not_gt hwaste'
        exact ih L'' hW hwaste'' hB''_card
      · have hAne : L'.hatA.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hzero : #↥L'.hatA = 0 := by rw [hemp]; simp
          rw [isWasteful_def, ← PartiallyLinkedWeb.hatA_def, ← PartiallyLinkedWeb.hatB_def,
            hzero] at hwaste'
          exact not_lt_of_ge (zero_le : 0 ≤ #↥L'.hatB) hwaste'
        exact hW ▸ isHindered_of_no_augmentingTrail L' hAne haug
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  exact hnat n L rfl hwaste hn

end EverybodyPopular

section RegularReduction

variable {V : Type u}

/-- Restricting the source vertex set `L.A` of a partially linked web `L` to `inSet L.P ∪ A'`,
for any `A' ⊆ L.hatA`, yields a new partially linked web with the same digraph, target `L.B`,
partial linkage `L.P`, and `hatA = A'`. -/
def deleteHatAWeb (L : PartiallyLinkedWeb V) (A' : Set V) (hA' : A' ⊆ L.hatA) :
    PartiallyLinkedWeb V where
  D := L.D
  A := inSet L.P ∪ A'
  B := L.B
  isOriented := L.isOriented
  no_in_A _ _ hv := L.no_in_A (by
    rcases hv with ⟨P, hP, rfl⟩ | hv
    · exact (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.1
    · exact (hA' hv).1)
  no_out_B := L.no_out_B
  P := L.P
  isPartialLinkage := by
    refine ⟨fun P hP ↦ ?_, L.isPartialLinkage.2⟩
    rcases isXYPath_iff.mp (L.isPartialLinkage.1 P hP) with ⟨hpath, _, hter, hint⟩
    refine isXYPath_iff.mpr ⟨hpath, Or.inl ⟨P, hP, rfl⟩, hter, fun v hv ↦ ?_⟩
    rintro ((⟨Q, hQ, hQin⟩ | hvA') | hvB)
    · exact hint v hv (Or.inl (hQin ▸ (isXYPath_iff.mp (L.isPartialLinkage.1 Q hQ)).2.1))
    · exact hint v hv (Or.inl (hA' hvA').1)
    · exact hint v hv (Or.inr hvB)

@[simp] theorem deleteHatAWeb_hatA (L : PartiallyLinkedWeb V) {A' : Set V} (hA' : A' ⊆ L.hatA) :
    (deleteHatAWeb L A' hA').hatA = A' := by
  ext v
  simp only [deleteHatAWeb, PartiallyLinkedWeb.mem_hatA_iff, Set.mem_union]
  constructor
  · rintro ⟨hv | hv, hnot⟩
    · exact (hnot hv).elim
    · exact hv
  · intro hv
    exact ⟨Or.inr hv, (hA' hv).2⟩

@[simp] theorem deleteHatAWeb_hatB (L : PartiallyLinkedWeb V) {A' : Set V} (hA' : A' ⊆ L.hatA) :
    (deleteHatAWeb L A' hA').hatB = L.hatB := rfl

theorem isHindered_of_deleteHatAWeb_isHindered (L : PartiallyLinkedWeb V) {A' : Set V}
    (hA' : A' ⊆ L.hatA) (h : IsHindered (deleteHatAWeb L A' hA').toWeb) :
    IsHindered L.toWeb := by
  rcases h with ⟨ℋ, S, hsep, hℋ, hdisj, hin, hter⟩
  refine isHindered_of_subset_separator L.toWeb (X := inSet L.P ∪ A') ?_ hsep hℋ hdisj hin hter
  rintro v (⟨P, hP, rfl⟩ | hv)
  · exact (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.1
  · exact (hA' hv).1

/-- Reduction to regular uncountable $\kappa$: if every partially linked web `L'` with
`κ := #↥L'.hatA` regular uncountable and `#↥L'.hatB < κ` is hindered, then every wasteful
partially linked web `L` is hindered. -/
theorem isHindered_of_wasteful_of_regular_above
    (hreg : ∀ L' : PartiallyLinkedWeb V,
      ℵ₁ ≤ #↥L'.hatA → (#↥L'.hatA).IsRegular → #↥L'.hatB < #↥L'.hatA → IsHindered L'.toWeb)
    (L : PartiallyLinkedWeb V) (hwaste : IsWasteful L.toWeb L.P) :
    IsHindered L.toWeb := by
  rw [isWasteful_def, ← PartiallyLinkedWeb.hatA_def, ← PartiallyLinkedWeb.hatB_def] at hwaste
  by_cases hcount : #↥L.hatA ≤ ℵ₀
  · exact isHindered_of_wasteful_countable L hwaste hcount
  · rw [not_le] at hcount
    have h1 : ℵ₁ ≤ #↥L.hatA := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt hcount
    have hsucc : Order.succ (#↥L.hatB) ≤ #↥L.hatA := Order.succ_le_of_lt hwaste
    let μ : Cardinal.{u} := max ℵ₀ (#↥L.hatB)
    let lam : Cardinal.{u} := Order.succ μ
    have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
    have hlam_reg : lam.IsRegular := Cardinal.isRegular_succ hμ_inf
    have hlam_one : ℵ₁ ≤ lam := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_succ hμ_inf
    have hlam_le : lam ≤ #↥L.hatA := by
      change Order.succ (max (ℵ₀ : Cardinal.{u}) (#↥L.hatB)) ≤ #↥L.hatA
      rw [Order.succ_max (α := Cardinal.{u}) ℵ₀ (#↥L.hatB), Cardinal.succ_aleph0]
      exact max_le h1 hsucc
    have hB_lt_lam : #↥L.hatB < lam := (le_max_right ℵ₀ _).trans_lt (Order.lt_succ _)
    obtain ⟨A', hA'sub, hA'card⟩ := Cardinal.le_mk_iff_exists_subset.mp hlam_le
    let L' := deleteHatAWeb L A' hA'sub
    have hL'A1 : ℵ₁ ≤ #↥L'.hatA := by rwa [deleteHatAWeb_hatA, hA'card]
    have hL'Areg : (#↥L'.hatA).IsRegular := by rwa [deleteHatAWeb_hatA, hA'card]
    have hL'BA : #↥L'.hatB < #↥L'.hatA := by rwa [deleteHatAWeb_hatB, deleteHatAWeb_hatA, hA'card]
    exact isHindered_of_deleteHatAWeb_isHindered L hA'sub (hreg L' hL'A1 hL'Areg hL'BA)

end RegularReduction

end Papers.arxiv_2410_19583
