module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16360.Defs
public import Papers.arxiv_2403_16360.WalledAndRoller
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Group.Action

/-!
# Lifting Decomposition, Probability Measures, and CFI Lemma 4.7

Consistent halfspace ultrafilters, lifting decomposition `X(H_S) ↪ X`, probability measures on
`Roller V`, direct proof of Caprace–Fernós–Iozzi Lemma 4.7 (`cfi_lemma_4_7`), group-invariance,
and triple-Dirac medians for Fernós (*Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*,
`arXiv:2403.16360v1`).

## Source correspondence (`LeConte.tex`)

- Section 3 (`LeConte.tex:373-393`): `consistent_total_exists_unique`, `liftingCoords`,
  `liftCubeSet`, `rollerLift`, `rollerDist_rollerLift`, `isClosedEmbedding_rollerLift`,
  `range_rollerLift`, `rollerLift_median`, `rollerHalfspacesOf_rollerLift`, `liftMulAction`,
  `isHammingAction_liftCubeSet`, `rollerSMul_rollerLift`.
- Section 3.1 (`LeConte.tex:396-402`): `measHalfspaces`, `halfMeasHalfspaces`,
  `isConsistentHalfspaceSet_measHalfspaces`, `no_facingTriple_halfMeasHalfspaces`,
  `cfi_lemma_4_7`, `invariant_inter_measHalfspaces_of_smulInvariant`.
- Section 3.2 (`LeConte.tex:404-409`): `tripleDiracMeasure`,
  `notMem_halfMeasHalfspaces_tripleDirac`, `inter_measHalfspaces_tripleDirac_eq_singleton`,
  `tripleDirac_median_comm`, `tripleDirac_median_self_left`.

## Formalization notes

None.
-/

public section

open Set MeasureTheory
open scoped ENNReal

open PaperLib

namespace Papers.arxiv_2403_16360

variable {H : Type*}

/-! ### Consistent ultrafilters and lifting decomposition -/

section LiftingDecomposition

/-- Any consistent halfspace set is pairwise intersecting in `V`. -/
theorem isConsistentHalfspaceSet_pairwise_inter {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    (hcons : IsConsistentHalfspaceSet V S) :
    ∀ p ∈ S, ∀ q ∈ S, (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty := fun p hp q hq ↦ by
  by_contra hemp; have hc := isConsistentHalfspaceSet_iff.mp hcons
  exact hc.1 q hq (hc.2 (fun v hv ↦ (cubeHalfspace_union_flip V q ▸
    cubeHalfspace_subset V p hv).resolve_left fun hqv ↦ hemp ⟨v, hv, hqv⟩) hp)

/-- Every point in `Roller V` is the unique intersection of the halfspaces containing it. -/
theorem iInter_rollerHalfspace_rollerHalfspacesOf {V : Set (H → Bool)} (u : Roller V) :
    (⋂ p ∈ rollerHalfspacesOf u, rollerHalfspace V p) = {u} := by
  ext w; simp only [Set.mem_iInter, mem_rollerHalfspacesOf_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ rollerHalfspacesOf_injective (Set.ext fun p ↦ ?_), fun h p hp ↦ h ▸ hp⟩
  simp only [mem_rollerHalfspacesOf_iff]; refine ⟨fun hwp ↦ ?_, hw p⟩; by_contra hup
  exact (rollerHalfspace_flip_eq_compl V p ▸ hw (halfspaceFlip p)
    (by rwa [rollerHalfspace_flip_eq_compl])) hwp

private lemma rollerHalfspacesOf_eq_of_mem_iInter {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    (htot : ∀ p : HalfspaceIdx V, p ∈ S ∨ halfspaceFlip p ∈ S)
    {u : Roller V} (hu : u ∈ ⋂ p ∈ S, rollerHalfspace V p) : rollerHalfspacesOf u = S := by
  ext p; simp only [mem_rollerHalfspacesOf_iff]
  exact ⟨fun hup ↦ (htot p).resolve_right fun hfp ↦
    (rollerHalfspace_flip_eq_compl V p ▸ Set.mem_iInter₂.mp hu _ hfp) hup,
    Set.mem_iInter₂.mp hu p⟩

/-- Every consistent total orientation of `HalfspaceIdx V` arises from a unique point of
`Roller V`. -/
theorem consistent_total_exists_unique {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {S : Set (HalfspaceIdx V)} (hcons : IsConsistentHalfspaceSet V S)
    (htot : ∀ p : HalfspaceIdx V, p ∈ S ∨ halfspaceFlip p ∈ S) :
    ∃! u : Roller V, rollerHalfspacesOf u = S :=
  let ⟨u, hu⟩ := infinite_helly_rollerHalfspace (isConsistentHalfspaceSet_pairwise_inter hcons)
  let hu_eq := rollerHalfspacesOf_eq_of_mem_iInter htot hu
  ⟨u, hu_eq, fun _ hw ↦ rollerHalfspacesOf_injective (hw.trans hu_eq.symm)⟩

/-- Every consistent total halfspace set intersects in a unique singleton in `Roller V`. -/
theorem iInter_rollerHalfspace_eq_singleton_of_consistent_total {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hcons : IsConsistentHalfspaceSet V S)
    (htot : ∀ p : HalfspaceIdx V, p ∈ S ∨ halfspaceFlip p ∈ S) :
    ∃! u : Roller V, (⋂ p ∈ S, rollerHalfspace V p) = {u} :=
  let ⟨u, hu, huniq⟩ := consistent_total_exists_unique hcons htot
  ⟨u, hu ▸ iInter_rollerHalfspace_rollerHalfspacesOf u, fun _ hw ↦
    huniq _ (rollerHalfspacesOf_eq_of_mem_iInter htot (hw ▸ Set.mem_singleton _))⟩

/-- Active coordinates of `V` neither of whose halfspaces belong to `S`. -/
def liftingCoords (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) : Set H :=
  {k : H | ∃ hk : k ∈ CubicalComplex.activeCoords V,
    (⟨k, hk⟩, false) ∉ S ∧ (⟨k, hk⟩, true) ∉ S}
lemma liftingCoords_def (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) : liftingCoords V S =
    {k : H | ∃ hk : k ∈ CubicalComplex.activeCoords V,
      (⟨k, hk⟩, false) ∉ S ∧ (⟨k, hk⟩, true) ∉ S} := by rfl
@[simp, grind =] lemma mem_liftingCoords_iff {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    {k : H} : k ∈ liftingCoords V S ↔ ∃ hk : k ∈ CubicalComplex.activeCoords V,
      (⟨k, hk⟩, false) ∉ S ∧ (⟨k, hk⟩, true) ∉ S := Iff.rfl

/-- Every lifting coordinate is an active coordinate of `V`. -/
theorem liftingCoords_subset_activeCoords (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    liftingCoords V S ⊆ CubicalComplex.activeCoords V := fun _ ⟨hk, _⟩ ↦ hk

theorem mem_liftingCoords_active_iff {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    (h : CubicalComplex.activeCoords V) :
    h.1 ∈ liftingCoords V S ↔ (h, false) ∉ S ∧ (h, true) ∉ S :=
  let ⟨_, h2⟩ := h; ⟨fun ⟨_, hF, hT⟩ ↦ ⟨hF, hT⟩, fun ⟨hF, hT⟩ ↦ ⟨h2, hF, hT⟩⟩

/-- Restricted median cube set on the hyperplane subsystem `H \ (S ⊔ S*)`. -/
def liftCubeSet (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    Set (liftingCoords V S → Bool) := restrictCubeSet V (liftingCoords V S)
lemma liftCubeSet_def (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    liftCubeSet V S = restrictCubeSet V (liftingCoords V S) := by rfl
@[simp, grind =] lemma mem_liftCubeSet_iff {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    {w : liftingCoords V S → Bool} : w ∈ liftCubeSet V S ↔
      ∃ v ∈ V, (fun k : liftingCoords V S ↦ v k.1) = w := mem_restrictCubeSet_iff

/-- Restricting a median cube set `V` to `liftingCoords V S` yields a median cube set. -/
instance isMedianCubeSet_liftCubeSet (V : Set (H → Bool)) (S : Set (HalfspaceIdx V))
    [CubicalComplex.IsMedianCubeSet V] : CubicalComplex.IsMedianCubeSet (liftCubeSet V S) :=
  liftCubeSet_def V S ▸ isMedianCubeSet_restrictCubeSet V (liftingCoords V S)

/-- Nonemptiness of `V` transfers to `liftCubeSet V S`. -/
instance nonempty_liftCubeSet {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)} [Nonempty V] :
    Nonempty (liftCubeSet V S) :=
  let ⟨v, hv⟩ := ‹Nonempty V›; ⟨⟨fun k ↦ v k.1, mem_liftCubeSet_iff.mpr ⟨v, hv, rfl⟩⟩⟩

theorem activeCoords_liftCubeSet (V : Set (H → Bool)) (S : Set (HalfspaceIdx V))
    (k : liftingCoords V S) : k ∈ CubicalComplex.activeCoords (liftCubeSet V S) ↔
      k.1 ∈ CubicalComplex.activeCoords V :=
  liftCubeSet_def V S ▸ activeCoords_restrictCubeSet V (liftingCoords V S) k

private noncomputable def liftCoordFun {V : Set (H → Bool)} [Nonempty V]
    (S : Set (HalfspaceIdx V)) (u' : Roller (liftCubeSet V S)) (k : H) : Bool :=
  let _ := Classical.propDecidable
  if hk : k ∈ liftingCoords V S then u' ⟨k, hk⟩
  else if hk_act : k ∈ CubicalComplex.activeCoords V then
    if (⟨k, hk_act⟩, true) ∈ S then true else false
  else (Classical.arbitrary V).1 k

private lemma liftCoordFun_mem_liftingCoords {V : Set (H → Bool)} [Nonempty V]
    (S : Set (HalfspaceIdx V)) (u' : Roller (liftCubeSet V S)) {k : H}
    (hk : k ∈ liftingCoords V S) : liftCoordFun S u' k = u' ⟨k, hk⟩ := by
  let _ := Classical.propDecidable; dsimp only [liftCoordFun]; split_ifs; rfl
private lemma liftCoordFun_not_mem_liftingCoords_eq {V : Set (H → Bool)} [Nonempty V]
    (S : Set (HalfspaceIdx V)) (u₁ u₂ : Roller (liftCubeSet V S)) {k : H}
    (hk : k ∉ liftingCoords V S) : liftCoordFun S u₁ k = liftCoordFun S u₂ k := by
  let _ := Classical.propDecidable; dsimp only [liftCoordFun]; split_ifs <;> rfl
private lemma liftCoordFun_mem_S_of_not_lift {V : Set (H → Bool)} [Nonempty V]
    {S : Set (HalfspaceIdx V)} (u' : Roller (liftCubeSet V S))
    {a : CubicalComplex.activeCoords V} (ha : a.1 ∉ liftingCoords V S) :
    (a, liftCoordFun S u' a.1) ∈ S := by
  let _ := Classical.propDecidable; have hnot := (mem_liftingCoords_active_iff a).not.mp ha
  push Not at hnot; dsimp only [liftCoordFun]; split_ifs with h1 h2
  · exact h2
  · exact Classical.byContradiction fun hF ↦ h2 (hnot hF)
  · exact absurd a.2 h1

private lemma liftCoordFun_mem_closure {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {S : Set (HalfspaceIdx V)} (hcons : IsConsistentHalfspaceSet V S)
    (u' : Roller (liftCubeSet V S)) : liftCoordFun S u' ∈ _root_.closure V := by
  classical
  let f := liftCoordFun S u'; rw [mem_closure_iff]; intro O hO hfO
  obtain ⟨F, t, ht, hFsub⟩ := Filter.mem_pi'.mp (nhds_pi (a := f) ▸ hO.mem_nhds hfO)
  let s : Finset (HalfspaceIdx V) :=
    (F.subtype fun k ↦ k ∈ CubicalComplex.activeCoords V).image fun h ↦ (h, f h.1)
  have harb {k : H} (hk : k ∉ CubicalComplex.activeCoords V) :
      f k = (Classical.arbitrary V).1 k := by
    have : k ∉ liftingCoords V S := fun h ↦ hk (liftingCoords_subset_activeCoords V S h)
    dsimp only [f, liftCoordFun]; split_ifs; rfl
  have cross_pair {a b : CubicalComplex.activeCoords V} (ha : a.1 ∈ liftingCoords V S)
      (hb : b.1 ∉ liftingCoords V S) :
      (cubeHalfspace V (a, f a.1) ∩ cubeHalfspace V (b, f b.1)).Nonempty := by
    by_contra hemp
    have hfl := (isConsistentHalfspaceSet_iff.mp hcons).2 (fun v hv ↦
      (cubeHalfspace_union_flip V _ ▸ cubeHalfspace_subset V _ hv).resolve_left
        fun hva ↦ hemp ⟨v, hva, hv⟩) (liftCoordFun_mem_S_of_not_lift u' hb)
    rcases (mem_liftingCoords_active_iff a).mp ha with ⟨hF, hT⟩
    cases hf : f a.1 <;> simp only [hf, halfspaceFlip_def, Bool.not_false, Bool.not_true] at hfl
    exacts [hT hfl, hF hfl]
  have hs_inter : ∀ p ∈ s, ∀ q ∈ s, (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty := by
    rintro p hp q hq; obtain ⟨h₁, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h₂, _, rfl⟩ := Finset.mem_image.mp hq
    by_cases h1 : h₁.1 ∈ liftingCoords V S <;> by_cases h2 : h₂.1 ∈ liftingCoords V S
    · obtain ⟨w, hw1, hw2⟩ := (rollerHalfspace_inter_nonempty_iff
          (p := (⟨⟨h₁.1, h1⟩, (activeCoords_liftCubeSet V S ⟨h₁.1, h1⟩).mpr h₁.2⟩, f h₁.1))
          (q := (⟨⟨h₂.1, h2⟩, (activeCoords_liftCubeSet V S ⟨h₂.1, h2⟩).mpr h₂.2⟩, f h₂.1))).mp
        ⟨u', mem_rollerHalfspace_iff.mpr (liftCoordFun_mem_liftingCoords S u' h1).symm,
          mem_rollerHalfspace_iff.mpr (liftCoordFun_mem_liftingCoords S u' h2).symm⟩
      rw [mem_cubeHalfspace_iff] at hw1 hw2; obtain ⟨v, hv, rfl⟩ := mem_liftCubeSet_iff.mp hw1.1
      exact ⟨v, mem_cubeHalfspace_iff.mpr ⟨hv, hw1.2⟩, mem_cubeHalfspace_iff.mpr ⟨hv, hw2.2⟩⟩
    · exact cross_pair h1 h2
    · rw [Set.inter_comm]; exact cross_pair h2 h1
    · exact isConsistentHalfspaceSet_pairwise_inter hcons _
        (liftCoordFun_mem_S_of_not_lift u' h1) _ (liftCoordFun_mem_S_of_not_lift u' h2)
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := finite_helly_cubeHalfspace hs hs_inter; obtain ⟨p₀, hp₀⟩ := hs
    have hvV := cubeHalfspace_subset V p₀ (Set.mem_iInter₂.mp hv p₀ hp₀)
    refine ⟨v, hFsub fun k hkF ↦ ?_, hvV⟩; by_cases hka : k ∈ CubicalComplex.activeCoords V
    · exact (mem_cubeHalfspace_iff.mp (Set.mem_iInter₂.mp hv (⟨k, hka⟩, f k)
        (Finset.mem_image_of_mem _ (Finset.mem_subtype.mpr hkF)))).2.symm ▸
        mem_of_mem_nhds (ht k)
    · rw [eq_on_inactive_of_mem_closure hka (subset_closure hvV)
        (subset_closure (Classical.arbitrary V).2), ← harb hka]; exact mem_of_mem_nhds (ht k)
  · refine ⟨(Classical.arbitrary V).1, hFsub fun k hkF ↦ ?_, (Classical.arbitrary V).2⟩
    rw [← harb fun hk ↦ hs ⟨(⟨k, hk⟩, f k),
      Finset.mem_image_of_mem _ (Finset.mem_subtype.mpr hkF)⟩]; exact mem_of_mem_nhds (ht k)

/-- The lifting map `Roller (liftCubeSet V S) → Roller V`. -/
noncomputable def rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S)
    (u' : Roller (liftCubeSet V S)) : Roller V :=
  ⟨liftCoordFun S u', liftCoordFun_mem_closure hcons u'⟩
lemma rollerLift_def {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S)
    (u' : Roller (liftCubeSet V S)) (k : H) : rollerLift S hcons u' k =
      let _ := Classical.propDecidable; let v₀ : V := Classical.arbitrary V
      if hk : k ∈ liftingCoords V S then u' ⟨k, hk⟩
      else if hk_act : k ∈ CubicalComplex.activeCoords V then
        if (⟨k, hk_act⟩, true) ∈ S then true else false
      else v₀.1 k := by rfl
@[simp, grind =] lemma rollerLift_apply_liftingCoords {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hcons : IsConsistentHalfspaceSet V S) (u' : Roller (liftCubeSet V S)) {k : H}
    (hk : k ∈ liftingCoords V S) : rollerLift S hcons u' k = u' ⟨k, hk⟩ :=
  liftCoordFun_mem_liftingCoords S u' hk

/-- Every lifted point lies in every halfspace of `S`. -/
theorem rollerLift_mem_rollerHalfspace_of_mem {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hcons : IsConsistentHalfspaceSet V S) (u' : Roller (liftCubeSet V S))
    {p : HalfspaceIdx V} (hp : p ∈ S) : rollerLift S hcons u' ∈ rollerHalfspace V p := by
  rw [mem_rollerHalfspace_iff]; rcases p with ⟨p1, b⟩; change liftCoordFun S u' p1.1 = b
  have hnot : p1.1 ∉ liftingCoords V S := fun hk ↦ by
    have h := (mem_liftingCoords_active_iff p1).mp hk; cases b <;> simp_all
  by_contra hne
  have hfl : halfspaceFlip (p1, b) = (p1, liftCoordFun S u' p1.1) := (halfspaceFlip_def _).trans
    (Prod.ext rfl (by cases b <;> cases hf : liftCoordFun S u' p1.1 <;> simp_all))
  exact (isConsistentHalfspaceSet_iff.mp hcons).1 _ hp
    (hfl ▸ liftCoordFun_mem_S_of_not_lift u' hnot)

/-- `rollerLift S hcons` is injective. -/
theorem rollerLift_injective {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S) :
    Function.Injective (rollerLift S hcons) := fun u₁ u₂ hu ↦ by
  ext k; simpa [k.2] using congrArg (fun u : Roller V ↦ u k.1) hu

/-- `rollerLift S hcons` is an isometry for `rollerDist`. -/
theorem rollerDist_rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S)
    (u₁ u₂ : Roller (liftCubeSet V S)) :
    rollerDist (rollerLift S hcons u₁) (rollerLift S hcons u₂) = rollerDist u₁ u₂ := by
  let f : CubicalComplex.activeCoords (liftCubeSet V S) → CubicalComplex.activeCoords V :=
    fun k ↦ ⟨k.1.1, (activeCoords_liftCubeSet V S k.1).mp k.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) h))
  rw [rollerDist_def, rollerDist_def, ← show f '' {k | u₁ k.1 ≠ u₂ k.1} =
      {h | rollerLift S hcons u₁ h.1 ≠ rollerLift S hcons u₂ h.1} from by
    ext ⟨k, hk⟩; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨⟨k', hk'⟩, _⟩, hne, heq⟩ ↦ ?_, fun hne ↦ ?_⟩
    · obtain rfl : k' = k := congrArg Subtype.val heq
      rwa [rollerLift_apply_liftingCoords hcons u₁ hk',
        rollerLift_apply_liftingCoords hcons u₂ hk']
    · have hkL : k ∈ liftingCoords V S := Classical.byContradiction fun hn ↦
        hne (liftCoordFun_not_mem_liftingCoords_eq S u₁ u₂ hn)
      refine ⟨⟨⟨k, hkL⟩, (activeCoords_liftCubeSet V S ⟨k, hkL⟩).mpr hk⟩, ?_, Subtype.ext rfl⟩
      rwa [rollerLift_apply_liftingCoords hcons u₁ hkL,
        rollerLift_apply_liftingCoords hcons u₂ hkL] at hne, hf.encard_image]

/-- `rollerLift S hcons` is continuous. -/
theorem continuous_rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S) :
    Continuous (rollerLift S hcons) :=
  isInducing_rollerToFun.continuous_iff.mpr <| continuous_pi fun k ↦ by
    by_cases hk : k ∈ liftingCoords V S
    · exact ((continuous_apply (⟨k, hk⟩ : liftingCoords V S)).comp
        isInducing_rollerToFun.continuous).congr fun u' ↦
          (rollerLift_apply_liftingCoords hcons u' hk).symm
    · exact continuous_const.congr fun u' ↦ liftCoordFun_not_mem_liftingCoords_eq S
        (rollerIncl (Classical.arbitrary (liftCubeSet V S))) u' hk

/-- `rollerLift S hcons` is a closed topological embedding. -/
theorem isClosedEmbedding_rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S) :
    Topology.IsClosedEmbedding (rollerLift S hcons) :=
  (continuous_rollerLift S hcons).isClosedEmbedding (rollerLift_injective S hcons)

/-- The image of `rollerLift S hcons` is the intersection of the halfspaces in `S`. -/
theorem range_rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S) :
    Set.range (rollerLift S hcons) = ⋂ p ∈ S, rollerHalfspace V p := by
  ext u; refine ⟨by rintro ⟨u', rfl⟩; exact Set.mem_iInter₂.mpr fun p hp ↦
    rollerLift_mem_rollerHalfspace_of_mem hcons u' hp, fun hu ↦ ?_⟩
  let u' : Roller (liftCubeSet V S) := rollerRestrict V (liftingCoords V S) u
  refine ⟨u', Roller.ext (funext fun k ↦ ?_)⟩; by_cases hk : k ∈ liftingCoords V S
  · rw [rollerLift_apply_liftingCoords hcons u' hk]; exact rollerRestrict_apply u ⟨k, hk⟩
  · by_cases hka : k ∈ CubicalComplex.activeCoords V
    · have hnot := (mem_liftingCoords_active_iff ⟨k, hka⟩).not.mp hk; push Not at hnot
      obtain ⟨b, hb⟩ : ∃ b, (⟨k, hka⟩, b) ∈ S := by
        by_cases hT : (⟨k, hka⟩, true) ∈ S
        exacts [⟨true, hT⟩, ⟨false, Classical.byContradiction fun hF ↦ hT (hnot hF)⟩]
      exact (mem_rollerHalfspace_iff.mp (rollerLift_mem_rollerHalfspace_of_mem hcons u' hb)).trans
        (mem_rollerHalfspace_iff.mp (Set.mem_iInter₂.mp hu _ hb)).symm
    · exact eq_on_inactive_of_mem_closure hka (rollerLift S hcons u').mem_closure' u.mem_closure'

/-- `rollerLift S hcons` preserves the median operation. -/
theorem rollerLift_median {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [Nonempty V]
    (S : Set (HalfspaceIdx V)) (hcons : IsConsistentHalfspaceSet V S)
    (x y z : Roller (liftCubeSet V S)) : rollerLift S hcons (MedianAlgebra.median x y z) =
      MedianAlgebra.median (rollerLift S hcons x) (rollerLift S hcons y)
        (rollerLift S hcons z) := by
  ext k; rw [roller_median_apply]; by_cases hk : k ∈ liftingCoords V S
  · simp only [rollerLift_apply_liftingCoords hcons _ hk, roller_median_apply]
  · have h (w) : rollerLift S hcons w k = rollerLift S hcons x k :=
      liftCoordFun_not_mem_liftingCoords_eq S w x hk
    rw [h, h y, h z, Bool.median3_self_left]

/-- Embedding of halfspaces of `liftCubeSet V S` into `HalfspaceIdx V`. -/
def liftHalfspaceEmb (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    HalfspaceIdx (liftCubeSet V S) → HalfspaceIdx V :=
  fun q ↦ (⟨q.1.1.1, (activeCoords_liftCubeSet V S q.1.1).mp q.1.2⟩, q.2)
lemma liftHalfspaceEmb_def (V : Set (H → Bool)) (S : Set (HalfspaceIdx V))
    (q : HalfspaceIdx (liftCubeSet V S)) : liftHalfspaceEmb V S q =
      (⟨q.1.1.1, (activeCoords_liftCubeSet V S q.1.1).mp q.1.2⟩, q.2) := by rfl
@[simp, grind =] lemma liftHalfspaceEmb_fst {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    (q : HalfspaceIdx (liftCubeSet V S)) : (liftHalfspaceEmb V S q).1.1 = q.1.1.1 := by rfl
@[simp, grind =] lemma liftHalfspaceEmb_snd {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    (q : HalfspaceIdx (liftCubeSet V S)) : (liftHalfspaceEmb V S q).2 = q.2 := by rfl

/-- `liftHalfspaceEmb V S` is injective. -/
theorem liftHalfspaceEmb_injective (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    Function.Injective (liftHalfspaceEmb V S) := fun _ _ h ↦
  Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun p : HalfspaceIdx V ↦ p.1.1) h)))
    (by simpa using congrArg Prod.snd h)

theorem mem_range_liftHalfspaceEmb_iff {V : Set (H → Bool)} {S : Set (HalfspaceIdx V)}
    {p : HalfspaceIdx V} :
    p ∈ Set.range (liftHalfspaceEmb V S) ↔ p ∉ S ∧ halfspaceFlip p ∉ S := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨hpS, hfpS⟩ ↦ ?_⟩
  · subst hq; rcases (mem_liftingCoords_active_iff
      ⟨q.1.1.1, (activeCoords_liftCubeSet V S q.1.1).mp q.1.2⟩).mp q.1.1.2 with ⟨hF, hT⟩
    cases hq2 : q.2 <;> simp [liftHalfspaceEmb_def, halfspaceFlip_def, hq2, hF, hT]
  · rcases p with ⟨p1, b⟩
    have hpL : p1.1 ∈ liftingCoords V S := (mem_liftingCoords_active_iff p1).mpr
      ⟨by cases b <;> simp_all [halfspaceFlip_def], by cases b <;> simp_all [halfspaceFlip_def]⟩
    exact ⟨(⟨⟨p1.1, hpL⟩, (activeCoords_liftCubeSet V S ⟨p1.1, hpL⟩).mpr p1.2⟩, b), rfl⟩

private lemma rollerLift_mem_rollerHalfspace_emb_iff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hcons : IsConsistentHalfspaceSet V S) (u' : Roller (liftCubeSet V S))
    (q' : HalfspaceIdx (liftCubeSet V S)) :
    rollerLift S hcons u' ∈ rollerHalfspace V (liftHalfspaceEmb V S q') ↔
      u' ∈ rollerHalfspace (liftCubeSet V S) q' := by
  simp only [mem_rollerHalfspace_iff, liftHalfspaceEmb_fst, liftHalfspaceEmb_snd,
    rollerLift_apply_liftingCoords hcons u' q'.1.1.2]

/-- The ultrafilter of halfspaces containing `rollerLift S hcons u'` corresponds to `E ⊔ S`. -/
theorem rollerHalfspacesOf_rollerLift {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {S : Set (HalfspaceIdx V)} (hcons : IsConsistentHalfspaceSet V S)
    (u' : Roller (liftCubeSet V S)) : rollerHalfspacesOf (rollerLift S hcons u') =
      (liftHalfspaceEmb V S '' rollerHalfspacesOf u') ∪ S := by
  ext p; simp only [mem_rollerHalfspacesOf_iff, Set.mem_union, Set.mem_image]
  refine ⟨fun hpu ↦ ?_, by rintro (⟨q, hq, rfl⟩ | hpS); exacts
    [(rollerLift_mem_rollerHalfspace_emb_iff hcons u' q).mpr hq,
     rollerLift_mem_rollerHalfspace_of_mem hcons u' hpS]⟩
  by_cases hpS : p ∈ S; · exact Or.inr hpS
  by_cases hfpS : halfspaceFlip p ∈ S
  · exact False.elim ((rollerHalfspace_flip_eq_compl V p ▸
      rollerLift_mem_rollerHalfspace_of_mem hcons u' hfpS) hpu)
  obtain ⟨q, rfl⟩ := mem_range_liftHalfspaceEmb_iff.mpr ⟨hpS, hfpS⟩
  exact Or.inl ⟨q, (rollerLift_mem_rollerHalfspace_emb_iff hcons u' q).mp hpu, rfl⟩

/-- Any image of `liftHalfspaceEmb V S` is disjoint from `S`. -/
theorem disjoint_liftHalfspaceEmb_image_self {V : Set (H → Bool)} (S : Set (HalfspaceIdx V))
    (E : Set (HalfspaceIdx (liftCubeSet V S))) : Disjoint (liftHalfspaceEmb V S '' E) S :=
  Set.disjoint_left.mpr fun _ ⟨q, _, hq⟩ hpS ↦ (mem_range_liftHalfspaceEmb_iff.mp ⟨q, hq⟩).1 hpS

/-! #### Equivariance of `rollerLift` -/

section Equivariance

variable {Γ : Type*} [Group Γ] {V : Set (H → Bool)}

private lemma halfspaceSMul_mem_iff [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) (p : HalfspaceIdx V) : halfspaceSMul hact g p ∈ S ↔ p ∈ S :=
  ⟨fun h ↦ by have h' := hS g⁻¹ _ h; rwa [← halfspaceSMul_mul, inv_mul_cancel,
    halfspaceSMul_one] at h', hS g p⟩
private lemma halfspaceSMul_fst_eq_false [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) :
    (halfspaceSMul hact g p).1 = (halfspaceSMul hact g (p.1, false)).1 := by
  cases hp2 : p.2
  · rw [show p = (p.1, false) from Prod.ext rfl hp2]
  · nth_rw 1 [show p = halfspaceFlip (p.1, false) from by
      rw [halfspaceFlip_def]; exact Prod.ext rfl hp2]
    rw [halfspaceSMul_flip, halfspaceFlip_fst]

private noncomputable def activeCoordPerm [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) :
    CubicalComplex.activeCoords V ≃ CubicalComplex.activeCoords V where
  toFun h := (halfspaceSMul hact g (h, false)).1
  invFun h := (halfspaceSMul hact g⁻¹ (h, false)).1
  left_inv _ := by dsimp only; rw [← halfspaceSMul_fst_eq_false hact g⁻¹, ← halfspaceSMul_mul,
    inv_mul_cancel, halfspaceSMul_one]
  right_inv _ := by dsimp only; rw [← halfspaceSMul_fst_eq_false hact g, ← halfspaceSMul_mul,
    mul_inv_cancel, halfspaceSMul_one]

private lemma activeCoordPerm_mem_liftingCoords_iff [CubicalComplex.IsMedianCubeSet V]
    [MulAction Γ V] (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) (h : CubicalComplex.activeCoords V) :
    (activeCoordPerm hact g h).1 ∈ liftingCoords V S ↔ h.1 ∈ liftingCoords V S := by
  rw [mem_liftingCoords_active_iff, mem_liftingCoords_active_iff]
  let q := halfspaceSMul hact g (h, false)
  have hfl : halfspaceSMul hact g (h, true) = halfspaceFlip q := by
    rw [show (h, true) = halfspaceFlip (h, false) from by rw [halfspaceFlip_def]; rfl,
      halfspaceSMul_flip]
  have h0 : (q.1, q.2) = halfspaceSMul hact g (h, false) := rfl
  have h1 : (q.1, !q.2) = halfspaceSMul hact g (h, true) := by rw [hfl, halfspaceFlip_def]
  change (q.1, false) ∉ S ∧ (q.1, true) ∉ S ↔ (h, false) ∉ S ∧ (h, true) ∉ S
  cases hq2 : q.2 <;> simp only [hq2, Bool.not_false, Bool.not_true] at h0 h1
  · rw [h0, h1, halfspaceSMul_mem_iff hact hS, halfspaceSMul_mem_iff hact hS]
  · rw [h1, h0, halfspaceSMul_mem_iff hact hS, halfspaceSMul_mem_iff hact hS, and_comm]

private lemma smul_coord_eq_false_iff [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) {u : H → Bool} (hu : u ∈ V)
    (h : CubicalComplex.activeCoords V) : (g • (⟨u, hu⟩ : V)).1 h.1 = false ↔
      u (halfspaceSMul hact g⁻¹ (h, false)).1.1 = (halfspaceSMul hact g⁻¹ (h, false)).2 := by
  have hs := mem_rollerHalfspace_rollerSMul_iff hact g
    (halfspaceSMul hact g⁻¹ (h, false)) (rollerIncl ⟨u, hu⟩)
  rw [← halfspaceSMul_mul, mul_inv_cancel, halfspaceSMul_one, rollerSMul_rollerIncl,
    mem_rollerHalfspace_iff, rollerIncl_apply, rollerIncl_mem_rollerHalfspace_iff,
    mem_cubeHalfspace_iff] at hs; exact hs.trans ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hu, h'⟩⟩

private lemma smul_eq_on_liftingCoords_of_eq [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) {u v : H → Bool} (hu : u ∈ V) (hv : v ∈ V)
    (huv : (fun k : liftingCoords V S ↦ u k.1) = (fun k : liftingCoords V S ↦ v k.1)) :
    (fun k : liftingCoords V S ↦ (g • (⟨u, hu⟩ : V)).1 k.1) =
      (fun k : liftingCoords V S ↦ (g • (⟨v, hv⟩ : V)).1 k.1) := by
  ext k; have hk := liftingCoords_subset_activeCoords V S k.2
  have hq : (halfspaceSMul hact g⁻¹ (⟨k.1, hk⟩, false)).1.1 ∈ liftingCoords V S :=
    (activeCoordPerm_mem_liftingCoords_iff hact hS g⁻¹ ⟨k.1, hk⟩).mpr k.2
  have h1 := congrFun huv ⟨_, hq⟩ ▸ smul_coord_eq_false_iff hact g hu ⟨k.1, hk⟩
  have h2 := smul_coord_eq_false_iff hact g hv ⟨k.1, hk⟩
  cases ha : (g • (⟨u, hu⟩ : V)).1 k.1 <;> cases hb : (g • (⟨v, hv⟩ : V)).1 k.1 <;> simp_all

/-- Induced action element `g • w` on `liftCubeSet V S` via a representative in `V`. -/
noncomputable def liftSMul [MulAction Γ V] (S : Set (HalfspaceIdx V))
    (g : Γ) (w : liftCubeSet V S) : liftCubeSet V S :=
  let u := (mem_liftCubeSet_iff.mp w.2).choose
  ⟨fun k ↦ (g • (⟨u, (mem_liftCubeSet_iff.mp w.2).choose_spec.1⟩ : V)).1 k.1,
    mem_liftCubeSet_iff.mpr ⟨_, (g • (⟨u, _⟩ : V)).2, rfl⟩⟩
private lemma liftSMul_eq_of_lift [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) {w : liftCubeSet V S} {u : H → Bool} (hu : u ∈ V)
    (hw : (fun k : liftingCoords V S ↦ u k.1) = w.1) :
    (liftSMul S g w).1 = fun k : liftingCoords V S ↦ (g • (⟨u, hu⟩ : V)).1 k.1 :=
  let hu₀ := (mem_liftCubeSet_iff.mp w.2).choose_spec
  smul_eq_on_liftingCoords_of_eq hact hS g hu₀.1 hu (hu₀.2.trans hw.symm)

/-- Restricted `MulAction Γ (liftCubeSet V S)` when `S` is `Γ`-invariant. -/
@[instance_reducible]
noncomputable def liftMulAction [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S) :
    MulAction Γ (liftCubeSet V S) where
  smul := liftSMul S
  one_smul w := Subtype.ext <| let ⟨_, hu, hw⟩ := mem_liftCubeSet_iff.mp w.2
    (liftSMul_eq_of_lift hact hS 1 hu hw).trans (by rw [one_smul]; exact hw)
  mul_smul g₁ g₂ w := Subtype.ext <| let ⟨u, hu, hw⟩ := mem_liftCubeSet_iff.mp w.2
    (liftSMul_eq_of_lift hact hS (g₁ * g₂) hu hw).trans <| by
      rw [mul_smul]; exact (liftSMul_eq_of_lift hact hS g₁ (g₂ • (⟨u, hu⟩ : V)).2
        (liftSMul_eq_of_lift hact hS g₂ hu hw).symm).symm
@[simp, grind =] theorem liftMulAction_smul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) (w : liftCubeSet V S) :
    (let _ := liftMulAction hact hS; g • w) = liftSMul S g w := by rfl

/-- The induced action on `liftCubeSet V S` is Hamming-isometric. -/
theorem isHammingAction_liftCubeSet [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)}
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S) :
    let _ := liftMulAction hact hS; IsHammingAction Γ (liftCubeSet V S) := by
  intro _; rw [isHammingAction_iff]; intro g w₁ w₂
  obtain ⟨u₁, hu₁, hw₁⟩ := mem_liftCubeSet_iff.mp w₁.2
  obtain ⟨u₂, hu₂, hw₂⟩ := mem_liftCubeSet_iff.mp w₂.2
  let perm (g' : Γ) (k : liftingCoords V S) : liftingCoords V S :=
    ⟨(activeCoordPerm hact g' ⟨k.1, liftingCoords_subset_activeCoords V S k.2⟩).1,
      (activeCoordPerm_mem_liftingCoords_iff hact hS g' _).mpr k.2⟩
  let ψ := perm g⁻¹
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ Subtype.ext (congrArg
    (fun a : CubicalComplex.activeCoords V ↦ a.1) ((activeCoordPerm hact g⁻¹).injective
      (Subtype.ext (congrArg (fun x : liftingCoords V S ↦ x.1) h))))
  have hdiff (k : liftingCoords V S) :
      ((g • w₁).1 k ≠ (g • w₂).1 k) ↔ (w₁.1 (ψ k) ≠ w₂.1 (ψ k)) := by
    rw [liftMulAction_smul, liftSMul_eq_of_lift hact hS g hu₁ hw₁, liftMulAction_smul,
      liftSMul_eq_of_lift hact hS g hu₂ hw₂]; dsimp only; rw [← hw₁, ← hw₂]
    have hk := liftingCoords_subset_activeCoords V S k.2
    have h1 := smul_coord_eq_false_iff hact g hu₁ ⟨k.1, hk⟩
    have h2 := smul_coord_eq_false_iff hact g hu₂ ⟨k.1, hk⟩
    dsimp only [ψ, perm, activeCoordPerm]
    cases ha : (g • (⟨u₁, hu₁⟩ : V)).1 k.1 <;> cases hb : (g • (⟨u₂, hu₂⟩ : V)).1 k.1 <;>
      cases hc : (halfspaceSMul hact g⁻¹ (⟨k.1, hk⟩, false)).2 <;> simp_all
  rw [← show ψ '' CubicalComplex.diffSet (g • w₁).1 (g • w₂).1 =
      CubicalComplex.diffSet w₁.1 w₂.1 from Set.ext fun k' ↦ by
    simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff]
    have hψk : ψ (perm g k') = k' := Subtype.ext <| congrArg
      (fun a : CubicalComplex.activeCoords V ↦ a.1) ((activeCoordPerm hact g).left_inv ⟨k'.1, _⟩)
    exact ⟨by rintro ⟨k, hne, rfl⟩; exact (hdiff k).mp hne,
      fun hne ↦ ⟨perm g k', (hdiff (perm g k')).mpr (by rwa [hψk]), hψk⟩⟩]
  exact (Set.ncard_image_of_injective _ hψ_inj).symm

private lemma clopen_eq_of_rollerIncl_iff {H' : Type*} {W : Set (H' → Bool)}
    {A B : Set (Roller W)} (hA : IsClopen A) (hB : IsClopen B)
    (hAB : ∀ w : W, rollerIncl w ∈ A ↔ rollerIncl w ∈ B) : A = B :=
  have sub {X Y : Set (Roller W)} (hX : IsClopen X) (hY : IsClopen Y)
      (hXY : ∀ w : W, rollerIncl w ∈ X → rollerIncl w ∈ Y) : X ⊆ Y := fun v hv ↦
    by_contra fun hn ↦ (denseRange_rollerIncl.exists_mem_open
      (hX.isOpen.inter hY.compl.isOpen) ⟨v, hv, hn⟩).elim fun w ⟨hx, hy⟩ ↦ hy (hXY w hx)
  Set.Subset.antisymm (sub hA hB fun w ↦ (hAB w).mp) (sub hB hA fun w ↦ (hAB w).mpr)

/-- `rollerLift S hcons` is `Γ`-equivariant when `S` is `Γ`-invariant. -/
theorem rollerSMul_rollerLift [CubicalComplex.IsMedianCubeSet V] [Nonempty V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) {S : Set (HalfspaceIdx V)} (hcons : IsConsistentHalfspaceSet V S)
    (hS : ∀ (g : Γ) (p : HalfspaceIdx V), p ∈ S → halfspaceSMul hact g p ∈ S)
    (g : Γ) (u' : Roller (liftCubeSet V S)) :
    let _ := liftMulAction hact hS
    rollerSMul hact g (rollerLift S hcons u') =
      rollerLift S hcons (rollerSMul (isHammingAction_liftCubeSet hact hS) g u') := by
  intro _; let hact' := isHammingAction_liftCubeSet hact hS
  apply rollerHalfspacesOf_injective; ext p; simp only [mem_rollerHalfspacesOf_iff]
  let q := halfspaceSMul hact g⁻¹ p
  have hgp : halfspaceSMul hact g q = p := by
    rw [← halfspaceSMul_mul, mul_inv_cancel, halfspaceSMul_one]
  rw [← hgp, mem_rollerHalfspace_rollerSMul_iff, hgp]
  by_cases hqS : q ∈ S
  · simp only [rollerLift_mem_rollerHalfspace_of_mem hcons _ hqS,
      rollerLift_mem_rollerHalfspace_of_mem hcons _ (hgp ▸ hS g q hqS)]
  by_cases hfqS : halfspaceFlip q ∈ S
  · have hL := rollerLift_mem_rollerHalfspace_of_mem hcons u' hfqS
    have hR := rollerLift_mem_rollerHalfspace_of_mem hcons (rollerSMul hact' g u')
      (hgp ▸ halfspaceSMul_flip hact g q ▸ hS g _ hfqS)
    rw [rollerHalfspace_flip_eq_compl] at hL hR; exact iff_of_false hL hR
  obtain ⟨q', hq'⟩ := mem_range_liftHalfspaceEmb_iff.mpr ⟨hqS, hfqS⟩
  obtain ⟨p', hp'⟩ := mem_range_liftHalfspaceEmb_iff.mpr
    ⟨fun hp ↦ hqS (hS g⁻¹ p hp), fun hfp ↦ hfqS (by simpa using hS g⁻¹ _ hfp)⟩
  rw [← hq', ← hp', rollerLift_mem_rollerHalfspace_emb_iff,
    rollerLift_mem_rollerHalfspace_emb_iff]
  refine Set.ext_iff.mp (clopen_eq_of_rollerIncl_iff
    (isClopen_rollerHalfspace (liftCubeSet V S) q') ((isClopen_rollerHalfspace (liftCubeSet V S)
      p').preimage (continuous_rollerSMul hact' g)) fun w ↦ ?_) u'
  obtain ⟨v, hv, hw⟩ := mem_liftCubeSet_iff.mp w.2
  rw [Set.mem_preimage, rollerSMul_rollerIncl, rollerIncl_mem_rollerHalfspace_iff,
    rollerIncl_mem_rollerHalfspace_iff, mem_cubeHalfspace_iff, mem_cubeHalfspace_iff]
  simp only [w.2, (g • w).2, true_and]
  simp only [liftMulAction_smul, liftSMul_eq_of_lift hact hS g hv hw, ← hw]
  have hs := mem_rollerHalfspace_rollerSMul_iff hact g q (rollerIncl ⟨v, hv⟩)
  rw [hgp, rollerSMul_rollerIncl, mem_rollerHalfspace_iff, rollerIncl_apply,
    rollerIncl_mem_rollerHalfspace_iff, mem_cubeHalfspace_iff, ← hp', ← hq'] at hs
  simp only [liftHalfspaceEmb_fst, liftHalfspaceEmb_snd] at hs
  exact (hs.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hv, h⟩⟩).symm

end Equivariance

end LiftingDecomposition

/-! ### Probability measures and direct proof of CFI Lemma 4.7 -/

section ProbabilityMeasures

/-- Oriented halfspaces of `Roller V` with `μ`-measure strictly greater than `1/2`. -/
noncomputable def measHalfspaces (V : Set (H → Bool)) (μ : Measure (Roller V)) :
    Set (HalfspaceIdx V) := {p | (1 : ℝ≥0∞) / 2 < μ (rollerHalfspace V p)}
lemma measHalfspaces_def (V : Set (H → Bool)) (μ : Measure (Roller V)) :
    measHalfspaces V μ = {p | (1 : ℝ≥0∞) / 2 < μ (rollerHalfspace V p)} := by rfl
@[simp, grind =] lemma mem_measHalfspaces_iff {V : Set (H → Bool)} {μ : Measure (Roller V)}
    {p : HalfspaceIdx V} : p ∈ measHalfspaces V μ ↔ (1 : ℝ≥0∞) / 2 < μ (rollerHalfspace V p) :=
  Iff.rfl

/-- Oriented halfspaces of `Roller V` with `μ`-measure equal to `1/2`. -/
noncomputable def halfMeasHalfspaces (V : Set (H → Bool)) (μ : Measure (Roller V)) :
    Set (HalfspaceIdx V) := {p | μ (rollerHalfspace V p) = (1 : ℝ≥0∞) / 2}
lemma halfMeasHalfspaces_def (V : Set (H → Bool)) (μ : Measure (Roller V)) :
    halfMeasHalfspaces V μ = {p | μ (rollerHalfspace V p) = (1 : ℝ≥0∞) / 2} := by rfl
@[simp, grind =] lemma mem_halfMeasHalfspaces_iff {V : Set (H → Bool)} {μ : Measure (Roller V)}
    {p : HalfspaceIdx V} :
    p ∈ halfMeasHalfspaces V μ ↔ μ (rollerHalfspace V p) = (1 : ℝ≥0∞) / 2 := Iff.rfl

private lemma half_add_half_eq_one : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := by
  rw [one_div, ENNReal.inv_two_add_inv_two]
private lemma measure_rollerHalfspace_add_flip {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] (p : HalfspaceIdx V) :
    μ (rollerHalfspace V p) + μ (rollerHalfspace V (halfspaceFlip p)) = 1 := by
  rw [rollerHalfspace_flip_eq_compl,
    measure_add_measure_compl (measurableSet_rollerHalfspace V p), measure_univ]
private lemma measure_rollerHalfspace_flip_eq_half {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] {p : HalfspaceIdx V} (hp : μ (rollerHalfspace V p) = 1 / 2) :
    μ (rollerHalfspace V (halfspaceFlip p)) = 1 / 2 :=
  (ENNReal.add_right_inj (a := (1 : ℝ≥0∞) / 2) (by norm_num)).mp <| by
    have h := (measure_rollerHalfspace_add_flip μ p).trans half_add_half_eq_one.symm
    rwa [hp] at h
private lemma mem_halfMeas_of_not_meas {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] {p : HalfspaceIdx V}
    (hp : p ∉ measHalfspaces V μ) (hfp : halfspaceFlip p ∉ measHalfspaces V μ) :
    p ∈ halfMeasHalfspaces V μ := by
  rw [mem_measHalfspaces_iff, not_lt] at hp hfp; rw [mem_halfMeasHalfspaces_iff]; by_contra hne
  have hlt := ENNReal.add_lt_add_of_lt_of_le (by norm_num) (lt_of_le_of_ne hp hne) hfp
  rw [(measure_rollerHalfspace_add_flip μ p).trans half_add_half_eq_one.symm] at hlt
  exact lt_irrefl _ hlt
private lemma nonempty_V_of_prob {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] : Nonempty V := (nonempty_roller_iff.mp <| by
  by_contra hemp; rw [not_nonempty_iff] at hemp; have h1 := measure_univ (μ := μ)
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Roller V)), measure_empty] at h1
  exact zero_ne_one h1).to_subtype

/-- Halfspaces of `μ`-measure strictly above `1/2` form a consistent set. -/
theorem isConsistentHalfspaceSet_measHalfspaces {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] : IsConsistentHalfspaceSet V (measHalfspaces V μ) := by
  rw [isConsistentHalfspaceSet_iff]; refine ⟨fun p hp hfp ↦ ?_, fun p q hsub hp ↦
    lt_of_lt_of_le hp (measure_mono (rollerHalfspace_subset_iff.mpr hsub))⟩
  have hgt := ENNReal.add_lt_add (mem_measHalfspaces_iff.mp hp) (mem_measHalfspaces_iff.mp hfp)
  rw [half_add_half_eq_one, measure_rollerHalfspace_add_flip μ p] at hgt; exact lt_irrefl 1 hgt

/-- No three halfspaces of `μ`-measure `1/2` can form a facing triple. -/
theorem no_facingTriple_halfMeasHalfspaces {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] : ∀ p ∈ halfMeasHalfspaces V μ, ∀ q ∈ halfMeasHalfspaces V μ,
      ∀ r ∈ halfMeasHalfspaces V μ, ¬ IsFacingTriple V p q r := by
  intro p hp q hq r hr hfac; rcases isFacingTriple_iff.mp hfac with ⟨hpq, hqr, hpr⟩
  have hle : μ (rollerHalfspace V (halfspaceFlip p) ∪ rollerHalfspace V (halfspaceFlip q) ∪
      rollerHalfspace V (halfspaceFlip r)) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [measure_union ((isFacing_iff_roller.mp hpr).2.union_left (isFacing_iff_roller.mp hqr).2)
      (measurableSet_rollerHalfspace V _), measure_union (isFacing_iff_roller.mp hpq).2
      (measurableSet_rollerHalfspace V _), measure_rollerHalfspace_flip_eq_half μ hp,
    measure_rollerHalfspace_flip_eq_half μ hq, measure_rollerHalfspace_flip_eq_half μ hr,
    half_add_half_eq_one] at hle
  exact not_lt_of_ge hle (ENNReal.lt_add_right (by norm_num) (by norm_num))

theorem liftingCoords_measHalfspaces_iff {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] {k : H} (hk : k ∈ CubicalComplex.activeCoords V) (b : Bool) :
    (⟨k, hk⟩, b) ∈ halfMeasHalfspaces V μ ↔ k ∈ liftingCoords V (measHalfspaces V μ) := by
  have hfl (c : Bool) : halfspaceFlip (⟨k, hk⟩, c) = (⟨k, hk⟩, !c) := halfspaceFlip_def _
  refine ⟨fun hb ↦ (mem_liftingCoords_active_iff ⟨k, hk⟩).mpr ?_, fun hkL ↦ ?_⟩
  · have hfb := hfl b ▸ measure_rollerHalfspace_flip_eq_half μ hb
    refine ⟨?_, ?_⟩ <;> intro hm <;> rw [mem_measHalfspaces_iff] at hm <;> cases b <;>
      first | exact lt_irrefl _ (hb ▸ hm) | exact lt_irrefl _ (hfb ▸ hm)
  · have hpF := mem_halfMeas_of_not_meas μ ((mem_liftingCoords_active_iff ⟨k, hk⟩).mp hkL).1
      (by rw [hfl]; exact ((mem_liftingCoords_active_iff ⟨k, hk⟩).mp hkL).2)
    cases b; exacts [hpF, hfl false ▸ measure_rollerHalfspace_flip_eq_half μ hpF]

private noncomputable def halfMeasSetoid {V : Set (H → Bool)} (μ : Measure (Roller V)) :
    Setoid (halfMeasHalfspaces V μ) where
  r p q := μ (symmDiff (rollerHalfspace V p.1) (rollerHalfspace V q.1)) = 0
  iseqv := ⟨fun _ ↦ by simp, fun h ↦ by simpa [symmDiff_comm] using h, fun {p q r} hpq hqr ↦
    le_zero_iff.mp ((measure_symmDiff_le (μ := μ) _ (rollerHalfspace V q.1) _).trans
      (by rw [hpq, hqr, zero_add]))⟩
private noncomputable def flipHalfMeasQ {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] : Quotient (halfMeasSetoid μ) → Quotient (halfMeasSetoid μ) :=
  Quotient.map (fun p ↦ ⟨halfspaceFlip p.1, measure_rollerHalfspace_flip_eq_half μ p.2⟩)
    fun p q hpq ↦ by
      change μ (symmDiff (rollerHalfspace V (halfspaceFlip p.1))
        (rollerHalfspace V (halfspaceFlip q.1))) = 0
      rwa [rollerHalfspace_flip_eq_compl, rollerHalfspace_flip_eq_compl, show symmDiff
        (rollerHalfspace V p.1)ᶜ (rollerHalfspace V q.1)ᶜ =
          symmDiff (rollerHalfspace V p.1) (rollerHalfspace V q.1) from by ext; simp]
private lemma flipHalfMeasQ_invol {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] (c : Quotient (halfMeasSetoid μ)) :
    flipHalfMeasQ μ (flipHalfMeasQ μ c) = c := by
  induction c using Quotient.ind with | _ p => exact Quotient.sound (by simp)
private lemma flipHalfMeasQ_ne {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] (c : Quotient (halfMeasSetoid μ)) : flipHalfMeasQ μ c ≠ c := by
  induction c using Quotient.ind with | _ p =>
    intro heq; have hrel : μ (symmDiff (rollerHalfspace V (halfspaceFlip p.1))
      (rollerHalfspace V p.1)) = 0 := Quotient.exact heq
    rw [rollerHalfspace_flip_eq_compl, show symmDiff (rollerHalfspace V p.1)ᶜ
      (rollerHalfspace V p.1) = Set.univ from by ext; simp, measure_univ] at hrel
    exact one_ne_zero hrel

private noncomputable def halfMeasSelector {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] (c : Quotient (halfMeasSetoid μ)) : Bool :=
  let _ := Classical.propDecidable
  if WellOrderingRel c (flipHalfMeasQ μ c) then true else false
private lemma halfMeasSelector_flip {V : Set (H → Bool)} (μ : Measure (Roller V))
    [IsProbabilityMeasure μ] (c : Quotient (halfMeasSetoid μ)) :
    halfMeasSelector μ (flipHalfMeasQ μ c) = !(halfMeasSelector μ c) := by
  let _ := Classical.propDecidable; dsimp only [halfMeasSelector]; rw [flipHalfMeasQ_invol]
  rcases trichotomous_of WellOrderingRel c (flipHalfMeasQ μ c) with h | h | h
  · simp [h, asymm h]
  · exact absurd h (flipHalfMeasQ_ne μ c).symm
  · simp [h, asymm h]

private lemma measure_symmDiff_eq_zero_of_subset {V : Set (H → Bool)} (μ : Measure (Roller V))
    {p q : HalfspaceIdx V}
    (hsub : rollerHalfspace V p ⊆ rollerHalfspace V q)
    (hp : μ (rollerHalfspace V p) = 1 / 2) (hq : μ (rollerHalfspace V q) = 1 / 2) :
    μ (symmDiff (rollerHalfspace V p) (rollerHalfspace V q)) = 0 := by
  rw [symmDiff_of_le (hsub : rollerHalfspace V p ≤ rollerHalfspace V q), measure_sdiff hsub
    (measurableSet_rollerHalfspace V p).nullMeasurableSet (by rw [hp]; norm_num),
    hq, hp, tsub_self]

/-- The intersection of all halfspaces of `μ`-measure strictly greater than `1/2` is an interval
in `Roller V`. -/
theorem isRollerInterval_inter_measHalfspaces {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (μ : Measure (Roller V)) [IsProbabilityMeasure μ] :
    IsRollerInterval (⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p) := by
  let _ : Nonempty V := nonempty_V_of_prob μ
  let S := measHalfspaces V μ; let M := halfMeasHalfspaces V μ
  let Sb (b : Bool) : Set (HalfspaceIdx V) :=
    S ∪ {p | ∃ hp : p ∈ M, halfMeasSelector μ ⟦⟨p, hp⟩⟧ = b}
  have hsub_of {a c : HalfspaceIdx V} (hd : Disjoint (cubeHalfspace V a) (cubeHalfspace V c)) :
      rollerHalfspace V a ⊆ rollerHalfspace V (halfspaceFlip c) := rollerHalfspace_subset_iff.mpr
    fun _ hv ↦ (cubeHalfspace_union_flip V _ ▸ cubeHalfspace_subset V _ hv).resolve_left
      (Set.disjoint_left.mp hd hv)
  have hS_not {b : Bool} {a c : HalfspaceIdx V} (haS : a ∈ S) (hcb : c ∈ Sb b)
      (hac : rollerHalfspace V a ⊆ rollerHalfspace V (halfspaceFlip c)) : False := by
    have hfq := lt_of_lt_of_le (mem_measHalfspaces_iff.mp haS) (measure_mono hac)
    rcases hcb with hc | ⟨hc, _⟩
    · exact (isConsistentHalfspaceSet_iff.mp
        (isConsistentHalfspaceSet_measHalfspaces μ)).1 c hc hfq
    · exact lt_irrefl _ (measure_rollerHalfspace_flip_eq_half μ hc ▸ hfq)
  have hpw (b : Bool) :
      ∀ p ∈ Sb b, ∀ q ∈ Sb b, (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty := by
    intro p hp q hq; by_contra hemp
    have hdisj := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    rcases hp with hpS | ⟨hpM, hσp⟩
    · exact hS_not hpS hq (hsub_of hdisj)
    · rcases hq with hqS | ⟨hqM, hσq⟩
      · exact hS_not hqS (Or.inr ⟨hpM, hσp⟩) (hsub_of hdisj.symm)
      · have hq_eq : (⟦⟨p, hpM⟩⟧ : Quotient (halfMeasSetoid μ)) =
            flipHalfMeasQ μ ⟦⟨q, hqM⟩⟧ := Quotient.sound (measure_symmDiff_eq_zero_of_subset μ
          (hsub_of hdisj) hpM (measure_rollerHalfspace_flip_eq_half μ hqM))
        cases b <;> exact Bool.noConfusion
          (hσp.symm.trans (by rw [hq_eq, halfMeasSelector_flip, hσq]))
  obtain ⟨x, hx⟩ := infinite_helly_rollerHalfspace (hpw true)
  obtain ⟨y, hy⟩ := infinite_helly_rollerHalfspace (hpw false)
  rw [isRollerInterval_iff]; refine ⟨x, y, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_iInter₂, mem_rollerInterval_iff_forall_halfspace]
  refine ⟨fun hz p hxp hyp ↦ ?_, fun hz p hpS ↦
    hz p (Set.mem_iInter₂.mp hx p (Or.inl hpS)) (Set.mem_iInter₂.mp hy p (Or.inl hpS))⟩
  by_cases hpS : p ∈ S; · exact hz p hpS
  have hpM := mem_halfMeas_of_not_meas μ hpS fun hfp ↦
    (rollerHalfspace_flip_eq_compl V p ▸ Set.mem_iInter₂.mp hx _ (Or.inl hfp)) hxp
  have hfpM : halfspaceFlip p ∈ M := measure_rollerHalfspace_flip_eq_half μ hpM
  have hfl : halfMeasSelector μ ⟦⟨halfspaceFlip p, hfpM⟩⟧ =
      !(halfMeasSelector μ ⟦⟨p, hpM⟩⟧) := halfMeasSelector_flip μ ⟦⟨p, hpM⟩⟧
  cases hσ : halfMeasSelector μ ⟦⟨p, hpM⟩⟧
  · exact False.elim ((rollerHalfspace_flip_eq_compl V p ▸ Set.mem_iInter₂.mp hx _
      (Or.inr ⟨hfpM, by rw [hfl, hσ]; rfl⟩)) hxp)
  · exact False.elim ((rollerHalfspace_flip_eq_compl V p ▸ Set.mem_iInter₂.mp hy _
      (Or.inr ⟨hfpM, by rw [hfl, hσ]; rfl⟩)) hyp)

/-- For any probability measure `μ` on `Roller V`, the lifted Roller compactification
`Roller (liftCubeSet V (measHalfspaces V μ))` is an interval. -/
theorem isRollerInterval_univ_liftCubeSet_measHalfspaces {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (μ : Measure (Roller V)) [IsProbabilityMeasure μ] :
    IsRollerInterval (Set.univ : Set (Roller (liftCubeSet V (measHalfspaces V μ)))) := by
  let _ : Nonempty V := nonempty_V_of_prob μ
  let S := measHalfspaces V μ; let hcons := isConsistentHalfspaceSet_measHalfspaces μ
  obtain ⟨x, y, hxy⟩ := isRollerInterval_iff.mp (isRollerInterval_inter_measHalfspaces μ)
  have hr := (range_rollerLift S hcons).trans hxy
  obtain ⟨x', hx'⟩ := hr ▸ left_mem_rollerInterval x y
  obtain ⟨y', hy'⟩ := hr ▸ right_mem_rollerInterval x y
  rw [isRollerInterval_iff]; refine ⟨x', y', Set.ext fun z' ↦ ?_⟩
  simp only [Set.mem_univ, true_iff, mem_rollerInterval_iff]
  exact rollerLift_injective S hcons (by
    rw [rollerLift_median, hx', hy', ← mem_rollerInterval_iff, ← hr]; exact ⟨z', rfl⟩)

/-- Caprace–Fernós–Iozzi lifting criterion for probability measures on `Roller V`: the lifted
Roller compactification `Roller (liftCubeSet V (measHalfspaces V μ))` is an interval. -/
theorem cfi_lemma_4_7 {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (μ : Measure (Roller V)) [IsProbabilityMeasure μ] :
    IsRollerInterval (Set.univ : Set (Roller (liftCubeSet V (measHalfspaces V μ)))) :=
  isRollerInterval_univ_liftCubeSet_measHalfspaces μ

/-- If `μ` is `Γ`-invariant, then `measHalfspaces V μ` is `Γ`-invariant. -/
theorem measHalfspaces_smul_invariant {Γ : Type*} [Group Γ] {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V] (hact : IsHammingAction Γ V)
    (μ : Measure (Roller V))
    (hinv : let _ := rollerMulAction hact; SMulInvariantMeasure Γ (Roller V) μ)
    (g : Γ) (p : HalfspaceIdx V) :
    p ∈ measHalfspaces V μ → halfspaceSMul hact g p ∈ measHalfspaces V μ := by
  let _ := rollerMulAction hact; intro hp; rw [mem_measHalfspaces_iff] at hp ⊢
  rwa [← MeasureTheory.measure_preimage_smul μ g (rollerHalfspace V (halfspaceSMul hact g p)),
    show ((g • ·) ⁻¹' rollerHalfspace V (halfspaceSMul hact g p) : Set (Roller V)) =
      rollerHalfspace V p from Set.ext fun u ↦ by
        rw [Set.mem_preimage, rollerMulAction_smul, mem_rollerHalfspace_rollerSMul_iff]]

/-- If `μ` is a `Γ`-invariant probability measure on `Roller V`, then `measHalfspaces V μ` is
`Γ`-invariant and its halfspace intersection is a `Γ`-invariant interval. -/
theorem invariant_inter_measHalfspaces_of_smulInvariant {Γ : Type*} [Group Γ]
    {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (μ : Measure (Roller V)) [IsProbabilityMeasure μ]
    (hinv : let _ := rollerMulAction hact; SMulInvariantMeasure Γ (Roller V) μ) :
    (∀ (g : Γ) (p : HalfspaceIdx V),
      p ∈ measHalfspaces V μ → halfspaceSMul hact g p ∈ measHalfspaces V μ) ∧
      (∀ (g : Γ) (u : Roller V), u ∈ (⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p) →
        rollerSMul hact g u ∈ (⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p)) ∧
      IsRollerInterval (⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p) :=
  have hmeas := measHalfspaces_smul_invariant hact μ hinv
  ⟨hmeas, fun g u hu ↦ Set.mem_iInter₂.mpr fun p hp ↦ by
    rw [← show halfspaceSMul hact g (halfspaceSMul hact g⁻¹ p) = p by
        rw [← halfspaceSMul_mul, mul_inv_cancel, halfspaceSMul_one],
      mem_rollerHalfspace_rollerSMul_iff]; exact Set.mem_iInter₂.mp hu _ (hmeas g⁻¹ p hp),
    isRollerInterval_inter_measHalfspaces μ⟩

end ProbabilityMeasures

/-! ### Medians from triple-Dirac measures -/

section TripleDirac

/-- The normalized triple-Dirac probability measure `1/3 (δ_x + δ_y + δ_z)` on `Roller V`. -/
noncomputable def tripleDiracMeasure {V : Set (H → Bool)} (x y z : Roller V) :
    Measure (Roller V) :=
  ((1 : ℝ≥0∞) / 3) • (Measure.dirac x + Measure.dirac y + Measure.dirac z)
lemma tripleDiracMeasure_def {V : Set (H → Bool)} (x y z : Roller V) : tripleDiracMeasure x y z =
    ((1 : ℝ≥0∞) / 3) • (Measure.dirac x + Measure.dirac y + Measure.dirac z) := by rfl
@[simp, grind =] lemma tripleDiracMeasure_apply {V : Set (H → Bool)} (x y z : Roller V)
    {s : Set (Roller V)} (hs : MeasurableSet s) : tripleDiracMeasure x y z s =
      ((1 : ℝ≥0∞) / 3) * (s.indicator 1 x + s.indicator 1 y + s.indicator 1 z) := by
  simp [tripleDiracMeasure_def, Measure.dirac_apply' _ hs, mul_add]

private lemma inv_three_mul_three : (3 : ℝ≥0∞)⁻¹ * 3 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
private lemma inv_three_mul_six : (3 : ℝ≥0∞)⁻¹ * 6 = 2 := by
  rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ← mul_assoc, inv_three_mul_three, one_mul]
private lemma inv_two_mul_six : (2 : ℝ≥0∞)⁻¹ * 6 = 3 := by
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
private lemma inv_two_lt_inv_three_mul_two : (2 : ℝ≥0∞)⁻¹ < 3⁻¹ * 2 := by
  by_contra hle; have h6 := mul_le_mul (not_lt.mp hle) (le_refl (6 : ℝ≥0∞)) (by simp) (by simp)
  rw [mul_right_comm _ _ 6, inv_three_mul_six, inv_two_mul_six] at h6; norm_num at h6

private lemma indicator_one_rollerHalfspace {V : Set (H → Bool)} (u : Roller V)
    (p : HalfspaceIdx V) : (rollerHalfspace V p).indicator (1 : Roller V → ℝ≥0∞) u =
      if u p.1.1 = p.2 then 1 else 0 := by
  by_cases h : u p.1.1 = p.2 <;> simp [mem_rollerHalfspace_iff, h]

/-- `tripleDiracMeasure x y z` is a probability measure. -/
instance isProbabilityMeasure_tripleDiracMeasure {V : Set (H → Bool)} (x y z : Roller V) :
    IsProbabilityMeasure (tripleDiracMeasure x y z) where
  measure_univ := by
    rw [tripleDiracMeasure_apply x y z MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, one_div]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, inv_three_mul_three]

/-- No halfspace has `tripleDiracMeasure x y z`-measure equal to `1/2`. -/
theorem notMem_halfMeasHalfspaces_tripleDirac {V : Set (H → Bool)} (x y z : Roller V)
    (p : HalfspaceIdx V) : p ∉ halfMeasHalfspaces V (tripleDiracMeasure x y z) := by
  rw [mem_halfMeasHalfspaces_iff, tripleDiracMeasure_apply x y z
    (measurableSet_rollerHalfspace V p)]
  intro heq; have h6 := congrArg (· * 6) heq; simp only [one_div] at h6
  rw [mul_right_comm _ _ 6, inv_three_mul_six, inv_two_mul_six] at h6
  by_cases hx : x ∈ rollerHalfspace V p <;> by_cases hy : y ∈ rollerHalfspace V p <;>
    by_cases hz : z ∈ rollerHalfspace V p <;> simp only [Set.indicator_of_mem,
      Set.indicator_of_notMem, hx, hy, hz, Pi.one_apply, not_false_eq_true, add_zero,
      zero_add] at h6 <;> norm_num at h6

private lemma bool_median3_iff_half_lt (a b c d : Bool) : ((2 : ℝ≥0∞)⁻¹ < 3⁻¹ *
    ((if a = d then 1 else 0) + (if b = d then 1 else 0) + (if c = d then 1 else 0))) ↔
    Bool.median3 a b c = d := by
  rw [Bool.median3_def]; cases a <;> cases b <;> cases c <;> cases d <;> simp only
    [Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true, Bool.or_false,
    Bool.or_true, ite_true, ite_false, add_zero, zero_add, mul_zero, mul_one, iff_true,
    iff_false, not_lt] <;> first
    | (rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, inv_three_mul_three]
       exact ENNReal.inv_lt_one.mpr (by norm_num))
    | (rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]; exact inv_two_lt_inv_three_mul_two)
    | (rw [ENNReal.inv_le_inv]; norm_num) | exact zero_le

theorem mem_measHalfspaces_tripleDirac_iff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y z : Roller V) (p : HalfspaceIdx V) :
    p ∈ measHalfspaces V (tripleDiracMeasure x y z) ↔
      MedianAlgebra.median x y z ∈ rollerHalfspace V p := by
  rw [mem_measHalfspaces_iff, tripleDiracMeasure_apply x y z (measurableSet_rollerHalfspace V p),
    indicator_one_rollerHalfspace, indicator_one_rollerHalfspace, indicator_one_rollerHalfspace,
    mem_rollerHalfspace_iff, roller_median_apply, one_div, one_div]
  exact bool_median3_iff_half_lt (x p.1.1) (y p.1.1) (z p.1.1) p.2

/-- The halfspaces of `tripleDiracMeasure x y z`-measure above `1/2` intersect at the median of
`x, y, z`. -/
theorem inter_measHalfspaces_tripleDirac_eq_singleton {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y z : Roller V) :
    (⋂ p ∈ measHalfspaces V (tripleDiracMeasure x y z), rollerHalfspace V p) =
      {MedianAlgebra.median x y z} := by
  rw [show measHalfspaces V (tripleDiracMeasure x y z) =
      rollerHalfspacesOf (MedianAlgebra.median x y z) from Set.ext fun p ↦
    (mem_measHalfspaces_tripleDirac_iff x y z p).trans mem_rollerHalfspacesOf_iff.symm]
  exact iInter_rollerHalfspace_rollerHalfspacesOf (MedianAlgebra.median x y z)

theorem tripleDiracMeasure_comm_left {V : Set (H → Bool)} (x y z : Roller V) :
    tripleDiracMeasure x y z = tripleDiracMeasure y x z := by
  simp only [tripleDiracMeasure_def, add_comm (Measure.dirac x) (Measure.dirac y)]
theorem tripleDiracMeasure_comm_right {V : Set (H → Bool)} (x y z : Roller V) :
    tripleDiracMeasure x y z = tripleDiracMeasure x z y := by
  simp only [tripleDiracMeasure_def, add_right_comm (Measure.dirac x) (Measure.dirac y)]

/-- Symmetry of the median on `Roller V` deduced from `tripleDiracMeasure`. -/
theorem tripleDirac_median_comm {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y z : Roller V) : MedianAlgebra.median x y z = MedianAlgebra.median y x z ∧
      MedianAlgebra.median x y z = MedianAlgebra.median x z y :=
  ⟨Set.singleton_injective (by simp only [← inter_measHalfspaces_tripleDirac_eq_singleton,
    tripleDiracMeasure_comm_left]), Set.singleton_injective (by simp only
    [← inter_measHalfspaces_tripleDirac_eq_singleton, tripleDiracMeasure_comm_right])⟩

/-- Idempotence of the median on `Roller V` deduced from `tripleDiracMeasure`. -/
theorem tripleDirac_median_self_left {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : MedianAlgebra.median x x y = x := Set.singleton_injective <| by
  rw [← inter_measHalfspaces_tripleDirac_eq_singleton, show measHalfspaces V
      (tripleDiracMeasure x x y) = rollerHalfspacesOf x from Set.ext fun p ↦ by
    rw [mem_measHalfspaces_tripleDirac_iff, mem_rollerHalfspacesOf_iff, mem_rollerHalfspace_iff,
      mem_rollerHalfspace_iff, roller_median_apply, Bool.median3_self_left]]
  exact iInter_rollerHalfspace_rollerHalfspacesOf x

end TripleDirac

end Papers.arxiv_2403_16360
