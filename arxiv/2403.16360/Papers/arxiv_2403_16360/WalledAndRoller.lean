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

import Mathlib.Data.Set.Card
import Mathlib.Topology.Constructions

/-!
# Walled Spaces, Roller Compactification, Helly Property, and Examples

Combinatorial halfspace relations, Sageev's dual CAT(0) cube complex equivalence, finite and
infinite Helly properties in the Roller compactification, coordinate restriction maps, and the
counterexamples and product property for Fernós (*Le Conte de la Mesure sur les Complexes Cubiques
CAT(0)*, `arXiv:2403.16360v1`).

## Source correspondence

- `LeConte.tex`:
  - Section 2.1 (`LeConte.tex:192-222`): `cubeWallspace_isReducedBipartitionWallspace`,
    `sageevCubeSet_isCATZero`, `sageevCubeEquiv`.
  - Section 2.2 (`LeConte.tex:224-284`): `rollerHalfspacesOf_injective`, `RollerBoundary`,
    `restrictCubeSet`, `rollerRestrict`, `restrictedWallspace`, `sixVertTreeV`,
    `no_isometric_section_sixVertTree`, `rayWedgeV`, `rayWedgeOrigin`, `rayEnd`,
    `tendsto_rayEnd_zero`, `cubeProd`, `rollerProdEquiv`.
  - Section 2.3 (`LeConte.tex:286-312`): `AreTransverse`, `AreTransverseHyp`, `IsFacing`,
    `IsFacingTriple`.
  - Section 2.5 (`LeConte.tex:355-366`): `rollerHalfspace_inter_nonempty_iff`,
    `finite_helly_cubeHalfspace`, `infinite_helly_rollerHalfspace`.
-/

public section

open Set Topology
open scoped ENNReal

open PaperLib
open PaperLib.Wallspace

namespace Papers.arxiv_2403_16360

/-! ### Halfspace relations: transversality and facing -/

section HalfspaceRelations

variable {H : Type*}

/-- Two oriented halfspaces `p, q` of `V` are **transverse** if all four intersections of
`p, p*` with `q, q*` in `V` are nonempty. -/
def AreTransverse (V : Set (H → Bool)) (p q : HalfspaceIdx V) : Prop :=
  (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty ∧
    (cubeHalfspace V p ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty ∧
    (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V q).Nonempty ∧
    (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty

lemma areTransverse_def (V : Set (H → Bool)) (p q : HalfspaceIdx V) :
    AreTransverse V p q =
      ((cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty ∧
        (cubeHalfspace V p ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty ∧
        (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V q).Nonempty ∧
        (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty) := by
  rfl

@[simp, grind =] lemma areTransverse_iff {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    AreTransverse V p q ↔
      (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty ∧
        (cubeHalfspace V p ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty ∧
        (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V q).Nonempty ∧
        (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty := by
  exact Iff.rfl

theorem AreTransverse.symm {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : AreTransverse V q p :=
  ⟨Set.inter_comm _ _ ▸ h.1, Set.inter_comm _ _ ▸ h.2.2.1,
    Set.inter_comm _ _ ▸ h.2.1, Set.inter_comm _ _ ▸ h.2.2.2⟩

theorem AreTransverse.flip_left {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : AreTransverse V (halfspaceFlip p) q := by
  simp only [areTransverse_iff, halfspaceFlip_flip]; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

theorem AreTransverse.flip_right {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : AreTransverse V p (halfspaceFlip q) := by
  simp only [areTransverse_iff, halfspaceFlip_flip]; exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem AreTransverse.ne_fst {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : p.1 ≠ q.1 := by
  intro heq
  rcases h with ⟨⟨v₁, hv₁p, hv₁q⟩, ⟨v₂, hv₂p, hv₂q⟩, _⟩
  simp only [mem_cubeHalfspace_iff, halfspaceFlip_fst, halfspaceFlip_snd] at hv₁p hv₁q hv₂p hv₂q
  rw [← heq] at hv₁q hv₂q
  have h₁ : p.2 = q.2 := hv₁p.2.symm.trans hv₁q.2
  have h₂ : p.2 = !q.2 := hv₂p.2.symm.trans hv₂q.2
  cases hq : q.2 <;> rw [hq] at h₁ h₂ <;> exact absurd (h₁.symm.trans h₂) (by decide)

theorem AreTransverse.ne {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : p ≠ q := fun heq ↦ h.ne_fst (congrArg Prod.fst heq)

theorem AreTransverse.ne_flip {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : p ≠ halfspaceFlip q :=
  fun heq ↦ h.ne_fst (by simpa using congrArg Prod.fst heq)

/-- Two active hyperplanes `h₁, h₂` are **transverse** if all four quadrant intersections of
their associated halfspaces in `V` are nonempty. -/
def AreTransverseHyp (V : Set (H → Bool)) (h₁ h₂ : CubicalComplex.activeCoords V) : Prop :=
  ∀ b₁ b₂ : Bool, (cubeHalfspace V (h₁, b₁) ∩ cubeHalfspace V (h₂, b₂)).Nonempty

lemma areTransverseHyp_def (V : Set (H → Bool)) (h₁ h₂ : CubicalComplex.activeCoords V) :
    AreTransverseHyp V h₁ h₂ =
      ∀ b₁ b₂ : Bool, (cubeHalfspace V (h₁, b₁) ∩ cubeHalfspace V (h₂, b₂)).Nonempty := by rfl

@[simp, grind =] lemma areTransverseHyp_iff {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} :
    AreTransverseHyp V h₁ h₂ ↔
      ∀ b₁ b₂ : Bool, (cubeHalfspace V (h₁, b₁) ∩ cubeHalfspace V (h₂, b₂)).Nonempty := by
  exact Iff.rfl

theorem AreTransverseHyp.symm {V : Set (H → Bool)} {h₁ h₂ : CubicalComplex.activeCoords V}
    (h : AreTransverseHyp V h₁ h₂) : AreTransverseHyp V h₂ h₁ :=
  fun b₂ b₁ ↦ Set.inter_comm _ _ ▸ h b₁ b₂

theorem areTransverseHyp_iff_areTransverse {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} :
    AreTransverseHyp V h₁ h₂ ↔ AreTransverse V (h₁, false) (h₂, false) := by
  simp only [areTransverseHyp_iff, areTransverse_iff, halfspaceFlip_def, Bool.not_false]
  refine ⟨fun h ↦ ⟨h false false, h false true, h true false, h true true⟩, fun h b₁ b₂ ↦ ?_⟩
  cases b₁ <;> cases b₂; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem areTransverseHyp_ne {V : Set (H → Bool)} {h₁ h₂ : CubicalComplex.activeCoords V}
    (h : AreTransverseHyp V h₁ h₂) : h₁ ≠ h₂ :=
  (areTransverseHyp_iff_areTransverse.mp h).ne_fst

theorem AreTransverse.areTransverseHyp {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : AreTransverse V p q) : AreTransverseHyp V p.1 q.1 := by
  rcases p with ⟨h₁, bp⟩; rcases q with ⟨h₂, bq⟩; rcases h with ⟨hab, haB, hAb, hAB⟩
  intro b₁ b₂
  cases bp <;> cases bq <;> cases b₁ <;> cases b₂ <;>
    simp only [halfspaceFlip_def, Bool.not_false, Bool.not_true] at hab haB hAb hAB <;>
    first | exact hab | exact haB | exact hAb | exact hAB

/-- Two oriented halfspaces `p, q` are **facing** if `p ≠ q*` and `p* ∩ q* = ∅`. -/
def IsFacing (V : Set (H → Bool)) (p q : HalfspaceIdx V) : Prop :=
  p ≠ halfspaceFlip q ∧
    Disjoint (cubeHalfspace V (halfspaceFlip p)) (cubeHalfspace V (halfspaceFlip q))

lemma isFacing_def (V : Set (H → Bool)) (p q : HalfspaceIdx V) :
    IsFacing V p q =
      (p ≠ halfspaceFlip q ∧
        Disjoint (cubeHalfspace V (halfspaceFlip p)) (cubeHalfspace V (halfspaceFlip q))) := by
  rfl

@[simp, grind =] lemma isFacing_iff {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    IsFacing V p q ↔
      p ≠ halfspaceFlip q ∧
        Disjoint (cubeHalfspace V (halfspaceFlip p)) (cubeHalfspace V (halfspaceFlip q)) := by
  exact Iff.rfl

theorem IsFacing.symm {V : Set (H → Bool)} {p q : HalfspaceIdx V} (h : IsFacing V p q) :
    IsFacing V q p :=
  ⟨fun hqp ↦ h.1 (by simpa [halfspaceFlip_flip] using congrArg halfspaceFlip hqp.symm), h.2.symm⟩

theorem IsFacing.ne {V : Set (H → Bool)} {p q : HalfspaceIdx V} (h : IsFacing V p q) : p ≠ q := by
  rintro rfl
  obtain ⟨v, hv⟩ := cubeHalfspace_nonempty V (halfspaceFlip p)
  exact Set.disjoint_left.mp h.2 hv hv

theorem IsFacing.flip_subset {V : Set (H → Bool)} {p q : HalfspaceIdx V}
    (h : IsFacing V p q) : cubeHalfspace V (halfspaceFlip p) ⊆ cubeHalfspace V q := by
  intro v hv
  have hun : v ∈ cubeHalfspace V q ∪ cubeHalfspace V (halfspaceFlip q) := by
    rw [cubeHalfspace_union_flip]; exact cubeHalfspace_subset V _ hv
  exact hun.resolve_right (Set.disjoint_left.mp h.2 hv)

/-- A triple `(p, q, r)` of oriented halfspaces is a **facing triple** if the three halfspaces
are pairwise facing. -/
def IsFacingTriple (V : Set (H → Bool)) (p q r : HalfspaceIdx V) : Prop :=
  IsFacing V p q ∧ IsFacing V q r ∧ IsFacing V p r

lemma isFacingTriple_def (V : Set (H → Bool)) (p q r : HalfspaceIdx V) :
    IsFacingTriple V p q r = (IsFacing V p q ∧ IsFacing V q r ∧ IsFacing V p r) := by rfl

@[simp, grind =] lemma isFacingTriple_iff {V : Set (H → Bool)} {p q r : HalfspaceIdx V} :
    IsFacingTriple V p q r ↔ IsFacing V p q ∧ IsFacing V q r ∧ IsFacing V p r := by
  exact Iff.rfl

end HalfspaceRelations

/-! ### The Helly property in `V` and `Roller V` -/

section HellyProperty

variable {H : Type*}

theorem rollerHalfspace_inter_nonempty_iff {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    (rollerHalfspace V p ∩ rollerHalfspace V q).Nonempty ↔
      (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty := by
  constructor
  · rintro ⟨u, hup, huq⟩
    have hopen := (isClopen_rollerHalfspace V p).isOpen.inter (isClopen_rollerHalfspace V q).isOpen
    obtain ⟨v, hvp, hvq⟩ := denseRange_rollerIncl.exists_mem_open hopen ⟨u, hup, huq⟩
    exact ⟨v.1, rollerIncl_mem_rollerHalfspace_iff.mp hvp,
      rollerIncl_mem_rollerHalfspace_iff.mp hvq⟩
  · rintro ⟨v, hvp, hvq⟩
    exact ⟨rollerIncl ⟨v, cubeHalfspace_subset V p hvp⟩,
      rollerIncl_mem_rollerHalfspace_iff.mpr hvp, rollerIncl_mem_rollerHalfspace_iff.mpr hvq⟩

theorem rollerHalfspace_iInter_finset_nonempty_iff {V : Set (H → Bool)}
    {s : Finset (HalfspaceIdx V)} (hs : s.Nonempty) :
    (⋂ p ∈ s, rollerHalfspace V p).Nonempty ↔ (⋂ p ∈ s, cubeHalfspace V p).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    have hopen : IsOpen (⋂ p ∈ s, rollerHalfspace V p) :=
      isOpen_biInter_finset fun p _ ↦ (isClopen_rollerHalfspace V p).isOpen
    obtain ⟨v, hv⟩ := denseRange_rollerIncl.exists_mem_open hopen ⟨u, hu⟩
    rw [Set.mem_iInter₂] at hv
    exact ⟨v.1, Set.mem_iInter₂.mpr fun p hp ↦ rollerIncl_mem_rollerHalfspace_iff.mp (hv p hp)⟩
  · rintro ⟨v, hv⟩; obtain ⟨p₀, hp₀⟩ := hs; rw [Set.mem_iInter₂] at hv
    exact ⟨rollerIncl ⟨v, cubeHalfspace_subset V p₀ (hv p₀ hp₀)⟩,
      Set.mem_iInter₂.mpr fun p hp ↦ rollerIncl_mem_rollerHalfspace_iff.mpr (hv p hp)⟩

theorem finite_helly_cubeHalfspace {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    {s : Finset (HalfspaceIdx V)} (hs : s.Nonempty)
    (hpw : ∀ p ∈ s, ∀ q ∈ s, (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty) :
    (⋂ p ∈ s, cubeHalfspace V p).Nonempty := by
  let _ : IsMedianSubalgebra V :=
    ⟨fun _ _ _ hx hy hz ↦ CubicalComplex.IsMedianCubeSet.isMedianClosed hx hy hz⟩
  let C : HalfspaceIdx V → Set V := fun p ↦ {v : V | v.1 ∈ cubeHalfspace V p}
  have hconv : ∀ p ∈ s, MedianAlgebra.IsConvex (C p) := by
    intro p _; rw [MedianAlgebra.isConvex_iff]; intro x hx y hy z hz
    have hmed := congrArg (fun a : V ↦ a.1 p.1.1) (MedianAlgebra.mem_interval_iff.mp hz)
    rw [subtype_coe_median, pi_median_apply] at hmed
    rw [Set.mem_ofPred_eq, mem_cubeHalfspace_iff] at hx hy ⊢
    exact ⟨z.2, by rw [← hmed, hx.2, hy.2, MedianAlgebra.median_self_left]⟩
  have hpw' : ∀ p ∈ s, ∀ q ∈ s, (C p ∩ C q).Nonempty := fun p hp q hq ↦
    let ⟨v, hvp, hvq⟩ := hpw p hp q hq; ⟨⟨v, cubeHalfspace_subset V p hvp⟩, hvp, hvq⟩
  obtain ⟨v, hv⟩ := MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter hs hconv hpw'
  rw [Set.mem_iInter₂] at hv; exact ⟨v.1, Set.mem_iInter₂.mpr hv⟩

theorem infinite_helly_rollerHalfspace {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hpw : ∀ p ∈ S, ∀ q ∈ S, (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty) :
    (⋂ p ∈ S, rollerHalfspace V p).Nonempty := by
  classical
  have hclosed : ∀ p : S, IsClosed (rollerHalfspace V p.1) := fun p ↦
    (isClopen_rollerHalfspace V p.1).isClosed
  have hfip : ∀ t : Finset S, (⋂ p ∈ t, rollerHalfspace V p.1).Nonempty := by
    intro t; by_cases ht : t.Nonempty
    · have hpw_s : ∀ p ∈ t.image Subtype.val, ∀ q ∈ t.image Subtype.val,
          (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty := by
        intro p hp q hq
        obtain ⟨⟨p', hp'⟩, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨⟨q', hq'⟩, _, rfl⟩ := Finset.mem_image.mp hq
        exact hpw p' hp' q' hq'
      obtain ⟨v, hv⟩ := finite_helly_cubeHalfspace (ht.image Subtype.val) hpw_s
      obtain ⟨p₀, hp₀⟩ := ht
      have hvV := cubeHalfspace_subset V p₀.1
        (Set.mem_iInter₂.mp hv p₀.1 (Finset.mem_image_of_mem Subtype.val hp₀))
      exact ⟨rollerIncl ⟨v, hvV⟩, Set.mem_iInter₂.mpr fun p hp ↦
        rollerIncl_mem_rollerHalfspace_iff.mpr
          (Set.mem_iInter₂.mp hv p.1 (Finset.mem_image_of_mem Subtype.val hp))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨rollerIncl v, by simp⟩
  obtain ⟨u, hu⟩ := CompactSpace.iInter_nonempty hclosed hfip
  exact ⟨u, Set.mem_iInter₂.mpr fun p hp ↦ Set.mem_iInter.mp hu ⟨p, hp⟩⟩

theorem infinite_helly_rollerHalfspace' {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {S : Set (HalfspaceIdx V)}
    (hpw : ∀ p ∈ S, ∀ q ∈ S, (rollerHalfspace V p ∩ rollerHalfspace V q).Nonempty) :
    (⋂ p ∈ S, rollerHalfspace V p).Nonempty :=
  infinite_helly_rollerHalfspace fun p hp q hq ↦
    rollerHalfspace_inter_nonempty_iff.mp (hpw p hp q hq)

theorem areTransverse_iff_roller {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    AreTransverse V p q ↔
      (rollerHalfspace V p ∩ rollerHalfspace V q).Nonempty ∧
        (rollerHalfspace V p ∩ rollerHalfspace V (halfspaceFlip q)).Nonempty ∧
        (rollerHalfspace V (halfspaceFlip p) ∩ rollerHalfspace V q).Nonempty ∧
        (rollerHalfspace V (halfspaceFlip p) ∩ rollerHalfspace V (halfspaceFlip q)).Nonempty := by
  simp only [areTransverse_iff, rollerHalfspace_inter_nonempty_iff]

theorem isFacing_iff_roller {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    IsFacing V p q ↔
      p ≠ halfspaceFlip q ∧
        Disjoint (rollerHalfspace V (halfspaceFlip p)) (rollerHalfspace V (halfspaceFlip q)) := by
  simp only [isFacing_iff, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    rollerHalfspace_inter_nonempty_iff]

end HellyProperty

/-! ### Functoriality: walled spaces and CAT(0) cube complexes -/

section Functoriality

variable {H : Type*}

private lemma mem_cubeWallspace_halfspace_iff {V : Set (H → Bool)}
    {h : CubicalComplex.activeCoords V} {b : Bool} {v : V} :
    v ∈ IndexedWallspace.halfspace (cubeWallspace V) h b ↔ v.1 ∈ cubeHalfspace V (h, b) := by
  cases b <;>
    simp [Wallspace.IndexedWallspace.halfspace_false, Wallspace.IndexedWallspace.halfspace_true,
      cubeWallspace_wall, mem_cubeWall_left_iff, mem_cubeWall_right_iff, v.2]

private lemma cubeWallspace_halfspace_inter_nonempty_iff {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} {b₁ b₂ : Bool} :
    (IndexedWallspace.halfspace (cubeWallspace V) h₁ b₁ ∩
        IndexedWallspace.halfspace (cubeWallspace V) h₂ b₂).Nonempty ↔
      (cubeHalfspace V (h₁, b₁) ∩ cubeHalfspace V (h₂, b₂)).Nonempty :=
  ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ⟨v.1, mem_cubeWallspace_halfspace_iff.mp hv₁,
      mem_cubeWallspace_halfspace_iff.mp hv₂⟩,
   fun ⟨v, hv₁, hv₂⟩ ↦ ⟨⟨v, cubeHalfspace_subset V _ hv₁⟩,
      mem_cubeWallspace_halfspace_iff.mpr hv₁, mem_cubeWallspace_halfspace_iff.mpr hv₂⟩⟩

theorem cubeWallspace_isReducedBipartitionWallspace (V : Set (H → Bool))
    [CubicalComplex.IsMedianCubeSet V] :
    IndexedWallspace.IsReducedBipartitionWallspace (cubeWallspace V) := by
  rw [Wallspace.IndexedWallspace.isReducedBipartitionWallspace_iff,
    Wallspace.IndexedWallspace.isWallspace_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; rw [Wallspace.HalfspacePair.isWall_iff]; ext v
    simp only [cubeWallspace_wall, Set.mem_union, mem_cubeWall_left_iff, mem_cubeWall_right_iff,
      Set.mem_univ, iff_true]; cases v.1 h.1 <;> simp
  · intro x y
    have hsub : {i : CubicalComplex.activeCoords V |
        ((cubeWallspace V).wall i).SeparatesPoints x y} ⊆
        Subtype.val ⁻¹' CubicalComplex.diffSet x.1 y.1 := by
      intro i hi heq
      rcases Wallspace.HalfspacePair.separatesPoints_iff.mp hi with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp only [Wallspace.HalfspacePair.mem_openLeft_iff,
          Wallspace.HalfspacePair.mem_openRight_iff, cubeWallspace_wall,
          mem_cubeWall_right_iff, mem_cubeWall_left_iff] at hx hy <;>
        rw [heq] at hx <;> cases hy' : y.1 i.1
      exacts [hy hy', hx hy', hx hy', hy hy']
    exact ((CubicalComplex.IsMedianCubeSet.finite_diffSet x.2 y.2).preimage
      Subtype.val_injective.injOn).subset hsub
  · intro x
    have hemp : {i : CubicalComplex.activeCoords V |
        ((cubeWallspace V).wall i).BetwixtsPoint x} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Wallspace.HalfspacePair.betwixtsPoint_iff,
        cubeWallspace_wall, mem_cubeWall_left_iff, mem_cubeWall_right_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hF hT; exact Bool.false_ne_true (hF.symm.trans hT)
    exact hemp ▸ Set.finite_empty
  · intro h; refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro v hL hR
      simp only [cubeWallspace_wall, mem_cubeWall_left_iff, mem_cubeWall_right_iff] at hL hR
      exact Bool.false_ne_true (hL.symm.trans hR)
    · obtain ⟨v, hv⟩ := cubeHalfspace_nonempty V (h, false); rw [mem_cubeHalfspace_iff] at hv
      exact ⟨⟨v, hv.1⟩, by simpa [cubeWallspace_wall, mem_cubeWall_left_iff] using hv.2⟩
    · obtain ⟨v, hv⟩ := cubeHalfspace_nonempty V (h, true); rw [mem_cubeHalfspace_iff] at hv
      exact ⟨⟨v, hv.1⟩, by simpa [cubeWallspace_wall, mem_cubeWall_right_iff] using hv.2⟩
  · intro h₁ h₂ hpair; by_contra hne
    have hne_val : h₂.1 ≠ h₁.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    obtain ⟨u, hu⟩ := CubicalComplex.nonempty_carrier_of_mem_activeCoords h₁.2
    rw [CubicalComplex.mem_carrier_iff] at hu
    let u' := CubicalComplex.flipCoord u h₁.1
    have hu_same : u' h₂.1 = u h₂.1 := CubicalComplex.flipCoord_ne u hne_val
    have hu₁L : (⟨u, hu.1⟩ : V) ∈ (cubeWall V h₁).left := mem_cubeWall_left_iff.mpr hu.2.1
    have hu₁R : (⟨u', hu.2.2⟩ : V) ∈ (cubeWall V h₁).right := by
      simp [u', mem_cubeWall_right_iff, CubicalComplex.flipCoord_self, hu.2.1]
    simp only [cubeWallspace_wall] at hpair
    rcases hpair with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · have hu₂L : (⟨u, hu.1⟩ : V) ∈ (cubeWall V h₂).left := hLL ▸ hu₁L
      have hu₂R : (⟨u', hu.2.2⟩ : V) ∈ (cubeWall V h₂).right := hRR ▸ hu₁R
      rw [mem_cubeWall_left_iff] at hu₂L; rw [mem_cubeWall_right_iff] at hu₂R
      dsimp only at hu₂L hu₂R; exact Bool.false_ne_true (hu₂L.symm.trans (hu_same.symm.trans hu₂R))
    · have hu₂R : (⟨u, hu.1⟩ : V) ∈ (cubeWall V h₂).right := hLR ▸ hu₁L
      have hu₂L : (⟨u', hu.2.2⟩ : V) ∈ (cubeWall V h₂).left := hRL ▸ hu₁R
      rw [mem_cubeWall_right_iff] at hu₂R; rw [mem_cubeWall_left_iff] at hu₂L
      dsimp only at hu₂R hu₂L; exact Bool.false_ne_true (hu₂L.symm.trans (hu_same.trans hu₂R))

theorem sageevCubeSet_isCATZero {X ι : Type*} {W : Wallspace.IndexedWallspace X ι}
    (hW : IndexedWallspace.IsReducedBipartitionWallspace W) (x₀ : X) :
    let _ : CubicalComplex.IsMedianCubeSet (IndexedWallspace.sageevCubeSet W x₀) :=
      IndexedWallspace.isMedianCubeSet_sageevCubeSet hW x₀
    CubicalComplex.IsMedianCubeSet (IndexedWallspace.sageevCubeSet W x₀) ∧
      Nonempty (TauCeti.IsCATZeroSpace
        (CubicalComplex.MedianCubeSpace (IndexedWallspace.sageevCubeSet W x₀))) := by
  let _ : CubicalComplex.IsMedianCubeSet (IndexedWallspace.sageevCubeSet W x₀) :=
    IndexedWallspace.isMedianCubeSet_sageevCubeSet hW x₀
  exact ⟨‹_›, ⟨inferInstance⟩⟩

private lemma cubeWallspace_principalOrientation_apply {V : Set (H → Bool)} (v : V)
    (h : CubicalComplex.activeCoords V) :
    IndexedWallspace.principalOrientation (cubeWallspace V) v h = v.1 h.1 := by
  cases hv : v.1 h.1
  · simp [Wallspace.IndexedWallspace.principalOrientation_eq_false_iff, hv]
  · simp [Wallspace.IndexedWallspace.principalOrientation_eq_true_iff, hv]

private lemma cubeHalfspace_inj {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    {p q : HalfspaceIdx V} (heq : cubeHalfspace V p = cubeHalfspace V q) : p = q := by
  have heq' : IndexedWallspace.halfspace (cubeWallspace V) p.1 p.2 =
      IndexedWallspace.halfspace (cubeWallspace V) q.1 q.2 := by
    ext v; simpa only [mem_cubeWallspace_halfspace_iff] using Set.ext_iff.mp heq v.1
  have hij := (cubeWallspace_isReducedBipartitionWallspace V).halfspace_injective heq'
  exact Prod.ext hij.1 hij.2

private lemma consistent_flip_pair {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    {v₀ : V} {σ : CubicalComplex.activeCoords V → Bool}
    {s : Finset (CubicalComplex.activeCoords V)}
    (hs_mem : ∀ k, k ∈ s ↔
      k ∈ CubicalComplex.diffSet σ (IndexedWallspace.principalOrientation (cubeWallspace V) v₀))
    {h₀ : CubicalComplex.activeCoords V} (hh₀s : h₀ ∈ s)
    (hh₀min : ∀ k ∈ s, (let _ := Classical.propDecidable;
      (s.filter fun m ↦ cubeHalfspace V (m, σ m) ⊆ cubeHalfspace V (h₀, σ h₀)).card ≤
      (s.filter fun m ↦ cubeHalfspace V (m, σ m) ⊆ cubeHalfspace V (k, σ k)).card))
    {k : CubicalComplex.activeCoords V} (hne : k ≠ h₀) :
    (cubeHalfspace V (h₀, !σ h₀) ∩ cubeHalfspace V (k, σ k)).Nonempty := by
  classical
  by_contra hemp
  have hdisj : Disjoint (cubeHalfspace V (h₀, !σ h₀)) (cubeHalfspace V (k, σ k)) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
  have hsub : cubeHalfspace V (k, σ k) ⊆ cubeHalfspace V (h₀, σ h₀) := fun w hw ↦
    ((cubeHalfspace_union_flip V (h₀, σ h₀) ▸ cubeHalfspace_subset V _ hw)).resolve_right
      fun hnot ↦ by rw [halfspaceFlip_def] at hnot; exact Set.disjoint_left.mp hdisj hnot hw
  by_cases hkD : k ∈ CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)
  · have hsub_flt :
        (s.filter fun m ↦ cubeHalfspace V (m, σ m) ⊆ cubeHalfspace V (k, σ k)) ⊂
          (s.filter fun m ↦ cubeHalfspace V (m, σ m) ⊆ cubeHalfspace V (h₀, σ h₀)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨h₀, Finset.mem_filter.mpr ⟨hh₀s, Subset.rfl⟩, fun hmem ↦ hne ?_⟩
        exact (Prod.ext_iff.mp (cubeHalfspace_inj
          (Subset.antisymm (Finset.mem_filter.mp hmem).2 hsub))).1.symm
      · exact fun m hm ↦ let ⟨hms, hmsub⟩ := Finset.mem_filter.mp hm
          Finset.mem_filter.mpr ⟨hms, hmsub.trans hsub⟩
    exact Nat.not_lt_of_ge (hh₀min k ((hs_mem k).mpr hkD)) (Finset.card_lt_card hsub_flt)
  · have hv₀_eq : σ k = v₀.1 k.1 := by
      by_contra hneq; exact hkD (by
        simpa [CubicalComplex.mem_diffSet_iff, cubeWallspace_principalOrientation_apply] using hneq)
    have hdiff : σ h₀ ≠ v₀.1 h₀.1 := by
      simpa [CubicalComplex.mem_diffSet_iff, cubeWallspace_principalOrientation_apply]
        using (hs_mem h₀).mp hh₀s
    exact hdiff (mem_cubeHalfspace_iff.mp
      (hsub (mem_cubeHalfspace_iff.mpr ⟨v₀.2, hv₀_eq.symm⟩))).2.symm

private lemma exists_flip_consistent_of_diff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {v₀ : V} {σ : CubicalComplex.activeCoords V → Bool}
    (hcons : IndexedWallspace.IsConsistentOrientation (cubeWallspace V) σ)
    (hfin : (CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Finite)
    (hne : (CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Nonempty) :
    ∃ h₀ ∈ CubicalComplex.diffSet σ (IndexedWallspace.principalOrientation (cubeWallspace V) v₀),
      IndexedWallspace.IsConsistentOrientation (cubeWallspace V)
        (CubicalComplex.flipCoord σ h₀) := by
  classical
  let s := hfin.toFinset
  have hs_mem k : k ∈ s ↔
      k ∈ CubicalComplex.diffSet σ (IndexedWallspace.principalOrientation (cubeWallspace V) v₀) :=
    hfin.mem_toFinset
  obtain ⟨h₀, hh₀s, hh₀min⟩ := Finset.exists_min_image s
    (fun h ↦ (s.filter fun k ↦ cubeHalfspace V (k, σ k) ⊆ cubeHalfspace V (h, σ h)).card)
    (let ⟨h, hh⟩ := hne; ⟨h, (hs_mem h).mpr hh⟩)
  refine ⟨h₀, (hs_mem h₀).mp hh₀s, ?_⟩
  rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff] at hcons ⊢
  intro h₁ h₂; rw [cubeWallspace_halfspace_inter_nonempty_iff]
  by_cases h1 : h₁ = h₀ <;> by_cases h2 : h₂ = h₀
  · rw [h1, h2, CubicalComplex.flipCoord_self]; simpa using cubeHalfspace_nonempty V (h₀, !σ h₀)
  · rw [h1, CubicalComplex.flipCoord_self, CubicalComplex.flipCoord_ne σ h2]
    exact consistent_flip_pair hs_mem hh₀s (fun k hk ↦ hh₀min k hk) h2
  · rw [h2, CubicalComplex.flipCoord_self, CubicalComplex.flipCoord_ne σ h1, Set.inter_comm]
    exact consistent_flip_pair hs_mem hh₀s (fun k hk ↦ hh₀min k hk) h1
  · rw [CubicalComplex.flipCoord_ne σ h1, CubicalComplex.flipCoord_ne σ h2]
    exact cubeWallspace_halfspace_inter_nonempty_iff.mp (hcons h₁ h₂)

private lemma exists_flip_in_medianCubeSet_of_consistent {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {σ : CubicalComplex.activeCoords V → Bool}
    (hcons : IndexedWallspace.IsConsistentOrientation (cubeWallspace V) σ)
    {h₀ : CubicalComplex.activeCoords V} {v' : V} (hv'₀ : v'.1 h₀.1 = !σ h₀)
    (hv'_ne : ∀ h : CubicalComplex.activeCoords V, h ≠ h₀ → v'.1 h.1 = σ h) :
    CubicalComplex.flipCoord v'.1 h₀.1 ∈ V := by
  classical
  rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff] at hcons
  have hex : ∃ n : ℕ, ∃ w ∈ cubeHalfspace V (h₀, σ h₀),
      (CubicalComplex.diffSet w v'.1).ncard = n :=
    let ⟨w, hw⟩ := cubeHalfspace_nonempty V (h₀, σ h₀); ⟨_, w, hw, rfl⟩
  obtain ⟨w₀, hw₀, hcard₀⟩ := Nat.find_spec hex; rw [mem_cubeHalfspace_iff] at hw₀
  suffices h : w₀ = CubicalComplex.flipCoord v'.1 h₀.1 by rw [← h]; exact hw₀.1
  by_contra hneq
  have hdiff : ∃ k : H, k ≠ h₀.1 ∧ w₀ k ≠ v'.1 k := by
    by_contra hnot; apply hneq; ext k; by_cases hk : k = h₀.1
    · rw [hk, CubicalComplex.flipCoord_self, hv'₀, Bool.not_not]; exact hw₀.2
    · rw [CubicalComplex.flipCoord_ne _ hk]; by_contra hwk; exact hnot ⟨k, hk, hwk⟩
  obtain ⟨k, hk_ne, hk_diff⟩ := hdiff
  let h₁ : CubicalComplex.activeCoords V := ⟨k, w₀, hw₀.1, v'.1, v'.2, hk_diff⟩
  have hv'k : v'.1 k = σ h₁ := hv'_ne h₁ fun heq ↦ hk_ne (congrArg Subtype.val heq)
  obtain ⟨z, hz₀, hz₁⟩ := cubeWallspace_halfspace_inter_nonempty_iff.mp (hcons h₀ h₁)
  rw [mem_cubeHalfspace_iff] at hz₀ hz₁
  let m := Subcube.median w₀ v'.1 z
  have hm₀ : m h₀.1 = σ h₀ := by
    change Bool.median3 (w₀ h₀.1) (v'.1 h₀.1) (z h₀.1) = σ h₀
    rw [hw₀.2, hz₀.2, Bool.median3_self_mid]
  have hmk : m k = v'.1 k := by
    change Bool.median3 (w₀ k) (v'.1 k) (z k) = v'.1 k; rw [hv'k, hz₁.2, Bool.median3_self_right]
  have hm_sub : CubicalComplex.diffSet m v'.1 ⊆ CubicalComplex.diffSet w₀ v'.1 \ {k} := by
    intro j hj; rw [CubicalComplex.mem_diffSet_iff] at hj
    refine ⟨fun hwj ↦ hj ?_, fun hjk ↦ ?_⟩
    · change Bool.median3 (w₀ j) (v'.1 j) (z j) = v'.1 j; rw [hwj, Bool.median3_self_left]
    · rw [Set.mem_singleton_iff] at hjk; subst hjk; exact hj hmk
  have hm_fin := CubicalComplex.IsMedianCubeSet.finite_diffSet hw₀.1 v'.2
  have hm_lt : (CubicalComplex.diffSet m v'.1).ncard < Nat.find hex := by
    rw [← hcard₀]
    exact lt_of_le_of_lt (Set.ncard_le_ncard hm_sub (hm_fin.subset Set.sdiff_subset))
      (Set.ncard_sdiff_singleton_lt_of_mem hk_diff hm_fin)
  exact Nat.find_min hex hm_lt
    ⟨m, mem_cubeHalfspace_iff.mpr
      ⟨CubicalComplex.IsMedianCubeSet.isMedianClosed hw₀.1 v'.2 hz₀.1, hm₀⟩, rfl⟩

private lemma principalOrientation_bijective {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (v₀ : V) :
    Function.Bijective (fun v : V ↦
      (⟨IndexedWallspace.principalOrientation (cubeWallspace V) v,
        IndexedWallspace.principalOrientation_mem_sageevCubeSet
          (cubeWallspace_isReducedBipartitionWallspace V) v₀ v⟩ :
        IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀)) := by
  constructor
  · intro v₁ v₂ heq; ext k; by_cases hk : k ∈ CubicalComplex.activeCoords V
    · simpa only [cubeWallspace_principalOrientation_apply] using
        congrFun (congrArg Subtype.val heq) ⟨k, hk⟩
    · exact eq_on_inactive_of_mem_closure hk (subset_closure v₁.2) (subset_closure v₂.2)
  · rintro ⟨σ, hσ⟩
    rw [Wallspace.IndexedWallspace.mem_sageevCubeSet_iff] at hσ; rcases hσ with ⟨hcons, hfin⟩
    suffices hex : ∀ (n : ℕ) (τ : CubicalComplex.activeCoords V → Bool),
        IndexedWallspace.IsConsistentOrientation (cubeWallspace V) τ →
        (CubicalComplex.diffSet τ
          (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Finite →
        (CubicalComplex.diffSet τ
          (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).ncard = n →
        ∃ v : V, IndexedWallspace.principalOrientation (cubeWallspace V) v = τ by
      obtain ⟨v, hv⟩ := hex _ σ hcons hfin rfl; exact ⟨v, Subtype.ext hv⟩
    intro n; induction n with
    | zero =>
      intro τ _ hτfin hτ0
      have hemp := (Set.ncard_eq_zero hτfin).mp hτ0
      refine ⟨v₀, funext fun h ↦ ?_⟩; by_contra hne
      have hmem : h ∈ CubicalComplex.diffSet τ
          (IndexedWallspace.principalOrientation (cubeWallspace V) v₀) :=
        fun heq ↦ hne heq.symm
      rw [hemp] at hmem; exact hmem
    | succ k ih =>
      intro τ hτcons hτfin hτcard
      have hτne : (CubicalComplex.diffSet τ
          (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Nonempty := by
        rw [← Set.ncard_pos hτfin, hτcard]; exact Nat.succ_pos k
      obtain ⟨h₀, hh₀D, hcons'⟩ := exists_flip_consistent_of_diff hτcons hτfin hτne
      let τ' := CubicalComplex.flipCoord τ h₀
      have hD' : CubicalComplex.diffSet τ'
            (IndexedWallspace.principalOrientation (cubeWallspace V) v₀) =
          CubicalComplex.diffSet τ
            (IndexedWallspace.principalOrientation (cubeWallspace V) v₀) \ {h₀} := by
        ext h; simp only [τ', CubicalComplex.mem_diffSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hh : h = h₀
        · subst hh; rw [CubicalComplex.flipCoord_self]
          have hdiff0 : τ h ≠ IndexedWallspace.principalOrientation (cubeWallspace V) v₀ h := hh₀D
          have hflip : (!τ h) = IndexedWallspace.principalOrientation (cubeWallspace V) v₀ h := by
            cases h1 : τ h <;>
              cases h2 : IndexedWallspace.principalOrientation (cubeWallspace V) v₀ h <;>
              first | exact absurd (h1.trans h2.symm) hdiff0 | rfl
          simp [hflip]
        · rw [CubicalComplex.flipCoord_ne τ hh]; exact ⟨fun hne ↦ ⟨hne, hh⟩, fun hm ↦ hm.1⟩
      have hτ'card : (CubicalComplex.diffSet τ'
          (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).ncard = k := by
        rw [hD', Set.ncard_sdiff_singleton_of_mem hh₀D, hτcard, Nat.succ_sub_one]
      obtain ⟨v', hv'⟩ := ih τ' hcons' (hD' ▸ hτfin.subset Set.sdiff_subset) hτ'card
      have hv'₀ : v'.1 h₀.1 = !τ h₀ := by
        have h := congrFun hv' h₀; rw [cubeWallspace_principalOrientation_apply] at h
        simpa [τ', CubicalComplex.flipCoord_self] using h
      have hv'_ne : ∀ h : CubicalComplex.activeCoords V, h ≠ h₀ → v'.1 h.1 = τ h := by
        intro h hh; have h' := congrFun hv' h; rw [cubeWallspace_principalOrientation_apply] at h'
        simpa [τ', CubicalComplex.flipCoord_ne τ hh] using h'
      refine ⟨⟨CubicalComplex.flipCoord v'.1 h₀.1,
        exists_flip_in_medianCubeSet_of_consistent hτcons hv'₀ hv'_ne⟩, funext fun h ↦ ?_⟩
      rw [cubeWallspace_principalOrientation_apply]
      by_cases hh : h = h₀
      · subst hh; dsimp only; rw [CubicalComplex.flipCoord_self, hv'₀, Bool.not_not]
      · dsimp only; rw [CubicalComplex.flipCoord_ne _ fun heq ↦ hh (Subtype.ext heq)]
        exact hv'_ne h hh

/-- Canonical equivalence between Sageev's dual cube complex of `cubeWallspace V` and `V`
itself. -/
noncomputable def sageevCubeEquiv {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ : V) : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀ ≃ V :=
  (Equiv.ofBijective _ (principalOrientation_bijective v₀)).symm

@[simp] theorem sageevCubeEquiv_symm_apply {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ v : V) :
    ((sageevCubeEquiv v₀).symm v : CubicalComplex.activeCoords V → Bool) =
      IndexedWallspace.principalOrientation (cubeWallspace V) v := by rfl

theorem principalOrientation_sageevCubeEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (v₀ : V)
    (σ : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀) :
    IndexedWallspace.principalOrientation (cubeWallspace V) (sageevCubeEquiv v₀ σ) = σ.1 :=
  congrArg Subtype.val ((sageevCubeEquiv v₀).symm_apply_apply σ)

private lemma sageevCubeEquiv_apply_val {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ : V) (σ : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀)
    (h : CubicalComplex.activeCoords V) :
    (sageevCubeEquiv v₀ σ).1 h.1 = σ.1 h := by
  have heq := congrFun (principalOrientation_sageevCubeEquiv v₀ σ) h
  rwa [cubeWallspace_principalOrientation_apply] at heq

theorem ncard_diffSet_sageevCubeEquiv {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ : V) (σ₁ σ₂ : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀) :
    (CubicalComplex.diffSet (sageevCubeEquiv v₀ σ₁).1 (sageevCubeEquiv v₀ σ₂).1).ncard =
      (CubicalComplex.diffSet σ₁.1 σ₂.1).ncard := by
  let v₁ := sageevCubeEquiv v₀ σ₁; let v₂ := sageevCubeEquiv v₀ σ₂
  have himg : Subtype.val '' CubicalComplex.diffSet σ₁.1 σ₂.1 =
      CubicalComplex.diffSet v₁.1 v₂.1 := by
    ext k; simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff, Subtype.exists]
    constructor
    · rintro ⟨k, hk, hne, rfl⟩
      rwa [← sageevCubeEquiv_apply_val v₀ σ₁ ⟨k, hk⟩, ← sageevCubeEquiv_apply_val v₀ σ₂ ⟨k, hk⟩]
        at hne
    · intro hne; have hk : k ∈ CubicalComplex.activeCoords V := ⟨v₁.1, v₁.2, v₂.1, v₂.2, hne⟩
      refine ⟨k, hk, ?_, rfl⟩
      rwa [sageevCubeEquiv_apply_val v₀ σ₁ ⟨k, hk⟩, sageevCubeEquiv_apply_val v₀ σ₂ ⟨k, hk⟩]
        at hne
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem sageevCubeEquiv_median {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] (v₀ : V)
    (σ₁ σ₂ σ₃ : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀) :
    (sageevCubeEquiv v₀
      ⟨Subcube.median σ₁.1 σ₂.1 σ₃.1,
        (IndexedWallspace.isMedianCubeSet_sageevCubeSet
          (cubeWallspace_isReducedBipartitionWallspace V) v₀).isMedianClosed
          σ₁.2 σ₂.2 σ₃.2⟩).1 =
      Subcube.median (sageevCubeEquiv v₀ σ₁).1 (sageevCubeEquiv v₀ σ₂).1
        (sageevCubeEquiv v₀ σ₃).1 := by
  let m : V := ⟨Subcube.median (sageevCubeEquiv v₀ σ₁).1 (sageevCubeEquiv v₀ σ₂).1
      (sageevCubeEquiv v₀ σ₃).1,
    CubicalComplex.IsMedianCubeSet.isMedianClosed (sageevCubeEquiv v₀ σ₁).2
      (sageevCubeEquiv v₀ σ₂).2 (sageevCubeEquiv v₀ σ₃).2⟩
  have hm : (sageevCubeEquiv v₀).symm m =
      ⟨Subcube.median σ₁.1 σ₂.1 σ₃.1,
        (IndexedWallspace.isMedianCubeSet_sageevCubeSet
          (cubeWallspace_isReducedBipartitionWallspace V) v₀).isMedianClosed
          σ₁.2 σ₂.2 σ₃.2⟩ := by
    ext h; change IndexedWallspace.principalOrientation (cubeWallspace V) m h = _
    rw [cubeWallspace_principalOrientation_apply]; simp only [m, Subcube.median_apply]
    rw [sageevCubeEquiv_apply_val, sageevCubeEquiv_apply_val, sageevCubeEquiv_apply_val]
  simpa using congrArg (fun x ↦ (sageevCubeEquiv v₀ x).1) hm.symm

end Functoriality

/-! ### Roller compactification properties, boundary, and restriction -/

section RollerRestriction

variable {H : Type*}

theorem rollerHalfspacesOf_injective {V : Set (H → Bool)} :
    Function.Injective (rollerHalfspacesOf (V := V)) := by
  intro u v huv; ext k
  by_cases hk : k ∈ CubicalComplex.activeCoords V
  · have hpu : (⟨k, hk⟩, u k) ∈ rollerHalfspacesOf u :=
      mem_rollerHalfspacesOf_iff.mpr (mem_rollerHalfspace_iff.mpr rfl)
    rw [huv, mem_rollerHalfspacesOf_iff, mem_rollerHalfspace_iff] at hpu; exact hpu.symm
  · exact eq_on_inactive_of_mem_closure hk u.mem_closure' v.mem_closure'

/-- The **Roller boundary** $\partial \overline{X} = \overline{X} \setminus X$. -/
def RollerBoundary (V : Set (H → Bool)) : Set (Roller V) := (Set.range (rollerIncl (V := V)))ᶜ

lemma rollerBoundary_def (V : Set (H → Bool)) :
    RollerBoundary V = (Set.range (rollerIncl (V := V)))ᶜ := by rfl

@[simp, grind =] lemma mem_rollerBoundary_iff {V : Set (H → Bool)} {u : Roller V} :
    u ∈ RollerBoundary V ↔ u ∉ Set.range (rollerIncl (V := V)) := by exact Iff.rfl

/-- Restriction of a cube set `V ⊆ (H → Bool)` to a coordinate subset `K ⊆ H`. -/
def restrictCubeSet (V : Set (H → Bool)) (K : Set H) : Set (K → Bool) :=
  (fun v (k : K) ↦ v k.1) '' V

lemma restrictCubeSet_def (V : Set (H → Bool)) (K : Set H) :
    restrictCubeSet V K = (fun v (k : K) ↦ v k.1) '' V := by rfl

@[simp, grind =] lemma mem_restrictCubeSet_iff {V : Set (H → Bool)} {K : Set H} {w : K → Bool} :
    w ∈ restrictCubeSet V K ↔ ∃ v ∈ V, (fun k : K ↦ v k.1) = w := by exact Iff.rfl

private lemma exists_flip_mem_restrictCubeSet {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {K : Set H} :
    ∀ (n : ℕ) ⦃u v : H → Bool⦄, u ∈ V → v ∈ V → (CubicalComplex.diffSet u v).ncard = n →
      (fun k : K ↦ u k.1) ≠ (fun k : K ↦ v k.1) →
      ∃ k : K, u k.1 ≠ v k.1 ∧
        CubicalComplex.flipCoord (fun k : K ↦ u k.1) k ∈ restrictCubeSet V K := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hu hv hcard hne
    obtain ⟨h, hhne, hflip⟩ :=
      CubicalComplex.IsMedianCubeSet.exists_flip_mem hu hv fun heq ↦ hne (heq ▸ rfl)
    by_cases hK : h ∈ K
    · refine ⟨⟨h, hK⟩, hhne, CubicalComplex.flipCoord u h, hflip, ?_⟩
      ext k; by_cases hk : k = ⟨h, hK⟩
      · subst hk; simp [CubicalComplex.flipCoord_self]
      · simp [CubicalComplex.flipCoord_ne _ hk,
          CubicalComplex.flipCoord_ne _ (fun heq ↦ hk (Subtype.ext heq))]
    · have hu'_eq : (fun k : K ↦ CubicalComplex.flipCoord u h k.1) = fun k : K ↦ u k.1 := by
        ext k; exact CubicalComplex.flipCoord_ne u fun heq ↦ hK (heq ▸ k.2)
      have hlt : (CubicalComplex.diffSet (CubicalComplex.flipCoord u h) v).ncard < n := by
        rw [← hcard, CubicalComplex.diffSet_flipCoord_of_mem hhne]
        exact Set.ncard_sdiff_singleton_lt_of_mem hhne
          (CubicalComplex.IsMedianCubeSet.finite_diffSet hu hv)
      obtain ⟨k, hkne, hkflip⟩ := ih _ hlt hflip hv rfl (by rwa [hu'_eq])
      exact ⟨k, by rwa [CubicalComplex.flipCoord_ne u (by rintro rfl; exact hK k.2)] at hkne,
        hu'_eq ▸ hkflip⟩

theorem isMedianCubeSet_restrictCubeSet (V : Set (H → Bool)) (K : Set H)
    [CubicalComplex.IsMedianCubeSet V] :
    CubicalComplex.IsMedianCubeSet (restrictCubeSet V K) where
  isMedianClosed := by
    rintro _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨Subcube.median u v w, CubicalComplex.IsMedianCubeSet.isMedianClosed hu hv hw, rfl⟩
  finite_diffSet := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ((CubicalComplex.IsMedianCubeSet.finite_diffSet hu hv).preimage
      Subtype.val_injective.injOn).subset fun k hk ↦ hk
  exists_flip_mem := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne
    exact exists_flip_mem_restrictCubeSet _ hu hv rfl hne

theorem activeCoords_restrictCubeSet (V : Set (H → Bool)) (K : Set H) (k : K) :
    k ∈ CubicalComplex.activeCoords (restrictCubeSet V K) ↔
      k.1 ∈ CubicalComplex.activeCoords V :=
  ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hne⟩ ↦ ⟨u, hu, v, hv, hne⟩,
   fun ⟨u, hu, v, hv, hne⟩ ↦ ⟨fun j ↦ u j.1, ⟨u, hu, rfl⟩, fun j ↦ v j.1, ⟨v, hv, rfl⟩, hne⟩⟩

/-- Canonical restriction map `Roller V → Roller (restrictCubeSet V K)`. -/
def rollerRestrict (V : Set (H → Bool)) (K : Set H) (u : Roller V) :
    Roller (restrictCubeSet V K) where
  toFun := fun k ↦ u k.1
  mem_closure' :=
    (image_closure_subset_closure_image (continuous_pi fun k ↦ continuous_apply k.1))
      ⟨u.1, u.mem_closure', rfl⟩

lemma rollerRestrict_def (V : Set (H → Bool)) (K : Set H) (u : Roller V) :
    (rollerRestrict V K u : K → Bool) = fun k ↦ u k.1 := by rfl

@[simp, grind =] lemma rollerRestrict_apply {V : Set (H → Bool)} {K : Set H} (u : Roller V)
    (k : K) : rollerRestrict V K u k = u k.1 := by rfl

theorem rollerRestrict_rollerIncl (V : Set (H → Bool)) (K : Set H) (v : V) :
    rollerRestrict V K (rollerIncl v) =
      rollerIncl ⟨fun k ↦ v.1 k.1, mem_restrictCubeSet_iff.mpr ⟨v.1, v.2, rfl⟩⟩ := by
  ext k; rw [rollerRestrict_apply, rollerIncl_apply, rollerIncl_apply]

theorem continuous_rollerRestrict (V : Set (H → Bool)) (K : Set H) :
    Continuous (rollerRestrict V K) := by
  rw [isInducing_rollerToFun.continuous_iff]
  exact continuous_pi fun k ↦ (continuous_apply k.1).comp isInducing_rollerToFun.continuous

theorem rollerRestrict_surjective (V : Set (H → Bool)) (K : Set H) :
    Function.Surjective (rollerRestrict V K) := by
  rw [← Set.range_eq_univ]
  have hclosed := (isCompact_range (continuous_rollerRestrict V K)).isClosed
  have hsub : Set.range (rollerIncl (V := restrictCubeSet V K)) ⊆
      Set.range (rollerRestrict V K) := by
    rintro _ ⟨⟨_, hw⟩, rfl⟩; obtain ⟨v, hv, rfl⟩ := mem_restrictCubeSet_iff.mp hw
    exact ⟨rollerIncl ⟨v, hv⟩, by rw [rollerRestrict_rollerIncl]⟩
  have hcl : Set.univ ⊆ Set.range (rollerRestrict V K) := by
    rw [← denseRange_rollerIncl.closure_range (f := rollerIncl (V := restrictCubeSet V K)),
      ← hclosed.closure_eq]; exact closure_mono hsub
  exact Set.eq_univ_of_univ_subset hcl

theorem rollerRestrict_median {V : Set (H → Bool)} (K : Set H)
    [CubicalComplex.IsMedianCubeSet V] (x y z : Roller V) :
    let _ : CubicalComplex.IsMedianCubeSet (restrictCubeSet V K) :=
      isMedianCubeSet_restrictCubeSet V K
    rollerRestrict V K (MedianAlgebra.median x y z) =
      MedianAlgebra.median (rollerRestrict V K x) (rollerRestrict V K y)
        (rollerRestrict V K z) := by
  let _ : CubicalComplex.IsMedianCubeSet (restrictCubeSet V K) :=
    isMedianCubeSet_restrictCubeSet V K
  ext k; simp [roller_median_apply]

theorem rollerDist_rollerRestrict_le {V : Set (H → Bool)} (K : Set H) (u v : Roller V) :
    rollerDist (rollerRestrict V K u) (rollerRestrict V K v) ≤ rollerDist u v := by
  let f : CubicalComplex.activeCoords (restrictCubeSet V K) → CubicalComplex.activeCoords V :=
    fun k ↦ ⟨k.1.1, (activeCoords_restrictCubeSet V K k.1).mp k.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) h))
  rw [rollerDist_def, rollerDist_def, ← hf.encard_image]
  exact Set.encard_mono fun _ ⟨k, hk, hne⟩ ↦ hne ▸ hk

theorem halfspaceExtendedDist_inter_le {V : Set (H → Bool)} (S T 𝔓' : Set (HalfspaceIdx V)) :
    halfspaceExtendedDist (S ∩ 𝔓') (T ∩ 𝔓') ≤ halfspaceExtendedDist S T := by
  have hsub : symmDiff (S ∩ 𝔓') (T ∩ 𝔓') ⊆ symmDiff S T := by
    rintro p (⟨⟨hpS, hp𝔓⟩, hnot⟩ | ⟨⟨hpT, hp𝔓⟩, hnot⟩)
    · exact Or.inl ⟨hpS, fun hpT ↦ hnot ⟨hpT, hp𝔓⟩⟩
    · exact Or.inr ⟨hpT, fun hpS ↦ hnot ⟨hpS, hp𝔓⟩⟩
  rw [halfspaceExtendedDist_def, halfspaceExtendedDist_def]
  have hcard := Set.encard_mono hsub; gcongr

/-- Embedding of halfspaces of `restrictCubeSet V K` into `HalfspaceIdx V`. -/
def restrictHalfspaceEmb (V : Set (H → Bool)) (K : Set H) :
    HalfspaceIdx (restrictCubeSet V K) → HalfspaceIdx V :=
  fun q ↦ (⟨q.1.1.1, (activeCoords_restrictCubeSet V K q.1.1).mp q.1.2⟩, q.2)

lemma restrictHalfspaceEmb_def (V : Set (H → Bool)) (K : Set H)
    (q : HalfspaceIdx (restrictCubeSet V K)) : restrictHalfspaceEmb V K q =
      (⟨q.1.1.1, (activeCoords_restrictCubeSet V K q.1.1).mp q.1.2⟩, q.2) := by rfl

@[simp, grind =] lemma restrictHalfspaceEmb_fst {V : Set (H → Bool)} {K : Set H}
    (q : HalfspaceIdx (restrictCubeSet V K)) : (restrictHalfspaceEmb V K q).1.1 = q.1.1.1 := by
  rfl

@[simp, grind =] lemma restrictHalfspaceEmb_snd {V : Set (H → Bool)} {K : Set H}
    (q : HalfspaceIdx (restrictCubeSet V K)) : (restrictHalfspaceEmb V K q).2 = q.2 := by rfl

theorem restrictHalfspaceEmb_injective (V : Set (H → Bool)) (K : Set H) :
    Function.Injective (restrictHalfspaceEmb V K) := fun _ _ h ↦
  Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun p : HalfspaceIdx V ↦ p.1.1) h)))
    (by simpa using congrArg Prod.snd h)

theorem mem_rollerHalfspacesOf_rollerRestrict_iff {V : Set (H → Bool)} {K : Set H}
    (u : Roller V) (q : HalfspaceIdx (restrictCubeSet V K)) :
    q ∈ rollerHalfspacesOf (rollerRestrict V K u) ↔
      restrictHalfspaceEmb V K q ∈ rollerHalfspacesOf u := by
  simp [mem_rollerHalfspacesOf_iff, mem_rollerHalfspace_iff]

theorem image_rollerHalfspacesOf_rollerRestrict {V : Set (H → Bool)}
    (𝔓' : Set (HalfspaceIdx V)) (h𝔓' : ∀ p ∈ 𝔓', halfspaceFlip p ∈ 𝔓') (u : Roller V) :
    restrictHalfspaceEmb V {h : H | ∃ p ∈ 𝔓', p.1.1 = h} ''
        rollerHalfspacesOf (rollerRestrict V {h : H | ∃ p ∈ 𝔓', p.1.1 = h} u) =
      rollerHalfspacesOf u ∩ 𝔓' := by
  let K : Set H := {h : H | ∃ p ∈ 𝔓', p.1.1 = h}
  ext p; simp only [Set.mem_image, Set.mem_inter_iff, mem_rollerHalfspacesOf_rollerRestrict_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩; refine ⟨hq, ?_⟩
    obtain ⟨r, hr, hrK⟩ := q.1.1.2
    have hr_fst : r.1 = (restrictHalfspaceEmb V K q).1 := Subtype.ext hrK
    by_cases hrb : r.2 = (restrictHalfspaceEmb V K q).2
    · exact (Prod.ext hr_fst hrb : r = restrictHalfspaceEmb V K q) ▸ hr
    · have hflip : halfspaceFlip r = restrictHalfspaceEmb V K q := by
        ext
        · rw [halfspaceFlip_fst]; exact congrArg Subtype.val hr_fst
        · cases hr2 : r.2 <;> cases hq2 : (restrictHalfspaceEmb V K q).2 <;>
            simp_all [halfspaceFlip_def]
      exact hflip ▸ h𝔓' r hr
  · rintro ⟨hpu, hp𝔓⟩
    have hpK : p.1.1 ∈ K := ⟨p, hp𝔓, rfl⟩
    have hp_act : (⟨p.1.1, hpK⟩ : K) ∈ CubicalComplex.activeCoords (restrictCubeSet V K) :=
      (activeCoords_restrictCubeSet V K ⟨p.1.1, hpK⟩).mpr p.1.2
    exact ⟨(⟨⟨p.1.1, hpK⟩, hp_act⟩, p.2), by simpa [restrictHalfspaceEmb] using hpu, by ext <;> rfl⟩

theorem halfspaceExtendedDist_inter_rollerHalfspacesOf {V : Set (H → Bool)}
    (𝔓' : Set (HalfspaceIdx V)) (h𝔓' : ∀ p ∈ 𝔓', halfspaceFlip p ∈ 𝔓') (u v : Roller V) :
    halfspaceExtendedDist (rollerHalfspacesOf u ∩ 𝔓') (rollerHalfspacesOf v ∩ 𝔓') =
      (rollerDist (rollerRestrict V {h : H | ∃ p ∈ 𝔓', p.1.1 = h} u)
        (rollerRestrict V {h : H | ∃ p ∈ 𝔓', p.1.1 = h} v) : ℝ≥0∞) := by
  let K : Set H := {h : H | ∃ p ∈ 𝔓', p.1.1 = h}
  rw [← image_rollerHalfspacesOf_rollerRestrict 𝔓' h𝔓' u,
    ← image_rollerHalfspacesOf_rollerRestrict 𝔓' h𝔓' v,
    ← halfspaceExtendedDist_rollerHalfspacesOf (rollerRestrict V K u) (rollerRestrict V K v)]
  have hinj := restrictHalfspaceEmb_injective V K
  have himg : restrictHalfspaceEmb V K ''
      symmDiff (rollerHalfspacesOf (rollerRestrict V K u))
        (rollerHalfspacesOf (rollerRestrict V K v)) =
      symmDiff (restrictHalfspaceEmb V K '' rollerHalfspacesOf (rollerRestrict V K u))
        (restrictHalfspaceEmb V K '' rollerHalfspacesOf (rollerRestrict V K v)) := by
    ext p; constructor
    · rintro ⟨q, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
      · exact Or.inl ⟨⟨q, h1, rfl⟩, fun ⟨q', hq', heq⟩ ↦ h2 ((hinj heq) ▸ hq')⟩
      · exact Or.inr ⟨⟨q, h1, rfl⟩, fun ⟨q', hq', heq⟩ ↦ h2 ((hinj heq) ▸ hq')⟩
    · rintro (⟨⟨q, h1, rfl⟩, h2⟩ | ⟨⟨q, h1, rfl⟩, h2⟩)
      · exact ⟨q, Or.inl ⟨h1, fun hq ↦ h2 ⟨q, hq, rfl⟩⟩, rfl⟩
      · exact ⟨q, Or.inr ⟨h1, fun hq ↦ h2 ⟨q, hq, rfl⟩⟩, rfl⟩
  rw [halfspaceExtendedDist_def, halfspaceExtendedDist_def, ← himg, hinj.encard_image]

/-- Restricted wallspace of `V` retaining a subset `K' ⊆ activeCoords V` of hyperplanes. -/
def restrictedWallspace (V : Set (H → Bool)) (K' : Set (CubicalComplex.activeCoords V)) :
    Wallspace.IndexedWallspace V K' where wall h := cubeWall V h.1

lemma restrictedWallspace_def (V : Set (H → Bool)) (K' : Set (CubicalComplex.activeCoords V)) :
    restrictedWallspace V K' = ⟨fun h ↦ cubeWall V h.1⟩ := by rfl

@[simp, grind =] lemma restrictedWallspace_wall (V : Set (H → Bool))
    (K' : Set (CubicalComplex.activeCoords V)) (h : K') :
    (restrictedWallspace V K').wall h = cubeWall V h.1 := by rfl

theorem restrictedWallspace_isReducedBipartitionWallspace (V : Set (H → Bool))
    [CubicalComplex.IsMedianCubeSet V] (K' : Set (CubicalComplex.activeCoords V)) :
    IndexedWallspace.IsReducedBipartitionWallspace (restrictedWallspace V K') := by
  have hW := cubeWallspace_isReducedBipartitionWallspace V
  rw [Wallspace.IndexedWallspace.isReducedBipartitionWallspace_iff,
    Wallspace.IndexedWallspace.isWallspace_iff] at hW ⊢
  rcases hW with ⟨⟨hwall, hsep, hbet⟩, hpart, hred⟩
  refine ⟨⟨fun h ↦ by simpa using hwall h.1, fun x y ↦ ?_, fun x ↦ ?_⟩,
    fun h ↦ by simpa using hpart h.1, fun h₁ h₂ hp ↦ Subtype.ext (hred (by simpa using hp))⟩
  · have hsep' := hsep x y; simp only [cubeWallspace_wall] at hsep'
    rw [Set.Finite]; exact hsep'.preimage fun a _ b _ hab ↦ Subtype.ext hab
  · have hbet' := hbet x; simp only [cubeWallspace_wall] at hbet'
    exact hbet'.preimage fun a _ b _ hab ↦ Subtype.ext hab

private lemma mem_restrictedWallspace_halfspace_iff {V : Set (H → Bool)}
    {K' : Set (CubicalComplex.activeCoords V)} {h : K'} {b : Bool} {v : V} :
    v ∈ IndexedWallspace.halfspace (restrictedWallspace V K') h b ↔ v.1 h.1.1 = b := by
  cases b
  · rw [Wallspace.IndexedWallspace.halfspace_false, restrictedWallspace_wall, mem_cubeWall_left_iff]
  · rw [Wallspace.IndexedWallspace.halfspace_true, restrictedWallspace_wall, mem_cubeWall_right_iff]

private lemma restrictedWallspace_principalOrientation_apply {V : Set (H → Bool)}
    {K' : Set (CubicalComplex.activeCoords V)} (v : V) (h : K') :
    IndexedWallspace.principalOrientation (restrictedWallspace V K') v h = v.1 h.1.1 := by
  cases hv : v.1 h.1.1
  · simp [Wallspace.IndexedWallspace.principalOrientation_eq_false_iff,
      restrictedWallspace_wall, hv]
  · simp [Wallspace.IndexedWallspace.principalOrientation_eq_true_iff,
      restrictedWallspace_wall, hv]

/-- Equivalence between Sageev's dual cube complex of `restrictedWallspace V K'` and the
restricted cube set `restrictCubeSet V (Subtype.val '' K')`. -/
noncomputable def restrictedWallspace_sageevCubeEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (K' : Set (CubicalComplex.activeCoords V)) (v₀ : V) :
    IndexedWallspace.sageevCubeSet (restrictedWallspace V K') v₀ ≃
      restrictCubeSet V (Subtype.val '' K') := by
  let K := Subtype.val '' K'
  let _ : CubicalComplex.IsMedianCubeSet (restrictCubeSet V K) :=
    isMedianCubeSet_restrictCubeSet V K
  let w₀ : restrictCubeSet V K :=
    ⟨fun k ↦ v₀.1 k.1, mem_restrictCubeSet_iff.mpr ⟨v₀.1, v₀.2, rfl⟩⟩
  let eK : K' ≃ CubicalComplex.activeCoords (restrictCubeSet V K) :=
    { toFun := fun h ↦ ⟨⟨h.1.1, ⟨h.1, h.2, rfl⟩⟩, (activeCoords_restrictCubeSet V K _).mpr h.1.2⟩
      invFun := fun k ↦ ⟨⟨k.1.1, (activeCoords_restrictCubeSet V K k.1).mp k.2⟩,
        let ⟨h, hh, hval⟩ := k.1.2; (Subtype.ext hval : h = ⟨k.1.1, _⟩) ▸ hh⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have heK_val (h : K') : (eK h).1.1 = h.1.1 := rfl
  have heKs_val (k : CubicalComplex.activeCoords (restrictCubeSet V K)) :
      (eK.symm k).1.1 = k.1.1 := rfl
  have hset : (IndexedWallspace.sageevCubeSet (restrictedWallspace V K') v₀) ≃
      (IndexedWallspace.sageevCubeSet (cubeWallspace (restrictCubeSet V K)) w₀) :=
    { toFun := fun x ↦
        ⟨x.1 ∘ eK.symm, (Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mpr ⟨by
          rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff]; intro k₁ k₂
          have hcx := ((Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mp x.2).1
          rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff] at hcx
          obtain ⟨v, hv₁, hv₂⟩ := hcx (eK.symm k₁) (eK.symm k₂)
          rw [mem_restrictedWallspace_halfspace_iff, heKs_val] at hv₁ hv₂
          refine ⟨⟨fun k ↦ v.1 k.1, mem_restrictCubeSet_iff.mpr ⟨v.1, v.2, rfl⟩⟩, ?_, ?_⟩ <;>
            rw [mem_cubeWallspace_halfspace_iff, mem_cubeHalfspace_iff]
          exacts [⟨⟨v.1, v.2, rfl⟩, hv₁⟩, ⟨⟨v.1, v.2, rfl⟩, hv₂⟩], by
          have himg : eK '' CubicalComplex.diffSet x.1
              (IndexedWallspace.principalOrientation (restrictedWallspace V K') v₀) =
              CubicalComplex.diffSet (x.1 ∘ eK.symm)
                (IndexedWallspace.principalOrientation
                  (cubeWallspace (restrictCubeSet V K)) w₀) := by
            ext k; simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff, Function.comp_apply,
              cubeWallspace_principalOrientation_apply,
              restrictedWallspace_principalOrientation_apply, w₀]
            exact ⟨by rintro ⟨h, hh, rfl⟩; simpa [heK_val] using hh,
              fun hk ↦ ⟨eK.symm k, by simpa [heKs_val] using hk, eK.apply_symm_apply k⟩⟩
          rw [← himg]
          exact ((Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mp x.2).2.image eK⟩⟩
      invFun := fun y ↦
        ⟨y.1 ∘ eK, (Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mpr ⟨by
          rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff]; intro h₁ h₂
          have hcy := ((Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mp y.2).1
          rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff] at hcy
          obtain ⟨w, hw₁, hw₂⟩ := hcy (eK h₁) (eK h₂)
          rw [mem_cubeWallspace_halfspace_iff, mem_cubeHalfspace_iff] at hw₁ hw₂
          obtain ⟨v, hv, hvw⟩ := mem_restrictCubeSet_iff.mp hw₁.1
          refine ⟨⟨v, hv⟩, ?_, ?_⟩ <;> rw [mem_restrictedWallspace_halfspace_iff]
          · simpa [← hvw, heK_val] using hw₁.2
          · simpa [← hvw, heK_val] using hw₂.2, by
          have himg : eK.symm '' CubicalComplex.diffSet y.1
              (IndexedWallspace.principalOrientation (cubeWallspace (restrictCubeSet V K)) w₀) =
              CubicalComplex.diffSet (y.1 ∘ eK)
                (IndexedWallspace.principalOrientation (restrictedWallspace V K') v₀) := by
            ext h; simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff, Function.comp_apply,
              cubeWallspace_principalOrientation_apply,
              restrictedWallspace_principalOrientation_apply, w₀]
            exact ⟨by rintro ⟨k, hk, rfl⟩; simpa [heKs_val] using hk,
              fun hh ↦ ⟨eK h, by simpa [heK_val] using hh, eK.symm_apply_apply h⟩⟩
          rw [← himg]
          exact ((Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mp y.2).2.image eK.symm⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun h ↦ congrArg x.1 (eK.symm_apply_apply h))
      right_inv := fun y ↦ Subtype.ext (funext fun k ↦ congrArg y.1 (eK.apply_symm_apply k)) }
  exact hset.trans (sageevCubeEquiv w₀)

end RollerRestriction

/-! ### Counterexamples and the product property -/

section CounterexamplesAndProducts

/-- Six-vertex tree `{00000, 10000, 01000, 00100, 00110, 00101}` in `Fin 5 → Bool`. -/
def sixVertTreeV : Set (Fin 5 → Bool) :=
  {![false, false, false, false, false], ![true, false, false, false, false],
   ![false, true, false, false, false], ![false, false, true, false, false],
   ![false, false, true, true, false], ![false, false, true, false, true]}

lemma sixVertTreeV_def : sixVertTreeV =
    {![false, false, false, false, false], ![true, false, false, false, false],
     ![false, true, false, false, false], ![false, false, true, false, false],
     ![false, false, true, true, false], ![false, false, true, false, true]} := by rfl

@[simp, grind =] lemma mem_sixVertTreeV_iff {v : Fin 5 → Bool} : v ∈ sixVertTreeV ↔
    v = ![false, false, false, false, false] ∨ v = ![true, false, false, false, false] ∨
      v = ![false, true, false, false, false] ∨ v = ![false, false, true, false, false] ∨
      v = ![false, false, true, true, false] ∨ v = ![false, false, true, false, true] := by
  simp [sixVertTreeV_def]

/-- Coordinate subset dropping the central bridge coordinate. -/
def sixVertTreeDrop : Set (Fin 5) := {i | i ≠ 2}

lemma sixVertTreeDrop_def : sixVertTreeDrop = {i : Fin 5 | i ≠ 2} := by rfl

@[simp, grind =] lemma mem_sixVertTreeDrop_iff {i : Fin 5} :
    i ∈ sixVertTreeDrop ↔ i ≠ 2 := by exact Iff.rfl

private def sixVert : Fin 6 → Fin 5 → Bool
  | 0 => ![false, false, false, false, false] | 1 => ![true, false, false, false, false]
  | 2 => ![false, true, false, false, false]  | 3 => ![false, false, true, false, false]
  | 4 => ![false, false, true, true, false]   | 5 => ![false, false, true, false, true]

private lemma mem_sixVertTreeV_iff_range {v : Fin 5 → Bool} :
    v ∈ sixVertTreeV ↔ v ∈ Set.range sixVert := by
  constructor
  · intro hv; simp only [mem_sixVertTreeV_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [sixVert]

private def sixVertMedIdx (i j k : Fin 6) : Fin 6 :=
  if i = j ∨ i = k then i else if j = k then j
  else if Bool.median3 (decide (3 ≤ i.1)) (decide (3 ≤ j.1)) (decide (3 ≤ k.1)) then 3 else 0

private lemma sixVertMedIdx_spec : ∀ i j k : Fin 6, ∀ x : Fin 5,
    Bool.median3 (sixVert i x) (sixVert j x) (sixVert k x) =
      sixVert (sixVertMedIdx i j k) x := by decide

private def sixVertStepIdx : Fin 6 → Fin 6 → Fin 5
  | 0, j => if j = 1 then 0 else if j = 2 then 1 else 2 | 1, _ => 0 | 2, _ => 1
  | 3, j => if j = 4 then 3 else if j = 5 then 4 else 2 | 4, _ => 3 | 5, _ => 4

private def sixVertStepTarget : Fin 6 → Fin 6 → Fin 6
  | 0, j => if j = 1 then 1 else if j = 2 then 2 else 3 | 1, _ => 0 | 2, _ => 0
  | 3, j => if j = 4 then 4 else if j = 5 then 5 else 0 | 4, _ => 3 | 5, _ => 3

private lemma sixVertStep_spec : ∀ i j : Fin 6, i ≠ j →
    sixVert i (sixVertStepIdx i j) ≠ sixVert j (sixVertStepIdx i j) ∧
      ∀ x : Fin 5, (if x = sixVertStepIdx i j then !(sixVert i x) else sixVert i x) =
        sixVert (sixVertStepTarget i j) x := by decide

theorem isMedianCubeSet_sixVertTreeV : CubicalComplex.IsMedianCubeSet sixVertTreeV where
  isMedianClosed x y z hx hy hz := by
    rw [mem_sixVertTreeV_iff_range] at hx hy hz ⊢
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩; rcases hz with ⟨k, rfl⟩
    exact ⟨sixVertMedIdx i j k, funext fun a ↦ (sixVertMedIdx_spec i j k a).symm⟩
  finite_diffSet _ _ _ _ := Set.toFinite _
  exists_flip_mem x y hx hy hne := by
    rw [mem_sixVertTreeV_iff_range] at hx hy
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
    obtain ⟨hne_step, hflip⟩ := sixVertStep_spec i j fun heq ↦ hne (congrArg sixVert heq)
    refine ⟨sixVertStepIdx i j, hne_step, mem_sixVertTreeV_iff_range.mpr
      ⟨sixVertStepTarget i j, funext fun a ↦ ?_⟩⟩
    by_cases ha : a = sixVertStepIdx i j
    · rw [ha, CubicalComplex.flipCoord_self]; simpa [ha] using (hflip a).symm
    · rw [CubicalComplex.flipCoord_ne _ ha]; simpa [ha] using (hflip a).symm

private lemma sixVert_valence_le_three : ∀ a : Fin 6, (Finset.univ.filter fun b : Fin 6 ↦
    (Finset.univ.filter fun x : Fin 5 ↦ sixVert a x ≠ sixVert b x).card = 1).card ≤ 3 := by
  decide

private lemma dropIdx_mem (i : Fin 4) : (![0, 1, 3, 4] : Fin 4 → Fin 5) i ∈ sixVertTreeDrop := by
  rw [mem_sixVertTreeDrop_iff]; fin_cases i <;> decide

private def dropVert (i : Fin 6) : Roller (restrictCubeSet sixVertTreeV sixVertTreeDrop) :=
  rollerIncl ⟨fun k ↦ sixVert i k.1,
    mem_restrictCubeSet_iff.mpr ⟨sixVert i, mem_sixVertTreeV_iff_range.mpr ⟨i, rfl⟩, rfl⟩⟩

private lemma dropVert_apply (i : Fin 6) (k : sixVertTreeDrop) : dropVert i k = sixVert i k.1 := by
  rw [dropVert, rollerIncl_apply]

private def dropLeaf : Fin 4 → Fin 6 := ![1, 2, 4, 5]
private def dropCoord : Fin 4 → Fin 5 := ![0, 1, 3, 4]

private lemma dropLeaf_sep : ∀ i j : Fin 4, i ≠ j →
    sixVert (dropLeaf i) (dropCoord i) ≠ sixVert (dropLeaf j) (dropCoord i) := by decide

private lemma dropLeaf_diff_iff : ∀ (i : Fin 4) (k : Fin 5), k ≠ 2 →
    (sixVert 0 k ≠ sixVert (dropLeaf i) k ↔ k = dropCoord i) := by decide

theorem no_isometric_section_sixVertTree :
    ¬ ∃ s : Roller (restrictCubeSet sixVertTreeV sixVertTreeDrop) → Roller sixVertTreeV,
      ∀ x y, rollerDist (s x) (s y) = rollerDist x y := by
  let _ : CubicalComplex.IsMedianCubeSet sixVertTreeV := isMedianCubeSet_sixVertTreeV
  let _ : CubicalComplex.IsMedianCubeSet (restrictCubeSet sixVertTreeV sixVertTreeDrop) :=
    isMedianCubeSet_restrictCubeSet sixVertTreeV sixVertTreeDrop
  rintro ⟨s, hs⟩
  have hl_ne : ∀ i j : Fin 4, i ≠ j → dropVert (dropLeaf i) ≠ dropVert (dropLeaf j) := by
    intro i j hij heq; have hval := congrArg (fun u ↦ u ⟨dropCoord i, dropIdx_mem i⟩) heq
    rw [dropVert_apply, dropVert_apply] at hval; exact dropLeaf_sep i j hij hval
  have hl_dist (i : Fin 4) : rollerDist (dropVert 0) (dropVert (dropLeaf i)) = 1 := by
    have hdiff : CubicalComplex.diffSet (fun k : sixVertTreeDrop ↦ sixVert 0 k.1)
        (fun k : sixVertTreeDrop ↦ sixVert (dropLeaf i) k.1) =
        {⟨dropCoord i, dropIdx_mem i⟩} := by
      ext ⟨k, hk⟩; simp only [CubicalComplex.mem_diffSet_iff, Set.mem_singleton_iff,
        Subtype.ext_iff]; exact dropLeaf_diff_iff i k (mem_sixVertTreeDrop_iff.mp hk)
    rw [dropVert, dropVert, rollerDist_rollerIncl]; dsimp only
    rw [hdiff, Set.ncard_singleton]; rfl
  have hcl : _root_.closure sixVertTreeV = sixVertTreeV :=
    (Set.toFinite sixVertTreeV).isClosed.closure_eq
  have hmem (u : Roller sixVertTreeV) : ∃ a : Fin 6, u.1 = sixVert a := by
    have hucl : u.1 ∈ _root_.closure sixVertTreeV := u.mem_closure'
    rw [hcl] at hucl; obtain ⟨a, ha⟩ := mem_sixVertTreeV_iff_range.mp hucl; exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := hmem (s (dropVert 0))
  choose b hb using fun i : Fin 4 ↦ hmem (s (dropVert (dropLeaf i)))
  have hb_inj : Function.Injective b := by
    intro i j hij; by_contra hne
    have hdist0 : rollerDist (s (dropVert (dropLeaf i))) (s (dropVert (dropLeaf j))) = 0 := by
      rw [rollerDist_eq_zero_iff]; ext x
      exact (congrFun (hb i) x).trans (hij ▸ (congrFun (hb j) x).symm)
    rw [hs, rollerDist_eq_zero_iff] at hdist0; exact hl_ne i j hne hdist0
  have hb_adj (i : Fin 4) :
      (Finset.univ.filter fun x : Fin 5 ↦ sixVert a x ≠ sixVert (b i) x).card = 1 := by
    have hs0 : s (dropVert 0) =
        rollerIncl ⟨sixVert a, mem_sixVertTreeV_iff_range.mpr ⟨a, rfl⟩⟩ := by
      ext x; rw [rollerIncl_apply]; exact congrFun ha x
    have hsi : s (dropVert (dropLeaf i)) =
        rollerIncl ⟨sixVert (b i), mem_sixVertTreeV_iff_range.mpr ⟨b i, rfl⟩⟩ := by
      ext x; rw [rollerIncl_apply]; exact congrFun (hb i) x
    have hdist1 : rollerDist (s (dropVert 0)) (s (dropVert (dropLeaf i))) = 1 :=
      (hs (dropVert 0) (dropVert (dropLeaf i))).trans (hl_dist i)
    rw [hs0, hsi, rollerDist_rollerIncl] at hdist1
    have hcard : (CubicalComplex.diffSet (sixVert a) (sixVert (b i))).ncard = 1 :=
      ENat.natCast_inj.mp hdist1
    have hset : CubicalComplex.diffSet (sixVert a) (sixVert (b i)) =
        ((Finset.univ.filter fun x : Fin 5 ↦ sixVert a x ≠ sixVert (b i) x : Finset (Fin 5)) :
          Set (Fin 5)) := by ext x; simp [CubicalComplex.mem_diffSet_iff]
    rwa [hset, Set.ncard_coe_finset] at hcard
  have hB_sub : Finset.univ.image b ⊆ Finset.univ.filter fun t : Fin 6 ↦
      (Finset.univ.filter fun x : Fin 5 ↦ sixVert a x ≠ sixVert t x).card = 1 := by
    intro t ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_adj i⟩
  have hle := (Finset.card_le_card hB_sub).trans (sixVert_valence_le_three a)
  rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin] at hle; omega

/-- Locally infinite wedge of rays `[0, ∞)` glued at `0`. -/
def rayWedgeV : Set ((ℕ × ℕ) → Bool) :=
  {v | v = (fun _ ↦ false) ∨ ∃ n k : ℕ, 0 < k ∧ v = fun p ↦ decide (p.1 = n ∧ p.2 < k)}

lemma rayWedgeV_def :
    rayWedgeV =
      {v | v = (fun _ ↦ false) ∨ ∃ n k : ℕ, 0 < k ∧ v = fun p ↦ decide (p.1 = n ∧ p.2 < k)} := by
  rfl

@[simp, grind =] lemma mem_rayWedgeV_iff {v : (ℕ × ℕ) → Bool} :
    v ∈ rayWedgeV ↔
      v = (fun _ ↦ false) ∨ ∃ n k : ℕ, 0 < k ∧ v = fun p ↦ decide (p.1 = n ∧ p.2 < k) := by
  exact Iff.rfl

private def rayPt (n k : ℕ) : (ℕ × ℕ) → Bool := fun p ↦ decide (p.1 = n ∧ p.2 < k)

private lemma rayPt_zero (n : ℕ) : rayPt n 0 = fun _ ↦ false := by ext p; simp [rayPt]

private lemma mem_rayWedgeV_iff_rayPt {v : (ℕ × ℕ) → Bool} :
    v ∈ rayWedgeV ↔ ∃ n k : ℕ, v = rayPt n k := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨n, k, _, rfl⟩); exacts [⟨0, 0, (rayPt_zero 0).symm⟩, ⟨n, k, rfl⟩]
  · rintro ⟨n, k, rfl⟩; rcases Nat.eq_zero_or_pos k with rfl | hk
    exacts [Or.inl (rayPt_zero n), Or.inr ⟨n, k, hk, rfl⟩]

private lemma median_rayPt_pair {n₁ n₂ : ℕ} (h12 : n₁ ≠ n₂) (k₁ k₂ k₃ : ℕ) :
    Subcube.median (rayPt n₁ k₁) (rayPt n₁ k₂) (rayPt n₂ k₃) = rayPt n₁ (min k₁ k₂) := by
  ext p
  change Bool.median3 (decide (p.1 = n₁ ∧ p.2 < k₁)) (decide (p.1 = n₁ ∧ p.2 < k₂))
      (decide (p.1 = n₂ ∧ p.2 < k₃)) = decide (p.1 = n₁ ∧ p.2 < min k₁ k₂)
  by_cases hp : p.1 = n₁
  · by_cases h1 : p.2 < k₁ <;> by_cases h2 : p.2 < k₂ <;> simp [hp, h12, h1, h2]
  · simp [hp]

private lemma flipCoord_rayPt_succ (n k : ℕ) :
    CubicalComplex.flipCoord (rayPt n k) (n, k) = rayPt n (k + 1) := by
  ext p; by_cases hp : p = (n, k)
  · subst hp; simp [CubicalComplex.flipCoord_self, rayPt]
  · rw [CubicalComplex.flipCoord_ne _ hp]; simp only [rayPt, decide_eq_decide]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨h1, lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun heq ↦ hp (Prod.ext h1 heq)⟩⟩

private lemma flipCoord_rayPt_pred (n k : ℕ) (hk : 0 < k) :
    CubicalComplex.flipCoord (rayPt n k) (n, k - 1) = rayPt n (k - 1) := by
  ext p; by_cases hp : p = (n, k - 1)
  · subst hp; simp [CubicalComplex.flipCoord_self, rayPt, Nat.sub_lt hk Nat.one_pos]
  · rw [CubicalComplex.flipCoord_ne _ hp]; simp only [rayPt, decide_eq_decide]
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨h1, lt_of_le_of_ne (Nat.le_sub_one_of_lt h2) fun heq ↦ hp (Prod.ext h1 heq)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le h2 (Nat.sub_le k 1)⟩⟩

theorem isMedianCubeSet_rayWedgeV : CubicalComplex.IsMedianCubeSet rayWedgeV where
  isMedianClosed x y z hx hy hz := by
    rw [mem_rayWedgeV_iff_rayPt] at hx hy hz ⊢
    rcases hx with ⟨n₁, k₁, rfl⟩; rcases hy with ⟨n₂, k₂, rfl⟩; rcases hz with ⟨n₃, k₃, rfl⟩
    by_cases h12 : n₁ = n₂
    · subst h12; by_cases h13 : n₁ = n₃
      · subst h13
        let k := min (max k₁ k₂) (min (max k₂ k₃) (max k₃ k₁))
        refine ⟨n₁, k, funext fun p ↦ ?_⟩
        change Bool.median3 (decide (p.1 = n₁ ∧ p.2 < k₁)) (decide (p.1 = n₁ ∧ p.2 < k₂))
            (decide (p.1 = n₁ ∧ p.2 < k₃)) = decide (p.1 = n₁ ∧ p.2 < k)
        by_cases hp : p.1 = n₁
        · simp only [hp, true_and, k]
          by_cases h1 : p.2 < k₁ <;> by_cases h2 : p.2 < k₂ <;> by_cases h3 : p.2 < k₃ <;>
            simp [h1, h2, h3]
        · simp [hp]
      · exact ⟨n₁, min k₁ k₂, median_rayPt_pair h13 k₁ k₂ k₃⟩
    · by_cases h23 : n₂ = n₃
      · subst h23; rw [Subcube.median_rotate]
        exact ⟨n₂, min k₂ k₃, median_rayPt_pair (Ne.symm h12) k₂ k₃ k₁⟩
      · by_cases h13 : n₁ = n₃
        · subst h13; rw [Subcube.median_comm_right]
          exact ⟨n₁, min k₁ k₃, median_rayPt_pair h12 k₁ k₃ k₂⟩
        · refine ⟨0, 0, ?_⟩; rw [rayPt_zero]; ext p
          change Bool.median3 (decide (p.1 = n₁ ∧ p.2 < k₁)) (decide (p.1 = n₂ ∧ p.2 < k₂))
            (decide (p.1 = n₃ ∧ p.2 < k₃)) = false
          by_cases hp1 : p.1 = n₁
          · simp [hp1 ▸ h12, hp1 ▸ h13]
          · by_cases hp2 : p.1 = n₂
            · simp [hp2, Ne.symm h12, h23]
            · simp [hp1, hp2]
  finite_diffSet u v hu hv := by
    rw [mem_rayWedgeV_iff_rayPt] at hu hv
    rcases hu with ⟨n₁, k₁, rfl⟩; rcases hv with ⟨n₂, k₂, rfl⟩
    let S := (Finset.range k₁).image (fun j ↦ (n₁, j)) ∪
      (Finset.range k₂).image (fun j ↦ (n₂, j))
    refine S.finite_toSet.subset fun p hp ↦ ?_
    rw [CubicalComplex.mem_diffSet_iff] at hp
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union,
      Set.mem_image, Set.mem_Iio, Prod.ext_iff, S]
    by_cases h1 : p.1 = n₁ ∧ p.2 < k₁
    · exact Or.inl ⟨p.2, h1.2, h1.1.symm, rfl⟩
    · by_cases h2 : p.1 = n₂ ∧ p.2 < k₂
      · exact Or.inr ⟨p.2, h2.2, h2.1.symm, rfl⟩
      · exfalso; exact hp (by simp [rayPt, h1, h2])
  exists_flip_mem u v hu hv hne := by
    rw [mem_rayWedgeV_iff_rayPt] at hu hv
    rcases hu with ⟨n₁, k₁, rfl⟩; rcases hv with ⟨n₂, k₂, rfl⟩
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hk₂ : 0 < k₂ := by
        by_contra hnot
        exact hne ((rayPt_zero n₁).trans (Nat.eq_zero_of_not_pos hnot ▸ rayPt_zero n₂).symm)
      refine ⟨(n₂, 0), by simp [rayPt, hk₂], mem_rayWedgeV_iff_rayPt.mpr ⟨n₂, 1, ?_⟩⟩
      rw [rayPt_zero n₁, ← rayPt_zero n₂, flipCoord_rayPt_succ]
    · by_cases hsame : n₁ = n₂ ∧ k₁ < k₂
      · exact ⟨(n₁, k₁), by simp [rayPt, hsame.1, hsame.2],
          mem_rayWedgeV_iff_rayPt.mpr ⟨n₁, k₁ + 1, flipCoord_rayPt_succ n₁ k₁⟩⟩
      · have hstep : rayPt n₂ k₂ (n₁, k₁ - 1) = false := by
          refine decide_eq_false fun ⟨h12, hlt⟩ ↦ ?_; subst h12
          have hle : k₂ ≤ k₁ := by by_contra hlt'; exact hsame ⟨rfl, Nat.lt_of_not_ge hlt'⟩
          have hne_k : k₁ ≠ k₂ := fun hk ↦ hne (hk ▸ rfl)
          omega
        refine ⟨(n₁, k₁ - 1), ?_,
          mem_rayWedgeV_iff_rayPt.mpr ⟨n₁, k₁ - 1, flipCoord_rayPt_pred n₁ k₁ hk₁⟩⟩
        rw [hstep]; simp [rayPt, Nat.sub_lt hk₁ Nat.one_pos]

/-- The origin vertex `(fun _ ↦ false)` in `Roller rayWedgeV`. -/
def rayWedgeOrigin : Roller rayWedgeV :=
  rollerIncl ⟨fun _ ↦ false, mem_rayWedgeV_iff.mpr (Or.inl rfl)⟩

lemma rayWedgeOrigin_def :
    rayWedgeOrigin = rollerIncl ⟨fun _ ↦ false, mem_rayWedgeV_iff.mpr (Or.inl rfl)⟩ := by rfl

@[simp, grind =] lemma rayWedgeOrigin_apply (p : ℕ × ℕ) :
    rayWedgeOrigin p = false := by rw [rayWedgeOrigin, rollerIncl_apply]

/-- The boundary end along ray `n : ℕ` in `Roller rayWedgeV`. -/
def rayEnd (n : ℕ) : Roller rayWedgeV where
  toFun := fun p ↦ decide (p.1 = n)
  mem_closure' := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ rayPt n k) Filter.atTop
        (𝓝 fun p : ℕ × ℕ ↦ decide (p.1 = n)) := by
      rw [tendsto_pi_nhds]; intro p; refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      exact ⟨p.2 + 1, fun k hk ↦ by simp [rayPt, Nat.lt_of_succ_le hk]⟩
    exact mem_closure_of_tendsto htend
      (Filter.Eventually.of_forall fun k ↦ mem_rayWedgeV_iff_rayPt.mpr ⟨n, k, rfl⟩)

lemma rayEnd_def (n : ℕ) :
    (rayEnd n : (ℕ × ℕ) → Bool) = fun p ↦ decide (p.1 = n) := by rfl

@[simp, grind =] lemma rayEnd_apply (n : ℕ) (p : ℕ × ℕ) :
    rayEnd n p = decide (p.1 = n) := by rfl

theorem rayEnd_mem_rollerBoundary (n : ℕ) : rayEnd n ∈ RollerBoundary rayWedgeV := by
  rw [mem_rollerBoundary_iff]; rintro ⟨⟨v, hv⟩, hveq⟩
  rw [mem_rayWedgeV_iff_rayPt] at hv; rcases hv with ⟨m, k, rfl⟩
  have h1 := congrArg (fun u : Roller rayWedgeV ↦ u (n, k)) hveq
  simp only [rollerIncl_apply, rayEnd_apply, rayPt] at h1; simp at h1

theorem tendsto_rayEnd_zero :
    Filter.Tendsto rayEnd Filter.cofinite (𝓝 rayWedgeOrigin) := by
  rw [isInducing_rollerToFun.tendsto_nhds_iff, tendsto_pi_nhds]
  intro p; refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (Set.finite_singleton p.1).subset fun n hn ↦ ?_
  by_contra hne; exact hn (by simp [rayEnd_apply, rayWedgeOrigin_apply, Ne.symm hne])

/-- Product of two median cube sets `V₁ ⊆ (H₁ → Bool)` and `V₂ ⊆ (H₂ → Bool)`. -/
def cubeProd {H₁ H₂ : Type*} (V₁ : Set (H₁ → Bool)) (V₂ : Set (H₂ → Bool)) :
    Set (H₁ ⊕ H₂ → Bool) :=
  {v | v ∘ Sum.inl ∈ V₁ ∧ v ∘ Sum.inr ∈ V₂}

lemma cubeProd_def {H₁ H₂ : Type*} (V₁ : Set (H₁ → Bool)) (V₂ : Set (H₂ → Bool)) :
    cubeProd V₁ V₂ = {v | v ∘ Sum.inl ∈ V₁ ∧ v ∘ Sum.inr ∈ V₂} := by rfl

@[simp, grind =] lemma mem_cubeProd_iff {H₁ H₂ : Type*} {V₁ : Set (H₁ → Bool)}
    {V₂ : Set (H₂ → Bool)} {v : H₁ ⊕ H₂ → Bool} :
    v ∈ cubeProd V₁ V₂ ↔ v ∘ Sum.inl ∈ V₁ ∧ v ∘ Sum.inr ∈ V₂ := by exact Iff.rfl

private lemma flipCoord_inl_comp_inl {H₁ H₂ : Type*} (u : H₁ ⊕ H₂ → Bool) (h₁ : H₁) :
    CubicalComplex.flipCoord u (Sum.inl h₁) ∘ Sum.inl =
      CubicalComplex.flipCoord (u ∘ Sum.inl) h₁ := by
  ext k; by_cases hk : k = h₁
  · subst hk; simp [CubicalComplex.flipCoord_self]
  · simp [CubicalComplex.flipCoord_ne _ hk,
      CubicalComplex.flipCoord_ne _ (Sum.inl_injective.ne hk)]

private lemma flipCoord_inr_comp_inr {H₁ H₂ : Type*} (u : H₁ ⊕ H₂ → Bool) (h₂ : H₂) :
    CubicalComplex.flipCoord u (Sum.inr h₂) ∘ Sum.inr =
      CubicalComplex.flipCoord (u ∘ Sum.inr) h₂ := by
  ext k; by_cases hk : k = h₂
  · subst hk; simp [CubicalComplex.flipCoord_self]
  · simp [CubicalComplex.flipCoord_ne _ hk,
      CubicalComplex.flipCoord_ne _ (Sum.inr_injective.ne hk)]

theorem isMedianCubeSet_cubeProd {H₁ H₂ : Type*} (V₁ : Set (H₁ → Bool)) (V₂ : Set (H₂ → Bool))
    [CubicalComplex.IsMedianCubeSet V₁] [CubicalComplex.IsMedianCubeSet V₂] :
    CubicalComplex.IsMedianCubeSet (cubeProd V₁ V₂) where
  isMedianClosed x y z hx hy hz := by
    rw [mem_cubeProd_iff] at hx hy hz ⊢
    exact ⟨CubicalComplex.IsMedianCubeSet.isMedianClosed hx.1 hy.1 hz.1,
      CubicalComplex.IsMedianCubeSet.isMedianClosed hx.2 hy.2 hz.2⟩
  finite_diffSet u v hu hv := by
    rw [mem_cubeProd_iff] at hu hv
    have hsub : CubicalComplex.diffSet u v ⊆
        (Sum.inl '' CubicalComplex.diffSet (u ∘ Sum.inl) (v ∘ Sum.inl)) ∪
          (Sum.inr '' CubicalComplex.diffSet (u ∘ Sum.inr) (v ∘ Sum.inr)) := by
      rintro (h₁ | h₂) hh; exacts [Or.inl ⟨h₁, hh, rfl⟩, Or.inr ⟨h₂, hh, rfl⟩]
    exact (((CubicalComplex.IsMedianCubeSet.finite_diffSet hu.1 hv.1).image Sum.inl).union
      ((CubicalComplex.IsMedianCubeSet.finite_diffSet hu.2 hv.2).image Sum.inr)).subset hsub
  exists_flip_mem u v hu hv hne := by
    rw [mem_cubeProd_iff] at hu hv
    by_cases hL : u ∘ Sum.inl ≠ v ∘ Sum.inl
    · obtain ⟨h₁, hh₁, hflip⟩ := CubicalComplex.IsMedianCubeSet.exists_flip_mem hu.1 hv.1 hL
      refine ⟨Sum.inl h₁, hh₁, mem_cubeProd_iff.mpr ⟨by rwa [flipCoord_inl_comp_inl], ?_⟩⟩
      convert hu.2 using 1; ext k; exact CubicalComplex.flipCoord_ne u Sum.inr_ne_inl
    · have hR : u ∘ Sum.inr ≠ v ∘ Sum.inr := fun hReq ↦ hne <| by
        ext (k | k); exacts [congrFun (not_not.mp hL) k, congrFun hReq k]
      obtain ⟨h₂, hh₂, hflip⟩ := CubicalComplex.IsMedianCubeSet.exists_flip_mem hu.2 hv.2 hR
      refine ⟨Sum.inr h₂, hh₂, mem_cubeProd_iff.mpr ⟨?_, by rwa [flipCoord_inr_comp_inr]⟩⟩
      convert hu.1 using 1; ext k; exact CubicalComplex.flipCoord_ne u Sum.inl_ne_inr

/-- Canonical homeomorphism `Roller (cubeProd V₁ V₂) ≃ₜ Roller V₁ × Roller V₂`. -/
def rollerProdEquiv {H₁ H₂ : Type*} (V₁ : Set (H₁ → Bool)) (V₂ : Set (H₂ → Bool)) :
    Roller (cubeProd V₁ V₂) ≃ₜ Roller V₁ × Roller V₂ where
  toFun u :=
    (⟨u ∘ Sum.inl, (closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact (mem_cubeProd_iff.mp hv).1))
        ((image_closure_subset_closure_image (continuous_pi fun h ↦ continuous_apply (Sum.inl h)))
          ⟨u.1, u.mem_closure', rfl⟩)⟩,
     ⟨u ∘ Sum.inr, (closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact (mem_cubeProd_iff.mp hv).2))
        ((image_closure_subset_closure_image (continuous_pi fun h ↦ continuous_apply (Sum.inr h)))
          ⟨u.1, u.mem_closure', rfl⟩)⟩)
  invFun p :=
    ⟨Sum.elim p.1 p.2, by
      let σ : (H₁ → Bool) × (H₂ → Bool) → (H₁ ⊕ H₂ → Bool) := fun q ↦ Sum.elim q.1 q.2
      have hcont : Continuous σ := continuous_pi fun
        | Sum.inl h₁ => (continuous_apply h₁).comp continuous_fst
        | Sum.inr h₂ => (continuous_apply h₂).comp continuous_snd
      have himg : σ '' (V₁ ×ˢ V₂) ⊆ cubeProd V₁ V₂ := by
        rintro _ ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, rfl⟩
        exact mem_cubeProd_iff.mpr
          ⟨by simpa [σ, Function.comp_def] using hv₁, by simpa [σ, Function.comp_def] using hv₂⟩
      have hmem : (p.1.1, p.2.1) ∈ _root_.closure (V₁ ×ˢ V₂) := by
        rw [closure_prod_eq]; exact ⟨p.1.mem_closure', p.2.mem_closure'⟩
      exact (closure_mono himg) ((image_closure_subset_closure_image hcont) ⟨_, hmem, rfl⟩)⟩
  left_inv u := by ext (h₁ | h₂) <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;> rw [isInducing_rollerToFun.continuous_iff]
    · exact continuous_pi fun h₁ ↦
        (continuous_apply (Sum.inl h₁)).comp isInducing_rollerToFun.continuous
    · exact continuous_pi fun h₂ ↦
        (continuous_apply (Sum.inr h₂)).comp isInducing_rollerToFun.continuous
  continuous_invFun := by
    rw [isInducing_rollerToFun.continuous_iff]
    refine continuous_pi fun
      | Sum.inl h₁ =>
        (continuous_apply h₁).comp (isInducing_rollerToFun.continuous.comp continuous_fst)
      | Sum.inr h₂ =>
        (continuous_apply h₂).comp (isInducing_rollerToFun.continuous.comp continuous_snd)

@[simp, grind =] lemma rollerProdEquiv_fst_apply {H₁ H₂ : Type*} {V₁ : Set (H₁ → Bool)}
    {V₂ : Set (H₂ → Bool)} (u : Roller (cubeProd V₁ V₂)) (h₁ : H₁) :
    (rollerProdEquiv V₁ V₂ u).1 h₁ = u (Sum.inl h₁) := by rfl

@[simp, grind =] lemma rollerProdEquiv_snd_apply {H₁ H₂ : Type*} {V₁ : Set (H₁ → Bool)}
    {V₂ : Set (H₂ → Bool)} (u : Roller (cubeProd V₁ V₂)) (h₂ : H₂) :
    (rollerProdEquiv V₁ V₂ u).2 h₂ = u (Sum.inr h₂) := by rfl

@[simp, grind =] lemma rollerProdEquiv_symm_apply {H₁ H₂ : Type*} {V₁ : Set (H₁ → Bool)}
    {V₂ : Set (H₂ → Bool)} (p : Roller V₁ × Roller V₂) (s : H₁ ⊕ H₂) :
    (rollerProdEquiv V₁ V₂).symm p s = Sum.elim p.1 p.2 s := by rfl

theorem rollerProdEquiv_median {H₁ H₂ : Type*} (V₁ : Set (H₁ → Bool)) (V₂ : Set (H₂ → Bool))
    [CubicalComplex.IsMedianCubeSet V₁] [CubicalComplex.IsMedianCubeSet V₂]
    (x y z : Roller (cubeProd V₁ V₂)) :
    let _ : CubicalComplex.IsMedianCubeSet (cubeProd V₁ V₂) :=
      isMedianCubeSet_cubeProd V₁ V₂
    rollerProdEquiv V₁ V₂ (MedianAlgebra.median x y z) =
      MedianAlgebra.median (rollerProdEquiv V₁ V₂ x) (rollerProdEquiv V₁ V₂ y)
        (rollerProdEquiv V₁ V₂ z) := by
  let _ : CubicalComplex.IsMedianCubeSet (cubeProd V₁ V₂) := isMedianCubeSet_cubeProd V₁ V₂
  ext k <;> simp [prod_median_apply, roller_median_apply]

theorem rollerDist_rollerProdEquiv {H₁ H₂ : Type*} {V₁ : Set (H₁ → Bool)} {V₂ : Set (H₂ → Bool)}
    (u v : Roller (cubeProd V₁ V₂)) :
    rollerDist u v =
      rollerDist (rollerProdEquiv V₁ V₂ u).1 (rollerProdEquiv V₁ V₂ v).1 +
        rollerDist (rollerProdEquiv V₁ V₂ u).2 (rollerProdEquiv V₁ V₂ v).2 := by
  obtain ⟨w₀, hw₀⟩ := nonempty_roller_iff.mp ⟨u⟩; rw [mem_cubeProd_iff] at hw₀
  have hactL (h₁ : H₁) : Sum.inl h₁ ∈ CubicalComplex.activeCoords (cubeProd V₁ V₂) ↔
      h₁ ∈ CubicalComplex.activeCoords V₁ :=
    ⟨fun ⟨a, ha, b, hb, hne⟩ ↦
        ⟨a ∘ Sum.inl, (mem_cubeProd_iff.mp ha).1, b ∘ Sum.inl, (mem_cubeProd_iff.mp hb).1, hne⟩,
     fun ⟨a, ha, b, hb, hne⟩ ↦ ⟨Sum.elim a (w₀ ∘ Sum.inr),
        mem_cubeProd_iff.mpr ⟨by simpa [Function.comp_def] using ha, hw₀.2⟩,
        Sum.elim b (w₀ ∘ Sum.inr),
        mem_cubeProd_iff.mpr ⟨by simpa [Function.comp_def] using hb, hw₀.2⟩, hne⟩⟩
  have hactR (h₂ : H₂) : Sum.inr h₂ ∈ CubicalComplex.activeCoords (cubeProd V₁ V₂) ↔
      h₂ ∈ CubicalComplex.activeCoords V₂ :=
    ⟨fun ⟨a, ha, b, hb, hne⟩ ↦
        ⟨a ∘ Sum.inr, (mem_cubeProd_iff.mp ha).2, b ∘ Sum.inr, (mem_cubeProd_iff.mp hb).2, hne⟩,
     fun ⟨a, ha, b, hb, hne⟩ ↦ ⟨Sum.elim (w₀ ∘ Sum.inl) a,
        mem_cubeProd_iff.mpr ⟨hw₀.1, by simpa [Function.comp_def] using ha⟩,
        Sum.elim (w₀ ∘ Sum.inl) b,
        mem_cubeProd_iff.mpr ⟨hw₀.1, by simpa [Function.comp_def] using hb⟩, hne⟩⟩
  let fL : CubicalComplex.activeCoords V₁ → CubicalComplex.activeCoords (cubeProd V₁ V₂) :=
    fun h ↦ ⟨Sum.inl h.1, (hactL h.1).mpr h.2⟩
  let fR : CubicalComplex.activeCoords V₂ → CubicalComplex.activeCoords (cubeProd V₁ V₂) :=
    fun h ↦ ⟨Sum.inr h.1, (hactR h.1).mpr h.2⟩
  have hfL : Function.Injective fL :=
    fun _ _ h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  have hfR : Function.Injective fR :=
    fun _ _ h ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  let SL := {h : CubicalComplex.activeCoords V₁ |
    (rollerProdEquiv V₁ V₂ u).1 h.1 ≠ (rollerProdEquiv V₁ V₂ v).1 h.1}
  let SR := {h : CubicalComplex.activeCoords V₂ |
    (rollerProdEquiv V₁ V₂ u).2 h.1 ≠ (rollerProdEquiv V₁ V₂ v).2 h.1}
  have hdisj : Disjoint (fL '' SL) (fR '' SR) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
    exact Sum.inl_ne_inr (congrArg Subtype.val heq).symm
  have hunion : {h : CubicalComplex.activeCoords (cubeProd V₁ V₂) | u h.1 ≠ v h.1} =
      (fL '' SL) ∪ (fR '' SR) := by
    ext ⟨h₁ | h₂, hh⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, SL, SR,
        rollerProdEquiv_fst_apply]
      exact ⟨fun hne ↦ Or.inl ⟨⟨h₁, (hactL h₁).mp hh⟩, hne, rfl⟩,
        fun | Or.inl ⟨_, hne, heq⟩ => (Sum.inl_injective (congrArg Subtype.val heq)) ▸ hne
            | Or.inr ⟨_, _, heq⟩ => absurd (congrArg Subtype.val heq) Sum.inr_ne_inl⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, SL, SR,
        rollerProdEquiv_snd_apply]
      exact ⟨fun hne ↦ Or.inr ⟨⟨h₂, (hactR h₂).mp hh⟩, hne, rfl⟩,
        fun | Or.inl ⟨_, _, heq⟩ => absurd (congrArg Subtype.val heq) Sum.inl_ne_inr
            | Or.inr ⟨_, hne, heq⟩ => (Sum.inr_injective (congrArg Subtype.val heq)) ▸ hne⟩
  rw [rollerDist_def, rollerDist_def, rollerDist_def, hunion, Set.encard_union_eq hdisj,
    hfL.encard_image, hfR.encard_image]

end CounterexamplesAndProducts

end Papers.arxiv_2403_16360
