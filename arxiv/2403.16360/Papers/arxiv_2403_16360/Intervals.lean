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
public import Papers.arxiv_2403_16360.DimensionAndDecomposition
public import PaperLib.Order.UpperLower.InfiniteDilworth

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Topology.Constructions

/-!
# Roller Intervals, BCGNW Embedding Theorem, and Endpoint Cardinality

Combinatorial halfspace decomposition of subsets and intervals in the Roller compactification,
the facing-triple obstruction for intervals, the Brodzki–Campbell–Guentner–Niblo–Wright (BCGNW)
isometric and closed-embedding theorem into the $D$-dimensional integer grid Roller
compactification (proved directly via `Order.exists_chain_family_of_hasBoundedAntichainWidth`),
and the $2^N$ endpoint cardinality and hypercube identification theorem for Fernós (*Le Conte de la
Mesure sur les Complexes Cubiques CAT(0)*, `arXiv:2403.16360v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_16360.sepHalfspaces_disjoint_containing`,
  `Papers.arxiv_2403_16360.sepHalfspaces_disjoint_disjoint`,
  `Papers.arxiv_2403_16360.containingHalfspaces_disjoint_disjoint`,
  `Papers.arxiv_2403_16360.sepHalfspaces_union_containing_union_disjoint`,
  `Papers.arxiv_2403_16360.disjointHalfspaces_eq_flip_containing`,
  `Papers.arxiv_2403_16360.rollerInterval_eq_iInter_containing`,
  `Papers.arxiv_2403_16360.sepHalfspaces_rollerInterval_eq`,
  `Papers.arxiv_2403_16360.no_facingTriple_sepHalfspaces_rollerInterval`: §2.4 halfspace
  tripartition of `HalfspaceIdx V` relative to `I ⊆ Roller V`, interval characterization, and
  absence of facing triples.
- `Papers.arxiv_2403_16360.intGridVertex`, `Papers.arxiv_2403_16360.intGridCubeSet`,
  `Papers.arxiv_2403_16360.isMedianCubeSet_intGridCubeSet`,
  `Papers.arxiv_2403_16360.activeCoords_intGridCubeSet`,
  `Papers.arxiv_2403_16360.mem_roller_intGridCubeSet_iff`,
  `Papers.arxiv_2403_16360.bcgnw_exists_isClosedEmbedding_isometry_rollerInterval`,
  `Papers.arxiv_2403_16360.bcgnw_exists_isometry_rollerInterval`: integer grid model
  $\mathbb{Z}^D$, characterization of its Roller compactification, and BCGNW isometric embedding of
  Roller intervals.
- `Papers.arxiv_2403_16360.rollerEndpoints_rollerInterval_equiv`,
  `Papers.arxiv_2403_16360.rollerEndpoints_rollerInterval_ncard`: finiteness and $2^N$
  ($0 \le N \le D$) cardinality and hypercube equivalence for interval endpoints.

## Source correspondence (`LeConte.tex`)

- Section 2.4 (`LeConte.tex:314-325`): `sepHalfspaces_disjoint_containing`,
  `sepHalfspaces_disjoint_disjoint`, `containingHalfspaces_disjoint_disjoint`,
  `sepHalfspaces_union_containing_union_disjoint`, `disjointHalfspaces_eq_flip_containing`,
  `rollerInterval_eq_iInter_containing`, `sepHalfspaces_rollerInterval_eq`,
  `no_facingTriple_sepHalfspaces_rollerInterval`.
- Section 2.4 (`LeConte.tex:329-333`): `intGridVertex`, `intGridCubeSet`,
  `isMedianCubeSet_intGridCubeSet`, `mem_roller_intGridCubeSet_iff`,
  `bcgnw_exists_isClosedEmbedding_isometry_rollerInterval`, `bcgnw_exists_isometry_rollerInterval`.
- Section 2.4 (`LeConte.tex:335-337`): `rollerEndpoints_rollerInterval_equiv`,
  `rollerEndpoints_rollerInterval_ncard`.

## Formalization notes

None.
-/

public section

open Set Topology
open scoped ENNReal

open PaperLib
open PaperLib.Wallspace

namespace Papers.arxiv_2403_16360

/-! ### Section 2.4: Halfspace partition and facing-triple obstruction -/

section HalfspacePartition

variable {H : Type*}

/-- Separating halfspaces and containing halfspaces of `I ⊆ Roller V` are disjoint. -/
theorem sepHalfspaces_disjoint_containing (V : Set (H → Bool)) (I : Set (Roller V)) :
    Disjoint (sepHalfspaces V I) (containingHalfspaces V I) := by
  rw [Set.disjoint_left]
  intro p hpsep hpcont
  rw [mem_sepHalfspaces_iff] at hpsep
  rw [mem_containingHalfspaces_iff] at hpcont
  obtain ⟨u, hup, huI⟩ := hpsep.2
  rw [rollerHalfspace_flip_eq_compl] at hup
  exact hup (hpcont huI)

/-- Separating halfspaces and disjoint halfspaces of `I ⊆ Roller V` are disjoint. -/
theorem sepHalfspaces_disjoint_disjoint (V : Set (H → Bool)) (I : Set (Roller V)) :
    Disjoint (sepHalfspaces V I) (disjointHalfspaces V I) := by
  rw [Set.disjoint_left]
  intro p hpsep hpdisj
  rw [mem_sepHalfspaces_iff] at hpsep
  rw [mem_disjointHalfspaces_iff] at hpdisj
  obtain ⟨u, hup, huI⟩ := hpsep.1
  exact Set.disjoint_left.mp hpdisj hup huI

/-- For nonempty `I ⊆ Roller V`, containing and disjoint halfspaces are disjoint. -/
theorem containingHalfspaces_disjoint_disjoint (V : Set (H → Bool)) {I : Set (Roller V)}
    (hI : I.Nonempty) : Disjoint (containingHalfspaces V I) (disjointHalfspaces V I) := by
  rw [Set.disjoint_left]
  intro p hpcont hpdisj
  rw [mem_containingHalfspaces_iff] at hpcont
  rw [mem_disjointHalfspaces_iff] at hpdisj
  obtain ⟨u, huI⟩ := hI
  exact Set.disjoint_left.mp hpdisj (hpcont huI) huI

/-- The separating, containing, and disjoint halfspaces cover `HalfspaceIdx V`
(`LeConte.tex:322`). -/
theorem sepHalfspaces_union_containing_union_disjoint (V : Set (H → Bool))
    (I : Set (Roller V)) :
    sepHalfspaces V I ∪ containingHalfspaces V I ∪ disjointHalfspaces V I = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_sepHalfspaces_iff, mem_containingHalfspaces_iff,
    mem_disjointHalfspaces_iff, Set.mem_univ, iff_true]
  by_cases h1 : (rollerHalfspace V p ∩ I).Nonempty
  · by_cases h2 : (rollerHalfspace V (halfspaceFlip p) ∩ I).Nonempty
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · refine Or.inl (Or.inr fun u huI ↦ ?_)
      by_contra hu
      rw [← Set.mem_compl_iff, ← rollerHalfspace_flip_eq_compl] at hu
      exact h2 ⟨u, hu, huI⟩
  · refine Or.inr (Set.disjoint_left.mpr fun u hup huI ↦ h1 ⟨u, hup, huI⟩)

/-- A halfspace is disjoint from `I` iff its complement contains `I` (`LeConte.tex:320`). -/
theorem disjointHalfspaces_eq_flip_containing {V : Set (H → Bool)} {I : Set (Roller V)}
    {p : HalfspaceIdx V} :
    p ∈ disjointHalfspaces V I ↔ halfspaceFlip p ∈ containingHalfspaces V I := by
  simp only [mem_disjointHalfspaces_iff, mem_containingHalfspaces_iff,
    rollerHalfspace_flip_eq_compl]
  rw [Set.disjoint_left]
  exact ⟨fun h u huI hup ↦ h hup huI, fun h u hup huI ↦ h huI hup⟩

/-- `sepHalfspaces V I` is invariant under `halfspaceFlip`. -/
theorem sepHalfspaces_mem_flip_iff {V : Set (H → Bool)} {I : Set (Roller V)}
    {p : HalfspaceIdx V} :
    halfspaceFlip p ∈ sepHalfspaces V I ↔ p ∈ sepHalfspaces V I := by
  simp only [mem_sepHalfspaces_iff, halfspaceFlip_flip]
  exact and_comm

/-- Halfspace-intersection characterization of `rollerInterval x y` (`LeConte.tex:324`). -/
theorem rollerInterval_eq_iInter_containing {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y : Roller V) :
    rollerInterval x y = ⋂ p ∈ containingHalfspaces V {x, y}, rollerHalfspace V p := by
  ext z
  rw [mem_rollerInterval_iff_forall_halfspace, Set.mem_iInter₂]
  constructor
  · intro hz p hp
    rw [mem_containingHalfspaces_iff] at hp
    exact hz p (hp (Set.mem_insert x {y})) (hp (Set.mem_insert_of_mem x rfl))
  · intro hz p hx hy
    apply hz p
    rw [mem_containingHalfspaces_iff]
    rintro u (rfl | hu)
    · exact hx
    · rwa [Set.mem_singleton_iff.mp hu]

/-- Containing halfspaces of `rollerInterval x y` agree with those of `{x, y}`. -/
theorem containingHalfspaces_rollerInterval_eq {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y : Roller V) :
    containingHalfspaces V (rollerInterval x y) = containingHalfspaces V {x, y} := by
  ext p
  simp only [mem_containingHalfspaces_iff]
  constructor
  · intro hp u hu
    rcases hu with rfl | hu
    · exact hp (left_mem_rollerInterval u y)
    · rw [Set.mem_singleton_iff.mp hu]
      exact hp (right_mem_rollerInterval x y)
  · intro hp z hz
    rw [rollerInterval_eq_iInter_containing] at hz
    exact Set.mem_iInter₂.mp hz p (mem_containingHalfspaces_iff.mpr hp)

/-- Disjoint halfspaces of `rollerInterval x y` agree with those of `{x, y}`. -/
theorem disjointHalfspaces_rollerInterval_eq {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y : Roller V) :
    disjointHalfspaces V (rollerInterval x y) = disjointHalfspaces V {x, y} := by
  ext p
  rw [disjointHalfspaces_eq_flip_containing, disjointHalfspaces_eq_flip_containing,
    containingHalfspaces_rollerInterval_eq]

/-- A halfspace separates points of `rollerInterval x y` iff it separates `x` and `y`
(`LeConte.tex:324`). -/
theorem sepHalfspaces_rollerInterval_eq {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x y : Roller V} {p : HalfspaceIdx V} :
    p ∈ sepHalfspaces V (rollerInterval x y) ↔
      (x ∈ rollerHalfspace V p ∧ y ∉ rollerHalfspace V p) ∨
        (x ∉ rollerHalfspace V p ∧ y ∈ rollerHalfspace V p) := by
  rw [mem_sepHalfspaces_iff]
  constructor
  · rintro ⟨⟨u, hup, huI⟩, ⟨v, hvp, hvI⟩⟩
    rw [rollerHalfspace_flip_eq_compl] at hvp
    by_cases hx : x ∈ rollerHalfspace V p <;> by_cases hy : y ∈ rollerHalfspace V p
    · exact absurd (mem_rollerInterval_iff_forall_halfspace.mp hvI p hx hy) hvp
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · have hfx : x ∈ rollerHalfspace V (halfspaceFlip p) := by
        rwa [rollerHalfspace_flip_eq_compl]
      have hfy : y ∈ rollerHalfspace V (halfspaceFlip p) := by
        rwa [rollerHalfspace_flip_eq_compl]
      have hu_flip : u ∈ rollerHalfspace V (halfspaceFlip p) :=
        mem_rollerInterval_iff_forall_halfspace.mp huI (halfspaceFlip p) hfx hfy
      rw [rollerHalfspace_flip_eq_compl] at hu_flip
      exact absurd hup hu_flip
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨⟨x, hx, left_mem_rollerInterval x y⟩,
        ⟨y, ?_, right_mem_rollerInterval x y⟩⟩
      rwa [rollerHalfspace_flip_eq_compl]
    · refine ⟨⟨y, hy, right_mem_rollerInterval x y⟩,
        ⟨x, ?_, left_mem_rollerInterval x y⟩⟩
      rwa [rollerHalfspace_flip_eq_compl]

/-- Separating halfspaces of a Roller interval contain no facing triple (`LeConte.tex:324`). -/
theorem no_facingTriple_sepHalfspaces_rollerInterval {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y : Roller V) :
    ∀ p ∈ sepHalfspaces V (rollerInterval x y),
      ∀ q ∈ sepHalfspaces V (rollerInterval x y),
        ∀ r ∈ sepHalfspaces V (rollerInterval x y),
          ¬ IsFacingTriple V p q r := by
  intro p hp q hq r hr hft
  rw [isFacingTriple_iff] at hft
  have hp' := sepHalfspaces_rollerInterval_eq.mp hp
  have hq' := sepHalfspaces_rollerInterval_eq.mp hq
  have hr' := sepHalfspaces_rollerInterval_eq.mp hr
  have not_both : ∀ ⦃a b : HalfspaceIdx V⦄, IsFacing V a b →
      ∀ z : Roller V, z ∉ rollerHalfspace V a → z ∉ rollerHalfspace V b → False := by
    intro a b hab z hza hzb
    rw [isFacing_iff_roller] at hab
    rw [← Set.mem_compl_iff, ← rollerHalfspace_flip_eq_compl] at hza hzb
    exact Set.disjoint_left.mp hab.2 hza hzb
  rcases hp' with ⟨_, hpy⟩ | ⟨hpx, _⟩ <;>
    rcases hq' with ⟨_, hqy⟩ | ⟨hqx, _⟩ <;>
    rcases hr' with ⟨_, hry⟩ | ⟨hrx, _⟩
  · exact not_both hft.1 y hpy hqy
  · exact not_both hft.1 y hpy hqy
  · exact not_both hft.2.2 y hpy hry
  · exact not_both hft.2.1 x hqx hrx
  · exact not_both hft.2.1 y hqy hry
  · exact not_both hft.2.2 x hpx hrx
  · exact not_both hft.1 x hpx hqx
  · exact not_both hft.1 x hpx hqx

end HalfspacePartition

/-! ### Integer grid model and BCGNW Theorem via Infinite Dilworth -/

section BCGNW

/-- Canonical vertex embedding `ℤ^D → ((Fin D × ℤ) → Bool)` sending `f` to the indicator
`fun (i, n) ↦ decide (n ≤ f i)`. -/
def intGridVertex (D : ℕ) (f : Fin D → ℤ) : (Fin D × ℤ) → Bool :=
  fun p ↦ decide (p.2 ≤ f p.1)

lemma intGridVertex_def (D : ℕ) (f : Fin D → ℤ) :
    intGridVertex D f = fun p ↦ decide (p.2 ≤ f p.1) := by rfl

@[simp, grind =] lemma intGridVertex_apply (D : ℕ) (f : Fin D → ℤ) (p : Fin D × ℤ) :
    intGridVertex D f p = decide (p.2 ≤ f p.1) := by rfl

lemma intGridVertex_apply_pair (D : ℕ) (f : Fin D → ℤ) (i : Fin D) (n : ℤ) :
    intGridVertex D f (i, n) = decide (n ≤ f i) := by rfl

/-- The median cube vertex set of the `D`-dimensional integer grid `ℤ^D` inside
`((Fin D × ℤ) → Bool)`. -/
def intGridCubeSet (D : ℕ) : Set ((Fin D × ℤ) → Bool) :=
  Set.range (intGridVertex D)

lemma intGridCubeSet_def (D : ℕ) :
    intGridCubeSet D = Set.range (intGridVertex D) := by rfl

@[simp, grind =] lemma mem_intGridCubeSet_iff {D : ℕ} {v : (Fin D × ℤ) → Bool} :
    v ∈ intGridCubeSet D ↔ ∃ f : Fin D → ℤ, intGridVertex D f = v := by
  exact Iff.rfl

private lemma bool_median3_decide_le (n a b c : ℤ) :
    Bool.median3 (decide (n ≤ a)) (decide (n ≤ b)) (decide (n ≤ c)) =
      decide (n ≤ min (max a b) (min (max b c) (max c a))) := by
  by_cases ha : n ≤ a <;> by_cases hb : n ≤ b <;> by_cases hc : n ≤ c
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · simp [ha, hb, hc]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]

private lemma flipCoord_intGridVertex_succ {D : ℕ} (f : Fin D → ℤ) (i : Fin D) :
    CubicalComplex.flipCoord (intGridVertex D f) (i, f i + 1) =
      intGridVertex D (Function.update f i (f i + 1)) := by
  ext ⟨j, m⟩
  by_cases hjm : (j, m) = (i, f i + 1)
  · cases hjm
    simp [CubicalComplex.flipCoord_self, intGridVertex_apply]
  · rw [CubicalComplex.flipCoord_ne _ hjm]
    simp only [intGridVertex_apply]
    by_cases hji : j = i
    · subst hji
      have hm : m ≠ f j + 1 := fun heq ↦ hjm (Prod.ext rfl heq)
      simp only [Function.update_self, decide_eq_decide]
      omega
    · simp [Function.update_of_ne hji]

private lemma flipCoord_intGridVertex_pred {D : ℕ} (f : Fin D → ℤ) (i : Fin D) :
    CubicalComplex.flipCoord (intGridVertex D f) (i, f i) =
      intGridVertex D (Function.update f i (f i - 1)) := by
  ext ⟨j, m⟩
  by_cases hjm : (j, m) = (i, f i)
  · cases hjm
    simp [CubicalComplex.flipCoord_self, intGridVertex_apply]
  · rw [CubicalComplex.flipCoord_ne _ hjm]
    simp only [intGridVertex_apply]
    by_cases hji : j = i
    · subst hji
      have hm : m ≠ f j := fun heq ↦ hjm (Prod.ext rfl heq)
      simp only [Function.update_self, decide_eq_decide]
      omega
    · simp [Function.update_of_ne hji]

/-- The integer grid `intGridCubeSet D` is a median cube set. -/
theorem isMedianCubeSet_intGridCubeSet (D : ℕ) :
    CubicalComplex.IsMedianCubeSet (intGridCubeSet D) where
  isMedianClosed := by
    rintro _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨fun i ↦ min (max (f i) (g i)) (min (max (g i) (h i)) (max (h i) (f i))), ?_⟩
    ext ⟨i, n⟩
    simp only [intGridVertex_apply, Subcube.median_apply]
    exact (bool_median3_decide_le n (f i) (g i) (h i)).symm
  finite_diffSet := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    have hsub : CubicalComplex.diffSet (intGridVertex D f) (intGridVertex D g) ⊆
        ⋃ i : Fin D, (fun n ↦ (i, n)) '' Set.Ioc (min (f i) (g i)) (max (f i) (g i)) := by
      rintro ⟨i, n⟩ hn
      rw [CubicalComplex.mem_diffSet_iff, intGridVertex_apply, intGridVertex_apply] at hn
      refine Set.mem_iUnion.mpr ⟨i, n, ⟨?_, ?_⟩, rfl⟩ <;>
        · by_contra hnot
          have heq : decide (n ≤ f i) = decide (n ≤ g i) := by
            by_cases hf : n ≤ f i <;> by_cases hg : n ≤ g i <;> simp_all
          exact hn heq
    exact (Set.finite_iUnion fun i ↦
      (Set.finite_Ioc (min (f i) (g i)) (max (f i) (g i))).image (fun n ↦ (i, n))).subset hsub
  exists_flip_mem := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ hne
    have hne_f : ∃ i : Fin D, f i ≠ g i := by
      by_contra hnot
      push Not at hnot
      exact hne (congrArg (intGridVertex D) (funext hnot))
    obtain ⟨i, hi⟩ := hne_f
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨(i, f i + 1), ?_, mem_intGridCubeSet_iff.mpr
        ⟨Function.update f i (f i + 1), (flipCoord_intGridVertex_succ f i).symm⟩⟩
      simp only [intGridVertex_apply, ne_eq, decide_eq_decide]
      omega
    · refine ⟨(i, f i), ?_, mem_intGridCubeSet_iff.mpr
        ⟨Function.update f i (f i - 1), (flipCoord_intGridVertex_pred f i).symm⟩⟩
      simp only [intGridVertex_apply, ne_eq, decide_eq_decide]
      omega

/-- Every coordinate `(i, n) : Fin D × ℤ` is active in `intGridCubeSet D`. -/
theorem activeCoords_intGridCubeSet (D : ℕ) :
    CubicalComplex.activeCoords (intGridCubeSet D) = Set.univ := by
  ext ⟨i, n⟩
  simp only [CubicalComplex.mem_activeCoords_iff, Set.mem_univ, iff_true]
  refine ⟨intGridVertex D (fun _ ↦ n - 1), ⟨fun _ ↦ n - 1, rfl⟩,
    intGridVertex D (fun _ ↦ n), ⟨fun _ ↦ n, rfl⟩, ?_⟩
  simp [intGridVertex_apply]

/-- Characterization of points in the Roller compactification `_root_.closure (intGridCubeSet D)`:
monotone (antitone-in-threshold) Boolean functions along each coordinate `i : Fin D`. -/
theorem mem_roller_intGridCubeSet_iff {D : ℕ} {w : (Fin D × ℤ) → Bool} :
    w ∈ _root_.closure (intGridCubeSet D) ↔
      ∀ i : Fin D, ∀ n₁ n₂ : ℤ, n₁ ≤ n₂ → w (i, n₂) = true → w (i, n₁) = true := by
  classical
  constructor
  · intro hw i n₁ n₂ h12 hw2
    by_contra hw1
    let U : Set ((Fin D × ℤ) → Bool) :=
      ((fun f ↦ f (i, n₂)) ⁻¹' {true}) ∩ ((fun f ↦ f (i, n₁)) ⁻¹' {w (i, n₁)})
    have hUopen : IsOpen U :=
      ((isOpen_discrete _).preimage (continuous_apply (i, n₂))).inter
        ((isOpen_discrete _).preimage (continuous_apply (i, n₁)))
    obtain ⟨v, ⟨hv2, hv1⟩, hvV⟩ := mem_closure_iff.mp hw U hUopen ⟨hw2, rfl⟩
    obtain ⟨f, rfl⟩ := mem_intGridCubeSet_iff.mp hvV
    simp only [Set.mem_preimage, Set.mem_singleton_iff, intGridVertex_apply,
      decide_eq_true_eq] at hv2 hv1
    have hv1_f : intGridVertex D f (i, n₁) = false := by
      cases h : w (i, n₁)
      · simpa [intGridVertex_apply, h] using hv1
      · exact absurd h hw1
    simp only [intGridVertex_apply, decide_eq_false_iff_not] at hv1_f
    exact hv1_f (h12.trans hv2)
  · intro hanti
    rw [mem_closure_iff]
    intro O hO hwO
    obtain ⟨F, t, ht, hFsub⟩ := Filter.mem_pi'.mp (nhds_pi (a := w) ▸ hO.mem_nhds hwO)
    let A (i : Fin D) : Finset ℤ := (F.filter fun p ↦ p.1 = i).image Prod.snd
    let S (i : Fin D) : Finset ℤ := (A i).filter fun n ↦ w (i, n) = true
    let f : Fin D → ℤ := fun i ↦
      if hS : (S i).Nonempty then (S i).max' hS
      else if hA : (A i).Nonempty then (A i).min' hA - 1
      else 0
    refine ⟨intGridVertex D f, hFsub ?_, mem_intGridCubeSet_iff.mpr ⟨f, rfl⟩⟩
    intro p hpF
    rcases p with ⟨i, n⟩
    have hnA : n ∈ A i :=
      Finset.mem_image.mpr ⟨(i, n), Finset.mem_filter.mpr ⟨hpF, rfl⟩, rfl⟩
    have hmem : intGridVertex D f (i, n) = w (i, n) := by
      rw [intGridVertex_apply]
      dsimp only [f]
      split_ifs with hS hA
      · have hm : (S i).max' hS ∈ S i := Finset.max'_mem (S i) hS
        have hwm : w (i, (S i).max' hS) = true := (Finset.mem_filter.mp hm).2
        cases hwn : w (i, n)
        · simp only [decide_eq_false_iff_not]
          intro hle
          have htr := hanti i n ((S i).max' hS) hle hwm
          rw [hwn] at htr
          exact Bool.false_ne_true htr
        · have hnS : n ∈ S i := Finset.mem_filter.mpr ⟨hnA, hwn⟩
          simp only [decide_eq_true_eq]
          exact Finset.le_max' (S i) n hnS
      · have hwf : w (i, n) = false := by
          by_contra hne
          have hwt : w (i, n) = true := Bool.eq_true_of_not_eq_false hne
          exact hS ⟨n, Finset.mem_filter.mpr ⟨hnA, hwt⟩⟩
        have hmin : (A i).min' hA ≤ n := Finset.min'_le (A i) n hnA
        simp only [hwf, decide_eq_false_iff_not]
        omega
      · exact absurd ⟨n, hnA⟩ hA
    rw [hmem]
    exact mem_of_mem_nhds (ht (i, n))

/-- Every `w : Roller (intGridCubeSet D)` is antitone in the `ℤ`-coordinate. -/
theorem roller_intGridCubeSet_antitone {D : ℕ} (w : Roller (intGridCubeSet D)) {i : Fin D}
    {n₁ n₂ : ℤ} (h : n₁ ≤ n₂) : w (i, n₂) = true → w (i, n₁) = true :=
  mem_roller_intGridCubeSet_iff.mp w.mem_closure' i n₁ n₂ h

private lemma mem_cubeWallspace_halfspace_local {H : Type*} {V : Set (H → Bool)}
    {h : CubicalComplex.activeCoords V} {b : Bool} {v : V} :
    v ∈ IndexedWallspace.halfspace (cubeWallspace V) h b ↔ v.1 ∈ cubeHalfspace V (h, b) := by
  cases b
  · rw [Wallspace.IndexedWallspace.halfspace_false, cubeWallspace_wall, mem_cubeWall_left_iff,
      mem_cubeHalfspace_iff]
    exact ⟨fun hv ↦ ⟨v.2, hv⟩, fun hv ↦ hv.2⟩
  · rw [Wallspace.IndexedWallspace.halfspace_true, cubeWallspace_wall, mem_cubeWall_right_iff,
      mem_cubeHalfspace_iff]
    exact ⟨fun hv ↦ ⟨v.2, hv⟩, fun hv ↦ hv.2⟩

private lemma cubeHalfspace_inj_local {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {p q : HalfspaceIdx V}
    (heq : cubeHalfspace V p = cubeHalfspace V q) : p = q := by
  have heq' : IndexedWallspace.halfspace (cubeWallspace V) p.1 p.2 =
      IndexedWallspace.halfspace (cubeWallspace V) q.1 q.2 := by
    ext v
    simp only [mem_cubeWallspace_halfspace_local]
    exact Set.ext_iff.mp heq v.1
  have hij := (cubeWallspace_isReducedBipartitionWallspace V).halfspace_injective heq'
  exact Prod.ext hij.1 hij.2

private structure IntervalHalfspace {H : Type*} (V : Set (H → Bool)) (x y : Roller V) where
  idx : HalfspaceIdx V
  mem_left : x ∈ rollerHalfspace V idx
  notMem_right : y ∉ rollerHalfspace V idx

private lemma intervalHalfspace_ext {H : Type*} {V : Set (H → Bool)} {x y : Roller V}
    {p q : IntervalHalfspace V x y} (h : p.idx = q.idx) : p = q := by
  rcases p with ⟨idx, hp1, hp2⟩
  rcases q with ⟨idx', hq1, hq2⟩
  dsimp only at h
  subst h
  rfl

private instance instPartialOrderIntervalHalfspace {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y : Roller V) :
    PartialOrder (IntervalHalfspace V x y) where
  le p q := cubeHalfspace V p.idx ⊆ cubeHalfspace V q.idx
  le_refl _ := Subset.rfl
  le_trans _ _ _ hpq hqr := hpq.trans hqr
  le_antisymm p q hpq hqp :=
    intervalHalfspace_ext (cubeHalfspace_inj_local (Subset.antisymm hpq hqp))

private lemma intervalHalfspace_fst_injective {H : Type*} {V : Set (H → Bool)}
    {x y : Roller V} :
    Function.Injective (fun p : IntervalHalfspace V x y ↦ p.idx.1.1) := by
  intro p q hpq
  have hpq' : p.idx.1.1 = q.idx.1.1 := hpq
  have h1 : p.idx.1 = q.idx.1 := Subtype.ext hpq'
  have hp2 : p.idx.2 = x p.idx.1.1 := (mem_rollerHalfspace_iff.mp p.mem_left).symm
  have hq2 : q.idx.2 = x q.idx.1.1 := (mem_rollerHalfspace_iff.mp q.mem_left).symm
  exact intervalHalfspace_ext (Prod.ext h1 (hp2.trans ((congrArg x hpq').trans hq2.symm)))

private lemma areTransverse_of_incomparable {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x y : Roller V}
    {p q : IntervalHalfspace V x y} (hpq : ¬ (p ≤ q)) (hqp : ¬ (q ≤ p)) :
    AreTransverse V p.idx q.idx := by
  have hne : q.idx ≠ p.idx := fun heq ↦ hpq (by rw [intervalHalfspace_ext heq.symm])
  have hflip : q.idx ≠ halfspaceFlip p.idx := fun heq ↦ by
    have hxq : x ∈ rollerHalfspace V (halfspaceFlip p.idx) := heq ▸ q.mem_left
    rw [rollerHalfspace_flip_eq_compl] at hxq
    exact hxq p.mem_left
  rcases halfspace_dichotomy p.idx q.idx hne hflip with h | h | h | h | h
  · exact h
  · exact absurd h hqp
  · exact absurd h hpq
  · exfalso
    have hdisj : Disjoint (rollerHalfspace V (halfspaceFlip p.idx))
        (rollerHalfspace V (halfspaceFlip q.idx)) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
        rollerHalfspace_inter_nonempty_iff, Set.not_nonempty_iff_eq_empty,
        ← Set.disjoint_iff_inter_eq_empty]
      exact h
    have hyp : y ∈ rollerHalfspace V (halfspaceFlip p.idx) := by
      rw [rollerHalfspace_flip_eq_compl]; exact p.notMem_right
    have hyq : y ∈ rollerHalfspace V (halfspaceFlip q.idx) := by
      rw [rollerHalfspace_flip_eq_compl]; exact q.notMem_right
    exact Set.disjoint_left.mp hdisj hyp hyq
  · exfalso
    have hdisj : Disjoint (rollerHalfspace V p.idx) (rollerHalfspace V q.idx) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
        rollerHalfspace_inter_nonempty_iff, Set.not_nonempty_iff_eq_empty,
        ← Set.disjoint_iff_inter_eq_empty]
      exact h
    exact Set.disjoint_left.mp hdisj p.mem_left q.mem_left

private lemma hasBoundedAntichainWidth_intervalHalfspace {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D) (x y : Roller V) :
    Order.HasBoundedAntichainWidth (IntervalHalfspace V x y) D := by
  classical
  have _ : Nonempty V := (nonempty_roller_iff.mp ⟨x⟩).to_subtype
  intro A hA
  let S : Finset (HalfspaceIdx V) := A.image IntervalHalfspace.idx
  have hinj : Function.Injective (IntervalHalfspace.idx (V := V) (x := x) (y := y)) :=
    fun _ _ h ↦ intervalHalfspace_ext h
  have hSpair : (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hpq : p ≠ q := fun heq ↦ hab (heq ▸ rfl)
    exact areTransverse_of_incomparable (fun hle ↦ hA hp hq hpq hle)
      (fun hle ↦ hA hq hp hpq.symm hle)
  rw [← Finset.card_image_of_injective A hinj]
  exact hasDimAtMost_iff_transverse_le.mp hdim S hSpair

private lemma finite_Icc_intervalHalfspace {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x y : Roller V}
    (u v : IntervalHalfspace V x y) : (Set.Icc u v).Finite := by
  by_cases huv : u ≤ v
  · obtain ⟨a, ha⟩ := cubeHalfspace_nonempty V u.idx
    obtain ⟨b, hb⟩ := cubeHalfspace_nonempty V (halfspaceFlip v.idx)
    have haV : a ∈ V := cubeHalfspace_subset V u.idx ha
    have hbV : b ∈ V := cubeHalfspace_subset V (halfspaceFlip v.idx) hb
    have hsub : (fun p : IntervalHalfspace V x y ↦ p.idx.1.1) '' Set.Icc u v ⊆
        CubicalComplex.diffSet a b := by
      rintro _ ⟨p, ⟨hup, hpv⟩, rfl⟩
      rw [CubicalComplex.mem_diffSet_iff]
      have hap : a ∈ cubeHalfspace V p.idx := hup ha
      have hbp : b ∉ cubeHalfspace V p.idx := fun hbp_in ↦
        Set.disjoint_left.mp (cubeHalfspace_disjoint_flip V v.idx) (hpv hbp_in) hb
      intro heq
      apply hbp
      refine mem_cubeHalfspace_iff.mpr ⟨hbV, ?_⟩
      rw [← heq]
      exact (mem_cubeHalfspace_iff.mp hap).2
    exact Set.Finite.of_finite_image
      ((CubicalComplex.IsMedianCubeSet.finite_diffSet haV hbV).subset hsub)
      intervalHalfspace_fst_injective.injOn
  · have hemp : Set.Icc u v = ∅ := Set.Icc_eq_empty huv
    rw [hemp]
    exact Set.finite_empty

private lemma finset_chain_exists_max {P : Type*} [PartialOrder P] {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ (Finset.mem_singleton.mp hx).le⟩
    · obtain ⟨m, hm, hm_max⟩ :=
        ih (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hs_ne
      rcases hs.total (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        exacts [ham, hm_max x hxs]
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        exacts [le_rfl, (hm_max x hxs).trans hma]

private lemma finset_chain_exists_min {P : Type*} [PartialOrder P] {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ (Finset.mem_singleton.mp hx).symm.le⟩
    · obtain ⟨m, hm, hm_min⟩ :=
        ih (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hs_ne
      rcases hs.total (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) with ham | hma
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        exacts [le_rfl, ham.trans (hm_min x hxs)]
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        exacts [hma, hm_min x hxs]

private lemma exists_chain_embed_int {P : Type*} [PartialOrder P]
    (hfin : ∀ u v : P, (Set.Icc u v).Finite) {S : Set P} (hS : IsChain (· ≤ ·) S) :
    ∃ g : S → ℤ, StrictAnti g ∧
      ∀ ⦃a b : S⦄ ⦃n : ℤ⦄, g b ≤ n → n ≤ g a → ∃ c : S, g c = n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨isEmptyElim, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩
  let p₀ : S := ⟨hne.some, hne.some_mem⟩
  let g : S → ℤ := fun p ↦
    if p₀ ≤ p then -((S ∩ Set.Ioc p₀.1 p.1).ncard : ℤ)
    else ((S ∩ Set.Ioc p.1 p₀.1).ncard : ℤ)
  have hIoc_fin : ∀ u v : P, (S ∩ Set.Ioc u v).Finite := fun u v ↦
    (hfin u v).subset (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self)
  have hIoc_split : ∀ ⦃u v w : S⦄, u ≤ v → v ≤ w →
      (S ∩ Set.Ioc u.1 w.1).ncard =
        (S ∩ Set.Ioc u.1 v.1).ncard + (S ∩ Set.Ioc v.1 w.1).ncard := by
    intro u v w huv hvw
    have hdisj : Disjoint (S ∩ Set.Ioc u.1 v.1) (S ∩ Set.Ioc v.1 w.1) := by
      rw [Set.disjoint_left]
      intro q hq1 hq2
      exact absurd hq1.2.2 (not_le_of_gt hq2.2.1)
    have hun : S ∩ Set.Ioc u.1 w.1 = (S ∩ Set.Ioc u.1 v.1) ∪ (S ∩ Set.Ioc v.1 w.1) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_union]
      constructor
      · rintro ⟨hqS, huq, hqw⟩
        rcases hS.total hqS v.2 with hqv | hvq
        · exact Or.inl ⟨hqS, huq, hqv⟩
        · by_cases heq : q = v.1
          · exact Or.inl ⟨hqS, huq, heq.le⟩
          · exact Or.inr ⟨hqS, lt_of_le_of_ne hvq (Ne.symm heq), hqw⟩
      · rintro (⟨hqS, huq, hqv⟩ | ⟨hqS, hvq, hqw⟩)
        · exact ⟨hqS, huq, hqv.trans hvw⟩
        · exact ⟨hqS, lt_of_le_of_lt huv hvq, hqw⟩
    rw [hun, Set.ncard_union_eq hdisj (hIoc_fin u.1 v.1) (hIoc_fin v.1 w.1)]
  have hdiff : ∀ ⦃a b : S⦄, a < b → g a - g b = ((S ∩ Set.Ioc a.1 b.1).ncard : ℤ) := by
    intro a b hab
    by_cases hp₀a : p₀ ≤ a
    · have hp₀b : p₀ ≤ b := hp₀a.trans hab.le
      dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp₀a h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp₀b h), hIoc_split hp₀a hab.le]
      omega
    · have hap₀ : a ≤ p₀ := (hS.total a.2 p₀.2).resolve_right hp₀a
      by_cases hp₀b : p₀ ≤ b
      · dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp₀a),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp₀b h), hIoc_split hap₀ hp₀b]
        omega
      · have hbp₀ : b ≤ p₀ := (hS.total b.2 p₀.2).resolve_right hp₀b
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp₀a),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp₀b), hIoc_split hab.le hbp₀]
        omega
  have hanti : StrictAnti g := by
    intro a b hab
    have hpos : 0 < (S ∩ Set.Ioc a.1 b.1).ncard :=
      (Set.ncard_pos (hIoc_fin a.1 b.1)).mpr ⟨b.1, b.2, hab, le_rfl⟩
    have hd := hdiff hab
    omega
  refine ⟨g, hanti, fun a b n hbn hna ↦ ?_⟩
  have hab : a ≤ b := by
    rcases hS.total a.2 b.2 with h | h
    · exact h
    · by_contra hnot
      have hba : b < a := lt_of_le_of_ne h (fun heq ↦ hnot (heq ▸ le_rfl))
      exact absurd (hbn.trans hna) (not_le_of_gt (hanti hba))
  let T : Set S := {q : S | a ≤ q ∧ q ≤ b ∧ n ≤ g q}
  have hT_fin : T.Finite := by
    refine Set.Finite.of_finite_image ((hfin a.1 b.1).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨q, ⟨haq, hqb, _⟩, rfl⟩
    exact ⟨haq, hqb⟩
  have hT_ne : (hT_fin.toFinset).Nonempty := ⟨a, hT_fin.mem_toFinset.mpr ⟨le_rfl, hab, hna⟩⟩
  have hT_ch : IsChain (· ≤ ·) (hT_fin.toFinset : Set S) := fun p _ q _ _ ↦ hS.total p.2 q.2
  obtain ⟨c, hcT_fin, hcmax⟩ := finset_chain_exists_max hT_ch hT_ne
  have hcT : c ∈ T := hT_fin.mem_toFinset.mp hcT_fin
  rcases eq_or_lt_of_le hcT.2.2 with hce | hlt
  · exact ⟨c, hce.symm⟩
  · exfalso
    have hcb : c < b := lt_of_le_of_ne hcT.2.1 (fun heq ↦ by
      subst heq; exact absurd (hbn.trans_lt hlt) (lt_irrefl _))
    let U : Set S := {q : S | c < q ∧ q ≤ b}
    have hU_fin : U.Finite := by
      refine Set.Finite.of_finite_image ((hfin c.1 b.1).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨q, ⟨hcq, hqb⟩, rfl⟩
      exact ⟨hcq.le, hqb⟩
    have hU_ne : (hU_fin.toFinset).Nonempty := ⟨b, hU_fin.mem_toFinset.mpr ⟨hcb, le_rfl⟩⟩
    have hU_ch : IsChain (· ≤ ·) (hU_fin.toFinset : Set S) := fun p _ q _ _ ↦ hS.total p.2 q.2
    obtain ⟨d, hdU_fin, hdmin⟩ := finset_chain_exists_min hU_ch hU_ne
    have hdU : d ∈ U := hU_fin.mem_toFinset.mp hdU_fin
    have hIoc_cd : S ∩ Set.Ioc c.1 d.1 = {d.1} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hrS, hcr, hrd⟩
        have hrU : (⟨r, hrS⟩ : S) ∈ hU_fin.toFinset :=
          hU_fin.mem_toFinset.mpr ⟨hcr, hrd.trans hdU.2⟩
        exact le_antisymm hrd (hdmin _ hrU)
      · rintro rfl
        exact ⟨d.2, hdU.1, le_rfl⟩
    have hcd_diff := hdiff hdU.1
    rw [hIoc_cd, Set.ncard_singleton] at hcd_diff
    have hdT : d ∈ hT_fin.toFinset :=
      hT_fin.mem_toFinset.mpr ⟨hcT.1.trans hdU.1.le, hdU.2, by omega⟩
    exact absurd hdU.1 (not_lt_of_ge (hcmax d hdT))

private lemma bool_median3_decide_eq (a₁ a₂ a₃ b : Bool) :
    decide (Bool.median3 a₁ a₂ a₃ = b) =
      Bool.median3 (decide (a₁ = b)) (decide (a₂ = b)) (decide (a₃ = b)) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b <;> rfl

/-- **BCGNW Theorem** (`LeConte.tex:329-333`): every Roller interval in a `D`-dimensional median
cube set embeds via a median-preserving isometric closed embedding into the Roller compactification
of the `D`-dimensional integer grid `ℤ^D`. -/
theorem bcgnw_exists_isClosedEmbedding_median_isometry_rollerInterval {H : Type*}
    {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D)
    (x y : Roller V) :
    let _ := isMedianCubeSet_intGridCubeSet D
    ∃ φ : rollerInterval x y → Roller (intGridCubeSet D),
      Topology.IsClosedEmbedding φ ∧
        (∀ u v : rollerInterval x y, rollerDist (φ u) (φ v) = rollerDist u.1 v.1) ∧
        (∀ (u v w : rollerInterval x y)
          (hm : MedianAlgebra.median u.1 v.1 w.1 ∈ rollerInterval x y),
          φ ⟨MedianAlgebra.median u.1 v.1 w.1, hm⟩ =
            MedianAlgebra.median (φ u) (φ v) (φ w)) := by
  classical
  let _ : CubicalComplex.IsMedianCubeSet (intGridCubeSet D) := isMedianCubeSet_intGridCubeSet D
  have hwidth : Order.HasBoundedAntichainWidth (IntervalHalfspace V x y) D :=
    hasBoundedAntichainWidth_intervalHalfspace hdim x y
  obtain ⟨C, hC, hdisj, hcov⟩ := Order.exists_chain_family_of_hasBoundedAntichainWidth hwidth
  choose g hg_anti hg_conv using fun i : Fin D ↦
    exists_chain_embed_int (finite_Icc_intervalHalfspace (V := V) (x := x) (y := y)) (hC i)
  let φFun (u : rollerInterval x y) (q : Fin D × ℤ) : Bool :=
    decide ((∃ p : C q.1, u.1 ∈ rollerHalfspace V p.1.idx ∧ q.2 ≤ g q.1 p) ∨
      (∀ p : C q.1, q.2 < g q.1 p))
  have hφ_mem (u : rollerInterval x y) : φFun u ∈ _root_.closure (intGridCubeSet D) := by
    rw [mem_roller_intGridCubeSet_iff]
    intro i n₁ n₂ h12 h2
    simp only [φFun, decide_eq_true_eq] at h2 ⊢
    rcases h2 with ⟨p, hup, hnp⟩ | hall
    · exact Or.inl ⟨p, hup, h12.trans hnp⟩
    · exact Or.inr fun p ↦ lt_of_le_of_lt h12 (hall p)
  let φ (u : rollerInterval x y) : Roller (intGridCubeSet D) := ⟨φFun u, hφ_mem u⟩
  have hφ_at_g : ∀ (u : rollerInterval x y) (i : Fin D) (p₀ : C i),
      φ u (i, g i p₀) = decide (u.1 ∈ rollerHalfspace V p₀.1.idx) := by
    intro u i p₀
    simp only [φ, φFun, decide_eq_decide]
    constructor
    · rintro (⟨p, hup, hle⟩ | hall)
      · have hp_le : p ≤ p₀ := by
          rcases (hC i).total p.2 p₀.2 with h | h
          · exact h
          · by_contra hnot
            have hlt : p₀ < p := lt_of_le_of_ne h (fun heq ↦ hnot (heq ▸ le_rfl))
            exact absurd hle (not_le_of_gt (hg_anti i hlt))
        exact rollerHalfspace_subset_iff.mpr hp_le hup
      · exact absurd (hall p₀) (lt_irrefl _)
    · intro hup₀
      exact Or.inl ⟨p₀, hup₀, le_rfl⟩
  have hφ_off_g : ∀ (i : Fin D) (n : ℤ), n ∉ Set.range (g i) →
      (∀ u : rollerInterval x y, φ u (i, n) = true) ∨
        (∀ u : rollerInterval x y, φ u (i, n) = false) := by
    intro i n hnot
    by_cases hall : ∀ p : C i, n < g i p
    · exact Or.inl fun u ↦ by simp [φ, φFun, hall]
    · right
      intro u
      push Not at hall
      obtain ⟨p₁, hp₁⟩ := hall
      have hp₁_lt : g i p₁ < n := lt_of_le_of_ne hp₁ fun heq ↦ hnot ⟨p₁, heq⟩
      have hnone : ∀ p : C i, ¬ (n ≤ g i p) := fun p hle ↦ by
        obtain ⟨c, hc⟩ := hg_conv i hp₁_lt.le hle
        exact hnot ⟨c, hc⟩
      simp only [φ, φFun, decide_eq_false_iff_not, not_or, not_exists,
        not_and, not_forall]
      exact ⟨fun p _ ↦ hnone p, p₁, not_lt_of_ge hp₁_lt.le⟩
  have hdist : ∀ u v : rollerInterval x y, rollerDist (φ u) (φ v) = rollerDist u.1 v.1 := by
    intro u v
    let S₁ : Set (Fin D × ℤ) := {q : Fin D × ℤ | φ u q ≠ φ v q}
    let S₂ : Set (CubicalComplex.activeCoords V) := {h | u.1 h.1 ≠ v.1 h.1}
    let T : Set (IntervalHalfspace V x y) :=
      {p | (u.1 ∈ rollerHalfspace V p.idx) ≠ (v.1 ∈ rollerHalfspace V p.idx)}
    have hS₁_enc : rollerDist (φ u) (φ v) = S₁.encard := by
      rw [rollerDist_def]
      have himg : Subtype.val ''
          {q : CubicalComplex.activeCoords (intGridCubeSet D) | φ u q.1 ≠ φ v q.1} = S₁ := by
        ext q
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, S₁]
        exact ⟨by rintro ⟨q, _, hne, rfl⟩; exact hne,
          fun hne ↦ ⟨q, activeCoords_intGridCubeSet D ▸ trivial, hne, rfl⟩⟩
      rw [← himg, Subtype.val_injective.encard_image]
    have hS₂_enc : rollerDist u.1 v.1 = S₂.encard := rollerDist_def u.1 v.1
    let f₂ : T → S₂ := fun p ↦ ⟨p.1.idx.1, fun heq ↦ p.2 (by
      simp only [mem_rollerHalfspace_iff]
      exact eq_iff_iff.mpr (by rw [heq]))⟩
    have hf₂_bij : Function.Bijective f₂ := by
      refine ⟨fun p q heq ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
      · exact Subtype.ext (intervalHalfspace_fst_injective (congrArg (fun a : S₂ ↦ a.1.1) heq))
      · have hxy : x h.1 ≠ y h.1 := fun heq ↦ hh <| by
          have hx : x ∈ rollerHalfspace V (h, x h.1) := mem_rollerHalfspace_iff.mpr rfl
          have hy : y ∈ rollerHalfspace V (h, x h.1) := mem_rollerHalfspace_iff.mpr heq.symm
          have hu_mem := mem_rollerInterval_iff_forall_halfspace.mp u.2 (h, x h.1) hx hy
          have hv_mem := mem_rollerInterval_iff_forall_halfspace.mp v.2 (h, x h.1) hx hy
          exact (mem_rollerHalfspace_iff.mp hu_mem).trans (mem_rollerHalfspace_iff.mp hv_mem).symm
        let p : IntervalHalfspace V x y :=
          ⟨(h, x h.1), mem_rollerHalfspace_iff.mpr rfl,
            fun hy ↦ hxy (mem_rollerHalfspace_iff.mp hy).symm⟩
        have hpT : p ∈ T := by
          simp only [T, Set.mem_ofPred_eq, mem_rollerHalfspace_iff, ne_eq, eq_iff_iff]
          dsimp only [p]
          intro hiff
          apply hh
          cases hu : u.1 h.1 <;> cases hv : v.1 h.1 <;> cases hx : x h.1 <;> simp_all
        exact ⟨⟨p, hpT⟩, Subtype.ext (Subtype.ext rfl)⟩
    let SigmaT := Σ i : Fin D, {p : C i // (u.1 ∈ rollerHalfspace V p.1.idx) ≠
      (v.1 ∈ rollerHalfspace V p.1.idx)}
    let f₁ : SigmaT → S₁ := fun ⟨i, p⟩ ↦ ⟨(i, g i p.1), by
      change φ u (i, g i p.1) ≠ φ v (i, g i p.1)
      rw [hφ_at_g u i p.1, hφ_at_g v i p.1]
      intro hdec
      exact p.2 (eq_iff_iff.mpr (decide_eq_decide.mp hdec))⟩
    have hf₁_bij : Function.Bijective f₁ := by
      constructor
      · rintro ⟨i₁, ⟨p₁, hp₁⟩⟩ ⟨i₂, ⟨p₂, hp₂⟩⟩ heq
        have h1 : i₁ = i₂ := congrArg (fun a : S₁ ↦ a.1.1) heq
        subst h1
        have h2 : g i₁ p₁ = g i₁ p₂ := congrArg (fun a : S₁ ↦ a.1.2) heq
        have hp_eq : p₁ = p₂ := by
          by_contra hne
          rcases (hC i₁).total p₁.2 p₂.2 with hle | hle
          · exact absurd h2 (hg_anti i₁ (lt_of_le_of_ne hle hne)).ne'
          · exact absurd h2.symm (hg_anti i₁ (lt_of_le_of_ne hle (Ne.symm hne))).ne'
        subst hp_eq
        rfl
      · rintro ⟨⟨i, n⟩, hn⟩
        have hin_range : n ∈ Set.range (g i) := by
          by_contra hnot
          rcases hφ_off_g i n hnot with hc | hc
          · exact hn ((hc u).trans (hc v).symm)
          · exact hn ((hc u).trans (hc v).symm)
        obtain ⟨p, rfl⟩ := hin_range
        have hpT : (u.1 ∈ rollerHalfspace V p.1.idx) ≠ (v.1 ∈ rollerHalfspace V p.1.idx) := by
          intro hiff
          apply hn
          rw [hφ_at_g u i p, hφ_at_g v i p, decide_eq_decide]
          exact eq_iff_iff.mp hiff
        exact ⟨⟨i, ⟨p, hpT⟩⟩, rfl⟩
    let f₃ : SigmaT → T := fun ⟨i, p⟩ ↦ ⟨p.1.1, p.2⟩
    have hf₃_bij : Function.Bijective f₃ := by
      constructor
      · rintro ⟨i₁, ⟨p₁, hp₁⟩⟩ ⟨i₂, ⟨p₂, hp₂⟩⟩ heq
        have hpeq : p₁.1 = p₂.1 := congrArg Subtype.val heq
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) p₁.2 (hpeq ▸ p₂.2)
        subst hi
        have hpeq' : p₁ = p₂ := Subtype.ext hpeq
        subst hpeq'
        rfl
      · rintro ⟨p, hp⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ p)
        exact ⟨⟨i, ⟨⟨p, hi⟩, hp⟩⟩, rfl⟩
    let eS : S₁ ≃ S₂ :=
      (Equiv.ofBijective f₁ hf₁_bij).symm.trans
        ((Equiv.ofBijective f₃ hf₃_bij).trans (Equiv.ofBijective f₂ hf₂_bij))
    rw [hS₁_enc, hS₂_enc]
    exact Set.encard_congr eS
  have hcont : Continuous φ := by
    rw [isInducing_rollerToFun.continuous_iff]
    refine continuous_pi fun ⟨i, n⟩ ↦ ?_
    by_cases hrange : n ∈ Set.range (g i)
    · obtain ⟨p, rfl⟩ := hrange
      have hfun : (fun a : rollerInterval x y ↦ (Roller.toFun ∘ φ) a (i, g i p)) =
          fun u ↦ decide (u.1 p.1.idx.1.1 = p.1.idx.2) := by
        ext u
        simp only [Function.comp_apply, hφ_at_g u i p, mem_rollerHalfspace_iff]
      rw [hfun]
      have hcoord : Continuous fun u : rollerInterval x y ↦ u.1 p.1.idx.1.1 :=
        (continuous_apply p.1.idx.1.1).comp (isInducing_rollerToFun.continuous.comp
          continuous_subtype_val)
      exact (continuous_of_discreteTopology (α := Bool) (f := fun b ↦ decide (b = p.1.idx.2))).comp
        hcoord
    · rcases hφ_off_g i n hrange with hc | hc
      · exact continuous_const.congr fun u ↦ (hc u).symm
      · exact continuous_const.congr fun u ↦ (hc u).symm
  have hinj : Function.Injective φ := fun u v huv ↦ by
    have h0 : rollerDist u.1 v.1 = 0 := by
      rw [← hdist u v, huv, rollerDist_self]
    exact Subtype.ext ((rollerDist_eq_zero_iff u.1 v.1).mp h0)
  have _ : CompactSpace (rollerInterval x y) :=
    isCompact_iff_compactSpace.mp (isCompact_rollerInterval x y)
  have hce : Topology.IsClosedEmbedding φ := hcont.isClosedEmbedding hinj
  have hmed : ∀ (u v w : rollerInterval x y)
      (hm : MedianAlgebra.median u.1 v.1 w.1 ∈ rollerInterval x y),
      φ ⟨MedianAlgebra.median u.1 v.1 w.1, hm⟩ =
        MedianAlgebra.median (φ u) (φ v) (φ w) := by
    intro u v w hm
    ext ⟨i, n⟩
    rw [roller_median_apply]
    by_cases hrange : n ∈ Set.range (g i)
    · obtain ⟨p, rfl⟩ := hrange
      rw [hφ_at_g _ i p, hφ_at_g u i p, hφ_at_g v i p, hφ_at_g w i p]
      simp only [mem_rollerHalfspace_iff, roller_median_apply]
      exact bool_median3_decide_eq _ _ _ _
    · rcases hφ_off_g i n hrange with hc | hc
      · rw [hc _, hc u, hc v, hc w]; rfl
      · rw [hc _, hc u, hc v, hc w]; rfl
  exact ⟨φ, hce, hdist, hmed⟩

/-- **BCGNW Theorem** (closed-embedding + isometry form, `LeConte.tex:329-333`). -/
theorem bcgnw_exists_isClosedEmbedding_isometry_rollerInterval {H : Type*}
    {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D)
    (x y : Roller V) :
    ∃ φ : rollerInterval x y → Roller (intGridCubeSet D),
      Topology.IsClosedEmbedding φ ∧
        ∀ u v : rollerInterval x y, rollerDist (φ u) (φ v) = rollerDist u.1 v.1 :=
  let ⟨φ, hce, hdist, _⟩ :=
    bcgnw_exists_isClosedEmbedding_median_isometry_rollerInterval hdim x y
  ⟨φ, hce, hdist⟩

/-- **BCGNW Theorem** (`LeConte.tex:329-333`): every Roller interval in a `D`-dimensional median
cube set embeds isometrically into `Roller (intGridCubeSet D)`. -/
theorem bcgnw_exists_isometry_rollerInterval {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D) (x y : Roller V) :
    ∃ φ : rollerInterval x y → Roller (intGridCubeSet D),
      Function.Injective φ ∧
        ∀ u v : rollerInterval x y, rollerDist (φ u) (φ v) = rollerDist u.1 v.1 :=
  let ⟨φ, hce, hdist⟩ := bcgnw_exists_isClosedEmbedding_isometry_rollerInterval hdim x y
  ⟨φ, hce.injective, hdist⟩

end BCGNW

/-! ### Endpoints cardinality corollary -/

section EndpointsCardinality

private def CompRel {H : Type*} {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    {x₀ y₀ : Roller V} : IntervalHalfspace V x₀ y₀ → IntervalHalfspace V x₀ y₀ → Prop :=
  Relation.EqvGen fun p q ↦ p ≤ q ∨ q ≤ p

private def compSetoid {H : Type*} {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x₀ y₀ : Roller V) : Setoid (IntervalHalfspace V x₀ y₀) :=
  ⟨CompRel, Relation.EqvGen.is_equivalence _⟩

private abbrev IntervalComp {H : Type*} {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x₀ y₀ : Roller V) : Type _ :=
  Quotient (compSetoid x₀ y₀)

private lemma finite_intervalComp {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D) (x₀ y₀ : Roller V) :
    Finite (IntervalComp x₀ y₀) ∧ Nat.card (IntervalComp x₀ y₀) ≤ D := by
  classical
  have _ : Nonempty V := (nonempty_roller_iff.mp ⟨x₀⟩).to_subtype
  have hcard_le : ∀ T : Finset (IntervalComp x₀ y₀), T.card ≤ D := fun T ↦ by
    let rep : IntervalComp x₀ y₀ → IntervalHalfspace V x₀ y₀ := Quotient.out
    have hrep : ∀ c, Quotient.mk (compSetoid x₀ y₀) (rep c) = c := Quotient.out_eq
    let S : Finset (HalfspaceIdx V) := T.image fun c ↦ (rep c).idx
    have hinj : Set.InjOn (fun c ↦ (rep c).idx) (T : Set (IntervalComp x₀ y₀)) :=
      fun c₁ _ c₂ _ heq ↦ by
        have hre : rep c₁ = rep c₂ := intervalHalfspace_ext heq
        rw [← hrep c₁, ← hrep c₂, hre]
    have hSpair : (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) := by
      intro a ha b hb hab
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hcne : c₁ ≠ c₂ := fun heq ↦ hab (heq ▸ rfl)
      have hnc : ¬ CompRel (rep c₁) (rep c₂) := fun hrel ↦
        hcne (by rw [← hrep c₁, ← hrep c₂]; exact Quotient.sound hrel)
      exact areTransverse_of_incomparable
        (fun hle ↦ hnc (Relation.EqvGen.rel _ _ (Or.inl hle)))
        (fun hle ↦ hnc (Relation.EqvGen.rel _ _ (Or.inr hle)))
    rw [← Finset.card_image_of_injOn hinj]
    exact hasDimAtMost_iff_transverse_le.mp hdim S hSpair
  have hfin : Finite (IntervalComp x₀ y₀) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (IntervalComp x₀ y₀) (D + 1)
    have hle := hcard_le T
    omega
  let _ := hfin
  let _ : Fintype (IntervalComp x₀ y₀) := Fintype.ofFinite (IntervalComp x₀ y₀)
  exact ⟨hfin, by rw [Nat.card_eq_fintype_card]; exact hcard_le Finset.univ⟩

private lemma endpoint_mem_iff_of_le {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x₀ y₀ u v : Roller V}
    (heq : rollerInterval x₀ y₀ = rollerInterval u v)
    {p q : IntervalHalfspace V x₀ y₀} (hpq : p ≤ q) :
    u ∈ rollerHalfspace V p.idx ↔ u ∈ rollerHalfspace V q.idx := by
  constructor
  · exact fun hu ↦ rollerHalfspace_subset_iff.mpr hpq hu
  · intro huq
    have hpsep : p.idx ∈ sepHalfspaces V (rollerInterval x₀ y₀) :=
      sepHalfspaces_rollerInterval_eq.mpr (Or.inl ⟨p.mem_left, p.notMem_right⟩)
    have hqsep : q.idx ∈ sepHalfspaces V (rollerInterval x₀ y₀) :=
      sepHalfspaces_rollerInterval_eq.mpr (Or.inl ⟨q.mem_left, q.notMem_right⟩)
    rw [heq] at hpsep hqsep
    rcases sepHalfspaces_rollerInterval_eq.mp hqsep with ⟨_, hvq⟩ | ⟨huq', _⟩
    · have hv_notp : v ∉ rollerHalfspace V p.idx := fun hvp ↦
        hvq (rollerHalfspace_subset_iff.mpr hpq hvp)
      rcases sepHalfspaces_rollerInterval_eq.mp hpsep with ⟨hup, _⟩ | ⟨_, hvp⟩
      · exact hup
      · exact absurd hvp hv_notp
    · exact absurd huq huq'

private lemma endpoint_mem_iff_of_compRel {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x₀ y₀ u v : Roller V}
    (heq : rollerInterval x₀ y₀ = rollerInterval u v)
    {p q : IntervalHalfspace V x₀ y₀} (hrel : CompRel p q) :
    u ∈ rollerHalfspace V p.idx ↔ u ∈ rollerHalfspace V q.idx := by
  induction hrel using Relation.EqvGen.rec with
  | rel a b hab =>
    rcases hab with hab | hba
    · exact endpoint_mem_iff_of_le heq hab
    · exact (endpoint_mem_iff_of_le heq hba).symm
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma exists_roller_of_coloring {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x₀ y₀ : Roller V)
    (c : IntervalComp x₀ y₀ → Bool) :
    ∃ u : Roller V, u ∈ rollerInterval x₀ y₀ ∧
      ∀ p : IntervalHalfspace V x₀ y₀,
        (u ∈ rollerHalfspace V p.idx ↔ c ⟦p⟧ = true) := by
  have _ : Nonempty V := (nonempty_roller_iff.mp ⟨x₀⟩).to_subtype
  let I := rollerInterval x₀ y₀
  let choice (p : IntervalHalfspace V x₀ y₀) : HalfspaceIdx V :=
    if c ⟦p⟧ then p.idx else halfspaceFlip p.idx
  let S : Set (HalfspaceIdx V) := containingHalfspaces V I ∪ Set.range choice
  have hpw : ∀ q₁ ∈ S, ∀ q₂ ∈ S, (cubeHalfspace V q₁ ∩ cubeHalfspace V q₂).Nonempty := by
    intro q₁ hq₁ q₂ hq₂
    rw [← rollerHalfspace_inter_nonempty_iff]
    rcases hq₁ with hq₁ | ⟨p₁, rfl⟩ <;> rcases hq₂ with hq₂ | ⟨p₂, rfl⟩
    · exact ⟨x₀, mem_containingHalfspaces_iff.mp hq₁ (left_mem_rollerInterval x₀ y₀),
        mem_containingHalfspaces_iff.mp hq₂ (left_mem_rollerInterval x₀ y₀)⟩
    · cases hc₂ : c ⟦p₂⟧
      · refine ⟨y₀, mem_containingHalfspaces_iff.mp hq₁ (right_mem_rollerInterval x₀ y₀), ?_⟩
        dsimp only [choice]
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc₂] at h; cases h),
          rollerHalfspace_flip_eq_compl]
        exact p₂.notMem_right
      · refine ⟨x₀, mem_containingHalfspaces_iff.mp hq₁ (left_mem_rollerInterval x₀ y₀), ?_⟩
        dsimp only [choice]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h)]
        exact p₂.mem_left
    · cases hc₁ : c ⟦p₁⟧
      · refine ⟨y₀, ?_, mem_containingHalfspaces_iff.mp hq₂ (right_mem_rollerInterval x₀ y₀)⟩
        dsimp only [choice]
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc₁] at h; cases h),
          rollerHalfspace_flip_eq_compl]
        exact p₁.notMem_right
      · refine ⟨x₀, ?_, mem_containingHalfspaces_iff.mp hq₂ (left_mem_rollerInterval x₀ y₀)⟩
        dsimp only [choice]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h)]
        exact p₁.mem_left
    · by_cases heq : (⟦p₁⟧ : IntervalComp x₀ y₀) = ⟦p₂⟧
      · cases hc₂ : c ⟦p₂⟧
        · have hc₁ : c ⟦p₁⟧ = false := heq ▸ hc₂
          refine ⟨y₀, ?_, ?_⟩
          · dsimp only [choice]
            rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc₁] at h; cases h),
              rollerHalfspace_flip_eq_compl]
            exact p₁.notMem_right
          · dsimp only [choice]
            rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc₂] at h; cases h),
              rollerHalfspace_flip_eq_compl]
            exact p₂.notMem_right
        · have hc₁ : c ⟦p₁⟧ = true := heq ▸ hc₂
          refine ⟨x₀, ?_, ?_⟩
          · dsimp only [choice]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h)]
            exact p₁.mem_left
          · dsimp only [choice]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h)]
            exact p₂.mem_left
      · have hnc : ¬ CompRel p₁ p₂ := fun hrel ↦ heq (Quotient.sound hrel)
        have htr : AreTransverse V p₁.idx p₂.idx := areTransverse_of_incomparable
          (fun hle ↦ hnc (Relation.EqvGen.rel _ _ (Or.inl hle)))
          (fun hle ↦ hnc (Relation.EqvGen.rel _ _ (Or.inr hle)))
        have htr' : AreTransverse V (choice p₁) (choice p₂) := by
          dsimp only [choice]
          cases c ⟦p₁⟧ <;> cases c ⟦p₂⟧
          · exact htr.flip_left.flip_right
          · exact htr.flip_left
          · exact htr.flip_right
          · exact htr
        exact (areTransverse_iff_roller.mp htr').1
  obtain ⟨u, hu⟩ := infinite_helly_rollerHalfspace hpw
  rw [Set.mem_iInter₂] at hu
  refine ⟨u, ?_, fun p ↦ ?_⟩
  · rw [rollerInterval_eq_iInter_containing, Set.mem_iInter₂]
    intro q hq
    rw [← containingHalfspaces_rollerInterval_eq] at hq
    exact hu q (Or.inl hq)
  · cases hc : c ⟦p⟧
    · have hmem : halfspaceFlip p.idx ∈ S := by
        refine Or.inr ⟨p, ?_⟩
        dsimp only [choice]
        exact ite_eq_right_iff.mpr (fun h ↦ by rw [hc] at h; cases h)
      have hflip := hu _ hmem
      rw [rollerHalfspace_flip_eq_compl] at hflip
      have hnot : u ∉ rollerHalfspace V p.idx := hflip
      exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h Bool.false_ne_true⟩
    · have hmem : p.idx ∈ S := by
        refine Or.inr ⟨p, ?_⟩
        dsimp only [choice]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hc h)
      have hin : u ∈ rollerHalfspace V p.idx := hu _ hmem
      exact ⟨fun _ ↦ rfl, fun _ ↦ hin⟩

/-- Every endpoint set of a Roller interval is closed under the median operation. -/
theorem rollerEndpoints_median_mem {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {I : Set (Roller V)} (hI : IsRollerInterval I)
    {x y z : Roller V} (hx : x ∈ rollerEndpoints I) (hy : y ∈ rollerEndpoints I)
    (hz : z ∈ rollerEndpoints I) : MedianAlgebra.median x y z ∈ rollerEndpoints I := by
  obtain ⟨x₀, y₀, rfl⟩ := isRollerInterval_iff.mp hI
  obtain ⟨hxI, x', hx'I, hxx'⟩ := mem_rollerEndpoints_iff.mp hx
  obtain ⟨hyI, y', hy'I, hyy'⟩ := mem_rollerEndpoints_iff.mp hy
  obtain ⟨hzI, z', hz'I, hzz'⟩ := mem_rollerEndpoints_iff.mp hz
  let m := MedianAlgebra.median x y z
  let m' := MedianAlgebra.median x' y' z'
  have hm_mem : ∀ a b c : Roller V, a ∈ rollerInterval x₀ y₀ → b ∈ rollerInterval x₀ y₀ →
      c ∈ rollerInterval x₀ y₀ → MedianAlgebra.median a b c ∈ rollerInterval x₀ y₀ := by
    intro a b c ha hb hc
    rw [mem_rollerInterval_iff_forall_halfspace]
    intro p hxp hyp
    have hap := mem_rollerInterval_iff_forall_halfspace.mp ha p hxp hyp
    have hbp := mem_rollerInterval_iff_forall_halfspace.mp hb p hxp hyp
    have hcp := mem_rollerInterval_iff_forall_halfspace.mp hc p hxp hyp
    rw [mem_rollerHalfspace_iff] at hap hbp hcp ⊢
    rw [roller_median_apply, hap, hbp, hcp, Bool.median3_self_left]
  have hmI : m ∈ rollerInterval x₀ y₀ := hm_mem x y z hxI hyI hzI
  have hm'I : m' ∈ rollerInterval x₀ y₀ := hm_mem x' y' z' hx'I hy'I hz'I
  refine mem_rollerEndpoints_iff.mpr ⟨hmI, m', hm'I, subset_antisymm ?_ ?_⟩
  · intro w hw
    rw [mem_rollerInterval_iff_forall_halfspace]
    intro q hmq hm'q
    have hpart : q ∈ sepHalfspaces V (rollerInterval x₀ y₀) ∪
        containingHalfspaces V (rollerInterval x₀ y₀) ∪
        disjointHalfspaces V (rollerInterval x₀ y₀) := by
      rw [sepHalfspaces_union_containing_union_disjoint]; trivial
    rcases hpart with (hqsep | hqcont) | hqdisj
    · exfalso
      have opp : ∀ ⦃a a' : Roller V⦄, rollerInterval x₀ y₀ = rollerInterval a a' →
          (a ∈ rollerHalfspace V q ↔ a' ∉ rollerHalfspace V q) := by
        intro a a' haa'
        have hq' := hqsep
        rw [haa', sepHalfspaces_rollerInterval_eq] at hq'
        rcases hq' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
        · exact ⟨fun _ ↦ ha', fun _ ↦ ha⟩
        · exact ⟨fun h ↦ absurd h ha, fun h ↦ absurd ha' h⟩
      have hxm := (opp hxx').mp
      have hym := (opp hyy').mp
      have hzm := (opp hzz').mp
      rw [mem_rollerHalfspace_iff, roller_median_apply] at hmq hm'q
      have h1 : decide (x q.1.1 = q.2) = !(decide (x' q.1.1 = q.2)) := by
        by_cases hx1 : x ∈ rollerHalfspace V q
        · have hx1' := hxm hx1
          simp only [mem_rollerHalfspace_iff] at hx1 hx1'
          simp [hx1, hx1']
        · have hx1' : x' ∈ rollerHalfspace V q := by
            by_contra hn
            exact hx1 ((opp hxx').mpr hn)
          simp only [mem_rollerHalfspace_iff] at hx1 hx1'
          simp [hx1, hx1']
      have h2 : decide (y q.1.1 = q.2) = !(decide (y' q.1.1 = q.2)) := by
        by_cases hy1 : y ∈ rollerHalfspace V q
        · have hy1' := hym hy1
          simp only [mem_rollerHalfspace_iff] at hy1 hy1'
          simp [hy1, hy1']
        · have hy1' : y' ∈ rollerHalfspace V q := by
            by_contra hn
            exact hy1 ((opp hyy').mpr hn)
          simp only [mem_rollerHalfspace_iff] at hy1 hy1'
          simp [hy1, hy1']
      have h3 : decide (z q.1.1 = q.2) = !(decide (z' q.1.1 = q.2)) := by
        by_cases hz1 : z ∈ rollerHalfspace V q
        · have hz1' := hzm hz1
          simp only [mem_rollerHalfspace_iff] at hz1 hz1'
          simp [hz1, hz1']
        · have hz1' : z' ∈ rollerHalfspace V q := by
            by_contra hn
            exact hz1 ((opp hzz').mpr hn)
          simp only [mem_rollerHalfspace_iff] at hz1 hz1'
          simp [hz1, hz1']
      have hc1 : decide (Bool.median3 (x q.1.1) (y q.1.1) (z q.1.1) = q.2) = true := by
        simp [hmq]
      have hc2 : decide (Bool.median3 (x' q.1.1) (y' q.1.1) (z' q.1.1) = q.2) = true := by
        simp [hm'q]
      rw [bool_median3_decide_eq, h1, h2, h3] at hc1
      rw [bool_median3_decide_eq] at hc2
      cases hx' : decide (x' q.1.1 = q.2) <;> cases hy' : decide (y' q.1.1 = q.2) <;>
        cases hz' : decide (z' q.1.1 = q.2) <;> simp_all
    · exact mem_containingHalfspaces_iff.mp hqcont hw
    · exact absurd hmq (fun h ↦ Set.disjoint_left.mp (mem_disjointHalfspaces_iff.mp hqdisj) h hmI)
  · intro w hw
    rw [rollerInterval_eq_iInter_containing, Set.mem_iInter₂]
    intro q hq
    rw [← containingHalfspaces_rollerInterval_eq] at hq
    exact mem_rollerInterval_iff_forall_halfspace.mp hw q
      (mem_containingHalfspaces_iff.mp hq hmI)
      (mem_containingHalfspaces_iff.mp hq hm'I)

/-- For any Roller interval `I` in a `D`-dimensional median cube set, `rollerEndpoints I` is
finite and admits a bijection to `Fin N → Bool` of cardinality `2 ^ N` with `N ≤ D`
(`LeConte.tex:335-337`). -/
theorem rollerEndpoints_rollerInterval_equiv {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D)
    {I : Set (Roller V)} (hI : IsRollerInterval I) :
    ∃ N : ℕ, N ≤ D ∧ (rollerEndpoints I).Finite ∧ (rollerEndpoints I).ncard = 2 ^ N ∧
      Nonempty (rollerEndpoints I ≃ (Fin N → Bool)) := by
  classical
  obtain ⟨x₀, y₀, rfl⟩ := isRollerInterval_iff.mp hI
  obtain ⟨hfin, hleD⟩ := finite_intervalComp hdim x₀ y₀
  let _ : Finite (IntervalComp x₀ y₀) := hfin
  let _ : Fintype (IntervalComp x₀ y₀) := Fintype.ofFinite (IntervalComp x₀ y₀)
  let N := Fintype.card (IntervalComp x₀ y₀)
  have hN_le : N ≤ D := by simpa [N, Nat.card_eq_fintype_card] using hleD
  let pointOf (c : IntervalComp x₀ y₀ → Bool) : Roller V :=
    (exists_roller_of_coloring x₀ y₀ c).choose
  have hpoint_mem (c : IntervalComp x₀ y₀ → Bool) : pointOf c ∈ rollerInterval x₀ y₀ :=
    (exists_roller_of_coloring x₀ y₀ c).choose_spec.1
  have hpoint_half (c : IntervalComp x₀ y₀ → Bool) (p : IntervalHalfspace V x₀ y₀) :
      pointOf c ∈ rollerHalfspace V p.idx ↔ c ⟦p⟧ = true :=
    (exists_roller_of_coloring x₀ y₀ c).choose_spec.2 p
  have hpoint_end (c : IntervalComp x₀ y₀ → Bool) :
      pointOf c ∈ rollerEndpoints (rollerInterval x₀ y₀) := by
    let u := pointOf c
    let v := pointOf (fun k ↦ !(c k))
    refine mem_rollerEndpoints_iff.mpr
      ⟨hpoint_mem c, v, hpoint_mem (fun k ↦ !(c k)), subset_antisymm ?_ ?_⟩
    · intro z hz
      rw [mem_rollerInterval_iff_forall_halfspace]
      intro q huq hvq
      have hpart : q ∈ sepHalfspaces V (rollerInterval x₀ y₀) ∪
          containingHalfspaces V (rollerInterval x₀ y₀) ∪
          disjointHalfspaces V (rollerInterval x₀ y₀) := by
        rw [sepHalfspaces_union_containing_union_disjoint]; trivial
      rcases hpart with (hqsep | hqcont) | hqdisj
      · exfalso
        rcases sepHalfspaces_rollerInterval_eq.mp hqsep with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩
        · let p : IntervalHalfspace V x₀ y₀ := ⟨q, hxq, hyq⟩
          have hc1 := (hpoint_half c p).mp huq
          have hc2 := (hpoint_half (fun k ↦ !(c k)) p).mp hvq
          rw [hc1] at hc2
          cases hc2
        · let p : IntervalHalfspace V x₀ y₀ :=
            ⟨halfspaceFlip q, by rwa [rollerHalfspace_flip_eq_compl],
              by rwa [rollerHalfspace_flip_eq_compl, Set.mem_compl_iff, not_not]⟩
          have hnotu : u ∉ rollerHalfspace V p.idx := by
            change u ∉ rollerHalfspace V (halfspaceFlip q)
            rw [rollerHalfspace_flip_eq_compl, Set.mem_compl_iff, not_not]
            exact huq
          have hnotv : v ∉ rollerHalfspace V p.idx := by
            change v ∉ rollerHalfspace V (halfspaceFlip q)
            rw [rollerHalfspace_flip_eq_compl, Set.mem_compl_iff, not_not]
            exact hvq
          cases hc : c ⟦p⟧
          · exact hnotv ((hpoint_half (fun k ↦ !(c k)) p).mpr (by simp [hc]))
          · exact hnotu ((hpoint_half c p).mpr hc)
      · exact mem_containingHalfspaces_iff.mp hqcont hz
      · exact absurd huq (fun h ↦
          Set.disjoint_left.mp (mem_disjointHalfspaces_iff.mp hqdisj) h (hpoint_mem c))
    · intro z hz
      rw [rollerInterval_eq_iInter_containing, Set.mem_iInter₂]
      intro q hq
      rw [← containingHalfspaces_rollerInterval_eq] at hq
      exact mem_rollerInterval_iff_forall_halfspace.mp hz q
        (mem_containingHalfspaces_iff.mp hq (hpoint_mem c))
        (mem_containingHalfspaces_iff.mp hq (hpoint_mem (fun k ↦ !(c k))))
  let colorOf (u : rollerEndpoints (rollerInterval x₀ y₀)) : IntervalComp x₀ y₀ → Bool :=
    fun k ↦ Quotient.liftOn k (fun p ↦ decide (u.1 ∈ rollerHalfspace V p.idx)) fun p q hrel ↦ by
      obtain ⟨_, v, _, heq⟩ := mem_rollerEndpoints_iff.mp u.2
      simp only [decide_eq_decide]
      exact endpoint_mem_iff_of_compRel heq hrel
  let eComp : rollerEndpoints (rollerInterval x₀ y₀) ≃ (IntervalComp x₀ y₀ → Bool) :=
    { toFun := colorOf
      invFun := fun c ↦ ⟨pointOf c, hpoint_end c⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        apply rollerHalfspacesOf_injective
        ext r
        simp only [mem_rollerHalfspacesOf_iff]
        have hpart : r ∈ sepHalfspaces V (rollerInterval x₀ y₀) ∪
            containingHalfspaces V (rollerInterval x₀ y₀) ∪
            disjointHalfspaces V (rollerInterval x₀ y₀) := by
          rw [sepHalfspaces_union_containing_union_disjoint]; trivial
        rcases hpart with (hrsep | hrcont) | hrdisj
        · rcases sepHalfspaces_rollerInterval_eq.mp hrsep with ⟨hxr, hyr⟩ | ⟨hxr, hyr⟩
          · let p : IntervalHalfspace V x₀ y₀ := ⟨r, hxr, hyr⟩
            rw [hpoint_half (colorOf u) p]
            change decide (u.1 ∈ rollerHalfspace V p.idx) = true ↔ u.1 ∈ rollerHalfspace V r
            rw [decide_eq_true_eq]
          · let p : IntervalHalfspace V x₀ y₀ :=
              ⟨halfspaceFlip r, by rwa [rollerHalfspace_flip_eq_compl],
                by rwa [rollerHalfspace_flip_eq_compl, Set.mem_compl_iff, not_not]⟩
            have hiff := hpoint_half (colorOf u) p
            have hflip_iff : ∀ w : Roller V,
                w ∈ rollerHalfspace V p.idx ↔ w ∉ rollerHalfspace V r := fun w ↦ by
              change w ∈ rollerHalfspace V (halfspaceFlip r) ↔ w ∉ rollerHalfspace V r
              rw [rollerHalfspace_flip_eq_compl, Set.mem_compl_iff]
            rw [hflip_iff] at hiff
            have hdec : (colorOf u ⟦p⟧ = true) ↔ u.1 ∉ rollerHalfspace V r := by
              change decide (u.1 ∈ rollerHalfspace V p.idx) = true ↔ _
              rw [decide_eq_true_eq, hflip_iff]
            rw [hdec] at hiff
            exact not_iff_not.mp hiff
        · exact ⟨fun _ ↦ mem_containingHalfspaces_iff.mp hrcont (mem_rollerEndpoints_iff.mp u.2).1,
            fun _ ↦ mem_containingHalfspaces_iff.mp hrcont (hpoint_mem _)⟩
        · have h1 : pointOf (colorOf u) ∉ rollerHalfspace V r :=
            fun hmem ↦ Set.disjoint_left.mp (mem_disjointHalfspaces_iff.mp hrdisj) hmem
              (hpoint_mem _)
          have h2 : u.1 ∉ rollerHalfspace V r :=
            fun hmem ↦ Set.disjoint_left.mp (mem_disjointHalfspaces_iff.mp hrdisj) hmem
              (mem_rollerEndpoints_iff.mp u.2).1
          exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      right_inv := fun c ↦ by
        ext k
        obtain ⟨p, rfl⟩ := Quotient.exists_rep k
        change decide (pointOf c ∈ rollerHalfspace V p.idx) = c ⟦p⟧
        cases hc : c ⟦p⟧
        · rw [decide_eq_false_iff_not, hpoint_half c p, hc]
          exact Bool.false_ne_true
        · rw [decide_eq_true_eq, hpoint_half c p, hc] }
  let eFin : rollerEndpoints (rollerInterval x₀ y₀) ≃ (Fin N → Bool) :=
    eComp.trans (Equiv.arrowCongr (Fintype.equivFin (IntervalComp x₀ y₀)) (Equiv.refl Bool))
  have hfin_end : (rollerEndpoints (rollerInterval x₀ y₀)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eFin.symm)
  let _ : Fintype (rollerEndpoints (rollerInterval x₀ y₀)) := hfin_end.fintype
  have hcard : (rollerEndpoints (rollerInterval x₀ y₀)).ncard = 2 ^ N := by
    rw [Set.ncard_eq_toFinset_card _ hfin_end, Set.Finite.card_toFinset]
    rw [Fintype.card_congr eFin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact ⟨N, hN_le, hfin_end, hcard, ⟨eFin⟩⟩

/-- **Endpoints Cardinality Corollary** (`LeConte.tex:335-337`): the endpoint set of any
Roller interval in a `D`-dimensional median cube set is finite of cardinality `2 ^ N` for some
`N ≤ D`. -/
theorem rollerEndpoints_rollerInterval_ncard {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hdim : HasDimAtMost V D)
    {I : Set (Roller V)} (hI : IsRollerInterval I) :
    ∃ N : ℕ, N ≤ D ∧ (rollerEndpoints I).Finite ∧ (rollerEndpoints I).ncard = 2 ^ N :=
  let ⟨N, hN, hfin, hcard, _⟩ := rollerEndpoints_rollerInterval_equiv hdim hI
  ⟨N, hN, hfin, hcard⟩

end EndpointsCardinality

end Papers.arxiv_2403_16360
