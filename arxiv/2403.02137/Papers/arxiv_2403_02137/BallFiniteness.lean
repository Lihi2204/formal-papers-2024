module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.LocalityInvariants
import Mathlib.Order.KonigLemma

/-!
# Ball-Finiteness, Forward-Backward Reachability, and König Compactness

This module establishes the foundational finiteness, reachability, and inverse-limit compactness
results used to construct the Polish space `RootedDigraphSpace` (`\mathscr{G}_\star`) for
`arXiv:2403.02137v1`:

1. **Ball-finiteness and forward-backward connectedness**:
   `IsBallFinite`, `IsFBConnected`, `isBallFinite_of_finite`, and
   `isBallFinite_of_isLocallyFinite` bridging `Digraph.IsLocallyFinite` to `IsBallFinite`.
2. **Forward-backward reachable subdigraph**:
   `fbReachSet`, `fbReachDigraph`, `fbReachRoot`, proving exact preservation of distances to/from
   the root (`edist_fbReachDigraph_root_eq`, `edist_root_fbReachDigraph_eq`), `r`-balls
   (`fbBallDigraphFBReachIso`), in/out/SCC cardinalities, and root degrees.
3. **König compactness across finite balls**:
   `exists_pointedDigraphIso_of_forall_fbBall_iso` and
   `RootedDigraph.exists_isIso_of_forall_fbBall_isIso` prove that two ball-finite,
   forward-backward connected rooted digraphs with isomorphic `r`-balls for all `r ≥ 1` are
   globally pointed-isomorphic (grounding Remark 2.1 on the ball-finite connected space).

## Main declarations

- `Papers.«arxiv-2403.02137».IsBallFinite`, `Papers.«arxiv-2403.02137».IsFBConnected`,
  `Papers.«arxiv-2403.02137».isBallFinite_of_isLocallyFinite`
- `Papers.«arxiv-2403.02137».fbReachSet`, `Papers.«arxiv-2403.02137».fbReachDigraph`,
  `Papers.«arxiv-2403.02137».fbReachRoot`, `Papers.«arxiv-2403.02137».fbBallDigraphFBReachIso`
- `Papers.«arxiv-2403.02137».exists_pointedDigraphIso_of_forall_fbBall_iso`,
  `Papers.«arxiv-2403.02137».RootedDigraph.exists_isIso_of_forall_fbBall_isIso`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `def: Metric Space on Marked rooted graphs`, Remark 2.1 (lines 489-504):
    `exists_pointedDigraphIso_of_forall_fbBall_iso`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section BallFinitenessAndReach
variable {V W : Type*}

/-- A rooted digraph `(D, v)` is ball-finite if `fbBallSet D v r` is finite for every radius `r`.
-/
def IsBallFinite (D : Digraph V) (v : V) : Prop :=
  ∀ r : ℕ, (fbBallSet D v r).Finite

lemma isBallFinite_def (D : Digraph V) (v : V) :
    IsBallFinite D v ↔ ∀ r : ℕ, (fbBallSet D v r).Finite := by rfl

theorem IsBallFinite.finite {D : Digraph V} {v : V} (h : IsBallFinite D v) (r : ℕ) :
    (fbBallSet D v r).Finite := h r

/-- A rooted digraph `(D, v)` is forward-backward connected if every vertex belongs to some
forward-backward ball `fbBallSet D v r`. -/
def IsFBConnected (D : Digraph V) (v : V) : Prop :=
  ∀ u : V, ∃ r : ℕ, u ∈ fbBallSet D v r

lemma isFBConnected_def (D : Digraph V) (v : V) :
    IsFBConnected D v ↔ ∀ u : V, ∃ r : ℕ, u ∈ fbBallSet D v r := by rfl

theorem IsFBConnected.exists_ball {D : Digraph V} {v : V} (h : IsFBConnected D v) (u : V) :
    ∃ r : ℕ, u ∈ fbBallSet D v r := h u

theorem isBallFinite_of_finite [Finite V] (D : Digraph V) (v : V) : IsBallFinite D v :=
  fun r ↦ Set.toFinite (fbBallSet D v r)

theorem isBallFinite_reverse_iff (D : Digraph V) (v : V) :
    IsBallFinite D.reverse v ↔ IsBallFinite D v := by
  simp [isBallFinite_def]

theorem isFBConnected_reverse_iff (D : Digraph V) (v : V) :
    IsFBConnected D.reverse v ↔ IsFBConnected D v := by
  simp [isFBConnected_def]

theorem PointedDigraphIso.image_fbBallSet {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (e : PointedDigraphIso D v E w) (r : ℕ) :
    e '' fbBallSet D v r = fbBallSet E w r := by
  ext y
  simp only [Set.mem_image, mem_fbBallSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [e.edist_root_right, e.edist_root_left]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rwa [e.symm.edist_root_right, e.symm.edist_root_left]

theorem IsPointedDigraphIso.isBallFinite_iff {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (h : IsPointedDigraphIso D v E w) : IsBallFinite D v ↔ IsBallFinite E w := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  refine ⟨fun hD r ↦ ?_, fun hE r ↦ ?_⟩
  · rw [← e.image_fbBallSet r]
    exact (hD r).image e
  · rw [← e.symm.image_fbBallSet r]
    exact (hE r).image e.symm

theorem IsPointedDigraphIso.isFBConnected_iff {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (h : IsPointedDigraphIso D v E w) : IsFBConnected D v ↔ IsFBConnected E w := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  constructor <;> intro hc u
  · obtain ⟨r, hr⟩ := hc (e.symm u)
    refine ⟨r, mem_fbBallSet_iff.mpr ?_⟩
    simpa [e.symm.edist_root_right, e.symm.edist_root_left] using mem_fbBallSet_iff.mp hr
  · obtain ⟨r, hr⟩ := hc (e u)
    refine ⟨r, mem_fbBallSet_iff.mpr ?_⟩
    simpa [e.edist_root_right, e.edist_root_left] using mem_fbBallSet_iff.mp hr

private lemma inBallSet_finite_of_isLocallyFinite {D : Digraph V} (hD : D.IsLocallyFinite)
    (v : V) : ∀ r : ℕ, (inBallSet D v r).Finite
  | 0 => by simp
  | r + 1 => by
    have ih := inBallSet_finite_of_isLocallyFinite hD v r
    have hfin : (insert v (⋃ z ∈ inBallSet D v r, D.inNeighborSet z)).Finite :=
      (ih.biUnion fun z _ ↦ hD.inNeighborSet_finite z).insert v
    refine hfin.subset fun u hu ↦ ?_
    rw [mem_inBallSet_iff] at hu
    set m : ℕ := (D.edist u v).toNat
    have hm : D.edist u v = m := (ENat.natCast_toNat hu.ne_top).symm
    have hmr : m < r + 1 := Nat.cast_lt.mp (hm ▸ hu)
    rcases m with _ | k
    · rw [Nat.cast_zero, Digraph.edist_eq_zero_iff] at hm
      rw [hm]
      exact Set.mem_insert v _
    · obtain ⟨z, huz, hzv⟩ := exists_vertex_edist_eq_of_le hm (Nat.le_succ k)
      have huz1 : D.edist u z = 1 := by
        rw [show k + 1 - k = 1 by omega] at huz; exact huz
      have hadj : D.Adj u z := (Digraph.edist_eq_one_iff.mp huz1).1
      have hzmem : z ∈ inBallSet D v r := by
        rw [mem_inBallSet_iff, hzv, Nat.cast_lt]; omega
      exact Set.mem_insert_of_mem v (Set.mem_biUnion hzmem hadj)

/-- Every locally finite digraph is ball-finite at every vertex. -/
theorem isBallFinite_of_isLocallyFinite {D : Digraph V} (hD : D.IsLocallyFinite) (v : V) :
    IsBallFinite D v := by
  intro r
  rw [fbBallSet_eq_inBallSet_union_outBallSet]
  have hin := inBallSet_finite_of_isLocallyFinite hD v r
  have hout : (outBallSet D v r).Finite := by
    simpa [inBallSet_reverse] using inBallSet_finite_of_isLocallyFinite hD.reverse v r
  exact hin.union hout

/-- Forward-backward reachable vertex set `⋃ r, fbBallSet D v r` of `(D, v)`. -/
def fbReachSet (D : Digraph V) (v : V) : Set V :=
  ⋃ r : ℕ, fbBallSet D v r

lemma fbReachSet_def (D : Digraph V) (v : V) :
    fbReachSet D v = ⋃ r : ℕ, fbBallSet D v r := by rfl

@[simp, grind =]
theorem mem_fbReachSet_iff {D : Digraph V} {v u : V} :
    u ∈ fbReachSet D v ↔ D.edist u v < ⊤ ∨ D.edist v u < ⊤ := by
  rw [fbReachSet_def, Set.mem_iUnion]
  constructor
  · rintro ⟨r, hr⟩
    rw [← min_lt_iff]
    exact lt_of_lt_of_le (mem_fbBallSet_iff.mp hr) le_top
  · intro h
    rw [← min_lt_iff] at h
    set m : ℕ := (min (D.edist u v) (D.edist v u)).toNat
    have hm : min (D.edist u v) (D.edist v u) = m := (ENat.natCast_toNat h.ne_top).symm
    refine ⟨m + 1, mem_fbBallSet_iff.mpr ?_⟩
    rw [hm, Nat.cast_lt]
    exact Nat.lt_succ_self m

theorem self_mem_fbReachSet (D : Digraph V) (v : V) : v ∈ fbReachSet D v := by
  simp [mem_fbReachSet_iff]

/-- Induced digraph on the forward-backward reachable set `fbReachSet D v`. -/
abbrev fbReachDigraph (D : Digraph V) (v : V) : Digraph (fbReachSet D v) :=
  D.induce (fbReachSet D v)

/-- Root `v` viewed as a vertex of `fbReachDigraph D v`. -/
def fbReachRoot (D : Digraph V) (v : V) : fbReachSet D v :=
  ⟨v, self_mem_fbReachSet D v⟩

@[simp, grind =]
theorem fbReachRoot_coe (D : Digraph V) (v : V) : (fbReachRoot D v : V) = v := by rfl

theorem edist_fbReachDigraph_root_eq (D : Digraph V) (v : V) (x : fbReachSet D v) :
    (fbReachDigraph D v).edist x (fbReachRoot D v) = D.edist x.1 v := by
  have hhom : D.edist x.1 v ≤ (fbReachDigraph D v).edist x (fbReachRoot D v) := by
    simpa using Digraph.Hom.edist_le
      ({ toFun := Subtype.val, map_rel' := fun h ↦ Digraph.induce_adj.mp h } :
        (fbReachDigraph D v).Hom D) x (fbReachRoot D v)
  by_cases htop : D.edist x.1 v = ⊤
  · exact le_antisymm (htop ▸ le_top) (htop ▸ hhom)
  · obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top htop
    have hsupp : ∀ y ∈ p.vertices, y ∈ fbReachSet D v := fun y hy ↦ by
      rw [mem_fbReachSet_iff]
      left
      exact (arrowWalk_edist_end_le_length p hy).trans_lt (hp ▸ ENat.natCast_lt_top p.length)
    have hle := (fbReachDigraph D v).edist_le_length (liftArrowWalkInduce p hsupp)
    rw [length_liftArrowWalkInduce, hp] at hle
    exact le_antisymm hle hhom

theorem edist_root_fbReachDigraph_eq (D : Digraph V) (v : V) (x : fbReachSet D v) :
    (fbReachDigraph D v).edist (fbReachRoot D v) x = D.edist v x.1 := by
  have hhom : D.edist v x.1 ≤ (fbReachDigraph D v).edist (fbReachRoot D v) x := by
    simpa using Digraph.Hom.edist_le
      ({ toFun := Subtype.val, map_rel' := fun h ↦ Digraph.induce_adj.mp h } :
        (fbReachDigraph D v).Hom D) (fbReachRoot D v) x
  by_cases htop : D.edist v x.1 = ⊤
  · exact le_antisymm (htop ▸ le_top) (htop ▸ hhom)
  · obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top htop
    have hsupp : ∀ y ∈ p.vertices, y ∈ fbReachSet D v := fun y hy ↦ by
      rw [mem_fbReachSet_iff]
      right
      exact (arrowWalk_edist_start_le_length p hy).trans_lt (hp ▸ ENat.natCast_lt_top p.length)
    have hle := (fbReachDigraph D v).edist_le_length (liftArrowWalkInduce p hsupp)
    rw [length_liftArrowWalkInduce, hp] at hle
    exact le_antisymm hle hhom

theorem mem_fbBallSet_fbReachDigraph_iff (D : Digraph V) (v : V) (r : ℕ)
    (x : fbReachSet D v) :
    x ∈ fbBallSet (fbReachDigraph D v) (fbReachRoot D v) r ↔ x.1 ∈ fbBallSet D v r := by
  simp only [mem_fbBallSet_iff, edist_fbReachDigraph_root_eq, edist_root_fbReachDigraph_eq]

theorem fbBallSet_subset_fbReachSet (D : Digraph V) (v : V) (r : ℕ) :
    fbBallSet D v r ⊆ fbReachSet D v :=
  Set.subset_iUnion (fbBallSet D v) r

/-- For any `r ≥ 1`, the `r`-ball in `fbReachDigraph D v` is pointed-isomorphic to
`fbBallDigraph D v r`. -/
def fbBallDigraphFBReachIso (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    PointedDigraphIso
      (fbBallDigraph (fbReachDigraph D v) (fbReachRoot D v) r)
      (fbBallRoot (fbReachDigraph D v) (fbReachRoot D v) hr)
      (fbBallDigraph D v r)
      (fbBallRoot D v hr) where
  toIso :=
    { toFun := fun x ↦ ⟨x.1.1, (mem_fbBallSet_fbReachDigraph_iff D v r x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, fbBallSet_subset_fbReachSet D v r y.2⟩,
        (mem_fbBallSet_fbReachDigraph_iff D v r _).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by intro _ _; simp }
  map_root' := Subtype.ext (by simp)

theorem isFBConnected_fbReachDigraph (D : Digraph V) (v : V) :
    IsFBConnected (fbReachDigraph D v) (fbReachRoot D v) := by
  intro x
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp x.2
  exact ⟨r, (mem_fbBallSet_fbReachDigraph_iff D v r x).mpr hr⟩

theorem IsBallFinite.fbReach {D : Digraph V} {v : V} (hfin : IsBallFinite D v) :
    IsBallFinite (fbReachDigraph D v) (fbReachRoot D v) := by
  intro r
  have him : (Subtype.val '' fbBallSet (fbReachDigraph D v) (fbReachRoot D v) r) =
      fbBallSet D v r := by
    ext z
    simp only [Set.mem_image, mem_fbBallSet_fbReachDigraph_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fbBallSet_subset_fbReachSet D v r hz, hz⟩⟩
  exact Set.Finite.of_finite_image (him.symm ▸ hfin r) Subtype.val_injective.injOn

theorem fbReachDigraph_inCompENatCard_eq (D : Digraph V) (v : V) :
    inCompENatCard (fbReachDigraph D v) (fbReachRoot D v) = inCompENatCard D v := by
  have him : (Subtype.val '' inCompSet (fbReachDigraph D v) (fbReachRoot D v)) =
      inCompSet D v := by
    ext z
    simp only [Set.mem_image, mem_inCompSet_iff, edist_fbReachDigraph_root_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨mem_fbReachSet_iff.mpr (.inl hz), hz⟩⟩
  rw [inCompENatCard_def, inCompENatCard_def, ← him, Subtype.val_injective.encard_image]

theorem fbReachDigraph_outCompENatCard_eq (D : Digraph V) (v : V) :
    outCompENatCard (fbReachDigraph D v) (fbReachRoot D v) = outCompENatCard D v := by
  have him : (Subtype.val '' outCompSet (fbReachDigraph D v) (fbReachRoot D v)) =
      outCompSet D v := by
    ext z
    simp only [Set.mem_image, mem_outCompSet_iff, edist_root_fbReachDigraph_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨mem_fbReachSet_iff.mpr (.inr hz), hz⟩⟩
  rw [outCompENatCard_def, outCompENatCard_def, ← him, Subtype.val_injective.encard_image]

theorem fbReachDigraph_sccENatCard_eq (D : Digraph V) (v : V) :
    sccENatCard (fbReachDigraph D v) (fbReachRoot D v) = sccENatCard D v := by
  have him : (Subtype.val '' sccVertexSet (fbReachDigraph D v) (fbReachRoot D v)) =
      sccVertexSet D v := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sccVertexSet_iff, edist_fbReachDigraph_root_eq, edist_root_fbReachDigraph_eq] at hx
      exact mem_sccVertexSet_iff.mpr hx
    · intro hz
      rw [mem_sccVertexSet_iff] at hz
      refine ⟨⟨z, mem_fbReachSet_iff.mpr (.inl hz.1)⟩, ?_, rfl⟩
      rwa [mem_sccVertexSet_iff, edist_fbReachDigraph_root_eq, edist_root_fbReachDigraph_eq]
  rw [sccENatCard_def, sccENatCard_def, ← him, Subtype.val_injective.encard_image]

theorem fbReachDigraph_outNeighborSet_encard_eq (D : Digraph V) (v : V) :
    ((fbReachDigraph D v).outNeighborSet (fbReachRoot D v)).encard =
      (D.outNeighborSet v).encard := by
  have him : (Subtype.val '' (fbReachDigraph D v).outNeighborSet (fbReachRoot D v)) =
      D.outNeighborSet v := by
    ext z
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, fbReachRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz,
      fun hz ↦ ⟨fbBallSet_subset_fbReachSet D v 2 (outNeighborSet_subset_fbBallSet_two D v hz), hz⟩⟩
  rw [← him, Subtype.val_injective.encard_image]

theorem fbReachDigraph_inNeighborSet_encard_eq (D : Digraph V) (v : V) :
    ((fbReachDigraph D v).inNeighborSet (fbReachRoot D v)).encard =
      (D.inNeighborSet v).encard := by
  have him : (Subtype.val '' (fbReachDigraph D v).inNeighborSet (fbReachRoot D v)) =
      D.inNeighborSet v := by
    ext z
    simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff, Digraph.induce_adj, fbReachRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz,
      fun hz ↦ ⟨fbBallSet_subset_fbReachSet D v 2 (inNeighborSet_subset_fbBallSet_two D v hz), hz⟩⟩
  rw [← him, Subtype.val_injective.encard_image]

theorem isFBConnected_fbBallDigraph (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    IsFBConnected (fbBallDigraph D v r) (fbBallRoot D v hr) := by
  intro x
  refine ⟨r, (mem_fbBallSet_fbBallDigraph_iff hr le_rfl x).mpr x.2⟩

theorem isBallFinite_fbBallDigraph {D : Digraph V} {v : V} (hfin : IsBallFinite D v)
    {r : ℕ} (hr : 1 ≤ r) :
    IsBallFinite (fbBallDigraph D v r) (fbBallRoot D v hr) := by
  have : Finite (fbBallSet D v r) := (hfin r).to_subtype
  exact isBallFinite_of_finite (fbBallDigraph D v r) (fbBallRoot D v hr)

theorem isFBConnected_toPointedIso_fbReachDigraph {D : Digraph V} {v : V}
    (hconn : IsFBConnected D v) :
    IsPointedDigraphIso (fbReachDigraph D v) (fbReachRoot D v) D v :=
  isPointedDigraphIso_iff.mpr
    ⟨{ toIso :=
        { toFun := Subtype.val
          invFun := fun u ↦
            ⟨u, by obtain ⟨r, hr⟩ := hconn u; exact fbBallSet_subset_fbReachSet D v r hr⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by intro _ _; simp }
       map_root' := fbReachRoot_coe D v }⟩

end BallFinitenessAndReach

section KonigCompactness
variable {V₁ V₂ : Type*}

private def restrictBallIso {D₁ : Digraph V₁} {v₁ : V₁} {D₂ : Digraph V₂} {v₂ : V₂}
    {i j : ℕ} (hij : i ≤ j)
    (e : PointedDigraphIso (fbBallDigraph D₁ v₁ (j + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos j))
      (fbBallDigraph D₂ v₂ (j + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos j))) :
    PointedDigraphIso (fbBallDigraph D₁ v₁ (i + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos i))
      (fbBallDigraph D₂ v₂ (i + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos i)) where
  toIso :=
    { toFun := fun x ↦
        ⟨(e ⟨x.1, fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) x.2⟩).1, by
          have hle : i + 1 ≤ j + 1 := Nat.succ_le_succ hij
          let x' : fbBallSet D₁ v₁ (j + 1) := ⟨x.1, fbBallSet_mono D₁ v₁ hle x.2⟩
          have hx1 : min (D₁.edist x'.1 v₁) (D₁.edist v₁ x'.1) < ((i + 1 : ℕ) : ℕ∞) :=
            mem_fbBallSet_iff.mp x.2
          rw [min_lt_iff] at hx1
          refine mem_fbBallSet_iff.mpr (min_lt_iff.mpr ?_)
          rcases hx1 with h1 | h2
          · left
            have hm1 := (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j) hle x').mpr h1
            rw [← e.edist_root_right] at hm1
            exact (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j) hle (e x')).mp hm1
          · right
            have hm2 := (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j) hle x').mpr h2
            rw [← e.edist_root_left] at hm2
            exact (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j) hle (e x')).mp hm2⟩
      invFun := fun y ↦
        ⟨(e.symm ⟨y.1, fbBallSet_mono D₂ v₂ (Nat.succ_le_succ hij) y.2⟩).1, by
          have hle : i + 1 ≤ j + 1 := Nat.succ_le_succ hij
          let y' : fbBallSet D₂ v₂ (j + 1) := ⟨y.1, fbBallSet_mono D₂ v₂ hle y.2⟩
          have hy1 : min (D₂.edist y'.1 v₂) (D₂.edist v₂ y'.1) < ((i + 1 : ℕ) : ℕ∞) :=
            mem_fbBallSet_iff.mp y.2
          rw [min_lt_iff] at hy1
          refine mem_fbBallSet_iff.mpr (min_lt_iff.mpr ?_)
          rcases hy1 with h1 | h2
          · left
            have hm1 := (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j) hle y').mpr h1
            rw [← e.symm.edist_root_right] at hm1
            exact (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j) hle (e.symm y')).mp hm1
          · right
            have hm2 := (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j) hle y').mpr h2
            rw [← e.symm.edist_root_left] at hm2
            exact (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j) hle (e.symm y')).mp hm2⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        let x' : fbBallSet D₁ v₁ (j + 1) := ⟨x.1, fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) x.2⟩
        have hsub : (⟨(e x').1,
            fbBallSet_mono D₂ v₂ (Nat.succ_le_succ hij) (by
              have hx1 : min (D₁.edist x'.1 v₁) (D₁.edist v₁ x'.1) < ((i + 1 : ℕ) : ℕ∞) :=
                mem_fbBallSet_iff.mp x.2
              rw [min_lt_iff] at hx1
              refine mem_fbBallSet_iff.mpr (min_lt_iff.mpr ?_)
              rcases hx1 with h1 | h2
              · left
                have hm1 := (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) x').mpr h1
                rw [← e.edist_root_right] at hm1
                exact (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) (e x')).mp hm1
              · right
                have hm2 := (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) x').mpr h2
                rw [← e.edist_root_left] at hm2
                exact (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) (e x')).mp hm2)⟩ : fbBallSet D₂ v₂ (j + 1)) = e x' :=
          Subtype.ext rfl
        exact congrArg Subtype.val ((congrArg e.symm hsub).trans (e.symm_apply_apply x')))
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        let y' : fbBallSet D₂ v₂ (j + 1) := ⟨y.1, fbBallSet_mono D₂ v₂ (Nat.succ_le_succ hij) y.2⟩
        have hsub : (⟨(e.symm y').1,
            fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) (by
              have hy1 : min (D₂.edist y'.1 v₂) (D₂.edist v₂ y'.1) < ((i + 1 : ℕ) : ℕ∞) :=
                mem_fbBallSet_iff.mp y.2
              rw [min_lt_iff] at hy1
              refine mem_fbBallSet_iff.mpr (min_lt_iff.mpr ?_)
              rcases hy1 with h1 | h2
              · left
                have hm1 := (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) y').mpr h1
                rw [← e.symm.edist_root_right] at hm1
                exact (edist_fbBallDigraph_root_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) (e.symm y')).mp hm1
              · right
                have hm2 := (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) y').mpr h2
                rw [← e.symm.edist_root_left] at hm2
                exact (edist_root_fbBallDigraph_lt_iff (Nat.succ_pos j)
                  (Nat.succ_le_succ hij) (e.symm y')).mp hm2)⟩ :
            fbBallSet D₁ v₁ (j + 1)) = e.symm y' :=
          Subtype.ext rfl
        exact congrArg Subtype.val ((congrArg e hsub).trans (e.apply_symm_apply y')))
      map_rel_iff' := fun {x₁ x₂} ↦ by
        simpa [Digraph.induce_adj] using
          e.map_adj_iff (x := ⟨x₁.1, fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) x₁.2⟩)
            (y := ⟨x₂.1, fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) x₂.2⟩) }
  map_root' := Subtype.ext <| by
    have hrt : (⟨(fbBallRoot D₁ v₁ (Nat.succ_pos i)).1,
        fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij)
          (fbBallRoot D₁ v₁ (Nat.succ_pos i)).2⟩ : fbBallSet D₁ v₁ (j + 1)) =
        fbBallRoot D₁ v₁ (Nat.succ_pos j) := Subtype.ext (by simp)
    change (e ⟨(fbBallRoot D₁ v₁ (Nat.succ_pos i)).1, _⟩).1 =
      (fbBallRoot D₂ v₂ (Nat.succ_pos i)).1
    rw [hrt, e.map_root]
    simp

private lemma restrictBallIso_apply_coe {D₁ : Digraph V₁} {v₁ : V₁} {D₂ : Digraph V₂} {v₂ : V₂}
    {i j : ℕ} (hij : i ≤ j)
    (e : PointedDigraphIso (fbBallDigraph D₁ v₁ (j + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos j))
      (fbBallDigraph D₂ v₂ (j + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos j)))
    (x : fbBallSet D₁ v₁ (i + 1)) :
    (restrictBallIso hij e x : V₂) =
      (e ⟨x.1, fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) x.2⟩ : V₂) := by rfl

private lemma restrictBallIso_refl {D₁ : Digraph V₁} {v₁ : V₁} {D₂ : Digraph V₂} {v₂ : V₂}
    {i : ℕ}
    (e : PointedDigraphIso (fbBallDigraph D₁ v₁ (i + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos i))
      (fbBallDigraph D₂ v₂ (i + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos i))) :
    restrictBallIso (le_refl i) e = e := by
  ext x
  rw [PointedDigraphIso.coe_toIso, restrictBallIso_apply_coe, PointedDigraphIso.coe_toIso]

private lemma restrictBallIso_trans {D₁ : Digraph V₁} {v₁ : V₁} {D₂ : Digraph V₂} {v₂ : V₂}
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (e : PointedDigraphIso (fbBallDigraph D₁ v₁ (k + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos k))
      (fbBallDigraph D₂ v₂ (k + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos k))) :
    restrictBallIso hij (restrictBallIso hjk e) = restrictBallIso (hij.trans hjk) e := by
  ext x
  rw [PointedDigraphIso.coe_toIso, restrictBallIso_apply_coe, restrictBallIso_apply_coe,
    PointedDigraphIso.coe_toIso, restrictBallIso_apply_coe]

/-- **König compactness across forward-backward balls**: two ball-finite, forward-backward
connected rooted digraphs whose `r`-balls are pointed-isomorphic for every `r ≥ 1` are globally
pointed-isomorphic. -/
theorem exists_pointedDigraphIso_of_forall_fbBall_iso
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁) (hconn₁ : IsFBConnected D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂) (hconn₂ : IsFBConnected D₂ v₂)
    (hiso : ∀ r : ℕ, (hr : 1 ≤ r) →
      IsPointedDigraphIso (fbBallDigraph D₁ v₁ r) (fbBallRoot D₁ v₁ hr)
        (fbBallDigraph D₂ v₂ r) (fbBallRoot D₂ v₂ hr)) :
    IsPointedDigraphIso D₁ v₁ D₂ v₂ := by
  classical
  let α : ℕ → Type _ := fun n ↦
    PointedDigraphIso (fbBallDigraph D₁ v₁ (n + 1)) (fbBallRoot D₁ v₁ (Nat.succ_pos n))
      (fbBallDigraph D₂ v₂ (n + 1)) (fbBallRoot D₂ v₂ (Nat.succ_pos n))
  have : ∀ n, Nonempty (α n) := fun n ↦ isPointedDigraphIso_iff.mp (hiso (n + 1) (Nat.succ_pos n))
  have : ∀ n, Finite (α n) := fun n ↦ by
    have : Finite (fbBallSet D₁ v₁ (n + 1)) := (hfin₁ (n + 1)).to_subtype
    have : Finite (fbBallSet D₂ v₂ (n + 1)) := (hfin₂ (n + 1)).to_subtype
    exact Finite.of_injective
      (fun e : α n ↦ (e : fbBallSet D₁ v₁ (n + 1) → fbBallSet D₂ v₂ (n + 1)))
      DFunLike.coe_injective
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α)
    (fun hij e ↦ restrictBallIso hij e)
    (fun _ a ↦ restrictBallIso_refl a)
    (fun _ _ _ hij hjk a ↦ restrictBallIso_trans hij hjk a)
    (fun i _ ↦ Set.toFinite _)
  have hcompat : ∀ {i j : ℕ} (_hij : i ≤ j) (x : V₁)
      (hxi : x ∈ fbBallSet D₁ v₁ (i + 1)) (hxj : x ∈ fbBallSet D₁ v₁ (j + 1)),
      (f i ⟨x, hxi⟩ : V₂) = (f j ⟨x, hxj⟩ : V₂) := by
    intro i j hij x hxi hxj
    have hfi := hf hij
    have heq := congrArg (fun (e : α i) ↦ (e ⟨x, hxi⟩ : V₂)) hfi
    rw [restrictBallIso_apply_coe] at heq
    exact heq.symm
  have hcompat_symm : ∀ {i j : ℕ} (_hij : i ≤ j) (y : V₂)
      (hyi : y ∈ fbBallSet D₂ v₂ (i + 1)) (hyj : y ∈ fbBallSet D₂ v₂ (j + 1)),
      ((f i).symm ⟨y, hyi⟩ : V₁) = ((f j).symm ⟨y, hyj⟩ : V₁) := by
    intro i j hij y hyi hyj
    set x := ((f i).symm ⟨y, hyi⟩ : V₁)
    have hxi : x ∈ fbBallSet D₁ v₁ (i + 1) := ((f i).symm ⟨y, hyi⟩).2
    have hxj : x ∈ fbBallSet D₁ v₁ (j + 1) := fbBallSet_mono D₁ v₁ (Nat.succ_le_succ hij) hxi
    have hy_eq : (f j ⟨x, hxj⟩ : V₂) = y := by
      rw [← hcompat hij x hxi hxj]
      exact congrArg Subtype.val ((f i).apply_symm_apply ⟨y, hyi⟩)
    have heq : f j ⟨x, hxj⟩ = ⟨y, hyj⟩ := Subtype.ext hy_eq
    have hinj := congrArg (fun z ↦ ((f j).symm z : V₁)) heq
    rw [PointedDigraphIso.symm_apply_apply] at hinj
    exact hinj
  let r₁ : V₁ → ℕ := fun u ↦ Classical.choose (hconn₁ u)
  have hr₁ : ∀ u, u ∈ fbBallSet D₁ v₁ (r₁ u + 1) := fun u ↦
    fbBallSet_mono D₁ v₁ (Nat.le_succ _) (Classical.choose_spec (hconn₁ u))
  let r₂ : V₂ → ℕ := fun w ↦ Classical.choose (hconn₂ w)
  have hr₂ : ∀ w, w ∈ fbBallSet D₂ v₂ (r₂ w + 1) := fun w ↦
    fbBallSet_mono D₂ v₂ (Nat.le_succ _) (Classical.choose_spec (hconn₂ w))
  let toFun : V₁ → V₂ := fun u ↦ (f (r₁ u) ⟨u, hr₁ u⟩ : V₂)
  let invFun : V₂ → V₁ := fun w ↦ ((f (r₂ w)).symm ⟨w, hr₂ w⟩ : V₁)
  refine isPointedDigraphIso_iff.mpr ⟨{ toIso := ?_, map_root' := ?_ }⟩
  · refine
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ ?_
        right_inv := fun w ↦ ?_
        map_rel_iff' := fun {u₁ u₂} ↦ ?_ }
    · set w := toFun u
      have hw1 : w ∈ fbBallSet D₂ v₂ (r₁ u + 1) := (f (r₁ u) ⟨u, hr₁ u⟩).2
      let m := max (r₁ u) (r₂ w)
      have hwm : w ∈ fbBallSet D₂ v₂ (m + 1) :=
        fbBallSet_mono D₂ v₂ (Nat.succ_le_succ (le_max_left _ _)) hw1
      have hum : u ∈ fbBallSet D₁ v₁ (m + 1) :=
        fbBallSet_mono D₁ v₁ (Nat.succ_le_succ (le_max_left _ _)) (hr₁ u)
      have hw_m : (f m ⟨u, hum⟩ : V₂) = w := (hcompat (le_max_left _ _) u (hr₁ u) hum).symm
      rw [show invFun w = ((f m).symm ⟨w, hwm⟩ : V₁) from
        hcompat_symm (le_max_right _ _) w (hr₂ w) hwm]
      have hfm : f m ⟨u, hum⟩ = ⟨w, hwm⟩ := Subtype.ext hw_m
      rw [← hfm]
      exact congrArg Subtype.val ((f m).symm_apply_apply ⟨u, hum⟩)
    · set u := invFun w
      have hu2 : u ∈ fbBallSet D₁ v₁ (r₂ w + 1) := ((f (r₂ w)).symm ⟨w, hr₂ w⟩).2
      let m := max (r₂ w) (r₁ u)
      have hum : u ∈ fbBallSet D₁ v₁ (m + 1) :=
        fbBallSet_mono D₁ v₁ (Nat.succ_le_succ (le_max_left _ _)) hu2
      have hwm : w ∈ fbBallSet D₂ v₂ (m + 1) :=
        fbBallSet_mono D₂ v₂ (Nat.succ_le_succ (le_max_left _ _)) (hr₂ w)
      have hu_m : ((f m).symm ⟨w, hwm⟩ : V₁) = u :=
        (hcompat_symm (le_max_left _ _) w (hr₂ w) hwm).symm
      rw [show toFun u = (f m ⟨u, hum⟩ : V₂) from
        hcompat (le_max_right _ _) u (hr₁ u) hum]
      have hfm : (f m).symm ⟨w, hwm⟩ = ⟨u, hum⟩ := Subtype.ext hu_m
      rw [← hfm]
      exact congrArg Subtype.val ((f m).apply_symm_apply ⟨w, hwm⟩)
    · let m := max (r₁ u₁) (r₁ u₂)
      have hu₁ : u₁ ∈ fbBallSet D₁ v₁ (m + 1) :=
        fbBallSet_mono D₁ v₁ (Nat.succ_le_succ (le_max_left _ _)) (hr₁ u₁)
      have hu₂ : u₂ ∈ fbBallSet D₁ v₁ (m + 1) :=
        fbBallSet_mono D₁ v₁ (Nat.succ_le_succ (le_max_right _ _)) (hr₁ u₂)
      have h1 : toFun u₁ = (f m ⟨u₁, hu₁⟩ : V₂) := hcompat (le_max_left _ _) u₁ (hr₁ u₁) hu₁
      have h2 : toFun u₂ = (f m ⟨u₂, hu₂⟩ : V₂) := hcompat (le_max_right _ _) u₂ (hr₁ u₂) hu₂
      change D₂.Adj (toFun u₁) (toFun u₂) ↔ D₁.Adj u₁ u₂
      rw [h1, h2]
      simpa [Digraph.induce_adj] using
        (f m).map_adj_iff (x := ⟨u₁, hu₁⟩) (y := ⟨u₂, hu₂⟩)
  · have hv0 : v₁ ∈ fbBallSet D₁ v₁ (0 + 1) := self_mem_fbBallSet (le_refl 1)
    change toFun v₁ = v₂
    rw [show toFun v₁ = (f 0 ⟨v₁, hv0⟩ : V₂) from (hcompat (Nat.zero_le _) v₁ hv0 (hr₁ v₁)).symm]
    have hrt : (⟨v₁, hv0⟩ : fbBallSet D₁ v₁ (0 + 1)) = fbBallRoot D₁ v₁ (Nat.succ_pos 0) :=
      Subtype.ext (fbBallRoot_coe D₁ v₁ (Nat.succ_pos 0)).symm
    rw [hrt, (f 0).map_root]
    exact fbBallRoot_coe D₂ v₂ (Nat.succ_pos 0)

end KonigCompactness

namespace RootedDigraph

/-- Ball-finiteness predicate on a `RootedDigraph`. -/
def IsBallFinite (g : RootedDigraph) : Prop :=
  Papers.arxiv_2403_02137.IsBallFinite g.digraph g.root

@[simp] theorem isBallFinite_iff (g : RootedDigraph) :
    g.IsBallFinite ↔ Papers.arxiv_2403_02137.IsBallFinite g.digraph g.root := by rfl

/-- Forward-backward connectedness predicate on a `RootedDigraph`. -/
def IsFBConnected (g : RootedDigraph) : Prop :=
  Papers.arxiv_2403_02137.IsFBConnected g.digraph g.root

@[simp] theorem isFBConnected_iff (g : RootedDigraph) :
    g.IsFBConnected ↔ Papers.arxiv_2403_02137.IsFBConnected g.digraph g.root := by rfl

/-- Forward-backward reachable subdigraph of a `RootedDigraph`. -/
@[expose] def fbReach (g : RootedDigraph) : RootedDigraph :=
  ⟨fbReachSet g.digraph g.root, fbReachDigraph g.digraph g.root, fbReachRoot g.digraph g.root⟩

theorem fbReach_isFBConnected (g : RootedDigraph) : g.fbReach.IsFBConnected :=
  (isFBConnected_iff _).mpr (isFBConnected_fbReachDigraph g.digraph g.root)

theorem fbReach_isBallFinite {g : RootedDigraph} (hfin : g.IsBallFinite) :
    g.fbReach.IsBallFinite :=
  (isBallFinite_iff _).mpr
    (Papers.arxiv_2403_02137.IsBallFinite.fbReach ((isBallFinite_iff _).mp hfin))

/-- König compactness for `RootedDigraph`: ball-finite, forward-backward connected rooted digraphs
with pointed-isomorphic `r`-balls for all `r ≥ 1` are globally pointed-isomorphic. -/
theorem exists_isIso_of_forall_fbBall_isIso {g₁ g₂ : RootedDigraph}
    (hfin₁ : g₁.IsBallFinite) (hconn₁ : g₁.IsFBConnected)
    (hfin₂ : g₂.IsBallFinite) (hconn₂ : g₂.IsFBConnected)
    (hball : ∀ r : ℕ, ∀ hr : 1 ≤ r, (g₁.fbBall r hr).IsIso (g₂.fbBall r hr)) :
    g₁.IsIso g₂ :=
  (isIso_iff _ _).mpr
    (exists_pointedDigraphIso_of_forall_fbBall_iso
      ((isBallFinite_iff _).mp hfin₁) ((isFBConnected_iff _).mp hconn₁)
      ((isBallFinite_iff _).mp hfin₂) ((isFBConnected_iff _).mp hconn₂)
      fun r hr ↦ (isIso_iff _ _).mp (hball r hr))

end RootedDigraph

end Papers.arxiv_2403_02137
