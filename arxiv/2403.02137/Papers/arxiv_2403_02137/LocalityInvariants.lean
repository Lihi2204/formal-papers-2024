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

public import Papers.arxiv_2403_02137.BallAndLocality

/-!
# Ball-Locality of Components, Degrees, Boundaries, and Strong Isolation

This module proves that finite component-size thresholds, small strongly connected components,
vertex degrees, and finite-radius boundaries depend only on finite forward-backward neighborhoods,
together with the deterministic core of Lemma 5.2 of `arXiv:2403.02137v1`:

1. **Threshold and small-SCC locality**:
   `inCompENatCard_ge_iff_inBallSet_encard_ge` (`|\mathscr{C}_v^-| ≥ k ↔ |B_k^-(v)| ≥ k`),
   `outCompENatCard_ge_iff_outBallSet_encard_ge`, finite `ncard` versions, containment
   `sccVertexSet_subset_fbBallSet_of_lt`, and exact SCC invariance
   `sccENatCard_fbBallDigraph_eq_of_lt` (Theorem 1.5).
2. **Isomorphism invariance of neighborhoods and boundaries**:
   `IsPointedDigraphIso.inCompENatCard_ge_iff`, `IsPointedDigraphIso.outCompENatCard_ge_iff`,
   `IsPointedDigraphIso.fbBall_outNeighborSet_encard_eq`,
   `IsPointedDigraphIso.fbBall_inNeighborSet_encard_eq`,
   `PointedDigraphIso.fbBall_inBallBoundary_encard_eq`,
   `PointedDigraphIso.fbBall_outBallBoundary_encard_eq`, and
   `PointedDigraphIso.fbBall_inOutInter_encard_eq`.
3. **Strong isolation from empty boundaries**:
   `inBallBoundary_eq_empty_imp_inCompSet_eq` and `stronglyIsolated_of_ball_boundary_empty`
   (Lemma 5.2, `lem: number of strongly isolated vertices in locally tree-like graphs`).

## Main declarations

- `Papers.«arxiv-2403.02137».inCompENatCard_ge_iff_inBallSet_encard_ge`,
  `Papers.«arxiv-2403.02137».outCompENatCard_ge_iff_outBallSet_encard_ge`,
  `Papers.«arxiv-2403.02137».sccENatCard_fbBallDigraph_eq_of_lt`
- `Papers.«arxiv-2403.02137».IsPointedDigraphIso.fbBall_outNeighborSet_encard_eq`,
  `Papers.«arxiv-2403.02137».IsPointedDigraphIso.fbBall_inNeighborSet_encard_eq`
- `Papers.«arxiv-2403.02137».stronglyIsolated_of_ball_boundary_empty`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - Lines 593, 848-852: `inCompENatCard_ge_iff_inBallSet_encard_ge`,
    `sccENatCard_fbBallDigraph_eq_of_lt`.
  - Line 1133 (`lem: number of strongly isolated vertices in locally tree-like graphs`):
    `stronglyIsolated_of_ball_boundary_empty`.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section ThresholdAndSCCLocality
variable {V W : Type*}

/-- Key threshold localization: `|\mathscr{C}_v^-| ≥ k ↔ |B_k^-(v)| ≥ k` for all `D, v, k`. -/
theorem inCompENatCard_ge_iff_inBallSet_encard_ge (D : Digraph V) (v : V) (k : ℕ) :
    (k : ℕ∞) ≤ inCompENatCard D v ↔ (k : ℕ∞) ≤ (inBallSet D v k).encard := by
  rw [inCompENatCard_def]
  constructor
  · intro hk
    by_cases hsub : inCompSet D v ⊆ inBallSet D v k
    · exact hk.trans (Set.encard_le_encard hsub)
    · rw [Set.not_subset] at hsub
      obtain ⟨u, hucomp, hunot⟩ := hsub
      have hne : D.edist u v ≠ ⊤ := (mem_inCompSet_iff.mp hucomp).ne
      set m : ℕ := (D.edist u v).toNat
      have hm : D.edist u v = m := (ENat.natCast_toNat hne).symm
      have hkm : k ≤ m := by
        rw [mem_inBallSet_iff, hm, Nat.cast_lt] at hunot
        omega
      let f : Fin k → inBallSet D v k := fun j ↦
        let hex := exists_vertex_edist_eq_of_le hm (j.isLt.le.trans hkm)
        ⟨hex.choose, mem_inBallSet_iff.mpr (by
          rw [hex.choose_spec.2, Nat.cast_lt]; exact j.isLt)⟩
      have hf : Function.Injective f := by
        intro j₁ j₂ heq
        have h1 := (exists_vertex_edist_eq_of_le hm (j₁.isLt.le.trans hkm)).choose_spec.2
        have h2 := (exists_vertex_edist_eq_of_le hm (j₂.isLt.le.trans hkm)).choose_spec.2
        have hv := congrArg Subtype.val heq
        dsimp only [f] at hv
        rw [hv] at h1
        exact Fin.ext (Nat.cast_injective (h1.symm.trans h2))
      calc (k : ℕ∞) = ENat.card (Fin k) := by simp
        _ ≤ ENat.card (inBallSet D v k) := ENat.card_le_card_of_injective hf
        _ = (inBallSet D v k).encard := ENat.card_coe_set_eq _
  · intro hk
    exact hk.trans (Set.encard_le_encard (inBallSet_subset_inCompSet D v k))

/-- Dual threshold localization: `|\mathscr{C}_v^+| ≥ k ↔ |B_k^+(v)| ≥ k`. -/
theorem outCompENatCard_ge_iff_outBallSet_encard_ge (D : Digraph V) (v : V) (k : ℕ) :
    (k : ℕ∞) ≤ outCompENatCard D v ↔ (k : ℕ∞) ≤ (outBallSet D v k).encard := by
  simpa [inCompENatCard_def, outCompENatCard_def] using
    inCompENatCard_ge_iff_inBallSet_encard_ge D.reverse v k

theorem inCompCard_ge_iff_inBallSet_ncard_ge [Finite V] (D : Digraph V) (v : V) (k : ℕ) :
    k ≤ inCompCard D v ↔ k ≤ (inBallSet D v k).ncard := by
  have he := inCompENatCard_ge_iff_inBallSet_encard_ge D v k
  rw [inCompENatCard_def, ← (Set.toFinite (inCompSet D v)).cast_ncard_eq,
    ← (Set.toFinite (inBallSet D v k)).cast_ncard_eq, Nat.cast_le, Nat.cast_le] at he
  rwa [inCompCard_def]

theorem outCompCard_ge_iff_outBallSet_ncard_ge [Finite V] (D : Digraph V) (v : V) (k : ℕ) :
    k ≤ outCompCard D v ↔ k ≤ (outBallSet D v k).ncard := by
  simpa [inCompCard_def, outCompCard_def] using
    inCompCard_ge_iff_inBallSet_ncard_ge D.reverse v k

/-- If `|\mathscr{C}_v^-| < k`, then every vertex of `\mathscr{C}_v^-` has distance `< k` to
`v`. -/
theorem inCompSet_subset_inBallSet_of_lt {D : Digraph V} {v : V} {k : ℕ}
    (hlt : inCompENatCard D v < k) : inCompSet D v ⊆ inBallSet D v k := by
  intro u hu
  rw [mem_inBallSet_iff]
  by_contra hge
  push Not at hge
  have hne : D.edist u v ≠ ⊤ := (mem_inCompSet_iff.mp hu).ne
  set m : ℕ := (D.edist u v).toNat
  have hm : D.edist u v = m := (ENat.natCast_toNat hne).symm
  have hkm : k ≤ m := by rw [hm, Nat.cast_le] at hge; exact hge
  let f : Fin (k + 1) → inCompSet D v := fun j ↦
    let hex := exists_vertex_edist_eq_of_le hm (by omega : (j : ℕ) ≤ m)
    ⟨hex.choose, mem_inCompSet_iff.mpr (by
      rw [hex.choose_spec.2]; exact WithTop.coe_lt_top _)⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := (exists_vertex_edist_eq_of_le hm (by omega : (j₁ : ℕ) ≤ m)).choose_spec.2
    have h2 := (exists_vertex_edist_eq_of_le hm (by omega : (j₂ : ℕ) ≤ m)).choose_spec.2
    have hv := congrArg Subtype.val heq
    dsimp only [f] at hv
    rw [hv] at h1
    exact Fin.ext (Nat.cast_injective (h1.symm.trans h2))
  have hcard : ((k + 1 : ℕ) : ℕ∞) ≤ inCompENatCard D v := by
    rw [inCompENatCard_def, ← ENat.card_coe_set_eq]
    simpa using ENat.card_le_card_of_injective hf
  exact absurd (hcard.trans_lt hlt) (not_lt.mpr (by exact_mod_cast Nat.le_succ k))

/-- Dual containment: `|\mathscr{C}_v^+| < k → \mathscr{C}_v^+ ⊆ B_k^+(v)`. -/
theorem outCompSet_subset_outBallSet_of_lt {D : Digraph V} {v : V} {k : ℕ}
    (hlt : outCompENatCard D v < k) : outCompSet D v ⊆ outBallSet D v k := by
  simpa [inCompSet_reverse, inBallSet_reverse] using
    inCompSet_subset_inBallSet_of_lt (D := D.reverse) (v := v) (k := k)
      (by simpa [outCompENatCard_def, inCompENatCard_def] using hlt)

theorem sccVertexSet_subset_fbBallSet_of_lt {D : Digraph V} {v : V} {k : ℕ}
    (h : inCompENatCard D v < k ∨ outCompENatCard D v < k) :
    sccVertexSet D v ⊆ fbBallSet D v k := by
  rcases h with h1 | h2
  · exact (sccVertexSet_subset_inCompSet D v).trans
      ((inCompSet_subset_inBallSet_of_lt h1).trans (inBallSet_subset_fbBallSet D v k))
  · exact (sccVertexSet_subset_outCompSet D v).trans
      ((outCompSet_subset_outBallSet_of_lt h2).trans (outBallSet_subset_fbBallSet D v k))

private lemma reflTransGen_induce_val {D : Digraph V} {S : Set V} {a b : S}
    (h : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)

/-- When `|\mathscr{C}_v^-| < k` or `|\mathscr{C}_v^+| < k` (`1 ≤ k`), the SCC of `v` inside
`fbBallDigraph D v k` has the same cardinality as `sccVertexSet D v` in `D` (proof of Theorem
1.5). -/
theorem sccENatCard_fbBallDigraph_eq_of_lt {D : Digraph V} {v : V} {k : ℕ} (hk : 1 ≤ k)
    (h : inCompENatCard D v < k ∨ outCompENatCard D v < k) :
    sccENatCard (fbBallDigraph D v k) (fbBallRoot D v hk) = sccENatCard D v := by
  have hmem : ∀ x : fbBallSet D v k,
      x ∈ sccVertexSet (fbBallDigraph D v k) (fbBallRoot D v hk) ↔ x.1 ∈ sccVertexSet D v := by
    intro x
    have hsub_walk : ∀ (a b : fbBallSet D v k) {u w : V} (ha : a.1 = u) (hb : b.1 = w)
        (p : TauCeti.ArrowWalk D.AdjHom u w), (∀ y ∈ p.vertices, y ∈ fbBallSet D v k) →
        ReflTransGen (fbBallDigraph D v k).Adj a b := by
      rintro a b u w rfl rfl p hp
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨liftArrowWalkInduce p hp⟩
    constructor
    · intro hx
      rcases mem_sccVertexSet_iff.mp hx with ⟨hx1, hx2⟩
      rw [lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen] at hx1 hx2
      rw [mem_sccVertexSet_iff, lt_top_iff_ne_top, lt_top_iff_ne_top,
        Digraph.edist_ne_top_iff_reflTransGen, Digraph.edist_ne_top_iff_reflTransGen]
      exact ⟨by simpa [fbBallRoot_coe] using reflTransGen_induce_val hx1,
        by simpa [fbBallRoot_coe] using reflTransGen_induce_val hx2⟩
    · intro hx
      rcases mem_sccVertexSet_iff.mp hx with ⟨hx1, hx2⟩
      rw [lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen] at hx1 hx2
      obtain ⟨px⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hx1
      obtain ⟨py⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hx2
      have hsupp : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
          ReflTransGen D.Adj v a → ReflTransGen D.Adj b v →
          ∀ y ∈ p.vertices, y ∈ fbBallSet D v k := by
        intro a b p hva hbv y hy
        obtain ⟨hay, hyb⟩ := arrowWalk_mem_vertices_reflTransGen p hy
        rcases h with hlt | hlt
        · exact inBallSet_subset_fbBallSet D v k (inCompSet_subset_inBallSet_of_lt hlt
            (mem_inCompSet_iff_reflTransGen.mpr (hyb.trans hbv)))
        · exact outBallSet_subset_fbBallSet D v k (outCompSet_subset_outBallSet_of_lt hlt
            (mem_outCompSet_iff_reflTransGen.mpr (hva.trans hay)))
      rw [mem_sccVertexSet_iff, lt_top_iff_ne_top, lt_top_iff_ne_top,
        Digraph.edist_ne_top_iff_reflTransGen, Digraph.edist_ne_top_iff_reflTransGen]
      exact ⟨hsub_walk x (fbBallRoot D v hk) rfl (fbBallRoot_coe D v hk) px (hsupp px hx2 .refl),
        hsub_walk (fbBallRoot D v hk) x (fbBallRoot_coe D v hk) rfl py (hsupp py .refl hx1)⟩
  have heq : (Subtype.val '' sccVertexSet (fbBallDigraph D v k) (fbBallRoot D v hk)) =
      sccVertexSet D v := by
    ext z
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hz, hm⟩ ↦ (hmem ⟨z, hz⟩).mp hm,
      fun hz ↦ ⟨sccVertexSet_subset_fbBallSet_of_lt h hz, (hmem ⟨z, _⟩).mpr hz⟩⟩
  rw [sccENatCard_def, sccENatCard_def, ← heq, Subtype.val_injective.encard_image]

end ThresholdAndSCCLocality

section IsoInvarianceAndBoundary
variable {V W : Type*}

theorem PointedDigraphIso.fbBall_inBallSet_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (e : PointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (inBallSet D v k).encard = (inBallSet E w k).encard := by
  let S : Set (fbBallSet D v r) := {x | x.1 ∈ inBallSet D v k}
  have him : ((Subtype.val ∘ e) '' S) = inBallSet E w k := by
    ext y
    simp only [S, Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, mem_inBallSet_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← edist_fbBallDigraph_root_lt_iff hr hkr (e x), e.edist_root_right]
      exact (edist_fbBallDigraph_root_lt_iff hr hkr x).mpr hx
    · intro hy
      have hyB : y ∈ fbBallSet E w r :=
        fbBallSet_mono E w hkr (inBallSet_subset_fbBallSet E w k (mem_inBallSet_iff.mpr hy))
      refine ⟨e.symm ⟨y, hyB⟩, ?_, by simp⟩
      rw [← edist_fbBallDigraph_root_lt_iff hr hkr, e.symm.edist_root_right]
      exact (edist_fbBallDigraph_root_lt_iff hr hkr ⟨y, hyB⟩).mpr hy
  have him0 : (Subtype.val '' S) = inBallSet D v k := by
    ext z; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fbBallSet_mono D v hkr
      (inBallSet_subset_fbBallSet D v k hz), hz⟩⟩
  calc (inBallSet D v k).encard
      = (Subtype.val '' S).encard := by rw [him0]
    _ = S.encard := Subtype.val_injective.encard_image S
    _ = ((Subtype.val ∘ e) '' S).encard :=
        ((Subtype.val_injective.comp e.injective).encard_image S).symm
    _ = (inBallSet E w k).encard := by rw [him]

theorem IsPointedDigraphIso.inCompENatCard_ge_iff {D : Digraph V} {v : V} {E : Digraph W}
    {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (h : IsPointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (k : ℕ∞) ≤ inCompENatCard D v ↔ (k : ℕ∞) ≤ inCompENatCard E w := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  rw [inCompENatCard_ge_iff_inBallSet_encard_ge, inCompENatCard_ge_iff_inBallSet_encard_ge,
    e.fbBall_inBallSet_encard_eq hr hkr]

theorem IsPointedDigraphIso.outCompENatCard_ge_iff {D : Digraph V} {v : V} {E : Digraph W}
    {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (h : IsPointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (k : ℕ∞) ≤ outCompENatCard D v ↔ (k : ℕ∞) ≤ outCompENatCard E w := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  let e' : PointedDigraphIso (fbBallDigraph D.reverse v r) (fbBallRoot D.reverse v hr)
      (fbBallDigraph E.reverse w r) (fbBallRoot E.reverse w hr) :=
    (fbBallDigraphReverseIso D v hr).symm.trans
      (e.reverse.trans (fbBallDigraphReverseIso E w hr))
  simpa [outCompENatCard_def, inCompENatCard_def] using
    IsPointedDigraphIso.inCompENatCard_ge_iff hr hkr (isPointedDigraphIso_iff.mpr ⟨e'⟩)

/-- Pointed isomorphism of `B_r` (`2 ≤ r`) preserves out-neighborhood cardinality. -/
theorem IsPointedDigraphIso.fbBall_outNeighborSet_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {r : ℕ} (hr : 2 ≤ r)
    (h : IsPointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v (by omega))
      (fbBallDigraph E w r) (fbBallRoot E w (by omega))) :
    (D.outNeighborSet v).encard = (E.outNeighborSet w).encard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have h1 : (Subtype.val '' (fbBallDigraph D v r).outNeighborSet (fbBallRoot D v (by omega))) =
      D.outNeighborSet v := by
    ext u
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, fbBallRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hu⟩ ↦ hu,
      fun hu ↦ ⟨fbBallSet_mono D v hr (outNeighborSet_subset_fbBallSet_two D v hu), hu⟩⟩
  have h2 : (Subtype.val '' (fbBallDigraph E w r).outNeighborSet (fbBallRoot E w (by omega))) =
      E.outNeighborSet w := by
    ext u
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, fbBallRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hu⟩ ↦ hu,
      fun hu ↦ ⟨fbBallSet_mono E w hr (outNeighborSet_subset_fbBallSet_two E w hu), hu⟩⟩
  have him : e.toIso '' (fbBallDigraph D v r).outNeighborSet (fbBallRoot D v (by omega)) =
      (fbBallDigraph E w r).outNeighborSet (fbBallRoot E w (by omega)) := by
    have hmap := e.toIso.outNeighborSet_apply (fbBallRoot D v (by omega))
    have hrt : e.toIso (fbBallRoot D v (by omega)) = fbBallRoot E w (by omega) := e.map_root
    rw [hrt] at hmap
    exact hmap.symm
  rw [← h1, ← h2, Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
    ← him, e.toIso.injective.encard_image]

/-- Pointed isomorphism of `B_r` (`2 ≤ r`) preserves in-neighborhood cardinality. -/
theorem IsPointedDigraphIso.fbBall_inNeighborSet_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {r : ℕ} (hr : 2 ≤ r)
    (h : IsPointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v (by omega))
      (fbBallDigraph E w r) (fbBallRoot E w (by omega))) :
    (D.inNeighborSet v).encard = (E.inNeighborSet w).encard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  let e' : PointedDigraphIso (fbBallDigraph D.reverse v r) (fbBallRoot D.reverse v (by omega))
      (fbBallDigraph E.reverse w r) (fbBallRoot E.reverse w (by omega)) :=
    (fbBallDigraphReverseIso D v (by omega)).symm.trans
      (e.reverse.trans (fbBallDigraphReverseIso E w (by omega)))
  simpa [Digraph.outNeighborSet_reverse] using
    IsPointedDigraphIso.fbBall_outNeighborSet_encard_eq hr (isPointedDigraphIso_iff.mpr ⟨e'⟩)

/-- If `∂B_k^-(v) = ∅` (`1 ≤ k`), then `\mathscr{C}_v^- = B_k^-(v)`. -/
theorem inBallBoundary_eq_empty_imp_inCompSet_eq {D : Digraph V} {v : V} {k : ℕ} (_hk : 1 ≤ k)
    (hempty : inBallBoundary D v k = ∅) : inCompSet D v = inBallSet D v k := by
  refine Set.Subset.antisymm ?_ (inBallSet_subset_inCompSet D v k)
  intro u hu
  rw [mem_inBallSet_iff]
  by_contra hge
  push Not at hge
  have hne : D.edist u v ≠ ⊤ := (mem_inCompSet_iff.mp hu).ne
  set m : ℕ := (D.edist u v).toNat
  have hm : D.edist u v = m := (ENat.natCast_toNat hne).symm
  have hkm : k ≤ m := by rw [hm, Nat.cast_le] at hge; exact hge
  obtain ⟨z, -, hzk⟩ := exists_vertex_edist_eq_of_le hm hkm
  have hmem : z ∈ inBallBoundary D v k := mem_inBallBoundary_iff.mpr hzk
  rw [hempty] at hmem
  exact hmem

/-- **Deterministic core of Lemma 5.2** (`arxiv_submission_version.tex:1133`): for `k ≥ 1`, if
`B_k^-(v) ∩ B_k^+(v) = {v}` and either `∂B_k^-(v)` or `∂B_k^+(v)` is empty, then `v` is strongly
isolated (`sccVertexSet D v = {v}`). -/
theorem stronglyIsolated_of_ball_boundary_empty {D : Digraph V} {v : V} {k : ℕ} (hk : 1 ≤ k)
    (hinter : inBallSet D v k ∩ outBallSet D v k = {v})
    (hbdy : inBallBoundary D v k = ∅ ∨ outBallBoundary D v k = ∅) :
    sccVertexSet D v = {v} := by
  suffices key : ∀ (E : Digraph V),
      inBallSet E v k ∩ outBallSet E v k = {v} → inBallBoundary E v k = ∅ →
      sccVertexSet E v = {v} by
    rcases hbdy with h | h
    · exact key D hinter h
    · have h' := key D.reverse (by simpa [Set.inter_comm] using hinter) (by simpa using h)
      ext u
      have hu := Set.ext_iff.mp h' u
      simp only [mem_sccVertexSet_iff, Digraph.edist_reverse, and_comm,
        Set.mem_singleton_iff] at hu ⊢
      exact hu
  intro E hinter' hempty
  have hcomp : inCompSet E v = inBallSet E v k :=
    inBallBoundary_eq_empty_imp_inCompSet_eq hk hempty
  refine Set.Subset.antisymm (fun u hu ↦ ?_)
    (Set.singleton_subset_iff.mpr (self_mem_sccVertexSet E v))
  by_contra hne
  have hvu_ne : E.edist v u ≠ ⊤ := (mem_sccVertexSet_iff.mp hu).2.ne
  set m : ℕ := (E.edist v u).toNat
  have hm : E.edist v u = m := (ENat.natCast_toNat hvu_ne).symm
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero, Digraph.edist_eq_zero_iff] at hm
    exact hne hm.symm
  obtain ⟨w, hvw, hwu⟩ := exists_vertex_edist_eq_of_le hm (Nat.sub_le m 1)
  have hvw1 : E.edist v w = 1 := by
    rw [show m - (m - 1) = 1 by omega] at hvw; exact hvw
  have hw_ne : w ≠ v := by
    rintro rfl; simp at hvw1
  have hw_in : w ∈ inBallSet E v k := by
    rw [← hcomp, mem_inCompSet_iff]
    have hwu_lt : E.edist w u < ⊤ := by rw [hwu]; exact WithTop.coe_lt_top _
    have huv_lt : E.edist u v < ⊤ := (mem_sccVertexSet_iff.mp hu).1
    exact lt_of_le_of_lt (E.edist_triangle w u v) (WithTop.add_lt_top.mpr ⟨hwu_lt, huv_lt⟩)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hlt : E.edist w v < 1 := mem_inBallSet_iff.mp hw_in
    set mw : ℕ := (E.edist w v).toNat
    have hmw : E.edist w v = mw := (ENat.natCast_toNat hlt.ne_top).symm
    have hlt' : (mw : ℕ∞) < ((1 : ℕ) : ℕ∞) := by simpa [hmw] using hlt
    have hltNat : mw < 1 := Nat.cast_lt.mp hlt'
    have hmw0 : mw = 0 := by omega
    rw [hmw0, Nat.cast_zero, Digraph.edist_eq_zero_iff] at hmw
    exact hw_ne hmw
  · have hw_out : w ∈ outBallSet E v k := by
      rw [mem_outBallSet_iff, hvw1]; exact_mod_cast hk2
    have hmem : w ∈ inBallSet E v k ∩ outBallSet E v k := ⟨hw_in, hw_out⟩
    rw [hinter', Set.mem_singleton_iff] at hmem
    exact hw_ne hmem

theorem PointedDigraphIso.fbBall_inBallBoundary_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k < r)
    (e : PointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (inBallBoundary D v k).encard = (inBallBoundary E w k).encard := by
  let S : Set (fbBallSet D v r) := {x | x.1 ∈ inBallBoundary D v k}
  have him : ((Subtype.val ∘ e) '' S) = inBallBoundary E w k := by
    ext y
    simp only [S, Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, mem_inBallBoundary_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← edist_fbBallDigraph_root_eq_coe_iff hr hkr (e x), e.edist_root_right]
      exact (edist_fbBallDigraph_root_eq_coe_iff hr hkr x).mpr hx
    · intro hy
      have hyB : y ∈ fbBallSet E w r :=
        fbBallSet_mono E w hkr (inBallBoundary_subset_fbBallSet_succ E w k
          (mem_inBallBoundary_iff.mpr hy))
      refine ⟨e.symm ⟨y, hyB⟩, ?_, by simp⟩
      rw [← edist_fbBallDigraph_root_eq_coe_iff hr hkr, e.symm.edist_root_right]
      exact (edist_fbBallDigraph_root_eq_coe_iff hr hkr ⟨y, hyB⟩).mpr hy
  have him0 : (Subtype.val '' S) = inBallBoundary D v k := by
    ext z; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fbBallSet_mono D v hkr
      (inBallBoundary_subset_fbBallSet_succ D v k hz), hz⟩⟩
  calc (inBallBoundary D v k).encard
      = (Subtype.val '' S).encard := by rw [him0]
    _ = S.encard := Subtype.val_injective.encard_image S
    _ = ((Subtype.val ∘ e) '' S).encard :=
        ((Subtype.val_injective.comp e.injective).encard_image S).symm
    _ = (inBallBoundary E w k).encard := by rw [him]

theorem PointedDigraphIso.fbBall_outBallBoundary_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k < r)
    (e : PointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (outBallBoundary D v k).encard = (outBallBoundary E w k).encard := by
  let e' : PointedDigraphIso (fbBallDigraph D.reverse v r) (fbBallRoot D.reverse v hr)
      (fbBallDigraph E.reverse w r) (fbBallRoot E.reverse w hr) :=
    (fbBallDigraphReverseIso D v hr).symm.trans
      (e.reverse.trans (fbBallDigraphReverseIso E w hr))
  simpa [inBallBoundary_reverse] using
    PointedDigraphIso.fbBall_inBallBoundary_encard_eq hr hkr e'

theorem PointedDigraphIso.fbBall_inOutInter_encard_eq {D : Digraph V} {v : V}
    {E : Digraph W} {w : W} {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (e : PointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr)) :
    (inBallSet D v k ∩ outBallSet D v k).encard =
      (inBallSet E w k ∩ outBallSet E w k).encard := by
  let S : Set (fbBallSet D v r) := {x | x.1 ∈ inBallSet D v k ∩ outBallSet D v k}
  have him : ((Subtype.val ∘ e) '' S) = inBallSet E w k ∩ outBallSet E w k := by
    ext y
    simp only [S, Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_inter_iff,
      mem_inBallSet_iff, mem_outBallSet_iff]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      rw [← edist_fbBallDigraph_root_lt_iff hr hkr (e x),
        ← edist_root_fbBallDigraph_lt_iff hr hkr (e x),
        e.edist_root_right, e.edist_root_left]
      exact ⟨(edist_fbBallDigraph_root_lt_iff hr hkr x).mpr hx1,
        (edist_root_fbBallDigraph_lt_iff hr hkr x).mpr hx2⟩
    · rintro ⟨hy1, hy2⟩
      have hyB : y ∈ fbBallSet E w r :=
        fbBallSet_mono E w hkr (inBallSet_subset_fbBallSet E w k (mem_inBallSet_iff.mpr hy1))
      refine ⟨e.symm ⟨y, hyB⟩, ?_, by simp⟩
      rw [← edist_fbBallDigraph_root_lt_iff hr hkr,
        ← edist_root_fbBallDigraph_lt_iff hr hkr,
        e.symm.edist_root_right, e.symm.edist_root_left]
      exact ⟨(edist_fbBallDigraph_root_lt_iff hr hkr ⟨y, hyB⟩).mpr hy1,
        (edist_root_fbBallDigraph_lt_iff hr hkr ⟨y, hyB⟩).mpr hy2⟩
  have him0 : (Subtype.val '' S) = inBallSet D v k ∩ outBallSet D v k := by
    ext z
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz,
      fun ⟨hz1, hz2⟩ ↦ ⟨fbBallSet_mono D v hkr (inBallSet_subset_fbBallSet D v k hz1),
        ⟨hz1, hz2⟩⟩⟩
  calc (inBallSet D v k ∩ outBallSet D v k).encard
      = (Subtype.val '' S).encard := by rw [him0]
    _ = S.encard := Subtype.val_injective.encard_image S
    _ = ((Subtype.val ∘ e) '' S).encard :=
        ((Subtype.val_injective.comp e.injective).encard_image S).symm
    _ = (inBallSet E w k ∩ outBallSet E w k).encard := by rw [him]

end IsoInvarianceAndBoundary

end Papers.arxiv_2403_02137
