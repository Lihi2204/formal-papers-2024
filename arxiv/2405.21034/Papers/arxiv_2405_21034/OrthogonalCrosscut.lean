module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.HananSnap

import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Orthogonal Crosscut Separation and L1 Geodesic Additivity (Section 3)

This module establishes the crosscut separation geometry, rectilinear path splitting, orthogonal
L1 geodesic additivity, unique closest point on any axis-aligned segment, and Hanan-grid
integrality of closest points (`main.tex:90-100`):

## Main results
* `crosscut_split_polygonRegion`: any straight-line crosscut `segment ℝ u v` splits
  `polygonRegion P` into two closed Jordan domains `R₁, R₂` meeting along `segment ℝ u v`, with
  opposite open half-disks around any interior crosscut point lying in opposite sides.
* `exists_horizontal_crosscut_of_notMem_hananY`, `exists_vertical_crosscut_of_notMem_hananX`:
  every non-Hanan horizontal or vertical line through a point of `polygonRegion P` yields a
  genuine crosscut of `polygonInterior P`.
* `rectilinearPath_split_of_mem_image`: splitting a rectilinear path at any point of its image
  preserves total L1 length.
* `exists_unique_l1_closest_on_axisAligned_segment`: for any `p ∈ polygonRegion P` and any
  axis-aligned segment `segment ℝ u v ⊆ polygonRegion P`, there exists a unique point
  `p' ∈ segment ℝ u v` satisfying orthogonal L1 additivity
  `l1GeodesicEDist P p p' + ENNReal.ofReal (l1Dist p' q) = l1GeodesicEDist P p q`
  for all `q ∈ segment ℝ u v` (`main.tex:99`).
* `l1_closest_mem_hananGridPoints`: when `p, u, v ∈ hananGridPoints P s`, the unique closest
  point `p'` also lies in `hananGridPoints P s`.
* `l1_greedy_replacement_le`: replacing an arbitrary contact point on an axis-aligned segment by
  the unique L1 closest point never increases the L1 length of the two-leg detour (`main.tex:99`).
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 1: Crosscut Separation and Path Splitting -/

/-- Any straight-line crosscut `segment ℝ u v` of `polygonInterior P` splits `polygonRegion P`
into two closed Jordan domains `R₁, R₂` with `R₁ ∪ R₂ = polygonRegion P`, `R₁ ∩ R₂ = segment ℝ u v`,
and `segment ℝ u v ⊆ frontier R₁ ∩ frontier R₂`. -/
theorem crosscut_split_polygonRegion {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {u v : ℂ} (huv : u ≠ v) (hu : u ∈ polygonBoundary P) (hv : v ∈ polygonBoundary P)
    (hopen : openSegment ℝ u v ⊆ polygonInterior P) :
    ∃ R₁ R₂ : Set ℂ,
      IsClosed R₁ ∧ IsClosed R₂ ∧
      R₁ ∪ R₂ = polygonRegion P ∧
      R₁ ∩ R₂ = segment ℝ u v ∧
      segment ℝ u v ⊆ frontier R₁ ∧
      segment ℝ u v ⊆ frontier R₂ ∧
      (∃ J₁ J₂ : Set ℂ, IsJordanCurve J₁ ∧ IsJordanCurve J₂ ∧
        R₁ = filledHull J₁ ∧ R₂ = filledHull J₂ ∧
        segment ℝ u v ⊆ J₁ ∧ segment ℝ u v ⊆ J₂) := by
  let τ : Path u v :=
    { toFun := fun t ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hτ_range : range τ = segment ℝ u v := by
    ext z
    rw [mem_range]
    change (∃ t : I, (1 - (t : ℝ)) • u + (t : ℝ) • v = z) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • u + b • v = z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨⟨b, hb, by linarith⟩, ?_⟩
      change (1 - b) • u + b • v = a • u + b • v
      rw [show 1 - b = a by linarith]
  have hτ_inj : Function.Injective τ := by
    intro t₁ t₂ h
    have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (v - u) = 0 := by
      have h1 : (1 - (t₁ : ℝ)) • u + (t₁ : ℝ) • v - ((1 - (t₂ : ℝ)) • u + (t₂ : ℝ) • v) = 0 :=
        sub_eq_zero.mpr h
      have h2 : ((t₁ : ℝ) - (t₂ : ℝ)) • (v - u) =
          (1 - (t₁ : ℝ)) • u + (t₁ : ℝ) • v - ((1 - (t₂ : ℝ)) • u + (t₂ : ℝ) • v) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [h2, h1]
    rcases smul_eq_zero.mp hsub with h0 | hvu
    · exact Subtype.ext (sub_eq_zero.mp h0)
    · exact False.elim (huv (sub_eq_zero.mp hvu).symm)
  have hτ_cross : τ.IsCrosscut (polygonInterior P) := by
    rw [Path.isCrosscut_def]
    refine ⟨hτ_inj, ?_, ?_, ?_⟩
    · rwa [frontier_polygonInterior]
    · rwa [frontier_polygonInterior]
    · intro t ht
      exact hopen ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht.2, ht.1, by ring, rfl⟩
  have hJC : IsJordanCurve (frontier (polygonInterior P)) := by
    rw [frontier_polygonInterior]; exact isJordanCurve_polygonBoundary P
  obtain ⟨α, β, _, _, _, _, hJ₁, hJ₂, hunion, hinter⟩ :=
    hτ_cross.exists_filledHull_union_filledHull_eq_closure (isOpen_polygonInterior P)
      (isBounded_polygonInterior P) hJC
  rw [closure_polygonInterior] at hunion
  rw [hτ_range] at hunion hinter hJ₁ hJ₂
  refine ⟨filledHull (segment ℝ u v ∪ range α), filledHull (segment ℝ u v ∪ range β),
    hJ₁.isCompact.isClosed.isClosed_filledHull, hJ₂.isCompact.isClosed.isClosed_filledHull, hunion,
      hinter, ?_, ?_,
    ⟨segment ℝ u v ∪ range α, segment ℝ u v ∪ range β, hJ₁, hJ₂, rfl, rfl,
      subset_union_left, subset_union_left⟩⟩
  · rw [hJ₁.frontier_filledHull]; exact subset_union_left
  · rw [hJ₂.frontier_filledHull]; exact subset_union_left

/-- Any continuous path in `R₁ ∪ R₂` joining a point of `R₁` to a point of `R₂` (for closed `R₁`,
`R₂`) must hit `R₁ ∩ R₂`. -/
theorem path_hits_inter_of_closed_cover {R₁ R₂ : Set ℂ} (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂)
    {a b : ℂ} (ha : a ∈ R₁) (hb : b ∈ R₂)
    (γ : Path a b) (hγ : ∀ t : I, γ t ∈ R₁ ∪ R₂) :
    ∃ t : I, γ t ∈ R₁ ∩ R₂ := by
  let S₁ : Set I := { t : I | γ t ∈ R₁ }
  let S₂ : Set I := { t : I | γ t ∈ R₂ }
  have hS₁ : IsClosed S₁ := hR₁.preimage γ.continuous
  have hS₂ : IsClosed S₂ := hR₂.preimage γ.continuous
  have h0 : (0 : I) ∈ S₁ := by change γ 0 ∈ R₁; rwa [γ.source]
  have h1 : (1 : I) ∈ S₂ := by change γ 1 ∈ R₂; rwa [γ.target]
  by_contra hnone
  push Not at hnone
  have hsub : (univ : Set I) ⊆ S₁ᶜ ∪ S₂ᶜ := fun t _ ↦ by
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact hnone t ⟨hnot.1, hnot.2⟩
  have hne1 : ((univ : Set I) ∩ S₁ᶜ).Nonempty :=
    ⟨1, mem_univ 1, fun h1' ↦ hnone 1 ⟨h1', h1⟩⟩
  have hne2 : ((univ : Set I) ∩ S₂ᶜ).Nonempty :=
    ⟨0, mem_univ 0, fun h0' ↦ hnone 0 ⟨h0, h0'⟩⟩
  obtain ⟨t, _, ht1, ht2⟩ := isConnected_univ.isPreconnected S₁ᶜ S₂ᶜ
    hS₁.isOpen_compl hS₂.isOpen_compl hsub hne1 hne2
  exact (hγ t).elim ht1 ht2

/-- Connectedness separation: if `S` is connected, contained in `R₁ ∪ R₂` (with `R₁, R₂` closed),
and disjoint from `R₁ ∩ R₂`, then `S ⊆ R₁` or `S ⊆ R₂`. -/
theorem connected_subset_left_or_right_of_disjoint_inter {R₁ R₂ S : Set ℂ}
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hSconn : IsConnected S)
    (hSsub : S ⊆ R₁ ∪ R₂) (hdisj : Disjoint S (R₁ ∩ R₂)) :
    S ⊆ R₁ ∨ S ⊆ R₂ := by
  by_contra hnot
  push Not at hnot
  rw [Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨x, hxS, hx1⟩, ⟨y, hyS, hy2⟩⟩ := hnot
  have hsub : S ⊆ R₁ᶜ ∪ R₂ᶜ := fun z hz ↦ by
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact Set.disjoint_left.mp hdisj hz ⟨h.1, h.2⟩
  obtain ⟨w, hwS, hw1, hw2⟩ := hSconn.isPreconnected R₁ᶜ R₂ᶜ
    hR₁.isOpen_compl hR₂.isOpen_compl hsub ⟨x, hxS, hx1⟩ ⟨y, hyS, hy2⟩
  exact (hSsub hwS).elim hw1 hw2

/-- Every point `w ∈ segment ℝ x y` splits the L1 distance additively:
`l1Dist x w + l1Dist w y = l1Dist x y`. -/
theorem l1Dist_add_of_mem_segment {x y w : ℂ} (hw : w ∈ segment ℝ x y) :
    l1Dist x w + l1Dist w y = l1Dist x y := by
  rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hre1 : x.re - ((1 - b) • x + b • y).re = b * (x.re - y.re) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hre2 : ((1 - b) • x + b • y).re - y.re = (1 - b) * (x.re - y.re) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  have him1 : x.im - ((1 - b) • x + b • y).im = b * (x.im - y.im) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; ring
  have him2 : ((1 - b) • x + b • y).im - y.im = (1 - b) * (x.im - y.im) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; ring
  rw [l1Dist_eq, l1Dist_eq, l1Dist_eq, hre1, hre2, him1, him2,
    abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
  ring

/-- Any point on an axis-aligned segment is axis-aligned with both endpoints. -/
theorem isAxisAligned_of_mem_segment {x y w : ℂ} (hax : IsAxisAligned x y)
    (hw : w ∈ segment ℝ x y) :
    IsAxisAligned x w ∧ IsAxisAligned w y := by
  rcases hw with ⟨a, b, _, _, hab, rfl⟩
  rw [isAxisAligned_iff] at hax
  rw [isAxisAligned_iff, isAxisAligned_iff]
  rcases hax with hre | him
  · have hwre : (a • x + b • y).re = x.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← hre]
      linear_combination x.re * hab
    exact ⟨Or.inl hwre.symm, Or.inl (hwre.trans hre)⟩
  · have hwim : (a • x + b • y).im = x.im := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, ← him]
      linear_combination x.im * hab
    exact ⟨Or.inr hwim.symm, Or.inr (hwim.trans him)⟩

/-- Splitting a rectilinear path at any point `w ∈ π.image` into two rectilinear paths whose
lengths sum to `π.length`. -/
theorem rectilinearPath_split_of_mem_image {R : Set ℂ} {a b w : ℂ}
    (π : RectilinearPath R a b) (hw : w ∈ π.image) :
    ∃ (π₁ : RectilinearPath R a w) (π₂ : RectilinearPath R w b),
      π₁.length + π₂.length = π.length := by
  have hshift : ∀ (L : List (ℂ × ℂ)) (init : ℝ),
      L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
        init + L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro L; induction L with
    | nil => intro init; simp
    | cons e es ih =>
      intro init; simp only [List.foldl_cons, zero_add]
      rw [ih (init + l1Dist e.1 e.2), ih (l1Dist e.1 e.2), add_assoc]
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []) (a' b' : ℂ),
      l.head hne = a' → l.getLast hne = b' →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) →
      (w ∈ l ∨ ∃ u v, (u, v) ∈ l.zip l.tail ∧ w ∈ segment ℝ u v) →
      ∃ (π₁ : RectilinearPath R a' w) (π₂ : RectilinearPath R w b'),
        π₁.length + π₂.length =
          (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne a' b' ha' hb' hch hwmem
      have hxa : x = a' := by simpa using ha'
      subst hxa
      cases xs with
      | nil =>
        have hxb : x = b' := by simpa using hb'
        subst hxb
        have hwx : w = x := by
          rcases hwmem with hm | ⟨_, _, hnil, _⟩
          · simpa using hm
          · simp at hnil
        subst hwx
        refine ⟨RectilinearPath.refl w, RectilinearPath.refl w, ?_⟩
        simp [RectilinearPath.length_refl]
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hseg_xy : IsAxisAligned x y ∧ segment ℝ x y ⊆ R := hch.1
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hb2 : (y :: ys).getLast hne2 = b' := by simpa using hb'
        have hcase : w ∈ segment ℝ x y ∨
            (w ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧ w ∈ segment ℝ u v) := by
          rcases hwmem with hm | ⟨u, v, huv, hwseg⟩
          · rw [List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact Or.inl (left_mem_segment ℝ w y)
            · exact Or.inr (Or.inl hm')
          · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at huv
            rcases huv with ⟨rfl, rfl⟩ | huv'
            · exact Or.inl hwseg
            · exact Or.inr (Or.inr ⟨u, v, huv', hwseg⟩)
        rcases hcase with hwseg | hwrest
        · obtain ⟨hax1, hax2⟩ := isAxisAligned_of_mem_segment hseg_xy.1 hwseg
          have hsub1 : segment ℝ x w ⊆ R :=
            ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hwseg).trans hseg_xy.2
          have hsub2 : segment ℝ w y ⊆ R :=
            ((convex_segment x y).segment_subset hwseg (right_mem_segment ℝ x y)).trans hseg_xy.2
          let π₁ : RectilinearPath R x w :=
            { pts := [x, w]
              nonempty := List.cons_ne_nil _ _
              head_eq := rfl
              last_eq := rfl
              chain_valid := by
                rw [List.isChain_cons_cons]; exact ⟨⟨hax1, hsub1⟩, List.isChain_singleton w⟩ }
          let π₂ : RectilinearPath R w b' :=
            { pts := w :: y :: ys
              nonempty := List.cons_ne_nil _ _
              head_eq := rfl
              last_eq := by simpa using hb2
              chain_valid := by rw [List.isChain_cons_cons]; exact ⟨⟨hax2, hsub2⟩, hch.2⟩ }
          refine ⟨π₁, π₂, ?_⟩
          rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
          simp only [π₁, π₂, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
            List.foldl_cons, List.foldl_nil, zero_add]
          rw [hshift ((y :: ys).zip ys) (l1Dist w y), hshift ((y :: ys).zip ys) (l1Dist x y),
            ← add_assoc, l1Dist_add_of_mem_segment hwseg]
        · obtain ⟨π₁', π₂', hlen'⟩ := ih hne2 y b' rfl hb2 hch.2 hwrest
          let seg : RectilinearPath R x y :=
            { pts := [x, y]
              nonempty := List.cons_ne_nil _ _
              head_eq := rfl
              last_eq := rfl
              chain_valid := by
                rw [List.isChain_cons_cons]; exact ⟨hseg_xy, List.isChain_singleton y⟩ }
          have hseg_len : seg.length = l1Dist x y := by
            rw [RectilinearPath.length_eq_foldl]; simp [seg]
          refine ⟨seg.trans π₁', π₂', ?_⟩
          rw [RectilinearPath.length_trans, hseg_len, add_assoc, hlen']
          simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [hshift _ (l1Dist x y)]
  obtain ⟨π₁, π₂, hlen⟩ := hmain π.pts π.nonempty a b π.head_eq π.last_eq π.chain_valid
    (RectilinearPath.mem_image_iff.mp hw)
  exact ⟨π₁, π₂, hlen.trans (RectilinearPath.length_eq_foldl π).symm⟩

/-! ### Part 2: Maximal Non-Hanan Horizontal and Vertical Crosscuts -/

/-- Any non-Hanan horizontal line through a point `q ∈ polygonRegion P` (with `q.im ∉ hananY P p`)
cuts `polygonRegion P` along a maximal horizontal crosscut `[x_L, x_R] × {q.im}` with
`x_L < x_R`, `x_L ≤ q.re ≤ x_R`, endpoints on `polygonBoundary P`, and open segment in
`polygonInterior P`. -/
theorem exists_horizontal_crosscut_of_notMem_hananY {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (p : ℂ) {q : ℂ} (hq : q ∈ polygonRegion P)
    (hq_notY : q.im ∉ hananY P p) :
    ∃ xL xR : ℝ, xL < xR ∧ xL ≤ q.re ∧ q.re ≤ xR ∧
      (⟨xL, q.im⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨xR, q.im⟩ : ℂ) ∈ polygonBoundary P ∧
      openSegment ℝ (⟨xL, q.im⟩ : ℂ) ⟨xR, q.im⟩ ⊆ polygonInterior P ∧
      segment ℝ (⟨xL, q.im⟩ : ℂ) ⟨xR, q.im⟩ ⊆ polygonRegion P := by
  let SR : Set ℝ := { x : ℝ | q.re ≤ x ∧ ∀ t ∈ Icc q.re x, (⟨t, q.im⟩ : ℂ) ∈ polygonRegion P }
  let SL : Set ℝ := { x : ℝ | x ≤ q.re ∧ ∀ t ∈ Icc x q.re, (⟨t, q.im⟩ : ℂ) ∈ polygonRegion P }
  have hSR_ne : SR.Nonempty := ⟨q.re, le_rfl, fun t ht ↦ by
    have : t = q.re := le_antisymm ht.2 ht.1
    simpa [this] using hq⟩
  have hSL_ne : SL.Nonempty := ⟨q.re, le_rfl, fun t ht ↦ by
    have : t = q.re := le_antisymm ht.2 ht.1
    simpa [this] using hq⟩
  have hSR_bdd : BddAbove SR := ⟨(hananX P p).max' (hananX_nonempty P p), fun x hx ↦
    (polygonRegion_subset_hananBox p (hx.2 x ⟨hx.1, le_rfl⟩)).2.1⟩
  have hSL_bdd : BddBelow SL := ⟨(hananX P p).min' (hananX_nonempty P p), fun x hx ↦
    (polygonRegion_subset_hananBox p (hx.2 x ⟨le_rfl, hx.1⟩)).1⟩
  let xR := sSup SR
  let xL := sInf SL
  have hxL_le : xL ≤ q.re := csInf_le hSL_bdd ⟨le_rfl, fun t ht ↦ by
    have : t = q.re := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  have hq_le_xR : q.re ≤ xR := le_csSup hSR_bdd ⟨le_rfl, fun t ht ↦ by
    have : t = q.re := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  obtain ⟨a0, b0, hcell0_sub, hq_cell0⟩ := exists_closedHananCell_mem hP p hq
  rw [mem_closedHananCell_iff] at hq_cell0
  have hx0_lt : hananXEmb P p ⟨a0.val, by omega⟩ < hananXEmb P p ⟨a0.val + 1, by omega⟩ :=
    (hananXEmb P p).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a0.val))
  have hy0_lt : hananYEmb P p ⟨b0.val, by omega⟩ < q.im ∧
      q.im < hananYEmb P p ⟨b0.val + 1, by omega⟩ :=
    ⟨lt_of_le_of_ne hq_cell0.2.2.1 fun h ↦
        hq_notY (h ▸ hananYEmb_mem P p _),
     lt_of_le_of_ne hq_cell0.2.2.2 fun h ↦
        hq_notY (h ▸ hananYEmb_mem P p _)⟩
  have hxL_le_a0 : xL ≤ hananXEmb P p ⟨a0.val, by omega⟩ := by
    refine csInf_le hSL_bdd ⟨hq_cell0.1, fun t ht ↦ hcell0_sub ?_⟩
    rw [mem_closedHananCell_iff]
    exact ⟨ht.1, ht.2.trans hq_cell0.2.1, hq_cell0.2.2.1, hq_cell0.2.2.2⟩
  have ha0_le_xR : hananXEmb P p ⟨a0.val + 1, by omega⟩ ≤ xR := by
    refine le_csSup hSR_bdd ⟨hq_cell0.2.1, fun t ht ↦ hcell0_sub ?_⟩
    rw [mem_closedHananCell_iff]
    exact ⟨hq_cell0.1.trans ht.1, ht.2, hq_cell0.2.2.1, hq_cell0.2.2.2⟩
  have hxL_lt_xR : xL < xR := lt_of_le_of_lt hxL_le_a0 (lt_of_lt_of_le hx0_lt ha0_le_xR)
  have hIcc_mem : ∀ t ∈ Icc xL xR, (⟨t, q.im⟩ : ℂ) ∈ polygonRegion P := by
    intro t ht
    by_cases hteq : t = xR
    · subst hteq
      rw [← (isClosed_polygonRegion P).closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hxSR, hlt⟩ := exists_lt_of_lt_csSup hSR_ne (show xR - ε < xR by linarith)
      refine ⟨⟨x, q.im⟩, hxSR.2 x ⟨hxSR.1, le_rfl⟩, ?_⟩
      have hxle : x ≤ xR := le_csSup hSR_bdd hxSR
      have hdist : dist (⟨xR, q.im⟩ : ℂ) ⟨x, q.im⟩ = |xR - x| := by
        rw [dist_eq_norm, show (⟨xR, q.im⟩ : ℂ) - ⟨x, q.im⟩ = ((xR - x : ℝ) : ℂ) by
          apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_nonneg (by linarith)]; linarith
    · by_cases hteqL : t = xL
      · subst hteqL
        rw [← (isClosed_polygonRegion P).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨x, hxSL, hlt⟩ := exists_lt_of_csInf_lt hSL_ne (show xL < xL + ε by linarith)
        refine ⟨⟨x, q.im⟩, hxSL.2 x ⟨le_rfl, hxSL.1⟩, ?_⟩
        have hxge : xL ≤ x := csInf_le hSL_bdd hxSL
        have hdist : dist (⟨xL, q.im⟩ : ℂ) ⟨x, q.im⟩ = |x - xL| := by
          rw [dist_eq_norm, show (⟨xL, q.im⟩ : ℂ) - ⟨x, q.im⟩ = -((x - xL : ℝ) : ℂ) by
            apply Complex.ext <;> simp, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_nonneg (by linarith)]; linarith
      · rcases le_total t q.re with htq | hqt
        · have ht_gt : xL < t := lt_of_le_of_ne ht.1 (Ne.symm hteqL)
          obtain ⟨x, hxSL, hxlt⟩ := exists_lt_of_csInf_lt hSL_ne ht_gt
          exact hxSL.2 t ⟨hxlt.le, htq⟩
        · have ht_lt : t < xR := lt_of_le_of_ne ht.2 hteq
          obtain ⟨x, hxSR, hxgt⟩ := exists_lt_of_lt_csSup hSR_ne ht_lt
          exact hxSR.2 t ⟨hqt, hxgt.le⟩
  have hseg_sub : segment ℝ (⟨xL, q.im⟩ : ℂ) ⟨xR, q.im⟩ ⊆ polygonRegion P := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    have hzeq : u • (⟨xL, q.im⟩ : ℂ) + v • (⟨xR, q.im⟩ : ℂ) = ⟨u * xL + v * xR, q.im⟩ := by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination q.im * huv
    rw [hzeq]
    have hv_eq : v = 1 - u := by linarith
    subst hv_eq
    exact hIcc_mem _ ⟨by nlinarith, by nlinarith⟩
  have hxL_bd : (⟨xL, q.im⟩ : ℂ) ∈ polygonBoundary P := by
    by_contra hnot
    have hint : (⟨xL, q.im⟩ : ℂ) ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]
      exact ⟨hIcc_mem xL ⟨le_rfl, hxL_lt_xR.le⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : xL - δ / 2 ∈ SL := by
      refine ⟨by linarith, fun t ht ↦ ?_⟩
      rcases le_total t xL with htl | htr
      · apply polygonInterior_subset_polygonRegion P
        apply hball
        rw [Metric.mem_ball, dist_eq_norm,
          show (⟨t, q.im⟩ : ℂ) - ⟨xL, q.im⟩ = ((t - xL : ℝ) : ℂ) by apply Complex.ext <;> simp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith [ht.1]
      · exact hIcc_mem t ⟨htr, ht.2.trans hq_le_xR⟩
    have := csInf_le hSL_bdd hmem
    linarith
  have hxR_bd : (⟨xR, q.im⟩ : ℂ) ∈ polygonBoundary P := by
    by_contra hnot
    have hint : (⟨xR, q.im⟩ : ℂ) ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]
      exact ⟨hIcc_mem xR ⟨hxL_lt_xR.le, le_rfl⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : xR + δ / 2 ∈ SR := by
      refine ⟨by linarith, fun t ht ↦ ?_⟩
      rcases le_total t xR with htl | htr
      · exact hIcc_mem t ⟨hxL_le.trans ht.1, htl⟩
      · apply polygonInterior_subset_polygonRegion P
        apply hball
        rw [Metric.mem_ball, dist_eq_norm,
          show (⟨t, q.im⟩ : ℂ) - ⟨xR, q.im⟩ = ((t - xR : ℝ) : ℂ) by apply Complex.ext <;> simp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith [ht.2]
    have := le_csSup hSR_bdd hmem
    linarith
  have hopen_sub : openSegment ℝ (⟨xL, q.im⟩ : ℂ) ⟨xR, q.im⟩ ⊆ polygonInterior P := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    let t := u * xL + v * xR
    have hzeq : u • (⟨xL, q.im⟩ : ℂ) + v • (⟨xR, q.im⟩ : ℂ) = ⟨t, q.im⟩ := by
      apply Complex.ext <;>
        simp only [t, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination q.im * huv
    rw [hzeq]
    have hv_eq : v = 1 - u := by linarith
    have ht_gt : xL < t := by dsimp only [t]; rw [hv_eq]; nlinarith
    have ht_lt : t < xR := by dsimp only [t]; rw [hv_eq]; nlinarith
    rw [polygonInterior_eq_sdiff]
    refine ⟨hIcc_mem t ⟨ht_gt.le, ht_lt.le⟩, fun hbd ↦ ?_⟩
    -- Since `q.im ∉ hananY P p`, `⟨t, q.im⟩ ∈ polygonBoundary P` forces `t ∈ hananX P p`.
    have ht_memX : t ∈ hananX P p := by
      rw [polygonBoundary_eq_boundary, Polygon.boundary, mem_iUnion] at hbd
      obtain ⟨i, hi⟩ := hbd
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hi
      rcases hi with ⟨a, b, ha, hb, hab, heq⟩
      rcases hP.edge_axisAligned i with hre | him
      · have : t = (P.toPolygon i).re := by
          have := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← hre] at this
          rw [← this]; linear_combination (P.toPolygon i).re * hab
        exact this ▸ vertex_re_mem_hananX P p i
      · have : q.im = (P.toPolygon i).im := by
          have := congrArg Complex.im heq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, ← him] at this
          rw [← this]; linear_combination (P.toPolygon i).im * hab
        exact False.elim (hq_notY (this ▸ vertex_im_mem_hananY P p i))
    obtain ⟨j, hj⟩ : ∃ j : Fin (hananX P p).card, hananXEmb P p j = t := by
      have : t ∈ range (hananXEmb P p) := by
        rw [range_hananXEmb]; exact ht_memX
      exact this
    have hboxL := polygonRegion_subset_hananBox p (hIcc_mem xL ⟨le_rfl, hxL_lt_xR.le⟩)
    have hboxR := polygonRegion_subset_hananBox p (hIcc_mem xR ⟨hxL_lt_xR.le, le_rfl⟩)
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = ⟨0, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      have hmin : hananXEmb P p ⟨0, by have := j.isLt; omega⟩ =
          (hananX P p).min' (hananX_nonempty P p) := by
        apply le_antisymm
        · obtain ⟨j', hj'⟩ : ∃ j', hananXEmb P p j' = (hananX P p).min' (hananX_nonempty P p) := by
            have : (hananX P p).min' (hananX_nonempty P p) ∈ range (hananXEmb P p) := by
              rw [range_hananXEmb]; exact Finset.min'_mem _ _
            exact this
          rw [← hj']; exact (hananXEmb P p).monotone (Nat.zero_le _)
        · exact Finset.min'_le _ _ (hananXEmb_mem P p _)
      rw [hj0, hmin] at hj
      linarith [hboxL.1]
    have hj_lt : j.val + 1 < (hananX P p).card := by
      by_contra hlast
      have hje : j = ⟨(hananX P p).card - 1, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      have hmax : hananXEmb P p ⟨(hananX P p).card - 1, by have := j.isLt; omega⟩ =
          (hananX P p).max' (hananX_nonempty P p) := by
        apply le_antisymm
        · exact Finset.le_max' _ _ (hananXEmb_mem P p _)
        · obtain ⟨j', hj'⟩ : ∃ j', hananXEmb P p j' = (hananX P p).max' (hananX_nonempty P p) := by
            have : (hananX P p).max' (hananX_nonempty P p) ∈ range (hananXEmb P p) := by
              rw [range_hananXEmb]; exact Finset.max'_mem _ _
            exact this
          rw [← hj']; exact (hananXEmb P p).monotone (show j'.val ≤ _ by have := j'.isLt; omega)
      rw [hje, hmax] at hj
      linarith [hboxR.2.1]
    let aL : Fin ((hananX P p).card - 1) := ⟨j.val - 1, by omega⟩
    let aR : Fin ((hananX P p).card - 1) := ⟨j.val, by omega⟩
    have hxprev_lt : hananXEmb P p ⟨aL.val, by omega⟩ < t := by
      rw [← hj]; exact (hananXEmb P p).strictMono (Fin.mk_lt_mk.mpr (by dsimp only [aL]; omega))
    have ht_lt_next : t < hananXEmb P p ⟨aR.val + 1, by omega⟩ := by
      rw [← hj]; exact (hananXEmb P p).strictMono (Fin.mk_lt_mk.mpr (by dsimp only [aR]; omega))
    have haL_next : hananXEmb P p ⟨aL.val + 1, by omega⟩ = t := by
      rw [← hj]; congr 1; exact Fin.ext (by dsimp only [aL]; omega)
    have haR_cur : hananXEmb P p ⟨aR.val, by omega⟩ = t := by
      rw [← hj]
    -- Both adjacent open Hanan cells `aL` and `aR` meet `polygonRegion P`, hence lie in
    -- `polygonRegion P`!
    have hcellL : closedHananCell P p aL b0 ⊆ polygonRegion P := by
      let tL := (max xL (hananXEmb P p ⟨aL.val, by omega⟩) + t) / 2
      have htL_mem : (⟨tL, q.im⟩ : ℂ) ∈ openHananCell P p aL b0 := by
        rw [mem_openHananCell_iff, haL_next]
        have h1 : max xL (hananXEmb P p ⟨aL.val, by omega⟩) < t := max_lt ht_gt hxprev_lt
        have h2 : hananXEmb P p ⟨aL.val, by omega⟩ ≤ max xL (hananXEmb P p ⟨aL.val, by omega⟩) :=
          le_max_right _ _
        exact ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith, hy0_lt.1, hy0_lt.2⟩
      have htL_P : (⟨tL, q.im⟩ : ℂ) ∈ polygonRegion P := by
        have h1 : xL ≤ max xL (hananXEmb P p ⟨aL.val, by omega⟩) := le_max_left _ _
        have h2 : max xL (hananXEmb P p ⟨aL.val, by omega⟩) < t := max_lt ht_gt hxprev_lt
        exact hIcc_mem tL ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
      rcases openHananCell_subset_interior_or_disjoint hP p aL b0 with ⟨_, hcl⟩ | hdisj
      · exact hcl
      · exact False.elim (Set.disjoint_left.mp hdisj htL_mem htL_P)
    have hcellR : closedHananCell P p aR b0 ⊆ polygonRegion P := by
      let tR := (t + min xR (hananXEmb P p ⟨aR.val + 1, by omega⟩)) / 2
      have htR_mem : (⟨tR, q.im⟩ : ℂ) ∈ openHananCell P p aR b0 := by
        rw [mem_openHananCell_iff, haR_cur]
        have h1 : t < min xR (hananXEmb P p ⟨aR.val + 1, by omega⟩) := lt_min ht_lt ht_lt_next
        have h2 : min xR (hananXEmb P p ⟨aR.val + 1, by omega⟩) ≤
            hananXEmb P p ⟨aR.val + 1, by omega⟩ := min_le_right _ _
        exact ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith, hy0_lt.1, hy0_lt.2⟩
      have htR_P : (⟨tR, q.im⟩ : ℂ) ∈ polygonRegion P := by
        have h1 : min xR (hananXEmb P p ⟨aR.val + 1, by omega⟩) ≤ xR := min_le_left _ _
        have h2 : t < min xR (hananXEmb P p ⟨aR.val + 1, by omega⟩) := lt_min ht_lt ht_lt_next
        exact hIcc_mem tR ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
      rcases openHananCell_subset_interior_or_disjoint hP p aR b0 with ⟨_, hcl⟩ | hdisj
      · exact hcl
      · exact False.elim (Set.disjoint_left.mp hdisj htR_mem htR_P)
    -- Open rectangle `(x_{j-1}, x_{j+1}) × (y_b0, y_{b0+1}) ⊆ closedHananCell aL b0 ∪ aR b0 ⊆ P`!
    let U : Set ℂ := { w : ℂ | hananXEmb P p ⟨aL.val, by omega⟩ < w.re ∧
        w.re < hananXEmb P p ⟨aR.val + 1, by omega⟩ ∧
        hananYEmb P p ⟨b0.val, by omega⟩ < w.im ∧ w.im < hananYEmb P p ⟨b0.val + 1, by omega⟩ }
    have hU_open : IsOpen U := by
      have heq : U = ({ w : ℂ | hananXEmb P p ⟨aL.val, by omega⟩ < w.re } ∩
          { w : ℂ | w.re < hananXEmb P p ⟨aR.val + 1, by omega⟩ }) ∩
          ({ w : ℂ | hananYEmb P p ⟨b0.val, by omega⟩ < w.im } ∩
          { w : ℂ | w.im < hananYEmb P p ⟨b0.val + 1, by omega⟩ }) := by
        ext w; simp only [U, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq]
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    have hU_sub : U ⊆ polygonRegion P := fun w ⟨h1, h2, h3, h4⟩ ↦ by
      rcases le_total w.re t with hle | hge
      · exact hcellL (mem_closedHananCell_iff.mpr ⟨h1.le, haL_next.symm ▸ hle, h3.le, h4.le⟩)
      · exact hcellR (mem_closedHananCell_iff.mpr ⟨haR_cur.symm ▸ hge, h2.le, h3.le, h4.le⟩)
    have ht_int : (⟨t, q.im⟩ : ℂ) ∈ interior (polygonRegion P) :=
      mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hxprev_lt, ht_lt_next, hy0_lt.1, hy0_lt.2⟩⟩
    rw [interior_polygonRegion, polygonInterior_eq_sdiff] at ht_int
    exact ht_int.2 hbd
  exact ⟨xL, xR, hxL_lt_xR, hxL_le, hq_le_xR, hxL_bd, hxR_bd, hopen_sub, hseg_sub⟩

/-- Symmetric vertical crosscut theorem: any non-Hanan vertical line through `q ∈ polygonRegion P`
(with `q.re ∉ hananX P p`) cuts `polygonRegion P` along a maximal vertical crosscut
`{q.re} × [y_B, y_T]`. -/
theorem exists_vertical_crosscut_of_notMem_hananX {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (p : ℂ) {q : ℂ} (hq : q ∈ polygonRegion P)
    (hq_notX : q.re ∉ hananX P p) :
    ∃ yB yT : ℝ, yB < yT ∧ yB ≤ q.im ∧ q.im ≤ yT ∧
      (⟨q.re, yB⟩ : ℂ) ∈ polygonBoundary P ∧
      (⟨q.re, yT⟩ : ℂ) ∈ polygonBoundary P ∧
      openSegment ℝ (⟨q.re, yB⟩ : ℂ) ⟨q.re, yT⟩ ⊆ polygonInterior P ∧
      segment ℝ (⟨q.re, yB⟩ : ℂ) ⟨q.re, yT⟩ ⊆ polygonRegion P := by
  let ST : Set ℝ := { y : ℝ | q.im ≤ y ∧ ∀ t ∈ Icc q.im y, (⟨q.re, t⟩ : ℂ) ∈ polygonRegion P }
  let SB : Set ℝ := { y : ℝ | y ≤ q.im ∧ ∀ t ∈ Icc y q.im, (⟨q.re, t⟩ : ℂ) ∈ polygonRegion P }
  have hST_ne : ST.Nonempty := ⟨q.im, le_rfl, fun t ht ↦ by
    have : t = q.im := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  have hSB_ne : SB.Nonempty := ⟨q.im, le_rfl, fun t ht ↦ by
    have : t = q.im := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  have hST_bdd : BddAbove ST := ⟨(hananY P p).max' (hananY_nonempty P p), fun y hy ↦
    (polygonRegion_subset_hananBox p (hy.2 y ⟨hy.1, le_rfl⟩)).2.2.2⟩
  have hSB_bdd : BddBelow SB := ⟨(hananY P p).min' (hananY_nonempty P p), fun y hy ↦
    (polygonRegion_subset_hananBox p (hy.2 y ⟨le_rfl, hy.1⟩)).2.2.1⟩
  let yT := sSup ST
  let yB := sInf SB
  have hyB_le : yB ≤ q.im := csInf_le hSB_bdd ⟨le_rfl, fun t ht ↦ by
    have : t = q.im := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  have hq_le_yT : q.im ≤ yT := le_csSup hST_bdd ⟨le_rfl, fun t ht ↦ by
    have : t = q.im := le_antisymm ht.2 ht.1; simpa [this] using hq⟩
  obtain ⟨a0, b0, hcell0_sub, hq_cell0⟩ := exists_closedHananCell_mem hP p hq
  rw [mem_closedHananCell_iff] at hq_cell0
  have hy0_lt : hananYEmb P p ⟨b0.val, by omega⟩ < hananYEmb P p ⟨b0.val + 1, by omega⟩ :=
    (hananYEmb P p).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b0.val))
  have hx0_lt : hananXEmb P p ⟨a0.val, by omega⟩ < q.re ∧
      q.re < hananXEmb P p ⟨a0.val + 1, by omega⟩ :=
    ⟨lt_of_le_of_ne hq_cell0.1 fun h ↦
        hq_notX (h ▸ hananXEmb_mem P p _),
     lt_of_le_of_ne hq_cell0.2.1 fun h ↦
        hq_notX (h ▸ hananXEmb_mem P p _)⟩
  have hyB_le_b0 : yB ≤ hananYEmb P p ⟨b0.val, by omega⟩ := by
    refine csInf_le hSB_bdd ⟨hq_cell0.2.2.1, fun t ht ↦ hcell0_sub ?_⟩
    rw [mem_closedHananCell_iff]
    exact ⟨hq_cell0.1, hq_cell0.2.1, ht.1, ht.2.trans hq_cell0.2.2.2⟩
  have hb0_le_yT : hananYEmb P p ⟨b0.val + 1, by omega⟩ ≤ yT := by
    refine le_csSup hST_bdd ⟨hq_cell0.2.2.2, fun t ht ↦ hcell0_sub ?_⟩
    rw [mem_closedHananCell_iff]
    exact ⟨hq_cell0.1, hq_cell0.2.1, hq_cell0.2.2.1.trans ht.1, ht.2⟩
  have hyB_lt_yT : yB < yT := lt_of_le_of_lt hyB_le_b0 (lt_of_lt_of_le hy0_lt hb0_le_yT)
  have hIcc_mem : ∀ t ∈ Icc yB yT, (⟨q.re, t⟩ : ℂ) ∈ polygonRegion P := by
    intro t ht
    by_cases hteq : t = yT
    · subst hteq
      rw [← (isClosed_polygonRegion P).closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hyST, hlt⟩ := exists_lt_of_lt_csSup hST_ne (show yT - ε < yT by linarith)
      refine ⟨⟨q.re, y⟩, hyST.2 y ⟨hyST.1, le_rfl⟩, ?_⟩
      have hyle : y ≤ yT := le_csSup hST_bdd hyST
      have hdist : dist (⟨q.re, yT⟩ : ℂ) ⟨q.re, y⟩ = |yT - y| := by
        rw [dist_eq_norm, show (⟨q.re, yT⟩ : ℂ) - ⟨q.re, y⟩ = ((yT - y : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_nonneg (by linarith)]; linarith
    · by_cases hteqB : t = yB
      · subst hteqB
        rw [← (isClosed_polygonRegion P).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y, hySB, hlt⟩ := exists_lt_of_csInf_lt hSB_ne (show yB < yB + ε by linarith)
        refine ⟨⟨q.re, y⟩, hySB.2 y ⟨le_rfl, hySB.1⟩, ?_⟩
        have hyge : yB ≤ y := csInf_le hSB_bdd hySB
        have hdist : dist (⟨q.re, yB⟩ : ℂ) ⟨q.re, y⟩ = |y - yB| := by
          rw [dist_eq_norm, show (⟨q.re, yB⟩ : ℂ) - ⟨q.re, y⟩ = -(((y - yB : ℝ) : ℂ) * Complex.I) by
            apply Complex.ext <;> simp, norm_neg, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_nonneg (by linarith)]; linarith
      · rcases le_total t q.im with htq | hqt
        · have ht_gt : yB < t := lt_of_le_of_ne ht.1 (Ne.symm hteqB)
          obtain ⟨y, hySB, hylt⟩ := exists_lt_of_csInf_lt hSB_ne ht_gt
          exact hySB.2 t ⟨hylt.le, htq⟩
        · have ht_lt : t < yT := lt_of_le_of_ne ht.2 hteq
          obtain ⟨y, hyST, hygt⟩ := exists_lt_of_lt_csSup hST_ne ht_lt
          exact hyST.2 t ⟨hqt, hygt.le⟩
  have hseg_sub : segment ℝ (⟨q.re, yB⟩ : ℂ) ⟨q.re, yT⟩ ⊆ polygonRegion P := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    have hzeq : u • (⟨q.re, yB⟩ : ℂ) + v • (⟨q.re, yT⟩ : ℂ) = ⟨q.re, u * yB + v * yT⟩ := by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination q.re * huv
    rw [hzeq]
    have hv_eq : v = 1 - u := by linarith
    subst hv_eq
    exact hIcc_mem _ ⟨by nlinarith, by nlinarith⟩
  have hyB_bd : (⟨q.re, yB⟩ : ℂ) ∈ polygonBoundary P := by
    by_contra hnot
    have hint : (⟨q.re, yB⟩ : ℂ) ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]; exact ⟨hIcc_mem yB ⟨le_rfl, hyB_lt_yT.le⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : yB - δ / 2 ∈ SB := by
      refine ⟨by linarith, fun t ht ↦ ?_⟩
      rcases le_total t yB with htl | htr
      · apply polygonInterior_subset_polygonRegion P; apply hball
        rw [Metric.mem_ball, dist_eq_norm,
          show (⟨q.re, t⟩ : ℂ) - ⟨q.re, yB⟩ = ((t - yB : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        linarith [ht.1]
      · exact hIcc_mem t ⟨htr, ht.2.trans hq_le_yT⟩
    have := csInf_le hSB_bdd hmem; linarith
  have hyT_bd : (⟨q.re, yT⟩ : ℂ) ∈ polygonBoundary P := by
    by_contra hnot
    have hint : (⟨q.re, yT⟩ : ℂ) ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]; exact ⟨hIcc_mem yT ⟨hyB_lt_yT.le, le_rfl⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : yT + δ / 2 ∈ ST := by
      refine ⟨by linarith, fun t ht ↦ ?_⟩
      rcases le_total t yT with htl | htr
      · exact hIcc_mem t ⟨hyB_le.trans ht.1, htl⟩
      · apply polygonInterior_subset_polygonRegion P; apply hball
        rw [Metric.mem_ball, dist_eq_norm,
          show (⟨q.re, t⟩ : ℂ) - ⟨q.re, yT⟩ = ((t - yT : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith [ht.2]
    have := le_csSup hST_bdd hmem; linarith
  have hopen_sub : openSegment ℝ (⟨q.re, yB⟩ : ℂ) ⟨q.re, yT⟩ ⊆ polygonInterior P := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    let t := u * yB + v * yT
    have hzeq : u • (⟨q.re, yB⟩ : ℂ) + v • (⟨q.re, yT⟩ : ℂ) = ⟨q.re, t⟩ := by
      apply Complex.ext <;>
        simp only [t, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination q.re * huv
    rw [hzeq]
    have hv_eq : v = 1 - u := by linarith
    have ht_gt : yB < t := by dsimp only [t]; rw [hv_eq]; nlinarith
    have ht_lt : t < yT := by dsimp only [t]; rw [hv_eq]; nlinarith
    rw [polygonInterior_eq_sdiff]
    refine ⟨hIcc_mem t ⟨ht_gt.le, ht_lt.le⟩, fun hbd ↦ ?_⟩
    have ht_memY : t ∈ hananY P p := by
      rw [polygonBoundary_eq_boundary, Polygon.boundary, mem_iUnion] at hbd
      obtain ⟨i, hi⟩ := hbd
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hi
      rcases hi with ⟨a, b, ha, hb, hab, heq⟩
      rcases hP.edge_axisAligned i with hre | him
      · have : q.re = (P.toPolygon i).re := by
          have := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← hre] at this
          rw [← this]; linear_combination (P.toPolygon i).re * hab
        exact False.elim (hq_notX (this ▸ vertex_re_mem_hananX P p i))
      · have : t = (P.toPolygon i).im := by
          have := congrArg Complex.im heq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, ← him] at this
          rw [← this]; linear_combination (P.toPolygon i).im * hab
        exact this ▸ vertex_im_mem_hananY P p i
    obtain ⟨j, hj⟩ : ∃ j : Fin (hananY P p).card, hananYEmb P p j = t := by
      have : t ∈ range (hananYEmb P p) := by
        rw [range_hananYEmb]; exact ht_memY
      exact this
    have hboxB := polygonRegion_subset_hananBox p (hIcc_mem yB ⟨le_rfl, hyB_lt_yT.le⟩)
    have hboxT := polygonRegion_subset_hananBox p (hIcc_mem yT ⟨hyB_lt_yT.le, le_rfl⟩)
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = ⟨0, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      have hmin : hananYEmb P p ⟨0, by have := j.isLt; omega⟩ =
          (hananY P p).min' (hananY_nonempty P p) := by
        apply le_antisymm
        · obtain ⟨j', hj'⟩ : ∃ j', hananYEmb P p j' = (hananY P p).min' (hananY_nonempty P p) := by
            have : (hananY P p).min' (hananY_nonempty P p) ∈ range (hananYEmb P p) := by
              rw [range_hananYEmb]; exact Finset.min'_mem _ _
            exact this
          rw [← hj']; exact (hananYEmb P p).monotone (Nat.zero_le _)
        · exact Finset.min'_le _ _ (hananYEmb_mem P p _)
      rw [hj0, hmin] at hj; linarith [hboxB.2.2.1]
    have hj_lt : j.val + 1 < (hananY P p).card := by
      by_contra hlast
      have hje : j = ⟨(hananY P p).card - 1, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      have hmax : hananYEmb P p ⟨(hananY P p).card - 1, by have := j.isLt; omega⟩ =
          (hananY P p).max' (hananY_nonempty P p) := by
        apply le_antisymm
        · exact Finset.le_max' _ _ (hananYEmb_mem P p _)
        · obtain ⟨j', hj'⟩ : ∃ j', hananYEmb P p j' = (hananY P p).max' (hananY_nonempty P p) := by
            have : (hananY P p).max' (hananY_nonempty P p) ∈ range (hananYEmb P p) := by
              rw [range_hananYEmb]; exact Finset.max'_mem _ _
            exact this
          rw [← hj']; exact (hananYEmb P p).monotone (show j'.val ≤ _ by have := j'.isLt; omega)
      rw [hje, hmax] at hj; linarith [hboxT.2.2.2]
    let bB : Fin ((hananY P p).card - 1) := ⟨j.val - 1, by omega⟩
    let bT : Fin ((hananY P p).card - 1) := ⟨j.val, by omega⟩
    have hyprev_lt : hananYEmb P p ⟨bB.val, by omega⟩ < t := by
      rw [← hj]; exact (hananYEmb P p).strictMono (Fin.mk_lt_mk.mpr (by dsimp only [bB]; omega))
    have ht_lt_next : t < hananYEmb P p ⟨bT.val + 1, by omega⟩ := by
      rw [← hj]; exact (hananYEmb P p).strictMono (Fin.mk_lt_mk.mpr (by dsimp only [bT]; omega))
    have hbB_next : hananYEmb P p ⟨bB.val + 1, by omega⟩ = t := by
      rw [← hj]; congr 1; exact Fin.ext (by dsimp only [bB]; omega)
    have hbT_cur : hananYEmb P p ⟨bT.val, by omega⟩ = t := by
      rw [← hj]
    have hcellB : closedHananCell P p a0 bB ⊆ polygonRegion P := by
      let tB := (max yB (hananYEmb P p ⟨bB.val, by omega⟩) + t) / 2
      have htB_mem : (⟨q.re, tB⟩ : ℂ) ∈ openHananCell P p a0 bB := by
        rw [mem_openHananCell_iff, hbB_next]
        have h1 : max yB (hananYEmb P p ⟨bB.val, by omega⟩) < t := max_lt ht_gt hyprev_lt
        have h2 : hananYEmb P p ⟨bB.val, by omega⟩ ≤ max yB (hananYEmb P p ⟨bB.val, by omega⟩) :=
          le_max_right _ _
        exact ⟨hx0_lt.1, hx0_lt.2, by dsimp only [tB]; linarith, by dsimp only [tB]; linarith⟩
      have htB_P : (⟨q.re, tB⟩ : ℂ) ∈ polygonRegion P := by
        have h1 : yB ≤ max yB (hananYEmb P p ⟨bB.val, by omega⟩) := le_max_left _ _
        have h2 : max yB (hananYEmb P p ⟨bB.val, by omega⟩) < t := max_lt ht_gt hyprev_lt
        exact hIcc_mem tB ⟨by dsimp only [tB]; linarith, by dsimp only [tB]; linarith⟩
      rcases openHananCell_subset_interior_or_disjoint hP p a0 bB with ⟨_, hcl⟩ | hdisj
      · exact hcl
      · exact False.elim (Set.disjoint_left.mp hdisj htB_mem htB_P)
    have hcellT : closedHananCell P p a0 bT ⊆ polygonRegion P := by
      let tT := (t + min yT (hananYEmb P p ⟨bT.val + 1, by omega⟩)) / 2
      have htT_mem : (⟨q.re, tT⟩ : ℂ) ∈ openHananCell P p a0 bT := by
        rw [mem_openHananCell_iff, hbT_cur]
        have h1 : t < min yT (hananYEmb P p ⟨bT.val + 1, by omega⟩) := lt_min ht_lt ht_lt_next
        have h2 : min yT (hananYEmb P p ⟨bT.val + 1, by omega⟩) ≤
            hananYEmb P p ⟨bT.val + 1, by omega⟩ := min_le_right _ _
        exact ⟨hx0_lt.1, hx0_lt.2, by dsimp only [tT]; linarith, by dsimp only [tT]; linarith⟩
      have htT_P : (⟨q.re, tT⟩ : ℂ) ∈ polygonRegion P := by
        have h1 : min yT (hananYEmb P p ⟨bT.val + 1, by omega⟩) ≤ yT := min_le_left _ _
        have h2 : t < min yT (hananYEmb P p ⟨bT.val + 1, by omega⟩) := lt_min ht_lt ht_lt_next
        exact hIcc_mem tT ⟨by dsimp only [tT]; linarith, by dsimp only [tT]; linarith⟩
      rcases openHananCell_subset_interior_or_disjoint hP p a0 bT with ⟨_, hcl⟩ | hdisj
      · exact hcl
      · exact False.elim (Set.disjoint_left.mp hdisj htT_mem htT_P)
    let U : Set ℂ := { w : ℂ | hananXEmb P p ⟨a0.val, by omega⟩ < w.re ∧
        w.re < hananXEmb P p ⟨a0.val + 1, by omega⟩ ∧
        hananYEmb P p ⟨bB.val, by omega⟩ < w.im ∧ w.im < hananYEmb P p ⟨bT.val + 1, by omega⟩ }
    have hU_open : IsOpen U := by
      have heq : U = ({ w : ℂ | hananXEmb P p ⟨a0.val, by omega⟩ < w.re } ∩
          { w : ℂ | w.re < hananXEmb P p ⟨a0.val + 1, by omega⟩ }) ∩
          ({ w : ℂ | hananYEmb P p ⟨bB.val, by omega⟩ < w.im } ∩
          { w : ℂ | w.im < hananYEmb P p ⟨bT.val + 1, by omega⟩ }) := by
        ext w; simp only [U, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq]
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    have hU_sub : U ⊆ polygonRegion P := fun w ⟨h1, h2, h3, h4⟩ ↦ by
      rcases le_total w.im t with hle | hge
      · exact hcellB (mem_closedHananCell_iff.mpr ⟨h1.le, h2.le, h3.le, hbB_next.symm ▸ hle⟩)
      · exact hcellT (mem_closedHananCell_iff.mpr ⟨h1.le, h2.le, hbT_cur.symm ▸ hge, h4.le⟩)
    have ht_int : (⟨q.re, t⟩ : ℂ) ∈ interior (polygonRegion P) :=
      mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hx0_lt.1, hx0_lt.2, hyprev_lt, ht_lt_next⟩⟩
    rw [interior_polygonRegion, polygonInterior_eq_sdiff] at ht_int
    exact ht_int.2 hbd
  exact ⟨yB, yT, hyB_lt_yT, hyB_le, hq_le_yT, hyB_bd, hyT_bd, hopen_sub, hseg_sub⟩

/-! ### Part 3: Orthogonal L1 Additivity and Unique Closest Point (`main.tex:99`) -/

/-- Finite L1 geodesic distance between any two points of a simple orthogonal polygon. -/
theorem l1GeodesicEDist_ne_top {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {x y : ℂ} (hx : x ∈ polygonRegion P) (hy : y ∈ polygonRegion P) :
    l1GeodesicEDist P x y ≠ ⊤ := by
  obtain ⟨_, hvar, hfin⟩ := exists_geodesic_path P hx hy
  have hle := l1GeodesicEDist_le_sqrt_two_mul_intrinsicEDist hP hx hy
  exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hvar ▸ hfin))).ne

/-- Vertical-segment L1 additivity: for any `p ∈ polygonRegion P` and any vertical segment
`{x₀} × [y₁, y₂] ⊆ polygonRegion P`, there exists a unique `y* ∈ [y₁, y₂]` such that for all
`y ∈ [y₁, y₂]`,
`l1GeodesicEDist P p ⟨x₀, y*⟩ + ENNReal.ofReal |y* - y| = l1GeodesicEDist P p ⟨x₀, y⟩`. -/
theorem exists_unique_l1_closest_vertical {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {p : ℂ} (hp : p ∈ polygonRegion P)
    {x₀ y₁ y₂ : ℝ} (hy12 : y₁ ≤ y₂)
    (hseg : ∀ y ∈ Icc y₁ y₂, (⟨x₀, y⟩ : ℂ) ∈ polygonRegion P) :
    ∃! ystar ∈ Icc y₁ y₂, ∀ y ∈ Icc y₁ y₂,
      l1GeodesicEDist P p ⟨x₀, ystar⟩ + ENNReal.ofReal |ystar - y| =
        l1GeodesicEDist P p ⟨x₀, y⟩ := by
  let f : ℝ → ℝ := fun y ↦ (l1GeodesicEDist P p ⟨x₀, y⟩).toReal
  have hf_eq : ∀ y ∈ Icc y₁ y₂, ENNReal.ofReal (f y) = l1GeodesicEDist P p ⟨x₀, y⟩ := fun y hy ↦
    ENNReal.ofReal_toReal (l1GeodesicEDist_ne_top hP hp (hseg y hy))
  have hf_tri : ∀ a ∈ Icc y₁ y₂, ∀ b ∈ Icc y₁ y₂, f b ≤ f a + |a - b| := by
    intro a ha b hb
    let seg : RectilinearPath (polygonRegion P) ⟨x₀, a⟩ ⟨x₀, b⟩ :=
      { pts := [⟨x₀, a⟩, ⟨x₀, b⟩]
        nonempty := List.cons_ne_nil _ _
        head_eq := rfl
        last_eq := rfl
        chain_valid := by
          rw [List.isChain_cons_cons]
          refine ⟨⟨isAxisAligned_iff.mpr (Or.inl rfl), ?_⟩, List.isChain_singleton _⟩
          rintro z ⟨u, v, hu, hv, huv, rfl⟩
          have hzeq : u • (⟨x₀, a⟩ : ℂ) + v • (⟨x₀, b⟩ : ℂ) = ⟨x₀, u * a + v * b⟩ := by
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            linear_combination x₀ * huv
          rw [hzeq]
          have hv_eq : v = 1 - u := by linarith
          subst hv_eq
          exact hseg _ ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩ }
    have hseg_len : seg.length = |a - b| := by
      rw [RectilinearPath.length_eq_foldl]; simp [seg, l1Dist_eq]
    have hle : l1GeodesicEDist P p ⟨x₀, b⟩ ≤
        l1GeodesicEDist P p ⟨x₀, a⟩ + ENNReal.ofReal |a - b| := by
      refine (l1GeodesicEDist_triangle P p ⟨x₀, a⟩ ⟨x₀, b⟩).trans ?_
      exact add_le_add le_rfl (hseg_len ▸ l1GeodesicEDist_le seg)
    rw [← hf_eq a ha, ← hf_eq b hb,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))).mp hle
  have hf_cont : ContinuousOn f (Icc y₁ y₂) := by
    have hlip : LipschitzOnWith 1 f (Icc y₁ y₂) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [abs_le]
      have h1 := hf_tri a ha b hb
      have h2 := hf_tri b hb a ha
      rw [abs_sub_comm] at h2
      exact ⟨by linarith, by linarith⟩
    exact hlip.continuousOn
  -- Key crosscut dichotomy: for `a < y < b` in `[y₁, y₂]` with `y ∉ hananY P p`,
  -- either `f a = f y + (y - a)` or `f b = f y + (b - y)`.
  have hdich : ∀ a b y : ℝ, a ∈ Icc y₁ y₂ → b ∈ Icc y₁ y₂ → a < y → y < b →
      y ∉ hananY P p → f a = f y + (y - a) ∨ f b = f y + (b - y) := by
    intro a b y ha hb hay hyb hy_notY
    have hy_mem : y ∈ Icc y₁ y₂ := ⟨ha.1.trans hay.le, hyb.le.trans hb.2⟩
    obtain ⟨xL, xR, hxLR, hxL_le, hx0_le, hxL_bd, hxR_bd, hopen, hH_sub⟩ :=
      exists_horizontal_crosscut_of_notMem_hananY hP p (hseg y hy_mem) hy_notY
    have hne : (⟨xL, y⟩ : ℂ) ≠ ⟨xR, y⟩ := fun h ↦ hxLR.ne (congrArg Complex.re h)
    obtain ⟨R₁, R₂, hR₁, hR₂, hunion, hinter, hfr₁, hfr₂, _⟩ :=
      crosscut_split_polygonRegion hne hxL_bd hxR_bd hopen
    -- Show `⟨x₀, a⟩` and `⟨x₀, b⟩` lie in OPPOSITE closed domains `R₁` vs `R₂`!
    have hH_im : ∀ z ∈ segment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩, z.im = y := by
      rintro z ⟨u, v, _, _, huv, rfl⟩
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      linear_combination y * huv
    let mid : ℂ := ⟨(xL + xR) / 2, y⟩
    have hmid_open : mid ∈ openSegment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      apply Complex.ext <;>
        simp only [mid, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        ring
    obtain ⟨δ, hδ, hball_int⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_polygonInterior P).mem_nhds (hopen hmid_open))
    let Bbot : Set ℂ := { z ∈ ball mid δ | z.im < y }
    let Btop : Set ℂ := { z ∈ ball mid δ | y < z.im }
    have hBbot_conn : IsConnected Bbot := by
      have hBbot_eq : Bbot = ball mid δ ∩ { z : ℂ | z.im < y } := rfl
      rw [hBbot_eq]
      refine (Convex.isConnected ((convex_ball mid δ).inter ?_) ⟨⟨(xL +
        xR) / 2, y - δ / 2⟩, ?_, ?_⟩)
      · intro z hz w hw u v hu hv huv
        simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz hw ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
      · rw [Metric.mem_ball, dist_eq_norm,
          show (⟨(xL + xR) / 2, y - δ / 2⟩ : ℂ) - mid = ((-(δ / 2) : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp [mid],
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · change y - δ / 2 < y; linarith
    have hBtop_conn : IsConnected Btop := by
      have hBtop_eq : Btop = ball mid δ ∩ { z : ℂ | y < z.im } := rfl
      rw [hBtop_eq]
      refine (Convex.isConnected ((convex_ball mid δ).inter ?_) ⟨⟨(xL + xR) / 2, y +
        δ / 2⟩, ?_, ?_⟩)
      · intro z hz w hw u v hu hv huv
        simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz hw ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
      · rw [Metric.mem_ball, dist_eq_norm,
          show (⟨(xL + xR) / 2, y + δ / 2⟩ : ℂ) - mid = ((δ / 2 : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp [mid],
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · change y < y + δ / 2; linarith
    have hBbot_sub : Bbot ⊆ R₁ ∪ R₂ := fun z hz ↦
      hunion.symm ▸ polygonInterior_subset_polygonRegion P (hball_int hz.1)
    have hBtop_sub : Btop ⊆ R₁ ∪ R₂ := fun z hz ↦
      hunion.symm ▸ polygonInterior_subset_polygonRegion P (hball_int hz.1)
    have hBbot_disj : Disjoint Bbot (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦
      hz.2.ne (hH_im z (hinter ▸ hI))
    have hBtop_disj : Disjoint Btop (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦
      hz.2.ne' (hH_im z (hinter ▸ hI))
    have hnot_both_R₁ : ¬ (Bbot ⊆ R₁ ∧ Btop ⊆ R₁) := by
      rintro ⟨hb1, ht1⟩
      have hball_R₁ : ball mid δ ⊆ R₁ := fun z hz ↦ by
        rcases lt_trichotomy z.im y with hlt | heq | hgt
        · exact hb1 ⟨hz, hlt⟩
        · have hz_seg : z ∈ segment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩ := by
            have hzre_le : |z.re - (xL + xR) / 2| < δ := by
              have h1 := Metric.mem_ball.mp hz
              rw [dist_eq_norm, show z - mid = ((z.re - (xL + xR) / 2 : ℝ) : ℂ) by
                apply Complex.ext <;> simp [mid, heq], Complex.norm_real, Real.norm_eq_abs] at h1
              exact h1
            -- Every point of `ball mid δ` with `im = y` lies inside `polygonInterior P` on `im =
            -- y`,
            -- hence in the maximal horizontal crosscut `[xL, xR] × {y}`!
            have hseg_z : ∀ t ∈ Icc (min ((xL + xR) / 2) z.re) (max ((xL + xR) / 2) z.re),
                (⟨t, y⟩ : ℂ) ∈ polygonRegion P := fun t ht ↦ by
              apply polygonInterior_subset_polygonRegion P; apply hball_int
              rw [Metric.mem_ball, dist_eq_norm,
                show (⟨t, y⟩ : ℂ) - mid = ((t - (xL + xR) / 2 : ℝ) : ℂ) by
                  apply Complex.ext <;> simp [mid],
                Complex.norm_real, Real.norm_eq_abs]
              rcases le_total ((xL + xR) / 2) z.re with hle | hge
              · rw [min_eq_left hle, max_eq_right hle] at ht
                rw [abs_of_nonneg (by linarith [ht.1])]; rw [abs_of_nonneg (by linarith)] at hzre_le
                linarith [ht.2]
              · rw [min_eq_right hge, max_eq_left hge] at ht
                rw [abs_of_nonpos (by linarith [ht.2])]; rw [abs_of_nonpos (by linarith)] at hzre_le
                linarith [ht.1]
            have hzL : xL ≤ z.re := by
              by_contra hlt'
              push Not at hlt'
              have hmid_mem : (xL + xR) / 2 ∈ Ioo xL xR := ⟨by linarith, by linarith⟩
              have hnotbd : (⟨xL, y⟩ : ℂ) ∈ polygonInterior P := by
                apply hball_int
                rw [Metric.mem_ball, dist_eq_norm,
                  show (⟨xL, y⟩ : ℂ) - mid = ((xL - (xL + xR) / 2 : ℝ) : ℂ) by
                    apply Complex.ext <;> simp [mid],
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
                rw [abs_of_nonpos (by linarith)] at hzre_le; linarith
              exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hxL_bd
            have hzR : z.re ≤ xR := by
              by_contra hgt'
              push Not at hgt'
              have hnotbd : (⟨xR, y⟩ : ℂ) ∈ polygonInterior P := by
                apply hball_int
                rw [Metric.mem_ball, dist_eq_norm,
                  show (⟨xR, y⟩ : ℂ) - mid = ((xR - (xL + xR) / 2 : ℝ) : ℂ) by
                    apply Complex.ext <;> simp [mid],
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
                rw [abs_of_nonneg (by linarith)] at hzre_le; linarith
              exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hxR_bd
            refine ⟨(xR - z.re) / (xR - xL), (z.re - xL) / (xR - xL),
              div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
              by field_simp [show xR - xL ≠ 0 by linarith]; ring, ?_⟩
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                add_zero, heq] <;>
              field_simp [show xR - xL ≠ 0 by linarith] <;> ring
          exact (hinter ▸ hz_seg).1
        · exact ht1 ⟨hz, hgt⟩
      have hmid_int : mid ∈ interior R₁ :=
        mem_interior.mpr ⟨ball mid δ, hball_R₁, isOpen_ball, Metric.mem_ball_self hδ⟩
      exact (hfr₁ (openSegment_subset_segment ℝ _ _ hmid_open)).2 hmid_int
    have hnot_both_R₂ : ¬ (Bbot ⊆ R₂ ∧ Btop ⊆ R₂) := by
      rintro ⟨hb2, ht2⟩
      -- Symmetric contradiction using `hfr₂`:
      have hball_R₂ : ball mid δ ⊆ R₂ := fun z hz ↦ by
        rcases lt_trichotomy z.im y with hlt | heq | hgt
        · exact hb2 ⟨hz, hlt⟩
        · have hzre_le : |z.re - (xL + xR) / 2| < δ := by
            have h1 := Metric.mem_ball.mp hz
            rw [dist_eq_norm, show z - mid = ((z.re - (xL + xR) / 2 : ℝ) : ℂ) by
              apply Complex.ext <;> simp [mid, heq], Complex.norm_real, Real.norm_eq_abs] at h1
            exact h1
          have hzL : xL ≤ z.re := by
            by_contra hlt'; push Not at hlt'
            have hnotbd : (⟨xL, y⟩ : ℂ) ∈ polygonInterior P := by
              apply hball_int; rw [Metric.mem_ball, dist_eq_norm,
                show (⟨xL, y⟩ : ℂ) - mid = ((xL - (xL + xR) / 2 : ℝ) : ℂ) by
                  apply Complex.ext <;> simp [mid],
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
              rw [abs_of_nonpos (by linarith)] at hzre_le; linarith
            exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hxL_bd
          have hzR : z.re ≤ xR := by
            by_contra hgt'; push Not at hgt'
            have hnotbd : (⟨xR, y⟩ : ℂ) ∈ polygonInterior P := by
              apply hball_int; rw [Metric.mem_ball, dist_eq_norm,
                show (⟨xR, y⟩ : ℂ) - mid = ((xR - (xL + xR) / 2 : ℝ) : ℂ) by
                  apply Complex.ext <;> simp [mid],
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              rw [abs_of_nonneg (by linarith)] at hzre_le; linarith
            exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hxR_bd
          have hz_seg : z ∈ segment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩ := by
            refine ⟨(xR - z.re) / (xR - xL), (z.re - xL) / (xR - xL),
              div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
              by field_simp [show xR - xL ≠ 0 by linarith]; ring, ?_⟩
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                add_zero, heq] <;>
              field_simp [show xR - xL ≠ 0 by linarith] <;> ring
          exact (hinter ▸ hz_seg).2
        · exact ht2 ⟨hz, hgt⟩
      have hmid_int : mid ∈ interior R₂ :=
        mem_interior.mpr ⟨ball mid δ, hball_R₂, isOpen_ball, Metric.mem_ball_self hδ⟩
      exact (hfr₂ (openSegment_subset_segment ℝ _ _ hmid_open)).2 hmid_int
    -- Connect `{x₀} × [a, y)` to `Bbot` and `{x₀} × (y, b]` to `Btop` inside the strip around `y`!
    obtain ⟨b0, hb0_gt, hb0_lt⟩ : ∃ b0 : Fin ((hananY P p).card - 1),
        hananYEmb P p ⟨b0.val, by omega⟩ < y ∧ y < hananYEmb P p ⟨b0.val + 1, by omega⟩ := by
      obtain ⟨_, b0, _, hqc⟩ := exists_closedHananCell_mem hP p (hseg y hy_mem)
      rw [mem_closedHananCell_iff] at hqc
      exact ⟨b0, lt_of_le_of_ne hqc.2.2.1 fun h ↦ hy_notY (h ▸ hananYEmb_mem P p _),
        lt_of_le_of_ne hqc.2.2.2 fun h ↦ hy_notY (h ▸ hananYEmb_mem P p _)⟩
    let η : ℝ := min (min (y - a) (b - y)) (min (min (y - hananYEmb P p ⟨b0.val, by omega⟩)
      (hananYEmb P p ⟨b0.val + 1, by omega⟩ - y)) (δ / 2))
    have hη_pos : 0 < η := by
      dsimp only [η]; exact lt_min (lt_min (by linarith) (by linarith))
        (lt_min (lt_min (by linarith) (by linarith)) (half_pos hδ))
    -- By `strip_invariance_y`, the ENTIRE lower strip `[xL, xR] × [y - η/2, y)` lies in `P \ H`!
    have hstrip_mem : ∀ x ∈ Icc xL xR, ∀ t ∈ Icc (y - η / 2) (y + η / 2),
        (⟨x, t⟩ : ℂ) ∈ polygonRegion P := by
      intro x hx t ht
      have hxP : (⟨x, y⟩ : ℂ) ∈ polygonRegion P := by
        apply hH_sub
        refine ⟨(xR - x) / (xR - xL), (x - xL) / (xR - xL),
          div_nonneg (by linarith [hx.2]) (by linarith),
          div_nonneg (by linarith [hx.1]) (by linarith),
          by field_simp [show xR - xL ≠ 0 by linarith]; ring, ?_⟩
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [show xR - xL ≠ 0 by linarith] <;> ring
      have hη1 : η ≤ y - hananYEmb P p ⟨b0.val, by omega⟩ :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hη2 : η ≤ hananYEmb P p ⟨b0.val + 1, by omega⟩ - y :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact strip_invariance_y hP p b0 hxP hb0_gt hb0_lt t (by linarith [ht.1]) (by linarith [ht.2])
    let Lbot : Set ℂ := { z | xL ≤ z.re ∧ z.re ≤ xR ∧ z.im = y - η / 2 } ∪
      { z | z.re = x₀ ∧ a ≤ z.im ∧ z.im < y }
    let Ltop : Set ℂ := { z | xL ≤ z.re ∧ z.re ≤ xR ∧ z.im = y + η / 2 } ∪
      { z | z.re = x₀ ∧ y < z.im ∧ z.im ≤ b }
    have hη_a : η ≤ y - a := (min_le_left _ _).trans (min_le_left _ _)
    have hη_b : η ≤ b - y := (min_le_left _ _).trans (min_le_right _ _)
    have hη_δ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hLbot_sub : Lbot ⊆ R₁ ∪ R₂ := by
      rintro z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · rw [hunion, show z = ⟨z.re, y - η / 2⟩ from Complex.ext rfl h3]
        exact hstrip_mem z.re ⟨h1, h2⟩ (y - η / 2) ⟨le_rfl, by linarith⟩
      · rw [hunion, show z = ⟨x₀, z.im⟩ from Complex.ext h1 rfl]
        exact hseg z.im ⟨ha.1.trans h2, h3.le.trans hy_mem.2⟩
    have hLtop_sub : Ltop ⊆ R₁ ∪ R₂ := by
      rintro z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · rw [hunion, show z = ⟨z.re, y + η / 2⟩ from Complex.ext rfl h3]
        exact hstrip_mem z.re ⟨h1, h2⟩ (y + η / 2) ⟨by linarith, le_rfl⟩
      · rw [hunion, show z = ⟨x₀, z.im⟩ from Complex.ext h1 rfl]
        exact hseg z.im ⟨hy_mem.1.trans h2.le, h3.trans hb.2⟩
    have hLbot_disj : Disjoint Lbot (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
      have him := hH_im z (hinter ▸ hI)
      rcases hz with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith
    have hLtop_disj : Disjoint Ltop (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
      have him := hH_im z (hinter ▸ hI)
      rcases hz with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith
    have hLbot_conn : IsConnected Lbot := by
      have hc1 : IsConnected { z : ℂ | xL ≤ z.re ∧ z.re ≤ xR ∧ z.im = y - η / 2 } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x₀, y - η / 2⟩, hxL_le, hx0_le, rfl⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1c, h2c]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by nlinarith, by nlinarith, by ring⟩
      have hc2 : IsConnected { z : ℂ | z.re = x₀ ∧ a ≤ z.im ∧ z.im < y } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x₀, y - η / 2⟩, rfl, by linarith, by linarith⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1a, h2a]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by ring, by nlinarith, by rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith⟩
      exact ⟨hc1.nonempty.mono subset_union_left,
        hc1.isPreconnected.union' ⟨⟨x₀, y - η / 2⟩, ⟨hxL_le, hx0_le, rfl⟩,
          ⟨rfl, by linarith, by linarith⟩⟩ hc2.isPreconnected⟩
    have hLtop_conn : IsConnected Ltop := by
      have hc1 : IsConnected { z : ℂ | xL ≤ z.re ∧ z.re ≤ xR ∧ z.im = y + η / 2 } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x₀, y + η / 2⟩, hxL_le, hx0_le, rfl⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1c, h2c]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by nlinarith, by nlinarith, by ring⟩
      have hc2 : IsConnected { z : ℂ | z.re = x₀ ∧ y < z.im ∧ z.im ≤ b } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x₀, y + η / 2⟩, rfl, by linarith, by linarith⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1a, h2a]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by ring, by rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith, by nlinarith⟩
      exact ⟨hc1.nonempty.mono subset_union_left,
        hc1.isPreconnected.union' ⟨⟨x₀, y + η / 2⟩, ⟨hxL_le, hx0_le, rfl⟩,
          ⟨rfl, by linarith, by linarith⟩⟩ hc2.isPreconnected⟩
    -- `⟨(xL+xR)/2, y - η/2⟩ ∈ Bbot ∩ Lbot` and `⟨(xL+xR)/2, y + η/2⟩ ∈ Btop ∩ Ltop`!
    have hm_bot_B : (⟨(xL + xR) / 2, y - η / 2⟩ : ℂ) ∈ Bbot := by
      refine ⟨?_, by change y - η / 2 < y; linarith⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show (⟨(xL + xR) / 2, y - η / 2⟩ : ℂ) - mid = ((-(η / 2) : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [mid],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hη_pos)]
      linarith
    have hm_top_B : (⟨(xL + xR) / 2, y + η / 2⟩ : ℂ) ∈ Btop := by
      refine ⟨?_, by change y < y + η / 2; linarith⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show (⟨(xL + xR) / 2, y + η / 2⟩ : ℂ) - mid = ((η / 2 : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [mid],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hη_pos)]
      linarith
    have hbot_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hBbot_conn hBbot_sub hBbot_disj
    have htop_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hBtop_conn hBtop_sub hBtop_disj
    have hLbot_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hLbot_conn hLbot_sub hLbot_disj
    have hLtop_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hLtop_conn hLtop_sub hLtop_disj
    -- Deduce that `⟨x₀, a⟩` and `⟨x₀, b⟩` lie in opposite domains (`R₁` vs `R₂`)!
    have ha_Lbot : (⟨x₀, a⟩ : ℂ) ∈ Lbot := Or.inr ⟨rfl, le_rfl, hay⟩
    have hb_Ltop : (⟨x₀, b⟩ : ℂ) ∈ Ltop := Or.inr ⟨rfl, hyb, le_rfl⟩
    have hm_bot_L : (⟨(xL + xR) / 2, y - η / 2⟩ : ℂ) ∈ Lbot :=
      Or.inl ⟨by linarith, by linarith, rfl⟩
    have hm_top_L : (⟨(xL + xR) / 2, y + η / 2⟩ : ℂ) ∈ Ltop :=
      Or.inl ⟨by linarith, by linarith, rfl⟩
    have hopp : ((⟨x₀, a⟩ : ℂ) ∈ R₁ ∧ (⟨x₀, b⟩ : ℂ) ∈ R₂) ∨
        ((⟨x₀, a⟩ : ℂ) ∈ R₂ ∧ (⟨x₀, b⟩ : ℂ) ∈ R₁) := by
      rcases hbot_sides with hbR1 | hbR2 <;> rcases htop_sides with htR1 | htR2
      · exact False.elim (hnot_both_R₁ ⟨hbR1, htR1⟩)
      · left
        have hL1 : Lbot ⊆ R₁ := hLbot_sides.resolve_right fun hL2 ↦
          Set.disjoint_left.mp hBbot_disj hm_bot_B ⟨hbR1 hm_bot_B, hL2 hm_bot_L⟩
        have hL2 : Ltop ⊆ R₂ := hLtop_sides.resolve_left fun hL1' ↦
          Set.disjoint_left.mp hBtop_disj hm_top_B ⟨hL1' hm_top_L, htR2 hm_top_B⟩
        exact ⟨hL1 ha_Lbot, hL2 hb_Ltop⟩
      · right
        have hL2 : Lbot ⊆ R₂ := hLbot_sides.resolve_left fun hL1 ↦
          Set.disjoint_left.mp hBbot_disj hm_bot_B ⟨hL1 hm_bot_L, hbR2 hm_bot_B⟩
        have hL1 : Ltop ⊆ R₁ := hLtop_sides.resolve_right fun hL2' ↦
          Set.disjoint_left.mp hBtop_disj hm_top_B ⟨htR1 hm_top_B, hL2' hm_top_L⟩
        exact ⟨hL2 ha_Lbot, hL1 hb_Ltop⟩
      · exact False.elim (hnot_both_R₂ ⟨hbR2, htR2⟩)
    -- Helper: if `p` and `⟨x₀, c⟩` lie in opposite domains (`R₁` vs `R₂`), then `f y + |y - c| ≤ f
    -- c`!
    have hsep_add : ∀ c ∈ Icc y₁ y₂,
        ((p ∈ R₁ ∧ (⟨x₀, c⟩ : ℂ) ∈ R₂) ∨ (p ∈ R₂ ∧ (⟨x₀, c⟩ : ℂ) ∈ R₁)) →
        f y + |y - c| ≤ f c := by
      intro c hc hside
      have hle_enn : l1GeodesicEDist P p ⟨x₀, y⟩ + ENNReal.ofReal |y - c| ≤
          l1GeodesicEDist P p ⟨x₀, c⟩ := by
        refine le_l1GeodesicEDist fun π ↦ ?_
        obtain ⟨γ, hγ_img, _⟩ := rectilinearPath_to_path hp (hseg c hc) π
        let γC : Path p ⟨x₀, c⟩ :=
          { toFun := fun t ↦ (γ t : ℂ)
            continuous_toFun := continuous_subtype_val.comp γ.continuous
            source' := congrArg Subtype.val γ.source
            target' := congrArg Subtype.val γ.target }
        have hhit : ∃ t : I, γC t ∈ segment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩ := by
          rcases hside with ⟨hp1, hc2⟩ | ⟨hp2, hc1⟩
          · rw [← hinter]
            exact path_hits_inter_of_closed_cover hR₁ hR₂ hp1 hc2 γC fun t ↦ hunion.symm ▸ (γ t).2
          · rw [← hinter, inter_comm]
            exact path_hits_inter_of_closed_cover hR₂ hR₁ hp2 hc1 γC fun t ↦
              (union_comm R₁ R₂ ▸ hunion).symm ▸ (γ t).2
        obtain ⟨t, ht⟩ := hhit
        have hw_img : γC t ∈ π.image := by rw [← hγ_img]; exact ⟨t, rfl⟩
        obtain ⟨π₁, π₂, hlen_eq⟩ := rectilinearPath_split_of_mem_image π hw_img
        let w := γC t
        have hw_im : w.im = y := hH_im w ht
        have hseg_wq : segment ℝ w ⟨x₀, y⟩ ⊆ polygonRegion P := by
          have hq_H : (⟨x₀, y⟩ : ℂ) ∈ segment ℝ (⟨xL, y⟩ : ℂ) ⟨xR, y⟩ := by
            refine ⟨(xR - x₀) / (xR - xL), (x₀ - xL) / (xR - xL),
              div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
              by field_simp [show xR - xL ≠ 0 by linarith]; ring, ?_⟩
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                add_zero] <;>
              field_simp [show xR - xL ≠ 0 by linarith] <;> ring
          exact ((convex_segment _ _).segment_subset ht hq_H).trans hH_sub
        let segWQ : RectilinearPath (polygonRegion P) w ⟨x₀, y⟩ :=
          { pts := [w, ⟨x₀, y⟩]
            nonempty := List.cons_ne_nil _ _
            head_eq := rfl
            last_eq := rfl
            chain_valid := by
              rw [List.isChain_cons_cons]
              exact ⟨⟨isAxisAligned_iff.mpr (Or.inr hw_im), hseg_wq⟩, List.isChain_singleton _⟩ }
        have hsegWQ_len : segWQ.length = |w.re - x₀| := by
          rw [RectilinearPath.length_eq_foldl]; simp [segWQ, l1Dist_eq, hw_im]
        -- Any rectilinear path from `w` to `⟨x₀, c⟩` has length `≥ l1Dist w ⟨x₀, c⟩ = |w.re - x₀| +
        -- |y - c|`!
        have hπ₂_ge : |w.re - x₀| + |y - c| ≤ π₂.length := by
          have hlow : ∀ (l : List ℂ) (hne : l ≠ []),
              l1Dist (l.head hne) (l.getLast hne) ≤
                (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
            intro l; induction l with
            | nil => intro hne; exact absurd rfl hne
            | cons x xs ih =>
              intro hne
              cases xs with
              | nil => simp [l1Dist_self]
              | cons y' ys =>
                have hne2 : y' :: ys ≠ [] := List.cons_ne_nil y' ys
                have h1 := ih hne2
                simp only [List.head_cons, List.getLast_cons hne2, List.tail_cons,
                  List.zip_cons_cons, List.foldl_cons, zero_add] at h1 ⊢
                have hsh : ∀ (L : List (ℂ × ℂ)) (init : ℝ),
                    L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
                      init + L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
                  intro L; induction L with
                  | nil => intro init; simp
                  | cons e es ihL =>
                    intro init; simp only [List.foldl_cons, zero_add]
                    rw [ihL (init + l1Dist e.1 e.2), ihL (l1Dist e.1 e.2), add_assoc]
                rw [hsh]
                exact (l1Dist_triangle x y' _).trans (add_le_add le_rfl h1)
          have h := hlow π₂.pts π₂.nonempty
          rw [π₂.head_eq, π₂.last_eq, ← RectilinearPath.length_eq_foldl] at h
          rw [l1Dist_eq, hw_im] at h
          exact h
        let hpath := π₁.trans segWQ
        have hlen_le : hpath.length + |y - c| ≤ π.length := by
          dsimp only [hpath]
          rw [RectilinearPath.length_trans, hsegWQ_len, ← hlen_eq]
          linarith
        calc l1GeodesicEDist P p ⟨x₀, y⟩ + ENNReal.ofReal |y - c|
            ≤ ENNReal.ofReal hpath.length + ENNReal.ofReal |y - c| :=
              add_le_add (l1GeodesicEDist_le hpath) le_rfl
          _ = ENNReal.ofReal (hpath.length + |y - c|) :=
              (ENNReal.ofReal_add hpath.length_nonneg (abs_nonneg _)).symm
          _ ≤ ENNReal.ofReal π.length := ENNReal.ofReal_le_ofReal hlen_le
      rw [← hf_eq y hy_mem, ← hf_eq c hc,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at hle_enn
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn
    -- Now `p ∈ polygonRegion P = R₁ ∪ R₂`, so `p` is opposite to either `⟨x₀, a⟩` or `⟨x₀, b⟩`!
    rcases (hunion.symm ▸ hp : p ∈ R₁ ∪ R₂) with hp1 | hp2
    · rcases hopp with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · right
        have hge := hsep_add b hb (Or.inl ⟨hp1, hb2⟩)
        have hle := hf_tri y hy_mem b hb
        rw [abs_of_nonpos (by linarith), neg_sub] at hge hle
        linarith
      · left
        have hge := hsep_add a ha (Or.inl ⟨hp1, ha2⟩)
        have hle := hf_tri y hy_mem a ha
        rw [abs_of_nonneg (by linarith)] at hge hle
        linarith
    · rcases hopp with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · left
        have hge := hsep_add a ha (Or.inr ⟨hp2, ha1⟩)
        have hle := hf_tri y hy_mem a ha
        rw [abs_of_nonneg (by linarith)] at hge hle
        linarith
      · right
        have hge := hsep_add b hb (Or.inr ⟨hp2, hb1⟩)
        have hle := hf_tri y hy_mem b hb
        rw [abs_of_nonpos (by linarith), neg_sub] at hge hle
        linarith
  -- Let `ystar ∈ [y₁, y₂]` minimize `f` on compact `[y₁, y₂]`.
  obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨y₁, left_mem_Icc.mpr hy12⟩ hf_cont
  have hf_exact : ∀ y ∈ Icc y₁ y₂, f y = f ystar + |ystar - y| := by
    intro y hy
    rcases lt_trichotomy ystar y with hlt | rfl | hgt
    · rw [abs_of_nonpos (by linarith), neg_sub]
      apply le_antisymm
      · simpa [abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub] using hf_tri ystar hystar_mem y hy
      · -- For every `t ∈ (ystar, y) \ hananY P p`, `f y = f t + (y - t)`; let `t → ystar+`!
        by_contra hlt'
        push Not at hlt'
        let ε := (f ystar + (y - ystar) - f y) / 4
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hinf : (Ioo ystar (min y (ystar + ε))).Infinite :=
          Set.Ioo_infinite (lt_min hlt (by linarith))
        obtain ⟨t, ht_Ioo, ht_notY⟩ := (hinf.sdiff (hananY P p).finite_toSet).nonempty
        have ht_lt_y : t < y := lt_of_lt_of_le ht_Ioo.2 (min_le_left _ _)
        have ht_lt_eps : t < ystar + ε := lt_of_lt_of_le ht_Ioo.2 (min_le_right _ _)
        have ht_mem : t ∈ Icc y₁ y₂ := ⟨hystar_mem.1.trans ht_Ioo.1.le, ht_lt_y.le.trans hy.2⟩
        rcases hdich ystar y t hystar_mem hy ht_Ioo.1 ht_lt_y ht_notY with h1 | h2
        · have hmin : f ystar ≤ f t := hystar_min ht_mem
          linarith [ht_Ioo.1]
        · have hmin : f ystar ≤ f t := hystar_min ht_mem
          dsimp only [ε] at ht_lt_eps
          linarith
    · simp
    · rw [abs_of_nonneg (by linarith)]
      apply le_antisymm
      · simpa [abs_of_nonneg (sub_nonneg.mpr hgt.le)] using hf_tri ystar hystar_mem y hy
      · by_contra hlt'
        push Not at hlt'
        let ε := (f ystar + (ystar - y) - f y) / 4
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hinf : (Ioo (max y (ystar - ε)) ystar).Infinite :=
          Set.Ioo_infinite (max_lt hgt (by linarith))
        obtain ⟨t, ht_Ioo, ht_notY⟩ := (hinf.sdiff (hananY P p).finite_toSet).nonempty
        have hy_lt_t : y < t := lt_of_le_of_lt (le_max_left _ _) ht_Ioo.1
        have heps_lt_t : ystar - ε < t := lt_of_le_of_lt (le_max_right _ _) ht_Ioo.1
        have ht_mem : t ∈ Icc y₁ y₂ := ⟨hy.1.trans hy_lt_t.le, ht_Ioo.2.le.trans hystar_mem.2⟩
        rcases hdich y ystar t hy hystar_mem hy_lt_t ht_Ioo.2 ht_notY with h1 | h2
        · have hmin : f ystar ≤ f t := hystar_min ht_mem
          dsimp only [ε] at heps_lt_t
          linarith
        · have hmin : f ystar ≤ f t := hystar_min ht_mem
          linarith [ht_Ioo.2]
  refine ⟨ystar, ⟨hystar_mem, fun y hy ↦ ?_⟩, fun y' ⟨hy'_mem, hy'_eq⟩ ↦ ?_⟩
  · rw [← hf_eq ystar hystar_mem, ← hf_eq y hy,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), hf_exact y hy]
  · have h1 := hy'_eq ystar hystar_mem
    have h2 : f y' + |y' - ystar| = f ystar := by
      rw [← hf_eq y' hy'_mem, ← hf_eq ystar hystar_mem,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
        ENNReal.toReal_nonneg).mp h1
    have h3 : f ystar ≤ f y' := hystar_min hy'_mem
    have habs : |y' - ystar| = 0 := by linarith [abs_nonneg (y' - ystar)]
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)

end

end Papers.arxiv_2405_21034
