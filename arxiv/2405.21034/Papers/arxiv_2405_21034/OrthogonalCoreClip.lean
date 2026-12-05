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

public import Papers.arxiv_2405_21034.OrthogonalCutSep

import Mathlib.Data.Finset.Max

/-!
# Rectilinear Path Splitting and Essential-Cut Core Clipping (Section 3)

This module proves two core structural tools for Corollary 1 (`lem:shortest`, `main.tex:73-76`):

1. **Image-preserving rectilinear path splitting (`rectilinearPath_split_with_image`)**: splitting a
   `RectilinearPath R a b` at any `w ∈ π.image` yields subpaths `π₁ : a → w` and `π₂ : w → b` with
   `π₁.image ∪ π₂.image = π.image` and `π₁.length + π₂.length = π.length`.
2. **Essential-cut core clipping (`clip_rectilinearTour_to_core`)**: any `RectilinearTour P s`
   visiting a subset `C ⊆ essentialCuts P s` can be shortened (without increasing length or losing
   any visited cut in `C`) so that its entire image lies in the common non-pocket core
   `⋂ c ∈ C, (cutReachable P s c ∪ c)`.

## Main results
* `rectilinearPath_split_with_image`: exact length and image decomposition at any path point.
* `clip_rectilinearTour_to_core`: core-clipping theorem for rectilinear watchman tours.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 1: Rectilinear Path Utilities and Image-Preserving Splitting -/

/-- Helper: shift invariance of `List.foldl` for `l1Dist` accumulation. -/
private lemma foldl_l1Dist_shift (L : List (ℂ × ℂ)) (init : ℝ) :
    L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
      init + L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + l1Dist e.1 e.2), ih (l1Dist e.1 e.2), add_assoc]

/-- Helper: single-segment `RectilinearPath` between axis-aligned endpoints. -/
private def mkSegPath {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : RectilinearPath R a b where
  pts := [a, b]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain_valid := List.isChain_cons_cons.mpr ⟨⟨hax, hseg⟩, List.isChain_singleton b⟩

private lemma mkSegPath_length {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : (mkSegPath hax hseg).length = l1Dist a b := by
  rw [RectilinearPath.length_eq_foldl]; simp [mkSegPath]

private lemma mkSegPath_image {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : (mkSegPath hax hseg).image = segment ℝ a b := by
  ext z
  simp only [RectilinearPath.mem_image_iff, mkSegPath, List.mem_cons, List.not_mem_nil, or_false,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, Prod.mk.injEq]
  constructor
  · rintro ((rfl | rfl) | ⟨u, v, ⟨rfl, rfl⟩, hz⟩)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
    · exact hz
  · intro hz; exact Or.inr ⟨a, b, ⟨rfl, rfl⟩, hz⟩

/-- The image of a `RectilinearPath` is compact (a finite union of compact segments). -/
theorem RectilinearPath.isCompact_image {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    IsCompact π.image := by
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []),
      IsCompact { z : ℂ | z ∈ l ∨ ∃ u v, (u, v) ∈ l.zip l.tail ∧ z ∈ segment ℝ u v } := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        have heq : { z : ℂ | z ∈ [x] ∨ ∃ u v, (u, v) ∈ [x].zip [x].tail ∧
          z ∈ segment ℝ u v } = {x} := by
          ext z; simp
        rw [heq]; exact isCompact_singleton
      | cons y ys =>
        have heq : { z : ℂ | z ∈ x :: y :: ys ∨
              ∃ u v, (u, v) ∈ (x :: y :: ys).zip (x :: y :: ys).tail ∧ z ∈ segment ℝ u v } =
            segment ℝ x y ∪
              { z : ℂ | z ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧
                z ∈ segment ℝ u v } := by
          ext z
          simp only [mem_ofPred_eq, mem_union, List.mem_cons, List.tail_cons, List.zip_cons_cons,
            Prod.mk.injEq]
          constructor
          · rintro ((rfl | hz) | ⟨u, v, ⟨rfl, rfl⟩ | huv, hz⟩)
            · exact Or.inl (left_mem_segment ℝ _ _)
            · exact Or.inr (Or.inl hz)
            · exact Or.inl hz
            · exact Or.inr (Or.inr ⟨u, v, huv, hz⟩)
          · rintro (hz | (hz | ⟨u, v, huv, hz⟩))
            · exact Or.inr ⟨x, y, Or.inl ⟨rfl, rfl⟩, hz⟩
            · exact Or.inl (Or.inr hz)
            · exact Or.inr ⟨u, v, Or.inr huv, hz⟩
        rw [heq]
        exact (isCompact_segment_complex x y).union (ih (List.cons_ne_nil y ys))
  have himg : π.image =
      { z : ℂ | z ∈ π.pts ∨ ∃ u v, (u, v) ∈ π.pts.zip π.pts.tail ∧ z ∈ segment ℝ u v } := by
    ext z; exact RectilinearPath.mem_image_iff
  rw [himg]; exact hmain π.pts π.nonempty

/-- Every `RectilinearPath` contains its start and end points in its image. -/
theorem RectilinearPath.start_mem_image {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    a ∈ π.image := by
  have h := List.head_mem π.nonempty
  rw [π.head_eq] at h
  exact RectilinearPath.mem_image_iff.mpr (Or.inl h)

/-- Every `RectilinearPath` contains its end point in its image. -/
theorem RectilinearPath.end_mem_image {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    b ∈ π.image := by
  have h := List.getLast_mem π.nonempty
  rw [π.last_eq] at h
  exact RectilinearPath.mem_image_iff.mpr (Or.inl h)

/-- Reversing a `RectilinearPath` preserves its image. -/
theorem RectilinearPath.image_symm {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    π.symm.image = π.image := by
  have hzip_rev : ∀ (l : List ℂ) (u v : ℂ),
      (u, v) ∈ l.reverse.zip l.reverse.tail ↔ (v, u) ∈ l.zip l.tail := by
    intro l
    induction l with
    | nil => intro u v; simp
    | cons x xs ih =>
      intro u v
      cases xs with
      | nil => simp
      | cons y ys =>
        have h1 : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
        have hne : (y :: ys).reverse ≠ [] := by simp
        have htail : ((y :: ys).reverse ++ [x]).tail = (y :: ys).reverse.tail ++ [x] := by
          cases h : (y :: ys).reverse with
          | nil => exact absurd h hne
          | cons z zs => simp
        have hlast : (y :: ys).reverse.getLast hne = y := by simp
        have hzip_app : ∀ (m : List ℂ) (hm : m ≠ []),
            (m ++ [x]).zip (m.tail ++ [x]) = m.zip m.tail ++ [(m.getLast hm, x)] := by
          intro m
          induction m with
          | nil => intro hm; exact absurd rfl hm
          | cons a as ihm =>
            intro _
            cases as with
            | nil => simp
            | cons b bs =>
              have hstep : ((a :: b :: bs) ++ [x]).zip ((a :: b :: bs).tail ++ [x]) =
                  (a, b) :: ((b :: bs) ++ [x]).zip ((b :: bs).tail ++ [x]) := by
                cases bs <;> rfl
              rw [hstep, ihm (List.cons_ne_nil b bs)]
              simp [List.getLast_cons (List.cons_ne_nil b bs)]
        rw [h1, htail, hzip_app _ hne, hlast, List.mem_append, List.mem_singleton, Prod.mk.injEq,
          ih u v]
        simp [and_comm, eq_comm, or_comm]
  ext z
  simp only [RectilinearPath.mem_image_iff, RectilinearPath.pts_symm, List.mem_reverse]
  constructor
  · rintro (hz | ⟨u, v, huv, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨v, u, (hzip_rev π.pts u v).mp huv, segment_symm ℝ u v ▸ hz⟩
  · rintro (hz | ⟨u, v, huv, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨v, u, (hzip_rev π.pts v u).mpr huv, segment_symm ℝ u v ▸ hz⟩

/-- Splitting a `RectilinearPath R a b` at any `w ∈ π.image` preserves BOTH total length AND
exact union of images (`π₁.image ∪ π₂.image = π.image`). -/
theorem rectilinearPath_split_with_image {R : Set ℂ} {a b w : ℂ}
    (π : RectilinearPath R a b) (hw : w ∈ π.image) :
    ∃ (π₁ : RectilinearPath R a w) (π₂ : RectilinearPath R w b),
      π₁.image ∪ π₂.image = π.image ∧
      π₁.length + π₂.length = π.length := by
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []) (a' b' : ℂ),
      l.head hne = a' → l.getLast hne = b' →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) →
      (w ∈ l ∨ ∃ u v, (u, v) ∈ l.zip l.tail ∧ w ∈ segment ℝ u v) →
      ∃ (π₁ : RectilinearPath R a' w) (π₂ : RectilinearPath R w b'),
        π₁.image ∪ π₂.image =
          { z | z ∈ l ∨ ∃ u v, (u, v) ∈ l.zip l.tail ∧ z ∈ segment ℝ u v } ∧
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
        refine ⟨RectilinearPath.refl w, RectilinearPath.refl w, ?_,
          by simp [RectilinearPath.length_refl]⟩
        ext z; simp [RectilinearPath.image_refl]
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hseg_xy : IsAxisAligned x y ∧ segment ℝ x y ⊆ R := hch.1
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hb2 : (y :: ys).getLast hne2 = b' := by simpa using hb'
        have htail_img : { z | z ∈ x :: y :: ys ∨
              ∃ u v, (u, v) ∈ (x :: y :: ys).zip (x :: y :: ys).tail ∧ z ∈ segment ℝ u v } =
            segment ℝ x y ∪
              { z | z ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧
                z ∈ segment ℝ u v } := by
          ext z
          simp only [mem_ofPred_eq, mem_union, List.mem_cons, List.tail_cons, List.zip_cons_cons,
            Prod.mk.injEq]
          constructor
          · rintro ((rfl | hz) | ⟨u, v, ⟨rfl, rfl⟩ | huv, hz⟩)
            · exact Or.inl (left_mem_segment ℝ _ _)
            · exact Or.inr (Or.inl hz)
            · exact Or.inl hz
            · exact Or.inr (Or.inr ⟨u, v, huv, hz⟩)
          · rintro (hz | (hz | ⟨u, v, huv, hz⟩))
            · exact Or.inr ⟨x, y, Or.inl ⟨rfl, rfl⟩, hz⟩
            · exact Or.inl (Or.inr hz)
            · exact Or.inr ⟨u, v, Or.inr huv, hz⟩
        have hcase : w ∈ segment ℝ x y ∨
            (w ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧ w ∈ segment ℝ u v) := by
          have : w ∈ segment ℝ x y ∪
              { z | z ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧
                z ∈ segment ℝ u v } :=
            htail_img ▸ hwmem
          exact this
        rcases hcase with hw_xy | hw_tail
        · let π₁ := mkSegPath (isAxisAligned_of_mem_segment hseg_xy.1 hw_xy).1
            ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_xy |>.trans hseg_xy.2)
          let π_wy := mkSegPath (isAxisAligned_of_mem_segment hseg_xy.1 hw_xy).2
            ((convex_segment x y).segment_subset hw_xy (right_mem_segment ℝ x y) |>.trans hseg_xy.2)
          let π_tail : RectilinearPath R y b' :=
            { pts := y :: ys, nonempty := hne2, head_eq := rfl, last_eq := hb2, chain_valid :=
              hch.2 }
          refine ⟨π₁, π_wy.trans π_tail, ?_, ?_⟩
          · rw [htail_img, RectilinearPath.image_trans, ← union_assoc, mkSegPath_image,
            mkSegPath_image]
            have hseg_union : segment ℝ x w ∪ segment ℝ w y = segment ℝ x y := by
              ext z; constructor
              · rintro (hz | hz)
                · exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_xy hz
                · exact (convex_segment x y).segment_subset hw_xy (right_mem_segment ℝ x y) hz
              · intro hz
                obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hz
                obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩ := hw_xy
                have h1 : a₁ = 1 - b₁ := by linarith
                have h0 : a₀ = 1 - b₀ := by linarith
                subst h1; subst h0
                rcases le_total b₁ b₀ with hle | hge
                · left
                  by_cases hb0 : b₀ = 0
                  · subst hb0; have hb10 : b₁ = 0 := le_antisymm hle hb₁
                    subst hb10; simp
                  · have hb0_pos : 0 < b₀ := lt_of_le_of_ne hb₀ (Ne.symm hb0)
                    refine ⟨1 - b₁ / b₀, b₁ / b₀, sub_nonneg.mpr ((div_le_one hb0_pos).mpr hle),
                      div_nonneg hb₁ hb0_pos.le, by ring, ?_⟩
                    simp only [Complex.real_smul]; push_cast
                    have hne_c : (b₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0_pos.ne'
                    field_simp [hne_c]; ring
                · right
                  by_cases hb0 : b₀ = 1
                  · subst hb0; have hb11 : b₁ = 1 := le_antisymm (by linarith) hge
                    subst hb11; simp
                  · have hb0_lt : b₀ < 1 := lt_of_le_of_ne (by linarith) hb0
                    refine ⟨1 - (b₁ - b₀) / (1 - b₀), (b₁ - b₀) / (1 - b₀),
                      sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
                      div_nonneg (by linarith) (by linarith), by ring, ?_⟩
                    simp only [Complex.real_smul]; push_cast
                    have hne_c : (1 : ℂ) - (b₀ : ℂ) ≠ 0 := by
                      exact_mod_cast (show 1 - b₀ ≠ 0 by linarith)
                    field_simp [hne_c]; ring
            rw [hseg_union]
            congr 1; ext z; exact RectilinearPath.mem_image_iff
          · rw [RectilinearPath.length_trans, mkSegPath_length, mkSegPath_length, ← add_assoc,
              l1Dist_add_of_mem_segment hw_xy, RectilinearPath.length_eq_foldl]
            simp only [π_tail, List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
            rw [foldl_l1Dist_shift _ (l1Dist x y)]
        · obtain ⟨π₁, π₂, himg, hlen⟩ := ih hne2 y b' rfl hb2 hch.2 hw_tail
          let π_xy := mkSegPath hseg_xy.1 hseg_xy.2
          refine ⟨π_xy.trans π₁, π₂, ?_, ?_⟩
          · rw [htail_img, RectilinearPath.image_trans, union_assoc, mkSegPath_image, himg]
          · rw [RectilinearPath.length_trans, mkSegPath_length, add_assoc, hlen]
            simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
            rw [foldl_l1Dist_shift _ (l1Dist x y)]
  have himg : π.image =
      { z | z ∈ π.pts ∨ ∃ u v, (u, v) ∈ π.pts.zip π.pts.tail ∧ z ∈ segment ℝ u v } := by
    ext z; exact RectilinearPath.mem_image_iff
  rw [himg, RectilinearPath.length_eq_foldl]
  exact hmain π.pts π.nonempty a b π.head_eq π.last_eq π.chain_valid
    (RectilinearPath.mem_image_iff.mp hw)

/-- Lower bound on `RectilinearPath.length` from the 1D coordinate variation between its endpoints.
-/
private lemma abs_dot_le_rectilinearPath_length {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b)
    {d : ℂ} (hd : (d.re = 0 ∧ |d.im| = 1) ∨ (|d.re| = 1 ∧ d.im = 0)) :
    |d.re * (b.re - a.re) + d.im * (b.im - a.im)| ≤ π.length := by
  have hstep : ∀ x y : ℂ, |d.re * (y.re - x.re) + d.im * (y.im - x.im)| ≤ l1Dist x y := fun x y ↦ by
    rw [l1Dist_eq]
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, zero_mul, zero_add, abs_mul, h2, one_mul, abs_sub_comm]
      linarith [abs_nonneg (x.re - y.re)]
    · rw [h2, zero_mul, add_zero, abs_mul, h1, one_mul, abs_sub_comm]
      linarith [abs_nonneg (x.im - y.im)]
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []),
      |d.re * ((l.getLast hne).re - (l.head hne).re) +
        d.im * ((l.getLast hne).im - (l.head hne).im)| ≤
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro _
      cases xs with
      | nil => simp
      | cons y ys =>
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hih := ih hne2
        simp only [List.head_cons, List.getLast_cons hne2, List.tail_cons, List.zip_cons_cons,
          List.foldl_cons, zero_add] at hih ⊢
        rw [foldl_l1Dist_shift]
        have htri : d.re * (((y :: ys).getLast hne2).re - x.re) +
              d.im * (((y :: ys).getLast hne2).im - x.im) =
            (d.re * (y.re - x.re) + d.im * (y.im - x.im)) +
            (d.re * (((y :: ys).getLast hne2).re - y.re) +
              d.im * (((y :: ys).getLast hne2).im - y.im)) := by ring
        rw [htri]
        exact (abs_add_le _ _).trans (add_le_add (hstep x y) hih)
  rw [RectilinearPath.length_eq_foldl]
  simpa only [π.head_eq, π.last_eq] using hmain π.pts π.nonempty

/-! ### Part 2: Segment Subdivision and Pocket-Excursion Replacement -/

/-- Helper: any rectilinear segment in `polygonRegion P` with one endpoint in `cutReachable c` and
the other in `cutPocket c \ c` hits `c`. -/
private lemma exists_mem_cut_of_reach_pocket {P : SimplePolygon ℝ ℂ} {s a b : ℂ} {C : Set ℂ}
    (hseg : segment ℝ a b ⊆ polygonRegion P)
    (ha : a ∈ cutReachable P s C) (hb : b ∈ cutPocket P s C) :
    ∃ w ∈ segment ℝ a b, w ∈ C := by
  by_contra hno; push Not at hno
  have hsub : segment ℝ a b ⊆ polygonRegion P \ C := fun z hz ↦ ⟨hseg hz, hno z hz⟩
  have hjoin : JoinedIn (polygonRegion P \ C) a b :=
    ⟨{ toFun := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun t ↦ hsub ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩⟩
  exact hb.2 ⟨hsub (right_mem_segment ℝ a b), ha.2.trans hjoin⟩

/-- Helper: subdivide a `RectilinearPath (polygonRegion P) a b` at intersections with `C` so that
every consecutive edge `(x, y)` has either BOTH endpoints in `cutReachable P s C ∪ C` or BOTH
endpoints in `cutPocket P s C`, preserving exact `image` and `length`. -/
private lemma subdivide_at_cut {P : SimplePolygon ℝ ℂ} {s a b : ℂ} {C : Set ℂ}
    (ha : a ∈ polygonRegion P) (π : RectilinearPath (polygonRegion P) a b) :
    ∃ π' : RectilinearPath (polygonRegion P) a b,
      π'.image = π.image ∧
      π'.length = π.length ∧
      π'.pts.IsChain (fun x y ↦
        (x ∈ cutReachable P s C ∪ C ∧ y ∈ cutReachable P s C ∪ C) ∨
        (x ∈ cutPocket P s C ∧ y ∈ cutPocket P s C)) := by
  let U := cutReachable P s C ∪ C
  let K := cutPocket P s C
  have hpart : ∀ x ∈ polygonRegion P,
      (x ∈ cutReachable P s C) ∨ (x ∈ C) ∨ (x ∈ K ∧ x ∉ C) := fun x hx ↦ by
    by_cases hxC : x ∈ C
    · exact Or.inr (Or.inl hxC)
    · by_cases hxR : x ∈ cutReachable P s C
      · exact Or.inl hxR
      · exact Or.inr (Or.inr ⟨⟨hx, hxR⟩, hxC⟩)
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []) (a' b' : ℂ),
      l.head hne = a' → l.getLast hne = b' → a' ∈ polygonRegion P →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P) →
      ∃ π' : RectilinearPath (polygonRegion P) a' b',
        π'.image = { z | z ∈ l ∨ ∃ u v, (u, v) ∈ l.zip l.tail ∧ z ∈ segment ℝ u v } ∧
        π'.length = (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 ∧
        π'.pts.IsChain (fun x y ↦ (x ∈ U ∧ y ∈ U) ∨ (x ∈ K ∧ y ∈ K)) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne a' b' ha' hb' haR hch
      have hxa : x = a' := by simpa using ha'
      subst hxa
      cases xs with
      | nil =>
        have hxb : x = b' := by simpa using hb'
        subst hxb
        refine ⟨RectilinearPath.refl x, ?_, by simp [RectilinearPath.length_refl],
          by rw [RectilinearPath.pts_refl]; exact List.isChain_singleton x⟩
        ext z; simp [RectilinearPath.image_refl]
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hyR : y ∈ polygonRegion P := hch.1.2 (right_mem_segment ℝ x y)
        obtain ⟨π_tail, htail_img, htail_len, htail_ch⟩ :=
          ih hne2 y b' rfl (by simpa using hb') hyR hch.2
        have hlist_img : { z | z ∈ x :: y :: ys ∨
              ∃ u v, (u, v) ∈ (x :: y :: ys).zip (x :: y :: ys).tail ∧ z ∈ segment ℝ u v } =
            segment ℝ x y ∪
              { z | z ∈ y :: ys ∨ ∃ u v, (u, v) ∈ (y :: ys).zip (y :: ys).tail ∧
                z ∈ segment ℝ u v } := by
          ext z
          simp only [mem_ofPred_eq, mem_union, List.mem_cons, List.tail_cons, List.zip_cons_cons,
            Prod.mk.injEq]
          constructor
          · rintro ((rfl | hz) | ⟨u, v, ⟨rfl, rfl⟩ | huv, hz⟩)
            · exact Or.inl (left_mem_segment ℝ _ _)
            · exact Or.inr (Or.inl hz)
            · exact Or.inl hz
            · exact Or.inr (Or.inr ⟨u, v, huv, hz⟩)
          · rintro (hz | (hz | ⟨u, v, huv, hz⟩))
            · exact Or.inr ⟨x, y, Or.inl ⟨rfl, rfl⟩, hz⟩
            · exact Or.inl (Or.inr hz)
            · exact Or.inr ⟨u, v, Or.inr huv, hz⟩
        have htrans_ch : ∀ {u v c : ℂ} (α : RectilinearPath (polygonRegion P) u v)
            (β : RectilinearPath (polygonRegion P) v c),
            α.pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) →
            β.pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) →
            (α.trans β).pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) := by
          intro u v c α β hα hβ
          rw [RectilinearPath.pts_trans]
          cases h2 : β.pts with
          | nil => exact absurd h2 β.nonempty
          | cons z zs =>
            have hzv : z = v := by simpa [h2] using β.head_eq
            rw [List.tail_cons, List.isChain_append]
            refine ⟨hα, ?_, fun a₁ ha₁ b₁ hb₁ ↦ ?_⟩
            · rw [h2] at hβ; exact hβ.tail
            · have ha₁' : a₁ = z := by
                have := List.getLast?_eq_some_getLast α.nonempty
                rw [ha₁] at this; exact Option.some.inj this |>.trans (α.last_eq.trans hzv.symm)
              subst ha₁'
              cases zs with
              | nil => simp at hb₁
              | cons z₂ zs₂ =>
                have hb₁' : b₁ = z₂ := by simpa [eq_comm] using hb₁
                subst hb₁'
                rw [h2, List.isChain_cons_cons] at hβ; exact hβ.1
        have hdirect : ((x ∈ U ∧ y ∈ U) ∨ (x ∈ K ∧ y ∈ K)) →
            ∃ π' : RectilinearPath (polygonRegion P) x b',
              π'.image = { z | z ∈ x :: y :: ys ∨
                ∃ u v, (u, v) ∈ (x :: y :: ys).zip (x :: y :: ys).tail ∧ z ∈ segment ℝ u v } ∧
              π'.length = ((x :: y :: ys).zip (x :: y :: ys).tail).foldl
                (fun acc e ↦ acc + l1Dist e.1 e.2) 0 ∧
              π'.pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) := fun hok ↦ by
          let α := mkSegPath hch.1.1 hch.1.2
          refine ⟨α.trans π_tail, ?_, ?_, htrans_ch α π_tail
            (List.isChain_cons_cons.mpr ⟨hok, List.isChain_singleton y⟩) htail_ch⟩
          · rw [RectilinearPath.image_trans, mkSegPath_image, htail_img, hlist_img]
          · rw [RectilinearPath.length_trans, mkSegPath_length, htail_len]
            simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
            rw [foldl_l1Dist_shift _ (l1Dist x y)]
        have hsplit_seg : ∀ w ∈ segment ℝ x y, w ∈ C →
            ((x ∈ U ∧ w ∈ U) ∨ (x ∈ K ∧ w ∈ K)) →
            ((w ∈ U ∧ y ∈ U) ∨ (w ∈ K ∧ y ∈ K)) →
            ∃ π' : RectilinearPath (polygonRegion P) x b',
              π'.image = { z | z ∈ x :: y :: ys ∨
                ∃ u v, (u, v) ∈ (x :: y :: ys).zip (x :: y :: ys).tail ∧ z ∈ segment ℝ u v } ∧
              π'.length = ((x :: y :: ys).zip (x :: y :: ys).tail).foldl
                (fun acc e ↦ acc + l1Dist e.1 e.2) 0 ∧
              π'.pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) := by
          intro w hw _ hok1 hok2
          let α₁ := mkSegPath (isAxisAligned_of_mem_segment hch.1.1 hw).1
            ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw |>.trans hch.1.2)
          let α₂ := mkSegPath (isAxisAligned_of_mem_segment hch.1.1 hw).2
            ((convex_segment x y).segment_subset hw (right_mem_segment ℝ x y) |>.trans hch.1.2)
          have hseg_un : segment ℝ x w ∪ segment ℝ w y = segment ℝ x y := by
            ext z; constructor
            · rintro (hz | hz)
              · exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw hz
              · exact (convex_segment x y).segment_subset hw (right_mem_segment ℝ x y) hz
            · intro hz
              obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hz
              obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩ := hw
              have h1 : a₁ = 1 - b₁ := by linarith
              have h0 : a₀ = 1 - b₀ := by linarith
              subst h1; subst h0
              rcases le_total b₁ b₀ with hle | hge
              · left
                by_cases hb0 : b₀ = 0
                · subst hb0; have hb10 : b₁ = 0 := le_antisymm hle hb₁
                  subst hb10; simp
                · have hb0_pos : 0 < b₀ := lt_of_le_of_ne hb₀ (Ne.symm hb0)
                  refine ⟨1 - b₁ / b₀, b₁ / b₀, sub_nonneg.mpr ((div_le_one hb0_pos).mpr hle),
                    div_nonneg hb₁ hb0_pos.le, by ring, ?_⟩
                  simp only [Complex.real_smul]; push_cast
                  have hne_c : (b₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0_pos.ne'
                  field_simp [hne_c]; ring
              · right
                by_cases hb0 : b₀ = 1
                · subst hb0; have hb11 : b₁ = 1 := le_antisymm (by linarith) hge
                  subst hb11; simp
                · have hb0_lt : b₀ < 1 := lt_of_le_of_ne (by linarith) hb0
                  refine ⟨1 - (b₁ - b₀) / (1 - b₀), (b₁ - b₀) / (1 - b₀),
                    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
                    div_nonneg (by linarith) (by linarith), by ring, ?_⟩
                  simp only [Complex.real_smul]; push_cast
                  have hne_c : (1 : ℂ) - (b₀ : ℂ) ≠ 0 := by
                    exact_mod_cast (show 1 - b₀ ≠ 0 by linarith)
                  field_simp [hne_c]; ring
          refine ⟨(α₁.trans α₂).trans π_tail, ?_, ?_,
            htrans_ch (α₁.trans α₂) π_tail
              (htrans_ch α₁ α₂ (List.isChain_cons_cons.mpr ⟨hok1, List.isChain_singleton w⟩)
                (List.isChain_cons_cons.mpr ⟨hok2, List.isChain_singleton y⟩)) htail_ch⟩
          · rw [RectilinearPath.image_trans, RectilinearPath.image_trans, mkSegPath_image,
              mkSegPath_image, hseg_un, htail_img, hlist_img]
          · rw [RectilinearPath.length_trans, RectilinearPath.length_trans, mkSegPath_length,
              mkSegPath_length, l1Dist_add_of_mem_segment hw, htail_len]
            simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
            rw [foldl_l1Dist_shift _ (l1Dist x y)]
        rcases hpart x haR with hxR | hxC | ⟨hxK, _⟩ <;> rcases hpart y hyR with hyR | hyC | ⟨hyK,
          _⟩
        · exact hdirect (Or.inl ⟨Or.inl hxR, Or.inl hyR⟩)
        · exact hdirect (Or.inl ⟨Or.inl hxR, Or.inr hyC⟩)
        · obtain ⟨w, hw, hwC⟩ := exists_mem_cut_of_reach_pocket hch.1.2 hxR hyK
          exact hsplit_seg w hw hwC (Or.inl ⟨Or.inl hxR, Or.inr hwC⟩)
            (Or.inr ⟨⟨hch.1.2 hw, fun hr ↦ hr.1.2 hwC⟩, hyK⟩)
        · exact hdirect (Or.inl ⟨Or.inr hxC, Or.inl hyR⟩)
        · exact hdirect (Or.inl ⟨Or.inr hxC, Or.inr hyC⟩)
        · exact hdirect (Or.inr ⟨⟨haR, fun hr ↦ hr.1.2 hxC⟩, hyK⟩)
        · obtain ⟨w, hw, hwC⟩ :=
          exists_mem_cut_of_reach_pocket (segment_symm ℝ x y ▸ hch.1.2) hyR hxK
          exact hsplit_seg w (segment_symm ℝ y x ▸ hw) hwC
            (Or.inr ⟨hxK, ⟨hch.1.2 (segment_symm ℝ y x ▸ hw), fun hr ↦ hr.1.2 hwC⟩⟩)
            (Or.inl ⟨Or.inr hwC, Or.inl hyR⟩)
        · exact hdirect (Or.inr ⟨hxK, ⟨hyR, fun hr ↦ hr.1.2 hyC⟩⟩)
        · exact hdirect (Or.inr ⟨hxK, hyK⟩)
  have himg : π.image =
      { z | z ∈ π.pts ∨ ∃ u v, (u, v) ∈ π.pts.zip π.pts.tail ∧ z ∈ segment ℝ u v } := by
    ext z; exact RectilinearPath.mem_image_iff
  rw [himg, RectilinearPath.length_eq_foldl]
  exact hmain π.pts π.nonempty a b π.head_eq π.last_eq ha π.chain_valid

/-- **Pocket-Excursion Replacement Lemma**: given a pocket excursion `E : RectilinearPath` inside
`cutPocket P s c` with endpoints `u, v ∈ c` (`c ∈ essentialCuts P s`) and `E.image ⊆ X`, where `X`
already lies inside the non-pocket cores of `Done ⊆ essentialCuts P s \ {c}`, there exists a 1D
rectilinear walk `W` along `c` from `u` to `v` with `W.length ≤ E.length`, `W.image ⊆ c`, visiting
every `c' ∈ C` that `E` visits, and keeping `W.image ⊆ cutReachable P s c₀ ∪ c₀` for all
`c₀ ∈ Done`. -/
private lemma replace_pocket_excursion {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s u v : ℂ}
    {C Done : Finset (Fin P.numVertices × Bool)}
    (hC : ∀ c' ∈ C, c' ∈ essentialCuts P s)
    (hDone : ∀ c₀ ∈ Done, c₀ ∈ essentialCuts P s)
    {c : Fin P.numVertices × Bool} (hc : c ∈ essentialCuts P s) (hc_not_done : c ∉ Done)
    (hu : u ∈ cutSegment P c.1 c.2) (hv : v ∈ cutSegment P c.1 c.2)
    (E : RectilinearPath (polygonRegion P) u v)
    (hE_pocket : E.image ⊆ cutPocket P s (cutSegment P c.1 c.2))
    (hE_done : ∀ c₀ ∈ Done,
      E.image ⊆ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) :
    ∃ W : RectilinearPath (polygonRegion P) u v,
      W.image ⊆ cutSegment P c.1 c.2 ∧
      W.length ≤ E.length ∧
      (∀ c' ∈ C, (E.image ∩ cutSegment P c'.1 c'.2).Nonempty →
        (W.image ∩ cutSegment P c'.1 c'.2).Nonempty) ∧
      (∀ c₀ ∈ Done,
        W.image ⊆ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) := by
  classical
  have hess := isEssentialCut_of_mem_essentialCuts hc
  obtain ⟨hf_pos, hf_le, _, _, _, _, hC_sub, _⟩ := cutSegment_properties hP s c.1 c.2 hess.1.1
  have hM : 0 < cutMaxParam P c.1 c.2 := lt_of_lt_of_le hf_pos hf_le
  let d := cutDir P c.1 c.2
  let v₀ := cutStart P c.1 c.2
  have hd_ax := cutDir_axis_unit hP c.1 c.2
  let coord : ℂ → ℝ := fun z ↦ d.re * (z.re - v₀.re) + d.im * (z.im - v₀.im)
  have hcoord_cut : ∀ z ∈ cutSegment P c.1 c.2, z = v₀ + coord z • d := by
    rintro z ⟨a, b, _, _, hab, rfl⟩
    have hz_eq : a • v₀ + b • cutEnd P c.1 c.2 = v₀ + (b * cutMaxParam P c.1 c.2) • d := by
      rw [cutEnd_eq_add]; simp only [Complex.real_smul]; push_cast
      linear_combination v₀ * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
    rw [hz_eq]; congr 2; dsimp only [coord]
    rcases hd_ax with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [d]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h1, zero_mul, sub_zero, add_zero]
      have hsq : (cutDir P c.1 c.2).im * (cutDir P c.1 c.2).im = 1 := by
        nlinarith [sq_abs (cutDir P c.1 c.2).im, h2]
      linear_combination -(b * cutMaxParam P c.1 c.2) * hsq
    · dsimp only [d]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h2, zero_mul, sub_zero, add_zero]
      have hsq : (cutDir P c.1 c.2).re * (cutDir P c.1 c.2).re = 1 := by
        nlinarith [sq_abs (cutDir P c.1 c.2).re, h1]
      linear_combination -(b * cutMaxParam P c.1 c.2) * hsq
  have hl1_cut : ∀ p q : ℂ, p ∈ cutSegment P c.1 c.2 → q ∈ cutSegment P c.1 c.2 →
      l1Dist p q = |coord p - coord q| := fun p q hp hq ↦ by
    conv_lhs => rw [hcoord_cut p hp, hcoord_cut q hq, l1Dist_eq]
    dsimp only [d]
    rcases hd_ax with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h1, zero_mul, add_zero,
        add_sub_add_left_eq_sub, sub_self, abs_zero, mul_zero]
      have : coord p * (cutDir P c.1 c.2).im - coord q * (cutDir P c.1 c.2).im =
          (coord p - coord q) * (cutDir P c.1 c.2).im := by ring
      rw [this, abs_mul, h2, mul_one, zero_add]
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h2, zero_mul, sub_zero, add_zero,
        add_sub_add_left_eq_sub, sub_self, abs_zero, mul_zero]
      have : coord p * (cutDir P c.1 c.2).re - coord q * (cutDir P c.1 c.2).re =
          (coord p - coord q) * (cutDir P c.1 c.2).re := by ring
      rw [this, abs_mul, h1, mul_one]
  -- Every cut `c' ∈ C \ {c}` hit by `E` intersects `c` perpendicularly at a unique point `z' ∈ c ∩
  -- c'`
  -- having the SAME `coord` as the witness `w ∈ E.image ∩ c'` AND lying in `cutReachable c₀ ∪ c₀`!
  have hhit_cut : ∀ c' ∈ C, c' ≠ c → (E.image ∩ cutSegment P c'.1 c'.2).Nonempty →
      ∃ z' ∈ cutSegment P c.1 c.2 ∩ cutSegment P c'.1 c'.2,
        (∃ w ∈ E.image ∩ cutSegment P c'.1 c'.2, coord z' = coord w) ∧
        (∀ c₀ ∈ Done, z' ∈ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) := by
    intro c' hc' hne ⟨w, hwE, hwC'⟩
    have hc'_ess := hC c' hc'
    have hess' := isEssentialCut_of_mem_essentialCuts hc'_ess
    have hC'_sub : cutSegment P c'.1 c'.2 ⊆ polygonRegion P :=
      (cutSegment_properties hP s c'.1 c'.2 hess'.1.1).2.2.2.2.2.2.1
    -- `c'` cannot lie entirely inside `cutPocket c` (else `cutPocket c' ⊆ cutPocket c`, violating
    -- essentiality).
    have hq' : ∃ q' ∈ cutSegment P c'.1 c'.2, q' ∈ cutReachable P s (cutSegment P c.1 c.2) := by
      by_contra hno; push Not at hno
      have hsub_p : cutSegment P c'.1 c'.2 ⊆ cutPocket P s (cutSegment P c.1 c.2) := fun x hx ↦
        ⟨hC'_sub hx, hno x hx⟩
      have hp_sub : cutPocket P s (cutSegment P c'.1 c'.2) ⊆ cutPocket P s (cutSegment P c.1 c.2) :=
        (cutPocket_subset_of_endpoints_mem_cutPocket (convex_segment _ _) hC'_sub
          (hsub_p (left_mem_segment ℝ _ _)) (hsub_p (right_mem_segment ℝ _ _))).2
      exact hne (essentialCuts_pockets_inj hc'_ess hc (hess.2 c'.1 c'.2 hess'.1 hp_sub))
    obtain ⟨q', hq'C', hq'R⟩ := hq'
    obtain ⟨z', hz'_seg, hz'C⟩ := exists_mem_cut_of_reach_pocket
      ((convex_segment _ _).segment_subset hq'C' hwC' |>.trans hC'_sub) hq'R (hE_pocket hwE)
    have hz'C' : z' ∈ cutSegment P c'.1 c'.2 :=
      (convex_segment _ _).segment_subset hq'C' hwC' hz'_seg
    -- Since `c ≠ c'` and `z' ∈ c ∩ c'`, `c'` is perpendicular to `c`, so `coord z' = coord w`!
    have hnot_par : ¬ (cutDir P c'.1 c'.2 = d ∨ cutDir P c'.1 c'.2 = -d) := fun hpar ↦
      Set.disjoint_left.mp
        (not_collinear_inter_of_essentialCuts hP hc hc'_ess hne.symm hpar) hz'C hz'C'
    have hd'_ax := cutDir_axis_unit hP c'.1 c'.2
    have hperp : (d.re = 0 ∧ (cutDir P c'.1 c'.2).im = 0) ∨ (d.im = 0 ∧
      (cutDir P c'.1 c'.2).re = 0) := by
      rcases hd_ax with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ <;> rcases hd'_ax with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩
      · exfalso; apply hnot_par; dsimp only [d]
        rcases abs_eq zero_le_one |>.mp h1i with a | a <;>
        rcases abs_eq zero_le_one |>.mp h2i with b | b
        · left; exact Complex.ext (by rw [h2r, h1r]) (by rw [b, a])
        · right; exact Complex.ext (by simp [h2r, h1r]) (by simp [b, a])
        · right; exact Complex.ext (by simp [h2r, h1r]) (by simp [b, a])
        · left; exact Complex.ext (by rw [h2r, h1r]) (by rw [b, a])
      · exact Or.inl ⟨h1r, h2i⟩
      · exact Or.inr ⟨h1i, h2r⟩
      · exfalso; apply hnot_par; dsimp only [d]
        rcases abs_eq zero_le_one |>.mp h1r with a | a <;>
        rcases abs_eq zero_le_one |>.mp h2r with b | b
        · left; exact Complex.ext (by rw [b, a]) (by rw [h2i, h1i])
        · right; exact Complex.ext (by simp [b, a]) (by simp [h2i, h1i])
        · right; exact Complex.ext (by simp [b, a]) (by simp [h2i, h1i])
        · left; exact Complex.ext (by rw [b, a]) (by rw [h2i, h1i])
    have hcoord_eq : coord z' = coord w := by
      have hsame : ∀ x ∈ cutSegment P c'.1 c'.2,
          ((cutDir P c'.1 c'.2).re = 0 → x.re = (cutStart P c'.1 c'.2).re) ∧
          ((cutDir P c'.1 c'.2).im = 0 → x.im = (cutStart P c'.1 c'.2).im) := by
        rintro x ⟨a, b, _, _, hab, rfl⟩
        rw [cutEnd_eq_add]; constructor <;> intro h0
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, h0, mul_zero, zero_mul, sub_zero, add_zero]
          linear_combination (cutStart P c'.1 c'.2).re * hab
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, h0, mul_zero, zero_mul, add_zero]
          linear_combination (cutStart P c'.1 c'.2).im * hab
      dsimp only [coord]
      rcases hperp with ⟨h1r, h2i⟩ | ⟨h1i, h2r⟩
      · rw [h1r, zero_mul, zero_add, zero_mul, zero_add, (hsame z' hz'C').2 h2i,
        (hsame w hwC').2 h2i]
      · rw [h1i, zero_mul, add_zero, zero_mul, add_zero, (hsame z' hz'C').1 h2r,
        (hsame w hwC').1 h2r]
    -- Show `z' ∈ cutReachable c₀ ∪ c₀` for every `c₀ ∈ Done` using the 6-line parallel-axis
    -- argument!
    refine ⟨z', ⟨hz'C, hz'C'⟩, ⟨w, ⟨hwE, hwC'⟩, hcoord_eq⟩, fun c₀ hc₀ ↦ ?_⟩
    by_cases hEq : c₀ = c'
    · subst hEq; exact Or.inr hz'C'
    · have hc₀_ne_c : c₀ ≠ c := fun h ↦ hc_not_done (h ▸ hc₀)
      have hc₀_ess := hDone c₀ hc₀
      have hd₀_ax := cutDir_axis_unit hP c₀.1 c₀.2
      have hpar_or : (cutDir P c₀.1 c₀.2 = d ∨ cutDir P c₀.1 c₀.2 = -d) ∨
          (cutDir P c₀.1 c₀.2 = cutDir P c'.1 c'.2 ∨ cutDir P c₀.1 c₀.2 = -cutDir P c'.1 c'.2) := by
        have hmk : ∀ a b : ℂ,
            ((a.re = 0 ∧ |a.im| = 1) ∧ (b.re = 0 ∧ |b.im| = 1)) ∨
            ((|a.re| = 1 ∧ a.im = 0) ∧ (|b.re| = 1 ∧ b.im = 0)) →
            a = b ∨ a = -b := by
          rintro a b (⟨⟨ar, ai⟩, ⟨br, bi⟩⟩ | ⟨⟨ar, ai⟩, ⟨br, bi⟩⟩)
          · rcases abs_eq zero_le_one |>.mp ai with ha | ha <;>
            rcases abs_eq zero_le_one |>.mp bi with hb | hb
            · left; exact Complex.ext (by rw [ar, br]) (by rw [ha, hb])
            · right; exact Complex.ext (by simp [ar, br]) (by simp [ha, hb])
            · right; exact Complex.ext (by simp [ar, br]) (by simp [ha, hb])
            · left; exact Complex.ext (by rw [ar, br]) (by rw [ha, hb])
          · rcases abs_eq zero_le_one |>.mp ar with ha | ha <;>
            rcases abs_eq zero_le_one |>.mp br with hb | hb
            · left; exact Complex.ext (by rw [ha, hb]) (by rw [ai, bi])
            · right; exact Complex.ext (by simp [ha, hb]) (by simp [ai, bi])
            · right; exact Complex.ext (by simp [ha, hb]) (by simp [ai, bi])
            · left; exact Complex.ext (by rw [ha, hb]) (by rw [ai, bi])
        rcases hperp with ⟨h1r, h2i⟩ | ⟨h1i, h2r⟩ <;> rcases hd₀_ax with h0v | h0h
        · left; exact hmk _ _ (Or.inl ⟨h0v, hd_ax.resolve_right fun h ↦ by
          rw [h1r, abs_zero] at h; norm_num at h⟩)
        · right; exact hmk _ _ (Or.inr ⟨h0h, hd'_ax.resolve_left fun h ↦ by
          rw [h2i, abs_zero] at h; norm_num at h⟩)
        · right; exact hmk _ _ (Or.inl ⟨h0v, hd'_ax.resolve_right fun h ↦ by
          rw [h2r, abs_zero] at h; norm_num at h⟩)
        · left; exact hmk _ _ (Or.inr ⟨h0h, hd_ax.resolve_left fun h ↦ by
          rw [h1i, abs_zero] at h; norm_num at h⟩)
      have hjoin_seg : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ cutSegment P c₀.1 c₀.2 →
          JoinedIn (polygonRegion P \ cutSegment P c₀.1 c₀.2) a b := fun a b hsub ↦
        ⟨{ toFun := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp },
          fun t ↦ hsub ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩⟩
      rcases hpar_or with hpc | hpc'
      · have hdisj := not_collinear_inter_of_essentialCuts hP hc hc₀_ess hc₀_ne_c.symm hpc
        have hu_r : u ∈ cutReachable P s (cutSegment P c₀.1 c₀.2) :=
          (hE_done c₀ hc₀ E.start_mem_image).resolve_right (Set.disjoint_left.mp hdisj hu)
        have hsub : segment ℝ u z' ⊆ polygonRegion P \ cutSegment P c₀.1 c₀.2 := fun x hx ↦
          have hxC : x ∈ cutSegment P c.1 c.2 := (convex_segment _ _).segment_subset hu hz'C hx
          ⟨hC_sub hxC, Set.disjoint_left.mp hdisj hxC⟩
        exact Or.inl ⟨hsub (right_mem_segment ℝ u z'), hu_r.2.trans (hjoin_seg u z' hsub)⟩
      · have hdisj := not_collinear_inter_of_essentialCuts hP hc'_ess hc₀_ess (Ne.symm hEq) hpc'
        have hw_r : w ∈ cutReachable P s (cutSegment P c₀.1 c₀.2) :=
          (hE_done c₀ hc₀ hwE).resolve_right (Set.disjoint_left.mp hdisj hwC')
        have hsub : segment ℝ w z' ⊆ polygonRegion P \ cutSegment P c₀.1 c₀.2 := fun x hx ↦
          have hxC' : x ∈ cutSegment P c'.1 c'.2 :=
            (convex_segment _ _).segment_subset hwC' hz'C' hx
          ⟨hC'_sub hxC', Set.disjoint_left.mp hdisj hxC'⟩
        exact Or.inl ⟨hsub (right_mem_segment ℝ w z'), hw_r.2.trans (hjoin_seg w z' hsub)⟩
  -- Build the finite set `S_E` of required targets on `c`: `{u, v}` plus `z'` for every visited `c'
  -- ∈ C \ {c}`.
  let C_vis := C.filter (fun c' ↦ c' ≠ c ∧ (E.image ∩ cutSegment P c'.1 c'.2).Nonempty)
  let pickZ : Fin P.numVertices × Bool → ℂ := fun c' ↦
    if h : c' ∈ C ∧ c' ≠ c ∧ (E.image ∩ cutSegment P c'.1 c'.2).Nonempty then
      Classical.choose (hhit_cut c' h.1 h.2.1 h.2.2)
    else u
  let S : Finset ℂ := insert u (insert v (C_vis.image pickZ))
  have hS_ne : S.Nonempty := ⟨u, Finset.mem_insert_self _ _⟩
  have hS_props : ∀ z ∈ S, z ∈ cutSegment P c.1 c.2 ∧
      (∃ w ∈ E.image, coord z = coord w) ∧
      (∀ c₀ ∈ Done, z ∈ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzu | hz1
    · rw [hzu]; exact ⟨hu, ⟨u, E.start_mem_image, rfl⟩,
      fun c₀ hc₀ ↦ hE_done c₀ hc₀ E.start_mem_image⟩
    · rcases Finset.mem_insert.mp hz1 with hzv | hz2
      · rw [hzv]; exact ⟨hv, ⟨v, E.end_mem_image, rfl⟩, fun c₀ hc₀ ↦ hE_done c₀ hc₀ E.end_mem_image⟩
      · obtain ⟨c', hc'_vis, rfl⟩ := Finset.mem_image.mp hz2
        obtain ⟨hc'C, hne, hvis⟩ := Finset.mem_filter.mp hc'_vis
        have hcond : c' ∈ C ∧ c' ≠ c ∧ (E.image ∩ cutSegment P c'.1 c'.2).Nonempty :=
          ⟨hc'C, hne, hvis⟩
        have hsp := Classical.choose_spec (hhit_cut c' hc'C hne hvis)
        have heq : pickZ c' = Classical.choose (hhit_cut c' hc'C hne hvis) := by
          dsimp only [pickZ]; split_ifs; rfl
        rw [heq]
        obtain ⟨w, ⟨hwE, _⟩, hw_coord⟩ := hsp.2.1
        exact ⟨hsp.1.1, ⟨w, hwE, hw_coord⟩, hsp.2.2⟩
  obtain ⟨z_min, hz_min_S, hz_min_le⟩ := Finset.exists_min_image S coord hS_ne
  obtain ⟨z_max, hz_max_S, hz_max_ge⟩ := Finset.exists_max_image S coord hS_ne
  obtain ⟨hz_min_c, ⟨w_min, hw_min_E, hcoord_min⟩, hz_min_done⟩ := hS_props z_min hz_min_S
  obtain ⟨hz_max_c, ⟨w_max, hw_max_E, hcoord_max⟩, hz_max_done⟩ := hS_props z_max hz_max_S
  have hu_S : u ∈ S := Finset.mem_insert_self _ _
  have hv_S : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hax_cut' : ∀ p q : ℂ, p ∈ cutSegment P c.1 c.2 → q ∈ cutSegment P c.1 c.2 →
      IsAxisAligned p q ∧ segment ℝ p q ⊆ polygonRegion P := fun p q hp hq ↦
    ⟨by
      rw [isAxisAligned_iff, hcoord_cut p hp, hcoord_cut q hq]; dsimp only [d]
      rcases hd_ax with ⟨hr, _⟩ | ⟨_, hi⟩
      · left; simp [Complex.real_smul, hr]
      · right; simp [Complex.real_smul, hi],
      (convex_segment _ _).segment_subset hp hq |>.trans hC_sub⟩
  -- Build the two candidate 1D walks `W₁ : u → z_min → z_max → v` and `W₂ : u → z_max → z_min → v`.
  let W₁ : RectilinearPath (polygonRegion P) u v :=
    (mkSegPath (hax_cut' u z_min hu hz_min_c).1 (hax_cut' u z_min hu hz_min_c).2).trans
      ((mkSegPath (hax_cut' z_min z_max hz_min_c hz_max_c).1
        (hax_cut' z_min z_max hz_min_c hz_max_c).2).trans
        (mkSegPath (hax_cut' z_max v hz_max_c hv).1 (hax_cut' z_max v hz_max_c hv).2))
  let W₂ : RectilinearPath (polygonRegion P) u v :=
    (mkSegPath (hax_cut' u z_max hu hz_max_c).1 (hax_cut' u z_max hu hz_max_c).2).trans
      ((mkSegPath (hax_cut' z_max z_min hz_max_c hz_min_c).1
        (hax_cut' z_max z_min hz_max_c hz_min_c).2).trans
        (mkSegPath (hax_cut' z_min v hz_min_c hv).1 (hax_cut' z_min v hz_min_c hv).2))
  have hW₁_len : W₁.length =
    (coord u - coord z_min) + (coord z_max - coord z_min) + (coord z_max - coord v) := by
    simp only [W₁, RectilinearPath.length_trans, mkSegPath_length]
    rw [hl1_cut u z_min hu hz_min_c, hl1_cut z_min z_max hz_min_c hz_max_c,
      hl1_cut z_max v hz_max_c hv,
      abs_of_nonneg (sub_nonneg.mpr (hz_min_le u hu_S)),
      abs_of_nonpos (sub_nonpos.mpr (hz_min_le z_max hz_max_S)),
      abs_of_nonneg (sub_nonneg.mpr (hz_max_ge v hv_S))]; ring
  have hW₂_len : W₂.length =
    (coord z_max - coord u) + (coord z_max - coord z_min) + (coord v - coord z_min) := by
    simp only [W₂, RectilinearPath.length_trans, mkSegPath_length]
    rw [hl1_cut u z_max hu hz_max_c, hl1_cut z_max z_min hz_max_c hz_min_c,
      hl1_cut z_min v hz_min_c hv,
      abs_of_nonpos (sub_nonpos.mpr (hz_max_ge u hu_S)),
      abs_of_nonneg (sub_nonneg.mpr (hz_min_le z_max hz_max_S)),
      abs_of_nonpos (sub_nonpos.mpr (hz_min_le v hv_S))]; ring
  have hseg_S : ∀ z ∈ S, z ∈ segment ℝ z_min z_max := fun z hz ↦ by
    have hzc := (hS_props z hz).1
    have hlo : coord z_min ≤ coord z := hz_min_le z hz
    have hhi : coord z ≤ coord z_max := hz_max_ge z hz
    by_cases hdeq : coord z_min = coord z_max
    · have hzeq : coord z = coord z_min := by linarith
      have : z = z_min := by rw [hcoord_cut z hzc, hcoord_cut z_min hz_min_c, hzeq]
      rw [this]; exact left_mem_segment ℝ _ _
    · have hlt : coord z_min < coord z_max := lt_of_le_of_ne (hlo.trans hhi) hdeq
      let b := (coord z - coord z_min) / (coord z_max - coord z_min)
      refine ⟨1 - b, b, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
        div_nonneg (by linarith) (by linarith), by ring, ?_⟩
      rw [hcoord_cut z_min hz_min_c, hcoord_cut z_max hz_max_c, hcoord_cut z hzc]
      dsimp only [b]; simp only [Complex.real_smul]; push_cast
      have hne_c : (coord z_max : ℂ) - (coord z_min : ℂ) ≠ 0 := by
        exact_mod_cast (show coord z_max - coord z_min ≠ 0 by linarith)
      field_simp [hne_c]; ring
  have hW₁_img : W₁.image = segment ℝ z_min z_max := by
    simp only [W₁, RectilinearPath.image_trans, mkSegPath_image]
    ext z; constructor
    · rintro (hz | hz | hz)
      · exact (convex_segment _ _).segment_subset (hseg_S u hu_S) (left_mem_segment ℝ _ _) hz
      · exact hz
      · exact (convex_segment _ _).segment_subset (right_mem_segment ℝ _ _) (hseg_S v hv_S) hz
    · intro hz; exact Or.inr (Or.inl hz)
  have hW₂_img : W₂.image = segment ℝ z_min z_max := by
    simp only [W₂, RectilinearPath.image_trans, mkSegPath_image]
    ext z; constructor
    · rintro (hz | hz | hz)
      · exact (convex_segment _ _).segment_subset (hseg_S u hu_S) (right_mem_segment ℝ _ _) hz
      · exact segment_symm ℝ z_max z_min ▸ hz
      · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hseg_S v hv_S) hz
    · intro hz; exact Or.inr (Or.inl (segment_symm ℝ z_min z_max ▸ hz))
  -- Prove `W₁.length ≤ E.length ∨ W₂.length ≤ E.length` by splitting `E` at `w_min` and `w_max`!
  have hlen_le : W₁.length ≤ E.length ∨ W₂.length ≤ E.length := by
    obtain ⟨E₁, E₂, hE12_img, hE12_len⟩ := rectilinearPath_split_with_image E hw_min_E
    have hwm_mem : w_max ∈ E₁.image ∪ E₂.image := hE12_img.symm ▸ hw_max_E
    rcases hwm_mem with hw1 | hw2
    · -- `w_max` visited BEFORE `w_min`: `E` goes `u → w_max → w_min → v` ⇒ `W₂.length ≤ E.length`!
      right
      obtain ⟨E₁a, E₁b, _, hlen1⟩ := rectilinearPath_split_with_image E₁ hw1
      have h1 := abs_dot_le_rectilinearPath_length E₁a hd_ax
      have h2 := abs_dot_le_rectilinearPath_length E₁b hd_ax
      have h3 := abs_dot_le_rectilinearPath_length E₂ hd_ax
      have hd1 : d.re * (w_max.re - u.re) + d.im * (w_max.im - u.im) = coord z_max - coord u := by
        rw [hcoord_max]; dsimp only [coord]; ring
      have hd2 : d.re * (w_min.re - w_max.re) + d.im * (w_min.im - w_max.im) =
        coord z_min - coord z_max := by
        rw [hcoord_min, hcoord_max]; dsimp only [coord]; ring
      have hd3 : d.re * (v.re - w_min.re) + d.im * (v.im - w_min.im) = coord v - coord z_min := by
        rw [hcoord_min]; dsimp only [coord]; ring
      rw [hd1, abs_of_nonneg (sub_nonneg.mpr (hz_max_ge u hu_S))] at h1
      rw [hd2, abs_of_nonpos (sub_nonpos.mpr (hz_min_le z_max hz_max_S))] at h2
      rw [hd3, abs_of_nonneg (sub_nonneg.mpr (hz_min_le v hv_S))] at h3
      linarith [hW₂_len]
    · -- `w_min` visited BEFORE `w_max`: `E` goes `u → w_min → w_max → v` ⇒ `W₁.length ≤ E.length`!
      left
      obtain ⟨E₂a, E₂b, _, hlen2⟩ := rectilinearPath_split_with_image E₂ hw2
      have h1 := abs_dot_le_rectilinearPath_length E₁ hd_ax
      have h2 := abs_dot_le_rectilinearPath_length E₂a hd_ax
      have h3 := abs_dot_le_rectilinearPath_length E₂b hd_ax
      have hd1 : d.re * (w_min.re - u.re) + d.im * (w_min.im - u.im) = coord z_min - coord u := by
        rw [hcoord_min]; dsimp only [coord]; ring
      have hd2 : d.re * (w_max.re - w_min.re) + d.im * (w_max.im - w_min.im) =
        coord z_max - coord z_min := by
        rw [hcoord_min, hcoord_max]; dsimp only [coord]; ring
      have hd3 : d.re * (v.re - w_max.re) + d.im * (v.im - w_max.im) = coord v - coord z_max := by
        rw [hcoord_max]; dsimp only [coord]; ring
      rw [hd1, abs_of_nonpos (sub_nonpos.mpr (hz_min_le u hu_S))] at h1
      rw [hd2, abs_of_nonneg (sub_nonneg.mpr (hz_min_le z_max hz_max_S))] at h2
      rw [hd3, abs_of_nonpos (sub_nonpos.mpr (hz_max_ge v hv_S))] at h3
      linarith [hW₁_len]
  -- Shared verification for whichever `W ∈ {W₁, W₂}` has `W.length ≤ E.length`!
  have hcheck : ∀ W : RectilinearPath (polygonRegion P) u v,
      W.image = segment ℝ z_min z_max → W.length ≤ E.length →
      W.image ⊆ cutSegment P c.1 c.2 ∧ W.length ≤ E.length ∧
      (∀ c' ∈ C, (E.image ∩ cutSegment P c'.1 c'.2).Nonempty →
        (W.image ∩ cutSegment P c'.1 c'.2).Nonempty) ∧
      (∀ c₀ ∈ Done,
        W.image ⊆ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) := by
    intro W hWimg hWlen
    rw [hWimg]
    refine ⟨(convex_segment _ _).segment_subset hz_min_c hz_max_c, hWlen, fun c' hc' hvis ↦ ?_,
      fun c₀ hc₀ ↦ ?_⟩
    · by_cases heq : c' = c
      · subst heq; exact ⟨u, hseg_S u hu_S, hu⟩
      · have hc'_vis : c' ∈ C_vis := Finset.mem_filter.mpr ⟨hc', heq, hvis⟩
        have hz'_S : pickZ c' ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem pickZ hc'_vis))
        have hcond : c' ∈ C ∧ c' ≠ c ∧ (E.image ∩ cutSegment P c'.1 c'.2).Nonempty :=
          ⟨hc', heq, hvis⟩
        have hsp := Classical.choose_spec (hhit_cut c' hc' heq hvis)
        have hpick : pickZ c' = Classical.choose (hhit_cut c' hc' heq hvis) := by
          dsimp only [pickZ]; split_ifs; rfl
        exact ⟨pickZ c', hseg_S _ hz'_S, hpick ▸ hsp.1.2⟩
    · exact segment_subset_cutReachable_union_of_endpoints (convex_segment _ _)
        ((convex_segment _ _).segment_subset hz_min_c hz_max_c |>.trans hC_sub)
        (hz_min_done c₀ hc₀) (hz_max_done c₀ hc₀)
  rcases hlen_le with h1 | h2
  · exact ⟨W₁, hcheck W₁ hW₁_img h1⟩
  · exact ⟨W₂, hcheck W₂ hW₂_img h2⟩

/-! ### Part 3: Single-Cut Clipping and Full Core-Clipping Theorem -/

/-- Helper: clip a single essential cut `c` from an arbitrary `RectilinearPath` with endpoints in
`cutReachable P s c ∪ c`, preserving length bound, all visited cuts in `C`,
  and prior `Done` cores. -/
private lemma clip_path_single_cut {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ}
    {C Done : Finset (Fin P.numVertices × Bool)}
    (hC : ∀ c' ∈ C, c' ∈ essentialCuts P s)
    (hDone : ∀ c₀ ∈ Done, c₀ ∈ essentialCuts P s)
    {c : Fin P.numVertices × Bool} (hc : c ∈ essentialCuts P s) (hc_not_done : c ∉ Done) :
    ∀ (N : ℕ) (a b : ℂ) (π : RectilinearPath (polygonRegion P) a b),
      π.pts.length ≤ N →
      a ∈ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2 →
      b ∈ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2 →
      π.pts.IsChain (fun x y ↦
        (x ∈ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2 ∧
         y ∈ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2) ∨
        (x ∈ cutPocket P s (cutSegment P c.1 c.2) ∧ y ∈ cutPocket P s (cutSegment P c.1 c.2))) →
      (∀ c₀ ∈ Done,
        π.image ⊆ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) →
      ∃ π' : RectilinearPath (polygonRegion P) a b,
        π'.length ≤ π.length ∧
        π'.image ⊆ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2 ∧
        (∀ c' ∈ C, (π.image ∩ cutSegment P c'.1 c'.2).Nonempty →
          (π'.image ∩ cutSegment P c'.1 c'.2).Nonempty) ∧
        (∀ c₀ ∈ Done,
          π'.image ⊆ cutReachable P s (cutSegment P c₀.1 c₀.2) ∪ cutSegment P c₀.1 c₀.2) := by
  classical
  let cSeg := cutSegment P c.1 c.2
  let U := cutReachable P s cSeg ∪ cSeg
  let K := cutPocket P s cSeg
  have hC_sub : cSeg ⊆ polygonRegion P :=
    (cutSegment_properties hP s c.1 c.2 (isEssentialCut_of_mem_essentialCuts hc).1.1).2.2.2.2.2.2.1
  intro N
  induction N with
  | zero =>
    intro a b π hlen
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) π.nonempty
  | succ N ih =>
    intro a b π hlen haU hbU hch_cut hdone
    rcases π with ⟨pts, hne, hhead, hlast, hch⟩
    cases pts with
    | nil => exact absurd rfl hne
    | cons x xs =>
      have hxa : x = a := by simpa using hhead
      subst hxa
      cases xs with
      | nil =>
        have hxb : x = b := by simpa using hlast
        subst hxb
        have hrefl_img : (RectilinearPath.refl (R := polygonRegion P) x).image =
            (⟨[x], hne, hhead, hlast, hch⟩ : RectilinearPath (polygonRegion P) x x).image := by
          ext z; simp [RectilinearPath.image_refl, RectilinearPath.mem_image_iff]
        refine ⟨RectilinearPath.refl x,
          by rw [RectilinearPath.length_refl, RectilinearPath.length_eq_foldl]; simp,
          by rw [RectilinearPath.image_refl]; rintro z rfl; exact haU,
          fun _ _ h ↦ hrefl_img.symm ▸ h, fun c₀ hc₀ ↦ hrefl_img.symm ▸ hdone c₀ hc₀⟩
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch hch_cut
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hb2 : (y :: ys).getLast hne2 = b := by simpa using hlast
        let π_edge := mkSegPath hch.1.1 hch.1.2
        let π_tail : RectilinearPath (polygonRegion P) y b :=
          { pts := y :: ys, nonempty := hne2, head_eq := rfl, last_eq := hb2, chain_valid := hch.2 }
        have hsplit_img : (⟨x :: y :: ys, hne, hhead, hlast, List.isChain_cons_cons.mpr hch⟩ :
            RectilinearPath (polygonRegion P) x b).image = segment ℝ x y ∪ π_tail.image := by
          ext z
          simp only [RectilinearPath.mem_image_iff, π_tail, mem_union, List.mem_cons,
            List.tail_cons, List.zip_cons_cons, Prod.mk.injEq]
          constructor
          · rintro ((rfl | hz) | ⟨u, v, ⟨rfl, rfl⟩ | huv, hz⟩)
            · exact Or.inl (left_mem_segment ℝ _ _)
            · exact Or.inr (Or.inl hz)
            · exact Or.inl hz
            · exact Or.inr (Or.inr ⟨u, v, huv, hz⟩)
          · rintro (hz | (hz | ⟨u, v, huv, hz⟩))
            · exact Or.inr ⟨x, y, Or.inl ⟨rfl, rfl⟩, hz⟩
            · exact Or.inl (Or.inr hz)
            · exact Or.inr ⟨u, v, Or.inr huv, hz⟩
        have hsplit_len : (⟨x :: y :: ys, hne, hhead, hlast, List.isChain_cons_cons.mpr hch⟩ :
            RectilinearPath (polygonRegion P) x b).length = l1Dist x y + π_tail.length := by
          rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
          simp only [π_tail, List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [foldl_l1Dist_shift]
        by_cases hyU : y ∈ U
        · -- Subcase A: `y ∈ U` ⇒ keep edge `x → y` and recurse on `π_tail`!
          obtain ⟨π_tail', hlen', himg', hvis', hdone'⟩ :=
            ih y b π_tail (by simp only [π_tail, List.length_cons] at hlen ⊢; omega) hyU hbU
              hch_cut.2 (fun c₀ hc₀ ↦ (subset_union_right.trans (hsplit_img ▸ hdone c₀ hc₀)))
          refine ⟨π_edge.trans π_tail', ?_, ?_, ?_, ?_⟩
          · rw [RectilinearPath.length_trans, mkSegPath_length, hsplit_len]; linarith
          · rw [RectilinearPath.image_trans, mkSegPath_image]
            exact union_subset
              (segment_subset_cutReachable_union_of_endpoints (convex_segment _ _) hch.1.2 haU hyU)
              himg'
          · intro c' hc' ⟨w, hw, hwC'⟩
            rw [hsplit_img] at hw
            rw [RectilinearPath.image_trans, mkSegPath_image]
            rcases hw with hw1 | hw2
            · exact ⟨w, Or.inl hw1, hwC'⟩
            · obtain ⟨w', hw', hw'C'⟩ := hvis' c' hc' ⟨w, hw2, hwC'⟩
              exact ⟨w', Or.inr hw', hw'C'⟩
          · intro c₀ hc₀
            rw [RectilinearPath.image_trans, mkSegPath_image]
            exact union_subset (subset_union_left.trans (hsplit_img ▸ hdone c₀ hc₀)) (hdone' c₀ hc₀)
        · -- Subcase B: `y ∉ U` ⇒ `x ∈ cSeg`; find the first return vertex `v ∈ U` in `y :: ys`!
          have hxK : x ∈ K := by
            rcases hch_cut.1 with ⟨_, hyU'⟩ | ⟨hxK', _⟩
            · exact absurd hyU' hyU
            · exact hxK'
          have hxC : x ∈ cSeg := by
            rcases haU with hxR | hxC'
            · exact absurd hxR hxK.2
            · exact hxC'
          -- Split `y :: ys` at the first element in `U`!
          have hex_split : ∀ (m : List ℂ) (hm : m ≠ []), m.getLast hm ∈ U → m.head hm ∉ U →
              ∃ (pref suff : List ℂ) (v : ℂ),
                m = pref ++ (v :: suff) ∧ pref ≠ [] ∧ v ∈ U ∧ ∀ z ∈ pref, z ∉ U := by
            intro m
            induction m with
            | nil => intro hm; exact absurd rfl hm
            | cons z zs ihm =>
              intro _ hlastU hzNotU
              cases zs with
              | nil =>
                simp only [List.getLast_singleton] at hlastU
                exact absurd hlastU hzNotU
              | cons z₂ zs₂ =>
                by_cases hz₂U : z₂ ∈ U
                · exact ⟨[z], zs₂, z₂, rfl, List.cons_ne_nil _ _, hz₂U,
                    fun w hw ↦ by simp only [List.mem_singleton] at hw; rwa [hw]⟩
                · obtain ⟨pref, suff, v, heq, hne_p, hvU, hnot⟩ :=
                    ihm (List.cons_ne_nil _ _) (by simpa using hlastU) hz₂U
                  refine ⟨z :: pref, suff, v, by rw [List.cons_append, ← heq],
                    List.cons_ne_nil _ _, hvU, fun w hw ↦ ?_⟩
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hzNotU
                  · exact hnot w hw'
          obtain ⟨pref, suff, v, hys_eq, hpref_ne, hvU, hpref_notU⟩ :=
            hex_split (y :: ys) hne2 (hb2.symm ▸ hbU) hyU
          -- Construct excursion `E : RectilinearPath (polygonRegion P) x v` on `x :: pref ++ [v]`
          -- and suffix `π_suff : RectilinearPath (polygonRegion P) v b` on `v :: suff`!
          let E_pts := (x :: pref) ++ [v]
          have hwhole_eq : x :: y :: ys = (x :: pref) ++ (v :: suff) := by
            rw [List.cons_append, ← hys_eq]
          have hch_all : ((x :: pref) ++ (v :: suff)).IsChain
              (fun u w ↦ IsAxisAligned u w ∧ segment ℝ u w ⊆ polygonRegion P) :=
            hwhole_eq ▸ List.isChain_cons_cons.mpr hch
          have hch_cut_all : ((x :: pref) ++ (v :: suff)).IsChain
              (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) :=
            hwhole_eq ▸ List.isChain_cons_cons.mpr hch_cut
          have hch_app := List.isChain_append.mp hch_all
          have hch_cut_app := List.isChain_append.mp hch_cut_all
          have hE_ch : E_pts.IsChain
              (fun u w ↦ IsAxisAligned u w ∧ segment ℝ u w ⊆ polygonRegion P) := by
            dsimp only [E_pts]; rw [List.isChain_append]
            refine ⟨hch_app.1, List.isChain_singleton v, fun a₁ ha₁ b₁ hb₁ ↦ ?_⟩
            have hb₁v : b₁ = v := by simpa [eq_comm] using hb₁
            subst b₁
            exact hch_app.2.2 a₁ ha₁ v (by simp)
          have hE_cut_ch : E_pts.IsChain (fun p q ↦ (p ∈ U ∧ q ∈ U) ∨ (p ∈ K ∧ q ∈ K)) := by
            dsimp only [E_pts]; rw [List.isChain_append]
            refine ⟨hch_cut_app.1, List.isChain_singleton v, fun a₁ ha₁ b₁ hb₁ ↦ ?_⟩
            have hb₁v : b₁ = v := by simpa [eq_comm] using hb₁
            subst b₁
            exact hch_cut_app.2.2 a₁ ha₁ v (by simp)
          have hE_ne : E_pts ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v [])
          let E : RectilinearPath (polygonRegion P) x v :=
            { pts := E_pts
              nonempty := hE_ne
              head_eq := by simp [E_pts]
              last_eq := by simp [E_pts]
              chain_valid := hE_ch }
          let π_suff : RectilinearPath (polygonRegion P) v b :=
            { pts := v :: suff
              nonempty := List.cons_ne_nil v suff
              head_eq := rfl
              last_eq := by
                have hne_app : (x :: pref) ++ (v :: suff) ≠ [] :=
                  List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v suff)
                have h1 : ((x :: pref) ++ (v :: suff)).getLast hne_app = b := by
                  simpa [hwhole_eq] using hlast
                rwa [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v suff)] at h1
              chain_valid := hch_app.2.1 }
          have hE_trans : (E.trans π_suff).pts = x :: y :: ys := by
            rw [RectilinearPath.pts_trans]
            simp [E, π_suff, E_pts, hwhole_eq]
          have hE_trans_img : E.image ∪ π_suff.image =
              (⟨x :: y :: ys, hne, hhead, hlast, List.isChain_cons_cons.mpr hch⟩ :
                RectilinearPath (polygonRegion P) x b).image := by
            rw [← RectilinearPath.image_trans]; ext z
            simp only [RectilinearPath.mem_image_iff, hE_trans]
          have hE_trans_len : E.length + π_suff.length =
              (⟨x :: y :: ys, hne, hhead, hlast, List.isChain_cons_cons.mpr hch⟩ :
                RectilinearPath (polygonRegion P) x b).length := by
            rw [← RectilinearPath.length_trans, RectilinearPath.length_eq_foldl,
              RectilinearPath.length_eq_foldl, hE_trans]
          -- Show `v ∈ cSeg` and `E.image ⊆ K`!
          have hvK : v ∈ K := by
            have hlast_p := List.getLast?_eq_some_getLast (List.cons_ne_nil x pref)
            have hrel := hch_cut_app.2.2 _ hlast_p v (by simp)
            have hlast_mem : (x :: pref).getLast (List.cons_ne_nil x pref) ∈ pref := by
              rw [List.getLast_cons hpref_ne]; exact List.getLast_mem hpref_ne
            rcases hrel with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (hpref_notU _ hlast_mem)
            · exact h2
          have hvC : v ∈ cSeg := by
            rcases hvU with hvR | hvC'
            · exact absurd hvR hvK.2
            · exact hvC'
          have hE_pocket : E.image ⊆ K := by
            have hpts_K : ∀ z ∈ E_pts, z ∈ K := by
              intro z hz
              dsimp only [E_pts] at hz
              rcases List.mem_append.mp hz with hz1 | hz2
              · rcases List.mem_cons.mp hz1 with rfl | hz_p
                · exact hxK
                · have hzR : z ∈ polygonRegion P := by
                    have hmem : z ∈ E.image := RectilinearPath.mem_image_iff.mpr
                      (Or.inl (List.mem_append_left _ (List.mem_cons_of_mem x hz_p)))
                    exact E.image_subset (hC_sub hxC) hmem
                  exact ⟨hzR, fun hr ↦ hpref_notU z hz_p (Or.inl hr)⟩
              · have hzv : z = v := by simpa using hz2
                exact hzv ▸ hvK
            intro z hz
            rcases RectilinearPath.mem_image_iff.mp hz with hz | ⟨a₁, b₁, hab, hz⟩
            · exact hpts_K z hz
            · have ha₁_mem : a₁ ∈ E_pts := (List.of_mem_zip hab).1
              have hb₁_mem : b₁ ∈ E_pts := List.mem_of_mem_tail (List.of_mem_zip hab).2
              have hseg_P : segment ℝ a₁ b₁ ⊆ polygonRegion P := fun q hq ↦
                E.image_subset (hC_sub hxC) (RectilinearPath.mem_image_iff.mpr (Or.inr ⟨a₁, b₁, hab,
                  hq⟩))
              exact (cutPocket_subset_of_endpoints_mem_cutPocket (convex_segment _ _) hseg_P
                (hpts_K a₁ ha₁_mem) (hpts_K b₁ hb₁_mem)).1 hz
          -- Replace `E` by 1D walk `W` along `cSeg`, and recurse on `π_suff`!
          obtain ⟨W, hW_sub, hW_len, hW_vis, hW_done⟩ := replace_pocket_excursion hP hC hDone hc
            hc_not_done hxC hvC E hE_pocket (fun c₀ hc₀ ↦
              subset_union_left.trans (hE_trans_img ▸ hdone c₀ hc₀))
          have hsuff_len : π_suff.pts.length ≤ N := by
            have hlen_eq : (x :: y :: ys).length = (x :: pref).length + (v :: suff).length := by
              rw [hwhole_eq, List.length_append]
            have hp_pos : 1 ≤ pref.length := List.length_pos_of_ne_nil hpref_ne
            simp only [π_suff, List.length_cons] at hlen_eq hlen ⊢; omega
          obtain ⟨π_suff', hs_len, hs_img, hs_vis, hs_done⟩ :=
            ih v b π_suff hsuff_len hvU hbU hch_cut_app.2.1 (fun c₀ hc₀ ↦
              subset_union_right.trans (hE_trans_img ▸ hdone c₀ hc₀))
          refine ⟨W.trans π_suff', ?_, ?_, ?_, ?_⟩
          · rw [RectilinearPath.length_trans, ← hE_trans_len]; linarith
          · rw [RectilinearPath.image_trans]
            exact union_subset (hW_sub.trans subset_union_right) hs_img
          · intro c' hc' ⟨w, hw, hwC'⟩
            rw [← hE_trans_img] at hw
            rw [RectilinearPath.image_trans]
            rcases hw with hwE | hwS
            · obtain ⟨w', hw', hw'C'⟩ := hW_vis c' hc' ⟨w, hwE, hwC'⟩
              exact ⟨w', Or.inl hw', hw'C'⟩
            · obtain ⟨w', hw', hw'C'⟩ := hs_vis c' hc' ⟨w, hwS, hwC'⟩
              exact ⟨w', Or.inr hw', hw'C'⟩
          · intro c₀ hc₀
            rw [RectilinearPath.image_trans]
            exact union_subset (hW_done c₀ hc₀) (hs_done c₀ hc₀)

/-- **Essential-Cut Core Clipping Theorem**: given any `RectilinearTour P s` `γ` visiting a subset
`C ⊆ essentialCuts P s`, there exists a `RectilinearTour P s` `γ_core` with
`γ_core.length ≤ γ.length` that still visits every cut in `C` and stays entirely inside the common
non-pocket core `⋂ c ∈ C, (cutReachable P s c ∪ c)`. -/
theorem clip_rectilinearTour_to_core {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {C : Finset (Fin P.numVertices × Bool)}
    (hC : ∀ c ∈ C, c ∈ essentialCuts P s)
    (γ : RectilinearTour P s)
    (hvis : ∀ c ∈ C, (γ.image ∩ cutSegment P c.1 c.2).Nonempty) :
    ∃ γ_core : RectilinearTour P s,
      γ_core.length ≤ γ.length ∧
      (∀ c ∈ C, (γ_core.image ∩ cutSegment P c.1 c.2).Nonempty) ∧
      (∀ c ∈ C,
        γ_core.image ⊆ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2) := by
  classical
  have hmain : ∀ Done : Finset (Fin P.numVertices × Bool), Done ⊆ C →
      ∃ γ' : RectilinearTour P s,
        γ'.length ≤ γ.length ∧
        (∀ c ∈ C, (γ'.image ∩ cutSegment P c.1 c.2).Nonempty) ∧
        (∀ c ∈ Done,
          γ'.image ⊆ cutReachable P s (cutSegment P c.1 c.2) ∪ cutSegment P c.1 c.2) := by
    intro Done
    induction Done using Finset.induction with
    | empty =>
      intro _
      exact ⟨γ, le_rfl, hvis, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert c Done hc_not_done ih =>
      intro hsub
      have hcC : c ∈ C := hsub (Finset.mem_insert_self c Done)
      have hDone_sub : Done ⊆ C := (Finset.subset_insert c Done).trans hsub
      obtain ⟨γ₁, hlen₁, hvis₁, hdone₁⟩ := ih hDone_sub
      have hc_ess : c ∈ essentialCuts P s := hC c hcC
      have hs_vis := (isEssentialCut_of_mem_essentialCuts hc_ess).1
      have hs_reach : s ∈ cutReachable P s (cutSegment P c.1 c.2) :=
        ⟨⟨hs, hs_vis.2.1⟩, JoinedIn.refl ⟨hs, hs_vis.2.1⟩⟩
      obtain ⟨γ₂, himg₂, hlen₂, hch₂⟩ := subdivide_at_cut (C := cutSegment P c.1 c.2) hs γ₁
      obtain ⟨γ₃, hlen₃, himg₃, hvis₃, hdone₃⟩ := clip_path_single_cut hP hC
        (fun c₀ hc₀ ↦ hC c₀ (hDone_sub hc₀)) hc_ess hc_not_done γ₂.pts.length s s γ₂ le_rfl
        (Or.inl hs_reach) (Or.inl hs_reach) hch₂ (fun c₀ hc₀ ↦ himg₂ ▸ hdone₁ c₀ hc₀)
      refine ⟨γ₃, hlen₃.trans (hlen₂.le.trans hlen₁),
        fun c' hc' ↦ hvis₃ c' hc' (himg₂ ▸ hvis₁ c' hc'),
        fun c₀ hc₀ ↦ ?_⟩
      rcases Finset.mem_insert.mp hc₀ with rfl | hc₀_done
      · exact himg₃
      · exact hdone₃ c₀ hc₀_done
  exact hmain C Finset.Subset.rfl

end

end Papers.arxiv_2405_21034
