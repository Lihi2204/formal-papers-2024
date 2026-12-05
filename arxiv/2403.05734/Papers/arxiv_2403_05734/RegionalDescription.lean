module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Habib, Dylan Helliwell, "Cassini
   sets in taxicab geometry", arXiv:2403.05734, https://arxiv.org/abs/2403.05734. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05734.RegionalEquations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regional Geometric Description of Taxicab Cassini Sets

This module formalizes the general-position regional geometric description of taxicab Cassini sets
$K(p, q; r)$ across the nine closed regions determined by the coordinate lines through $p$ and $q$
under standard Lean axioms. In each quadrant, $K(p, q; r)$ is empty or a guide-line segment; in
the central rectangle $R(p, q)$, it is empty, a single segment on the equidistant line, or two
parallel segments; and in each half-strip $S$, it agrees with $\mathcal{H}(g; r) \cap S$ for the
guide complement $g \in \{g^+(p, q), g^-(p, q)\}$ whose defining guide lines avoid
$\mathrm{int}(S)$.

## Main declarations

* `Papers.arxiv_2403_05734.cassiniSet_inter_quadrant`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_quadrant_nonempty_of_focus`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_quadrant_nonempty_iff_of_coordCompl`,
  `Papers.arxiv_2403_05734.focus_or_coordCompl_mem_quadrant`,
  `Papers.arxiv_2403_05734.frontier_quadrant_exists_coordLines`: quadrant segment description,
  boundary coordinate lines, and focus vs. coordinate-complement nonemptiness thresholds.
* `Papers.arxiv_2403_05734.ParallelGuideLines`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_centralRect`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_centralRect_trichotomy`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_centralRect_of_lt_criticalRadius_of_ne`: central
  rectangle trichotomy relative to $r^* = \frac{1}{2} d(p, q)$.
* `Papers.arxiv_2403_05734.cassiniSet_inter_halfStrip`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_halfStrip_eq_of_disjoint`,
  `Papers.arxiv_2403_05734.existsUnique_guideCompl_disjoint_interior_halfStrip`: half-strip
  hyperbola-arc description and uniqueness of the avoiding guide complement.
* `Papers.arxiv_2403_05734.nineRegions`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_region_inter_eq`,
  `Papers.arxiv_2403_05734.iUnion_cassiniSet_inter_regions`: shared-boundary coincidence and
  global nine-region union decomposition.

## Source correspondence

* Section `\label{descriptionsec}` of `arXiv:2403.05734` (general
  regional geometric description across quadrants, central rectangle, and half-strips; topological
  homeomorphism classification is treated in a separate module).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05734

/-! ### Isometric transport helpers -/

private lemma image_isometryEquiv_segment (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (a b : TaxicabPlane) : φ '' segment ℝ a b = segment ℝ (φ a) (φ b) :=
  image_segment ℝ φ.toRealAffineIsometryEquiv.toAffineMap a b

private lemma symm_image_image_iso (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (s : Set TaxicabPlane) :
    φ.symm '' (φ '' s) = s := by ext x; simp

private lemma mem_of_map_mem_image (φ : TaxicabPlane ≃ᵢ TaxicabPlane) {x : TaxicabPlane}
    {s : Set TaxicabPlane} (h : φ x ∈ φ '' s) : x ∈ s := by
  obtain ⟨y, hy, heq⟩ := h; rcases φ.injective heq with rfl; exact hy

private lemma image_isometryEquiv_interior (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (s : Set TaxicabPlane) : φ '' interior s = interior (φ '' s) :=
  φ.toHomeomorph.image_interior s

private lemma image_isometryEquiv_frontier (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (s : Set TaxicabPlane) : φ '' frontier s = frontier (φ '' s) :=
  φ.toHomeomorph.image_frontier s

private lemma disjoint_image_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s t : Set α} : Disjoint (f '' s) (f '' t) ↔ Disjoint s t := by
  rw [Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun h x hxs hxt ↦ h ⟨x, hxs, rfl⟩ ⟨x, hxt, rfl⟩, ?_⟩
  rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; rcases hf hab with rfl; exact h ha hb

/-! ### Guide-line segments and quadrant geometry in general position -/

private lemma guideLineNeg_band_eq_segment {c u v : ℝ} (huv : u ≤ v) :
    {x : TaxicabPlane | x.fst + x.snd = c ∧ u ≤ x.snd ∧ x.snd ≤ v} =
      segment ℝ (pt (c - v) v) (pt (c - u) u) := by
  ext x; rw [segment_eq_image]; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨hsum, hu, hv⟩ ↦ ?_, ?_⟩
  · by_cases heq : u = v
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ext <;> simp <;> linarith⟩
    · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
      have h1 : 1 - (v - x.snd) / (v - u) = (x.snd - u) / (v - u) := by field_simp [hpos.ne']; ring
      refine ⟨(v - x.snd) / (v - u), ⟨div_nonneg (sub_nonneg.mpr hv) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      ext <;> simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        pt_fst, pt_snd, smul_eq_mul, h1] <;> field_simp [hpos.ne'] <;> nlinarith
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
      pt_fst, pt_snd, smul_eq_mul]; exact ⟨by ring, by nlinarith, by nlinarith⟩

private lemma guideLinePos_band_eq_segment {c u v : ℝ} (huv : u ≤ v) :
    {x : TaxicabPlane | x.snd - x.fst = c ∧ u ≤ x.snd ∧ x.snd ≤ v} =
      segment ℝ (pt (v - c) v) (pt (u - c) u) := by
  ext x; rw [segment_eq_image]; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨hdiff, hu, hv⟩ ↦ ?_, ?_⟩
  · by_cases heq : u = v
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ext <;> simp <;> linarith⟩
    · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
      have h1 : 1 - (v - x.snd) / (v - u) = (x.snd - u) / (v - u) := by field_simp [hpos.ne']; ring
      refine ⟨(v - x.snd) / (v - u), ⟨div_nonneg (sub_nonneg.mpr hv) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      ext <;> simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        pt_fst, pt_snd, smul_eq_mul, h1] <;> field_simp [hpos.ne'] <;> nlinarith
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
      pt_fst, pt_snd, smul_eq_mul]; exact ⟨by ring, by nlinarith, by nlinarith⟩

private lemma isClosed_quadrant {p q : TaxicabPlane} {Q : Set TaxicabPlane}
    (hQ : Q ∈ quadrants p q) : IsClosed Q := by
  have hfst : Continuous (fun x : TaxicabPlane ↦ x.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)
  have hsnd : Continuous (fun x : TaxicabPlane ↦ x.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)
  rcases mem_quadrants_iff.mp hQ with rfl | rfl | rfl | rfl
  · rw [show quadrantUR p q = {x | max p.fst q.fst ≤ x.fst} ∩ {x | max p.snd q.snd ≤ x.snd} from
      Set.ext fun _ ↦ mem_quadrantUR_iff]
    exact (isClosed_le continuous_const hfst).inter (isClosed_le continuous_const hsnd)
  · rw [show quadrantUL p q = {x | x.fst ≤ min p.fst q.fst} ∩ {x | max p.snd q.snd ≤ x.snd} from
      Set.ext fun _ ↦ mem_quadrantUL_iff]
    exact (isClosed_le hfst continuous_const).inter (isClosed_le continuous_const hsnd)
  · rw [show quadrantLL p q = {x | x.fst ≤ min p.fst q.fst} ∩ {x | x.snd ≤ min p.snd q.snd} from
      Set.ext fun _ ↦ mem_quadrantLL_iff]
    exact (isClosed_le hfst continuous_const).inter (isClosed_le hsnd continuous_const)
  · rw [show quadrantLR p q = {x | max p.fst q.fst ≤ x.fst} ∩ {x | x.snd ≤ min p.snd q.snd} from
      Set.ext fun _ ↦ mem_quadrantLR_iff]
    exact (isClosed_le continuous_const hfst).inter (isClosed_le hsnd continuous_const)

private lemma frontier_quadrants_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    quadrantUR p q ∩ (coordLine1 p ∪ coordLine2 p) = frontier (quadrantUR p q) ∧
    quadrantUL p q ∩ (coordLine1 q ∪ coordLine2 p) = frontier (quadrantUL p q) ∧
    quadrantLL p q ∩ (coordLine1 q ∪ coordLine2 q) = frontier (quadrantLL p q) ∧
    quadrantLR p q ∩ (coordLine1 p ∪ coordLine2 q) = frontier (quadrantLR p q) := by
  obtain ⟨-, -, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hq := stdPos_neg_focus hstd
  have hq1 : q.fst = -p.fst := by rw [hq]; simp
  have hq2 : q.snd = -p.snd := by rw [hq]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(isClosed_quadrant (mem_quadrants_iff.mpr (Or.inl rfl))).frontier_eq, interior_quadrantUR]
    ext x; rw [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, mem_quadrantUR_iff,
      mem_coordLine1_iff, mem_coordLine2_iff, Set.mem_ofPred_eq, hmax1, hmax2]
    exact ⟨fun ⟨h, hor⟩ ↦ ⟨h, fun hlt ↦ hor.elim (fun _ ↦ by linarith [hlt.1])
      (fun _ ↦ by linarith [hlt.2])⟩, fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, by
        by_contra hne; push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2.symm⟩⟩⟩
  · rw [(isClosed_quadrant (mem_quadrants_iff.mpr (Or.inr (Or.inl rfl)))).frontier_eq,
      interior_quadrantUL]
    ext x; rw [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, mem_quadrantUL_iff,
      mem_coordLine1_iff, mem_coordLine2_iff, Set.mem_ofPred_eq, hmin1, hmax2, hq1]
    exact ⟨fun ⟨h, hor⟩ ↦ ⟨h, fun hlt ↦ hor.elim (fun _ ↦ by linarith [hlt.1])
      (fun _ ↦ by linarith [hlt.2])⟩, fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, by
        by_contra hne; push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2.symm⟩⟩⟩
  · rw [(isClosed_quadrant (mem_quadrants_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))).frontier_eq,
      interior_quadrantLL]
    ext x; rw [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, mem_quadrantLL_iff,
      mem_coordLine1_iff, mem_coordLine2_iff, Set.mem_ofPred_eq, hmin1, hmin2, hq1, hq2]
    exact ⟨fun ⟨h, hor⟩ ↦ ⟨h, fun hlt ↦ hor.elim (fun _ ↦ by linarith [hlt.1])
      (fun _ ↦ by linarith [hlt.2])⟩, fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, by
        by_contra hne; push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2⟩⟩⟩
  · rw [(isClosed_quadrant (mem_quadrants_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))).frontier_eq,
      interior_quadrantLR]
    ext x; rw [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, mem_quadrantLR_iff,
      mem_coordLine1_iff, mem_coordLine2_iff, Set.mem_ofPred_eq, hmax1, hmin2, hq2]
    exact ⟨fun ⟨h, hor⟩ ↦ ⟨h, fun hlt ↦ hor.elim (fun _ ↦ by linarith [hlt.1])
      (fun _ ↦ by linarith [hlt.2])⟩, fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, by
        by_contra hne; push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2⟩⟩⟩

private lemma cassiniSet_inter_quadrant_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (r : ℝ)
    {Q : Set TaxicabPlane} (hQ : Q ∈ quadrants p q) :
    cassiniSet p q r ∩ Q = ∅ ∨
      ∃ (a b : TaxicabPlane) (L L₁ L₂ : Set TaxicabPlane),
        IsGuideLine L ∧ (L₁ = coordLine1 p ∨ L₁ = coordLine1 q) ∧
        (L₂ = coordLine2 p ∨ L₂ = coordLine2 q) ∧ Q ∩ (L₁ ∪ L₂) = frontier Q ∧
        a ∈ L₁ ∩ Q ∧ b ∈ L₂ ∩ Q ∧ segment ℝ a b ⊆ L ∧ cassiniSet p q r ∩ Q = segment ℝ a b := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hfrUR, hfrUL, hfrLL, hfrLR⟩ := frontier_quadrants_stdPos hstd
  have hq := stdPos_neg_focus hstd
  have hq1 : q.fst = -p.fst := by rw [hq]; simp
  have hq2 : q.snd = -p.snd := by rw [hq]; simp
  set s : ℝ := √((p.fst + p.snd) ^ 2 + r ^ 2)
  set t : ℝ := √((p.fst - p.snd) ^ 2 + r ^ 2)
  have hs : p.fst + p.snd ≤ s := by
    rw [← Real.sqrt_sq (show 0 ≤ p.fst + p.snd by linarith)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  rcases mem_quadrants_iff.mp hQ with rfl | rfl | rfl | rfl
  · right
    have hseg : cassiniSet p q r ∩ quadrantUR p q =
        segment ℝ (pt p.fst (s - p.fst)) (pt (s - p.snd) p.snd) := by
      have heq : cassiniSet p q r ∩ quadrantUR p q =
          {x : TaxicabPlane | x.fst + x.snd = s ∧ p.snd ≤ x.snd ∧ x.snd ≤ s - p.fst} := by
        ext x; rw [mem_cassiniSet_inter_quadrantUR_iff hstd, mem_quadrantUR_iff, hmax1, hmax2,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h2, by linarith⟩,
          fun ⟨h3, h2, h1⟩ ↦ ⟨⟨by linarith, h2⟩, h3⟩⟩
      rw [heq, guideLineNeg_band_eq_segment (by linarith)]; congr 2; ring
    refine ⟨pt p.fst (s - p.fst), pt (s - p.snd) p.snd, guideLineNeg (pt s 0),
      coordLine1 p, coordLine2 p, isGuideLine_iff.mpr ⟨pt s 0, Or.inr rfl⟩, Or.inl rfl, Or.inl rfl,
      hfrUR, ?_, ?_, ?_, hseg⟩
    · rw [Set.mem_inter_iff, mem_coordLine1_iff, mem_quadrantUR_iff, hmax1, hmax2, pt_fst, pt_snd]
      exact ⟨rfl, le_rfl, by linarith⟩
    · rw [Set.mem_inter_iff, mem_coordLine2_iff, mem_quadrantUR_iff, hmax1, hmax2, pt_fst, pt_snd]
      exact ⟨rfl, by linarith, le_rfl⟩
    · rw [← hseg]; intro x hx; rw [mem_guideLineNeg_iff, pt_fst, pt_snd]
      linarith [((mem_cassiniSet_inter_quadrantUR_iff hstd).mp hx).2]
  · by_cases ht : p.fst + p.snd ≤ t
    · right
      have hseg : cassiniSet p q r ∩ quadrantUL p q =
          segment ℝ (pt (-p.fst) (t - p.fst)) (pt (p.snd - t) p.snd) := by
        have heq : cassiniSet p q r ∩ quadrantUL p q =
            {x : TaxicabPlane | x.snd - x.fst = t ∧ p.snd ≤ x.snd ∧ x.snd ≤ t - p.fst} := by
          ext x; rw [mem_cassiniSet_inter_quadrantUL_iff hstd, mem_quadrantUL_iff, hmin1, hmax2,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h2, by linarith⟩,
            fun ⟨h3, h2, h1⟩ ↦ ⟨⟨by linarith, h2⟩, h3⟩⟩
        rw [heq, guideLinePos_band_eq_segment (by linarith)]; congr 2; ring
      refine ⟨pt (-p.fst) (t - p.fst), pt (p.snd - t) p.snd, guideLinePos (pt 0 t),
        coordLine1 q, coordLine2 p, isGuideLine_iff.mpr ⟨pt 0 t, Or.inl rfl⟩, Or.inr rfl,
        Or.inl rfl, hfrUL, ?_, ?_, ?_, hseg⟩
      · rw [Set.mem_inter_iff, mem_coordLine1_iff, mem_quadrantUL_iff, hmin1, hmax2, hq1,
          pt_fst, pt_snd]; exact ⟨rfl, le_rfl, by linarith⟩
      · rw [Set.mem_inter_iff, mem_coordLine2_iff, mem_quadrantUL_iff, hmin1, hmax2,
          pt_fst, pt_snd]; exact ⟨rfl, by linarith, le_rfl⟩
      · rw [← hseg]; intro x hx; rw [mem_guideLinePos_iff, pt_fst, pt_snd]
        linarith [((mem_cassiniSet_inter_quadrantUL_iff hstd).mp hx).2]
    · left; ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      obtain ⟨hxQ, hxdiff⟩ := (mem_cassiniSet_inter_quadrantUL_iff hstd).mp hx
      obtain ⟨hx1, hx2⟩ := mem_quadrantUL_iff.mp hxQ
      rw [hmin1] at hx1; rw [hmax2] at hx2; exact ht (by linarith)
  · right
    have hseg : cassiniSet p q r ∩ quadrantLL p q =
        segment ℝ (pt (-p.fst) (-s + p.fst)) (pt (-s + p.snd) (-p.snd)) := by
      have heq : cassiniSet p q r ∩ quadrantLL p q =
          {x : TaxicabPlane | x.fst + x.snd = -s ∧ -s + p.fst ≤ x.snd ∧ x.snd ≤ -p.snd} := by
        ext x; rw [mem_cassiniSet_inter_quadrantLL_iff hstd, mem_quadrantLL_iff, hmin1, hmin2,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, by linarith, h2⟩,
          fun ⟨h3, h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h3⟩⟩
      rw [heq, guideLineNeg_band_eq_segment (by linarith), segment_symm,
        show -s - (-s + p.fst) = -p.fst by ring, show -s - -p.snd = -s + p.snd by ring]
    refine ⟨pt (-p.fst) (-s + p.fst), pt (-s + p.snd) (-p.snd), guideLineNeg (pt (-s) 0),
      coordLine1 q, coordLine2 q, isGuideLine_iff.mpr ⟨pt (-s) 0, Or.inr rfl⟩, Or.inr rfl,
      Or.inr rfl, hfrLL, ?_, ?_, ?_, hseg⟩
    · rw [Set.mem_inter_iff, mem_coordLine1_iff, mem_quadrantLL_iff, hmin1, hmin2, hq1,
        pt_fst, pt_snd]; exact ⟨rfl, le_rfl, by linarith⟩
    · rw [Set.mem_inter_iff, mem_coordLine2_iff, mem_quadrantLL_iff, hmin1, hmin2, hq2,
        pt_fst, pt_snd]; exact ⟨rfl, by linarith, le_rfl⟩
    · rw [← hseg]; intro x hx; rw [mem_guideLineNeg_iff, pt_fst, pt_snd]
      linarith [((mem_cassiniSet_inter_quadrantLL_iff hstd).mp hx).2]
  · by_cases ht : p.fst + p.snd ≤ t
    · right
      have hseg : cassiniSet p q r ∩ quadrantLR p q =
          segment ℝ (pt p.fst (p.fst - t)) (pt (t - p.snd) (-p.snd)) := by
        have heq : cassiniSet p q r ∩ quadrantLR p q =
            {x : TaxicabPlane | x.snd - x.fst = -t ∧ p.fst - t ≤ x.snd ∧ x.snd ≤ -p.snd} := by
          ext x; rw [mem_cassiniSet_inter_quadrantLR_iff hstd, mem_quadrantLR_iff, hmax1, hmin2,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith, h2⟩,
            fun ⟨h3, h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, by linarith⟩⟩
        rw [heq, guideLinePos_band_eq_segment (by linarith), segment_symm,
          show p.fst - t - -t = p.fst by ring, show -p.snd - -t = t - p.snd by ring]
      refine ⟨pt p.fst (p.fst - t), pt (t - p.snd) (-p.snd), guideLinePos (pt t 0),
        coordLine1 p, coordLine2 q, isGuideLine_iff.mpr ⟨pt t 0, Or.inl rfl⟩, Or.inl rfl,
        Or.inr rfl, hfrLR, ?_, ?_, ?_, hseg⟩
      · rw [Set.mem_inter_iff, mem_coordLine1_iff, mem_quadrantLR_iff, hmax1, hmin2, pt_fst, pt_snd]
        exact ⟨rfl, le_rfl, by linarith⟩
      · rw [Set.mem_inter_iff, mem_coordLine2_iff, mem_quadrantLR_iff, hmax1, hmin2, hq2,
          pt_fst, pt_snd]; exact ⟨rfl, by linarith, le_rfl⟩
      · rw [← hseg]; intro x hx; rw [mem_guideLinePos_iff, pt_fst, pt_snd]
        linarith [((mem_cassiniSet_inter_quadrantLR_iff hstd).mp hx).2]
    · left; ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      obtain ⟨hxQ, hxdiff⟩ := (mem_cassiniSet_inter_quadrantLR_iff hstd).mp hx
      obtain ⟨hx1, hx2⟩ := mem_quadrantLR_iff.mp hxQ
      rw [hmax1] at hx1; rw [hmin2] at hx2; exact ht (by linarith)

/-- For every quadrant $Q$ determined by $p$ and $q$, the intersection $K(p, q; r) \cap Q$ is
either empty or a closed segment along a guide line joining the two bounding coordinate lines of
$Q$. -/
theorem cassiniSet_inter_quadrant (p q : TaxicabPlane) (r : ℝ) {Q : Set TaxicabPlane}
    (hQ : Q ∈ quadrants p q) :
    cassiniSet p q r ∩ Q = ∅ ∨
      ∃ (a b : TaxicabPlane) (L L₁ L₂ : Set TaxicabPlane),
        IsGuideLine L ∧ (L₁ = coordLine1 p ∨ L₁ = coordLine1 q) ∧
        (L₂ = coordLine2 p ∨ L₂ = coordLine2 q) ∧ Q ∩ (L₁ ∪ L₂) = frontier Q ∧
        a ∈ L₁ ∩ Q ∧ b ∈ L₂ ∩ Q ∧ segment ℝ a b ⊆ L ∧ cassiniSet p q r ∩ Q = segment ℝ a b := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  have hQ' : φ '' Q ∈ quadrants (φ p) (φ q) := image_isometryEquiv_mem_quadrants hQ φ
  have himgQ : φ.symm '' (φ '' Q) = Q := symm_image_image_iso φ Q
  have himgKQ : φ.symm '' (cassiniSet (φ p) (φ q) r ∩ (φ '' Q)) = cassiniSet p q r ∩ Q := by
    rw [Set.image_inter φ.symm.injective, image_isometryEquiv_cassiniSet, φ.symm_apply_apply,
      φ.symm_apply_apply, himgQ]
  have himgFr : φ.symm '' frontier (φ '' Q) = frontier Q := by
    rw [image_isometryEquiv_frontier, himgQ]
  rcases cassiniSet_inter_quadrant_stdPos hstd r hQ' with hempty |
    ⟨a', b', L', L₁', L₂', hL', hL₁', hL₂', hfr', ha', hb', hsub', hseg'⟩
  · left; rw [← himgKQ, hempty, Set.image_empty]
  · right
    rcases image_isometryEquiv_coordLines φ.symm with hc | hc
    · refine ⟨φ.symm a', φ.symm b', φ.symm '' L', φ.symm '' L₁', φ.symm '' L₂',
        hL'.image_isometryEquiv φ.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hL₁' with rfl | rfl <;> rw [(hc _).1, φ.symm_apply_apply] <;> simp
      · rcases hL₂' with rfl | rfl <;> rw [(hc _).2, φ.symm_apply_apply] <;> simp
      · conv_lhs => rw [← himgQ]
        rw [← Set.image_union, ← Set.image_inter φ.symm.injective, hfr', himgFr]
      · rw [← himgQ, ← Set.image_inter φ.symm.injective]; exact Set.mem_image_of_mem φ.symm ha'
      · rw [← himgQ, ← Set.image_inter φ.symm.injective]; exact Set.mem_image_of_mem φ.symm hb'
      · rw [← image_isometryEquiv_segment]; exact Set.image_mono hsub'
      · rw [← himgKQ, hseg', image_isometryEquiv_segment]
    · refine ⟨φ.symm b', φ.symm a', φ.symm '' L', φ.symm '' L₂', φ.symm '' L₁',
        hL'.image_isometryEquiv φ.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hL₂' with rfl | rfl <;> rw [(hc _).2, φ.symm_apply_apply] <;> simp
      · rcases hL₁' with rfl | rfl <;> rw [(hc _).1, φ.symm_apply_apply] <;> simp
      · conv_lhs => rw [← himgQ]
        rw [Set.union_comm, ← Set.image_union, ← Set.image_inter φ.symm.injective, hfr', himgFr]
      · rw [← himgQ, ← Set.image_inter φ.symm.injective]; exact Set.mem_image_of_mem φ.symm hb'
      · rw [← himgQ, ← Set.image_inter φ.symm.injective]; exact Set.mem_image_of_mem φ.symm ha'
      · rw [segment_symm, ← image_isometryEquiv_segment]; exact Set.image_mono hsub'
      · rw [← himgKQ, hseg', image_isometryEquiv_segment, segment_symm]

private lemma quadrant_nonempty_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} :
    (cassiniSet p q r ∩ quadrantUR p q).Nonempty ∧
      (cassiniSet p q r ∩ quadrantLL p q).Nonempty ∧
      ((cassiniSet p q r ∩ quadrantUL p q).Nonempty ↔ 4 * p.fst * p.snd ≤ r ^ 2) ∧
      ((cassiniSet p q r ∩ quadrantLR p q).Nonempty ↔ 4 * p.fst * p.snd ≤ r ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  set s : ℝ := √((p.fst + p.snd) ^ 2 + r ^ 2)
  set t : ℝ := √((p.fst - p.snd) ^ 2 + r ^ 2)
  have hs : p.fst + p.snd ≤ s := by
    rw [← Real.sqrt_sq (show 0 ≤ p.fst + p.snd by linarith)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have ht_iff : p.fst + p.snd ≤ t ↔ 4 * p.fst * p.snd ≤ r ^ 2 := by
    have hnonneg : 0 ≤ (p.fst - p.snd) ^ 2 + r ^ 2 := by positivity
    rw [← sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← ht_iff]
  refine ⟨⟨pt p.fst (s - p.fst), ?_⟩, ⟨pt (-p.fst) (-s + p.fst), ?_⟩,
    ⟨fun ⟨x, hx⟩ ↦ ?_, fun ht ↦ ⟨pt (-p.fst) (t - p.fst), ?_⟩⟩,
    ⟨fun ⟨x, hx⟩ ↦ ?_, fun ht ↦ ⟨pt p.fst (p.fst - t), ?_⟩⟩⟩
  · rw [mem_cassiniSet_inter_quadrantUR_iff hstd, mem_quadrantUR_iff, hmax1, hmax2, pt_fst, pt_snd]
    exact ⟨⟨le_rfl, by linarith⟩, by ring⟩
  · rw [mem_cassiniSet_inter_quadrantLL_iff hstd, mem_quadrantLL_iff, hmin1, hmin2, pt_fst, pt_snd]
    exact ⟨⟨le_rfl, by linarith⟩, by ring⟩
  · obtain ⟨hxQ, hxdiff⟩ := (mem_cassiniSet_inter_quadrantUL_iff hstd).mp hx
    obtain ⟨hx1, hx2⟩ := mem_quadrantUL_iff.mp hxQ; rw [hmin1] at hx1; rw [hmax2] at hx2; linarith
  · rw [mem_cassiniSet_inter_quadrantUL_iff hstd, mem_quadrantUL_iff, hmin1, hmax2, pt_fst, pt_snd]
    exact ⟨⟨le_rfl, by linarith⟩, by ring⟩
  · obtain ⟨hxQ, hxdiff⟩ := (mem_cassiniSet_inter_quadrantLR_iff hstd).mp hx
    obtain ⟨hx1, hx2⟩ := mem_quadrantLR_iff.mp hxQ; rw [hmax1] at hx1; rw [hmin2] at hx2; linarith
  · rw [mem_cassiniSet_inter_quadrantLR_iff hstd, mem_quadrantLR_iff, hmax1, hmin2, pt_fst, pt_snd]
    exact ⟨⟨le_rfl, by linarith⟩, by ring⟩

/-- In any quadrant $Q$ containing one of the foci $p$ or $q$, the intersection
$K(p, q; r) \cap Q$ is always nonempty. -/
theorem cassiniSet_inter_quadrant_nonempty_of_focus {p q : TaxicabPlane} (r : ℝ)
    {Q : Set TaxicabPlane} (hQ : Q ∈ quadrants p q) (hfoc : p ∈ Q ∨ q ∈ Q) :
    (cassiniSet p q r ∩ Q).Nonempty := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hUR, hLL, hUL, hLR⟩ := quadrant_nonempty_stdPos hstd (r := r)
  have hq' := stdPos_neg_focus hstd
  have hQ' : φ '' Q ∈ quadrants (φ p) (φ q) := image_isometryEquiv_mem_quadrants hQ φ
  have hfoc' : φ p ∈ φ '' Q ∨ φ q ∈ φ '' Q :=
    hfoc.imp (Set.mem_image_of_mem φ) (Set.mem_image_of_mem φ)
  suffices hne : (cassiniSet (φ p) (φ q) r ∩ φ '' Q).Nonempty by
    rw [← image_isometryEquiv_cassiniSet φ p q r, ← Set.image_inter φ.injective] at hne
    exact hne.of_image
  rcases mem_quadrants_iff.mp hQ' with h | h | h | h
  · exact h ▸ hUR
  · rw [h] at hfoc' ⊢; rw [hUL]
    have hp0 : (φ p).fst * (φ p).snd = 0 := by
      rcases hfoc' with hp | hq
      · rw [mem_quadrantUL_iff, hmin1, hmax2] at hp; simp [show (φ p).fst = 0 by linarith]
      · rw [mem_quadrantUL_iff, hmin1, hmax2, hq'] at hq
        simp only [WithLp.neg_fst, WithLp.neg_snd] at hq; simp [show (φ p).snd = 0 by linarith]
    linarith [sq_nonneg r]
  · exact h ▸ hLL
  · rw [h] at hfoc' ⊢; rw [hLR]
    have hp0 : (φ p).fst * (φ p).snd = 0 := by
      rcases hfoc' with hp | hq
      · rw [mem_quadrantLR_iff, hmax1, hmin2] at hp; simp [show (φ p).snd = 0 by linarith]
      · rw [mem_quadrantLR_iff, hmax1, hmin2, hq'] at hq
        simp only [WithLp.neg_fst, WithLp.neg_snd] at hq; simp [show (φ p).fst = 0 by linarith]
    linarith [sq_nonneg r]

/-- In any quadrant $Q$ containing one of the coordinate complements $c^1(p, q)$ or $c^2(p, q)$,
the intersection $K(p, q; r) \cap Q$ is nonempty iff $|p_1 - q_1| \cdot |p_2 - q_2| \le r^2$. -/
theorem cassiniSet_inter_quadrant_nonempty_iff_of_coordCompl {p q : TaxicabPlane} {r : ℝ}
    {Q : Set TaxicabPlane} (hQ : Q ∈ quadrants p q)
    (hc : coordCompl1 p q ∈ Q ∨ coordCompl2 p q ∈ Q) :
    (cassiniSet p q r ∩ Q).Nonempty ↔ |p.fst - q.fst| * |p.snd - q.snd| ≤ r ^ 2 := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hUR, hLL, hUL, hLR⟩ := quadrant_nonempty_stdPos hstd (r := r)
  have hq' := stdPos_neg_focus hstd
  have hQ' : φ '' Q ∈ quadrants (φ p) (φ q) := image_isometryEquiv_mem_quadrants hQ φ
  have hc' : coordCompl1 (φ p) (φ q) ∈ φ '' Q ∨ coordCompl2 (φ p) (φ q) ∈ φ '' Q := by
    obtain ⟨c, hcset, hcQ⟩ : ∃ c ∈ ({coordCompl1 p q, coordCompl2 p q} : Set TaxicabPlane), c ∈ Q :=
      hc.elim (fun h ↦ ⟨coordCompl1 p q, Or.inl rfl, h⟩) (fun h ↦ ⟨coordCompl2 p q, Or.inr rfl, h⟩)
    have hφc : φ c ∈ ({coordCompl1 (φ p) (φ q), coordCompl2 (φ p) (φ q)} : Set TaxicabPlane) := by
      rw [← image_isometryEquiv_coordCompls]; exact Set.mem_image_of_mem φ hcset
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφc
    rcases hφc with h1 | h2
    · rw [← h1]; exact Or.inl (Set.mem_image_of_mem φ hcQ)
    · rw [← h2]; exact Or.inr (Set.mem_image_of_mem φ hcQ)
  have hne_iff : (cassiniSet p q r ∩ Q).Nonempty ↔
      (cassiniSet (φ p) (φ q) r ∩ φ '' Q).Nonempty := by
    rw [← image_isometryEquiv_cassiniSet φ p q r, ← Set.image_inter φ.injective, Set.image_nonempty]
  have hprod : |(φ p).fst - (φ q).fst| * |(φ p).snd - (φ q).snd| = 4 * (φ p).fst * (φ p).snd := by
    rw [hq']; simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add, ← two_mul]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  rw [hne_iff, ← abs_coord_sub_mul_isometryEquiv φ p q, hprod]
  rcases mem_quadrants_iff.mp hQ' with h | h | h | h
  · rw [h] at hc' ⊢
    have hp0 : 4 * (φ p).fst * (φ p).snd = 0 := by
      rcases hc' with hc1 | hc2
      · rw [mem_quadrantUR_iff, hmax1, hmax2, hq'] at hc1
        simp only [coordCompl1_fst, coordCompl1_snd, WithLp.neg_snd] at hc1
        simp [show (φ p).snd = 0 by linarith]
      · rw [mem_quadrantUR_iff, hmax1, hmax2, hq'] at hc2
        simp only [coordCompl2_fst, coordCompl2_snd, WithLp.neg_fst] at hc2
        simp [show (φ p).fst = 0 by linarith]
    rw [hp0]; exact ⟨fun _ ↦ sq_nonneg r, fun _ ↦ hUR⟩
  · rw [h, hUL]
  · rw [h] at hc' ⊢
    have hp0 : 4 * (φ p).fst * (φ p).snd = 0 := by
      rcases hc' with hc1 | hc2
      · rw [mem_quadrantLL_iff, hmin1, hmin2, hq'] at hc1
        simp only [coordCompl1_fst, coordCompl1_snd, WithLp.neg_snd] at hc1
        simp [show (φ p).fst = 0 by linarith]
      · rw [mem_quadrantLL_iff, hmin1, hmin2, hq'] at hc2
        simp only [coordCompl2_fst, coordCompl2_snd, WithLp.neg_fst] at hc2
        simp [show (φ p).snd = 0 by linarith]
    rw [hp0]; exact ⟨fun _ ↦ sq_nonneg r, fun _ ↦ hLL⟩
  · rw [h, hLR]

/-- Every quadrant $Q$ determined by $p$ and $q$ contains either a focus or a coordinate
complement. -/
theorem focus_or_coordCompl_mem_quadrant {p q : TaxicabPlane} {Q : Set TaxicabPlane}
    (hQ : Q ∈ quadrants p q) :
    (p ∈ Q ∨ q ∈ Q) ∨ (coordCompl1 p q ∈ Q ∨ coordCompl2 p q ∈ Q) := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hq' := stdPos_neg_focus hstd
  have hQ' : φ '' Q ∈ quadrants (φ p) (φ q) := image_isometryEquiv_mem_quadrants hQ φ
  have hback : ∀ c', c' ∈ ({coordCompl1 (φ p) (φ q), coordCompl2 (φ p) (φ q)} : Set TaxicabPlane) →
      c' ∈ φ '' Q → coordCompl1 p q ∈ Q ∨ coordCompl2 p q ∈ Q := fun c' hc' hcQ' ↦ by
    rw [← image_isometryEquiv_coordCompls] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    have hcQ := mem_of_map_mem_image φ hcQ'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hcQ
    · exact Or.inr hcQ
  rcases mem_quadrants_iff.mp hQ' with h | h | h | h
  · refine Or.inl (Or.inl (mem_of_map_mem_image φ ?_))
    rw [h, mem_quadrantUR_iff, hmax1, hmax2]; exact ⟨le_rfl, le_rfl⟩
  · refine Or.inr (hback (coordCompl2 (φ p) (φ q)) (Or.inr rfl) ?_)
    rw [h, mem_quadrantUL_iff, hmin1, hmax2, hq']; simp
  · refine Or.inl (Or.inr (mem_of_map_mem_image φ ?_))
    rw [h, mem_quadrantLL_iff, hmin1, hmin2, hq']; simp
  · refine Or.inr (hback (coordCompl1 (φ p) (φ q)) (Or.inl rfl) ?_)
    rw [h, mem_quadrantLR_iff, hmax1, hmin2, hq']; simp

/-- Every quadrant $Q$ determined by $p$ and $q$ has its frontier formed by intersecting $Q$ with
one vertical coordinate line from $\{cl^1(p), cl^1(q)\}$ and one horizontal coordinate line from
$\{cl^2(p), cl^2(q)\}$. -/
theorem frontier_quadrant_exists_coordLines (p q : TaxicabPlane) {Q : Set TaxicabPlane}
    (hQ : Q ∈ quadrants p q) :
    ∃ L₁ L₂ : Set TaxicabPlane, (L₁ = coordLine1 p ∨ L₁ = coordLine1 q) ∧
      (L₂ = coordLine2 p ∨ L₂ = coordLine2 q) ∧ Q ∩ (L₁ ∪ L₂) = frontier Q := by
  have hne : (cassiniSet p q (dist p q) ∩ Q).Nonempty := by
    rcases focus_or_coordCompl_mem_quadrant hQ with hfoc | hc
    · exact cassiniSet_inter_quadrant_nonempty_of_focus (dist p q) hQ hfoc
    · refine (cassiniSet_inter_quadrant_nonempty_iff_of_coordCompl hQ hc).mpr ?_
      rw [taxicab_dist_eq]; nlinarith [abs_nonneg (p.fst - q.fst), abs_nonneg (p.snd - q.snd)]
  rcases cassiniSet_inter_quadrant p q (dist p q) hQ with hemp |
    ⟨_, _, _, L₁, L₂, -, hL₁, hL₂, hfr, -⟩
  · exact (hne.ne_empty hemp).elim
  · exact ⟨L₁, L₂, hL₁, hL₂, hfr⟩

/-! ### Parallel guide lines and central rectangle geometry in general position -/

/-- Two sets $L_1, L_2 \subseteq \mathbb{R}^2$ are parallel guide lines if both are guide lines and
one is a translate of the other. -/
def ParallelGuideLines (L₁ L₂ : Set TaxicabPlane) : Prop :=
  IsGuideLine L₁ ∧ IsGuideLine L₂ ∧ ∃ v : TaxicabPlane, L₂ = (· + v) '' L₁

theorem parallelGuideLines_def (L₁ L₂ : Set TaxicabPlane) :
    ParallelGuideLines L₁ L₂ =
      (IsGuideLine L₁ ∧ IsGuideLine L₂ ∧ ∃ v : TaxicabPlane, L₂ = (· + v) '' L₁) := by rfl

private lemma translate_guideLines (p v : TaxicabPlane) :
    (· + v) '' guideLinePos p = guideLinePos (p + v) ∧
      (· + v) '' guideLineNeg p = guideLineNeg (p + v) := by
  refine ⟨Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩⟩,
    Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩⟩⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_guideLinePos_iff] at hx ⊢
    simp only [WithLp.add_fst, WithLp.add_snd]; linarith
  · rw [mem_guideLinePos_iff] at hy ⊢
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.add_fst, WithLp.add_snd] at hy ⊢; linarith
  · rintro ⟨x, hx, rfl⟩; rw [mem_guideLineNeg_iff] at hx ⊢
    simp only [WithLp.add_fst, WithLp.add_snd]; linarith
  · rw [mem_guideLineNeg_iff] at hy ⊢
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.add_fst, WithLp.add_snd] at hy ⊢; linarith

private lemma guideLinePos_ne_guideLineNeg_any (p q : TaxicabPlane) :
    guideLinePos p ≠ guideLineNeg q := by
  intro h
  have h1 : p ∈ guideLinePos p ∩ guideLineNeg q :=
    ⟨self_mem_guideLinePos p, h ▸ self_mem_guideLinePos p⟩
  have hm : p + pt 1 1 ∈ guideLinePos p := by simp [mem_guideLinePos_iff]
  have h2 : p + pt 1 1 ∈ guideLinePos p ∩ guideLineNeg q := ⟨hm, h ▸ hm⟩
  rw [guideLinePos_inter_guideLineNeg, Set.mem_singleton_iff] at h1 h2
  have heq : (p + pt 1 1).fst = p.fst := congr_arg WithLp.fst (h2.trans h1.symm)
  simp only [WithLp.add_fst, pt_fst] at heq; linarith

/-- Two sets are parallel guide lines if and only if both are positive-slope guide lines or both
are negative-slope guide lines. -/
theorem parallelGuideLines_iff {L₁ L₂ : Set TaxicabPlane} :
    ParallelGuideLines L₁ L₂ ↔ (∃ p q, L₁ = guideLinePos p ∧ L₂ = guideLinePos q) ∨
      (∃ p q, L₁ = guideLineNeg p ∧ L₂ = guideLineNeg q) := by
  rw [parallelGuideLines_def, isGuideLine_iff, isGuideLine_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, rfl | rfl⟩, ⟨q, rfl | rfl⟩, ⟨v, hv⟩⟩
    · exact Or.inl ⟨p, q, rfl, rfl⟩
    · rw [(translate_guideLines p v).1] at hv
      exact (guideLinePos_ne_guideLineNeg_any (p + v) q hv.symm).elim
    · rw [(translate_guideLines p v).2] at hv
      exact (guideLinePos_ne_guideLineNeg_any q (p + v) hv).elim
    · exact Or.inr ⟨p, q, rfl, rfl⟩
  · rintro (⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩)
    · exact ⟨⟨p, Or.inl rfl⟩, ⟨q, Or.inl rfl⟩, ⟨q - p, by
        rw [(translate_guideLines p (q - p)).1, add_sub_cancel]⟩⟩
    · exact ⟨⟨p, Or.inr rfl⟩, ⟨q, Or.inr rfl⟩, ⟨q - p, by
        rw [(translate_guideLines p (q - p)).2, add_sub_cancel]⟩⟩

/-- Every guide line is parallel to itself. -/
theorem ParallelGuideLines.refl {L : Set TaxicabPlane} (hL : IsGuideLine L) :
    ParallelGuideLines L L :=
  (isGuideLine_iff.mp hL).elim fun p hp ↦ hp.elim
    (fun h ↦ parallelGuideLines_iff.mpr (Or.inl ⟨p, p, h, h⟩))
    (fun h ↦ parallelGuideLines_iff.mpr (Or.inr ⟨p, p, h, h⟩))

/-- Parallelism of guide lines is symmetric. -/
theorem ParallelGuideLines.symm {L₁ L₂ : Set TaxicabPlane} (h : ParallelGuideLines L₁ L₂) :
    ParallelGuideLines L₂ L₁ :=
  (parallelGuideLines_iff.mp h).elim
    (fun ⟨p, q, h1, h2⟩ ↦ parallelGuideLines_iff.mpr (Or.inl ⟨q, p, h2, h1⟩))
    (fun ⟨p, q, h1, h2⟩ ↦ parallelGuideLines_iff.mpr (Or.inr ⟨q, p, h2, h1⟩))

/-- Taxicab isometries preserve parallelism of guide lines. -/
theorem ParallelGuideLines.image_isometryEquiv {L₁ L₂ : Set TaxicabPlane}
    (h : ParallelGuideLines L₁ L₂) (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    ParallelGuideLines (φ '' L₁) (φ '' L₂) := by
  rw [parallelGuideLines_iff] at h ⊢
  rcases image_isometryEquiv_guideLines φ with hφ | hφ <;>
    rcases h with ⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩
  · exact Or.inl ⟨φ p, φ q, (hφ p).1, (hφ q).1⟩
  · exact Or.inr ⟨φ p, φ q, (hφ p).2, (hφ q).2⟩
  · exact Or.inr ⟨φ p, φ q, (hφ p).1, (hφ q).1⟩
  · exact Or.inl ⟨φ p, φ q, (hφ p).2, (hφ q).2⟩

/-- When $r > r^*$, the Cassini set $K(p, q; r)$ is disjoint from $R(p, q)$. -/
theorem cassiniSet_inter_centralRect_eq_empty_of_gt {p q : TaxicabPlane} {r : ℝ}
    (hr : criticalRadius p q < r) : cassiniSet p q r ∩ centralRect p q = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_cassiniSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxK hxR; rw [centralRect_eq_dist_add, Set.mem_ofPred_eq] at hxR
  have hcrit : (dist x p + dist x q) ^ 2 = 4 * criticalRadius p q ^ 2 := by
    rw [hxR, criticalRadius_def]; ring
  have hamgm : 4 * (dist x p * dist x q) ≤ (dist x p + dist x q) ^ 2 := by
    nlinarith [sq_nonneg (dist x p - dist x q)]
  have hlt : criticalRadius p q ^ 2 < r ^ 2 :=
    (sq_lt_sq₀ (criticalRadius_nonneg p q) ((criticalRadius_nonneg p q).trans_lt hr).le).mpr hr
  linarith

/-- At the critical radius $r^*$, $K(p, q; r^*) \cap R(p, q) = E(p, q) \cap R(p, q)$. -/
theorem cassiniSet_criticalRadius_inter_centralRect (p q : TaxicabPlane) :
    cassiniSet p q (criticalRadius p q) ∩ centralRect p q =
      equidistantSet p q ∩ centralRect p q := by
  ext x; refine and_congr_left fun hxR ↦ ?_
  rw [centralRect_eq_dist_add, Set.mem_ofPred_eq] at hxR
  rw [mem_cassiniSet_iff, mem_equidistantSet_iff, criticalRadius_def, ← hxR]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ by rw [h]; ring⟩

private lemma centralRect_slice_eq_segment_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {c : ℝ} (hc : |c| ≤ p.fst + p.snd) :
    {x ∈ centralRect p q | x.fst + x.snd = c} =
      segment ℝ (pt (c - min p.snd (c + p.fst)) (min p.snd (c + p.fst)))
        (pt (c - max (-p.snd) (c - p.fst)) (max (-p.snd) (c - p.fst))) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hcl, hcu⟩ := abs_le.mp hc
  have huv : max (-p.snd) (c - p.fst) ≤ min p.snd (c + p.fst) :=
    max_le_iff.mpr ⟨le_min_iff.mpr ⟨by linarith, by linarith⟩,
      le_min_iff.mpr ⟨by linarith, by linarith⟩⟩
  rw [← guideLineNeg_band_eq_segment huv]; ext x
  change (x ∈ centralRect p q ∧ x.fst + x.snd = c) ↔ _
  simp only [mem_centralRect_iff, hmin1, hmax1, hmin2, hmax2, Set.mem_Icc, Set.mem_ofPred_eq,
    max_le_iff, le_min_iff]
  exact ⟨fun ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum⟩ ↦ ⟨hsum, ⟨h2l, by linarith⟩, ⟨h2u, by linarith⟩⟩,
    fun ⟨hsum, ⟨h2l, h1u⟩, ⟨h2u, h1l⟩⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, ⟨h2l, h2u⟩⟩, hsum⟩⟩

private lemma equidistantSet_inter_centralRect_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    equidistantSet p q ∩ centralRect p q = segment ℝ (pt (-p.snd) p.snd) (pt p.snd (-p.snd)) ∧
      segment ℝ (pt (-p.snd) p.snd) (pt p.snd (-p.snd)) ⊆ guideLineNeg 0 := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hq := stdPos_neg_focus hstd
  have heq : equidistantSet p q ∩ centralRect p q = {x ∈ centralRect p q | x.fst + x.snd = 0} := by
    ext x; change (x ∈ equidistantSet p q ∧ x ∈ centralRect p q) ↔
      (x ∈ centralRect p q ∧ x.fst + x.snd = 0)
    rw [and_comm (a := x ∈ equidistantSet p q)]; refine and_congr_right fun hxR ↦ ?_
    obtain ⟨⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩ := mem_centralRect_iff.mp hxR
    rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmin2] at hx2l; rw [hmax2] at hx2u
    rw [mem_equidistantSet_iff, hq, taxicab_dist_eq, taxicab_dist_eq]
    simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [heq, centralRect_slice_eq_segment_stdPos hstd (by simp; linarith),
      min_eq_left (show p.snd ≤ 0 + p.fst by linarith),
      max_eq_left (show 0 - p.fst ≤ -p.snd by linarith)]
    congr 1 <;> (ext <;> simp)
  · rw [segment_subset_iff]; intro α β _ _ _
    simp only [mem_guideLineNeg_iff, WithLp.zero_fst, WithLp.zero_snd, WithLp.add_fst,
      WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, pt_fst, pt_snd, smul_eq_mul, sub_zero]; ring

private lemma centralRect_lt_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} (hr0 : 0 ≤ r)
    (hlt : r < p.fst + p.snd) :
    ∃ (a₁ b₁ a₂ b₂ : TaxicabPlane) (L₁ L₂ : Set TaxicabPlane),
      ParallelGuideLines L₁ (guideLineNeg 0) ∧ ParallelGuideLines L₂ (guideLineNeg 0) ∧
      Disjoint L₁ L₂ ∧ segment ℝ a₁ b₁ ⊆ L₁ ∧ segment ℝ a₂ b₂ ⊆ L₂ ∧
      cassiniSet p q r ∩ centralRect p q = segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂ ∧
      (0 < p.snd → 0 < r → a₁ ≠ b₁ ∧ a₂ ≠ b₂) := by
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  set c : ℝ := √((p.fst + p.snd) ^ 2 - r ^ 2)
  have hpos_diff : 0 < (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 < (p.fst + p.snd) ^ 2 := (sq_lt_sq₀ hr0 (by linarith)).mpr hlt; linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos_diff
  have hc_le : |c| ≤ p.fst + p.snd := by
    rw [abs_of_pos hc_pos, ← Real.sqrt_sq (show 0 ≤ p.fst + p.snd by linarith)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hnc_le : |-c| ≤ p.fst + p.snd := by rwa [abs_neg]
  set a₁ := pt (c - min p.snd (c + p.fst)) (min p.snd (c + p.fst))
  set b₁ := pt (c - max (-p.snd) (c - p.fst)) (max (-p.snd) (c - p.fst))
  set a₂ := pt (-c - min p.snd (-c + p.fst)) (min p.snd (-c + p.fst))
  set b₂ := pt (-c - max (-p.snd) (-c - p.fst)) (max (-p.snd) (-c - p.fst))
  refine ⟨a₁, b₁, a₂, b₂, guideLineNeg (pt c 0), guideLineNeg (pt (-c) 0),
    parallelGuideLines_iff.mpr (Or.inr ⟨pt c 0, 0, rfl, rfl⟩),
    parallelGuideLines_iff.mpr (Or.inr ⟨pt (-c) 0, 0, rfl, rfl⟩), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2
    rw [mem_guideLineNeg_iff, pt_fst, pt_snd] at hx1 hx2; linarith
  · rw [← centralRect_slice_eq_segment_stdPos hstd hc_le]
    intro x hx; rw [mem_guideLineNeg_iff, pt_fst, pt_snd]; linarith [hx.2]
  · rw [← centralRect_slice_eq_segment_stdPos hstd hnc_le]
    intro x hx; rw [mem_guideLineNeg_iff, pt_fst, pt_snd]; linarith [hx.2]
  · rw [← centralRect_slice_eq_segment_stdPos hstd hc_le,
      ← centralRect_slice_eq_segment_stdPos hstd hnc_le]
    ext x; rw [mem_cassiniSet_inter_centralRect_iff hstd, ← Real.sq_sqrt hpos_diff.le,
      sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨fun ⟨hxR, h⟩ ↦ h.imp (fun h1 ↦ ⟨hxR, h1⟩) (fun h2 ↦ ⟨hxR, h2⟩),
      fun h ↦ h.elim (fun ⟨hxR, h1⟩ ↦ ⟨hxR, Or.inl h1⟩) (fun ⟨hxR, h2⟩ ↦ ⟨hxR, Or.inr h2⟩)⟩
  · intro hp2_pos hr_pos
    have hc_lt : c < p.fst + p.snd := by
      rw [← Real.sqrt_sq (show 0 ≤ p.fst + p.snd by linarith)]
      exact Real.sqrt_lt_sqrt hpos_diff.le (by linarith [sq_pos_of_pos hr_pos])
    have hband : ∀ d : ℝ, |d| < p.fst + p.snd →
        max (-p.snd) (d - p.fst) < min p.snd (d + p.fst) := fun d hd ↦ by
      obtain ⟨hdl, hdu⟩ := abs_lt.mp hd
      exact max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨by linarith, by linarith⟩,
        lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
    refine ⟨fun h ↦ (hband c (by rwa [abs_of_pos hc_pos])).ne ?_,
      fun h ↦ (hband (-c) (by rwa [abs_neg, abs_of_pos hc_pos])).ne ?_⟩
    · have hs := congr_arg WithLp.snd h; simp only [a₁, b₁, pt_snd] at hs; exact hs.symm
    · have hs := congr_arg WithLp.snd h; simp only [a₂, b₂, pt_snd] at hs; exact hs.symm

/-- In the central rectangle $R(p, q)$, there exists a guide line $L_0$ containing
$E(p, q) \cap R(p, q)$ such that for every $r \ge 0$: if $r > r^*$, $K \cap R = \emptyset$; if
$r = r^*$, $K \cap R = E(p, q) \cap R$ is a single segment on $L_0$; and if $r < r^*$,
$K \cap R$ is a union of two segments on disjoint guide lines parallel to $L_0$. -/
theorem cassiniSet_inter_centralRect (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L₀ : Set TaxicabPlane,
      IsGuideLine L₀ ∧ equidistantSet p q ∩ centralRect p q ⊆ L₀ ∧
      (criticalRadius p q < r → cassiniSet p q r ∩ centralRect p q = ∅) ∧
      (r = criticalRadius p q →
        cassiniSet p q r ∩ centralRect p q = equidistantSet p q ∩ centralRect p q ∧
          ∃ a b : TaxicabPlane,
            equidistantSet p q ∩ centralRect p q = segment ℝ a b ∧ segment ℝ a b ⊆ L₀) ∧
      (r < criticalRadius p q →
        ∃ (a₁ b₁ a₂ b₂ : TaxicabPlane) (L₁ L₂ : Set TaxicabPlane),
          ParallelGuideLines L₁ L₀ ∧ ParallelGuideLines L₂ L₀ ∧ Disjoint L₁ L₂ ∧
          segment ℝ a₁ b₁ ⊆ L₁ ∧ segment ℝ a₂ b₂ ⊆ L₂ ∧
          cassiniSet p q r ∩ centralRect p q = segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂) := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨heq_seg', heq_sub'⟩ := equidistantSet_inter_centralRect_stdPos hstd
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  have himgER : φ.symm '' (equidistantSet (φ p) (φ q) ∩ centralRect (φ p) (φ q)) =
      equidistantSet p q ∩ centralRect p q := by
    rw [Set.image_inter φ.symm.injective, image_isometryEquiv_equidistantSet,
      image_isometryEquiv_centralRect, φ.symm_apply_apply, φ.symm_apply_apply]
  have himgKR : φ.symm '' (cassiniSet (φ p) (φ q) r ∩ centralRect (φ p) (φ q)) =
      cassiniSet p q r ∩ centralRect p q := by
    rw [Set.image_inter φ.symm.injective, image_isometryEquiv_cassiniSet,
      image_isometryEquiv_centralRect, φ.symm_apply_apply, φ.symm_apply_apply]
  refine ⟨φ.symm '' guideLineNeg 0,
    (isGuideLine_iff.mpr ⟨0, Or.inr rfl⟩).image_isometryEquiv φ.symm,
    by rw [← himgER, heq_seg']; exact Set.image_mono heq_sub',
    fun hgt ↦ cassiniSet_inter_centralRect_eq_empty_of_gt hgt, ?_, ?_⟩
  · intro heq_r
    refine ⟨heq_r ▸ cassiniSet_criticalRadius_inter_centralRect p q,
      φ.symm (pt (-(φ p).snd) (φ p).snd), φ.symm (pt (φ p).snd (-(φ p).snd)),
      by rw [← himgER, heq_seg', image_isometryEquiv_segment],
      by rw [← image_isometryEquiv_segment]; exact Set.image_mono heq_sub'⟩
  · intro hlt; rw [hcrit] at hlt
    obtain ⟨a₁', b₁', a₂', b₂', L₁', L₂', hp1, hp2, hdisj, hs1, hs2, hKR', -⟩ :=
      centralRect_lt_stdPos hstd hr hlt
    refine ⟨φ.symm a₁', φ.symm b₁', φ.symm a₂', φ.symm b₂', φ.symm '' L₁', φ.symm '' L₂',
      hp1.image_isometryEquiv φ.symm, hp2.image_isometryEquiv φ.symm,
      (disjoint_image_iff φ.symm.injective).mpr hdisj,
      by rw [← image_isometryEquiv_segment]; exact Set.image_mono hs1,
      by rw [← image_isometryEquiv_segment]; exact Set.image_mono hs2,
      by rw [← himgKR, hKR', Set.image_union, image_isometryEquiv_segment,
        image_isometryEquiv_segment]⟩

/-- In the central rectangle $R(p, q)$ for $r \ge 0$, $K(p, q; r) \cap R(p, q)$ is either empty,
a single segment along a guide line containing $E(p, q) \cap R(p, q)$, or a pair of segments on
disjoint guide lines parallel to $E(p, q) \cap R(p, q)$. -/
theorem cassiniSet_inter_centralRect_trichotomy (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L₀ : Set TaxicabPlane,
      IsGuideLine L₀ ∧ equidistantSet p q ∩ centralRect p q ⊆ L₀ ∧
      (cassiniSet p q r ∩ centralRect p q = ∅ ∨
        (∃ a b : TaxicabPlane,
          cassiniSet p q r ∩ centralRect p q = equidistantSet p q ∩ centralRect p q ∧
          cassiniSet p q r ∩ centralRect p q = segment ℝ a b ∧ segment ℝ a b ⊆ L₀) ∨
        (∃ (a₁ b₁ a₂ b₂ : TaxicabPlane) (L₁ L₂ : Set TaxicabPlane),
          ParallelGuideLines L₁ L₀ ∧ ParallelGuideLines L₂ L₀ ∧ Disjoint L₁ L₂ ∧
          segment ℝ a₁ b₁ ⊆ L₁ ∧ segment ℝ a₂ b₂ ⊆ L₂ ∧
          cassiniSet p q r ∩ centralRect p q = segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂)) := by
  obtain ⟨L₀, hL₀, hsub, hgt, heq, hlt⟩ := cassiniSet_inter_centralRect p q hr
  refine ⟨L₀, hL₀, hsub, ?_⟩
  rcases lt_trichotomy r (criticalRadius p q) with h | h | h
  · exact Or.inr (Or.inr (hlt h))
  · obtain ⟨hKE, a, b, hseg, hab⟩ := heq h
    exact Or.inr (Or.inl ⟨a, b, hKE, hKE.trans hseg, hab⟩)
  · exact Or.inl (hgt h)

/-- When $p_1 \ne q_1$, $p_2 \ne q_2$, and $0 < r < r^*$, both $E(p, q) \cap R(p, q)$ and the two
parallel components of $K(p, q; r) \cap R(p, q)$ are nondegenerate segments with distinct
endpoints. -/
theorem cassiniSet_inter_centralRect_of_lt_criticalRadius_of_ne {p q : TaxicabPlane}
    (hne1 : p.fst ≠ q.fst) (hne2 : p.snd ≠ q.snd) {r : ℝ} (hr0 : 0 < r)
    (hr : r < criticalRadius p q) :
    ∃ (u v a₁ b₁ a₂ b₂ : TaxicabPlane) (L₀ L₁ L₂ : Set TaxicabPlane),
      IsGuideLine L₀ ∧
      equidistantSet p q ∩ centralRect p q = segment ℝ u v ∧ u ≠ v ∧ segment ℝ u v ⊆ L₀ ∧
      ParallelGuideLines L₁ L₀ ∧ ParallelGuideLines L₂ L₀ ∧ Disjoint L₁ L₂ ∧
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ segment ℝ a₁ b₁ ⊆ L₁ ∧ segment ℝ a₂ b₂ ⊆ L₂ ∧
      cassiniSet p q r ∩ centralRect p q = segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂ := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  obtain ⟨heq_seg', heq_sub'⟩ := equidistantSet_inter_centralRect_stdPos hstd
  have hq' := stdPos_neg_focus hstd
  have hp2_pos : 0 < (φ p).snd := by
    have hprod_pos : 0 < |p.fst - q.fst| * |p.snd - q.snd| :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne1)) (abs_pos.mpr (sub_ne_zero.mpr hne2))
    rw [← abs_coord_sub_mul_isometryEquiv φ p q, hq'] at hprod_pos
    simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add, ← two_mul] at hprod_pos
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hprod_pos
    by_contra hle; push Not at hle; rw [le_antisymm hle hp2] at hprod_pos; linarith
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  rw [hcrit] at hr
  obtain ⟨a₁', b₁', a₂', b₂', L₁', L₂', hp1, hp2', hdisj, hs1, hs2, hKR', hne_seg⟩ :=
    centralRect_lt_stdPos hstd hr0.le hr
  obtain ⟨ha₁b₁', ha₂b₂'⟩ := hne_seg hp2_pos hr0
  have huv_ne' : pt (-(φ p).snd) (φ p).snd ≠ pt (φ p).snd (-(φ p).snd) := fun h ↦ by
    have hs := congr_arg WithLp.snd h; simp only [pt_snd] at hs; linarith
  have himgER : φ.symm '' (equidistantSet (φ p) (φ q) ∩ centralRect (φ p) (φ q)) =
      equidistantSet p q ∩ centralRect p q := by
    rw [Set.image_inter φ.symm.injective, image_isometryEquiv_equidistantSet,
      image_isometryEquiv_centralRect, φ.symm_apply_apply, φ.symm_apply_apply]
  have himgKR : φ.symm '' (cassiniSet (φ p) (φ q) r ∩ centralRect (φ p) (φ q)) =
      cassiniSet p q r ∩ centralRect p q := by
    rw [Set.image_inter φ.symm.injective, image_isometryEquiv_cassiniSet,
      image_isometryEquiv_centralRect, φ.symm_apply_apply, φ.symm_apply_apply]
  refine ⟨φ.symm (pt (-(φ p).snd) (φ p).snd), φ.symm (pt (φ p).snd (-(φ p).snd)),
    φ.symm a₁', φ.symm b₁', φ.symm a₂', φ.symm b₂', φ.symm '' guideLineNeg 0,
    φ.symm '' L₁', φ.symm '' L₂',
    (isGuideLine_iff.mpr ⟨0, Or.inr rfl⟩).image_isometryEquiv φ.symm,
    by rw [← himgER, heq_seg', image_isometryEquiv_segment], φ.symm.injective.ne huv_ne',
    by rw [← image_isometryEquiv_segment]; exact Set.image_mono heq_sub',
    hp1.image_isometryEquiv φ.symm, hp2'.image_isometryEquiv φ.symm,
    (disjoint_image_iff φ.symm.injective).mpr hdisj,
    φ.symm.injective.ne ha₁b₁', φ.symm.injective.ne ha₂b₂',
    by rw [← image_isometryEquiv_segment]; exact Set.image_mono hs1,
    by rw [← image_isometryEquiv_segment]; exact Set.image_mono hs2,
    by rw [← himgKR, hKR', Set.image_union, image_isometryEquiv_segment,
      image_isometryEquiv_segment]⟩

/-! ### Half-strip hyperbola geometry in general position -/

private lemma halfStrip_disjoint_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    Disjoint (guideLinePos (guideComplPos p q) ∪ guideLineNeg (guideComplPos p q))
        (interior (halfStripTop p q)) ∧
      Disjoint (guideLinePos (guideComplPos p q) ∪ guideLineNeg (guideComplPos p q))
        (interior (halfStripRight p q)) ∧
      Disjoint (guideLinePos (guideComplNeg p q) ∪ guideLineNeg (guideComplNeg p q))
        (interior (halfStripBottom p q)) ∧
      Disjoint (guideLinePos (guideComplNeg p q) ∪ guideLineNeg (guideComplNeg p q))
        (interior (halfStripLeft p q)) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hq := stdPos_neg_focus hstd
  refine ⟨Set.disjoint_left.mpr fun x hgl hx ↦ ?_, Set.disjoint_left.mpr fun x hgl hx ↦ ?_,
    Set.disjoint_left.mpr fun x hgl hx ↦ ?_, Set.disjoint_left.mpr fun x hgl hx ↦ ?_⟩
  · rw [guideLinePos_guideComplPos, guideLineNeg_guideComplPos] at hgl
    rw [interior_halfStripTop, Set.mem_ofPred_eq, hmin1, hmax1, hmax2] at hx
    rcases hgl with hp | hn
    · rw [mem_guideLinePos_iff] at hp; linarith [hx.1.2, hx.2]
    · rw [hq, mem_guideLineNeg_iff] at hn; simp only [WithLp.neg_fst, WithLp.neg_snd] at hn
      linarith [hx.1.1, hx.2]
  · rw [guideLinePos_guideComplPos, guideLineNeg_guideComplPos] at hgl
    rw [interior_halfStripRight, Set.mem_ofPred_eq, hmax1, hmin2, hmax2] at hx
    rcases hgl with hp | hn
    · rw [mem_guideLinePos_iff] at hp; linarith [hx.1, hx.2.2]
    · rw [hq, mem_guideLineNeg_iff] at hn; simp only [WithLp.neg_fst, WithLp.neg_snd] at hn
      linarith [hx.1, hx.2.1]
  · rw [guideLinePos_guideComplNeg, guideLineNeg_guideComplNeg] at hgl
    rw [interior_halfStripBottom, Set.mem_ofPred_eq, hmin1, hmax1, hmin2] at hx
    rcases hgl with hp | hn
    · rw [hq, mem_guideLinePos_iff] at hp; simp only [WithLp.neg_fst, WithLp.neg_snd] at hp
      linarith [hx.1.1, hx.2]
    · rw [mem_guideLineNeg_iff] at hn; linarith [hx.1.2, hx.2]
  · rw [guideLinePos_guideComplNeg, guideLineNeg_guideComplNeg] at hgl
    rw [interior_halfStripLeft, Set.mem_ofPred_eq, hmin1, hmin2, hmax2] at hx
    rcases hgl with hp | hn
    · rw [hq, mem_guideLinePos_iff] at hp; simp only [WithLp.neg_fst, WithLp.neg_snd] at hp
      linarith [hx.1, hx.2.1]
    · rw [mem_guideLineNeg_iff] at hn; linarith [hx.1, hx.2.2]

private lemma halfStrip_not_disjoint_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    (0 < p.fst → ¬ Disjoint (guideLinePos (guideComplNeg p q) ∪ guideLineNeg (guideComplNeg p q))
        (interior (halfStripTop p q))) ∧
      (0 < p.fst → ¬ Disjoint (guideLinePos (guideComplPos p q) ∪ guideLineNeg (guideComplPos p q))
        (interior (halfStripBottom p q))) ∧
      (0 < p.snd → ¬ Disjoint (guideLinePos (guideComplNeg p q) ∪ guideLineNeg (guideComplNeg p q))
        (interior (halfStripRight p q))) ∧
      (0 < p.snd → ¬ Disjoint (guideLinePos (guideComplPos p q) ∪ guideLineNeg (guideComplPos p q))
        (interior (halfStripLeft p q))) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hq := stdPos_neg_focus hstd
  refine ⟨fun hp1 ↦ Set.not_disjoint_iff.mpr ⟨pt 0 (p.fst + p.snd), ?_, ?_⟩,
    fun hp1 ↦ Set.not_disjoint_iff.mpr ⟨pt 0 (-(p.fst + p.snd)), ?_, ?_⟩,
    fun hp2' ↦ Set.not_disjoint_iff.mpr ⟨pt (p.fst + p.snd) 0, ?_, ?_⟩,
    fun hp2' ↦ Set.not_disjoint_iff.mpr ⟨pt (-(p.fst + p.snd)) 0, ?_, ?_⟩⟩
  · exact Or.inr (by rw [guideLineNeg_guideComplNeg, mem_guideLineNeg_iff]; simp)
  · rw [interior_halfStripTop, Set.mem_ofPred_eq, hmin1, hmax1, hmax2]
    simp only [pt_fst, pt_snd, Set.mem_Ioo]; exact ⟨⟨by linarith, hp1⟩, by linarith⟩
  · refine Or.inr ?_; rw [guideLineNeg_guideComplPos, hq, mem_guideLineNeg_iff]
    simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd]; ring
  · rw [interior_halfStripBottom, Set.mem_ofPred_eq, hmin1, hmax1, hmin2]
    simp only [pt_fst, pt_snd, Set.mem_Ioo]; exact ⟨⟨by linarith, hp1⟩, by linarith⟩
  · exact Or.inr (by rw [guideLineNeg_guideComplNeg, mem_guideLineNeg_iff]; simp)
  · rw [interior_halfStripRight, Set.mem_ofPred_eq, hmax1, hmin2, hmax2]
    simp only [pt_fst, pt_snd, Set.mem_Ioo]; exact ⟨by linarith, ⟨by linarith, hp2'⟩⟩
  · refine Or.inr ?_; rw [guideLineNeg_guideComplPos, hq, mem_guideLineNeg_iff]
    simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd]; ring
  · rw [interior_halfStripLeft, Set.mem_ofPred_eq, hmin1, hmin2, hmax2]
    simp only [pt_fst, pt_snd, Set.mem_Ioo]; exact ⟨by linarith, ⟨by linarith, hp2'⟩⟩

private lemma image_isometryEquiv_guideLines_union (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (g : TaxicabPlane) :
    φ '' (guideLinePos g ∪ guideLineNeg g) = guideLinePos (φ g) ∪ guideLineNeg (φ g) := by
  rw [Set.image_union]; rcases image_isometryEquiv_guideLines φ with h | h
  · rw [(h g).1, (h g).2]
  · rw [(h g).1, (h g).2, Set.union_comm]

/-- For every half-strip $S$ determined by $p$ and $q$ and every guide complement
$g \in \{g^+(p, q), g^-(p, q)\}$ whose defining guide lines avoid the interior of $S$, the
intersection $K(p, q; r) \cap S$ equals $\mathcal{H}(g; r) \cap S$. -/
theorem cassiniSet_inter_halfStrip_eq_of_disjoint {p q : TaxicabPlane} (r : ℝ)
    {S : Set TaxicabPlane} (hS : S ∈ halfStrips p q) {g : TaxicabPlane}
    (hg : g ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane))
    (hdisj : Disjoint (guideLinePos g ∪ guideLineNeg g) (interior S)) :
    cassiniSet p q r ∩ S = guideHyperbolaPair g r ∩ S := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hnotT, hnotB, hnotR, hnotL⟩ := halfStrip_not_disjoint_stdPos hstd
  have hq' := stdPos_neg_focus hstd
  have hS' : φ '' S ∈ halfStrips (φ p) (φ q) := image_isometryEquiv_mem_halfStrips hS φ
  have hg' : φ g = guideComplPos (φ p) (φ q) ∨ φ g = guideComplNeg (φ p) (φ q) := by
    have hm : φ g ∈
        ({guideComplPos (φ p) (φ q), guideComplNeg (φ p) (φ q)} : Set TaxicabPlane) := by
      rw [← image_isometryEquiv_guideCompls]; exact Set.mem_image_of_mem φ hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have hdisj' : Disjoint (guideLinePos (φ g) ∪ guideLineNeg (φ g)) (interior (φ '' S)) := by
    rw [← image_isometryEquiv_guideLines_union, ← image_isometryEquiv_interior]
    exact (disjoint_image_iff φ.injective).mpr hdisj
  suffices hstd_eq : cassiniSet (φ p) (φ q) r ∩ φ '' S = guideHyperbolaPair (φ g) r ∩ φ '' S by
    have himg := congr_arg (Set.image φ.symm) hstd_eq
    rw [Set.image_inter φ.symm.injective, Set.image_inter φ.symm.injective,
      image_isometryEquiv_cassiniSet, image_isometryEquiv_guideHyperbolaPair,
      φ.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply, symm_image_image_iso] at himg
    exact himg
  rcases mem_halfStrips_iff.mp hS' with h | h | h | h <;> rw [h] at hdisj' ⊢
  · rcases hg' with hg_pos | hg_neg
    · rw [hg_pos]; exact cassiniSet_inter_halfStripTop_eq hstd r
    · rw [hg_neg] at hdisj' ⊢
      by_cases hp1 : 0 < (φ p).fst
      · exact (hnotT hp1 hdisj').elim
      · have hgeq : guideComplNeg (φ p) (φ q) = guideComplPos (φ p) (φ q) := by
          rw [hq', guideComplNeg_neg, guideComplPos_neg, show (φ p).fst = 0 by linarith,
            show (φ p).snd = 0 by linarith]; simp
        rw [hgeq]; exact cassiniSet_inter_halfStripTop_eq hstd r
  · rcases hg' with hg_pos | hg_neg
    · rw [hg_pos] at hdisj' ⊢
      by_cases hp2' : 0 < (φ p).snd
      · exact (hnotL hp2' hdisj').elim
      · have hp20 : (φ p).snd = 0 := le_antisymm (not_lt.mp hp2') hp2
        rw [cassiniSet_inter_halfStripLeft_eq hstd r]; ext x; refine and_congr_left fun hx ↦ ?_
        obtain ⟨_, ⟨hx2l, hx2u⟩⟩ := mem_halfStripLeft_iff.mp hx
        rw [hmin2, hp20, neg_zero] at hx2l; rw [hmax2, hp20] at hx2u
        rw [hq', guideComplPos_neg, guideComplNeg_neg, mem_guideHyperbolaPair_iff_abs,
          mem_guideHyperbolaPair_iff_abs, hp20, le_antisymm hx2u hx2l]; simp
    · rw [hg_neg]; exact cassiniSet_inter_halfStripLeft_eq hstd r
  · rcases hg' with hg_pos | hg_neg
    · rw [hg_pos]; exact cassiniSet_inter_halfStripRight_eq hstd r
    · rw [hg_neg] at hdisj' ⊢
      by_cases hp2' : 0 < (φ p).snd
      · exact (hnotR hp2' hdisj').elim
      · have hp20 : (φ p).snd = 0 := le_antisymm (not_lt.mp hp2') hp2
        rw [cassiniSet_inter_halfStripRight_eq hstd r]; ext x; refine and_congr_left fun hx ↦ ?_
        obtain ⟨_, ⟨hx2l, hx2u⟩⟩ := mem_halfStripRight_iff.mp hx
        rw [hmin2, hp20, neg_zero] at hx2l; rw [hmax2, hp20] at hx2u
        rw [hq', guideComplPos_neg, guideComplNeg_neg, mem_guideHyperbolaPair_iff_abs,
          mem_guideHyperbolaPair_iff_abs, hp20, le_antisymm hx2u hx2l]; simp
  · rcases hg' with hg_pos | hg_neg
    · rw [hg_pos] at hdisj' ⊢
      by_cases hp1 : 0 < (φ p).fst
      · exact (hnotB hp1 hdisj').elim
      · have hgeq : guideComplPos (φ p) (φ q) = guideComplNeg (φ p) (φ q) := by
          rw [hq', guideComplPos_neg, guideComplNeg_neg, show (φ p).fst = 0 by linarith,
            show (φ p).snd = 0 by linarith]; simp
        rw [hgeq]; exact cassiniSet_inter_halfStripBottom_eq hstd r
    · rw [hg_neg]; exact cassiniSet_inter_halfStripBottom_eq hstd r

/-- For every half-strip $S$ determined by $p$ and $q$, there exists a guide complement
$g \in \{g^+(p, q), g^-(p, q)\}$ whose defining guide lines avoid the interior of $S$ and such
that $K(p, q; r) \cap S = \mathcal{H}(g; r) \cap S$. -/
theorem cassiniSet_inter_halfStrip (p q : TaxicabPlane) (r : ℝ) {S : Set TaxicabPlane}
    (hS : S ∈ halfStrips p q) :
    ∃ g ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane),
      Disjoint (guideLinePos g ∪ guideLineNeg g) (interior S) ∧
        cassiniSet p q r ∩ S = guideHyperbolaPair g r ∩ S := by
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hdT, hdR, hdB, hdL⟩ := halfStrip_disjoint_stdPos hstd
  have hS' : φ '' S ∈ halfStrips (φ p) (φ q) := image_isometryEquiv_mem_halfStrips hS φ
  have hex' : ∃ g' ∈ ({guideComplPos (φ p) (φ q), guideComplNeg (φ p) (φ q)} : Set TaxicabPlane),
      Disjoint (guideLinePos g' ∪ guideLineNeg g') (interior (φ '' S)) := by
    rcases mem_halfStrips_iff.mp hS' with h | h | h | h <;> rw [h]
    · exact ⟨guideComplPos (φ p) (φ q), Or.inl rfl, hdT⟩
    · exact ⟨guideComplNeg (φ p) (φ q), Or.inr rfl, hdL⟩
    · exact ⟨guideComplPos (φ p) (φ q), Or.inl rfl, hdR⟩
    · exact ⟨guideComplNeg (φ p) (φ q), Or.inr rfl, hdB⟩
  obtain ⟨g', hg', hdisj'⟩ := hex'
  have hg : φ.symm g' ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane) := by
    have himg := image_isometryEquiv_guideCompls φ.symm (φ p) (φ q)
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at himg
    rw [← himg]; exact Set.mem_image_of_mem φ.symm hg'
  have hdisj : Disjoint (guideLinePos (φ.symm g') ∪ guideLineNeg (φ.symm g')) (interior S) := by
    have himg : φ.symm '' interior (φ '' S) = interior S := by
      rw [image_isometryEquiv_interior, symm_image_image_iso]
    rw [← image_isometryEquiv_guideLines_union φ.symm g', ← himg]
    exact (disjoint_image_iff φ.symm.injective).mpr hdisj'
  exact ⟨φ.symm g', hg, hdisj, cassiniSet_inter_halfStrip_eq_of_disjoint r hS hg hdisj⟩

/-- Whenever a half-strip $S$ determined by $p$ and $q$ has nonempty interior, there is a unique
guide complement $g \in \{g^+(p, q), g^-(p, q)\}$ whose defining guide lines avoid the interior
of $S$. -/
theorem existsUnique_guideCompl_disjoint_interior_halfStrip {p q : TaxicabPlane}
    {S : Set TaxicabPlane} (hS : S ∈ halfStrips p q) (hne : (interior S).Nonempty) :
    ∃! g : TaxicabPlane,
      g ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane) ∧
        Disjoint (guideLinePos g ∪ guideLineNeg g) (interior S) := by
  obtain ⟨g, hg, hdisj, -⟩ := cassiniSet_inter_halfStrip p q 0 hS
  refine ⟨g, ⟨hg, hdisj⟩, fun g₂ ⟨hg₂, hdisj₂⟩ ↦ ?_⟩
  obtain ⟨φ, hstd, -⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨-, -, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hnotT, hnotB, hnotR, hnotL⟩ := halfStrip_not_disjoint_stdPos hstd
  have hS' : φ '' S ∈ halfStrips (φ p) (φ q) := image_isometryEquiv_mem_halfStrips hS φ
  have hne' : (interior (φ '' S)).Nonempty := by
    rw [← image_isometryEquiv_interior]; exact hne.image φ
  have hg' : φ g = guideComplPos (φ p) (φ q) ∨ φ g = guideComplNeg (φ p) (φ q) := by
    have hm : φ g ∈
        ({guideComplPos (φ p) (φ q), guideComplNeg (φ p) (φ q)} : Set TaxicabPlane) := by
      rw [← image_isometryEquiv_guideCompls]; exact Set.mem_image_of_mem φ hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have hg₂' : φ g₂ = guideComplPos (φ p) (φ q) ∨ φ g₂ = guideComplNeg (φ p) (φ q) := by
    have hm : φ g₂ ∈
        ({guideComplPos (φ p) (φ q), guideComplNeg (φ p) (φ q)} : Set TaxicabPlane) := by
      rw [← image_isometryEquiv_guideCompls]; exact Set.mem_image_of_mem φ hg₂
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have hdisj' : Disjoint (guideLinePos (φ g) ∪ guideLineNeg (φ g)) (interior (φ '' S)) := by
    rw [← image_isometryEquiv_guideLines_union, ← image_isometryEquiv_interior]
    exact (disjoint_image_iff φ.injective).mpr hdisj
  have hdisj₂' : Disjoint (guideLinePos (φ g₂) ∪ guideLineNeg (φ g₂)) (interior (φ '' S)) := by
    rw [← image_isometryEquiv_guideLines_union, ← image_isometryEquiv_interior]
    exact (disjoint_image_iff φ.injective).mpr hdisj₂
  refine φ.injective ?_
  rcases mem_halfStrips_iff.mp hS' with h | h | h | h <;> rw [h] at hne' hdisj' hdisj₂'
  · obtain ⟨x, hx⟩ := hne'
    rw [interior_halfStripTop, Set.mem_ofPred_eq, hmin1, hmax1] at hx
    have hnot := hnotT (by linarith [hx.1.1, hx.1.2])
    rcases hg' with h1 | h1 <;> [skip; exact (hnot (h1 ▸ hdisj')).elim]
    rcases hg₂' with h2 | h2 <;> [exact h2.trans h1.symm; exact (hnot (h2 ▸ hdisj₂')).elim]
  · obtain ⟨x, hx⟩ := hne'
    rw [interior_halfStripLeft, Set.mem_ofPred_eq, hmin2, hmax2] at hx
    have hnot := hnotL (by linarith [hx.2.1, hx.2.2])
    rcases hg' with h1 | h1 <;> [exact (hnot (h1 ▸ hdisj')).elim; skip]
    rcases hg₂' with h2 | h2 <;> [exact (hnot (h2 ▸ hdisj₂')).elim; exact h2.trans h1.symm]
  · obtain ⟨x, hx⟩ := hne'
    rw [interior_halfStripRight, Set.mem_ofPred_eq, hmin2, hmax2] at hx
    have hnot := hnotR (by linarith [hx.2.1, hx.2.2])
    rcases hg' with h1 | h1 <;> [skip; exact (hnot (h1 ▸ hdisj')).elim]
    rcases hg₂' with h2 | h2 <;> [exact h2.trans h1.symm; exact (hnot (h2 ▸ hdisj₂')).elim]
  · obtain ⟨x, hx⟩ := hne'
    rw [interior_halfStripBottom, Set.mem_ofPred_eq, hmin1, hmax1] at hx
    have hnot := hnotB (by linarith [hx.1.1, hx.1.2])
    rcases hg' with h1 | h1 <;> [exact (hnot (h1 ▸ hdisj')).elim; skip]
    rcases hg₂' with h2 | h2 <;> [exact (hnot (h2 ▸ hdisj₂')).elim; exact h2.trans h1.symm]

/-! ### Shared-boundary coincidence and global union decomposition -/

/-- The family of all nine closed regions determined by the coordinate lines through $p$ and $q$. -/
def nineRegions (p q : TaxicabPlane) : Set (Set TaxicabPlane) :=
  quadrants p q ∪ halfStrips p q ∪ {centralRect p q}

theorem nineRegions_def (p q : TaxicabPlane) :
    nineRegions p q = quadrants p q ∪ halfStrips p q ∪ {centralRect p q} := by rfl

@[simp, grind =] theorem mem_nineRegions_iff {p q : TaxicabPlane} {M : Set TaxicabPlane} :
    M ∈ nineRegions p q ↔
      (M ∈ quadrants p q ∨ M ∈ halfStrips p q) ∨ M = centralRect p q := by rfl

/-- For any two regions $M_1, M_2$, the restrictions $K(p, q; r) \cap M_1$ and
$K(p, q; r) \cap M_2$ agree on the shared interface $M_1 \cap M_2$. -/
theorem cassiniSet_inter_region_inter_eq (p q : TaxicabPlane) (r : ℝ)
    (M₁ M₂ : Set TaxicabPlane) :
    (cassiniSet p q r ∩ M₁) ∩ M₂ = (cassiniSet p q r ∩ M₂) ∩ M₁ := by
  ext x; simp only [Set.mem_inter_iff]; tauto

/-- On the shared boundary $M \cap S$ between any region $M$ and a half-strip $S$, the hyperbolic
arc $\mathcal{H}(g; r) \cap S$ coincides with the regional piece $K(p, q; r) \cap M$. -/
theorem guideHyperbolaPair_inter_region_inter_halfStrip {p q : TaxicabPlane} (r : ℝ)
    (M : Set TaxicabPlane) {S : Set TaxicabPlane} (hS : S ∈ halfStrips p q)
    {g : TaxicabPlane} (hg : g ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane))
    (hdisj : Disjoint (guideLinePos g ∪ guideLineNeg g) (interior S)) :
    (guideHyperbolaPair g r ∩ S) ∩ M = (cassiniSet p q r ∩ M) ∩ S := by
  rw [← cassiniSet_inter_halfStrip_eq_of_disjoint r hS hg hdisj, cassiniSet_inter_region_inter_eq]

/-- The union of the restrictions of $K(p, q; r)$ to the four quadrants, four half-strips, and
central rectangle recovers the entire Cassini set $K(p, q; r)$. -/
theorem iUnion_cassiniSet_inter_regions (p q : TaxicabPlane) (r : ℝ) :
    (⋃ Q ∈ quadrants p q, cassiniSet p q r ∩ Q) ∪
        (⋃ S ∈ halfStrips p q, cassiniSet p q r ∩ S) ∪
        (cassiniSet p q r ∩ centralRect p q) = cassiniSet p q r := by
  ext x
  have hcov : x ∈ (⋃ Q ∈ quadrants p q, Q) ∪ (⋃ S ∈ halfStrips p q, S) ∪ centralRect p q := by
    rw [iUnion_quadrants_union_halfStrips_union_centralRect]; trivial
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff] at hcov ⊢
  refine ⟨?_, fun hxK ↦ ?_⟩
  · rintro (((⟨Q, _, hxK, _⟩ | ⟨S, _, hxK, _⟩) | ⟨hxK, _⟩)) <;> exact hxK
  · rcases hcov with ((⟨Q, hQ, hxQ⟩ | ⟨S, hS, hxS⟩) | hxR)
    · exact Or.inl (Or.inl ⟨Q, hQ, hxK, hxQ⟩)
    · exact Or.inl (Or.inr ⟨S, hS, hxK, hxS⟩)
    · exact Or.inr ⟨hxK, hxR⟩

/-- The union of $K(p, q; r) \cap M$ over all $M \in \mathrm{nineRegions}(p, q)$ equals
$K(p, q; r)$. -/
theorem iUnion_nineRegions_cassiniSet (p q : TaxicabPlane) (r : ℝ) :
    (⋃ M ∈ nineRegions p q, cassiniSet p q r ∩ M) = cassiniSet p q r := by
  ext x; rw [← Set.ext_iff.mp (iUnion_cassiniSet_inter_regions p q r) x]
  simp only [Set.mem_iUnion, mem_nineRegions_iff, Set.mem_union, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, ((hQ | hS) | rfl), hxK, hxM⟩
    · exact Or.inl (Or.inl ⟨M, hQ, hxK, hxM⟩)
    · exact Or.inl (Or.inr ⟨M, hS, hxK, hxM⟩)
    · exact Or.inr ⟨hxK, hxM⟩
  · rintro (((⟨Q, hQ, hxK, hxQ⟩ | ⟨S, hS, hxK, hxS⟩) | ⟨hxK, hxR⟩))
    · exact ⟨Q, Or.inl (Or.inl hQ), hxK, hxQ⟩
    · exact ⟨S, Or.inl (Or.inr hS), hxK, hxS⟩
    · exact ⟨centralRect p q, Or.inr rfl, hxK, hxR⟩

end Papers.arxiv_2403_05734
