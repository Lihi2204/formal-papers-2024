module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_15772.Union

/-!
# Two-Line Euclidean Subspace Geometry for Separated-Union Counterexamples

This module develops the Euclidean subspace carrier
`Papers.arxiv_2406_15772.TwoLineSpace = {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0 ∨ p 1 = 1 / 2}`
and its horizontal-segment metric geometry, proved under standard Lean axioms. It supports
`Papers/arxiv_2406_15772/ErrataTailSet.lean` and `Papers/arxiv_2406_15772/ErrataUnion.lean` in
constructing genuine-carrier counterexamples to the unattained-supremum claims in Section 5 of
Badra and Singh, *Center and radius of a subset of metric space* (`arXiv:2406.15772v1`).

## Main declarations

- `Papers.arxiv_2406_15772.TwoLineSpace`, `Papers.arxiv_2406_15772.twoLinePt`,
  `Papers.arxiv_2406_15772.twoLinePt_def`, `Papers.arxiv_2406_15772.twoLinePt_coe`,
  `Papers.arxiv_2406_15772.twoLinePt_fst`, `Papers.arxiv_2406_15772.twoLinePt_snd`,
  `Papers.arxiv_2406_15772.twoLinePt_inj`: carrier, point constructor, and `@[simp]` coordinate
  and injectivity API on the two parallel lines `y = 0` and `y = 1 / 2` in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2406_15772.twoLinePt_dist_same_y`,
  `Papers.arxiv_2406_15772.twoLinePt_dist_diff_y`,
  `Papers.arxiv_2406_15772.twoLine_coord_le_dist`,
  `Papers.arxiv_2406_15772.twoLine_dist_diff_ge_half`: distance formulas and lower bounds on
  `TwoLineSpace`.
- `Papers.arxiv_2406_15772.twoLine_isClosed_horizontal_Icc`,
  `Papers.arxiv_2406_15772.twoLine_frontier_horizontal_Icc`,
  `Papers.arxiv_2406_15772.twoLine_center_radius_horizontal_Icc`: closedness, frontiers, centers,
  and radii of horizontal closed segments on `TwoLineSpace`.
- `Papers.arxiv_2406_15772.twoLine_disjoint_closure_bottom_top`,
  `Papers.arxiv_2406_15772.twoLine_sep_bottom_top`: closure disjointness and separation for
  subsets supported on `y = 0` versus `y = 1 / 2`.

## Source correspondence

- Supporting Euclidean subspace geometry for the Section 5 separated-union analysis of
  `arXiv:2406.15772v1` (Theorem 5.3, `\label{4.2}`(i)–(ii), and Theorem 5.6(ii), `\label{4.3}`(ii)).

## Formalization Notes

Provides the ambient metric carrier for items 2 and 3 of `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

section TwoLineGeometry

/-- Two parallel horizontal lines in `ℝ²`,
`{p : EuclideanSpace ℝ (Fin 2) // p 1 = 0 ∨ p 1 = 1 / 2}`, equipped with the induced Euclidean
subspace metric. -/
abbrev TwoLineSpace : Type := {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0 ∨ p 1 = 1 / 2}

/-- Point constructor on `TwoLineSpace` at coordinates `(x, y)` where `y = 0 ∨ y = 1 / 2`. -/
noncomputable def twoLinePt (x y : ℝ) (hy : y = 0 ∨ y = 1 / 2) : TwoLineSpace :=
  ⟨!₂[x, y], by simpa using hy⟩

/-- Definitional unfolding of `twoLinePt`. -/
theorem twoLinePt_def (x y : ℝ) (hy : y = 0 ∨ y = 1 / 2) :
    twoLinePt x y hy = ⟨!₂[x, y], by simpa using hy⟩ := by
  rfl

/-- Underlying `EuclideanSpace ℝ (Fin 2)` vector of `twoLinePt`. -/
@[simp]
theorem twoLinePt_coe (x y : ℝ) (hy : y = 0 ∨ y = 1 / 2) :
    (twoLinePt x y hy).1 = !₂[x, y] := by
  rfl

/-- First Euclidean coordinate of `twoLinePt`. -/
theorem twoLinePt_fst (x y : ℝ) (hy : y = 0 ∨ y = 1 / 2) :
    (twoLinePt x y hy).1 0 = x := by
  simp

/-- Second Euclidean coordinate of `twoLinePt`. -/
theorem twoLinePt_snd (x y : ℝ) (hy : y = 0 ∨ y = 1 / 2) :
    (twoLinePt x y hy).1 1 = y := by
  simp

/-- Injectivity of `twoLinePt` in both real coordinates. -/
@[simp]
theorem twoLinePt_inj {x₁ y₁ x₂ y₂ : ℝ} {hy₁ : y₁ = 0 ∨ y₁ = 1 / 2}
    {hy₂ : y₂ = 0 ∨ y₂ = 1 / 2} :
    twoLinePt x₁ y₁ hy₁ = twoLinePt x₂ y₂ hy₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have h0 := congr_arg (fun p : TwoLineSpace ↦ p.1 0) h
    have h1 := congr_arg (fun p : TwoLineSpace ↦ p.1 1) h
    simp only [twoLinePt] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Extensionality helper identifying any `p : TwoLineSpace` with `twoLinePt` from its two
coordinates. -/
theorem eq_twoLinePt_of_coords {p : TwoLineSpace} {x y : ℝ} (hx : p.1 0 = x) (hy_eq : p.1 1 = y)
    (hy : y = 0 ∨ y = 1 / 2) : p = twoLinePt x y hy := by
  ext i
  fin_cases i
  · simp [twoLinePt, hx]
  · simp [twoLinePt, hy_eq]

/-- Distance between two points on the same horizontal line `y` in `TwoLineSpace`. -/
theorem twoLinePt_dist_same_y (x₁ x₂ y : ℝ) (hy : y = 0 ∨ y = 1 / 2) :
    dist (twoLinePt x₁ y hy) (twoLinePt x₂ y hy) = |x₁ - x₂| := by
  rw [Subtype.dist_eq, twoLinePt_coe, twoLinePt_coe, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Distance between two points on distinct horizontal lines `y₁ ≠ y₂` in `TwoLineSpace`. -/
theorem twoLinePt_dist_diff_y (x₁ x₂ y₁ y₂ : ℝ) (hy₁ : y₁ = 0 ∨ y₁ = 1 / 2)
    (hy₂ : y₂ = 0 ∨ y₂ = 1 / 2) (hne : y₁ ≠ y₂) :
    dist (twoLinePt x₁ y₁ hy₁) (twoLinePt x₂ y₂ hy₂) = Real.sqrt ((x₁ - x₂) ^ 2 + 1 / 4) := by
  rw [Subtype.dist_eq, twoLinePt_coe, twoLinePt_coe, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hy_sq : (y₁ - y₂) ^ 2 = 1 / 4 := by
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
    · exact False.elim (hne rfl)
    · norm_num
    · norm_num
    · exact False.elim (hne rfl)
  simp [Real.dist_eq, sq_abs, hy_sq]

/-- Horizontal coordinate difference is bounded above by the Euclidean distance in
`TwoLineSpace`. -/
theorem twoLine_coord_le_dist (p q : TwoLineSpace) : |p.1 0 - q.1 0| ≤ dist p q := by
  have h1 : (p.1 0 - q.1 0) ^ 2 ≤ (dist (p.1 0) (q.1 0)) ^ 2 + (dist (p.1 1) (q.1 1)) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
    linarith [sq_nonneg (dist (p.1 1) (q.1 1))]
  change |p.1 0 - q.1 0| ≤ dist p.1 q.1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

/-- Any two points on distinct lines in `TwoLineSpace` are at distance at least `1 / 2`. -/
theorem twoLine_dist_diff_ge_half (p q : TwoLineSpace) (hne : p.1 1 ≠ q.1 1) :
    (1 / 2 : ℝ) ≤ dist p q := by
  have h1 : (p.1 1 - q.1 1) ^ 2 = 1 / 4 := by
    rcases p.2 with hp | hp <;> rcases q.2 with hq | hq <;>
      rw [hp, hq] at hne ⊢
    · exact False.elim (hne rfl)
    · norm_num
    · norm_num
    · exact False.elim (hne rfl)
  have hle : (1 / 4 : ℝ) ≤ (dist (p.1 0) (q.1 0)) ^ 2 + (dist (p.1 1) (q.1 1)) ^ 2 := by
    rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h1]
    linarith [sq_nonneg (p.1 0 - q.1 0)]
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change (1 / 2 : ℝ) ≤ dist p.1 q.1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  calc
    (1 / 2 : ℝ) = Real.sqrt (1 / 4) := hhalf
    _ ≤ Real.sqrt ((dist (p.1 0) (q.1 0)) ^ 2 + (dist (p.1 1) (q.1 1)) ^ 2) :=
      Real.sqrt_le_sqrt hle

/-- Every horizontal closed interval `[a, b] × {y}` is closed in `TwoLineSpace`. -/
theorem twoLine_isClosed_horizontal_Icc (a b y : ℝ) :
    IsClosed {p : TwoLineSpace | p.1 1 = y ∧ p.1 0 ∈ Icc a b} := by
  have hcont0 : Continuous (fun p : TwoLineSpace ↦ p.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  have hcont1 : Continuous (fun p : TwoLineSpace ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  exact (isClosed_eq hcont1 continuous_const).inter (isClosed_Icc.preimage hcont0)

/-- Frontier of a horizontal closed interval `[a, b] × {y}` (`a < b`) in `TwoLineSpace`. -/
theorem twoLine_frontier_horizontal_Icc {a b y : ℝ} (hab : a < b)
    (hy : y = 0 ∨ y = 1 / 2) :
    frontier {p : TwoLineSpace | p.1 1 = y ∧ p.1 0 ∈ Icc a b} =
      {twoLinePt a y hy, twoLinePt b y hy} := by
  let S : Set TwoLineSpace := {p | p.1 1 = y ∧ p.1 0 ∈ Icc a b}
  have hclosed : IsClosed S := twoLine_isClosed_horizontal_Icc a b y
  have hfr_sub : frontier S ⊆ {twoLinePt a y hy, twoLinePt b y hy} := by
    intro p ⟨hp_cl, hp_nint⟩
    have hpS : p ∈ S := hclosed.closure_subset_iff.mpr subset_rfl hp_cl
    by_cases hpa : p.1 0 = a
    · exact Or.inl (eq_twoLinePt_of_coords hpa hpS.1 hy)
    · by_cases hpb : p.1 0 = b
      · exact Or.inr (eq_twoLinePt_of_coords hpb hpS.1 hy)
      · exfalso
        apply hp_nint
        let δ : ℝ := min (1 / 4 : ℝ) (min (p.1 0 - a) (b - p.1 0))
        have hδ_pos : 0 < δ :=
          lt_min (by norm_num) (lt_min (sub_pos.mpr (lt_of_le_of_ne hpS.2.1 (Ne.symm hpa)))
            (sub_pos.mpr (lt_of_le_of_ne hpS.2.2 hpb)))
        refine mem_interior.mpr ⟨Metric.ball p δ, fun q hq ↦ ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hδ_pos⟩
        rw [Metric.mem_ball, dist_comm] at hq
        have hqy : q.1 1 = y := by
          by_contra hne
          have hge := twoLine_dist_diff_ge_half p q (Ne.symm (hpS.1 ▸ hne))
          linarith [hq.trans_le (min_le_left _ _)]
        have hq0_abs : |p.1 0 - q.1 0| < min (p.1 0 - a) (b - p.1 0) :=
          (twoLine_coord_le_dist p q).trans_lt (hq.trans_le (min_le_right _ _))
        have h1 : p.1 0 - q.1 0 ≤ |p.1 0 - q.1 0| := le_abs_self _
        have h2 : q.1 0 - p.1 0 ≤ |p.1 0 - q.1 0| := by rw [abs_sub_comm]; exact le_abs_self _
        exact ⟨hqy, by linarith [min_le_left (p.1 0 - a) (b - p.1 0)],
          by linarith [min_le_right (p.1 0 - a) (b - p.1 0)]⟩
  have hsub_fr : {twoLinePt a y hy, twoLinePt b y hy} ⊆ frontier S := by
    rintro p (rfl | rfl)
    · refine ⟨subset_closure ⟨twoLinePt_snd a y hy, left_mem_Icc.mpr hab.le⟩, fun hint ↦ ?_⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (twoLinePt a y hy) hint
      let q := twoLinePt (a - r / 2) y hy
      have hqd : dist q (twoLinePt a y hy) < r := by
        rw [twoLinePt_dist_same_y, show a - r / 2 - a = -(r / 2) by ring, abs_neg,
          abs_of_pos (half_pos hr_pos)]
        exact half_lt_self hr_pos
      have hqS := interior_subset (hr_sub hqd)
      have hq0 : a ≤ q.1 0 := hqS.2.1
      rw [twoLinePt_fst] at hq0
      linarith
    · refine ⟨subset_closure ⟨twoLinePt_snd b y hy, right_mem_Icc.mpr hab.le⟩, fun hint ↦ ?_⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (twoLinePt b y hy) hint
      let q := twoLinePt (b + r / 2) y hy
      have hqd : dist q (twoLinePt b y hy) < r := by
        rw [twoLinePt_dist_same_y, show b + r / 2 - b = r / 2 by ring,
          abs_of_pos (half_pos hr_pos)]
        exact half_lt_self hr_pos
      have hqS := interior_subset (hr_sub hqd)
      have hq0 : q.1 0 ≤ b := hqS.2.2
      rw [twoLinePt_fst] at hq0
      linarith
  exact subset_antisymm hfr_sub hsub_fr

private lemma twoLine_infEDist_horizontal_Icc {a b y : ℝ} (hab : a < b)
    (hy : y = 0 ∨ y = 1 / 2) {p : TwoLineSpace} (hp1 : p.1 1 = y) (hp0 : p.1 0 ∈ Icc a b) :
    infEDist p (frontier {q : TwoLineSpace | q.1 1 = y ∧ q.1 0 ∈ Icc a b}) =
      ENNReal.ofReal (min (p.1 0 - a) (b - p.1 0)) := by
  have hp_eq : p = twoLinePt (p.1 0) y hy := eq_twoLinePt_of_coords rfl hp1 hy
  rw [twoLine_frontier_horizontal_Icc hab hy, Set.insert_eq, infEDist_union, infEDist_singleton,
    infEDist_singleton, hp_eq, edist_dist, edist_dist, twoLinePt_dist_same_y,
    twoLinePt_dist_same_y, twoLinePt_fst,
    abs_of_nonneg (sub_nonneg.mpr hp0.1), abs_of_nonpos (sub_nonpos.mpr hp0.2), neg_sub,
    ENNReal.ofReal_min]

/-- Nonclopenness, center, and radius of a horizontal segment `[a, b] × {y}` (`a < b`) in
`TwoLineSpace`. -/
theorem twoLine_center_radius_horizontal_Icc {a b y : ℝ} (hab : a < b)
    (hy : y = 0 ∨ y = 1 / 2) :
    let S : Set TwoLineSpace := {p | p.1 1 = y ∧ p.1 0 ∈ Icc a b}
    ¬ IsClopen S ∧
      subsetCenter S = {twoLinePt ((a + b) / 2) y hy} ∧
      subsetRadius S = ENNReal.ofReal ((b - a) / 2) := by
  intro S
  have hfr : frontier S = {twoLinePt a y hy, twoLinePt b y hy} :=
    twoLine_frontier_horizontal_Icc hab hy
  have hnclop : ¬ IsClopen S := by
    intro hcl
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    rw [hfr] at hemp
    exact (Set.insert_nonempty (twoLinePt a y hy) _).ne_empty hemp
  let mid := twoLinePt ((a + b) / 2) y hy
  have hmid0 : mid.1 0 = (a + b) / 2 := twoLinePt_fst _ _ _
  have hmid_mem : mid ∈ S := ⟨twoLinePt_snd _ _ _, by linarith, by linarith⟩
  have hmid_dist : infEDist mid (frontier S) = ENNReal.ofReal ((b - a) / 2) := by
    rw [twoLine_infEDist_horizontal_Icc hab hy hmid_mem.1 hmid_mem.2, hmid0]
    congr 1
    rw [show (a + b) / 2 - a = (b - a) / 2 by ring, show b - (a + b) / 2 = (b - a) / 2 by ring,
      min_self]
  have hcent : subsetCenter S = {mid} := by
    ext p
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · intro hp
      by_contra hne
      have hp0_ne : p.1 0 ≠ (a + b) / 2 := fun h0 ↦
        hne (eq_twoLinePt_of_coords h0 hp.1.1 hy)
      have hp_lt : infEDist p (frontier S) < ENNReal.ofReal ((b - a) / 2) := by
        rw [twoLine_infEDist_horizontal_Icc hab hy hp.1.1 hp.1.2]
        refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
        rcases lt_or_gt_of_ne hp0_ne with h1 | h2
        · exact min_lt_of_left_lt (by linarith)
        · exact min_lt_of_right_lt (by linarith)
      exact hp_lt.not_ge (hmid_dist ▸ hp.2 mid hmid_mem)
    · rintro rfl
      refine ⟨hmid_mem, fun q hq ↦ ?_⟩
      rw [hmid_dist, twoLine_infEDist_horizontal_Icc hab hy hq.1 hq.2]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (q.1 0) ((a + b) / 2) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  have hrad : subsetRadius S = ENNReal.ofReal ((b - a) / 2) := by
    have hm : mid ∈ subsetCenter S := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hmid_dist]
  exact ⟨hnclop, hcent, hrad⟩

/-- Subsets supported on `y = 0` and `y = 1 / 2` in `TwoLineSpace` have disjoint closures
(`Disjoint (closure A) (closure B)`). -/
theorem twoLine_disjoint_closure_bottom_top (A B : Set TwoLineSpace)
    (hA : ∀ p ∈ A, p.1 1 = 0) (hB : ∀ p ∈ B, p.1 1 = 1 / 2) :
    Disjoint (closure A) (closure B) := by
  have hA_cl : IsClosed {p : TwoLineSpace | p.1 1 = 0} :=
    isClosed_eq ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val) continuous_const
  have hB_cl : IsClosed {p : TwoLineSpace | p.1 1 = 1 / 2} :=
    isClosed_eq ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val) continuous_const
  rw [disjoint_left]
  intro p hpA hpB
  have hp0 : p.1 1 = 0 := hA_cl.closure_subset_iff.mpr hA hpA
  have hp1 : p.1 1 = 1 / 2 := hB_cl.closure_subset_iff.mpr hB hpB
  linarith

/-- Subsets supported on `y = 0` and `y = 1 / 2` in `TwoLineSpace` are separated. -/
theorem twoLine_sep_bottom_top (A B : Set TwoLineSpace)
    (hA : ∀ p ∈ A, p.1 1 = 0) (hB : ∀ p ∈ B, p.1 1 = 1 / 2) :
    Disjoint (closure A) B ∧ Disjoint A (closure B) := by
  have hd := twoLine_disjoint_closure_bottom_top A B hA hB
  exact ⟨hd.mono_right subset_closure, hd.mono_left subset_closure⟩

end TwoLineGeometry

end Papers.arxiv_2406_15772
