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

public import PaperLib.Geometry.Metric.Hadamard
public import Papers.arxiv_2403_05734.SupportingStructure

/-!
# Characterization and Convexity of Taxicab Cassini Sets

This module formalizes the boundary characterization, guide-complement decompositions, and
geodesic and linear convexity properties of taxicab Cassini sets $K(p, q; r)$ and filled Cassini
sets $L(p, q; r)$ in the taxicab plane $(\mathbb{R}^2, d)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_05734.closure_filledCassiniSet`,
  `Papers.arxiv_2403_05734.cassiniSet_eq_frontier_filledCassiniSet`,
  `Papers.arxiv_2403_05734.frontier_filledCassiniSet_zero`,
  `Papers.arxiv_2403_05734.cassiniSet_zero_ne_frontier_filledCassiniSet`:
  for $r > 0$, $K(p, q; r) = \partial L(p, q; r)$ and $\overline{L(p, q; r)}$ is the closed filled
  Cassini set, together with sharpness at $r = 0$.
* `Papers.arxiv_2403_05734.IsFilledGuideCassiniSet`,
  `Papers.arxiv_2403_05734.filledCassiniSet_eq_union_inter`,
  `Papers.arxiv_2403_05734.filledCassiniSet_eq_inter_union`,
  `Papers.arxiv_2403_05734.cassiniSet_eq_frontier_union_inter`,
  `Papers.arxiv_2403_05734.cassiniSet_eq_frontier_inter_union`:
  characterizations of $L(p, q; r)$ (for $r \ge 0$) and $K(p, q; r)$ (for $r > 0$) as both a union
  of intersections and an intersection of unions of the four filled guide Cassini sets associated
  with the guide complements $g^+(p, q)$ and $g^-(p, q)$.
* `Papers.arxiv_2403_05734.cross_inter_union_eq_union_guideCompl`,
  `Papers.arxiv_2403_05734.cross_union_inter_eq_inter_guideCompl`,
  `Papers.arxiv_2403_05734.filledCassiniSet_subset_cross_inter_union`,
  `Papers.arxiv_2403_05734.cross_union_inter_subset_filledCassiniSet`,
  `Papers.arxiv_2403_05734.exists_strict_subset_cross_inclusions`:
  identities and inclusions for cross-paired unions and intersections of filled guide Cassini sets
  via $L(p, q; r) \cup L(g^+, g^-; r)$ and $L(p, q; r) \cap L(g^+, g^-; r)$, and an explicit
  general-position witness showing both inclusions are strict in general.
* `Papers.arxiv_2403_05734.not_isGeodesicallyConvex_cassiniSet`,
  `Papers.arxiv_2403_05734.not_isGeodesicallyConvex_closedFilledCassiniSet`,
  `Papers.arxiv_2403_05734.not_isGeodesicallyConvex_filledCassiniSet`,
  `Papers.arxiv_2403_05734.not_convex_cassiniSet`,
  `Papers.arxiv_2403_05734.convex_closedFilledCassiniSet_iff`,
  `Papers.arxiv_2403_05734.convex_filledCassiniSet_iff`:
  for $r > 0$, taxicab Cassini sets and filled Cassini sets are never geodesically convex, while
  filled and closed filled Cassini sets are linearly convex if and only if $d(p, q) = 0$.

## Source correspondence

* Section 1 (Introduction, convexity remarks) of `arXiv:2403.05734v1`.
* Section 4 (Lemma 4.1, Theorems B and C, and the two distributive-law corollaries) of
  `arXiv:2403.05734v1`.
-/

public section

namespace Papers.arxiv_2403_05734

/-! ### Geometric-mean characterizations for nonnegative radius -/

/-- For $r \ge 0$, a point $x$ lies in the Cassini set $K(p, q; r)$ if and only if the geometric
mean $\sqrt{d(x, p) \cdot d(x, q)}$ equals $r$. -/
theorem mem_cassiniSet_iff_sqrt_eq {p q : TaxicabPlane} {r : ℝ} (hr : 0 ≤ r) {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ↔ Real.sqrt (dist x p * dist x q) = r := by
  rw [mem_cassiniSet_iff, Real.sqrt_eq_iff_eq_sq (mul_nonneg dist_nonneg dist_nonneg) hr]

/-- For $r \ge 0$, a point $x$ lies in the filled Cassini set $L(p, q; r)$ if and only if the
geometric mean $\sqrt{d(x, p) \cdot d(x, q)}$ is strictly less than $r$. -/
theorem mem_filledCassiniSet_iff_sqrt_lt {p q : TaxicabPlane} {r : ℝ} (hr : 0 ≤ r)
    {x : TaxicabPlane} :
    x ∈ filledCassiniSet p q r ↔ Real.sqrt (dist x p * dist x q) < r := by
  rw [mem_filledCassiniSet_iff, Real.sqrt_lt (mul_nonneg dist_nonneg dist_nonneg) hr]

/-- For $r \ge 0$, a point $x$ lies in the closed filled Cassini set if and only if the geometric
mean $\sqrt{d(x, p) \cdot d(x, q)}$ is at most $r$. -/
theorem mem_closedFilledCassiniSet_iff_sqrt_le {p q : TaxicabPlane} {r : ℝ} (hr : 0 ≤ r)
    {x : TaxicabPlane} :
    x ∈ closedFilledCassiniSet p q r ↔ Real.sqrt (dist x p * dist x q) ≤ r := by
  rw [mem_closedFilledCassiniSet_iff, Real.sqrt_le_left hr]

/-! ### Boundary relationship between Cassini sets and filled Cassini sets -/

private lemma cassiniSet_subset_closure_filledCassiniSet_of_le {p q x : TaxicabPlane} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ cassiniSet p q r) (hle : dist x p ≤ dist x q) :
    x ∈ closure (filledCassiniSet p q r) := by
  rw [mem_cassiniSet_iff] at hx
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdp_pos : 0 < dist x p := by
    rcases (dist_nonneg (x := x) (y := p)).eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_mul] at hx; linarith
    · exact hpos
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * dist x p))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have h1t_nonneg : 0 ≤ 1 - t := by linarith
  have ht_dist_le : t * dist x p ≤ ε / 2 := by
    calc t * dist x p ≤ (ε / (2 * dist x p)) * dist x p :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdp_pos.le
      _ = ε / 2 := by field_simp [hdp_pos.ne']
  let y : TaxicabPlane := (1 - t) • x + t • p
  have hxy_sub : x - y = t • (x - p) := by ext <;> simp [y] <;> ring
  have hyp_sub : y - p = (1 - t) • (x - p) := by ext <;> simp [y] <;> ring
  have hdxy : dist x y = t * dist x p := by
    rw [dist_eq_norm, hxy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
  have hdyp : dist y p = (1 - t) * dist x p := by
    rw [dist_eq_norm, hyp_sub, norm_smul, Real.norm_of_nonneg h1t_nonneg, ← dist_eq_norm]
  have hdyq : dist y q ≤ dist x q + t * dist x p := by
    have htri := dist_triangle y x q
    rw [dist_comm y x, hdxy] at htri
    linarith
  refine ⟨y, ?_, by linarith⟩
  rw [mem_filledCassiniSet_iff]
  have hmul : dist y p * dist y q ≤ ((1 - t) * dist x p) * (dist x q + t * dist x p) := by
    rw [hdyp]
    exact mul_le_mul_of_nonneg_left hdyq (mul_nonneg h1t_nonneg hdp_pos.le)
  have hprod_pos : 0 < t * dist x p := mul_pos ht_pos hdp_pos
  have hdiff_nonneg : 0 ≤ dist x q - dist x p := sub_nonneg.mpr hle
  nlinarith [sq_pos_of_pos hprod_pos, mul_nonneg hprod_pos.le hdiff_nonneg]

/-- For $r > 0$, the topological closure of the filled Cassini set $L(p, q; r)$ equals the closed
filled Cassini set $\{x \in \mathbb{R}^2 : d(x, p) \cdot d(x, q) \le r^2\}$. -/
theorem closure_filledCassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    closure (filledCassiniSet p q r) = closedFilledCassiniSet p q r := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (isClosed_closedFilledCassiniSet p q r)
    rw [← filledCassiniSet_union_cassiniSet p q r]
    exact Set.subset_union_left
  · rw [← filledCassiniSet_union_cassiniSet p q r]
    rintro x (hx | hx)
    · exact subset_closure hx
    · rcases le_total (dist x p) (dist x q) with hle | hle
      · exact cassiniSet_subset_closure_filledCassiniSet_of_le hr hx hle
      · rw [filledCassiniSet_comm p q r]
        rw [cassiniSet_comm p q r] at hx
        exact cassiniSet_subset_closure_filledCassiniSet_of_le hr hx hle

/-- For $r > 0$, the taxicab Cassini set $K(p, q; r)$ equals the topological boundary
$\partial L(p, q; r)$ of the corresponding filled Cassini set. -/
theorem cassiniSet_eq_frontier_filledCassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    cassiniSet p q r = frontier (filledCassiniSet p q r) := by
  rw [(isOpen_filledCassiniSet p q r).frontier_eq, closure_filledCassiniSet p q hr]
  ext x
  simp only [mem_cassiniSet_iff, Set.mem_sdiff, mem_closedFilledCassiniSet_iff,
    mem_filledCassiniSet_iff, not_lt]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

/-- At parameter $r = 0$, the boundary of the filled Cassini set $L(p, q; 0)$ is empty. -/
theorem frontier_filledCassiniSet_zero (p q : TaxicabPlane) :
    frontier (filledCassiniSet p q 0) = ∅ := by
  rw [filledCassiniSet_zero, frontier_empty]

/-- At parameter $r = 0$, the Cassini set $K(p, q; 0) = \{p, q\}$ does not coincide with the
boundary of the filled Cassini set $L(p, q; 0) = \emptyset$, showing sharpness of $r > 0$. -/
theorem cassiniSet_zero_ne_frontier_filledCassiniSet (p q : TaxicabPlane) :
    cassiniSet p q 0 ≠ frontier (filledCassiniSet p q 0) := by
  rw [cassiniSet_zero_eq_pair, frontier_filledCassiniSet_zero]
  exact (Set.insert_nonempty p {q}).ne_empty

/-! ### Guide Cassini sets and guide-complement characterizations -/

/-- Predicate asserting that $S \subseteq \mathbb{R}^2$ is a filled guide Cassini set, i.e., a
filled Cassini set with $r \ge 0$ whose focal points share a guide line. -/
def IsFilledGuideCassiniSet (S : Set TaxicabPlane) : Prop :=
  ∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧ S = filledCassiniSet p q r

/-- Definitional equality for `IsFilledGuideCassiniSet`. -/
theorem isFilledGuideCassiniSet_def (S : Set TaxicabPlane) :
    IsFilledGuideCassiniSet S = (∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧
      S = filledCassiniSet p q r) := by rfl

/-- Characterization of filled guide Cassini sets as filled Cassini sets with $r \ge 0$ whose foci
share a guide line. -/
@[grind =]
theorem isFilledGuideCassiniSet_iff {S : Set TaxicabPlane} :
    IsFilledGuideCassiniSet S ↔ ∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧
      S = filledCassiniSet p q r := by rfl

/-- For $r \ge 0$, $K(p, g^+(p, q); r)$ is a guide Cassini set. -/
theorem isGuideCassiniSet_left_guideComplPos (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsGuideCassiniSet (cassiniSet p (guideComplPos p q) r) :=
  isGuideCassiniSet_iff.mpr ⟨p, guideComplPos p q, r, hr,
    Or.inl (guideComplPos_mem_guideLinePos p q), rfl⟩

/-- For $r \ge 0$, $K(p, g^-(p, q); r)$ is a guide Cassini set. -/
theorem isGuideCassiniSet_left_guideComplNeg (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsGuideCassiniSet (cassiniSet p (guideComplNeg p q) r) :=
  isGuideCassiniSet_iff.mpr ⟨p, guideComplNeg p q, r, hr,
    Or.inr (guideComplNeg_mem_guideLineNeg p q), rfl⟩

/-- For $r \ge 0$, $K(q, g^+(p, q); r)$ is a guide Cassini set. -/
theorem isGuideCassiniSet_right_guideComplPos (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsGuideCassiniSet (cassiniSet q (guideComplPos p q) r) :=
  isGuideCassiniSet_iff.mpr ⟨q, guideComplPos p q, r, hr,
    Or.inr (guideComplPos_mem_guideLineNeg p q), rfl⟩

/-- For $r \ge 0$, $K(q, g^-(p, q); r)$ is a guide Cassini set. -/
theorem isGuideCassiniSet_right_guideComplNeg (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsGuideCassiniSet (cassiniSet q (guideComplNeg p q) r) :=
  isGuideCassiniSet_iff.mpr ⟨q, guideComplNeg p q, r, hr,
    Or.inl (guideComplNeg_mem_guideLinePos p q), rfl⟩

/-- For $r \ge 0$, $L(p, g^+(p, q); r)$ is a filled guide Cassini set. -/
theorem isFilledGuideCassiniSet_left_guideComplPos (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsFilledGuideCassiniSet (filledCassiniSet p (guideComplPos p q) r) :=
  ⟨p, guideComplPos p q, r, hr, Or.inl (guideComplPos_mem_guideLinePos p q), rfl⟩

/-- For $r \ge 0$, $L(p, g^-(p, q); r)$ is a filled guide Cassini set. -/
theorem isFilledGuideCassiniSet_left_guideComplNeg (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsFilledGuideCassiniSet (filledCassiniSet p (guideComplNeg p q) r) :=
  ⟨p, guideComplNeg p q, r, hr, Or.inr (guideComplNeg_mem_guideLineNeg p q), rfl⟩

/-- For $r \ge 0$, $L(q, g^+(p, q); r)$ is a filled guide Cassini set. -/
theorem isFilledGuideCassiniSet_right_guideComplPos (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsFilledGuideCassiniSet (filledCassiniSet q (guideComplPos p q) r) :=
  ⟨q, guideComplPos p q, r, hr, Or.inr (guideComplPos_mem_guideLineNeg p q), rfl⟩

/-- For $r \ge 0$, $L(q, g^-(p, q); r)$ is a filled guide Cassini set. -/
theorem isFilledGuideCassiniSet_right_guideComplNeg (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    IsFilledGuideCassiniSet (filledCassiniSet q (guideComplNeg p q) r) :=
  ⟨q, guideComplNeg p q, r, hr, Or.inl (guideComplNeg_mem_guideLinePos p q), rfl⟩

private lemma dist_le_guideCompl_of_focal (x p q : TaxicabPlane) :
    dist x p ≤ dist x (guideComplPos p q) ∨ dist x p ≤ dist x (guideComplNeg p q) := by
  have hcov := closerHalfPlane_union_eq_univ_of_guideLines
    (Or.inl ⟨guideComplPos_mem_guideLinePos p q, guideComplNeg_mem_guideLineNeg p q⟩)
  have hx : x ∈ closerHalfPlane p (guideComplPos p q) ∪ closerHalfPlane p (guideComplNeg p q) :=
    hcov.symm ▸ Set.mem_univ x
  simpa only [Set.mem_union, mem_closerHalfPlane_iff] using hx

private lemma dist_le_guideCompl_of_focal_right (x p q : TaxicabPlane) :
    dist x q ≤ dist x (guideComplPos p q) ∨ dist x q ≤ dist x (guideComplNeg p q) := by
  have hcov := closerHalfPlane_union_eq_univ_of_guideLines
    (Or.inr ⟨guideComplPos_mem_guideLineNeg p q, guideComplNeg_mem_guideLinePos p q⟩)
  have hx : x ∈ closerHalfPlane q (guideComplPos p q) ∪ closerHalfPlane q (guideComplNeg p q) :=
    hcov.symm ▸ Set.mem_univ x
  simpa only [Set.mem_union, mem_closerHalfPlane_iff] using hx

private lemma dist_guideComplPos_le_focal (x p q : TaxicabPlane) :
    dist x (guideComplPos p q) ≤ dist x p ∨ dist x (guideComplPos p q) ≤ dist x q := by
  have hp : p ∈ guideLinePos (guideComplPos p q) := by
    rw [guideLinePos_guideComplPos]; exact self_mem_guideLinePos p
  have hq : q ∈ guideLineNeg (guideComplPos p q) := by
    rw [guideLineNeg_guideComplPos]; exact self_mem_guideLineNeg q
  have hcov := closerHalfPlane_union_eq_univ_of_guideLines (Or.inl ⟨hp, hq⟩)
  have hx : x ∈ closerHalfPlane (guideComplPos p q) p ∪ closerHalfPlane (guideComplPos p q) q :=
    hcov.symm ▸ Set.mem_univ x
  simpa only [Set.mem_union, mem_closerHalfPlane_iff] using hx

private lemma dist_guideComplNeg_le_focal (x p q : TaxicabPlane) :
    dist x (guideComplNeg p q) ≤ dist x p ∨ dist x (guideComplNeg p q) ≤ dist x q := by
  have hp : p ∈ guideLineNeg (guideComplNeg p q) := by
    rw [guideLineNeg_guideComplNeg]; exact self_mem_guideLineNeg p
  have hq : q ∈ guideLinePos (guideComplNeg p q) := by
    rw [guideLinePos_guideComplNeg]; exact self_mem_guideLinePos q
  have hcov := closerHalfPlane_union_eq_univ_of_guideLines (Or.inr ⟨hp, hq⟩)
  have hx : x ∈ closerHalfPlane (guideComplNeg p q) p ∪ closerHalfPlane (guideComplNeg p q) q :=
    hcov.symm ▸ Set.mem_univ x
  simpa only [Set.mem_union, mem_closerHalfPlane_iff] using hx

/-- Union-of-intersections characterization of filled taxicab Cassini sets: for any points
$p, q \in (\mathbb{R}^2, d)$ and any $r \ge 0$,
$L(p, q; r) = (L(p, g^+; r) \cap L(p, g^-; r)) \cup (L(q, g^+; r) \cap L(q, g^-; r))$, where
$g^+ = g^+(p, q)$ and $g^- = g^-(p, q)$ are the guide complements of $p$ and $q$. -/
theorem filledCassiniSet_eq_union_inter (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    filledCassiniSet p q r =
      (filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet p (guideComplNeg p q) r) ∪
        (filledCassiniSet q (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, mem_filledCassiniSet_iff_sqrt_lt hr]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases le_total (dist x p) (dist x q) with hpq | hqp
    · left
      have hgpos : dist x (guideComplPos p q) ≤ dist x q :=
        (dist_guideComplPos_le_focal x p q).elim (fun h ↦ h.trans hpq) id
      have hgneg : dist x (guideComplNeg p q) ≤ dist x q :=
        (dist_guideComplNeg_le_focal x p q).elim (fun h ↦ h.trans hpq) id
      exact ⟨(Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgpos dist_nonneg)).trans_lt hx,
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgneg dist_nonneg)).trans_lt hx⟩
    · right
      have hgpos : dist x (guideComplPos p q) ≤ dist x p :=
        (dist_guideComplPos_le_focal x p q).elim id (fun h ↦ h.trans hqp)
      have hgneg : dist x (guideComplNeg p q) ≤ dist x p :=
        (dist_guideComplNeg_le_focal x p q).elim id (fun h ↦ h.trans hqp)
      have hcomm : Real.sqrt (dist x q * dist x p) < r := by rwa [mul_comm]
      exact ⟨(Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgpos dist_nonneg)).trans_lt hcomm,
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgneg dist_nonneg)).trans_lt hcomm⟩
  · rcases hx with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
    · rcases dist_le_guideCompl_of_focal_right x p q with hq | hq
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq dist_nonneg)).trans_lt hpos
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq dist_nonneg)).trans_lt hneg
    · rw [mul_comm]
      rcases dist_le_guideCompl_of_focal x p q with hp | hp
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp dist_nonneg)).trans_lt hpos
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp dist_nonneg)).trans_lt hneg

/-- Intersection-of-unions characterization of filled taxicab Cassini sets: for any points
$p, q \in (\mathbb{R}^2, d)$ and any $r \ge 0$,
$L(p, q; r) = (L(p, g^+; r) \cup L(q, g^+; r)) \cap (L(p, g^-; r) \cup L(q, g^-; r))$, where
$g^+ = g^+(p, q)$ and $g^- = g^-(p, q)$ are the guide complements of $p$ and $q$. -/
theorem filledCassiniSet_eq_inter_union (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    filledCassiniSet p q r =
      (filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplPos p q) r) ∩
        (filledCassiniSet p (guideComplNeg p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, mem_filledCassiniSet_iff_sqrt_lt hr]
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hpos, hneg⟩ ↦ ?_⟩
  · rcases dist_guideComplPos_le_focal x p q with hg | hg
    · right
      have hcomm : Real.sqrt (dist x q * dist x p) < r := by rwa [mul_comm]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg dist_nonneg)).trans_lt hcomm
    · left
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg dist_nonneg)).trans_lt hx
  · rcases dist_guideComplNeg_le_focal x p q with hg | hg
    · right
      have hcomm : Real.sqrt (dist x q * dist x p) < r := by rwa [mul_comm]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg dist_nonneg)).trans_lt hcomm
    · left
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg dist_nonneg)).trans_lt hx
  · rcases le_total (dist x p) (dist x q) with hpq | hqp
    · have hp_pos : Real.sqrt (dist x p * dist x (guideComplPos p q)) < r :=
        hpos.elim id fun h ↦
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpq dist_nonneg)).trans_lt h
      have hp_neg : Real.sqrt (dist x p * dist x (guideComplNeg p q)) < r :=
        hneg.elim id fun h ↦
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpq dist_nonneg)).trans_lt h
      rcases dist_le_guideCompl_of_focal_right x p q with hq | hq
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq dist_nonneg)).trans_lt hp_pos
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq dist_nonneg)).trans_lt hp_neg
    · have hq_pos : Real.sqrt (dist x q * dist x (guideComplPos p q)) < r :=
        hpos.elim (fun h ↦
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp dist_nonneg)).trans_lt h) id
      have hq_neg : Real.sqrt (dist x q * dist x (guideComplNeg p q)) < r :=
        hneg.elim (fun h ↦
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp dist_nonneg)).trans_lt h) id
      rw [mul_comm]
      rcases dist_le_guideCompl_of_focal x p q with hp | hp
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp dist_nonneg)).trans_lt hq_pos
      · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp dist_nonneg)).trans_lt hq_neg

/-- Boundary characterization of taxicab Cassini sets via unions of intersections: for $r > 0$,
$K(p, q; r) = \partial\bigl((L(p, g^+; r) \cap L(p, g^-; r)) \cup
(L(q, g^+; r) \cap L(q, g^-; r))\bigr)$. -/
theorem cassiniSet_eq_frontier_union_inter (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    cassiniSet p q r =
      frontier ((filledCassiniSet p (guideComplPos p q) r ∩
          filledCassiniSet p (guideComplNeg p q) r) ∪
        (filledCassiniSet q (guideComplPos p q) r ∩
          filledCassiniSet q (guideComplNeg p q) r)) := by
  rw [cassiniSet_eq_frontier_filledCassiniSet p q hr, filledCassiniSet_eq_union_inter p q hr.le]

/-- Boundary characterization of taxicab Cassini sets via intersections of unions: for $r > 0$,
$K(p, q; r) = \partial\bigl((L(p, g^+; r) \cup L(q, g^+; r)) \cap
(L(p, g^-; r) \cup L(q, g^-; r))\bigr)$. -/
theorem cassiniSet_eq_frontier_inter_union (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    cassiniSet p q r =
      frontier ((filledCassiniSet p (guideComplPos p q) r ∪
          filledCassiniSet q (guideComplPos p q) r) ∩
        (filledCassiniSet p (guideComplNeg p q) r ∪
          filledCassiniSet q (guideComplNeg p q) r)) := by
  rw [cassiniSet_eq_frontier_filledCassiniSet p q hr, filledCassiniSet_eq_inter_union p q hr.le]

/-! ### Distributive-law corollaries and properness witness -/

/-- For $p, q \in (\mathbb{R}^2, d)$ and $r \ge 0$, intersecting the cross-paired unions of filled
guide Cassini sets yields $L(p, q; r) \cup L(g^+(p, q), g^-(p, q); r)$. -/
theorem cross_inter_union_eq_union_guideCompl (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    (filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) ∩
      (filledCassiniSet p (guideComplNeg p q) r ∪ filledCassiniSet q (guideComplPos p q) r) =
      filledCassiniSet p q r ∪ filledCassiniSet (guideComplPos p q) (guideComplNeg p q) r := by
  have hpq := filledCassiniSet_eq_union_inter p q hr
  have hgg := filledCassiniSet_eq_union_inter (guideComplPos p q) (guideComplNeg p q) hr
  rw [guideComplPos_guideCompl, guideComplNeg_guideCompl,
    filledCassiniSet_comm (guideComplPos p q) p r, filledCassiniSet_comm (guideComplPos p q) q r,
    filledCassiniSet_comm (guideComplNeg p q) p r, filledCassiniSet_comm (guideComplNeg p q) q r]
    at hgg
  rw [hpq, hgg]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

/-- For $p, q \in (\mathbb{R}^2, d)$ and $r \ge 0$, taking the union of the cross-paired
intersections of filled guide Cassini sets yields $L(p, q; r) \cap L(g^+(p, q), g^-(p, q); r)$. -/
theorem cross_union_inter_eq_inter_guideCompl (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    (filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) ∪
      (filledCassiniSet p (guideComplNeg p q) r ∩ filledCassiniSet q (guideComplPos p q) r) =
      filledCassiniSet p q r ∩ filledCassiniSet (guideComplPos p q) (guideComplNeg p q) r := by
  have hpq := filledCassiniSet_eq_inter_union p q hr
  have hgg := filledCassiniSet_eq_inter_union (guideComplPos p q) (guideComplNeg p q) hr
  rw [guideComplPos_guideCompl, guideComplNeg_guideCompl,
    filledCassiniSet_comm (guideComplPos p q) p r, filledCassiniSet_comm (guideComplPos p q) q r,
    filledCassiniSet_comm (guideComplNeg p q) p r, filledCassiniSet_comm (guideComplNeg p q) q r]
    at hgg
  rw [hpq, hgg]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

/-- Combined characterization of both cross-paired Boolean combinations of filled guide Cassini
sets in terms of $L(p, q; r)$ and $L(g^+(p, q), g^-(p, q); r)$. -/
theorem filledCassiniSet_cross_characterizations (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    ((filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) ∩
      (filledCassiniSet p (guideComplNeg p q) r ∪ filledCassiniSet q (guideComplPos p q) r) =
      filledCassiniSet p q r ∪ filledCassiniSet (guideComplPos p q) (guideComplNeg p q) r) ∧
    ((filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) ∪
      (filledCassiniSet p (guideComplNeg p q) r ∩ filledCassiniSet q (guideComplPos p q) r) =
      filledCassiniSet p q r ∩ filledCassiniSet (guideComplPos p q) (guideComplNeg p q) r) :=
  ⟨cross_inter_union_eq_union_guideCompl p q hr, cross_union_inter_eq_inter_guideCompl p q hr⟩

/-- For $p, q \in (\mathbb{R}^2, d)$ and $r \ge 0$, $L(p, q; r)$ is contained in
$(L(p, g^+; r) \cup L(q, g^-; r)) \cap (L(p, g^-; r) \cup L(q, g^+; r))$. -/
theorem filledCassiniSet_subset_cross_inter_union (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    filledCassiniSet p q r ⊆
      (filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) ∩
        (filledCassiniSet p (guideComplNeg p q) r ∪ filledCassiniSet q (guideComplPos p q) r) := by
  rw [cross_inter_union_eq_union_guideCompl p q hr]
  exact Set.subset_union_left

/-- For $p, q \in (\mathbb{R}^2, d)$ and $r \ge 0$,
$(L(p, g^+; r) \cap L(q, g^-; r)) \cup (L(p, g^-; r) \cap L(q, g^+; r))$ is contained in
$L(p, q; r)$. -/
theorem cross_union_inter_subset_filledCassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    (filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) ∪
      (filledCassiniSet p (guideComplNeg p q) r ∩ filledCassiniSet q (guideComplPos p q) r) ⊆
      filledCassiniSet p q r := by
  rw [cross_union_inter_eq_inter_guideCompl p q hr]
  exact Set.inter_subset_left

/-- Combined distributive-law inclusions sandwiching $L(p, q; r)$ between the two cross-paired
Boolean combinations of filled guide Cassini sets. -/
theorem filledCassiniSet_cross_inclusions (p q : TaxicabPlane) {r : ℝ} (hr : 0 ≤ r) :
    filledCassiniSet p q r ⊆
      (filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) ∩
        (filledCassiniSet p (guideComplNeg p q) r ∪ filledCassiniSet q (guideComplPos p q) r) ∧
    (filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) ∪
      (filledCassiniSet p (guideComplNeg p q) r ∩ filledCassiniSet q (guideComplPos p q) r) ⊆
      filledCassiniSet p q r :=
  ⟨filledCassiniSet_subset_cross_inter_union p q hr,
    cross_union_inter_subset_filledCassiniSet p q hr⟩

/-- In general position, both cross-paired inclusions for filled guide Cassini sets are strict,
witnessed explicitly by $p = (4, 1)$, $q = (-4, -1)$, and $r = 6$. -/
theorem exists_strict_subset_cross_inclusions :
    ∃ (p q : TaxicabPlane) (r : ℝ), 0 < r ∧ p.fst ≠ q.fst ∧ p.snd ≠ q.snd ∧
      (filledCassiniSet p (guideComplPos p q) r ∩ filledCassiniSet q (guideComplNeg p q) r) ∪
        (filledCassiniSet p (guideComplNeg p q) r ∩ filledCassiniSet q (guideComplPos p q) r) ⊂
        filledCassiniSet p q r ∧
      filledCassiniSet p q r ⊂
        (filledCassiniSet p (guideComplPos p q) r ∪ filledCassiniSet q (guideComplNeg p q) r) ∩
          (filledCassiniSet p (guideComplNeg p q) r ∪
            filledCassiniSet q (guideComplPos p q) r) := by
  refine ⟨pt 4 1, pt (-4) (-1), 6, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [cross_union_inter_eq_inter_guideCompl _ _ (by norm_num : (0 : ℝ) ≤ 6)]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun h ↦ ?_⟩
    have hp_mem : pt 4 1 ∈ filledCassiniSet (pt 4 1) (pt (-4) (-1)) 6 := by
      simp [mem_filledCassiniSet_iff]
    rw [← h, Set.mem_inter_iff, mem_filledCassiniSet_iff, mem_filledCassiniSet_iff] at hp_mem
    have hd := hp_mem.2
    rw [taxicab_dist_eq, taxicab_dist_eq] at hd
    norm_num at hd
  · rw [cross_inter_union_eq_union_guideCompl _ _ (by norm_num : (0 : ℝ) ≤ 6)]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, fun h ↦ ?_⟩
    set gneg := guideComplNeg (pt 4 1) (pt (-4) (-1))
    have hg_mem : gneg ∈ filledCassiniSet (guideComplPos (pt 4 1) (pt (-4) (-1))) gneg 6 := by
      simp [mem_filledCassiniSet_iff]
    have hg_union : gneg ∈ filledCassiniSet (pt 4 1) (pt (-4) (-1)) 6 ∪
        filledCassiniSet (guideComplPos (pt 4 1) (pt (-4) (-1))) gneg 6 := Or.inr hg_mem
    rw [← h, mem_filledCassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq] at hg_union
    norm_num [gneg] at hg_union

/-! ### Geodesic convexity properties of taxicab Cassini sets -/

private lemma isGeodesicallyConvex_image_isometryEquiv {S : Set TaxicabPlane}
    (hS : Metric.IsGeodesicallyConvex S) (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    Metric.IsGeodesicallyConvex (φ '' S) := by
  rw [Metric.isGeodesicallyConvex_iff] at hS ⊢
  intro γ x y hγ hx hy t ht
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  have hseg : TauCeti.IsGeodesicSegment (φ.symm ∘ γ) x₀ y₀ := by
    simpa only [φ.symm_apply_apply] using hγ.comp_isometry φ.symm.isometry
  exact ⟨φ.symm (γ t), hS hseg hx₀ hy₀ t ht, φ.apply_symm_apply (γ t)⟩

private noncomputable def cornerGeodesic (a : TaxicabPlane) (δ : ℝ) (t : ℝ) : TaxicabPlane :=
  if t ≤ 1 / 2 then pt (a.fst + 2 * δ * t) (a.snd + δ)
  else pt (a.fst + δ) (a.snd + 2 * δ * (1 - t))

private lemma isGeodesicSegment_cornerGeodesic (a : TaxicabPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    TauCeti.IsGeodesicSegment (cornerGeodesic a δ) (pt a.fst (a.snd + δ))
      (pt (a.fst + δ) a.snd) := by
  have hduv : dist (pt a.fst (a.snd + δ)) (pt (a.fst + δ) a.snd) = 2 * δ := by
    rw [taxicab_dist_eq]
    simp only [pt_fst, pt_snd, sub_add_cancel_left, add_sub_cancel_left, abs_neg,
      abs_of_nonneg hδ]
    ring
  refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_
  · simp [cornerGeodesic]
  · dsimp only [cornerGeodesic]
    norm_num
  · rw [hduv]
    by_cases ht_half : t ≤ 1 / 2
    · have hs_half : s ≤ 1 / 2 := hst.trans ht_half
      simp only [cornerGeodesic, hs_half, ht_half, ↓reduceIte, taxicab_dist_eq, pt_fst, pt_snd,
        sub_self, abs_zero, add_zero]
      have hsub : a.fst + 2 * δ * s - (a.fst + 2 * δ * t) = -(2 * δ * (t - s)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst))]
      ring_nf; exact le_rfl
    · push Not at ht_half
      have hnt : ¬ (t ≤ 1 / 2) := not_le.mpr ht_half
      by_cases hs_half : s ≤ 1 / 2
      · simp only [cornerGeodesic, hs_half, hnt, ↓reduceIte, taxicab_dist_eq, pt_fst, pt_snd]
        have h1 : a.fst + 2 * δ * s - (a.fst + δ) = -(δ * (1 - 2 * s)) := by ring
        have h2 : a.snd + δ - (a.snd + 2 * δ * (1 - t)) = δ * (2 * t - 1) := by ring
        rw [h1, h2, abs_neg, abs_of_nonneg (mul_nonneg hδ (by linarith)),
          abs_of_nonneg (mul_nonneg hδ (by linarith))]
        ring_nf; exact le_rfl
      · simp only [cornerGeodesic, hs_half, hnt, ↓reduceIte, taxicab_dist_eq, pt_fst, pt_snd,
          sub_self, abs_zero, zero_add]
        push Not at hs_half
        have h2 : a.snd + 2 * δ * (1 - s) - (a.snd + 2 * δ * (1 - t)) = 2 * δ * (t - s) := by ring
        rw [h2, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst))]
        ring_nf; exact le_rfl

private lemma cornerGeodesic_half (a : TaxicabPlane) (δ : ℝ) :
    cornerGeodesic a δ (1 / 2) = pt (a.fst + δ) (a.snd + δ) := by
  simp only [cornerGeodesic, le_rfl, ↓reduceIte]
  ext
  · simp; ring
  · simp

private lemma dist_mul_upper_left {p : TaxicabPlane} {δ : ℝ} (hp1 : 0 ≤ p.fst) (hp2 : 0 ≤ p.snd)
    (hδ : 0 ≤ δ) :
    dist (pt p.fst (p.snd + δ)) p * dist (pt p.fst (p.snd + δ)) (-p) =
      2 * (p.fst + p.snd) * δ + δ ^ 2 := by
  rw [taxicab_dist_eq, taxicab_dist_eq]
  simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, sub_self, abs_zero, zero_add,
    add_sub_cancel_left, sub_neg_eq_add]
  rw [abs_of_nonneg hδ, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma dist_mul_lower_right {p : TaxicabPlane} {δ : ℝ} (hp1 : 0 ≤ p.fst) (hp2 : 0 ≤ p.snd)
    (hδ : 0 ≤ δ) :
    dist (pt (p.fst + δ) p.snd) p * dist (pt (p.fst + δ) p.snd) (-p) =
      2 * (p.fst + p.snd) * δ + δ ^ 2 := by
  rw [taxicab_dist_eq, taxicab_dist_eq]
  simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, sub_self, abs_zero, add_zero,
    add_sub_cancel_left, sub_neg_eq_add]
  rw [abs_of_nonneg hδ, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma dist_mul_outer_corner {p : TaxicabPlane} {δ : ℝ} (hp1 : 0 ≤ p.fst) (hp2 : 0 ≤ p.snd)
    (hδ : 0 ≤ δ) :
    dist (pt (p.fst + δ) (p.snd + δ)) p * dist (pt (p.fst + δ) (p.snd + δ)) (-p) =
      4 * (p.fst + p.snd) * δ + 4 * δ ^ 2 := by
  rw [taxicab_dist_eq, taxicab_dist_eq]
  simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, add_sub_cancel_left, sub_neg_eq_add]
  rw [abs_of_nonneg hδ, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma radius_delta_spec (S s : ℝ) (hS : 0 ≤ S) (hs : 0 < s) :
    0 < Real.sqrt (S ^ 2 + s ^ 2) - S ∧
      2 * S * (Real.sqrt (S ^ 2 + s ^ 2) - S) + (Real.sqrt (S ^ 2 + s ^ 2) - S) ^ 2 = s ^ 2 := by
  have hlt : S < Real.sqrt (S ^ 2 + s ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hS]
    exact Real.sqrt_lt_sqrt (sq_nonneg S) (lt_add_of_pos_right (S ^ 2) (sq_pos_of_pos hs))
  have hsq : Real.sqrt (S ^ 2 + s ^ 2) ^ 2 = S ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨sub_pos.mpr hlt, ?_⟩
  calc 2 * S * (Real.sqrt (S ^ 2 + s ^ 2) - S) + (Real.sqrt (S ^ 2 + s ^ 2) - S) ^ 2
      = Real.sqrt (S ^ 2 + s ^ 2) ^ 2 - S ^ 2 := by ring
    _ = s ^ 2 := by linarith

/-- For $r > 0$, no taxicab Cassini set $K(p, q; r)$ is geodesically convex. -/
theorem not_isGeodesicallyConvex_cassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.IsGeodesicallyConvex (cassiniSet p q r) := by
  intro hconv
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  have himg := isGeodesicallyConvex_image_isometryEquiv hconv φ
  rw [image_isometryEquiv_cassiniSet, hq] at himg
  rw [inStandardPosition_iff] at hstd
  set p' := φ p
  have hp2 : 0 ≤ p'.snd := hstd.2.1
  have hp1 : 0 ≤ p'.fst := hp2.trans hstd.2.2
  set δ := Real.sqrt ((p'.fst + p'.snd) ^ 2 + r ^ 2) - (p'.fst + p'.snd)
  obtain ⟨hδ_pos, hδ_eq⟩ := radius_delta_spec (p'.fst + p'.snd) r (by linarith) hr
  have hu : pt p'.fst (p'.snd + δ) ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, dist_mul_upper_left hp1 hp2 hδ_pos.le, hδ_eq]
  have hv : pt (p'.fst + δ) p'.snd ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, dist_mul_lower_right hp1 hp2 hδ_pos.le, hδ_eq]
  have hw := Metric.isGeodesicallyConvex_iff.mp himg
    (isGeodesicSegment_cornerGeodesic p' hδ_pos.le) hu hv (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cornerGeodesic_half, mem_cassiniSet_iff, dist_mul_outer_corner hp1 hp2 hδ_pos.le] at hw
  nlinarith [sq_pos_of_pos hr, sq_pos_of_pos hδ_pos]

/-- For $r > 0$, no closed filled taxicab Cassini set $\{x : d(x, p) \cdot d(x, q) \le r^2\}$ is
geodesically convex. -/
theorem not_isGeodesicallyConvex_closedFilledCassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.IsGeodesicallyConvex (closedFilledCassiniSet p q r) := by
  intro hconv
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  have himg := isGeodesicallyConvex_image_isometryEquiv hconv φ
  rw [image_isometryEquiv_closedFilledCassiniSet, hq] at himg
  rw [inStandardPosition_iff] at hstd
  set p' := φ p
  have hp2 : 0 ≤ p'.snd := hstd.2.1
  have hp1 : 0 ≤ p'.fst := hp2.trans hstd.2.2
  set δ := Real.sqrt ((p'.fst + p'.snd) ^ 2 + r ^ 2) - (p'.fst + p'.snd)
  obtain ⟨hδ_pos, hδ_eq⟩ := radius_delta_spec (p'.fst + p'.snd) r (by linarith) hr
  have hu : pt p'.fst (p'.snd + δ) ∈ closedFilledCassiniSet p' (-p') r := by
    rw [mem_closedFilledCassiniSet_iff, dist_mul_upper_left hp1 hp2 hδ_pos.le, hδ_eq]
  have hv : pt (p'.fst + δ) p'.snd ∈ closedFilledCassiniSet p' (-p') r := by
    rw [mem_closedFilledCassiniSet_iff, dist_mul_lower_right hp1 hp2 hδ_pos.le, hδ_eq]
  have hw := Metric.isGeodesicallyConvex_iff.mp himg
    (isGeodesicSegment_cornerGeodesic p' hδ_pos.le) hu hv (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cornerGeodesic_half, mem_closedFilledCassiniSet_iff,
    dist_mul_outer_corner hp1 hp2 hδ_pos.le] at hw
  nlinarith [sq_pos_of_pos hr, sq_pos_of_pos hδ_pos]

/-- For $r > 0$, no filled taxicab Cassini set $L(p, q; r)$ is geodesically convex. -/
theorem not_isGeodesicallyConvex_filledCassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.IsGeodesicallyConvex (filledCassiniSet p q r) := by
  intro hconv
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  have himg := isGeodesicallyConvex_image_isometryEquiv hconv φ
  rw [image_isometryEquiv_filledCassiniSet, hq] at himg
  rw [inStandardPosition_iff] at hstd
  set p' := φ p
  have hp2 : 0 ≤ p'.snd := hstd.2.1
  have hp1 : 0 ≤ p'.fst := hp2.trans hstd.2.2
  set s := 3 * r / 4
  have hs : 0 < s := by positivity
  set δ := Real.sqrt ((p'.fst + p'.snd) ^ 2 + s ^ 2) - (p'.fst + p'.snd)
  obtain ⟨hδ_pos, hδ_eq⟩ := radius_delta_spec (p'.fst + p'.snd) s (by linarith) hs
  have hs_sq : s ^ 2 < r ^ 2 := by simp only [s]; nlinarith [sq_pos_of_pos hr]
  have hu : pt p'.fst (p'.snd + δ) ∈ filledCassiniSet p' (-p') r := by
    rw [mem_filledCassiniSet_iff, dist_mul_upper_left hp1 hp2 hδ_pos.le, hδ_eq]; exact hs_sq
  have hv : pt (p'.fst + δ) p'.snd ∈ filledCassiniSet p' (-p') r := by
    rw [mem_filledCassiniSet_iff, dist_mul_lower_right hp1 hp2 hδ_pos.le, hδ_eq]; exact hs_sq
  have hw := Metric.isGeodesicallyConvex_iff.mp himg
    (isGeodesicSegment_cornerGeodesic p' hδ_pos.le) hu hv (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [cornerGeodesic_half, mem_filledCassiniSet_iff, dist_mul_outer_corner hp1 hp2 hδ_pos.le] at hw
  have houter : 4 * (p'.fst + p'.snd) * δ + 4 * δ ^ 2 =
      2 * (2 * (p'.fst + p'.snd) * δ + δ ^ 2) + 2 * δ ^ 2 := by ring
  rw [houter, hδ_eq] at hw
  simp only [s] at hw
  nlinarith [sq_pos_of_pos hr, sq_pos_of_pos hδ_pos]

/-! ### Linear convexity properties of taxicab Cassini sets -/

private lemma convex_image_isometryEquiv {S : Set TaxicabPlane} (hS : Convex ℝ S)
    (φ : TaxicabPlane ≃ᵢ TaxicabPlane) : Convex ℝ (φ '' S) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  refine ⟨a • x₀ + b • y₀, hS hx₀ hy₀ ha hb hab, ?_⟩
  have hlin := φ.toRealLinearIsometryEquiv.map_add (a • x₀) (b • y₀)
  rw [map_smul, map_smul, IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply] at hlin
  have hfst := congr_arg WithLp.fst hlin
  have hsnd := congr_arg WithLp.snd hlin
  simp only [WithLp.sub_fst, WithLp.add_fst, WithLp.smul_fst, WithLp.sub_snd, WithLp.add_snd,
    WithLp.smul_snd, smul_eq_mul] at hfst hsnd
  ext <;> simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
    smul_eq_mul]
  · linarith [mul_eq_zero_of_left (show a + b - 1 = 0 by linarith) (φ 0).fst]
  · linarith [mul_eq_zero_of_left (show a + b - 1 = 0 by linarith) (φ 0).snd]

/-- For $r > 0$, no taxicab Cassini set $K(p, q; r)$ is linearly convex over $\mathbb{R}$. -/
theorem not_convex_cassiniSet (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    ¬ Convex ℝ (cassiniSet p q r) := by
  intro hconv
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  have himg := convex_image_isometryEquiv hconv φ
  rw [image_isometryEquiv_cassiniSet, hq] at himg
  rw [inStandardPosition_iff] at hstd
  set p' := φ p
  have hp2 : 0 ≤ p'.snd := hstd.2.1
  have hp12 : p'.snd ≤ p'.fst := hstd.2.2
  have hp1 : 0 ≤ p'.fst := hp2.trans hp12
  set S := p'.fst + p'.snd
  set δ := Real.sqrt (S ^ 2 + r ^ 2) - S
  obtain ⟨hδ_pos, hδ_eq⟩ := radius_delta_spec S r (by linarith) hr
  set u := pt p'.fst (p'.snd + δ)
  have hu : u ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, dist_mul_upper_left hp1 hp2 hδ_pos.le, hδ_eq]
  have hnu : -u ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, show dist (-u) p' = dist u (-p') by rw [← dist_neg_neg, neg_neg],
      show dist (-u) (-p') = dist u p' by rw [← dist_neg_neg, neg_neg, neg_neg], mul_comm,
      ← mem_cassiniSet_iff]
    exact hu
  have h0 : (0 : TaxicabPlane) ∈ cassiniSet p' (-p') r := by
    have hm := himg.midpoint_mem hu hnu
    rwa [midpoint_self_neg] at hm
  rw [mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq] at h0
  simp only [WithLp.zero_fst, WithLp.zero_snd, WithLp.neg_fst, WithLp.neg_snd, zero_sub, abs_neg,
    sub_neg_eq_add, zero_add, abs_of_nonneg hp1, abs_of_nonneg hp2] at h0
  have hS_sq : S ^ 2 = r ^ 2 := by simp only [S]; linarith
  have hS_eq : S = r := by nlinarith [show 0 ≤ S by linarith]
  have hp1_pos : 0 < p'.fst := by simp only [S] at hS_eq; linarith
  set X := -p'.snd + Real.sqrt (p'.fst ^ 2 + r ^ 2)
  have hsqrt_gt : S < Real.sqrt (p'.fst ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ S by linarith), hS_sq]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (lt_add_of_pos_left (r ^ 2) (sq_pos_of_pos hp1_pos))
  have hp1_lt_X : p'.fst < X := by simp only [X, S] at hsqrt_gt ⊢; linarith
  have hX_pos : 0 < X := hp1_pos.trans hp1_lt_X
  have hX_mem : pt X 0 ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq]
    simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, zero_sub, abs_neg, sub_neg_eq_add,
      zero_add, abs_of_nonneg (sub_nonneg.mpr hp1_lt_X.le), abs_of_nonneg hp2,
      abs_of_nonneg (by linarith : 0 ≤ X + p'.fst)]
    have hX_sum : X + p'.snd = Real.sqrt (p'.fst ^ 2 + r ^ 2) := by simp only [X]; ring
    have hsq : Real.sqrt (p'.fst ^ 2 + r ^ 2) ^ 2 = p'.fst ^ 2 + r ^ 2 :=
      Real.sq_sqrt (by positivity)
    calc (X - p'.fst + p'.snd) * (X + p'.fst + p'.snd)
        = (X + p'.snd) ^ 2 - p'.fst ^ 2 := by ring
      _ = r ^ 2 := by rw [hX_sum, hsq]; ring
  have h0_mem : (0 : TaxicabPlane) ∈ cassiniSet p' (-p') r := by
    rw [mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq]
    simp only [WithLp.zero_fst, WithLp.zero_snd, WithLp.neg_fst, WithLp.neg_snd, zero_sub, abs_neg,
      sub_neg_eq_add, zero_add, abs_of_nonneg hp1, abs_of_nonneg hp2]
    simp only [S] at hS_sq; linarith
  set α := p'.fst / X
  have hα0 : 0 ≤ α := div_nonneg hp1_pos.le hX_pos.le
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one hX_pos).mpr hp1_lt_X.le)
  have hseg := himg h0_mem hX_mem hα1 hα0 (sub_add_cancel 1 α)
  have hpt : (1 - α) • (0 : TaxicabPlane) + α • pt X 0 = pt p'.fst 0 := by
    ext
    · simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.zero_fst, pt_fst, smul_eq_mul, mul_zero,
        zero_add, α]
      exact div_mul_cancel₀ p'.fst hX_pos.ne'
    · simp
  rw [hpt, mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq] at hseg
  simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, sub_self, abs_zero, zero_add, zero_sub,
    abs_neg, sub_neg_eq_add, abs_of_nonneg hp2, abs_of_nonneg (by linarith : 0 ≤ p'.fst + p'.fst)]
    at hseg
  have hcontra : p'.snd * (p'.fst + p'.fst + p'.snd) = S ^ 2 - p'.fst ^ 2 := by
    simp only [S]; ring
  rw [hcontra, hS_sq] at hseg
  nlinarith [sq_pos_of_pos hp1_pos]

private lemma not_convex_closedFilledCassiniSet_std {p : TaxicabPlane} {r : ℝ} (hr : 0 < r)
    (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst) (hp1_pos : 0 < p.fst) :
    ¬ Convex ℝ (closedFilledCassiniSet p (-p) r) := by
  intro hconv
  have hp1 : 0 ≤ p.fst := hp1_pos.le
  by_cases hsmall : r < p.fst + p.snd
  · have hp_mem : p ∈ closedFilledCassiniSet p (-p) r := by
      simp [mem_closedFilledCassiniSet_iff, sq_nonneg]
    have hnp_mem : -p ∈ closedFilledCassiniSet p (-p) r := by
      simp [mem_closedFilledCassiniSet_iff, sq_nonneg]
    have h0 := hconv.midpoint_mem hp_mem hnp_mem
    rw [midpoint_self_neg, mem_closedFilledCassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq] at h0
    simp only [WithLp.zero_fst, WithLp.zero_snd, WithLp.neg_fst, WithLp.neg_snd, zero_sub, abs_neg,
      sub_neg_eq_add, zero_add, abs_of_nonneg hp1, abs_of_nonneg hp2] at h0
    nlinarith
  · push Not at hsmall
    set A := Real.sqrt (r ^ 2 + (p.fst - p.snd) ^ 2)
    set B := Real.sqrt (r ^ 2 + (p.fst + p.snd) ^ 2)
    have hA_sq : A ^ 2 = r ^ 2 + (p.fst - p.snd) ^ 2 := Real.sq_sqrt (by positivity)
    have hB_sq : B ^ 2 = r ^ 2 + (p.fst + p.snd) ^ 2 := Real.sq_sqrt (by positivity)
    have hA_ge : p.fst + p.snd ≤ A := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ p.fst + p.snd)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hB_ge : p.fst + p.snd ≤ B := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ p.fst + p.snd)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_pos_of_pos hr])
    set xL := pt (-p.fst) (-p.fst + A)
    set xR := pt p.fst (-p.fst + B)
    have hxL : xL ∈ closedFilledCassiniSet p (-p) r := by
      rw [mem_closedFilledCassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq]
      simp only [xL, pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, sub_self, abs_zero, zero_add,
        sub_neg_eq_add]
      have h1 : -p.fst - p.fst = -(2 * p.fst) := by ring
      rw [h1, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      nlinarith
    have hxR : xR ∈ closedFilledCassiniSet p (-p) r := by
      rw [mem_closedFilledCassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq]
      simp only [xR, pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, sub_self, abs_zero, zero_add,
        sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
    have hm := hconv.midpoint_mem hxL hxR
    have hm_eq : midpoint ℝ xL xR = pt 0 (-p.fst + (A + B) / 2) := by
      ext <;> simp only [xL, xR, midpoint_eq_smul_add, WithLp.smul_fst, WithLp.add_fst,
        WithLp.smul_snd, WithLp.add_snd, pt_fst, pt_snd, invOf_eq_inv, smul_eq_mul] <;> ring
    rw [hm_eq, mem_closedFilledCassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq] at hm
    simp only [pt_fst, pt_snd, WithLp.neg_fst, WithLp.neg_snd, zero_sub, abs_neg, sub_neg_eq_add,
      zero_add, abs_of_nonneg hp1, abs_of_nonneg (by linarith : 0 ≤ -p.fst + (A + B) / 2 - p.snd),
      abs_of_nonneg (by linarith : 0 ≤ -p.fst + (A + B) / 2 + p.snd)] at hm
    have hAB_nonneg : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hAB_id : A ^ 2 * B ^ 2 =
        (r ^ 2 + p.snd ^ 2 - p.fst ^ 2) ^ 2 + (2 * r * p.fst) ^ 2 := by
      rw [hA_sq, hB_sq]; ring
    have hpos_term : 0 < (2 * r * p.fst) ^ 2 := sq_pos_of_pos (by positivity)
    have hAB_gt : r ^ 2 + p.snd ^ 2 - p.fst ^ 2 < A * B := by
      have hsq_lt : (r ^ 2 + p.snd ^ 2 - p.fst ^ 2) ^ 2 < (A * B) ^ 2 := by
        rw [mul_pow, hAB_id]; linarith
      nlinarith
    nlinarith

/-- For $r > 0$, the closed filled taxicab Cassini set $\{x : d(x, p) \cdot d(x, q) \le r^2\}$ is
linearly convex over $\mathbb{R}$ if and only if $d(p, q) = 0$ (equivalently $p = q$, in which case
it is a closed taxicab ball). -/
theorem convex_closedFilledCassiniSet_iff (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (closedFilledCassiniSet p q r) ↔ dist p q = 0 := by
  refine ⟨fun hconv ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
    have himg := convex_image_isometryEquiv hconv φ
    rw [image_isometryEquiv_closedFilledCassiniSet, hq] at himg
    rw [inStandardPosition_iff] at hstd
    set p' := φ p
    have hp2 : 0 ≤ p'.snd := hstd.2.1
    have hp12 : p'.snd ≤ p'.fst := hstd.2.2
    have hdp_pos : 0 < dist p' (-p') := by
      rw [← hq, φ.dist_eq]
      exact lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    rw [taxicab_dist_eq] at hdp_pos
    simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add] at hdp_pos
    have hp1_pos : 0 < p'.fst := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hdp_pos
      linarith
    exact not_convex_closedFilledCassiniSet_std hr hp2 hp12 hp1_pos himg
  · rw [dist_eq_zero.mp h0, closedFilledCassiniSet_self hr.le]
    exact convex_closedBall q r

/-- For $r > 0$, the filled taxicab Cassini set $L(p, q; r)$ is linearly convex over $\mathbb{R}$
if and only if $d(p, q) = 0$ (equivalently $p = q$, in which case it is an open taxicab ball). -/
theorem convex_filledCassiniSet_iff (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (filledCassiniSet p q r) ↔ dist p q = 0 := by
  refine ⟨fun hconv ↦ ?_, fun h0 ↦ ?_⟩
  · have hcl : Convex ℝ (closedFilledCassiniSet p q r) := by
      rw [← closure_filledCassiniSet p q hr]
      exact hconv.closure
    exact (convex_closedFilledCassiniSet_iff p q hr).mp hcl
  · rw [dist_eq_zero.mp h0, filledCassiniSet_self hr]
    exact convex_ball q r

/-- At parameter $r = 0$, the Cassini set $K(p, q; 0) = \{p, q\}$ is linearly convex over
$\mathbb{R}$ if and only if $d(p, q) = 0$. -/
theorem convex_cassiniSet_zero_iff (p q : TaxicabPlane) :
    Convex ℝ (cassiniSet p q 0) ↔ dist p q = 0 := by
  rw [cassiniSet_zero_eq_pair, dist_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Set.pair_eq_singleton]; exact convex_singleton q⟩
  have hm := h.midpoint_mem (Set.mem_insert p {q}) (Set.mem_insert_of_mem p rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, midpoint_eq_left_iff,
    midpoint_eq_right_iff, or_self] at hm
  exact hm

/-- At parameter $r = 0$, the Cassini set $K(p, q; 0) = \{p, q\}$ is geodesically convex if and
only if $d(p, q) = 0$. -/
theorem isGeodesicallyConvex_cassiniSet_zero_iff (p q : TaxicabPlane) :
    Metric.IsGeodesicallyConvex (cassiniSet p q 0) ↔ dist p q = 0 := by
  rw [cassiniSet_zero_eq_pair, dist_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := Metric.isGeodesicallyConvex_iff.mp h (TauCeti.isGeodesicSegment_lineMap p q)
      (Set.mem_insert p {q}) (Set.mem_insert_of_mem p rfl) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hline : AffineMap.lineMap p q (1 / 2 : ℝ) = midpoint ℝ p q := by
      ext <;> simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, WithLp.add_fst,
        WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, invOf_eq_inv, smul_eq_mul] <;> ring
    rw [hline] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, midpoint_eq_left_iff,
      midpoint_eq_right_iff, or_self] at hm
    exact hm
  · rw [h, Set.pair_eq_singleton, Metric.isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    rw [Set.mem_singleton_iff] at hx hy ⊢
    subst hx hy
    have hd := hγ.dist_source_apply ht
    simp only [dist_self, mul_zero] at hd
    exact (dist_eq_zero.mp hd).symm

end Papers.arxiv_2403_05734
