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
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Papers.arxiv_2406_15772.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Euclidean, Submanifold, and Standard Simplex Examples

This module formalizes the normed-space ball, punctured ball, sphere, topological submanifold, and
standard simplex examples from Section 3 of Badra and Singh, *Center and radius of a subset of
metric space* (`arXiv:2406.15772v2`), proved under standard Lean axioms.

## Main declarations

- **Balls, punctured balls, and spheres**:
  - `Papers.arxiv_2406_15772.subsetCenter_closedBall`,
    `Papers.arxiv_2406_15772.subsetRadius_closedBall`: center `{c}` and radius
    `ENNReal.ofReal r` of `closedBall c r` (`0 < r`) in any nontrivial real normed space.
  - `Papers.arxiv_2406_15772.subsetCenter_punctured_closedBall`,
    `Papers.arxiv_2406_15772.subsetRadius_punctured_closedBall`: center `sphere c (r / 2)` and
    radius `ENNReal.ofReal (r / 2)` of `closedBall c r \ {c}` (`0 < r`) in any nontrivial real
    normed space.
  - `Papers.arxiv_2406_15772.example_2_4_disc`,
    `Papers.arxiv_2406_15772.example_2_4_punctured_disc`,
    `Papers.arxiv_2406_15772.example_circle_real2`: closed unit disc, punctured closed unit
    disc, and unit circle in `EuclideanSpace ℝ (Fin 2)`.
- **Lower-dimensional submanifolds**:
  - `Papers.arxiv_2406_15772.interior_range_submanifold_eq_empty`,
    `Papers.arxiv_2406_15772.subsetCenter_submanifold_eq_range`,
    `Papers.arxiv_2406_15772.subsetRadius_submanifold_eq_zero`: any topological embedding of a
    lower-dimensional charted manifold into a higher-dimensional pseudometric charted manifold has
    empty interior, equals its own center, and has radius `0`.
- **Standard `n`-simplex**:
  - `Papers.arxiv_2406_15772.stdSimplex`, `Papers.arxiv_2406_15772.simplexHyperplane`,
    `Papers.arxiv_2406_15772.simplexBarycenter`: the standard `n`-simplex, its affine
    hyperplane, and its barycenter.
  - `Papers.arxiv_2406_15772.example_3_5_simplex_hyperplane`,
    `Papers.arxiv_2406_15772.example_3_5_simplex_ambient`: center and radius of the standard
    `n`-simplex inside `simplexHyperplane n` and inside `EuclideanSpace ℝ (Fin (n + 1))`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 3 (`\label{2.4}`, and line 212 circle,
  submanifold, and ambient-simplex remarks).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Balls, Punctured Balls, and Spheres in Normed and Euclidean Spaces -/

section BallAndSphereExamples

private lemma infEDist_sphere_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c x : E) {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall c r) :
    infEDist x (sphere c r) = ENNReal.ofReal (r - dist x c) := by
  refine le_antisymm ?_ ?_
  · have hex : ∃ y ∈ sphere c r, dist x y = r - dist x c := by
      by_cases hxc : x = c
      · subst hxc
        obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
        exact ⟨x + r • v, by simp [mem_sphere_iff_norm, norm_smul, hv, abs_of_pos hr],
          by simp [dist_eq_norm, norm_smul, hv, abs_of_pos hr]⟩
      · let v : E := ‖x - c‖⁻¹ • (x - c)
        have hnx : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc)
        have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnx]
        refine ⟨c + r • v, by simp [mem_sphere_iff_norm, norm_smul, hv, abs_of_pos hr], ?_⟩
        have hsub : (c + r • v) - x = (r - ‖x - c‖) • v := by
          have hvx : ‖x - c‖ • v = x - c := by simp [v, smul_smul, mul_inv_cancel₀ hnx]
          calc
            (c + r • v) - x = r • v - (x - c) := by abel
            _ = r • v - ‖x - c‖ • v := by rw [hvx]
            _ = (r - ‖x - c‖) • v := (sub_smul r ‖x - c‖ v).symm
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, hv, mul_one, Real.norm_eq_abs,
          ← dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr (mem_closedBall.mp hx))]
    obtain ⟨y, hy, hyd⟩ := hex
    exact (infEDist_le_edist_of_mem hy).trans_eq (by rw [edist_dist, hyd])
  · rw [le_infEDist]
    intro y hy
    have htri : r - dist x c ≤ dist x y := by
      linarith [mem_sphere.mp hy, dist_triangle y x c, dist_comm x y]
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal htri

private lemma closedBall_center_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetCenter (closedBall c r) = {c} ∧ subsetRadius (closedBall c r) = ENNReal.ofReal r := by
  have hfr : frontier (closedBall c r) = sphere c r := frontier_closedBall c hr.ne'
  have hc_mem : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hc_dist : infEDist c (frontier (closedBall c r)) = ENNReal.ofReal r := by
    rw [hfr, infEDist_sphere_eq c c hr hc_mem, dist_self, sub_zero]
  have hcent : subsetCenter (closedBall c r) = {c} := by
    ext x
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, ?_⟩
    · by_contra hne
      have hlt : infEDist x (frontier (closedBall c r)) < ENNReal.ofReal r := by
        rw [hfr, infEDist_sphere_eq c x hr hx]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (sub_lt_self r (dist_pos.mpr hne))
      exact hlt.not_ge (hc_dist ▸ hmax c hc_mem)
    · intro hxc
      rw [hxc]
      refine ⟨hc_mem, fun y hy ↦ ?_⟩
      rw [hc_dist, hfr, infEDist_sphere_eq c y hr hy]
      exact ENNReal.ofReal_le_ofReal (sub_le_self r dist_nonneg)
  have hc_cent : c ∈ subsetCenter (closedBall c r) := by rw [hcent]; rfl
  exact ⟨hcent, by rw [subsetRadius_eq_infEDist_of_mem hc_cent, hc_dist]⟩

private lemma punctured_closedBall_center_radius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetCenter (closedBall c r \ {c}) = sphere c (r / 2) ∧
      subsetRadius (closedBall c r \ {c}) = ENNReal.ofReal (r / 2) := by
  let A : Set E := closedBall c r \ {c}
  have hcl : closure A = closedBall c r := by
    refine subset_antisymm (isClosed_closedBall.closure_subset_iff.mpr sdiff_subset) fun x hx ↦ ?_
    by_cases hxc : x = c
    · subst hxc
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      let δ := min (ε / 2) r
      have hδ_pos : 0 < δ := lt_min (half_pos hε) hr
      refine ⟨x + δ • v, ⟨?_, ?_⟩, ?_⟩
      · simp [δ, mem_closedBall, dist_eq_norm, norm_smul, hv, abs_of_pos hδ_pos]
      · intro h
        have hv0 : ‖δ • v‖ = 0 := by rw [add_eq_left.mp h, norm_zero]
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hδ_pos] at hv0
        exact hδ_pos.ne' hv0
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨hx, hxc⟩
  have hint : interior A = ball c r \ {c} := by
    change interior (closedBall c r ∩ {c}ᶜ) = ball c r \ {c}
    rw [interior_inter, interior_closedBall c hr.ne',
      isClosed_singleton.isOpen_compl.interior_eq, ← Set.sdiff_eq]
  have hfr : frontier A = insert c (sphere c r) := by
    rw [frontier, hcl, hint]
    ext x
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, mem_singleton_iff, not_and, not_not,
      mem_insert_iff, mem_sphere]
    refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, ?_⟩
    · by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr (le_antisymm hx (not_lt.mp fun hlt ↦ hxc (hnot hlt)))
    · rintro (rfl | hx)
      · exact ⟨by simpa using hr.le, fun _ ↦ rfl⟩
      · exact ⟨hx.le, fun hlt ↦ False.elim (hlt.ne hx)⟩
  have hdist : ∀ x ∈ A,
      infEDist x (frontier A) = ENNReal.ofReal (min (dist x c) (r - dist x c)) := by
    intro x hx
    rw [hfr, insert_eq, infEDist_union, infEDist_singleton, infEDist_sphere_eq c x hr hx.1,
      edist_dist, ENNReal.ofReal_min]
  have hsph_sub : sphere c (r / 2) ⊆ A := fun x hx ↦ by
    have hdx : dist x c = r / 2 := mem_sphere.mp hx
    exact ⟨mem_closedBall.mpr (by linarith), fun hxc ↦ by rw [hxc, dist_self] at hdx; linarith⟩
  have hsph_ne : (sphere c (r / 2)).Nonempty := NormedSpace.sphere_nonempty.mpr (by linarith)
  have hsph_val : ∀ x ∈ sphere c (r / 2), infEDist x (frontier A) = ENNReal.ofReal (r / 2) := by
    intro x hx
    rw [hdist x (hsph_sub hx), mem_sphere.mp hx, show r - r / 2 = r / 2 by ring, min_self]
  have hcent : subsetCenter A = sphere c (r / 2) := by
    ext x
    simp only [mem_subsetCenter_iff]
    refine ⟨fun ⟨hxA, hmax⟩ ↦ ?_, fun hx ↦ ⟨hsph_sub hx, fun y hyA ↦ ?_⟩⟩
    · obtain ⟨s, hs⟩ := hsph_ne
      by_contra hxs
      have hne : dist x c ≠ r / 2 := fun heq ↦ hxs (mem_sphere.mpr heq)
      have hmin_lt : min (dist x c) (r - dist x c) < r / 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact min_lt_of_left_lt hlt
        · exact min_lt_of_right_lt (by linarith)
      have hlt : infEDist x (frontier A) < ENNReal.ofReal (r / 2) := by
        rw [hdist x hxA]
        exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mpr hmin_lt
      exact hlt.not_ge (hsph_val s hs ▸ hmax s (hsph_sub hs))
    · rw [hsph_val x hx, hdist y hyA]
      apply ENNReal.ofReal_le_ofReal
      by_cases hy : dist y c ≤ r / 2
      · exact (min_le_left _ _).trans hy
      · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨s, hs⟩ := hsph_ne
  have hs_cent : s ∈ subsetCenter A := by rw [hcent]; exact hs
  exact ⟨hcent, by rw [subsetRadius_eq_infEDist_of_mem hs_cent, hsph_val s hs]⟩

/-- In a nontrivial real normed space, the center of a closed ball `closedBall c r` of positive
radius `r` is the singleton `{c}`. -/
theorem subsetCenter_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetCenter (closedBall c r) = {c} := by
  exact (closedBall_center_radius c hr).1

/-- In a nontrivial real normed space, the radius of a closed ball `closedBall c r` of positive
radius `r` equals `ENNReal.ofReal r`. -/
theorem subsetRadius_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetRadius (closedBall c r) = ENNReal.ofReal r := by
  exact (closedBall_center_radius c hr).2

/-- In a nontrivial real normed space, the center of a punctured closed ball
`closedBall c r \ {c}` of positive radius `r` is `sphere c (r / 2)`. -/
theorem subsetCenter_punctured_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetCenter (closedBall c r \ {c}) = sphere c (r / 2) := by
  exact (punctured_closedBall_center_radius c hr).1

/-- In a nontrivial real normed space, the radius of a punctured closed ball
`closedBall c r \ {c}` of positive radius `r` equals `ENNReal.ofReal (r / 2)`. -/
theorem subsetRadius_punctured_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    subsetRadius (closedBall c r \ {c}) = ENNReal.ofReal (r / 2) := by
  exact (punctured_closedBall_center_radius c hr).2

/-- The closed unit disc in `EuclideanSpace ℝ (Fin 2)` has center `{0}` and radius `1`. -/
theorem example_2_4_disc :
    subsetCenter (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = {0} ∧
      subsetRadius (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal 1 := by
  exact ⟨subsetCenter_closedBall 0 zero_lt_one, subsetRadius_closedBall 0 zero_lt_one⟩

/-- The punctured closed unit disc `closedBall 0 1 \ {0}` in `EuclideanSpace ℝ (Fin 2)` has center
`sphere 0 (1 / 2)` and radius `1 / 2`. -/
theorem example_2_4_punctured_disc :
    subsetCenter (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) =
        sphere 0 (1 / 2) ∧
      subsetRadius (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) =
        ENNReal.ofReal (1 / 2) := by
  exact ⟨subsetCenter_punctured_closedBall 0 zero_lt_one,
    subsetRadius_punctured_closedBall 0 zero_lt_one⟩

/-- The unit circle `sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` equals its own center and has
radius `0`. -/
theorem example_circle_real2 :
    subsetCenter (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = sphere 0 1 ∧
      subsetRadius (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  have hint : interior (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = ∅ :=
    interior_sphere' 0 1
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ⟨subsetCenter_of_interior_eq_empty hint, subsetRadius_of_interior_eq_empty hne hint⟩

end BallAndSphereExamples

/-! ### Submanifold Remark via Invariance of Dimension -/

section SubmanifoldExamples

variable {E F N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace E N] [PseudoMetricSpace M] [ChartedSpace F M]

/-- A topological embedding `ι : N → M` of a manifold `N` charted on a finite-dimensional real
normed space `E` into a pseudometric manifold `M` charted on a real normed space `F` with
`Module.finrank ℝ E < Module.finrank ℝ F` has empty interior in `M`. -/
theorem interior_range_submanifold_eq_empty (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {ι : N → M} (hι : Topology.IsEmbedding ι) :
    interior (Set.range ι) = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨x, rfl⟩ := interior_subset hy
  let φ := chartAt E x
  let ψ := chartAt F (ι x)
  let V : Set N := φ.source ∩ ι ⁻¹' (interior (Set.range ι) ∩ ψ.source)
  have hV_open : IsOpen V :=
    φ.open_source.inter ((isOpen_interior.inter ψ.open_source).preimage hι.continuous)
  have hxV : x ∈ V := ⟨mem_chart_source E x, hy, mem_chart_source F (ι x)⟩
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨O, hO_open, hOV⟩ := hι.isInducing.isOpen_iff.mp hV_open
  let q : V → ψ.source := fun v ↦ ⟨ι v.1, v.2.2.2⟩
  have hιV_emb : Topology.IsEmbedding (ι ∘ (Subtype.val : V → N)) :=
    hι.comp hV_open.isOpenEmbedding_subtypeVal.isEmbedding
  have hq_emb : Topology.IsEmbedding q := hιV_emb.codRestrict _ _
  have hrange_eq : Set.range (ι ∘ (Subtype.val : V → N)) = O ∩ interior (Set.range ι) := by
    ext z
    refine ⟨?_, fun ⟨hzO, hz_int⟩ ↦ ?_⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact ⟨hOV.symm.subset hv, hv.2.1⟩
    · obtain ⟨v, rfl⟩ := interior_subset hz_int
      exact ⟨⟨v, hOV.subset hzO⟩, rfl⟩
  have hW_open : IsOpen (Set.range (ι ∘ (Subtype.val : V → N))) :=
    hrange_eq ▸ hO_open.inter isOpen_interior
  have hq_range : IsOpen (Set.range q) := by
    have hpre : Set.range q = (Subtype.val : ψ.source → M) ⁻¹'
        Set.range (ι ∘ (Subtype.val : V → N)) := by
      ext ⟨z, hz⟩
      simp only [mem_range, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, congrArg Subtype.val h⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v, hv, Subtype.ext h⟩⟩
    exact hpre ▸ hW_open.preimage continuous_subtype_val
  have hg : Topology.IsOpenEmbedding ((ψ.source.domRestrict ψ) ∘ q) :=
    ψ.isOpenEmbedding_restrict.comp ⟨hq_emb, hq_range⟩
  have hf : Topology.IsEmbedding
      ((φ.source.domRestrict φ) ∘ Set.inclusion (inter_subset_left : V ⊆ φ.source)) :=
    φ.isOpenEmbedding_restrict.isEmbedding.comp
      (Topology.IsEmbedding.inclusion (inter_subset_left : V ⊆ φ.source))
  exact hdim.not_ge (hg.finrank_le_of_isEmbedding hf)

/-- The image of a lower-dimensional manifold `N` charted on a finite-dimensional real normed
space `E` under a topological embedding `ι : N → M` into a pseudometric manifold `M` charted on a
real normed space `F` with `Module.finrank ℝ E < Module.finrank ℝ F` equals its own center in
`M`. -/
theorem subsetCenter_submanifold_eq_range (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {ι : N → M} (hι : Topology.IsEmbedding ι) :
    subsetCenter (Set.range ι) = Set.range ι := by
  exact subsetCenter_of_interior_eq_empty (interior_range_submanifold_eq_empty hdim hι)

/-- The image of a nonempty lower-dimensional manifold `N` charted on a finite-dimensional real
normed space `E` under a topological embedding `ι : N → M` into a pseudometric manifold `M`
charted on a real normed space `F` with `Module.finrank ℝ E < Module.finrank ℝ F` has radius `0`
in `M`. -/
theorem subsetRadius_submanifold_eq_zero [Nonempty N]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {ι : N → M} (hι : Topology.IsEmbedding ι) :
    subsetRadius (Set.range ι) = 0 := by
  exact subsetRadius_of_interior_eq_empty (Set.range_nonempty ι)
    (interior_range_submanifold_eq_empty hdim hι)

end SubmanifoldExamples

/-! ### Standard n-Simplex in Hyperplane and Ambient Euclidean Space -/

section SimplexExamples

/-- The standard `n`-simplex in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def stdSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `stdSimplex`. -/
theorem stdSimplex_def (n : ℕ) :
    stdSimplex n = {x : EuclideanSpace ℝ (Fin (n + 1)) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  rfl

@[simp, grind =]
theorem mem_stdSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ stdSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rfl

/-- The affine hyperplane `∑ i, x i = 1` in `EuclideanSpace ℝ (Fin (n + 1))` containing the
standard `n`-simplex. -/
abbrev simplexHyperplane (n : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin (n + 1)) // ∑ i, x i = 1}

/-- The barycenter `(1 / (n + 1), ..., 1 / (n + 1))` of the standard `n`-simplex in
`simplexHyperplane n`. -/
noncomputable def simplexBarycenter (n : ℕ) : simplexHyperplane n :=
  ⟨WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1)), by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel (by positivity)]⟩

/-- Definitional unfolding of the ambient vector of `simplexBarycenter`. -/
theorem simplexBarycenter_def (n : ℕ) :
    (simplexBarycenter n).1 = WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1)) := by
  rfl

@[simp]
theorem simplexBarycenter_coe_apply (n : ℕ) (i : Fin (n + 1)) :
    (simplexBarycenter n).1 i = 1 / ((n : ℝ) + 1) := by
  rfl

private lemma mem_interior_simplexHyperplane {n : ℕ} (hn : 1 ≤ n)
    {x : simplexHyperplane n} (hx : x ∈ {y : simplexHyperplane n | ∀ i, 0 ≤ y.1 i}) :
    x ∈ interior {y : simplexHyperplane n | ∀ i, 0 ≤ y.1 i} ↔ ∀ i, 0 < x.1 i := by
  let Δ : Set (simplexHyperplane n) := {y | ∀ i, 0 ≤ y.1 i}
  constructor
  · intro hint i
    refine lt_of_le_of_ne (hx i) (Ne.symm fun hi0 ↦ ?_)
    let j : Fin (n + 1) := if i = 0 then ⟨1, by omega⟩ else 0
    have hji : j ≠ i := by
      intro h
      by_cases hi : i = 0
      · simp only [j, hi, ↓reduceIte, Fin.ext_iff, Fin.val_zero] at h; omega
      · simp only [j, hi, ↓reduceIte] at h; exact hi h.symm
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
    let δ : ℝ := r / 4
    have hδ_pos : 0 < δ := by positivity
    let yvec : EuclideanSpace ℝ (Fin (n + 1)) :=
      x.1 - δ • EuclideanSpace.single i 1 + δ • EuclideanSpace.single j 1
    have hy_sum : ∑ k, yvec k = 1 := by
      have hsingle : ∀ k : Fin (n + 1), ∑ m, EuclideanSpace.single k (1 : ℝ) m = 1 := fun k ↦ by
        simp [EuclideanSpace.single, PiLp.single_apply]
      calc
        ∑ k, yvec k = ∑ k, x.1 k - δ * ∑ k, EuclideanSpace.single i (1 : ℝ) k +
            δ * ∑ k, EuclideanSpace.single j (1 : ℝ) k := by
          simp only [yvec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [x.2, hsingle i, hsingle j]; ring
    let y : simplexHyperplane n := ⟨yvec, hy_sum⟩
    have hyd : dist y x < r := by
      change dist yvec x.1 < r
      have hdiff : yvec - x.1 = δ • (EuclideanSpace.single j 1 - EuclideanSpace.single i 1) := by
        simp [yvec]; module
      have hnorm_le : ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i 1‖ ≤ 2 := by
        calc
          ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i 1‖
              ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ + ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            norm_sub_le _ _
          _ = 2 := by simp [EuclideanSpace.single, PiLp.norm_single]; norm_num
      calc
        dist yvec x.1 = δ * ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i 1‖ := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hnorm_le hδ_pos.le
        _ < r := by dsimp [δ]; linarith
    have hyΔ : y ∈ Δ := interior_subset (hr_sub hyd)
    have hyi : y.1 i = -δ := by simp [y, yvec, EuclideanSpace.single, hi0, hji.symm]
    linarith [hyΔ i]
  · intro hpos
    let U : Set (simplexHyperplane n) := ⋂ i : Fin (n + 1), {y | 0 < y.1 i}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
    exact mem_interior.mpr ⟨U, fun y hy i ↦ le_of_lt (mem_iInter.mp hy i),
      hU_open, mem_iInter.mpr hpos⟩

private noncomputable def simplexFaceProj {n : ℕ} (hn : 1 ≤ n) (x : simplexHyperplane n)
    (i : Fin (n + 1)) : simplexHyperplane n :=
  ⟨WithLp.toLp 2 (fun k ↦ if k = i then 0 else x.1 k + x.1 i / n), by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let f : Fin (n + 1) → ℝ := fun k ↦ if k = i then 0 else x.1 k + x.1 i / n
    have hfi : f i = 0 := by simp [f]
    have hferase : ∑ k ∈ Finset.univ.erase i, f k =
        ∑ k ∈ Finset.univ.erase i, (x.1 k + x.1 i / n) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [f, (Finset.mem_erase.mp hk).1]
    calc
      ∑ k, f k = f i + ∑ k ∈ Finset.univ.erase i, f k :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
      _ = (∑ k ∈ Finset.univ.erase i, x.1 k) + n * (x.1 i / n) := by
        rw [hfi, zero_add, hferase, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
      _ = ∑ k, x.1 k := by
        rw [mul_div_cancel₀ _ hn_pos.ne', add_comm,
          Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ i)]
      _ = 1 := x.2⟩

private lemma simplexFaceProj_mem_frontier {n : ℕ} (hn : 1 ≤ n) {x : simplexHyperplane n}
    (hx : x ∈ {y : simplexHyperplane n | ∀ k, 0 ≤ y.1 k}) (i : Fin (n + 1)) :
    simplexFaceProj hn x i ∈ frontier {y : simplexHyperplane n | ∀ k, 0 ≤ y.1 k} := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hy_nonneg : ∀ k, 0 ≤ (simplexFaceProj hn x i).1 k := fun k ↦ by
    change 0 ≤ (if k = i then (0 : ℝ) else x.1 k + x.1 i / n)
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hx k) (div_nonneg (hx i) hn_pos.le)
  refine ⟨subset_closure hy_nonneg, fun hint ↦ ?_⟩
  rw [mem_interior_simplexHyperplane hn hy_nonneg] at hint
  have hi := hint i
  change 0 < (if i = i then (0 : ℝ) else x.1 i + x.1 i / n) at hi
  simp at hi

private lemma dist_simplexFaceProj {n : ℕ} (hn : 1 ≤ n) {x : simplexHyperplane n}
    (hx : ∀ k, 0 ≤ x.1 k) (i : Fin (n + 1)) :
    dist x (simplexFaceProj hn x i) = x.1 i * Real.sqrt (((n : ℝ) + 1) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let y := simplexFaceProj hn x i
  have hy_i : y.1 i = 0 := by simp [y, simplexFaceProj]
  have hsq : dist x y ^ 2 = x.1 i ^ 2 * (((n : ℝ) + 1) / n) := by
    change dist x.1 y.1 ^ 2 = _
    rw [EuclideanSpace.dist_sq_eq]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun k ↦ dist (x.1 k) (y.1 k) ^ 2)
      (Finset.mem_univ i)).symm
    have hti : dist (x.1 i) (y.1 i) ^ 2 = x.1 i ^ 2 := by
      rw [hy_i, Real.dist_eq, sub_zero, sq_abs]
    have hsum : ∑ k ∈ Finset.univ.erase i, dist (x.1 k) (y.1 k) ^ 2 =
        ∑ _k ∈ Finset.univ.erase i, (x.1 i / n) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hyk : y.1 k = x.1 k + x.1 i / n := by
        change (if k = i then (0 : ℝ) else x.1 k + x.1 i / n) = _
        simp [(Finset.mem_erase.mp hk).1]
      rw [hyk, Real.dist_eq, sub_add_cancel_left, abs_neg, sq_abs]
    rw [hsplit, hti, hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hx i)]

private lemma dist_simplexFaceProj_le {n : ℕ} (hn : 1 ≤ n) (x z : simplexHyperplane n)
    {i : Fin (n + 1)} (hzi : z.1 i = 0) :
    dist x (simplexFaceProj hn x i) ≤ dist x z := by
  let y := simplexFaceProj hn x i
  have hy_i : y.1 i = 0 := by simp [y, simplexFaceProj]
  have horth : ∑ k, (z.1 k - y.1 k) * (y.1 k - x.1 k) = 0 := by
    have h0 : (z.1 i - y.1 i) * (y.1 i - x.1 i) = 0 := by rw [hzi, hy_i, sub_self, zero_mul]
    have h1 : ∑ k ∈ Finset.univ.erase i, (z.1 k - y.1 k) * (y.1 k - x.1 k) =
        (∑ k ∈ Finset.univ.erase i, (z.1 k - y.1 k)) * (x.1 i / n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hyk : y.1 k = x.1 k + x.1 i / n := by
        change (if k = i then (0 : ℝ) else x.1 k + x.1 i / n) = _
        simp [(Finset.mem_erase.mp hk).1]
      rw [hyk, add_sub_cancel_left]
    have h2 : ∑ k ∈ Finset.univ.erase i, (z.1 k - y.1 k) = 0 := by
      have hz_all := Finset.add_sum_erase Finset.univ z.1 (Finset.mem_univ i)
      have hy_all := Finset.add_sum_erase Finset.univ y.1 (Finset.mem_univ i)
      rw [hzi, zero_add, z.2] at hz_all
      rw [hy_i, zero_add, y.2] at hy_all
      rw [Finset.sum_sub_distrib, hz_all, hy_all, sub_self]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h0, zero_add, h1, h2, zero_mul]
  have hsq : dist x y ^ 2 ≤ dist x z ^ 2 := by
    change dist x.1 y.1 ^ 2 ≤ dist x.1 z.1 ^ 2
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    have hdiff : ∑ k, dist (x.1 k) (z.1 k) ^ 2 - ∑ k, dist (x.1 k) (y.1 k) ^ 2 =
        ∑ k, (z.1 k - y.1 k) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hid : ∑ k, (dist (x.1 k) (z.1 k) ^ 2 - dist (x.1 k) (y.1 k) ^ 2) =
          ∑ k, (z.1 k - y.1 k) ^ 2 + 2 * ∑ k, (z.1 k - y.1 k) * (y.1 k - x.1 k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
        ring
      rw [hid, horth, mul_zero, add_zero]
    have hnonneg : 0 ≤ ∑ k, (z.1 k - y.1 k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact (le_of_sq_le_sq hsq dist_nonneg).trans (by rfl)

/-- Inside the affine hyperplane `simplexHyperplane n`, the center of the standard `n`-simplex
`{x : simplexHyperplane n | ∀ i, 0 ≤ x.1 i}` is `{simplexBarycenter n}` for every `n : ℕ`, and
for `1 ≤ n` its radius equals `ENNReal.ofReal (Real.sqrt ((n + 1 : ℝ) / n) / (n + 1))`. -/
theorem example_3_5_simplex_hyperplane (n : ℕ) :
    subsetCenter {x : simplexHyperplane n | ∀ i, 0 ≤ x.1 i} = {simplexBarycenter n} ∧
      (1 ≤ n →
        subsetRadius {x : simplexHyperplane n | ∀ i, 0 ≤ x.1 i} =
          ENNReal.ofReal (Real.sqrt ((n + 1 : ℝ) / n) / (n + 1))) := by
  let Δ : Set (simplexHyperplane n) := {x | ∀ i, 0 ≤ x.1 i}
  change subsetCenter Δ = {simplexBarycenter n} ∧ _
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : Δ = Set.univ := by
      ext ⟨x, hx⟩
      simp only [Δ, mem_ofPred_eq, mem_univ, iff_true]
      intro i
      rw [Fin.eq_zero i]
      linarith [show x 0 = 1 by simpa using hx]
    have hsingle : ({simplexBarycenter 0} : Set (simplexHyperplane 0)) = Set.univ := by
      ext ⟨x, hx⟩
      simp only [mem_singleton_iff, mem_univ, iff_true, Subtype.ext_iff]
      ext i
      rw [Fin.eq_zero i]
      simpa using hx
    rw [huniv, subsetCenter_univ, hsingle]
    exact ⟨rfl, fun h ↦ absurd h (by omega)⟩
  · have hn : 1 ≤ n := hn_pos
    have hc_pos : 0 < Real.sqrt (((n : ℝ) + 1) / n) := Real.sqrt_pos.mpr (by positivity)
    let r : ℝ := Real.sqrt (((n : ℝ) + 1) / n) / (n + 1)
    have hr_pos : 0 < r := by positivity
    let b := simplexBarycenter n
    have hbΔ : b ∈ Δ := fun _ ↦ by simp only [b, simplexBarycenter_coe_apply]; positivity
    have hΔ_cl : IsClosed Δ := by
      have hΔ_eq : Δ = ⋂ i : Fin (n + 1), {y : simplexHyperplane n | 0 ≤ y.1 i} := by
        ext; simp [Δ]
      rw [hΔ_eq]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
    have hface_le : ∀ x ∈ Δ, ∀ i : Fin (n + 1),
        infEDist x (frontier Δ) ≤ ENNReal.ofReal (x.1 i * Real.sqrt (((n : ℝ) + 1) / n)) := by
      intro x hx i
      refine (infEDist_le_edist_of_mem (simplexFaceProj_mem_frontier hn hx i)).trans_eq ?_
      rw [edist_dist, dist_simplexFaceProj hn hx i]
    have hb_dist : infEDist b (frontier Δ) = ENNReal.ofReal r := by
      refine le_antisymm ?_ ?_
      · refine (hface_le b hbΔ 0).trans_eq ?_
        simp [b, r, div_eq_mul_inv, mul_comm]
      · rw [le_infEDist]
        intro z hz
        have hzΔ : z ∈ Δ := hΔ_cl.closure_subset_iff.mpr subset_rfl hz.1
        have hz_nint : z ∉ interior Δ := hz.2
        rw [mem_interior_simplexHyperplane hn hzΔ] at hz_nint
        push Not at hz_nint
        obtain ⟨i, hi_le⟩ := hz_nint
        have hzi : z.1 i = 0 := le_antisymm hi_le (hzΔ i)
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          r = dist b (simplexFaceProj hn b i) := by
            rw [dist_simplexFaceProj hn hbΔ i]; simp [b, r, div_eq_mul_inv, mul_comm]
          _ ≤ dist b z := dist_simplexFaceProj_le hn b z hzi
    have hcent : subsetCenter Δ = {b} := by
      ext x
      simp only [mem_subsetCenter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxΔ, hmax⟩ ↦ ?_, ?_⟩
      · by_contra hxb
        have hex : ∃ i, x.1 i < b.1 i := by
          by_contra hge
          push Not at hge
          have hall : ∀ i ∈ Finset.univ, b.1 i = x.1 i :=
            (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hge i)).mp (b.2.trans x.2.symm)
          exact hxb (Subtype.ext (WithLp.ofLp_injective _ (funext fun i ↦
            (hall i (Finset.mem_univ i)).symm)))
        obtain ⟨i, hi⟩ := hex
        have hx_lt : x.1 i * Real.sqrt (((n : ℝ) + 1) / n) < r := by
          have h1 : b.1 i * Real.sqrt (((n : ℝ) + 1) / n) = r := by
            simp [b, r, div_eq_mul_inv, mul_comm]
          exact h1 ▸ mul_lt_mul_of_pos_right hi hc_pos
        have hlt : infEDist x (frontier Δ) < ENNReal.ofReal r :=
          (hface_le x hxΔ i).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hx_lt)
        exact hlt.not_ge (hb_dist ▸ hmax b hbΔ)
      · rintro rfl
        refine ⟨hbΔ, fun y hyΔ ↦ ?_⟩
        rw [hb_dist]
        have hy_min : ∃ i, y.1 i ≤ 1 / ((n : ℝ) + 1) := by
          by_contra hgt
          push Not at hgt
          have hlt_sum : ∑ _i : Fin (n + 1), (1 : ℝ) / (n + 1) < ∑ i, y.1 i :=
            Finset.sum_lt_sum (fun i _ ↦ le_of_lt (hgt i)) ⟨0, Finset.mem_univ 0, hgt 0⟩
          have h1 : ∑ _i : Fin (n + 1), (1 : ℝ) / (n + 1) = 1 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
              mul_one_div_cancel (by positivity)]
          linarith [y.2]
        obtain ⟨i, hi⟩ := hy_min
        refine (hface_le y hyΔ i).trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          y.1 i * Real.sqrt (((n : ℝ) + 1) / n)
              ≤ (1 / ((n : ℝ) + 1)) * Real.sqrt (((n : ℝ) + 1) / n) :=
            mul_le_mul_of_nonneg_right hi hc_pos.le
          _ = r := by simp [r, div_eq_mul_inv, mul_comm]
    have hb_cent : b ∈ subsetCenter Δ := by rw [hcent]; rfl
    exact ⟨hcent, fun _ ↦ by rw [subsetRadius_eq_infEDist_of_mem hb_cent, hb_dist]⟩

/-- In the ambient Euclidean space `EuclideanSpace ℝ (Fin (n + 1))`, the standard `n`-simplex
`stdSimplex n` has empty interior, equals its own center, and has radius `0`. -/
theorem example_3_5_simplex_ambient (n : ℕ) :
    subsetCenter (stdSimplex n) = stdSimplex n ∧ subsetRadius (stdSimplex n) = 0 := by
  have hint : interior (stdSimplex n) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hx_mem : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := mem_stdSimplex_iff.mp (interior_subset hx)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : EuclideanSpace ℝ (Fin (n + 1)) := x + (r / 2) • EuclideanSpace.single 0 1
    have hyd : dist y x < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos)]
      simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hr_pos
    have hy_mem : (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 :=
      mem_stdSimplex_iff.mp (interior_subset (hr_sub hyd))
    have hsum_y : ∑ i, y i = 1 + r / 2 := by
      calc
        ∑ i, y i = ∑ i, x i +
            (r / 2) * ∑ i, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) i := by
          simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        _ = 1 + (r / 2) * 1 := by
          rw [hx_mem.2]; simp [EuclideanSpace.single, PiLp.single_apply]
        _ = 1 + r / 2 := by ring
    linarith [hy_mem.2]
  have hne : (stdSimplex n).Nonempty := ⟨(simplexBarycenter n).1, mem_stdSimplex_iff.mpr
    ⟨fun _ ↦ by simp only [simplexBarycenter_coe_apply]; positivity, (simplexBarycenter n).2⟩⟩
  exact ⟨subsetCenter_of_interior_eq_empty hint, subsetRadius_of_interior_eq_empty hne hint⟩

end SimplexExamples

end Papers.arxiv_2406_15772
