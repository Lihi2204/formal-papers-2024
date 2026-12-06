module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22294.StripEquivalence

import PaperLib.Analysis.Holder.PlanarBiLipschitz.Kovalev

/-!
# Brute-Force Horizontal-Line Gluing and Multi-Strip Reduction (`arXiv:2410.22294`)

This module formalizes individual shifted horizontal lines `ℝ × {k + 1/2}`, horizontal strip
boundary pairs `ℝ × {T(i - 1) + 1/2, T i + 1/2}`, the connected components of the complement of a
horizontal line in `ℝ²`, the brute-force bi-Lipschitz gluing of a lattice map on `ℤ²` with a
well-separated curve along `ℝ × {1/2}`, and the multi-strip reduction from single-line
component-preserving extensions to simultaneous grid-line extensions partitioning `f(ℤ²)` into
disjoint open connected topological strips, from Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`).

The horizontal-line and strip-boundary carriers, complement component characterizations, and
brute-force gluing lemma (`symmBiLipschitzOnWith_gluePair_horizShiftLine_zero`) hold under standard
Lean axioms; the multi-strip reduction (`exists_strips_extension_of_one_horizontal_line`)
additionally depends on Kovalev's published line-to-plane bi-Lipschitz extension megatheorem
(`EuclideanSpace.exists_kovalev_line_extension`) to verify connectedness of each topological strip
domain via straightening.

## Main declarations

- `Papers.arxiv_2410_22294.horizShiftLine`, `Papers.arxiv_2410_22294.horizShiftLine_def`,
  `Papers.arxiv_2410_22294.mem_horizShiftLine_iff`,
  `Papers.arxiv_2410_22294.horizGridLines_eq_iUnion_horizShiftLine`: shifted horizontal lines
  `ℝ × {k + 1/2}` and decomposition of `horizGridLines T`.
- `Papers.arxiv_2410_22294.stripBoundaryLines`,
  `Papers.arxiv_2410_22294.stripBoundaryLines_def`,
  `Papers.arxiv_2410_22294.mem_stripBoundaryLines_iff`: horizontal strip boundary line pairs
  `ℝ × {T(i - 1) + 1/2, T i + 1/2}`.
- `Papers.arxiv_2410_22294.connectedComponentIn_compl_horizShiftLine_eq_iff`,
  `Papers.arxiv_2410_22294.intPt_coord_one_lt_add_half_iff`,
  `Papers.arxiv_2410_22294.add_half_lt_intPt_coord_one_iff`: characterization of connected
  components of `(horizShiftLine k)ᶜ` in `ℝ²` and on integer lattice points.
- `Papers.arxiv_2410_22294.symmBiLipschitzOnWith_gluePair_horizShiftLine_zero`: brute-force
  `(M * L / θ)`-bi-Lipschitz gluing on `ℤ² ∪ (ℝ × {1/2})`.
- `Papers.arxiv_2410_22294.exists_strips_extension_of_one_horizontal_line`: multi-strip reduction
  from single horizontal line extensions to simultaneous `horizGridLines T` extensions and disjoint
  open connected strip domains `V i`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Theorem 1.5 (`2d_p.tex:312-322`),
  Lemma 5.3 (`2d_p.tex:898-904`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Filter Function Metric PaperLib.EuclideanSpace Set Topology unitInterval

namespace Papers.arxiv_2410_22294

/-! ### Shifted Horizontal Lines, Strip Boundaries, and Complement Components -/

/-- The shifted horizontal line `ℝ × {k + 1/2}` in `ℝ²` for `k : ℤ`. -/
def horizShiftLine (k : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 = (k : ℝ) + 1 / 2}

/-- Definitional unfolding of `horizShiftLine`. -/
theorem horizShiftLine_def (k : ℤ) :
    horizShiftLine k = {z | z 1 = (k : ℝ) + 1 / 2} := by
  rfl

/-- Membership in `horizShiftLine k` is characterized by second coordinate `k + 1/2`. -/
@[simp, grind =]
theorem mem_horizShiftLine_iff {k : ℤ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ horizShiftLine k ↔ z 1 = (k : ℝ) + 1 / 2 := by
  rfl

/-- The horizontal grid lines `horizGridLines T` are the indexed union of `horizShiftLine (T * i)`
over `i : ℤ`. -/
theorem horizGridLines_eq_iUnion_horizShiftLine (T : ℕ) :
    horizGridLines T = ⋃ i : ℤ, horizShiftLine ((T : ℤ) * i) := by
  ext z; simp [mem_horizGridLines_iff, mem_horizShiftLine_iff]

/-- The pair of horizontal boundary lines `ℝ × {T(i - 1) + 1/2, T i + 1/2}` bounding the `i`-th
horizontal strip of height `T` in `ℝ²`. -/
def stripBoundaryLines (T : ℕ) (i : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  horizShiftLine ((T : ℤ) * (i - 1)) ∪ horizShiftLine ((T : ℤ) * i)

/-- Definitional unfolding of `stripBoundaryLines`. -/
theorem stripBoundaryLines_def (T : ℕ) (i : ℤ) :
    stripBoundaryLines T i =
      horizShiftLine ((T : ℤ) * (i - 1)) ∪ horizShiftLine ((T : ℤ) * i) := by
  rfl

/-- Membership in `stripBoundaryLines T i` holds if and only if the second coordinate equals
`T * (i - 1) + 1/2` or `T * i + 1/2`. -/
@[simp, grind =]
theorem mem_stripBoundaryLines_iff {T : ℕ} {i : ℤ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ stripBoundaryLines T i ↔
      z 1 = (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ∨ z 1 = (T : ℝ) * (i : ℝ) + 1 / 2 := by
  simp [stripBoundaryLines, mem_horizShiftLine_iff]

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [sq_abs, norm_sq_eq_coords]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_le_add_abs_coords (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_coords]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

private lemma one_le_abs_sub_int_cast {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  have habs : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
  have hcast : ((|a - b| : ℤ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by push_cast; rfl
  exact hcast ▸ (by exact_mod_cast habs)

private lemma half_le_norm_sub_of_intLattice2_horizShiftLine {k : ℤ}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ intLattice2) (hy : y ∈ horizShiftLine k) :
    1 / 2 ≤ ‖y - x‖ := by
  obtain ⟨_, n, -, hx1⟩ := mem_intLattice2_iff.mp hx
  have habs : (1 : ℝ) ≤ |((2 * (k - n) + 1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| :=
    one_le_abs_sub_int_cast (by omega)
  have heq : ((2 * (k - n) + 1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) = 2 * ((y - x) 1) := by
    simp only [PiLp.sub_apply, hx1, mem_horizShiftLine_iff.mp hy]; push_cast; ring
  rw [heq, abs_mul, abs_of_pos two_pos] at habs
  linarith [abs_coord_le_norm (y - x) 1]

/-- The integer lattice `ℤ²` is disjoint from every shifted horizontal line `ℝ × {k + 1/2}`. -/
theorem disjoint_intLattice2_horizShiftLine (k : ℤ) :
    Disjoint intLattice2 (horizShiftLine k) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  have h := half_le_norm_sub_of_intLattice2_horizShiftLine hx₁ hx₂; simp at h; linarith

/-- Distinct shifted horizontal lines `horizShiftLine k₁` and `horizShiftLine k₂` are disjoint. -/
theorem disjoint_horizShiftLine {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (horizShiftLine k₁) (horizShiftLine k₂) := by
  rw [disjoint_left]; intro z hz₁ hz₂
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
    linarith [mem_horizShiftLine_iff.mp hz₁, mem_horizShiftLine_iff.mp hz₂]
  exact hne (Int.cast_injective hcast)

/-- Every point `x ∈ ℤ²` belongs to the complement `(horizShiftLine k)ᶜ`. -/
theorem mem_compl_horizShiftLine_of_mem_intLattice2 {k : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ intLattice2) : x ∈ (horizShiftLine k)ᶜ := by
  exact fun hmem ↦ disjoint_left.mp (disjoint_intLattice2_horizShiftLine k) hx hmem

private lemma isOpen_coord_one_lt (c : ℝ) : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 < c} :=
  isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1)

private lemma isOpen_coord_one_gt (c : ℝ) : IsOpen {z : EuclideanSpace ℝ (Fin 2) | c < z 1} :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1)

private lemma isPreconnected_coord_one_lt (c : ℝ) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | z 1 < c} :=
  ((convex_Iio c).linear_preimage (EuclideanSpace.proj 1).toLinearMap).isPreconnected

private lemma isPreconnected_coord_one_gt (c : ℝ) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | c < z 1} :=
  ((convex_Ioi c).linear_preimage (EuclideanSpace.proj 1).toLinearMap).isPreconnected

private lemma compl_horizShiftLine_eq_union (k : ℤ) :
    (horizShiftLine k)ᶜ =
      {z : EuclideanSpace ℝ (Fin 2) | z 1 < (k : ℝ) + 1 / 2} ∪
        {z : EuclideanSpace ℝ (Fin 2) | (k : ℝ) + 1 / 2 < z 1} := by
  ext z; simp only [mem_compl_iff, mem_horizShiftLine_iff, mem_union, mem_ofPred_eq]
  exact ne_iff_lt_or_gt

private lemma eq_connectedComponentIn_of_open_partition
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hW₁_open : IsOpen W₁) (hW₂_open : IsOpen W₂)
    (hW₁_pre : IsPreconnected W₁) (hdisj : Disjoint W₁ W₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W₁) :
    connectedComponentIn (W₁ ∪ W₂) x = W₁ := by
  refine Subset.antisymm ?_ (hW₁_pre.subset_connectedComponentIn hx subset_union_left)
  exact (isPreconnected_connectedComponentIn.subset_or_subset hW₁_open hW₂_open hdisj
    (connectedComponentIn_subset (W₁ ∪ W₂) x)).resolve_right fun hright ↦
      disjoint_left.mp hdisj hx (hright (mem_connectedComponentIn (mem_union_left _ hx)))

/-- If `x 1 < k + 1/2`, the connected component of `x` in `(horizShiftLine k)ᶜ` is the open lower
half-plane `{z | z 1 < k + 1/2}`. -/
theorem connectedComponentIn_compl_horizShiftLine_of_lt {k : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 < (k : ℝ) + 1 / 2) :
    connectedComponentIn (horizShiftLine k)ᶜ x = {z | z 1 < (k : ℝ) + 1 / 2} := by
  rw [compl_horizShiftLine_eq_union k]
  exact eq_connectedComponentIn_of_open_partition (isOpen_coord_one_lt _) (isOpen_coord_one_gt _)
    (isPreconnected_coord_one_lt _) (disjoint_left.mpr fun z h1 h2 ↦ lt_asymm (a := z 1) h1 h2) hx

/-- If `k + 1/2 < x 1`, the connected component of `x` in `(horizShiftLine k)ᶜ` is the open upper
half-plane `{z | k + 1/2 < z 1}`. -/
theorem connectedComponentIn_compl_horizShiftLine_of_gt {k : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (k : ℝ) + 1 / 2 < x 1) :
    connectedComponentIn (horizShiftLine k)ᶜ x = {z | (k : ℝ) + 1 / 2 < z 1} := by
  rw [compl_horizShiftLine_eq_union k, union_comm]
  exact eq_connectedComponentIn_of_open_partition (isOpen_coord_one_gt _) (isOpen_coord_one_lt _)
    (isPreconnected_coord_one_gt _) (disjoint_left.mpr fun z h1 h2 ↦ lt_asymm (a := z 1) h2 h1) hx

/-- Two points `x, y ∈ (horizShiftLine k)ᶜ` belong to the same connected component of
`(horizShiftLine k)ᶜ` if and only if both lie strictly below `k + 1/2` or both lie strictly above
`k + 1/2` in second coordinate. -/
theorem connectedComponentIn_compl_horizShiftLine_eq_iff {k : ℤ}
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (horizShiftLine k)ᶜ) (hy : y ∈ (horizShiftLine k)ᶜ) :
    connectedComponentIn (horizShiftLine k)ᶜ x = connectedComponentIn (horizShiftLine k)ᶜ y ↔
      (x 1 < (k : ℝ) + 1 / 2 ∧ y 1 < (k : ℝ) + 1 / 2) ∨
        ((k : ℝ) + 1 / 2 < x 1 ∧ (k : ℝ) + 1 / 2 < y 1) := by
  have hne : ({z : EuclideanSpace ℝ (Fin 2) | z 1 < (k : ℝ) + 1 / 2}) ≠
      {z : EuclideanSpace ℝ (Fin 2) | (k : ℝ) + 1 / 2 < z 1} := fun heq ↦ by
    have hmem : (!₂[(0 : ℝ), (k : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < (k : ℝ) + 1 / 2} := by simp
    rw [heq] at hmem; simp at hmem; linarith
  rcases lt_or_gt_of_ne hx with hxl | hxg <;> rcases lt_or_gt_of_ne hy with hyl | hyg
  · rw [connectedComponentIn_compl_horizShiftLine_of_lt hxl,
      connectedComponentIn_compl_horizShiftLine_of_lt hyl]
    exact ⟨fun _ ↦ Or.inl ⟨hxl, hyl⟩, fun _ ↦ rfl⟩
  · rw [connectedComponentIn_compl_horizShiftLine_of_lt hxl,
      connectedComponentIn_compl_horizShiftLine_of_gt hyg]
    exact ⟨fun h ↦ (hne h).elim, fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith⟩
  · rw [connectedComponentIn_compl_horizShiftLine_of_gt hxg,
      connectedComponentIn_compl_horizShiftLine_of_lt hyl]
    exact ⟨fun h ↦ (hne h.symm).elim, fun h ↦ by rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith⟩
  · rw [connectedComponentIn_compl_horizShiftLine_of_gt hxg,
      connectedComponentIn_compl_horizShiftLine_of_gt hyg]
    exact ⟨fun _ ↦ Or.inr ⟨hxg, hyg⟩, fun _ ↦ rfl⟩

/-- Specialization of `connectedComponentIn_compl_horizShiftLine_eq_iff` to integer lattice points
`x, y ∈ ℤ²`. -/
theorem connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2 {k : ℤ}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ intLattice2) (hy : y ∈ intLattice2) :
    connectedComponentIn (horizShiftLine k)ᶜ x = connectedComponentIn (horizShiftLine k)ᶜ y ↔
      (x 1 < (k : ℝ) + 1 / 2 ∧ y 1 < (k : ℝ) + 1 / 2) ∨
        ((k : ℝ) + 1 / 2 < x 1 ∧ (k : ℝ) + 1 / 2 < y 1) := by
  exact connectedComponentIn_compl_horizShiftLine_eq_iff
    (mem_compl_horizShiftLine_of_mem_intLattice2 hx)
    (mem_compl_horizShiftLine_of_mem_intLattice2 hy)

/-- For an integer lattice point `!₂[m, n]`, its second coordinate is strictly less than `k + 1/2`
if and only if `n ≤ k`. -/
theorem intPt_coord_one_lt_add_half_iff (m n k : ℤ) :
    (!₂[(m : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 < (k : ℝ) + 1 / 2 ↔ n ≤ k := by
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith [show (n : ℝ) ≤ (k : ℝ) by exact_mod_cast hle]⟩
  by_contra hnot
  linarith [show (k : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast (by omega : k + 1 ≤ n)]

/-- For an integer lattice point `!₂[m, n]`, its second coordinate is strictly greater than
`k + 1/2` if and only if `k + 1 ≤ n`. -/
theorem add_half_lt_intPt_coord_one_iff (m n k : ℤ) :
    (k : ℝ) + 1 / 2 < (!₂[(m : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 ↔ k + 1 ≤ n := by
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun hgt ↦ ?_, fun hge ↦ by linarith [show (k : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hge]⟩
  by_contra hnot
  linarith [show (n : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : n ≤ k)]

/-! ### Brute-Force Line-Plus-Lattice Bi-Lipschitz Gluing -/

private lemma abs_floor_add_half_sub_le (t : ℝ) :
    |((⌊t + 1 / 2⌋ : ℤ) : ℝ) - t| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (t + 1 / 2)],
    by linarith [Int.floor_le (t + 1 / 2)]⟩

private lemma brute_force_cross_bounds {L K M θ : ℝ}
    (hL : 1 ≤ L) (hLK : L ≤ K) (hMK : 10 * K ≤ M) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 10)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2) (hγ : SymmBiLipschitzWith M γ)
    (hclose : ∀ i : ℤ, ‖γ (i : ℝ) - f !₂[(i : ℝ), 0]‖ ≤ K)
    (hsep : ∀ t : ℝ, ∀ x ∈ intLattice2, θ ≤ ‖γ t - f x‖)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ intLattice2) (hy : y ∈ horizShiftLine 0) :
    (M * L / θ)⁻¹ * ‖y - x‖ ≤ ‖γ (y 0) - f x‖ ∧
      ‖γ (y 0) - f x‖ ≤ (M * L / θ) * ‖y - x‖ := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hM_pos : 0 < M := by linarith
  set t : ℝ := y 0
  set i : ℤ := ⌊t + 1 / 2⌋
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(i : ℝ), 0]
  have hp_lat : p ∈ intLattice2 := by simpa [p] using intPt_mem_intLattice2 i 0
  have hit : |(i : ℝ) - t| ≤ 1 / 2 := abs_floor_add_half_sub_le t
  have hy1 : y 1 = 1 / 2 := by
    have h := mem_horizShiftLine_iff.mp hy
    linarith [show ((0 : ℤ) : ℝ) = 0 by simp]
  have hpy : ‖p - y‖ ≤ 1 := by
    refine (norm_le_add_abs_coords (p - y)).trans ?_
    have hc0 : (p - y) 0 = (i : ℝ) - t := by simp [p, t]
    have hc1 : (p - y) 1 = -(1 / 2) := by simp [p, hy1]
    rw [hc0, hc1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hyx_half : 1 / 2 ≤ ‖y - x‖ := half_le_norm_sub_of_intLattice2_horizShiftLine hx hy
  have hγ_step : ‖γ t - γ (i : ℝ)‖ ≤ M / 2 := by
    have h := hγ.dist_le_mul t (i : ℝ)
    rw [dist_eq_norm, Real.dist_eq, abs_sub_comm] at h
    exact h.trans (by nlinarith)
  have hclose_i : ‖γ (i : ℝ) - f p‖ ≤ K := hclose i
  -- Upper bound: `‖γ t - f x‖ ≤ (M + 2 * K + 3 * L) * ‖y - x‖ ≤ (M * L / θ) * ‖y - x‖`.
  have hup : ‖γ t - f x‖ ≤ (M * L / θ) * ‖y - x‖ := by
    have hpx_hi : ‖p - x‖ ≤ ‖y - x‖ + 1 := by linarith [norm_sub_le_norm_sub_add_norm_sub p y x]
    have hfp_hi : ‖f p - f x‖ ≤ L * (‖y - x‖ + 1) := by
      have h := hf.dist_le_mul hp_lat hx
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hpx_hi hL_pos.le)
    have htri : ‖γ t - f x‖ ≤ ‖γ t - γ (i : ℝ)‖ + ‖γ (i : ℝ) - f p‖ + ‖f p - f x‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (γ t) (γ (i : ℝ)) (f x),
        norm_sub_le_norm_sub_add_norm_sub (γ (i : ℝ)) (f p) (f x)]
    have hstep1 : ‖γ t - f x‖ ≤ (M + 2 * K + 3 * L) * ‖y - x‖ := by nlinarith
    have hcoef_le : M + 2 * K + 3 * L ≤ M * L / θ := by
      refine (by linarith : M + 2 * K + 3 * L ≤ 2 * M).trans ?_
      rw [le_div_iff₀ hθ0]; nlinarith
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _))
  -- Lower bound with optimal threshold `P = L * (θ + 3 * M / 4)`.
  let P : ℝ := L * (θ + 3 * M / 4)
  have hP_pos : 0 < P := by positivity
  have htheta_P : (M * L / θ)⁻¹ ≤ θ / P := by
    rw [inv_div]
    exact div_le_div_of_nonneg_left hθ0.le hP_pos (by dsimp only [P]; nlinarith)
  have hlo_P : (θ / P) * ‖y - x‖ ≤ ‖γ t - f x‖ := by
    rcases le_total ‖y - x‖ P with hleP | hgeP
    · calc (θ / P) * ‖y - x‖ ≤ (θ / P) * P := mul_le_mul_of_nonneg_left hleP (by positivity)
        _ = θ := div_mul_cancel₀ θ hP_pos.ne'
        _ ≤ ‖γ t - f x‖ := hsep t x hx
    · have hpx_lo : ‖y - x‖ - 1 ≤ ‖p - x‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub y p x; rw [norm_sub_rev y p] at h; linarith
      have hfp_lo : L⁻¹ * (‖y - x‖ - 1) ≤ ‖f p - f x‖ := by
        have h := hf.inv_mul_dist_le hp_lat hx; rw [dist_eq_norm, dist_eq_norm] at h
        exact (mul_le_mul_of_nonneg_left hpx_lo (inv_nonneg.mpr hL_pos.le)).trans h
      have hrev : ‖f p - f x‖ ≤ K + M / 2 + ‖γ t - f x‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (f p) (γ (i : ℝ)) (f x)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (γ (i : ℝ)) (γ t) (f x)
        rw [norm_sub_rev (f p) (γ (i : ℝ))] at h1; rw [norm_sub_rev (γ (i : ℝ)) (γ t)] at h2
        linarith
      have herr_3M4 : L⁻¹ + K + M / 2 ≤ 3 * M / 4 := by linarith [inv_le_one_of_one_le₀ hL]
      have hstep1 : L⁻¹ * ‖y - x‖ - 3 * M / 4 ≤ ‖γ t - f x‖ := by linarith
      have hid : L⁻¹ - 3 * M / (4 * P) = θ / P := by
        dsimp only [P]; field_simp [hL_pos.ne', hP_pos.ne']; ring
      have h3M4_le : 3 * M / 4 ≤ (3 * M / (4 * P)) * ‖y - x‖ := by
        calc 3 * M / 4 = (3 * M / (4 * P)) * P := by field_simp [hP_pos.ne']
          _ ≤ (3 * M / (4 * P)) * ‖y - x‖ := mul_le_mul_of_nonneg_left hgeP (by positivity)
      calc (θ / P) * ‖y - x‖ = (L⁻¹ - 3 * M / (4 * P)) * ‖y - x‖ := by rw [← hid]
        _ = L⁻¹ * ‖y - x‖ - (3 * M / (4 * P)) * ‖y - x‖ := by ring
        _ ≤ L⁻¹ * ‖y - x‖ - 3 * M / 4 := by linarith
        _ ≤ ‖γ t - f x‖ := hstep1
  exact ⟨(mul_le_mul_of_nonneg_right htheta_P (norm_nonneg _)).trans hlo_P, hup⟩

/-- Given `1 ≤ L ≤ K`, `10 * K ≤ M`, `0 < θ < 1 / 10`, a symmetrically `L`-bi-Lipschitz map `f` on
`ℤ²`, and a globally symmetrically `M`-bi-Lipschitz curve `γ : ℝ → ℝ²` satisfying
`‖γ i - f (i, 0)‖ ≤ K` for all `i : ℤ` and `θ ≤ ‖γ t - f x‖` for all `t : ℝ` and `x ∈ ℤ²`, gluing
`f` on `ℤ²` with `z ↦ γ (z 0)` on `ℝ × {1/2}` yields a symmetrically `(M * L / θ)`-bi-Lipschitz map
on `ℤ² ∪ (ℝ × {1/2})`. -/
theorem symmBiLipschitzOnWith_gluePair_horizShiftLine_zero
    {L K M θ : ℝ} (hL : 1 ≤ L) (hLK : L ≤ K) (hMK : 10 * K ≤ M)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 10)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2)
    (hγ : SymmBiLipschitzWith M γ)
    (hclose : ∀ i : ℤ, ‖γ (i : ℝ) - f !₂[(i : ℝ), 0]‖ ≤ K)
    (hsep : ∀ t : ℝ, ∀ x ∈ intLattice2, θ ≤ ‖γ t - f x‖) :
    SymmBiLipschitzOnWith (M * L / θ)
      (gluePair intLattice2 f (fun z ↦ γ (z 0)))
      (intLattice2 ∪ horizShiftLine 0) := by
  let C : ℝ := M * L / θ
  have hM_pos : 0 < M := by linarith
  have hC_pos : 0 < C := by positivity
  have hL_le_C : L ≤ C := by dsimp only [C]; rw [le_div_iff₀ hθ0]; nlinarith
  have hM_le_C : M ≤ C := by dsimp only [C]; rw [le_div_iff₀ hθ0]; nlinarith
  have hF_line : ∀ z ∈ horizShiftLine 0,
      gluePair intLattice2 f (fun w ↦ γ (w 0)) z = γ (z 0) := fun z hz ↦
    gluePair_of_notMem_left fun hz_lat ↦
      disjoint_left.mp (disjoint_intLattice2_horizShiftLine 0) hz_lat hz
  have hline_bi : SymmBiLipschitzOnWith C (fun z : EuclideanSpace ℝ (Fin 2) ↦ γ (z 0))
      (horizShiftLine 0) := by
    refine SymmBiLipschitzOnWith.mono (L := M) ?_ Subset.rfl hM_le_C
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hM_pos, fun x hx y hy ↦ ?_⟩
    have hx1 := mem_horizShiftLine_iff.mp hx
    have hy1 := mem_horizShiftLine_iff.mp hy
    have hnorm_eq : ‖x - y‖ = dist (x 0) (y 0) := by
      have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
        rw [norm_sq_eq_coords, sq_abs]; simp only [PiLp.sub_apply, hx1, hy1, sub_self, sq]; ring
      rw [Real.dist_eq]; exact sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp hsq
    rw [hnorm_eq, ← dist_eq_norm]; exact hγ.2 (x 0) (y 0)
  rw [symmBiLipschitzOnWith_iff_norm]
  refine ⟨hC_pos, fun x hx y hy ↦ ?_⟩
  rcases hx with hx_lat | hx_line <;> rcases hy with hy_lat | hy_line
  · rw [gluePair_of_mem_left hx_lat, gluePair_of_mem_left hy_lat]
    exact (symmBiLipschitzOnWith_iff_norm.mp (hf.mono Subset.rfl hL_le_C)).2 hx_lat hy_lat
  · rw [gluePair_of_mem_left hx_lat, hF_line y hy_line,
      norm_sub_rev x y, norm_sub_rev (f x) (γ (y 0))]
    exact brute_force_cross_bounds hL hLK hMK hθ0 hθ1 hf hγ hclose hsep hx_lat hy_line
  · rw [hF_line x hx_line, gluePair_of_mem_left hy_lat]
    exact brute_force_cross_bounds hL hLK hMK hθ0 hθ1 hf hγ hclose hsep hy_lat hx_line
  · rw [hF_line x hx_line, hF_line y hy_line]
    exact (symmBiLipschitzOnWith_iff_norm.mp hline_bi).2 hx_line hy_line

/-! ### Multi-Strip Reduction from Single Horizontal Lines -/

private lemma cross_horizShiftLine_bounds {L : ℝ} {T : ℕ}
    (hL : 1 ≤ L) (hT : (10 : ℝ) ^ 40 * L ^ 16 ≤ (T : ℝ))
    {f F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2) (hF_eq : EqOn F f intLattice2)
    (hF_line_lat : ∀ i : ℤ,
      SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F
        (intLattice2 ∪ horizShiftLine ((T : ℤ) * i)))
    {i j : ℤ} (hij : i ≠ j)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ horizShiftLine ((T : ℤ) * i)) (hy : y ∈ horizShiftLine ((T : ℤ) * j)) :
    ((10 : ℝ) ^ 24 * L ^ 11)⁻¹ * ‖x - y‖ ≤ ‖F x - F y‖ ∧
      ‖F x - F y‖ ≤ ((10 : ℝ) ^ 24 * L ^ 11) * ‖x - y‖ := by
  let J : ℝ := (10 : ℝ) ^ 39 * L ^ 15
  let K : ℝ := (10 : ℝ) ^ 24 * L ^ 11
  have h10_1 : (1 : ℝ) ≤ 10 := by norm_num
  have hJ_one : 1 ≤ J := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h10_1) (one_le_pow₀ hL)
  have hK_pos : 0 < K := by positivity
  have h2L_le_K : 2 * L ≤ K := by
    have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ 24 :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 1).trans (pow_le_pow_right₀ h10_1 (by decide))
    have hLp : L ≤ L ^ 11 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 11)
    exact mul_le_mul h2 hLp (by positivity) (by positivity)
  have hTR_nn : 0 ≤ (T : ℝ) := by positivity
  have hxy_ge : 10 * L * J ≤ ‖x - y‖ := by
    have h1 : (x - y) 1 = (T : ℝ) * ((i : ℝ) - (j : ℝ)) := by
      simp only [PiLp.sub_apply, mem_horizShiftLine_iff.mp hx, mem_horizShiftLine_iff.mp hy]
      push_cast; ring
    calc 10 * L * J = (10 : ℝ) ^ 40 * L ^ 16 := by dsimp only [J]; ring
      _ ≤ (T : ℝ) * 1 := by rw [mul_one]; exact hT
      _ ≤ (T : ℝ) * |(i : ℝ) - (j : ℝ)| :=
          mul_le_mul_of_nonneg_left (one_le_abs_sub_int_cast hij) hTR_nn
      _ = |(x - y) 1| := by rw [h1, abs_mul, abs_of_nonneg hTR_nn]
      _ ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 1
  have hnear : ∀ (m : ℤ) {z : EuclideanSpace ℝ (Fin 2)}, z ∈ horizShiftLine ((T : ℤ) * m) →
      ∃ w ∈ intLattice2, ‖z - w‖ ≤ 1 ∧ ‖F z - f w‖ ≤ J := by
    intro m z hz
    let w : EuclideanSpace ℝ (Fin 2) := !₂[((⌊z 0 + 1 / 2⌋ : ℤ) : ℝ), (((T : ℤ) * m : ℤ) : ℝ)]
    have hw_lat : w ∈ intLattice2 := intPt_mem_intLattice2 ⌊z 0 + 1 / 2⌋ ((T : ℤ) * m)
    have hzw : ‖z - w‖ ≤ 1 := by
      refine (norm_le_add_abs_coords (z - w)).trans ?_
      have hc0 : |(z - w) 0| ≤ 1 / 2 := by
        rw [show (z - w) 0 = z 0 - ((⌊z 0 + 1 / 2⌋ : ℤ) : ℝ) by simp [w], abs_sub_comm]
        exact abs_floor_add_half_sub_le (z 0)
      have hc1 : (z - w) 1 = 1 / 2 := by
        simp only [PiLp.sub_apply, mem_horizShiftLine_iff.mp hz, w, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      rw [hc1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hFzw : ‖F z - f w‖ ≤ J := by
      have h := (hF_line_lat m).dist_le_mul (mem_union_right _ hz) (mem_union_left _ hw_lat)
      rw [hF_eq hw_lat, dist_eq_norm, dist_eq_norm] at h
      exact h.trans (by nlinarith)
    exact ⟨w, hw_lat, hzw, hFzw⟩
  obtain ⟨u, hu_lat, hxu, hFx_fu⟩ := hnear i hx
  obtain ⟨v, hv_lat, hyv, hFy_fv⟩ := hnear j hy
  have huv_hi : ‖u - v‖ ≤ ‖x - y‖ + 2 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub u x v; rw [norm_sub_rev u x] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub x y v]
  have huv_lo : ‖x - y‖ - 2 ≤ ‖u - v‖ := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub u v y; rw [norm_sub_rev v y] at h2
    linarith [norm_sub_le_norm_sub_add_norm_sub x u y]
  have hf_hi : ‖f u - f v‖ ≤ L * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul hu_lat hv_lat
  have hf_lo : ‖u - v‖ ≤ L * ‖f u - f v‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul_dist_image hu_lat hv_lat
  have hLJ_one : 1 ≤ L * J := one_le_mul_of_one_le_of_one_le hL hJ_one
  refine ⟨(inv_mul_le_iff₀ hK_pos).mpr ?_, ?_⟩
  · have hrev : ‖f u - f v‖ ≤ 2 * J + ‖F x - F y‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (f u) (F x) (f v)
      rw [norm_sub_rev (f u) (F x)] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub (F x) (F y) (f v)]
    have hstep : ‖x - y‖ ≤ (2 * L) * ‖F x - F y‖ := by nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right h2L_le_K (norm_nonneg _))
  · have htri : ‖F x - F y‖ ≤ 2 * J + ‖f u - f v‖ := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f u) (f v) (F y)
      rw [norm_sub_rev (f v) (F y)] at h2
      linarith [norm_sub_le_norm_sub_add_norm_sub (F x) (f u) (F y)]
    have hstep : ‖F x - F y‖ ≤ (2 * L) * ‖x - y‖ := by nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right h2L_le_K (norm_nonneg _))

private lemma empty_inter_of_frontier_subset
    {A A' B B' : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_open : IsOpen A) (hA'_open : IsOpen A') (hB_open : IsOpen B) (hB'_open : IsOpen B')
    (hAA' : Disjoint A A') (hBB' : Disjoint B B') (hA'_ne : A'.Nonempty)
    (hfrA : frontier A ⊆ B') (hfrB : frontier B ⊆ A') :
    A ∩ B = ∅ := by
  have hclosed : IsClosed (A ∩ B) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hzA : z ∈ closure A := closure_mono inter_subset_left hz
    have hzB : z ∈ closure B := closure_mono inter_subset_right hz
    refine ⟨?_, ?_⟩
    · by_contra hz_notA
      obtain ⟨w, hwB', hwB⟩ :=
        mem_closure_iff.mp hzB B' hB'_open (hfrA ⟨hzA, by rwa [hA_open.interior_eq]⟩)
      exact hBB'.notMem_of_mem_left hwB hwB'
    · by_contra hz_notB
      obtain ⟨w, hwA', hwA⟩ :=
        mem_closure_iff.mp hzA A' hA'_open (hfrB ⟨hzB, by rwa [hB_open.interior_eq]⟩)
      exact hAA'.notMem_of_mem_left hwA hwA'
  rcases (A ∩ B).eq_empty_or_nonempty with hemp | hne
  · exact hemp
  · have huniv : A ∩ B = univ := IsClopen.eq_univ ⟨hclosed, hA_open.inter hB_open⟩ hne
    obtain ⟨w, hwA'⟩ := hA'_ne
    exact (hAA'.notMem_of_mem_left ((huniv ▸ mem_univ w : w ∈ A ∩ B).1) hwA').elim

private lemma continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [simpa using hf; simpa using hg]

private lemma isPathConnected_inter_planarUpperHalfPlane
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_pconn : IsPathConnected Ω)
    (hΩ_axis : ∀ s : ℝ, (!₂[s, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ Ω)
    (hne : (Ω ∩ planarUpperHalfPlane).Nonempty) :
    IsPathConnected (Ω ∩ planarUpperHalfPlane) := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hΩ_pconn.joinedIn a ha.1 b hb.1
  have hcont0 : Continuous (fun t : unitInterval ↦ |γ t 0|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).comp γ.continuous)
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ.image hcont0).bddAbove
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hγ0_mem : ∀ t : unitInterval, γ t 0 ∈ Icc (-M) M := fun t ↦
    abs_le.mp ((hM₀ (mem_image_of_mem _ (mem_univ t))).trans (le_max_left M₀ 0))
  have hrad : ∀ s ∈ Icc (-M) M,
      ∃ r : ℝ, 0 < r ∧ ball (!₂[s, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) (2 * r) ⊆ Ω := fun s _ ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open !₂[s, 0] (hΩ_axis s)
    exact ⟨ε / 2, half_pos hε, by simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hball⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨G, hG_cov⟩ := isCompact_Icc.elim_nhds_subcover'
    (fun s hs ↦ Ioo (s - r s hs) (s + r s hs))
    (fun s hs ↦ Ioo_mem_nhds (by linarith [hr_pos s hs]) (by linarith [hr_pos s hs]))
  have hG_ne : G.Nonempty := by
    obtain ⟨x, hxG, -⟩ := mem_iUnion₂.mp (hG_cov (⟨by linarith, hM_nn⟩ : (0 : ℝ) ∈ Icc (-M) M))
    exact ⟨x, hxG⟩
  let δ₁ : ℝ := G.inf' hG_ne (fun x ↦ r x.1 x.2)
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hG_ne).mpr fun x _ ↦ hr_pos x.1 x.2
  have hm_pos : 0 < min δ₁ (min (a 1) (b 1)) :=
    lt_min hδ₁_pos (lt_min (mem_planarUpperHalfPlane_iff.mp ha.2)
      (mem_planarUpperHalfPlane_iff.mp hb.2))
  let δ : ℝ := min δ₁ (min (a 1) (b 1)) / 2
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_δ₁ : δ < δ₁ := (half_lt_self hm_pos).trans_le (min_le_left _ _)
  have hδ_le_a : δ ≤ a 1 :=
    (half_lt_self hm_pos).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_b : δ ≤ b 1 :=
    (half_lt_self hm_pos).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hband_in_Ω : ∀ s ∈ Icc (-M) M, (!₂[s, δ] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
    intro s hs
    obtain ⟨x, hxG, hs_lo, hs_hi⟩ := mem_iUnion₂.mp (hG_cov hs)
    have hδ_lt_rx : δ < r x.1 x.2 := hδ_lt_δ₁.trans_le (Finset.inf'_le _ hxG)
    refine hr_sub x.1 x.2 (mem_ball.mpr ?_)
    rw [dist_eq_norm]
    have hle := norm_le_add_abs_coords ((!₂[s, δ] : EuclideanSpace ℝ (Fin 2)) - !₂[x.1, 0])
    have hc0 : |s - x.1| < r x.1 x.2 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, abs_of_pos hδ_pos] at hle
    linarith
  let γ' : Path a b :=
    { toFun := fun t ↦ !₂[γ t 0, max (γ t 1) δ]
      continuous_toFun := continuous_vec2
        ((PiLp.continuous_apply 2 _ 0).comp γ.continuous)
        (((PiLp.continuous_apply 2 _ 1).comp γ.continuous).max continuous_const)
      source' := by ext c; fin_cases c <;> simp [γ.source, max_eq_left hδ_le_a]
      target' := by ext c; fin_cases c <;> simp [γ.target, max_eq_left hδ_le_b] }
  refine ⟨γ', fun t ↦ ⟨?_, hδ_pos.trans_le (le_max_right (γ t 1) δ)⟩⟩
  rcases le_total (γ t 1) δ with hle | hge
  · change (!₂[γ t 0, max (γ t 1) δ] : EuclideanSpace ℝ (Fin 2)) ∈ Ω
    rw [max_eq_right hle]; exact hband_in_Ω (γ t 0) (hγ0_mem t)
  · have heq : (!₂[γ t 0, max (γ t 1) δ] : EuclideanSpace ℝ (Fin 2)) = γ t := by
      rw [max_eq_left hge]; ext c; fin_cases c <;> simp
    change (!₂[γ t 0, max (γ t 1) δ] : EuclideanSpace ℝ (Fin 2)) ∈ Ω
    rw [heq]; exact hγ t

/-- **Multi-strip reduction from single horizontal lines**: given `1 ≤ L`, a strip height `T : ℕ`
with `10 ^ 40 * L ^ 16 ≤ T`, a symmetrically `L`-bi-Lipschitz map `f` on `ℤ²`, and single-line
extensions `Fk` on `ℤ² ∪ (ℝ × {k + 1/2})` for all `k : ℤ` that are
`(10 ^ 39 * L ^ 15)`-bi-Lipschitz on `ℤ² ∪ (ℝ × {k + 1/2})`, `(10 ^ 24 * L ^ 11)`-bi-Lipschitz on
`ℝ × {k + 1/2}`, agree with `f` on `ℤ²`, and preserve complement connected components on `ℤ²`,
there exist an extension `F` of `f` on `ℤ² ∪ (ℝ × (T ℤ + 1/2))` and pairwise disjoint open
connected domains `V : ℤ → Set ℝ²` such that `F` is `(10 ^ 39 * L ^ 15)`-bi-Lipschitz on
`ℤ² ∪ (ℝ × (T ℤ + 1/2))` and `(10 ^ 24 * L ^ 11)`-bi-Lipschitz on `ℝ × (T ℤ + 1/2)`, each `V i` is
the unique open connected subset of `ℝ²` with frontier `F '' stripBoundaryLines T i`, and
`f '' (ℤ² ∩ horizClosedStrip T i) ⊆ V i` for every `i : ℤ`. -/
theorem exists_strips_extension_of_one_horizontal_line
    {L : ℝ} {T : ℕ} (hL : 1 ≤ L) (hT : (10 : ℝ) ^ 40 * L ^ 16 ≤ (T : ℝ))
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2)
    (hone : ∀ k : ℤ,
      ∃ Fk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) Fk (intLattice2 ∪ horizShiftLine k) ∧
        EqOn Fk f intLattice2 ∧
        SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) Fk (horizShiftLine k) ∧
        ∀ x ∈ intLattice2, ∀ y ∈ intLattice2,
          (connectedComponentIn (horizShiftLine k)ᶜ x =
              connectedComponentIn (horizShiftLine k)ᶜ y ↔
            connectedComponentIn (Fk '' horizShiftLine k)ᶜ (f x) =
              connectedComponentIn (Fk '' horizShiftLine k)ᶜ (f y))) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : ℤ → Set (EuclideanSpace ℝ (Fin 2))),
      SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizGridLines T) ∧
      EqOn F f intLattice2 ∧
      SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizGridLines T) ∧
      (∀ i : ℤ,
        IsOpen (V i) ∧ IsConnected (V i) ∧
        frontier (V i) = F '' stripBoundaryLines T i ∧
        ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
          IsOpen W → IsConnected W → frontier W = F '' stripBoundaryLines T i → W = V i) ∧
      Pairwise (fun i j : ℤ ↦ Disjoint (V i) (V j)) ∧
      (∀ i : ℤ, f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ V i) := by
  let J : ℝ := (10 : ℝ) ^ 39 * L ^ 15
  let K : ℝ := (10 : ℝ) ^ 24 * L ^ 11
  have h10_1 : (1 : ℝ) ≤ 10 := by norm_num
  have hK_pos : 0 < K := by positivity
  have hJ_pos : 0 < J := by positivity
  have hKJ : K ≤ J :=
    mul_le_mul (pow_le_pow_right₀ h10_1 (by decide : 24 ≤ 39))
      (pow_le_pow_right₀ hL (by decide : 11 ≤ 15)) (by positivity) (by positivity)
  have hTR_one : (1 : ℝ) ≤ (T : ℝ) :=
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h10_1) (one_le_pow₀ hL)).trans hT
  have hT_pos : 0 < T := by exact_mod_cast (zero_lt_one.trans_le hTR_one)
  have hTZ_pos : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT_pos
  choose F_line hFl_all hFl_eq hFl_line hFl_comp using fun i : ℤ ↦ hone ((T : ℤ) * i)
  let A : ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ intLattice2 ∪ horizShiftLine ((T : ℤ) * i)
  have hcompat : PairwiseEqOn A F_line := by
    rw [pairwiseEqOn_iff]; intro i j x hxi hxj
    by_cases hx_lat : x ∈ intLattice2
    · rw [hFl_eq i hx_lat, hFl_eq j hx_lat]
    · by_cases hij : i = j
      · subst hij; rfl
      · exact (disjoint_left.mp
          (disjoint_horizShiftLine (mul_right_injective₀ hTZ_pos.ne' |>.ne hij))
          (hxi.resolve_left hx_lat) (hxj.resolve_left hx_lat)).elim
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := glueFamily A F_line f
  have hF_on_A : ∀ i : ℤ, EqOn F (F_line i) (A i) := fun i _ hx ↦ glueFamily_of_mem hcompat hx
  have hF_eq : EqOn F f intLattice2 :=
    fun x hx ↦ (hF_on_A 0 (mem_union_left _ hx)).trans (hFl_eq 0 hx)
  have hF_line_lat : ∀ i : ℤ, SymmBiLipschitzOnWith J F (A i) :=
    fun i ↦ (hFl_all i).congr (hF_on_A i).symm
  have hF_single : ∀ i : ℤ, SymmBiLipschitzOnWith K F (horizShiftLine ((T : ℤ) * i)) :=
    fun i ↦ (hFl_line i).congr ((hF_on_A i).mono subset_union_right).symm
  -- Step 1: Metric bounds on `horizGridLines T` and `intLattice2 ∪ horizGridLines T`.
  have hF_grid : SymmBiLipschitzOnWith K F (horizGridLines T) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hK_pos, fun x hx y hy ↦ ?_⟩
    rw [horizGridLines_eq_iUnion_horizShiftLine, mem_iUnion] at hx hy
    obtain ⟨i, hxi⟩ := hx; obtain ⟨j, hyj⟩ := hy
    by_cases hij : i = j
    · subst hij; exact (symmBiLipschitzOnWith_iff_norm.mp (hF_single i)).2 hxi hyj
    · exact cross_horizShiftLine_bounds hL hT hf hF_eq hF_line_lat hij hxi hyj
  have hF_all : SymmBiLipschitzOnWith J F (intLattice2 ∪ horizGridLines T) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hJ_pos, fun x hx y hy ↦ ?_⟩
    rcases hx with hx_lat | hx_grid <;> rcases hy with hy_lat | hy_grid
    · exact (symmBiLipschitzOnWith_iff_norm.mp (hF_line_lat 0)).2
        (mem_union_left _ hx_lat) (mem_union_left _ hy_lat)
    · obtain ⟨j, hyj⟩ := mem_iUnion.mp (horizGridLines_eq_iUnion_horizShiftLine T ▸ hy_grid)
      exact (symmBiLipschitzOnWith_iff_norm.mp (hF_line_lat j)).2
        (mem_union_left _ hx_lat) (mem_union_right _ hyj)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (horizGridLines_eq_iUnion_horizShiftLine T ▸ hx_grid)
      exact (symmBiLipschitzOnWith_iff_norm.mp (hF_line_lat i)).2
        (mem_union_right _ hxi) (mem_union_left _ hy_lat)
    · exact (symmBiLipschitzOnWith_iff_norm.mp (hF_grid.mono Subset.rfl hKJ)).2 hx_grid hy_grid
  -- Step 2: Curve images `C k`, planar separation, and oriented components `U_minus k`, `U_plus k`.
  let C : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ F '' horizShiftLine ((T : ℤ) * k)
  have hC_eq_Fl : ∀ k : ℤ, C k = F_line k '' horizShiftLine ((T : ℤ) * k) :=
    fun k ↦ image_congr ((hF_on_A k).mono subset_union_right)
  let ξ : ℤ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun k t ↦ F !₂[t, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2]
  have hξ_mem : ∀ (k : ℤ) (t : ℝ),
      (!₂[t, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
        horizShiftLine ((T : ℤ) * k) := fun k t ↦ by simp
  have hrange_ξ : ∀ k : ℤ, range (ξ k) = C k := fun k ↦ by
    ext p; simp only [ξ, C, mem_range, mem_image, mem_horizShiftLine_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨!₂[t, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2], by simp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z 0, congrArg F (by ext c; fin_cases c <;> simp [hz])⟩
  have hξ_bi : ∀ k : ℤ, SymmBiLipschitzWith K (ξ k) := fun k ↦ by
    rw [symmBiLipschitzWith_iff_norm]
    refine ⟨hK_pos, fun s t ↦ ?_⟩
    have h := (symmBiLipschitzOnWith_iff_norm.mp (hF_single k)).2 (hξ_mem k s) (hξ_mem k t)
    have hnorm :
        ‖(!₂[s, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2] : EuclideanSpace ℝ (Fin 2)) -
            !₂[t, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2]‖ = ‖s - t‖ := by
      have hsq :
          ‖(!₂[s, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2] : EuclideanSpace ℝ (Fin 2)) -
              !₂[t, (((T : ℤ) * k : ℤ) : ℝ) + 1 / 2]‖ ^ 2 = |s - t| ^ 2 := by
        rw [norm_sq_eq_coords, sq_abs]; simp
      rw [Real.norm_eq_abs]; exact sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp hsq
    simpa only [ξ, hnorm] using h
  have hf_not_C : ∀ (k : ℤ) {x : EuclideanSpace ℝ (Fin 2)}, x ∈ intLattice2 → f x ∈ (C k)ᶜ := by
    intro k x hx ⟨z, hz, hFz⟩
    rw [← hF_eq hx] at hFz
    have hxz : z = x := hF_all.injOn
      (mem_union_right _ (horizGridLines_eq_iUnion_horizShiftLine T ▸ mem_iUnion.mpr ⟨k, hz⟩))
      (mem_union_left _ hx) hFz
    exact disjoint_left.mp (disjoint_intLattice2_horizShiftLine ((T : ℤ) * k)) hx (hxz ▸ hz)
  have hC_disj : ∀ {k j : ℤ}, k ≠ j → Disjoint (C k) (C j) := fun {k j} hkj ↦ by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hFy⟩
    have hxy : x = y := hF_grid.injOn
      (horizGridLines_eq_iUnion_horizShiftLine T ▸ mem_iUnion.mpr ⟨k, hx⟩)
      (horizGridLines_eq_iUnion_horizShiftLine T ▸ mem_iUnion.mpr ⟨j, hy⟩) hFy.symm
    exact disjoint_left.mp
      (disjoint_horizShiftLine (mul_right_injective₀ hTZ_pos.ne' |>.ne hkj)) hx (hxy ▸ hy)
  let p_minus : ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ !₂[((0 : ℤ) : ℝ), (((T : ℤ) * k : ℤ) : ℝ)]
  let p_plus : ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ !₂[((0 : ℤ) : ℝ), (((T : ℤ) * k + 1 : ℤ) : ℝ)]
  have hp_minus_lat : ∀ k : ℤ, p_minus k ∈ intLattice2 :=
    fun k ↦ intPt_mem_intLattice2 0 ((T : ℤ) * k)
  have hp_plus_lat : ∀ k : ℤ, p_plus k ∈ intLattice2 :=
    fun k ↦ intPt_mem_intLattice2 0 ((T : ℤ) * k + 1)
  let U_minus : ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ connectedComponentIn (C k)ᶜ (f (p_minus k))
  let U_plus : ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ connectedComponentIn (C k)ᶜ (f (p_plus k))
  have hU_props : ∀ k : ℤ,
      IsOpen (U_minus k) ∧ IsOpen (U_plus k) ∧
      IsConnected (U_minus k) ∧ IsConnected (U_plus k) ∧
      Disjoint (U_minus k) (U_plus k) ∧
      U_minus k ∪ U_plus k = (C k)ᶜ ∧
      frontier (U_minus k) = C k ∧ frontier (U_plus k) = C k := fun k ↦ by
    obtain ⟨-, -, W1, W2, -, -, hW1_open, hW2_open, hW1_conn, hW2_conn, -, -, -, -,
      hW_disj, hW_union, hfr1, hfr2⟩ := exists_compl_components_of_symmBiLipschitzWith (hξ_bi k)
    rw [hrange_ξ k] at hW_union hfr1 hfr2
    have hcomp_ne : U_minus k ≠ U_plus k := fun heq ↦ by
      dsimp only [U_minus, U_plus] at heq
      rw [hC_eq_Fl k, ← hFl_comp k (p_minus k) (hp_minus_lat k) (p_plus k) (hp_plus_lat k),
        connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2
          (hp_minus_lat k) (hp_plus_lat k)] at heq
      have hm1 := (intPt_coord_one_lt_add_half_iff 0 ((T : ℤ) * k) ((T : ℤ) * k)).mpr le_rfl
      have hp1 := (add_half_lt_intPt_coord_one_iff 0 ((T : ℤ) * k + 1) ((T : ℤ) * k)).mpr le_rfl
      rcases heq with ⟨-, hbad⟩ | ⟨hbad, -⟩ <;>
        (dsimp only [p_minus, p_plus] at hbad; linarith)
    have hpm_in : f (p_minus k) ∈ W1 ∪ W2 := hW_union.symm ▸ hf_not_C k (hp_minus_lat k)
    have hpp_in : f (p_plus k) ∈ W1 ∪ W2 := hW_union.symm ▸ hf_not_C k (hp_plus_lat k)
    have hEq1 : ∀ q ∈ W1, connectedComponentIn (C k)ᶜ q = W1 := fun q hq ↦ by
      rw [← hW_union]
      exact eq_connectedComponentIn_of_open_partition hW1_open hW2_open hW1_conn.isPreconnected
        hW_disj hq
    have hEq2 : ∀ q ∈ W2, connectedComponentIn (C k)ᶜ q = W2 := fun q hq ↦ by
      rw [← hW_union, union_comm]
      exact eq_connectedComponentIn_of_open_partition hW2_open hW1_open hW2_conn.isPreconnected
        hW_disj.symm hq
    rcases hpm_in with hm1 | hm2 <;> rcases hpp_in with hp1 | hp2
    · exact (hcomp_ne ((hEq1 _ hm1).trans (hEq1 _ hp1).symm)).elim
    · rw [show U_minus k = W1 from hEq1 _ hm1, show U_plus k = W2 from hEq2 _ hp2]
      exact ⟨hW1_open, hW2_open, hW1_conn, hW2_conn, hW_disj, hW_union, hfr1, hfr2⟩
    · rw [show U_minus k = W2 from hEq2 _ hm2, show U_plus k = W1 from hEq1 _ hp1]
      exact ⟨hW2_open, hW1_open, hW2_conn, hW1_conn, hW_disj.symm, union_comm W2 W1 ▸ hW_union,
        hfr2, hfr1⟩
    · exact (hcomp_ne ((hEq2 _ hm2).trans (hEq2 _ hp2).symm)).elim
  have hlat_in_minus : ∀ (k m n : ℤ), n ≤ (T : ℤ) * k →
      f !₂[(m : ℝ), (n : ℝ)] ∈ U_minus k := fun k m n hn ↦ by
    have hx_lat := intPt_mem_intLattice2 m n
    have hsame : connectedComponentIn (C k)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) = U_minus k := by
      dsimp only [U_minus]
      rw [hC_eq_Fl k, ← hFl_comp k _ hx_lat (p_minus k) (hp_minus_lat k),
        connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2 hx_lat (hp_minus_lat k)]
      exact Or.inl ⟨(intPt_coord_one_lt_add_half_iff m n ((T : ℤ) * k)).mpr hn,
        (intPt_coord_one_lt_add_half_iff 0 ((T : ℤ) * k) ((T : ℤ) * k)).mpr le_rfl⟩
    exact hsame ▸ mem_connectedComponentIn (hf_not_C k hx_lat)
  have hlat_in_plus : ∀ (k m n : ℤ), (T : ℤ) * k + 1 ≤ n →
      f !₂[(m : ℝ), (n : ℝ)] ∈ U_plus k := fun k m n hn ↦ by
    have hx_lat := intPt_mem_intLattice2 m n
    have hsame : connectedComponentIn (C k)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) = U_plus k := by
      dsimp only [U_plus]
      rw [hC_eq_Fl k, ← hFl_comp k _ hx_lat (p_plus k) (hp_plus_lat k),
        connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2 hx_lat (hp_plus_lat k)]
      exact Or.inr ⟨(add_half_lt_intPt_coord_one_iff m n ((T : ℤ) * k)).mpr hn,
        (add_half_lt_intPt_coord_one_iff 0 ((T : ℤ) * k + 1) ((T : ℤ) * k)).mpr le_rfl⟩
    exact hsame ▸ mem_connectedComponentIn (hf_not_C k hx_lat)
  -- Step 3: Monotonicity and nesting across levels `k < j`.
  have horder : ∀ {k j : ℤ}, k < j →
      C k ⊆ U_minus j ∧ C j ⊆ U_plus k ∧ U_minus k ⊆ U_minus j ∧ U_plus j ⊆ U_plus k := by
    intro k j hkj
    obtain ⟨hUm_k_o, hUp_k_o, hUm_k_c, hUp_k_c, hdisj_k, hunion_k, hfr_mk, hfr_pk⟩ := hU_props k
    obtain ⟨hUm_j_o, hUp_j_o, hUm_j_c, hUp_j_c, hdisj_j, hunion_j, hfr_mj, hfr_pj⟩ := hU_props j
    have hTk_lt_Tj : (T : ℤ) * k + 1 ≤ (T : ℤ) * j := by
      linarith [Int.mul_le_mul_of_nonneg_left (by omega : k + 1 ≤ j) hTZ_pos.le]
    have hx1 : f (p_minus k) ∈ U_minus k ∩ U_minus j :=
      ⟨hlat_in_minus k 0 ((T : ℤ) * k) le_rfl, hlat_in_minus j 0 ((T : ℤ) * k) (by omega)⟩
    have hx2 : f (p_plus k) ∈ U_plus k ∩ U_minus j :=
      ⟨hlat_in_plus k 0 ((T : ℤ) * k + 1) le_rfl, hlat_in_minus j 0 ((T : ℤ) * k + 1) hTk_lt_Tj⟩
    have hx3 : f (p_plus j) ∈ U_plus k ∩ U_plus j :=
      ⟨hlat_in_plus k 0 ((T : ℤ) * j + 1) (by omega), hlat_in_plus j 0 ((T : ℤ) * j + 1) le_rfl⟩
    have hCk_conn : IsConnected (C k) := hrange_ξ k ▸ isConnected_range (hξ_bi k).continuous
    have hCj_conn : IsConnected (C j) := hrange_ξ j ▸ isConnected_range (hξ_bi j).continuous
    have hCk_sub : C k ⊆ U_minus j ∪ U_plus j :=
      fun z hz ↦ hunion_j.symm ▸ (hC_disj hkj.ne).notMem_of_mem_left hz
    have hCj_sub : C j ⊆ U_minus k ∪ U_plus k :=
      fun z hz ↦ hunion_k.symm ▸ (hC_disj hkj.ne.symm).notMem_of_mem_left hz
    have hCk_or := hCk_conn.isPreconnected.subset_or_subset hUm_j_o hUp_j_o hdisj_j hCk_sub
    have hCj_or := hCj_conn.isPreconnected.subset_or_subset hUm_k_o hUp_k_o hdisj_k hCj_sub
    have hCk_in : C k ⊆ U_minus j ∧ C j ⊆ U_plus k := by
      rcases hCk_or with h1 | h2 <;> rcases hCj_or with h3 | h4
      · have hemp := empty_inter_of_frontier_subset hUp_k_o hUm_k_o hUp_j_o hUm_j_o
          hdisj_k.symm hdisj_j.symm hUm_k_c.nonempty (hfr_pk.trans_subset h1)
          (hfr_pj.trans_subset h3)
        exact (mem_empty_iff_false (f (p_plus j)) |>.mp (hemp ▸ hx3)).elim
      · exact ⟨h1, h4⟩
      · have hemp := empty_inter_of_frontier_subset hUp_k_o hUm_k_o hUm_j_o hUp_j_o
          hdisj_k.symm hdisj_j hUm_k_c.nonempty (hfr_pk.trans_subset h2) (hfr_mj.trans_subset h3)
        exact (mem_empty_iff_false (f (p_plus k)) |>.mp (hemp ▸ hx2)).elim
      · have hemp := empty_inter_of_frontier_subset hUm_k_o hUp_k_o hUm_j_o hUp_j_o
          hdisj_k hdisj_j hUp_k_c.nonempty (hfr_mk.trans_subset h2) (hfr_mj.trans_subset h4)
        exact (mem_empty_iff_false (f (p_minus k)) |>.mp (hemp ▸ hx1)).elim
    have hemp_cross : U_minus k ∩ U_plus j = ∅ :=
      empty_inter_of_frontier_subset hUm_k_o hUp_k_o hUp_j_o hUm_j_o hdisj_k hdisj_j.symm
        hUp_k_c.nonempty (hfr_mk.trans_subset hCk_in.1) (hfr_pj.trans_subset hCk_in.2)
    refine ⟨hCk_in.1, hCk_in.2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hz_in : z ∈ U_minus j ∪ U_plus j :=
        hunion_j.symm ▸ fun h ↦ hdisj_k.notMem_of_mem_left hz (hCk_in.2 h)
      exact hz_in.resolve_right fun hz_up ↦
        mem_empty_iff_false z |>.mp (hemp_cross ▸ ⟨hz, hz_up⟩)
    · have hz_in : z ∈ U_minus k ∪ U_plus k :=
        hunion_k.symm ▸ fun h ↦ hdisj_j.notMem_of_mem_right hz (hCk_in.1 h)
      exact hz_in.resolve_left fun hz_um ↦
        mem_empty_iff_false z |>.mp (hemp_cross ▸ ⟨hz_um, hz⟩)
  -- Step 4: Define `V i := U_plus (i - 1) ∩ U_minus i` and verify all strip properties.
  let V : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ U_plus (i - 1) ∩ U_minus i
  have hV_open : ∀ i : ℤ, IsOpen (V i) := fun i ↦ (hU_props (i - 1)).2.1.inter (hU_props i).1
  have hV_ne : ∀ i : ℤ, (V i).Nonempty := fun i ↦ by
    have hlt : (T : ℤ) * (i - 1) + 1 ≤ (T : ℤ) * i := by
      linarith [show (T : ℤ) * (i - 1) + 1 = (T : ℤ) * i - (T : ℤ) + 1 by ring]
    exact ⟨f (p_plus (i - 1)), hlat_in_plus (i - 1) 0 ((T : ℤ) * (i - 1) + 1) le_rfl,
      hlat_in_minus i 0 ((T : ℤ) * (i - 1) + 1) hlt⟩
  have hV_fr : ∀ i : ℤ, frontier (V i) = F '' stripBoundaryLines T i := fun i ↦ by
    rw [stripBoundaryLines_def, image_union]
    change frontier (V i) = C (i - 1) ∪ C i
    obtain ⟨-, hUp_o, -, -, -, hunion_im1, -, hfr_up⟩ := hU_props (i - 1)
    obtain ⟨hUm_o, -, -, -, -, hunion_i, hfr_um, -⟩ := hU_props i
    obtain ⟨hC_im1_in, hC_i_in, -, -⟩ := horder (by omega : i - 1 < i)
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset (fun z hz ↦ ?_) (fun z hz ↦ ?_))
    · have hz_not_V : z ∉ V i := fun hzV ↦ hz.2 ((hV_open i).interior_eq.symm ▸ hzV)
      have hz_cl1 : z ∈ closure (U_plus (i - 1)) := closure_mono inter_subset_left hz.1
      have hz_cl2 : z ∈ closure (U_minus i) := closure_mono inter_subset_right hz.1
      by_contra hnot; rw [mem_union, not_or] at hnot
      have hz1 : z ∈ U_plus (i - 1) := by
        by_contra h1; exact hnot.1 (hfr_up ▸ ⟨hz_cl1, by rwa [hUp_o.interior_eq]⟩)
      have hz2 : z ∈ U_minus i := by
        by_contra h2; exact hnot.2 (hfr_um ▸ ⟨hz_cl2, by rwa [hUm_o.interior_eq]⟩)
      exact hz_not_V ⟨hz1, hz2⟩
    · refine ⟨mem_closure_iff.mpr fun O hO hzO ↦ ?_, fun hz_int ↦
          (hunion_im1 ▸ mem_union_right _ (interior_subset hz_int).1 : z ∈ (C (i - 1))ᶜ) hz⟩
      obtain ⟨w, hw_inter, hw_up⟩ := mem_closure_iff.mp ((hfr_up ▸ hz).1) (O ∩ U_minus i)
        (hO.inter hUm_o) ⟨hzO, hC_im1_in hz⟩
      exact ⟨w, hw_inter.1, hw_up, hw_inter.2⟩
    · refine ⟨mem_closure_iff.mpr fun O hO hzO ↦ ?_, fun hz_int ↦
          (hunion_i ▸ mem_union_left _ (interior_subset hz_int).2 : z ∈ (C i)ᶜ) hz⟩
      obtain ⟨w, hw_inter, hw_um⟩ := mem_closure_iff.mp ((hfr_um ▸ hz).1) (O ∩ U_plus (i - 1))
        (hO.inter hUp_o) ⟨hzO, hC_i_in hz⟩
      exact ⟨w, hw_inter.1, hw_inter.2, hw_um⟩
  have hV_conn : ∀ i : ℤ, IsConnected (V i) := fun i ↦ by
    obtain ⟨-, -, hUm_im1_c, hUp_im1_c, -, hunion_im1, -, -⟩ := hU_props (i - 1)
    obtain ⟨hUm_i_o, -, hUm_i_c, -, -, -, -, -⟩ := hU_props i
    obtain ⟨hC_im1_in, -, -, -⟩ := horder (by omega : i - 1 < i)
    obtain ⟨Φ, -, -, hΦ_line, -, hΦ_up⟩ :=
      exists_kovalev_straightening (hξ_bi (i - 1)) hUm_im1_c hUp_im1_c
        (by rw [hrange_ξ (i - 1)]; exact hunion_im1)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Φ '' U_minus i
    have hΩ_open : IsOpen Ω := Φ.isOpen_image.mpr hUm_i_o
    have hΩ_pconn : IsPathConnected Ω :=
      (hΩ_open.isConnected_iff_isPathConnected).mp (hUm_i_c.image Φ Φ.continuous.continuousOn)
    have hΩ_axis : ∀ s : ℝ, (!₂[s, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := fun s ↦ by
      rw [← hΦ_line s]
      exact mem_image_of_mem Φ (hC_im1_in (hrange_ξ (i - 1) ▸ mem_range_self s))
    have hΦV : Φ '' V i = Ω ∩ planarUpperHalfPlane := by
      change Φ '' (U_plus (i - 1) ∩ U_minus i) = _; rw [image_inter Φ.injective, hΦ_up, inter_comm]
    have hΦV_conn : IsConnected (Ω ∩ planarUpperHalfPlane) :=
      (isPathConnected_inter_planarUpperHalfPlane hΩ_open hΩ_pconn hΩ_axis
        (hΦV ▸ (hV_ne i).image Φ)).isConnected
    have hV_eq : V i = Φ.symm '' (Ω ∩ planarUpperHalfPlane) := by
      rw [← hΦV, ← image_comp, Φ.symm_comp_self, image_id]
    exact hV_eq ▸ hΦV_conn.image Φ.symm Φ.symm.continuous.continuousOn
  have hV_uniq : ∀ i : ℤ, ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W → IsConnected W → frontier W = F '' stripBoundaryLines T i → W = V i := by
    intro i W hW_open hW_conn hW_fr
    rw [stripBoundaryLines_def, image_union] at hW_fr
    obtain ⟨hUm_im1_o, hUp_im1_o, -, -, hdisj_im1, hunion_im1, -, -⟩ := hU_props (i - 1)
    obtain ⟨hUm_i_o, hUp_i_o, -, -, hdisj_i, hunion_i, -, -⟩ := hU_props i
    obtain ⟨hC_im1_in, hC_i_in, -, -⟩ := horder (by omega : i - 1 < i)
    have hW_disj_fr : Disjoint W (C (i - 1) ∪ C i) := by
      rw [← hW_fr, disjoint_left]; exact fun z hzW hzfr ↦ hzfr.2 (hW_open.interior_eq.symm ▸ hzW)
    have hW_sub1 : W ⊆ U_minus (i - 1) ∪ U_plus (i - 1) := fun z hz ↦
      hunion_im1.symm ▸ fun hzC ↦ hW_disj_fr.notMem_of_mem_left hz (mem_union_left _ hzC)
    have hW_sub2 : W ⊆ U_minus i ∪ U_plus i := fun z hz ↦
      hunion_i.symm ▸ fun hzC ↦ hW_disj_fr.notMem_of_mem_left hz (mem_union_right _ hzC)
    have hW_in_up : W ⊆ U_plus (i - 1) :=
      (hW_conn.isPreconnected.subset_or_subset hUm_im1_o hUp_im1_o hdisj_im1 hW_sub1).resolve_left
        fun hbad ↦ by
          have hCi_mem : ξ i 0 ∈ C i := hrange_ξ i ▸ mem_range_self 0
          obtain ⟨w, hw_up, hw_um⟩ := mem_closure_iff.mp
            (closure_mono hbad ((hW_fr ▸ mem_union_right _ hCi_mem).1))
            (U_plus (i - 1)) hUp_im1_o (hC_i_in hCi_mem)
          exact hdisj_im1.notMem_of_mem_left hw_um hw_up
    have hW_in_um : W ⊆ U_minus i :=
      (hW_conn.isPreconnected.subset_or_subset hUm_i_o hUp_i_o hdisj_i hW_sub2).resolve_right
        fun hbad ↦ by
          have hCim1_mem : ξ (i - 1) 0 ∈ C (i - 1) := hrange_ξ (i - 1) ▸ mem_range_self 0
          obtain ⟨w, hw_um, hw_up⟩ := mem_closure_iff.mp
            (closure_mono hbad ((hW_fr ▸ mem_union_left _ hCim1_mem).1))
            (U_minus i) hUm_i_o (hC_im1_in hCim1_mem)
          exact hdisj_i.notMem_of_mem_left hw_um hw_up
    have hWV : W ⊆ V i := subset_inter hW_in_up hW_in_um
    obtain ⟨w₀, hw₀⟩ := hW_conn.nonempty
    refine Subset.antisymm hWV ((hV_conn i).isPreconnected.subset_of_closure_inter_subset
      hW_open ⟨w₀, hWV hw₀, hw₀⟩ fun z ⟨hz_cl, hzV⟩ ↦ ?_)
    by_contra hz_notW
    rcases (hW_fr ▸ ⟨hz_cl, by rwa [hW_open.interior_eq]⟩ : z ∈ C (i - 1) ∪ C i) with h1 | h2
    · exact (hunion_im1 ▸ mem_union_right _ hzV.1 : z ∈ (C (i - 1))ᶜ) h1
    · exact (hunion_i ▸ mem_union_left _ hzV.2 : z ∈ (C i)ᶜ) h2
  have hV_disj : Pairwise (fun i j : ℤ ↦ Disjoint (V i) (V j)) := by
    have hlt_disj : ∀ {i j : ℤ}, i < j → Disjoint (V i) (V j) := fun {i j} hij ↦ by
      have hsub : U_minus i ⊆ U_minus (j - 1) := by
        rcases eq_or_lt_of_le (by omega : i ≤ j - 1) with rfl | hlt
        · exact Subset.rfl
        · exact (horder hlt).2.2.1
      exact (hU_props (j - 1)).2.2.2.2.1.mono (inter_subset_right.trans hsub) inter_subset_left
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
  have hV_strip : ∀ i : ℤ, f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ V i := by
    rintro i _ ⟨x, ⟨hx_lat, hx_strip⟩, rfl⟩
    obtain ⟨m, n, hx0, hx1⟩ := mem_intLattice2_iff.mp hx_lat
    have hx_eq : x = !₂[(m : ℝ), (n : ℝ)] := by ext c; fin_cases c <;> simp [hx0, hx1]
    rw [mem_horizClosedStrip_iff, hx1] at hx_strip
    have hn_lo : (T : ℤ) * (i - 1) + 1 ≤ n := by
      have h2 : (((2 * ((T : ℤ) * (i - 1)) + 1 : ℤ) : ℝ)) ≤ ((2 * n : ℤ) : ℝ) := by
        push_cast; linarith [hx_strip.1]
      have h2z := Int.cast_le.mp h2; omega
    have hn_hi : n ≤ (T : ℤ) * i := by
      have h2 : ((2 * n : ℤ) : ℝ) ≤ (((2 * ((T : ℤ) * i) + 1 : ℤ) : ℝ)) := by
        push_cast; linarith [hx_strip.2]
      have h2z := Int.cast_le.mp h2; omega
    exact hx_eq ▸ ⟨hlat_in_plus (i - 1) m n hn_lo, hlat_in_minus i m n hn_hi⟩
  exact ⟨F, V, hF_all, hF_eq, hF_grid,
    fun i ↦ ⟨hV_open i, hV_conn i, hV_fr i, hV_uniq i⟩, hV_disj, hV_strip⟩

end Papers.arxiv_2410_22294
