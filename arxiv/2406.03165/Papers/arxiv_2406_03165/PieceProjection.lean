module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03165.Formulation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Pairwise Projections and Sequential Sweep Operators

Develops exact closed-form Euclidean metric projections onto directional pairwise floorplanning
pieces `pairConstraintPiece fp i j k`, the four-piece minimization characterization for
`metricProjSet (pairConstraintSet fp i j) z`, sequential relaxed sweep operators
`relaxedSweepSet`, and boundary-clamped over-relaxed sweep operators `clampedSweepSet` used in
Section IV-B and Appendix A of `arXiv:2406.03165v1` under standard Lean axioms.

## Main declarations

* `metricProjSet_eq_singleton_self_of_mem`, `coordSpace_ext`, `coordSpace_ext_of_numIO_zero`,
  `xMod_affineCombo`, `yMod_affineCombo`: metric-projection and coordinate extensionality helpers.
* `clampBox`, `projGapPair`, `pieceFeasible`, `projPairX`, `projPairY`, `projPairPiece`,
  `pairPieceErrSq`: closed-form interval clamping, 1D ordered-gap projection, piece feasibility,
  and candidate projections onto directional pieces.
* `dist_projPairPiece_sq`, `projPairPiece_mem_pairConstraintPiece`,
  `metricProjSet_pairConstraintPiece_eq_singleton`, `mem_metricProjSet_pairConstraintSet_iff`,
  `unique_metricProjSet_pairConstraintSet`, `tie_metricProjSet_pairConstraintSet`: exact
  variational characterization of pairwise projections.
* `relaxedSweepSet`, `mem_relaxedSweepSet_of_traj`, `clampToDie`, `clampedRelaxedProjSet`,
  `clampedSweepSet`, `mem_clampedSweepSet_of_traj`: sequential sweep operators with and without
  die-boundary clamping.

## Source correspondence

Supports the exact projection computations in `tcad.tex`
(`arXiv:2406.03165v1`, `\label{sec:limitations-of-map}` and `\label{sec:example-n5}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2406_03165

open Filter Metric Set Topology

public section

/-! ### Metric-projection and coordinate helpers -/

/-- In a metric space, the metric projection onto `C` at any point `z ∈ C` is `{z}`. -/
theorem metricProjSet_eq_singleton_self_of_mem {X : Type*} [MetricSpace X] {C : Set X} {z : X}
    (hz : z ∈ C) : metricProjSet C z = {z} := by
  ext c
  rw [mem_metricProjSet_iff, mem_singleton_iff, infDist_zero_of_mem hz, dist_eq_zero, eq_comm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hz, h⟩⟩

/-- Extensionality of `CoordSpace fp.totalDim` via module and I/O coordinate projections. -/
theorem coordSpace_ext {fp : Floorplan} {z₁ z₂ : CoordSpace fp.totalDim}
    (hx : ∀ i, xMod fp z₁ i = xMod fp z₂ i) (hxio : ∀ p, xIO fp z₁ p = xIO fp z₂ p)
    (hy : ∀ i, yMod fp z₁ i = yMod fp z₂ i) (hyio : ∀ p, yIO fp z₁ p = yIO fp z₂ p) :
    z₁ = z₂ :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp (by rw [dist_sq_eq_sum]; simp [hx, hxio, hy, hyio]))

/-- Module-coordinate extensionality of `CoordSpace fp.totalDim` when `fp.numIO = 0`. -/
theorem coordSpace_ext_of_numIO_zero {fp : Floorplan} (hio : fp.numIO = 0)
    {z₁ z₂ : CoordSpace fp.totalDim}
    (hx : ∀ i, xMod fp z₁ i = xMod fp z₂ i) (hy : ∀ i, yMod fp z₁ i = yMod fp z₂ i) :
    z₁ = z₂ :=
  coordSpace_ext hx (fun p ↦ Fin.elim0 (hio ▸ p)) hy (fun p ↦ Fin.elim0 (hio ▸ p))

@[simp] theorem xMod_affineCombo {fp : Floorplan} (lam : ℝ) (z c : CoordSpace fp.totalDim)
    (i : Fin fp.numModules) :
    xMod fp (z + lam • (c - z)) i = (1 - lam) * xMod fp z i + lam * xMod fp c i := by
  simp only [← xModCLM_apply, map_add, map_smul, map_sub, smul_eq_mul]; ring

@[simp] theorem yMod_affineCombo {fp : Floorplan} (lam : ℝ) (z c : CoordSpace fp.totalDim)
    (i : Fin fp.numModules) :
    yMod fp (z + lam • (c - z)) i = (1 - lam) * yMod fp z i + lam * yMod fp c i := by
  simp only [← yModCLM_apply, map_add, map_smul, map_sub, smul_eq_mul]; ring

@[simp] theorem xIO_affineCombo {fp : Floorplan} (lam : ℝ) (z c : CoordSpace fp.totalDim)
    (p : Fin fp.numIO) :
    xIO fp (z + lam • (c - z)) p = (1 - lam) * xIO fp z p + lam * xIO fp c p := by
  simp only [← xIOCLM_apply, map_add, map_smul, map_sub, smul_eq_mul]; ring

@[simp] theorem yIO_affineCombo {fp : Floorplan} (lam : ℝ) (z c : CoordSpace fp.totalDim)
    (p : Fin fp.numIO) :
    yIO fp (z + lam • (c - z)) p = (1 - lam) * yIO fp z p + lam * yIO fp c p := by
  simp only [← yIOCLM_apply, map_add, map_smul, map_sub, smul_eq_mul]; ring

/-! ### Clamping and 1D ordered-gap projection -/

/-- Orthogonal projection of a real number `z` onto the closed interval `[0, b]`. -/
def clampBox (b z : ℝ) : ℝ := min (max z 0) b

theorem clampBox_def (b z : ℝ) : clampBox b z = min (max z 0) b := by rfl

/-- When `0 ≤ b`, `clampBox b z` lies in `[0, b]`. -/
theorem clampBox_mem {b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ clampBox b z ∧ clampBox b z ≤ b := by
  rw [clampBox_def]; exact ⟨le_min (le_max_right z 0) hb, min_le_right _ _⟩

/-- On `[0, b]`, `clampBox b` acts as the identity. -/
theorem clampBox_eq_self {b z : ℝ} (h0 : 0 ≤ z) (hb : z ≤ b) : clampBox b z = z := by
  rw [clampBox_def, max_eq_left h0, min_eq_left hb]

/-- When `z ≤ 0` and `0 ≤ b`, `clampBox b z = 0`. -/
theorem clampBox_eq_zero {b z : ℝ} (hb : 0 ≤ b) (hz : z ≤ 0) : clampBox b z = 0 := by
  rw [clampBox_def, max_eq_right hz, min_eq_left hb]

/-- When `b ≤ z` and `0 ≤ b`, `clampBox b z = b`. -/
theorem clampBox_eq_top {b z : ℝ} (hb : 0 ≤ b) (hz : b ≤ z) : clampBox b z = b := by
  rw [clampBox_def, max_eq_left (hb.trans hz), min_eq_right hz]

private theorem clampBox_inner_nonneg {b z v : ℝ} (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hvb : v ≤ b) :
    0 ≤ (clampBox b z - z) * (v - clampBox b z) := by
  rw [clampBox_def]; rcases lt_or_ge z 0 with hz0 | hz0
  · rw [max_eq_right hz0.le, min_eq_left hb]; nlinarith
  · rw [max_eq_left hz0]; rcases le_or_gt z b with hzb | hzb
    · rw [min_eq_left hzb]; ring_nf; exact le_rfl
    · rw [min_eq_right hzb.le]; nlinarith

private theorem clampBox_sq_le {b z v : ℝ} (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hvb : v ≤ b) :
    (z - clampBox b z) ^ 2 + (v - clampBox b z) ^ 2 ≤ (z - v) ^ 2 := by
  nlinarith [clampBox_inner_nonneg (z := z) hb hv0 hvb]

/-- Closed-form Euclidean projection of `(z₁, z₂)` onto
`{(v₁, v₂) | 0 ≤ v₁ ≤ b₁ ∧ 0 ≤ v₂ ≤ b₂ ∧ v₁ + g ≤ v₂}`. -/
noncomputable def projGapPair (b₁ b₂ g z₁ z₂ : ℝ) : ℝ × ℝ :=
  let c₁ := clampBox b₁ z₁; let c₂ := clampBox b₂ z₂
  if c₁ + g ≤ c₂ then (c₁, c₂)
  else let u₁ := clampBox (min b₁ (b₂ - g)) ((z₁ + z₂ - g) / 2); (u₁, u₁ + g)

theorem projGapPair_def (b₁ b₂ g z₁ z₂ : ℝ) :
    projGapPair b₁ b₂ g z₁ z₂ =
      let c₁ := clampBox b₁ z₁; let c₂ := clampBox b₂ z₂
      if c₁ + g ≤ c₂ then (c₁, c₂)
      else let u₁ := clampBox (min b₁ (b₂ - g)) ((z₁ + z₂ - g) / 2); (u₁, u₁ + g) := by rfl

/-- Evaluation of `projGapPair` when the clamped pair already satisfies `c₁ + g ≤ c₂`. -/
theorem projGapPair_eq_of_le {b₁ b₂ g z₁ z₂ : ℝ}
    (h : clampBox b₁ z₁ + g ≤ clampBox b₂ z₂) :
    projGapPair b₁ b₂ g z₁ z₂ = (clampBox b₁ z₁, clampBox b₂ z₂) := by
  rw [projGapPair_def]; exact ite_eq_left h

/-- Evaluation of `projGapPair` when the clamped pair violates `c₁ + g ≤ c₂`. -/
theorem projGapPair_eq_of_gt {b₁ b₂ g z₁ z₂ : ℝ}
    (h : clampBox b₂ z₂ < clampBox b₁ z₁ + g) :
    projGapPair b₁ b₂ g z₁ z₂ =
      let u₁ := clampBox (min b₁ (b₂ - g)) ((z₁ + z₂ - g) / 2)
      (u₁, u₁ + g) := by
  rw [projGapPair_def]; exact ite_eq_right (not_le_of_gt h)

private theorem projGapPair_mem {b₁ b₂ g : ℝ} (hb₁ : 0 ≤ b₁) (hg : 0 ≤ g) (hgb₂ : g ≤ b₂)
    (z₁ z₂ : ℝ) :
    let p := projGapPair b₁ b₂ g z₁ z₂
    0 ≤ p.1 ∧ p.1 ≤ b₁ ∧ 0 ≤ p.2 ∧ p.2 ≤ b₂ ∧ p.1 + g ≤ p.2 := by
  dsimp only [projGapPair]; split_ifs with hc
  · exact ⟨(clampBox_mem hb₁ z₁).1, (clampBox_mem hb₁ z₁).2,
      (clampBox_mem (hg.trans hgb₂) z₂).1, (clampBox_mem (hg.trans hgb₂) z₂).2, hc⟩
  · obtain ⟨hu0, hub⟩ := clampBox_mem (le_min hb₁ (sub_nonneg.mpr hgb₂)) ((z₁ + z₂ - g) / 2)
    exact ⟨hu0, hub.trans (min_le_left _ _), by linarith,
      by linarith [hub.trans (min_le_right b₁ (b₂ - g))], le_rfl⟩

private theorem projGapPair_sq_le {b₁ b₂ g z₁ z₂ v₁ v₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hg : 0 ≤ g) (hgb₂ : g ≤ b₂)
    (hv₁0 : 0 ≤ v₁) (hv₁b : v₁ ≤ b₁) (hv₂0 : 0 ≤ v₂) (hv₂b : v₂ ≤ b₂) (hvg : v₁ + g ≤ v₂) :
    let p := projGapPair b₁ b₂ g z₁ z₂
    (z₁ - p.1) ^ 2 + (z₂ - p.2) ^ 2 + ((v₁ - p.1) ^ 2 + (v₂ - p.2) ^ 2) ≤
      (z₁ - v₁) ^ 2 + (z₂ - v₂) ^ 2 := by
  suffices h : 0 ≤ ((projGapPair b₁ b₂ g z₁ z₂).1 - z₁) * (v₁ - (projGapPair b₁ b₂ g z₁ z₂).1) +
      ((projGapPair b₁ b₂ g z₁ z₂).2 - z₂) * (v₂ - (projGapPair b₁ b₂ g z₁ z₂).2) by
    dsimp only; nlinarith
  dsimp only [projGapPair]; split_ifs with hc
  · exact add_nonneg (clampBox_inner_nonneg hb₁ hv₁0 hv₁b)
      (clampBox_inner_nonneg (hg.trans hgb₂) hv₂0 hv₂b)
  · push Not at hc
    set m := min b₁ (b₂ - g); set s := (z₁ + z₂ - g) / 2; set u₁ := clampBox m s
    have hm : 0 ≤ m := le_min hb₁ (sub_nonneg.mpr hgb₂)
    have hu_mem := clampBox_mem hm s
    rcases le_or_gt z₂ (u₁ + g) with hz₂ | hz₂
    · have h1 := clampBox_inner_nonneg (z := s) hm hv₁0 (le_min hv₁b (by linarith))
      have hid : (u₁ - z₁) * (v₁ - u₁) + (u₁ + g - z₂) * (v₂ - (u₁ + g)) =
          2 * ((u₁ - s) * (v₁ - u₁)) + (u₁ + g - z₂) * (v₂ - v₁ - g) := by simp only [s]; ring
      rw [hid]; nlinarith
    · have hb₂lt : b₂ < z₂ := by
        by_contra hle; push Not at hle
        have hc₂ : clampBox b₂ z₂ = z₂ := clampBox_eq_self (by linarith [hu_mem.1]) hle
        rcases lt_or_ge s 0 with hs0 | hs0
        · have hu0 : u₁ = 0 := clampBox_eq_zero hm hs0.le
          have hz₁0 : z₁ < 0 := by simp only [s] at hs0; linarith
          have hc₁ : clampBox b₁ z₁ = 0 := clampBox_eq_zero hb₁ hz₁0.le
          linarith
        · rcases le_or_gt s m with hsm | hsm
          · have hus : u₁ = s := clampBox_eq_self hs0 hsm
            have hz₁g : z₁ + g < z₂ := by simp only [s] at hus; linarith
            rcases lt_or_ge z₁ 0 with hz₁0 | hz₁0
            · have hc₁ : clampBox b₁ z₁ = 0 := clampBox_eq_zero hb₁ hz₁0.le
              linarith [hu_mem.1]
            · have hcz : clampBox b₁ z₁ ≤ z₁ := by
                rw [clampBox_def, max_eq_left hz₁0]; exact min_le_left _ _
              linarith
          · have hum : u₁ = m := clampBox_eq_top hm hsm.le
            rcases le_total b₁ (b₂ - g) with hmb | hmb
            · have hub₁ : u₁ = b₁ := hum.trans (min_eq_left hmb)
              linarith [(clampBox_mem hb₁ z₁).2]
            · have hub₂ : u₁ = b₂ - g := hum.trans (min_eq_right hmb)
              linarith
      have hc₂ : clampBox b₂ z₂ = b₂ := clampBox_eq_top (hg.trans hgb₂) hb₂lt.le
      have hc₁gt : b₂ - g < clampBox b₁ z₁ := by linarith
      have hz₁gt : b₂ - g < z₁ := by
        by_contra hz₁le; push Not at hz₁le
        have hle : clampBox b₁ z₁ ≤ max z₁ 0 := by rw [clampBox_def]; exact min_le_left _ _
        rcases le_or_gt z₁ 0 with h0 | h0
        · rw [max_eq_right h0] at hle; linarith
        · rw [max_eq_left h0.le] at hle; linarith
      have hm_eq : m = b₂ - g := min_eq_right (lt_of_lt_of_le hc₁gt (clampBox_mem hb₁ z₁).2).le
      have hs_gt : m < s := by simp only [m, hm_eq, s]; linarith
      have hu_eq : u₁ = b₂ - g := (clampBox_eq_top hm hs_gt.le).trans hm_eq
      rw [hu_eq]; nlinarith

/-! ### Pairwise piece feasibility and closed-form metric projections -/

/-- Nonemptiness condition for the directional pairwise piece `pairConstraintPiece fp i j k`
on a well-posed floorplan (`w_i + w_j ≤ W` horizontally, `h_i + h_j ≤ H` vertically). -/
def pieceFeasible (fp : Floorplan) (i j : Fin fp.numModules) : RelPos → Prop
  | .L | .R => fp.width i + fp.width j ≤ fp.dieWidth
  | .B | .A => fp.height i + fp.height j ≤ fp.dieHeight

theorem pieceFeasible_def (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos) :
    pieceFeasible fp i j k = match k with
      | .L | .R => fp.width i + fp.width j ≤ fp.dieWidth
      | .B | .A => fp.height i + fp.height j ≤ fp.dieHeight := by cases k <;> rfl

@[simp, grind =] theorem pieceFeasible_iff {fp : Floorplan} {i j : Fin fp.numModules} {k : RelPos} :
    pieceFeasible fp i j k ↔ match k with
      | .L | .R => fp.width i + fp.width j ≤ fp.dieWidth
      | .B | .A => fp.height i + fp.height j ≤ fp.dieHeight := by cases k <;> rfl

/-- If `W < w_i + w_j`, both horizontal pairwise constraint pieces `L` and `R` are empty. -/
theorem pairConstraintPiece_eq_empty_of_width_gt {fp : Floorplan} {i j : Fin fp.numModules}
    (hw : fp.dieWidth < fp.width i + fp.width j) :
    pairConstraintPiece fp i j .L = ∅ ∧ pairConstraintPiece fp i j .R = ∅ := by
  constructor <;> ext z <;>
    simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
      mem_boundaryXSet_iff, mem_empty_iff_false, iff_false, not_and] <;>
    intro hno hx1 _ hx2 _ <;> linarith

/-- If `H < h_i + h_j`, both vertical pairwise constraint pieces `B` and `A` are empty. -/
theorem pairConstraintPiece_eq_empty_of_height_gt {fp : Floorplan} {i j : Fin fp.numModules}
    (hh : fp.dieHeight < fp.height i + fp.height j) :
    pairConstraintPiece fp i j .B = ∅ ∧ pairConstraintPiece fp i j .A = ∅ := by
  constructor <;> ext z <;>
    simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
      mem_boundaryYSet_iff, mem_empty_iff_false, iff_false, not_and] <;>
    intro hno _ hy1 _ hy2 <;> linarith

/-- Any directional piece failing `pieceFeasible` is empty. -/
theorem pairConstraintPiece_eq_empty_of_not_pieceFeasible {fp : Floorplan}
    {i j : Fin fp.numModules} {k : RelPos} (hk : ¬ pieceFeasible fp i j k) :
    pairConstraintPiece fp i j k = ∅ := by
  cases k
  · exact (pairConstraintPiece_eq_empty_of_width_gt (lt_of_not_ge hk)).1
  · exact (pairConstraintPiece_eq_empty_of_width_gt (lt_of_not_ge hk)).2
  · exact (pairConstraintPiece_eq_empty_of_height_gt (lt_of_not_ge hk)).1
  · exact (pairConstraintPiece_eq_empty_of_height_gt (lt_of_not_ge hk)).2

/-- Closed-form `x`-coordinate projection pair for modules `(i, j)` onto direction `k`. -/
noncomputable def projPairX (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) : ℝ × ℝ :=
  let bi := fp.dieWidth - fp.width i; let bj := fp.dieWidth - fp.width j
  match k with
  | .L => projGapPair bi bj (fp.width i) (xMod fp z i) (xMod fp z j)
  | .R => (projGapPair bj bi (fp.width j) (xMod fp z j) (xMod fp z i)).swap
  | .B | .A => (clampBox bi (xMod fp z i), clampBox bj (xMod fp z j))

theorem projPairX_def (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) :
    projPairX fp i j k z =
      let bi := fp.dieWidth - fp.width i; let bj := fp.dieWidth - fp.width j
      match k with
      | .L => projGapPair bi bj (fp.width i) (xMod fp z i) (xMod fp z j)
      | .R => (projGapPair bj bi (fp.width j) (xMod fp z j) (xMod fp z i)).swap
      | .B | .A => (clampBox bi (xMod fp z i), clampBox bj (xMod fp z j)) := by
  cases k <;> rfl

/-- Closed-form `y`-coordinate projection pair for modules `(i, j)` onto direction `k`. -/
noncomputable def projPairY (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) : ℝ × ℝ :=
  let bi := fp.dieHeight - fp.height i; let bj := fp.dieHeight - fp.height j
  match k with
  | .L | .R => (clampBox bi (yMod fp z i), clampBox bj (yMod fp z j))
  | .B => projGapPair bi bj (fp.height i) (yMod fp z i) (yMod fp z j)
  | .A => (projGapPair bj bi (fp.height j) (yMod fp z j) (yMod fp z i)).swap

theorem projPairY_def (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) :
    projPairY fp i j k z =
      let bi := fp.dieHeight - fp.height i; let bj := fp.dieHeight - fp.height j
      match k with
      | .L | .R => (clampBox bi (yMod fp z i), clampBox bj (yMod fp z j))
      | .B => projGapPair bi bj (fp.height i) (yMod fp z i) (yMod fp z j)
      | .A => (projGapPair bj bi (fp.height j) (yMod fp z j) (yMod fp z i)).swap := by
  cases k <;> rfl

/-- Closed-form Euclidean projection candidate onto `pairConstraintPiece fp i j k` (`i ≠ j`),
updating only the coordinates of modules `i` and `j`. -/
noncomputable def projPairPiece (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) : CoordSpace fp.totalDim :=
  let px := projPairX fp i j k z; let py := projPairY fp i j k z
  mkCoord
    (fun r : Fin fp.totalDim ↦ if r.1 = i.1 then px.1 else if r.1 = j.1 then px.2
      else z ⟨r.1, by have := r.isLt; omega⟩)
    (fun r : Fin fp.totalDim ↦ if r.1 = i.1 then py.1 else if r.1 = j.1 then py.2
      else z ⟨fp.totalDim + r.1, by have := r.isLt; omega⟩)

theorem projPairPiece_def (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) :
    projPairPiece fp i j k z =
      let px := projPairX fp i j k z; let py := projPairY fp i j k z
      mkCoord
        (fun r : Fin fp.totalDim ↦ if r.1 = i.1 then px.1 else if r.1 = j.1 then px.2
          else z ⟨r.1, by have := r.isLt; omega⟩)
        (fun r : Fin fp.totalDim ↦ if r.1 = i.1 then py.1 else if r.1 = j.1 then py.2
          else z ⟨fp.totalDim + r.1, by have := r.isLt; omega⟩) := by rfl

/-- Four-coordinate squared Euclidean error from `z` to `projPairPiece fp i j k z`. -/
noncomputable def pairPieceErrSq (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) : ℝ :=
  let px := projPairX fp i j k z; let py := projPairY fp i j k z
  (xMod fp z i - px.1) ^ 2 + (xMod fp z j - px.2) ^ 2 +
    (yMod fp z i - py.1) ^ 2 + (yMod fp z j - py.2) ^ 2

theorem pairPieceErrSq_def (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) :
    pairPieceErrSq fp i j k z =
      let px := projPairX fp i j k z; let py := projPairY fp i j k z
      (xMod fp z i - px.1) ^ 2 + (xMod fp z j - px.2) ^ 2 +
        (yMod fp z i - py.1) ^ 2 + (yMod fp z j - py.2) ^ 2 := by rfl

@[simp] theorem xMod_projPairPiece (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) (r : Fin fp.numModules) :
    xMod fp (projPairPiece fp i j k z) r =
      if r = i then (projPairX fp i j k z).1 else if r = j then (projPairX fp i j k z).2
      else xMod fp z r := by
  rw [projPairPiece_def, xMod_mkCoord]; simp only [Fin.val_castAdd, Fin.ext_iff]; split_ifs <;> rfl

@[simp] theorem yMod_projPairPiece (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) (r : Fin fp.numModules) :
    yMod fp (projPairPiece fp i j k z) r =
      if r = i then (projPairY fp i j k z).1 else if r = j then (projPairY fp i j k z).2
      else yMod fp z r := by
  rw [projPairPiece_def, yMod_mkCoord]; simp only [Fin.val_castAdd, Fin.ext_iff]; split_ifs <;> rfl

@[simp] theorem xIO_projPairPiece (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) :
    xIO fp (projPairPiece fp i j k z) p = xIO fp z p := by
  rw [projPairPiece_def, xIO_mkCoord]
  have hne : ∀ a : Fin fp.numModules, fp.numModules + p.1 ≠ a.1 := fun a ↦ by
    have := a.isLt; omega
  simp only [Fin.val_natAdd, hne, ↓reduceIte]; rfl

@[simp] theorem yIO_projPairPiece (fp : Floorplan) (i j : Fin fp.numModules) (k : RelPos)
    (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) :
    yIO fp (projPairPiece fp i j k z) p = yIO fp z p := by
  rw [projPairPiece_def, yIO_mkCoord]
  have hne : ∀ a : Fin fp.numModules, fp.numModules + p.1 ≠ a.1 := fun a ↦ by
    have := a.isLt; omega
  simp only [Fin.val_natAdd, hne, ↓reduceIte]
  exact congrArg z (Fin.ext (by simp only [yIOIdx_val, Floorplan.totalDim_def]; omega))

private theorem sum_pair_decomp {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j)
    (f : α → ℝ) : (∑ r : α, f r) = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

/-- Squared Euclidean distance from `z` to `projPairPiece fp i j k z` equals `pairPieceErrSq`. -/
theorem dist_projPairPiece_sq {fp : Floorplan} {i j : Fin fp.numModules} (hij : i ≠ j)
    (k : RelPos) (z : CoordSpace fp.totalDim) :
    dist z (projPairPiece fp i j k z) ^ 2 = pairPieceErrSq fp i j k z := by
  rw [dist_sq_eq_sum, sum_pair_decomp hij, sum_pair_decomp hij]
  have hx0 : ∑ r ∈ (Finset.univ.erase i).erase j,
      (xMod fp z r - xMod fp (projPairPiece fp i j k z) r) ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      simp [xMod_projPairPiece, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]
  have hy0 : ∑ r ∈ (Finset.univ.erase i).erase j,
      (yMod fp z r - yMod fp (projPairPiece fp i j k z) r) ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      simp [yMod_projPairPiece, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]
  rw [hx0, hy0]
  simp only [xIO_projPairPiece, yIO_projPairPiece, sub_self, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero, xMod_projPairPiece, yMod_projPairPiece, ↓reduceIte,
    hij.symm, pairPieceErrSq_def]
  ring

/-- `projPairPiece fp i j k z` belongs to `pairConstraintPiece fp i j k` when feasible. -/
theorem projPairPiece_mem_pairConstraintPiece {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) {k : RelPos} (hk : pieceFeasible fp i j k)
    (z : CoordSpace fp.totalDim) :
    projPairPiece fp i j k z ∈ pairConstraintPiece fp i j k := by
  obtain ⟨⟨_, _, hwp, hhp⟩, hwh⟩ := (Floorplan.isWellPosed_iff fp).mp hfp
  have hbi : 0 ≤ fp.dieWidth - fp.width i := sub_nonneg.mpr (hwh i).1
  have hbj : 0 ≤ fp.dieWidth - fp.width j := sub_nonneg.mpr (hwh j).1
  have hbyi : 0 ≤ fp.dieHeight - fp.height i := sub_nonneg.mpr (hwh i).2
  have hbyj : 0 ≤ fp.dieHeight - fp.height j := sub_nonneg.mpr (hwh j).2
  simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryXSet_iff, mem_boundaryYSet_iff, xMod_projPairPiece, yMod_projPairPiece,
    ↓reduceIte, hij.symm]
  cases k <;> rw [pieceFeasible_iff] at hk
  · have hpx := projGapPair_mem (b₂ := fp.dieWidth - fp.width j) hbi (hwp i).le (by linarith)
      (xMod fp z i) (xMod fp z j)
    simp only [projPairX, projPairY] at *
    exact ⟨hpx.2.2.2.2, ⟨hpx.1, hpx.2.1⟩, clampBox_mem hbyi _, ⟨hpx.2.2.1, hpx.2.2.2.1⟩,
      clampBox_mem hbyj _⟩
  · have hpx := projGapPair_mem (b₂ := fp.dieWidth - fp.width i) hbj (hwp j).le (by linarith)
      (xMod fp z j) (xMod fp z i)
    simp only [projPairX, projPairY, Prod.fst_swap, Prod.snd_swap] at *
    exact ⟨hpx.2.2.2.2, ⟨hpx.2.2.1, hpx.2.2.2.1⟩, clampBox_mem hbyi _, ⟨hpx.1, hpx.2.1⟩,
      clampBox_mem hbyj _⟩
  · have hpy := projGapPair_mem (b₂ := fp.dieHeight - fp.height j) hbyi (hhp i).le (by linarith)
      (yMod fp z i) (yMod fp z j)
    simp only [projPairX, projPairY] at *
    exact ⟨hpy.2.2.2.2, clampBox_mem hbi _, ⟨hpy.1, hpy.2.1⟩, clampBox_mem hbj _,
      ⟨hpy.2.2.1, hpy.2.2.2.1⟩⟩
  · have hpy := projGapPair_mem (b₂ := fp.dieHeight - fp.height i) hbyj (hhp j).le (by linarith)
      (yMod fp z j) (yMod fp z i)
    simp only [projPairX, projPairY, Prod.fst_swap, Prod.snd_swap] at *
    exact ⟨hpy.2.2.2.2, clampBox_mem hbi _, ⟨hpy.2.2.1, hpy.2.2.2.1⟩, clampBox_mem hbj _,
      ⟨hpy.1, hpy.2.1⟩⟩

private theorem dist_projPairPiece_sq_add_le {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) {k : RelPos} (hk : pieceFeasible fp i j k)
    (z : CoordSpace fp.totalDim) {v : CoordSpace fp.totalDim}
    (hv : v ∈ pairConstraintPiece fp i j k) :
    dist z (projPairPiece fp i j k z) ^ 2 + dist v (projPairPiece fp i j k z) ^ 2 ≤
      dist z v ^ 2 := by
  obtain ⟨⟨_, _, hwp, hhp⟩, hwh⟩ := (Floorplan.isWellPosed_iff fp).mp hfp
  have hbi : 0 ≤ fp.dieWidth - fp.width i := sub_nonneg.mpr (hwh i).1
  have hbj : 0 ≤ fp.dieWidth - fp.width j := sub_nonneg.mpr (hwh j).1
  have hbyi : 0 ≤ fp.dieHeight - fp.height i := sub_nonneg.mpr (hwh i).2
  have hbyj : 0 ≤ fp.dieHeight - fp.height j := sub_nonneg.mpr (hwh j).2
  set p := projPairPiece fp i j k z
  rw [dist_sq_eq_sum fp z p, dist_sq_eq_sum fp v p, dist_sq_eq_sum fp z v,
    sum_pair_decomp hij, sum_pair_decomp hij, sum_pair_decomp hij, sum_pair_decomp hij,
    sum_pair_decomp hij, sum_pair_decomp hij]
  have hxrest : ∑ r ∈ (Finset.univ.erase i).erase j, (xMod fp z r - xMod fp p r) ^ 2 +
      ∑ r ∈ (Finset.univ.erase i).erase j, (xMod fp v r - xMod fp p r) ^ 2 ≤
      ∑ r ∈ (Finset.univ.erase i).erase j, (xMod fp z r - xMod fp v r) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [show xMod fp p r = xMod fp z r by
      simp [p, xMod_projPairPiece, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]]; nlinarith
  have hyrest : ∑ r ∈ (Finset.univ.erase i).erase j, (yMod fp z r - yMod fp p r) ^ 2 +
      ∑ r ∈ (Finset.univ.erase i).erase j, (yMod fp v r - yMod fp p r) ^ 2 ≤
      ∑ r ∈ (Finset.univ.erase i).erase j, (yMod fp z r - yMod fp v r) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [show yMod fp p r = yMod fp z r by
      simp [p, yMod_projPairPiece, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]]; nlinarith
  have hxio : ∑ q : Fin fp.numIO, (xIO fp z q - xIO fp p q) ^ 2 +
      ∑ q : Fin fp.numIO, (xIO fp v q - xIO fp p q) ^ 2 ≤
      ∑ q : Fin fp.numIO, (xIO fp z q - xIO fp v q) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [show xIO fp p q = xIO fp z q from xIO_projPairPiece fp i j k z q]; nlinarith
  have hyio : ∑ q : Fin fp.numIO, (yIO fp z q - yIO fp p q) ^ 2 +
      ∑ q : Fin fp.numIO, (yIO fp v q - yIO fp p q) ^ 2 ≤
      ∑ q : Fin fp.numIO, (yIO fp z q - yIO fp v q) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [show yIO fp p q = yIO fp z q from yIO_projPairPiece fp i j k z q]; nlinarith
  simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryXSet_iff, mem_boundaryYSet_iff] at hv
  obtain ⟨hno, ⟨hvxi0, hvxib⟩, ⟨hvyi0, hvyib⟩, ⟨hvxj0, hvxjb⟩, ⟨hvyj0, hvyjb⟩⟩ := hv
  rw [show xMod fp p i = (projPairX fp i j k z).1 by simp [p, xMod_projPairPiece],
    show xMod fp p j = (projPairX fp i j k z).2 by simp [p, xMod_projPairPiece, hij.symm],
    show yMod fp p i = (projPairY fp i j k z).1 by simp [p, yMod_projPairPiece],
    show yMod fp p j = (projPairY fp i j k z).2 by simp [p, yMod_projPairPiece, hij.symm]]
  have hxy : ((xMod fp z i - (projPairX fp i j k z).1) ^ 2 +
      (xMod fp z j - (projPairX fp i j k z).2) ^ 2 +
      ((xMod fp v i - (projPairX fp i j k z).1) ^ 2 +
      (xMod fp v j - (projPairX fp i j k z).2) ^ 2)) +
      ((yMod fp z i - (projPairY fp i j k z).1) ^ 2 +
      (yMod fp z j - (projPairY fp i j k z).2) ^ 2 +
      ((yMod fp v i - (projPairY fp i j k z).1) ^ 2 +
      (yMod fp v j - (projPairY fp i j k z).2) ^ 2)) ≤
      ((xMod fp z i - xMod fp v i) ^ 2 + (xMod fp z j - xMod fp v j) ^ 2) +
      ((yMod fp z i - yMod fp v i) ^ 2 + (yMod fp z j - yMod fp v j) ^ 2) := by
    cases k <;> rw [pieceFeasible_iff] at hk
    · have hx := projGapPair_sq_le (z₁ := xMod fp z i) (z₂ := xMod fp z j)
        hbi (hwp i).le (by linarith) hvxi0 hvxib hvxj0 hvxjb hno
      have hy1 := clampBox_sq_le (z := yMod fp z i) hbyi hvyi0 hvyib
      have hy2 := clampBox_sq_le (z := yMod fp z j) hbyj hvyj0 hvyjb
      simp only [projPairX, projPairY] at *; linarith
    · have hx := projGapPair_sq_le (z₁ := xMod fp z j) (z₂ := xMod fp z i)
        hbj (hwp j).le (by linarith) hvxj0 hvxjb hvxi0 hvxib hno
      have hy1 := clampBox_sq_le (z := yMod fp z i) hbyi hvyi0 hvyib
      have hy2 := clampBox_sq_le (z := yMod fp z j) hbyj hvyj0 hvyjb
      simp only [projPairX, projPairY, Prod.fst_swap, Prod.snd_swap] at *; linarith
    · have hy := projGapPair_sq_le (z₁ := yMod fp z i) (z₂ := yMod fp z j)
        hbyi (hhp i).le (by linarith) hvyi0 hvyib hvyj0 hvyjb hno
      have hx1 := clampBox_sq_le (z := xMod fp z i) hbi hvxi0 hvxib
      have hx2 := clampBox_sq_le (z := xMod fp z j) hbj hvxj0 hvxjb
      simp only [projPairX, projPairY] at *; linarith
    · have hy := projGapPair_sq_le (z₁ := yMod fp z j) (z₂ := yMod fp z i)
        hbyj (hhp j).le (by linarith) hvyj0 hvyjb hvyi0 hvyib hno
      have hx1 := clampBox_sq_le (z := xMod fp z i) hbi hvxi0 hvxib
      have hx2 := clampBox_sq_le (z := xMod fp z j) hbj hvxj0 hvxjb
      simp only [projPairX, projPairY, Prod.fst_swap, Prod.snd_swap] at *; linarith
  linarith

/-- Singleton metric projection formula for any feasible directional piece `C_{i,j,k}`. -/
theorem metricProjSet_pairConstraintPiece_eq_singleton {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) {k : RelPos} (hk : pieceFeasible fp i j k)
    (z : CoordSpace fp.totalDim) :
    metricProjSet (pairConstraintPiece fp i j k) z = {projPairPiece fp i j k z} := by
  have hp_mem := projPairPiece_mem_pairConstraintPiece hfp hij hk z
  ext v; rw [mem_metricProjSet_iff_forall_dist_le ⟨_, hp_mem⟩, mem_singleton_iff]
  constructor
  · rintro ⟨hv_mem, hle⟩
    have hle_p := hle _ hp_mem
    have hsq := dist_projPairPiece_sq_add_le hfp hij hk z hv_mem
    have hd1 : 0 ≤ dist z v := dist_nonneg
    have hd2 : 0 ≤ dist z (projPairPiece fp i j k z) := dist_nonneg
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  · rintro rfl; refine ⟨hp_mem, fun w hw ↦ ?_⟩
    have hsq := dist_projPairPiece_sq_add_le hfp hij hk z hw
    have hd1 : 0 ≤ dist z w := dist_nonneg
    have hd2 : 0 ≤ dist z (projPairPiece fp i j k z) := dist_nonneg
    nlinarith [sq_nonneg (dist w (projPairPiece fp i j k z))]

/-- Exact four-piece minimization criterion for membership in
`metricProjSet (pairConstraintSet fp i j) z`. -/
theorem mem_metricProjSet_pairConstraintSet_iff {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) (hne : ∃ k : RelPos, pieceFeasible fp i j k)
    {z c : CoordSpace fp.totalDim} :
    c ∈ metricProjSet (pairConstraintSet fp i j) z ↔
      ∃ k : RelPos, pieceFeasible fp i j k ∧ c = projPairPiece fp i j k z ∧
        ∀ k' : RelPos, pieceFeasible fp i j k' →
          pairPieceErrSq fp i j k z ≤ pairPieceErrSq fp i j k' z := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hC_ne : (pairConstraintSet fp i j).Nonempty :=
    ⟨projPairPiece fp i j k₀ z, mem_pairConstraintSet_iff.mpr
      ⟨k₀, projPairPiece_mem_pairConstraintPiece hfp hij hk₀ z⟩⟩
  rw [mem_metricProjSet_iff_forall_dist_le hC_ne]
  constructor
  · rintro ⟨hc_mem, hc_min⟩
    obtain ⟨k, hck⟩ := mem_pairConstraintSet_iff.mp hc_mem
    have hk : pieceFeasible fp i j k := by
      by_contra hnk; rw [pairConstraintPiece_eq_empty_of_not_pieceFeasible hnk] at hck; exact hck
    have hc_piece : c ∈ metricProjSet (pairConstraintPiece fp i j k) z :=
      (mem_metricProjSet_iff_forall_dist_le ⟨c, hck⟩).mpr
        ⟨hck, fun y hy ↦ hc_min y (mem_pairConstraintSet_iff.mpr ⟨k, hy⟩)⟩
    rw [metricProjSet_pairConstraintPiece_eq_singleton hfp hij hk z, mem_singleton_iff] at hc_piece
    refine ⟨k, hk, hc_piece, fun k' hk' ↦ ?_⟩
    rw [← dist_projPairPiece_sq hij k z, ← dist_projPairPiece_sq hij k' z, ← hc_piece]
    exact pow_le_pow_left₀ dist_nonneg (hc_min _ (mem_pairConstraintSet_iff.mpr
      ⟨k', projPairPiece_mem_pairConstraintPiece hfp hij hk' z⟩)) 2
  · rintro ⟨k, hk, rfl, hmin⟩
    refine ⟨mem_pairConstraintSet_iff.mpr ⟨k, projPairPiece_mem_pairConstraintPiece hfp hij hk z⟩,
      fun y hy ↦ ?_⟩
    obtain ⟨k', hyk'⟩ := mem_pairConstraintSet_iff.mp hy
    have hk' : pieceFeasible fp i j k' := by
      by_contra hnk'
      rw [pairConstraintPiece_eq_empty_of_not_pieceFeasible hnk'] at hyk'
      exact hyk'
    have hsq1 := hmin k' hk'
    rw [← dist_projPairPiece_sq hij k z, ← dist_projPairPiece_sq hij k' z] at hsq1
    have hsq2 := dist_projPairPiece_sq_add_le hfp hij hk' z hyk'
    have hd1 : 0 ≤ dist z (projPairPiece fp i j k z) := dist_nonneg
    have hd2 : 0 ≤ dist z y := dist_nonneg
    nlinarith [sq_nonneg (dist y (projPairPiece fp i j k' z))]

/-- Unique-piece criterion yielding a singleton `metricProjSet (pairConstraintSet fp i j) z`. -/
theorem unique_metricProjSet_pairConstraintSet {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) {k : RelPos} (hk : pieceFeasible fp i j k)
    {z w : CoordSpace fp.totalDim} (hw : projPairPiece fp i j k z = w)
    (hstrict : ∀ k' : RelPos, k' ≠ k → pieceFeasible fp i j k' →
      pairPieceErrSq fp i j k z < pairPieceErrSq fp i j k' z) :
    metricProjSet (pairConstraintSet fp i j) z = {w} := by
  ext c; rw [mem_metricProjSet_pairConstraintSet_iff hfp hij ⟨k, hk⟩, mem_singleton_iff]
  constructor
  · rintro ⟨k', hk', rfl, hmin⟩
    by_cases heq : k' = k
    · exact heq ▸ hw
    · linarith [hmin k hk, hstrict k' heq hk']
  · rintro rfl; refine ⟨k, hk, hw.symm, fun k' hk' ↦ ?_⟩
    by_cases heq : k' = k
    · exact heq ▸ le_rfl
    · exact (hstrict k' heq hk').le

/-- Two-way tie criterion yielding a two-point `metricProjSet (pairConstraintSet fp i j) z`. -/
theorem tie_metricProjSet_pairConstraintSet {fp : Floorplan} (hfp : fp.IsWellPosed)
    {i j : Fin fp.numModules} (hij : i ≠ j) {k₁ k₂ : RelPos} (hk₁ : pieceFeasible fp i j k₁)
    (hk₂ : pieceFeasible fp i j k₂) {z w₁ w₂ : CoordSpace fp.totalDim}
    (hw₁ : projPairPiece fp i j k₁ z = w₁) (hw₂ : projPairPiece fp i j k₂ z = w₂)
    (htie : pairPieceErrSq fp i j k₁ z = pairPieceErrSq fp i j k₂ z)
    (hstrict : ∀ k' : RelPos, k' ≠ k₁ → k' ≠ k₂ → pieceFeasible fp i j k' →
      pairPieceErrSq fp i j k₁ z < pairPieceErrSq fp i j k' z) :
    metricProjSet (pairConstraintSet fp i j) z = {w₁, w₂} := by
  ext c; rw [mem_metricProjSet_pairConstraintSet_iff hfp hij ⟨k₁, hk₁⟩, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨k', hk', rfl, hmin⟩
    by_cases h1 : k' = k₁
    · exact Or.inl (h1 ▸ hw₁)
    · by_cases h2 : k' = k₂
      · exact Or.inr (h2 ▸ hw₂)
      · linarith [hmin k₁ hk₁, hstrict k' h1 h2 hk']
  · rintro (rfl | rfl)
    · refine ⟨k₁, hk₁, hw₁.symm, fun k' hk' ↦ ?_⟩
      by_cases h1 : k' = k₁
      · exact h1 ▸ le_rfl
      · by_cases h2 : k' = k₂
        · exact h2 ▸ htie.le
        · exact (hstrict k' h1 h2 hk').le
    · refine ⟨k₂, hk₂, hw₂.symm, fun k' hk' ↦ ?_⟩
      by_cases h2 : k' = k₂
      · exact h2 ▸ le_rfl
      · by_cases h1 : k' = k₁
        · exact h1 ▸ htie.symm.le
        · linarith [hstrict k' h1 h2 hk']

/-- Image of a singleton `metricProjSet C z = {c}` under `relaxedProjSet C lam z`. -/
theorem relaxedProjSet_of_singleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {lam : ℝ} {z c : E} (h : metricProjSet C z = {c}) :
    relaxedProjSet C lam z = {z + lam • (c - z)} := by
  ext w; simp [mem_relaxedProjSet_iff, h]

/-- Image of a two-point `metricProjSet C z = {c₁, c₂}` under `relaxedProjSet C lam z`. -/
theorem relaxedProjSet_of_pair {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {lam : ℝ} {z c₁ c₂ : E} (h : metricProjSet C z = {c₁, c₂}) :
    relaxedProjSet C lam z = {z + lam • (c₁ - z), z + lam • (c₂ - z)} := by
  ext w; simp only [mem_relaxedProjSet_iff, h, mem_insert_iff, mem_singleton_iff]; aesop

/-! ### Sequential sweeps and boundary-clamped over-relaxed trajectories -/

/-- Set-valued composition of sequential `λ`-relaxed projections along a list of module pairs. -/
noncomputable def relaxedSweepSet (fp : Floorplan) (lam : ℝ) :
    List (PairIdx fp.numModules) → CoordSpace fp.totalDim → Set (CoordSpace fp.totalDim)
  | [], z => {z}
  | p :: ps, z =>
      ⋃ w ∈ relaxedProjSet (pairConstraintSet fp p.1.1 p.1.2) lam z,
        relaxedSweepSet fp lam ps w

@[simp] theorem relaxedSweepSet_nil (fp : Floorplan) (lam : ℝ) (z : CoordSpace fp.totalDim) :
    relaxedSweepSet fp lam [] z = {z} := by rfl

@[simp] theorem relaxedSweepSet_cons (fp : Floorplan) (lam : ℝ) (p : PairIdx fp.numModules)
    (ps : List (PairIdx fp.numModules)) (z : CoordSpace fp.totalDim) :
    relaxedSweepSet fp lam (p :: ps) z =
      ⋃ w ∈ relaxedProjSet (pairConstraintSet fp p.1.1 p.1.2) lam z,
        relaxedSweepSet fp lam ps w := by rfl

/-- Any sequential MAP trajectory following a periodic pair list `ps` steps across each block of
length `ps.length` via `relaxedSweepSet fp lam ps`. -/
theorem mem_relaxedSweepSet_of_traj {fp : Floorplan} {lam : ℝ}
    {ps : List (PairIdx fp.numModules)}
    {t : ℕ → PairIdx fp.numModules}
    (ht : ∀ k (j : Fin ps.length), t (k * ps.length + j.1) = ps[j.1])
    {z : ℕ → CoordSpace fp.totalDim}
    (hz : IsSequentialMapTraj (fun p : PairIdx fp.numModules ↦ pairConstraintSet fp p.1.1 p.1.2)
      (fun _ ↦ lam) t z)
    (k : ℕ) :
    z ((k + 1) * ps.length) ∈ relaxedSweepSet fp lam ps (z (k * ps.length)) := by
  rw [isSequentialMapTraj_iff] at hz
  have haux : ∀ (l : List (PairIdx fp.numModules)) (m : ℕ),
      (∀ j : Fin l.length, t (m + j.1) = l[j.1]) →
      z (m + l.length) ∈ relaxedSweepSet fp lam l (z m) := by
    intro l; induction l with
    | nil => intro m _; simp
    | cons p l ih =>
      intro m hm; rw [relaxedSweepSet_cons, mem_iUnion₂]
      have h0 : t m = p := by simpa using hm ⟨0, Nat.succ_pos _⟩
      refine ⟨z (m + 1), by simpa [h0] using hz m, ?_⟩
      rw [List.length_cons, show m + (l.length + 1) = (m + 1) + l.length by omega]
      exact ih (m + 1) fun j ↦ by
        simpa [show m + 1 + j.1 = m + (j.1 + 1) by omega] using
          hm ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  rw [Nat.succ_mul]; exact haux ps (k * ps.length) (ht k)

/-- Clamp every module coordinate `(x_i, y_i)` into `[0, W - w_i] × [0, H - h_i]` and every
I/O pin coordinate into `[0, W] × [0, H]`. -/
noncomputable def clampToDie (fp : Floorplan) (z : CoordSpace fp.totalDim) :
    CoordSpace fp.totalDim :=
  mkCoord
    (fun r : Fin fp.totalDim ↦
      if hr : r.1 < fp.numModules then
        clampBox (fp.dieWidth - fp.width ⟨r.1, hr⟩) (xMod fp z ⟨r.1, hr⟩)
      else clampBox fp.dieWidth (z ⟨r.1, by have := r.isLt; omega⟩))
    (fun r : Fin fp.totalDim ↦
      if hr : r.1 < fp.numModules then
        clampBox (fp.dieHeight - fp.height ⟨r.1, hr⟩) (yMod fp z ⟨r.1, hr⟩)
      else clampBox fp.dieHeight (z ⟨fp.totalDim + r.1, by have := r.isLt; omega⟩))

theorem clampToDie_def (fp : Floorplan) (z : CoordSpace fp.totalDim) :
    clampToDie fp z =
      mkCoord
        (fun r : Fin fp.totalDim ↦
          if hr : r.1 < fp.numModules then
            clampBox (fp.dieWidth - fp.width ⟨r.1, hr⟩) (xMod fp z ⟨r.1, hr⟩)
          else clampBox fp.dieWidth (z ⟨r.1, by have := r.isLt; omega⟩))
        (fun r : Fin fp.totalDim ↦
          if hr : r.1 < fp.numModules then
            clampBox (fp.dieHeight - fp.height ⟨r.1, hr⟩) (yMod fp z ⟨r.1, hr⟩)
          else clampBox fp.dieHeight (z ⟨fp.totalDim + r.1, by have := r.isLt; omega⟩)) := by
  rfl

@[simp] theorem xMod_clampToDie (fp : Floorplan) (z : CoordSpace fp.totalDim)
    (i : Fin fp.numModules) :
    xMod fp (clampToDie fp z) i = clampBox (fp.dieWidth - fp.width i) (xMod fp z i) := by
  rw [clampToDie_def, xMod_mkCoord]; simp [i.isLt]

@[simp] theorem yMod_clampToDie (fp : Floorplan) (z : CoordSpace fp.totalDim)
    (i : Fin fp.numModules) :
    yMod fp (clampToDie fp z) i = clampBox (fp.dieHeight - fp.height i) (yMod fp z i) := by
  rw [clampToDie_def, yMod_mkCoord]; simp [i.isLt]

@[simp] theorem xIO_clampToDie (fp : Floorplan) (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) :
    xIO fp (clampToDie fp z) p = clampBox fp.dieWidth (xIO fp z p) := by
  rw [clampToDie_def, xIO_mkCoord]
  have hnot : ¬ fp.numModules + p.1 < fp.numModules := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  exact congrArg (clampBox fp.dieWidth) (congrArg z (Fin.ext (by simp only [xIOIdx_val])))

@[simp] theorem yIO_clampToDie (fp : Floorplan) (z : CoordSpace fp.totalDim) (p : Fin fp.numIO) :
    yIO fp (clampToDie fp z) p = clampBox fp.dieHeight (yIO fp z p) := by
  rw [clampToDie_def, yIO_mkCoord]
  have hnot : ¬ fp.numModules + p.1 < fp.numModules := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  exact congrArg (clampBox fp.dieHeight)
    (congrArg z (Fin.ext (by simp only [yIOIdx_val, Floorplan.totalDim_def]; omega)))

/-- Boundary-clamped single-pair `λ`-relaxed projection onto `pairConstraintSet fp i j`. -/
noncomputable def clampedRelaxedProjSet (fp : Floorplan) (i j : Fin fp.numModules) (lam : ℝ)
    (z : CoordSpace fp.totalDim) : Set (CoordSpace fp.totalDim) :=
  clampToDie fp '' relaxedProjSet (pairConstraintSet fp i j) lam z

theorem clampedRelaxedProjSet_def (fp : Floorplan) (i j : Fin fp.numModules) (lam : ℝ)
    (z : CoordSpace fp.totalDim) :
    clampedRelaxedProjSet fp i j lam z =
      clampToDie fp '' relaxedProjSet (pairConstraintSet fp i j) lam z := by rfl

@[simp, grind =] theorem mem_clampedRelaxedProjSet_iff {fp : Floorplan} {i j : Fin fp.numModules}
    {lam : ℝ} {z w : CoordSpace fp.totalDim} :
    w ∈ clampedRelaxedProjSet fp i j lam z ↔
      ∃ u ∈ relaxedProjSet (pairConstraintSet fp i j) lam z, clampToDie fp u = w := Iff.rfl

/-- Boundary-clamped sequential MAP trajectory predicate. -/
def IsClampedSequentialMapTraj (fp : Floorplan) (lam : ℕ → ℝ) (t : ℕ → PairIdx fp.numModules)
    (z : ℕ → CoordSpace fp.totalDim) : Prop :=
  ∀ n, z (n + 1) ∈ clampedRelaxedProjSet fp (t n).1.1 (t n).1.2 (lam n) (z n)

theorem isClampedSequentialMapTraj_def (fp : Floorplan) (lam : ℕ → ℝ)
    (t : ℕ → PairIdx fp.numModules) (z : ℕ → CoordSpace fp.totalDim) :
    IsClampedSequentialMapTraj fp lam t z ↔
      ∀ n, z (n + 1) ∈ clampedRelaxedProjSet fp (t n).1.1 (t n).1.2 (lam n) (z n) := Iff.rfl

@[simp, grind =] theorem isClampedSequentialMapTraj_iff {fp : Floorplan} {lam : ℕ → ℝ}
    {t : ℕ → PairIdx fp.numModules} {z : ℕ → CoordSpace fp.totalDim} :
    IsClampedSequentialMapTraj fp lam t z ↔
      ∀ n, z (n + 1) ∈ clampedRelaxedProjSet fp (t n).1.1 (t n).1.2 (lam n) (z n) := Iff.rfl

/-- Boundary-clamped sequential `λ`-relaxed sweep composition along a list of module pairs. -/
noncomputable def clampedSweepSet (fp : Floorplan) (lam : ℝ) :
    List (PairIdx fp.numModules) → CoordSpace fp.totalDim → Set (CoordSpace fp.totalDim)
  | [], z => {z}
  | p :: ps, z =>
      ⋃ w ∈ clampedRelaxedProjSet fp p.1.1 p.1.2 lam z, clampedSweepSet fp lam ps w

@[simp] theorem clampedSweepSet_nil (fp : Floorplan) (lam : ℝ) (z : CoordSpace fp.totalDim) :
    clampedSweepSet fp lam [] z = {z} := by rfl

@[simp] theorem clampedSweepSet_cons (fp : Floorplan) (lam : ℝ) (p : PairIdx fp.numModules)
    (ps : List (PairIdx fp.numModules)) (z : CoordSpace fp.totalDim) :
    clampedSweepSet fp lam (p :: ps) z =
      ⋃ w ∈ clampedRelaxedProjSet fp p.1.1 p.1.2 lam z, clampedSweepSet fp lam ps w := by rfl

/-- Any boundary-clamped sequential MAP trajectory following a periodic pair list `ps` steps
across each block of length `ps.length` via `clampedSweepSet fp lam ps`. -/
theorem mem_clampedSweepSet_of_traj {fp : Floorplan} {lam : ℝ}
    {ps : List (PairIdx fp.numModules)}
    {t : ℕ → PairIdx fp.numModules}
    (ht : ∀ k (j : Fin ps.length), t (k * ps.length + j.1) = ps[j.1])
    {z : ℕ → CoordSpace fp.totalDim}
    (hz : IsClampedSequentialMapTraj fp (fun _ ↦ lam) t z)
    (k : ℕ) :
    z ((k + 1) * ps.length) ∈ clampedSweepSet fp lam ps (z (k * ps.length)) := by
  rw [isClampedSequentialMapTraj_iff] at hz
  have haux : ∀ (l : List (PairIdx fp.numModules)) (m : ℕ),
      (∀ j : Fin l.length, t (m + j.1) = l[j.1]) →
      z (m + l.length) ∈ clampedSweepSet fp lam l (z m) := by
    intro l; induction l with
    | nil => intro m _; simp
    | cons p l ih =>
      intro m hm; rw [clampedSweepSet_cons, mem_iUnion₂]
      have h0 : t m = p := by simpa using hm ⟨0, Nat.succ_pos _⟩
      refine ⟨z (m + 1), by simpa [h0] using hz m, ?_⟩
      rw [List.length_cons, show m + (l.length + 1) = (m + 1) + l.length by omega]
      exact ih (m + 1) fun j ↦ by
        simpa [show m + 1 + j.1 = m + (j.1 + 1) by omega] using
          hm ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  rw [Nat.succ_mul]; exact haux ps (k * ps.length) (ht k)

end
end Papers.arxiv_2406_03165
