module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Agarwal, Sayan Bandyapadhyay,
   "Extraction Theorems With Small Extraction Numbers", arXiv:2411.18655,
   https://arxiv.org/abs/2411.18655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_18655.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Papers.arxiv_2411_18655.AxisSegments
import Papers.arxiv_2411_18655.Octants

/-!
# Extraction Theorem for 2D Disks

This module formalizes Theorem 1 (`\label{thm:extract-disks}`, `main.tex:145-150`) of Arjun Agarwal
and Sayan Bandyapadhyay, *Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`),
recalled from Bandyapadhyay–Maheshwari–Ramaswami (ITCS 2024) and Smorodinsky's 4-coloring theorem
for disk hypergraphs.

## Main definitions

* `Papers.arxiv_2411_18655.Disk2D`: a closed Euclidean disk in $\mathbb{R}^2$ with center
  `center : EuclideanSpace ℝ (Fin 2)` and radius `radius ≥ 0`.
* `Papers.arxiv_2411_18655.Disk2D.toSet`: the closed ball `Metric.closedBall center radius`.

## Main results

* `Papers.arxiv_2411_18655.disks_proper_four_coloring`: every finite family `𝒟` of closed 2D
  disks admits a proper 4-coloring of $H(\mathcal{D})$ (proved via the additively weighted Voronoi
  / Delaunay dual graph, `isPlanarDrawing_twoSegment`, and `PaperLib`'s Four Color Theorem).
* `Papers.arxiv_2411_18655.extract_disks` and `hasExtractionNumber_disks`: **Theorem 1**
  (`\label{thm:extract-disks}`, `main.tex:145-148`) — 2D disks admit an extraction number of `4`.
* `Papers.arxiv_2411_18655.exists_disks_tight_instance`,
  `not_hasExtractionNumber_disks_of_lt_four`, and `extraction_theorem_disks`: tightness of `4` via
  an explicit arrangement of 4 disks and 6 points (`main.tex:150`).
-/

public section

namespace Papers.arxiv_2411_18655

open scoped RealInnerProductSpace

/-- A closed Euclidean disk in $\mathbb{R}^2$ (`main.tex:145-150`). -/
@[ext]
structure Disk2D where
  /-- Center of the disk in $\mathbb{R}^2$. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Radius of the disk. -/
  radius : ℝ
  /-- Nonnegativity of the radius. -/
  radius_nonneg : 0 ≤ radius

/-- The closed Euclidean ball determined by a `Disk2D`. -/
noncomputable def Disk2D.toSet (D : Disk2D) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall D.center D.radius

/-- Membership characterization for `Disk2D.toSet`. -/
@[simp]
lemma Disk2D.mem_toSet_iff {D : Disk2D} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ D.toSet ↔ dist p D.center ≤ D.radius :=
  Iff.rfl

/-- Containment characterization for closed Euclidean disks in $\mathbb{R}^2$:
`D₁.toSet ⊆ D₂.toSet` iff `dist D₁.center D₂.center + D₁.radius ≤ D₂.radius`. -/
theorem Disk2D.toSet_subset_iff {D₁ D₂ : Disk2D} :
    D₁.toSet ⊆ D₂.toSet ↔ dist D₁.center D₂.center + D₁.radius ≤ D₂.radius := by
  constructor
  · intro hsub
    by_cases hceq : D₁.center = D₂.center
    · let p : EuclideanSpace ℝ (Fin 2) := D₁.center + pt2 D₁.radius 0
      have hp1 : p ∈ D₁.toSet := by
        rw [Disk2D.mem_toSet_iff, dist_eq_norm]
        have hsub' : p - D₁.center = pt2 D₁.radius 0 := by simp [p]
        rw [hsub', EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq D₁.radius_nonneg]
        exact le_rfl
      have hp2 : p ∈ D₂.toSet := hsub hp1
      rw [Disk2D.mem_toSet_iff, ← hceq, dist_eq_norm] at hp2
      have hsub' : p - D₁.center = pt2 D₁.radius 0 := by simp [p]
      rw [hsub', EuclideanSpace.norm_eq, Fin.sum_univ_two] at hp2
      simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq D₁.radius_nonneg] at hp2
      rw [hceq, dist_self, zero_add]
      exact hp2
    · let d : ℝ := ‖D₁.center - D₂.center‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hceq)
      let u : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (D₁.center - D₂.center)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀
          (ne_of_gt hd_pos)]
      let p : EuclideanSpace ℝ (Fin 2) := D₁.center + D₁.radius • u
      have hp1 : p ∈ D₁.toSet := by
        rw [Disk2D.mem_toSet_iff, dist_eq_norm]
        have hsub' : p - D₁.center = D₁.radius • u := by simp [p]
        rw [hsub', norm_smul, Real.norm_eq_abs, abs_of_nonneg D₁.radius_nonneg, hu_norm, mul_one]
      have hp2 : p ∈ D₂.toSet := hsub hp1
      rw [Disk2D.mem_toSet_iff, dist_eq_norm] at hp2
      have hsub2 : p - D₂.center = (d + D₁.radius) • u := by
        have h1 : D₁.center - D₂.center = d • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]
        calc p - D₂.center = (D₁.center - D₂.center) + D₁.radius • u := by
              simp only [p]; abel
          _ = d • u + D₁.radius • u := by rw [h1]
          _ = (d + D₁.radius) • u := (add_smul d D₁.radius u).symm
      rw [hsub2, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (le_of_lt hd_pos) D₁.radius_nonneg), hu_norm, mul_one] at hp2
      rw [dist_eq_norm]
      exact hp2
  · intro hle p hp
    rw [Disk2D.mem_toSet_iff] at hp ⊢
    calc dist p D₂.center ≤ dist p D₁.center + dist D₁.center D₂.center := dist_triangle _ _ _
      _ ≤ D₁.radius + dist D₁.center D₂.center := by linarith
      _ ≤ D₂.radius := by linarith

/-- Two closed disks with the same underlying set are equal. -/
theorem Disk2D.toSet_injective : Function.Injective Disk2D.toSet := by
  intro D₁ D₂ heq
  have h12 : dist D₁.center D₂.center + D₁.radius ≤ D₂.radius :=
    Disk2D.toSet_subset_iff.mp heq.subset
  have h21 : dist D₂.center D₁.center + D₂.radius ≤ D₁.radius :=
    Disk2D.toSet_subset_iff.mp heq.symm.subset
  rw [dist_comm] at h21
  have hd0 : dist D₁.center D₂.center = 0 := le_antisymm (by linarith) dist_nonneg
  exact Disk2D.ext (dist_eq_zero.mp hd0) (by linarith)

/-! ### Additively weighted Voronoi/Delaunay geometry and 4-coloring of disk hypergraphs -/

/-- Additively weighted distance $g(D, x) = \mathrm{dist}(x, c_D) - r_D$. -/
private noncomputable def wdist (D : Disk2D) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist x D.center - D.radius

private lemma wdist_le_zero_iff {D : Disk2D} {x : EuclideanSpace ℝ (Fin 2)} :
    wdist D x ≤ 0 ↔ x ∈ D.toSet := by
  simp only [wdist, sub_nonpos, Disk2D.mem_toSet_iff]

private lemma wdist_self_lt {D₁ D₂ : Disk2D} (hnot : ¬ D₁.toSet ⊆ D₂.toSet) :
    wdist D₁ D₁.center < wdist D₂ D₁.center := by
  have hgt : D₂.radius < dist D₁.center D₂.center + D₁.radius :=
    lt_of_not_ge (mt Disk2D.toSet_subset_iff.mpr hnot)
  simp only [wdist, dist_self, zero_sub]
  linarith

private lemma wdist_lipschitz (D : Disk2D) (x y : EuclideanSpace ℝ (Fin 2)) :
    |wdist D x - wdist D y| ≤ dist x y := by
  have h1 : wdist D x - wdist D y = dist x D.center - dist y D.center := by
    simp only [wdist]; ring
  rw [h1]
  exact abs_dist_sub_le x y D.center

/-- Strict interior dominance along a segment `[u.center, q]` in an additively weighted Voronoi
cell: if `wdist u q ≤ wdist w q` for all `w ∈ 𝒟'` and `𝒟'` is a containment antichain, then for
every `t ∈ [0, 1)`, `u` strictly minimizes `wdist` at `y = (1 - t) • u.center + t • q`. -/
private lemma wdist_strict_on_segment {𝒟' : Finset Disk2D}
    (hanti : ∀ D₁ ∈ 𝒟', ∀ D₂ ∈ 𝒟', D₁.toSet ⊆ D₂.toSet → D₁ = D₂)
    {u w : Disk2D} (hu : u ∈ 𝒟') (hw : w ∈ 𝒟') (hne : w ≠ u)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : wdist u q ≤ wdist w q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    wdist u ((1 - t) • u.center + t • q) < wdist w ((1 - t) • u.center + t • q) := by
  set y : EuclideanSpace ℝ (Fin 2) := (1 - t) • u.center + t • q
  have hy_sub_u : y - u.center = t • (q - u.center) := by
    simp only [y, sub_smul, one_smul, smul_sub]
    abel
  have hq_sub_y : q - y = (1 - t) • (q - u.center) := by
    simp only [y, sub_smul, one_smul, smul_sub]
    abel
  have hdyu : dist y u.center = t * dist q u.center := by
    rw [dist_eq_norm, dist_eq_norm, hy_sub_u, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hdqy : dist q y = (1 - t) * dist q u.center := by
    rw [dist_eq_norm, dist_eq_norm, hq_sub_y, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have htri : dist q w.center ≤ dist q y + dist y w.center := dist_triangle q y w.center
  have hle : wdist u y ≤ wdist w y := by
    simp only [wdist] at hq ⊢
    linarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  have htri_eq : dist q w.center = dist q y + dist y w.center := by
    simp only [wdist] at hq heq
    linarith
  set a : EuclideanSpace ℝ (Fin 2) := q - y
  set b : EuclideanSpace ℝ (Fin 2) := y - w.center
  have hab : a + b = q - w.center := by simp only [a, b]; abel
  have hnorm_eq : ‖a + b‖ = ‖a‖ + ‖b‖ := by
    rw [hab, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact htri_eq
  -- Case 1: `a = 0`, so `q = u.center`.
  by_cases ha0 : ‖a‖ = 0
  · have hq_eq : q = u.center := by
      have h0 : dist q y = 0 := by rwa [dist_eq_norm]
      rw [hdqy] at h0
      have hd0 : dist q u.center = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h2
        · linarith
        · exact h2
      exact dist_eq_zero.mp hd0
    have hy_eq : y = u.center := by
      simp only [y, hq_eq]
      rw [← add_smul]
      simp
    have hnot : ¬ u.toSet ⊆ w.toSet := fun hsub ↦ hne (hanti u hu w hw hsub).symm
    have hlt := wdist_self_lt hnot
    rw [hy_eq] at heq
    linarith
  -- Case 2: `b = 0`, so `y = w.center`.
  · by_cases hb0 : ‖b‖ = 0
    · have hy_eq : y = w.center := sub_eq_zero.mp (norm_eq_zero.mp hb0)
      have hdist_wu : dist w.center u.center = u.radius - w.radius := by
        simp only [wdist, hy_eq, dist_self, zero_sub] at heq
        linarith
      have hsub : w.toSet ⊆ u.toSet :=
        Disk2D.toSet_subset_iff.mpr (by linarith)
      exact hne (hanti w hw u hu hsub)
    -- Case 3: both `a ≠ 0` and `b ≠ 0`, so `a, b` are positively collinear.
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      have hinner : ⟪a, b⟫ = ‖a‖ * ‖b‖ := by
        have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm_eq
        rw [norm_add_sq_real] at hsq
        nlinarith
      have hcol : ‖b‖ • a = ‖a‖ • b := by
        have hsq : ‖‖b‖ • a - ‖a‖ • b‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a),
            abs_of_nonneg (norm_nonneg b), hinner]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have h1mt : 0 < 1 - t := by linarith
      have hcu_sub : (1 - t) • (u.center - w.center) = (1 - t) • b - t • a := by
        calc (1 - t) • (u.center - w.center)
            = (1 - t) • ((y - w.center) - (y - u.center)) := by congr 1; abel
          _ = (1 - t) • b - (1 - t) • (t • (q - u.center)) := by
              rw [smul_sub, hy_sub_u]
          _ = (1 - t) • b - t • ((1 - t) • (q - u.center)) := by
              rw [smul_smul, smul_smul, mul_comm]
          _ = (1 - t) • b - t • a := by rw [← hq_sub_y]
      have hscaled :
          ((1 - t) * ‖a‖) • (u.center - w.center) = ((1 - t) * ‖b‖ - t * ‖a‖) • a := by
        calc ((1 - t) * ‖a‖) • (u.center - w.center)
            = ‖a‖ • ((1 - t) • (u.center - w.center)) := by rw [mul_comm, mul_smul]
          _ = ‖a‖ • ((1 - t) • b - t • a) := by rw [hcu_sub]
          _ = (1 - t) • (‖a‖ • b) - (t * ‖a‖) • a := by
              rw [smul_sub, smul_smul, smul_smul, mul_comm ‖a‖ (1 - t), ← smul_smul,
                mul_comm ‖a‖ t]
          _ = (1 - t) • (‖b‖ • a) - (t * ‖a‖) • a := by rw [← hcol]
          _ = ((1 - t) * ‖b‖ - t * ‖a‖) • a := by rw [smul_smul, sub_smul]
      have hnorms := congrArg norm hscaled
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos h1mt ha_pos)] at hnorms
      have hcancel_a : (1 - t) * ‖u.center - w.center‖ = |(1 - t) * ‖b‖ - t * ‖a‖| :=
        mul_right_cancel₀ (ne_of_gt ha_pos) (by linarith)
      have ha_eq : ‖a‖ = (1 - t) * dist q u.center := by rw [← dist_eq_norm, hdqy]
      have hdiff : (1 - t) * ‖b‖ - t * ‖a‖ = (1 - t) * (w.radius - u.radius) := by
        have hb_eq : ‖b‖ - t * dist q u.center = w.radius - u.radius := by
          simp only [wdist] at heq
          rw [← dist_eq_norm, ← hdyu]
          linarith
        rw [ha_eq]
        nlinarith
      rw [hdiff, abs_mul, abs_of_pos h1mt] at hcancel_a
      have hdist_uw : dist u.center w.center = |w.radius - u.radius| := by
        rw [dist_eq_norm]
        exact mul_left_cancel₀ (ne_of_gt h1mt) hcancel_a
      rcases le_total u.radius w.radius with hruw | hrwu
      · rw [abs_of_nonneg (sub_nonneg.mpr hruw)] at hdist_uw
        have hsub : u.toSet ⊆ w.toSet := Disk2D.toSet_subset_iff.mpr (by linarith)
        exact hne (hanti u hu w hw hsub).symm
      · rw [abs_of_nonpos (sub_nonpos.mpr hrwu), neg_sub] at hdist_uw
        rw [dist_comm] at hdist_uw
        have hsub : w.toSet ⊆ u.toSet := Disk2D.toSet_subset_iff.mpr (by linarith)
        exact hne (hanti w hw u hu hsub)

/-- Map `EuclideanSpace ℝ (Fin 2)` to `ℂ` via `(x, y) ↦ x + y i`. -/
private def toComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨p 0, p 1⟩

private lemma toComplex_injective : Function.Injective toComplex := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma toComplex_lineMap (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (1 - t) • toComplex p + t • toComplex q = toComplex ((1 - t) • p + t • q) := by
  apply Complex.ext
  · simp [toComplex, Complex.real_smul]
  · simp [toComplex, Complex.real_smul]

/-- Additively weighted Delaunay graph on a finite containment antichain `𝒟'` of 2D disks:
two distinct disks `u, v` are adjacent iff there exists a point `q ∈ ℝ²` where `u` and `v` are
strictly the unique minimizers of `wdist · q`. -/
private def diskDelaunayGraph (𝒟' : Finset Disk2D) :
    SimpleGraph { D : Disk2D // D ∈ 𝒟' } where
  Adj u v := u ≠ v ∧ ∃ q : EuclideanSpace ℝ (Fin 2),
    wdist u.1 q = wdist v.1 q ∧
    ∀ w : { D : Disk2D // D ∈ 𝒟' }, w ≠ u → w ≠ v → wdist u.1 q < wdist w.1 q
  symm := ⟨fun _ _ ⟨hne, q, heq, hstrict⟩ ↦
    ⟨hne.symm, q, heq.symm, fun w hwv hwu ↦ heq ▸ hstrict w hwu hwv⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Planarity of `diskDelaunayGraph 𝒟'` on a finite containment antichain `𝒟'` via
`isPlanarDrawing_twoSegment` and `wdist_strict_on_segment`. -/
private theorem diskDelaunayGraph_isTopologicallyPlanar (𝒟' : Finset Disk2D)
    (hanti : ∀ D₁ ∈ 𝒟', ∀ D₂ ∈ 𝒟', D₁.toSet ⊆ D₂.toSet → D₁ = D₂) :
    (diskDelaunayGraph 𝒟').IsTopologicallyPlanar := by
  classical
  let G := diskDelaunayGraph 𝒟'
  -- Pick a symmetric witness `q(s(u, v))` indexed by the unordered edge `e : Sym2 ↥𝒟'`.
  let isEdgeWitness (e : Sym2 { D : Disk2D // D ∈ 𝒟' }) (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
    (∀ u ∈ e, ∀ v ∈ e, wdist u.1 q = wdist v.1 q) ∧
    (∀ u ∈ e, ∀ w : { D : Disk2D // D ∈ 𝒟' }, w ∉ e → wdist u.1 q < wdist w.1 q)
  have hex_witness : ∀ ⦃u v : { D : Disk2D // D ∈ 𝒟' }⦄, G.Adj u v →
      ∃ q : EuclideanSpace ℝ (Fin 2), isEdgeWitness s(u, v) q := by
    rintro u v ⟨-, q, heq, hstrict⟩
    refine ⟨q, ?_, ?_⟩
    · intro x hx y hy
      simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    · intro x hx w hw
      simp only [Sym2.mem_iff, not_or] at hx hw
      rcases hx with rfl | rfl
      · exact hstrict w hw.1 hw.2
      · rw [← heq]; exact hstrict w hw.1 hw.2
  let edgePt (e : Sym2 { D : Disk2D // D ∈ 𝒟' }) : EuclideanSpace ℝ (Fin 2) :=
    if h : ∃ q, isEdgeWitness e q then h.choose else pt2 0 0
  have hedgePt_spec : ∀ ⦃u v : { D : Disk2D // D ∈ 𝒟' }⦄ (h : G.Adj u v),
      wdist u.1 (edgePt s(u, v)) = wdist v.1 (edgePt s(u, v)) ∧
      ∀ w : { D : Disk2D // D ∈ 𝒟' }, w ≠ u → w ≠ v →
        wdist u.1 (edgePt s(u, v)) < wdist w.1 (edgePt s(u, v)) := by
    intro u v h
    have hex := hex_witness h
    have hspec : isEdgeWitness s(u, v) (edgePt s(u, v)) := by
      dsimp only [edgePt]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec
    exact ⟨hspec.1 u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v),
      fun w hwu hwv ↦ hspec.2 u (Sym2.mem_mk_left u v) w (by simp [hwu, hwv])⟩
  have hseg_strict : ∀ ⦃u v : { D : Disk2D // D ∈ 𝒟' }⦄ (h : G.Adj u v) {t : ℝ},
      0 ≤ t → t < 1 → ∀ w : { D : Disk2D // D ∈ 𝒟' }, w ≠ u →
      wdist u.1 ((1 - t) • u.1.center + t • edgePt s(u, v)) <
        wdist w.1 ((1 - t) • u.1.center + t • edgePt s(u, v)) := by
    intro u v h t ht0 ht1 w hwu
    have hspec := hedgePt_spec h
    have hqle : wdist u.1 (edgePt s(u, v)) ≤ wdist w.1 (edgePt s(u, v)) := by
      by_cases hwv : w = v
      · subst hwv; exact le_of_eq hspec.1
      · exact le_of_lt (hspec.2 w hwu hwv)
    exact wdist_strict_on_segment hanti u.2 w.2 (fun heq ↦ hwu (Subtype.ext heq)) hqle ht0 ht1
  let ν : { D : Disk2D // D ∈ 𝒟' } → ℂ := fun u ↦ toComplex u.1.center
  let m : ∀ ⦃u v : { D : Disk2D // D ∈ 𝒟' }⦄, G.Adj u v → ℂ :=
    fun u v _ ↦ toComplex (edgePt s(u, v))
  have hmid_disj : ∀ ⦃u v u' v' : { D : Disk2D // D ∈ 𝒟' }⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      m h = m h' → s(u, v) = s(u', v') := by
    intro u v u' v' h h' hmeq
    have hqeq : edgePt s(u, v) = edgePt s(u', v') := toComplex_injective hmeq
    have hs1 := hedgePt_spec h
    have hs2 := hedgePt_spec h'
    rw [hqeq] at hs1
    have hu_in : u = u' ∨ u = v' := by
      by_contra hnot
      push Not at hnot
      have h1 : wdist u'.1 (edgePt s(u', v')) < wdist u.1 (edgePt s(u', v')) :=
        hs2.2 u hnot.1 hnot.2
      have h2 : wdist u.1 (edgePt s(u', v')) ≤ wdist u'.1 (edgePt s(u', v')) := by
        by_cases h'v : u' = v
        · subst h'v; exact le_of_eq hs1.1
        · exact le_of_lt (hs1.2 u' (Ne.symm hnot.1) h'v)
      linarith
    have hv_in : v = u' ∨ v = v' := by
      by_contra hnot
      push Not at hnot
      have h1 : wdist u'.1 (edgePt s(u', v')) < wdist v.1 (edgePt s(u', v')) :=
        hs2.2 v hnot.1 hnot.2
      have h2 : wdist v.1 (edgePt s(u', v')) ≤ wdist u'.1 (edgePt s(u', v')) := by
        rw [← hs1.1]
        by_cases h'u : u' = u
        · subst h'u; exact le_rfl
        · exact le_of_lt (hs1.2 u' h'u (Ne.symm hnot.1))
      linarith
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact (h.1 rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (h.1 rfl).elim
  refine SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar
    (isPlanarDrawing_twoSegment G ν m ?_ ?_ ?_ hmid_disj ?_ ?_)
  · -- (1) Injective ν
    intro u v h
    have hc : u.1.center = v.1.center := toComplex_injective h
    rcases le_total u.1.radius v.1.radius with hle | hle
    · have hsub : u.1.toSet ⊆ v.1.toSet :=
        Disk2D.toSet_subset_iff.mpr (by rw [hc, dist_self]; linarith)
      exact Subtype.ext (hanti u.1 u.2 v.1 v.2 hsub)
    · have hsub : v.1.toSet ⊆ u.1.toSet :=
        Disk2D.toSet_subset_iff.mpr (by rw [hc, dist_self]; linarith)
      exact (Subtype.ext (hanti v.1 v.2 u.1 u.2 hsub)).symm
  · -- (2) hm_symm
    intro u v _
    dsimp only [m]
    rw [Sym2.eq_swap]
  · -- (3) hvertex: no vertex lies on `(1 - t) • ν u + t • m h` for `0 < t ≤ 1`.
    intro u v h w t ht0 ht1 heq
    rw [toComplex_lineMap] at heq
    have hpeq : (1 - t) • u.1.center + t • edgePt s(u, v) = w.1.center := toComplex_injective heq
    rcases eq_or_lt_of_le ht1 with rfl | htlt
    · have hqeq : edgePt s(u, v) = w.1.center := by simpa using hpeq
      have hs := hedgePt_spec h
      rw [hqeq] at hs
      by_cases hwu : w = u
      · subst hwu
        have hlt := wdist_self_lt (fun hsub ↦ h.1 (Subtype.ext (hanti w.1 w.2 v.1 v.2 hsub)))
        linarith [hs.1]
      · by_cases hwv : w = v
        · subst hwv
          have hlt := wdist_self_lt (fun hsub ↦ h.1 (Subtype.ext (hanti w.1 w.2 u.1 u.2 hsub)).symm)
          linarith [hs.1]
        · have hlt1 := hs.2 w hwu hwv
          have hlt2 := wdist_self_lt (fun hsub ↦ hwu (Subtype.ext (hanti w.1 w.2 u.1 u.2 hsub)))
          linarith
    · by_cases hwu : w = u
      · subst hwu
        have hqeq : edgePt s(w, v) = w.1.center := by
          have h1 : t • (edgePt s(w, v) - w.1.center) = 0 := by
            have : (1 - t) • w.1.center + t • edgePt s(w, v) - w.1.center = 0 :=
              sub_eq_zero.mpr hpeq
            convert this using 1
            simp only [sub_smul, one_smul, smul_sub]
            abel
          rcases smul_eq_zero.mp h1 with ht0' | hsub0
          · linarith
          · exact sub_eq_zero.mp hsub0
        have hs := hedgePt_spec h
        rw [hqeq] at hs
        have hlt := wdist_self_lt (fun hsub ↦ h.1 (Subtype.ext (hanti w.1 w.2 v.1 v.2 hsub)))
        linarith [hs.1]
      · have hlt1 := hseg_strict h (le_of_lt ht0) htlt w hwu
        rw [hpeq] at hlt1
        have hlt2 := wdist_self_lt (fun hsub ↦ hwu (Subtype.ext (hanti w.1 w.2 u.1 u.2 hsub)))
        linarith
  · -- (5) hhalf_mid: no open half-segment meets any edge bend.
    intro u v u' v' h h' t ht0 ht1 heq
    rw [toComplex_lineMap] at heq
    have hpeq : (1 - t) • u.1.center + t • edgePt s(u, v) = edgePt s(u', v') :=
      toComplex_injective heq
    have hs' := hedgePt_spec h'
    by_cases huu' : u = u'
    · subst huu'
      have hlt := hseg_strict h (le_of_lt ht0) ht1 v' h'.1.symm
      rw [hpeq] at hlt
      linarith [hs'.1]
    · have hlt := hseg_strict h (le_of_lt ht0) ht1 u' (Ne.symm huu')
      rw [hpeq] at hlt
      have hle : wdist u'.1 (edgePt s(u', v')) ≤ wdist u.1 (edgePt s(u', v')) := by
        by_cases huv' : u = v'
        · subst huv'; exact le_of_eq hs'.1
        · exact le_of_lt (hs'.2 u huu' huv')
      linarith
  · -- (6) hhalf_half: open half-segments are pairwise disjoint.
    intro u v u' v' h h' s t hs0 hs1 ht0 ht1 heq
    rw [toComplex_lineMap, toComplex_lineMap] at heq
    have hpeq : (1 - s) • u.1.center + s • edgePt s(u, v) =
        (1 - t) • u'.1.center + t • edgePt s(u', v') := toComplex_injective heq
    have hu_eq : u = u' := by
      by_contra hne
      have h1 := hseg_strict h (le_of_lt hs0) hs1 u' (Ne.symm hne)
      have h2 := hseg_strict h' (le_of_lt ht0) ht1 u hne
      rw [hpeq] at h1
      linarith
    subst hu_eq
    have hvec : s • (edgePt s(u, v) - u.1.center) = t • (edgePt s(u, v') - u.1.center) := by
      have h1 : (1 - s) • u.1.center + s • edgePt s(u, v) - u.1.center =
          (1 - t) • u.1.center + t • edgePt s(u, v') - u.1.center := congrArg (· - u.1.center) hpeq
      convert h1 using 1 <;> (simp only [sub_smul, one_smul, smul_sub]; abel)
    have hst : s = t := by
      rcases lt_trichotomy s t with hlt | hEq | hgt
      · exfalso
        have hq' : edgePt s(u, v') = (1 - s / t) • u.1.center + (s / t) • edgePt s(u, v) := by
          have h1 : edgePt s(u, v') - u.1.center = (s / t) • (edgePt s(u, v) - u.1.center) := by
            rw [div_eq_inv_mul, mul_smul, hvec, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul]
          calc edgePt s(u, v') = u.1.center + (edgePt s(u, v') - u.1.center) := by abel
            _ = u.1.center + (s / t) • (edgePt s(u, v) - u.1.center) := by rw [h1]
            _ = (1 - s / t) • u.1.center + (s / t) • edgePt s(u, v) := by
                simp only [sub_smul, one_smul, smul_sub]; abel
        have hstr := hseg_strict h (le_of_lt (div_pos hs0 ht0)) ((div_lt_one ht0).mpr hlt)
          v' h'.1.symm
        rw [← hq'] at hstr
        linarith [(hedgePt_spec h').1]
      · exact hEq
      · exfalso
        have hq : edgePt s(u, v) = (1 - t / s) • u.1.center + (t / s) • edgePt s(u, v') := by
          have h1 : edgePt s(u, v) - u.1.center = (t / s) • (edgePt s(u, v') - u.1.center) := by
            rw [div_eq_inv_mul, mul_smul, ← hvec, smul_smul, inv_mul_cancel₀ (ne_of_gt hs0),
              one_smul]
          calc edgePt s(u, v) = u.1.center + (edgePt s(u, v) - u.1.center) := by abel
            _ = u.1.center + (t / s) • (edgePt s(u, v') - u.1.center) := by rw [h1]
            _ = (1 - t / s) • u.1.center + (t / s) • edgePt s(u, v') := by
                simp only [sub_smul, one_smul, smul_sub]; abel
        have hstr := hseg_strict h' (le_of_lt (div_pos ht0 hs0)) ((div_lt_one hs0).mpr hgt)
          v h.1.symm
        rw [← hq] at hstr
        linarith [(hedgePt_spec h).1]
    subst hst
    have hqeq : edgePt s(u, v) = edgePt s(u, v') := by
      have h1 : s • (edgePt s(u, v) - edgePt s(u, v')) = 0 := by
        rw [smul_sub]
        have := sub_eq_zero.mpr hvec
        convert this using 1
        simp only [smul_sub]
        abel
      rcases smul_eq_zero.mp h1 with hs0' | hsub0
      · linarith
      · exact sub_eq_zero.mp hsub0
    have hsym := hmid_disj h h' (congrArg toComplex hqeq)
    have hv_eq : v = v' := by
      have hv_mem : v ∈ s(u, v') := hsym ▸ Sym2.mem_mk_right u v
      simp only [Sym2.mem_iff] at hv_mem
      rcases hv_mem with rfl | rfl
      · exact (h.1 rfl).elim
      · rfl
    exact ⟨rfl, hv_eq, rfl⟩

/-- Elementary algebraic lower and upper bounds on `‖x + ρ • v‖` without derivatives. -/
private lemma norm_add_smul_bounds {x v : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (ρ : ℝ) :
    ‖x‖ + ρ * ⟪‖x‖⁻¹ • x, v⟫ ≤ ‖x + ρ • v‖ ∧
    ‖x + ρ • v‖ ≤ ‖x‖ + ρ * ⟪‖x‖⁻¹ • x, v⟫ + ρ ^ 2 * ‖v‖ ^ 2 / (2 * ‖x‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_ne : ‖x‖ ≠ 0 := ne_of_gt hx_pos
  set u := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_ne]
  have hinner_u : ‖x‖ * ⟪u, v⟫ = ⟪x, v⟫ := by
    simp only [u, real_inner_smul_left]
    field_simp [hx_ne]
  have hsq_exp : ‖x + ρ • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * ρ * ⟪x, v⟫ + ρ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  constructor
  · by_cases hneg : ‖x‖ + ρ * ⟪u, v⟫ ≤ 0
    · exact le_trans hneg (norm_nonneg _)
    · have hpos : 0 ≤ ‖x‖ + ρ * ⟪u, v⟫ := le_of_lt (lt_of_not_ge hneg)
      have hcs : |⟪u, v⟫| ≤ ‖v‖ := by
        simpa [hu_norm] using abs_real_inner_le_norm u v
      have hcs_sq : ⟪u, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs ⟪u, v⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hle_sq : (‖x‖ + ρ * ⟪u, v⟫) ^ 2 ≤ ‖x + ρ • v‖ ^ 2 := by
        rw [hsq_exp]
        have h1 : 2 * ρ * (‖x‖ * ⟪u, v⟫) = 2 * ρ * ⟪x, v⟫ := by rw [hinner_u]
        have h2 : ρ ^ 2 * ⟪u, v⟫ ^ 2 ≤ ρ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg ρ)
        have h3 : (‖x‖ + ρ * ⟪u, v⟫) ^ 2 =
            ‖x‖ ^ 2 + 2 * ρ * (‖x‖ * ⟪u, v⟫) + ρ ^ 2 * ⟪u, v⟫ ^ 2 := by ring
        linarith
      nlinarith [norm_nonneg (x + ρ • v)]
  · set s := ρ * ⟪u, v⟫ + ρ ^ 2 * ‖v‖ ^ 2 / (2 * ‖x‖)
    have h2rs : 2 * ‖x‖ * s = 2 * ρ * ⟪x, v⟫ + ρ ^ 2 * ‖v‖ ^ 2 := by
      simp only [s]
      have h1 : 2 * ‖x‖ * (ρ * ⟪u, v⟫) = 2 * ρ * ⟪x, v⟫ := by rw [← hinner_u]; ring
      have h2 : 2 * ‖x‖ * (ρ ^ 2 * ‖v‖ ^ 2 / (2 * ‖x‖)) = ρ ^ 2 * ‖v‖ ^ 2 := by
        field_simp [hx_ne]
      linarith
    have hrhs_nonneg : 0 ≤ ‖x‖ + s := by
      have hprod : 0 ≤ 2 * ‖x‖ * (‖x‖ + s) := by
        have hcalc : 2 * ‖x‖ * (‖x‖ + s) = ‖x‖ ^ 2 + ‖x + ρ • v‖ ^ 2 := by linarith
        rw [hcalc]
        positivity
      nlinarith
    have hle_sq : ‖x + ρ • v‖ ^ 2 ≤ (‖x‖ + s) ^ 2 := by
      have hdiff : (‖x‖ + s) ^ 2 - ‖x + ρ • v‖ ^ 2 = s ^ 2 := by linarith
      nlinarith [sq_nonneg s]
    nlinarith [norm_nonneg (x + ρ • v)]

/-- Every nontrivial incidence hyperedge of a finite containment antichain `𝒟'` of 2D disks
contains an edge of `diskDelaunayGraph 𝒟'`. -/
private lemma exists_diskDelaunay_edge (𝒟' : Finset Disk2D)
    (hanti : ∀ D₁ ∈ 𝒟', ∀ D₂ ∈ 𝒟', D₁.toSet ⊆ D₂.toSet → D₁ = D₂)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hnt : (incidenceSet 𝒟' Disk2D.toSet p).Nontrivial) :
    ∃ u v : { D : Disk2D // D ∈ 𝒟' },
      p ∈ u.1.toSet ∧ p ∈ v.1.toSet ∧ (diskDelaunayGraph 𝒟').Adj u v := by
  classical
  -- Step 1: Pick `i₀ ≠ j` in `o(p)` with `wdist i₀ p ≤ wdist j p`.
  rcases hnt with ⟨D₁, hD₁_inc, D₂, hD₂_inc, hne12⟩
  rcases mem_incidenceSet_iff.mp hD₁_inc with ⟨hD₁, hp₁⟩
  rcases mem_incidenceSet_iff.mp hD₂_inc with ⟨hD₂, hp₂⟩
  have ⟨i₀, hi₀, hi₀p, j, hj, hjp, hne_ij, hle_ij⟩ :
      ∃ i₀ ∈ 𝒟', p ∈ i₀.toSet ∧ ∃ j ∈ 𝒟', p ∈ j.toSet ∧ i₀ ≠ j ∧ wdist i₀ p ≤ wdist j p := by
    rcases le_total (wdist D₁ p) (wdist D₂ p) with h | h
    · exact ⟨D₁, hD₁, hp₁, D₂, hD₂, hp₂, hne12, h⟩
    · exact ⟨D₂, hD₂, hp₂, D₁, hD₁, hp₁, hne12.symm, h⟩
  -- Step 2: Walk along `σ(t) = (1 - t) • p + t • j.center` to the last tie point `t* ∈ [0, 1)`.
  let σ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • p + t • j.center
  have hσ_cont : Continuous σ := by
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub continuous_id).smul continuous_const
    · exact continuous_id.smul continuous_const
  have hwdist_cont : ∀ D : Disk2D, Continuous (fun t ↦ wdist D (σ t)) := fun D ↦
    ((hσ_cont.dist continuous_const).sub continuous_const)
  let A : Set ℝ :=
    Set.Icc (0 : ℝ) 1 ∩ ⋃ k ∈ 𝒟'.erase j, { t : ℝ | wdist k (σ t) ≤ wdist j (σ t) }
  have hA_ne : A.Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne_ij, hi₀⟩) ?_⟩
    simpa [σ] using hle_ij
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hA_closed : IsClosed A := by
    refine isClosed_Icc.inter ?_
    exact (𝒟'.erase j).finite_toSet.isClosed_biUnion fun k _ ↦
      isClosed_le (hwdist_cont k) (hwdist_cont j)
  let tstar : ℝ := sSup A
  have htstar_mem : tstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have htstar_lt1 : tstar < 1 := by
    refine lt_of_le_of_ne htstar_mem.1.2 ?_
    intro h1
    rcases Set.mem_iUnion₂.mp htstar_mem.2 with ⟨k, hk_er, hk_le⟩
    rcases Finset.mem_erase.mp hk_er with ⟨hk_ne, hk_in⟩
    simp only [Set.mem_ofPred_eq] at hk_le
    have hσ1 : σ tstar = j.center := by simp [σ, h1]
    rw [hσ1] at hk_le
    have hlt := wdist_self_lt (fun hsub ↦ hk_ne (hanti j hj k hk_in hsub).symm)
    linarith
  let q : EuclideanSpace ℝ (Fin 2) := σ tstar
  -- `j` minimizes `wdist · q` over all of `𝒟'`.
  have hq_min : ∀ k ∈ 𝒟', wdist j q ≤ wdist k q := by
    intro k hk
    by_contra hlt
    have hlt' : wdist k (σ tstar) < wdist j (σ tstar) := lt_of_not_ge hlt
    have hkne : k ≠ j := by rintro rfl; exact lt_irrefl _ hlt'
    have hcont : Continuous (fun t ↦ wdist k (σ t) - wdist j (σ t)) :=
      (hwdist_cont k).sub (hwdist_cont j)
    have hev : ∀ᶠ t in nhds tstar, wdist k (σ t) - wdist j (σ t) < 0 :=
      hcont.continuousAt.eventually (Iio_mem_nhds (sub_neg.mpr hlt'))
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε_pos, hε⟩
    let t' : ℝ := tstar + min (ε / 2) ((1 - tstar) / 2)
    have ht'_gt : tstar < t' := by
      have : 0 < min (ε / 2) ((1 - tstar) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have ht'_le1 : t' ≤ 1 := by
      have := min_le_right (ε / 2) ((1 - tstar) / 2)
      linarith
    have ht'_dist : dist t' tstar < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left (ε / 2) ((1 - tstar) / 2)
      linarith
    have ht'_inA : t' ∈ A := by
      refine ⟨⟨le_trans htstar_mem.1.1 (le_of_lt ht'_gt), ht'_le1⟩,
        Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkne, hk⟩) ?_⟩
      exact le_of_lt (sub_neg.mp (hε ht'_dist))
    have hle_sup : t' ≤ tstar := le_csSup hA_bdd ht'_inA
    linarith
  -- Define the tie set `S = {k ∈ 𝒟' | wdist k q = wdist j q}`.
  let S : Finset Disk2D := 𝒟'.filter (fun k ↦ wdist k q = wdist j q)
  have hj_in_S : j ∈ S := Finset.mem_filter.mpr ⟨hj, rfl⟩
  have hS_ge2 : 2 ≤ S.card := by
    rcases Set.mem_iUnion₂.mp htstar_mem.2 with ⟨k₀, hk₀_er, hk₀_le⟩
    rcases Finset.mem_erase.mp hk₀_er with ⟨hk₀_ne, hk₀_in⟩
    have hk₀_eq : wdist k₀ q = wdist j q := le_antisymm hk₀_le (hq_min k₀ hk₀_in)
    have hsub : ({j, k₀} : Finset Disk2D) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hj_in_S
      · exact Finset.mem_filter.mpr ⟨hk₀_in, hk₀_eq⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hk₀_ne.symm] at this
  -- Every `k ∈ S` covers `p`!
  have hS_covers_p : ∀ k ∈ S, p ∈ k.toSet := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hkq⟩
    have hp_sub_q : p - q = tstar • (p - j.center) := by
      simp only [q, σ, sub_smul, one_smul, smul_sub]
      abel
    have hq_sub_j : q - j.center = (1 - tstar) • (p - j.center) := by
      simp only [q, σ, sub_smul, one_smul, smul_sub]
      abel
    have hdist_add : dist p j.center = dist p q + dist q j.center := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hp_sub_q, hq_sub_j, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htstar_mem.1.1,
        abs_of_nonneg (by linarith)]
      ring
    have htri : dist p k.center ≤ dist p q + dist q k.center := dist_triangle p q k.center
    rw [← wdist_le_zero_iff] at hjp ⊢
    simp only [wdist] at hkq hjp ⊢
    linarith
  -- If `S.card = 2`, `q` already witnesses an edge in `diskDelaunayGraph 𝒟'`.
  by_cases hS2 : S.card = 2
  · rcases Finset.card_eq_two.mp hS2 with ⟨a, b, hab, hSeq⟩
    have haS : a ∈ S := hSeq.symm ▸ Finset.mem_insert_self a {b}
    have hbS : b ∈ S := hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha_in : a ∈ 𝒟' := (Finset.mem_filter.mp haS).1
    have hb_in : b ∈ 𝒟' := (Finset.mem_filter.mp hbS).1
    have ha_eq : wdist a q = wdist j q := (Finset.mem_filter.mp haS).2
    have hb_eq : wdist b q = wdist j q := (Finset.mem_filter.mp hbS).2
    refine ⟨⟨a, ha_in⟩, ⟨b, hb_in⟩, hS_covers_p a haS, hS_covers_p b hbS,
      fun h ↦ hab (congrArg Subtype.val h), q, ha_eq.trans hb_eq.symm, ?_⟩
    intro w hwa hwb
    have hw_notS : w.1 ∉ S := by
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hwa (Subtype.ext h), fun h ↦ hwb (Subtype.ext h)⟩
    have hw_ne_eq : wdist w.1 q ≠ wdist j q :=
      fun heq ↦ hw_notS (Finset.mem_filter.mpr ⟨w.2, heq⟩)
    have hlt := lt_of_le_of_ne (hq_min w.1 w.2) hw_ne_eq.symm
    linarith
  -- Step 3 (`S.card ≥ 3`): perturb `q` using the closest unit-vector pair `(a, b)` in `S`.
  · have hS_ge3 : 3 ≤ S.card := by omega
    have hq_ne_center : ∀ k ∈ S, q - k.center ≠ 0 := by
      intro k hk hzero
      have hqc : q = k.center := sub_eq_zero.mp hzero
      have hker : (S.erase k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hk]
        omega
      rcases hker with ⟨m, hm⟩
      rcases Finset.mem_erase.mp hm with ⟨hmk, hmS⟩
      have hk_in : k ∈ 𝒟' := (Finset.mem_filter.mp hk).1
      have hm_in : m ∈ 𝒟' := (Finset.mem_filter.mp hmS).1
      have hkeq : wdist k q = wdist m q :=
        (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hmS).2.symm
      rw [hqc] at hkeq
      have hlt := wdist_self_lt (fun hsub ↦ hmk (hanti k hk_in m hm_in hsub).symm)
      linarith
    let uvec (k : Disk2D) : EuclideanSpace ℝ (Fin 2) := ‖q - k.center‖⁻¹ • (q - k.center)
    have huvec_norm : ∀ k ∈ S, ‖uvec k‖ = 1 := by
      intro k hk
      have hpos : 0 < ‖q - k.center‖ := norm_pos_iff.mpr (hq_ne_center k hk)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have huvec_inj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → uvec a ≠ uvec b := by
      intro a ha b hb hab heq
      have ha_in : a ∈ 𝒟' := (Finset.mem_filter.mp ha).1
      have hb_in : b ∈ 𝒟' := (Finset.mem_filter.mp hb).1
      have hweq : wdist a q = wdist b q :=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      have hda_pos : 0 < ‖q - a.center‖ := norm_pos_iff.mpr (hq_ne_center a ha)
      have hdb_pos : 0 < ‖q - b.center‖ := norm_pos_iff.mpr (hq_ne_center b hb)
      have hqa : q - a.center = ‖q - a.center‖ • uvec a := by
        simp only [uvec, smul_smul, mul_inv_cancel₀ (ne_of_gt hda_pos), one_smul]
      have hqb : q - b.center = ‖q - b.center‖ • uvec a := by
        rw [heq]
        simp only [uvec, smul_smul, mul_inv_cancel₀ (ne_of_gt hdb_pos), one_smul]
      have hba : b.center - a.center = (‖q - a.center‖ - ‖q - b.center‖) • uvec a := by
        calc b.center - a.center = (q - a.center) - (q - b.center) := by abel
          _ = ‖q - a.center‖ • uvec a - ‖q - b.center‖ • uvec a := congrArg₂ (· - ·) hqa hqb
          _ = (‖q - a.center‖ - ‖q - b.center‖) • uvec a := (sub_smul _ _ _).symm
      have hdist_ba : dist b.center a.center = |a.radius - b.radius| := by
        rw [dist_eq_norm, hba, norm_smul, Real.norm_eq_abs, huvec_norm a ha, mul_one]
        have hdiff : ‖q - a.center‖ - ‖q - b.center‖ = a.radius - b.radius := by
          simp only [wdist, dist_eq_norm] at hweq
          linarith
        rw [hdiff]
      rcases le_total b.radius a.radius with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist_ba
        exact hab (hanti b hb_in a ha_in (Disk2D.toSet_subset_iff.mpr (by linarith))).symm
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, dist_comm] at hdist_ba
        exact hab (hanti a ha_in b hb_in (Disk2D.toSet_subset_iff.mpr (by linarith)))
    -- Pick distinct `(a, b)` in `S.offDiag` maximizing `⟪uvec a, uvec b⟫`.
    have hoff_ne : S.offDiag.Nonempty := by
      have hS1 : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp hS1 with ⟨x, hx, y, hy, hxy⟩
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    obtain ⟨⟨a, b⟩, hab_off, hab_max⟩ :=
      Finset.exists_max_image S.offDiag (fun z ↦ ⟪uvec z.1, uvec z.2⟫) hoff_ne
    rcases Finset.mem_offDiag.mp hab_off with ⟨haS, hbS, hab_ne⟩
    have hua_norm : ‖uvec a‖ = 1 := huvec_norm a haS
    have hub_norm : ‖uvec b‖ = 1 := huvec_norm b hbS
    have hinner_ab_lt1 : ⟪uvec a, uvec b⟫ < 1 := by
      have hne_u : uvec a - uvec b ≠ 0 := sub_ne_zero.mpr (huvec_inj a haS b hbS hab_ne)
      have hpos : 0 < ‖uvec a - uvec b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_u)
      rw [norm_sub_sq_real, hua_norm, hub_norm] at hpos
      linarith
    let wdir : EuclideanSpace ℝ (Fin 2) := uvec a + uvec b
    let vperp : EuclideanSpace ℝ (Fin 2) := uvec a - uvec b
    let α : ℝ := 1 - ⟪uvec a, uvec b⟫
    have hα_pos : 0 < α := sub_pos.mpr hinner_ab_lt1
    have hinner_aw : ⟪uvec a, -wdir⟫ = -(1 + ⟪uvec a, uvec b⟫) := by
      simp only [wdir, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, hua_norm]
      ring
    have hinner_bw : ⟪uvec b, -wdir⟫ = -(1 + ⟪uvec a, uvec b⟫) := by
      simp only [wdir, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, hub_norm,
        real_inner_comm (uvec b) (uvec a)]
      ring
    have hinner_av : ⟪uvec a, vperp⟫ = α := by
      simp only [vperp, α, inner_sub_right, real_inner_self_eq_norm_sq, hua_norm]
      ring
    have hinner_bv : ⟪uvec b, vperp⟫ = -α := by
      simp only [vperp, α, inner_sub_right, real_inner_self_eq_norm_sq, hub_norm,
        real_inner_comm (uvec b) (uvec a)]
      ring
    -- Remaining elements `Srem = (S.erase a).erase b` are nonempty since `S.card ≥ 3`.
    let Srem : Finset Disk2D := (S.erase a).erase b
    have hSrem_ne : Srem.Nonempty := by
      have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
      have hb_in_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS⟩
      have h2 : Srem.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_in_er
      exact Finset.card_pos.mp (by omega)
    have hΔ_pos : ∀ c ∈ Srem, 0 < ⟪uvec c, -wdir⟫ - ⟪uvec a, -wdir⟫ := by
      intro c hc
      rcases Finset.mem_erase.mp hc with ⟨hcb, hc'⟩
      rcases Finset.mem_erase.mp hc' with ⟨hca, hcS⟩
      have hca_le : ⟪uvec a, uvec c⟫ ≤ ⟪uvec a, uvec b⟫ :=
        hab_max (a, c) (Finset.mem_offDiag.mpr ⟨haS, hcS, hca.symm⟩)
      have hcb_le : ⟪uvec b, uvec c⟫ ≤ ⟪uvec a, uvec b⟫ :=
        hab_max (b, c) (Finset.mem_offDiag.mpr ⟨hbS, hcS, hcb.symm⟩)
      have hcw : ⟪uvec c, -wdir⟫ = -(⟪uvec a, uvec c⟫ + ⟪uvec b, uvec c⟫) := by
        simp only [wdir, inner_neg_right, inner_add_right, real_inner_comm (uvec c)]
      rw [hcw, hinner_aw]
      linarith
    obtain ⟨c_min, hc_min_mem, hc_min_le⟩ :=
      Finset.exists_min_image Srem (fun c ↦ ⟪uvec c, -wdir⟫ - ⟪uvec a, -wdir⟫) hSrem_ne
    let Δ_min : ℝ := ⟪uvec c_min, -wdir⟫ - ⟪uvec a, -wdir⟫
    have hΔ_min_pos : 0 < Δ_min := hΔ_pos c_min hc_min_mem
    -- Minimum positive distance `d_min` from `q` to centers in `S`.
    have hS_ne : S.Nonempty := ⟨a, haS⟩
    obtain ⟨k_dmin, hk_dmin_mem, hk_dmin_le⟩ :=
      Finset.exists_min_image S (fun k ↦ ‖q - k.center‖) hS_ne
    let d_min : ℝ := ‖q - k_dmin.center‖
    have hd_min_pos : 0 < d_min := norm_pos_iff.mpr (hq_ne_center k_dmin hk_dmin_mem)
    -- Minimum gap `gap_out` for disks in `𝒟' \ S`.
    let Sout : Finset Disk2D := 𝒟' \ S
    let gap_out : ℝ :=
      if h : Sout.Nonempty then
        (Sout.image (fun k ↦ wdist k q - wdist j q)).min' (h.image _)
      else 1
    have hgap_out_pos : 0 < gap_out := by
      dsimp only [gap_out]
      split_ifs with h
      · rcases Finset.mem_image.mp
          (Finset.min'_mem (Sout.image (fun k ↦ wdist k q - wdist j q)) (h.image _)) with
          ⟨k, hk, heq⟩
        rcases Finset.mem_sdiff.mp hk with ⟨hk_in, hk_notS⟩
        have hne_w : wdist k q ≠ wdist j q := fun h' ↦ hk_notS (Finset.mem_filter.mpr ⟨hk_in, h'⟩)
        have hlt := lt_of_le_of_ne (hq_min k hk_in) hne_w.symm
        linarith
      · exact zero_lt_one
    have hgap_out_le : ∀ k ∈ Sout, gap_out ≤ wdist k q - wdist j q := by
      intro k hk
      have hne : Sout.Nonempty := ⟨k, hk⟩
      dsimp only [gap_out]
      simp only [hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
    -- Choose `η` and `ρ`.
    let η : ℝ := min 1 (Δ_min / 16)
    have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_leΔ : 4 * η ≤ Δ_min / 4 := by
      have := min_le_right (1 : ℝ) (Δ_min / 16)
      linarith
    let m_err : ℝ := min (Δ_min / 4) (η * α)
    have hm_err_pos : 0 < m_err := lt_min (by linarith) (mul_pos hη_pos hα_pos)
    let ρ : ℝ := min (d_min * m_err / 32) (gap_out / 16)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
    let vdir : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ -wdir + θ • vperp
    have hvdir_norm : ∀ θ : ℝ, |θ| ≤ η → ‖vdir θ‖ ≤ 4 := by
      intro θ hθ
      have hw_norm : ‖wdir‖ ≤ 2 := by
        calc ‖uvec a + uvec b‖ ≤ ‖uvec a‖ + ‖uvec b‖ := norm_add_le _ _
          _ = 2 := by rw [hua_norm, hub_norm]; norm_num
      have hv_norm : ‖vperp‖ ≤ 2 := by
        calc ‖uvec a - uvec b‖ ≤ ‖uvec a‖ + ‖uvec b‖ := norm_sub_le _ _
          _ = 2 := by rw [hua_norm, hub_norm]; norm_num
      have hθ1 : |θ| ≤ 1 := le_trans hθ hη_le1
      calc ‖-wdir + θ • vperp‖ ≤ ‖-wdir‖ + ‖θ • vperp‖ := norm_add_le _ _
        _ = ‖wdir‖ + |θ| * ‖vperp‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 2 + 1 * 2 := by nlinarith [norm_nonneg vperp]
        _ = 4 := by norm_num
    have herr_lt : ∀ (k : Disk2D) (_ : k ∈ S) (θ : ℝ), |θ| ≤ η →
        ρ ^ 2 * ‖vdir θ‖ ^ 2 / (2 * ‖q - k.center‖) < ρ * m_err := by
      intro k hk θ hθ
      have hdk : d_min ≤ ‖q - k.center‖ := hk_dmin_le k hk
      have hvn : ‖vdir θ‖ ≤ 4 := hvdir_norm θ hθ
      have hvsq : ‖vdir θ‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (vdir θ)]
      have hnum : ρ ^ 2 * ‖vdir θ‖ ^ 2 ≤ ρ ^ 2 * 16 := by nlinarith [sq_nonneg ρ]
      have hden_pos : 0 < 2 * ‖q - k.center‖ := by linarith
      have hρ_le : ρ ≤ d_min * m_err / 32 := min_le_left _ _
      rw [div_lt_iff₀ hden_pos]
      have h1 : 16 * ρ ≤ d_min * m_err / 2 := by linarith
      have h2 : ρ ^ 2 * 16 ≤ ρ * (d_min * m_err / 2) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hρ_pos)
        linarith
      have h3 : ρ * m_err * (2 * d_min) ≤ ρ * m_err * (2 * ‖q - k.center‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (mul_pos hρ_pos hm_err_pos))
      have h4 : 0 < ρ * m_err * d_min := mul_pos (mul_pos hρ_pos hm_err_pos) hd_min_pos
      linarith
    -- Intermediate value theorem on `h(θ) = wdist a (q + ρ • vdir θ) - wdist b (q + ρ • vdir θ)`.
    let hfun : ℝ → ℝ := fun θ ↦ wdist a (q + ρ • vdir θ) - wdist b (q + ρ • vdir θ)
    have hfun_cont : Continuous hfun := by
      have hv_cont : Continuous (fun θ : ℝ ↦ q + ρ • vdir θ) := by
        change Continuous (fun θ : ℝ ↦ q + ρ • (-wdir + θ • vperp))
        refine Continuous.add continuous_const ?_
        refine Continuous.const_smul ?_ ρ
        refine Continuous.add continuous_const ?_
        exact continuous_id.smul continuous_const
      exact ((hv_cont.dist continuous_const).sub continuous_const).sub
        ((hv_cont.dist continuous_const).sub continuous_const)
    have ha_eq_b : wdist a q = wdist b q :=
      (Finset.mem_filter.mp haS).2.trans (Finset.mem_filter.mp hbS).2.symm
    have hfun_pos : 0 < hfun η := by
      have hη_abs : |η| ≤ η := by rw [abs_of_pos hη_pos]
      have ha_lb := (norm_add_smul_bounds (v := vdir η) (hq_ne_center a haS) ρ).1
      have hb_ub := (norm_add_smul_bounds (v := vdir η) (hq_ne_center b hbS) ρ).2
      have herr_b := lt_of_lt_of_le (herr_lt b hbS η hη_abs) (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (le_of_lt hρ_pos))
      have ha_eq' : q + ρ • vdir η - a.center = (q - a.center) + ρ • vdir η := by abel
      have hb_eq' : q + ρ • vdir η - b.center = (q - b.center) + ρ • vdir η := by abel
      have hia : ⟪uvec a, vdir η⟫ = ⟪uvec a, -wdir⟫ + η * α := by
        simp only [vdir, inner_add_right, real_inner_smul_right, hinner_av]
      have hib : ⟪uvec b, vdir η⟫ = ⟪uvec a, -wdir⟫ - η * α := by
        simp only [vdir, inner_add_right, real_inner_smul_right, hinner_bw, hinner_aw, hinner_bv]
        ring
      simp only [hfun, wdist, dist_eq_norm] at ha_eq_b ⊢
      rw [ha_eq', hb_eq']
      change ‖q - a.center‖ + ρ * ⟪uvec a, vdir η⟫ ≤ _ at ha_lb
      change _ ≤ ‖q - b.center‖ + ρ * ⟪uvec b, vdir η⟫ +
        ρ ^ 2 * ‖vdir η‖ ^ 2 / (2 * ‖q - b.center‖) at hb_ub
      rw [hia, mul_add] at ha_lb
      rw [hib, mul_sub] at hb_ub
      have hpos_term : 0 < ρ * (η * α) := mul_pos hρ_pos (mul_pos hη_pos hα_pos)
      linarith
    have hfun_neg : hfun (-η) < 0 := by
      have hη_abs : |-η| ≤ η := by rw [abs_neg, abs_of_pos hη_pos]
      have ha_ub := (norm_add_smul_bounds (v := vdir (-η)) (hq_ne_center a haS) ρ).2
      have hb_lb := (norm_add_smul_bounds (v := vdir (-η)) (hq_ne_center b hbS) ρ).1
      have herr_a := lt_of_lt_of_le (herr_lt a haS (-η) hη_abs) (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (le_of_lt hρ_pos))
      have ha_eq' : q + ρ • vdir (-η) - a.center = (q - a.center) + ρ • vdir (-η) := by abel
      have hb_eq' : q + ρ • vdir (-η) - b.center = (q - b.center) + ρ • vdir (-η) := by abel
      have hia : ⟪uvec a, vdir (-η)⟫ = ⟪uvec a, -wdir⟫ - η * α := by
        simp only [vdir, inner_add_right, real_inner_smul_right, hinner_av]
        ring
      have hib : ⟪uvec b, vdir (-η)⟫ = ⟪uvec a, -wdir⟫ + η * α := by
        simp only [vdir, inner_add_right, real_inner_smul_right, hinner_bw, hinner_aw, hinner_bv]
        ring
      simp only [hfun, wdist, dist_eq_norm] at ha_eq_b ⊢
      rw [ha_eq', hb_eq']
      change _ ≤ ‖q - a.center‖ + ρ * ⟪uvec a, vdir (-η)⟫ +
        ρ ^ 2 * ‖vdir (-η)‖ ^ 2 / (2 * ‖q - a.center‖) at ha_ub
      change ‖q - b.center‖ + ρ * ⟪uvec b, vdir (-η)⟫ ≤ _ at hb_lb
      rw [hia, mul_sub] at ha_ub
      rw [hib, mul_add] at hb_lb
      have hpos_term : 0 < ρ * (η * α) := mul_pos hρ_pos (mul_pos hη_pos hα_pos)
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (hfun (-η)) (hfun η) := ⟨le_of_lt hfun_neg, le_of_lt hfun_pos⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_zero⟩ :=
      intermediate_value_Icc (by linarith : -η ≤ η) hfun_cont.continuousOn h0_mem
    have hθ₀_abs : |θ₀| ≤ η := abs_le.mpr hθ₀_mem
    let q' : EuclideanSpace ℝ (Fin 2) := q + ρ • vdir θ₀
    have ha_in : a ∈ 𝒟' := (Finset.mem_filter.mp haS).1
    have hb_in : b ∈ 𝒟' := (Finset.mem_filter.mp hbS).1
    refine ⟨⟨a, ha_in⟩, ⟨b, hb_in⟩, hS_covers_p a haS, hS_covers_p b hbS,
      fun h ↦ hab_ne (congrArg Subtype.val h), q', sub_eq_zero.mp hθ₀_zero, ?_⟩
    intro w hwa hwb
    by_cases hwS : w.1 ∈ S
    · have hw_rem : w.1 ∈ Srem :=
        Finset.mem_erase.mpr ⟨fun h ↦ hwb (Subtype.ext h),
          Finset.mem_erase.mpr ⟨fun h ↦ hwa (Subtype.ext h), hwS⟩⟩
      have hΔw : Δ_min ≤ ⟪uvec w.1, -wdir⟫ - ⟪uvec a, -wdir⟫ := hc_min_le w.1 hw_rem
      have ha_ub := (norm_add_smul_bounds (v := vdir θ₀) (hq_ne_center a haS) ρ).2
      have hw_lb := (norm_add_smul_bounds (v := vdir θ₀) (hq_ne_center w.1 hwS) ρ).1
      have herr_a := lt_of_lt_of_le (herr_lt a haS θ₀ hθ₀_abs) (mul_le_mul_of_nonneg_left
        (min_le_left _ _) (le_of_lt hρ_pos))
      have ha_eq_w : wdist a q = wdist w.1 q :=
        (Finset.mem_filter.mp haS).2.trans (Finset.mem_filter.mp hwS).2.symm
      have hv_norm : ‖vperp‖ ≤ 2 := by
        calc ‖uvec a - uvec b‖ ≤ ‖uvec a‖ + ‖uvec b‖ := norm_sub_le _ _
          _ = 2 := by rw [hua_norm, hub_norm]; norm_num
      have hdiff_v : |⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫| ≤ 4 := by
        have h1 : |⟪uvec w.1, vperp⟫| ≤ 2 := by
          calc |⟪uvec w.1, vperp⟫| ≤ ‖uvec w.1‖ * ‖vperp‖ := abs_real_inner_le_norm _ _
            _ = ‖vperp‖ := by rw [huvec_norm w.1 hwS, one_mul]
            _ ≤ 2 := hv_norm
        have h2 : |⟪uvec a, vperp⟫| ≤ 2 := by
          calc |⟪uvec a, vperp⟫| ≤ ‖uvec a‖ * ‖vperp‖ := abs_real_inner_le_norm _ _
            _ = ‖vperp‖ := by rw [hua_norm, one_mul]
            _ ≤ 2 := hv_norm
        have h3 := abs_sub_le (⟪uvec w.1, vperp⟫) 0 (⟪uvec a, vperp⟫)
        simp only [sub_zero, zero_sub, abs_neg] at h3
        linarith
      have hθ_term : -(Δ_min / 4) ≤ θ₀ * (⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫) := by
        have habs : |θ₀ * (⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫)| ≤ Δ_min / 4 := by
          rw [abs_mul]
          calc |θ₀| * |⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫| ≤ η * 4 :=
                mul_le_mul hθ₀_abs hdiff_v (abs_nonneg _) (le_of_lt hη_pos)
            _ ≤ Δ_min / 4 := by linarith
        exact (abs_le.mp habs).1
      have ha_eq' : q' - a.center = (q - a.center) + ρ • vdir θ₀ := by simp only [q']; abel
      have hw_eq' : q' - w.1.center = (q - w.1.center) + ρ • vdir θ₀ := by simp only [q']; abel
      simp only [wdist, dist_eq_norm] at ha_eq_w ⊢
      rw [ha_eq', hw_eq']
      change _ ≤ ‖q - a.center‖ + ρ * ⟪uvec a, vdir θ₀⟫ +
        ρ ^ 2 * ‖vdir θ₀‖ ^ 2 / (2 * ‖q - a.center‖) at ha_ub
      change ‖q - w.1.center‖ + ρ * ⟪uvec w.1, vdir θ₀⟫ ≤ _ at hw_lb
      have hia : ⟪uvec a, vdir θ₀⟫ = ⟪uvec a, -wdir⟫ + θ₀ * ⟪uvec a, vperp⟫ := by
        simp only [vdir, inner_add_right, real_inner_smul_right]
      have hiw : ⟪uvec w.1, vdir θ₀⟫ = ⟪uvec w.1, -wdir⟫ + θ₀ * ⟪uvec w.1, vperp⟫ := by
        simp only [vdir, inner_add_right, real_inner_smul_right]
      rw [hia] at ha_ub
      rw [hiw] at hw_lb
      have hΔ_scaled : ρ * Δ_min ≤ ρ * (⟪uvec w.1, -wdir⟫ - ⟪uvec a, -wdir⟫) :=
        mul_le_mul_of_nonneg_left hΔw (le_of_lt hρ_pos)
      have hθ_scaled :
          ρ * (-(Δ_min / 4)) ≤ ρ * (θ₀ * (⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫)) :=
        mul_le_mul_of_nonneg_left hθ_term (le_of_lt hρ_pos)
      have hρΔ_pos : 0 < ρ * Δ_min := mul_pos hρ_pos hΔ_min_pos
      have hlin_id :
          ρ * (⟪uvec w.1, -wdir⟫ + θ₀ * ⟪uvec w.1, vperp⟫) -
            ρ * (⟪uvec a, -wdir⟫ + θ₀ * ⟪uvec a, vperp⟫) =
          ρ * (⟪uvec w.1, -wdir⟫ - ⟪uvec a, -wdir⟫) +
            ρ * (θ₀ * (⟪uvec w.1, vperp⟫ - ⟪uvec a, vperp⟫)) := by ring
      have hquarter : ρ * (-(Δ_min / 4)) = -(ρ * (Δ_min / 4)) := by ring
      have hdiv4 : ρ * (Δ_min / 4) = ρ * Δ_min / 4 := by ring
      linarith
    · -- `w.1 ∈ 𝒟' \ S`: separated by `gap_out`.
      have hw_out : w.1 ∈ Sout := Finset.mem_sdiff.mpr ⟨w.2, hwS⟩
      have hgap := hgap_out_le w.1 hw_out
      have ha_eq_j : wdist a q = wdist j q := (Finset.mem_filter.mp haS).2
      have hdist_qq' : dist q' q ≤ 4 * ρ := by
        rw [dist_eq_norm]
        have hsub : q' - q = ρ • vdir θ₀ := by simp only [q']; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have := mul_le_mul_of_nonneg_left (hvdir_norm θ₀ hθ₀_abs) (le_of_lt hρ_pos)
        linarith
      have hla := (abs_le.mp (wdist_lipschitz a q' q)).2
      have hlw := (abs_le.mp (wdist_lipschitz w.1 q' q)).1
      have hρ_gap : ρ ≤ gap_out / 16 := min_le_right _ _
      linarith

/-- Every finite family `𝒟` of closed 2D disks admits a proper 4-coloring of $H(\mathcal{D})$
(Smorodinsky 2007; Bandyapadhyay–Maheshwari–Ramaswami 2024; `main.tex:145-148, 171`). -/
theorem disks_proper_four_coloring (𝒟 : Finset Disk2D) :
    ∃ φ : Disk2D → Fin 4, (inducedHypergraph 𝒟 Disk2D.toSet).IsProperColoring φ := by
  classical
  -- Step 1: Extract the containment-maximal antichain `𝒟'`.
  let 𝒟' := 𝒟.filter (fun D ↦ ∀ D' ∈ 𝒟, D.toSet ⊆ D'.toSet → D' = D)
  have h𝒟'_sub : 𝒟' ⊆ 𝒟 := Finset.filter_subset _ 𝒟
  have hanti : ∀ D₁ ∈ 𝒟', ∀ D₂ ∈ 𝒟', D₁.toSet ⊆ D₂.toSet → D₁ = D₂ := by
    intro D₁ hD₁ D₂ hD₂ hsub
    exact ((Finset.mem_filter.mp hD₁).2 D₂ (h𝒟'_sub hD₂) hsub).symm
  have hexists_dom : ∀ D ∈ 𝒟, ∃ D' ∈ 𝒟', D.toSet ⊆ D'.toSet := by
    intro D hD
    let sups := 𝒟.filter (fun D' ↦ D.toSet ⊆ D'.toSet)
    have hsups : sups.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨hD, Set.Subset.rfl⟩⟩
    obtain ⟨D', hD'_mem, hD'_max⟩ := Finset.exists_max_image sups Disk2D.radius hsups
    rcases Finset.mem_filter.mp hD'_mem with ⟨hD'_in, hD'_sub⟩
    refine ⟨D', Finset.mem_filter.mpr ⟨hD'_in, fun D'' hD'' hsub'' ↦ ?_⟩, hD'_sub⟩
    have hD''_in_sups : D'' ∈ sups := Finset.mem_filter.mpr ⟨hD'', hD'_sub.trans hsub''⟩
    have hr_le : D''.radius ≤ D'.radius := hD'_max D'' hD''_in_sups
    have hdist_le : dist D'.center D''.center + D'.radius ≤ D''.radius :=
      Disk2D.toSet_subset_iff.mp hsub''
    have hd0 : dist D'.center D''.center = 0 := le_antisymm (by linarith) dist_nonneg
    exact (Disk2D.ext (dist_eq_zero.mp hd0) (by linarith)).symm
  -- Step 2: 4-color `diskDelaunayGraph 𝒟'` via `PlanarColoring.colorable_four`.
  have hplanar := diskDelaunayGraph_isTopologicallyPlanar 𝒟' hanti
  obtain ⟨c⟩ := hplanar.colorable_four
  let φ : Disk2D → Fin 4 := fun D ↦
    if hD' : D ∈ 𝒟' then
      c ⟨D, hD'⟩
    else if hD : D ∈ 𝒟 then
      let d := (hexists_dom D hD).choose
      let hd := (hexists_dom D hD).choose_spec.1
      c ⟨d, hd⟩ + 1
    else 0
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff 𝒟 Disk2D.toSet φ).mpr ?_⟩
  intro p D₁ hD₁ D₂ hD₂ hne hp₁ hp₂
  by_cases h1' : D₁ ∈ 𝒟'
  · by_cases h2' : D₂ ∈ 𝒟'
    · have hnt : (incidenceSet 𝒟' Disk2D.toSet p).Nontrivial :=
        ⟨D₁, mem_incidenceSet_iff.mpr ⟨h1', hp₁⟩, D₂, mem_incidenceSet_iff.mpr ⟨h2', hp₂⟩, hne⟩
      obtain ⟨u, v, hup, hvp, hadj⟩ := exists_diskDelaunay_edge 𝒟' hanti hnt
      refine ⟨u.1, h𝒟'_sub u.2, v.1, h𝒟'_sub v.2, hup, hvp, ?_⟩
      have hφu : φ u.1 = c u := by dsimp only [φ]; simp only [u.2, ↓reduceDIte]
      have hφv : φ v.1 = c v := by dsimp only [φ]; simp only [v.2, ↓reduceDIte]
      rw [hφu, hφv]
      exact c.valid hadj
    · let d := (hexists_dom D₂ hD₂).choose
      have hd_mem : d ∈ 𝒟' := (hexists_dom D₂ hD₂).choose_spec.1
      have hd_sub : D₂.toSet ⊆ d.toSet := (hexists_dom D₂ hD₂).choose_spec.2
      refine ⟨D₂, hD₂, d, h𝒟'_sub hd_mem, hp₂, hd_sub hp₂, ?_⟩
      have hφ2 : φ D₂ = c ⟨d, hd_mem⟩ + 1 := by
        dsimp only [φ]; simp only [h2', hD₂, ↓reduceDIte]; rfl
      have hφd : φ d = c ⟨d, hd_mem⟩ := by dsimp only [φ]; simp only [hd_mem, ↓reduceDIte]
      rw [hφ2, hφd]
      intro h; exact absurd (sub_eq_zero.mpr h) (by simp)
  · let d := (hexists_dom D₁ hD₁).choose
    have hd_mem : d ∈ 𝒟' := (hexists_dom D₁ hD₁).choose_spec.1
    have hd_sub : D₁.toSet ⊆ d.toSet := (hexists_dom D₁ hD₁).choose_spec.2
    refine ⟨D₁, hD₁, d, h𝒟'_sub hd_mem, hp₁, hd_sub hp₁, ?_⟩
    have hφ1 : φ D₁ = c ⟨d, hd_mem⟩ + 1 := by
      dsimp only [φ]; simp only [h1', hD₁, ↓reduceDIte]; rfl
    have hφd : φ d = c ⟨d, hd_mem⟩ := by dsimp only [φ]; simp only [hd_mem, ↓reduceDIte]
    rw [hφ1, hφd]
    intro h; exact absurd (sub_eq_zero.mpr h) (by simp)

/-- **Theorem 1 (`\label{thm:extract-disks}`, `main.tex:145-148`)**: given a finite set `𝒟` of 2D
disks with real weights `w` (generalizing `w : 𝒟 → ℝ⁺`) and a finite point set `T` covered at least
twice by `𝒟`, there exists a subset `sol ⊆ 𝒟` covering `T` with `W(𝒟 \ sol) ≥ W(𝒟) / 4`. -/
theorem extract_disks (𝒟 : Finset Disk2D) (w : Disk2D → ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin 2))) (hT : CoveredAtLeastTwice 𝒟 Disk2D.toSet (T : Set _)) :
    ∃ sol ⊆ 𝒟, Covers sol Disk2D.toSet (T : Set _) ∧
      weightSum w 𝒟 / 4 ≤ weightSum w 𝒟 - weightSum w sol := by
  classical
  obtain ⟨φ, hφ⟩ := disks_proper_four_coloring 𝒟
  simpa using exists_extraction_of_proper_coloring (κ := 4) (by decide) 𝒟 Disk2D.toSet φ hφ w
    (T : Set _) hT

/-- Upper bound for 2D disks (`\label{thm:extract-disks}`, `main.tex:145-150`): disks admit an
extraction number of `4`. -/
theorem hasExtractionNumber_disks : HasExtractionNumber Disk2D.toSet 4 := by
  simpa using hasExtractionNumber_of_proper_coloring (κ := 4) (by decide)
    disks_proper_four_coloring

/-! ### Explicit 4-disk / 6-point tight lower bound (`main.tex:150`) -/

/-- Four closed disks in $\mathbb{R}^2$ demonstrating tightness of extraction number `4`
(`main.tex:150`). -/
def tightDisk : Fin 4 → Disk2D
  | 0 => ⟨pt2 0 3, 4, by norm_num⟩
  | 1 => ⟨pt2 (-3) (-2), 4, by norm_num⟩
  | 2 => ⟨pt2 3 (-2), 4, by norm_num⟩
  | 3 => ⟨pt2 0 0, 2, by norm_num⟩

/-- Six points in $\mathbb{R}^2$ where each of the 6 pairs of `tightDisk` shares a unique point
(`main.tex:150`). -/
noncomputable def tightDiskPoint : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 (3 / 2)
  | 1 => pt2 (-3 / 2) (-1)
  | 2 => pt2 (3 / 2) (-1)
  | 3 => pt2 0 (-3)
  | 4 => pt2 (-3) (3 / 2)
  | 5 => pt2 3 (3 / 2)

private lemma tightDisk_injective : Function.Injective tightDisk := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; have h0 := congrArg (fun D : Disk2D ↦ D.center 0) h;
          norm_num [tightDisk] at h0; done)
      | (exfalso; have h1 := congrArg (fun D : Disk2D ↦ D.center 1) h;
          norm_num [tightDisk] at h1)

private lemma mem_disk_pt2_iff (x y cx cy r : ℝ) (hr : 0 ≤ r) :
    pt2 x y ∈ (⟨pt2 cx cy, r, hr⟩ : Disk2D).toSet ↔ (x - cx) ^ 2 + (y - cy) ^ 2 ≤ r ^ 2 := by
  rw [Disk2D.mem_toSet_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt2_zero, pt2_one, Real.dist_eq, sq_abs]
  constructor
  · intro h
    have := Real.sq_sqrt (by positivity : 0 ≤ (x - cx) ^ 2 + (y - cy) ^ 2)
    nlinarith [Real.sqrt_nonneg ((x - cx) ^ 2 + (y - cy) ^ 2)]
  · intro h
    exact (Real.sqrt_le_iff).mpr ⟨hr, h⟩

/-- **Tight 4-disk / 6-point instance (`main.tex:150`)**: each of the 6 points lies in a unique
pair of the 4 disks, so every cover requires at least 3 disks and at most $1/4$ of the total weight
can be extracted. -/
theorem exists_disks_tight_instance :
    ∃ (𝒟 : Finset Disk2D) (T : Finset (EuclideanSpace ℝ (Fin 2))),
      𝒟.card = 4 ∧ CoveredAtLeastTwice 𝒟 Disk2D.toSet (T : Set _) ∧
      ∀ sol ⊆ 𝒟, Covers sol Disk2D.toSet (T : Set _) →
        weightSum (fun _ ↦ (1 : ℝ)) 𝒟 - weightSum (fun _ ↦ (1 : ℝ)) sol ≤
          weightSum (fun _ ↦ (1 : ℝ)) 𝒟 / 4 := by
  classical
  let 𝒟 : Finset Disk2D := Finset.univ.image tightDisk
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image tightDiskPoint
  have hcard : 𝒟.card = 4 := by
    rw [Finset.card_image_of_injective _ tightDisk_injective]
    simp
  refine ⟨𝒟, T, hcard, ?_, ?_⟩
  · rw [coveredAtLeastTwice_iff]
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨k, -, rfl⟩
    fin_cases k
    · exact ⟨tightDisk 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
    · exact ⟨tightDisk 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
    · exact ⟨tightDisk 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
    · exact ⟨tightDisk 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
    · exact ⟨tightDisk 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
    · exact ⟨tightDisk 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightDisk_injective.ne (by decide),
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num,
        by dsimp only [tightDisk, tightDiskPoint]; rw [mem_disk_pt2_iff]; norm_num⟩
  · intro sol hsub hcov
    have hcov' := covers_iff.mp hcov
    have hcheck : ∀ (k : Fin 6) (a b : Fin 4),
        (∀ m : Fin 4, tightDiskPoint k ∈ (tightDisk m).toSet → m = a ∨ m = b) →
        tightDisk a ∉ sol → tightDisk b ∉ sol → False := by
      intro k a b hunique ha hb
      rcases hcov' (tightDiskPoint k)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) with
        ⟨D, hD_sol, hD_mem⟩
      rcases Finset.mem_image.mp (hsub hD_sol) with ⟨m, -, rfl⟩
      rcases hunique m hD_mem with rfl | rfl
      · exact ha hD_sol
      · exact hb hD_sol
    have hnot_two_missing : ∀ i j : Fin 4, i ≠ j →
        tightDisk i ∉ sol → tightDisk j ∉ sol → False := by
      intro i j hne hi hj
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · exact hcheck 4 0 1 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 5 0 2 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 0 0 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 4 0 1 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hne rfl
      · exact hcheck 3 1 2 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 1 1 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 5 0 2 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hcheck 3 1 2 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hne rfl
      · exact hcheck 2 2 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hi hj
      · exact hcheck 0 0 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hcheck 1 1 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hcheck 2 2 3 (fun m hm ↦ by
          fin_cases m <;>
            first
              | (dsimp only [tightDisk, tightDiskPoint] at hm; rw [mem_disk_pt2_iff] at hm;
                  norm_num at hm; done)
              | simp) hj hi
      · exact hne rfl
    have hmiss_le : (𝒟 \ sol).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun D₁ h1 D₂ h2 ↦ ?_
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h1).1 with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h2).1 with ⟨j, -, rfl⟩
      by_contra hne
      exact hnot_two_missing i j (fun h ↦ hne (congrArg tightDisk h))
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).2
    have hsol_ge3 : 3 ≤ sol.card := by
      have hsd := Finset.card_sdiff_of_subset hsub
      omega
    rw [weightSum_ones, weightSum_ones, hcard]
    have h3 : (3 : ℝ) ≤ (sol.card : ℝ) := by exact_mod_cast hsol_ge3
    linarith

/-- No `α < 4` is an extraction number for 2D disks (`main.tex:150`). -/
theorem not_hasExtractionNumber_disks_of_lt_four {α : ℝ} (hα : α < 4) :
    ¬ HasExtractionNumber Disk2D.toSet α := by
  intro h
  rcases exists_disks_tight_instance with ⟨𝒟, T, hcard, htwice, hbound⟩
  rcases h.extract (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) htwice with ⟨sol, hsub, hcov, hextr⟩
  have hle := hbound sol hsub hcov
  have hW : weightSum (fun _ ↦ (1 : ℝ)) 𝒟 = 4 := by rw [weightSum_ones, hcard]; norm_num
  rw [hW] at hextr hle
  have hdiv : (4 : ℝ) / 4 < (4 : ℝ) / α := div_lt_div_of_pos_left (by norm_num) h.pos hα
  linarith

/-- **Extraction Theorem for 2D Disks (`\label{thm:extract-disks}`, `main.tex:145-150`)**: closed
2D disks admit an extraction number of `4`, no `α < 4` is an extraction number, and the minimum
extraction number of 2D disks is `4`. -/
theorem extraction_theorem_disks :
    HasExtractionNumber Disk2D.toSet 4 ∧
      (∀ α < 4, ¬ HasExtractionNumber Disk2D.toSet α) ∧
      sInf { α : ℝ | HasExtractionNumber Disk2D.toSet α } = 4 :=
  ⟨hasExtractionNumber_disks,
    fun _ hα ↦ not_hasExtractionNumber_disks_of_lt_four hα,
    sInf_hasExtractionNumber_eq hasExtractionNumber_disks
      (fun _ hα ↦ not_hasExtractionNumber_disks_of_lt_four hα)⟩

end Papers.arxiv_2411_18655
