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
public import Papers.arxiv_2406_15772.Defs
import Papers.arxiv_2406_15772.Product

/-!
# Cylindrical Product and Semicircle-Segments Subspace Examples

This module formalizes the cylindrical Cartesian product examples in `EuclideanSpace ℝ (Fin 2) × ℝ`
and the planar semicircle-plus-three-segments subspace example separating center/radius from
quasi-center/quasi-radius in Badra and Singh, *Center and radius of a subset of metric space*
(`arXiv:2406.15772v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.example_4_7_cylinders`,
  `Papers.arxiv_2406_15772.example_4_7_cylinders_euclidean`: centers and radii of the cylinders
  `S¹ × [0, 1]`, `D² × [0, 1]`, and `D² × [0, 4]` both in `EuclideanSpace ℝ (Fin 2) × ℝ` and in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2406_15772.SemicircleSegmentsSpace`,
  `Papers.arxiv_2406_15772.example_5_3_semicircle_segments`: planar Euclidean subspace formed by
  the right unit semicircle together with three axis-aligned segments, where the three-segment union
  `B` satisfies `subsetCenter B = {(1.5, 0)}`, `subsetRadius B = √13 / 2 ∈ (1.8, 1.81)`,
  `subsetQuasiCenter B = {(1.5, 1), (1.5, -1)}`, and
  `subsetQuasiRadius B = √13 / 2 - 1 ∈ (0.8, 0.81)`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 4, Example (`\label{4.7.}`, lines 513–525):
  `example_4_7_cylinders`, `example_4_7_cylinders_euclidean`.
- `arXiv:2406.15772v2`, Section 6, Example (`\label{5.3}`, lines 836–838):
  `SemicircleSegmentsSpace`, `example_5_3_semicircle_segments`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Shared Distance and Interval Helpers -/

section Helpers

private lemma infEDist_pair {X : Type*} [PseudoEMetricSpace X] (x a b : X) :
    infEDist x {a, b} = min (edist x a) (edist x b) := by
  rw [Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton]

private lemma infEDist_frontier_Icc_real {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    infEDist x (frontier (Icc a b)) = ENNReal.ofReal (min (x - a) (b - x)) := by
  rw [frontier_Icc hab, infEDist_pair, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub,
    ENNReal.ofReal_min]

private lemma real_Icc_center_radius {a b : ℝ} (hab : a < b) :
    subsetCenter (Icc a b) = {(a + b) / 2} ∧
      subsetRadius (Icc a b) = ENNReal.ofReal ((b - a) / 2) := by
  have hmid_mem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmid_dist : infEDist ((a + b) / 2) (frontier (Icc a b)) =
      ENNReal.ofReal ((b - a) / 2) := by
    rw [infEDist_frontier_Icc_real hab.le hmid_mem]
    congr 1
    rw [show (a + b) / 2 - a = (b - a) / 2 by ring,
      show b - (a + b) / 2 = (b - a) / 2 by ring, min_self]
  have hcent : subsetCenter (Icc a b) = {(a + b) / 2} := by
    ext x
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_contra hne
      have hlt : infEDist x (frontier (Icc a b)) < ENNReal.ofReal ((b - a) / 2) := by
        rw [infEDist_frontier_Icc_real hab.le hx1]
        refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
        rcases lt_or_gt_of_ne hne with h | h
        · exact min_lt_of_left_lt (by linarith)
        · exact min_lt_of_right_lt (by linarith)
      exact hlt.not_ge (hmid_dist ▸ hx2 ((a + b) / 2) hmid_mem)
    · rintro rfl
      refine ⟨hmid_mem, fun y hy ↦ ?_⟩
      rw [hmid_dist, infEDist_frontier_Icc_real hab.le hy]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total y ((a + b) / 2) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  have hrad : subsetRadius (Icc a b) = ENNReal.ofReal ((b - a) / 2) := by
    have hm : (a + b) / 2 ∈ subsetCenter (Icc a b) := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hmid_dist]
  exact ⟨hcent, hrad⟩

private lemma euclidean_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclidean_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma euclidean_infEDist_sphere_zero_one {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ ≤ 1) :
    infEDist a (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (1 - ‖a‖) := by
  refine le_antisymm ?_ ?_
  · by_cases ha0 : a = 0
    · subst ha0
      let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      have hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖q‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [q]
        nlinarith [norm_nonneg q]
      refine (infEDist_le_edist_of_mem hq).trans_eq ?_
      rw [edist_dist, dist_zero_left, mem_sphere_zero_iff_norm.mp hq, norm_zero, sub_zero]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let q : EuclideanSpace ℝ (Fin 2) := ‖a‖⁻¹ • a
      have hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha_pos), inv_mul_cancel₀ ha_pos.ne']
      refine (infEDist_le_edist_of_mem hq).trans_eq ?_
      have hd : dist a q = 1 - ‖a‖ := by
        rw [dist_eq_norm, show a - q = (1 - ‖a‖⁻¹) • a by simp [q, sub_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ ha_pos).mpr ha)), neg_sub,
          sub_mul, inv_mul_cancel₀ ha_pos.ne', one_mul]
      rw [edist_dist, hd]
  · rw [le_infEDist]
    intro q hq
    rw [mem_sphere_zero_iff_norm] at hq
    rw [edist_dist, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_sub_norm_le q a])

private lemma two_point_frontier_center_radius {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {pa pb pmid : X} {r : ℝ} (hr : 0 < r) (hfr : frontier S = {pa, pb})
    (hmid : pmid ∈ S) (hd_a : dist pmid pa = r) (hd_b : dist pmid pb = r)
    (hub : ∀ p ∈ S, min (dist p pa) (dist p pb) ≤ r)
    (hlt : ∀ p ∈ S, p ≠ pmid → min (dist p pa) (dist p pb) < r) :
    subsetCenter S = {pmid} ∧ subsetRadius S = ENNReal.ofReal r := by
  have hdist_eq : ∀ p : X,
      infEDist p (frontier S) = ENNReal.ofReal (min (dist p pa) (dist p pb)) :=
    fun p ↦ by rw [hfr, infEDist_pair, edist_dist, edist_dist, ENNReal.ofReal_min]
  have hmid_dist : infEDist pmid (frontier S) = ENNReal.ofReal r := by
    rw [hdist_eq, hd_a, hd_b, min_self]
  have hcent : subsetCenter S = {pmid} := by
    ext p
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp1, hp2⟩
      by_contra hne
      have hp_lt : infEDist p (frontier S) < ENNReal.ofReal r := by
        rw [hdist_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (hlt p hp1 hne)
      exact hp_lt.not_ge (hmid_dist ▸ hp2 pmid hmid)
    · rintro rfl
      refine ⟨hmid, fun q hq ↦ ?_⟩
      rw [hmid_dist, hdist_eq]
      exact ENNReal.ofReal_le_ofReal (hub q hq)
  have hrad : subsetRadius S = ENNReal.ofReal r := by
    have hm : pmid ∈ subsetCenter S := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hmid_dist]
  exact ⟨hcent, hrad⟩

private lemma subtype_isClosed_vert (P : EuclideanSpace ℝ (Fin 2) → Prop) (x₀ a b : ℝ) :
    IsClosed {p : Subtype P | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b} := by
  have h0 : Continuous (fun p : Subtype P ↦ p.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun p : Subtype P ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  exact (isClosed_eq h0 continuous_const).inter (isClosed_Icc.preimage h1)

private lemma subtype_isClosed_horiz (P : EuclideanSpace ℝ (Fin 2) → Prop) (y₀ a b : ℝ) :
    IsClosed {p : Subtype P | p.1 1 = y₀ ∧ p.1 0 ∈ Icc a b} := by
  have h0 : Continuous (fun p : Subtype P ↦ p.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun p : Subtype P ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  exact (isClosed_eq h1 continuous_const).inter (isClosed_Icc.preimage h0)

end Helpers

/-! ### Cylindrical Products in `ℝ² × ℝ` -/

section CylinderExamples

/-- Cylindrical product centers and radii in `EuclideanSpace ℝ (Fin 2) × ℝ` with the supremum
product metric: `S¹ × [0, 1]` has center `S¹ × [0, 1]` and radius `0`, `D² × [0, 1]` has center
`closedBall 0 (1 / 2) ×ˢ {1 / 2}` and radius `1 / 2`, and `D² × [0, 4]` has center
`{0} ×ˢ [1, 3]` and radius `1`. -/
theorem example_4_7_cylinders :
    let E := EuclideanSpace ℝ (Fin 2)
    subsetCenter (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) =
        Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      subsetRadius (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) = 0 ∧
      subsetCenter (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) =
        closedBall (0 : E) (1 / 2) ×ˢ {(1 / 2 : ℝ)} ∧
      subsetRadius (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) ∧
      subsetCenter (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 4) =
        {(0 : E)} ×ˢ Icc (1 : ℝ) 3 ∧
      subsetRadius (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 4) = ENNReal.ofReal 1 := by
  intro E
  have hS1_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hS1_rad : subsetRadius (Metric.sphere (0 : E) 1) = 0 :=
    subsetRadius_of_interior_eq_empty hS1_ne (interior_sphere' (0 : E) 1)
  have hI1_cr := real_Icc_center_radius (zero_lt_one' ℝ)
  have hI1_cent : subsetCenter (Icc (0 : ℝ) 1) = {1 / 2} := by
    simpa [zero_add] using hI1_cr.1
  have hI1_rad : subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    simpa [sub_zero] using hI1_cr.2
  have hI4_cr := real_Icc_center_radius (by norm_num : (0 : ℝ) < 4)
  have hI4_cent : subsetCenter (Icc (0 : ℝ) 4) = {2} := by
    rw [hI4_cr.1]; norm_num
  have hI4_rad : subsetRadius (Icc (0 : ℝ) 4) = ENNReal.ofReal 2 := by
    rw [hI4_cr.2]; norm_num
  have hD2_cent : subsetCenter (closedBall (0 : E) 1) = {0} := by
    ext a
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra hne
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hne
      have hlt : infEDist a (frontier (closedBall (0 : E) 1)) < ENNReal.ofReal 1 := by
        rw [frontier_closedBall' (0 : E) 1,
          euclidean_infEDist_sphere_zero_one (mem_closedBall_zero_iff.mp ha1)]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      have h0 : infEDist (0 : E) (frontier (closedBall (0 : E) 1)) = ENNReal.ofReal 1 := by
        rw [frontier_closedBall' (0 : E) 1,
          euclidean_infEDist_sphere_zero_one (norm_zero.le.trans zero_le_one), norm_zero, sub_zero]
      exact hlt.not_ge (h0 ▸ ha2 0 (mem_closedBall_self zero_le_one))
    · rintro rfl
      refine ⟨mem_closedBall_self zero_le_one, fun b hb ↦ ?_⟩
      rw [frontier_closedBall' (0 : E) 1,
        euclidean_infEDist_sphere_zero_one (norm_zero.le.trans zero_le_one),
        euclidean_infEDist_sphere_zero_one (mem_closedBall_zero_iff.mp hb), norm_zero, sub_zero]
      exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg b])
  have hD2_rad : subsetRadius (closedBall (0 : E) 1) = ENNReal.ofReal 1 := by
    have h0 : (0 : E) ∈ subsetCenter (closedBall (0 : E) 1) := by rw [hD2_cent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem h0, frontier_closedBall' (0 : E) 1,
      euclidean_infEDist_sphere_zero_one (norm_zero.le.trans zero_le_one), norm_zero, sub_zero]
  have hc1 : subsetCenter (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) =
      Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1 :=
    subsetCenter_prod_of_subsetRadius_eq_zero hS1_rad
  have hr1 : subsetRadius (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) = 0 := by
    rw [subsetRadius_prod_eq_min (Or.inl ⟨hS1_rad ▸ ENNReal.zero_ne_top,
      hI1_rad ▸ ENNReal.ofReal_ne_top⟩), hS1_rad]
    simp
  have hle2 : subsetRadius (Icc (0 : ℝ) 1) ≤ subsetRadius (closedBall (0 : E) 1) := by
    rw [hI1_rad, hD2_rad]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc2 : subsetCenter (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) =
      closedBall (0 : E) (1 / 2) ×ˢ {(1 / 2 : ℝ)} := by
    rw [subsetCenter_prod_of_subsetRadius_ge hle2, hI1_cent, hI1_rad]
    congr 1
    ext a
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff, frontier_closedBall' (0 : E) 1]
    constructor
    · rintro ⟨ha, hge⟩
      rw [euclidean_infEDist_sphere_zero_one ha] at hge
      have h := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hge
      linarith
    · intro ha
      refine ⟨ha.trans (by norm_num), ?_⟩
      rw [euclidean_infEDist_sphere_zero_one (ha.trans (by norm_num))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hr2 : subsetRadius (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [subsetRadius_prod_eq_min (Or.inl ⟨hD2_rad ▸ ENNReal.ofReal_ne_top,
      hI1_rad ▸ ENNReal.ofReal_ne_top⟩), min_eq_right hle2, hI1_rad]
  have hle3 : subsetRadius (closedBall (0 : E) 1) ≤ subsetRadius (Icc (0 : ℝ) 4) := by
    rw [hD2_rad, hI4_rad]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc3 : subsetCenter (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 4) =
      {(0 : E)} ×ˢ Icc (1 : ℝ) 3 := by
    rw [subsetCenter_prod_of_subsetRadius_le hle3, hD2_cent, hD2_rad]
    congr 1
    ext b
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hb, hge⟩
      rw [infEDist_frontier_Icc_real (by norm_num : (0 : ℝ) ≤ 4) hb] at hge
      have h := (ENNReal.ofReal_le_ofReal_iff (le_min (by linarith [hb.1])
        (by linarith [hb.2]))).mp hge
      exact ⟨by linarith [min_le_left (b - 0) (4 - b)],
        by linarith [min_le_right (b - 0) (4 - b)]⟩
    · intro hb
      have hb04 : b ∈ Icc (0 : ℝ) 4 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      refine ⟨hb04, ?_⟩
      rw [infEDist_frontier_Icc_real (by norm_num : (0 : ℝ) ≤ 4) hb04]
      exact ENNReal.ofReal_le_ofReal (le_min (by linarith [hb.1]) (by linarith [hb.2]))
  have hr3 : subsetRadius (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 4) = ENNReal.ofReal 1 := by
    rw [subsetRadius_prod_eq_min (Or.inl ⟨hD2_rad ▸ ENNReal.ofReal_ne_top,
      hI4_rad ▸ ENNReal.ofReal_ne_top⟩), min_eq_left hle3, hD2_rad]
  exact ⟨hc1, hr1, hc2, hr2, hc3, hr3⟩

private noncomputable def cylHomeo : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.1 0, q.1 1, q.2]
  invFun p := (!₂[p 0, p 1], p 2)
  left_inv := fun ⟨p, z⟩ ↦ Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    change Continuous ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
      fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ![q.1 0, q.1 1, q.2])
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj 1).continuous.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (EuclideanSpace.proj 2).continuous
    change Continuous ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun p : EuclideanSpace ℝ (Fin 3) ↦ ![p 0, p 1])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous

private lemma cylHomeo_dist_sq (p q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    dist (cylHomeo p) (cylHomeo q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  have h3 : dist (cylHomeo p) (cylHomeo q) ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [cylHomeo]
  have h2 : dist p.1 q.1 ^ 2 = (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have h1 : dist p.2 q.2 ^ 2 = (p.2 - q.2) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
  linarith

/-- Cylindrical product centers and radii embedded directly in `EuclideanSpace ℝ (Fin 3)` with the
Euclidean `L²` metric (`\label{4.7.}`, lines 513–525). -/
theorem example_4_7_cylinders_euclidean :
    let cylS1 : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ p 2 ∈ Icc (0 : ℝ) 1}
    let cylD1 : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 ∧ p 2 ∈ Icc (0 : ℝ) 1}
    let cylD4 : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 ∧ p 2 ∈ Icc (0 : ℝ) 4}
    subsetCenter cylS1 = cylS1 ∧ subsetRadius cylS1 = 0 ∧
      subsetCenter cylD1 =
        {p : EuclideanSpace ℝ (Fin 3) |
          ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 ∧ p 2 = 1 / 2} ∧
      subsetRadius cylD1 = ENNReal.ofReal (1 / 2) ∧
      subsetCenter cylD4 =
        {p : EuclideanSpace ℝ (Fin 3) | ∃ b ∈ Icc (1 : ℝ) 3, p = !₂[0, 0, b]} ∧
      subsetRadius cylD4 = ENNReal.ofReal 1 := by
  intro cylS1 cylD1 cylD4
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨hc1, hr1, hc2, hr2, hc3, hr3⟩ := example_4_7_cylinders
  have hge : ∀ p q : E × ℝ, edist p q ≤ edist (cylHomeo p) (cylHomeo q) := fun p q ↦ by
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Prod.dist_eq]
    have hsq := cylHomeo_dist_sq p q
    exact max_le (by nlinarith [dist_nonneg (x := cylHomeo p) (y := cylHomeo q)])
      (by nlinarith [dist_nonneg (x := cylHomeo p) (y := cylHomeo q)])
  have hfst : ∀ a x : E, ∀ b : ℝ,
      edist (cylHomeo (a, b)) (cylHomeo (x, b)) = edist a x := fun a x b ↦ by
    rw [edist_dist, edist_dist]
    congr 1
    have hsq := cylHomeo_dist_sq (a, b) (x, b)
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hsnd : ∀ a : E, ∀ b y : ℝ,
      edist (cylHomeo (a, b)) (cylHomeo (a, y)) = edist b y := fun a b y ↦ by
    rw [edist_dist, edist_dist]
    congr 1
    have hsq := cylHomeo_dist_sq (a, b) (a, y)
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have himg : ∀ (SA : Set E) (SB : Set ℝ),
      cylHomeo '' (SA ×ˢ SB) = {p : EuclideanSpace ℝ (Fin 3) |
        (!₂[p 0, p 1] : E) ∈ SA ∧ p 2 ∈ SB} := fun SA SB ↦ by
    ext p
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have ha_eq : (!₂[a 0, a 1] : E) = a := by ext i; fin_cases i <;> simp
      simpa [cylHomeo, ha_eq] using ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨(!₂[p 0, p 1], p 2), ⟨ha, hb⟩, ?_⟩
      exact cylHomeo.right_inv p
  have hS1_eq : cylS1 = cylHomeo '' (Metric.sphere (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [himg]; ext p; simp [cylS1]
  have hD1_eq : cylD1 = cylHomeo '' (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [himg]; ext p; simp [cylD1]
  have hD4_eq : cylD4 = cylHomeo '' (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 4) := by
    rw [himg]; ext p; simp [cylD4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS1_eq, subsetCenter_image_homeomorph_prod cylHomeo hge hfst hsnd, hc1]
  · rw [hS1_eq, subsetRadius_image_homeomorph_prod cylHomeo hge hfst hsnd, hr1]
  · rw [hD1_eq, subsetCenter_image_homeomorph_prod cylHomeo hge hfst hsnd, hc2, himg]
    ext p; simp
  · rw [hD1_eq, subsetRadius_image_homeomorph_prod cylHomeo hge hfst hsnd, hr2]
  · rw [hD4_eq, subsetCenter_image_homeomorph_prod cylHomeo hge hfst hsnd, hc3, himg]
    ext p
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hp0, hp2⟩
      refine ⟨p 2, hp2, ?_⟩
      have hp00 : p 0 = 0 := by simpa using congrArg (fun v : E ↦ v 0) hp0
      have hp01 : p 1 = 0 := by simpa using congrArg (fun v : E ↦ v 1) hp0
      ext i; fin_cases i <;> simp [hp00, hp01]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by ext i; fin_cases i <;> simp, by simpa using hb⟩
  · rw [hD4_eq, subsetRadius_image_homeomorph_prod cylHomeo hge hfst hsnd, hr3]

end CylinderExamples

/-! ### Semicircle and Three-Segment Planar Subspace -/

section SemicircleSegments

/-- Planar Euclidean subspace formed by the union of the right unit semicircle
`{p | ‖p‖ = 1 ∧ 0 ≤ p 0}` with the three line segments `[0, 3 / 2] × {1}`,
`{3 / 2} × [-1, 1]`, and `[0, 3 / 2] × {-1}`. -/
abbrev SemicircleSegmentsSpace : Type :=
  {p : EuclideanSpace ℝ (Fin 2) //
    (‖p‖ = 1 ∧ 0 ≤ p 0) ∨
      (p 1 = 1 ∧ p 0 ∈ Icc 0 (3 / 2)) ∨
      (p 0 = 3 / 2 ∧ p 1 ∈ Icc (-1) 1) ∨
      (p 1 = -1 ∧ p 0 ∈ Icc 0 (3 / 2))}

/-- In `SemicircleSegmentsSpace`, the union `B` of the three axis-aligned segments
`[0, 3 / 2] × {1}`, `{3 / 2} × [-1, 1]`, and `[0, 3 / 2] × {-1}` has topological frontier
`{(0, 1), (0, -1)}`, center `{(3 / 2, 0)}`, radius `√13 / 2 ∈ (1.8, 1.81)`, quasi-center
`{(3 / 2, 1), (3 / 2, -1)}`, and quasi-radius `√13 / 2 - 1 ∈ (0.8, 0.81)`. -/
theorem example_5_3_semicircle_segments :
    let B : Set SemicircleSegmentsSpace :=
      {p | (p.1 1 = 1 ∧ p.1 0 ∈ Icc 0 (3 / 2)) ∨
        (p.1 0 = 3 / 2 ∧ p.1 1 ∈ Icc (-1) 1) ∨
        (p.1 1 = -1 ∧ p.1 0 ∈ Icc 0 (3 / 2))}
    let p01 : SemicircleSegmentsSpace :=
      ⟨!₂[0, 1], Or.inr (Or.inl ⟨by simp, ⟨le_rfl, by norm_num⟩⟩)⟩
    let p0neg1 : SemicircleSegmentsSpace :=
      ⟨!₂[0, -1], Or.inr (Or.inr (Or.inr ⟨by simp, ⟨le_rfl, by norm_num⟩⟩))⟩
    let p15_0 : SemicircleSegmentsSpace :=
      ⟨!₂[3 / 2, 0], Or.inr (Or.inr (Or.inl ⟨by simp, ⟨by norm_num, by norm_num⟩⟩))⟩
    let p15_1 : SemicircleSegmentsSpace :=
      ⟨!₂[3 / 2, 1], Or.inr (Or.inl ⟨by simp, ⟨by norm_num, le_rfl⟩⟩)⟩
    let p15_neg1 : SemicircleSegmentsSpace :=
      ⟨!₂[3 / 2, -1], Or.inr (Or.inr (Or.inr ⟨by simp, ⟨by norm_num, le_rfl⟩⟩))⟩
    frontier B = {p01, p0neg1} ∧
      subsetCenter B = {p15_0} ∧
      subsetRadius B = ENNReal.ofReal (Real.sqrt 13 / 2) ∧
      ((1.8 : ℝ) < Real.sqrt 13 / 2 ∧ Real.sqrt 13 / 2 < 1.81) ∧
      subsetQuasiCenter B = {p15_1, p15_neg1} ∧
      subsetQuasiRadius B = ENNReal.ofReal (Real.sqrt 13 / 2 - 1) ∧
      ((0.8 : ℝ) < Real.sqrt 13 / 2 - 1 ∧ Real.sqrt 13 / 2 - 1 < 0.81) := by
  intro B p01 p0neg1 p15_0 p15_1 p15_neg1
  let PS : EuclideanSpace ℝ (Fin 2) → Prop := fun p ↦
    (‖p‖ = 1 ∧ 0 ≤ p 0) ∨ (p 1 = 1 ∧ p 0 ∈ Icc 0 (3 / 2)) ∨
      (p 0 = 3 / 2 ∧ p 1 ∈ Icc (-1) 1) ∨ (p 1 = -1 ∧ p 0 ∈ Icc 0 (3 / 2))
  have hclB : IsClosed B :=
    (subtype_isClosed_horiz PS 1 0 (3 / 2)).union
      ((subtype_isClosed_vert PS (3 / 2) (-1) 1).union (subtype_isClosed_horiz PS (-1) 0 (3 / 2)))
  have hB_box : ∀ p ∈ B, p.1 0 ∈ Icc 0 (3 / 2) ∧ p.1 1 ∈ Icc (-1) 1 := by
    rintro p (⟨hp1, hp0⟩ | ⟨hp0, hp1⟩ | ⟨hp1, hp0⟩)
    · exact ⟨hp0, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, hp1⟩
    · exact ⟨hp0, ⟨by linarith, by linarith⟩⟩
  have hB_norm_gt : ∀ p ∈ B, p ≠ p01 → p ≠ p0neg1 → 0 < p.1 0 ∧ 1 < ‖p.1‖ := by
    intro p hp hne1 hne2
    have hsq : 1 < ‖p.1‖ ^ 2 ∧ 0 < p.1 0 := by
      rw [euclidean_norm_sq]
      rcases hp with ⟨hp1, hp0⟩ | ⟨hp0, hp1⟩ | ⟨hp1, hp0⟩
      · have hx : p.1 0 ≠ 0 := fun hx0 ↦ hne1 (Subtype.ext (by
          ext i; fin_cases i <;> simp [p01, hx0, hp1]))
        have hx_pos : 0 < p.1 0 := lt_of_le_of_ne hp0.1 (Ne.symm hx)
        exact ⟨by nlinarith, hx_pos⟩
      · exact ⟨by nlinarith [sq_nonneg (p.1 1)], by linarith⟩
      · have hx : p.1 0 ≠ 0 := fun hx0 ↦ hne2 (Subtype.ext (by
          ext i; fin_cases i <;> simp [p0neg1, hx0, hp1]))
        have hx_pos : 0 < p.1 0 := lt_of_le_of_ne hp0.1 (Ne.symm hx)
        exact ⟨by nlinarith, hx_pos⟩
    refine ⟨hsq.2, ?_⟩
    by_contra hle; push Not at hle; nlinarith [norm_nonneg p.1]
  have hBc_iff : ∀ q : SemicircleSegmentsSpace, q ∈ Bᶜ ↔ ‖q.1‖ = 1 ∧ 0 < q.1 0 := by
    intro q
    constructor
    · intro hq
      rcases q.2 with ⟨hn, hx0⟩ | hB1 | hB2 | hB3
      · refine ⟨hn, lt_of_le_of_ne hx0 fun h0 ↦ hq ?_⟩
        have hsq : (q.1 1) ^ 2 = 1 := by
          have h := euclidean_norm_sq q.1
          rw [hn, ← h0] at h; linarith
        rcases sq_eq_one_iff.mp hsq with hy1 | hyneg1
        · exact Or.inl ⟨hy1, ⟨by linarith, by linarith⟩⟩
        · exact Or.inr (Or.inr ⟨hyneg1, ⟨by linarith, by linarith⟩⟩)
      · exact False.elim (hq (Or.inl hB1))
      · exact False.elim (hq (Or.inr (Or.inl hB2)))
      · exact False.elim (hq (Or.inr (Or.inr hB3)))
    · rintro ⟨hn, hx_pos⟩ hqB
      have hsq := euclidean_norm_sq q.1
      rw [hn] at hsq
      rcases hqB with ⟨hy1, _⟩ | ⟨hx15, _⟩ | ⟨hyneg1, _⟩
      · nlinarith
      · nlinarith [sq_nonneg (q.1 1)]
      · nlinarith
  have hp01_nint : p01 ∉ interior B := by
    intro hint
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p01 hint
    let x : ℝ := min (r / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hr_pos) (by norm_num)
    have hx_le : x ≤ 1 / 2 := min_le_right _ _
    let y : ℝ := Real.sqrt (1 - x ^ 2)
    have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
    have hy_sq : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    let v : EuclideanSpace ℝ (Fin 2) := !₂[x, y]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; change x ^ 2 + y ^ 2 = 1; linarith
      nlinarith [norm_nonneg v]
    let q : SemicircleSegmentsSpace := ⟨v, Or.inl ⟨hv_norm, by change 0 ≤ x; exact hx_pos.le⟩⟩
    have hq_dist : dist q p01 < r := by
      change dist v !₂[0, 1] < r
      rw [euclidean_dist_eq]
      have h1 : (v 0 - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
          (v 1 - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = x ^ 2 + (y - 1) ^ 2 := by simp [v]
      rw [h1]
      exact (Real.sqrt_lt' hr_pos).mpr (by have := min_le_left (r / 2) (1 / 2); nlinarith)
    exact (hBc_iff q).mpr ⟨hv_norm, hx_pos⟩ (interior_subset (hball hq_dist))
  have hp0neg1_nint : p0neg1 ∉ interior B := by
    intro hint
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p0neg1 hint
    let x : ℝ := min (r / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hr_pos) (by norm_num)
    have hx_le : x ≤ 1 / 2 := min_le_right _ _
    let y : ℝ := Real.sqrt (1 - x ^ 2)
    have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
    have hy_sq : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    let v : EuclideanSpace ℝ (Fin 2) := !₂[x, -y]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; change x ^ 2 + (-y) ^ 2 = 1; linarith
      nlinarith [norm_nonneg v]
    let q : SemicircleSegmentsSpace := ⟨v, Or.inl ⟨hv_norm, by change 0 ≤ x; exact hx_pos.le⟩⟩
    have hq_dist : dist q p0neg1 < r := by
      change dist v !₂[0, -1] < r
      rw [euclidean_dist_eq]
      have h1 : (v 0 - (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
          (v 1 - (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = x ^ 2 + (-y - (-1)) ^ 2 := by
        simp [v]
      rw [h1]
      exact (Real.sqrt_lt' hr_pos).mpr (by have := min_le_left (r / 2) (1 / 2); nlinarith)
    exact (hBc_iff q).mpr ⟨hv_norm, hx_pos⟩ (interior_subset (hball hq_dist))
  have hfrB : frontier B = {p01, p0neg1} := by
    refine subset_antisymm ?_ ?_
    · intro p ⟨hp_cl, hp_nint⟩
      have hpB : p ∈ B := hclB.closure_subset_iff.mpr subset_rfl hp_cl
      by_cases hp1 : p = p01
      · exact Or.inl hp1
      · by_cases hp2 : p = p0neg1
        · exact Or.inr hp2
        · exfalso
          obtain ⟨_, hgt⟩ := hB_norm_gt p hpB hp1 hp2
          refine hp_nint (mem_interior.mpr ⟨Metric.ball p (‖p.1‖ - 1), ?_,
            Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩)
          intro q hq
          by_contra hqB
          have hqn : ‖q.1‖ = 1 := ((hBc_iff q).mp hqB).1
          have hd : dist q.1 p.1 < ‖p.1‖ - 1 := Metric.mem_ball.mp hq
          rw [dist_comm, dist_eq_norm] at hd
          linarith [norm_sub_norm_le p.1 q.1]
    · rintro p (rfl | rfl)
      · exact ⟨subset_closure (Or.inl ⟨by simp [p01], ⟨by simp [p01], by simp [p01]; norm_num⟩⟩),
          hp01_nint⟩
      · exact ⟨subset_closure (Or.inr (Or.inr
          ⟨by simp [p0neg1], ⟨by simp [p0neg1], by simp [p0neg1]; norm_num⟩⟩)), hp0neg1_nint⟩
  have hsqrt13_eq : Real.sqrt (13 / 4) = Real.sqrt 13 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 13),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_bounds : (1.8 : ℝ) < Real.sqrt 13 / 2 ∧ Real.sqrt 13 / 2 < 1.81 := by
    rw [← hsqrt13_eq]
    exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have hd_mid_a : dist p15_0 p01 = Real.sqrt 13 / 2 := by
    change dist (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] = Real.sqrt 13 / 2
    rw [euclidean_dist_eq]; norm_num [hsqrt13_eq]
  have hd_mid_b : dist p15_0 p0neg1 = Real.sqrt 13 / 2 := by
    change dist (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, -1] = Real.sqrt 13 / 2
    rw [euclidean_dist_eq]; norm_num [hsqrt13_eq]
  have hd_sq_01 : ∀ q : EuclideanSpace ℝ (Fin 2),
      (q 0 - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (q 1 - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = (q 0) ^ 2 + (q 1 - 1) ^ 2 := by
    intro q; simp
  have hd_sq_0neg1 : ∀ q : EuclideanSpace ℝ (Fin 2),
      (q 0 - (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (q 1 - (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = (q 0) ^ 2 + (q 1 + 1) ^ 2 := by
    intro q; simp [sub_neg_eq_add]
  obtain ⟨hcentB, hradB⟩ := two_point_frontier_center_radius
    (by linarith [hr_bounds.1] : 0 < Real.sqrt 13 / 2) hfrB
    (Or.inr (Or.inl ⟨by simp [p15_0], ⟨by simp [p15_0], by simp [p15_0]⟩⟩))
    hd_mid_a hd_mid_b
    (fun p hp ↦ by
      obtain ⟨⟨hx0, hx15⟩, ⟨hy0, hy1⟩⟩ := hB_box p hp
      rw [← hsqrt13_eq]
      rcases le_total 0 (p.1 1) with hy_pos | hy_neg
      · refine (min_le_left _ _).trans ?_
        change dist p.1 !₂[0, 1] ≤ Real.sqrt (13 / 4)
        rw [euclidean_dist_eq, hd_sq_01 p.1]
        exact Real.sqrt_le_sqrt (by nlinarith)
      · refine (min_le_right _ _).trans ?_
        change dist p.1 !₂[0, -1] ≤ Real.sqrt (13 / 4)
        rw [euclidean_dist_eq, hd_sq_0neg1 p.1]
        exact Real.sqrt_le_sqrt (by nlinarith))
    (fun p hp hne ↦ by
      obtain ⟨⟨hx0, hx15⟩, ⟨hy0, hy1⟩⟩ := hB_box p hp
      have hcoord_ne : p.1 0 ≠ 3 / 2 ∨ p.1 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hne (Subtype.ext (by ext i; fin_cases i <;> simp [p15_0, hboth.1, hboth.2]))
      rw [← hsqrt13_eq]
      rcases le_total 0 (p.1 1) with hy_pos | hy_neg
      · refine min_lt_of_left_lt ?_
        change dist p.1 !₂[0, 1] < Real.sqrt (13 / 4)
        rw [euclidean_dist_eq, hd_sq_01 p.1]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rcases hcoord_ne with hx_ne | hy_ne
        · have hx_lt : p.1 0 < 3 / 2 := lt_of_le_of_ne hx15 hx_ne; nlinarith
        · have hy_gt : 0 < p.1 1 := lt_of_le_of_ne hy_pos (Ne.symm hy_ne); nlinarith
      · refine min_lt_of_right_lt ?_
        change dist p.1 !₂[0, -1] < Real.sqrt (13 / 4)
        rw [euclidean_dist_eq, hd_sq_0neg1 p.1]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rcases hcoord_ne with hx_ne | hy_ne
        · have hx_lt : p.1 0 < 3 / 2 := lt_of_le_of_ne hx15 hx_ne; nlinarith
        · have hy_lt : p.1 1 < 0 := lt_of_le_of_ne hy_neg hy_ne; nlinarith)
  have hinf_compl : ∀ p ∈ B, infEDist p Bᶜ = ENNReal.ofReal (‖p.1‖ - 1) := by
    intro p hp
    by_cases hp1 : p = p01
    · subst hp1
      have hn : ‖p01.1‖ = 1 := by
        have hsq : ‖p01.1‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [p01]
        nlinarith [norm_nonneg p01.1]
      rw [hn, sub_self, ENNReal.ofReal_zero, infEDist_compl_eq_infEDist_compl_interior]
      exact infEDist_zero_of_mem hp01_nint
    · by_cases hp2 : p = p0neg1
      · subst hp2
        have hn : ‖p0neg1.1‖ = 1 := by
          have hsq : ‖p0neg1.1‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [p0neg1]
          nlinarith [norm_nonneg p0neg1.1]
        rw [hn, sub_self, ENNReal.ofReal_zero, infEDist_compl_eq_infEDist_compl_interior]
        exact infEDist_zero_of_mem hp0neg1_nint
      · obtain ⟨hx_pos, hn_gt⟩ := hB_norm_gt p hp hp1 hp2
        have hn_pos : 0 < ‖p.1‖ := by linarith
        refine le_antisymm ?_ ?_
        · let u : EuclideanSpace ℝ (Fin 2) := ‖p.1‖⁻¹ • p.1
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
              inv_mul_cancel₀ hn_pos.ne']
          have hu0 : 0 < u 0 := mul_pos (inv_pos.mpr hn_pos) hx_pos
          let q : SemicircleSegmentsSpace := ⟨u, Or.inl ⟨hu_norm, hu0.le⟩⟩
          have hq_mem : q ∈ Bᶜ := (hBc_iff q).mpr ⟨hu_norm, hu0⟩
          refine (infEDist_le_edist_of_mem hq_mem).trans_eq ?_
          rw [edist_dist]; congr 1
          change dist p.1 u = ‖p.1‖ - 1
          have hinv_le : ‖p.1‖⁻¹ ≤ 1 := (inv_le_one₀ hn_pos).mpr hn_gt.le
          rw [dist_eq_norm, show p.1 - u = (1 - ‖p.1‖⁻¹) • p.1 by simp [u, sub_smul],
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hinv_le),
            sub_mul, one_mul, inv_mul_cancel₀ hn_pos.ne']
        · rw [le_infEDist]
          intro q hq
          have hqn : ‖q.1‖ = 1 := ((hBc_iff q).mp hq).1
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖p.1‖ - 1 ≤ dist p.1 q.1
          rw [dist_eq_norm]; linarith [norm_sub_norm_le p.1 q.1]
  have hp15_1_norm : ‖p15_1.1‖ = Real.sqrt 13 / 2 := by
    rw [← hsqrt13_eq, ← Real.sqrt_sq (norm_nonneg p15_1.1), euclidean_norm_sq]
    congr 1; simp [p15_1]; norm_num
  have hp15_neg1_norm : ‖p15_neg1.1‖ = Real.sqrt 13 / 2 := by
    rw [← hsqrt13_eq, ← Real.sqrt_sq (norm_nonneg p15_neg1.1), euclidean_norm_sq]
    congr 1; simp [p15_neg1]; norm_num
  have hB_norm_le : ∀ p ∈ B, ‖p.1‖ ≤ Real.sqrt 13 / 2 := by
    intro p hp
    obtain ⟨⟨hx0, hx15⟩, ⟨hy0, hy1⟩⟩ := hB_box p hp
    rw [← hsqrt13_eq, ← Real.sqrt_sq (norm_nonneg p.1), euclidean_norm_sq]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hB_norm_lt : ∀ p ∈ B, p ≠ p15_1 → p ≠ p15_neg1 → ‖p.1‖ < Real.sqrt 13 / 2 := by
    intro p hp hne1 hne2
    obtain ⟨⟨hx0, hx15⟩, ⟨hy0, hy1⟩⟩ := hB_box p hp
    rw [← hsqrt13_eq, ← Real.sqrt_sq (norm_nonneg p.1), euclidean_norm_sq]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    by_cases hx_eq : p.1 0 = 3 / 2
    · have hy_ne1 : p.1 1 ≠ 1 := fun hy_eq ↦ hne1 (Subtype.ext (by
        ext i; fin_cases i <;> simp [p15_1, hx_eq, hy_eq]))
      have hy_ne2 : p.1 1 ≠ -1 := fun hy_eq ↦ hne2 (Subtype.ext (by
        ext i; fin_cases i <;> simp [p15_neg1, hx_eq, hy_eq]))
      have hy_lt1 : p.1 1 < 1 := lt_of_le_of_ne hy1 hy_ne1
      have hy_gt : -1 < p.1 1 := lt_of_le_of_ne hy0 (Ne.symm hy_ne2)
      nlinarith
    · have hx_lt : p.1 0 < 3 / 2 := lt_of_le_of_ne hx15 hx_eq
      nlinarith
  have hp15_1_B : p15_1 ∈ B :=
    Or.inl ⟨by simp [p15_1], ⟨by simp [p15_1]; norm_num, by simp [p15_1]⟩⟩
  have hp15_neg1_B : p15_neg1 ∈ B :=
    Or.inr (Or.inr ⟨by simp [p15_neg1], ⟨by simp [p15_neg1]; norm_num, by simp [p15_neg1]⟩⟩)
  have hqcentB : subsetQuasiCenter B = {p15_1, p15_neg1} := by
    ext p
    simp only [mem_subsetQuasiCenter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hpB, hpmax⟩
      by_contra hne; push Not at hne
      have hlt : infEDist p Bᶜ < infEDist p15_1 Bᶜ := by
        rw [hinf_compl p hpB, hinf_compl p15_1 hp15_1_B, hp15_1_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hr_bounds.1])).mpr
          (by linarith [hB_norm_lt p hpB hne.1 hne.2])
      exact hlt.not_ge (hpmax p15_1 hp15_1_B)
    · rintro (rfl | rfl)
      · refine ⟨hp15_1_B, fun q hq ↦ ?_⟩
        rw [hinf_compl q hq, hinf_compl p15_1 hp15_1_B, hp15_1_norm]
        exact ENNReal.ofReal_le_ofReal (by linarith [hB_norm_le q hq])
      · refine ⟨hp15_neg1_B, fun q hq ↦ ?_⟩
        rw [hinf_compl q hq, hinf_compl p15_neg1 hp15_neg1_B, hp15_neg1_norm]
        exact ENNReal.ofReal_le_ofReal (by linarith [hB_norm_le q hq])
  have hqradB : subsetQuasiRadius B = ENNReal.ofReal (Real.sqrt 13 / 2 - 1) := by
    have hm : p15_1 ∈ subsetQuasiCenter B := by rw [hqcentB]; exact Or.inl rfl
    rw [subsetQuasiRadius_eq_infEDist_of_mem hm, hinf_compl p15_1 hp15_1_B, hp15_1_norm]
  exact ⟨hfrB, hcentB, hradB, hr_bounds, hqcentB, hqradB,
    ⟨by linarith [hr_bounds.1], by linarith [hr_bounds.2]⟩⟩

end SemicircleSegments

end Papers.arxiv_2406_15772
