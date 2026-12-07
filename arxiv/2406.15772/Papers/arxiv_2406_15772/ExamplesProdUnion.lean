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

public import Papers.arxiv_2406_15772.ExamplesRealSubspaces
public import Papers.arxiv_2406_15772.FiniteUnion
public import Papers.arxiv_2406_15772.Product

/-!
# Product, Separated-Union, and Quasi-Center Examples

This module formalizes the Cartesian product examples, infinite-radius separated-union examples,
and quasi-center / finite-union examples in `ℤ × ℝ`, `ℝ × ℝ`, `ℝ`, and Euclidean planar subspaces
from Badra and Singh, *Center and radius of a subset of metric space* (`arXiv:2406.15772v2`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.example_4_2_i`, `Papers.arxiv_2406_15772.example_4_2_ii`:
  infinite-radius products `{2, 3} × [0, ∞)` in `ℤ × ℝ` and `(0, ∞) × (0, ∞)` in `ℝ × ℝ`.
- `Papers.arxiv_2406_15772.example_4_6_prod`,
  `Papers.arxiv_2406_15772.example_4_6_euclidean`: centers and radii of `[0, 1] × [0, 1]`,
  `[0, 1] × [0, 5]`, and `[0, 1] × ([0, 1] ∪ [2, 4])` both in `ℝ × ℝ` and in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2406_15772.example_line643_union_infinite_radius`: separated union
  `[2, ∞) ∪ [0, 1]` in `ℝ` with `subsetSemiRadius = ⊤`.
- `Papers.arxiv_2406_15772.StripHalfPlane`,
  `Papers.arxiv_2406_15772.example_line647_strip_union`: separated union in
  `ℝ × ({0} ∪ [1, ∞))` with `subsetSemiRadius = 2`, empty center, and infinite radius.
- `Papers.arxiv_2406_15772.StripRungsSpace`,
  `Papers.arxiv_2406_15772.example_line859_quasiradius_gt_radius`: planar subspace with
  `subsetQuasiCenter = ∅`, `subsetSemiQuasiRadius = 2`, `subsetQuasiRadius = ⊤`, and
  `subsetRadius = 5 / 2`.
- `Papers.arxiv_2406_15772.example_line908_quasicenter_not_mono`,
  `Papers.arxiv_2406_15772.example_line1019_three_intervals`: quasi-center non-monotonicity and
  center/radius of `[0, 1] ∪ [2, 6] ∪ [8, 12]` in `ℝ`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 4: lines 429–434 (`example_4_2_i`, `example_4_2_ii`),
  lines 496–502 (`example_4_6_prod`, `example_4_6_euclidean`).
- `arXiv:2406.15772v2`, Section 5: lines 643–644 (`example_line643_union_infinite_radius`),
  line 647 (`StripHalfPlane`, `example_line647_strip_union`).
- `arXiv:2406.15772v2`, Section 6: line 859 (`StripRungsSpace`,
  `example_line859_quasiradius_gt_radius`), line 908 (`example_line908_quasicenter_not_mono`),
  lines 1019–1021 (`example_line1019_three_intervals`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

private lemma infEDist_pair_prodUnion {X : Type*} [PseudoEMetricSpace X] (x a b : X) :
    infEDist x {a, b} = min (edist x a) (edist x b) := by
  rw [Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton]

private lemma subsetCenter_ray_empty {S : Set ℝ} {c : ℝ} (hfr : frontier S = {c})
    (hstep : ∀ a ∈ S, c ≤ a ∧ a + 1 ∈ S) : subsetCenter S = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro a ha; rw [mem_subsetCenter_iff] at ha
  obtain ⟨hca, ha1⟩ := hstep a ha.1
  have h := ha.2 (a + 1) ha1
  rw [hfr, infEDist_singleton, infEDist_singleton, edist_dist, edist_dist, Real.dist_eq,
    Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
  exact h.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

private lemma mem_icc_frontier_sublevel_iff (b a c r : ℝ) (hac : a ≤ c) :
    (b ∈ Icc a c ∧ ENNReal.ofReal r ≤ infEDist b (frontier (Icc a c))) ↔
      b ∈ Icc a c ∧ b ∈ Icc (a + r) (c - r) := by
  rw [frontier_Icc hac, infEDist_pair_prodUnion]
  refine and_congr_right fun ⟨hab, hbc⟩ ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonpos (sub_nonpos.mpr hbc), neg_sub, ← ENNReal.ofReal_min,
    ENNReal.ofReal_le_ofReal_iff (le_min (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)),
    le_min_iff, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- In `ℤ × ℝ` equipped with the supremum product metric, `{2, 3} ⊆ ℤ` is clopen and
`Ici (0 : ℝ)` has empty center, so `({2, 3} : Set ℤ) ×ˢ Ici (0 : ℝ)` has empty center and
infinite radius. -/
theorem example_4_2_i :
    IsClopen ({2, 3} : Set ℤ) ∧ subsetCenter (Ici (0 : ℝ)) = ∅ ∧
      subsetCenter (({2, 3} : Set ℤ) ×ˢ Ici (0 : ℝ)) = ∅ ∧
      subsetRadius (({2, 3} : Set ℤ) ×ˢ Ici (0 : ℝ)) = ⊤ := by
  have hclop : IsClopen ({2, 3} : Set ℤ) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have hB : subsetCenter (Ici (0 : ℝ)) = ∅ := example_ray_Ici_zero.2.1
  exact ⟨hclop, hB, subsetCenter_prod_eq_empty_of_isClopen_left hclop hB,
    subsetRadius_prod_eq_top_of_isClopen_left hclop hB⟩

/-- In `ℝ × ℝ` equipped with the supremum product metric, the open ray `Ioi (0 : ℝ)` has empty
center, so the open first quadrant `Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)` has empty center and infinite
radius. -/
theorem example_4_2_ii :
    subsetCenter (Ioi (0 : ℝ)) = ∅ ∧ subsetCenter (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = ∅ ∧
      subsetRadius (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = ⊤ := by
  have hIoi : subsetCenter (Ioi (0 : ℝ)) = ∅ :=
    subsetCenter_ray_empty frontier_Ioi fun a ha ↦
      ⟨le_of_lt ha, mem_Ioi.mpr (by linarith [mem_Ioi.mp ha])⟩
  exact ⟨hIoi, subsetCenter_prod_eq_empty_of_empty hIoi hIoi,
    subsetRadius_prod_eq_top_of_empty hIoi hIoi⟩

/-- Centers and radii of `Icc 0 1 ×ˢ Icc 0 1`, `Icc 0 1 ×ˢ Icc 0 5`, and
`Icc 0 1 ×ˢ (Icc 0 1 ∪ Icc 2 4)` in `ℝ × ℝ` equipped with the supremum product metric. -/
theorem example_4_6_prod :
    subsetCenter (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = {(0.5, 0.5)} ∧
      subsetRadius (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 ∧
      subsetCenter (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 5) = ({0.5} : Set ℝ) ×ˢ Icc 0.5 4.5 ∧
      subsetRadius (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 5) = ENNReal.ofReal 0.5 ∧
      subsetCenter (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∪ Icc 2 4)) =
        {(0.5, 0.5)} ∪ (({0.5} : Set ℝ) ×ˢ Icc 2.5 3.5) ∧
      subsetRadius (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∪ Icc 2 4)) = ENNReal.ofReal 0.5 := by
  have hc01 : subsetCenter (Icc (0 : ℝ) 1) = {0.5} := example_2_3_real.1
  have hr01 : subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 := example_2_3_real.2.1
  have hr05 : subsetRadius (Icc (0 : ℝ) 5) = ENNReal.ofReal 2.5 := by
    rw [subsetRadius_Icc_real (by norm_num : (0 : ℝ) < 5)]; norm_num
  have hle_ii : subsetRadius (Icc (0 : ℝ) 1) ≤ subsetRadius (Icc (0 : ℝ) 5) :=
    hr01 ▸ hr05 ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  have hc_ii : subsetCenter (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 5) =
      ({0.5} : Set ℝ) ×ˢ Icc 0.5 4.5 := by
    rw [subsetCenter_prod_of_subsetRadius_le hle_ii, hc01, hr01]; congr 1; ext b
    rw [mem_ofPred_eq, mem_icc_frontier_sublevel_iff b 0 5 0.5 (by norm_num), mem_Icc, mem_Icc,
      mem_Icc]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  let B₃ : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 4
  have hsep₃ : Disjoint (closure (Icc (0 : ℝ) 1)) (Icc 2 4) ∧
      Disjoint (Icc (0 : ℝ) 1) (closure (Icc 2 4)) := by
    rw [isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
    constructor <;> rw [disjoint_left] <;> intro x hx1 hx2 <;> linarith [hx1.2, hx2.1]
  have hfr₃ := Topology.frontier_union_eq_of_disjoint_closure hsep₃.1 hsep₃.2
  have hle_iii : subsetRadius (Icc (0 : ℝ) 1) ≤ subsetRadius B₃ :=
    subsetRadius_mono_of_isLengthSpace subset_union_left ⟨0.5, hc01 ▸ mem_singleton 0.5⟩
  have h3_dist : ENNReal.ofReal 1 ≤ infEDist (3 : ℝ) (frontier B₃) := by
    rw [hfr₃, infEDist_union, frontier_Icc zero_le_one, frontier_Icc (by norm_num : (2 : ℝ) ≤ 4),
      infEDist_pair_prodUnion, infEDist_pair_prodUnion]
    simp only [le_min_iff, edist_dist, Real.dist_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
  have hlt_srad : subsetRadius (Icc (0 : ℝ) 1) < subsetSemiRadius B₃ :=
    hr01 ▸ ((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num : (0.5 : ℝ) < 1)).trans_le
      (h3_dist.trans (infEDist_le_subsetSemiRadius (Or.inr ⟨by norm_num, by norm_num⟩)))
  have hhat₃ : {b ∈ B₃ | ENNReal.ofReal 0.5 ≤ infEDist b (frontier B₃)} =
      ({0.5} : Set ℝ) ∪ Icc 2.5 3.5 := by
    ext b; simp only [mem_ofPred_eq, B₃, mem_union, hfr₃, infEDist_union, le_min_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hb01 | hb24, h1, h2⟩
      · obtain ⟨_, hb_eq⟩ := (mem_icc_frontier_sublevel_iff b 0 1 0.5 zero_le_one).mp ⟨hb01, h1⟩
        exact Or.inl (mem_singleton_iff.mpr (by linarith [hb_eq.1, hb_eq.2]))
      · obtain ⟨_, hb_mem⟩ := (mem_icc_frontier_sublevel_iff b 2 4 0.5 (by norm_num)).mp ⟨hb24, h2⟩
        exact Or.inr ⟨by linarith [hb_mem.1], by linarith [hb_mem.2]⟩
    · rintro (rfl | hb25)
      · refine ⟨Or.inl ⟨by norm_num, by norm_num⟩, ((mem_icc_frontier_sublevel_iff 0.5 0 1 0.5
          zero_le_one).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩).2, ?_⟩
        rw [frontier_Icc (by norm_num : (2 : ℝ) ≤ 4), infEDist_pair_prodUnion, le_min_iff]
        simp only [edist_dist, Real.dist_eq]; constructor <;> apply ENNReal.ofReal_le_ofReal <;>
          norm_num
      · refine ⟨Or.inr ⟨by linarith [hb25.1], by linarith [hb25.2]⟩, ?_,
          ((mem_icc_frontier_sublevel_iff b 2 4 0.5 (by norm_num)).mpr
            ⟨⟨by linarith [hb25.1], by linarith [hb25.2]⟩,
              ⟨by linarith [hb25.1], by linarith [hb25.2]⟩⟩).2⟩
        rw [frontier_Icc zero_le_one, infEDist_pair_prodUnion, le_min_iff]
        simp only [edist_dist, Real.dist_eq]; constructor <;> apply ENNReal.ofReal_le_ofReal <;>
          exact (by linarith [hb25.1] : (0.5 : ℝ) ≤ _).trans (le_abs_self _)
  exact ⟨by rw [subsetCenter_prod_of_subsetRadius_eq rfl, hc01, singleton_prod_singleton],
    by rw [subsetRadius_prod_eq_min (Or.inl ⟨hr01 ▸ ENNReal.ofReal_ne_top,
      hr01 ▸ ENNReal.ofReal_ne_top⟩), hr01, min_self],
    hc_ii,
    by rw [subsetRadius_prod_eq_min (Or.inl ⟨hr01 ▸ ENNReal.ofReal_ne_top,
      hr05 ▸ ENNReal.ofReal_ne_top⟩), hr01, hr05,
      min_eq_left (ENNReal.ofReal_le_ofReal (by norm_num))],
    by rw [subsetCenter_prod_of_subsetRadius_le hle_iii, hc01, hr01, hhat₃, prod_union,
      singleton_prod_singleton],
    by rw [subsetRadius_prod_eq_min_of_lt_semiRadius (Or.inl hlt_srad), min_eq_left hle_iii, hr01]⟩

/-- Separated subsets `A = Ici 2` and `B = Icc 0 1` in `ℝ` with `subsetSemiRadius (A ∪ B) = ⊤`. -/
theorem example_line643_union_infinite_radius :
    let A : Set ℝ := Ici 2
    let B : Set ℝ := Icc 0 1
    (Disjoint (closure A) B ∧ Disjoint A (closure B)) ∧
      subsetRadius B = ENNReal.ofReal 0.5 ∧ subsetRadius A = ⊤ ∧
      subsetRadius B < subsetRadius A ∧ subsetCenter A \ centerTrim A B = ∅ ∧
      subsetSemiRadius (A ∪ B) = ⊤ ∧ ¬ (subsetSemiRadius (A ∪ B) < subsetRadius A) := by
  intro A B
  have hsep : Disjoint (closure A) B ∧ Disjoint A (closure B) := by
    rw [isClosed_Ici.closure_eq, isClosed_Icc.closure_eq]
    constructor <;> rw [disjoint_left] <;> intro x hx1 hx2 <;>
      linarith [show (2 : ℝ) ≤ x from hx1, hx2.2]
  have hrB : subsetRadius B = ENNReal.ofReal 0.5 := example_2_3_real.2.1
  have hcA : subsetCenter A = ∅ :=
    subsetCenter_ray_empty frontier_Ici fun a ha ↦ ⟨ha, mem_Ici.mpr (by linarith [mem_Ici.mp ha])⟩
  have hrA : subsetRadius A = ⊤ := subsetRadius_eq_top_of_center_empty hcA
  have hsrad : subsetSemiRadius (A ∪ B) = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨t, ht0, hrt, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have hx_dist : ENNReal.ofReal t ≤ infEDist (t + 2) (frontier (A ∪ B)) := by
      rw [Topology.frontier_union_eq_of_disjoint_closure hsep.1 hsep.2, frontier_Ici,
        frontier_Icc zero_le_one, le_infEDist]
      intro w hw; simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> rw [edist_dist, Real.dist_eq] <;>
        exact ENNReal.ofReal_le_ofReal ((by linarith : t ≤ t + 2 - _).trans (le_abs_self _))
    exact hrt.trans_le (hx_dist.trans
      (infEDist_le_subsetSemiRadius (Or.inl (mem_Ici.mpr (by linarith)))))
  exact ⟨hsep, hrB, hrA, hrB ▸ hrA ▸ ENNReal.ofReal_lt_top, by simp [hcA], hsrad,
    by simp [hsrad, hrA]⟩

private def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
@[simp] private lemma euclid2_zero (x y : ℝ) : euclid2 x y 0 = x := by rfl
@[simp] private lemma euclid2_one (x y : ℝ) : euclid2 x y 1 = y := by rfl

private lemma abs_sub_coord_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) i

private lemma dist_eq_abs_sub_zero_of_eq_one {p q : EuclideanSpace ℝ (Fin 2)} (h : p 1 = q 1) :
    dist p q = |p 0 - q 0| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, h, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma dist_eq_abs_sub_one_of_eq_zero {p q : EuclideanSpace ℝ (Fin 2)} (h : p 0 = q 0) :
    dist p q = |p 1 - q 1| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, h, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma rung_ge_one {n : ℕ} (hn1 : 1 ≤ n) : (1 : ℝ) ≤ 2 - 1 / (n : ℝ) := by
  have hinv : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn1
  linarith

private lemma exists_nat_rung_gt {t : ℝ} (ht : t < 2) :
    ∃ m : ℕ, 1 ≤ m ∧ t ≤ 2 - 1 / (m : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (2 - t)); let m := max n₀ 1
  have hm_gt : 1 / (2 - t) < (m : ℝ) := hn₀.trans_le (Nat.cast_le.mpr (le_max_left n₀ 1))
  rw [one_div] at hm_gt
  have hinv_lt : 1 / (m : ℝ) < 2 - t := by
    rw [one_div]; exact (inv_lt_comm₀ (by positivity : (0 : ℝ) < m) (by linarith)).mpr hm_gt
  exact ⟨m, le_max_right n₀ 1, by linarith⟩

private lemma ten_mul_interval_sep {n k : ℕ} (hnk : n ≠ k) {x y : ℝ}
    (hx : x ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5))
    (hy : y ∈ Icc (10 * (k : ℝ)) (10 * (k : ℝ) + 5)) : 5 ≤ |x - y| := by
  rcases lt_or_gt_of_ne hnk with hlt | hgt
  · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    rw [abs_sub_comm]; exact (by linarith [hx.2, hy.1] : 5 ≤ y - x).trans (le_abs_self _)
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hgt
    exact (by linarith [hx.1, hy.2] : 5 ≤ x - y).trans (le_abs_self _)

private lemma edist_to_rung_lt {p : EuclideanSpace ℝ (Fin 2)} {n : ℕ} {r : ℝ}
    (hp0 : p 1 = 0) (hn1 : 1 ≤ n) (hr : 2 ≤ r) :
    edist p (euclid2 (p 0) (2 - 1 / (n : ℝ))) < ENNReal.ofReal r := by
  rw [edist_dist, dist_eq_abs_sub_one_of_eq_zero (by simp), hp0, euclid2_one, zero_sub, abs_neg,
    abs_of_nonneg (by linarith [rung_ge_one hn1])]
  have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private lemma ofReal_le_edist_mid_to_rung {t : ℝ} {m k : ℕ} (ht : t < 2) (hm1 : 1 ≤ m)
    (hmt : t ≤ 2 - 1 / (m : ℝ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hwk : w 0 ∈ Icc (10 * (k : ℝ)) (10 * (k : ℝ) + 5)) (hwk1 : w 1 = 2 - 1 / (k : ℝ)) :
    ENNReal.ofReal t ≤ edist (euclid2 (10 * (m : ℝ) + 5 / 2) 0) w := by
  rw [edist_dist]; apply ENNReal.ofReal_le_ofReal
  by_cases hmk : m = k
  · subst hmk
    refine (?_ : t ≤ |(euclid2 (10 * (m : ℝ) + 5 / 2) 0) 1 - w 1|).trans
      (abs_sub_coord_le_dist _ w 1)
    rw [euclid2_one, hwk1, zero_sub, abs_neg, abs_of_nonneg (by linarith [rung_ge_one hm1])]
    exact hmt
  · have hpm : (euclid2 (10 * (m : ℝ) + 5 / 2) 0) 0 ∈ Icc (10 * (m : ℝ)) (10 * (m : ℝ) + 5) :=
      by simp; norm_num
    exact (by linarith : t ≤ 5).trans
      ((ten_mul_interval_sep hmk hpm hwk).trans (abs_sub_coord_le_dist _ w 0))

private lemma exists_ball_disjoint_ten_intervals {x : ℝ}
    (hx : ¬ ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ →
      ¬ ∃ n : ℕ, 1 ≤ n ∧ y ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) := by
  by_cases hx10 : x < 10
  · refine ⟨10 - x, sub_pos.mpr hx10, fun y hy ⟨n, hn1, hyn⟩ ↦ ?_⟩
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith [le_abs_self (y - x), hyn.1]
  · push Not at hx10
    let m := Nat.floor (x / 10)
    have hm1 : 1 ≤ m := Nat.le_floor (by linarith)
    have hm_lo : 10 * (m : ℝ) ≤ x := by linarith [Nat.floor_le (by positivity : 0 ≤ x / 10)]
    have hm_hi : x < 10 * (m : ℝ) + 10 := by linarith [Nat.lt_floor_add_one (x / 10)]
    have hx_gt5 : 10 * (m : ℝ) + 5 < x := by
      by_contra hle; exact hx ⟨m, hm1, hm_lo, le_of_not_gt hle⟩
    refine ⟨min (x - (10 * (m : ℝ) + 5)) (10 * (m : ℝ) + 10 - x), by positivity,
      fun y hy ⟨n, _, hyn⟩ ↦ ?_⟩
    have hy_lo : 10 * (m : ℝ) + 5 < y :=
      by linarith [neg_le_abs (y - x), hy.trans_le (min_le_left _ _)]
    have hy_hi : y < 10 * (m : ℝ) + 10 :=
      by linarith [le_abs_self (y - x), hy.trans_le (min_le_right _ _)]
    by_cases hnm : n ≤ m
    · linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm, hyn.2]
    · linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast Nat.lt_of_not_ge hnm, hyn.1]

private lemma strip_axis_center_radius {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (haxis : ∀ x : ℝ, P (euclid2 x 0)) (hgap : ∀ p, P p → p 1 = 0 ∨ 1 ≤ p 1) :
    let Y := {p : EuclideanSpace ℝ (Fin 2) // P p}
    let A : Set Y :=
      {p | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)}
    IsClosed A ∧ subsetRadius A = ENNReal.ofReal (5 / 2) ∧ subsetCenter A =
      {p : Y | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 = 10 * (n : ℝ) + 5 / 2} := by
  intro Y A
  have hcl : IsClosed A := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro p hp
    rcases hgap p.1 p.2 with hp0 | hp1
    · obtain ⟨δ, hδ, hdisj⟩ := exists_ball_disjoint_ten_intervals (fun hex ↦ hp ⟨hp0, hex⟩)
      exact ⟨δ, hδ, fun q hq hqA ↦
        hdisj (q.1 0) ((abs_sub_coord_le_dist q.1 p.1 0).trans_lt hq) hqA.2⟩
    · refine ⟨1 / 2, by norm_num, fun q hq hqA ↦ ?_⟩
      have hcoord := (abs_sub_coord_le_dist q.1 p.1 1).trans_lt hq
      rw [hqA.1, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hcoord; linarith
  have hnot_int : ∀ (p : Y) (s : ℝ), p.1 1 = 0 → |s| = 1 →
      (∀ d, 0 < d → d ≤ 2 → ∀ k : ℕ, p.1 0 + s * d ∉ Icc (10 * (k : ℝ)) (10 * (k : ℝ) + 5)) →
      p ∉ interior A := by
    intro p s hp0 hs hout hint
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hint
    let d := min (r / 2) 2
    let q : Y := ⟨euclid2 (p.1 0 + s * d) 0, haxis _⟩
    have hqd : dist q p < r := by
      change dist q.1 p.1 < r
      rw [dist_eq_abs_sub_zero_of_eq_one (by simp [q, hp0]), euclid2_zero, add_sub_cancel_left,
        abs_mul, hs, one_mul, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    obtain ⟨_, k, _, hqk⟩ := interior_subset (hr_sub hqd)
    exact hout d (by positivity) (min_le_right _ _) k (by simpa [q] using hqk)
  have hfr : frontier A = {p : Y | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧
      (p.1 0 = 10 * (n : ℝ) ∨ p.1 0 = 10 * (n : ℝ) + 5)} := by
    ext p; constructor
    · intro ⟨hp_cl, hp_nint⟩
      obtain ⟨hp0, n, hn1, hpn⟩ := hcl.closure_subset_iff.mpr subset_rfl hp_cl
      refine ⟨hp0, n, hn1, ?_⟩; by_contra hne; push Not at hne; apply hp_nint
      let U : Set Y := {q : Y | q.1 1 < 1 ∧ q.1 0 ∈ Ioo (10 * (n : ℝ)) (10 * (n : ℝ) + 5)}
      have hopen : IsOpen U :=
        (isOpen_Iio.preimage ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val)).inter
          (isOpen_Ioo.preimage ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val))
      refine mem_interior.mpr ⟨U, fun q ⟨hq1, hq0⟩ ↦ (hgap q.1 q.2).elim
        (fun hq_zero ↦ ⟨hq_zero, n, hn1, Ioo_subset_Icc_self hq0⟩)
        (fun _ ↦ by linarith [show q.1 1 < 1 from hq1]), hopen,
        ⟨by simp [hp0], lt_of_le_of_ne hpn.1 (Ne.symm hne.1), lt_of_le_of_ne hpn.2 hne.2⟩⟩
    · rintro ⟨hp0, n, hn1, hp_end | hp_end⟩
      · refine ⟨subset_closure ⟨hp0, n, hn1, hp_end.ge, by linarith⟩,
          hnot_int p (-1) hp0 (by norm_num) fun d hd0 hd2 k hqk ↦ ?_⟩
        rw [hp_end] at hqk; by_cases hkn : k < n
        · linarith [show (k : ℝ) + 1 ≤ n by exact_mod_cast hkn, hqk.2]
        · linarith [show (n : ℝ) ≤ k by exact_mod_cast Nat.le_of_not_lt hkn, hqk.1]
      · refine ⟨subset_closure ⟨hp0, n, hn1, by linarith, hp_end.le⟩,
          hnot_int p 1 hp0 (by norm_num) fun d hd0 hd2 k hqk ↦ ?_⟩
        rw [hp_end] at hqk; by_cases hkn : k ≤ n
        · linarith [show (k : ℝ) ≤ n by exact_mod_cast hkn, hqk.2]
        · linarith [show (n : ℝ) + 1 ≤ k by exact_mod_cast Nat.lt_of_not_ge hkn, hqk.1]
  have hdist : ∀ p : Y, p.1 1 = 0 → ∀ n : ℕ, 1 ≤ n →
      p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) →
      infEDist p (frontier A) =
        ENNReal.ofReal (min (p.1 0 - 10 * (n : ℝ)) (10 * (n : ℝ) + 5 - p.1 0)) := by
    intro p hp0 n hn1 hpn
    have heL : (⟨euclid2 (10 * (n : ℝ)) 0, haxis _⟩ : Y) ∈ frontier A :=
      by rw [hfr]; exact ⟨rfl, n, hn1, Or.inl rfl⟩
    have heR : (⟨euclid2 (10 * (n : ℝ) + 5) 0, haxis _⟩ : Y) ∈ frontier A :=
      by rw [hfr]; exact ⟨rfl, n, hn1, Or.inr rfl⟩
    refine le_antisymm ?_ (le_infEDist.mpr fun w hw ↦ ?_)
    · rw [ENNReal.ofReal_min]
      refine le_min ((infEDist_le_edist_of_mem heL).trans_eq ?_)
        ((infEDist_le_edist_of_mem heR).trans_eq ?_)
      · rw [edist_dist]; change ENNReal.ofReal (dist p.1 (euclid2 (10 * (n : ℝ)) 0)) = _
        rw [dist_eq_abs_sub_zero_of_eq_one (by simp [hp0]), euclid2_zero,
          abs_of_nonneg (sub_nonneg.mpr hpn.1)]
      · rw [edist_dist]; change ENNReal.ofReal (dist p.1 (euclid2 (10 * (n : ℝ) + 5) 0)) = _
        rw [dist_eq_abs_sub_zero_of_eq_one (by simp [hp0]), euclid2_zero,
          abs_of_nonpos (sub_nonpos.mpr hpn.2), neg_sub]
    · rw [hfr] at hw; obtain ⟨hw0, k, _, hwk⟩ := hw
      rw [edist_dist]; change _ ≤ ENNReal.ofReal (dist p.1 w.1); apply ENNReal.ofReal_le_ofReal
      by_cases hnk : n = k
      · subst hnk; rw [dist_eq_abs_sub_zero_of_eq_one (hp0.trans hw0.symm)]
        rcases hwk with hwk1 | hwk2
        · rw [hwk1, abs_of_nonneg (sub_nonneg.mpr hpn.1)]; exact min_le_left _ _
        · rw [hwk2, abs_of_nonpos (sub_nonpos.mpr hpn.2), neg_sub]; exact min_le_right _ _
      · have hwk_icc : w.1 0 ∈ Icc (10 * (k : ℝ)) (10 * (k : ℝ) + 5) := by
          rcases hwk with h1 | h2 <;> [rw [h1]; rw [h2]] <;> constructor <;> linarith
        exact ((min_le_left _ _).trans (by linarith [hpn.2])).trans
          ((ten_mul_interval_sep hnk hpn hwk_icc).trans (abs_sub_coord_le_dist p.1 w.1 0))
  let p_base : Y := ⟨euclid2 (10 * (1 : ℕ) + 5 / 2) 0, haxis _⟩
  have hp_base_A : p_base ∈ A := ⟨rfl, 1, le_rfl, by simp [p_base]; norm_num⟩
  have hp_base_dist : infEDist p_base (frontier A) = ENNReal.ofReal (5 / 2) := by
    rw [hdist p_base rfl 1 le_rfl (by simp [p_base]; norm_num)]; simp [p_base]; norm_num
  have hub : ∀ q ∈ A, infEDist q (frontier A) ≤ ENNReal.ofReal (5 / 2) := by
    rintro q ⟨hq0, n, hn1, hqn⟩; rw [hdist q hq0 n hn1 hqn]; apply ENNReal.ofReal_le_ofReal
    rcases le_total (q.1 0 - 10 * (n : ℝ)) (10 * (n : ℝ) + 5 - q.1 0) with h | h <;>
      [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
  have hcent : subsetCenter A =
      {p : Y | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 = 10 * (n : ℝ) + 5 / 2} := by
    ext p; rw [mem_subsetCenter_iff]; constructor
    · rintro ⟨⟨hp0, n, hn1, hpn⟩, hmax⟩
      have hge := hp_base_dist ▸ hmax p_base hp_base_A
      rw [hdist p hp0 n hn1 hpn] at hge
      exact ⟨hp0, n, hn1, by linarith [le_min_iff.mp ((ENNReal.ofReal_le_ofReal_iff
        (le_min (sub_nonneg.mpr hpn.1) (sub_nonneg.mpr hpn.2))).mp hge)]⟩
    · rintro ⟨hp0, n, hn1, hp_mid⟩
      have hpn : p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) := by
        rw [hp_mid]; constructor <;> linarith
      refine ⟨⟨hp0, n, hn1, hpn⟩, fun q hq ↦ (hub q hq).trans_eq ?_⟩
      rw [hdist p hp0 n hn1 hpn, hp_mid]; norm_num
  have hmem_base : p_base ∈ subsetCenter A := by rw [hcent]; exact ⟨rfl, 1, le_rfl, rfl⟩
  exact ⟨hcl, (subsetRadius_eq_infEDist_of_mem hmem_base).trans hp_base_dist, hcent⟩

/-- The Euclidean metric subspace `ℝ × ({0} ∪ [1, ∞))` inside `EuclideanSpace ℝ (Fin 2)`. -/
abbrev StripHalfPlane : Type :=
  {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0 ∨ 1 ≤ p 1}

/-- Separated union `A ∪ B` in `StripHalfPlane` with `subsetSemiRadius (A ∪ B) = 2`,
`subsetCenter (A ∪ B) = ∅`, and `subsetRadius (A ∪ B) = ⊤`. -/
theorem example_line647_strip_union :
    let A : Set StripHalfPlane :=
      {p | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)}
    let B : Set StripHalfPlane :=
      {p | ∃ n : ℕ, 1 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) ∧
        p.1 1 = 2 - 1 / (n : ℝ)}
    (Disjoint (closure A) B ∧ Disjoint A (closure B)) ∧
      subsetCenter A = centerTrim A B ∧
      subsetCenter A =
        {p | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 = 10 * (n : ℝ) + 5 / 2} ∧
      subsetRadius A = ENNReal.ofReal (5 / 2) ∧ subsetRadius B = 0 ∧
      subsetSemiRadius (A ∪ B) = ENNReal.ofReal 2 ∧ subsetCenter (A ∪ B) = ∅ ∧
      subsetRadius (A ∪ B) = ⊤ ∧ ¬ (subsetRadius (A ∪ B) ≤ subsetRadius A) := by
  intro A B
  obtain ⟨hclA, hradA, hcentA⟩ := strip_axis_center_radius
    (P := fun p ↦ p 1 = 0 ∨ 1 ≤ p 1) (fun _ ↦ Or.inl rfl) (fun _ hp ↦ hp)
  have hclB : IsClosed B := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro p hp
    by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)
    · obtain ⟨n, hn1, hpn⟩ := hex
      refine ⟨min 2 |p.1 1 - (2 - 1 / (n : ℝ))|,
        lt_min zero_lt_two (abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hp ⟨n, hn1, hpn, heq⟩)),
        fun q hq ⟨k, _, hqk, hqk1⟩ ↦ ?_⟩
      have hnk : n = k := by
        by_contra hne
        have hlt2 := (abs_sub_coord_le_dist q.1 p.1 0).trans_lt (hq.trans_le (min_le_left _ _))
        rw [abs_sub_comm] at hlt2; linarith [ten_mul_interval_sep hne hpn hqk]
      subst hnk
      have hlt_y := (abs_sub_coord_le_dist q.1 p.1 1).trans_lt (hq.trans_le (min_le_right _ _))
      rw [hqk1, abs_sub_comm] at hlt_y; exact lt_irrefl _ hlt_y
    · obtain ⟨δ, hδ, hdisj⟩ := exists_ball_disjoint_ten_intervals hex
      exact ⟨δ, hδ, fun q hq ⟨k, hk1, hqk, _⟩ ↦
        hdisj (q.1 0) ((abs_sub_coord_le_dist q.1 p.1 0).trans_lt hq) ⟨k, hk1, hqk⟩⟩
  have hintB : interior B = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    obtain ⟨n, hn1, hpn, hp1⟩ := interior_subset hp
    let q : StripHalfPlane := ⟨euclid2 (p.1 0) (p.1 1 + r / 2),
      Or.inr (by rw [euclid2_one]; linarith [hp1, rung_ge_one hn1])⟩
    have hqd : dist q p < r := by
      change dist q.1 p.1 < r
      rw [dist_eq_abs_sub_one_of_eq_zero (by simp [q]), euclid2_one, add_sub_cancel_left,
        abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
    obtain ⟨k, _, hqk, hqk1⟩ := interior_subset (hr_sub hqd)
    rw [euclid2_zero] at hqk; rw [euclid2_one] at hqk1
    have hnk : n = k := by
      by_contra hne; have h5 := ten_mul_interval_sep hne hpn hqk
      rw [sub_self, abs_zero] at h5; linarith
    subst hnk; linarith [hp1, hqk1]
  have hB_ne : B.Nonempty := ⟨⟨euclid2 10 1, Or.inr le_rfl⟩, 1, le_rfl, by simp, by simp; norm_num⟩
  have hradB : subsetRadius B = 0 := subsetRadius_of_interior_eq_empty hB_ne hintB
  have hfrB : frontier B = B := by rw [frontier, hclB.closure_eq, hintB, sdiff_empty]
  have hsep : Disjoint (closure A) B ∧ Disjoint A (closure B) := by
    rw [hclA.closure_eq, hclB.closure_eq, and_self, disjoint_left]
    rintro p ⟨hp0, _⟩ ⟨_, hn1, _, hp1⟩; linarith [hp0, hp1, rung_ge_one hn1]
  have hfr_union := Topology.frontier_union_eq_of_disjoint_closure hsep.1 hsep.2
  have htrim_eq : subsetCenter A = centerTrim A B := by
    refine subset_antisymm (fun p hp ↦ mem_centerTrim_iff.mpr ⟨hp, ?_⟩) (centerTrim_subset A B)
    obtain ⟨hp0, n, hn1, hpmid⟩ : p ∈ {q : StripHalfPlane | q.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧
        q.1 0 = 10 * (n : ℝ) + 5 / 2} := hcentA ▸ hp
    let q : StripHalfPlane := ⟨euclid2 (p.1 0) (2 - 1 / (n : ℝ)), Or.inr (rung_ge_one hn1)⟩
    have hqB : q ∈ frontier B := by rw [hfrB]; exact ⟨n, hn1, by simp [q, hpmid]; norm_num, rfl⟩
    exact hradA ▸ (infEDist_le_edist_of_mem hqB).trans_lt (edist_to_rung_lt hp0 hn1 (by norm_num))
  have hlt2 : ∀ p ∈ A ∪ B, infEDist p (frontier (A ∪ B)) < ENNReal.ofReal 2 := by
    rintro p (⟨hp0, n, hn1, hpn⟩ | hpB)
    · let q : StripHalfPlane := ⟨euclid2 (p.1 0) (2 - 1 / (n : ℝ)), Or.inr (rung_ge_one hn1)⟩
      have hq_fr : q ∈ frontier (A ∪ B) := by
        rw [hfr_union, hfrB]; exact Or.inr ⟨n, hn1, by simpa [q] using hpn, rfl⟩
      exact (infEDist_le_edist_of_mem hq_fr).trans_lt (edist_to_rung_lt hp0 hn1 le_rfl)
    · rw [infEDist_zero_of_mem (by rw [hfr_union, hfrB]; exact Or.inr hpB)]
      exact ENNReal.ofReal_pos.mpr zero_lt_two
  have hsrad_eq : subsetSemiRadius (A ∪ B) = ENNReal.ofReal 2 := by
    refine le_antisymm (subsetSemiRadius_le_iff.mpr fun p hp ↦ (hlt2 p hp).le)
      (le_of_forall_lt fun r hr ↦ ?_)
    obtain ⟨t, _, hrt, ht2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have ht_lt : t < 2 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mp ht2
    obtain ⟨m, hm1, hmt⟩ := exists_nat_rung_gt ht_lt
    let pm : StripHalfPlane := ⟨euclid2 (10 * (m : ℝ) + 5 / 2) 0, Or.inl rfl⟩
    have hpm_cent : pm ∈ subsetCenter A := by rw [hcentA]; exact ⟨rfl, m, hm1, rfl⟩
    have hpm_ge : ENNReal.ofReal t ≤ infEDist pm (frontier (A ∪ B)) := by
      rw [hfr_union, infEDist_union, le_min_iff, ← subsetRadius_eq_infEDist_of_mem hpm_cent,
        hradA, hfrB]
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith), le_infEDist.mpr fun w ⟨_, _, hwk, hwk1⟩ ↦
        ofReal_le_edist_mid_to_rung ht_lt hm1 hmt hwk hwk1⟩
    exact hrt.trans_le (hpm_ge.trans (infEDist_le_subsetSemiRadius
      (Or.inl (subsetCenter_subset A hpm_cent))))
  have hcent_union : subsetCenter (A ∪ B) = ∅ := by
    rcases (subsetCenter (A ∪ B)).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
    · exact hemp
    · exact False.elim ((hsrad_eq ▸ hlt2 c (subsetCenter_subset _ hc)).ne
        ((subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨c, hc⟩).trans
          (subsetRadius_eq_infEDist_of_mem hc)).symm)
  have hrad_union : subsetRadius (A ∪ B) = ⊤ := subsetRadius_eq_top_of_center_empty hcent_union
  exact ⟨hsep, htrim_eq, hcentA, hradA, hradB, hsrad_eq, hcent_union, hrad_union,
    by rw [hrad_union, hradA, top_le_iff]; exact ENNReal.ofReal_ne_top⟩

/-- The Euclidean metric subspace `(ℝ × {0}) ∪ ⋃_{n ≥ 1} ([10n, 10n + 5] × {2 - 1 / n})` inside
`EuclideanSpace ℝ (Fin 2)`. -/
abbrev StripRungsSpace : Type :=
  {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0 ∨
    ∃ n : ℕ, 1 ≤ n ∧ p 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) ∧ p 1 = 2 - 1 / (n : ℝ)}

/-- Subset `A` of `StripRungsSpace` with `subsetQuasiCenter A = ∅`,
`subsetSemiQuasiRadius A = ENNReal.ofReal 2`, `subsetQuasiRadius A = ⊤`, and
`subsetRadius A = ENNReal.ofReal (5 / 2)`. -/
theorem example_line859_quasiradius_gt_radius :
    let A : Set StripRungsSpace :=
      {p | p.1 1 = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)}
    subsetQuasiCenter A = ∅ ∧ subsetSemiQuasiRadius A = ENNReal.ofReal 2 ∧
      subsetQuasiRadius A = ⊤ ∧ subsetRadius A = ENNReal.ofReal (5 / 2) ∧
      ¬ (subsetQuasiRadius A ≤ subsetRadius A) := by
  intro A
  obtain ⟨_, hradA, _⟩ := strip_axis_center_radius
    (P := fun p ↦ p 1 = 0 ∨
      ∃ n : ℕ, 1 ≤ n ∧ p 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5) ∧ p 1 = 2 - 1 / (n : ℝ))
    (fun _ ↦ Or.inl rfl)
    (fun _ hp ↦ hp.elim Or.inl fun ⟨_, hn1, _, hp1⟩ ↦ Or.inr (hp1 ▸ rung_ge_one hn1))
  have hlt2 : ∀ p ∈ A, infEDist p Aᶜ < ENNReal.ofReal 2 := by
    rintro p ⟨hp0, n, hn1, hpn⟩
    let q : StripRungsSpace :=
      ⟨euclid2 (p.1 0) (2 - 1 / (n : ℝ)), Or.inr ⟨n, hn1, by simpa using hpn, rfl⟩⟩
    have hq_compl : q ∈ Aᶜ := fun ⟨hq0, _⟩ ↦ by
      rw [show q.1 1 = 2 - 1 / (n : ℝ) from rfl] at hq0; linarith [rung_ge_one hn1]
    exact (infEDist_le_edist_of_mem hq_compl).trans_lt (edist_to_rung_lt hp0 hn1 le_rfl)
  have hsq_eq : subsetSemiQuasiRadius A = ENNReal.ofReal 2 := by
    refine le_antisymm (subsetSemiQuasiRadius_le_iff.mpr fun p hp ↦ (hlt2 p hp).le)
      (le_of_forall_lt fun r hr ↦ ?_)
    obtain ⟨t, _, hrt, ht2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have ht_lt : t < 2 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mp ht2
    obtain ⟨m, hm1, hmt⟩ := exists_nat_rung_gt ht_lt
    let pm : StripRungsSpace := ⟨euclid2 (10 * (m : ℝ) + 5 / 2) 0, Or.inl rfl⟩
    have hpm_A : pm ∈ A := ⟨rfl, m, hm1, by simp [pm]; norm_num⟩
    have hpm_ge : ENNReal.ofReal t ≤ infEDist pm Aᶜ := by
      rw [le_infEDist]; intro w hw
      rcases w.2 with hw0 | ⟨_, _, hwk, hwk1⟩
      · have hw_not_m : w.1 0 ∉ Icc (10 * (m : ℝ)) (10 * (m : ℝ) + 5) := fun hwm ↦
          hw ⟨hw0, m, hm1, hwm⟩
        rw [edist_dist]; apply ENNReal.ofReal_le_ofReal
        have h52 : 5 / 2 ≤ |pm.1 0 - w.1 0| := by
          simp only [pm, euclid2_zero]; by_cases hlt : w.1 0 < 10 * (m : ℝ)
          · exact (by linarith : 5 / 2 ≤ 10 * (m : ℝ) + 5 / 2 - w.1 0).trans (le_abs_self _)
          · have hgt : 10 * (m : ℝ) + 5 < w.1 0 := by
              by_contra hle; exact hw_not_m ⟨le_of_not_gt hlt, le_of_not_gt hle⟩
            rw [abs_sub_comm]
            exact (by linarith : 5 / 2 ≤ w.1 0 - (10 * (m : ℝ) + 5 / 2)).trans (le_abs_self _)
        exact (by linarith : t ≤ 5 / 2).trans (h52.trans (abs_sub_coord_le_dist pm.1 w.1 0))
      · exact ofReal_le_edist_mid_to_rung ht_lt hm1 hmt hwk hwk1
    exact hrt.trans_le (hpm_ge.trans (infEDist_compl_le_subsetSemiQuasiRadius hpm_A))
  have hqcent : subsetQuasiCenter A = ∅ := by
    rcases (subsetQuasiCenter A).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
    · exact hemp
    · exact False.elim ((hsq_eq ▸ hlt2 c (subsetQuasiCenter_subset _ hc)).ne
        ((subsetSemiQuasiRadius_eq_subsetQuasiRadius_of_nonempty ⟨c, hc⟩).trans
          (subsetQuasiRadius_eq_infEDist_of_mem hc)).symm)
  have hqrad : subsetQuasiRadius A = ⊤ := subsetQuasiRadius_eq_top_of_center_empty hqcent
  exact ⟨hqcent, hsq_eq, hqrad, hradA,
    by rw [hqrad, hradA, top_le_iff]; exact ENNReal.ofReal_ne_top⟩

/-- In `ℝ`, `Icc 0 1 ⊆ Icc 0 2` are proper subsets with `subsetQuasiCenter (Icc 0 1) = {0.5}` and
`subsetQuasiCenter (Icc 0 2) = {1}`, showing that inclusion does not preserve quasi-centers. -/
theorem example_line908_quasicenter_not_mono :
    Icc (0 : ℝ) 1 ≠ Set.univ ∧ Icc (0 : ℝ) 2 ≠ Set.univ ∧ Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 ∧
      subsetQuasiCenter (Icc (0 : ℝ) 1) = {0.5} ∧ subsetQuasiCenter (Icc (0 : ℝ) 2) = {1} ∧
      ¬ (subsetQuasiCenter (Icc (0 : ℝ) 1) ⊆ subsetQuasiCenter (Icc (0 : ℝ) 2)) := by
  have hp1 : Icc (0 : ℝ) 1 ≠ Set.univ :=
    fun h ↦ by linarith [(show (2 : ℝ) ∈ Icc 0 1 from h.symm ▸ mem_univ 2).2]
  have hp2 : Icc (0 : ℝ) 2 ≠ Set.univ :=
    fun h ↦ by linarith [(show (3 : ℝ) ∈ Icc 0 2 from h.symm ▸ mem_univ 3).2]
  have hqc1 : subsetQuasiCenter (Icc (0 : ℝ) 1) = {0.5} :=
    (subsetQuasiCenter_eq_subsetCenter _).trans example_2_3_real.1
  have hqc2 : subsetQuasiCenter (Icc (0 : ℝ) 2) = {1} := by
    rw [subsetQuasiCenter_eq_subsetCenter, subsetCenter_Icc_real zero_lt_two]; norm_num
  refine ⟨hp1, hp2, Icc_subset_Icc_right (by norm_num), hqc1, hqc2, ?_⟩
  rw [hqc1, hqc2, singleton_subset_singleton]; norm_num

/-- In `ℝ`, the three pairwise separated intervals `Icc 0 1`, `Icc 2 6`, and `Icc 8 12` have union
center `{4, 10}` and union radius `ENNReal.ofReal 2`. -/
theorem example_line1019_three_intervals :
    subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 ∧
      subsetRadius (Icc (2 : ℝ) 6) = ENNReal.ofReal 2 ∧
      subsetRadius (Icc (8 : ℝ) 12) = ENNReal.ofReal 2 ∧
      subsetCenter (Icc (0 : ℝ) 1 ∪ Icc 2 6 ∪ Icc 8 12) = {4, 10} ∧
      subsetRadius (Icc (0 : ℝ) 1 ∪ Icc 2 6 ∪ Icc 8 12) = ENNReal.ofReal 2 := by
  let F : Fin 3 → Set ℝ := ![Icc 0 1, Icc 2 6, Icc 8 12]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), F i) =
      Icc (0 : ℝ) 1 ∪ Icc 2 6 ∪ Icc 8 12 := by ext x; simp [F, Fin.exists_fin_succ, union_assoc]
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ j → Disjoint (closure (F i)) (F j) := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hij ⊢ <;>
      (dsimp [F]; rw [isClosed_Icc.closure_eq, disjoint_left];
        intro x hx1 hx2; linarith [hx1.1, hx1.2, hx2.1, hx2.2])
  have hr0 : subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 := example_2_3_real.2.1
  have hr1 : subsetRadius (Icc (2 : ℝ) 6) = ENNReal.ofReal 2 := by
    rw [subsetRadius_Icc_real (by norm_num : (2 : ℝ) < 6)]; norm_num
  have hr2 : subsetRadius (Icc (8 : ℝ) 12) = ENNReal.ofReal 2 := by
    rw [subsetRadius_Icc_real (by norm_num : (8 : ℝ) < 12)]; norm_num
  have hc1 : subsetCenter (Icc (2 : ℝ) 6) = {4} := by
    rw [subsetCenter_Icc_real (by norm_num : (2 : ℝ) < 6)]; norm_num
  have hc2 : subsetCenter (Icc (8 : ℝ) 12) = {10} := by
    rw [subsetCenter_Icc_real (by norm_num : (8 : ℝ) < 12)]; norm_num
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin 3)), subsetRadius (F i)) = ENNReal.ofReal 2 := by
    refine le_antisymm (iSup₂_le fun i _ ↦ ?_)
      (hr1 ▸ le_biSup (fun i : Fin 3 ↦ subsetRadius (F i)) (Finset.mem_univ 1))
    fin_cases i <;> dsimp [F] <;> [rw [hr0]; rw [hr1]; rw [hr2]]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hM1 : (1 : Fin 3) ∈ {j ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) |
      subsetRadius (F j) = (⨆ i ∈ (Finset.univ : Finset (Fin 3)), subsetRadius (F i)) ∧
        (subsetCenter (F j)).Nonempty} :=
    ⟨Finset.mem_univ 1, by dsimp [F]; rw [hr1, hsup], by dsimp [F]; rw [hc1]; exact ⟨4, rfl⟩⟩
  have hcent_eq := subsetCenter_biUnion_eq_of_isLengthSpace Finset.univ F hsep ⟨1, hM1⟩
  have hrad_eq := subsetRadius_biUnion_eq_of_isLengthSpace Finset.univ F hsep ⟨1, hM1⟩
  rw [hunion, hsup] at hcent_eq hrad_eq
  have hrhs : (⋃ j ∈ {j ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) |
      subsetRadius (F j) = ENNReal.ofReal 2 ∧ (subsetCenter (F j)).Nonempty},
      subsetCenter (F j)) = {4, 10} := by
    have hnot0 := ((ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by norm_num : (0.5 : ℝ) < 2)).ne
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · simp only [mem_iUnion, exists_prop] at hx; obtain ⟨j, ⟨_, hj_rad, _⟩, hj_mem⟩ := hx
      fin_cases j
      · dsimp [F] at hj_rad; exact False.elim (hnot0 (hr0.symm.trans hj_rad))
      · dsimp [F] at hj_mem; rw [hc1, mem_singleton_iff] at hj_mem; exact Or.inl hj_mem
      · dsimp [F] at hj_mem; rw [hc2, mem_singleton_iff] at hj_mem; exact Or.inr hj_mem
    · rintro (rfl | rfl)
      · exact mem_biUnion ⟨Finset.mem_univ (1 : Fin 3), hr1, hc1 ▸ ⟨4, rfl⟩⟩ (hc1 ▸ rfl)
      · exact mem_biUnion ⟨Finset.mem_univ (2 : Fin 3), hr2, hc2 ▸ ⟨10, rfl⟩⟩ (hc2 ▸ rfl)
  rw [hrhs] at hcent_eq; exact ⟨hr0, hr1, hr2, hcent_eq, hrad_eq⟩

private noncomputable def planeHomeo : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun q := !₂[q.1, q.2]
  invFun p := (p 0, p 1)
  left_inv := fun ⟨x, y⟩ ↦ by simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    change Continuous ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun q : ℝ × ℝ ↦ ![q.1, q.2])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous

@[simp] private lemma planeHomeo_zero (q : ℝ × ℝ) : planeHomeo q 0 = q.1 := rfl
@[simp] private lemma planeHomeo_one (q : ℝ × ℝ) : planeHomeo q 1 = q.2 := rfl

private lemma planeHomeo_dist_sq (p q : ℝ × ℝ) :
    dist (planeHomeo p) (planeHomeo q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  have h2 : dist (planeHomeo p) (planeHomeo q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [h2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Centers and radii of `[0, 1] × [0, 1]`, `[0, 1] × [0, 5]`, and `[0, 1] × ([0, 1] ∪ [2, 4])`
directly in `EuclideanSpace ℝ (Fin 2)` with the Euclidean `L²` metric (Section 4, lines 496–502). -/
theorem example_4_6_euclidean :
    let R₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1}
    let R₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 5}
    let R₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 ∪ Icc 2 4}
    subsetCenter R₁ = {!₂[0.5, 0.5]} ∧ subsetRadius R₁ = ENNReal.ofReal 0.5 ∧
      subsetCenter R₂ = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0.5 ∧ p 1 ∈ Icc (0.5 : ℝ) 4.5} ∧
      subsetRadius R₂ = ENNReal.ofReal 0.5 ∧
      subsetCenter R₃ = {!₂[0.5, 0.5]} ∪
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0.5 ∧ p 1 ∈ Icc (2.5 : ℝ) 3.5} ∧
      subsetRadius R₃ = ENNReal.ofReal 0.5 := by
  intro R₁ R₂ R₃
  obtain ⟨hc1, hr1, hc2, hr2, hc3, hr3⟩ := example_4_6_prod
  have hge : ∀ p q : ℝ × ℝ, edist p q ≤ edist (planeHomeo p) (planeHomeo q) := fun p q ↦ by
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Prod.dist_eq]
    have hsq := planeHomeo_dist_sq p q
    exact max_le (by nlinarith [dist_nonneg (x := planeHomeo p) (y := planeHomeo q)])
      (by nlinarith [dist_nonneg (x := planeHomeo p) (y := planeHomeo q)])
  have hfst : ∀ a x b : ℝ, edist (planeHomeo (a, b)) (planeHomeo (x, b)) = edist a x :=
    fun a x b ↦ by
      rw [edist_dist, edist_dist]; congr 1
      have hsq := planeHomeo_dist_sq (a, b) (x, b)
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at hsq
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hsnd : ∀ a b y : ℝ, edist (planeHomeo (a, b)) (planeHomeo (a, y)) = edist b y :=
    fun a b y ↦ by
      rw [edist_dist, edist_dist]; congr 1
      have hsq := planeHomeo_dist_sq (a, b) (a, y)
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at hsq
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have himg : ∀ (SA SB : Set ℝ),
      planeHomeo '' (SA ×ˢ SB) = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ SA ∧ p 1 ∈ SB} :=
    fun SA SB ↦ by
      ext p; constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩; exact ⟨(p 0, p 1), ⟨ha, hb⟩, planeHomeo.right_inv p⟩
  have hR₁ : R₁ = planeHomeo '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (himg _ _).symm
  have hR₂ : R₂ = planeHomeo '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 5) := (himg _ _).symm
  have hR₃ : R₃ = planeHomeo '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∪ Icc 2 4)) := (himg _ _).symm
  have hpt : planeHomeo (0.5, 0.5) = (!₂[0.5, 0.5] : EuclideanSpace ℝ (Fin 2)) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₁, subsetCenter_image_homeomorph_prod planeHomeo hge hfst hsnd, hc1, image_singleton, hpt]
  · rw [hR₁, subsetRadius_image_homeomorph_prod planeHomeo hge hfst hsnd, hr1]
  · rw [hR₂, subsetCenter_image_homeomorph_prod planeHomeo hge hfst hsnd, hc2, himg]; simp
  · rw [hR₂, subsetRadius_image_homeomorph_prod planeHomeo hge hfst hsnd, hr2]
  · rw [hR₃, subsetCenter_image_homeomorph_prod planeHomeo hge hfst hsnd, hc3, image_union,
      image_singleton, hpt, himg]; simp
  · rw [hR₃, subsetRadius_image_homeomorph_prod planeHomeo hge hfst hsnd, hr3]

end Papers.arxiv_2406_15772
