module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.ConvexAlternating

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Join

/-!
# Convex Polygon Boundary, Interior, and Extreme-Point Ordering (Section 3.1)

Half-plane, interior, centroid, and boundary characterizations of strictly convex planar polygons
(`IsCyclicConvexOrder`), polar-angle extreme-point ordering, and realization of any general-position
finite set of size `≥ 3` as a strictly convex polygon on its extreme points.

## Main results

* `Papers.arxiv_2402_13340.IsCyclicConvexOrder.mem_convexHull_iff`: half-plane characterization.
* `Papers.arxiv_2402_13340.IsCyclicConvexOrder.mem_interior_convexHull_iff`: interior
  characterization.
* `Papers.arxiv_2402_13340.IsCyclicConvexOrder.frontier_convexHull_eq`: boundary equals union of
  cyclic edges.
* `Papers.arxiv_2402_13340.isCyclicConvexOrder_of_arg_strictMono`: extreme points ordered by polar
  angle lie in `IsCyclicConvexOrder`.
* `Papers.arxiv_2402_13340.exists_cyclicConvexOrder_of_generalPosition`: general-position convex
  hull realization on extreme points.
-/

public section

namespace Papers.arxiv_2402_13340

private lemma det2_anticomm' (a b : Point) : det2 a b = -det2 b a := by
  simp [det2_apply]; ring

private lemma det2_self' (a : Point) : det2 a a = 0 := by
  simp [det2_apply]; ring

private lemma det2_add_right' (a b c : Point) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2_apply]; ring

private lemma det2_smul_right' (t : ℝ) (a b : Point) : det2 a (t • b) = t * det2 a b := by
  simp [det2_apply]; ring

private lemma det2_cyclic (a b c : Point) :
    det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
  simp [det2_apply]; ring

/-! ### Half-Plane, Interior, and Frontier Characterization of Convex Polygons -/

/-- Half-plane characterization of a strictly convex polygon (`n ≥ 3`):
`x ∈ convexHull ℝ (Set.range p) ↔ ∀ r, 0 ≤ det2 (p (finNext r) - p r) (x - p r)`. -/
theorem IsCyclicConvexOrder.mem_convexHull_iff {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) {x : Point} :
    x ∈ convexHull ℝ (Set.range p) ↔ ∀ r : Fin n, 0 ≤ det2 (p (finNext r) - p r) (x - p r) := by
  constructor
  · intro hx r
    have hconv : Convex ℝ {y : Point | 0 ≤ det2 (p (finNext r) - p r) (y - p r)} := by
      intro a ha b hb u v hu hv huv
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      have hrew : u • a + v • b - p r = u • (a - p r) + v • (b - p r) := by
        ext c; fin_cases c
        · change (u • a + v • b - p r) 0 = (u • (a - p r) + v • (b - p r)) 0
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p r 0) * huv
        · change (u • a + v • b - p r) 1 = (u • (a - p r) + v • (b - p r)) 1
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p r 1) * huv
      rw [hrew, det2_add_right', det2_smul_right', det2_smul_right']
      nlinarith
    exact convexHull_min (fun y hy ↦ by rcases hy with ⟨k, rfl⟩; exact hp.edge_det2_nonneg r k)
      hconv hx
  · intro hall
    -- Fan triangulation from `p 0`: find the largest `k ∈ [1, n - 2]` with `0 ≤ det2 (p k - p 0) (x
    -- - p 0)`.
    let p0 := p ⟨0, by omega⟩
    let S_fan := (Finset.Icc 1 (n - 2)).filter fun k ↦
      if hk : k < n then 0 ≤ det2 (p ⟨k, hk⟩ - p0) (x - p0) else False
    have h1_in : 1 ∈ S_fan := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      simp only [show 1 < n by omega, ↓reduceDIte]
      have hnext0 : finNext (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [finNext_eq, Nat.mod_eq_of_lt (by omega : 1 < n)]
      simpa only [hnext0, p0] using hall ⟨0, by omega⟩
    let k := S_fan.max' ⟨1, h1_in⟩
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S_fan ⟨1, h1_in⟩)
    have hk_bounds := Finset.mem_Icc.mp hk_mem.1
    have hk_lt : k < n := by omega
    have hk1_lt : k + 1 < n := by omega
    have h_left : 0 ≤ det2 (p ⟨k, hk_lt⟩ - p0) (x - p0) := by
      have hk2 := hk_mem.2
      change (if hk : k < n then 0 ≤ det2 (p ⟨k, hk⟩ - p0) (x - p0) else False) at hk2
      simpa only [hk_lt, ↓reduceDIte] using hk2
    have h_right : 0 ≤ det2 (x - p0) (p ⟨k + 1, hk1_lt⟩ - p0) := by
      by_cases hlast : k = n - 2
      · have hnext_last : finNext (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
          ext; simp [finNext_eq, show n - 1 + 1 = n by omega]
        have hlast_ineq := hall ⟨n - 1, by omega⟩
        rw [hnext_last] at hlast_ineq
        have heq : det2 (p ⟨0, by omega⟩ - p ⟨n - 1, by omega⟩) (x - p ⟨n - 1, by omega⟩) =
            det2 (x - p0) (p ⟨k + 1, hk1_lt⟩ - p0) := by
          have hk1_eq : (⟨k + 1, hk1_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hk1_eq]; simp only [p0, det2_apply, PiLp.sub_apply]; ring
        linarith
      · have hnot_in : k + 1 ∉ S_fan := fun h ↦ by
          have := Finset.le_max' S_fan (k + 1) h; omega
        have hneg : ¬ (0 ≤ det2 (p ⟨k + 1, hk1_lt⟩ - p0) (x - p0)) := fun hge ↦
          hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            simpa only [hk1_lt, ↓reduceDIte] using hge⟩)
        have hanti : det2 (x - p0) (p ⟨k + 1, hk1_lt⟩ - p0) =
            - det2 (p ⟨k + 1, hk1_lt⟩ - p0) (x - p0) := det2_anticomm' _ _
        linarith
    have h_edge : 0 ≤ det2 (p ⟨k + 1, hk1_lt⟩ - p ⟨k, hk_lt⟩) (x - p ⟨k, hk_lt⟩) := by
      have hnextk : finNext (⟨k, hk_lt⟩ : Fin n) = ⟨k + 1, hk1_lt⟩ := by
        ext; simp [finNext_eq, Nat.mod_eq_of_lt hk1_lt]
      simpa only [hnextk] using hall ⟨k, hk_lt⟩
    have hD : 0 < det2 (p ⟨k, hk_lt⟩ - p0) (p ⟨k + 1, hk1_lt⟩ - p0) :=
      isCyclicConvexOrder_iff.mp hp ⟨0, by omega⟩ ⟨k, hk_lt⟩ ⟨k + 1, hk1_lt⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega))
    have hx_tri := mem_convexHull_triangle_of_det2 h_edge h_right h_left hD
    exact convexHull_mono (by
      intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> exact Set.mem_range_self _) hx_tri

/-- Interior characterization of a strictly convex polygon (`n ≥ 3`):
`x ∈ interior (convexHull ℝ (Set.range p)) ↔ ∀ r, 0 < det2 (p (finNext r) - p r) (x - p r)`. -/
theorem IsCyclicConvexOrder.mem_interior_convexHull_iff {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) {x : Point} :
    x ∈ interior (convexHull ℝ (Set.range p)) ↔
      ∀ r : Fin n, 0 < det2 (p (finNext r) - p r) (x - p r) := by
  let U : Set Point := {y : Point | ∀ r : Fin n, 0 < det2 (p (finNext r) - p r) (y - p r)}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ r : Fin n, {y : Point | 0 < det2 (p (finNext r) - p r) (y - p r)} := by
      ext y; simp [U]
    rw [hU_eq]
    apply isOpen_iInter_of_finite
    intro r
    have hcont : Continuous (fun y : Point ↦ det2 (p (finNext r) - p r) (y - p r)) := by
      simp only [det2_apply]
      fun_prop
    exact isOpen_lt continuous_const hcont
  have hU_sub : U ⊆ convexHull ℝ (Set.range p) := fun y hy ↦
    (hp.mem_convexHull_iff hn).mpr fun r ↦ (hy r).le
  constructor
  · intro hx r
    have hge := (hp.mem_convexHull_iff hn).mp (interior_subset hx) r
    refine lt_of_le_of_ne hge fun h0 ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let v := p (finNext r) - p r
    have hv_ne : v ≠ 0 := by
      intro h0v
      have hne : finNext r ≠ r := by
        intro h; have hv := congr_arg Fin.val h; simp only [finNext_eq] at hv
        by_cases hl : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : r.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      exact hne (hp.injective hn (sub_eq_zero.mp h0v))
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    -- Move in the outward normal direction `n_out = pt (v 1) (-v 0)` (`det2 v n_out = -‖v‖^2 < 0`).
    let n_out : Point := pt (v 1) (- v 0)
    have hnout_norm : ‖n_out‖ = ‖v‖ := by
      have h1 : ‖n_out‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, n_out]; ring
      nlinarith [norm_nonneg n_out, norm_nonneg v]
    let y : Point := x + (ε / (2 * ‖v‖)) • n_out
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = (ε / (2 * ‖v‖)) • n_out := by simp [y]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnout_norm]
      have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_norm.ne']
      linarith
    have hy_in := (hp.mem_convexHull_iff hn).mp (interior_subset (hball hy_ball)) r
    have hdet_y : det2 v (y - p r) = - (ε / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
      have hsub : y - p r = (x - p r) + (ε / (2 * ‖v‖)) • n_out := by simp [y]; abel
      rw [hsub, det2_add_right', det2_smul_right', ← h0, zero_add]
      have hvn : det2 v n_out = - ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, det2_apply, n_out]; ring
      rw [hvn]; ring
    have hneg : det2 v (y - p r) < 0 := by
      rw [hdet_y]; nlinarith [show 0 < ε / (2 * ‖v‖) by positivity, sq_pos_of_pos hv_norm]
    linarith
  · intro hx
    exact interior_maximal hU_sub hU_open hx

/-- The centroid `(1 / n) • ∑ r, p r` of a strictly convex polygon lies in its interior. -/
theorem IsCyclicConvexOrder.centroid_mem_interior {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) :
    ((1 / (n : ℝ)) • ∑ i : Fin n, p i) ∈ interior (convexHull ℝ (Set.range p)) := by
  rw [hp.mem_interior_convexHull_iff hn]
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Express `det2 (p (finNext r) - p r) (c - p r)` as `(1 / n) * ∑ i, det2 (p (finNext r) - p r) (p
  -- i - p r)`.
  have hdiff : ((1 / (n : ℝ)) • ∑ i : Fin n, p i) - p r =
      (1 / (n : ℝ)) • ∑ i : Fin n, (p i - p r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]
  rw [hdiff, det2_smul_right']
  have hsum_det_aux : ∀ s : Finset (Fin n),
      det2 (p (finNext r) - p r) (∑ i ∈ s, (p i - p r)) =
        ∑ i ∈ s, det2 (p (finNext r) - p r) (p i - p r) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [det2_apply]
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, det2_add_right', ih]
  rw [hsum_det_aux Finset.univ]
  obtain ⟨k, hkr, hkn⟩ : ∃ k : Fin n, k ≠ r ∧ k ≠ finNext r := by
    have hcard : ({r, finNext r} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({r, finNext r} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      simp; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, fun h ↦ hk (by simp [h]), fun h ↦ hk (by simp [h])⟩
  have hpos_k := hp.edge_det2_pos r k hkr hkn
  have hsum_pos : 0 < ∑ i : Fin n, det2 (p (finNext r) - p r) (p i - p r) :=
    Finset.sum_pos' (fun i _ ↦ hp.edge_det2_nonneg r i) ⟨k, Finset.mem_univ k, hpos_k⟩
  exact mul_pos (one_div_pos.mpr hn_pos) hsum_pos

/-- Boundary characterization of a strictly convex polygon (`n ≥ 3`):
`frontier (convexHull ℝ (Set.range p)) = ⋃ r : Fin n, segment ℝ (p r) (p (finNext r))`. -/
theorem IsCyclicConvexOrder.frontier_convexHull_eq {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) :
    frontier (convexHull ℝ (Set.range p)) = ⋃ r : Fin n, segment ℝ (p r) (p (finNext r)) := by
  have hclosed : IsClosed (convexHull ℝ (Set.range p)) :=
    ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [frontier, hclosed.closure_eq]
  ext x
  simp only [Set.mem_sdiff, hp.mem_convexHull_iff hn, hp.mem_interior_convexHull_iff hn,
    Set.mem_iUnion]
  constructor
  · rintro ⟨hall, hnot⟩
    push Not at hnot
    obtain ⟨r, hr_le⟩ := hnot
    have hr0 : det2 (p (finNext r) - p r) (x - p r) = 0 := le_antisymm hr_le (hall r)
    -- Show `x ∈ segment ℝ (p r) (p (finNext r))`!
    -- Since `det2 (p (finNext r) - p r) (x - p r) = 0`, `x - p r = t • (p (finNext r) - p r)`.
    let v := p (finNext r) - p r
    have hv_ne : v ≠ 0 := by
      intro h0v
      have hne : finNext r ≠ r := by
        intro h; have hv := congr_arg Fin.val h; simp only [finNext_eq] at hv
        by_cases hl : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : r.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      exact hne (hp.injective hn (sub_eq_zero.mp h0v))
    have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 > 0 := by
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      rw [EuclideanSpace.norm_sq_eq] at hpos
      simpa [Fin.sum_univ_two, Real.norm_eq_abs] using hpos
    let t := ((x - p r) 0 * v 0 + (x - p r) 1 * v 1) / ((v 0) ^ 2 + (v 1) ^ 2)
    have hx_eq : x = (1 - t) • p r + t • p (finNext r) := by
      ext c; fin_cases c
      · change x 0 = (1 - t) * p r 0 + t * p (finNext r) 0
        dsimp only [t]
        field_simp [hv_sq.ne']
        simp only [v, det2_apply, PiLp.sub_apply] at hr0 ⊢
        linear_combination -((p (finNext r) 1 - p r 1)) * hr0
      · change x 1 = (1 - t) * p r 1 + t * p (finNext r) 1
        dsimp only [t]
        field_simp [hv_sq.ne']
        simp only [v, det2_apply, PiLp.sub_apply] at hr0 ⊢
        linear_combination ((p (finNext r) 0 - p r 0)) * hr0
    -- Bound `0 ≤ t ≤ 1` using the two adjacent edges `r_prev` (ending at `r`) and `finNext r`
    -- (starting at `finNext r`)!
    let r_prev : Fin n := ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hprev_next : finNext r_prev = r := by
      ext; simp only [finNext_eq, r_prev]; have hr := r.isLt
      by_cases h0 : r.val = 0
      · simp [h0, show n - 1 + 1 = n by omega]
      · have hsub : r.val + n - 1 = (r.val - 1) + n := by omega
        have hlt1 : r.val - 1 < n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, show r.val - 1 + 1 = r.val by omega,
          Nat.mod_eq_of_lt hr]
    have hne_prev : finNext r ≠ r_prev := by
      intro h; have hv := congr_arg Fin.val h; simp only [finNext_eq, r_prev] at hv
      have hr := r.isLt
      by_cases h0 : r.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases hl : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hl, show r.val + n - 1 = (r.val - 1) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have : r.val + 1 = n := by omega
          rw [this, Nat.mod_self, show r.val + n - 1 = (r.val - 1) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne_next : finNext r ≠ r := by
      intro h; have hv := congr_arg Fin.val h; simp only [finNext_eq] at hv
      by_cases hl : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : r.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hpos_prev : 0 < det2 (p r - p r_prev) (p (finNext r) - p r_prev) := by
      have := hp.edge_det2_pos r_prev (finNext r) hne_prev (by rw [hprev_next]; exact hne_next)
      rwa [hprev_next] at this
    have hx_sub : x - p r = t • (p (finNext r) - p r) := by
      rw [hx_eq]; ext c; fin_cases c <;> simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply] <;>
        ring
    have ht_nonneg : 0 ≤ t := by
      have h1 := hall r_prev
      rw [hprev_next] at h1
      have h2 : det2 (p r - p r_prev) (x - p r_prev) =
          t * det2 (p r - p r_prev) (p (finNext r) - p r_prev) := by
        have h3 : x - p r_prev = (p r - p r_prev) + t • (p (finNext r) - p r) := by
          rw [← hx_sub]; abel
        have h4 : p (finNext r) - p r_prev = (p r - p r_prev) + (p (finNext r) - p r) := by abel
        rw [h3, det2_add_right', det2_self', zero_add, det2_smul_right', h4, det2_add_right',
          det2_self', zero_add]
      rw [h2] at h1
      nlinarith
    have hne_nn : r ≠ finNext (finNext r) := by
      intro h; have hv := congr_arg Fin.val h; simp only [finNext_eq] at hv
      have hr := r.isLt
      by_cases hl1 : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl1] at hv
        by_cases hl2 : r.val + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt hl2] at hv; omega
        · have : r.val + 1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      · have : r.val + 1 = n := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hpos_next : 0 < det2 (p (finNext (finNext r)) - p (finNext r)) (p r - p (finNext r)) :=
      hp.edge_det2_pos (finNext r) r (Ne.symm hne_next) hne_nn
    have ht_le_one : t ≤ 1 := by
      have h1 := hall (finNext r)
      have h2 : x - p (finNext r) = (1 - t) • (p r - p (finNext r)) := by
        rw [hx_eq]; ext c; fin_cases c <;> simp [PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply] <;>
          ring
      rw [h2, det2_smul_right'] at h1
      nlinarith
    exact ⟨r, 1 - t, t, by linarith, ht_nonneg, by ring, hx_eq.symm⟩
  · rintro ⟨r, a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · intro s
      have hrew : a • p r + b • p (finNext r) - p s =
          a • (p r - p s) + b • (p (finNext r) - p s) := by
        ext c; fin_cases c
        · change (a • p r + b • p (finNext r) - p s) 0 =
              (a • (p r - p s) + b • (p (finNext r) - p s)) 0
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p s 0) * hab
        · change (a • p r + b • p (finNext r) - p s) 1 =
              (a • (p r - p s) + b • (p (finNext r) - p s)) 1
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p s 1) * hab
      rw [hrew, det2_add_right', det2_smul_right', det2_smul_right']
      nlinarith [hp.edge_det2_nonneg s r, hp.edge_det2_nonneg s (finNext r)]
    · intro hpos
      have h0 : det2 (p (finNext r) - p r) (a • p r + b • p (finNext r) - p r) = 0 := by
        have hrew : a • p r + b • p (finNext r) - p r = b • (p (finNext r) - p r) := by
          ext c; fin_cases c
          · change (a • p r + b • p (finNext r) - p r) 0 = (b • (p (finNext r) - p r)) 0
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (p r 0) * hab
          · change (a • p r + b • p (finNext r) - p r) 1 = (b • (p (finNext r) - p r)) 1
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (p r 1) * hab
        rw [hrew, det2_smul_right', det2_self', mul_zero]
      linarith [hpos r]

/-! ### Extreme Points Ordered by Polar Angle → `IsCyclicConvexOrder` -/

/-- Any sequence of points `v : Fin m → Point` ordered by strictly increasing polar angle around
`O` such that no `v i` lies in `convexHull ℝ (insert O (Finset.univ.erase i).image v)` is in
`IsCyclicConvexOrder`. -/
theorem isCyclicConvexOrder_of_arg_strictMono {m : ℕ} {O : Point} {v : Fin m → Point}
    (hne : ∀ i, v i ≠ O)
    (harg : StrictMono fun i ↦ (toComplex (v i - O)).arg)
    (hext : ∀ i : Fin m,
      v i ∉ convexHull ℝ (insert O ((Finset.univ.erase i).image v : Set Point))) :
    IsCyclicConvexOrder v := by
  -- Helper: if `det2 (v x - O) (v y - O) > 0`, `det2 (v y - O) (v z - O) > 0`, and
  -- `det2 (v x - O) (v z - O) > 0`, then `det2 (v y - v x) (v z - v x) > 0`!
  have hcone : ∀ x y z : Fin m, x ≠ y → z ≠ y →
      0 < det2 (v x - O) (v y - O) →
      0 < det2 (v y - O) (v z - O) →
      0 < det2 (v x - O) (v z - O) →
      0 < det2 (v y - v x) (v z - v x) := by
    intro x y z hxy hzy h1 h2 hD
    by_contra hle
    push Not at hle
    let D := det2 (v x - O) (v z - O)
    let α := det2 (v y - O) (v z - O) / D
    let β := det2 (v x - O) (v y - O) / D
    have hα : 0 < α := div_pos h2 hD
    have hβ : 0 < β := div_pos h1 hD
    have hsum_num : det2 (v y - O) (v z - O) + det2 (v x - O) (v y - O) - D =
        det2 (v y - v x) (v z - v x) := by
      simp only [D, det2_apply, PiLp.sub_apply]; ring
    have hαβ_le : α + β ≤ 1 := by
      dsimp only [α, β]
      rw [← add_div, div_le_one hD]; linarith
    have hvy_eq : v y = (1 - α - β) • O + α • v x + β • v z := by
      ext c; fin_cases c
      · change v y 0 = (1 - α - β) * O 0 + α * v x 0 + β * v z 0
        dsimp only [α, β, D]; field_simp [hD.ne']
        simp only [det2_apply, PiLp.sub_apply]; ring
      · change v y 1 = (1 - α - β) * O 1 + α * v x 1 + β * v z 1
        dsimp only [α, β, D]; field_simp [hD.ne']
        simp only [det2_apply, PiLp.sub_apply]; ring
    have hmem_tri : v y ∈ convexHull ℝ ({O, v x, v z} : Set Point) := by
      have hO : O ∈ convexHull ℝ ({O, v x, v z} : Set Point) := subset_convexHull ℝ _ (by simp)
      have hvx : v x ∈ convexHull ℝ ({O, v x, v z} : Set Point) := subset_convexHull ℝ _ (by simp)
      have hvz : v z ∈ convexHull ℝ ({O, v x, v z} : Set Point) := subset_convexHull ℝ _ (by simp)
      let q := (α / (α + β)) • v x + (β / (α + β)) • v z
      have hq : q ∈ convexHull ℝ ({O, v x, v z} : Set Point) :=
        (convex_convexHull ℝ _) hvx hvz (div_nonneg hα.le (by linarith))
          (div_nonneg hβ.le (by linarith)) (by rw [← add_div, div_self (by linarith)])
      have hcomb : (1 - α - β) • O + α • v x + β • v z = (1 - α - β) • O + (α + β) • q := by
        simp only [q, smul_add, smul_smul, add_assoc]
        rw [mul_div_cancel₀ _ (by linarith : α + β ≠ 0),
          mul_div_cancel₀ _ (by linarith : α + β ≠ 0)]
      rw [hvy_eq, hcomb]
      exact (convex_convexHull ℝ _) hO hq (by linarith) (by linarith) (by ring)
    apply hext y
    refine convexHull_mono (fun p hp ↦ ?_) hmem_tri
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩, rfl⟩))
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨z, Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ _⟩, rfl⟩))
  -- Now verify `0 < det2 (v j - v i) (v k - v i)` for all `i < j < k`!
  rw [isCyclicConvexOrder_iff]
  intro i j k hij hjk
  have hik : i < k := lt_trans hij hjk
  have hnorm_pos : ∀ r : Fin m, 0 < ‖toComplex (v r - O)‖ := fun r ↦
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr (hne r)))
  set θ₁ := (toComplex (v i - O)).arg
  set θ₂ := (toComplex (v j - O)).arg
  set θ₃ := (toComplex (v k - O)).arg
  have hθ₁₂ : θ₁ < θ₂ := harg hij
  have hθ₂₃ : θ₂ < θ₃ := harg hjk
  have hlo₁ : -Real.pi < θ₁ := Complex.neg_pi_lt_arg _
  have hhi₃ : θ₃ ≤ Real.pi := Complex.arg_le_pi _
  have hdet_sum : det2 (v j - v i) (v k - v i) =
      det2 (v i - O) (v j - O) + det2 (v j - O) (v k - O) + det2 (v k - O) (v i - O) := by
    simp [det2_apply]; ring
  have hsin_pos : ∀ {a b : Fin m},
      0 < (toComplex (v b - O)).arg - (toComplex (v a - O)).arg →
      (toComplex (v b - O)).arg - (toComplex (v a - O)).arg < Real.pi →
      0 < det2 (v a - O) (v b - O) := fun h1 h2 ↦ by
    rw [det2_eq_norm_mul_sin_sub_arg]
    exact mul_pos (mul_pos (hnorm_pos _) (hnorm_pos _)) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hsin_wrap : ∀ {a b : Fin m},
      Real.pi < (toComplex (v a - O)).arg - (toComplex (v b - O)).arg →
      (toComplex (v a - O)).arg - (toComplex (v b - O)).arg < 2 * Real.pi →
      0 < det2 (v a - O) (v b - O) := by
    intro a b h1 h2
    rw [det2_eq_norm_mul_sin_sub_arg]
    have hpos_s : 0 < Real.sin ((toComplex (v b - O)).arg - (toComplex (v a - O)).arg) := by
      have hrew : (toComplex (v b - O)).arg - (toComplex (v a - O)).arg =
          ((toComplex (v b - O)).arg - (toComplex (v a - O)).arg + 2 * Real.pi) - 2 * Real.pi := by
        ring
      rw [hrew, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_pos (mul_pos (hnorm_pos _) (hnorm_pos _)) hpos_s
  rcases lt_trichotomy (θ₃ - θ₁) Real.pi with h13_lt | h13_eq | h13_gt
  · exact hcone i j k hij.ne hjk.ne'
      (hsin_pos (by linarith) (by linarith))
      (hsin_pos (by linarith) (by linarith))
      (hsin_pos (by linarith) h13_lt)
  · have h31 : det2 (v k - O) (v i - O) = 0 := by
      rw [det2_eq_norm_mul_sin_sub_arg, show θ₁ - θ₃ = -Real.pi by linarith,
        Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
    have h12 := hsin_pos (a := i) (b := j) (by linarith) (by linarith)
    have h23 := hsin_pos (a := j) (b := k) (by linarith) (by linarith)
    linarith
  · have h31 : 0 < det2 (v k - O) (v i - O) := hsin_wrap h13_gt (by linarith)
    rcases lt_trichotomy (θ₂ - θ₁) Real.pi with h12_lt | h12_eq | h12_gt
    · rcases lt_trichotomy (θ₃ - θ₂) Real.pi with h23_lt | h23_eq | h23_gt
      · have h12 := hsin_pos (a := i) (b := j) (by linarith) h12_lt
        have h23 := hsin_pos (a := j) (b := k) (by linarith) h23_lt
        linarith
      · have h23 : det2 (v j - O) (v k - O) = 0 := by
          rw [det2_eq_norm_mul_sin_sub_arg, h23_eq, Real.sin_pi, mul_zero]
        have h12 := hsin_pos (a := i) (b := j) (by linarith) h12_lt
        linarith
      · have hpos := hcone k i j hik.ne' hij.ne' h31
          (hsin_pos (a := i) (b := j) (by linarith) h12_lt)
          (hsin_wrap h23_gt (by linarith))
        have heq : det2 (v i - v k) (v j - v k) = det2 (v j - v i) (v k - v i) := by
          rw [det2_cyclic]
        linarith
    · have h12 : det2 (v i - O) (v j - O) = 0 := by
        rw [det2_eq_norm_mul_sin_sub_arg, h12_eq, Real.sin_pi, mul_zero]
      have h23 := hsin_pos (a := j) (b := k) (by linarith) (by linarith)
      linarith
    · have hpos := hcone j k i hjk.ne hik.ne
        (hsin_pos (a := j) (b := k) (by linarith) (by linarith)) h31
        (hsin_wrap h12_gt (by linarith))
      have heq : det2 (v k - v j) (v i - v j) = det2 (v j - v i) (v k - v i) := by
        rw [← det2_cyclic]
      linarith

/-! ### Realizing Convex Hulls in General Position as Strictly Convex Polygons -/

/-- For any finite planar point set `I` of size `≥ 3` in general position (`InGeneralPosition I`),
there exists `m ≥ 3` and `v : Fin m → Point` in `IsCyclicConvexOrder` whose vertices are the exact
extreme points of `I` (in particular `v r ∈ I` and `v r ∉ convexHull ℝ (I.erase (v r))`) and whose
convex hull equals `convexHull ℝ (I : Set Point)`. -/
theorem exists_cyclicConvexOrder_of_generalPosition {I : Finset Point}
    (hcard : 3 ≤ I.card) (hgp : InGeneralPosition I) :
    ∃ (m : ℕ) (_ : 3 ≤ m) (v : Fin m → Point),
      IsCyclicConvexOrder v ∧
      (∀ r, v r ∈ I) ∧
      (∀ r, v r ∉ convexHull ℝ ((I.erase (v r) : Finset Point) : Set Point)) ∧
      convexHull ℝ (I : Set Point) = convexHull ℝ (Set.range v) := by
  classical
  -- Step 1: Take a minimum-cardinality subset `E ⊆ I` with `convexHull ℝ E = convexHull ℝ I`.
  let P_sub (F : Finset Point) : Prop :=
    F ⊆ I ∧ convexHull ℝ (F : Set Point) = convexHull ℝ (I : Set Point)
  have hex_P : ∃ k : ℕ, ∃ F : Finset Point, P_sub F ∧ F.card = k :=
    ⟨I.card, I, ⟨Finset.Subset.refl _, rfl⟩, rfl⟩
  let m := Nat.find hex_P
  obtain ⟨E, ⟨hEI, hE_hull⟩, hE_card⟩ := Nat.find_spec hex_P
  have hE_min : ∀ F : Finset Point, P_sub F → m ≤ F.card := fun F hF ↦
    Nat.find_min' hex_P ⟨F, hF, rfl⟩
  -- Every `x ∈ E` satisfies `x ∉ convexHull ℝ (E.erase x)`.
  have hE_ext_self : ∀ x ∈ E, x ∉ convexHull ℝ ((E.erase x : Finset Point) : Set Point) := by
    intro x hxE hx_in
    have hsub_hull : convexHull ℝ ((E.erase x : Finset Point) : Set Point) =
        convexHull ℝ (I : Set Point) := by
      rw [← hE_hull]
      apply le_antisymm
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset x E))
      · refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
        by_cases hyx : y = x
        · exact hyx ▸ hx_in
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have hle := hE_min (E.erase x) ⟨(Finset.erase_subset x E).trans hEI, hsub_hull⟩
    have hcard_e : (E.erase x).card = m - 1 := by rw [Finset.card_erase_of_mem hxE, hE_card]
    have hm_pos : 1 ≤ m := by dsimp only [m]; rw [← hE_card]; exact Finset.card_pos.mpr ⟨x, hxE⟩
    omega
  -- Strengthen to `∀ x ∈ E, x ∉ convexHull ℝ (I.erase x)`.
  have hE_ext_I : ∀ x ∈ E, x ∉ convexHull ℝ ((I.erase x : Finset Point) : Set Point) := by
    intro x hxE hxI
    rw [convexHull_eq] at hxI
    rcases hxI with ⟨ι, t, w, z, hw0, hw1, hz, hx_cm⟩
    have hdecomp : ∀ i ∈ t, ∃ (lam : ℝ) (u : Point),
        0 ≤ lam ∧ lam < 1 ∧ u ∈ convexHull ℝ ((E.erase x : Finset Point) : Set Point) ∧
        z i = lam • x + (1 - lam) • u := by
      intro i hi
      have hzi_ne : z i ≠ x := (Finset.mem_erase.mp (Finset.mem_coe.mp (hz i hi))).1
      have hzi_in : z i ∈ convexHull ℝ (E : Set Point) := by
        rw [hE_hull]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp
          (Finset.mem_coe.mp (hz i hi))).2)
      rw [Finset.convexHull_eq] at hzi_in
      rcases hzi_in with ⟨c, hc0, hc1, hcz⟩
      have hcx_lt : c x < 1 := by
        have hcx_le : c x ≤ 1 := by
          rw [← hc1]
          exact Finset.single_le_sum (fun y hy ↦ hc0 y hy) hxE
        refine lt_of_le_of_ne hcx_le fun h1 ↦ hzi_ne ?_
        have hzero : ∀ y ∈ E.erase x, c y = 0 := fun y hy ↦ by
          have hsum := Finset.add_sum_erase E c hxE
          have hnn : 0 ≤ ∑ y ∈ E.erase x, c y :=
            Finset.sum_nonneg fun a ha ↦ hc0 a (Finset.mem_of_mem_erase ha)
          have hrest0 : ∑ y ∈ E.erase x, c y = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
            hc0 a (Finset.mem_of_mem_erase ha)).mp hrest0 y hy
        rw [← hcz, Finset.centerMass, hc1, inv_one, one_smul, ← Finset.add_sum_erase _ _ hxE, h1,
          id_eq, one_smul, Finset.sum_eq_zero (fun y hy ↦ by rw [hzero y hy, zero_smul]), add_zero]
      have hrem_pos : 0 < 1 - c x := by linarith
      have hrem_sum : ∑ y ∈ E.erase x, c y = 1 - c x := by
        have := Finset.add_sum_erase E c hxE; linarith
      let u := (E.erase x).centerMass c id
      have hu_mem : u ∈ convexHull ℝ ((E.erase x : Finset Point) : Set Point) := by
        rw [Finset.convexHull_eq]
        refine ⟨fun y ↦ c y / (1 - c x), fun y hy ↦ div_nonneg (hc0 y (Finset.mem_of_mem_erase hy))
          hrem_pos.le, ?_, ?_⟩
        · rw [← Finset.sum_div, hrem_sum, div_self hrem_pos.ne']
        · simp only [u, Finset.centerMass, hrem_sum, id_eq]
          rw [← Finset.sum_div, hrem_sum, div_self hrem_pos.ne', inv_one, one_smul]
          simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      refine ⟨c x, u, hc0 x hxE, hcx_lt, hu_mem, ?_⟩
      rw [← hcz, Finset.centerMass, hc1, inv_one, one_smul, ← Finset.add_sum_erase _ _ hxE]
      congr 1
      simp only [u, Finset.centerMass, hrem_sum, id_eq, smul_smul,
        mul_inv_cancel₀ hrem_pos.ne', one_smul]
    choose lam u hlam0 hlam1 hu hzeq using fun i : {i // i ∈ t} ↦ hdecomp i.1 i.2
    let lam' (i : ι) : ℝ := if hi : i ∈ t then lam ⟨i, hi⟩ else 0
    let u' (i : ι) : Point := if hi : i ∈ t then u ⟨i, hi⟩ else 0
    have hL_lt : ∑ i ∈ t, w i * lam' i < 1 := by
      have h1 : ∑ i ∈ t, w i * lam' i < ∑ i ∈ t, w i := by
        have ht_ne : t.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hw1; simp at hw1
        have hex_pos : ∃ i ∈ t, 0 < w i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i ∈ t, w i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw0 i hi)
          linarith
        obtain ⟨i₀, hi₀t, hi₀p⟩ := hex_pos
        exact Finset.sum_lt_sum (fun i hi ↦ by
            simp only [lam', hi, ↓reduceDIte]
            nlinarith [hw0 i hi, hlam1 ⟨i, hi⟩])
          ⟨i₀, hi₀t, by simp only [lam', hi₀t, ↓reduceDIte]; nlinarith [hlam1 ⟨i₀, hi₀t⟩]⟩
      linarith
    have hD_pos : 0 < 1 - ∑ i ∈ t, w i * lam' i := by linarith
    have hsum_w : ∑ i ∈ t, w i * (1 - lam' i) = 1 - ∑ i ∈ t, w i * lam' i := by
      simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hw1]
    have hx_comb : x = ∑ i ∈ t, (w i * (1 - lam' i) / (1 - ∑ j ∈ t, w j * lam' j)) • u' i := by
      have hraw : x = (∑ i ∈ t, w i * lam' i) • x + ∑ i ∈ t, (w i * (1 - lam' i)) • u' i := by
        conv_lhs => rw [← hx_cm]
        rw [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_smul,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [lam', u', hi, ↓reduceDIte]
        rw [hzeq ⟨i, hi⟩, smul_add, smul_smul, smul_smul]
      have hsub_x : (1 - ∑ i ∈ t, w i * lam' i) • x = ∑ i ∈ t, (w i * (1 - lam' i)) • u' i := by
        rw [sub_smul, one_smul]
        have := congr_arg (· - (∑ i ∈ t, w i * lam' i) • x) hraw
        simpa [add_sub_cancel_left] using this
      have hinv := congr_arg ((1 - ∑ i ∈ t, w i * lam' i)⁻¹ • ·) hsub_x
      rw [smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul, Finset.smul_sum] at hinv
      rw [hinv]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, div_eq_inv_mul]
    apply hE_ext_self x hxE
    suffices hmem : ∑ i ∈ t,
        (w i * (1 - lam' i) / (1 - ∑ j ∈ t, w j * lam' j)) • u' i ∈
        convexHull ℝ ((E.erase x : Finset Point) : Set Point) by
      rwa [← hx_comb] at hmem
    exact (convex_convexHull ℝ _).sum_mem
      (fun i hi ↦ div_nonneg (mul_nonneg (hw0 i hi) (by
        simp only [lam', hi, ↓reduceDIte]; linarith [hlam1 ⟨i, hi⟩])) hD_pos.le)
      (by rw [← Finset.sum_div, hsum_w, div_self hD_pos.ne'])
      (fun i hi ↦ by simp only [u', hi, ↓reduceDIte]; exact hu ⟨i, hi⟩)
  -- Step 2: `3 ≤ m` (otherwise `E` has `≤ 2` points, so `I ⊆ convexHull ℝ E` is collinear,
  -- contradicting `hgp`).
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hE_le2 : E.card ≤ 2 := by omega
    have hcol_E : Collinear ℝ (E : Set Point) := by
      rcases Nat.le_succ_iff.mp hE_le2 with hle1 | h2
      · rw [collinear_iff_exists_forall_eq_smul_vadd]
        by_cases he : E = ∅
        · exact ⟨0, 0, fun p hp ↦ by simp [he] at hp⟩
        · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
          refine ⟨p₀, 0, fun p hp ↦ ⟨0, ?_⟩⟩
          have : p = p₀ := Finset.card_le_one.mp hle1 p (Finset.mem_coe.mp hp) p₀ hp₀
          simp [this]
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        simpa using collinear_pair ℝ a b
    have hcol_I : Collinear ℝ (I : Set Point) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol_E ⊢
      rcases hcol_E with ⟨p₀, v, hv⟩
      refine ⟨p₀, v, fun p hp ↦ ?_⟩
      have hp_conv : p ∈ convexHull ℝ (E : Set Point) := by
        rw [hE_hull]; exact subset_convexHull ℝ _ hp
      have hline_conv : Convex ℝ {q : Point | ∃ r : ℝ, q = r • v +ᵥ p₀} := by
        rintro a ⟨ra, rfl⟩ b ⟨rb, rfl⟩ u w _ _ huw
        refine ⟨u * ra + w * rb, ?_⟩
        simp only [vadd_eq_add, smul_add, smul_smul]
        ext c; fin_cases c
        · change (u * ra) * v 0 + u * p₀ 0 + ((w * rb) * v 0 + w * p₀ 0) =
              (u * ra + w * rb) * v 0 + p₀ 0
          linear_combination (p₀ 0) * huw
        · change (u * ra) * v 1 + u * p₀ 1 + ((w * rb) * v 1 + w * p₀ 1) =
              (u * ra + w * rb) * v 1 + p₀ 1
          linear_combination (p₀ 1) * huw
      exact convexHull_min (fun q hq ↦ hv q hq) hline_conv hp_conv
    obtain ⟨T, hTI, hT3⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hcol_T : Collinear ℝ ({a, b, c} : Set Point) := by
      have hsub : ({a, b, c} : Set Point) ⊆ (I : Set Point) := by
        simpa using Finset.coe_subset.mpr hTI
      exact hcol_I.subset hsub
    exact inGeneralPosition_iff.mp hgp a (hTI (by simp)) b (hTI (by simp)) c (hTI (by simp))
      hab hac hbc hcol_T
  -- Step 3: Pick centroid `O` of `E`, prove distinct angles around `O`, and sort `E` by
  -- `Complex.arg`!
  let O : Point := (1 / (m : ℝ)) • ∑ x ∈ E, x
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hO_decomp : ∀ x ∈ E, O = (1 / (m : ℝ)) • x + ((m - 1 : ℝ) / (m : ℝ)) •
      ((E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id) := by
    intro x hxE
    have hcard_e : ((E.erase x).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hxE, hE_card, Nat.cast_sub (by omega), Nat.cast_one]
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
      linarith
    simp only [O, Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, id_eq, hcard_e,
      one_smul]
    rw [← Finset.add_sum_erase _ _ hxE, smul_add, smul_smul,
      show ((m - 1 : ℝ) / (m : ℝ)) * ((m : ℝ) - 1)⁻¹ = 1 / (m : ℝ) by
        field_simp [hm_pos.ne', hm1_pos.ne']]
  have hO_notMem : ∀ x ∈ E, x ≠ O := by
    intro x hxE hxO
    apply hE_ext_self x hxE
    have hO_eq := hO_decomp x hxE
    have hx_eq : x = (E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id := by
      have h1 : (1 - 1 / (m : ℝ)) • x = ((m - 1 : ℝ) / (m : ℝ)) •
          ((E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id) := by
        rw [sub_smul, one_smul]
        calc x - (1 / (m : ℝ)) • x = O - (1 / (m : ℝ)) • x := by rw [hxO]
          _ = ((m - 1 : ℝ) / (m : ℝ)) • ((E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id) := by
              rw [hO_eq]; abel
      have hcoef : (1 - 1 / (m : ℝ)) = ((m - 1 : ℝ) / (m : ℝ)) := by field_simp [hm_pos.ne']
      rw [hcoef] at h1
      have hpos : (0 : ℝ) < ((m - 1 : ℝ) / (m : ℝ)) := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
        exact div_pos (by linarith) hm_pos
      exact smul_right_injective Point hpos.ne' h1
    have hcm_mem : (E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id ∈
        convexHull ℝ ((E.erase x : Finset Point) : Set Point) := by
      have hm1_pos : (0 : ℝ) < ((E.erase x).card : ℝ) := by
        rw [Finset.card_erase_of_mem hxE, hE_card]; exact_mod_cast (by omega : 0 < m - 1)
      exact Finset.centerMass_mem_convexHull (E.erase x) (fun _ _ ↦ zero_le_one)
        (by simpa using hm1_pos) (fun y hy ↦ Finset.mem_coe.mpr hy)
    rwa [← hx_eq] at hcm_mem
  -- No `x ∈ E` lies in `convexHull ℝ (insert O (E.erase x))`.
  have hE_ext_O : ∀ x ∈ E,
    x ∉ convexHull ℝ (insert O ((E.erase x : Finset Point) : Set Point)) := by
    intro x hxE hx_in
    have hO_eq := hO_decomp x hxE
    let cE := (E.erase x).centerMass (fun _ ↦ (1 : ℝ)) id
    have hcE_mem : cE ∈ convexHull ℝ ((E.erase x : Finset Point) : Set Point) := by
      have hm1_pos : (0 : ℝ) < ((E.erase x).card : ℝ) := by
        rw [Finset.card_erase_of_mem hxE, hE_card]; exact_mod_cast (by omega : 0 < m - 1)
      exact Finset.centerMass_mem_convexHull (E.erase x) (fun _ _ ↦ zero_le_one)
        (by simpa using hm1_pos) (fun y hy ↦ Finset.mem_coe.mpr hy)
    rw [TauCeti.mem_convexHull_insert] at hx_in
    rcases hx_in with hEqO | ⟨z, hz, a, b, ha, hb, hab, hx_eq⟩
    · exact hO_notMem x hxE hEqO
    · have hD_pos : 0 < 1 - a / (m : ℝ) := by
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
        have ha1 : a ≤ 1 := by linarith
        have : a / (m : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        linarith
      have hx_sub : (1 - a / (m : ℝ)) • x = (a * ((m - 1 : ℝ) / (m : ℝ))) • cE + b • z := by
        have h1 : x = (a / (m : ℝ)) • x + (a * ((m - 1 : ℝ) / (m : ℝ))) • cE + b • z := by
          calc x = a • O + b • z := hx_eq.symm
            _ = a • ((1 / (m : ℝ)) • x + ((m - 1 : ℝ) / (m : ℝ)) • cE) + b • z := by rw [hO_eq]
            _ = (a / (m : ℝ)) • x + (a * ((m - 1 : ℝ) / (m : ℝ))) • cE + b • z := by
                rw [smul_add, smul_smul, smul_smul, mul_one_div]
        rw [sub_smul, one_smul]
        calc x - (a / (m : ℝ)) • x =
              ((a / (m : ℝ)) • x + (a * ((m - 1 : ℝ) / (m : ℝ))) • cE + b • z) -
                (a / (m : ℝ)) • x := by rw [← h1]
          _ = (a * ((m - 1 : ℝ) / (m : ℝ))) • cE + b • z := by abel
      have hD_sum : a * ((m - 1 : ℝ) / (m : ℝ)) + b = 1 - a / (m : ℝ) := by
        field_simp [hm_pos.ne']; linear_combination (m : ℝ) * hab
      have hx_fin : x = (a * ((m - 1 : ℝ) / (m : ℝ)) / (1 - a / (m : ℝ))) • cE +
          (b / (1 - a / (m : ℝ))) • z := by
        have hinv := congr_arg ((1 - a / (m : ℝ))⁻¹ • ·) hx_sub
        rw [smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul, smul_add, smul_smul, smul_smul] at hinv
        simpa only [div_eq_inv_mul] using hinv
      have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
        linarith
      have ha_coef : 0 ≤ a * ((m - 1 : ℝ) / (m : ℝ)) / (1 - a / (m : ℝ)) :=
        div_nonneg (mul_nonneg ha (div_nonneg hm1_nonneg hm_pos.le)) hD_pos.le
      apply hE_ext_self x hxE
      suffices hmem : (a * ((m - 1 : ℝ) / (m : ℝ)) / (1 - a / (m : ℝ))) • cE +
          (b / (1 - a / (m : ℝ))) • z ∈
          convexHull ℝ ((E.erase x : Finset Point) : Set Point) by
        rwa [← hx_fin] at hmem
      exact (convex_convexHull ℝ _) hcE_mem hz ha_coef (div_nonneg hb hD_pos.le)
        (by rw [← add_div, hD_sum, div_self hD_pos.ne'])
  -- Polar angle `θ(x) = (toComplex (x - O)).arg` is injective on `E`!
  have harg_inj : Set.InjOn (fun x : Point ↦ (toComplex (x - O)).arg) (E : Set Point) := by
    intro x hxE y hyE harg_eq
    dsimp only at harg_eq
    by_contra hxy
    have hnx : 0 < ‖toComplex (x - O)‖ :=
      norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr (hO_notMem x hxE)))
    have hny : 0 < ‖toComplex (y - O)‖ :=
      norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr (hO_notMem y hyE)))
    have hdir : (1 / ‖toComplex (x - O)‖) • (x - O) = (1 / ‖toComplex (y - O)‖) • (y - O) := by
      ext c; fin_cases c
      · change (1 / ‖toComplex (x - O)‖) * (x - O) 0 = (1 / ‖toComplex (y - O)‖) * (y - O) 0
        have hx0 : (x - O) 0 = ‖toComplex (x - O)‖ * Real.cos (toComplex (x - O)).arg := by
          rw [← toComplex_re, Complex.norm_mul_cos_arg]
        have hy0 : (y - O) 0 = ‖toComplex (y - O)‖ * Real.cos (toComplex (y - O)).arg := by
          rw [← toComplex_re, Complex.norm_mul_cos_arg]
        rw [hx0, hy0, harg_eq]; field_simp [hnx.ne', hny.ne']
      · change (1 / ‖toComplex (x - O)‖) * (x - O) 1 = (1 / ‖toComplex (y - O)‖) * (y - O) 1
        have hx1 : (x - O) 1 = ‖toComplex (x - O)‖ * Real.sin (toComplex (x - O)).arg := by
          rw [← toComplex_im, Complex.norm_mul_sin_arg]
        have hy1 : (y - O) 1 = ‖toComplex (y - O)‖ * Real.sin (toComplex (y - O)).arg := by
          rw [← toComplex_im, Complex.norm_mul_sin_arg]
        rw [hx1, hy1, harg_eq]; field_simp [hnx.ne', hny.ne']
    rcases le_total ‖toComplex (x - O)‖ ‖toComplex (y - O)‖ with hle | hle
    · let t := ‖toComplex (x - O)‖ / ‖toComplex (y - O)‖
      have ht0 : 0 ≤ t := div_nonneg hnx.le hny.le
      have ht1 : t ≤ 1 := (div_le_one hny).mpr hle
      have hx_seg : x = (1 - t) • O + t • y := by
        have h1 := congr_arg (‖toComplex (x - O)‖ • ·) hdir
        rw [smul_smul, smul_smul, mul_one_div_cancel hnx.ne', one_smul, mul_one_div] at h1
        have : x = O + t • (y - O) := by rw [← h1]; abel
        rw [this, smul_sub, sub_smul, one_smul]; abel
      apply hE_ext_O x hxE
      suffices hmem : (1 - t) • O + t • y ∈
          convexHull ℝ (insert O ((E.erase x : Finset Point) : Set Point)) by
        rwa [← hx_seg] at hmem
      exact (convex_convexHull ℝ _) (a := 1 - t) (b := t)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨Ne.symm hxy, hyE⟩)))) (by linarith) ht0 (by ring)
    · let t := ‖toComplex (y - O)‖ / ‖toComplex (x - O)‖
      have ht0 : 0 ≤ t := div_nonneg hny.le hnx.le
      have ht1 : t ≤ 1 := (div_le_one hnx).mpr hle
      have hy_seg : y = (1 - t) • O + t • x := by
        have h1 := congr_arg (‖toComplex (y - O)‖ • ·) hdir.symm
        rw [smul_smul, smul_smul, mul_one_div_cancel hny.ne', one_smul, mul_one_div] at h1
        have : y = O + t • (x - O) := by rw [← h1]; abel
        rw [this, smul_sub, sub_smul, one_smul]; abel
      apply hE_ext_O y hyE
      suffices hmem : (1 - t) • O + t • x ∈
          convexHull ℝ (insert O ((E.erase y : Finset Point) : Set Point)) by
        rwa [← hy_seg] at hmem
      exact (convex_convexHull ℝ _) (a := 1 - t) (b := t)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hxy, hxE⟩)))) (by linarith) ht0 (by ring)
  -- Sort `E` by `θ` via `Finset.orderEmbOfFin` on the image of `θ`!
  let Θ : Finset ℝ := E.image fun x ↦ (toComplex (x - O)).arg
  have hΘ_card : Θ.card = m := (Finset.card_image_of_injOn harg_inj).trans hE_card
  let θEmb : Fin m ↪o ℝ := Θ.orderEmbOfFin hΘ_card
  have hv_exists : ∀ r : Fin m, ∃ x ∈ E, (toComplex (x - O)).arg = θEmb r := fun r ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Θ hΘ_card r)
  choose v hvE hv_arg using hv_exists
  have hv_inj : Function.Injective v := fun r₁ r₂ heq ↦ by
    have h1 : θEmb r₁ = θEmb r₂ := by rw [← hv_arg r₁, ← hv_arg r₂, heq]
    exact θEmb.injective h1
  have hv_range : Set.range v = (E : Set Point) := by
    have himg : Finset.univ.image v = E :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hvE r)
        (by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin,
          hE_card])
    rw [← himg]; simp
  have hv_cyc : IsCyclicConvexOrder v := by
    refine isCyclicConvexOrder_of_arg_strictMono (fun r ↦ hO_notMem (v r) (hvE r))
      (fun r₁ r₂ hlt ↦ by dsimp only; rw [hv_arg r₁, hv_arg r₂]; exact θEmb.strictMono hlt)
      (fun r ↦ ?_)
    have herase : ((Finset.univ.erase r).image v : Set Point) =
        ((E.erase (v r) : Finset Point) : Set Point) := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨s, hsr, rfl⟩
        exact ⟨fun h ↦ hsr (hv_inj h), hvE s⟩
      · rintro ⟨hne, hxE⟩
        have hxR : x ∈ Set.range v := by rw [hv_range]; exact hxE
        rcases hxR with ⟨s, rfl⟩
        exact ⟨s, fun h ↦ hne (congr_arg v h), rfl⟩
    rw [herase]
    exact hE_ext_O (v r) (hvE r)
  exact ⟨m, hm_ge3, v, hv_cyc, fun r ↦ hEI (hvE r), fun r ↦ hE_ext_I (v r) (hvE r),
    by rw [hv_range, hE_hull]⟩

end Papers.arxiv_2402_13340
