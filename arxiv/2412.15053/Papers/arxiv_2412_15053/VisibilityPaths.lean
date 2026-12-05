module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2412_15053.TrianglePulling

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Visibility-graph paths and inductive triangle-pulling shortcuts

Proves the inductive triangle-pulling shortcut lemma (`shortcut_visPath_of_corner_in_polyRegion`),
vertex visibility (`exists_vertex_visible`), connectivity of the finite visibility graph on
`{p, q} ∪ range poly` (`exists_visPath_in_vertices`), and the continuous piecewise-linear path
parametrization `polyChainMap`.

## Main results

* `Papers.arxiv_2412_15053.shortcut_visPath_of_corner_in_polyRegion`
* `Papers.arxiv_2412_15053.exists_vertex_visible`
* `Papers.arxiv_2412_15053.exists_visPath_in_vertices`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
    have hab : R a b := List.IsChain.rel h
    have ih := isChain_reverse_of_symm hsym h.tail
    rw [List.reverse_cons]
    refine ih.append (by simp) fun x hx y hy => ?_
    have hx' : x = b := by simpa [eq_comm] using hx
    have hy' : y = a := by simpa [eq_comm] using hy
    rw [hx', hy']; exact hsym a b hab

/-- **Inductive triangle-pulling shortcut lemma**: if `[u, v], [v, w] ⊆ polyRegion poly`,
`orient u v w ≠ 0`, and `polyRegion poly` contains an open corner of `interior (△ u v w)` at `v`,
then there is a visibility chain `u :: M ++ [w]` whose internal vertices are vertices of `poly`
with strictly smaller Euclidean length than `‖v - u‖ + ‖w - v‖`. -/
theorem shortcut_visPath_of_corner_in_polyRegion {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) :
    ∀ (k : ℕ) (u v w : ℂ),
      Sees poly u v → Sees poly v w → orient u v w ≠ 0 →
      (∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({u, v, w} : Set ℂ)) ⊆
        polyRegion poly) →
      (@Finset.filter ℂ (fun x =>
        x ∈ convexHull ℝ ({u, v, w} : Set ℂ) ∧ x ∉ segment ℝ u w ∧ x ≠ v)
        (Classical.decPred _) (Finset.univ.image poly)).card ≤ k →
      ∃ M : List ℂ, (∀ x ∈ M, ∃ i : Fin n, x = poly i) ∧
        (u :: M ++ [w]).IsChain (Sees poly) ∧
        pathLength (u :: M ++ [w]) < ‖v - u‖ + ‖w - v‖ := by
  classical
  have hdec : ∀ (a b c : ℂ),
      (@Finset.filter ℂ (fun x =>
        x ∈ convexHull ℝ ({a, b, c} : Set ℂ) ∧ x ∉ segment ℝ a c ∧ x ≠ b)
        (Classical.decPred _) (Finset.univ.image poly)) =
      ((Finset.univ.image poly).filter fun x =>
        x ∈ convexHull ℝ ({a, b, c} : Set ℂ) ∧ x ∉ segment ℝ a c ∧ x ≠ b) :=
    fun _ _ _ => Finset.filter_congr_decidable _ _ _
  simp only [hdec]
  intro k
  induction k with
  | zero =>
    intro u v w huv hvw hdet hcorner hcard
    have hempty : ((Finset.univ.image poly).filter fun x =>
        x ∈ convexHull ℝ ({u, v, w} : Set ℂ) ∧ x ∉ segment ℝ u w ∧ x ≠ v) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hno : ∀ i : Fin n, poly i ∈ convexHull ℝ ({u, v, w} : Set ℂ) →
        poly i ∈ segment ℝ u w ∨ poly i = v := by
      intro i hi
      by_contra h
      push Not at h
      have hmem : poly i ∈ ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({u, v, w} : Set ℂ) ∧ x ∉ segment ℝ u w ∧ x ≠ v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem poly (Finset.mem_univ i), hi, h.1, h.2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have htri := triangle_subset_polyRegion_of_no_vertices hs hccw huv hvw hdet hcorner hno
    have huw : Sees poly u w := sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans htri)
    refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), ?_, ?_⟩
    · simp [huw]
    · simpa using norm_sub_lt_add_of_orient_ne_zero hdet
  | succ k ih =>
    -- Prove first under `0 < orient u v w`, then deduce `orient u v w < 0` by symmetry.
    suffices hpos : ∀ (u v w : ℂ),
        Sees poly u v → Sees poly v w → 0 < orient u v w →
        (∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({u, v, w} : Set ℂ)) ⊆
          polyRegion poly) →
        ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({u, v, w} : Set ℂ) ∧ x ∉ segment ℝ u w ∧ x ≠ v).card ≤ k + 1 →
        ∃ M : List ℂ, (∀ x ∈ M, ∃ i : Fin n, x = poly i) ∧
          (u :: M ++ [w]).IsChain (Sees poly) ∧
          pathLength (u :: M ++ [w]) < ‖v - u‖ + ‖w - v‖ by
      intro u v w huv hvw hdet hcorner hcard
      rcases lt_or_gt_of_ne hdet with hlt | hgt
      · have hpos_wvu : 0 < orient w v u := by
          have : orient w v u = -orient u v w := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          linarith
        have hset : ({w, v, u} : Set ℂ) = {u, v, w} := by ext z; simp [or_comm, or_left_comm]
        have hseg_eq : segment ℝ w u = segment ℝ u w := segment_symm ℝ w u
        have hcorner' : ∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({w, v, u} : Set ℂ)) ⊆
            polyRegion poly := by rwa [hset]
        have hcard' : ((Finset.univ.image poly).filter fun x =>
            x ∈ convexHull ℝ ({w, v, u} : Set ℂ) ∧ x ∉ segment ℝ w u ∧ x ≠ v).card ≤ k + 1 := by
          simpa only [hset, hseg_eq] using hcard
        obtain ⟨M, hM, hchain, hlen⟩ := hpos w v u hvw.symm huv.symm hpos_wvu hcorner' hcard'
        refine ⟨M.reverse, fun x hx => hM x (List.mem_reverse.mp hx), ?_, ?_⟩
        · have hrev := isChain_reverse_of_symm (fun _ _ h => h.symm) hchain
          have hlist : (w :: M ++ [u]).reverse = u :: M.reverse ++ [w] := by simp
          rwa [hlist] at hrev
        · have hlist : (w :: M ++ [u]).reverse = u :: M.reverse ++ [w] := by simp
          rw [← hlist, pathLength_reverse]
          simpa only [norm_sub_rev, add_comm] using hlen
      · exact hpos u v w huv hvw hgt hcorner hcard
    intro u v w huv hvw hdet_pos hcorner hcard
    have hdet : orient u v w ≠ 0 := hdet_pos.ne'
    set S := (Finset.univ.image poly).filter fun x =>
      x ∈ convexHull ℝ ({u, v, w} : Set ℂ) ∧ x ∉ segment ℝ u w ∧ x ≠ v
    by_cases hSempty : S = ∅
    · exact ih u v w huv hvw hdet hcorner (by change S.card ≤ k; rw [hSempty]; simp)
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
    -- Subcase 1: some vertex `r ∈ S` lies on `openSegment ℝ u v`.
    by_cases h_uv : ∃ r ∈ S, r ∈ openSegment ℝ u v
    · obtain ⟨r, hrS, hropen⟩ := h_uv
      obtain ⟨hrimg, hrT, _, hrv⟩ := Finset.mem_filter.mp hrS
      obtain ⟨ir, -, rfl⟩ := Finset.mem_image.mp hrimg
      set r := poly ir
      have hru : Sees poly u r := sees_iff.mpr (((convex_segment u v).segment_subset
        (left_mem_segment ℝ u v)
          (openSegment_subset_segment ℝ u v hropen)).trans huv.segment_subset)
      have hrv_sees : Sees poly r v := sees_iff.mpr (((convex_segment u v).segment_subset
        (openSegment_subset_segment ℝ u v hropen)
          (right_mem_segment ℝ u v)).trans huv.segment_subset)
      obtain ⟨α, β, hα, hβ, hαβ, hr_eq⟩ := hropen
      have horient_rvw : orient r v w = α * orient u v w := by
        rw [← hr_eq]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : β = 1 - α := by linarith
        rw [this]; ring
      have hdet_rvw : orient r v w ≠ 0 := by rw [horient_rvw]; exact mul_ne_zero hα.ne' hdet
      have hsub_tri : convexHull ℝ ({r, v, w} : Set ℂ) ⊆ convexHull ℝ ({u, v, w} : Set ℂ) :=
        convexHull_min (by
          intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hrT
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
      obtain ⟨ε, hε, hball_v⟩ := hcorner
      have hcorner' : ∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({r, v, w} : Set ℂ)) ⊆
          polyRegion poly :=
        ⟨ε, hε, fun z hz => hball_v ⟨hz.1, interior_mono hsub_tri hz.2⟩⟩
      have hsub_S : ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({r, v, w} : Set ℂ) ∧ x ∉ segment ℝ r w ∧ x ≠ v) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨r, hrS, fun hr' => (Finset.mem_filter.mp hr').2.2.1 (left_mem_segment ℝ r w)⟩
        · intro x hx
          obtain ⟨hximg, hxT', hxnseg, hxv⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hximg, hsub_tri hxT', fun hxuw => ?_, hxv⟩
          obtain ⟨lu, lv, lw, _, hlv, _, _, hxcomb⟩ :=
            exists_barycentric_of_mem_convexHull_triple hdet (hsub_tri hxT')
          obtain ⟨lr, lv', lw', hlr, hlv', hlw', hsum', hxcomb'⟩ :=
            exists_barycentric_of_mem_convexHull_triple hdet_rvw hxT'
          have h0 : orient u x w = 0 := by
            obtain ⟨a, b, _, _, hab, heq⟩ := hxuw
            rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have : a = 1 - b := by linarith
            rw [this]; ring
          have hlv_eq : orient u x w = (lr * β + lv') * orient u v w := by
            rw [← hxcomb', ← hr_eq]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have : α = 1 - β := by linarith
            have : lw' = 1 - lr - lv' := by linarith
            rw [‹α = 1 - β›, ‹lw' = 1 - lr - lv'›]; ring
          have hlr_lv' : lr * β + lv' = 0 := by
            rw [hlv_eq] at h0; exact (mul_eq_zero.mp h0).resolve_right hdet
          have hlv'0 : lv' = 0 := by nlinarith
          rw [hlv'0, zero_smul, add_zero] at hxcomb'
          exact hxnseg ⟨lr, lw', hlr, hlw', by linarith, hxcomb'⟩
      have hcard' : ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({r, v, w} : Set ℂ) ∧ x ∉ segment ℝ r w ∧ x ≠ v).card ≤ k :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub_S) hcard)
      obtain ⟨M', hM', hchain', hlen'⟩ := ih r v w hrv_sees hvw hdet_rvw hcorner' hcard'
      have hnorm_split : ‖r - u‖ + ‖v - r‖ = ‖v - u‖ := by
        have h1 : r - u = β • (v - u) := by
          rw [← hr_eq]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; module
        have h2 : v - r = α • (v - u) := by
          rw [← hr_eq]
          have hβ1 : β = 1 - α := by linarith
          rw [hβ1]; module
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hβ, abs_of_pos hα, ← add_mul, add_comm, hαβ, one_mul]
      refine ⟨r :: M', ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ir, rfl⟩
        · exact hM' x hx'
      · exact List.IsChain.cons_cons hru hchain'
      · rw [List.cons_append, List.cons_append, pathLength_cons_cons, ← List.cons_append]
        linarith
    -- Subcase 2: some vertex `r ∈ S` lies on `openSegment ℝ v w`.
    by_cases h_vw : ∃ r ∈ S, r ∈ openSegment ℝ v w
    · obtain ⟨r, hrS, hropen⟩ := h_vw
      obtain ⟨hrimg, hrT, _, hrv⟩ := Finset.mem_filter.mp hrS
      obtain ⟨ir, -, rfl⟩ := Finset.mem_image.mp hrimg
      set r := poly ir
      have hvr_sees : Sees poly v r := sees_iff.mpr (((convex_segment v w).segment_subset
        (left_mem_segment ℝ v w)
          (openSegment_subset_segment ℝ v w hropen)).trans hvw.segment_subset)
      have hrw : Sees poly r w := sees_iff.mpr (((convex_segment v w).segment_subset
        (openSegment_subset_segment ℝ v w hropen)
          (right_mem_segment ℝ v w)).trans hvw.segment_subset)
      obtain ⟨α, β, hα, hβ, hαβ, hr_eq⟩ := hropen
      have horient_uvr : orient u v r = β * orient u v w := by
        rw [← hr_eq]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : α = 1 - β := by linarith
        rw [this]; ring
      have hdet_uvr : orient u v r ≠ 0 := by rw [horient_uvr]; exact mul_ne_zero hβ.ne' hdet
      have hsub_tri : convexHull ℝ ({u, v, r} : Set ℂ) ⊆ convexHull ℝ ({u, v, w} : Set ℂ) :=
        convexHull_min (by
          intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
          · exact hrT) (convex_convexHull ℝ _)
      obtain ⟨ε, hε, hball_v⟩ := hcorner
      have hcorner' : ∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({u, v, r} : Set ℂ)) ⊆
          polyRegion poly :=
        ⟨ε, hε, fun z hz => hball_v ⟨hz.1, interior_mono hsub_tri hz.2⟩⟩
      have hsub_S : ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({u, v, r} : Set ℂ) ∧ x ∉ segment ℝ u r ∧ x ≠ v) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨r, hrS, fun hr' => (Finset.mem_filter.mp hr').2.2.1 (right_mem_segment ℝ u r)⟩
        · intro x hx
          obtain ⟨hximg, hxT', hxnseg, hxv⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hximg, hsub_tri hxT', fun hxuw => ?_, hxv⟩
          obtain ⟨lu', lv', lr', hlu', hlv', hlr', hsum', hxcomb'⟩ :=
            exists_barycentric_of_mem_convexHull_triple hdet_uvr hxT'
          have h0 : orient u x w = 0 := by
            obtain ⟨a, b, _, _, hab, heq⟩ := hxuw
            rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have : a = 1 - b := by linarith
            rw [this]; ring
          have hlv_eq : orient u x w = (lv' + lr' * α) * orient u v w := by
            rw [← hxcomb', ← hr_eq]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have : β = 1 - α := by linarith
            have : lu' = 1 - lv' - lr' := by linarith
            rw [‹β = 1 - α›, ‹lu' = 1 - lv' - lr'›]; ring
          have hsum0 : lv' + lr' * α = 0 := by
            rw [hlv_eq] at h0; exact (mul_eq_zero.mp h0).resolve_right hdet
          have hlv'0 : lv' = 0 := by nlinarith
          rw [hlv'0, zero_smul, add_zero] at hxcomb'
          exact hxnseg ⟨lu', lr', hlu', hlr', by linarith, hxcomb'⟩
      have hcard' : ((Finset.univ.image poly).filter fun x =>
          x ∈ convexHull ℝ ({u, v, r} : Set ℂ) ∧ x ∉ segment ℝ u r ∧ x ≠ v).card ≤ k :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub_S) hcard)
      obtain ⟨M', hM', hchain', hlen'⟩ := ih u v r huv hvr_sees hdet_uvr hcorner' hcard'
      have hnorm_split : ‖r - v‖ + ‖w - r‖ = ‖w - v‖ := by
        have h1 : r - v = β • (w - v) := by
          rw [← hr_eq]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; module
        have h2 : w - r = α • (w - v) := by
          rw [← hr_eq]
          have hβ1 : β = 1 - α := by linarith
          rw [hβ1]; module
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hβ, abs_of_pos hα, ← add_mul, add_comm, hαβ, one_mul]
      refine ⟨M' ++ [r], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hM' x hx'
        · rw [List.mem_singleton.mp hx']; exact ⟨ir, rfl⟩
      · have hlist : u :: (M' ++ [r]) ++ [w] = (u :: M' ++ [r]) ++ [w] := by simp
        rw [hlist]
        refine hchain'.append (List.isChain_singleton w) ?_
        intro x hx y hy
        have hx_eq : x = r := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
          simpa [eq_comm] using hx
        have hy_eq : y = w := by simpa [eq_comm] using hy
        rw [hx_eq, hy_eq]; exact hrw
      · have hlist : u :: (M' ++ [r]) ++ [w] = (u :: M') ++ r :: w :: [] := by simp
        rw [hlist, pathLength_append, pathLength_singleton, add_zero]
        linarith
    -- Subcase 3: every `x ∈ S` lies strictly inside `interior (△ u v w)`!
    push Not at h_uv h_vw
    have hS_int : ∀ x ∈ S, x ∈ interior (convexHull ℝ ({u, v, w} : Set ℂ)) := by
      intro x hxS
      obtain ⟨_, hxT, hxnuw, hxv⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hlu, hlv, hlw, hsum, hxcomb⟩ :=
        barycentric_of_mem_convexHull_triple hdet hxT
      set lu := orient x v w / orient u v w
      set lv := orient u x w / orient u v w
      set lw := orient u v x / orient u v w
      rw [mem_interior_convexHull_triple_iff hdet]
      have hlu_pos : 0 < lu := lt_of_le_of_ne hlu fun h0 => by
        rw [← h0, zero_smul, zero_add] at hxcomb
        by_cases hlv0 : lv = 0
        · rw [hlv0, zero_smul, zero_add] at hxcomb
          have : lw = 1 := by linarith
          rw [this, one_smul] at hxcomb
          exact hxnuw (hxcomb ▸ right_mem_segment ℝ u w)
        · by_cases hlw0 : lw = 0
          · rw [hlw0, zero_smul, add_zero] at hxcomb
            have : lv = 1 := by linarith
            rw [this, one_smul] at hxcomb
            exact hxv hxcomb.symm
          · exact h_vw x hxS ⟨lv, lw, lt_of_le_of_ne hlv (Ne.symm hlv0),
              lt_of_le_of_ne hlw (Ne.symm hlw0), by linarith, hxcomb⟩
      have hlv_pos : 0 < lv := lt_of_le_of_ne hlv fun h0 => by
        rw [← h0, zero_smul, add_zero] at hxcomb
        exact hxnuw ⟨lu, lw, hlu, hlw, by linarith, hxcomb⟩
      have hlw_pos : 0 < lw := lt_of_le_of_ne hlw fun h0 => by
        rw [← h0, zero_smul, add_zero] at hxcomb
        by_cases hlu0 : lu = 0
        · rw [hlu0, zero_smul, zero_add] at hxcomb
          have : lv = 1 := by linarith
          rw [this, one_smul] at hxcomb
          exact hxv hxcomb.symm
        · exact h_uv x hxS ⟨lu, lv, lt_of_le_of_ne hlu (Ne.symm hlu0), hlv_pos,
            by linarith, hxcomb⟩
      exact ⟨hlu_pos, hlv_pos, hlw_pos⟩
    -- Pick `r ∈ S` minimizing `ratio x = orient u v x / (orient u x w + orient u v x)`.
    let ratio : ℂ → ℝ := fun x => orient u v x / (orient u x w + orient u v x)
    obtain ⟨r, hrS, hr_min⟩ := S.exists_min_image ratio hSne
    obtain ⟨hrimg, hrT, _, _⟩ := Finset.mem_filter.mp hrS
    obtain ⟨ir, -, rfl⟩ := Finset.mem_image.mp hrimg
    set r := poly ir
    obtain ⟨hlu_r, hlv_r, hlw_r⟩ := (mem_interior_convexHull_triple_iff hdet).mp (hS_int r hrS)
    have hsum_r : orient r v w / orient u v w + orient u r w / orient u v w +
        orient u v r / orient u v w = 1 :=
      (barycentric_of_mem_convexHull_triple hdet hrT).2.2.2.1
    have hcomb_r : (orient r v w / orient u v w) • u + (orient u r w / orient u v w) • v +
        (orient u v r / orient u v w) • w = r :=
      (barycentric_of_mem_convexHull_triple hdet hrT).2.2.2.2
    have hden_r : 0 < orient u r w + orient u v r := by
      have h1 : 0 < orient u r w := (div_pos_iff_of_pos_right hdet_pos).mp hlv_r
      have h2 : 0 < orient u v r := (div_pos_iff_of_pos_right hdet_pos).mp hlw_r
      linarith
    set t := ratio r
    have ht0 : 0 < t := div_pos ((div_pos_iff_of_pos_right hdet_pos).mp hlw_r) hden_r
    have ht1 : t < 1 := by
      dsimp only [t, ratio]; rw [div_lt_one hden_r]
      linarith [(div_pos_iff_of_pos_right hdet_pos).mp hlv_r]
    set r' : ℂ := (1 - t) • v + t • w
    have hr'_open : r' ∈ openSegment ℝ v w := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hr_on_ur' : r ∈ openSegment ℝ u r' := by
      set lu := orient r v w / orient u v w
      set s := orient u r w / orient u v w + orient u v r / orient u v w
      have hspos : 0 < s := add_pos hlv_r hlw_r
      have hlu_s : lu + s = 1 := by dsimp only [lu, s]; linarith
      refine ⟨lu, s, hlu_r, hspos, hlu_s, ?_⟩
      have ht_eq : t = (orient u v r / orient u v w) / s := by
        dsimp only [t, ratio, s]
        rw [← add_div, div_div_div_cancel_right₀ hdet]
      have h1t_eq : 1 - t = (orient u r w / orient u v w) / s := by
        rw [ht_eq, one_sub_div hspos.ne']; dsimp only [s]; ring
      dsimp only [r']
      rw [smul_add, smul_smul, smul_smul, h1t_eq, ht_eq,
        mul_div_cancel₀ _ hspos.ne', mul_div_cancel₀ _ hspos.ne', ← add_assoc]
      exact hcomb_r
    -- Step 1: `△ u v r'` has no vertices outside `segment ℝ u r' ∪ {v}`, so `△ u v r' ⊆ P`.
    have horient_uvr' : orient u v r' = t * orient u v w := by
      dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hdet_uvr' : orient u v r' ≠ 0 := by rw [horient_uvr']; exact mul_ne_zero ht0.ne' hdet
    have hsub_uvr' : convexHull ℝ ({u, v, r'} : Set ℂ) ⊆ convexHull ℝ ({u, v, w} : Set ℂ) :=
      convexHull_min (by
        intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ v w hr'_open))
        (convex_convexHull ℝ _)
    have hvr'_sees : Sees poly v r' := sees_iff.mpr (((convex_segment v w).segment_subset
      (left_mem_segment ℝ v w)
        (openSegment_subset_segment ℝ v w hr'_open)).trans hvw.segment_subset)
    have hno_uvr' : ∀ i : Fin n, poly i ∈ convexHull ℝ ({u, v, r'} : Set ℂ) →
        poly i ∈ segment ℝ u r' ∨ poly i = v := by
      intro i hi
      by_contra hnot
      push Not at hnot
      have hiT : poly i ∈ convexHull ℝ ({u, v, w} : Set ℂ) := hsub_uvr' hi
      have hinuw : poly i ∉ segment ℝ u w := by
        intro hiuw
        obtain ⟨lu', lv', lr', hlu', hlv', hlr', hsum', hcomb'⟩ :=
          exists_barycentric_of_mem_convexHull_triple hdet_uvr' hi
        have h0 : orient u (poly i) w = 0 := by
          obtain ⟨a, b, _, _, hab, heq⟩ := hiuw
          rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have : a = 1 - b := by linarith
          rw [this]; ring
        have hcalc : orient u (poly i) w = (lv' + lr' * (1 - t)) * orient u v w := by
          rw [← hcomb']; dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have : lu' = 1 - lv' - lr' := by linarith
          rw [this]; ring
        have hzero : lv' + lr' * (1 - t) = 0 := by
          rw [hcalc] at h0; exact (mul_eq_zero.mp h0).resolve_right hdet
        have hlv'0 : lv' = 0 := by nlinarith
        have hlr'0 : lr' = 0 := by nlinarith
        rw [hlv'0, hlr'0, zero_smul, zero_smul, add_zero, add_zero] at hcomb'
        have : lu' = 1 := by linarith
        rw [this, one_smul] at hcomb'
        exact hnot.1 (hcomb' ▸ left_mem_segment ℝ u r')
      have hiS : poly i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem poly (Finset.mem_univ i), hiT, hinuw, hnot.2⟩
      have hmin_i : t ≤ ratio (poly i) := hr_min (poly i) hiS
      obtain ⟨lu', lv', lr', hlu', hlv', hlr', hsum', hcomb'⟩ :=
        exists_barycentric_of_mem_convexHull_triple hdet_uvr' hi
      have hlv'_pos : 0 < lv' := lt_of_le_of_ne hlv' fun h0 => by
        rw [← h0, zero_smul, add_zero] at hcomb'
        exact hnot.1 ⟨lu', lr', hlu', hlr', by linarith, hcomb'⟩
      have hov_i : orient u v (poly i) = lr' * t * orient u v w := by
        rw [← hcomb']; dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : lu' = 1 - lv' - lr' := by linarith
        rw [this]; ring
      have how_i : orient u (poly i) w = (lv' + lr' * (1 - t)) * orient u v w := by
        rw [← hcomb']; dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : lu' = 1 - lv' - lr' := by linarith
        rw [this]; ring
      have hden_i : 0 < orient u (poly i) w + orient u v (poly i) := by
        rw [how_i, hov_i]
        have : (lv' + lr' * (1 - t)) * orient u v w + lr' * t * orient u v w =
            (lv' + lr') * orient u v w := by ring
        rw [this]; exact mul_pos (by linarith) hdet_pos
      have hlt_ratio : ratio (poly i) < t := by
        dsimp only [ratio]; rw [div_lt_iff₀ hden_i, hov_i, how_i]
        have hpos3 : 0 < t * lv' * orient u v w := mul_pos (mul_pos ht0 hlv'_pos) hdet_pos
        linarith
      linarith
    obtain ⟨ε, hε, hball_v⟩ := hcorner
    have htri_uvr' := triangle_subset_polyRegion_of_no_vertices hs hccw huv hvr'_sees hdet_uvr'
      ⟨ε, hε, fun z hz => hball_v ⟨hz.1, interior_mono hsub_uvr' hz.2⟩⟩ hno_uvr'
    have hur_sees : Sees poly u r := sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp))
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ u r' hr_on_ur'))).trans
      htri_uvr')
    have hrr'_sees : Sees poly r r' := sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ u r' hr_on_ur'))
      (subset_convexHull ℝ _ (by simp))).trans htri_uvr')
    have hr'w_sees : Sees poly r' w := sees_iff.mpr (((convex_segment v w).segment_subset
      (openSegment_subset_segment ℝ v w hr'_open) (right_mem_segment ℝ v w)).trans
      hvw.segment_subset)
    -- Step 2: apply IH to `△ r r' w`!
    obtain ⟨αr, βr, hαr, hβr, hαβr, hr_eq_ur'⟩ := hr_on_ur'
    have horient_rr'w : orient r r' w = αr * (1 - t) * orient u v w := by
      rw [← hr_eq_ur']; dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have : βr = 1 - αr := by linarith
      rw [this]; ring
    have hdet_rr'w : orient r r' w ≠ 0 := by
      rw [horient_rr'w]; exact mul_ne_zero (mul_ne_zero hαr.ne' (by linarith)) hdet
    -- Verify the corner condition at `r'` (`r' ∈ openSegment ℝ v w`, not a vertex of `poly`).
    have hcorner_r' : ∃ ε' > 0,
        Metric.ball r' ε' ∩ interior (convexHull ℝ ({r, r', w} : Set ℂ)) ⊆ polyRegion poly := by
      by_cases hr'_int : r' ∈ polyInterior poly
      · rw [polyInterior_eq] at hr'_int
        obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.mp isOpen_interior r' hr'_int
        exact ⟨ε', hε', fun z hz => interior_subset (hball' hz.1)⟩
      · have hr'_mem : r' ∈ polyRegion poly :=
          hvw.segment_subset (openSegment_subset_segment ℝ v w hr'_open)
        have hr'_bd : r' ∈ poly.boundary ℝ := by
          by_contra hnot
          apply hr'_int
          rw [polyInterior_eq_sdiff hs]
          exact ⟨hr'_mem, hnot⟩
        obtain ⟨e, hre⟩ := mem_iUnion.mp hr'_bd
        rw [Polygon.edgeSet_eq_image_edgePath] at hre
        obtain ⟨s, hsIcc, hse⟩ := hre
        have hr'_not_vert : ∀ i : Fin n, poly i ≠ r' := fun i hi => by
          have hiT : poly i ∈ convexHull ℝ ({u, v, w} : Set ℂ) := by
            rw [hi]; exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
              (openSegment_subset_segment ℝ v w hr'_open)
          have hinuw : poly i ∉ segment ℝ u w := by
            rw [hi]; intro huw
            obtain ⟨a, b, _, _, hab, heq⟩ := huw
            have h0 : orient u r' w = 0 := by
              rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have ha1 : a = 1 - b := by linarith
              rw [ha1]; ring
            have h1 : orient u r' w = (1 - t) * orient u v w := by
              dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              ring
            rw [h1] at h0; exact mul_ne_zero (by linarith) hdet h0
          have hinv : poly i ≠ v := by
            rw [hi]; intro heq
            have : t • (w - v) = 0 := by
              have h1 := congrArg (· - v) heq
              dsimp only [r'] at h1
              have h2 : (1 - t) • v + t • w - v = t • (w - v) := by module
              rwa [h2, sub_self] at h1
            rcases smul_eq_zero.mp this with ht0' | hwv
            · linarith
            · exact hdet (by rw [orient_cyclic]; simp only [orient_eq_cross]; rw [hwv,
              cross_zero_left])
          have hiS : poly i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem poly (Finset.mem_univ i),
              hiT, hinuw, hinv⟩
          exact h_vw (poly i) hiS (hi.symm ▸ hr'_open)
        have hs0 : 0 < s := lt_of_le_of_ne hsIcc.1 fun h0 =>
          hr'_not_vert e (by rw [← hse, ← h0]; simp [Polygon.edgePath])
        have hs1 : s < 1 := lt_of_le_of_ne hsIcc.2 fun h1 =>
          hr'_not_vert (nextVertex e) (by rw [← hse, h1]; simp [Polygon.edgePath,
            nextVertex_eq_finRotate])
        have htIoo : (e.val : ℝ) + s ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        have hbp : poly.boundaryParam ((e.val : ℝ) + s) = r' := by
          rw [poly.boundaryParam_natCast_add e hsIcc, hse]
        obtain ⟨ε', hε', hleft, _⟩ := exists_ball_edge_halfdisks hs hccw e htIoo
        rw [hbp] at hleft
        have hcv : 0 ≤ cross (poly (nextVertex e) - poly e) (v - poly e) :=
          sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo
            (hbp ▸ hvr'_sees)
        have hcw : 0 ≤ cross (poly (nextVertex e) - poly e) (w - poly e) :=
          sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo
            (hbp ▸ hr'w_sees.symm)
        have hcr : 0 ≤ cross (poly (nextVertex e) - poly e) (r - poly e) :=
          sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo
            (hbp ▸ hrr'_sees)
        have hcr' : cross (poly (nextVertex e) - poly e) (r' - poly e) = 0 := by
          rw [← hse, Polygon.edgePath, AffineMap.lineMap_apply_module']
          rw [add_sub_cancel_right]
          change cross (poly (nextVertex e) - poly e) (s • (poly (nextVertex e) - poly e)) = 0
          rw [cross_smul_right, cross_self, mul_zero]
        have hvw_zero : cross (poly (nextVertex e) - poly e) (w - poly e) = 0 := by
          have : r' - poly e = (1 - t) • (v - poly e) + t • (w - poly e) := by
            dsimp only [r']; module
          rw [this, cross_add_right, cross_smul_right, cross_smul_right] at hcr'
          nlinarith
        have hcr_pos : 0 < cross (poly (nextVertex e) - poly e) (r - poly e) := by
          refine lt_of_le_of_ne hcr fun h0 => hdet_rr'w ?_
          -- If `r, r', w` all have zero cross product with nonzero `poly (nextVertex e) - poly e`,
          -- they are collinear.
          have hne_e : poly (nextVertex e) - poly e ≠ 0 :=
            sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
          have hr_r' : cross (poly (nextVertex e) - poly e) (r - r') = 0 := by
            have : r - r' = (r - poly e) - (r' - poly e) := by abel
            rw [this, cross_sub_right, ← h0, hcr', sub_self]
          have hw_r' : cross (poly (nextVertex e) - poly e) (w - r') = 0 := by
            have : w - r' = (w - poly e) - (r' - poly e) := by abel
            rw [this, cross_sub_right, hvw_zero, hcr', sub_self]
          set d := poly (nextVertex e) - poly e
          have hzero : orient r r' w = cross (r' - r) (w - r) := rfl
          -- From `cross d (r - r') = 0` and `cross d (w - r') = 0` with `d ≠ 0`, `cross (r'-r)
          -- (w-r') = 0`.
          have hcol : cross (r' - r) (w - r') = 0 := by
            have h1 : d.re * (r - r').im = d.im * (r - r').re := by
              simp only [cross_eq_re_im] at hr_r'; linarith
            have h2 : d.re * (w - r').im = d.im * (w - r').re := by
              simp only [cross_eq_re_im] at hw_r'; linarith
            simp only [cross_eq_re_im]
            by_cases hre : d.re ≠ 0
            · apply mul_left_cancel₀ hre
              have : d.re * ((r' - r).re * (w - r').im - (r' - r).im * (w - r').re) =
                  -(r - r').re * (d.re * (w - r').im) + (d.re * (r - r').im) * (w - r').re := by
                simp only [Complex.sub_re, Complex.sub_im]; ring
              rw [this, h1, h2]; ring
            · push Not at hre
              have him : d.im ≠ 0 := fun h => hne_e (Complex.ext hre h)
              apply mul_left_cancel₀ him
              have : d.im * ((r' - r).re * (w - r').im - (r' - r).im * (w - r').re) =
                  -(d.im * (r - r').re) * (w - r').im + (r - r').im * (d.im * (w - r').re) := by
                simp only [Complex.sub_re, Complex.sub_im]; ring
              rw [this, ← h1, ← h2]; ring
          have : orient r r' w = cross (r' - r) (w - r') := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          rw [this, hcol]
        refine ⟨ε', hε', fun z hz => ?_⟩
        have hz_int : z ∈ polyInterior poly := hleft ⟨hz.1, by
          obtain ⟨_, _, _, hsum', hzcomb⟩ :=
            barycentric_of_mem_convexHull_triple hdet_rr'w (interior_subset hz.2)
          set lr := orient z r' w / orient r r' w
          set lr' := orient r z w / orient r r' w
          set lw' := orient r r' z / orient r r' w
          obtain ⟨hlr_pos, _, _⟩ := (mem_interior_convexHull_triple_iff hdet_rr'w).mp hz.2
          have hzsub :
              z - poly e = lr • (r - poly e) + lr' • (r' - poly e) + lw' • (w - poly e) := by
            rw [← hzcomb]
            have hpe : lr • r + lr' • r' + lw' • w - poly e =
                lr • r + lr' • r' + lw' • w - (lr + lr' + lw') • poly e := by rw [hsum', one_smul]
            rw [hpe]; module
          rw [hzsub, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right,
            cross_smul_right, hcr', hvw_zero, mul_zero, mul_zero, add_zero, add_zero]
          exact mul_pos hlr_pos hcr_pos⟩
        rw [polyInterior_eq] at hz_int
        exact interior_subset hz_int
    -- Check `|S'| < |S|`.
    have hsub_rr'w : convexHull ℝ ({r, r', w} : Set ℂ) ⊆ convexHull ℝ ({u, v, w} : Set ℂ) :=
      convexHull_min (by
        intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hrT
        · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ v w hr'_open)
        · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
    have hsub_S' : ((Finset.univ.image poly).filter fun x =>
        x ∈ convexHull ℝ ({r, r', w} : Set ℂ) ∧ x ∉ segment ℝ r w ∧ x ≠ r') ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨r, hrS, fun hr' => (Finset.mem_filter.mp hr').2.2.1 (left_mem_segment ℝ r w)⟩
      · intro x hx
        obtain ⟨hximg, hxT', hxnseg, hxr'⟩ := Finset.mem_filter.mp hx
        obtain ⟨lr, lr', lw', hlr, hlr', hlw', hsum', hxcomb⟩ :=
          exists_barycentric_of_mem_convexHull_triple hdet_rr'w hxT'
        have hlr'_pos : 0 < lr' := lt_of_le_of_ne hlr' fun h0 => by
          rw [← h0, zero_smul, add_zero] at hxcomb
          exact hxnseg ⟨lr, lw', hlr, hlw', by linarith, hxcomb⟩
        have hxv : x ≠ v := by
          intro hxv
          have h1 : orient u r' w = (1 - t) * orient u v w := by
            dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          have h2 : orient u v w = lr * orient u r w + lr' * orient u r' w := by
            have := congrArg (fun z => orient u z w) (hxcomb.trans hxv)
            have hlin : orient u (lr • r + lr' • r' + lw' • w) w =
                lr * orient u r w + lr' * orient u r' w := by
              simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have hlw1 : lw' = 1 - lr - lr' := by linarith
              rw [hlw1]; ring
            rw [hlin] at this; exact this.symm
          have hr_lt : orient u r w < orient u v w := by
            have : orient u r w / orient u v w < 1 := by linarith
            exact (div_lt_one hdet_pos).mp this
          rw [h1] at h2
          have h3 : lr * orient u r w ≤ lr * orient u v w :=
            mul_le_mul_of_nonneg_left hr_lt.le hlr
          have h4 : 0 < lr' * t * orient u v w := mul_pos (mul_pos hlr'_pos ht0) hdet_pos
          have h5 : (lr + lr') * orient u v w ≤ orient u v w := by nlinarith
          linarith
        have hxnuw : x ∉ segment ℝ u w := by
          intro hxuw
          have h0 : orient u x w = 0 := by
            obtain ⟨a, b, _, _, hab, heq⟩ := hxuw
            rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have ha1 : a = 1 - b := by linarith
            rw [ha1]; ring
          have h1 : orient u r' w = (1 - t) * orient u v w := by
            dsimp only [r']; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          have h2 : orient u x w = lr * orient u r w + lr' * orient u r' w := by
            rw [← hxcomb]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            have hlw1 : lw' = 1 - lr - lr' := by linarith
            rw [hlw1]; ring
          have hpos_r : 0 < orient u r w := (div_pos_iff_of_pos_right hdet_pos).mp hlv_r
          rw [h2, h1] at h0
          have hpos1 : 0 ≤ lr * orient u r w := mul_nonneg hlr hpos_r.le
          have hpos2 : 0 < lr' * ((1 - t) * orient u v w) :=
            mul_pos hlr'_pos (mul_pos (by linarith) hdet_pos)
          linarith
        exact Finset.mem_filter.mpr ⟨hximg, hsub_rr'w hxT', hxnuw, hxv⟩
    have hcard' : ((Finset.univ.image poly).filter fun x =>
        x ∈ convexHull ℝ ({r, r', w} : Set ℂ) ∧ x ∉ segment ℝ r w ∧ x ≠ r').card ≤ k :=
      Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub_S') hcard)
    obtain ⟨M', hM', hchain', hlen'⟩ := ih r r' w hrr'_sees hr'w_sees hdet_rr'w hcorner_r' hcard'
    have hnorm_ur' : ‖r - u‖ + ‖r' - r‖ = ‖r' - u‖ := by
      have h1 : r - u = βr • (r' - u) := by
        rw [← hr_eq_ur']
        have hα1 : αr = 1 - βr := by linarith
        rw [hα1]; module
      have h2 : r' - r = αr • (r' - u) := by
        rw [← hr_eq_ur']
        have hβ1 : βr = 1 - αr := by linarith
        rw [hβ1]; module
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hβr, abs_of_pos hαr, ← add_mul, add_comm, hαβr, one_mul]
    have hnorm_vw : ‖r' - v‖ + ‖w - r'‖ = ‖w - v‖ := by
      have h1 : r' - v = t • (w - v) := by dsimp only [r']; module
      have h2 : w - r' = (1 - t) • (w - v) := by dsimp only [r']; module
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht0, abs_of_pos (by linarith), ← add_mul, add_sub_cancel, one_mul]
    have hstrict : ‖r' - u‖ < ‖v - u‖ + ‖r' - v‖ :=
      norm_sub_lt_add_of_orient_ne_zero hdet_uvr'
    refine ⟨r :: M', ?_, List.IsChain.cons_cons hur_sees hchain', ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ir, rfl⟩
      · exact hM' x hx'
    · rw [List.cons_append, List.cons_append, pathLength_cons_cons, ← List.cons_append]
      linarith

/-! ### Visibility-graph shortest paths and geodesic convexity of `V(P, y)` -/

/-- Every point in `polyRegion poly` sees at least one vertex of `poly`. -/
theorem exists_vertex_visible {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (hccw : IsCCW poly) {p : ℂ} (hp : p ∈ polyRegion poly) :
    ∃ i : Fin n, Sees poly p (poly i) := by
  by_cases hbd : p ∈ poly.boundary ℝ
  · obtain ⟨e, hpe⟩ := mem_iUnion.mp hbd
    rw [Polygon.edgeSet_eq_image_edgePath] at hpe
    obtain ⟨s, hsI, rfl⟩ := hpe
    refine ⟨e, sees_iff.mpr ?_⟩
    have hγ : ∀ u : ℝ, poly.edgePath ℝ e u = (1 - u) • poly e + u • poly (nextVertex e) :=
      fun u => AffineMap.lineMap_apply_module _ _ _
    have hmem_seg : poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) :=
      ⟨1 - s, s, sub_nonneg.mpr hsI.2, hsI.1, by ring, (hγ s).symm⟩
    have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      rw [hγ b]
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
    exact ((convex_segment (poly e) (poly (nextVertex e))).segment_subset hmem_seg
      (left_mem_segment ℝ _ _)).trans (hsub_edge.trans (edgeSet_subset_polyRegion poly e))
  · -- Shoot a ray from `p` horizontally right until hitting `poly.boundary ℝ` at `x` on edge `e`.
    let T := {t : ℝ | 0 ≤ t ∧ p + t • (1 : ℂ) ∈ polyRegion poly}
    have hTne : T.Nonempty := ⟨0, le_rfl, by simpa using hp⟩
    have hTbdd : BddAbove T := by
      obtain ⟨R, hR⟩ := (isCompact_polyRegion hs).isBounded.subset_closedBall p
      refine ⟨R + 1, fun t ht => ?_⟩
      have hdist := Metric.mem_closedBall.mp (hR ht.2)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg ht.1] at hdist
      linarith
    have hTclosed : IsClosed T :=
      isClosed_Ici.inter ((isClosed_polyRegion hs).preimage (by fun_prop))
    set t₀ := sInf {t : ℝ | 0 ≤ t ∧ p + t • (1 : ℂ) ∈ poly.boundary ℝ}
    -- Simpler: use the first exit `t₁ = sSup {t ≥ 0 | ∀ s ∈ [0, t], p + s ∈ polyRegion poly}`.
    let U := {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • (1 : ℂ))}
    have hUne : U.Nonempty := ⟨0, le_rfl, by simpa using sees_self_iff.mpr hp⟩
    have hUbdd : BddAbove U := by
      obtain ⟨R, hR⟩ := hTbdd
      exact ⟨R, fun t ht => hR ⟨ht.1, ht.2.right_mem⟩⟩
    have hUclosed : IsClosed U := by
      have hcont : Continuous (fun t : ℝ => p + t • (1 : ℂ)) := by fun_prop
      have hUeq : U = Ici (0 : ℝ) ∩ (fun t : ℝ => p + t • (1 : ℂ)) ⁻¹' visibilityRegion poly p := by
        ext t; simp [U, mem_visibilityRegion_iff]
      rw [hUeq]
      exact isClosed_Ici.inter ((isClosed_visibilityRegion hs p).preimage hcont)
    set t₁ := sSup U
    have ht₁_mem : t₁ ∈ U := hUclosed.csSup_mem hUne hUbdd
    set x := p + t₁ • (1 : ℂ)
    have hpx : Sees poly p x := ht₁_mem.2
    have hx_bd : x ∈ poly.boundary ℝ := by
      rw [← frontier_polyRegion hs, frontier, (isClosed_polyRegion hs).closure_eq]
      refine ⟨hpx.right_mem, fun hint => ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
      have hstep : t₁ + r / 2 ∈ U := by
        refine ⟨by linarith [ht₁_mem.1], sees_iff.mpr ?_⟩
        intro z hz
        rw [segment_eq_image'] at hz
        obtain ⟨α, hα, rfl⟩ := hz
        dsimp only
        have hcalc : p + α • (p + (t₁ + r / 2) • (1 : ℂ) - p) =
            p + (α * (t₁ + r / 2)) • (1 : ℂ) := by module
        rw [hcalc]
        by_cases hle : α * (t₁ + r / 2) ≤ t₁
        · have hmem_seg : p + (α * (t₁ + r / 2)) • (1 : ℂ) ∈ segment ℝ p x := by
            by_cases ht10 : t₁ = 0
            · have : α * (t₁ + r / 2) = 0 := le_antisymm (ht10 ▸ hle)
                (mul_nonneg hα.1 (by linarith [ht₁_mem.1]))
              rw [this, zero_smul, add_zero]; exact left_mem_segment ℝ p x
            · have ht1pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (Ne.symm ht10)
              rw [segment_eq_image']
              refine ⟨α * (t₁ + r / 2) / t₁, ⟨div_nonneg (mul_nonneg hα.1 (by linarith)) ht1pos.le,
                (div_le_one ht1pos).mpr hle⟩, ?_⟩
              dsimp only [x]; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht1pos.ne']
          exact hpx.segment_subset hmem_seg
        · apply interior_subset (hball _)
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : p + (α * (t₁ + r / 2)) • (1 : ℂ) - x =
              (α * (t₁ + r / 2) - t₁) • (1 : ℂ) := by dsimp only [x]; module
          rw [hsub, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
          nlinarith [hα.2, ht₁_mem.1, hr]
      have := le_csSup hUbdd hstep
      linarith
    obtain ⟨e, hxe⟩ := mem_iUnion.mp hx_bd
    set v := poly e
    have hxv : Sees poly x v := by
      have hγ : ∀ u : ℝ, poly.edgePath ℝ e u = (1 - u) • v + u • poly (nextVertex e) :=
        fun u => AffineMap.lineMap_apply_module _ _ _
      have hxe' := hxe
      rw [Polygon.edgeSet_eq_image_edgePath] at hxe'
      obtain ⟨s, hsI, hse⟩ := hxe'
      have hx_seg : x ∈ segment ℝ v (poly (nextVertex e)) :=
        ⟨1 - s, s, sub_nonneg.mpr hsI.2, hsI.1, by ring, (hγ s).symm.trans hse⟩
      have hsub_edge : segment ℝ v (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
        rintro z ⟨a, b, ha, hb, hab, rfl⟩
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        rw [hγ b]
        have ha1 : a = 1 - b := by linarith
        rw [ha1]
      exact sees_iff.mpr (((convex_segment v (poly (nextVertex e))).segment_subset
        hx_seg (left_mem_segment ℝ _ _)).trans (hsub_edge.trans (edgeSet_subset_polyRegion poly e)))
    by_cases hcol : orient p x v = 0
    · -- If `p, x, v` are collinear, either `x ∈ [p, v]` or `p ∈ [x, v]` or `v ∈ [p, x]`:
      -- in all cases `[p, v] ⊆ [p, x] ∪ [x, v] ⊆ polyRegion poly`!
      refine ⟨e, sees_iff.mpr ?_⟩
      have hxne : x ≠ p := fun heq => hbd (heq ▸ hx_bd)
      have hcol' : ∃ lam : ℝ, v - p = lam • (x - p) := by
        simp only [orient_eq_cross, cross_eq_re_im] at hcol
        have hxp : x - p ≠ 0 := sub_ne_zero.mpr hxne
        have hxp_im : (x - p).im = 0 := by
          dsimp only [x]; simp [Complex.real_smul]
        have hxp_re : (x - p).re ≠ 0 := fun hre => hxp (Complex.ext hre hxp_im)
        have hvp_im : (v - p).im = 0 := by
          rw [hxp_im, zero_mul, sub_zero] at hcol
          exact (mul_eq_zero.mp hcol).resolve_left hxp_re
        refine ⟨(v - p).re / (x - p).re, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hxp_re).symm
        · simp only [Complex.smul_im, smul_eq_mul, hxp_im, mul_zero, hvp_im]
      obtain ⟨lam, hlam⟩ := hcol'
      have hvp : v = p + lam • (x - p) := by rw [← hlam]; abel
      intro z hz
      rw [segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz
      change p + s • (v - p) ∈ polyRegion poly
      rw [hvp, add_sub_cancel_left, smul_smul]
      by_cases h1 : 0 ≤ s * lam ∧ s * lam ≤ 1
      · exact hpx.segment_subset (segment_eq_image' ℝ p x ▸ ⟨s * lam, h1, rfl⟩)
      · have hmem_xv : p + (s * lam) • (x - p) ∈ segment ℝ x v := by
          rw [hvp]
          by_cases hlam1 : 1 ≤ lam
          · have hgt1 : 1 < s * lam := by
              by_contra hle; exact h1 ⟨mul_nonneg hsI.1 (by linarith), not_lt.mp hle⟩
            have hden : 0 < lam - 1 := by nlinarith [hsI.2]
            rw [segment_eq_image']
            refine ⟨(s * lam - 1) / (lam - 1), ⟨div_nonneg (by linarith) hden.le,
              (div_le_one hden).mpr (by nlinarith [hsI.2])⟩, ?_⟩
            dsimp only
            have hsub : p + lam • (x - p) - x = (lam - 1) • (x - p) := by module
            rw [hsub, smul_smul, div_mul_cancel₀ _ hden.ne']; module
          · have hlam0 : lam < 0 := by
              by_contra hnn; push Not at hnn
              exact h1 ⟨mul_nonneg hsI.1 hnn, by nlinarith [hsI.1, hsI.2]⟩
            have hden : 0 < 1 - lam := by linarith
            rw [segment_eq_image']
            refine ⟨(1 - s * lam) / (1 - lam), ⟨div_nonneg (by nlinarith [hsI.1]) hden.le,
              (div_le_one hden).mpr (by nlinarith [hsI.1, hsI.2])⟩, ?_⟩
            dsimp only
            have hsub : p + lam • (x - p) - x = (-(1 - lam)) • (x - p) := by module
            rw [hsub, smul_smul, mul_neg, div_mul_cancel₀ _ hden.ne']; module
        exact hxv.segment_subset hmem_xv
    · -- Non-collinear `△ p x v`: since `x` is in the interior of edge `e` (otherwise `x = v` or
      -- `x = poly (nextVertex e)` and `p` already sees a vertex!), `x` satisfies the corner
      -- condition!
      by_cases hxe1 : x = poly e
      · exact ⟨e, hxe1 ▸ hpx⟩
      by_cases hxe2 : x = poly (nextVertex e)
      · exact ⟨nextVertex e, hxe2 ▸ hpx⟩
      rw [Polygon.edgeSet_eq_image_edgePath] at hxe
      obtain ⟨s, hsIcc, hse⟩ := hxe
      have hs0 : 0 < s := lt_of_le_of_ne hsIcc.1 fun h0 =>
        hxe1 (by rw [← hse, ← h0]; simp [Polygon.edgePath])
      have hs1 : s < 1 := lt_of_le_of_ne hsIcc.2 fun h1 =>
        hxe2 (by rw [← hse, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
      have htIoo : (e.val : ℝ) + s ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hbp : poly.boundaryParam ((e.val : ℝ) + s) = x := by
        rw [poly.boundaryParam_natCast_add e hsIcc, hse]
      obtain ⟨ε, hε, hleft, _⟩ := exists_ball_edge_halfdisks hs hccw e htIoo
      rw [hbp] at hleft
      have hcp : 0 ≤ cross (poly (nextVertex e) - poly e) (p - poly e) :=
        sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo (hbp ▸ hpx)
      have hcx : cross (poly (nextVertex e) - poly e) (x - poly e) = 0 := by
        rw [← hse, Polygon.edgePath, AffineMap.lineMap_apply_module', add_sub_cancel_right]
        change cross (poly (nextVertex e) - poly e) (s • (poly (nextVertex e) - poly e)) = 0
        rw [cross_smul_right, cross_self, mul_zero]
      have hcp_pos : 0 < cross (poly (nextVertex e) - poly e) (p - poly e) := by
        refine lt_of_le_of_ne hcp fun h0 => hcol ?_
        have h1 : x - v = s • (poly (nextVertex e) - poly e) := by
          dsimp only [v]
          have hline : poly.edgePath ℝ e s = (1 - s) • poly e + s • poly (nextVertex e) :=
            AffineMap.lineMap_apply_module _ _ _
          rw [← hse, hline]; module
        have h2 : orient p x v = -cross (x - v) (p - v) := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        rw [h2, h1, cross_smul_left]; dsimp only [v]; rw [← h0, mul_zero, neg_zero]
      have hcorner : ∃ ε' > 0, Metric.ball x ε' ∩ interior (convexHull ℝ ({p, x, v} : Set ℂ)) ⊆
          polyRegion poly := by
        refine ⟨ε, hε, fun z hz => ?_⟩
        have hz_int : z ∈ polyInterior poly := hleft ⟨hz.1, by
          obtain ⟨_, _, _, hsum, hzcomb⟩ :=
            barycentric_of_mem_convexHull_triple hcol (interior_subset hz.2)
          set lp := orient z x v / orient p x v
          set lx := orient p z v / orient p x v
          set lv := orient p x z / orient p x v
          obtain ⟨hlp_pos, _, _⟩ := (mem_interior_convexHull_triple_iff hcol).mp hz.2
          have hzsub : z - poly e = lp • (p - poly e) + lx • (x - poly e) := by
            rw [← hzcomb]; dsimp only [v]
            have hpe : lp • p + lx • x + lv • poly e - poly e =
                lp • p + lx • x + lv • poly e - (lp + lx + lv) • poly e := by rw [hsum, one_smul]
            rw [hpe]; module
          rw [hzsub, cross_add_right, cross_smul_right, cross_smul_right, hcx, mul_zero, add_zero]
          exact mul_pos hlp_pos hcp_pos⟩
        rw [polyInterior_eq] at hz_int
        exact interior_subset hz_int
      obtain ⟨M, hM, hchain, _⟩ := shortcut_visPath_of_corner_in_polyRegion hs hccw _ p x v
        hpx hxv hcol hcorner le_rfl
      cases M with
      | nil =>
        exact ⟨e, by simpa using hchain⟩
      | cons m ms =>
        obtain ⟨im, rfl⟩ := hM m (by simp)
        exact ⟨im, List.IsChain.rel hchain⟩

/-- Visibility graph on `W = {p, q} ∪ range poly` connects any two points `p, q ∈ polyRegion poly`.
-/
theorem exists_visPath_in_vertices {n : ℕ} [NeZero n] (hn : 3 ≤ n) {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p q : ℂ}
    (hp : p ∈ polyRegion poly) (hq : q ∈ polyRegion poly) :
    ∃ L : List ℂ, L.Nodup ∧ (∀ x ∈ L, x = p ∨ x = q ∨ ∃ i : Fin n, x = poly i) ∧
      L.head? = some p ∧ L.getLast? = some q ∧ L.IsChain (Sees poly) := by
  -- First produce a (possibly non-`Nodup`) visibility chain from `p` to `q`, then loop-erase!
  suffices hraw : ∃ L : List ℂ, (∀ x ∈ L, x = p ∨ x = q ∨ ∃ i : Fin n, x = poly i) ∧
      L.head? = some p ∧ L.getLast? = some q ∧ L.IsChain (Sees poly) by
    -- Loop-erasure by strong induction on `L.length`.
    obtain ⟨L, hW, hhd, hlast, hch⟩ := hraw
    have hloop : ∀ k : ℕ, ∀ L : List ℂ, L.length ≤ k →
        (∀ x ∈ L, x = p ∨ x = q ∨ ∃ i : Fin n, x = poly i) →
        L.head? = some p → L.getLast? = some q → L.IsChain (Sees poly) →
        ∃ L' : List ℂ, L'.Nodup ∧ (∀ x ∈ L', x = p ∨ x = q ∨ ∃ i : Fin n, x = poly i) ∧
          L'.head? = some p ∧ L'.getLast? = some q ∧ L'.IsChain (Sees poly) := by
      intro k
      induction k with
      | zero =>
        intro L hlen _ hhd _ _
        have : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        simp [this] at hhd
      | succ k ih =>
        intro L hlen hW hhd hlast hch
        by_cases hnd : L.Nodup
        · exact ⟨L, hnd, hW, hhd, hlast, hch⟩
        · -- Find a repeated element and splice out the loop between its two occurrences.
          have hex : ∃ (a : ℂ) (l₁ l₂ l₃ : List ℂ), L = l₁ ++ a :: l₂ ++ a :: l₃ := by
            clear hW hhd hlast hch hlen
            induction L with
            | nil => exact absurd List.nodup_nil hnd
            | cons x xs ihxs =>
              rw [List.nodup_cons] at hnd
              by_cases hx : x ∈ xs
              · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
                exact ⟨x, [], l₂, l₃, by simp⟩
              · push Not at hnd
                obtain ⟨a, l₁, l₂, l₃, rfl⟩ := ihxs (hnd hx)
                exact ⟨a, x :: l₁, l₂, l₃, by simp⟩
          obtain ⟨a, l₁, l₂, l₃, rfl⟩ := hex
          set L' := l₁ ++ a :: l₃
          have hlt : L'.length ≤ k := by
            have : (l₁ ++ a :: l₂ ++ a :: l₃).length = l₁.length + l₂.length + l₃.length + 2 := by
              simp; omega
            have : L'.length = l₁.length + l₃.length + 1 := by simp [L']; omega
            omega
          have hW' : ∀ x ∈ L', x = p ∨ x = q ∨ ∃ i : Fin n, x = poly i := fun x hx =>
            hW x (by simp only [L', List.mem_append, List.mem_cons] at hx ⊢; tauto)
          have hhd' : L'.head? = some p := by
            cases l₁ with
            | nil => simpa [L'] using hhd
            | cons x xs => simpa [L'] using hhd
          have hlast' : L'.getLast? = some q := by
            have h1 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast? = (a :: l₃).getLast? := by
              rw [show l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) by simp,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            have h2 : L'.getLast? = (a :: l₃).getLast? :=
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
            rw [h2, ← h1]; exact hlast
          have hch' : L'.IsChain (Sees poly) := by
            have hch1 : (l₁ ++ [a]).IsChain (Sees poly) := by
              have hpref : l₁ ++ [a] <+: l₁ ++ a :: l₂ ++ a :: l₃ :=
                ⟨l₂ ++ a :: l₃, by simp⟩
              exact hch.prefix hpref
            have hch2 : (a :: l₃).IsChain (Sees poly) := by
              have hinf : a :: l₃ <:+: l₁ ++ a :: l₂ ++ a :: l₃ :=
                ⟨l₁ ++ a :: l₂, [], by simp⟩
              exact hch.infix hinf
            have heq : L' = l₁ ++ [a] ++ l₃ := by simp [L']
            cases l₃ with
            | nil => simpa [L'] using hch1
            | cons b bs =>
              rw [heq]
              refine hch1.append (hch2.tail) ?_
              intro x hx y hy
              have hx' : x = a := by simpa [eq_comm] using hx
              have hy' : y = b := by simpa [eq_comm] using hy
              rw [hx', hy']
              exact List.IsChain.rel hch2
          exact ih L' hlt hW' hhd' hlast' hch'
    exact hloop L.length L le_rfl hW hhd hlast hch
  obtain ⟨ip, hip⟩ := exists_vertex_visible hs hccw hp
  obtain ⟨iq, hiq⟩ := exists_vertex_visible hs hccw hq
  obtain ⟨T⟩ := exists_polygonTriangulation n poly hs hn
  -- Every vertex `poly i` lies in triangle `T.edgeOwner i`, and `T.dual` is connected!
  have hmem_owner : ∀ i : Fin n, i ∈ T.verts (T.edgeOwner i) := fun i =>
    (T.edge_endpoints_in_owner i).1
  have hwalk := T.dual_isTree.connected (T.edgeOwner ip) (T.edgeOwner iq)
  obtain ⟨W⟩ := hwalk
  -- Build a visibility chain of polygon vertices following `W`.
  have hwalk_chain : ∀ {t₁ t₂ : Fin (n - 2)} (w : T.dual.Walk t₁ t₂) (v₁ v₂ : Fin n),
      v₁ ∈ T.verts t₁ → v₂ ∈ T.verts t₂ →
      ∃ L : List ℂ, (∀ x ∈ L, ∃ i : Fin n, x = poly i) ∧
        L.head? = some (poly v₁) ∧ L.getLast? = some (poly v₂) ∧ L.IsChain (Sees poly) := by
    intro t₁ t₂ w
    induction w with
    | @nil u =>
      intro v₁ v₂ hv₁ hv₂
      have hsees : Sees poly (poly v₁) (poly v₂) := by
        have htri := T.tri_hull_subset u
        exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_image_of_mem poly hv₁))
          (subset_convexHull ℝ _ (mem_image_of_mem poly hv₂))).trans htri)
      exact ⟨[poly v₁, poly v₂], by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩,
        rfl, rfl, by simp [hsees]⟩
    | @cons a b c hadj w' ih =>
      intro v₁ v₂ hv₁ hv₂
      obtain ⟨u, _, _, _, _, _, hu_a, hu_b, _, _⟩ := T.cut_arc hadj
      obtain ⟨L', hL'W, hL'hd, hL'last, hL'ch⟩ := ih u v₂ hu_b hv₂
      have hsees : Sees poly (poly v₁) (poly u) := by
        have htri := T.tri_hull_subset a
        exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_image_of_mem poly hv₁))
          (subset_convexHull ℝ _ (mem_image_of_mem poly hu_a))).trans htri)
      refine ⟨poly v₁ :: L', ?_, rfl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨v₁, rfl⟩
        · exact hL'W x hx'
      · cases L' with
        | nil => simp at hL'hd
        | cons y ys => simpa using hL'last
      · cases L' with
        | nil => simp at hL'hd
        | cons y ys =>
          have hy : y = poly u := by simpa using hL'hd
          subst hy
          exact List.IsChain.cons_cons hsees hL'ch
  obtain ⟨M, hMW, hMhd, hMlast, hMch⟩ := hwalk_chain W ip iq (hmem_owner ip) (hmem_owner iq)
  refine ⟨p :: M ++ [q], ?_, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with (rfl | hM) | (rfl | hnil)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hMW x hM))
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (List.not_mem_nil hnil)
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · cases M with
    | nil => simp at hMhd
    | cons y ys =>
      have hy : y = poly ip := by simpa using hMhd
      subst hy
      have h1 : (p :: poly ip :: ys).IsChain (Sees poly) := List.IsChain.cons_cons hip hMch
      have hlist : p :: (poly ip :: ys) ++ [q] = (p :: poly ip :: ys) ++ [q] := rfl
      rw [hlist]
      refine h1.append (List.isChain_singleton q) ?_
      intro x hx z hz
      have hx' : x = poly iq := by
        have : (p :: poly ip :: ys).getLast? = (poly ip :: ys).getLast? := rfl
        rw [this, hMlast] at hx; simpa [eq_comm] using hx
      have hz' : z = q := by simpa [eq_comm] using hz
      rw [hx', hz']; exact hiq.symm

/-- Continuous piecewise-linear path tracing a nonempty list of points `L = [u₀, ..., u_m]`. -/
noncomputable def polyChainMap (L : List ℂ) (t : ℝ) : ℂ :=
  match L with
  | [] => 0
  | [x] => x
  | x :: y :: rest =>
    let m : ℕ := rest.length + 1
    let u : ℝ := t * (m : ℝ)
    if u ≤ 0 then x
    else if (m : ℝ) ≤ u then (y :: rest).getLast (List.cons_ne_nil _ _)
    else
      let idx := min ⌊u⌋₊ (m - 1)
      let s := u - (idx : ℝ)
      let a := (x :: y :: rest).getD idx x
      let b := (x :: y :: rest).getD (idx + 1) x
      (1 - s) • a + s • b

theorem polyChainMap_zero {p : ℂ} {xs : List ℂ} :
    polyChainMap (p :: xs) 0 = p := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [polyChainMap]

private theorem list_getD_eq_getElem {α : Type*} (L : List α) (i : ℕ) (d : α) (hi : i < L.length) :
    L.getD i d = L[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem polyChainMap_one {q : ℂ} {L : List ℂ} (hlast : L.getLast? = some q) :
    polyChainMap L 1 = q := by
  cases L with
  | nil => simp at hlast
  | cons x xs =>
    cases xs with
    | nil => simpa [polyChainMap] using hlast
    | cons y ys =>
      have hq : (y :: ys).getLast (List.cons_ne_nil _ _) = q := by
        simpa [List.getLast?_eq_some_getLast] using hlast
      have hmpos : (0 : ℝ) < ((ys.length + 1 : ℕ) : ℝ) := by positivity
      simp only [polyChainMap, one_mul, hq]
      rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hmpos),
        ite_eq_left_iff.mpr fun h => absurd le_rfl h]

theorem polyChainMap_eval_segment {x y : ℂ} {rest : List ℂ} {j : ℕ}
    (hj : j < rest.length + 1) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / ((rest.length + 1 : ℕ) : ℝ))
      (((j + 1 : ℕ) : ℝ) / ((rest.length + 1 : ℕ) : ℝ))) :
    let m := rest.length + 1
    let s := t * (m : ℝ) - (j : ℝ)
    polyChainMap (x :: y :: rest) t =
      (1 - s) • (x :: y :: rest).getD j x + s • (x :: y :: rest).getD (j + 1) x := by
  intro m s
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu_lo : (j : ℝ) ≤ t * (m : ℝ) := (div_le_iff₀ hmpos).mp ht.1
  have hu_hi : t * (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := (le_div_iff₀ hmpos).mp ht.2
  have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
  dsimp only [polyChainMap]
  by_cases h0 : t * (m : ℝ) ≤ 0
  · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (le_trans hu_lo h0))
    have hs0 : s = 0 := by dsimp only [s]; rw [hj0, Nat.cast_zero]; linarith
    rw [hj0, hs0]; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h h0]
    by_cases hm_eq : (m : ℝ) ≤ t * (m : ℝ)
    · rw [ite_eq_left_iff.mpr fun h => absurd hm_eq h]
      have hj_last : j + 1 = m := by
        have : m ≤ j + 1 := by exact_mod_cast (le_trans hm_eq hu_hi)
        omega
      have hs1 : s = 1 := by
        dsimp only [s]
        have : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj_last.symm
        linarith
      rw [hs1, sub_self, zero_smul, zero_add, one_smul]
      have hlen : (x :: y :: rest).length = m + 1 := by simp [m]
      rw [list_getD_eq_getElem _ _ _ (by omega)]
      have hlast : (y :: rest).getLast (List.cons_ne_nil _ _) =
          (x :: y :: rest)[m]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp [m]
      rw [hlast]
      exact congrArg (fun k => (x :: y :: rest)[k.1]'k.2)
        (Fin.ext hj_last.symm : (⟨m, by omega⟩ : Fin (x :: y :: rest).length) = ⟨j + 1, by omega⟩)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hm_eq]
      by_cases htop : t * (m : ℝ) = ((j + 1 : ℕ) : ℝ)
      · have hj1_lt : j + 1 < m := by
          by_contra hge; push Not at hge
          have : (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hge
          linarith
        have hfl : ⌊t * (m : ℝ)⌋₊ = j + 1 := by rw [htop, Nat.floor_natCast]
        have hmin : min ⌊t * (m : ℝ)⌋₊ (m - 1) = j + 1 := by rw [hfl]; omega
        have hs1 : s = 1 := by dsimp only [s]; rw [htop]; push_cast; ring
        rw [hmin, htop, hs1]; simp
      · have hlt : t * (m : ℝ) < (j : ℝ) + 1 := by
          push_cast at hu_hi htop; exact lt_of_le_of_ne hu_hi htop
        have hfl : ⌊t * (m : ℝ)⌋₊ = j :=
          (Nat.floor_eq_iff (by linarith)).mpr ⟨hu_lo, hlt⟩
        have hmin : min ⌊t * (m : ℝ)⌋₊ (m - 1) = j := by rw [hfl]; omega
        rw [hmin]

theorem continuous_polyChainMap (L : List ℂ) : Continuous (polyChainMap L) := by
  cases L with
  | nil => exact continuous_const
  | cons x xs =>
    cases xs with
    | nil => exact continuous_const
    | cons y ys =>
      set m := ys.length + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      -- Prove continuity via closed cover `Iic 0`, `Icc (j/m) ((j+1)/m)`, `Ici 1`.
      have hleft : ContinuousOn (polyChainMap (x :: y :: ys)) (Iic 0) := by
        refine (continuousOn_const (c := x)).congr fun t ht => ?_
        have htm : t * ((ys.length + 1 : ℕ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Set.mem_Iic.mp ht) hmpos.le
        dsimp only [polyChainMap]
        exact ite_eq_left_iff.mpr fun h => absurd htm h
      have hright : ContinuousOn (polyChainMap (x :: y :: ys)) (Ici 1) := by
        refine (continuousOn_const (c := (y :: ys).getLast (List.cons_ne_nil _ _))).congr
          fun t ht => ?_
        have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
        have h1 : ¬ t * ((ys.length + 1 : ℕ) : ℝ) ≤ 0 := not_le.mpr (by nlinarith)
        have h2 : ((ys.length + 1 : ℕ) : ℝ) ≤ t * ((ys.length + 1 : ℕ) : ℝ) := by nlinarith
        dsimp only [polyChainMap]
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_left_iff.mpr fun h => absurd h2 h]
      have hseg : ∀ j : Fin m, ContinuousOn (polyChainMap (x :: y :: ys))
          (Icc ((j.val : ℝ) / (m : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (m : ℝ))) := fun j => by
        refine Continuous.continuousOn (f := fun t : ℝ =>
          (1 - (t * (m : ℝ) - (j.val : ℝ))) • (x :: y :: ys).getD j.val x +
          (t * (m : ℝ) - (j.val : ℝ)) • (x :: y :: ys).getD (j.val + 1) x) (by fun_prop) |>.congr ?_
        intro t ht
        exact polyChainMap_eval_segment j.isLt ht
      -- Glue the finitely many closed intervals covering `ℝ`.
      have hcover : (Iic (0 : ℝ) ∪ Ici (1 : ℝ)) ∪
          ⋃ j : Fin m, Icc ((j.val : ℝ) / (m : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) = univ := by
        ext t; simp only [mem_union, mem_Iic, mem_Ici, mem_iUnion, mem_Icc, mem_univ, iff_true]
        by_cases h0 : t ≤ 0
        · exact Or.inl (Or.inl h0)
        by_cases h1 : 1 ≤ t
        · exact Or.inl (Or.inr h1)
        push Not at h0 h1
        right
        set j := ⌊t * (m : ℝ)⌋₊
        have hjlt : j < m := by
          have : t * (m : ℝ) < (m : ℝ) := by nlinarith
          exact (Nat.floor_lt (by positivity)).mpr this
        refine ⟨⟨j, hjlt⟩, (div_le_iff₀ hmpos).mpr (Nat.floor_le (by positivity)),
          (le_div_iff₀ hmpos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
      rw [← continuousOn_univ, ← hcover]
      refine ContinuousOn.union_of_isClosed
        (hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici)
        ?_ (isClosed_Iic.union isClosed_Ici) (isClosed_iUnion_of_finite fun _ => isClosed_Icc)
      -- Finite union of closed sets `Icc`.
      have hfin : ∀ S : Finset (Fin m), ContinuousOn (polyChainMap (x :: y :: ys))
          (⋃ j ∈ S, Icc ((j.val : ℝ) / (m : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (m : ℝ))) := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s _ ih =>
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
          exact (hseg a).union_of_isClosed ih isClosed_Icc
            (isClosed_biUnion_finset fun _ _ => isClosed_Icc)
      simpa using hfin Finset.univ

theorem polyChainMap_mem_segments {L : List ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hL : 2 ≤ L.length) :
    ∃ j : ℕ, ∃ hj : j + 1 < L.length,
      polyChainMap L t ∈ segment ℝ (L[j]'(by omega)) (L[j + 1]'hj) := by
  cases L with
  | nil => simp at hL
  | cons x xs =>
    cases xs with
    | nil => simp at hL
    | cons y ys =>
      set m := ys.length + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      by_cases h1 : t = 1
      · subst h1
        refine ⟨m - 1, by simp [m], ?_⟩
        have hev := polyChainMap_eval_segment (x := x) (y := y) (rest := ys) (j := m - 1)
          (by omega) ⟨by rw [div_le_one hmpos]; exact_mod_cast (by omega : m - 1 ≤ m),
            by rw [show m - 1 + 1 = m by omega, div_self hmpos.ne']⟩
        rw [hev]
        have hs : 1 * (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
          linarith
        rw [hs, sub_self, zero_smul, zero_add, one_smul,
          list_getD_eq_getElem _ _ _ (by simp [m])]
        exact right_mem_segment ℝ _ _
      · set j := ⌊t * (m : ℝ)⌋₊
        have htlt : t < 1 := lt_of_le_of_ne ht.2 h1
        have hjlt : j < m := (Nat.floor_lt (mul_nonneg ht.1 hmpos.le)).mpr (by nlinarith)
        have htIcc : t ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
          ⟨(div_le_iff₀ hmpos).mpr (Nat.floor_le (mul_nonneg ht.1 hmpos.le)),
           (le_div_iff₀ hmpos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
        refine ⟨j, by simp; omega, ?_⟩
        rw [polyChainMap_eval_segment hjlt htIcc]
        rw [list_getD_eq_getElem _ _ _ (by simp; omega),
          list_getD_eq_getElem _ _ _ (by simp; omega)]
        refine ⟨1 - (t * (m : ℝ) - (j : ℝ)), t * (m : ℝ) - (j : ℝ), ?_, ?_, by ring, rfl⟩
        · have := Nat.lt_floor_add_one (t * (m : ℝ)); linarith
        · have := Nat.floor_le (mul_nonneg ht.1 hmpos.le); linarith

end Papers.arxiv_2412_15053
