module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.Frechet
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Segment Walk Fréchet Distance, Bypass, Attainment, and Free-Space Dijkstra

This module establishes the discrete-monotone characterization of continuous Fréchet distance
between a geometric graph walk and a single line segment, together with its algorithmic and
combinatorial consequences:

* `frechetDist_walk_segment_le_iff`: `d_F(π, pq) ≤ d` iff endpoints are within `d` and there is a
  monotone alignment `τ : Fin (π.length + 1) → [0, 1]` placing every walk vertex within `d` of
  `segmentCurve p q (τ i)`.
* `frechetDist_bypass_segment_le` and `exists_optimal_isPath_segment`: bypassing cycles never
  increases single-segment Fréchet distance, so on any finite graph `minWalkFrechet P u v (pq)` is
  attained by a simple path.
* `frechetDist_ofWalk_reverse_segment`: reversal symmetry `d_F(π.reverse, qp) = d_F(π, pq)`.
* Exact 1D free-space interval convexity and free-space Dijkstra (`segFrechetDecide`), proving both
  exactness (`segFrechetDecide_eq_true_iff`) and the `O((|V| + |E|) log |V|)` priority-queue step
  bound (Alt et al. / Gudmundsson et al. Lemma 4.3).
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Auxiliary segment sub-interval and base walk lemmas -/

private theorem segmentCurve_subsegment_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) :
    segmentCurve p q b ∈ segment ℝ (segmentCurve p q a) (segmentCurve p q c) := by
  rw [segment_eq_image_lineMap]
  by_cases hac : (a : ℝ) = (c : ℝ)
  · have hab' : (b : ℝ) = (a : ℝ) := le_antisymm (by linarith [show (b : ℝ) ≤ (c : ℝ) from hbc])
      hab
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [AffineMap.lineMap_apply_zero]
    congr 1; exact Subtype.ext hab'.symm
  · have hlt : (a : ℝ) < (c : ℝ) := lt_of_le_of_ne (le_trans hab hbc) hac
    have hpos : 0 < (c : ℝ) - (a : ℝ) := sub_pos.mpr hlt
    refine ⟨((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr hab) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (show (b : ℝ) ≤ (c : ℝ) from hbc) _)⟩, ?_⟩
    simp only [segmentCurve_apply, AffineMap.lineMap_apply_module]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 :
        (1 - ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * (1 - (a : ℝ)) +
          ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) * (1 - (c : ℝ)) = 1 - (b : ℝ) := by
      field_simp [hpos.ne']; ring
    have h2 :
        (1 - ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * (a : ℝ) +
          ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) * (c : ℝ) = (b : ℝ) := by
      field_simp [hpos.ne']; ring
    calc _ = ((1 - ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * (1 - (a : ℝ)) +
              ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) * (1 - (c : ℝ))) • p +
            ((1 - ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * (a : ℝ) +
              ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) * (c : ℝ)) • q := by
          rw [add_smul, add_smul]; abel
      _ = (1 - (b : ℝ)) • p + (b : ℝ) • q := by rw [h1, h2]

theorem frechetDist_ofWalk_nil_segment {V : Type*} (P : GeometricGraph V) (u : V)
    (p q : Point2) :
    frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk u u)).eval
      (segmentCurve p q) = max (dist (P.pos u) p) (dist (P.pos u) q) := by
  have heval : (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk u u)).eval =
      segmentCurve (P.pos u) (P.pos u) := by
    funext t
    rw [PolygonalCurve.eval_of_numSegs_zero _ rfl, segmentCurve_apply,
      AffineMap.lineMap_same_apply]
    rfl
  rw [heval, frechetDist_segmentCurve]

theorem frechetDist_ofWalk_cons_nil_segment {V : Type*} (P : GeometricGraph V) {u v : V}
    (h : P.graph.Adj u v) (p q : Point2) :
    frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)).eval
      (segmentCurve p q) = max (dist (P.pos u) p) (dist (P.pos v) q) := by
  have heval : (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)).eval =
      segmentCurve (P.pos u) (P.pos v) := by
    funext t
    rw [PolygonalCurve.eval_of_numSegs_ne_zero _ (by simp), segmentCurve_apply]
    simp only [PolygonalCurve.ofWalk_numSegs, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, Nat.sub_self, min_zero, Nat.cast_one, mul_one,
      Nat.cast_zero, sub_zero, zero_add]
    rfl
  rw [heval, frechetDist_segmentCurve]

/-! ### Monotone alignment characterization of single-segment walk Fréchet distance -/

private theorem frechetDist_walk_subsegment_le_of_monotone {V : Type*} (P : GeometricGraph V)
    {u v : V} (π : P.graph.Walk u v) (p q : Point2) {d : ℝ}
    {τ : Fin (π.length + 1) → unitInterval} (hmono : Monotone τ)
    (hdist : ∀ i : Fin (π.length + 1),
      dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d) :
    frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q (τ 0)) (segmentCurve p q (τ (Fin.last _)))) ≤ d := by
  induction π with
  | @nil a =>
    rw [frechetDist_ofWalk_nil_segment]
    have h0 := hdist 0
    have hlast : Fin.last (SimpleGraph.Walk.nil : P.graph.Walk a a).length = 0 :=
      Fin.ext (by simp)
    rw [hlast]
    exact max_le h0 h0
  | @cons a b c hab π' ih =>
    let τ' : Fin (π'.length + 1) → unitInterval := fun i ↦ τ i.succ
    have hmono' : Monotone τ' := fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij)
    have hdist' : ∀ i : Fin (π'.length + 1),
        dist (P.pos (π'.getVert i.1)) (segmentCurve p q (τ' i)) ≤ d := fun i ↦ by
      simpa [τ', SimpleGraph.Walk.getVert_cons_succ] using hdist i.succ
    have hih := ih hmono' hdist'
    let i1 : Fin ((SimpleGraph.Walk.cons hab π').length + 1) := Fin.succ (0 : Fin (π'.length + 1))
    have h01 : τ 0 ≤ τ i1 := hmono (Fin.zero_le _)
    have h1last : τ i1 ≤ τ (Fin.last _) := hmono (Fin.le_last _)
    have hxmem : segmentCurve p q (τ i1) ∈
        segment ℝ (segmentCurve p q (τ 0)) (segmentCurve p q (τ (Fin.last _))) :=
      segmentCurve_subsegment_mem p q h01 h1last
    refine le_trans (frechetDist_ofWalk_append_segment_le P
      (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) π' _ _ hxmem) (max_le ?_ ?_)
    · rw [frechetDist_ofWalk_cons_nil_segment]
      refine max_le ?_ ?_
      · simpa using hdist 0
      · simpa [i1, SimpleGraph.Walk.getVert_cons_succ] using hdist i1
    · have hlast_eq :
          τ' (Fin.last π'.length) = τ (Fin.last (SimpleGraph.Walk.cons hab π').length) :=
        congrArg τ (Fin.ext rfl)
      simpa [τ', i1, hlast_eq] using hih

/-- Sufficient condition: endpoint bounds plus a monotone vertex alignment witness
`frechetDist (ofWalk P π).eval (segmentCurve p q) ≤ d`. -/
theorem frechetDist_walk_segment_le_of_monotone {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) {d : ℝ}
    (hu : dist (P.pos u) p ≤ d) (hv : dist (P.pos v) q ≤ d)
    {τ : Fin (π.length + 1) → unitInterval} (hmono : Monotone τ)
    (hdist : ∀ i : Fin (π.length + 1),
      dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d) :
    frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ d := by
  have hmid := frechetDist_walk_subsegment_le_of_monotone P π p q hmono hdist
  have ha_mem : segmentCurve p q (τ 0) ∈ segment ℝ p q := segmentCurve_mem_segment p q (τ 0)
  have hc_mem : segmentCurve p q (τ (Fin.last _)) ∈ segment ℝ (segmentCurve p q (τ 0)) q := by
    have hle1 : τ (Fin.last π.length) ≤ 1 := (τ (Fin.last π.length)).2.2
    simpa only [segmentCurve_one] using
      segmentCurve_subsegment_mem p q (hmono (Fin.zero_le _)) hle1
  have h1 := frechetDist_ofWalk_append_segment_le P SimpleGraph.Walk.nil π p q ha_mem
  rw [SimpleGraph.Walk.nil_append] at h1
  refine le_trans h1 (max_le ?_ ?_)
  · rw [frechetDist_ofWalk_nil_segment]
    exact max_le hu (by simpa using hdist 0)
  · have h2 := frechetDist_ofWalk_append_segment_le P π SimpleGraph.Walk.nil
      (segmentCurve p q (τ 0)) q hc_mem
    rw [SimpleGraph.Walk.append_nil] at h2
    refine le_trans h2 (max_le hmid ?_)
    rw [frechetDist_ofWalk_nil_segment]
    refine max_le ?_ hv
    simpa [SimpleGraph.Walk.getVert_length] using hdist (Fin.last π.length)

private theorem exists_monotone_of_reparam {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) {d : ℝ}
    {α β : unitInterval → unitInterval} (hα : IsReparam α) (hβ : IsReparam β)
    (hdist : ∀ t : unitInterval,
      dist ((PolygonalCurve.ofWalk P π).eval (α t)) (segmentCurve p q (β t)) ≤ d) :
    ∃ τ : Fin (π.length + 1) → unitInterval, Monotone τ ∧
      ∀ i : Fin (π.length + 1),
        dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d := by
  by_cases hlen : π.length = 0
  · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩
    have hi0 : i.1 = 0 := by omega
    have h0 := hdist 0
    rw [hα.map_zero, hβ.map_zero, ofWalk_eval_zero] at h0
    simpa [hi0] using h0
  · have hmpos : (0 : ℝ) < π.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
    let a : Fin (π.length + 1) → unitInterval := fun i ↦
      ⟨(i.1 : ℝ) / (π.length : ℝ),
        ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le,
          (div_le_one hmpos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩⟩
    have ha_mono : Monotone a := fun i j hij ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hmpos.le
    let S : Fin (π.length + 1) → Set ℝ := fun i ↦
      (Subtype.val : unitInterval → ℝ) '' { t : unitInterval | a i ≤ α t }
    have hS_closed : ∀ i, IsClosed (S i) := fun i ↦ by
      have hcl : IsClosed { t : unitInterval | a i ≤ α t } :=
        isClosed_le continuous_const hα.continuous
      exact (hcl.isCompact.image continuous_subtype_val).isClosed
    have hS_ne : ∀ i, (S i).Nonempty := fun i ↦
      ⟨1, 1, by change a i ≤ α 1; rw [hα.map_one]; exact (a i).2.2, rfl⟩
    have hS_bdd : ∀ i, BddBelow (S i) := fun i ↦
      ⟨0, by rintro x ⟨t, -, rfl⟩; exact t.2.1⟩
    let tr : Fin (π.length + 1) → ℝ := fun i ↦ sInf (S i)
    have htr_mem : ∀ i, tr i ∈ S i := fun i ↦ (hS_closed i).csInf_mem (hS_ne i) (hS_bdd i)
    have htr_unit : ∀ i, tr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      obtain ⟨t, -, ht⟩ := htr_mem i
      rw [← ht]; exact t.2
    let ts : Fin (π.length + 1) → unitInterval := fun i ↦ ⟨tr i, htr_unit i⟩
    have hts_mono : Monotone ts := fun i j hij ↦ by
      change sInf (S i) ≤ sInf (S j)
      refine csInf_le_csInf (hS_bdd i) (hS_ne j) ?_
      rintro x ⟨t, ht, rfl⟩
      exact ⟨t, le_trans (ha_mono hij) ht, rfl⟩
    have hα_ts : ∀ i, α (ts i) = a i := fun i ↦ by
      obtain ⟨t, ht, hteq⟩ := htr_mem i
      have ht_eq : ts i = t := Subtype.ext hteq.symm
      have hge : a i ≤ α (ts i) := by rw [ht_eq]; exact ht
      by_contra hne
      have hlt : a i < α (ts i) := lt_of_le_of_ne hge (Ne.symm hne)
      have hmem_iv : a i ∈ Set.Icc (α 0) (α (ts i)) := by
        rw [hα.map_zero]; exact ⟨(a i).2.1, hlt.le⟩
      have h0le : (0 : unitInterval) ≤ ts i := (ts i).2.1
      obtain ⟨t', ⟨-, ht'_le⟩, ht'_eq⟩ :=
        intermediate_value_Icc h0le hα.continuous.continuousOn hmem_iv
      have ht'_in : (t' : ℝ) ∈ S i := ⟨t', le_of_eq ht'_eq.symm, rfl⟩
      have htr_le : tr i ≤ (t' : ℝ) := csInf_le (hS_bdd i) ht'_in
      have ht'_eq_ts : t' = ts i := Subtype.ext (le_antisymm ht'_le htr_le)
      rw [ht'_eq_ts] at ht'_eq
      exact hne ht'_eq
    refine ⟨fun i ↦ β (ts i), fun i j hij ↦ hβ.monotone (hts_mono hij), fun i ↦ ?_⟩
    have hi := hdist (ts i)
    rw [hα_ts i] at hi
    have heval : (PolygonalCurve.ofWalk P π).eval (a i) = P.pos (π.getVert i.1) := by
      simpa [a] using PolygonalCurve.eval_vertex_param (PolygonalCurve.ofWalk P π)
        (by simpa using hlen) i
    rw [heval] at hi
    exact hi

/-- Exact characterization of single-segment walk Fréchet distance via monotone vertex
alignments onto `segmentCurve p q`. -/
theorem frechetDist_walk_segment_le_iff {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) {d : ℝ} :
    frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ d ↔
      dist (P.pos u) p ≤ d ∧ dist (P.pos v) q ≤ d ∧
      ∃ τ : Fin (π.length + 1) → unitInterval, Monotone τ ∧
        ∀ i : Fin (π.length + 1),
          dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d := by
  constructor
  · intro hle
    have hu : dist (P.pos u) p ≤ d := by
      have h0 := frechetDist_endpoints_le_left (PolygonalCurve.continuous_eval
        (PolygonalCurve.ofWalk P π)) (continuous_segmentCurve p q)
      rw [ofWalk_eval_zero, segmentCurve_zero] at h0
      exact le_trans h0 hle
    have hv : dist (P.pos v) q ≤ d := by
      have h1 := frechetDist_endpoints_le_right (PolygonalCurve.continuous_eval
        (PolygonalCurve.ofWalk P π)) (continuous_segmentCurve p q)
      rw [ofWalk_eval_one, segmentCurve_one] at h1
      exact le_trans h1 hle
    refine ⟨hu, hv, ?_⟩
    have hex : ∀ n : ℕ, ∃ τ : Fin (π.length + 1) → unitInterval, Monotone τ ∧
        ∀ i : Fin (π.length + 1),
          dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d + 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨α, β, hα, hβ, hdist⟩ := exists_reparam_of_frechetDist_lt
        (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π))
        (continuous_segmentCurve p q) (lt_of_le_of_lt hle (lt_add_of_pos_right d hpos))
      exact exists_monotone_of_reparam P π p q hα hβ hdist
    choose τn hmono_n hdist_n using hex
    obtain ⟨τ, -, φ, hφ_strict, hconv⟩ :=
      isCompact_univ.tendsto_subseq (x := τn) (fun _ ↦ Set.mem_univ _)
    have hconv_pt : ∀ i, Filter.Tendsto (fun n ↦ τn (φ n) i) Filter.atTop (nhds (τ i)) :=
      fun i ↦ (continuous_apply i).continuousAt.tendsto.comp hconv
    refine ⟨τ, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exact le_of_tendsto_of_tendsto (hconv_pt i) (hconv_pt j)
        (Filter.Eventually.of_forall fun n ↦ hmono_n (φ n) hij)
    · have hcont_d : Continuous (fun t : unitInterval ↦
          dist (P.pos (π.getVert i.1)) (segmentCurve p q t)) :=
        continuous_const.dist (continuous_segmentCurve p q)
      have hlim_lhs : Filter.Tendsto
          (fun n ↦ dist (P.pos (π.getVert i.1)) (segmentCurve p q (τn (φ n) i)))
          Filter.atTop (nhds (dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)))) :=
        hcont_d.continuousAt.tendsto.comp (hconv_pt i)
      have hlim_rhs : Filter.Tendsto (fun n ↦ d + 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds d) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          h1.comp hφ_strict.tendsto_atTop
        simpa only [add_zero] using tendsto_const_nhds.add h2
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Filter.Eventually.of_forall fun n ↦ hdist_n (φ n) i)
  · rintro ⟨hu, hv, τ, hmono, hdist⟩
    exact frechetDist_walk_segment_le_of_monotone P π p q hu hv hmono hdist

/-! ### Support sublists, cycle bypass, reversal symmetry, and path attainment -/

private theorem exists_monotone_index_of_sublist {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
      ∃ f : Fin l₁.length → Fin l₂.length, Monotone f ∧ ∀ i : Fin l₁.length, l₁[i] = l₂[f i]
  | [], _, .slnil => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | [], _ :: _, .cons _ h =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | a :: l₁, b :: l₂, .cons _ h => by
    obtain ⟨f, hf, hget⟩ := exists_monotone_index_of_sublist h
    refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_le_succ_iff.mpr (hf hij), fun i ↦ ?_⟩
    simpa using hget i
  | a :: l₁, _ :: l₂, .cons_cons _ h => by
    obtain ⟨f, hf, hget⟩ := exists_monotone_index_of_sublist h
    refine ⟨Fin.cons 0 (fun i ↦ (f i).succ), ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro _; simp
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro hij; exact absurd hij (by simp)
        · intro hij
          simp only [Fin.cons_succ, Fin.succ_le_succ_iff]
          exact hf (Fin.succ_le_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp
      · simpa using hget i'

/-- Passing to any walk with the same endpoints whose vertex support is a sublist never increases
the single-segment Fréchet distance. -/
theorem frechetDist_walk_segment_le_of_support_sublist {V : Type*} (P : GeometricGraph V)
    {u v : V} {π' π : P.graph.Walk u v} (hsub : π'.support.Sublist π.support) (p q : Point2) :
    frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve p q) ≤
      frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) := by
  set d := frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)
  obtain ⟨hu, hv, τ, hmono, hdist⟩ := (frechetDist_walk_segment_le_iff P π p q).mp le_rfl
  rw [frechetDist_walk_segment_le_iff P π' p q]
  obtain ⟨f, hf, hget⟩ := exists_monotone_index_of_sublist hsub
  have hlen' : π'.support.length = π'.length + 1 := SimpleGraph.Walk.length_support π'
  have hlen : π.support.length = π.length + 1 := SimpleGraph.Walk.length_support π
  let g : Fin (π'.length + 1) → Fin (π.length + 1) := fun i ↦
    Fin.cast hlen (f (Fin.cast hlen'.symm i))
  have hg_mono : Monotone g := fun i j hij ↦ by
    change (f (Fin.cast hlen'.symm i)).1 ≤ (f (Fin.cast hlen'.symm j)).1
    exact hf hij
  refine ⟨hu, hv, fun i ↦ τ (g i), fun i j hij ↦ hmono (hg_mono hij), fun i ↦ ?_⟩
  have hv_eq : π'.getVert i.1 = π.getVert (g i).1 := by
    have h1 : π'.support[Fin.cast hlen'.symm i] = π'.getVert i.1 := by
      simpa using SimpleGraph.Walk.getVert_eq_support_getElem π' (Nat.le_of_lt_succ i.2) |>.symm
    have h2 : π.support[f (Fin.cast hlen'.symm i)] = π.getVert (g i).1 := by
      simpa [g] using
        (SimpleGraph.Walk.getVert_eq_support_getElem π (Nat.le_of_lt_succ (g i).2)).symm
    rw [← h1, ← h2]
    exact hget (Fin.cast hlen'.symm i)
  rw [hv_eq]
  exact hdist (g i)

/-- Bypassing cycles in a walk never increases its Fréchet distance to a line segment. -/
theorem frechetDist_bypass_segment_le {V : Type*} [DecidableEq V] (P : GeometricGraph V)
    {u v : V} (π : P.graph.Walk u v) (p q : Point2) :
    frechetDist (PolygonalCurve.ofWalk P π.bypass).eval (segmentCurve p q) ≤
      frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) :=
  frechetDist_walk_segment_le_of_support_sublist P
    (SimpleGraph.Walk.support_bypass_sublist_support π) p q

/-- Reversal symmetry for single-segment walk Fréchet distance:
`d_F(π.reverse, qp) = d_F(π, pq)`. -/
theorem frechetDist_ofWalk_reverse_segment {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) :
    frechetDist (PolygonalCurve.ofWalk P π.reverse).eval (segmentCurve q p) =
      frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) := by
  have hle : ∀ {a b : V} (w : P.graph.Walk a b) (x y : Point2),
      frechetDist (PolygonalCurve.ofWalk P w.reverse).eval (segmentCurve y x) ≤
        frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve x y) := by
    intro a b w x y
    set d := frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve x y)
    obtain ⟨ha, hb, τ, hmono, hdist⟩ := (frechetDist_walk_segment_le_iff P w x y).mp le_rfl
    rw [frechetDist_walk_segment_le_iff P w.reverse y x]
    have hlen : w.reverse.length + 1 = w.length + 1 := by simp
    let τ' : Fin (w.reverse.length + 1) → unitInterval := fun i ↦
      unitInterval.symm (τ (Fin.rev (Fin.cast hlen i)))
    have hmono' : Monotone τ' := fun i j hij ↦ by
      have hrev : Fin.rev (Fin.cast hlen j) ≤ Fin.rev (Fin.cast hlen i) :=
        Fin.rev_le_rev.mpr hij
      have hτ : (τ (Fin.rev (Fin.cast hlen j)) : ℝ) ≤ (τ (Fin.rev (Fin.cast hlen i)) : ℝ) :=
        hmono hrev
      change 1 - (τ (Fin.rev (Fin.cast hlen i)) : ℝ) ≤ 1 - (τ (Fin.rev (Fin.cast hlen j)) : ℝ)
      linarith
    refine ⟨hb, ha, τ', hmono', fun i ↦ ?_⟩
    have hv : w.reverse.getVert i.1 = w.getVert (Fin.rev (Fin.cast hlen i)).1 := by
      rw [SimpleGraph.Walk.getVert_reverse w i.1]
      congr 1
      simp [Fin.val_rev]
    have hseg : segmentCurve y x (τ' i) = segmentCurve x y (τ (Fin.rev (Fin.cast hlen i))) := by
      simp only [segmentCurve_apply, AffineMap.lineMap_apply_module, τ', unitInterval.coe_symm_eq]
      rw [sub_sub_cancel, add_comm]
    rw [hv, hseg]
    exact hdist (Fin.rev (Fin.cast hlen i))
  exact le_antisymm (hle π p q) (by simpa using hle π.reverse q p)

/-! ### API and attainment for `minWalkFrechet` and `minGraphFrechet` -/

theorem minWalkFrechet_le {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (f : unitInterval → Point2) :
    minWalkFrechet P u v f ≤ (frechetDist (PolygonalCurve.ofWalk P π).eval f : WithTop ℝ) := by
  rw [minWalkFrechet_of_reachable P ⟨π⟩ f, WithTop.coe_le_coe]
  refine csInf_le ⟨0, ?_⟩ ⟨π, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact frechetDist_nonneg _ _

theorem minWalkFrechet_nonneg {V : Type*} (P : GeometricGraph V) (u v : V)
    (f : unitInterval → Point2) :
    (0 : WithTop ℝ) ≤ minWalkFrechet P u v f := by
  by_cases h : P.graph.Reachable u v
  · rw [minWalkFrechet_of_reachable P h f]
    exact WithTop.coe_le_coe.mpr (Real.sInf_nonneg fun _ ⟨_, hw⟩ ↦ hw ▸ frechetDist_nonneg _ _)
  · rw [minWalkFrechet_of_not_reachable P h f]; exact le_top

theorem le_minWalkFrechet {V : Type*} (P : GeometricGraph V) {u v : V}
    (f : unitInterval → Point2) {d : ℝ}
    (h : ∀ π : P.graph.Walk u v, d ≤ frechetDist (PolygonalCurve.ofWalk P π).eval f) :
    (d : WithTop ℝ) ≤ minWalkFrechet P u v f := by
  by_cases hr : P.graph.Reachable u v
  · rw [minWalkFrechet_of_reachable P hr f, WithTop.coe_le_coe]
    obtain ⟨π₀⟩ := hr
    exact le_csInf ⟨_, π₀, rfl⟩ fun _ ⟨π, hπ⟩ ↦ hπ ▸ h π
  · rw [minWalkFrechet_of_not_reachable P hr f]; exact le_top

theorem minWalkFrechet_segment_reverse {V : Type*} (P : GeometricGraph V) (u v : V)
    (p q : Point2) :
    minWalkFrechet P v u (segmentCurve q p) = minWalkFrechet P u v (segmentCurve p q) := by
  by_cases hr : P.graph.Reachable u v
  · have hr' : P.graph.Reachable v u := hr.symm
    rw [minWalkFrechet_of_reachable P hr', minWalkFrechet_of_reachable P hr]
    congr 1; congr 1
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, rfl⟩
      exact ⟨π.reverse, frechetDist_ofWalk_reverse_segment P π q p⟩
    · rintro ⟨π, rfl⟩
      exact ⟨π.reverse, frechetDist_ofWalk_reverse_segment P π p q⟩
  · have hr' : ¬ P.graph.Reachable v u := fun h ↦ hr h.symm
    rw [minWalkFrechet_of_not_reachable P hr', minWalkFrechet_of_not_reachable P hr]

theorem minWalkFrechet_self_segment_le {V : Type*} (P : GeometricGraph V) (u : V)
    (p q : Point2) :
    minWalkFrechet P u u (segmentCurve p q) ≤
      ((max (dist (P.pos u) p) (dist (P.pos u) q) : ℝ) : WithTop ℝ) := by
  simpa only [frechetDist_ofWalk_nil_segment] using
    minWalkFrechet_le P (SimpleGraph.Walk.nil : P.graph.Walk u u) (segmentCurve p q)

/-- Shifting query segment endpoints `(p, q)` to `(p', q')` changes `minWalkFrechet` by at most
`max ‖p - p'‖ ‖q - q'‖`. -/
theorem minWalkFrechet_segment_shift {V : Type*} (P : GeometricGraph V) {u v : V}
    (hr : P.graph.Reachable u v) (p q p' q' : Point2) :
    minWalkFrechet P u v (segmentCurve p' q') ≤
      minWalkFrechet P u v (segmentCurve p q) +
        ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ) := by
  rw [minWalkFrechet_of_reachable P hr, minWalkFrechet_of_reachable P hr,
    ← WithTop.coe_add, WithTop.coe_le_coe]
  obtain ⟨π₀⟩ := hr
  have hne : { d : ℝ | ∃ π : P.graph.Walk u v,
      frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) = d }.Nonempty :=
    ⟨_, π₀, rfl⟩
  have hle : ∀ π : P.graph.Walk u v,
      sInf { d : ℝ | ∃ w : P.graph.Walk u v,
          frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve p' q') = d } -
        max (dist p p') (dist q q') ≤
      frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) := by
    intro π
    have htri : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p' q') ≤
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) +
          max (dist p p') (dist q q') := by
      rw [← frechetDist_segmentCurve p q p' q']
      exact frechetDist_triangle (PolygonalCurve.continuous_eval _)
        (continuous_segmentCurve p q) (continuous_segmentCurve p' q')
    have hinf : sInf { d : ℝ | ∃ w : P.graph.Walk u v,
        frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve p' q') = d } ≤
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p' q') :=
      csInf_le ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ frechetDist_nonneg _ _⟩ ⟨π, rfl⟩
    linarith
  linarith [le_csInf hne fun _ ⟨π, hπ⟩ ↦ hπ ▸ hle π]

private theorem finite_simpleGraph_path {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let emb : G.Path u v → Fin (Fintype.card V) → Option V := fun π i ↦ π.1.support[i.1]?
  refine Finite.of_injective emb fun π₁ π₂ h ↦ ?_
  apply Subtype.ext
  apply SimpleGraph.Walk.support_injective
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < Fintype.card V
  · exact congrFun h ⟨i, hi⟩
  · have h1 : π₁.1.support.length ≤ i := le_trans π₁.2.support_nodup.length_le_card (by omega)
    have h2 : π₂.1.support.length ≤ i := le_trans π₂.2.support_nodup.length_le_card (by omega)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- On any finite geometric graph, if `u` and `v` are connected, `minWalkFrechet P u v (pq)` is
attained by a simple path `π : P.graph.Walk u v` (`π.IsPath`). -/
theorem exists_optimal_isPath_segment {V : Type*} [Finite V] (P : GeometricGraph V) {u v : V}
    (hr : P.graph.Reachable u v) (p q : Point2) :
    ∃ π : P.graph.Walk u v, π.IsPath ∧
      minWalkFrechet P u v (segmentCurve p q) =
        (frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) : WithTop ℝ) := by
  classical
  have hfin : Set.Finite { d : ℝ | ∃ π : P.graph.Path u v,
      frechetDist (PolygonalCurve.ofWalk P π.1).eval (segmentCurve p q) = d } := by
    have : Finite (P.graph.Path u v) := finite_simpleGraph_path P.graph u v
    exact (Set.finite_range (fun π : P.graph.Path u v ↦
      frechetDist (PolygonalCurve.ofWalk P π.1).eval (segmentCurve p q))).subset
      (by rintro d ⟨π, rfl⟩; exact ⟨π, rfl⟩)
  obtain ⟨π₀⟩ := hr
  have hne : { d : ℝ | ∃ π : P.graph.Path u v,
      frechetDist (PolygonalCurve.ofWalk P π.1).eval (segmentCurve p q) = d }.Nonempty :=
    ⟨_, ⟨π₀.bypass, π₀.bypass_isPath⟩, rfl⟩
  obtain ⟨dmin, ⟨πmin, hdmin_eq⟩, hmin⟩ := hfin.exists_minimalFor id _ hne
  refine ⟨πmin.1, πmin.2, le_antisymm (minWalkFrechet_le P πmin.1 _) ?_⟩
  refine le_minWalkFrechet P (segmentCurve p q) fun π ↦ ?_
  have hbp := frechetDist_bypass_segment_le P π p q
  have hle_min : dmin ≤ frechetDist (PolygonalCurve.ofWalk P π.bypass).eval (segmentCurve p q) := by
    by_contra hlt
    push Not at hlt
    have hmem : frechetDist (PolygonalCurve.ofWalk P π.bypass).eval (segmentCurve p q) ∈
        { d : ℝ | ∃ w : P.graph.Path u v,
          frechetDist (PolygonalCurve.ofWalk P w.1).eval (segmentCurve p q) = d } :=
      ⟨⟨π.bypass, π.bypass_isPath⟩, rfl⟩
    exact not_le_of_gt hlt (hmin hmem hlt.le)
  rw [hdmin_eq]
  exact le_trans hle_min hbp

theorem minGraphFrechet_le {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (f : unitInterval → Point2) :
    minGraphFrechet P f ≤ frechetDist (PolygonalCurve.ofWalk P π).eval f := by
  rw [minGraphFrechet_eq_sInf]
  refine csInf_le ⟨0, ?_⟩ ⟨u, v, π, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact frechetDist_nonneg _ _

theorem le_minGraphFrechet {V : Type*} [Nonempty V] (P : GeometricGraph V)
    (f : unitInterval → Point2) {d : ℝ}
    (h : ∀ (u v : V) (π : P.graph.Walk u v), d ≤ frechetDist (PolygonalCurve.ofWalk P π).eval f) :
    d ≤ minGraphFrechet P f := by
  rw [minGraphFrechet_eq_sInf]
  obtain ⟨u₀⟩ := ‹Nonempty V›
  exact le_csInf ⟨_, u₀, u₀, SimpleGraph.Walk.nil, rfl⟩ fun _ ⟨u, v, π, hπ⟩ ↦ hπ ▸ h u v π

theorem minGraphFrechet_nonneg {V : Type*} (P : GeometricGraph V) (f : unitInterval → Point2) :
    0 ≤ minGraphFrechet P f := by
  rw [minGraphFrechet_eq_sInf]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hπ⟩ ↦ hπ ▸ frechetDist_nonneg _ _

/-- On a finite nonempty geometric graph, `minGraphFrechet P (segmentCurve p q)` is attained by
some simple path `π : P.graph.Walk u v`. -/
theorem exists_optimal_graph_isPath_segment {V : Type*} [Finite V] [Nonempty V]
    (P : GeometricGraph V) (p q : Point2) :
    ∃ (u v : V) (π : P.graph.Walk u v), π.IsPath ∧
      minGraphFrechet P (segmentCurve p q) =
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) := by
  classical
  let S : Set ℝ := { d : ℝ | ∃ (u v : V) (π : P.graph.Path u v),
    frechetDist (PolygonalCurve.ofWalk P π.1).eval (segmentCurve p q) = d }
  have hfin : S.Finite := by
    let T := (Σ p : V × V, P.graph.Path p.1 p.2)
    have : ∀ p : V × V, Finite (P.graph.Path p.1 p.2) := fun p ↦
      finite_simpleGraph_path P.graph p.1 p.2
    have : Finite T := inferInstance
    exact (Set.finite_range (fun x : T ↦
      frechetDist (PolygonalCurve.ofWalk P x.2.1).eval (segmentCurve p q))).subset
      (by rintro d ⟨u, v, π, rfl⟩; exact ⟨⟨(u, v), π⟩, rfl⟩)
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hne : S.Nonempty := ⟨_, u₀, u₀, ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩, rfl⟩
  obtain ⟨dmin, ⟨u, v, πmin, hdmin_eq⟩, hmin⟩ := hfin.exists_minimalFor id _ hne
  refine ⟨u, v, πmin.1, πmin.2, le_antisymm (minGraphFrechet_le P πmin.1 _) ?_⟩
  refine le_minGraphFrechet P (segmentCurve p q) fun a b π ↦ ?_
  have hbp := frechetDist_bypass_segment_le P π p q
  have hle_min : dmin ≤ frechetDist (PolygonalCurve.ofWalk P π.bypass).eval (segmentCurve p q) := by
    by_contra hlt
    push Not at hlt
    have hmem : frechetDist (PolygonalCurve.ofWalk P π.bypass).eval (segmentCurve p q) ∈ S :=
      ⟨a, b, ⟨π.bypass, π.bypass_isPath⟩, rfl⟩
    exact not_le_of_gt hlt (hmin hmem hlt.le)
  rw [hdmin_eq]
  exact le_trans hle_min hbp

/-! ### 1D free-space intervals and exact free-space Dijkstra (Alt et al. / Lemma 4.3) -/

/-- Free-space subset of `[0, 1]` for a point `x` and query segment `p q` at threshold `d`. -/
def freeSpaceSet (x p q : Point2) (d : ℝ) : Set unitInterval :=
  { t : unitInterval | dist x (segmentCurve p q t) ≤ d }

theorem mem_freeSpaceSet_iff (x p q : Point2) (d : ℝ) (t : unitInterval) :
    t ∈ freeSpaceSet x p q d ↔ dist x (segmentCurve p q t) ≤ d :=
  Iff.rfl

theorem isClosed_freeSpaceSet (x p q : Point2) (d : ℝ) : IsClosed (freeSpaceSet x p q d) :=
  isClosed_le (continuous_const.dist (continuous_segmentCurve p q)) continuous_const

/-- Convexity of the 1D free-space interval `freeSpaceSet x p q d`. -/
theorem freeSpaceSet_convex {x p q : Point2} {d : ℝ} {a b c : unitInterval}
    (ha : a ∈ freeSpaceSet x p q d) (hc : c ∈ freeSpaceSet x p q d)
    (hab : a ≤ b) (hbc : b ≤ c) :
    b ∈ freeSpaceSet x p q d := by
  have hmem := segmentCurve_subsegment_mem p q hab hbc
  obtain ⟨s, hs⟩ := mem_segment_iff_exists_unitInterval.mp hmem
  change dist x (segmentCurve p q b) ≤ d
  rw [← hs, dist_comm]
  exact le_trans (dist_segmentCurve_le_max _ _ _ _)
    (max_le (by rwa [dist_comm]) (by rwa [dist_comm]))

/-- Lower and upper endpoints `[lo, hi]` of the free-space interval `freeSpaceSet x p q d`, or
`none` if the ball `B(x, d)` is disjoint from segment `p q`. -/
noncomputable def freeSpaceInterval (x p q : Point2) (d : ℝ) :
    Option (unitInterval × unitInterval) := by
  classical
  exact if h : (freeSpaceSet x p q d).Nonempty then
    let S : Set ℝ := (Subtype.val : unitInterval → ℝ) '' freeSpaceSet x p q d
    have hcl : IsClosed S := ((isClosed_freeSpaceSet x p q d).isCompact.image
      continuous_subtype_val).isClosed
    have hne : S.Nonempty := h.image _
    have hlo_mem : sInf S ∈ S := hcl.csInf_mem hne ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.2.1⟩
    have hhi_mem : sSup S ∈ S := hcl.csSup_mem hne ⟨1, by rintro _ ⟨t, -, rfl⟩; exact t.2.2⟩
    some (⟨sInf S, by obtain ⟨t, -, ht⟩ := hlo_mem; exact ht ▸ t.2⟩,
      ⟨sSup S, by obtain ⟨t, -, ht⟩ := hhi_mem; exact ht ▸ t.2⟩)
  else
    none

theorem freeSpaceInterval_eq_none_iff (x p q : Point2) (d : ℝ) :
    freeSpaceInterval x p q d = none ↔ freeSpaceSet x p q d = ∅ := by
  classical
  simp only [freeSpaceInterval]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

theorem mem_freeSpaceSet_iff_interval {x p q : Point2} {d : ℝ} {a b : unitInterval}
    (hI : freeSpaceInterval x p q d = some (a, b)) (t : unitInterval) :
    t ∈ freeSpaceSet x p q d ↔ a ≤ t ∧ t ≤ b := by
  classical
  have hne : (freeSpaceSet x p q d).Nonempty := by
    by_contra hemp
    simp only [freeSpaceInterval, hemp, ↓reduceDIte] at hI
    simp at hI
  let S : Set ℝ := (Subtype.val : unitInterval → ℝ) '' freeSpaceSet x p q d
  have hcl : IsClosed S := ((isClosed_freeSpaceSet x p q d).isCompact.image
    continuous_subtype_val).isClosed
  have hSne : S.Nonempty := hne.image _
  have hbddLo : BddBelow S := ⟨0, by rintro _ ⟨s, -, rfl⟩; exact s.2.1⟩
  have hbddHi : BddAbove S := ⟨1, by rintro _ ⟨s, -, rfl⟩; exact s.2.2⟩
  have hlo_mem : sInf S ∈ S := hcl.csInf_mem hSne hbddLo
  have hhi_mem : sSup S ∈ S := hcl.csSup_mem hSne hbddHi
  have hab : a = ⟨sInf S, by obtain ⟨s, -, hs⟩ := hlo_mem; exact hs ▸ s.2⟩ ∧
      b = ⟨sSup S, by obtain ⟨s, -, hs⟩ := hhi_mem; exact hs ▸ s.2⟩ := by
    simp only [freeSpaceInterval, hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hI
    exact ⟨hI.1.symm, hI.2.symm⟩
  have ha_in : a ∈ freeSpaceSet x p q d := by
    obtain ⟨s, hs, hseq⟩ := hlo_mem
    have : a = s := Subtype.ext (by rw [hab.1]; exact hseq.symm)
    rwa [this]
  have hb_in : b ∈ freeSpaceSet x p q d := by
    obtain ⟨s, hs, hseq⟩ := hhi_mem
    have : b = s := Subtype.ext (by rw [hab.2]; exact hseq.symm)
    rwa [this]
  constructor
  · intro ht
    refine ⟨?_, ?_⟩
    · change (a : ℝ) ≤ (t : ℝ)
      rw [hab.1]; exact csInf_le hbddLo ⟨t, ht, rfl⟩
    · change (t : ℝ) ≤ (b : ℝ)
      rw [hab.2]; exact le_csSup hbddHi ⟨t, ht, rfl⟩
  · rintro ⟨hat, htb⟩
    exact freeSpaceSet_convex ha_in hb_in hat htb

/-- Single-step free-space transition: given earliest arrival time `cur` at a neighbor and
target free-space interval `freeSpaceInterval x p q d`, returns the earliest feasible arrival
time at `x` (or `⊤` if infeasible). -/
noncomputable def freeSpaceTransition (cur : WithTop unitInterval) (x p q : Point2) (d : ℝ) :
    WithTop unitInterval :=
  match cur, freeSpaceInterval x p q d with
  | ⊤, _ => ⊤
  | _, none => ⊤
  | (t : unitInterval), some (lo, hi) =>
    if t ≤ hi then (max t lo : unitInterval) else ⊤

/-- Priority-queue Dijkstra state for single-segment walk Fréchet decision (`Alt et al.` /
`Gudmundsson et al. Lemma 4.3`): `dist` maps each vertex to its current earliest reachable
parameter in `[0, 1]` (or `⊤`), `settled` tracks settled vertices, and `pqOps` counts actual
extract-min and decrease-key priority-queue operations performed. -/
structure SegDijkstraState (V : Type*) where
  /-- Current best reachable parameter `t ∈ [0, 1]` per vertex (`⊤` if unreachable). -/
  reach : V → WithTop unitInterval
  /-- Vertices already extracted from the priority queue. -/
  settled : Finset V
  /-- Exact count of priority-queue operations (extract-min + edge relaxations). -/
  pqOps : ℕ

/-- One Dijkstra extraction step: pick an unsettled vertex minimizing `reach`, mark it settled,
and relax all its incident graph edges. -/
noncomputable def segDijkstraStep {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (p q : Point2) (d : ℝ)
    (st : SegDijkstraState V) : SegDijkstraState V := by
  classical
  let rem : Finset V := Finset.univ \ st.settled
  exact if hne : rem.Nonempty then
    let w : V := Classical.choose (Finset.exists_min_image rem st.reach hne)
    let degW : ℕ := (Finset.univ.filter fun y ↦ P.graph.Adj w y).card
    let reach' : V → WithTop unitInterval := fun y ↦
      if P.graph.Adj w y then
        min (st.reach y) (freeSpaceTransition (st.reach w) (P.pos y) p q d)
      else
        st.reach y
    { reach := reach'
      settled := insert w st.settled
      pqOps := st.pqOps + 1 + degW }
  else
    st

/-- Initial Dijkstra state starting at `u` with its free-space lower endpoint `lo(u)` if
`dist (P.pos u) p ≤ d`. -/
noncomputable def segDijkstraInit {V : Type*} (P : GeometricGraph V) (u : V)
    (p q : Point2) (d : ℝ) : SegDijkstraState V := by
  classical
  exact {
    reach := fun x ↦
      if x = u ∧ dist (P.pos u) p ≤ d then
        match freeSpaceInterval (P.pos u) p q d with
        | some (lo, _) => (lo : WithTop unitInterval)
        | none => ⊤
      else ⊤
    settled := ∅
    pqOps := 1
  }

/-- Run `Fintype.card V` extraction steps of free-space Dijkstra from `u`. -/
noncomputable def segDijkstraRun {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ) : SegDijkstraState V :=
  (segDijkstraStep P p q d)^[Fintype.card V] (segDijkstraInit P u p q d)

/-- Exact single-segment graph-walk Fréchet decision procedure (Alt et al. / Lemma 4.3):
decides whether there exists a walk `π : u ↝ v` in `P` with `d_F(π, pq) ≤ d`. -/
noncomputable def segFrechetDecide {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u v : V) (p q : Point2) (d : ℝ) : Bool := by
  classical
  exact decide (dist (P.pos v) q ≤ d ∧ (segDijkstraRun P u p q d).reach v ≠ ⊤)

/-- Priority-queue operation count of `segFrechetDecide`, with each operation taking `O(log |V|)`
time in a binary heap (total `O((|V| + |E|) log |V|)` steps). -/
noncomputable def segFrechetDecideOps {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ) : ℕ :=
  (segDijkstraRun P u p q d).pqOps

/-- Priority-queue operation bound: `segFrechetDecideOps P u p q d ≤ 2 * P.complexity + 1`.
With `O(log (|V| + 2))` time per binary-heap operation, this gives `O(n log n)` total steps. -/
theorem segFrechetDecideOps_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ) :
    segFrechetDecideOps P u p q d ≤ 2 * P.complexity + 1 := by
  classical
  have hinv : ∀ k : ℕ,
      let st := (segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)
      st.pqOps ≤ 1 + st.settled.card +
        ∑ w ∈ st.settled, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card := by
    intro k
    induction k with
    | zero => simp [segDijkstraInit]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)
      dsimp only [segDijkstraStep]
      split_ifs with hne
      · set w := Classical.choose (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
        have hw_spec := Classical.choose_spec
          (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
        have hw_not : w ∉ st.settled := (Finset.mem_sdiff.mp hw_spec.1).2
        simp only [Finset.card_insert_of_notMem hw_not, Finset.sum_insert hw_not]
        omega
      · exact ih
  set st := segDijkstraRun P u p q d
  have hstep : st.pqOps ≤ 1 + st.settled.card +
      ∑ w ∈ st.settled, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card := hinv (Fintype.card V)
  have hcard : st.settled.card ≤ Fintype.card V := Finset.card_le_univ _
  have hsum : ∑ w ∈ st.settled, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card ≤
      ∑ w : V, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hhand : ∑ w : V, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card =
      2 * P.graph.edgeSet.ncard := by
    have hdeg : ∀ w : V, (Finset.univ.filter fun y ↦ P.graph.Adj w y).card = P.graph.degree w :=
      fun w ↦ by
        rw [← P.graph.card_neighborFinset_eq_degree]
        congr 1; ext y; simp
    simp_rw [hdeg]
    rw [P.graph.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    congr 2
  change st.pqOps ≤ 2 * P.complexity + 1
  rw [GeometricGraph.complexity_eq]
  omega

/-- Soundness invariant: if `st.reach x = some t`, then there exists a walk `u ↝ x` with
`dist (P.pos u) p ≤ d` and monotone vertex alignment ending at `t`. -/
private def ReachSound {V : Type*} (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ)
    (reach : V → WithTop unitInterval) : Prop :=
  ∀ (x : V) (t : unitInterval), reach x = (t : WithTop unitInterval) →
    dist (P.pos u) p ≤ d ∧
    ∃ (π : P.graph.Walk u x) (τ : Fin (π.length + 1) → unitInterval),
      Monotone τ ∧ τ (Fin.last _) = t ∧
      ∀ i : Fin (π.length + 1),
        dist (P.pos (π.getVert i.1)) (segmentCurve p q (τ i)) ≤ d

private theorem freeSpaceInterval_le {x p q : Point2} {d : ℝ} {lo hi : unitInterval}
    (hI : freeSpaceInterval x p q d = some (lo, hi)) : lo ≤ hi := by
  classical
  have hne : (freeSpaceSet x p q d).Nonempty := by
    by_contra hemp
    simp only [freeSpaceInterval, hemp, ↓reduceDIte] at hI
    simp at hI
  obtain ⟨t, ht⟩ := hne
  have h := (mem_freeSpaceSet_iff_interval hI t).mp ht
  exact le_trans h.1 h.2

private theorem freeSpaceTransition_le_of_mem {t s : unitInterval} {x p q : Point2} {d : ℝ}
    (hts : t ≤ s) (hs : s ∈ freeSpaceSet x p q d) :
    freeSpaceTransition (t : WithTop unitInterval) x p q d ≤ (s : WithTop unitInterval) := by
  cases hI : freeSpaceInterval x p q d with
  | none =>
    have hemp := (freeSpaceInterval_eq_none_iff x p q d).mp hI
    rw [hemp] at hs; exact False.elim hs
  | some ab =>
    rcases ab with ⟨lo, hi⟩
    have ⟨hlo, hhi⟩ := (mem_freeSpaceSet_iff_interval hI s).mp hs
    have hle : t ≤ hi := le_trans hts hhi
    simp only [freeSpaceTransition, hI, hle, ↓reduceIte, WithTop.coe_le_coe]
    exact max_le hts hlo

private theorem reachSound_init {V : Type*} (P : GeometricGraph V) (u : V)
    (p q : Point2) (d : ℝ) :
    ReachSound P u p q d (segDijkstraInit P u p q d).reach := by
  classical
  intro x t ht
  simp only [segDijkstraInit] at ht
  split_ifs at ht with h
  · rcases h with ⟨hx, hu⟩
    subst hx
    cases hI : freeSpaceInterval (P.pos x) p q d with
    | none => simp [hI] at ht
    | some ab =>
      rcases ab with ⟨lo, hi⟩
      simp only [hI, WithTop.coe_inj] at ht
      subst ht
      refine ⟨hu, SimpleGraph.Walk.nil, fun _ ↦ lo, fun _ _ _ ↦ le_rfl, rfl, fun i ↦ ?_⟩
      have hi0 : i.1 = 0 := by have h := i.2; simp only [SimpleGraph.Walk.length_nil] at h; omega
      have hmem : lo ∈ freeSpaceSet (P.pos x) p q d :=
        (mem_freeSpaceSet_iff_interval hI lo).mpr ⟨le_rfl, freeSpaceInterval_le hI⟩
      simp only [hi0, SimpleGraph.Walk.getVert_zero]
      exact hmem
  · exact absurd ht (by simp)

private theorem reachSound_step {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ)
    {st : SegDijkstraState V} (hsound : ReachSound P u p q d st.reach) :
    ReachSound P u p q d (segDijkstraStep P p q d st).reach := by
  classical
  dsimp only [segDijkstraStep]
  split_ifs with hne
  · set w := Classical.choose (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
    intro y t ht
    dsimp only at ht
    split_ifs at ht with hadj
    · rcases min_choice (st.reach y) (freeSpaceTransition (st.reach w) (P.pos y) p q d) with
        hmin | hmin
      · rw [hmin] at ht; exact hsound y t ht
      · rw [hmin] at ht
        cases hw : st.reach w with
        | top => simp [hw, freeSpaceTransition] at ht
        | coe tw =>
          rw [hw] at ht
          cases hI : freeSpaceInterval (P.pos y) p q d with
          | none => simp [freeSpaceTransition, hI] at ht
          | some ab =>
            rcases ab with ⟨lo, hi⟩
            simp only [freeSpaceTransition, hI] at ht
            split_ifs at ht with hle
            · injection ht with ht_eq
              obtain ⟨hu, π, τ, hmono, hlast, hdist⟩ := hsound w tw hw
              refine ⟨hu, π.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
              have hlen : (π.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).length =
                  π.length + 1 := by simp
              let τ' : Fin ((π.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).length +
                  1) → unitInterval := fun i ↦
                if hi' : i.1 ≤ π.length then τ ⟨i.1, Nat.lt_succ_of_le hi'⟩ else t
              have hmono' : Monotone τ' := fun i j hij ↦ by
                dsimp only [τ']
                split_ifs with hi' hj' hj'
                · exact hmono hij
                · have hle_last : τ ⟨i.1, Nat.lt_succ_of_le hi'⟩ ≤ τ (Fin.last π.length) :=
                    hmono (by exact Nat.le_of_lt_succ (Nat.lt_succ_of_le hi'))
                  rw [hlast] at hle_last
                  rw [← ht_eq]
                  exact le_trans hle_last (le_max_left _ _)
                · omega
                · exact le_rfl
              refine ⟨τ', hmono', ?_, fun i ↦ ?_⟩
              · dsimp only [τ']
                have hnot : ¬ (π.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).length ≤
                    π.length := by rw [hlen]; omega
                simp only [Fin.val_last, hnot, ↓reduceDIte]
              · dsimp only [τ']
                split_ifs with hi'
                · by_cases hlt : i.1 < π.length
                  · rw [SimpleGraph.Walk.getVert_append]
                    simp only [hlt, ↓reduceIte]
                    exact hdist ⟨i.1, Nat.lt_succ_of_le hi'⟩
                  · have heq : i.1 = π.length := by omega
                    rw [SimpleGraph.Walk.getVert_append]
                    simp only [heq, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
                      SimpleGraph.Walk.getVert_zero]
                    have hgw : π.getVert π.length = w := SimpleGraph.Walk.getVert_length π
                    simpa [hgw] using hdist ⟨π.length, Nat.lt_succ_self _⟩
                · have heq : i.1 = π.length + 1 := by
                    have hi_lt : i.1 < π.length + 1 + 1 := hlen ▸ i.2
                    omega
                  rw [SimpleGraph.Walk.getVert_append]
                  have hnot : ¬ (i.1 < π.length) := by omega
                  have hsub : i.1 - π.length = 1 := by omega
                  simp only [hnot, ↓reduceIte, hsub, SimpleGraph.Walk.getVert_cons_succ,
                    SimpleGraph.Walk.getVert_zero]
                  rw [← ht_eq]
                  exact (mem_freeSpaceSet_iff_interval hI (max tw lo)).mpr
                    ⟨le_max_right _ _, max_le hle (freeSpaceInterval_le hI)⟩
            · exact absurd ht (by simp)
    · exact hsound y t ht
  · exact hsound

/-- Dijkstra optimality invariant: every settled vertex has its `reach` value minimal across all
unsettled vertices and all outgoing edges from settled vertices are already relaxed. -/
private def DijkstraInv {V : Type*} (P : GeometricGraph V) (p q : Point2) (d : ℝ)
    (st : SegDijkstraState V) : Prop :=
  (∀ x ∈ st.settled, ∀ y ∉ st.settled, st.reach x ≤ st.reach y) ∧
  (∀ x ∈ st.settled, ∀ y : V, P.graph.Adj x y →
    st.reach y ≤ freeSpaceTransition (st.reach x) (P.pos y) p q d)

private theorem freeSpaceTransition_ge_self (cur : WithTop unitInterval) (x p q : Point2) (d : ℝ) :
    cur ≤ freeSpaceTransition cur x p q d := by
  cases cur with
  | top => simp [freeSpaceTransition]
  | coe t =>
    simp only [freeSpaceTransition]
    cases freeSpaceInterval x p q d with
    | none => exact le_top
    | some ab =>
      rcases ab with ⟨lo, hi⟩
      dsimp only
      split_ifs with h
      · exact WithTop.coe_le_coe.mpr (le_max_left _ _)
      · exact le_top

private theorem dijkstraInv_init {V : Type*} (P : GeometricGraph V) (u : V)
    (p q : Point2) (d : ℝ) :
    DijkstraInv P p q d (segDijkstraInit P u p q d) :=
  ⟨fun _ hx ↦ absurd hx (Finset.notMem_empty _), fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩

private theorem dijkstraInv_step {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (p q : Point2) (d : ℝ)
    {st : SegDijkstraState V} (hinv : DijkstraInv P p q d st) :
    DijkstraInv P p q d (segDijkstraStep P p q d st) := by
  classical
  dsimp only [segDijkstraStep]
  split_ifs with hne
  · set w := Classical.choose (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
    have hw_spec := Classical.choose_spec
      (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
    have hw_not : w ∉ st.settled := (Finset.mem_sdiff.mp hw_spec.1).2
    have hw_min : ∀ y ∉ st.settled, st.reach w ≤ st.reach y := fun y hy ↦
      hw_spec.2 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
    have hreach_le : ∀ y,
        (if P.graph.Adj w y then
            min (st.reach y) (freeSpaceTransition (st.reach w) (P.pos y) p q d)
          else st.reach y) ≤ st.reach y := fun y ↦ by
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hreach_settled : ∀ x ∈ st.settled,
        (if P.graph.Adj w x then
            min (st.reach x) (freeSpaceTransition (st.reach w) (P.pos x) p q d)
          else st.reach x) = st.reach x := fun x hx ↦ by
      split_ifs with hadj
      · exact min_eq_left (le_trans (hinv.1 x hx w hw_not)
          (freeSpaceTransition_ge_self _ _ _ _ _))
      · rfl
    have hreach_w :
        (if P.graph.Adj w w then
            min (st.reach w) (freeSpaceTransition (st.reach w) (P.pos w) p q d)
          else st.reach w) = st.reach w := by
      simp
    constructor
    · intro x hx y hy
      dsimp only at hx hy ⊢
      have hy_not : y ∉ st.settled := fun h ↦ hy (Finset.mem_insert_of_mem h)
      have hy_ge_w : st.reach w ≤
          (if P.graph.Adj w y then
              min (st.reach y) (freeSpaceTransition (st.reach w) (P.pos y) p q d)
            else st.reach y) := by
        split_ifs
        · exact le_min (hw_min y hy_not) (freeSpaceTransition_ge_self _ _ _ _ _)
        · exact hw_min y hy_not
      rcases Finset.mem_insert.mp hx with rfl | hx_old
      · rw [hreach_w]; exact hy_ge_w
      · rw [hreach_settled x hx_old]
        exact le_trans (hinv.1 x hx_old w hw_not) hy_ge_w
    · intro x hx y hadj
      dsimp only at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hx_old
      · rw [hreach_w]
        simp only [hadj, ↓reduceIte]
        exact min_le_right _ _
      · rw [hreach_settled x hx_old]
        exact le_trans (hreach_le y) (hinv.2 x hx_old y hadj)
  · exact hinv

private theorem segDijkstraRun_settled_univ {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ) :
    (segDijkstraRun P u p q d).settled = Finset.univ := by
  classical
  have hcard : ∀ k : ℕ, k ≤ Fintype.card V →
      ((segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)).settled.card = k := by
    intro k hk
    induction k with
    | zero => simp [segDijkstraInit]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)
      have hk' := ih (Nat.le_of_succ_le hk)
      have hne : (Finset.univ \ st.settled).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.card_le_card hemp
        rw [Finset.card_univ, hk'] at hle
        omega
      dsimp only [segDijkstraStep]
      simp only [hne, ↓reduceDIte]
      set w := Classical.choose (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)
      have hw_not : w ∉ st.settled := (Finset.mem_sdiff.mp (Classical.choose_spec
        (Finset.exists_min_image (Finset.univ \ st.settled) st.reach hne)).1).2
      rw [Finset.card_insert_of_notMem hw_not, hk']
  exact Finset.eq_univ_of_card _ (hcard (Fintype.card V) le_rfl)

private theorem segDijkstraRun_reach_mono {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u : V) (p q : Point2) (d : ℝ) (x : V) :
    (segDijkstraRun P u p q d).reach x ≤ (segDijkstraInit P u p q d).reach x := by
  classical
  have hstep : ∀ k : ℕ,
      ((segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)).reach x ≤
        (segDijkstraInit P u p q d).reach x := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)
      dsimp only [segDijkstraStep]
      split_ifs with hne
      · dsimp only
        split_ifs
        · exact le_trans (min_le_left _ _) ih
        · exact ih
      · exact ih
  exact hstep (Fintype.card V)

/-- Exactness of free-space Dijkstra (`Alt et al.` / `Gudmundsson et al. Lemma 4.3`):
`segFrechetDecide P u v p q d = true` iff there exists a walk `π : u ↝ v` in `P`
with `frechetDist (ofWalk P π).eval (segmentCurve p q) ≤ d`. -/
theorem segFrechetDecide_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (u v : V) (p q : Point2) (d : ℝ) :
    segFrechetDecide P u v p q d = true ↔
      ∃ π : P.graph.Walk u v,
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ d := by
  classical
  have hsound_all : ∀ k, ReachSound P u p q d
      ((segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)).reach := by
    intro k
    induction k with
    | zero => exact reachSound_init P u p q d
    | succ k ih => rw [Function.iterate_succ_apply']; exact reachSound_step P u p q d ih
  have hinv_all : ∀ k, DijkstraInv P p q d
      ((segDijkstraStep P p q d)^[k] (segDijkstraInit P u p q d)) := by
    intro k
    induction k with
    | zero => exact dijkstraInv_init P u p q d
    | succ k ih => rw [Function.iterate_succ_apply']; exact dijkstraInv_step P p q d ih
  have hsound : ReachSound P u p q d (segDijkstraRun P u p q d).reach :=
    hsound_all (Fintype.card V)
  have hinv : DijkstraInv P p q d (segDijkstraRun P u p q d) := hinv_all (Fintype.card V)
  have huniv := segDijkstraRun_settled_univ P u p q d
  simp only [segFrechetDecide, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hne⟩
    cases hrv : (segDijkstraRun P u p q d).reach v with
    | top => exact absurd hrv hne
    | coe tv =>
      obtain ⟨hu, π, τ, hmono, -, hdist⟩ := hsound v tv hrv
      exact ⟨π, (frechetDist_walk_segment_le_iff P π p q).mpr ⟨hu, hv, τ, hmono, hdist⟩⟩
  · rintro ⟨π, hle⟩
    obtain ⟨hu, hv, τ, hmono, hdist⟩ := (frechetDist_walk_segment_le_iff P π p q).mp hle
    refine ⟨hv, ?_⟩
    have hreach_le : ∀ i : Fin (π.length + 1),
        (segDijkstraRun P u p q d).reach (π.getVert i.1) ≤ (τ i : WithTop unitInterval) := by
      intro i
      rcases i with ⟨idx, hidx⟩
      induction idx with
      | zero =>
        have h0 := segDijkstraRun_reach_mono P u p q d u
        have hmem0 : τ ⟨0, hidx⟩ ∈ freeSpaceSet (P.pos u) p q d := by
          change dist (P.pos u) (segmentCurve p q (τ ⟨0, hidx⟩)) ≤ d
          simpa using hdist ⟨0, hidx⟩
        cases hI : freeSpaceInterval (P.pos u) p q d with
        | none =>
          rw [(freeSpaceInterval_eq_none_iff _ _ _ _).mp hI] at hmem0
          exact False.elim hmem0
        | some ab =>
          rcases ab with ⟨lo, hi⟩
          have hlo : lo ≤ τ ⟨0, hidx⟩ := ((mem_freeSpaceSet_iff_interval hI _).mp hmem0).1
          simp only [SimpleGraph.Walk.getVert_zero]
          refine le_trans h0 ?_
          simp only [segDijkstraInit, true_and, hu, ↓reduceIte, hI, WithTop.coe_le_coe]
          exact hlo
      | succ k ih =>
        have hk_lt : k < π.length := by omega
        have hk_succ : k < π.length + 1 := by omega
        have hih := ih hk_succ
        have hadj : P.graph.Adj (π.getVert k) (π.getVert (k + 1)) :=
          SimpleGraph.Walk.adj_getVert_succ π hk_lt
        have hrel := hinv.2 (π.getVert k) (by rw [huniv]; exact Finset.mem_univ _)
          (π.getVert (k + 1)) hadj
        cases hrk : (segDijkstraRun P u p q d).reach (π.getVert k) with
        | top => rw [hrk] at hih; exact absurd hih (by simp)
        | coe tk =>
          rw [hrk] at hih hrel
          have htk_le : tk ≤ τ ⟨k + 1, hidx⟩ :=
            le_trans (WithTop.coe_le_coe.mp hih) (hmono (Nat.le_succ k))
          have hmem : τ ⟨k + 1, hidx⟩ ∈ freeSpaceSet (P.pos (π.getVert (k + 1))) p q d :=
            hdist ⟨k + 1, hidx⟩
          exact le_trans hrel (freeSpaceTransition_le_of_mem htk_le hmem)
    have hlast := hreach_le (Fin.last π.length)
    simp only [Fin.val_last, SimpleGraph.Walk.getVert_length] at hlast
    intro htop
    rw [htop] at hlast
    exact absurd hlast (by simp)

end Papers.arxiv_2407_19304
