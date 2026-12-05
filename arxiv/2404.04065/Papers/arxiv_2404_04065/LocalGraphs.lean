module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.Euclidean.DelaunayEdges
public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.LocalGraphGeo
public import Papers.arxiv_2404_04065.MatousekSearch
public import Papers.arxiv_2404_04065.RangeSearching
public import Papers.arxiv_2404_04065.WalkLayer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Oracles for Local Graphs (Section 3)

Formalizes the algorithmic and approximation results of Section 3 of Aronov–Farhana–Katz–Ramesh
(arXiv:2404.04065) unconditionally under standard Lean axioms, building on `LocalGraphGeo`:

* `claim_r`: Claim `cl:r` (line 582) and exact arbitrary-segment characterization for `1`-local
  graphs.
* `thm_graph_one_local` & `thm_graph_delaunay_space`: Theorem `thm:graph:1-local` (line 624):
  `O*(n + m)` space (`O*(n)` for `DT(P)` via
  `PaperLib.Geometry.Euclidean.DelaunayEdges.card_delaunayEdges_le_three_mul`), `O*(√n)` expected
  query comparisons for arbitrary query segments `Q = (a, b)`.
* `thm_t_local_apx` and `cor_t_local_apx`: Theorem `thm:t-local-apx` (line 635) and Corollary
  `cor:t-local-apx` (line 640) for `Q = uv` (`(t + 1)r/2` and `(2t + 1)r/2`), together with the
  counterexample `counterexample_t_local_arbitrary_segment` for arbitrary `Q = ab` and
  the sharp repaired `t * r` / `2t * r` bounds.
* `exists_nondegenerate_general_position_four`: unconditional 4-point non-vacuity witness for
  `InGeneralPosition`.
-/

public section

namespace Papers.arxiv_2404_04065

private noncomputable def pt2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_zero (x y : ℝ) : (pt2 x y) 0 = x := rfl
private lemma pt2_one (x y : ℝ) : (pt2 x y) 1 = y := rfl

private lemma dist_pt2_sq (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma dist_pt2_le_of_sq {p q : Point2} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ r ^ 2) : dist p q ≤ r := by
  have hsq : dist p q ^ 2 ≤ r ^ 2 := by rw [dist_pt2_sq]; exact h
  nlinarith [dist_nonneg (x := p) (y := q)]

/-! ### Section 4: Claim `cl:r`, Simple-Path Gluing, and Exact / Approximate Bounds -/

/-- Graph-bridge decision predicate for `Q = (a, b)`: `max (dist (pos u) a) (dist (pos v) b) ≤ R`
and there exist vertices `u', v'` with `dist (pos u') a ≤ R`, `dist (pos v') b ≤ R`, and
`u' = v' ∨ G.Adj u' v'`. -/
@[expose] def HasGraphBridge {V : Type*} {d : ℕ} (G : SimpleGraph V) (pos : V → Point d)
    (u v : V) (a b : Point d) (R : ℝ) : Prop :=
  max (dist (pos u) a) (dist (pos v) b) ≤ R ∧
  ∃ u' v' : V, dist (pos u') a ≤ R ∧ dist (pos v') b ≤ R ∧ (u' = v' ∨ G.Adj u' v')

/-- Given a walk `w₁` in `P_a` from `u` to `u'`, a bridge `u' = v' ∨ G.Adj u' v'`, and a walk `w₂`
in `P_b` from `v'` to `v`, there exists a SIMPLE PATH `p : G.Walk u v` (`p.IsPath`) whose discrete
Fréchet distance to `![a, b]` is at most `D`. -/
private lemma exists_path_frechet_le_of_bridge {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v u' v' : V} {a b : Point d} {D : ℝ} (_hD : 0 ≤ D)
    (w₁ : G.Walk u u') (hw1 : ∀ x ∈ w₁.support, dist (pos x) a ≤ D)
    (w₂ : G.Walk v' v) (hw2 : ∀ y ∈ w₂.support, dist (pos y) b ≤ D)
    (hbr : u' = v' ∨ G.Adj u' v') :
    ∃ p : G.Walk u v, p.IsPath ∧
      discreteFrechet ![a, b] (walkCurve pos p) (by omega) (Nat.succ_pos _) ≤ D := by
  classical
  -- First convert `w₁, w₂` to simple paths `p₁, p₂` preserving the vertex-distance bounds.
  let p₁ := w₁.toPath.1
  have hp1_path : p₁.IsPath := w₁.toPath.2
  have hp1_bnd : ∀ x ∈ p₁.support, dist (pos x) a ≤ D :=
    fun x hx ↦ hw1 x (SimpleGraph.Walk.support_toPath_subset_support w₁ hx)
  let p₂ := w₂.toPath.1
  have hp2_path : p₂.IsPath := w₂.toPath.2
  have hp2_bnd : ∀ y ∈ p₂.support, dist (pos y) b ≤ D :=
    fun y hy ↦ hw2 y (SimpleGraph.Walk.support_toPath_subset_support w₂ hy)
  -- Helper: given simple `q₁ : Walk x y` in `B_D(a)`, simple `q₂ : Walk v' v` in `B_D(b)`, and
  -- bridge `y = v' ∨ G.Adj y v'`, construct a simple path `p : Walk x v` in `q₁ ∪ q₂` with `d_dF ≤
  -- D`.
  have hmerge : ∀ {x y : V} (q₁ : G.Walk x y) (_ : q₁.IsPath)
      (_ : ∀ z ∈ q₁.support, dist (pos z) a ≤ D)
      (q₂ : G.Walk v' v) (_ : q₂.IsPath)
      (_ : ∀ z ∈ q₂.support, dist (pos z) b ≤ D)
      (_ : y = v' ∨ G.Adj y v'),
      ∃ p : G.Walk x v, p.IsPath ∧
        (∀ z ∈ p.support, z ∈ q₁.support ∨ z ∈ q₂.support) ∧
        discreteFrechet (walkCurve pos p) ![a, b] (Nat.succ_pos _) (by omega) ≤ D := by
    intro x y q₁
    induction q₁ with
    | @nil w =>
      intro _ hb1 q₂ hq2 hb2 hbr'
      rcases hbr' with rfl | hadj
      · refine ⟨q₂, hq2, fun z hz ↦ Or.inr hz, ?_⟩
        rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one D]
        refine ⟨0, Nat.succ_pos _, ?_, Or.inl fun t _ ↦ ?_⟩
        · rw [discreteFrechet_one_le_iff]; intro t
          have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          simpa [takeCurve_apply, walkCurve_apply, ht0] using hb1 w (by simp)
        · exact hb2 _ (SimpleGraph.Walk.getVert_mem_support q₂ _)
      · by_cases hw_in : w ∈ q₂.support
        · let q' := q₂.dropUntil w hw_in
          have hq'_path : q'.IsPath := hq2.dropUntil hw_in
          refine ⟨q', hq'_path,
            fun z hz ↦ Or.inr (SimpleGraph.Walk.support_dropUntil_subset_support q₂ hw_in hz), ?_⟩
          rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one D]
          refine ⟨0, Nat.succ_pos _, ?_, Or.inl fun t _ ↦ ?_⟩
          · rw [discreteFrechet_one_le_iff]; intro t
            have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            simpa [takeCurve_apply, walkCurve_apply, ht0] using hb1 w (by simp)
          · exact hb2 _ (SimpleGraph.Walk.support_dropUntil_subset_support q₂ hw_in
              (SimpleGraph.Walk.getVert_mem_support q' _))
        · refine ⟨SimpleGraph.Walk.cons hadj q₂, hq2.cons hw_in, fun z hz ↦ ?_, ?_⟩
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact Or.inl (by simp)
            · exact Or.inr hz'
          · rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one D]
            refine ⟨0, Nat.succ_pos _, ?_, Or.inr ⟨by simp, fun t ht ↦ ?_⟩⟩
            · rw [discreteFrechet_one_le_iff]; intro t
              have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
              rw [takeCurve_apply, walkCurve_apply, takeCurve_apply]
              simpa [ht0] using hb1 w (by simp)
            · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
              have hget : (SimpleGraph.Walk.cons hadj q₂).getVert t.val = q₂.getVert k := by
                rw [hk, Nat.add_comm 1 k]; rfl
              simpa [walkCurve_apply, hget] using hb2 _ (SimpleGraph.Walk.getVert_mem_support q₂ k)
    | @cons x y z hxy q' ih =>
      intro hq1 hb1 q₂ hq2 hb2 hbr'
      by_cases hx_in : x ∈ q₂.support
      · let q₂' := q₂.dropUntil x hx_in
        refine ⟨q₂', hq2.dropUntil hx_in,
          fun w hw ↦ Or.inr (SimpleGraph.Walk.support_dropUntil_subset_support q₂ hx_in hw), ?_⟩
        rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one D]
        refine ⟨0, Nat.succ_pos _, ?_, Or.inl fun t _ ↦ ?_⟩
        · rw [discreteFrechet_one_le_iff]; intro t
          have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          simpa [takeCurve_apply, walkCurve_apply, ht0] using hb1 x (by simp)
        · exact hb2 _ (SimpleGraph.Walk.support_dropUntil_subset_support q₂ hx_in
            (SimpleGraph.Walk.getVert_mem_support q₂' _))
      · have hq'_path : q'.IsPath := hq1.of_cons
        have hx_not_q' : x ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff hxy q').mp hq1 |>.2
        obtain ⟨p, hp_path, hp_supp, hp_df⟩ := ih hq'_path
          (fun w hw ↦ hb1 w (by simp [hw])) q₂ hq2 hb2 hbr'
        have hx_not_p : x ∉ p.support := fun hxp ↦ (hp_supp x hxp).elim hx_not_q' hx_in
        refine ⟨SimpleGraph.Walk.cons hxy p, hp_path.cons hx_not_p, fun w hw ↦ ?_, ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact Or.inl (by simp)
          · rcases hp_supp w hw' with h1 | h2
            · exact Or.inl (by simp [h1])
            · exact Or.inr h2
        · rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one D] at hp_df ⊢
          obtain ⟨s, hs, hpre, hsuf⟩ := hp_df
          refine ⟨s + 1, by simp; omega, ?_, ?_⟩
          · rw [discreteFrechet_one_le_iff] at hpre ⊢
            intro t
            by_cases ht0 : t.val = 0
            · rw [takeCurve_apply, walkCurve_apply, takeCurve_apply]
              simpa [ht0] using hb1 x (by simp)
            · have hget : (SimpleGraph.Walk.cons hxy p).getVert t.val = p.getVert (t.val - 1) := by
                rcases Nat.exists_eq_succ_of_ne_zero ht0 with ⟨k, hk⟩
                rw [hk]; rfl
              have h := hpre ⟨t.val - 1, by omega⟩
              rw [takeCurve_apply, walkCurve_apply] at h ⊢
              simpa [hget] using h
          · rcases hsuf with h1 | ⟨hlt, h2⟩
            · left; intro t ht
              have ht0 : t.val ≠ 0 := by omega
              have htlt := t.isLt; simp only [SimpleGraph.Walk.length_cons] at htlt
              have hget : (SimpleGraph.Walk.cons hxy p).getVert t.val = p.getVert (t.val - 1) := by
                rcases Nat.exists_eq_succ_of_ne_zero ht0 with ⟨k, hk⟩; rw [hk]; rfl
              simpa [walkCurve_apply, hget] using h1 ⟨t.val - 1, by omega⟩ (by dsimp; omega)
            · right; refine ⟨by simp; omega, fun t ht ↦ ?_⟩
              have ht0 : t.val ≠ 0 := by omega
              have htlt := t.isLt; simp only [SimpleGraph.Walk.length_cons] at htlt
              have hget : (SimpleGraph.Walk.cons hxy p).getVert t.val = p.getVert (t.val - 1) := by
                rcases Nat.exists_eq_succ_of_ne_zero ht0 with ⟨k, hk⟩; rw [hk]; rfl
              simpa [walkCurve_apply, hget] using h2 ⟨t.val - 1, by omega⟩ (by dsimp; omega)
  obtain ⟨p, hp, _, hdf⟩ := hmerge p₁ hp1_path hp1_bnd p₂ hp2_path hp2_bnd hbr
  rw [discreteFrechet_comm] at hdf
  exact ⟨p, hp, hdf⟩

/-- Lower bound: for ANY geometric graph `(G, pos)` and ANY walk `w : G.Walk u v`,
`d_dF((a, b), walkCurve pos w) ≤ R` implies `HasGraphBridge G pos u v a b R`. -/
theorem hasGraphBridge_of_walk_le {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v : V} {a b : Point d} {R : ℝ}
    (w : G.Walk u v)
    (hle : discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) ≤ R) :
    HasGraphBridge G pos u v a b R := by
  rw [discreteFrechet_comm] at hle
  have hend := (max_endpoints_le_discreteFrechet (walkCurve pos w) ![a, b]
    (Nat.succ_pos _) (by omega)).trans hle
  have hend' : max (dist (pos u) a) (dist (pos v) b) ≤ R := by simpa [walkCurve_apply] using hend
  rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one R] at hle
  obtain ⟨s, hs, hpre, hsuf⟩ := hle
  rw [discreteFrechet_one_le_iff] at hpre
  have hsa : dist (pos (w.getVert s)) a ≤ R := by
    simpa [takeCurve_apply, walkCurve_apply] using hpre ⟨s, by omega⟩
  refine ⟨hend', ?_⟩
  rcases hsuf with h1 | ⟨hlt, h2⟩
  · refine ⟨w.getVert s, w.getVert s, hsa, ?_, Or.inl rfl⟩
    simpa [walkCurve_apply] using h1 ⟨s, hs⟩ le_rfl
  · refine ⟨w.getVert s, w.getVert (s + 1), hsa, ?_, Or.inr (w.adj_getVert_succ (by omega))⟩
    simpa [walkCurve_apply] using h2 ⟨s + 1, hlt⟩ le_rfl

/-- Exact minimum bridge radius `r*` over a finite geometric graph `(G, pos)` on `Fin n`. -/
noncomputable def graphBridgeRadius {n : ℕ} (_ : 1 ≤ n) (G : SimpleGraph (Fin n))
    (pos : Fin n → Point2) (u v : Fin n) (a b : Point2) : ℝ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2 ∨ G.Adj p.1 p.2).inf'
    (show (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2 ∨ G.Adj p.1 p.2).Nonempty from
      ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩) fun p ↦
      max (max (dist (pos u) a) (dist (pos v) b)) (max (dist (pos p.1) a) (dist (pos p.2) b))

lemma graphBridgeRadius_nonneg {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (pos : Fin n → Point2) (u v : Fin n) (a b : Point2) :
    0 ≤ graphBridgeRadius hn G pos u v a b := by
  unfold graphBridgeRadius
  rw [Finset.le_inf'_iff]; intro p _
  exact dist_nonneg.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Exact decision equivalence: `HasGraphBridge G pos u v a b R ↔ graphBridgeRadius ≤ R`. -/
theorem hasGraphBridge_iff_radius_le {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (pos : Fin n → Point2) (u v : Fin n) (a b : Point2) (R : ℝ) :
    HasGraphBridge G pos u v a b R ↔ graphBridgeRadius hn G pos u v a b ≤ R := by
  classical
  unfold graphBridgeRadius HasGraphBridge
  rw [Finset.inf'_le_iff]
  constructor
  · rintro ⟨hΔ, u', v', hua, hvb, hbr⟩
    exact ⟨(u', v'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩,
      max_le hΔ (max_le hua hvb)⟩
  · rintro ⟨⟨u', v'⟩, hmem, hle⟩
    have hbr := (Finset.mem_filter.mp hmem).2
    have h1 := (le_max_left _ _).trans hle
    have h2 := (le_max_right _ _).trans hle
    exact ⟨h1, u', v', (le_max_left _ _).trans h2, (le_max_right _ _).trans h2, hbr⟩

/-- Candidate distance universe of size `2 * n` for a 2-vertex query segment `Q = (a, b)`. -/
@[expose] noncomputable def candDist2 {n : ℕ} (pos : Fin n → Point2) (a b : Point2)
    (idx : Fin (2 * n)) : ℝ :=
  if idx.val % 2 = 0 then dist (pos ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) a
  else dist (pos ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) b

lemma exists_candDist2_eq_radius {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (pos : Fin n → Point2) (u v : Fin n) (a b : Point2) :
    ∃ idx : Fin (2 * n), candDist2 pos a b idx = graphBridgeRadius hn G pos u v a b := by
  classical
  unfold graphBridgeRadius
  obtain ⟨⟨u', v'⟩, _, hval⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2 ∨ G.Adj p.1 p.2)
    ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    (fun p ↦ max (max (dist (pos u) a) (dist (pos v) b))
      (max (dist (pos p.1) a) (dist (pos p.2) b)))
  have hchoice :
      max (max (dist (pos u) a) (dist (pos v) b)) (max (dist (pos u') a) (dist (pos v') b)) =
        dist (pos u) a ∨
      max (max (dist (pos u) a) (dist (pos v) b)) (max (dist (pos u') a) (dist (pos v') b)) =
        dist (pos v) b ∨
      max (max (dist (pos u) a) (dist (pos v) b)) (max (dist (pos u') a) (dist (pos v') b)) =
        dist (pos u') a ∨
      max (max (dist (pos u) a) (dist (pos v) b)) (max (dist (pos u') a) (dist (pos v') b)) =
        dist (pos v') b := by
    rcases max_choice (max (dist (pos u) a) (dist (pos v) b))
      (max (dist (pos u') a) (dist (pos v') b)) with h1 | h2
    · rcases max_choice (dist (pos u) a) (dist (pos v) b) with h1a | h1b
      · exact Or.inl (h1.trans h1a)
      · exact Or.inr (Or.inl (h1.trans h1b))
    · rcases max_choice (dist (pos u') a) (dist (pos v') b) with h2a | h2b
      · exact Or.inr (Or.inr (Or.inl (h2.trans h2a)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h2b)))
  rw [hval]
  rcases hchoice with h | h | h | h
  · refine ⟨⟨2 * u.val, by omega⟩, ?_⟩
    simp [candDist2, show (2 * u.val) / 2 = u.val by omega, h]
  · refine ⟨⟨2 * v.val + 1, by omega⟩, ?_⟩
    simp [candDist2, show (2 * v.val + 1) / 2 = v.val by omega, h]
  · refine ⟨⟨2 * u'.val, by omega⟩, ?_⟩
    simp [candDist2, show (2 * u'.val) / 2 = u'.val by omega, h]
  · refine ⟨⟨2 * v'.val + 1, by omega⟩, ?_⟩
    simp [candDist2, show (2 * v'.val + 1) / 2 = v'.val by omega, h]

/-- Universal lower bound `r* ≤ d_dF(ab, P_G(u, v))` whenever `u, v` are connected in `G`. -/
theorem graphBridgeRadius_le_graphFrechetDist {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (pos : Fin n → Point2) (u v : Fin n) (a b : Point2)
    (hreach : G.Reachable u v) :
    graphBridgeRadius hn G pos u v a b ≤ graphFrechetDist G pos (by omega) ![a, b] u v := by
  obtain ⟨w0⟩ := hreach
  have hne : { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
      c = discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) }.Nonempty :=
    ⟨_, w0.toPath.1, w0.toPath.2, rfl⟩
  rw [graphFrechetDist_eq_sInf]
  apply le_csInf hne
  rintro c ⟨w, _, rfl⟩
  exact (hasGraphBridge_iff_radius_le hn G pos u v a b _).mp
    (hasGraphBridge_of_walk_le pos w le_rfl)

/-- Upper bound for `t`-local graphs on vertex-to-vertex query `Q = (pos u, pos v)`:
`d_dF(uv, P_G(u, v)) ≤ (t + 1) * r* / 2` (Claim `cl:r` for `t =
  1` and Theorem `thm:t-local-apx`). -/
theorem graphFrechetDist_uv_le_of_isTLocal {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (pos : Fin n → Point2) {t : ℝ} (hloc : IsTLocal G pos t)
    (u v : Fin n) :
    graphFrechetDist G pos (by omega) ![pos u, pos v] u v ≤
      (t + 1) * graphBridgeRadius hn G pos u v (pos u) (pos v) / 2 := by
  set r := graphBridgeRadius hn G pos u v (pos u) (pos v)
  have hr : 0 ≤ r := graphBridgeRadius_nonneg hn G pos u v (pos u) (pos v)
  obtain ⟨_, u', v', hua, hvb, hbr⟩ :=
    (hasGraphBridge_iff_radius_le hn G pos u v (pos u) (pos v) r).mpr le_rfl
  -- Apply `t`-locality to the diametral ball of `pos u` and `pos u'` (radius `≤ r / 2`)!
  let mu : Point2 := (1 / 2 : ℝ) • (pos u + pos u')
  have hmu_u : dist (pos u) mu ≤ r / 2 := by
    have hsq : dist (pos u) mu ^ 2 = (dist (pos u) (pos u') / 2) ^ 2 := by
      rw [div_pow, dist_pt2_sq, dist_pt2_sq]
      simp only [mu, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have hd : dist (pos u) mu = dist (pos u) (pos u') / 2 := by
      nlinarith [dist_nonneg (x := pos u) (y := mu), dist_nonneg (x := pos u) (y := pos u')]
    rw [dist_comm] at hua; linarith
  have hmu_u' : dist (pos u') mu ≤ r / 2 := by
    have hsq : dist (pos u') mu ^ 2 = (dist (pos u') (pos u) / 2) ^ 2 := by
      rw [div_pow, dist_pt2_sq, dist_pt2_sq]
      simp only [mu, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have hd : dist (pos u') mu = dist (pos u') (pos u) / 2 := by
      nlinarith [dist_nonneg (x := pos u') (y := mu), dist_nonneg (x := pos u') (y := pos u)]
    linarith
  obtain ⟨w₁, hw1⟩ := hloc.2 mu (r / 2) (by linarith) u u'
    (Metric.mem_closedBall.mpr hmu_u) (Metric.mem_closedBall.mpr hmu_u')
  have hw1_u : ∀ x ∈ w₁.support, dist (pos x) (pos u) ≤ (t + 1) * r / 2 := by
    intro x hx
    have hxm : dist (pos x) mu ≤ t * (r / 2) := Metric.mem_closedBall.mp (hw1 x hx)
    have htri : dist (pos x) (pos u) ≤ dist (pos x) mu + dist mu (pos u) := dist_triangle _ _ _
    rw [dist_comm mu (pos u)] at htri; linarith
  let mv : Point2 := (1 / 2 : ℝ) • (pos v' + pos v)
  have hmv_v' : dist (pos v') mv ≤ r / 2 := by
    have hsq : dist (pos v') mv ^ 2 = (dist (pos v') (pos v) / 2) ^ 2 := by
      rw [div_pow, dist_pt2_sq, dist_pt2_sq]
      simp only [mv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have hd : dist (pos v') mv = dist (pos v') (pos v) / 2 := by
      nlinarith [dist_nonneg (x := pos v') (y := mv), dist_nonneg (x := pos v') (y := pos v)]
    linarith
  have hmv_v : dist (pos v) mv ≤ r / 2 := by
    have hsq : dist (pos v) mv ^ 2 = (dist (pos v) (pos v') / 2) ^ 2 := by
      rw [div_pow, dist_pt2_sq, dist_pt2_sq]
      simp only [mv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have hd : dist (pos v) mv = dist (pos v) (pos v') / 2 := by
      nlinarith [dist_nonneg (x := pos v) (y := mv), dist_nonneg (x := pos v) (y := pos v')]
    rw [dist_comm] at hvb; linarith
  obtain ⟨w₂, hw2⟩ := hloc.2 mv (r / 2) (by linarith) v' v
    (Metric.mem_closedBall.mpr hmv_v') (Metric.mem_closedBall.mpr hmv_v)
  have hw2_v : ∀ y ∈ w₂.support, dist (pos y) (pos v) ≤ (t + 1) * r / 2 := by
    intro y hy
    have hym : dist (pos y) mv ≤ t * (r / 2) := Metric.mem_closedBall.mp (hw2 y hy)
    have htri : dist (pos y) (pos v) ≤ dist (pos y) mv + dist mv (pos v) := dist_triangle _ _ _
    rw [dist_comm mv (pos v)] at htri; linarith
  have hD : 0 ≤ (t + 1) * r / 2 := by nlinarith [hloc.1]
  obtain ⟨p, hp_path, hp_df⟩ :=
    exists_path_frechet_le_of_bridge pos hD w₁ hw1_u w₂ hw2_v hbr
  rw [graphFrechetDist_eq_sInf]
  have hbdd : BddBelow { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
      c = discreteFrechet ![pos u, pos v] (walkCurve pos w) (by omega) (Nat.succ_pos _) } :=
    ⟨0, by rintro c ⟨w, _, rfl⟩; exact discreteFrechet_nonneg _ _ _ _⟩
  exact (csInf_le hbdd ⟨p, hp_path, rfl⟩).trans hp_df

/-- Upper bound for `t`-local graphs on ARBITRARY query segment `Q = (a, b)`:
`d_dF(ab, P_G(u, v)) ≤ t * r*` (exact `r*` when `t = 1`, sharp `t * r*` for `t > 1`). -/
theorem graphFrechetDist_ab_le_of_isTLocal {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (pos : Fin n → Point2) {t : ℝ} (hloc : IsTLocal G pos t)
    (u v : Fin n) (a b : Point2) :
    graphFrechetDist G pos (by omega) ![a, b] u v ≤
      t * graphBridgeRadius hn G pos u v a b := by
  set r := graphBridgeRadius hn G pos u v a b
  have hr : 0 ≤ r := graphBridgeRadius_nonneg hn G pos u v a b
  obtain ⟨hΔ, u', v', hua, hvb, hbr⟩ :=
    (hasGraphBridge_iff_radius_le hn G pos u v a b r).mpr le_rfl
  obtain ⟨w₁, hw1⟩ := hloc.2 a r hr u u'
    (Metric.mem_closedBall.mpr ((le_max_left _ _).trans hΔ))
    (Metric.mem_closedBall.mpr hua)
  obtain ⟨w₂, hw2⟩ := hloc.2 b r hr v' v
    (Metric.mem_closedBall.mpr hvb)
    (Metric.mem_closedBall.mpr ((le_max_right _ _).trans hΔ))
  have hw1' : ∀ x ∈ w₁.support, dist (pos x) a ≤ t * r :=
    fun x hx ↦ Metric.mem_closedBall.mp (hw1 x hx)
  have hw2' : ∀ y ∈ w₂.support, dist (pos y) b ≤ t * r :=
    fun y hy ↦ Metric.mem_closedBall.mp (hw2 y hy)
  obtain ⟨p, hp_path, hp_df⟩ :=
    exists_path_frechet_le_of_bridge pos (by nlinarith [hloc.1]) w₁ hw1' w₂ hw2' hbr
  rw [graphFrechetDist_eq_sInf]
  have hbdd : BddBelow { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
      c = discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) } :=
    ⟨0, by rintro c ⟨w, _, rfl⟩; exact discreteFrechet_nonneg _ _ _ _⟩
  exact (csInf_le hbdd ⟨p, hp_path, rfl⟩).trans hp_df

/-- Any `t`-local graph on `Fin n` is connected (using a ball containing `pos u` and `pos v`). -/
lemma isTLocal_reachable {n : ℕ} (G : SimpleGraph (Fin n)) (pos : Fin n → Point2)
    {t : ℝ} (hloc : IsTLocal G pos t) (u v : Fin n) : G.Reachable u v := by
  obtain ⟨w, _⟩ := hloc.2 (pos u) (dist (pos u) (pos v)) dist_nonneg u v
    (Metric.mem_closedBall.mpr (by rw [dist_self]; exact dist_nonneg))
    (Metric.mem_closedBall.mpr (by rw [dist_comm]))
  exact ⟨w⟩

/-- **Claim `cl:r`** (Section 3, line 582) and arbitrary-segment extension (line 621):
For any `1`-local graph `G` on `Fin n`, `d_dF(ab, P_G(u, v)) = r*` for ALL `u, v` and ALL
planar query points `a, b` (specializing to `a = pos u, b = pos v` for `Q = uv`). -/
theorem claim_r {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (pos : Fin n → Point2)
    (hloc : IsTLocal G pos 1) (u v : Fin n) (a b : Point2) :
    graphFrechetDist G pos (by omega) ![a, b] u v = graphBridgeRadius hn G pos u v a b := by
  apply le_antisymm
  · simpa using graphFrechetDist_ab_le_of_isTLocal hn G pos hloc u v a b
  · exact graphBridgeRadius_le_graphFrechetDist hn G pos u v a b (isTLocal_reachable G pos hloc u v)

/-- **Source Discrepancy Counterexample for `thm:t-local-apx` on arbitrary `Q = (a, b)`
(Section 3, line 635)**: On the 3-vertex path `(-1, 0) — (0, 5/2) — (1, 0)`, the graph is
`3`-local (`t = 3 > 1`), yet for query segment `a = (0, 0), b = (1, 0)` with `u = 0, v = 2`,
the oracle outputs `r = 1`, while `d_dF(ab, P_G(u, v)) = 5/2 > 2 = (t + 1) * r / 2`!
(In contrast, the sharp repaired bound `d_dF(ab, P_G(u, v)) ≤ t * r = 3` holds.) -/
theorem counterexample_t_local_arbitrary_segment :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let pos : Fin 3 → Point2 :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 5 / 2], WithLp.toLp 2 ![(1 : ℝ), 0]]
    let a : Point2 := WithLp.toLp 2 ![(0 : ℝ), 0]
    let b : Point2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    IsTLocal G pos 3 ∧
    graphBridgeRadius (by omega) G pos 0 2 a b = 1 ∧
    ((3 + 1 : ℝ) * graphBridgeRadius (by omega) G pos 0 2 a b / 2) <
      graphFrechetDist G pos (by omega) ![a, b] 0 2 := by
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  set pos : Fin 3 → Point2 :=
    ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 5 / 2], WithLp.toLp 2 ![(1 : ℝ), 0]]
  set a : Point2 := WithLp.toLp 2 ![(0 : ℝ), 0]
  set b : Point2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hd0a : dist (pos 0) a = 1 := by
    have hsq : dist (pos 0) a ^ 2 = 1 ^ 2 := by rw [dist_pt2_sq]; simp [pos, a]
    nlinarith [dist_nonneg (x := pos 0) (y := a)]
  have hd2b : dist (pos 2) b = 0 := by simp [pos, b]
  have hd1a : dist (pos 1) a = 5 / 2 := by
    have hsq : dist (pos 1) a ^ 2 = (5 / 2) ^ 2 := by rw [dist_pt2_sq]; simp [pos, a]
    nlinarith [dist_nonneg (x := pos 1) (y := a)]
  have hd1b : dist (pos 1) b = Real.sqrt (29 / 4) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_pt2_sq]; simp [pos, b]; norm_num
  have hd1b_gt : (5 / 2 : ℝ) < dist (pos 1) b := by
    rw [hd1b]; have h : (5 / 2 : ℝ) ^ 2 < 29 / 4 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by positivity) h
  have hd2a : dist (pos 2) a = 1 := by
    have hsq : dist (pos 2) a ^ 2 = 1 ^ 2 := by rw [dist_pt2_sq]; simp [pos, a]
    nlinarith [dist_nonneg (x := pos 2) (y := a)]
  have hloc3 : IsTLocal G pos 3 := by
    refine ⟨by norm_num, fun c r hr u v hu hv ↦ ?_⟩
    rw [Metric.mem_closedBall] at hu hv
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil, fun x hx ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx
        rw [Metric.mem_closedBall]; linarith⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun x hx ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rw [Metric.mem_closedBall]
          rcases hx with rfl | rfl <;> linarith⟩
      · have h02 : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
          fin_cases u <;> fin_cases v <;> simp_all [G, SimpleGraph.pathGraph_adj]
        have hboth : dist (pos 0) c ≤ r ∧ dist (pos 2) c ≤ r := by
          rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu, hv⟩
          · exact ⟨hv, hu⟩
        have hsq0 : (-1 - c 0) ^ 2 + (0 - c 1) ^ 2 ≤ r ^ 2 := by
          have h1 : dist (pos 0) c ^ 2 ≤ r ^ 2 := by
            nlinarith [hboth.1, dist_nonneg (x := pos 0) (y := c)]
          rw [dist_pt2_sq] at h1; simpa [pos] using h1
        have hsq2 : (1 - c 0) ^ 2 + (0 - c 1) ^ 2 ≤ r ^ 2 := by
          have h1 : dist (pos 2) c ^ 2 ≤ r ^ 2 := by
            nlinarith [hboth.2, dist_nonneg (x := pos 2) (y := c)]
          rw [dist_pt2_sq] at h1; simpa [pos] using h1
        have h1_in : dist (pos 1) c ≤ 3 * r := by
          apply dist_pt2_le_of_sq (by linarith)
          simp only [pos, Matrix.cons_val_one, PiLp.toLp_apply, Matrix.cons_val_zero]
          nlinarith [sq_nonneg (4 * c 1 + 5 / 4)]
        have h01 : G.Adj 0 1 := by simp [G, SimpleGraph.pathGraph_adj]
        have h12 : G.Adj 1 2 := by simp [G, SimpleGraph.pathGraph_adj]
        rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil),
            fun x hx ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rw [Metric.mem_closedBall]
          rcases hx with rfl | rfl | rfl <;> linarith
        · refine ⟨SimpleGraph.Walk.cons h12.symm (SimpleGraph.Walk.cons h01.symm
            SimpleGraph.Walk.nil), fun x hx ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rw [Metric.mem_closedBall]
          rcases hx with rfl | rfl | rfl <;> linarith
  have hrad : graphBridgeRadius (by omega) G pos 0 2 a b = 1 := by
    apply le_antisymm
    · rw [← hasGraphBridge_iff_radius_le]
      refine ⟨by rw [hd0a, hd2b]; norm_num, 2, 2, by linarith [hd2a], by linarith [hd2b],
        Or.inl rfl⟩
    · have h1 := (hasGraphBridge_iff_radius_le (by omega) G pos 0 2 a b
        (graphBridgeRadius (by omega) G pos 0 2 a b)).mpr le_rfl
      have := (le_max_left _ _).trans h1.1
      linarith [hd0a]
  refine ⟨hloc3, hrad, ?_⟩
  rw [hrad]
  have hge_52 : (5 / 2 : ℝ) ≤ graphFrechetDist G pos (by omega) ![a, b] 0 2 := by
    obtain ⟨w0⟩ := isTLocal_reachable G pos hloc3 0 2
    have hne : { c : ℝ | ∃ w : G.Walk 0 2, w.IsPath ∧
        c = discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) }.Nonempty :=
      ⟨_, w0.toPath.1, w0.toPath.2, rfl⟩
    rw [graphFrechetDist_eq_sInf]
    apply le_csInf hne
    rintro c ⟨w, _, rfl⟩
    -- Every walk from `0` to `2` in `pathGraph 3` MUST visit vertex `1`!
    have h1_mem : (1 : Fin 3) ∈ w.support := by
      have hne02 : ∀ {x y : Fin 3} (p : G.Walk x y), x = 0 → y = 2 → (1 : Fin 3) ∈ p.support := by
        intro x y p; induction p with
        | nil => intro hx hy; exact absurd (hx.symm.trans hy) (by decide)
        | @cons x y z hxy p' _ =>
          intro hx _; subst hx
          have hy1 : y = 1 := by
            fin_cases y <;> simp_all [G, SimpleGraph.pathGraph_adj]
          subst hy1; simp
      exact hne02 w rfl rfl
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1_mem
    have hle_self : discreteFrechet (walkCurve pos w) ![a, b] (Nat.succ_pos _) (by omega) ≤
        discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) := by
      rw [discreteFrechet_comm]
    rw [discreteFrechet_succ_le_iff _ _ (Nat.succ_pos _) Nat.zero_lt_one] at hle_self
    obtain ⟨s, hs, hpre, hsuf⟩ := hle_self
    rw [discreteFrechet_one_le_iff] at hpre
    by_cases his : i ≤ s
    · have h1 := hpre ⟨i, by omega⟩
      have h1' : dist (pos (w.getVert i)) a ≤
          discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) := by
        simpa [takeCurve_apply, walkCurve_apply] using h1
      rw [hi_eq, hd1a] at h1'; exact h1'
    · have h2 : dist (pos (w.getVert i)) b ≤
          discreteFrechet ![a, b] (walkCurve pos w) (by omega) (Nat.succ_pos _) := by
        rcases hsuf with h1' | ⟨_, h2'⟩
        · simpa [walkCurve_apply] using h1' ⟨i, by omega⟩ (by dsimp; omega)
        · simpa [walkCurve_apply] using h2' ⟨i, by omega⟩ (by dsimp; omega)
      rw [hi_eq] at h2; linarith [hd1b_gt]
  linarith

/-! ### Section 5: Concrete Planar Local-Graph Oracles (`thm:graph:1-local`, `thm:t-local-apx`) -/

/-- Closed-neighborhood point set `{pos i} ∪ {pos j | G.Adj i j}` of vertex `i` in `(G, pos)`. -/
@[expose] noncomputable def graphNbrPts {n : ℕ} (G : SimpleGraph (Fin n)) (pos : Fin n → Point2)
    (i : Fin n) : Finset Point2 := by
  classical
  exact insert (pos i) ((Finset.univ.filter (G.Adj i)).image pos)

/-- Concrete planar range-searching oracle (`T_edge` + `T_annu`, Section 3 lines 599–627) for a
geometric graph `(G, pos)` on `Fin n`. -/
structure GraphBridgeOracle {n : ℕ} (G : SimpleGraph (Fin n)) (pos : Fin n → Point2) where
  /-- Disk-neighbor range oracle `T_edge` for graph edges and vertices. -/
  edgeOracle : EdgeRangeOracle pos (graphNbrPts G pos)
  /-- Annulus reporting oracle `T_annu` over the graph vertex positions. -/
  annulus : AnnulusOracle pos

/-- Total DAG node count of a `GraphBridgeOracle`. -/
noncomputable def GraphBridgeOracle.space {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point2}
    (O : GraphBridgeOracle G pos) : ℕ :=
  O.edgeOracle.space + O.annulus.space

/-- `O*(√n)` decision procedure for `HasGraphBridge G pos u v a b R` (Section 3, L609 & L621). -/
noncomputable def GraphBridgeOracle.decideBridge {n : ℕ} {G : SimpleGraph (Fin n)}
    {pos : Fin n → Point2} (O : GraphBridgeOracle G pos)
    (u v : Fin n) (a b : Point2) (R : ℝ) : Bool × ℕ :=
  if max (dist (pos u) a) (dist (pos v) b) ≤ R then
    let res := O.edgeOracle.query a b R
    (res.1, res.2 + 2)
  else
    (false, 2)

/-- Randomized interpolating search query returning the EXACT bridge radius `r*` deterministically
for EVERY random sample `σ : Fin s → Fin (2 * n)` (`s = √n + 1`), together with the exact total
comparison count via `Cslib.Query.lowerBoundQ` and 2 annulus queries (`Section 3,
  lines 614–621`). -/
noncomputable def GraphBridgeOracle.queryBridge {n s : ℕ} {G : SimpleGraph (Fin n)}
    {pos : Fin n → Point2} (O : GraphBridgeOracle G pos)
    (u v : Fin n) (a b : Point2) (σ : Fin s → Fin (2 * n)) : ℝ × ℕ :=
  let dec (R : ℝ) : Bool := (O.decideBridge u v a b R).1
  let decCost (R : ℝ) : ℕ := (O.decideBridge u v a b R).2 + 1
  let sampleVals : List ℝ := (List.finRange s).map fun i ↦ candDist2 pos a b (σ i)
  let s1 := sortReals sampleVals
  let t1 (m : ℕ) : Bool := if h : m < s1.length then !(dec (s1[m]'h)) else false
  let q1 := Cslib.Query.lowerBoundQ 0 s1.length
  let o1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf t1
  let w1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
    | .probe m => if h : m < s1.length then decCost (s1[m]'h) else 1
  let (R₁, R₂, _) := bracketFromSample dec sampleVals
  let qa := O.annulus.queryOpen a R₁ R₂
  let qb := O.annulus.queryOpen b R₁ R₂
  let openVals : List ℝ :=
    qa.1.map (fun i ↦ dist (pos i) a) ++ qb.1.map (fun i ↦ dist (pos i) b)
  let candVals : List ℝ := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
  let s2 := sortReals candVals
  let t2 (m : ℕ) : Bool := if h : m < s2.length then !(dec (s2[m]'h)) else false
  let q2 := Cslib.Query.lowerBoundQ 0 s2.length
  let o2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf t2
  let w2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
    | .probe m => if h : m < s2.length then decCost (s2[m]'h) else 1
  let res := matousekSearch dec sampleVals fun r1 r2 ↦
    (O.annulus.queryOpen a r1 r2).1.map (fun i ↦ dist (pos i) a) ++
    (O.annulus.queryOpen b r1 r2).1.map (fun i ↦ dist (pos i) b)
  (res.1, q1.cost o1 w1 + qa.2 + qb.2 + q2.cost o2 w2 + openVals.length)

private lemma nat_log_le_real_log_lg (m : ℕ) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
  by_cases hm : m = 0
  · subst hm; simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) + 2 := by
      have : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith

private lemma real_log_ge_one_lg {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have := Real.log_le_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at this

private lemma real_log_two_n_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * (n : ℝ) + 3) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have hL : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := real_log_ge_one_lg hn
  have hle : 2 * (n : ℝ) + 3 ≤ 2 * ((n : ℝ) + 2) := by linarith
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have hlog2 : Real.log 2 ≤ 2 := by
    have he : (2 : ℝ) ≤ Real.exp 2 := by
      have h1e : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2e : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2e]; nlinarith
    have := Real.log_le_log (by norm_num) he
    rwa [Real.log_exp] at this
  linarith

private lemma avg_le_of_pointwise_graph {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (A B : ℝ) (h : ∀ x, f x ≤ A + B * g x) :
    (∑ x : α, f x) / ((Fintype.card α : ℕ) : ℝ) ≤
      A + B * ((∑ x : α, g x) / ((Fintype.card α : ℕ) : ℝ)) := by
  have hc : (0 : ℝ) < ((Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  rw [div_le_iff₀ hc]
  have hsum : ∑ x : α, f x ≤ ∑ x : α, (A + B * g x) :=
    Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ h x
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
  have hmul : (A + B * ((∑ x : α, g x) / ((Fintype.card α : ℕ) : ℝ))) *
      ((Fintype.card α : ℕ) : ℝ) =
      ((Fintype.card α : ℕ) : ℝ) * A + B * ∑ x : α, g x := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm A]
  linarith only [hsum, hmul]

/-- Core Section 3 construction: builds `GraphBridgeOracle` of space `O((n + m) log n)` answering
exact `graphBridgeRadius` queries in `O*(√n)` expected comparisons (`≤ C * √n * log⁴(n + 2)`). -/
theorem exists_graphBridgeOracle {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (pos : Fin n → Point2) :
    ∃ O : GraphBridgeOracle G pos,
      O.space ≤ 3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) + 40 * n ∧
      (∀ (u v : Fin n) (a b : Point2) (R : ℝ),
        ((O.decideBridge u v a b R).1 = true ↔ HasGraphBridge G pos u v a b R) ∧
        ((O.decideBridge u v a b R).2 : ℝ) ≤
          500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500002) ∧
      (∀ (u v : Fin n) (a b : Point2),
        let s := Nat.sqrt n + 1
        (∀ σ : Fin s → Fin (2 * n),
          (O.queryBridge u v a b σ).1 = graphBridgeRadius hn G pos u v a b) ∧
        (∑ σ : Fin s → Fin (2 * n), ((O.queryBridge u v a b σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ) ≤
          16000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10000000) := by
  classical
  have hne : ∀ i : Fin n, (graphNbrPts G pos i).Nonempty := fun i ↦ by
    dsimp only [graphNbrPts]; exact Finset.insert_nonempty _ _
  have hunion : (Finset.univ.biUnion (graphNbrPts G pos)).card ≤ 2 * n := by
    have hsub : Finset.univ.biUnion (graphNbrPts G pos) ⊆ Finset.univ.image pos := by
      intro q hq
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
      simp only [graphNbrPts, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rcases hi with rfl | ⟨j, _, rfl⟩
      · exact Finset.mem_image_of_mem pos (Finset.mem_univ i)
      · exact Finset.mem_image_of_mem pos (Finset.mem_univ j)
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp; omega))
  obtain ⟨Te, hspe, hqe⟩ := exists_edgeRangeOracle hn pos (graphNbrPts G pos) hne hunion
  obtain ⟨Ta, hspa, hqa⟩ := exists_annulusOracle hn pos
  let O : GraphBridgeOracle G pos := ⟨Te, Ta⟩
  have hsum_nbr : ∑ i : Fin n, (graphNbrPts G pos i).card ≤ n + 2 * G.edgeFinset.card := by
    have hdeg_le : ∀ i : Fin n, (graphNbrPts G pos i).card ≤ 1 + G.degree i := by
      intro i
      unfold graphNbrPts
      refine (Finset.card_insert_le _ _).trans ?_
      rw [Nat.add_comm]
      refine Nat.add_le_add_left (Finset.card_image_le.trans (le_of_eq ?_)) 1
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
    calc ∑ i : Fin n, (graphNbrPts G pos i).card
        ≤ ∑ i : Fin n, (1 + G.degree i) := Finset.sum_le_sum fun i _ ↦ hdeg_le i
      _ = ∑ _i : Fin n, 1 + ∑ i : Fin n, G.degree i := Finset.sum_add_distrib
      _ = n + 2 * G.edgeFinset.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
              G.sum_degrees_eq_twice_card_edges]
  have hO_sp : O.space ≤ 3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) + 40 * n := by
    dsimp only [GraphBridgeOracle.space, O]
    have h1 : n + ∑ i : Fin n, (graphNbrPts G pos i).card ≤ 2 * (n + G.edgeFinset.card) := by
      omega
    have h2 : 1300 * (Nat.log 2 n + 2) * (n + ∑ i : Fin n, (graphNbrPts G pos i).card) ≤
        2600 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) := by
      have := Nat.mul_le_mul_left (1300 * (Nat.log 2 n + 2)) h1
      linarith
    have h3 : 800 * (Nat.log 2 n + 2) * n ≤ 800 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hsum_c : 2600 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) +
        800 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) =
        3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) := by ring
    omega
  set L := Real.log ((n : ℝ) + 2)
  have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one_lg hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hdec_spec : ∀ (u v : Fin n) (a b : Point2) (R : ℝ),
      ((O.decideBridge u v a b R).1 = true ↔ HasGraphBridge G pos u v a b R) ∧
      ((O.decideBridge u v a b R).2 : ℝ) ≤
        500000 * Real.sqrt (n : ℝ) * L ^ 3 + 500002 := by
    intro u v a b R
    dsimp only [GraphBridgeOracle.decideBridge, O]
    by_cases hΔ : max (dist (pos u) a) (dist (pos v) b) ≤ R
    · simp only [hΔ, ↓reduceIte]
      have hq := hqe a b R
      constructor
      · rw [hq.1]
        simp only [HasGraphBridge, hΔ, true_and]
        constructor
        · rintro ⟨u', hua, q, hqn, hqb⟩
          simp only [graphNbrPts, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hqn
          rcases hqn with rfl | ⟨v', hadj, rfl⟩
          · exact ⟨u', u', hua, hqb, Or.inl rfl⟩
          · exact ⟨u', v', hua, hqb, Or.inr hadj⟩
        · rintro ⟨u', v', hua, hvb, hbr⟩
          refine ⟨u', hua, pos v', ?_, hvb⟩
          simp only [graphNbrPts, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          rcases hbr with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ⟨v', hadj, rfl⟩
      · have h2 := hq.2; push_cast; linarith
    · simp only [hΔ, ↓reduceIte]
      constructor
      · simp only [Bool.false_eq_true, false_iff]; intro h; exact hΔ h.1
      · have : (0 : ℝ) ≤ 500000 * Real.sqrt (n : ℝ) * L ^ 3 := by positivity
        push_cast; linarith
  refine ⟨O, hO_sp, hdec_spec, ?_⟩
  intro u v a b
  dsimp only
  set s := Nat.sqrt n + 1
  set rStar := graphBridgeRadius hn G pos u v a b
  set cand := candDist2 pos a b
  let dec (R : ℝ) : Bool := (O.decideBridge u v a b R).1
  have hdec_iff : ∀ R : ℝ, dec R = true ↔ rStar ≤ R := fun R ↦
    (hdec_spec u v a b R).1.trans (hasGraphBridge_iff_radius_le hn G pos u v a b R)
  have hmem_rStar : ∃ idx : Fin (2 * n), cand idx = rStar :=
    exists_candDist2_eq_radius hn G pos u v a b
  let extractOpen (R₁ R₂ : Option ℝ) : List ℝ :=
    (Ta.queryOpen a R₁ R₂).1.map (fun i ↦ dist (pos i) a) ++
    (Ta.queryOpen b R₁ R₂).1.map (fun i ↦ dist (pos i) b)
  have hextract : ∀ R₁ R₂ x, x ∈ extractOpen R₁ R₂ ↔
      (∃ idx : Fin (2 * n), cand idx = x) ∧ (∀ r₁ ∈ R₁, r₁ < x) ∧ (∀ r₂ ∈ R₂, x < r₂) := by
    intro R₁ R₂ x
    have ha := (hqa a R₁ R₂).1
    have hb := (hqa b R₁ R₂).1
    simp only [extractOpen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · obtain ⟨h1, h2⟩ := (ha i).mp hi
        refine ⟨⟨⟨2 * i.val, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist2, show (2 * i.val) / 2 = i.val by omega]
      · obtain ⟨h1, h2⟩ := (hb i).mp hi
        refine ⟨⟨⟨2 * i.val + 1, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist2, show (2 * i.val + 1) / 2 = i.val by omega]
    · rintro ⟨⟨idx, rfl⟩, h1, h2⟩
      set i : Fin n := ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      by_cases hmod : idx.val % 2 = 0
      · left; refine ⟨i, (ha i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist2, i, hmod] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist2, i, hmod] using this
        · simp [cand, candDist2, i, hmod]
      · right; refine ⟨i, (hb i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist2, i, hmod] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist2, i, hmod] using this
        · simp [cand, candDist2, i, hmod]
  constructor
  · intro σ
    dsimp only [GraphBridgeOracle.queryBridge, O]
    exact (matousekSearch_spec cand rStar hmem_rStar dec hdec_iff
      ((List.finRange s).map fun i ↦ cand (σ i)) extractOpen hextract).1
  · set B_real : ℝ := 500000 * Real.sqrt (n : ℝ) * L ^ 3 + 500003
    have hB_pos : 0 ≤ B_real := by positivity
    set B_nat : ℕ := Nat.floor B_real
    have hdec_le_nat : ∀ R : ℝ, ((O.decideBridge u v a b R).2 + 1 : ℕ) ≤ B_nat := by
      intro R; refine Nat.le_floor ?_
      have h := (hdec_spec u v a b R).2; push_cast; dsimp only [B_real]; linarith
    have hB_nat_le : (B_nat : ℝ) ≤ B_real := Nat.floor_le hB_pos
    have hsample_bound : ∀ σ : Fin s → Fin (2 * n),
        ((O.queryBridge u v a b σ).2 : ℝ) ≤
          15100000 * Real.sqrt (n : ℝ) * L ^ 4 + 9000000 +
            2 * ((matousekOpenSet cand rStar σ).card : ℝ) := by
      intro σ
      dsimp only [GraphBridgeOracle.queryBridge, O]
      set sampleVals := (List.finRange s).map fun i ↦ cand (σ i)
      have hbr_mem := mem_matousekOpenSet_of_bracket cand rStar dec hdec_iff σ
      rcases hbr : bracketFromSample dec sampleVals with ⟨R₁, R₂, c₁⟩
      rw [hbr] at hbr_mem; dsimp only at hbr_mem ⊢
      set qa := Ta.queryOpen a R₁ R₂
      set qb := Ta.queryOpen b R₁ R₂
      set openVals := qa.1.map (fun i ↦ dist (pos i) a) ++ qb.1.map (fun i ↦ dist (pos i) b)
      set candVals := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
      have hlen_le_open : openVals.length ≤ (matousekOpenSet cand rStar σ).card := by
        let S0 : Finset (Fin (2 * n)) :=
          qa.1.toFinset.image (fun i ↦ ⟨2 * i.val, by omega⟩) ∪
          qb.1.toFinset.image (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
        have hsub_open : S0 ⊆ matousekOpenSet cand rStar σ := by
          intro idx hidx
          simp only [S0, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hidx
          rcases hidx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · apply hbr_mem
            have h := (hqa a R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist2, show (2 * i.val) / 2 = i.val by omega] using h
          · apply hbr_mem
            have h := (hqa b R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist2, show (2 * i.val + 1) / 2 = i.val by omega] using h
        have hdisj : Disjoint (qa.1.toFinset.image fun i : Fin n ↦ (⟨2 * i.val,
          by omega⟩ : Fin (2 * n)))
            (qb.1.toFinset.image fun i : Fin n ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx2
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        have hS0_card : S0.card = qa.1.length + qb.1.length := by
          dsimp only [S0]
          rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega)),
              Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega)),
              List.toFinset_card_of_nodup (hqa a R₁ R₂).2.1,
              List.toFinset_card_of_nodup (hqa b R₁ R₂).2.1]
        have hopen_len : openVals.length = qa.1.length + qb.1.length := by
          simp [openVals, List.length_append, List.length_map]
        rw [hopen_len, ← hS0_card]; exact Finset.card_le_card hsub_open
      have hopen_le_2n : openVals.length ≤ 2 * n :=
        hlen_le_open.trans ((Finset.card_le_univ _).trans (by simp))
      have hcand_le : candVals.length ≤ 2 * n + 1 := by
        cases R₂ <;> simp [candVals] <;> omega
      let o1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if h : m < (sortReals sampleVals).length then !(dec ((sortReals sampleVals)[m]'h))
        else false
      let w1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
        | .probe m => if h : m < (sortReals sampleVals).length then
            (O.decideBridge u v a b ((sortReals sampleVals)[m]'h)).2 + 1 else 1
      let o2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if h : m < (sortReals candVals).length then !(dec ((sortReals candVals)[m]'h))
        else false
      let w2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
        | .probe m => if h : m < (sortReals candVals).length then
            (O.decideBridge u v a b ((sortReals candVals)[m]'h)).2 + 1 else 1
      have hq1_le : (Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 ≤
          B_nat * (Nat.log 2 s + 1) := by
        have hc := Cslib.Query.cost_lowerBoundQ_le o1 w1
          (c := B_nat) (lo := 0) (hi := (sortReals sampleVals).length)
          (fun k _ hk ↦ by dsimp only [w1]; simp only [hk, ↓reduceDIte]; exact hdec_le_nat _)
        have hlen1 : (sortReals sampleVals).length - 0 = s := by
          rw [Nat.sub_zero, sortReals_length]; simp [sampleVals]
        rwa [hlen1] at hc
      have hq2_le : (Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 ≤
          B_nat * (Nat.log 2 (2 * n + 1) + 1) := by
        have hc := Cslib.Query.cost_lowerBoundQ_le o2 w2
          (c := B_nat) (lo := 0) (hi := (sortReals candVals).length)
          (fun k _ hk ↦ by dsimp only [w2]; simp only [hk, ↓reduceDIte]; exact hdec_le_nat _)
        have hlog2 : Nat.log 2 ((sortReals candVals).length - 0) ≤ Nat.log 2 (2 * n + 1) := by
          rw [Nat.sub_zero, sortReals_length]; exact Nat.log_mono_right hcand_le
        exact hc.trans (Nat.mul_le_mul_left _ (by omega))
      have hs_le_2n : s ≤ 2 * n + 1 := by have := Nat.sqrt_le_self n; omega
      have hlog2n : ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ≤ 7 * L := by
        have h1 := nat_log_le_real_log_lg (2 * n + 1)
        have h2 : Real.log (((2 * n + 1 : ℕ) : ℝ) + 2) ≤ Real.log (2 * (n : ℝ) + 3) := by
          apply Real.log_le_log (by positivity); push_cast; linarith
        have h3 := real_log_two_n_le hn
        push_cast; linarith
      have hlogs : ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ 7 * L := by
        have hm : Nat.log 2 s ≤ Nat.log 2 (2 * n + 1) := Nat.log_mono_right hs_le_2n
        have hmR : ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show Nat.log 2 s + 1 ≤ Nat.log 2 (2 * n + 1) + 1 by omega)
        exact hmR.trans hlog2n
      have hq12R : (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 +
          (Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
          B_real * (14 * L) := by
        have h1R : (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 : ℕ)
          : ℝ) ≤
            (B_nat : ℝ) * ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast hq1_le
        have h2R : (((Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
            (B_nat : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hq2_le
        have hp1 := mul_le_mul hB_nat_le hlogs (by positivity) hB_pos
        have hp2 := mul_le_mul hB_nat_le hlog2n (by positivity) hB_pos
        push_cast; linarith
      have hqa' := (hqa a R₁ R₂).2.2
      have hqb' := (hqa b R₁ R₂).2.2
      have hopenR : (openVals.length : ℝ) ≤ ((matousekOpenSet cand rStar σ).card : ℝ) := by
        exact_mod_cast hlen_le_open
      have hopen_sum : (qa.1.length : ℝ) + (qb.1.length : ℝ) = (openVals.length : ℝ) := by
        have : openVals.length = qa.1.length + qb.1.length := by
          simp [openVals, List.length_append, List.length_map]
        exact_mod_cast this.symm
      have hL3_le : Real.sqrt (n : ℝ) * L ^ 3 ≤ Real.sqrt (n : ℝ) * L ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge (by omega : 3 ≤ 4)) (Real.sqrt_nonneg _)
      have hsqL_le : L ≤ Real.sqrt (n : ℝ) * L ^ 4 := by
        calc L = 1 * L ^ 1 := by ring
          _ ≤ Real.sqrt (n : ℝ) * L ^ 4 :=
              mul_le_mul hsqrt_ge (pow_le_pow_right₀ hL_ge (by omega : 1 ≤ 4))
                (by positivity) (by positivity)
      have hq12R' :
          (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 : ℕ) : ℝ) +
          (((Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
          7000000 * Real.sqrt (n : ℝ) * L ^ 4 + 7000042 * L := by
        have h1 : B_real * (14 * L) = 7000000 * Real.sqrt (n : ℝ) * L ^ 4 + 7000042 * L := by
          dsimp only [B_real]; ring
        push_cast at hq12R; linarith only [hq12R, h1]
      push_cast
      linarith only [hq12R', hqa', hqb', hopenR, hopen_sum, hL3_le, hsqL_le]
    have : Nonempty (Fin s → Fin (2 * n)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    have havg_le : (∑ σ : Fin s → Fin (2 * n), ((O.queryBridge u v a b σ).2 : ℝ)) /
        ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ) ≤
        15100000 * Real.sqrt (n : ℝ) * L ^ 4 + 9000000 +
          2 * ((∑ σ : Fin s → Fin (2 * n), ((matousekOpenSet cand rStar σ).card : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ)) :=
      avg_le_of_pointwise_graph
        (fun σ ↦ ((O.queryBridge u v a b σ).2 : ℝ))
        (fun σ ↦ ((matousekOpenSet cand rStar σ).card : ℝ))
        (15100000 * Real.sqrt (n : ℝ) * L ^ 4 + 9000000) 2 hsample_bound
    have hmat := matousek_expected_candidates_le (M := 2 * n) (s := s) (by omega) cand rStar
    have hdiv_sqrt : 2 * ((2 * n : ℕ) : ℝ) / ((s : ℝ) + 1) ≤ 4 * Real.sqrt (n : ℝ) := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hs1_pos]
      have hsq_lt : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.lt_succ_sqrt n
      have hrt_le : Real.sqrt (n : ℝ) ≤ (s : ℝ) + 1 := by
        have h1 : Real.sqrt (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; exact hsq_lt.le
        push_cast at h1 ⊢; dsimp only [s]; push_cast; linarith
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (by positivity)).symm
      push_cast; nlinarith
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL_ge
    have hsqL4 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 4 :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) hL4
    have hpos_term : 0 ≤ Real.sqrt (n : ℝ) * L ^ 4 := by positivity
    linarith only [havg_le, hmat, hdiv_sqrt, hsqL4, hpos_term]

/-- **Theorem `thm:graph:1-local`** (Section 3, line 624): For any `1`-local planar geometric graph
`G` on `n` vertices and `m = |E|` edges, there exists a `GraphBridgeOracle` of space `O*(n + m)`
computing the EXACT discrete Fréchet distance `d_dF(ab, P_G(u, v))` for all `u, v` and all
`a, b ∈ ℝ²` in `O*(√n)` expected query comparisons. -/
theorem thm_graph_one_local {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pos : Fin n → Point2) (hloc : IsTLocal G pos 1) :
    ∃ O : GraphBridgeOracle G pos,
      O.space ≤ 3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) + 40 * n ∧
      (∀ (u v : Fin n) (a b : Point2),
        let s := Nat.sqrt n + 1
        (∀ σ : Fin s → Fin (2 * n),
          (O.queryBridge u v a b σ).1 = graphFrechetDist G pos (by omega) ![a, b] u v) ∧
        (∑ σ : Fin s → Fin (2 * n), ((O.queryBridge u v a b σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ) ≤
          16000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10000000) := by
  obtain ⟨O, hsp, _, hq⟩ := exists_graphBridgeOracle hn G pos
  refine ⟨O, hsp, fun u v a b ↦ ?_⟩
  obtain ⟨hex, hexp⟩ := hq u v a b
  refine ⟨fun σ ↦ (hex σ).trans (claim_r hn G pos hloc u v a b).symm, hexp⟩

/-- **Theorem `thm:graph:1-local` (Delaunay `O*(n)` space specialization)** (Section 3, line 626):
When `G = DT(P)` on a general-position planar point set `P` of size `n ≥ 1`, `m ≤ 3n` by
`PaperLib.Geometry.Euclidean.DelaunayEdges.card_delaunayEdges_le_three_mul`, yielding an `O*(n)`
(`≤ O(n log n)`) space exact distance oracle with `O*(√n)` expected query time. -/
theorem thm_graph_delaunay_space {P : Finset Point2} (hP : 1 ≤ P.card)
    (hgp : InGeneralPosition P) (e : Fin P.card ≃ P) :
    let G : SimpleGraph (Fin P.card) := (delaunaySimpleGraph P).comap e
    let pos : Fin P.card → Point2 := fun i ↦ (e i).1
    ∃ O : GraphBridgeOracle G pos,
      O.space ≤ 13600 * (Nat.log 2 P.card + 2) * P.card + 40 * P.card ∧
      (∀ (u v : Fin P.card) (a b : Point2),
        let s := Nat.sqrt P.card + 1
        (∀ σ : Fin s → Fin (2 * P.card),
          (O.queryBridge u v a b σ).1 = graphFrechetDist G pos (by omega) ![a, b] u v) ∧
        (∑ σ : Fin s → Fin (2 * P.card), ((O.queryBridge u v a b σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * P.card)) : ℕ) : ℝ) ≤
          16000000 * Real.sqrt (P.card : ℝ) * (Real.log ((P.card : ℝ) + 2)) ^ 4 + 10000000) := by
  classical
  dsimp only
  set G : SimpleGraph (Fin P.card) := (delaunaySimpleGraph P).comap e
  set pos : Fin P.card → Point2 := fun i ↦ (e i).1
  have hloc : IsTLocal G pos 1 := by
    have hdt := (obs_delaunay_one_local hgp).1
    refine ⟨le_rfl, fun c r hr u v hu hv ↦ ?_⟩
    obtain ⟨w, hw⟩ := hdt.2 c r hr (e u) (e v) hu hv
    let f : delaunaySimpleGraph P →g G :=
      { toFun := e.symm, map_rel' := fun hadj ↦ by simpa [G] using hadj }
    have heu : e.symm (e u) = u := e.symm_apply_apply u
    have hev : e.symm (e v) = v := e.symm_apply_apply v
    refine ⟨(w.map f).copy heu hev, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [pos, f] using hw y hy
  have hedges : G.edgeFinset.card ≤ 3 * P.card := by
    let φ : Sym2 (Fin P.card) → Sym2 Point2 := Sym2.map pos
    have hsub : G.edgeFinset.image φ ⊆ delaunayEdges P := by
      intro s hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hs
      induction e' using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he'
        exact mk_mem_delaunayEdges_iff.mpr he'
    have hinj : Set.InjOn φ (G.edgeFinset : Set (Sym2 (Fin P.card))) := by
      intro e₁ _ e₂ _ hφ
      have hpos_inj : Function.Injective pos := fun i j h ↦ e.injective (Subtype.ext h)
      exact Sym2.map.injective hpos_inj hφ
    calc G.edgeFinset.card
        = (G.edgeFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (delaunayEdges P).card := Finset.card_le_card hsub
      _ ≤ 3 * P.card := card_delaunayEdges_le_three_mul P
  obtain ⟨O, hsp, hq⟩ := thm_graph_one_local hP G pos hloc
  refine ⟨O, ?_, hq⟩
  have h1 : 3400 * (Nat.log 2 P.card + 2) * (P.card + G.edgeFinset.card) ≤
      3400 * (Nat.log 2 P.card + 2) * (4 * P.card) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith

/-- **Theorem `thm:t-local-apx`** (Section 3, line 635) and **Sharp Repaired Arbitrary-Segment
Bound**: For any `t`-local graph (`t > 1`) on `n` vertices and `m = |E|` edges, there exists an
`O*(n + m)`-space oracle answering queries in `O*(√n)` expected time such that:
1. For any `u, v`, `r = queryBridge u v (pos u) (pos v)` satisfies
   `r ≤ d_dF(uv, P_G(u, v)) ≤ (t + 1) * r / 2` (exact statement for `Q = uv`).
2. For any `u, v` and arbitrary `a, b ∈ ℝ²`, `r = queryBridge u v a b` satisfies the sharp
   repaired bound `r ≤ d_dF(ab, P_G(u, v)) ≤ t * r` (paired with
   `counterexample_t_local_arbitrary_segment` showing `(t + 1)r/2` fails for general `Q = ab`). -/
theorem thm_t_local_apx {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pos : Fin n → Point2) {t : ℝ} (ht : 1 < t) (hloc : IsTLocal G pos t) :
    ∃ O : GraphBridgeOracle G pos,
      O.space ≤ 3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) + 40 * n ∧
      (∀ (u v : Fin n) (a b : Point2),
        let s := Nat.sqrt n + 1
        (∀ σ : Fin s → Fin (2 * n),
          let r_uv := (O.queryBridge u v (pos u) (pos v) σ).1
          let r_ab := (O.queryBridge u v a b σ).1
          r_uv ≤ graphFrechetDist G pos (by omega) ![pos u, pos v] u v ∧
          graphFrechetDist G pos (by omega) ![pos u, pos v] u v ≤ (t + 1) * r_uv / 2 ∧
          r_ab ≤ graphFrechetDist G pos (by omega) ![a, b] u v ∧
          graphFrechetDist G pos (by omega) ![a, b] u v ≤ t * r_ab) ∧
        (∑ σ : Fin s → Fin (2 * n), ((O.queryBridge u v a b σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ) ≤
          16000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10000000) := by
  have _ := ht
  obtain ⟨O, hsp, _, hq⟩ := exists_graphBridgeOracle hn G pos
  refine ⟨O, hsp, fun u v a b ↦ ?_⟩
  obtain ⟨hex_ab, hexp⟩ := hq u v a b
  obtain ⟨hex_uv, _⟩ := hq u v (pos u) (pos v)
  refine ⟨fun σ ↦ ?_, hexp⟩
  dsimp only
  rw [hex_uv σ, hex_ab σ]
  exact ⟨graphBridgeRadius_le_graphFrechetDist hn G pos u v (pos u) (pos v)
      (isTLocal_reachable G pos hloc u v),
    graphFrechetDist_uv_le_of_isTLocal hn G pos hloc u v,
    graphBridgeRadius_le_graphFrechetDist hn G pos u v a b (isTLocal_reachable G pos hloc u v),
    graphFrechetDist_ab_le_of_isTLocal hn G pos hloc u v a b⟩

/-- **Corollary `cor:t-local-apx`** (Section 3, line 640): For any geometric `t`-spanner (`t > 1`),
applying `obs_spanner_implies_local` yields an `O*(n + m)`-space, `O*(√n)`-expected-time oracle
satisfying `r ≤ d_dF(uv, P_G(u, v)) ≤ (2t + 1) * r / 2` for `Q = uv` and the sharp repaired
`r ≤ d_dF(ab, P_G(u, v)) ≤ 2t * r` for arbitrary `Q = ab`. -/
theorem cor_t_local_apx {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pos : Fin n → Point2) {t : ℝ} (ht : 1 < t) (hsp : IsGeometricTSpanner G pos t) :
    ∃ O : GraphBridgeOracle G pos,
      O.space ≤ 3400 * (Nat.log 2 n + 2) * (n + G.edgeFinset.card) + 40 * n ∧
      (∀ (u v : Fin n) (a b : Point2),
        let s := Nat.sqrt n + 1
        (∀ σ : Fin s → Fin (2 * n),
          let r_uv := (O.queryBridge u v (pos u) (pos v) σ).1
          let r_ab := (O.queryBridge u v a b σ).1
          r_uv ≤ graphFrechetDist G pos (by omega) ![pos u, pos v] u v ∧
          graphFrechetDist G pos (by omega) ![pos u, pos v] u v ≤ (2 * t + 1) * r_uv / 2 ∧
          r_ab ≤ graphFrechetDist G pos (by omega) ![a, b] u v ∧
          graphFrechetDist G pos (by omega) ![a, b] u v ≤ (2 * t) * r_ab) ∧
        (∑ σ : Fin s → Fin (2 * n), ((O.queryBridge u v a b σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (2 * n)) : ℕ) : ℝ) ≤
          16000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10000000) :=
  thm_t_local_apx hn G pos (by linarith) (obs_spanner_implies_local G pos hsp)

/-! ### Section 6: Non-Degenerate Joint-Hypothesis Non-Vacuity Witness (`InGeneralPosition`) -/

/-- Unconditional non-degenerate intended-domain witness: the 4 planar points
`(0, 0), (3, 0), (0, 4), (1, 1)` are strictly in general position (`InGeneralPosition P`,
`|P| = 4`, no 3 collinear, no 4 cocircular), so `obs_delaunay_one_local` and
`thm_graph_delaunay_space` apply non-vacuously. -/
theorem exists_nondegenerate_general_position_four :
    ∃ P : Finset Point2, P.card = 4 ∧ InGeneralPosition P := by
  let p0 : Point2 := pt2 0 0
  let p1 : Point2 := pt2 3 0
  let p2 : Point2 := pt2 0 4
  let p3 : Point2 := pt2 1 1
  have h01 : p0 ≠ p1 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 0) h; norm_num [p0, p1, pt2_zero] at h0
  have h02 : p0 ≠ p2 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 1) h; norm_num [p0, p2, pt2_one] at h0
  have h03 : p0 ≠ p3 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 0) h; norm_num [p0, p3, pt2_zero] at h0
  have h12 : p1 ≠ p2 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 0) h; norm_num [p1, p2, pt2_zero] at h0
  have h13 : p1 ≠ p3 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 0) h; norm_num [p1, p3, pt2_zero] at h0
  have h23 : p2 ≠ p3 := fun h ↦ by
    have h0 := congrArg (fun p : Point2 ↦ p 0) h; norm_num [p2, p3, pt2_zero] at h0
  let P : Finset Point2 := {p0, p1, p2, p3}
  have hcard : P.card = 4 := by
    simp [P, h01, h02, h03, h12, h13, h23]
  -- Non-collinearity of any triple `(x, y, z)` follows from nonzero 2D cross product!
  have hnot_col : ∀ x y z : Point2,
      (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 →
      ¬ Collinear ℝ ({x, y, z} : Set Point2) := by
    intro x y z hcross hcol
    rw [collinear_iff_of_mem (Set.mem_insert x _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨t1, ht1⟩ := hv y (by simp)
    obtain ⟨t2, ht2⟩ := hv z (by simp)
    have hy0 : y 0 - x 0 = t1 * v 0 := by
      have := congrArg (fun p : Point2 ↦ p 0) ht1; simp at this; linarith
    have hy1 : y 1 - x 1 = t1 * v 1 := by
      have := congrArg (fun p : Point2 ↦ p 1) ht1; simp at this; linarith
    have hz0 : z 0 - x 0 = t2 * v 0 := by
      have := congrArg (fun p : Point2 ↦ p 0) ht2; simp at this; linarith
    have hz1 : z 1 - x 1 = t2 * v 1 := by
      have := congrArg (fun p : Point2 ↦ p 1) ht2; simp at this; linarith
    apply hcross; rw [hy0, hy1, hz0, hz1]; ring
  refine ⟨P, hcard, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc hac
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | (apply hnot_col; norm_num [p0, p1, p2, p3, pt2_zero, pt2_one])
  · intro c r _
    by_contra hgt; push Not at hgt
    have h4 : (P.filter fun p ↦ dist c p = r).card = 4 :=
      le_antisymm ((Finset.card_filter_le _ _).trans hcard.le) hgt
    have hall : P.filter (fun p ↦ dist c p = r) = P :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hmem : ∀ p ∈ P, dist c p ^ 2 = r ^ 2 := fun p hp ↦ by
      have := (Finset.mem_filter.mp (hall ▸ hp)).2; rw [this]
    have h0 := hmem p0 (by simp [P])
    have h1 := hmem p1 (by simp [P])
    have h2 := hmem p2 (by simp [P])
    have h3 := hmem p3 (by simp [P])
    rw [dist_pt2_sq] at h0 h1 h2 h3
    simp only [p0, p1, p2, p3, pt2_zero, pt2_one] at h0 h1 h2 h3
    nlinarith

end Papers.arxiv_2404_04065
