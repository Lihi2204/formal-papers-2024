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

public import Papers.arxiv_2412_15053.DualTree

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Dual-tree edge-covering machinery for contiguous vertex guards

This module develops the cyclic-arc and dual-tree covering lemmas used to prove Lemma 1,
Theorem 1's upper bound, and the `n = 8` two-guard sharpness result in `CombinatorialBounds.lean`.

## Main definitions

* `Papers.arxiv_2412_15053.VertexCoversEdges`: predicate that a polygon vertex sees every point
  on a given `Finset` of boundary edges.
* `Papers.arxiv_2412_15053.guardOfVertexArc`: constructs a `ContiguousGuard` placed at a vertex
  covering a cyclic arc of boundary edges.

## Main results

* `Papers.arxiv_2412_15053.chain_cover_list`: any `k` consecutive boundary edges are covered by
  `⌈k / 2⌉` vertex guards.
* `Papers.arxiv_2412_15053.deg2_tail_cover` and `Papers.arxiv_2412_15053.deg3_cherry_cover`:
  local 4-edge covering lemmas at ends of a longest dual-tree path.
* `Papers.arxiv_2412_15053.tree_diameter_ge_three_ends`: longest-path endpoint structure in any
  tree of maximum degree `≤ 3` on at least `6` vertices.
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Vertex edge-covering and contiguous guard assembly -/

/-- A vertex `v : Fin n` covers a set of boundary edges `E : Finset (Fin n)` if `poly v` sees
every point on every edge `e ∈ E`. -/
def VertexCoversEdges {n : ℕ} (poly : Polygon ℂ n) (v : Fin n) (E : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ∀ x ∈ poly.edgeSet ℝ e, Sees poly (poly v) x

theorem vertexCoversEdges_iff {n : ℕ} {poly : Polygon ℂ n} {v : Fin n} {E : Finset (Fin n)} :
    VertexCoversEdges poly v E ↔
      ∀ e ∈ E, ∀ x ∈ poly.edgeSet ℝ e, Sees poly (poly v) x := Iff.rfl

theorem VertexCoversEdges.union {n : ℕ} {poly : Polygon ℂ n} {v : Fin n}
    {E₁ E₂ : Finset (Fin n)} (h₁ : VertexCoversEdges poly v E₁)
    (h₂ : VertexCoversEdges poly v E₂) : VertexCoversEdges poly v (E₁ ∪ E₂) := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

theorem VertexCoversEdges.subset {n : ℕ} {poly : Polygon ℂ n} {v : Fin n}
    {E₁ E₂ : Finset (Fin n)} (hsub : E₁ ⊆ E₂) (h : VertexCoversEdges poly v E₂) :
    VertexCoversEdges poly v E₁ := fun e he => h e (hsub he)

/-- Every vertex `v` covers both of its incident boundary edges `prevVertex v` and `v`. -/
theorem vertexCoversEdges_incident {n : ℕ} (poly : Polygon ℂ n) (v : Fin n) :
    VertexCoversEdges poly v {prevVertex v, v} := by
  intro e he x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he
  · rw [he] at hx
    have hseg : poly.edgeSet ℝ (prevVertex v) = segment ℝ (poly (prevVertex v)) (poly v) := by
      rw [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate n (prevVertex v) = v from nextVertex_prevVertex v]
    rw [hseg] at hx
    have hsub : segment ℝ (poly v) x ⊆ segment ℝ (poly (prevVertex v)) (poly v) :=
      (convex_segment _ _).segment_subset (right_mem_segment _ _ _) hx
    exact sees_iff.mpr (hsub.trans (hseg ▸ edgeSet_subset_polyRegion poly (prevVertex v)))
  · rw [he] at hx
    have hseg : poly.edgeSet ℝ v = segment ℝ (poly v) (poly (nextVertex v)) := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]; rfl
    rw [hseg] at hx
    have hsub : segment ℝ (poly v) x ⊆ segment ℝ (poly v) (poly (nextVertex v)) :=
      (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hx
    exact sees_iff.mpr (hsub.trans (hseg ▸ edgeSet_subset_polyRegion poly v))

theorem boundaryParam_mem_edgeSet_of_mem_Icc {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc (m : ℝ) ((m : ℝ) + 1)) :
    poly.boundaryParam t = poly.edgePath ℝ ⟨m % n, Nat.mod_lt _ (NeZero.pos n)⟩ (t - m) := by
  set q := m / n
  set r := m % n
  have hr_lt : r < n := Nat.mod_lt _ (NeZero.pos n)
  have hm_eq : m = q * n + r := (Nat.div_add_mod' m n).symm
  have hper : poly.boundaryParam ((t - (q : ℕ) * (n : ℝ)) + (q : ℕ) * (n : ℝ)) =
      poly.boundaryParam (t - (q : ℕ) * (n : ℝ)) :=
    poly.periodic_boundaryParam.nat_mul q (t - (q : ℕ) * (n : ℝ))
  have ht_split : t = (t - (q : ℕ) * (n : ℝ)) + (q : ℕ) * (n : ℝ) := by ring
  conv_lhs => rw [ht_split, hper]
  have hm_cast : (m : ℝ) = (q : ℕ) * (n : ℝ) + (r : ℕ) := by exact_mod_cast hm_eq
  have hIcc : t - (q : ℕ) * (n : ℝ) ∈ Icc ((r : ℕ) : ℝ) (((r : ℕ) : ℝ) + 1) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [boundaryParam_eq_of_mem_Icc poly ⟨r, hr_lt⟩ hIcc]
  have hsub : t - (q : ℕ) * (n : ℝ) - ((⟨r, hr_lt⟩ : Fin n).val : ℝ) = t - (m : ℝ) := by
    linarith [hm_cast]
  rw [hsub, Polygon.edgePath, AffineMap.lineMap_apply_module]
  change poly ⟨r, hr_lt⟩ + (t - ↑m) • (poly (finRotate n ⟨r, hr_lt⟩) - poly ⟨r, hr_lt⟩) =
    (1 - (t - ↑m)) • poly ⟨r, hr_lt⟩ + (t - ↑m) • poly (finRotate n ⟨r, hr_lt⟩)
  simp only [Complex.real_smul]; push_cast; ring

/-- Construct a contiguous vertex guard placed at `poly v` covering `cyclicEdgeArc n start len`. -/
noncomputable def guardOfVertexArc {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (v start : Fin n)
    (len : ℕ) (hlen1 : 1 ≤ len) (hlenN : len ≤ n)
    (hcov : VertexCoversEdges poly v (cyclicEdgeArc n start len)) : ContiguousGuard poly where
  pos := poly v
  startParam := (start.val : ℝ)
  endParam := ((start.val + len : ℕ) : ℝ)
  param_le := by exact_mod_cast (show start.val ≤ start.val + len by omega)
  span_le := by
    have h1 : ((start.val + len : ℕ) : ℝ) - (start.val : ℝ) = (len : ℝ) := by push_cast; ring
    rw [h1]; exact_mod_cast hlenN
  pos_mem := vertex_mem_polyRegion poly v
  covers := by
    intro t ht
    by_cases htop : t = ((start.val + len : ℕ) : ℝ)
    · set m := start.val + len - 1
      have htI : t ∈ Icc (m : ℝ) ((m : ℝ) + 1) := by
        have hm1 : ((m : ℕ) : ℝ) + 1 = ((start.val + len : ℕ) : ℝ) := by
          have : m + 1 = start.val + len := by omega
          exact_mod_cast this
        rw [htop, ← hm1]
        exact ⟨by linarith, le_rfl⟩
      rw [boundaryParam_mem_edgeSet_of_mem_Icc poly m htI]
      have hedge : (⟨m % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
          shiftFin start (len - 1) := by
        ext; simp only [shiftFin_eq]; congr 1; omega
      rw [hedge]
      exact hcov _ (mem_cyclicEdgeArc_iff.mpr ⟨len - 1, by omega, rfl⟩) _
        (poly.edgePath_mem_edgeSet _ ⟨by linarith [htI.1], by linarith [htI.2]⟩)
    · have hlt : t < ((start.val + len : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htop
      set m := ⌊t⌋₊
      have hm_le : (m : ℝ) ≤ t := Nat.floor_le (le_trans (Nat.cast_nonneg _) ht.1)
      have hm_ge : start.val ≤ m := Nat.le_floor ht.1
      have hlt_m1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have hm_lt : m < start.val + len := by
        by_contra hge; push Not at hge
        have : ((start.val + len : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        linarith
      have htI : t ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hm_le, hlt_m1.le⟩
      rw [boundaryParam_mem_edgeSet_of_mem_Icc poly m htI]
      have hedge : (⟨m % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
          shiftFin start (m - start.val) := by
        ext; simp only [shiftFin_eq]; congr 1; omega
      rw [hedge]
      exact hcov _ (mem_cyclicEdgeArc_iff.mpr ⟨m - start.val, by omega, rfl⟩) _
        (poly.edgePath_mem_edgeSet _ ⟨by linarith [htI.1], by linarith [htI.2]⟩)

theorem guardOfVertexArc_isVertexGuard {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (v start : Fin n)
    (len : ℕ) (hlen1 : 1 ≤ len) (hlenN : len ≤ n)
    (hcov : VertexCoversEdges poly v (cyclicEdgeArc n start len)) :
    IsVertexGuard (guardOfVertexArc poly v start len hlen1 hlenN hcov) :=
  isVertexGuard_iff.mpr ⟨v, rfl⟩

theorem edgeSet_subset_guardOfVertexArc_arc {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (v start : Fin n) (len : ℕ) (hlen1 : 1 ≤ len) (hlenN : len ≤ n)
    (hcov : VertexCoversEdges poly v (cyclicEdgeArc n start len))
    {e : Fin n} (he : e ∈ cyclicEdgeArc n start len) :
    poly.edgeSet ℝ e ⊆ (guardOfVertexArc poly v start len hlen1 hlenN hcov).arc := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_cyclicEdgeArc_iff.mp he
  rw [Polygon.edgeSet_eq_image_edgePath] at hx
  obtain ⟨s, hsI, rfl⟩ := hx
  rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
  refine ⟨((start.val + k : ℕ) : ℝ) + s, ?_, ?_⟩
  · dsimp only [guardOfVertexArc]
    have h1 : (start.val : ℝ) ≤ ((start.val + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 : ((start.val + k : ℕ) : ℝ) + 1 ≤ ((start.val + len : ℕ) : ℝ) := by
      have : start.val + k + 1 ≤ start.val + len := by omega
      exact_mod_cast this
    exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  · have htI : ((start.val + k : ℕ) : ℝ) + s ∈
        Icc (((start.val + k : ℕ) : ℝ)) (((start.val + k : ℕ) : ℝ) + 1) :=
      ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    rw [boundaryParam_mem_edgeSet_of_mem_Icc poly (start.val + k) htI]
    have hsub : ((start.val + k : ℕ) : ℝ) + s - ((start.val + k : ℕ) : ℝ) = s := by ring
    rw [hsub]; rfl

theorem guarding_of_list_cover {n m : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (L : List (ContiguousGuard poly)) (hL_ne : L ≠ []) (hL_len : L.length ≤ m)
    (hL_v : ∀ g ∈ L, IsVertexGuard g)
    (hcov : ∀ e : Fin n, ∀ x ∈ poly.edgeSet ℝ e, ∃ g ∈ L, x ∈ g.arc) :
    ∃ Γ : ContiguousGuarding poly m, ∀ i : Fin m, IsVertexGuard (Γ.guards i) := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  refine ⟨{
    guards := fun i => if h : i.val < L.length then L[i.val] else L[0]
    covers_boundary := by
      intro x hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      obtain ⟨g, hgL, hxg⟩ := hcov e x hxe
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hgL
      refine ⟨⟨idx, lt_of_lt_of_le hidx hL_len⟩, ?_⟩
      simpa [hidx] using hxg
  }, fun i => ?_⟩
  dsimp only
  split_ifs with h
  · exact hL_v _ (List.getElem_mem h)
  · exact hL_v _ (List.getElem_mem hpos)

/-- Any chain of `k ≤ n` consecutive boundary edges is covered by `⌈k / 2⌉` vertex guards. -/
theorem chain_cover_list {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    ∀ (k : ℕ) (start : Fin n), k ≤ n →
      ∃ L : List (ContiguousGuard poly),
        L.length = (k + 1) / 2 ∧
        (∀ g ∈ L, IsVertexGuard g) ∧
        ∀ e ∈ cyclicEdgeArc n start k, ∀ x ∈ poly.edgeSet ℝ e, ∃ g ∈ L, x ∈ g.arc := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro start hk
    match k with
    | 0 =>
      refine ⟨[], rfl, ⟨(fun _ h => by cases h), fun e he => ?_⟩⟩
      rw [mem_cyclicEdgeArc_iff] at he
      obtain ⟨j, hj, _⟩ := he; omega
    | 1 =>
      have hcov1 : VertexCoversEdges poly start (cyclicEdgeArc n start 1) := by
        refine (vertexCoversEdges_incident poly start).subset ?_
        intro e he
        obtain ⟨j, hj, rfl⟩ := mem_cyclicEdgeArc_iff.mp he
        have hj0 : j = 0 := by omega
        subst hj0; simp
      let g := guardOfVertexArc poly start start 1 le_rfl hk hcov1
      refine ⟨[g], rfl, ⟨fun g' hg' => ?_, fun e he x hx => ?_⟩⟩
      · rw [List.mem_singleton] at hg'; subst hg'
        exact guardOfVertexArc_isVertexGuard poly start start 1 le_rfl hk hcov1
      · exact ⟨g, List.mem_singleton_self g,
          edgeSet_subset_guardOfVertexArc_arc poly start start 1 le_rfl hk hcov1 he hx⟩
    | k + 2 =>
      have hcov2 : VertexCoversEdges poly (shiftFin start 1) (cyclicEdgeArc n start 2) := by
        refine (vertexCoversEdges_incident poly (shiftFin start 1)).subset ?_
        intro e he
        obtain ⟨j, hj, rfl⟩ := mem_cyclicEdgeArc_iff.mp he
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · rw [shiftFin_zero, Finset.mem_insert]
          left; rw [shiftFin_one, prevVertex_nextVertex]
        · rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr rfl
      let g := guardOfVertexArc poly (shiftFin start 1) start 2 (by omega) (by omega) hcov2
      obtain ⟨L', hL'len, hL'v, hL'cov⟩ := ih k (by omega) (shiftFin start 2) (by omega)
      refine ⟨g :: L', by simp [hL'len]; omega, ⟨fun g' hg' => ?_, fun e he x hx => ?_⟩⟩
      · rcases List.mem_cons.mp hg' with rfl | hmem
        · exact guardOfVertexArc_isVertexGuard poly (shiftFin start 1) start 2
            (by omega) (by omega) hcov2
        · exact hL'v g' hmem
      · obtain ⟨j, hj, rfl⟩ := mem_cyclicEdgeArc_iff.mp he
        by_cases hj2 : j < 2
        · exact ⟨g, List.mem_cons_self,
            edgeSet_subset_guardOfVertexArc_arc poly (shiftFin start 1) start 2 (by omega)
              (by omega) hcov2 (mem_cyclicEdgeArc_iff.mpr ⟨j, hj2, rfl⟩) hx⟩
        · have he' : shiftFin start j ∈ cyclicEdgeArc n (shiftFin start 2) k := by
            rw [mem_cyclicEdgeArc_iff]
            refine ⟨j - 2, by omega, ?_⟩
            rw [shiftFin_add, show 2 + (j - 2) = j by omega]
          obtain ⟨g', hg', hxg'⟩ := hL'cov _ he' x hx
          exact ⟨g', List.mem_cons_of_mem g hg', hxg'⟩

/-! ### Cyclic arc arithmetic helpers -/

theorem shiftFin_inj_mod {n : ℕ} [NeZero n] (a : Fin n) {j k : ℕ}
    (hj : j < n) (hk : k < n) (h : shiftFin a j = shiftFin a k) : j = k := by
  have hval : (a.val + j) % n = (a.val + k) % n := congrArg Fin.val h
  have hsub : ∀ m < n, ((a.val + m) % n + n - a.val) % n = m := by
    intro m hm
    have ha : a.val < n := a.isLt
    by_cases hlt : a.val + m < n
    · have hmod : (a.val + m) % n = a.val + m := Nat.mod_eq_of_lt hlt
      rw [hmod, show a.val + m + n - a.val = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · have hmod : (a.val + m) % n = a.val + m - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show a.val + m - n + n - a.val = m by omega, Nat.mod_eq_of_lt hm]
  rw [← hsub j hj, hval, hsub k hk]

theorem shiftFin_self_n' {n : ℕ} [NeZero n] (a : Fin n) : shiftFin a n = a := by
  ext; simp [shiftFin_eq, Nat.mod_eq_of_lt a.isLt]

theorem shiftFin_prevVertex {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) :
    shiftFin (prevVertex a) (k + 1) = shiftFin a k := by
  rw [show k + 1 = 1 + k by omega, ← shiftFin_add, shiftFin_one, nextVertex_prevVertex]

theorem cyclicEdgeArc_concat {n : ℕ} [NeZero n] (start : Fin n) (k₁ k₂ : ℕ) :
    cyclicEdgeArc n start k₁ ∪ cyclicEdgeArc n (shiftFin start k₁) k₂ =
      cyclicEdgeArc n start (k₁ + k₂) := by
  ext e
  simp only [Finset.mem_union, mem_cyclicEdgeArc_iff]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · rw [shiftFin_add]; exact ⟨k₁ + j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j < k₁
    · exact Or.inl ⟨j, h, rfl⟩
    · right
      refine ⟨j - k₁, by omega, ?_⟩
      rw [shiftFin_add, show k₁ + (j - k₁) = j by omega]

theorem cyclicEdgeArc_cons_left {n : ℕ} [NeZero n] (start : Fin n) (len : ℕ) :
    insert (prevVertex start) (cyclicEdgeArc n start len) =
      cyclicEdgeArc n (prevVertex start) (len + 1) := by
  have h1 : ({prevVertex start} : Finset (Fin n)) = cyclicEdgeArc n (prevVertex start) 1 := by
    ext e; simp [mem_cyclicEdgeArc_iff, eq_comm]
  rw [← Finset.singleton_union, h1,
    show cyclicEdgeArc n start len = cyclicEdgeArc n (shiftFin (prevVertex start) 1) len by
      rw [shiftFin_one, nextVertex_prevVertex],
    cyclicEdgeArc_concat, add_comm]

theorem cyclicEdgeArc_snoc_right {n : ℕ} [NeZero n] (start : Fin n) (len : ℕ) :
    insert (shiftFin start len) (cyclicEdgeArc n start len) =
      cyclicEdgeArc n start (len + 1) := by
  have h1 : ({shiftFin start len} : Finset (Fin n)) = cyclicEdgeArc n (shiftFin start len) 1 := by
    ext e; simp [mem_cyclicEdgeArc_iff, eq_comm]
  rw [Finset.insert_eq, Finset.union_comm, h1, cyclicEdgeArc_concat]

theorem cyclicEdgeArc_univ {n : ℕ} [NeZero n] (start : Fin n) :
    cyclicEdgeArc n start n = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [card_cyclicEdgeArc start le_rfl, Fintype.card_fin]

private theorem subarc_two_in_three {n : ℕ} [NeZero n] (hn : 4 ≤ n) {s s_q : Fin n}
    (hsub : cyclicEdgeArc n s_q 2 ⊆ cyclicEdgeArc n s 3) :
    s_q = s ∨ s_q = shiftFin s 1 := by
  have h0 : s_q ∈ cyclicEdgeArc n s 3 :=
    hsub (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s_q⟩)
  have h1 : shiftFin s_q 1 ∈ cyclicEdgeArc n s 3 :=
    hsub (mem_cyclicEdgeArc_iff.mpr ⟨1, by omega, rfl⟩)
  obtain ⟨k0, hk0, hsq⟩ := mem_cyclicEdgeArc_iff.mp h0
  obtain ⟨k1, hk1, hsq1⟩ := mem_cyclicEdgeArc_iff.mp h1
  have hmatch : k0 + 1 = k1 := by
    rw [← hsq, shiftFin_add] at hsq1
    exact (shiftFin_inj_mod s (by omega) (by omega) hsq1).symm
  have : k0 = 0 ∨ k0 = 1 := by omega
  rcases this with rfl | rfl
  · left; rw [← hsq, shiftFin_zero]
  · right; exact hsq.symm

private theorem subarc_two_disjoint_in_four {n : ℕ} [NeZero n] (hn : 5 ≤ n) {s s₁ s₂ : Fin n}
    (h1 : cyclicEdgeArc n s₁ 2 ⊆ cyclicEdgeArc n s 4)
    (h2 : cyclicEdgeArc n s₂ 2 ⊆ cyclicEdgeArc n s 4)
    (hdisj : Disjoint (cyclicEdgeArc n s₁ 2) (cyclicEdgeArc n s₂ 2)) :
    (s₁ = s ∧ s₂ = shiftFin s 2) ∨ (s₁ = shiftFin s 2 ∧ s₂ = s) := by
  have pos_of : ∀ {sq : Fin n}, cyclicEdgeArc n sq 2 ⊆ cyclicEdgeArc n s 4 →
      ∃ k ≤ 2, sq = shiftFin s k := by
    intro sq hsub
    obtain ⟨k0, hk0, hsq⟩ := mem_cyclicEdgeArc_iff.mp
      (hsub (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero sq⟩))
    obtain ⟨k1, hk1, hsq1⟩ := mem_cyclicEdgeArc_iff.mp
      (hsub (mem_cyclicEdgeArc_iff.mpr ⟨1, by omega, rfl⟩))
    rw [← hsq, shiftFin_add] at hsq1
    have hmatch := shiftFin_inj_mod s (by omega) (by omega) hsq1
    exact ⟨k0, by omega, hsq.symm⟩
  obtain ⟨k₁, hk₁, rfl⟩ := pos_of h1
  obtain ⟨k₂, hk₂, rfl⟩ := pos_of h2
  have hne : ∀ a < 2, ∀ b < 2, k₁ + a ≠ k₂ + b := by
    intro a ha b hb heq
    have hmem1 : shiftFin s (k₁ + a) ∈ cyclicEdgeArc n (shiftFin s k₁) 2 := by
      rw [← shiftFin_add]; exact mem_cyclicEdgeArc_iff.mpr ⟨a, ha, rfl⟩
    have hmem2 : shiftFin s (k₂ + b) ∈ cyclicEdgeArc n (shiftFin s k₂) 2 := by
      rw [← shiftFin_add]; exact mem_cyclicEdgeArc_iff.mpr ⟨b, hb, rfl⟩
    exact Finset.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
  have h00 := hne 0 (by omega) 0 (by omega)
  have h10 := hne 1 (by omega) 0 (by omega)
  have h01 := hne 0 (by omega) 1 (by omega)
  have h11 := hne 1 (by omega) 1 (by omega)
  have hcases : (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨shiftFin_zero s, rfl⟩
  · right; exact ⟨rfl, shiftFin_zero s⟩

/-! ### Dual-tree structural lemmas -/

private theorem walk_closed_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∈ S) {x y : V} (p : G.Walk x y)
    (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hclosed hadj hx)

theorem reachable_deleteEdge_of_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t u : V} (hadj : G.Adj t u) (hdeg : G.degree u = 1) (w : V) :
    (G.deleteEdges {s(t, u)}).Reachable u w ↔ w = u := by
  constructor
  · rintro ⟨p⟩
    refine walk_closed_set (S := {u}) ?_ p rfl
    intro x y hxy hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have h1 : G.Adj u y ∧ s(u, y) ≠ s(t, u) := by
      simpa [SimpleGraph.deleteEdges_adj] using hxy
    have ht_mem : t ∈ G.neighborFinset u := (G.mem_neighborFinset u t).mpr hadj.symm
    have hy_mem : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr h1.1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdeg
    rw [ha, Finset.mem_singleton] at ht_mem hy_mem
    exact False.elim (h1.2 (by rw [ht_mem, hy_mem, Sym2.eq_swap]))
  · intro hw; subst w; exact .refl u

theorem leaf_owned_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {q' q : Fin (n - 2)} (hadj : T.dual.Adj q' q)
    (hleaf : let _ := Classical.decRel T.dual.Adj; T.dual.degree q = 1) :
    ∃ s : Fin n,
      (∀ e : Fin n, T.edgeOwner e = q ↔ e ∈ cyclicEdgeArc n s 2) ∧
      s ∈ T.verts q' ∧ s ∈ T.verts q ∧
      shiftFin s 2 ∈ T.verts q' ∧ shiftFin s 2 ∈ T.verts q := by
  classical
  obtain ⟨s, len, _, _, hiff, hcard, hs1, hs2, he1, he2⟩ := T.cut_arc hadj
  have hreach : ∀ w, (T.dual.deleteEdges {s(q', q)}).Reachable q w ↔ w = q :=
    reachable_deleteEdge_of_degree_one hadj hleaf
  have hfilt :
    (@Finset.filter _ ((T.dual.deleteEdges {s(q',
      q)}).Reachable q) (Classical.decPred _) Finset.univ) = {q} := by
    ext w; simp [hreach]
  have hlen2 : len = 2 := by
    have hcard' :
      (@Finset.filter _ ((T.dual.deleteEdges {s(q',
        q)}).Reachable q) (Classical.decPred _) Finset.univ).card = 1 := by
      rw [hfilt]; simp
    omega
  subst hlen2
  refine ⟨s, fun e => ?_, hs1, hs2, he1, he2⟩
  rw [← hiff e, hreach]

/-- A degree-2 vertex `q'` adjacent to a leaf `q` and another node `r ≠ q` owns (together with `q`)
`3` consecutive boundary edges `cyclicEdgeArc n s 3`, and one of `s` or `shiftFin s 3` belongs to
`verts r ∩ verts q' ∩ verts q`, hence covers `4` consecutive edges. -/
theorem deg2_tail_cover {n : ℕ} [NeZero n] (hn : 4 ≤ n) {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {r q' q : Fin (n - 2)}
    (hrq' : T.dual.Adj r q') (hq'q : T.dual.Adj q' q) (hrq : r ≠ q)
    (hleaf : let _ := Classical.decRel T.dual.Adj; T.dual.degree q = 1)
    (hdeg2 : let _ := Classical.decRel T.dual.Adj; T.dual.degree q' = 2) :
    ∃ s : Fin n,
      (∀ e : Fin n, T.edgeOwner e = q ∨ T.edgeOwner e = q' ↔ e ∈ cyclicEdgeArc n s 3) ∧
      ((s ∈ T.verts r ∧ s ∈ T.verts q' ∧ s ∈ T.verts q ∧
          VertexCoversEdges poly s (cyclicEdgeArc n (prevVertex s) 4)) ∨
        (shiftFin s 3 ∈ T.verts r ∧ shiftFin s 3 ∈ T.verts q' ∧ shiftFin s 3 ∈ T.verts q ∧
          VertexCoversEdges poly (shiftFin s 3) (cyclicEdgeArc n s 4))) := by
  classical
  have hnbr_q' : T.dual.neighborFinset q' = {r, q} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (T.dual.mem_neighborFinset q' r).mpr hrq'.symm
      · rw [hx]; exact (T.dual.mem_neighborFinset q' q).mpr hq'q
    · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hrq]
      exact le_of_eq hdeg2
  have hnbr_q : T.dual.neighborFinset q = {q'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_singleton] at hx; subst x
      exact (T.dual.mem_neighborFinset q q').mpr hq'q.symm
    · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
      exact le_of_eq hleaf
  have hreach_pair : ∀ w, (T.dual.deleteEdges {s(r, q')}).Reachable q' w ↔ w = q' ∨ w = q := by
    intro w
    constructor
    · rintro ⟨p⟩
      refine walk_closed_set (S := {q', q}) ?_ p (Or.inl rfl)
      intro x y hxy hx
      have h1 : T.dual.Adj x y ∧ s(x, y) ≠ s(r, q') := by
        simpa [SimpleGraph.deleteEdges_adj] using hxy
      rcases hx with hx | hx
      · subst x
        have hy : y ∈ ({r, q} : Finset _) := hnbr_q' ▸ (T.dual.mem_neighborFinset q' y).mpr h1.1
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy
        · subst y; exact False.elim (h1.2 Sym2.eq_swap)
        · exact Or.inr hy
      · subst x
        have hy : y ∈ ({q'} : Finset _) := hnbr_q ▸ (T.dual.mem_neighborFinset q y).mpr h1.1
        rw [Finset.mem_singleton] at hy; exact Or.inl hy
    · rintro (hw | hw)
      · subst w; exact .refl q'
      · subst w
        exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hq'q, by
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk, not_or, not_and]
          exact ⟨fun h _ => hrq'.ne' h, fun _ h => hrq h.symm⟩⟩)
  obtain ⟨s, len, _, _, hiff, hcard, hs_r, hs_q', he_r, he_q'⟩ := T.cut_arc hrq'
  have hfilt :
    (@Finset.filter _ ((T.dual.deleteEdges {s(r,
      q')}).Reachable q') (Classical.decPred _) Finset.univ) = {q', q} := by
    ext w; simp [hreach_pair]
  have hlen3 : len = 3 := by
    have hcard' :
      (@Finset.filter _ ((T.dual.deleteEdges {s(r,
        q')}).Reachable q') (Classical.decPred _) Finset.univ).card = 2 := by
      rw [hfilt, Finset.card_pair hq'q.ne]
    omega
  subst hlen3
  have hiff3 : ∀ e : Fin n, T.edgeOwner e = q ∨ T.edgeOwner e = q' ↔ e ∈ cyclicEdgeArc n s 3 := by
    intro e; rw [← hiff e, hreach_pair, or_comm]
  obtain ⟨s_q, hiff_q, _, hs_q, _, he_q⟩ := leaf_owned_arc T hq'q hleaf
  have hsub23 : cyclicEdgeArc n s_q 2 ⊆ cyclicEdgeArc n s 3 := fun e he =>
    (hiff3 e).mp (Or.inl ((hiff_q e).mpr he))
  refine ⟨s, hiff3, ?_⟩
  rcases subarc_two_in_three hn hsub23 with hsq | hsq
  · rw [hsq] at hs_q
    left
    refine ⟨hs_r, hs_q', hs_q, ?_⟩
    rw [← cyclicEdgeArc_cons_left]
    refine VertexCoversEdges.subset (E₂ := {prevVertex s, s} ∪ cyclicEdgeArc n s 3)
      (by intro e he; rw [Finset.mem_insert] at he; rcases he with rfl | h <;> simp [*])
      ((vertexCoversEdges_incident poly s).union ?_)
    intro e he x hx
    rcases (hiff3 e).mpr he with hq | hq'
    · exact T.sees_of_mem_verts hs_q hq hx
    · exact T.sees_of_mem_verts hs_q' hq' hx
  · rw [hsq] at he_q
    right
    have hs3_eq : shiftFin s 3 = shiftFin (shiftFin s 1) 2 := by rw [shiftFin_add]
    have hs3_q : shiftFin s 3 ∈ T.verts q := hs3_eq ▸ he_q
    refine ⟨he_r, he_q', hs3_q, ?_⟩
    rw [← cyclicEdgeArc_snoc_right]
    refine VertexCoversEdges.subset (E₂ := {prevVertex (shiftFin s 3), shiftFin s 3} ∪
        cyclicEdgeArc n s 3)
      (by intro e he; rw [Finset.mem_insert] at he; rcases he with rfl | h <;> simp [*])
      ((vertexCoversEdges_incident poly (shiftFin s 3)).union ?_)
    intro e he x hx
    rcases (hiff3 e).mpr he with hq | hq'
    · exact T.sees_of_mem_verts hs3_q hq hx
    · exact T.sees_of_mem_verts he_q' hq' hx

/-- A degree-3 cherry (`p, p''` distinct leaves adjacent to `p'`, with third neighbor `r`) owns `4`
consecutive boundary edges `cyclicEdgeArc n s 4`, covered by the middle vertex `shiftFin s 2`. -/
theorem deg3_cherry_cover {n : ℕ} [NeZero n] (hn : 5 ≤ n) {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {r p' p p'' : Fin (n - 2)}
    (hrp' : T.dual.Adj r p') (hp'p : T.dual.Adj p' p) (hp'p'' : T.dual.Adj p' p'')
    (hrp : r ≠ p) (hrp'' : r ≠ p'') (hpp'' : p ≠ p'')
    (hleaf1 : let _ := Classical.decRel T.dual.Adj; T.dual.degree p = 1)
    (hleaf2 : let _ := Classical.decRel T.dual.Adj; T.dual.degree p'' = 1)
    (hdeg3 : let _ := Classical.decRel T.dual.Adj; T.dual.degree p' = 3) :
    ∃ s : Fin n,
      (∀ e : Fin n, T.edgeOwner e = p ∨ T.edgeOwner e = p'' ↔ e ∈ cyclicEdgeArc n s 4) ∧
      VertexCoversEdges poly (shiftFin s 2) (cyclicEdgeArc n s 4) := by
  classical
  have howned_p' : ∀ e : Fin n, T.edgeOwner e ≠ p' := by
    intro e he
    have h3 := T.degree_add_owned p'
    have hpos : 0 < (Finset.univ.filter fun e' : Fin n => T.edgeOwner e' = p').card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    omega
  have hnbr_p' : T.dual.neighborFinset p' = {r, p, p''} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact (T.dual.mem_neighborFinset p' r).mpr hrp'.symm
      · rw [hx]; exact (T.dual.mem_neighborFinset p' p).mpr hp'p
      · rw [hx]; exact (T.dual.mem_neighborFinset p' p'').mpr hp'p''
    · have hcard3 : ({r, p, p''} : Finset (Fin (n - 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hrp, hrp'']), Finset.card_pair hpp'']
      rw [SimpleGraph.card_neighborFinset_eq_degree, hcard3]
      exact le_of_eq hdeg3
  have hnbr_p : T.dual.neighborFinset p = {p'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rw [Finset.mem_singleton] at hx; subst x
      exact (T.dual.mem_neighborFinset p p').mpr hp'p.symm
    · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
      exact le_of_eq hleaf1
  have hnbr_p'' : T.dual.neighborFinset p'' = {p'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rw [Finset.mem_singleton] at hx; subst x
      exact (T.dual.mem_neighborFinset p'' p').mpr hp'p''.symm
    · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
      exact le_of_eq hleaf2
  have hreach_tri : ∀ w, (T.dual.deleteEdges {s(r, p')}).Reachable p' w ↔
      w = p' ∨ w = p ∨ w = p'' := by
    intro w
    constructor
    · rintro ⟨q⟩
      refine walk_closed_set (S := {p', p, p''}) ?_ q (Or.inl rfl)
      intro x y hxy hx
      have h1 : T.dual.Adj x y ∧ s(x, y) ≠ s(r, p') := by
        simpa [SimpleGraph.deleteEdges_adj] using hxy
      rcases hx with hx | hx | hx
      · subst x
        have hy : y ∈ ({r, p, p''} : Finset _) :=
          hnbr_p' ▸ (T.dual.mem_neighborFinset p' y).mpr h1.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy
        · subst y; exact False.elim (h1.2 Sym2.eq_swap)
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hy)
      · subst x
        have hy : y ∈ ({p'} : Finset _) := hnbr_p ▸ (T.dual.mem_neighborFinset p y).mpr h1.1
        rw [Finset.mem_singleton] at hy; exact Or.inl hy
      · subst x
        have hy : y ∈ ({p'} : Finset _) := hnbr_p'' ▸ (T.dual.mem_neighborFinset p'' y).mpr h1.1
        rw [Finset.mem_singleton] at hy; exact Or.inl hy
    · rintro (hw | hw | hw)
      · subst w; exact .refl p'
      · subst w
        exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hp'p, by
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk, not_or, not_and]
          exact ⟨fun h _ => hrp'.ne' h, fun _ h => hrp h.symm⟩⟩)
      · subst w
        exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hp'p'', by
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk, not_or, not_and]
          exact ⟨fun h _ => hrp'.ne' h, fun _ h => hrp'' h.symm⟩⟩)
  obtain ⟨s, len, _, _, hiff, hcard, _, _, _, _⟩ := T.cut_arc hrp'
  have hfilt :
    (@Finset.filter _ ((T.dual.deleteEdges {s(r,
      p')}).Reachable p') (Classical.decPred _) Finset.univ) = {p', p, p''} := by
    ext w; simp [hreach_tri]
  have hlen4 : len = 4 := by
    have hcard' :
      (@Finset.filter _ ((T.dual.deleteEdges {s(r,
        p')}).Reachable p') (Classical.decPred _) Finset.univ).card = 3 := by
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hp'p.ne, hp'p''.ne]),
        Finset.card_pair hpp'']
    omega
  subst hlen4
  have hiff4 : ∀ e : Fin n, T.edgeOwner e = p ∨ T.edgeOwner e = p'' ↔ e ∈ cyclicEdgeArc n s 4 := by
    intro e
    rw [← hiff e, hreach_tri]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (howned_p' e)⟩
  obtain ⟨s₁, hiff₁, _, hs₁_p, _, he₁_p⟩ := leaf_owned_arc T hp'p hleaf1
  obtain ⟨s₂, hiff₂, _, hs₂_p'', _, he₂_p''⟩ := leaf_owned_arc T hp'p'' hleaf2
  have hsub₁ : cyclicEdgeArc n s₁ 2 ⊆ cyclicEdgeArc n s 4 := fun e he =>
    (hiff4 e).mp (Or.inl ((hiff₁ e).mpr he))
  have hsub₂ : cyclicEdgeArc n s₂ 2 ⊆ cyclicEdgeArc n s 4 := fun e he =>
    (hiff4 e).mp (Or.inr ((hiff₂ e).mpr he))
  have hdisj : Disjoint (cyclicEdgeArc n s₁ 2) (cyclicEdgeArc n s₂ 2) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    exact hpp'' (((hiff₁ e).mpr he1).symm.trans ((hiff₂ e).mpr he2))
  have hv_mem : shiftFin s 2 ∈ T.verts p ∧ shiftFin s 2 ∈ T.verts p'' := by
    rcases subarc_two_disjoint_in_four hn hsub₁ hsub₂ hdisj with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · rw [hs1] at he₁_p; rw [hs2] at hs₂_p''; exact ⟨he₁_p, hs₂_p''⟩
    · rw [hs1] at hs₁_p; rw [hs2] at he₂_p''; exact ⟨hs₁_p, he₂_p''⟩
  refine ⟨s, hiff4, fun e he x hx => ?_⟩
  rcases (hiff4 e).mpr he with hp | hp''
  · exact T.sees_of_mem_verts hv_mem.1 hp hx
  · exact T.sees_of_mem_verts hv_mem.2 hp'' hx

/-- Any connected vertex subset `S` of `T.dual` of cardinality `1`, `2`, or `3` has a single
polygon vertex belonging to `T.verts t` for every `t ∈ S`. -/
theorem common_vertex_of_small_subtree {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) (S : Finset (Fin (n - 2)))
    (hS_pos : 1 ≤ S.card) (hS_le : S.card ≤ 3)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ∃ p : T.dual.Walk u v, ∀ w ∈ p.support, w ∈ S) :
    ∃ v : Fin n, ∀ t ∈ S, v ∈ T.verts t := by
  have hpair_verts : ∀ {a b : Fin (n - 2)}, T.dual.Adj a b →
      ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ u₁ ∈ T.verts a ∧ u₁ ∈ T.verts b ∧
        u₂ ∈ T.verts a ∧ u₂ ∈ T.verts b := by
    intro a b hab
    obtain ⟨s, len, hlen2, hlenN, _, _, hs1, hs2, he1, he2⟩ := T.cut_arc hab
    refine ⟨s, shiftFin s len, fun h => ?_, hs1, hs2, he1, he2⟩
    have := shiftFin_inj_mod s (by omega) (by omega) ((shiftFin_zero s).trans h)
    omega
  have hcard_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard_cases with h1 | h2 | h3
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
    have hne : (T.verts t).Nonempty := Finset.card_pos.mp (by rw [T.card_verts]; omega)
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, fun t' ht' => by rw [Finset.mem_singleton.mp ht']; exact hv⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨p, hp⟩ := hconn a (by simp) b (by simp)
    have hadj : T.dual.Adj a b := by
      cases p with
      | nil => exact False.elim (hab rfl)
      | @cons _ z _ h1 _ =>
        have hz : z ∈ ({a, b} : Finset _) := hp z (by simp)
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact False.elim (h1.ne rfl)
        · exact h1
    obtain ⟨u₁, _, _, hu1a, hu1b, _, _⟩ := hpair_verts hadj
    exact ⟨u₁, fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
    have hex_center : (T.dual.Adj a b ∧ T.dual.Adj a c) ∨ (T.dual.Adj b a ∧ T.dual.Adj b c) ∨
        (T.dual.Adj c a ∧ T.dual.Adj c b) := by
      have step_of : ∀ {x y : Fin (n - 2)}, x ∈ ({a, b, c} : Finset _) →
          y ∈ ({a, b, c} : Finset _) →
          x ≠ y → ∃ z ∈ ({a, b, c} : Finset _), T.dual.Adj x z ∧ z ≠ x := by
        intro x y hx hy hxy
        obtain ⟨p, hp⟩ := hconn x hx y hy
        cases p with
        | nil => exact False.elim (hxy rfl)
        | @cons _ z _ h1 _ => exact ⟨z, hp z (by simp), h1, h1.ne'⟩
      obtain ⟨z1, hz1, ha1, hza⟩ := step_of (x := a) (y := b) (by simp) (by simp) hab
      obtain ⟨z2, hz2, hb1, hzb⟩ := step_of (x := b) (y := c) (by simp) (by simp) hbc
      obtain ⟨z3, hz3, hc1, hzc⟩ := step_of (x := c) (y := a) (by simp) (by simp) hac.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 hz3
      rcases hz1 with rfl | rfl | rfl
      · exact False.elim (hza rfl)
      · rcases hz3 with rfl | rfl | rfl
        · exact Or.inl ⟨ha1, hc1.symm⟩
        · exact Or.inr (Or.inl ⟨ha1.symm, hc1.symm⟩)
        · exact False.elim (hzc rfl)
      · rcases hz2 with rfl | rfl | rfl
        · exact Or.inl ⟨hb1.symm, ha1⟩
        · exact False.elim (hzb rfl)
        · exact Or.inr (Or.inr ⟨ha1.symm, hb1.symm⟩)
    have hcenter : ∀ {x y z : Fin (n - 2)}, T.dual.Adj x y → T.dual.Adj x z →
        ∃ v : Fin n, v ∈ T.verts x ∧ v ∈ T.verts y ∧ v ∈ T.verts z := by
      intro x y z hxy hxz
      obtain ⟨u₁, u₂, hu12, hu1x, hu1y, hu2x, hu2y⟩ := hpair_verts hxy
      obtain ⟨w₁, w₂, hw12, hw1x, hw1z, hw2x, hw2z⟩ := hpair_verts hxz
      by_contra hnone; push Not at hnone
      have hdisj : Disjoint ({u₁, u₂} : Finset (Fin n)) {w₁, w₂} := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with hw | hw
        · exact hnone _ hu1x hu1y (hw ▸ hw1z)
        · exact hnone _ hu1x hu1y (hw ▸ hw2z)
        · exact hnone _ hu2x hu2y (hw ▸ hw1z)
        · exact hnone _ hu2x hu2y (hw ▸ hw2z)
      have hsub : ({u₁, u₂} : Finset (Fin n)) ∪ {w₁, w₂} ⊆ T.verts x := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with (rfl | rfl) | (rfl | rfl) <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu12, Finset.card_pair hw12,
        T.card_verts] at hle
      omega
    rcases hex_center with ⟨hab', hac'⟩ | ⟨hba', hbc'⟩ | ⟨hca', hcb'⟩
    · obtain ⟨v, hva, hvb, hvc⟩ := hcenter hab' hac'
      exact ⟨v, fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨v, hvb, hva, hvc⟩ := hcenter hba' hbc'
      exact ⟨v, fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨v, hvc, hva, hvb⟩ := hcenter hca' hcb'
      exact ⟨v, fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption⟩

/-- In any graph, the `u`-side of a deleted edge `{t, u}` is connected inside itself. -/
theorem deleteEdge_side_connected {V : Type*} {G : SimpleGraph V} {t u : V} :
    ∀ a b : V, (G.deleteEdges {s(t, u)}).Reachable u a → (G.deleteEdges {s(t, u)}).Reachable u b →
      ∃ p : G.Walk a b, ∀ w ∈ p.support, (G.deleteEdges {s(t, u)}).Reachable u w := by
  classical
  intro a b ha hb
  obtain ⟨q⟩ := ha.symm.trans hb
  refine ⟨q.mapLe (SimpleGraph.deleteEdges_le _), fun w hw => ?_⟩
  have hwq : w ∈ q.support := by simpa using hw
  exact ha.trans (q.takeUntil w hwq).reachable

/-- Every side of a dual edge of size `≤ 3` (`len ≤ 4`) is covered by one vertex guard. -/
theorem cut_arc_le_four_one_guard {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {t u : Fin (n - 2)}
    {start : Fin n} {len : ℕ} (hlen : len ≤ 4)
    (hiff : ∀ e : Fin n, (T.dual.deleteEdges {s(t, u)}).Reachable u (T.edgeOwner e) ↔
      e ∈ cyclicEdgeArc n start len)
    (hcard :
      (@Finset.filter _ ((T.dual.deleteEdges {s(t,
        u)}).Reachable u) (Classical.decPred _) Finset.univ).card + 1 = len) :
    ∃ v : Fin n, VertexCoversEdges poly v (cyclicEdgeArc n start len) := by
  classical
  let S := Finset.univ.filter ((T.dual.deleteEdges {s(t, u)}).Reachable u)
  have hS_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl u⟩⟩
  have hS_le : S.card ≤ 3 := by
    have : S.card + 1 = len := by convert hcard
    omega
  have hconn : ∀ a ∈ S, ∀ b ∈ S, ∃ p : T.dual.Walk a b, ∀ w ∈ p.support, w ∈ S := by
    intro a ha b hb
    obtain ⟨p, hp⟩ := deleteEdge_side_connected a b
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    exact ⟨p, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp w hw⟩⟩
  obtain ⟨v, hv⟩ := common_vertex_of_small_subtree T S hS_pos hS_le hconn
  refine ⟨v, fun e he x hx => ?_⟩
  have hmem : T.edgeOwner e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff e).mpr he⟩
  exact T.sees_of_mem_verts (hv _ hmem) rfl hx

/-- Deleting an edge `{t, u}` of a tree partitions `V` into the `t`-side and the `u`-side. -/
theorem deleteEdge_side_compl {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {t u : V} (hadj : G.Adj t u) (w : V) :
    (G.deleteEdges {s(t, u)}).Reachable t w ↔ ¬ (G.deleteEdges {s(t, u)}).Reachable u w := by
  have hbr : G.IsBridge s(t, u) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  constructor
  · intro htw huw; exact hbr (htw.trans huw.symm)
  · intro hnot
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath u w
    by_contra hnot_t
    have hmem : s(t, u) ∈ p.edges := by
      by_contra hnot_e
      have hsub : ∀ e ∈ p.edges, e ∈ (G.deleteEdges {s(t, u)}).edgeSet := fun e he => by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨p.edges_subset_edgeSet he, fun h => hnot_e (h ▸ he)⟩
      exact hnot (p.transfer _ hsub).reachable
    have ht_supp : t ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
    have hsnd : t = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hadj.symm ht_supp
    have hu_not_tail : u ∉ p.tail.support := by
      cases p with
      | nil => simp at hmem
      | cons _ q =>
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        simpa using hnd.1
    have hsub_t : ∀ e ∈ p.tail.edges, e ∈ (G.deleteEdges {s(t, u)}).edgeSet := by
      intro e he
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨p.tail.edges_subset_edgeSet he, fun h => ?_⟩
      rw [h] at he
      exact hu_not_tail (SimpleGraph.Walk.snd_mem_support_of_mem_edges p.tail he)
    have hreach_t : (G.deleteEdges {s(t, u)}).Reachable p.snd w :=
      (p.tail.transfer _ hsub_t).reachable
    exact hnot_t (hsnd ▸ hreach_t)

/-- Any finite tree on at least `2` vertices has a leaf (vertex of degree `1`). -/
theorem exists_degree_one_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hm : 2 ≤ Fintype.card V) :
    ∃ v : V, G.degree v = 1 := by
  classical
  have hpath : ∀ u v : V, {p : G.Walk u v // p.IsPath} := fun u v =>
    ⟨(hT.connected u v).some.toPath.1, (hT.connected u v).some.toPath.2⟩
  let plen : V × V → ℕ := fun uv => (hpath uv.1 uv.2).1.length
  have huniv_ne : (Finset.univ : Finset (V × V)).Nonempty := by
    have := hT.connected.nonempty
    exact ⟨(Classical.arbitrary V, Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨⟨p, q⟩, _, hmax⟩ := Finset.univ.exists_max_image plen huniv_ne
  set P := (hpath p q).1
  have hP : P.IsPath := (hpath p q).2
  have hmax_all : ∀ {u v : V} (w : G.Walk u v), w.IsPath → w.length ≤ P.length := by
    intro u v w hw
    have heq : (⟨w, hw⟩ : G.Path u v) = ⟨(hpath u v).1, (hpath u v).2⟩ :=
      hT.isAcyclic.subsingleton_path u v |>.elim _ _
    have hlen : w.length = plen (u, v) := congrArg (fun x : G.Path u v => x.1.length) heq
    rw [hlen]; exact hmax (u, v) (Finset.mem_univ _)
  have hlen1 : 1 ≤ P.length := by
    by_contra h0; push Not at h0
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    have hv := hmax_all (hpath u v).1 (hpath u v).2
    exact huv (SimpleGraph.Walk.eq_of_length_eq_zero (p := (hpath u v).1) (by omega))
  set p' := P.snd
  have hadj_pp' : G.Adj p p' :=
    P.adj_snd (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))
  refine ⟨p, ?_⟩
  have hsub : G.neighborFinset p = {p'} := by
    ext z
    rw [G.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hadj => ?_, fun h => h ▸ hadj_pp'⟩
    by_cases hzP : z ∈ P.support
    · exact hT.isAcyclic.eq_snd_of_adj_start hP hadj hzP
    · exfalso
      have hcons := (SimpleGraph.Walk.cons_isPath_iff hadj.symm P).mpr ⟨hP, hzP⟩
      have hle := hmax_all _ hcons
      simp only [SimpleGraph.Walk.length_cons] at hle
      omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

/-- Covering a polygon by two complementary sides of a dual edge `(t, u)` when both sides
have size `≤ 3`. -/
theorem two_guards_of_balanced_cut {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {t u : Fin (n - 2)} (hadj : T.dual.Adj t u)
    (hu_le :
      (@Finset.filter _ ((T.dual.deleteEdges {s(t,
        u)}).Reachable u) (Classical.decPred _) Finset.univ).card ≤ 3)
    (ht_le :
      (@Finset.filter _ ((T.dual.deleteEdges {s(u,
        t)}).Reachable t) (Classical.decPred _) Finset.univ).card ≤ 3) :
    ∃ Γ : ContiguousGuarding poly 2, ∀ i : Fin 2, IsVertexGuard (Γ.guards i) := by
  classical
  obtain ⟨s₁, len₁, hlen1_2, hlen1_n, hiff₁, hcard₁, _, _, _, _⟩ := T.cut_arc hadj
  obtain ⟨s₂, len₂, hlen2_2, hlen2_n, hiff₂, hcard₂, _, _, _, _⟩ := T.cut_arc hadj.symm
  have hlen1_4 : len₁ ≤ 4 := by
    have :
      (@Finset.filter _ ((T.dual.deleteEdges {s(t,
        u)}).Reachable u) (Classical.decPred _) Finset.univ).card ≤ 3 := hu_le
    omega
  have hlen2_4 : len₂ ≤ 4 := by
    have :
      (@Finset.filter _ ((T.dual.deleteEdges {s(u,
        t)}).Reachable t) (Classical.decPred _) Finset.univ).card ≤ 3 := ht_le
    omega
  obtain ⟨v₁, hv₁⟩ := cut_arc_le_four_one_guard T hlen1_4 hiff₁ hcard₁
  obtain ⟨v₂, hv₂⟩ := cut_arc_le_four_one_guard T hlen2_4 hiff₂ hcard₂
  let g₁ := guardOfVertexArc poly v₁ s₁ len₁ (by omega) (by omega) hv₁
  let g₂ := guardOfVertexArc poly v₂ s₂ len₂ (by omega) (by omega) hv₂
  refine guarding_of_list_cover poly [g₁, g₂] (by simp) le_rfl
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact guardOfVertexArc_isVertexGuard poly v₁ s₁ len₁ (by omega) (by omega) hv₁
      · exact guardOfVertexArc_isVertexGuard poly v₂ s₂ len₂ (by omega) (by omega) hv₂)
    (fun e x hx => ?_)
  by_cases hreach : (T.dual.deleteEdges {s(t, u)}).Reachable u (T.edgeOwner e)
  · exact ⟨g₁, by simp,
      edgeSet_subset_guardOfVertexArc_arc poly v₁ s₁ len₁ (by omega) (by omega) hv₁
        ((hiff₁ e).mp hreach) hx⟩
  · have hrt : (T.dual.deleteEdges {s(u, t)}).Reachable t (T.edgeOwner e) := by
      rw [show s(u, t) = s(t, u) from Sym2.eq_swap]
      exact (deleteEdge_side_compl T.dual_isTree hadj (T.edgeOwner e)).mpr hreach
    exact ⟨g₂, by simp,
      edgeSet_subset_guardOfVertexArc_arc poly v₂ s₂ len₂ (by omega) (by omega) hv₂
        ((hiff₂ e).mp hrt) hx⟩

/-- Sum of the two side sizes across any tree edge `{t, u}` equals `Fintype.card V`. -/
theorem card_deleteEdge_sides {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {t u : V} (hadj : G.Adj t u) :
    (@Finset.filter _ ((G.deleteEdges {s(t,
      u)}).Reachable u) (Classical.decPred _) Finset.univ).card +
      (@Finset.filter _ ((G.deleteEdges {s(u,
        t)}).Reachable t) (Classical.decPred _) Finset.univ).card = Fintype.card V := by
  classical
  have hsym : s(u, t) = s(t, u) := Sym2.eq_swap
  have hcompl : (Finset.univ.filter ((G.deleteEdges {s(u, t)}).Reachable t)) =
      (Finset.univ.filter ((G.deleteEdges {s(t, u)}).Reachable u))ᶜ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hsym]
    exact deleteEdge_side_compl hT hadj w
  convert Finset.card_add_card_compl
    (Finset.univ.filter ((G.deleteEdges {s(t, u)}).Reachable u)) using 2
  exact congrArg Finset.card hcompl

/-- For any vertex `c` in a tree `G`, the `b`-sides of edges `(c, b)` over all neighbors
`b ∈ G.neighborFinset c` partition `Finset.univ.erase c`. -/
theorem sum_branch_sizes {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (c : V) :
    (∑ b ∈ G.neighborFinset c,
        (@Finset.filter _ ((G.deleteEdges {s(c,
          b)}).Reachable b) (Classical.decPred _) Finset.univ).card) + 1 =
      Fintype.card V := by
  classical
  have hbi : (Finset.univ.erase c) =
      (G.neighborFinset c).biUnion (fun b =>
        Finset.univ.filter ((G.deleteEdges {s(c, b)}).Reachable b)) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      G.mem_neighborFinset, Finset.mem_filter, true_and]
    constructor
    · intro hwc
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath c w
      cases p with
      | nil => exact False.elim (hwc rfl)
      | @cons _ b _ hcb q =>
        refine ⟨b, hcb, ?_⟩
        have hc_not_q : c ∉ q.support := by
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hsub : ∀ e ∈ q.edges, e ∈ (G.deleteEdges {s(c, b)}).edgeSet := by
          intro e he
          rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨q.edges_subset_edgeSet he, fun h => ?_⟩
          rw [h] at he
          exact hc_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q he)
        exact (q.transfer _ hsub).reachable
    · rintro ⟨b, hcb, hreach⟩ rfl
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hcb
      rw [SimpleGraph.isBridge_iff] at hbr
      exact hbr hreach.symm
  have hdisj : Set.PairwiseDisjoint (G.neighborFinset c : Set V)
      (fun b => Finset.univ.filter ((G.deleteEdges {s(c, b)}).Reachable b)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.mem_coe, G.mem_neighborFinset] at hb₁ hb₂
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    obtain ⟨q₁, hq₁⟩ := hw₁.exists_isPath
    obtain ⟨q₂, hq₂⟩ := hw₂.exists_isPath
    have hc1 : c ∉ q₁.support := fun hc => by
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hb₁
      rw [SimpleGraph.isBridge_iff] at hbr
      exact hbr (q₁.takeUntil c hc).reachable.symm
    have hc2 : c ∉ q₂.support := fun hc => by
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hb₂
      rw [SimpleGraph.isBridge_iff] at hbr
      exact hbr (q₂.takeUntil c hc).reachable.symm
    let p₁ : G.Walk c w := .cons hb₁ (q₁.mapLe (SimpleGraph.deleteEdges_le _))
    let p₂ : G.Walk c w := .cons hb₂ (q₂.mapLe (SimpleGraph.deleteEdges_le _))
    have hp₁ : p₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
      ⟨hq₁.mapLe _, by simpa using hc1⟩
    have hp₂ : p₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
      ⟨hq₂.mapLe _, by simpa using hc2⟩
    have heq := hT.isAcyclic.subsingleton_path c w |>.elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    have hsnd : b₁ = b₂ := by
      have h := congrArg (fun x : G.Path c w => x.1.snd) heq
      simpa [p₁, p₂] using h
    exact hne hsnd
  have hcard_er : (Finset.univ.erase c).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨c⟩
    omega
  rw [← hcard_er, hbi, Finset.card_biUnion hdisj]

/-! ### Longest paths in trees of max degree ≤ 3 with ≥ 6 vertices -/

/-- A tree on `≥ 6` vertices with maximum degree `≤ 3` contains a path of length `≥ 3` whose
endpoints `p, q` are leaves with distinct neighbors `p', q'` (`2 ≤ deg p', deg q' ≤ 3`), and if
`deg p' = 3` (resp. `deg q' = 3`) then `p'` (resp. `q'`) has a second leaf neighbor `p''` (resp.
`q''`) distinct from `p, p', q', q`. -/
theorem tree_diameter_ge_three_ends {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 6 ≤ Fintype.card V) (hdeg3 : ∀ v : V, G.degree v ≤ 3) :
    ∃ (p p' q' q : V),
      p ≠ p' ∧ p ≠ q' ∧ p ≠ q ∧ p' ≠ q' ∧ p' ≠ q ∧ q' ≠ q ∧
      G.Adj p p' ∧ G.Adj q' q ∧
      G.degree p = 1 ∧ G.degree q = 1 ∧
      2 ≤ G.degree p' ∧ 2 ≤ G.degree q' ∧
      (∃ r : V, G.Adj r p' ∧ r ≠ p ∧ r ≠ q ∧ (G.degree p' = 3 →
        ∃ p'' : V, G.Adj p' p'' ∧ G.degree p'' = 1 ∧ p'' ≠ p ∧ p'' ≠ r ∧
          p'' ≠ q' ∧ p'' ≠ q)) ∧
      (∃ r' : V, G.Adj r' q' ∧ r' ≠ q ∧ r' ≠ p ∧ (G.degree q' = 3 →
        ∃ q'' : V, G.Adj q' q'' ∧ G.degree q'' = 1 ∧ q'' ≠ q ∧ q'' ≠ r' ∧
          q'' ≠ p' ∧ q'' ≠ p)) := by
  classical
  have hpath : ∀ u v : V, {p : G.Walk u v // p.IsPath} := fun u v =>
    ⟨(hT.connected u v).some.toPath.1, (hT.connected u v).some.toPath.2⟩
  let plen : V × V → ℕ := fun uv => (hpath uv.1 uv.2).1.length
  have huniv_ne : (Finset.univ : Finset (V × V)).Nonempty := by
    have hV : Nonempty V := hT.connected.nonempty
    exact ⟨(Classical.arbitrary V, Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨⟨p, q⟩, _, hmax⟩ := Finset.univ.exists_max_image plen huniv_ne
  set P := (hpath p q).1
  have hP : P.IsPath := (hpath p q).2
  have hmax_all : ∀ {u v : V} (w : G.Walk u v), w.IsPath → w.length ≤ P.length := by
    intro u v w hw
    have heq : (⟨w, hw⟩ : G.Path u v) = ⟨(hpath u v).1, (hpath u v).2⟩ :=
      hT.isAcyclic.subsingleton_path u v |>.elim _ _
    have hlen : w.length = plen (u, v) := congrArg (fun x : G.Path u v => x.1.length) heq
    rw [hlen]
    exact hmax (u, v) (Finset.mem_univ _)
  have hlen3 : 3 ≤ P.length := by
    by_contra hlt; push Not at hlt
    have hcases : P.length = 0 ∨ P.length = 1 ∨ P.length = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hsub : ∀ v : V, v = p := by
        intro v
        have hv := hmax_all (hpath p v).1 (hpath p v).2
        have hv0 : (hpath p v).1.length = 0 := by omega
        exact (SimpleGraph.Walk.eq_of_length_eq_zero hv0).symm
      have hcard1 : Fintype.card V ≤ 1 := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ ≤ ({p} : Finset V).card := Finset.card_le_card (fun v _ => by simp [hsub v])
          _ = 1 := Finset.card_singleton p
      omega
    · have hsub : ∀ v : V, v = p ∨ v = q := by
        intro v
        by_contra hne; push Not at hne
        have hpv := (hpath p v).2
        have hlen_pv : (hpath p v).1.length ≤ 1 := h1 ▸ hmax_all _ hpv
        have hne0 : (hpath p v).1.length ≠ 0 := fun h0 =>
          hne.1 (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
        have hlen1 : (hpath p v).1.length = 1 := by omega
        have hadj_pv : G.Adj p v := SimpleGraph.Walk.adj_of_length_eq_one hlen1
        have hadj_pq : G.Adj p q := SimpleGraph.Walk.adj_of_length_eq_one h1
        let W : G.Walk v q := .cons hadj_pv.symm (.cons hadj_pq .nil)
        have hW : W.IsPath := by
          simp only [W, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
            SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨⟨trivial, hadj_pq.ne⟩, hne.1, hne.2⟩
        have hle := hmax_all W hW
        simp [W, h1] at hle
      have hcard2 : Fintype.card V ≤ 2 := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ ≤ ({p, q} : Finset V).card := Finset.card_le_card (fun v _ => by simp [hsub v])
          _ ≤ 2 := Finset.card_le_two
      omega
    · set c := P.getVert 1
      have hcp : G.Adj c p := by
        have h := P.adj_getVert_succ (i := 0) (by omega)
        simpa [c] using h.symm
      have hcq : G.Adj c q := by
        have h := P.adj_getVert_succ (i := 1) (by omega)
        have hget2 : P.getVert 2 = q := by rw [← h2, SimpleGraph.Walk.getVert_length]
        simpa [c, hget2] using h
      have hpq_ne : p ≠ q := by
        intro heq
        have h0 : P.getVert 0 = p := P.getVert_zero
        have h2' : P.getVert 2 = q := by rw [← h2, SimpleGraph.Walk.getVert_length]
        have := hP.getVert_injOn (show (0 : ℕ) ≤ P.length by omega)
          (show (2 : ℕ) ≤ P.length by omega) (by rw [h0, h2', heq])
        omega
      have hall_adj : ∀ v : V, v ≠ c → G.Adj c v := by
        intro v hvc
        set W := (hpath c v).1
        have hW : W.IsPath := (hpath c v).2
        have hW_pos : 1 ≤ W.length := by
          by_contra h0; push Not at h0
          exact hvc (SimpleGraph.Walk.eq_of_length_eq_zero (p := W) (by omega)).symm
        by_cases hW1 : W.length = 1
        · exact SimpleGraph.Walk.adj_of_length_eq_one hW1
        · exfalso
          have hW2 : 2 ≤ W.length := by omega
          have hpick : ∃ u : V, G.Adj u c ∧ u ∉ W.support := by
            by_cases hpW : p ∈ W.support
            · have hp_snd : p = W.snd := hT.isAcyclic.eq_snd_of_adj_start hW hcp hpW
              refine ⟨q, hcq.symm, fun hqW => hpq_ne ?_⟩
              have hq_snd : q = W.snd := hT.isAcyclic.eq_snd_of_adj_start hW hcq hqW
              exact hp_snd.trans hq_snd.symm
            · exact ⟨p, hcp.symm, hpW⟩
          obtain ⟨u, huc, huW⟩ := hpick
          have hUW : (SimpleGraph.Walk.cons huc W).IsPath :=
            (SimpleGraph.Walk.cons_isPath_iff huc W).mpr ⟨hW, huW⟩
          have hle := hmax_all (SimpleGraph.Walk.cons huc W) hUW
          simp only [SimpleGraph.Walk.length_cons] at hle
          omega
      have hsub : (Finset.univ : Finset V) ⊆ insert c (G.neighborFinset c) := by
        intro v _
        by_cases hvc : v = c
        · simp [hvc]
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset c v).mpr (hall_adj v hvc))
      have hle := Finset.card_le_card hsub
      have hle' : (insert c (G.neighborFinset c)).card ≤ G.degree c + 1 :=
        (Finset.card_insert_le _ _).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree])
      have h3 := hdeg3 c
      have hcardV : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      omega
  set p' := P.getVert 1
  set q' := P.getVert (P.length - 1)
  have hget0 : P.getVert 0 = p := P.getVert_zero
  have hgetL : P.getVert P.length = q := P.getVert_length
  have hinj := hP.getVert_injOn
  have hp_p' : p ≠ p' := fun h => by
    have := hinj (show 0 ≤ P.length by omega) (show 1 ≤ P.length by omega) (hget0.trans h)
    omega
  have hp_q' : p ≠ q' := fun h => by
    have := hinj (show 0 ≤ P.length by omega) (show P.length - 1 ≤ P.length by omega)
      (hget0.trans h)
    omega
  have hp_q : p ≠ q := fun h => by
    have := hinj (show 0 ≤ P.length by omega) (show P.length ≤ P.length from le_rfl)
      (hget0.trans (h.trans hgetL.symm))
    omega
  have hp'_q' : p' ≠ q' := fun h => by
    have := hinj (show 1 ≤ P.length by omega) (show P.length - 1 ≤ P.length by omega) h
    omega
  have hp'_q : p' ≠ q := fun h => by
    have := hinj (show 1 ≤ P.length by omega) (show P.length ≤ P.length from le_rfl)
      (h.trans hgetL.symm)
    omega
  have hq'_q : q' ≠ q := fun h => by
    have := hinj (show P.length - 1 ≤ P.length by omega) (show P.length ≤ P.length from le_rfl)
      (h.trans hgetL.symm)
    omega
  have hadj_pp' : G.Adj p p' := by
    simpa [hget0, p'] using P.adj_getVert_succ (i := 0) (by omega)
  have hadj_q'q : G.Adj q' q := by
    have h := P.adj_getVert_succ (i := P.length - 1) (by omega)
    rw [show P.length - 1 + 1 = P.length by omega, hgetL] at h
    exact h
  have hdeg_p : G.degree p = 1 := by
    have hsub : G.neighborFinset p = {p'} := by
      ext z
      rw [G.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hadj => ?_, fun h => h ▸ hadj_pp'⟩
      by_cases hzP : z ∈ P.support
      · exact hT.isAcyclic.eq_snd_of_adj_start hP hadj hzP
      · exfalso
        have hcons : (SimpleGraph.Walk.cons hadj.symm P).IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff hadj.symm P).mpr ⟨hP, hzP⟩
        have hle := hmax_all _ hcons
        simp only [SimpleGraph.Walk.length_cons] at hle
        omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  have hdeg_q : G.degree q = 1 := by
    have hsub : G.neighborFinset q = {q'} := by
      ext z
      rw [G.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hadj => ?_, fun h => h ▸ hadj_q'q.symm⟩
      by_cases hzP : z ∈ P.support
      · exact hT.isAcyclic.eq_penultimate_of_adj_end hP hadj hzP
      · exfalso
        have hcat : (P.concat hadj).IsPath := hP.concat hzP hadj
        have hle := hmax_all _ hcat
        simp only [SimpleGraph.Walk.length_concat] at hle
        omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  set r := P.getVert 2
  set r' := P.getVert (P.length - 2)
  have hadj_rp' : G.Adj r p' := (P.adj_getVert_succ (i := 1) (by omega)).symm
  have hadj_r'q' : G.Adj r' q' := by
    have h := P.adj_getVert_succ (i := P.length - 2) (by omega)
    rw [show P.length - 2 + 1 = P.length - 1 by omega] at h
    exact h
  have hr_p : r ≠ p := fun h => by
    have := hinj (show 2 ≤ P.length by omega) (show 0 ≤ P.length by omega) (h.trans hget0.symm)
    omega
  have hr_q : r ≠ q := fun h => by
    have := hinj (show 2 ≤ P.length by omega) (show P.length ≤ P.length from le_rfl)
      (h.trans hgetL.symm)
    omega
  have hr'_q : r' ≠ q := fun h => by
    have := hinj (show P.length - 2 ≤ P.length by omega) (show P.length ≤ P.length from le_rfl)
      (h.trans hgetL.symm)
    omega
  have hr'_p : r' ≠ p := fun h => by
    have := hinj (show P.length - 2 ≤ P.length by omega) (show 0 ≤ P.length by omega)
      (h.trans hget0.symm)
    omega
  have hdeg_p' : 2 ≤ G.degree p' := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({p, r} : Finset V) ⊆ G.neighborFinset p' := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (G.mem_neighborFinset p' p).mpr hadj_pp'.symm
      · rw [hx]; exact (G.mem_neighborFinset p' r).mpr hadj_rp'.symm
    exact (Finset.card_pair hr_p.symm).symm.le.trans (Finset.card_le_card hsub)
  have hdeg_q' : 2 ≤ G.degree q' := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({q, r'} : Finset V) ⊆ G.neighborFinset q' := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (G.mem_neighborFinset q' q).mpr hadj_q'q
      · rw [hx]; exact (G.mem_neighborFinset q' r').mpr hadj_r'q'.symm
    exact (Finset.card_pair hr'_q.symm).symm.le.trans (Finset.card_le_card hsub)
  have hthird_p' : G.degree p' = 3 →
      ∃ p'' : V, G.Adj p' p'' ∧ G.degree p'' = 1 ∧ p'' ≠ p ∧ p'' ≠ r ∧
        p'' ≠ q' ∧ p'' ≠ q := by
    intro h3
    have hcard_sdiff : (G.neighborFinset p' \ {p, r}).card = 1 := by
      have hsub : ({p, r} : Finset V) ⊆ G.neighborFinset p' := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (G.mem_neighborFinset p' p).mpr hadj_pp'.symm
        · rw [hx]; exact (G.mem_neighborFinset p' r).mpr hadj_rp'.symm
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hr_p.symm, h3]
    obtain ⟨p'', hp''mem⟩ :=
      Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p' \ {p, r}).card)
    rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hp''mem
    obtain ⟨hadj_p'', hp''_p, hp''_r⟩ := hp''mem
    have hPtail_path : P.tail.IsPath := hP.tail
    have hPtail_len : P.tail.length = P.length - 1 := by
      have h := P.length_tail_add_one (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))
      omega
    have hPtail_start : P.snd = p' := rfl
    have hPtail_snd : P.tail.snd = r := SimpleGraph.Walk.getVert_tail P
    have hp''_not_tail : p'' ∉ P.tail.support := by
      intro hmem
      have h1 : p'' = P.tail.snd :=
        hT.isAcyclic.eq_snd_of_adj_start hPtail_path (hPtail_start.symm ▸ hadj_p'') hmem
      exact hp''_r (h1.trans hPtail_snd)
    have hq'_in_tail : q' ∈ P.tail.support := by
      have hget : P.tail.getVert (P.length - 2) = q' := by
        rw [SimpleGraph.Walk.getVert_tail, show P.length - 2 + 1 = P.length - 1 by omega]
      rw [← hget]
      exact SimpleGraph.Walk.getVert_mem_support _ _
    have hq_in_tail : q ∈ P.tail.support := SimpleGraph.Walk.end_mem_support P.tail
    have hp''_q' : p'' ≠ q' := fun h => hp''_not_tail (h ▸ hq'_in_tail)
    have hp''_q : p'' ≠ q := fun h => hp''_not_tail (h ▸ hq_in_tail)
    have hdeg_p'' : G.degree p'' = 1 := by
      have hsub : G.neighborFinset p'' = {p'} := by
        ext z
        rw [G.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hz => ?_, fun h => h ▸ hadj_p''.symm⟩
        by_contra hzp'
        have hz_not_tail : z ∉ P.tail.support := by
          intro hzmem
          let W1 : G.Walk p' z := (P.tail.takeUntil z hzmem).copy hPtail_start rfl
          have hW1 : W1.IsPath :=
            (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hPtail_path.takeUntil hzmem)
          let W2 : G.Walk p' z := .cons hadj_p'' (.cons hz .nil)
          have hW2 : W2.IsPath := by
            simp only [W2, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
              SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨⟨trivial, hz.ne⟩, hadj_p''.ne, Ne.symm hzp'⟩
          have heq := hT.isAcyclic.subsingleton_path p' z |>.elim ⟨W1, hW1⟩ ⟨W2, hW2⟩
          have hp''_in_W1 : p'' ∈ W1.support := by
            have := congrArg (fun x : G.Path p' z => x.1.support) heq
            rw [this]; simp [W2]
          have hsub_supp : W1.support ⊆ P.tail.support := by
            intro x hx
            have hx' : x ∈ (P.tail.takeUntil z hzmem).support := by simpa [W1] using hx
            exact P.tail.support_takeUntil_subset_support hzmem hx'
          exact hp''_not_tail (hsub_supp hp''_in_W1)
        let Wbig : G.Walk z q :=
          .cons hz.symm (.cons hadj_p''.symm (P.tail.copy hPtail_start rfl))
        have hWbig : Wbig.IsPath := by
          refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩
          · refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
              ⟨(SimpleGraph.Walk.isPath_copy _ _ _).mpr hPtail_path, ?_⟩
            simpa using hp''_not_tail
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hz.ne', by simpa using hz_not_tail⟩
        have hle := hmax_all Wbig hWbig
        simp only [Wbig, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
          hPtail_len] at hle
        omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
    exact ⟨p'', hadj_p'', hdeg_p'', hp''_p, hp''_r, hp''_q', hp''_q⟩
  have hthird_q' : G.degree q' = 3 →
      ∃ q'' : V, G.Adj q' q'' ∧ G.degree q'' = 1 ∧ q'' ≠ q ∧ q'' ≠ r' ∧
        q'' ≠ p' ∧ q'' ≠ p := by
    intro h3
    have hcard_sdiff : (G.neighborFinset q' \ {q, r'}).card = 1 := by
      have hsub : ({q, r'} : Finset V) ⊆ G.neighborFinset q' := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (G.mem_neighborFinset q' q).mpr hadj_q'q
        · rw [hx]; exact (G.mem_neighborFinset q' r').mpr hadj_r'q'.symm
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hr'_q.symm, h3]
    obtain ⟨q'', hq''mem⟩ :=
      Finset.card_pos.mp (by omega : 0 < (G.neighborFinset q' \ {q, r'}).card)
    rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hq''mem
    obtain ⟨hadj_q'', hq''_q, hq''_r'⟩ := hq''mem
    set Pr := P.reverse
    have hPr : Pr.IsPath := hP.reverse
    have hPr_len : Pr.length = P.length := SimpleGraph.Walk.length_reverse P
    have hPrtail_path : Pr.tail.IsPath := hPr.tail
    have hPrtail_len : Pr.tail.length = P.length - 1 := by
      have h := Pr.length_tail_add_one (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))
      omega
    have hPr_get1 : Pr.getVert 1 = q' := SimpleGraph.Walk.getVert_reverse P 1
    have hPr_get2 : Pr.getVert 2 = r' := SimpleGraph.Walk.getVert_reverse P 2
    have hPrtail_start : Pr.snd = q' := hPr_get1
    have hPrtail_snd : Pr.tail.snd = r' := by
      change Pr.tail.getVert 1 = r'
      rw [SimpleGraph.Walk.getVert_tail, hPr_get2]
    have hq''_not_tail : q'' ∉ Pr.tail.support := by
      intro hmem
      have h1 : q'' = Pr.tail.snd :=
        hT.isAcyclic.eq_snd_of_adj_start hPrtail_path (hPrtail_start.symm ▸ hadj_q'') hmem
      exact hq''_r' (h1.trans hPrtail_snd)
    have hp'_in_tail : p' ∈ Pr.tail.support := by
      have hget : Pr.tail.getVert (P.length - 2) = p' := by
        rw [SimpleGraph.Walk.getVert_tail, show P.length - 2 + 1 = P.length - 1 by omega,
          SimpleGraph.Walk.getVert_reverse, show P.length - (P.length - 1) = 1 by omega]
      rw [← hget]
      exact SimpleGraph.Walk.getVert_mem_support _ _
    have hp_in_tail : p ∈ Pr.tail.support := SimpleGraph.Walk.end_mem_support Pr.tail
    have hq''_p' : q'' ≠ p' := fun h => hq''_not_tail (h ▸ hp'_in_tail)
    have hq''_p : q'' ≠ p := fun h => hq''_not_tail (h ▸ hp_in_tail)
    have hdeg_q'' : G.degree q'' = 1 := by
      have hsub : G.neighborFinset q'' = {q'} := by
        ext z
        rw [G.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hz => ?_, fun h => h ▸ hadj_q''.symm⟩
        by_contra hzq'
        have hz_not_tail : z ∉ Pr.tail.support := by
          intro hzmem
          let W1 : G.Walk q' z := (Pr.tail.takeUntil z hzmem).copy hPrtail_start rfl
          have hW1 : W1.IsPath :=
            (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hPrtail_path.takeUntil hzmem)
          let W2 : G.Walk q' z := .cons hadj_q'' (.cons hz .nil)
          have hW2 : W2.IsPath := by
            simp only [W2, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
              SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨⟨trivial, hz.ne⟩, hadj_q''.ne, Ne.symm hzq'⟩
          have heq := hT.isAcyclic.subsingleton_path q' z |>.elim ⟨W1, hW1⟩ ⟨W2, hW2⟩
          have hq''_in_W1 : q'' ∈ W1.support := by
            have := congrArg (fun x : G.Path q' z => x.1.support) heq
            rw [this]; simp [W2]
          have hsub_supp : W1.support ⊆ Pr.tail.support := by
            intro x hx
            have hx' : x ∈ (Pr.tail.takeUntil z hzmem).support := by simpa [W1] using hx
            exact Pr.tail.support_takeUntil_subset_support hzmem hx'
          exact hq''_not_tail (hsub_supp hq''_in_W1)
        let Wbig : G.Walk z p :=
          .cons hz.symm (.cons hadj_q''.symm (Pr.tail.copy hPrtail_start rfl))
        have hWbig : Wbig.IsPath := by
          refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩
          · refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
              ⟨(SimpleGraph.Walk.isPath_copy _ _ _).mpr hPrtail_path, ?_⟩
            simpa using hq''_not_tail
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hz.ne', by simpa using hz_not_tail⟩
        have hle := hmax_all Wbig hWbig
        simp only [Wbig, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
          hPrtail_len] at hle
        omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
    exact ⟨q'', hadj_q'', hdeg_q'', hq''_q, hq''_r', hq''_p', hq''_p⟩
  exact ⟨p, p', q', q, hp_p', hp_q', hp_q, hp'_q', hp'_q, hq'_q, hadj_pp', hadj_q'q,
    hdeg_p, hdeg_q, hdeg_p', hdeg_q', ⟨r, hadj_rp', hr_p, hr_q, hthird_p'⟩,
    ⟨r', hadj_r'q', hr'_q, hr'_p, hthird_q'⟩⟩

end Papers.arxiv_2412_15053
