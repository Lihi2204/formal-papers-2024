module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridMerge

/-!
# Excluded Grid Theorem Helper: `GridSplit`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridSplit

variable {V α : Type*}

/-! ### Walk splitting and flow-load helpers -/

section WalkSplit

/-- Total weight of walks in `F` that contain vertex `x`. -/
@[expose] def walkLoad [DecidableEq α] (F : ClusterFlow α) (x : α) : ℝ :=
  flowValue (F.filter fun pw ↦ decide (x ∈ pw.1))

@[simp] theorem walkLoad_nil [DecidableEq α] (x : α) :
    walkLoad ([] : ClusterFlow α) x = 0 := rfl

theorem walkLoad_cons [DecidableEq α] (pw : List α × ℝ) (F : ClusterFlow α) (x : α) :
    walkLoad (pw :: F) x = (if x ∈ pw.1 then pw.2 else 0) + walkLoad F x := by
  dsimp only [walkLoad]
  rw [List.filter_cons]
  by_cases hx : x ∈ pw.1
  · simp [hx, flowValue_cons]
  · simp [hx]

theorem walkLoad_nonneg [DecidableEq α] {F : ClusterFlow α} (hnn : IsNonnegFlow F) (x : α) :
    0 ≤ walkLoad F x :=
  flowValue_nonneg (isNonnegFlow_filter hnn _)

theorem walkLoad_add_filter_not [DecidableEq α] (F : ClusterFlow α) (x : α) :
    walkLoad F x + flowValue (F.filter fun pw ↦ !decide (x ∈ pw.1)) = flowValue F :=
  flowValue_filter_add_not F (fun pw ↦ decide (x ∈ pw.1))

theorem walkLoad_reverse [DecidableEq α] (F : ClusterFlow α) (x : α) :
    walkLoad (flowReverse F) x = walkLoad F x := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
      have hcons : flowReverse (hd :: tl) = (hd.1.reverse, hd.2) :: flowReverse tl := rfl
      rw [hcons, walkLoad_cons, walkLoad_cons, ih]
      simp [List.mem_reverse]

theorem walkLoad_eq_sum_fin [DecidableEq α] (F : ClusterFlow α) (x : α) :
    walkLoad F x = ∑ i : Fin F.length, if x ∈ (F[i]).1 then (F[i]).2 else 0 := by
  induction F with
  | nil => simp [walkLoad_nil]
  | cons hd tl ih =>
      rw [walkLoad_cons, ih]
      change _ = ∑ i : Fin (tl.length + 1), _
      rw [Fin.sum_univ_succ]
      rfl

theorem flowValue_eq_sum_fin (F : ClusterFlow α) :
    flowValue F = ∑ i : Fin F.length, (F[i]).2 := by
  induction F with
  | nil => simp [flowValue_nil]
  | cons hd tl ih =>
      rw [flowValue_cons, ih]
      change _ = ∑ i : Fin (tl.length + 1), _
      rw [Fin.sum_univ_succ]
      rfl

theorem flowValue_filter_eq_sum_fin (F : ClusterFlow α) (P : List α × ℝ → Bool) :
    flowValue (F.filter P) = ∑ i : Fin F.length, if P (F[i]) = true then (F[i]).2 else 0 := by
  induction F with
  | nil => simp [flowValue_nil]
  | cons hd tl ih =>
      rw [List.filter_cons]
      change _ = ∑ i : Fin (tl.length + 1), _
      rw [Fin.sum_univ_succ]
      cases hP : P hd
      · simp [hP, ih]
      · simp [hP, flowValue_cons, ih]

theorem pathEdges_eq_take_append_drop :
    ∀ (w : List α) (i : ℕ), i < w.length →
      BuildTree.pathEdges w =
        BuildTree.pathEdges (w.take (i + 1)) ++ BuildTree.pathEdges (w.drop i)
  | [], _, hi => by simp at hi
  | [a], i, hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp [BuildTree.pathEdges_singleton]
  | a :: b :: tl, 0, _ => by
      simp [BuildTree.pathEdges_singleton]
  | a :: b :: tl, i + 1, hi => by
      have hi' : i < (b :: tl).length := by simp at hi ⊢; omega
      have hih := pathEdges_eq_take_append_drop (b :: tl) i hi'
      have htake_eq : (a :: b :: tl).take (i + 2) = a :: (b :: tl).take (i + 1) := rfl
      have htake_b : (b :: tl).take (i + 1) = b :: tl.take i := rfl
      have hdrop_eq : (a :: b :: tl).drop (i + 1) = (b :: tl).drop i := rfl
      rw [htake_b] at hih
      rw [htake_eq, htake_b, hdrop_eq, BuildTree.pathEdges_cons_cons,
        BuildTree.pathEdges_cons_cons, List.cons_append, hih]

theorem pathEdgeCount_take_le [DecidableEq α] {w : List α} {i : ℕ} (hi : i < w.length)
    (e : Sym2 α) : pathEdgeCount (w.take (i + 1)) e ≤ pathEdgeCount w e := by
  rw [pathEdgeCount_def, pathEdgeCount_def,
    pathEdges_eq_take_append_drop w i hi, List.countP_append]
  exact Nat.le_add_right _ _

theorem pathEdgeCount_drop_le [DecidableEq α] {w : List α} {i : ℕ} (hi : i < w.length)
    (e : Sym2 α) : pathEdgeCount (w.drop i) e ≤ pathEdgeCount w e := by
  rw [pathEdgeCount_def, pathEdgeCount_def,
    pathEdges_eq_take_append_drop w i hi, List.countP_append]
  exact Nat.le_add_left _ _

theorem flowValue_map_snd (F : ClusterFlow α) (f : List α → List α) :
    flowValue (F.map fun pw ↦ (f pw.1, pw.2)) = flowValue F := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
      rw [List.map_cons, flowValue_cons, flowValue_cons, ih]

theorem isNonnegFlow_map_snd {F : ClusterFlow α} (hnn : IsNonnegFlow F) (f : List α → List α) :
    IsNonnegFlow (F.map fun pw ↦ (f pw.1, pw.2)) := by
  intro pw hpw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpw
  exact hnn q hq

theorem flowEdgeLoad_map_le [DecidableEq α] {F : ClusterFlow α} (hnn : IsNonnegFlow F)
    {f : List α → List α} (hle : ∀ pw ∈ F, ∀ e, pathEdgeCount (f pw.1) e ≤ pathEdgeCount pw.1 e)
    (e : Sym2 α) :
    flowEdgeLoad (F.map fun pw ↦ (f pw.1, pw.2)) e ≤ flowEdgeLoad F e := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      rw [List.map_cons, flowEdgeLoad_cons, flowEdgeLoad_cons]
      have hhd_nn : 0 ≤ hd.2 := hnn hd (List.mem_cons_self ..)
      have hhd_le : (pathEdgeCount (f hd.1) e : ℝ) * hd.2 ≤ (pathEdgeCount hd.1 e : ℝ) * hd.2 :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast hle hd (List.mem_cons_self ..) e) hhd_nn
      exact add_le_add hhd_le
        (ih (fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hle q (List.mem_cons_of_mem _ hq)))

theorem respectsCap_map_of_le [DecidableEq α] {cap : Sym2 α → ℝ} {F : ClusterFlow α}
    (hnn : IsNonnegFlow F) (hcap : RespectsCap cap F) {f : List α → List α}
    (hle : ∀ pw ∈ F, ∀ e, pathEdgeCount (f pw.1) e ≤ pathEdgeCount pw.1 e) :
    RespectsCap cap (F.map fun pw ↦ (f pw.1, pw.2)) :=
  fun e ↦ (flowEdgeLoad_map_le hnn hle e).trans (hcap e)

theorem respectsCap_reverse [DecidableEq α] {cap : Sym2 α → ℝ} {F : ClusterFlow α}
    (hcap : RespectsCap cap F) : RespectsCap cap (flowReverse F) := by
  intro e
  rw [flowEdgeLoad_reverse]
  exact hcap e

private lemma exists_heaviest_idxOf [DecidableEq α] {F : ClusterFlow α} {x : α} {h : ℕ}
    (hidx : ∀ pw ∈ F, x ∈ pw.1 → 1 ≤ pw.1.idxOf x ∧ pw.1.idxOf x < h)
    (hpos : 0 < walkLoad F x) :
    ∃ i : ℕ, 1 ≤ i ∧ i < h ∧
      walkLoad F x ≤
        ((h - 1 : ℕ) : ℝ) *
          flowValue (F.filter fun pw ↦ decide (x ∈ pw.1 ∧ pw.1.idxOf x = i)) := by
  have hge2 : 2 ≤ h := by
    by_contra hlt
    have hzero : walkLoad F x = 0 := by
      rw [walkLoad_eq_sum_fin]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hx
      · have := hidx (F[j]) (List.getElem_mem j.2) hx; omega
      · rfl
    linarith
  let g : ℕ → ℝ := fun i ↦
    flowValue (F.filter fun pw ↦ decide (x ∈ pw.1 ∧ pw.1.idxOf x = i))
  have hsum : ∑ i ∈ Finset.Ico 1 h, g i = walkLoad F x := by
    have hsum_each : ∀ j : Fin F.length,
        (∑ i ∈ Finset.Ico 1 h,
          if decide (x ∈ (F[j]).1 ∧ (F[j]).1.idxOf x = i) = true then (F[j]).2 else 0) =
        if x ∈ (F[j]).1 then (F[j]).2 else 0 := by
      intro j
      by_cases hx : x ∈ (F[j]).1
      · obtain ⟨h1, h2⟩ := hidx (F[j]) (List.getElem_mem j.2) hx
        have hmem : (F[j]).1.idxOf x ∈ Finset.Ico 1 h := Finset.mem_Ico.mpr ⟨h1, h2⟩
        simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single ((F[j]).1.idxOf x)]
        · simp
        · intro b _ hne
          split_ifs with hb
          · exact (hne (of_decide_eq_true hb).2.symm).elim
          · rfl
        · intro hnot; exact (hnot hmem).elim
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp
    calc ∑ i ∈ Finset.Ico 1 h, g i
        = ∑ i ∈ Finset.Ico 1 h,
            ∑ j : Fin F.length,
              if decide (x ∈ (F[j]).1 ∧ (F[j]).1.idxOf x = i) = true then (F[j]).2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ flowValue_filter_eq_sum_fin F _
      _ = ∑ j : Fin F.length,
            ∑ i ∈ Finset.Ico 1 h,
              if decide (x ∈ (F[j]).1 ∧ (F[j]).1.idxOf x = i) = true then (F[j]).2 else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin F.length, if x ∈ (F[j]).1 then (F[j]).2 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hsum_each j
      _ = walkLoad F x := (walkLoad_eq_sum_fin F x).symm
  have hne : (Finset.Ico 1 h).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (Finset.Ico 1 h) g hne
  have hcard : #(Finset.Ico 1 h) = h - 1 := Nat.card_Ico 1 h
  refine ⟨i, (Finset.mem_Ico.mp hi_mem).1, (Finset.mem_Ico.mp hi_mem).2, ?_⟩
  calc walkLoad F x
      = ∑ j ∈ Finset.Ico 1 h, g j := hsum.symm
    _ ≤ ∑ _j ∈ Finset.Ico 1 h, g i := Finset.sum_le_sum fun j hj ↦ hi_max j hj
    _ = ((h - 1 : ℕ) : ℝ) * g i := by simp [hcard]

end WalkSplit

/-! ### Heavy-cluster splitting loop -/

section SplitLoop

/-- A directed flow edge in the cluster splitting multigraph. -/
structure FlowEdge (V : Type*) where
  /-- Source cluster. -/
  u : Finset V
  /-- Target cluster. -/
  v : Finset V
  /-- Index of the original Stage 3 step-flow from which this edge descended. -/
  color : ℕ
  /-- Upper bound on walk hop-length (`w.length - 1 ≤ hop`). -/
  hop : ℕ
  /-- Cluster-flow carried along this edge. -/
  flow : ClusterFlow (Finset V)

/-- Undirected simple graph of all current edges of a fixed original color `j`. -/
@[expose] def colorGraph (E : List (FlowEdge V)) (j : ℕ) : SimpleGraph (Finset V) where
  Adj a b := a ≠ b ∧ ∃ e ∈ E, e.color = j ∧ ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a))
  symm := ⟨fun _ _ ⟨hne, e, he, hc, hor⟩ ↦
    ⟨hne.symm, e, he, hc, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Potential `∑ e ∈ E, (e.hop - 1)` governing termination of the heavy-cluster splitting loop. -/
@[expose] def splitPot (E : List (FlowEdge V)) : ℕ :=
  (E.map fun e ↦ e.hop - 1).sum

theorem splitPot_eq_sum_map (E : List (FlowEdge V)) :
    splitPot E = (E.map fun e ↦ e.hop - 1).sum := rfl

@[simp] theorem splitPot_nil : splitPot ([] : List (FlowEdge V)) = 0 := rfl

@[simp] theorem splitPot_cons (e : FlowEdge V) (E : List (FlowEdge V)) :
    splitPot (e :: E) = (e.hop - 1) + splitPot E := rfl

@[simp] theorem splitPot_append (E₁ E₂ : List (FlowEdge V)) :
    splitPot (E₁ ++ E₂) = splitPot E₁ + splitPot E₂ := by
  simp [splitPot]

/-- State of the heavy-cluster splitting loop over a Stage 3 cluster path `P₀, ..., P_L`. -/
structure SplitState [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (π : Finset (Finset V)) (P : List (Finset V)) (origSupp : ℕ → Finset (Finset V))
    (m : ℕ) (Wmin : ℝ) where
  /-- Promoted cluster vertices (initially the vertices of `P`). -/
  S : Finset (Finset V)
  /-- Current list of flow edges between vertices of `S`. -/
  E : List (FlowEdge V)
  /-- `S` is a subset of `π`. -/
  S_sub : S ⊆ π
  /-- Every original path cluster lies in `S`. -/
  P_sub : ∀ c ∈ P, c ∈ S
  /-- Every edge satisfies all structural, flow, and support invariants. -/
  edge_inv : ∀ e ∈ E,
    e.u ∈ S ∧ e.v ∈ S ∧ e.u ≠ e.v ∧
    e.color < P.length - 1 ∧
    1 ≤ e.hop ∧ e.hop ≤ m ∧
    IsNonnegFlow e.flow ∧
    Wmin ≤ flowValue e.flow ∧
    RespectsCap (clusterCap H) e.flow ∧
    (∀ pw ∈ e.flow,
      pw.1.head? = some e.u ∧
      pw.1.getLast? = some e.v ∧
      pw.1.Nodup ∧
      pw.1.length - 1 ≤ e.hop ∧
      (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
      (∀ c ∈ pw.1, c = e.u ∨ c = e.v ∨ (c ∈ π \ S ∧ c ∈ origSupp e.color))) ∧
    (∀ c ∈ ({e.u, e.v} : Finset (Finset V)),
      c ∈ P.toFinset ∨ c ∈ origSupp e.color) ∧
    (∀ c : Finset V, c = e.u ∨ c = e.v →
      c = P.getD e.color ∅ ∨ c = P.getD (e.color + 1) ∅ ∨ c ∈ origSupp e.color)
  /-- For each original step `j < P.length - 1`, `P[j]` reaches `P[j+1]` in `colorGraph E j`. -/
  color_reach : ∀ j : ℕ, j < P.length - 1 →
    (colorGraph E j).Reachable (P.getD j ∅) (P.getD (j + 1) ∅)

private lemma path_take_drop_props [DecidableEq V] {w : List (Finset V)} {u v x : Finset V}
    {i hop : ℕ}
    (hhead : w.head? = some u) (hlast : w.getLast? = some v) (hnd : w.Nodup)
    (hlen : w.length - 1 ≤ hop) (hx : x ∈ w) (hi_eq : w.idxOf x = i)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    1 ≤ i ∧ i < hop ∧ i < w.length ∧
    (w.take (i + 1)).head? = some u ∧ (w.take (i + 1)).getLast? = some x ∧
    (w.take (i + 1)).Nodup ∧ (w.take (i + 1)).length - 1 ≤ i ∧
    (w.drop i).head? = some x ∧ (w.drop i).getLast? = some v ∧
    (w.drop i).Nodup ∧ (w.drop i).length - 1 ≤ hop - i ∧
    (∀ c ∈ w.take (i + 1), c ∈ w ∧ (c = x ∨ c ≠ x)) ∧
    (∀ c ∈ w.take (i + 1), c ≠ u → c ≠ x → c ∈ w ∧ c ≠ v ∧ c ≠ x) ∧
    (∀ c ∈ w.drop i, c ≠ x → c ≠ v → c ∈ w ∧ c ≠ u ∧ c ≠ x) := by
  have hilt : i < w.length := hi_eq ▸ List.idxOf_lt_length_iff.mpr hx
  have hget : w[i]'hilt = x := by
    subst hi_eq; exact List.getElem_idxOf hilt
  have hne_nil : w ≠ [] := fun h ↦ by simp [h] at hhead
  have hw0 : w[0]'(List.length_pos_of_ne_nil hne_nil) = u := by
    cases w with
    | nil => exact (hne_nil rfl).elim
    | cons a tl => simp at hhead; simpa using hhead
  have hwlast : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_nil) Nat.zero_lt_one) =
      v := by
    rw [List.getLast?_eq_getElem?] at hlast
    have hlt1 : w.length - 1 < w.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne_nil) Nat.zero_lt_one
    rw [List.getElem?_eq_getElem hlt1] at hlast
    exact Option.some.inj hlast
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    exact hxu (hget.symm.trans hw0)
  have hi_lt_last : i < w.length - 1 := by
    by_contra hge
    have heq : i = w.length - 1 := by omega
    subst heq
    exact hxv (hget.symm.trans hwlast)
  have hi_lt_hop : i < hop := lt_of_lt_of_le hi_lt_last hlen
  have htake_len : (w.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have htake_head : (w.take (i + 1)).head? = some u := by
    cases w with
    | nil => exact (hne_nil rfl).elim
    | cons a tl =>
        simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead ⊢
        exact hhead
  have htake_last : (w.take (i + 1)).getLast? = some x := by
    rw [List.getLast?_eq_getElem?, htake_len]
    have hlt' : i < (w.take (i + 1)).length := by omega
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt', List.getElem_take]
    exact congrArg some hget
  have hdrop_head : (w.drop i).head? = some x := by
    rw [List.head?_drop, List.getElem?_eq_getElem hilt, hget]
  have hdrop_last : (w.drop i).getLast? = some v := by
    have hdrop_ne : w.drop i ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast_drop hdrop_ne]
    rw [List.getLast?_eq_some_getLast hne_nil] at hlast
    exact hlast
  have hdrop_len : (w.drop i).length - 1 ≤ hop - i := by
    rw [List.length_drop]; omega
  have htake_nd : (w.take (i + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hdrop_nd : (w.drop i).Nodup := hnd.sublist (List.drop_sublist _ _)
  refine ⟨hi_pos, hi_lt_hop, hilt, htake_head, htake_last, htake_nd, by omega,
    hdrop_head, hdrop_last, hdrop_nd, hdrop_len,
    fun c hc ↦ ⟨List.mem_of_mem_take hc, em _⟩, ?_, ?_⟩
  · intro c hc hcu hcx
    have hcw : c ∈ w := List.mem_of_mem_take hc
    refine ⟨hcw, ?_, hcx⟩
    intro hcv; subst hcv
    obtain ⟨k, hk_lt, hkc⟩ := List.getElem_of_mem hc
    rw [List.getElem_take] at hkc
    have hk' : k < w.length := lt_of_lt_of_le hk_lt (by rw [htake_len]; omega)
    have hklast : k = w.length - 1 := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin := @hinj ⟨k, hk'⟩ ⟨w.length - 1,
        Nat.sub_lt (List.length_pos_of_ne_nil hne_nil) Nat.zero_lt_one⟩ (hkc.trans hwlast.symm)
      exact congrArg Fin.val hfin
    omega
  · intro c hc hcx hcv
    have hcw : c ∈ w := List.mem_of_mem_drop hc
    refine ⟨hcw, ?_, hcx⟩
    intro hcu; subst hcu
    obtain ⟨k, hk_lt, hkc⟩ := List.getElem_of_mem hc
    rw [List.getElem_drop] at hkc
    have hk' : i + k < w.length := by rw [List.length_drop] at hk_lt; omega
    have hk0 : i + k = 0 := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin := @hinj ⟨i + k, hk'⟩ ⟨0, List.length_pos_of_ne_nil hne_nil⟩ (hkc.trans hw0.symm)
      exact congrArg Fin.val hfin
    omega

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- One step of the heavy-cluster splitting loop: promotes a heavy cluster `x ∈ π \ st.S` into
`S`, splits every edge where `x` is heavy into two edges of strictly smaller total potential, and
drops walks through `x` from every edge where `x` is light. -/
private lemma SplitState.exists_splitStep {π : Finset (Finset V)} {P : List (Finset V)}
    {origSupp : ℕ → Finset (Finset V)} {m : ℕ} {Wmin θ : ℝ}
    (st : SplitState H π P origSupp m Wmin)
    (hm : 1 ≤ m) (hWpos : 0 < Wmin) (hθpos : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hheavy : ∃ e ∈ st.E, ∃ x ∈ π \ st.S, θ * flowValue e.flow < walkLoad e.flow x) :
    ∃ st' : SplitState H π P origSupp m ((θ / (m : ℝ)) * Wmin),
      splitPot st'.E < splitPot st.E := by
  classical
  obtain ⟨e₀, he₀E, x, hxS, hxe₀⟩ := hheavy
  have hxπ : x ∈ π := (Finset.mem_sdiff.mp hxS).1
  have hxnotS : x ∉ st.S := (Finset.mem_sdiff.mp hxS).2
  let S' : Finset (Finset V) := insert x st.S
  have hS'_sub : S' ⊆ π := Finset.insert_subset_iff.mpr ⟨hxπ, st.S_sub⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hscale_le : θ / (m : ℝ) ≤ 1 - θ := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : θ / (m : ℝ) ≤ θ := div_le_self hθpos.le hm1
    linarith
  -- Transform each edge `e ∈ st.E` into 1 (light) or 2 (heavy) replacement edges.
  have htrans : ∀ e ∈ st.E,
      ∃ L : List (FlowEdge V),
        splitPot L ≤ e.hop - 1 ∧
        (θ * flowValue e.flow < walkLoad e.flow x → splitPot L < e.hop - 1) ∧
        (∀ e' ∈ L, e'.color = e.color) ∧
        (∀ e' ∈ L,
          e'.u ∈ S' ∧ e'.v ∈ S' ∧ e'.u ≠ e'.v ∧
          e'.color < P.length - 1 ∧
          1 ≤ e'.hop ∧ e'.hop ≤ m ∧
          IsNonnegFlow e'.flow ∧
          (θ / (m : ℝ)) * Wmin ≤ flowValue e'.flow ∧
          RespectsCap (clusterCap H) e'.flow ∧
          (∀ pw ∈ e'.flow,
            pw.1.head? = some e'.u ∧ pw.1.getLast? = some e'.v ∧ pw.1.Nodup ∧
            pw.1.length - 1 ≤ e'.hop ∧
            (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
            (∀ c ∈ pw.1, c = e'.u ∨ c = e'.v ∨ (c ∈ π \ S' ∧ c ∈ origSupp e'.color))) ∧
          (∀ c ∈ ({e'.u, e'.v} : Finset (Finset V)),
            c ∈ P.toFinset ∨ c ∈ origSupp e'.color) ∧
          (∀ c : Finset V, c = e'.u ∨ c = e'.v →
            c = P.getD e'.color ∅ ∨ c = P.getD (e'.color + 1) ∅ ∨ c ∈ origSupp e'.color)) ∧
        ((colorGraph L e.color).Reachable e.u e.v) := by
    intro e heE
    obtain ⟨huS, hvS, huv, hcol, hhop1, hhopm, hnn, hval, hcap, hwalk, hsupp1, hsupp2⟩ :=
      st.edge_inv e heE
    have hxu : x ≠ e.u := fun h ↦ hxnotS (h ▸ huS)
    have hxv : x ≠ e.v := fun h ↦ hxnotS (h ▸ hvS)
    have hval_pos : 0 < flowValue e.flow := lt_of_lt_of_le hWpos hval
    by_cases hhv : θ * flowValue e.flow < walkLoad e.flow x
    · have hload_pos : 0 < walkLoad e.flow x := lt_trans (mul_pos hθpos hval_pos) hhv
      have hidx_bd : ∀ pw ∈ e.flow, x ∈ pw.1 → 1 ≤ pw.1.idxOf x ∧ pw.1.idxOf x < e.hop := by
        intro pw hpw hxpw
        obtain ⟨hh, hl, hnd, hlen, -, -⟩ := hwalk pw hpw
        have hp := path_take_drop_props hh hl hnd hlen hxpw rfl hxu hxv
        exact ⟨hp.1, hp.2.1⟩
      obtain ⟨i, hi1, hihop, hi_val⟩ := exists_heaviest_idxOf hidx_bd hload_pos
      let F_i := e.flow.filter fun pw ↦ decide (x ∈ pw.1 ∧ pw.1.idxOf x = i)
      have hFi_nn : IsNonnegFlow F_i := isNonnegFlow_filter hnn _
      have hFi_cap : RespectsCap (clusterCap H) F_i := respectsCap_filter hnn hcap _
      have hFi_ne : F_i ≠ [] := by
        intro hnil
        have h0 : flowValue F_i = 0 := by rw [hnil, flowValue_nil]
        rw [h0, mul_zero] at hi_val; linarith
      have hx_orig : x ∈ origSupp e.color := by
        obtain ⟨pw, hpw⟩ := List.exists_mem_of_ne_nil F_i hFi_ne
        have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
        have hxpw : x ∈ pw.1 := (of_decide_eq_true (List.mem_filter.mp hpw).2).1
        rcases (hwalk pw hpw_e).2.2.2.2.2 x hxpw with h | h | ⟨-, hxog⟩
        · exact (hxu h).elim
        · exact (hxv h).elim
        · exact hxog
      have hFi_val : (θ / (m : ℝ)) * Wmin ≤ flowValue F_i := by
        have hhm : ((e.hop - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : e.hop - 1 ≤ m)
        have hFi_nnv : 0 ≤ flowValue F_i := flowValue_nonneg hFi_nn
        have hmul1 : θ * Wmin ≤ (m : ℝ) * flowValue F_i := by
          have h1 : θ * Wmin ≤ θ * flowValue e.flow := mul_le_mul_of_nonneg_left hval hθpos.le
          have h2 : ((e.hop - 1 : ℕ) : ℝ) * flowValue F_i ≤ (m : ℝ) * flowValue F_i :=
            mul_le_mul_of_nonneg_right hhm hFi_nnv
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        linarith
      let e₁ : FlowEdge V :=
        { u := e.u, v := x, color := e.color, hop := i,
          flow := F_i.map fun pw ↦ (pw.1.take (i + 1), pw.2) }
      let e₂ : FlowEdge V :=
        { u := x, v := e.v, color := e.color, hop := e.hop - i,
          flow := F_i.map fun pw ↦ (pw.1.drop i, pw.2) }
      refine ⟨[e₁, e₂], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [splitPot_cons, splitPot_nil, e₁, e₂]; omega
      · intro _; simp only [splitPot_cons, splitPot_nil, e₁, e₂]; omega
      · intro e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl <;> rfl
      · intro e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · refine ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self x _, hxu.symm, hcol,
            hi1, by dsimp only [e₁]; omega, isNonnegFlow_map_snd hFi_nn _,
            by rw [flowValue_map_snd]; exact hFi_val,
            respectsCap_map_of_le hFi_nn hFi_cap (fun pw hpw ↦ ?_), ?_, ?_, ?_⟩
          · have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
            have hdet := of_decide_eq_true (List.mem_filter.mp hpw).2
            obtain ⟨hh, hl, hnd, hlen, -, -⟩ := hwalk pw hpw_e
            have hp := path_take_drop_props hh hl hnd hlen hdet.1 hdet.2 hxu hxv
            exact pathEdgeCount_take_le hp.2.2.1
          · intro pw' hpw'
            obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hpw'
            have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
            have hdet := of_decide_eq_true (List.mem_filter.mp hpw).2
            obtain ⟨hh, hl, hnd, hlen, hadj, hmem⟩ := hwalk pw hpw_e
            have hp := path_take_drop_props hh hl hnd hlen hdet.1 hdet.2 hxu hxv
            refine ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
              fun ab hab ↦ hadj ab (by
                rw [pathEdges_eq_take_append_drop pw.1 i hp.2.2.1]
                exact List.mem_append_left _ hab),
              fun c hc ↦ ?_⟩
            by_cases hcu : c = e.u
            · exact Or.inl hcu
            · by_cases hcx : c = x
              · exact Or.inr (Or.inl hcx)
              · obtain ⟨hcw, hcv, _⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc hcu hcx
                rcases hmem c hcw with h | h | ⟨hcS, hcog⟩
                · exact (hcu h).elim
                · exact (hcv h).elim
                · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr
                    ⟨(Finset.mem_sdiff.mp hcS).1, fun h ↦ by
                      rcases Finset.mem_insert.mp h with rfl | h'
                      · exact hcx rfl
                      · exact (Finset.mem_sdiff.mp hcS).2 h'⟩, hcog⟩)
          · intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact hsupp1 e.u (Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp hc']; exact Or.inr hx_orig
          · intro c hc
            rcases hc with rfl | rfl
            · exact hsupp2 e.u (Or.inl rfl)
            · exact Or.inr (Or.inr hx_orig)
        · refine ⟨Finset.mem_insert_self x _, Finset.mem_insert_of_mem hvS, hxv, hcol,
            by dsimp only [e₂]; omega, by dsimp only [e₂]; omega, isNonnegFlow_map_snd hFi_nn _,
            by rw [flowValue_map_snd]; exact hFi_val,
            respectsCap_map_of_le hFi_nn hFi_cap (fun pw hpw ↦ ?_), ?_, ?_, ?_⟩
          · have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
            have hdet := of_decide_eq_true (List.mem_filter.mp hpw).2
            obtain ⟨hh, hl, hnd, hlen, -, -⟩ := hwalk pw hpw_e
            have hp := path_take_drop_props hh hl hnd hlen hdet.1 hdet.2 hxu hxv
            exact pathEdgeCount_drop_le hp.2.2.1
          · intro pw' hpw'
            obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hpw'
            have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
            have hdet := of_decide_eq_true (List.mem_filter.mp hpw).2
            obtain ⟨hh, hl, hnd, hlen, hadj, hmem⟩ := hwalk pw hpw_e
            have hp := path_take_drop_props hh hl hnd hlen hdet.1 hdet.2 hxu hxv
            refine ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1,
              fun ab hab ↦ hadj ab (by
                rw [pathEdges_eq_take_append_drop pw.1 i hp.2.2.1]
                exact List.mem_append_right _ hab),
              fun c hc ↦ ?_⟩
            by_cases hcx : c = x
            · exact Or.inl hcx
            · by_cases hcv : c = e.v
              · exact Or.inr (Or.inl hcv)
              · obtain ⟨hcw, hcu, _⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2 c hc hcx hcv
                rcases hmem c hcw with h | h | ⟨hcS, hcog⟩
                · exact (hcu h).elim
                · exact (hcv h).elim
                · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr
                    ⟨(Finset.mem_sdiff.mp hcS).1, fun h ↦ by
                      rcases Finset.mem_insert.mp h with rfl | h'
                      · exact hcx rfl
                      · exact (Finset.mem_sdiff.mp hcS).2 h'⟩, hcog⟩)
          · intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact Or.inr hx_orig
            · rw [Finset.mem_singleton.mp hc']
              exact hsupp1 e.v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · intro c hc
            rcases hc with rfl | rfl
            · exact Or.inr (Or.inr hx_orig)
            · exact hsupp2 e.v (Or.inr rfl)
      · have h1 : (colorGraph [e₁, e₂] e.color).Adj e.u x :=
          ⟨hxu.symm, e₁, List.mem_cons_self .., rfl, Or.inl ⟨rfl, rfl⟩⟩
        have h2 : (colorGraph [e₁, e₂] e.color).Adj x e.v :=
          ⟨hxv, e₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, Or.inl ⟨rfl, rfl⟩⟩
        exact h1.reachable.trans h2.reachable
    · push Not at hhv
      let F' := e.flow.filter fun pw ↦ !decide (x ∈ pw.1)
      have hF'_val : (θ / (m : ℝ)) * Wmin ≤ flowValue F' := by
        have hadd := walkLoad_add_filter_not e.flow x
        have h1 : (1 - θ) * flowValue e.flow ≤ flowValue F' := by linarith
        have h2 : (θ / (m : ℝ)) * Wmin ≤ (1 - θ) * Wmin :=
          mul_le_mul_of_nonneg_right hscale_le hWpos.le
        have h3 : (1 - θ) * Wmin ≤ (1 - θ) * flowValue e.flow :=
          mul_le_mul_of_nonneg_left hval (by linarith)
        linarith
      let e' : FlowEdge V :=
        { u := e.u, v := e.v, color := e.color, hop := e.hop, flow := F' }
      refine ⟨[e'], ?_, fun h ↦ by linarith, ?_, ?_, ?_⟩
      · simp [splitPot_cons, splitPot_nil, e']
      · intro e'' he''
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
        subst he''; rfl
      · intro e'' he''
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
        subst he''
        refine ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_of_mem hvS, huv, hcol,
          hhop1, hhopm, isNonnegFlow_filter hnn _, hF'_val, respectsCap_filter hnn hcap _,
          fun pw hpw ↦ ?_, hsupp1, hsupp2⟩
        have hpw_e : pw ∈ e.flow := (List.mem_filter.mp hpw).1
        have hnotx : x ∉ pw.1 := by
          have hb := (List.mem_filter.mp hpw).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
          exact hb
        obtain ⟨hh, hl, hnd, hlen, hadj, hmem⟩ := hwalk pw hpw_e
        refine ⟨hh, hl, hnd, hlen, hadj, fun c hc ↦ ?_⟩
        rcases hmem c hc with h | h | ⟨hcS, hcog⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hcS).1, fun h ↦ by
              rcases Finset.mem_insert.mp h with rfl | h'
              · exact hnotx hc
              · exact (Finset.mem_sdiff.mp hcS).2 h'⟩, hcog⟩)
      · exact (show (colorGraph [e'] e.color).Adj e.u e.v from
          ⟨huv, e', List.mem_cons_self .., rfl, Or.inl ⟨rfl, rfl⟩⟩).reachable
  -- Assemble the transformed list over all edges in `st.E`.
  let repl : FlowEdge V → List (FlowEdge V) := fun e ↦
    if he : e ∈ st.E then (htrans e he).choose else []
  have hrepl_spec : ∀ e (he : e ∈ st.E),
      splitPot (repl e) ≤ e.hop - 1 ∧
      (θ * flowValue e.flow < walkLoad e.flow x → splitPot (repl e) < e.hop - 1) ∧
      (∀ e' ∈ repl e, e'.color = e.color) ∧
      (∀ e' ∈ repl e,
        e'.u ∈ S' ∧ e'.v ∈ S' ∧ e'.u ≠ e'.v ∧
        e'.color < P.length - 1 ∧
        1 ≤ e'.hop ∧ e'.hop ≤ m ∧
        IsNonnegFlow e'.flow ∧
        (θ / (m : ℝ)) * Wmin ≤ flowValue e'.flow ∧
        RespectsCap (clusterCap H) e'.flow ∧
        (∀ pw ∈ e'.flow,
          pw.1.head? = some e'.u ∧ pw.1.getLast? = some e'.v ∧ pw.1.Nodup ∧
          pw.1.length - 1 ≤ e'.hop ∧
          (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
          (∀ c ∈ pw.1, c = e'.u ∨ c = e'.v ∨ (c ∈ π \ S' ∧ c ∈ origSupp e'.color))) ∧
        (∀ c ∈ ({e'.u, e'.v} : Finset (Finset V)),
          c ∈ P.toFinset ∨ c ∈ origSupp e'.color) ∧
        (∀ c : Finset V, c = e'.u ∨ c = e'.v →
          c = P.getD e'.color ∅ ∨ c = P.getD (e'.color + 1) ∅ ∨ c ∈ origSupp e'.color)) ∧
      ((colorGraph (repl e) e.color).Reachable e.u e.v) := by
    intro e he
    dsimp only [repl]
    simp only [he, ↓reduceDIte]
    exact (htrans e he).choose_spec
  let E' : List (FlowEdge V) := st.E.flatMap repl
  have hpot_lt : splitPot E' < splitPot st.E := by
    have haux : ∀ L : List (FlowEdge V),
        (∀ e ∈ L, e ∈ st.E) →
        splitPot (L.flatMap repl) ≤ splitPot L ∧
        (e₀ ∈ L → splitPot (L.flatMap repl) < splitPot L) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨le_rfl, fun h ↦ by cases h⟩
      | cons hd tl ih =>
          intro hsub
          have hhd := hrepl_spec hd (hsub hd (List.mem_cons_self ..))
          have htl := ih (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
          rw [List.flatMap_cons, splitPot_append, splitPot_cons]
          refine ⟨Nat.add_le_add hhd.1 htl.1, fun hmem ↦ ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem_tl
          · exact Nat.add_lt_add_of_lt_of_le (hhd.2.1 hxe₀) htl.1
          · exact Nat.add_lt_add_of_le_of_lt hhd.1 (htl.2 hmem_tl)
    exact (haux st.E (fun _ h ↦ h)).2 he₀E
  have hreach_step : ∀ j < P.length - 1,
      (colorGraph E' j).Reachable (P.getD j ∅) (P.getD (j + 1) ∅) := by
    intro j hj
    obtain ⟨w⟩ := st.color_reach j hj
    have hlift : ∀ {a b : Finset V}, (colorGraph st.E j).Walk a b →
        (colorGraph E' j).Reachable a b := by
      intro a b p
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hadj _ ih =>
          obtain ⟨-, e, heE, hcol, hor⟩ := hadj
          have hsub_g : colorGraph (repl e) j ≤ colorGraph E' j := by
            intro x₁ y₁ ⟨hne, e', he', hc', hor'⟩
            exact ⟨hne, e', List.mem_flatMap.mpr ⟨e, heE, he'⟩, hc', hor'⟩
          have hr_uv : (colorGraph E' j).Reachable e.u e.v := by
            obtain ⟨q⟩ := (hrepl_spec e heE).2.2.2.2
            rw [hcol] at q
            exact ⟨q.map (Hom.ofLE hsub_g)⟩
          have hr_ab : (colorGraph E' j).Reachable a b := by
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hr_uv
            · exact hr_uv.symm
          exact hr_ab.trans ih
    exact hlift w
  refine ⟨⟨S', E', hS'_sub, fun c hc ↦ Finset.mem_insert_of_mem (st.P_sub c hc), ?_, hreach_step⟩,
    hpot_lt⟩
  intro e' he'
  obtain ⟨e, heE, he'r⟩ := List.mem_flatMap.mp he'
  exact (hrepl_spec e heE).2.2.2.1 e' he'r

/-- Termination of the heavy-cluster splitting loop: from any initial `SplitState` with potential
`Φ₀ = splitPot st₀.E`, reaches a terminal `SplitState` with zero heavy internal clusters and minimum
flow `(θ / m) ^ Φ₀ * W₀`. -/
theorem exists_light_splitState {π : Finset (Finset V)} {P : List (Finset V)}
    {origSupp : ℕ → Finset (Finset V)} {m : ℕ} {W₀ θ : ℝ}
    (hm : 1 ≤ m) (hWpos : 0 < W₀) (hθpos : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (st₀ : SplitState H π P origSupp m W₀) :
    ∃ st : SplitState H π P origSupp m ((θ / (m : ℝ)) ^ (splitPot st₀.E) * W₀),
      ∀ e ∈ st.E, ∀ x ∈ π \ st.S, walkLoad e.flow x ≤ θ * flowValue e.flow := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hfac_pos : 0 < θ / (m : ℝ) := div_pos hθpos hm_pos
  have hfac_le1 : θ / (m : ℝ) ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact (div_le_self hθpos.le hm1).trans (by linarith)
  let hmono : ∀ {W₁ W₂ : ℝ}, W₁ ≤ W₂ →
      SplitState H π P origSupp m W₂ → SplitState H π P origSupp m W₁ := by
    intro W₁ W₂ hle st
    refine ⟨st.S, st.E, st.S_sub, st.P_sub, fun e he ↦ ?_, st.color_reach⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hval, h9, h10, h11, h12⟩ := st.edge_inv e he
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hle.trans hval, h9, h10, h11, h12⟩
  have haux : ∀ k : ℕ, ∀ (W : ℝ) (st : SplitState H π P origSupp m W),
      0 < W → splitPot st.E ≤ k →
      ∃ st' : SplitState H π P origSupp m ((θ / (m : ℝ)) ^ k * W),
        ∀ e ∈ st'.E, ∀ x ∈ π \ st'.S, walkLoad e.flow x ≤ θ * flowValue e.flow := by
    intro k
    induction k with
    | zero =>
        intro W st hW hpot0
        have hzero : ∀ e ∈ st.E, e.hop = 1 := by
          intro e he
          have h1 : e.hop - 1 ≤ splitPot st.E := by
            have hmem : e.hop - 1 ∈ st.E.map fun e' ↦ e'.hop - 1 := List.mem_map_of_mem he
            exact List.le_sum_of_mem hmem
          have hge1 := (st.edge_inv e he).2.2.2.2.1
          omega
        refine ⟨hmono (by simp) st, fun e he x hxS ↦ ?_⟩
        have h0 : walkLoad e.flow x = 0 := by
          rw [walkLoad_eq_sum_fin]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hx
          · exfalso
            obtain ⟨huS, hvS, -, -, -, -, -, -, -, hwalk, -, -⟩ := st.edge_inv e he
            obtain ⟨hh, hl, hnd, hlen, -, -⟩ := hwalk (e.flow[j]) (List.getElem_mem j.2)
            have hxnotS : x ∉ st.S := (Finset.mem_sdiff.mp hxS).2
            have hp := path_take_drop_props hh hl hnd hlen hx rfl
              (fun h ↦ hxnotS (h ▸ huS)) (fun h ↦ hxnotS (h ▸ hvS))
            have h1 := hzero e he
            omega
          · rfl
        have hnn := (st.edge_inv e he).2.2.2.2.2.2.1
        rw [h0]
        exact mul_nonneg hθpos.le (flowValue_nonneg hnn)
    | succ k ih =>
        intro W st hW hpot
        by_cases hheavy : ∃ e ∈ st.E, ∃ x ∈ π \ st.S, θ * flowValue e.flow < walkLoad e.flow x
        · obtain ⟨st₁, hlt⟩ := st.exists_splitStep hm hW hθpos hθhalf hheavy
          have hW₁ : 0 < (θ / (m : ℝ)) * W := mul_pos hfac_pos hW
          obtain ⟨st', hlight⟩ := ih ((θ / (m : ℝ)) * W) st₁ hW₁ (by omega)
          refine ⟨hmono ?_ st', hlight⟩
          rw [pow_succ, mul_assoc]
        · push Not at hheavy
          refine ⟨hmono ?_ st, hheavy⟩
          have hpow_le : (θ / (m : ℝ)) ^ (k + 1) ≤ 1 := pow_le_one₀ hfac_pos.le hfac_le1
          nlinarith
  exact haux (splitPot st₀.E) W₀ st₀ hWpos le_rfl

end SplitLoop

end GridSplit

end Papers.arxiv_2407_07051.ExcludedGrid
