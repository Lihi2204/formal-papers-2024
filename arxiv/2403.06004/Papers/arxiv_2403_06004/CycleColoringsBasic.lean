module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.IntroResults
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import Mathlib.Data.Fin.VecNotation

/-!
# Cycle Graph Helpers, Figure 3, and Case 1 (`3 ≤ n ≤ 7`)

Formalizes the foundational symmetry, $2$-regularity, connectivity, cycle-distance, and
finite-check lemmas on `cycleGraph n`, together with Figure 3 (`fig3`) and Theorem `thm1` Case 1
(`3 ≤ n ≤ 7`) of Bustan, Salman, and Putri (`arXiv:2403.06004v1`, `advance.tex:110-140`).
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-! ### 1. Symmetry, Regularity, Connectivity, and Distances on Cycle Graphs -/

/-- Every cycle graph `cycleGraph n` is vertex-transitive via right translations on `Fin n`. -/
theorem cycleGraph_isVertexTransitive (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  intro u v
  rcases n with _ | n
  · exact u.elim0
  · refine ⟨{ toEquiv := Equiv.addRight (v - u), map_rel_iff' := ?_ }, ?_⟩
    · intro a b
      simp [cycleGraph_adj']
    · simp

private lemma add_one_ne_sub_one_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v + 1 ≠ v - 1 := by
  intro h
  have h2 : v + (1 + 1) = v + 0 := by
    calc v + (1 + 1) = (v + 1) + 1 := (add_assoc v 1 1).symm
      _ = (v - 1) + 1 := by rw [h]
      _ = v := sub_add_cancel v 1
      _ = v + 0 := (add_zero v).symm
  have h20 : (1 + 1 : Fin n) = 0 := add_left_cancel h2
  have hv := congrArg Fin.val h20
  have h1val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  rw [Fin.val_add, Fin.val_zero, h1val, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Every cycle graph `cycleGraph n` of order `n ≥ 3` is `2`-regular. -/
theorem cycleGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  have : NeZero n := ⟨by omega⟩
  intro v
  have hns : (cycleGraph n).neighborFinset v = {v + 1, v - 1} := by
    ext u
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | hvu
      · exact Or.inl rfl
      · exact Or.inr (eq_sub_of_add_eq hvu.symm)
    · rcases h with rfl | rfl
      · exact TauCeti.cycleGraph_adj_add_one hn v
      · have h1 := TauCeti.cycleGraph_adj_add_one hn (v - 1)
        rw [sub_add_cancel] at h1
        exact h1.symm
  rw [← card_neighborFinset_eq_degree, hns, Finset.card_pair (add_one_ne_sub_one_cycle hn v)]

/-- Every cycle graph `cycleGraph n` of order `n ≥ 3` is connected. -/
theorem cycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Every cycle graph `cycleGraph n` of order `n ≥ 3` contains a cycle and is not acyclic. -/
theorem cycleGraph_not_isAcyclic {n : ℕ} (hn : 3 ≤ n) : ¬ (cycleGraph n).IsAcyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun h ↦ h (cycleGraph.cycle m) cycleGraph.isCycle_cycle

/-- Lower bound `3 ≤ rvcl(cycleGraph n)` for every `n ≥ 3` (`lemamemuatliangkaran`). -/
theorem three_le_rvcl_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ (cycleGraph n).locatingRainbowConnectionNumber :=
  lemamemuatliangkaran (cycleGraph_connected hn) (cycleGraph_not_isAcyclic hn)

/-- Extended distance on `cycleGraph n` (`n ≥ 3`). -/
theorem cycleGraph_edist_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).edist u v = ↑(min (v - u).val (u - v).val) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · refine le_antisymm ?_ ?_
    · have hEnd1 : u + Fin.ofNat n (v - u).val = v := by
        have h1 : Fin.ofNat n (v - u).val = v - u := by ext; simp
        rw [h1, add_sub_cancel]
      have h1 : (cycleGraph n).edist u v ≤ (v - u).val := by
        simpa [Walk.length_copy, length_walkCycleForward] using
          edist_le ((walkCycleForward n hn u (v - u).val).copy rfl hEnd1)
      have hEnd2 : u - Fin.ofNat n (u - v).val = v := by
        have h2 : Fin.ofNat n (u - v).val = u - v := by ext; simp
        rw [h2, sub_sub_cancel]
      have h2 : (cycleGraph n).edist u v ≤ (u - v).val := by
        simpa [Walk.length_copy, length_walkCycleBackward] using
          edist_le ((walkCycleBackward n hn u (u - v).val).copy rfl hEnd2)
      exact le_min h1 h2
    · refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
      have hlen : w.bypass.length ≤ w.length := w.length_bypass_le_length
      rcases cycleGraph_path_dichotomy hn huv w.bypass_isPath with ⟨hfwd, _⟩ | ⟨hbwd, _⟩
      · exact (min_le_left _ _).trans (by omega)
      · exact (min_le_right _ _).trans (by omega)

/-- Finite `ℕ`-valued distance on `cycleGraph n` (`n ≥ 3`). -/
theorem cycleGraph_dist_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = min (v - u).val (u - v).val := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [(cycleGraph_connected hn u v).coe_dist_eq_edist, cycleGraph_edist_eq hn u v]

private lemma isRainbowVertex_of_list_nodup' {V α : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} {c : V → α} (h : (p.internalVertices.map c).Nodup) :
    p.IsRainbowVertex c :=
  (Walk.isRainbowVertex_iff).mpr h

private lemma foldr_min_le {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ) :
    l.foldr (fun x acc ↦ min (f x) acc) b ≤ b ∧
      ∀ x ∈ l, l.foldr (fun x acc ↦ min (f x) acc) b ≤ f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨(min_le_right _ _).trans ih.1, ?_⟩
    rintro x (rfl | hx)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 x hx)

private lemma eq_or_exists_mem_of_foldr_min {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ) :
    l.foldr (fun x acc ↦ min (f x) acc) b = b ∨
      ∃ x ∈ l, l.foldr (fun x acc ↦ min (f x) acc) b = f x := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases le_total (f a) (t.foldr (fun x acc ↦ min (f x) acc) b) with hle | hge
    · rw [min_eq_left hle]
      exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
    · rw [min_eq_right hge]
      rcases ih with h | ⟨x, hx, hfx⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Computable cyclic color-class distance on `Fin n` (returning `n` when the color class is
empty). -/
@[expose] def finCycleColorDist (n k : ℕ) (c : Fin n → Fin k) (u : Fin n) (a : Fin k) : ℕ :=
  ((List.finRange n).filter (fun w ↦ c w == a)).foldr
    (fun w acc ↦ min (min (w - u).val (u - w).val) acc) n

/-- Definitional expansion of `finCycleColorDist`. -/
theorem finCycleColorDist_def :
    finCycleColorDist = fun n k (c : Fin n → Fin k) u a ↦
      ((List.finRange n).filter (fun w ↦ c w == a)).foldr
        (fun w acc ↦ min (min (w - u).val (u - w).val) acc) n := by
  unfold finCycleColorDist
  rfl

/-- Pointwise evaluation of `finCycleColorDist`. -/
@[simp]
theorem finCycleColorDist_apply (n k : ℕ) (c : Fin n → Fin k) (u : Fin n) (a : Fin k) :
    finCycleColorDist n k c u a =
      ((List.finRange n).filter (fun w ↦ c w == a)).foldr
        (fun w acc ↦ min (min (w - u).val (u - w).val) acc) n := by
  rw [finCycleColorDist_def]

private lemma finCycleColorDist_le (n k : ℕ) (c : Fin n → Fin k) (u : Fin n) (a : Fin k) :
    finCycleColorDist n k c u a ≤ n := by
  rw [finCycleColorDist_apply]
  exact (foldr_min_le _ _ n).1

/-- Correspondence between `(cycleGraph n).colorClassEDist c u a` and `finCycleColorDist`. -/
theorem colorClassEDist_cycleGraph_eq_finCycleColorDist {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : Fin n → Fin k) (u : Fin n) (a : Fin k) :
    (cycleGraph n).colorClassEDist c u a =
      if finCycleColorDist n k c u a = n then ⊤ else ↑(finCycleColorDist n k c u a) := by
  let l := (List.finRange n).filter (fun w ↦ c w == a)
  let f : Fin n → ℕ := fun w ↦ min (w - u).val (u - w).val
  have hfl : ∀ w : Fin n, f w < n := fun w ↦ (min_le_left _ _).trans_lt (w - u).isLt
  have hmem_iff : ∀ w : Fin n, w ∈ l ↔ c w = a := by
    intro w
    simp [l, List.mem_finRange]
  by_cases hemp : l = []
  · have hnone : ∀ w : Fin n, c w ≠ a := fun w hw ↦ by
      have hm := (hmem_iff w).mpr hw
      rw [hemp] at hm
      exact List.not_mem_nil hm
    have hfold : finCycleColorDist n k c u a = n := by
      simp [finCycleColorDist_apply,
        show (List.finRange n).filter (fun w ↦ c w == a) = [] from hemp]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hfold h]
    exact colorClassEDist_eq_top_of_empty (Set.eq_empty_iff_forall_notMem.mpr hnone)
  · obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil l hemp
    have hlt_n : finCycleColorDist n k c u a < n := by
      rw [finCycleColorDist_apply]
      exact lt_of_le_of_lt ((foldr_min_le l f n).2 w₀ hw₀) (hfl w₀)
    have hne_n : finCycleColorDist n k c u a ≠ n := hlt_n.ne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_n]
    refine le_antisymm ?_ ?_
    · rcases eq_or_exists_mem_of_foldr_min l f n with h | ⟨w, hw, hfw⟩
      · change finCycleColorDist n k c u a = n at h
        exact absurd h hne_n
      · have hcw : c w = a := (hmem_iff w).mp hw
        change finCycleColorDist n k c u a = f w at hfw
        rw [hfw]
        exact (colorClassEDist_le_edist hcw).trans_eq (cycleGraph_edist_eq hn u w)
    · rw [colorClassEDist_def]
      refine le_sInf ?_
      rintro _ ⟨w, hcw, rfl⟩
      rw [cycleGraph_edist_eq hn u w, Nat.cast_le, finCycleColorDist_apply]
      exact (foldr_min_le l f n).2 w ((hmem_iff w).mpr hcw)

private lemma arc_nodup_of_mem_internalVertices {n : ℕ} [NeZero n] {α : Type*}
    {c : Fin n → α} {u v a b : Fin n} {p : (cycleGraph n).Walk u v}
    (hrb : p.IsRainbowVertex c)
    (hmem : ∀ t : ℕ, 0 < t → t < (b - a).val → a + Fin.ofNat n t ∈ p.internalVertices) :
    ((List.range ((b - a).val - 1)).map fun t ↦ c (a + Fin.ofNat n (t + 1))).Nodup := by
  have hnd := (Walk.isRainbowVertex_iff).mp hrb
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  rw [List.mem_range] at ht₁ ht₂
  by_contra hne
  have hv_ne : a + Fin.ofNat n (t₁ + 1) ≠ a + Fin.ofNat n (t₂ + 1) := by
    intro h
    have hval := congrArg Fin.val (add_left_cancel h)
    have h1 : t₁ + 1 < n := by have := (b - a).isLt; omega
    have h2 : t₂ + 1 < n := by have := (b - a).isLt; omega
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact hne (by omega)
  have hm₁ := hmem (t₁ + 1) (by omega) (by omega)
  have hm₂ := hmem (t₂ + 1) (by omega) (by omega)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hm₁
  have hnd' := hnd
  rw [hl, List.map_append, List.map_cons, List.nodup_append] at hnd'
  have hm₂' : a + Fin.ofNat n (t₂ + 1) ∈ l₁ ++ (a + Fin.ofNat n (t₁ + 1)) :: l₂ := hl ▸ hm₂
  rw [List.mem_append, List.mem_cons] at hm₂'
  rcases hm₂' with h1 | h1 | h2
  · have m1 : c (a + Fin.ofNat n (t₂ + 1)) ∈ l₁.map c := List.mem_map_of_mem h1
    rw [← heq] at m1
    exact hnd'.2.2 _ m1 _ List.mem_cons_self rfl
  · exact hv_ne h1.symm
  · have m2 : c (a + Fin.ofNat n (t₂ + 1)) ∈ l₂.map c := List.mem_map_of_mem h2
    rw [← heq] at m2
    exact (List.nodup_cons.mp hnd'.2.1).1 m2

/-- Under any rainbow-vertex coloring of `cycleGraph n`, one of the two cyclic arcs between `u ≠ v`
has pairwise distinct internal colors. -/
theorem cycleGraph_arc_nodup_of_isRainbowVertexColoring {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {α : Type*} {c : Fin n → α} (hc : (cycleGraph n).IsRainbowVertexColoring c) {u v : Fin n}
    (huv : u ≠ v) :
    ((List.range ((v - u).val - 1)).map fun t ↦ c (u + Fin.ofNat n (t + 1))).Nodup ∨
    ((List.range ((u - v).val - 1)).map fun t ↦ c (v + Fin.ofNat n (t + 1))).Nodup := by
  obtain ⟨p, hp, hrb⟩ := (isRainbowVertexColoring_iff.mp hc) huv
  rcases cycleGraph_path_dichotomy hn huv hp with ⟨_, hmem⟩ | ⟨_, hmem⟩
  · exact Or.inl (arc_nodup_of_mem_internalVertices hrb hmem)
  · exact Or.inr (arc_nodup_of_mem_internalVertices hrb hmem)

/-- When the backward arc exceeds `k + 1` steps under a `Fin k` rainbow-vertex coloring, the
forward arc has pairwise distinct internal colors. -/
theorem cycleGraph_forward_arc_nodup_of_lt {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : Fin n → Fin k} (hc : (cycleGraph n).IsRainbowVertexColoring c) {u v : Fin n}
    (huv : u ≠ v) (hbwd : k + 1 < (u - v).val) :
    ((List.range ((v - u).val - 1)).map fun t ↦ c (u + Fin.ofNat n (t + 1))).Nodup := by
  obtain ⟨p, hp, hrb⟩ := (isRainbowVertexColoring_iff.mp hc) huv
  have hlen : p.length ≤ k + 1 := by simpa using hrb.length_le_card_add_one
  rcases cycleGraph_path_dichotomy hn huv hp with ⟨_, hmem⟩ | ⟨hlen_bwd, _⟩
  · exact arc_nodup_of_mem_internalVertices hrb hmem
  · omega

/-- Decidable finite check characterizing `(cycleGraph n).IsLocatingRainbowColoring c`. -/
theorem isLocatingRainbowColoring_cycleGraph_iff_check {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : Fin n → Fin k) :
    (cycleGraph n).IsLocatingRainbowColoring c ↔
      (∀ u v : Fin n, u < v →
        ((List.range ((v - u).val - 1)).map fun t ↦ c (u + Fin.ofNat n (t + 1))).Nodup ∨
        ((List.range ((u - v).val - 1)).map fun t ↦ c (v + Fin.ofNat n (t + 1))).Nodup) ∧
      (∀ u v : Fin n, u < v →
        ∃ a : Fin k, finCycleColorDist n k c u a ≠ finCycleColorDist n k c v a) := by
  constructor
  · intro hc
    refine ⟨fun u v huv ↦ cycleGraph_arc_nodup_of_isRainbowVertexColoring hn
        hc.isRainbowVertexColoring huv.ne, fun u v huv ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hc.exists_colorClassEDist_ne huv.ne
      refine ⟨a, fun heq ↦ ha ?_⟩
      rw [colorClassEDist_cycleGraph_eq_finCycleColorDist hn c u a,
        colorClassEDist_cycleGraph_eq_finCycleColorDist hn c v a, heq]
  · rintro ⟨harc, hdist⟩
    refine isLocatingRainbowColoring_iff.mpr
      ⟨isRainbowVertexColoring_iff.mpr fun u v huv ↦ ?_, fun u v hcode ↦ ?_⟩
    · have hpair : ∀ {a b : Fin n}, a < b →
          ∃ p : (cycleGraph n).Walk a b, p.IsPath ∧ p.IsRainbowVertex c := by
        intro a b hab
        rcases harc a b hab with hfwd | hbwd
        · have hEnd : a + Fin.ofNat n (b - a).val = b := by
            have h1 : Fin.ofNat n (b - a).val = b - a := by ext; simp
            rw [h1, add_sub_cancel]
          refine ⟨(walkCycleForward n hn a (b - a).val).copy rfl hEnd, ?_, ?_⟩
          · rw [Walk.isPath_copy]
            exact isPath_walkCycleForward n hn a (b - a).isLt
          · rw [Walk.isRainbowVertex_copy]
            refine isRainbowVertex_of_list_nodup' ?_
            rw [internalVertices_walkCycleForward, List.map_map]
            exact hfwd
        · have hEnd : b + Fin.ofNat n (a - b).val = a := by
            have h1 : Fin.ofNat n (a - b).val = a - b := by ext; simp
            rw [h1, add_sub_cancel]
          let q : (cycleGraph n).Walk b a :=
            (walkCycleForward n hn b (a - b).val).copy rfl hEnd
          refine ⟨q.reverse, ?_, ?_⟩
          · rw [Walk.isPath_reverse_iff]
            dsimp [q]
            rw [Walk.isPath_copy]
            exact isPath_walkCycleForward n hn b (a - b).isLt
          · rw [Walk.isRainbowVertex_reverse_iff]
            dsimp [q]
            rw [Walk.isRainbowVertex_copy]
            refine isRainbowVertex_of_list_nodup' ?_
            rw [internalVertices_walkCycleForward, List.map_map]
            exact hbwd
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hpair hlt
      · obtain ⟨p, hp, hrb⟩ := hpair hgt
        exact ⟨p.reverse, hp.reverse, hrb.reverse⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨a, ha⟩ := hdist u v hlt
        have heq := congrFun hcode a
        simp only [colorCode_apply, colorClassEDist_cycleGraph_eq_finCycleColorDist hn] at heq
        have hu_le := finCycleColorDist_le n k c u a
        have hv_le := finCycleColorDist_le n k c v a
        split_ifs at heq with h1 h2 h2
        · omega
        · exact absurd heq (by simp)
        · exact absurd heq.symm (by simp)
        · exact ha (Nat.cast_injective heq)
      · obtain ⟨a, ha⟩ := hdist v u hgt
        have heq := congrFun hcode a
        simp only [colorCode_apply, colorClassEDist_cycleGraph_eq_finCycleColorDist hn] at heq
        have hu_le := finCycleColorDist_le n k c u a
        have hv_le := finCycleColorDist_le n k c v a
        split_ifs at heq with h1 h2 h2
        · omega
        · exact absurd heq (by simp)
        · exact absurd heq.symm (by simp)
        · exact ha (Nat.cast_injective heq.symm)

/-! ### 2. Figure 3 (`C₃`–`C₇`) and Case 1 (`3 ≤ n ≤ 7`) -/

/-- Locating rainbow `3`-coloring of `C₃` from Figure 3(a). -/
def fig3_C3 : Fin 3 → Fin 3 := ![0, 1, 2]
/-- Definitional expansion of `fig3_C3`. -/
theorem fig3_C3_def : fig3_C3 = (![0, 1, 2] : Fin 3 → Fin 3) := by unfold fig3_C3; rfl
/-- Pointwise evaluation of `fig3_C3`. -/
@[simp] theorem fig3_C3_apply (i : Fin 3) : fig3_C3 i = (![0, 1, 2] : Fin 3 → Fin 3) i := by
  rw [fig3_C3_def]

/-- Locating rainbow `3`-coloring of `C₄` from Figure 3(b). -/
def fig3_C4 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
/-- Definitional expansion of `fig3_C4`. -/
theorem fig3_C4_def : fig3_C4 = (![0, 0, 1, 2] : Fin 4 → Fin 3) := by unfold fig3_C4; rfl
/-- Pointwise evaluation of `fig3_C4`. -/
@[simp] theorem fig3_C4_apply (i : Fin 4) : fig3_C4 i = (![0, 0, 1, 2] : Fin 4 → Fin 3) i := by
  rw [fig3_C4_def]

/-- Locating rainbow `3`-coloring of `C₅` from Figure 3(c). -/
def fig3_C5 : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
/-- Definitional expansion of `fig3_C5`. -/
theorem fig3_C5_def : fig3_C5 = (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) := by unfold fig3_C5; rfl
/-- Pointwise evaluation of `fig3_C5`. -/
@[simp] theorem fig3_C5_apply (i : Fin 5) :
    fig3_C5 i = (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) i := by
  rw [fig3_C5_def]

/-- Locating rainbow `3`-coloring of `C₆` from Figure 3(d). -/
def fig3_C6 : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
/-- Definitional expansion of `fig3_C6`. -/
theorem fig3_C6_def : fig3_C6 = (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) := by unfold fig3_C6; rfl
/-- Pointwise evaluation of `fig3_C6`. -/
@[simp] theorem fig3_C6_apply (i : Fin 6) :
    fig3_C6 i = (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) i := by
  rw [fig3_C6_def]

/-- Locating rainbow `3`-coloring of `C₇` from Figure 3(e). -/
def fig3_C7 : Fin 7 → Fin 3 := ![0, 1, 0, 1, 2, 0, 2]
/-- Definitional expansion of `fig3_C7`. -/
theorem fig3_C7_def : fig3_C7 = (![0, 1, 0, 1, 2, 0, 2] : Fin 7 → Fin 3) := by unfold fig3_C7; rfl
/-- Pointwise evaluation of `fig3_C7`. -/
@[simp] theorem fig3_C7_apply (i : Fin 7) :
    fig3_C7 i = (![0, 1, 0, 1, 2, 0, 2] : Fin 7 → Fin 3) i := by
  rw [fig3_C7_def]

/-- **Figure 3** (`advance.tex:134-139`, `\label{fig3}`, `Figure/c3c4c5c6c7.png`):
explicit locating rainbow `3`-colorings for `C₃`, `C₄`, `C₅`, `C₆`, and `C₇`. -/
theorem fig3 :
    (cycleGraph 3).IsLocatingRainbowColoring fig3_C3 ∧
      (cycleGraph 4).IsLocatingRainbowColoring fig3_C4 ∧
      (cycleGraph 5).IsLocatingRainbowColoring fig3_C5 ∧
      (cycleGraph 6).IsLocatingRainbowColoring fig3_C6 ∧
      (cycleGraph 7).IsLocatingRainbowColoring fig3_C7 :=
  ⟨(isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide)⟩

/-- **Case 1 (`n ∈ [3, 7]`)**: `(cycleGraph n).locatingRainbowConnectionNumber = 3`. -/
theorem thm1_case1 {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    (cycleGraph n).locatingRainbowConnectionNumber = 3 := by
  have hcol : (cycleGraph n).IsKLocatingRainbowColored 3 := by
    have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact fig3.1.isKLocatingRainbowColored
    · exact fig3.2.1.isKLocatingRainbowColored
    · exact fig3.2.2.1.isKLocatingRainbowColored
    · exact fig3.2.2.2.1.isKLocatingRainbowColored
    · exact fig3.2.2.2.2.isKLocatingRainbowColored
  exact le_antisymm hcol.locatingRainbowConnectionNumber_le (three_le_rvcl_cycleGraph hn3)

end Papers.arxiv_2403_06004
