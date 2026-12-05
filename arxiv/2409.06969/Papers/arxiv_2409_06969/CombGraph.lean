module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.SingleSoliton
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Chain-and-Comb Soliton Graphs for Theorem 1

This module constructs the family of soliton graphs `G_g` (`g ≥ 1`) used in Theorem 1 of
Bordihn and Schulz, *Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`,
`main.tex:539-581`): the 5-vertex path graph `G_1` and the chain-and-comb graphs `G_{m+2}` for
`m : ℕ`, together with the `m + 2` simple alternating paths `combPath m k` and their distinct
resulting soliton graphs `combResultGraph m k`.

## Main definitions

* `pathGraph5`: The 5-vertex soliton graph `G_1` (`1 - n_1 = n_2 - v_1 = 2`).
* `CombVertex`, `combWeight`, `combGraph`: The chain-and-comb soliton graph `G_{m+2}`.
* `combPath`, `combResultGraph`: The `m + 2` simple alternating paths from `ext1` to `ext2` and
  the resulting weighted graphs.

## Main results

* `pathGraph5_isSolitonGraph` and `degreeOfNondeterminism_one`: Case `g = 1` of Theorem 1.
* `combGraph_isSolitonGraph`: `combGraph m` is a soliton graph.
* `combResultGraph_spec` and `combResultGraph_injective`: The `m + 2` resulting graphs belong to
  `result (combGraph m) (Burst.single (.ext1, .ext2))` and are pairwise distinct.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Case `g = 1`: The 5-Vertex Path Soliton Graph `G_1` (`main.tex:550-554`) -/

/-- Edge weight function for `G_1` on `Fin 5`: `0 - 1 = 2 - 3 = 4`. -/
public def path5Weight (u v : Fin 5) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 1
  | 1, 2 | 2, 1 => 2
  | 2, 3 | 3, 2 => 1
  | 3, 4 | 4, 3 => 2
  | _, _ => 0

/-- The soliton graph `G_1` (`1 - n_1 = n_2 - v_1 = 2`, Figure `connected:G`,
`main.tex:550-554`). -/
public def pathGraph5 : WeightedGraph (Fin 5) where
  graph := {
    Adj := fun u v ↦ 0 < path5Weight u v
    symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path5Weight]⟩
    loopless := ⟨fun u h ↦ by fin_cases u <;> simp [path5Weight] at h⟩
  }
  weight := path5Weight
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_iff _ _ := Iff.rfl

private local instance instDecidableRelPath5Adj : DecidableRel pathGraph5.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < path5Weight u v))

/-- `pathGraph5` is a soliton graph. -/
public theorem pathGraph5_isSolitonGraph : pathGraph5.IsSolitonGraph := by
  have hdeg : ∀ n : Fin 5, pathGraph5.nodeDegree n =
      (Finset.univ.filter (fun v ↦ pathGraph5.graph.Adj n v)).card :=
    fun n ↦ pathGraph5.nodeDegree_eq_card_filter n
  have hwt : ∀ n : Fin 5, pathGraph5.nodeWeight n = ∑ v : Fin 5, path5Weight n v :=
    fun n ↦ pathGraph5.nodeWeight_eq_sum n
  have hdeg_val : ∀ n : Fin 5, (Finset.univ.filter (fun v ↦ pathGraph5.graph.Adj n v)).card =
      if n = 0 ∨ n = 4 then 1 else 2 := by decide
  have hwt_val : ∀ n : Fin 5, (∑ v : Fin 5, path5Weight n v) =
      if n = 0 then 1 else if n = 4 then 2 else 3 := by decide
  refine {
    finite_nodes := inferInstance
    nonempty_nodes := ⟨0⟩
    degree_bounds := fun n ↦ by
      rw [hdeg, hdeg_val]
      split_ifs <;> omega
    exterior_weight := fun n hex ↦ by
      rw [WeightedGraph.isExterior_iff, hdeg, hdeg_val] at hex
      rw [hwt, hwt_val]
      split_ifs at hex ⊢ <;> omega
    interior_weight := fun n hint ↦ by
      rw [WeightedGraph.isInterior_iff, hdeg, hdeg_val] at hint
      rw [hwt, hwt_val, hdeg, hdeg_val]
      split_ifs at hint ⊢ <;> omega
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        refine ⟨0, ?_, by rw [WeightedGraph.isExterior_iff, hdeg, hdeg_val]; simp⟩
        rw [SimpleGraph.ConnectedComponent.eq]
        have h01 : pathGraph5.graph.Adj 0 1 := by decide
        have h12 : pathGraph5.graph.Adj 1 2 := by decide
        have h23 : pathGraph5.graph.Adj 2 3 := by decide
        have h34 : pathGraph5.graph.Adj 3 4 := by decide
        fin_cases u
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact (h01.reachable.trans h12.reachable).trans h23.reachable
        · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  }

/-- In any soliton graph with underlying graph `pathGraph5.graph`, every total legal trail for
`(0, 4)⊥` has a unique final graph. -/
public theorem pathGraph5_result_subsingleton {G : WeightedGraph (Fin 5)}
    (hG : G.IsSolitonGraph) (hgr : G.graph = pathGraph5.graph) :
    (result G (Burst.single ((0 : Fin 5), (4 : Fin 5)))).Subsingleton := by
  have hadj_iff : ∀ u v : Fin 5, G.graph.Adj u v ↔ 0 < path5Weight u v := by
    intro u v; rw [hgr]; rfl
  intro H₁ hH₁ H₂ hH₂
  rcases (mem_result_iff G H₁ _).mp hH₁ with ⟨C₁, htot₁, hne₁, hlast₁⟩
  rcases (mem_result_iff G H₂ _).mp hH₂ with ⟨C₂, htot₂, hne₂, hlast₂⟩
  have huniq_trail : ∀ C, IsTotalLegalConfigTrail G (Burst.single ((0 : Fin 5), (4 : Fin 5))) C →
      ∃ (hlen : C.length = 6),
        (C[0]'(by omega)).pos = (fun _ ↦ .node 0) ∧
        (C[1]'(by omega)).pos = (fun _ ↦ .node 1) ∧
        (C[2]'(by omega)).pos = (fun _ ↦ .node 2) ∧
        (C[3]'(by omega)).pos = (fun _ ↦ .node 3) ∧
        (C[4]'(by omega)).pos = (fun _ ↦ .node 4) ∧
        (C[5]'(by omega)).pos = (fun _ ↦ .wait 0) := by
    intro C htot
    obtain ⟨hlen3, v, hv, hlast_pos, hv0, hvl, _, hadj, hnoback, _⟩ :=
      singleTrail_extract hG htot
    have hfun : ∀ j (hj : j + 1 < C.length), (C[j]'(Nat.lt_of_succ_lt hj)).pos =
        (fun _ ↦ .node (v j hj)) := fun j hj ↦ by
      funext i; have : i = 0 := Fin.eq_zero i; subst this; exact hv j hj
    have hv1 : v 1 (by omega) = 1 := by
      have ha := (hadj_iff _ _).mp (hadj 0 (by omega))
      rw [hv0] at ha
      generalize v 1 (by omega) = x at ha
      fin_cases x <;> simp [path5Weight] at ha ⊢
    have hlen4 : 4 ≤ C.length := by
      by_contra hlt
      have hlen3' : C.length = 3 := by omega
      have h1 : v 1 (by omega) = 4 := by simpa [hlen3'] using hvl
      rw [hv1] at h1; cases h1
    have hv2 : v 2 (by omega) = 2 := by
      have ha := (hadj_iff _ _).mp (hadj 1 (by omega))
      have hnb := hnoback 0 (by omega)
      rw [hv1] at ha; rw [hv0] at hnb
      generalize v 2 (by omega) = x at ha hnb
      fin_cases x <;> simp [path5Weight] at ha hnb ⊢
    have hlen5 : 5 ≤ C.length := by
      by_contra hlt
      have hlen4' : C.length = 4 := by omega
      have h2 : v 2 (by omega) = 4 := by simpa [hlen4'] using hvl
      rw [hv2] at h2; cases h2
    have hv3 : v 3 (by omega) = 3 := by
      have ha := (hadj_iff _ _).mp (hadj 2 (by omega))
      have hnb := hnoback 1 (by omega)
      rw [hv2] at ha; rw [hv1] at hnb
      generalize v 3 (by omega) = x at ha hnb
      fin_cases x <;> simp [path5Weight] at ha hnb ⊢
    have hlen6 : 6 ≤ C.length := by
      by_contra hlt
      have hlen5' : C.length = 5 := by omega
      have h3 : v 3 (by omega) = 4 := by simpa [hlen5'] using hvl
      rw [hv3] at h3; cases h3
    have hv4 : v 4 (by omega) = 4 := by
      have ha := (hadj_iff _ _).mp (hadj 3 (by omega))
      have hnb := hnoback 2 (by omega)
      rw [hv3] at ha; rw [hv2] at hnb
      generalize v 4 (by omega) = x at ha hnb
      fin_cases x <;> simp [path5Weight] at ha hnb ⊢
    have hlen_eq : C.length = 6 := by
      by_contra hne
      have hlen7 : 7 ≤ C.length := by omega
      have ha := (hadj_iff _ _).mp (hadj 4 (by omega))
      have hnb := hnoback 3 (by omega)
      rw [hv4] at ha; rw [hv3] at hnb
      generalize v 5 (by omega) = x at ha hnb
      fin_cases x <;> simp [path5Weight] at ha hnb
    refine ⟨hlen_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfun 0 (by omega), hv0]
    · rw [hfun 1 (by omega), hv1]
    · rw [hfun 2 (by omega), hv2]
    · rw [hfun 3 (by omega), hv3]
    · rw [hfun 4 (by omega), hv4]
    · funext i; have : i = 0 := Fin.eq_zero i; subst this
      have hidx : C.length - 1 = 5 := by omega
      simpa [hidx] using hlast_pos
  obtain ⟨hl₁, hp₁0, hp₁1, hp₁2, hp₁3, hp₁4, hp₁5⟩ := huniq_trail C₁ htot₁
  obtain ⟨hl₂, hp₂0, hp₂1, hp₂2, hp₂3, hp₂4, hp₂5⟩ := huniq_trail C₂ htot₂
  have hC₁ := ((isTotalLegalConfigTrail_iff _ _ _).mp htot₁).1
  have hC₂ := ((isTotalLegalConfigTrail_iff _ _ _).mp htot₂).1
  have hpos_eq : ∀ j (hj₁ : j < C₁.length) (hj₂ : j < C₂.length),
      (C₁[j]'hj₁).pos = (C₂[j]'hj₂).pos := by
    intro j hj₁ hj₂
    rcases j with _ | _ | _ | _ | _ | _ | j
    · rw [hp₁0, hp₂0]
    · rw [hp₁1, hp₂1]
    · rw [hp₁2, hp₂2]
    · rw [hp₁3, hp₂3]
    · rw [hp₁4, hp₂4]
    · rw [hp₁5, hp₂5]
    · omega
  have hgr_eq : ∀ j (hj₁ : j < C₁.length) (hj₂ : j < C₂.length),
      (C₁[j]'hj₁).graph = (C₂[j]'hj₂).graph := by
    intro j
    induction j with
    | zero => intro hj₁ hj₂; rw [hC₁.init, hC₂.init]
    | succ j ih =>
      intro hj₁ hj₂
      have hprev := ih (by omega) (by omega)
      have hu₁ := hC₁.weightUpdate_step hj₁ (Nat.succ_pos j)
      have hu₂ := hC₂.weightUpdate_step hj₂ (Nat.succ_pos j)
      simp only [Nat.add_sub_cancel] at hu₁ hu₂
      rw [hprev, hpos_eq j (by omega) (by omega), hpos_eq (j + 1) hj₁ hj₂] at hu₁
      exact hu₁.unique hu₂
  rw [← hlast₁, ← hlast₂, List.getLast_eq_getElem, List.getLast_eq_getElem]
  have hidx1 : C₁.length - 1 = 5 := by omega
  have hidx2 : C₂.length - 1 = 5 := by omega
  have h5 := hgr_eq 5 (by omega) (by omega)
  simpa only [hidx1, hidx2] using h5

/-- Case `g = 1` of Theorem 1: `A_B(G_1)` has degree of non-determinism `1`. -/
public theorem degreeOfNondeterminism_one :
    ∃ (N : Type) (G : WeightedGraph N) (B : Set (Burst (N × N))),
      G.IsSolitonGraph ∧ IsBurstSetFor G B ∧ B.Finite ∧ B.Nonempty ∧
      degreeOfNondeterminism G B = 1 := by
  let b : Burst (Fin 5 × Fin 5) := Burst.single ((0 : Fin 5), (4 : Fin 5))
  let B : Set (Burst (Fin 5 × Fin 5)) := {b}
  have hG : pathGraph5.IsSolitonGraph := pathGraph5_isSolitonGraph
  have h0ext : pathGraph5.IsExterior 0 := by
    rw [WeightedGraph.isExterior_iff, pathGraph5.nodeDegree_eq_card_filter]; decide
  have h4ext : pathGraph5.IsExterior 4 := by
    rw [WeightedGraph.isExterior_iff, pathGraph5.nodeDegree_eq_card_filter]; decide
  have hB : IsBurstSetFor pathGraph5 B := by
    rw [isBurstSetFor_iff]
    rintro b' rfl
    rw [isBurstFor_iff]
    intro i
    rw [Burst.single_symbol]
    exact ⟨h0ext, h4ext⟩
  refine ⟨Fin 5, pathGraph5, B, hG, hB, Set.finite_singleton b, Set.singleton_nonempty b, ?_⟩
  rw [degreeOfNondeterminism_eq_iff hG hB le_rfl]
  refine ⟨fun G' hG' b' hb' ↦ ?_, fun g' hg' _ ↦ hg'⟩
  rw [Set.mem_singleton_iff] at hb'
  subst hb'
  have hsol' := isSolitonGraph_of_mem_states hG hB hG'
  have hgr' := graph_eq_of_mem_states hG hB hG'
  have hsub := pathGraph5_result_subsingleton hsol' hgr'
  rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩
  · rw [h, Set.ncard_empty]; omega
  · rw [h, Set.ncard_singleton]

/-! ### Case `g = m + 2 ≥ 2`: The Chain-and-Comb Soliton Graph `G_{m+2}` (`main.tex:539-575`) -/

/-- Vertex type for `G_{m+2}` (`g = m + 2 ≥ 2`): exterior nodes `1` and `2`, basic chain
`n_1, ..., n_{2m+4}` (0-indexed as `chain 0 .. chain (2*m+3)`), and comb spine
`v_1, ..., v_{2m+1}` (0-indexed as `spine 0 .. spine (2*m)`). -/
public inductive CombVertex (m : ℕ) where
  /-- Exterior entry node `1`. -/
  | ext1
  /-- Exterior exit node `2`. -/
  | ext2
  /-- Basic chain node `n_{i+1}` (`0 ≤ i < 2m + 4`). -/
  | chain (i : Fin (2 * m + 4))
  /-- Binary comb tree spine node `v_{j+1}` (`0 ≤ j < 2m + 1`). -/
  | spine (j : Fin (2 * m + 1))
  deriving DecidableEq

/-- `CombVertex m` is finite. -/
public instance instFintypeCombVertex (m : ℕ) : Fintype (CombVertex m) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin (2 * m + 4) ⊕ Fin (2 * m + 1))
    { toFun := fun
        | .inl () => .ext1
        | .inr (.inl ()) => .ext2
        | .inr (.inr (.inl i)) => .chain i
        | .inr (.inr (.inr j)) => .spine j
      invFun := fun
        | .ext1 => .inl ()
        | .ext2 => .inr (.inl ())
        | .chain i => .inr (.inr (.inl i))
        | .spine j => .inr (.inr (.inr j))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ | i | j <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Symmetric edge weight function for `G_{m+2}`. -/
public def combWeight (m : ℕ) : CombVertex m → CombVertex m → ℕ
  | .ext1, .chain i => if i.val = 0 then 1 else 0
  | .chain i, .ext1 => if i.val = 0 then 1 else 0
  | .ext2, .spine j => if j.val = 2 * m then 2 else 0
  | .spine j, .ext2 => if j.val = 2 * m then 2 else 0
  | .chain i, .chain i' =>
    if i.val + 1 = i'.val then (if i.val % 2 = 0 then 2 else 1)
    else if i'.val + 1 = i.val then (if i'.val % 2 = 0 then 2 else 1)
    else 0
  | .spine j, .spine j' =>
    if j.val + 1 = j'.val then (if j.val % 2 = 0 then 2 else 1)
    else if j'.val + 1 = j.val then (if j'.val % 2 = 0 then 2 else 1)
    else 0
  | .chain i, .spine j =>
    if (i.val = 1 ∧ j.val = 0) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 3) then 1 else 0
  | .spine j, .chain i =>
    if (i.val = 1 ∧ j.val = 0) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 3) then 1 else 0
  | _, _ => 0

/-- Symmetry of `combWeight`. -/
public theorem combWeight_symm (m : ℕ) (u v : CombVertex m) :
    combWeight m u v = combWeight m v u := by
  cases u <;> cases v <;> simp only [combWeight]
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Diagonal vanishing of `combWeight`. -/
public theorem combWeight_self (m : ℕ) (u : CombVertex m) : combWeight m u u = 0 := by
  cases u <;> simp [combWeight]

/-- The weighted graph `G_{m+2}` (`main.tex:539-575`). -/
public def combGraph (m : ℕ) : WeightedGraph (CombVertex m) where
  graph := {
    Adj := fun u v ↦ 0 < combWeight m u v
    symm := ⟨fun u v h ↦ by rwa [combWeight_symm]⟩
    loopless := ⟨fun u h ↦ by rw [combWeight_self] at h; omega⟩
  }
  weight := combWeight m
  weight_symm := combWeight_symm m
  weight_pos_iff _ _ := Iff.rfl

/-- `combGraph m` weight equals `combWeight m`. -/
public theorem combGraph_weight (m : ℕ) (u v : CombVertex m) :
    (combGraph m).weight u v = combWeight m u v := by
  rfl

/-- `combGraph m` adjacency is positive `combWeight m`. -/
public theorem combGraph_adj_iff (m : ℕ) (u v : CombVertex m) :
    (combGraph m).graph.Adj u v ↔ 0 < combWeight m u v := by
  rfl

private local instance instDecidableRelCombAdj (m : ℕ) : DecidableRel (combGraph m).graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < combWeight m u v))

/-- Explicit neighbor `Finset` of every vertex in `combGraph m`. -/
public def combNeighbors (m : ℕ) : CombVertex m → Finset (CombVertex m)
  | .ext1 => {.chain ⟨0, by omega⟩}
  | .ext2 => {.spine ⟨2 * m, by omega⟩}
  | .chain i =>
    if h0 : i.val = 0 then
      {.ext1, .chain ⟨1, by omega⟩}
    else if hlast : i.val = 2 * m + 3 then
      {.chain ⟨2 * m + 2, by omega⟩, .spine ⟨2 * m, by omega⟩}
    else if heven : i.val % 2 = 0 then
      {.chain ⟨i.val - 1, by omega⟩, .chain ⟨i.val + 1, by omega⟩}
    else if h1 : i.val = 1 then
      {.chain ⟨0, by omega⟩, .chain ⟨2, by omega⟩, .spine ⟨0, by omega⟩}
    else
      {.chain ⟨i.val - 1, by omega⟩, .chain ⟨i.val + 1, by omega⟩,
       .spine ⟨i.val - 3, by omega⟩}
  | .spine j =>
    if heven : j.val % 2 = 0 then
      let nxt : CombVertex m :=
        if hlast : j.val = 2 * m then .ext2 else .spine ⟨j.val + 1, by omega⟩
      if h0 : j.val = 0 then
        {.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩, nxt}
      else
        {.spine ⟨j.val - 1, by omega⟩, .chain ⟨j.val + 3, by omega⟩, nxt}
    else
      {.spine ⟨j.val - 1, by omega⟩, .spine ⟨j.val + 1, by omega⟩}

/-- Membership in `combNeighbors` characterizes adjacency in `combGraph m`. -/
public theorem mem_combNeighbors_iff (m : ℕ) (u v : CombVertex m) :
    v ∈ combNeighbors m u ↔ (combGraph m).graph.Adj u v := by
  rw [combGraph_adj_iff]
  cases u with
  | ext1 =>
    cases v <;> simp only [combNeighbors, combWeight, Finset.mem_singleton, CombVertex.chain.injEq,
      Fin.ext_iff, reduceCtorEq] <;> (try split_ifs) <;> constructor <;> intro h <;> trivial
  | ext2 =>
    cases v <;> simp only [combNeighbors, combWeight, Finset.mem_singleton, CombVertex.spine.injEq,
      Fin.ext_iff, reduceCtorEq] <;> (try split_ifs) <;> constructor <;> intro h <;> trivial
  | chain i =>
    cases v with
    | ext1 =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] <;>
        constructor <;> intro h <;> trivial
    | ext2 =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] <;>
        constructor <;> intro h <;> trivial
    | chain i' =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, CombVertex.chain.injEq, Fin.ext_iff,
          reduceCtorEq, or_false, false_or] <;>
        constructor <;> intro h <;> (first | trivial | omega)
    | spine j =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, CombVertex.spine.injEq, Fin.ext_iff,
          reduceCtorEq, or_false, false_or] <;>
        constructor <;> intro h <;> (first | trivial | omega)
  | spine j =>
    cases v with
    | ext1 =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] <;>
        constructor <;> intro h <;> trivial
    | ext2 =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, or_true] <;>
        constructor <;> intro h <;> (first | trivial | omega)
    | chain i =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, CombVertex.chain.injEq, Fin.ext_iff,
          reduceCtorEq, or_false, false_or] <;>
        constructor <;> intro h <;> (first | trivial | omega)
    | spine j' =>
      dsimp only [combNeighbors, combWeight]
      split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, CombVertex.spine.injEq, Fin.ext_iff,
          reduceCtorEq, or_false, false_or] <;>
        constructor <;> intro h <;> (first | trivial | omega)

private theorem combNeighbors_eq_filter (m : ℕ) (u : CombVertex m) :
    Finset.univ.filter (fun v ↦ (combGraph m).graph.Adj u v) = combNeighbors m u := by
  ext v
  simp [mem_combNeighbors_iff]

/-- Every vertex in `combGraph m` is reachable from `ext1`. -/
private theorem combGraph_connected (m : ℕ) : (combGraph m).graph.Connected := by
  have hchain : ∀ i : ℕ, (hi : i < 2 * m + 4) →
      (combGraph m).graph.Reachable .ext1 (.chain ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : (combGraph m).graph.Adj .ext1 (.chain ⟨0, hi⟩) := by
        rw [combGraph_adj_iff]; simp [combWeight]
      exact h0.reachable
    | succ i ih =>
      intro hi
      have hadj : (combGraph m).graph.Adj (.chain ⟨i, by omega⟩) (.chain ⟨i + 1, hi⟩) := by
        rw [combGraph_adj_iff]; simp only [combWeight, ite_true]; split_ifs <;> omega
      exact (ih (by omega)).trans hadj.reachable
  have hspine : ∀ j : ℕ, (hj : j < 2 * m + 1) →
      (combGraph m).graph.Reachable .ext1 (.spine ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hadj : (combGraph m).graph.Adj (.chain ⟨1, by omega⟩) (.spine ⟨0, hj⟩) := by
        rw [combGraph_adj_iff]; simp [combWeight]
      exact (hchain 1 (by omega)).trans hadj.reachable
    | succ j ih =>
      intro hj
      have hadj : (combGraph m).graph.Adj (.spine ⟨j, by omega⟩) (.spine ⟨j + 1, hj⟩) := by
        rw [combGraph_adj_iff]; simp only [combWeight, ite_true]; split_ifs <;> omega
      exact (ih (by omega)).trans hadj.reachable
  have hext2 : (combGraph m).graph.Reachable .ext1 .ext2 := by
    have hadj : (combGraph m).graph.Adj (.spine ⟨2 * m, by omega⟩) .ext2 := by
      rw [combGraph_adj_iff]; simp [combWeight]
    exact (hspine (2 * m) (by omega)).trans hadj.reachable
  have hreach : ∀ x : CombVertex m, (combGraph m).graph.Reachable .ext1 x := fun x ↦ by
    cases x with
    | ext1 => exact SimpleGraph.Reachable.refl _
    | ext2 => exact hext2
    | chain i => exact hchain i.val i.isLt
    | spine j => exact hspine j.val j.isLt
  have : Nonempty (CombVertex m) := ⟨.ext1⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Exact degree of every vertex in `combGraph m`. -/
public theorem combGraph_nodeDegree (m : ℕ) (u : CombVertex m) :
    (combGraph m).nodeDegree u = (combNeighbors m u).card := by
  rw [(combGraph m).nodeDegree_eq_card_filter, combNeighbors_eq_filter]

/-- `ext1` is exterior in `combGraph m`. -/
public theorem combGraph_isExterior_ext1 (m : ℕ) : (combGraph m).IsExterior .ext1 := by
  rw [WeightedGraph.isExterior_iff, combGraph_nodeDegree]; simp [combNeighbors]

/-- `ext2` is exterior in `combGraph m`. -/
public theorem combGraph_isExterior_ext2 (m : ℕ) : (combGraph m).IsExterior .ext2 := by
  rw [WeightedGraph.isExterior_iff, combGraph_nodeDegree]; simp [combNeighbors]

/-- Every chain vertex is interior in `combGraph m`. -/
public theorem combGraph_isInterior_chain (m : ℕ) (i : Fin (2 * m + 4)) :
    (combGraph m).IsInterior (.chain i) := by
  rw [WeightedGraph.isInterior_iff, combGraph_nodeDegree]
  dsimp only [combNeighbors]
  split_ifs with h0 hlast heven h1
  · have hne : (CombVertex.ext1 : CombVertex m) ≠ .chain ⟨1, by omega⟩ := by intro h; cases h
    rw [Finset.card_pair hne]; omega
  · have hne : (CombVertex.chain ⟨2 * m + 2, by omega⟩ : CombVertex m) ≠
        .spine ⟨2 * m, by omega⟩ := by intro h; cases h
    rw [Finset.card_pair hne]; omega
  · have hne : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
        .chain ⟨i.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
    rw [Finset.card_pair hne]; omega
  · have h02 : (CombVertex.chain ⟨0, by omega⟩ : CombVertex m) ≠ .chain ⟨2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
    have h0s : (CombVertex.chain ⟨0, by omega⟩ : CombVertex m) ≠ .spine ⟨0, by omega⟩ := by
      intro h; cases h
    have h2s : (CombVertex.chain ⟨2, by omega⟩ : CombVertex m) ≠ .spine ⟨0, by omega⟩ := by
      intro h; cases h
    have hnot : CombVertex.chain ⟨0, by omega⟩ ∉
        ({CombVertex.chain ⟨2, by omega⟩, .spine ⟨0, by omega⟩} : Finset (CombVertex m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h02, h0s⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h2s]; omega
  · have h12 : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
        .chain ⟨i.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
    have h1s : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
        .spine ⟨i.val - 3, by omega⟩ := by intro h; cases h
    have h2s : (CombVertex.chain ⟨i.val + 1, by omega⟩ : CombVertex m) ≠
        .spine ⟨i.val - 3, by omega⟩ := by intro h; cases h
    have hnot : CombVertex.chain ⟨i.val - 1, by omega⟩ ∉
        ({CombVertex.chain ⟨i.val + 1, by omega⟩,
          .spine ⟨i.val - 3, by omega⟩} : Finset (CombVertex m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h1s⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h2s]; omega

/-- `combGraph m` is a soliton graph for every `m : ℕ`. -/
public theorem combGraph_isSolitonGraph (m : ℕ) : (combGraph m).IsSolitonGraph := by
  have hwt : ∀ u : CombVertex m,
      (combGraph m).nodeWeight u = ∑ v ∈ combNeighbors m u, combWeight m u v := by
    intro u
    rw [(combGraph m).nodeWeight_eq_sum_filter, combNeighbors_eq_filter]
    rfl
  have hcard_wt : ∀ u : CombVertex m,
      (1 ≤ (combNeighbors m u).card ∧ (combNeighbors m u).card ≤ 3) ∧
      ((combNeighbors m u).card = 1 →
        (∑ v ∈ combNeighbors m u, combWeight m u v) = 1 ∨
        (∑ v ∈ combNeighbors m u, combWeight m u v) = 2) ∧
      (1 < (combNeighbors m u).card →
        (∑ v ∈ combNeighbors m u, combWeight m u v) = (combNeighbors m u).card + 1) := by
    intro u
    cases u with
    | ext1 => simp [combNeighbors, combWeight]
    | ext2 => simp [combNeighbors, combWeight]
    | chain i =>
      dsimp only [combNeighbors]
      split_ifs with h0 hlast heven h1
      · have hne : (CombVertex.ext1 : CombVertex m) ≠ .chain ⟨1, by omega⟩ := by intro h; cases h
        rw [Finset.card_pair hne, Finset.sum_pair hne]
        have hw1 : combWeight m (.chain i) .ext1 = 1 := by simp [combWeight, h0]
        have hw2 : combWeight m (.chain i) (.chain ⟨1, by omega⟩) = 2 := by
          simp only [combWeight]; simp [h0]
        rw [hw1, hw2]; omega
      · have hne : (CombVertex.chain ⟨2 * m + 2, by omega⟩ : CombVertex m) ≠
            .spine ⟨2 * m, by omega⟩ := by intro h; cases h
        rw [Finset.card_pair hne, Finset.sum_pair hne]
        have hw1 : combWeight m (.chain i) (.chain ⟨2 * m + 2, by omega⟩) = 2 := by
          simp only [combWeight]; split_ifs <;> omega
        have hw2 : combWeight m (.chain i) (.spine ⟨2 * m, by omega⟩) = 1 := by
          simp only [combWeight]
          have hc1 : (2 * m) % 2 = 0 := by omega
          have hc2 : i.val = 2 * m + 3 := by omega
          simp [hc1, hc2]
        rw [hw1, hw2]; omega
      · have hne : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
            .chain ⟨i.val + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
        rw [Finset.card_pair hne, Finset.sum_pair hne]
        have hw1 : combWeight m (.chain i) (.chain ⟨i.val - 1, by omega⟩) = 1 := by
          simp only [combWeight]
          have hc1 : ¬ (i.val + 1 = i.val - 1) := by omega
          have hc2 : i.val - 1 + 1 = i.val := by omega
          have hc3 : ¬ ((i.val - 1) % 2 = 0) := by omega
          simp [hc1, hc2, hc3]
        have hw2 : combWeight m (.chain i) (.chain ⟨i.val + 1, by omega⟩) = 2 := by
          simp [combWeight, heven]
        rw [hw1, hw2]; omega
      · have h02 : (CombVertex.chain ⟨0, by omega⟩ : CombVertex m) ≠ .chain ⟨2, by omega⟩ := by
          intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
        have h0s : (CombVertex.chain ⟨0, by omega⟩ : CombVertex m) ≠ .spine ⟨0, by omega⟩ := by
          intro h; cases h
        have h2s : (CombVertex.chain ⟨2, by omega⟩ : CombVertex m) ≠ .spine ⟨0, by omega⟩ := by
          intro h; cases h
        have hnot : CombVertex.chain ⟨0, by omega⟩ ∉
            ({CombVertex.chain ⟨2, by omega⟩, .spine ⟨0, by omega⟩} : Finset (CombVertex m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h02, h0s⟩
        have hcard3 : ({CombVertex.chain ⟨0, by omega⟩, .chain ⟨2, by omega⟩,
            .spine ⟨0, by omega⟩} : Finset (CombVertex m)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h2s]
        have hsum4 : ∑ v ∈ ({CombVertex.chain ⟨0, by omega⟩, .chain ⟨2, by omega⟩,
            .spine ⟨0, by omega⟩} : Finset (CombVertex m)), combWeight m (.chain i) v = 4 := by
          rw [Finset.sum_insert hnot, Finset.sum_pair h2s]
          simp [combWeight, h1]
        rw [hcard3, hsum4]; omega
      · have h12 : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
            .chain ⟨i.val + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val (CombVertex.chain.inj h); dsimp at hv; omega
        have h1s : (CombVertex.chain ⟨i.val - 1, by omega⟩ : CombVertex m) ≠
            .spine ⟨i.val - 3, by omega⟩ := by intro h; cases h
        have h2s : (CombVertex.chain ⟨i.val + 1, by omega⟩ : CombVertex m) ≠
            .spine ⟨i.val - 3, by omega⟩ := by intro h; cases h
        have hnot : CombVertex.chain ⟨i.val - 1, by omega⟩ ∉
            ({CombVertex.chain ⟨i.val + 1, by omega⟩,
              .spine ⟨i.val - 3, by omega⟩} : Finset (CombVertex m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h1s⟩
        have hcard3 : ({CombVertex.chain ⟨i.val - 1, by omega⟩, .chain ⟨i.val + 1, by omega⟩,
            .spine ⟨i.val - 3, by omega⟩} : Finset (CombVertex m)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h2s]
        have hw1 : combWeight m (.chain i) (.chain ⟨i.val - 1, by omega⟩) = 2 := by
          simp only [combWeight]
          have hc1 : ¬ (i.val + 1 = i.val - 1) := by omega
          have hc2 : i.val - 1 + 1 = i.val := by omega
          have hc3 : (i.val - 1) % 2 = 0 := by omega
          simp [hc1, hc2, hc3]
        have hw2 : combWeight m (.chain i) (.chain ⟨i.val + 1, by omega⟩) = 1 := by
          simp [combWeight, heven]
        have hw3 : combWeight m (.chain i) (.spine ⟨i.val - 3, by omega⟩) = 1 := by
          simp only [combWeight]
          have hc1 : (i.val - 3) % 2 = 0 := by omega
          have hc2 : i.val - 3 + 3 = i.val := by omega
          simp only [hc1, hc2, and_self, or_true, ite_true]
        have hsum4 : ∑ v ∈ ({CombVertex.chain ⟨i.val - 1, by omega⟩, .chain ⟨i.val + 1, by omega⟩,
            .spine ⟨i.val - 3, by omega⟩} : Finset (CombVertex m)),
              combWeight m (.chain i) v = 4 := by
          rw [Finset.sum_insert hnot, Finset.sum_pair h2s, hw1, hw2, hw3]
          rfl
        rw [hcard3, hsum4]; omega
    | spine j =>
      by_cases heven : j.val % 2 = 0
      · set nxt : CombVertex m :=
          if hlast : j.val = 2 * m then .ext2 else .spine ⟨j.val + 1, by omega⟩
        have hwnxt : combWeight m (.spine j) nxt = 2 := by
          dsimp only [nxt]; split_ifs with hlast
          · simp [combWeight, hlast]
          · simp [combWeight, heven]
        have hnxt_ne_c : ∀ k, nxt ≠ .chain k := by
          intro k; dsimp only [nxt]; split_ifs <;> (intro h; cases h)
        by_cases h0 : j.val = 0
        · have hnb : combNeighbors m (.spine j) =
              {.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩, nxt} := by
            dsimp only [combNeighbors, nxt]; split_ifs <;> rfl
          rw [hnb]
          have h13 : (CombVertex.chain ⟨1, by omega⟩ : CombVertex m) ≠ .chain ⟨3, by omega⟩ := by
            intro h; cases h
          have h1n : (CombVertex.chain ⟨1, by omega⟩ : CombVertex m) ≠ nxt := (hnxt_ne_c _).symm
          have h3n : (CombVertex.chain ⟨3, by omega⟩ : CombVertex m) ≠ nxt := (hnxt_ne_c _).symm
          have hnot : CombVertex.chain ⟨1, by omega⟩ ∉
              ({CombVertex.chain ⟨3, by omega⟩, nxt} : Finset (CombVertex m)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h13, h1n⟩
          have hcard3 : ({CombVertex.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩,
              nxt} : Finset (CombVertex m)).card = 3 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h3n]
          have hw1 : combWeight m (.spine j) (.chain ⟨1, by omega⟩) = 1 := by simp [combWeight, h0]
          have hw3 : combWeight m (.spine j) (.chain ⟨3, by omega⟩) = 1 := by simp [combWeight, h0]
          have hsum4 : ∑ v ∈ ({CombVertex.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩,
              nxt} : Finset (CombVertex m)), combWeight m (.spine j) v = 4 := by
            rw [Finset.sum_insert hnot, Finset.sum_pair h3n, hw1, hw3, hwnxt]
            rfl
          rw [hcard3, hsum4]; omega
        · have hnb : combNeighbors m (.spine j) =
              {.spine ⟨j.val - 1, by omega⟩, .chain ⟨j.val + 3, by omega⟩, nxt} := by
            dsimp only [combNeighbors, nxt]; split_ifs <;> rfl
          rw [hnb]
          have hsc : (CombVertex.spine ⟨j.val - 1, by omega⟩ : CombVertex m) ≠
              .chain ⟨j.val + 3, by omega⟩ := by intro h; cases h
          have hsn : (CombVertex.spine ⟨j.val - 1, by omega⟩ : CombVertex m) ≠ nxt := by
            dsimp only [nxt]; split_ifs
            · intro h; cases h
            · intro h; have hv := congrArg Fin.val (CombVertex.spine.inj h); dsimp at hv; omega
          have hcn : (CombVertex.chain ⟨j.val + 3, by omega⟩ : CombVertex m) ≠ nxt :=
            (hnxt_ne_c _).symm
          have hnot : CombVertex.spine ⟨j.val - 1, by omega⟩ ∉
              ({CombVertex.chain ⟨j.val + 3, by omega⟩, nxt} : Finset (CombVertex m)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hsc, hsn⟩
          have hcard3 : ({CombVertex.spine ⟨j.val - 1, by omega⟩, .chain ⟨j.val + 3, by omega⟩,
              nxt} : Finset (CombVertex m)).card = 3 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hcn]
          have hw1 : combWeight m (.spine j) (.spine ⟨j.val - 1, by omega⟩) = 1 := by
            simp only [combWeight]
            have hc1 : ¬ (j.val + 1 = j.val - 1) := by omega
            have hc2 : j.val - 1 + 1 = j.val := by omega
            have hc3 : ¬ ((j.val - 1) % 2 = 0) := by omega
            simp [hc1, hc2, hc3]
          have hw2 : combWeight m (.spine j) (.chain ⟨j.val + 3, by omega⟩) = 1 := by
            simp [combWeight, heven]
          have hsum4 : ∑ v ∈ ({CombVertex.spine ⟨j.val - 1, by omega⟩,
              .chain ⟨j.val + 3, by omega⟩, nxt} : Finset (CombVertex m)),
              combWeight m (.spine j) v = 4 := by
            rw [Finset.sum_insert hnot, Finset.sum_pair hcn, hw1, hw2, hwnxt]
            rfl
          rw [hcard3, hsum4]; omega
      · have hnb : combNeighbors m (.spine j) =
            {.spine ⟨j.val - 1, by omega⟩, .spine ⟨j.val + 1, by omega⟩} := by
          dsimp only [combNeighbors]; simp only [heven, ↓reduceDIte]
        rw [hnb]
        have hne : (CombVertex.spine ⟨j.val - 1, by omega⟩ : CombVertex m) ≠
            .spine ⟨j.val + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val (CombVertex.spine.inj h); dsimp at hv; omega
        rw [Finset.card_pair hne, Finset.sum_pair hne]
        have hw1 : combWeight m (.spine j) (.spine ⟨j.val - 1, by omega⟩) = 2 := by
          simp only [combWeight]
          have hc1 : ¬ (j.val + 1 = j.val - 1) := by omega
          have hc2 : j.val - 1 + 1 = j.val := by omega
          have hc3 : (j.val - 1) % 2 = 0 := by omega
          simp [hc1, hc2, hc3]
        have hw2 : combWeight m (.spine j) (.spine ⟨j.val + 1, by omega⟩) = 1 := by
          simp [combWeight, heven]
        rw [hw1, hw2]; omega
  refine {
    finite_nodes := inferInstance
    nonempty_nodes := ⟨.ext1⟩
    degree_bounds := fun u ↦ by rw [combGraph_nodeDegree]; exact (hcard_wt u).1
    exterior_weight := fun u hex ↦ by
      rw [WeightedGraph.isExterior_iff, combGraph_nodeDegree] at hex
      rw [hwt]; exact (hcard_wt u).2.1 hex
    interior_weight := fun u hint ↦ by
      rw [WeightedGraph.isInterior_iff, combGraph_nodeDegree] at hint
      rw [hwt, combGraph_nodeDegree]; exact (hcard_wt u).2.2 hint
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        refine ⟨.ext1, ?_, combGraph_isExterior_ext1 m⟩
        rw [SimpleGraph.ConnectedComponent.eq]
        exact (combGraph_connected m).preconnected .ext1 u
  }

/-! ### The `m + 2` Alternating Paths and Resulting Soliton Graphs -/

/-- Spine index connected to `chain (2 * k + 1)` via its rung edge. -/
public def rungSpine (m : ℕ) (k : Fin (m + 2)) : ℕ :=
  if k.val = 0 then 0 else 2 * (k.val - 1)

/-- `rungSpine m k ≤ 2 * m`. -/
public theorem rungSpine_le (m : ℕ) (k : Fin (m + 2)) : rungSpine m k ≤ 2 * m := by
  unfold rungSpine; split_ifs <;> omega

/-- `rungSpine m k` is even. -/
public theorem rungSpine_even (m : ℕ) (k : Fin (m + 2)) : rungSpine m k % 2 = 0 := by
  unfold rungSpine; split_ifs <;> omega

/-- Every rung edge has weight `1` in `combGraph m`. -/
public theorem combWeight_rung (m : ℕ) (k : Fin (m + 2)) :
    combWeight m (.chain ⟨2 * k.val + 1, by omega⟩)
      (.spine ⟨rungSpine m k, by have := rungSpine_le m k; omega⟩) = 1 := by
  unfold combWeight rungSpine
  split_ifs with hk
  · simp [hk]
  · have h1 : (2 * (k.val - 1)) % 2 = 0 := by omega
    have h2 : 2 * k.val + 1 = 2 * (k.val - 1) + 3 := by omega
    simp [h1, h2]

/-- The `k`-th simple alternating path `P_k` from `ext1` to `ext2` in `combGraph m`. -/
public def combPath (m : ℕ) (k : Fin (m + 2)) : List (CombVertex m) :=
  [.ext1] ++
  (List.finRange (2 * k.val + 2)).map (fun i ↦ .chain ⟨i.val, by omega⟩) ++
  (List.finRange (2 * m + 1 - rungSpine m k)).map
    (fun d ↦ .spine ⟨rungSpine m k + d.val, by have := rungSpine_le m k; omega⟩) ++
  [.ext2]

/-- Length of `combPath m k`. -/
public theorem combPath_length (m : ℕ) (k : Fin (m + 2)) :
    (combPath m k).length = 2 * k.val + 4 + (2 * m + 1 - rungSpine m k) := by
  simp only [combPath, List.length_append, List.length_singleton, List.length_map,
    List.length_finRange]
  omega

/-- Starting vertex of `combPath m k` is `ext1`. -/
public theorem combPath_getElem_zero (m : ℕ) (k : Fin (m + 2)) :
    (combPath m k)[0]'(by rw [combPath_length]; omega) = .ext1 := by
  simp [combPath]

/-- Chain segment of `combPath m k`. -/
public theorem combPath_getElem_chain (m : ℕ) (k : Fin (m + 2)) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k.val + 2) :
    (combPath m k)[j]'(by rw [combPath_length]; omega) = .chain ⟨j - 1, by omega⟩ := by
  let L₁ : List (CombVertex m) :=
    [.ext1] ++ (List.finRange (2 * k.val + 2)).map (fun i ↦ .chain ⟨i.val, by omega⟩)
  let L₂ : List (CombVertex m) :=
    (List.finRange (2 * m + 1 - rungSpine m k)).map
      (fun d ↦ .spine ⟨rungSpine m k + d.val, by have := rungSpine_le m k; omega⟩)
  have hlen1 : L₁.length = 2 * k.val + 3 := by simp [L₁]
  have h1 : j < L₁.length := by omega
  have h2 : j < (L₁ ++ L₂).length := by simp [L₁, L₂]; omega
  have h3 : j < (L₁ ++ L₂ ++ [CombVertex.ext2]).length := by simp [L₁, L₂]; omega
  change (L₁ ++ L₂ ++ [CombVertex.ext2])[j]'h3 = _
  rw [List.getElem_append_left h2, List.getElem_append_left h1]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [L₁]

/-- Spine segment of `combPath m k`. -/
public theorem combPath_getElem_spine (m : ℕ) (k : Fin (m + 2)) {d : ℕ}
    (hd : d < 2 * m + 1 - rungSpine m k) :
    (combPath m k)[2 * k.val + 3 + d]'(by rw [combPath_length]; omega) =
      .spine ⟨rungSpine m k + d, by have := rungSpine_le m k; omega⟩ := by
  let L₁ : List (CombVertex m) :=
    [.ext1] ++ (List.finRange (2 * k.val + 2)).map (fun i ↦ .chain ⟨i.val, by omega⟩)
  let L₂ : List (CombVertex m) :=
    (List.finRange (2 * m + 1 - rungSpine m k)).map
      (fun d ↦ .spine ⟨rungSpine m k + d.val, by have := rungSpine_le m k; omega⟩)
  have hlen1 : L₁.length = 2 * k.val + 3 := by simp [L₁]
  have h2 : 2 * k.val + 3 + d < (L₁ ++ L₂).length := by simp [L₁, L₂]; omega
  have h3 : 2 * k.val + 3 + d < (L₁ ++ L₂ ++ [CombVertex.ext2]).length := by simp [L₁, L₂]; omega
  change (L₁ ++ L₂ ++ [CombVertex.ext2])[2 * k.val + 3 + d]'h3 = _
  rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
  simp [L₂, hlen1]

/-- Ending vertex of `combPath m k` is `ext2`. -/
public theorem combPath_getElem_last (m : ℕ) (k : Fin (m + 2)) :
    (combPath m k)[(combPath m k).length - 1]'(by rw [combPath_length]; omega) = .ext2 := by
  have hlen := combPath_length m k
  let L₁₂ : List (CombVertex m) :=
    [.ext1] ++
    (List.finRange (2 * k.val + 2)).map (fun i ↦ .chain ⟨i.val, by omega⟩) ++
    (List.finRange (2 * m + 1 - rungSpine m k)).map
      (fun d ↦ .spine ⟨rungSpine m k + d.val, by have := rungSpine_le m k; omega⟩)
  have hpref : L₁₂.length = 2 * k.val + 3 + (2 * m + 1 - rungSpine m k) := by
    simp [L₁₂]; omega
  have hidx : (combPath m k).length - 1 = L₁₂.length := by omega
  have hlt : (combPath m k).length - 1 < (L₁₂ ++ [CombVertex.ext2]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  change (L₁₂ ++ [CombVertex.ext2])[(combPath m k).length - 1]'hlt = .ext2
  rw [List.getElem_append_right (by omega)]
  simp [hidx]

/-- Every step along `combPath m k` has weight `1` at even indices and `2` at odd indices. -/
public theorem combPath_step_weight (m : ℕ) (k : Fin (m + 2)) (j : ℕ)
    (hj : j + 1 < (combPath m k).length) :
    combWeight m ((combPath m k)[j]'(Nat.lt_of_succ_lt hj)) ((combPath m k)[j + 1]'hj) =
      if j % 2 = 0 then 1 else 2 := by
  have hlen := combPath_length m k
  have hre := rungSpine_even m k
  have hrl := rungSpine_le m k
  by_cases hj0 : j = 0
  · subst hj0
    rw [combPath_getElem_zero, combPath_getElem_chain m k (by omega) (by omega)]
    simp [combWeight]
  · by_cases hjc : j < 2 * k.val + 2
    · rw [combPath_getElem_chain m k (by omega) (by omega),
          combPath_getElem_chain m k (by omega) (by omega)]
      simp only [combWeight]
      have h1 : j - 1 + 1 = j + 1 - 1 := by omega
      split_ifs <;> omega
    · by_cases hjr : j = 2 * k.val + 2
      · subst hjr
        rw [combPath_getElem_chain m k (by omega) (by omega)]
        have hsp := combPath_getElem_spine m k (d := 0) (by omega)
        simp only [Nat.add_zero] at hsp
        have hj1 : 2 * k.val + 2 + 1 = 2 * k.val + 3 := by omega
        have hget : (combPath m k)[2 * k.val + 2 + 1]'hj =
            .spine ⟨rungSpine m k, by omega⟩ := by
          simpa only [hj1] using hsp
        rw [hget]
        have hidx : 2 * k.val + 2 - 1 = 2 * k.val + 1 := by omega
        have hch : (CombVertex.chain ⟨2 * k.val + 2 - 1, by omega⟩ : CombVertex m) =
            .chain ⟨2 * k.val + 1, by omega⟩ := by simp only [hidx]
        rw [hch, combWeight_rung]
        have hev : (2 * k.val + 2) % 2 = 0 := by omega
        simp [hev]
      · by_cases hjs : j + 1 < 2 * k.val + 3 + (2 * m + 1 - rungSpine m k)
        · set d := j - (2 * k.val + 3)
          have hj_eq : j = 2 * k.val + 3 + d := by omega
          have hj1_eq : j + 1 = 2 * k.val + 3 + (d + 1) := by omega
          have hget1 : (combPath m k)[j]'(Nat.lt_of_succ_lt hj) =
              .spine ⟨rungSpine m k + d, by omega⟩ := by
            simpa only [hj_eq] using combPath_getElem_spine m k (d := d) (by omega)
          have hget2 : (combPath m k)[j + 1]'hj =
              .spine ⟨rungSpine m k + (d + 1), by omega⟩ := by
            simpa only [hj1_eq] using combPath_getElem_spine m k (d := d + 1) (by omega)
          rw [hget1, hget2]
          simp only [combWeight]
          have hinc : rungSpine m k + d + 1 = rungSpine m k + (d + 1) := by omega
          split_ifs <;> omega
        · have hj_eq : j = 2 * k.val + 3 + (2 * m - rungSpine m k) := by omega
          have hget1 : (combPath m k)[j]'(Nat.lt_of_succ_lt hj) =
              .spine ⟨2 * m, by omega⟩ := by
            have hsp := combPath_getElem_spine m k (d := 2 * m - rungSpine m k) (by omega)
            have hsum : rungSpine m k + (2 * m - rungSpine m k) = 2 * m := by omega
            simpa only [hj_eq, hsum] using hsp
          have hlast_eq : j + 1 = (combPath m k).length - 1 := by omega
          have hget2 : (combPath m k)[j + 1]'hj = .ext2 := by
            simpa only [hlast_eq] using combPath_getElem_last m k
          rw [hget1, hget2]
          simp only [combWeight, ite_true]
          have hodd : j % 2 = 1 := by omega
          simp [hodd]

/-- `combPath m k` is a simple alternating path in `combGraph m`. -/
public theorem combPath_isAltSimplePath (m : ℕ) (k : Fin (m + 2)) :
    IsAltSimplePath (combGraph m) (combPath m k) where
  length_ge_two := by rw [combPath_length]; omega
  nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have hlen := combPath_length m k
    have hrl := rungSpine_le m k
    have hcases : ∀ x : Fin (combPath m k).length,
        (x.val = 0 ∧ (combPath m k)[x.val] = .ext1) ∨
        (∃ (h1 : 1 ≤ x.val) (h2 : x.val ≤ 2 * k.val + 2),
          (combPath m k)[x.val] = .chain ⟨x.val - 1, by omega⟩) ∨
        (∃ (h1 : 2 * k.val + 3 ≤ x.val) (h2 : x.val < (combPath m k).length - 1),
          (combPath m k)[x.val] =
            .spine ⟨rungSpine m k + (x.val - (2 * k.val + 3)), by omega⟩) ∨
        (x.val = (combPath m k).length - 1 ∧ (combPath m k)[x.val] = .ext2) := by
      intro x
      by_cases h0 : x.val = 0
      · left; exact ⟨h0, by simpa only [h0] using combPath_getElem_zero m k⟩
      · by_cases hc : x.val ≤ 2 * k.val + 2
        · right; left; exact ⟨by omega, hc, combPath_getElem_chain m k (by omega) hc⟩
        · by_cases hs : x.val < (combPath m k).length - 1
          · right; right; left
            refine ⟨by omega, hs, ?_⟩
            have hx : 2 * k.val + 3 + (x.val - (2 * k.val + 3)) = x.val := by omega
            have hsp := combPath_getElem_spine m k (d := x.val - (2 * k.val + 3)) (by omega)
            simpa only [hx] using hsp
          · right; right; right
            have hlast : x.val = (combPath m k).length - 1 := by omega
            exact ⟨hlast, by simpa only [hlast] using combPath_getElem_last m k⟩
    ext
    rcases hcases a with ⟨ha0, hae⟩ | ⟨ha1, ha2, hae⟩ | ⟨ha1, ha2, hae⟩ | ⟨hal, hae⟩ <;>
    rcases hcases b with ⟨hb0, hbe⟩ | ⟨hb1, hb2, hbe⟩ | ⟨hb1, hb2, hbe⟩ | ⟨hbl, hbe⟩ <;>
    rw [hae, hbe] at hab
    · omega
    · cases hab
    · cases hab
    · cases hab
    · cases hab
    · have hv := congrArg Fin.val (CombVertex.chain.inj hab); dsimp at hv; omega
    · cases hab
    · cases hab
    · cases hab
    · cases hab
    · have hv := congrArg Fin.val (CombVertex.spine.inj hab); dsimp at hv; omega
    · cases hab
    · cases hab
    · cases hab
    · cases hab
    · omega
  first_exterior := by
    rw [combPath_getElem_zero]
    exact combGraph_isExterior_ext1 m
  adj j hj := by
    rw [combGraph_adj_iff, combPath_step_weight m k j hj]
    split_ifs <;> omega
  alt j hj := by
    rw [combGraph_weight, combGraph_weight, combPath_step_weight m k j (by omega),
      combPath_step_weight m k (j + 1) hj]
    split_ifs <;> omega

/-- The `k`-th resulting soliton graph `G_k ∈ result (combGraph m) (Burst.single (.ext1, .ext2))`
(`main.tex:579-580`). -/
public noncomputable def combResultGraph (m : ℕ) (k : Fin (m + 2)) :
    WeightedGraph (CombVertex m) :=
  (walkGraphAt (combGraph m) (combGraph_isSolitonGraph m).isBinaryWeighted
    (combPath m k) ((combPath m k).length - 1)).1

/-- Exact specification of `combResultGraph m k`. -/
public theorem combResultGraph_spec (m : ℕ) (k : Fin (m + 2)) :
    combResultGraph m k ∈ result (combGraph m) (Burst.single (.ext1, .ext2)) ∧
    (combResultGraph m k).graph = (combGraph m).graph ∧
    (∀ j (hj : j + 1 < (combPath m k).length),
      (combResultGraph m k).weight ((combPath m k)[j]'(Nat.lt_of_succ_lt hj))
        ((combPath m k)[j + 1]'hj) =
        if j % 2 = 0 then 2 else 1) ∧
    (∀ u v,
      (∀ j (hj : j + 1 < (combPath m k).length),
        ¬ ((u = (combPath m k)[j]'(Nat.lt_of_succ_lt hj) ∧ v = (combPath m k)[j + 1]'hj) ∨
           (u = (combPath m k)[j + 1]'hj ∧ v = (combPath m k)[j]'(Nat.lt_of_succ_lt hj)))) →
      (combResultGraph m k).weight u v = combWeight m u v) := by
  have hres := result_of_isAltSimplePath (combGraph_isSolitonGraph m) (combPath_isAltSimplePath m k)
  rw [combPath_getElem_zero, combPath_getElem_last] at hres
  refine ⟨hres.1, hres.2.1, fun j hj ↦ ?_, hres.2.2.2⟩
  rw [combResultGraph, hres.2.2.1 j hj, combGraph_weight, combPath_step_weight m k j hj]
  split_ifs <;> omega

/-- In `combResultGraph m k`, the rung of `k'` has weight `2` iff `k' = k`. -/
public theorem combResultGraph_weight_rung (m : ℕ) (k k' : Fin (m + 2)) :
    (combResultGraph m k).weight (.chain ⟨2 * k'.val + 1, by omega⟩)
      (.spine ⟨rungSpine m k', by have := rungSpine_le m k'; omega⟩) =
      if k' = k then 2 else 1 := by
  obtain ⟨_, _, hflip, hsame⟩ := combResultGraph_spec m k
  have hlen := combPath_length m k
  by_cases hkk : k' = k
  · subst hkk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hch := combPath_getElem_chain m k' (j := 2 * k'.val + 2) (by omega) (by omega)
    have hsp := combPath_getElem_spine m k' (d := 0) (by have := rungSpine_le m k'; omega)
    simp only [Nat.add_zero] at hsp
    have hidx : 2 * k'.val + 2 - 1 = 2 * k'.val + 1 := by omega
    have hch' : (combPath m k')[2 * k'.val + 2]'(by omega) =
        .chain ⟨2 * k'.val + 1, by omega⟩ := by
      simpa only [hidx] using hch
    have hsp' : (combPath m k')[2 * k'.val + 2 + 1]'(by omega) =
        .spine ⟨rungSpine m k', by have := rungSpine_le m k'; omega⟩ := by
      have : 2 * k'.val + 2 + 1 = 2 * k'.val + 3 := by omega
      simpa only [this] using hsp
    rw [← hch', ← hsp', hflip (2 * k'.val + 2) (by omega)]
    have : (2 * k'.val + 2) % 2 = 0 := by omega
    simp [this]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkk)]
    rw [hsame, combWeight_rung]
    intro j hj
    have hrl := rungSpine_le m k
    by_cases hj0 : j = 0
    · subst hj0
      rw [combPath_getElem_zero]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    · by_cases hjc : j < 2 * k.val + 2
      · rw [combPath_getElem_chain m k (by omega) (by omega),
            combPath_getElem_chain m k (by omega) (by omega)]
        rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
      · by_cases hjr : j = 2 * k.val + 2
        · subst hjr
          rw [combPath_getElem_chain m k (by omega) (by omega)]
          have hsp' : (combPath m k)[2 * k.val + 2 + 1]'hj =
              .spine ⟨rungSpine m k, by omega⟩ := by
            have := combPath_getElem_spine m k (d := 0) (by omega)
            simpa [Nat.add_zero] using this
          rw [hsp']
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · have hv := congrArg Fin.val (CombVertex.chain.inj h1)
            exact hkk (Fin.ext (by dsimp at hv; omega))
          · cases h1
        · by_cases hjs : j + 1 < 2 * k.val + 3 + (2 * m + 1 - rungSpine m k)
          · have h1 : (combPath m k)[j]'(Nat.lt_of_succ_lt hj) =
                .spine ⟨rungSpine m k + (j - (2 * k.val + 3)), by omega⟩ := by
              have := combPath_getElem_spine m k (d := j - (2 * k.val + 3)) (by omega)
              have heq : 2 * k.val + 3 + (j - (2 * k.val + 3)) = j := by omega
              simpa only [heq] using this
            have h2 : (combPath m k)[j + 1]'hj =
                .spine ⟨rungSpine m k + (j + 1 - (2 * k.val + 3)), by omega⟩ := by
              have := combPath_getElem_spine m k (d := j + 1 - (2 * k.val + 3)) (by omega)
              have heq : 2 * k.val + 3 + (j + 1 - (2 * k.val + 3)) = j + 1 := by omega
              simpa only [heq] using this
            rw [h1, h2]
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
          · have hlast_eq : j + 1 = (combPath m k).length - 1 := by omega
            have h2 : (combPath m k)[j + 1]'hj = .ext2 := by
              simpa only [hlast_eq] using combPath_getElem_last m k
            rw [h2]
            rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h

/-- The `m + 2` result graphs `combResultGraph m k` are pairwise distinct. -/
public theorem combResultGraph_injective (m : ℕ) :
    Function.Injective (combResultGraph m) := by
  intro k₁ k₂ heq
  have hw := congrArg (fun H ↦ H.weight (.chain ⟨2 * k₁.val + 1, by omega⟩)
    (.spine ⟨rungSpine m k₁, by have := rungSpine_le m k₁; omega⟩)) heq
  rw [combResultGraph_weight_rung m k₁ k₁, combResultGraph_weight_rung m k₂ k₁,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hw
  by_contra hne
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hw
  omega

/-- At an even spine vertex `spine s`, the unique weight-`2` neighbor in `combGraph m` is
`ext2` (if `s = 2 * m`) or `spine (s + 1)` (otherwise). -/
public theorem combWeight_eq_two_at_even_spine (m : ℕ) {s : Fin (2 * m + 1)} (hs : s.val % 2 = 0)
    {u : CombVertex m} (hw : combWeight m (.spine s) u = 2) :
    u = if h : s.val = 2 * m then .ext2 else .spine ⟨s.val + 1, by omega⟩ := by
  cases u with
  | ext1 => simp [combWeight] at hw
  | ext2 =>
    dsimp only [combWeight] at hw
    split_ifs at hw with hlast
    · simp [hlast]
  | chain i =>
    dsimp only [combWeight] at hw
    split_ifs at hw ; omega
  | spine j =>
    dsimp only [combWeight] at hw
    by_cases h1 : s.val + 1 = j.val
    · have hne : s.val ≠ 2 * m := by omega
      simp only [hne, ↓reduceDIte]
      congr 1; ext; exact h1.symm
    · simp only [h1, ↓reduceIte] at hw
      split_ifs at hw <;> omega

/-- At an odd chain vertex `chain i`, the unique weight-`2` neighbor in `combGraph m` is
`chain (i - 1)`. -/
public theorem combWeight_eq_two_at_odd_chain (m : ℕ) {i : Fin (2 * m + 4)} (hi : i.val % 2 = 1)
    {u : CombVertex m} (hw : combWeight m (.chain i) u = 2) :
    u = .chain ⟨i.val - 1, by omega⟩ := by
  cases u with
  | ext1 =>
    dsimp only [combWeight] at hw
    split_ifs at hw ; omega
  | ext2 => simp [combWeight] at hw
  | chain j =>
    dsimp only [combWeight] at hw
    by_cases h1 : i.val + 1 = j.val
    · simp only [h1, ↓reduceIte] at hw
      split_ifs at hw <;> omega
    · simp only [h1, ↓reduceIte] at hw
      by_cases h2 : j.val + 1 = i.val
      · congr 1; ext; dsimp; omega
      · simp [h2] at hw
  | spine j =>
    dsimp only [combWeight] at hw
    split_ifs at hw ; omega

/-! ### Semantic Neighbor, Rung, and Weight API for `combGraph` -/

/-- Semantic characterization of `rungSpine m k`. -/
public theorem rungSpine_eq_ite (m : ℕ) (k : Fin (m + 2)) :
    rungSpine m k = if k.val = 0 then 0 else 2 * (k.val - 1) := by
  rfl

/-- Semantic characterization of `combResultGraph m k`. -/
public theorem combResultGraph_eq_walkGraphAt (m : ℕ) (k : Fin (m + 2)) :
    combResultGraph m k =
      (walkGraphAt (combGraph m) (combGraph_isSolitonGraph m).isBinaryWeighted
        (combPath m k) ((combPath m k).length - 1)).1 := by
  rfl

/-- Neighbors of `ext1` in `combGraph m`. -/
public theorem combNeighbors_ext1 (m : ℕ) :
    combNeighbors m .ext1 = {.chain ⟨0, by omega⟩} := by
  rfl

/-- Neighbors of `ext2` in `combGraph m`. -/
public theorem combNeighbors_ext2 (m : ℕ) :
    combNeighbors m .ext2 = {.spine ⟨2 * m, by omega⟩} := by
  rfl

/-- Neighbors of `chain 0` in `combGraph m`. -/
public theorem combNeighbors_chain_zero (m : ℕ) :
    combNeighbors m (.chain ⟨0, by omega⟩) = {.ext1, .chain ⟨1, by omega⟩} := by
  simp [combNeighbors]

/-- Neighbors of `chain (2 * m + 3)` in `combGraph m`. -/
public theorem combNeighbors_chain_last (m : ℕ) :
    combNeighbors m (.chain ⟨2 * m + 3, by omega⟩) =
      {.chain ⟨2 * m + 2, by omega⟩, .spine ⟨2 * m, by omega⟩} := by
  simp [combNeighbors]

/-- Neighbors of an interior even chain node `chain r` (`0 < r < 2 * m + 3`, `r % 2 = 0`). -/
public theorem combNeighbors_chain_even (m : ℕ) {r : ℕ} (hr : r < 2 * m + 4)
    (h0 : r ≠ 0) (hlast : r ≠ 2 * m + 3) (heven : r % 2 = 0) :
    combNeighbors m (.chain ⟨r, hr⟩) =
      {.chain ⟨r - 1, by omega⟩, .chain ⟨r + 1, by omega⟩} := by
  simp [combNeighbors, h0, hlast, heven]

/-- Neighbors of `chain 1` in `combGraph m`. -/
public theorem combNeighbors_chain_one (m : ℕ) :
    combNeighbors m (.chain ⟨1, by omega⟩) =
      {.chain ⟨0, by omega⟩, .chain ⟨2, by omega⟩, .spine ⟨0, by omega⟩} := by
  simp [combNeighbors]

/-- Neighbors of an odd chain node `chain r` with `1 < r < 2 * m + 3`. -/
public theorem combNeighbors_chain_odd_gt_one (m : ℕ) {r : ℕ} (hr : r < 2 * m + 4)
    (hlast : r ≠ 2 * m + 3) (hodd : r % 2 ≠ 0) (h1 : r ≠ 1) :
    combNeighbors m (.chain ⟨r, hr⟩) =
      {.chain ⟨r - 1, by omega⟩, .chain ⟨r + 1, by omega⟩, .spine ⟨r - 3, by omega⟩} := by
  have h0 : r ≠ 0 := by omega
  simp [combNeighbors, h0, hlast, hodd, h1]

/-- Neighbors of `spine 0` in `combGraph m` when `m = 0`. -/
public theorem combNeighbors_spine_zero_of_eq_zero :
    combNeighbors 0 (.spine ⟨0, by omega⟩) =
      {.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩, .ext2} := by
  simp [combNeighbors]

/-- Neighbors of `spine 0` in `combGraph m` when `m > 0`. -/
public theorem combNeighbors_spine_zero_of_pos {m : ℕ} (hm : 0 < m) :
    combNeighbors m (.spine ⟨0, by omega⟩) =
      {.chain ⟨1, by omega⟩, .chain ⟨3, by omega⟩, .spine ⟨1, by omega⟩} := by
  have hne : (0 : ℕ) ≠ 2 * m := by omega
  simp [combNeighbors, hne]

/-- Neighbors of an even positive non-final spine node `spine s`. -/
public theorem combNeighbors_spine_even_mid (m : ℕ) {s : ℕ} (hs : s < 2 * m + 1)
    (heven : s % 2 = 0) (h0 : s ≠ 0) (hlast : s ≠ 2 * m) :
    combNeighbors m (.spine ⟨s, hs⟩) =
      {.spine ⟨s - 1, by omega⟩, .chain ⟨s + 3, by omega⟩, .spine ⟨s + 1, by omega⟩} := by
  simp [combNeighbors, heven, h0, hlast]

/-- Neighbors of `spine (2 * m)` when `m > 0`. -/
public theorem combNeighbors_spine_last_of_pos {m : ℕ} (hm : 0 < m) :
    combNeighbors m (.spine ⟨2 * m, by omega⟩) =
      {.spine ⟨2 * m - 1, by omega⟩, .chain ⟨2 * m + 3, by omega⟩, .ext2} := by
  have hne : 2 * m ≠ 0 := by omega
  simp [combNeighbors, hne]

/-- Neighbors of an odd spine node `spine s`. -/
public theorem combNeighbors_spine_odd (m : ℕ) {s : ℕ} (hs : s < 2 * m + 1) (hodd : s % 2 ≠ 0) :
    combNeighbors m (.spine ⟨s, hs⟩) =
      {.spine ⟨s - 1, by omega⟩, .spine ⟨s + 1, by omega⟩} := by
  simp [combNeighbors, hodd]

/-- Weight of a spine step `(s, s + 1)` when `s` is odd is `1`. -/
public theorem combWeight_spine_succ_odd (m : ℕ) {s : ℕ} (hs : s + 1 < 2 * m + 1)
    (hodd : s % 2 ≠ 0) :
    combWeight m (.spine ⟨s, by omega⟩) (.spine ⟨s + 1, hs⟩) = 1 := by
  simp [combWeight, hodd]

/-- Weight of a chain step `(i + 1, i)` when `i` is odd is `1`. -/
public theorem combWeight_chain_succ_odd (m : ℕ) {i : ℕ} (hi : i + 1 < 2 * m + 4)
    (hodd : i % 2 ≠ 0) :
    combWeight m (.chain ⟨i + 1, hi⟩) (.chain ⟨i, by omega⟩) = 1 := by
  simp only [combWeight]
  have h1 : ¬ (i + 1 + 1 = i) := by omega
  simp [h1, hodd]

/-- Consecutive chain nodes are adjacent in `combGraph m`. -/
public theorem combGraph_adj_chain_succ (m : ℕ) {r : ℕ} (hr : r + 1 < 2 * m + 4) :
    (combGraph m).graph.Adj (.chain ⟨r, by omega⟩) (.chain ⟨r + 1, hr⟩) := by
  rw [combGraph_adj_iff]
  simp only [combWeight, ite_true]
  split_ifs <;> omega

/-- If `spine s` and `chain i` are adjacent in `combGraph m`, then `i` is odd and their edge
weight is `1`. -/
public theorem combWeight_spine_chain_of_adj (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin (2 * m + 4))
    (hadj : (combGraph m).graph.Adj (.spine s) (.chain i)) :
    i.val % 2 = 1 ∧ combWeight m (.spine s) (.chain i) = 1 := by
  rw [combGraph_adj_iff] at hadj
  dsimp only [combWeight] at hadj ⊢
  split_ifs at hadj ⊢ with hc
  · rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, rfl⟩
  · omega

/-- `ext2` is not adjacent to any chain node in `combGraph m`. -/
public theorem not_combGraph_adj_ext2_chain (m : ℕ) (i : Fin (2 * m + 4)) :
    ¬ (combGraph m).graph.Adj .ext2 (.chain i) := by
  rw [combGraph_adj_iff]
  simp [combWeight]

end Papers.arxiv_2409_06969

end
