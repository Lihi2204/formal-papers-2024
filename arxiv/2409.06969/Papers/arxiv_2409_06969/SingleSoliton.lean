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

public import Papers.arxiv_2409_06969.Invariants

/-!
# Single-Soliton Configuration Trail Toolkit

This module develops reusable constructors and structural extractors for single-soliton
configuration trails (`b = Burst.single (e₁, e₂)`) used throughout Sections 2 and 3 of
Bordihn and Schulz, *Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`).

## Main definitions

* `flipEdge`: Flips the weight of a single undirected edge `{a, b}` in a binary-weighted graph.
* `flipWalk`: Sequentially flips edge weights along a finite vertex list.
* `IsAltSimplePath`: Predicate for a simple path between exterior nodes with alternating weights.

## Main results

* `singleTrail_of_isAltSimplePath`: Every simple alternating path between exterior nodes induces a
  total legal single-soliton configuration trail whose final graph flips exactly the path edges.
* `singleTrail_of_dynamicWalk`: General single-soliton trail constructor for walks with dynamic
  alternating weights (used for odd-cycle double laps).
* `singleTrail_extract`: Extracts the underlying non-backtracking vertex sequence and dynamic
  weight evolution from any total legal single-soliton configuration trail.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Single-Edge and Walk Weight Flipping -/

/-- Flip the weight of undirected edge `{a, b}` in a binary-weighted graph `G` (if adjacent). -/
public noncomputable def flipEdge {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (a b : N) : WeightedGraph N where
  graph := G.graph
  weight u v := by
    classical
    exact if ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ G.graph.Adj u v then
      3 - G.weight u v
    else
      G.weight u v
  weight_symm u v := by
    classical
    have hiff :
        (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ G.graph.Adj u v) ↔
        (((v = a ∧ u = b) ∨ (v = b ∧ u = a)) ∧ G.graph.Adj v u) := by
      constructor <;> rintro ⟨h | h, hadj⟩
      · exact ⟨Or.inr ⟨h.2, h.1⟩, hadj.symm⟩
      · exact ⟨Or.inl ⟨h.2, h.1⟩, hadj.symm⟩
      · exact ⟨Or.inr ⟨h.2, h.1⟩, hadj.symm⟩
      · exact ⟨Or.inl ⟨h.2, h.1⟩, hadj.symm⟩
    simp only [hiff, G.weight_symm u v]
  weight_pos_iff u v := by
    classical
    split_ifs with h
    · rcases (WeightedGraph.isBinaryWeighted_iff G).mp hbin u v h.2 with hw1 | hw2
      · simp [hw1, h.2]
      · simp [hw2, h.2]
    · exact G.weight_pos_iff u v

/-- `flipEdge` preserves the underlying simple graph. -/
@[simp]
public theorem flipEdge_graph {N : Type*} (G : WeightedGraph N) (hbin : G.IsBinaryWeighted)
    (a b : N) : (flipEdge G hbin a b).graph = G.graph := by
  rfl

/-- `flipEdge` preserves binary weights. -/
public theorem flipEdge_isBinaryWeighted {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (a b : N) : (flipEdge G hbin a b).IsBinaryWeighted := by
  rw [WeightedGraph.isBinaryWeighted_iff]
  intro u v hadj
  rw [flipEdge_graph] at hadj
  have h12 := (WeightedGraph.isBinaryWeighted_iff G).mp hbin u v hadj
  dsimp only [flipEdge]
  split_ifs
  · rcases h12 with h1 | h2 <;> omega
  · exact h12

/-- Weight of the flipped edge after `flipEdge`. -/
public theorem flipEdge_weight_self {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) {a b : N} (hadj : G.graph.Adj a b) :
    (flipEdge G hbin a b).weight a b = 3 - G.weight a b := by
  dsimp only [flipEdge]
  simp [hadj]

/-- Weight of any edge other than `{a, b}` is unchanged by `flipEdge`. -/
public theorem flipEdge_weight_ne {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) {a b u v : N}
    (hne : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
    (flipEdge G hbin a b).weight u v = G.weight u v := by
  dsimp only [flipEdge]
  simp [hne]

/-- `flipEdge` satisfies `IsWeightUpdate` for a single soliton moving `a → b`. -/
public theorem isWeightUpdate_flipEdge_single {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (a b : N) :
    IsWeightUpdate G (flipEdge G hbin a b) (fun _ : Fin 1 ↦ .node a) (fun _ : Fin 1 ↦ .node b) := by
  rw [isWeightUpdate_iff]
  refine ⟨rfl, fun u v ↦ ?_⟩
  have hiff :
      ((∃ _ : Fin 1, (SolitonPos.node a = .node u ∧ SolitonPos.node b = .node v) ∨
        (SolitonPos.node a = .node v ∧ SolitonPos.node b = .node u)) ∧ G.graph.Adj u v) ↔
      (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ G.graph.Adj u v) := by
    constructor
    · rintro ⟨⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hadj⟩
      · cases h1; cases h2; exact ⟨Or.inl ⟨rfl, rfl⟩, hadj⟩
      · cases h1; cases h2; exact ⟨Or.inr ⟨rfl, rfl⟩, hadj⟩
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hadj⟩
      · exact ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, hadj⟩
      · exact ⟨⟨0, Or.inr ⟨rfl, rfl⟩⟩, hadj⟩
  constructor <;> intro h
  · have h' := hiff.mp h
    dsimp only [flipEdge]
    simp [h']
  · have h' : ¬ (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ G.graph.Adj u v) := fun x ↦ h (hiff.mpr x)
    dsimp only [flipEdge]
    simp [h']

/-- `G` itself satisfies `IsWeightUpdate` when the single soliton exits (`node a → wait 0`). -/
public theorem isWeightUpdate_exit_single {N : Type*} (G : WeightedGraph N) (a : N) :
    IsWeightUpdate G G (fun _ : Fin 1 ↦ .node a) (fun _ : Fin 1 ↦ .wait 0) := by
  rw [isWeightUpdate_iff]
  refine ⟨rfl, fun u v ↦ ⟨?_, fun _ ↦ rfl⟩⟩
  rintro ⟨⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩, _⟩ <;> cases h

/-- Sequence of weighted graphs obtained by flipping edges along a vertex list `vs`:
`walkGraphAt G hbin vs 0 = G` and
`walkGraphAt G hbin vs (j + 1) = flipEdge (walkGraphAt G hbin vs j) vs[j] vs[j + 1]`. -/
public noncomputable def walkGraphAt {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) : ℕ → {H : WeightedGraph N // H.IsBinaryWeighted}
  | 0 => ⟨G, hbin⟩
  | j + 1 =>
    if h : j + 1 < vs.length then
      ⟨flipEdge (walkGraphAt G hbin vs j).1 (walkGraphAt G hbin vs j).2
        (vs[j]'(Nat.lt_of_succ_lt h)) (vs[j + 1]'h),
        flipEdge_isBinaryWeighted (walkGraphAt G hbin vs j).1 (walkGraphAt G hbin vs j).2 _ _⟩
    else
      walkGraphAt G hbin vs j

/-- `walkGraphAt` at step `0` is `G`. -/
public theorem walkGraphAt_zero {N : Type*} (G : WeightedGraph N) (hbin : G.IsBinaryWeighted)
    (vs : List N) : (walkGraphAt G hbin vs 0).1 = G := by
  rfl

/-- `walkGraphAt` step equation for `j + 1 < vs.length`. -/
public theorem walkGraphAt_succ {N : Type*} (G : WeightedGraph N) (hbin : G.IsBinaryWeighted)
    (vs : List N) {j : ℕ} (hj : j + 1 < vs.length) :
    (walkGraphAt G hbin vs (j + 1)).1 =
      flipEdge (walkGraphAt G hbin vs j).1 (walkGraphAt G hbin vs j).2
        (vs[j]'(Nat.lt_of_succ_lt hj)) (vs[j + 1]'hj) := by
  simp [walkGraphAt, hj]

/-- Every graph along `walkGraphAt` preserves the underlying simple graph `G.graph`. -/
public theorem walkGraphAt_graph {N : Type*} (G : WeightedGraph N) (hbin : G.IsBinaryWeighted)
    (vs : List N) (j : ℕ) : (walkGraphAt G hbin vs j).1.graph = G.graph := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [walkGraphAt]
    split_ifs
    · rw [flipEdge_graph]; exact ih
    · exact ih

/-- If an undirected edge `{u, v}` does not appear among the first `k` steps of `vs`, its weight
in `walkGraphAt G hbin vs k` equals `G.weight u v`. -/
public theorem walkGraphAt_weight_of_not_used {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) (k : ℕ) {u v : N}
    (hnot : ∀ j (hj : j + 1 < vs.length), j < k →
      ¬ ((u = vs[j]'(Nat.lt_of_succ_lt hj) ∧ v = vs[j + 1]'hj) ∨
         (u = vs[j + 1]'hj ∧ v = vs[j]'(Nat.lt_of_succ_lt hj)))) :
    (walkGraphAt G hbin vs k).1.weight u v = G.weight u v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [walkGraphAt]
    split_ifs with h
    · rw [flipEdge_weight_ne _ _ (hnot k h (Nat.lt_succ_self k))]
      exact ih (fun j hj hjk ↦ hnot j hj (Nat.lt_succ_of_lt hjk))
    · exact ih (fun j hj hjk ↦ hnot j hj (Nat.lt_succ_of_lt hjk))

/-- If an undirected edge `{u, v}` appears at step `r < k` of `vs` and nowhere else before `k`,
then its weight in `walkGraphAt G hbin vs k` equals `3 - G.weight u v`. -/
public theorem walkGraphAt_weight_of_used_once {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) (k r : ℕ) (hr : r + 1 < vs.length) (hrk : r < k)
    {u v : N} (hadj : G.graph.Adj u v)
    (hmatch : (u = vs[r]'(Nat.lt_of_succ_lt hr) ∧ v = vs[r + 1]'hr) ∨
              (u = vs[r + 1]'hr ∧ v = vs[r]'(Nat.lt_of_succ_lt hr)))
    (hother : ∀ j (hj : j + 1 < vs.length), j < k → j ≠ r →
      ¬ ((u = vs[j]'(Nat.lt_of_succ_lt hj) ∧ v = vs[j + 1]'hj) ∨
         (u = vs[j + 1]'hj ∧ v = vs[j]'(Nat.lt_of_succ_lt hj)))) :
    (walkGraphAt G hbin vs k).1.weight u v = 3 - G.weight u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [walkGraphAt]
    split_ifs with h
    · by_cases hkr : k = r
      · subst hkr
        have hprev : (walkGraphAt G hbin vs k).1.weight u v = G.weight u v :=
          walkGraphAt_weight_of_not_used G hbin vs k
            (fun j hj hjk ↦ hother j hj (Nat.lt_succ_of_lt hjk) (by omega))
        have hadj' : (walkGraphAt G hbin vs k).1.graph.Adj u v := by
          rw [walkGraphAt_graph]; exact hadj
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [flipEdge_weight_self _ _ hadj', hprev]
        · rw [(flipEdge _ _ _ _).weight_symm, flipEdge_weight_self _ _ hadj'.symm,
            (walkGraphAt G hbin vs k).1.weight_symm, hprev]
      · rw [flipEdge_weight_ne _ _ (hother k h (Nat.lt_succ_self k) hkr)]
        exact ih (by omega) (fun j hj hjk hjr ↦ hother j hj (Nat.lt_succ_of_lt hjk) hjr)
    · exact ih (by omega) (fun j hj hjk hjr ↦ hother j hj (Nat.lt_succ_of_lt hjk) hjr)

/-! ### General Single-Soliton Trail Constructor -/

/-- Build the `List (Configuration N 1)` associated with a vertex sequence `vs` of length `L + 1`
(appending the final `.wait 0` configuration at index `L + 1`). -/
public noncomputable def buildSingleTrail {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) : List (Configuration N 1) :=
  (List.finRange vs.length).map (fun k ↦ ⟨(walkGraphAt G hbin vs k.val).1, fun _ ↦ .node vs[k.val]⟩)
    ++ [⟨(walkGraphAt G hbin vs (vs.length - 1)).1, fun _ ↦ .wait 0⟩]

/-- Length of `buildSingleTrail`. -/
public theorem buildSingleTrail_length {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) :
    (buildSingleTrail G hbin vs).length = vs.length + 1 := by
  simp [buildSingleTrail]

/-- Element of `buildSingleTrail` for `j < vs.length`. -/
public theorem buildSingleTrail_getElem_lt {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) {j : ℕ} (hj : j < vs.length) :
    (buildSingleTrail G hbin vs)[j]'(by rw [buildSingleTrail_length]; omega) =
      ⟨(walkGraphAt G hbin vs j).1, fun _ ↦ .node (vs[j]'hj)⟩ := by
  simp [buildSingleTrail, List.getElem_append_left, hj]

/-- Last element of `buildSingleTrail` (at index `vs.length`). -/
public theorem buildSingleTrail_getElem_last {N : Type*} (G : WeightedGraph N)
    (hbin : G.IsBinaryWeighted) (vs : List N) :
    (buildSingleTrail G hbin vs)[vs.length]'(by rw [buildSingleTrail_length]; omega) =
      ⟨(walkGraphAt G hbin vs (vs.length - 1)).1, fun _ ↦ .wait 0⟩ := by
  simp [buildSingleTrail, List.getElem_append_right]

/-- General constructor: any valid non-backtracking vertex sequence `vs` from `e₁` to `e₂` with
interior intermediate nodes and dynamically alternating weights yields a total legal single-soliton
configuration trail for `Burst.single (e₁, e₂)`. -/
public theorem singleTrail_of_dynamicWalk {N : Type*} {G : WeightedGraph N}
    (hbin : G.IsBinaryWeighted) {e₁ e₂ : N}
    (vs : List N) (hlen : 2 ≤ vs.length)
    (hfirst : vs[0]'(by omega) = e₁)
    (hlast : vs[vs.length - 1]'(by omega) = e₂)
    (hint : ∀ j (hj : j < vs.length), 0 < j → j + 1 < vs.length → G.IsInterior (vs[j]'hj))
    (hadj : ∀ j (hj : j + 1 < vs.length),
      G.graph.Adj (vs[j]'(Nat.lt_of_succ_lt hj)) (vs[j + 1]'hj))
    (hnoback : ∀ j (hj : j + 2 < vs.length),
      vs[j + 2]'hj ≠ vs[j]'(by omega))
    (halt : ∀ j (hj : j + 2 < vs.length),
      (walkGraphAt G hbin vs j).1.weight (vs[j]'(by omega)) (vs[j + 1]'(by omega)) ≠
      (walkGraphAt G hbin vs (j + 1)).1.weight (vs[j + 1]'(by omega)) (vs[j + 2]'hj)) :
    IsTotalLegalConfigTrail G (Burst.single (e₁, e₂)) (buildSingleTrail G hbin vs) := by
  set C := buildSingleTrail G hbin vs
  have hClen : C.length = vs.length + 1 := buildSingleTrail_length G hbin vs
  have hC_lt : ∀ j (hj : j < vs.length) (hjC : j < C.length),
      C[j]'hjC = ⟨(walkGraphAt G hbin vs j).1, fun _ ↦ .node (vs[j]'hj)⟩ :=
    fun j hj _ ↦ buildSingleTrail_getElem_lt G hbin vs hj
  have hC_last : ∀ (hjC : vs.length < C.length),
      C[vs.length]'hjC = ⟨(walkGraphAt G hbin vs (vs.length - 1)).1, fun _ ↦ .wait 0⟩ :=
    fun _ ↦ buildSingleTrail_getElem_last G hbin vs
  rw [isTotalLegalConfigTrail_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- `IsConfigTrail`
    refine {
      nonempty := by omega
      all_config := fun c hc ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [isConfigurationFor_iff]
        by_cases hlt : j < vs.length
        · rw [hC_lt j hlt hj]
          exact ⟨walkGraphAt_graph G hbin vs j, (walkGraphAt G hbin vs j).2⟩
        · have hj_eq : j = vs.length := by omega
          subst hj_eq
          rw [hC_last hj]
          exact ⟨walkGraphAt_graph G hbin vs _, (walkGraphAt G hbin vs _).2⟩
      init := by
        rw [hC_lt 0 (by omega) (by omega)]
        apply Configuration.ext
        · rfl
        · funext i
          fin_cases i
          change SolitonPos.node (vs[0]'(by omega)) =
            initialPosMap (Burst.single (e₁, e₂)) ⟨0, (Burst.single (e₁, e₂)).length_pos⟩
          rw [initialPosMap_zero, Burst.single_symbol, hfirst]
      step_one := fun h1 ↦ by
        rw [hC_lt 0 (by omega) _, hC_lt 1 (by omega) h1]
        refine ⟨?_, ?_, ?_⟩
        · rw [isPotentialSuccessor_iff]
          intro i
          fin_cases i
          exact Or.inl ⟨vs[1]'(by omega), hadj 0 (by omega), rfl⟩
        · intro i v _
          exact ⟨vs[1]'(by omega), rfl⟩
        · have h1_eq : (walkGraphAt G hbin vs 1).1 =
              flipEdge G hbin (vs[0]'(by omega)) (vs[1]'(by omega)) := by
            simp [walkGraphAt, show (1 : ℕ) < vs.length by omega]
          rw [h1_eq]
          exact isWeightUpdate_flipEdge_single G hbin _ _
      step_ge_two := fun j hj hj2 ↦ by
        have hj1_lt : j - 1 < vs.length := by omega
        have hj2_lt : j - 2 < vs.length := by omega
        rw [hC_lt (j - 2) hj2_lt _, hC_lt (j - 1) hj1_lt _]
        have hnotfin : ¬ IsFinalPosMap (fun _ : Fin 1 ↦ SolitonPos.node (vs[j - 1]'hj1_lt)) := by
          intro hf
          have h0 := (isFinalPosMap_iff _).mp hf 0
          cases h0
        by_cases hjlt : j < vs.length
        · -- Interior step `j < vs.length`.
          rw [hC_lt j hjlt hj]
          have hj_int : G.IsInterior (vs[j - 1]'hj1_lt) := hint (j - 1) hj1_lt (by omega) (by omega)
          have hadj_j : G.graph.Adj (vs[j - 1]'hj1_lt) (vs[j]'hjlt) := by
            have := hadj (j - 1) (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
          refine ⟨hnotfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [isPotentialSuccessor_iff]
            intro i
            fin_cases i
            exact Or.inl ⟨vs[j]'hjlt, hadj_j, rfl⟩
          · intro i v _ _ hw1
            cases hw1
          · intro i v hv hex _ _
            cases hv
            exact False.elim (G.not_isExterior_and_isInterior _ ⟨hex, hj_int⟩)
          · intro i u v w hu hv _ hw
            cases hu; cases hv; cases hw
            have := halt (j - 2) (by omega)
            have he1 : j - 2 + 1 = j - 1 := by omega
            have he2 : j - 2 + 2 = j := by omega
            simpa only [he1, he2] using this
          · intro i _
            constructor
            · intro heq
              exact G.graph.ne_of_adj hadj_j (SolitonPos.node.inj heq).symm
            · intro heq
              have hne := hnoback (j - 2) (by omega)
              have he2 : j - 2 + 2 = j := by omega
              exact hne (by simpa only [he2] using SolitonPos.node.inj heq)
          · have hstep_eq : (walkGraphAt G hbin vs j).1 =
                flipEdge (walkGraphAt G hbin vs (j - 1)).1 (walkGraphAt G hbin vs (j - 1)).2
                  (vs[j - 1]'hj1_lt) (vs[j]'hjlt) := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              simp [walkGraphAt, hjlt]
            dsimp only
            rw [hstep_eq]
            exact isWeightUpdate_flipEdge_single _ _ _ _
        · -- Final exit step `j = vs.length`.
          have hj_eq : j = vs.length := by omega
          subst hj_eq
          rw [hC_last hj]
          have hvlast : vs[vs.length - 1]'hj1_lt = e₂ := hlast
          refine ⟨hnotfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [isPotentialSuccessor_iff]
            intro i
            fin_cases i
            exact Or.inr ⟨by rw [Burst.single_symbol]; exact hvlast, rfl⟩
          · intro i v _ _ hw1
            cases hw1
          · intro _ _ _ _ _ _
            rfl
          · intro _ _ _ _ _ _ _ hw
            cases hw
          · intro _ hne
            exact False.elim (hne rfl)
          · exact isWeightUpdate_exit_single _ _
    }
  · -- `IsLegalTrail` (vacuous for `m = 1`!).
    rw [isLegalTrail_iff]
    intro j hj hj1
    refine ⟨fun i i' _ hne _ _ ↦ by fin_cases i; fin_cases i'; exact absurd rfl hne, ?_⟩
    intro i i' u v hu hv hadj_uv
    fin_cases i
    fin_cases i'
    rw [hu] at hv
    cases hv
    exact False.elim (G.graph.loopless.irrefl u hadj_uv)
  · -- `IsTotalTrail`
    rw [isTotalTrail_iff]
    have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨hne, ?_⟩
    rw [List.getLast_eq_getElem]
    have hidx : C.length - 1 = vs.length := by omega
    have hget : C[C.length - 1]'(by omega) = C[vs.length]'(by omega) := by
      simp only [hidx]
    rw [hget, hC_last (by omega)]
    rw [isFinalPosMap_iff]
    intro i
    rfl

/-! ### Simple Alternating Paths -/

/-- A simple alternating path `vs` in `G` is a `Nodup` list of length `≥ 2` of consecutive
adjacent vertices whose consecutive edge weights alternate, starting at an exterior node `e₁`. -/
public structure IsAltSimplePath {N : Type*} (G : WeightedGraph N) (vs : List N) : Prop where
  /-- Length at least 2. -/
  length_ge_two : 2 ≤ vs.length
  /-- All vertices are distinct. -/
  nodup : vs.Nodup
  /-- The starting vertex is exterior. -/
  first_exterior : G.IsExterior (vs[0]'(by omega))
  /-- Consecutive vertices are adjacent in `G`. -/
  adj : ∀ j (hj : j + 1 < vs.length),
    G.graph.Adj (vs[j]'(Nat.lt_of_succ_lt hj)) (vs[j + 1]'hj)
  /-- Consecutive edge weights alternate. -/
  alt : ∀ j (hj : j + 2 < vs.length),
    G.weight (vs[j]'(by omega)) (vs[j + 1]'(by omega)) ≠
    G.weight (vs[j + 1]'(by omega)) (vs[j + 2]'hj)

/-- In a `Nodup` vertex list `vs`, distinct step indices give distinct unordered edges. -/
public theorem nodup_step_edges_disjoint {N : Type*} {vs : List N} (hnodup : vs.Nodup)
    {j k : ℕ} (hj : j + 1 < vs.length) (hk : k + 1 < vs.length) (hjk : j ≠ k) :
    ¬ ((vs[k]'(Nat.lt_of_succ_lt hk) = vs[j]'(Nat.lt_of_succ_lt hj) ∧
        vs[k + 1]'hk = vs[j + 1]'hj) ∨
       (vs[k]'(Nat.lt_of_succ_lt hk) = vs[j + 1]'hj ∧
        vs[k + 1]'hk = vs[j]'(Nat.lt_of_succ_lt hj))) := by
  rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
  · have := (List.Nodup.getElem_inj_iff hnodup).mp h1
    exact hjk this.symm
  · have := (List.Nodup.getElem_inj_iff hnodup).mp h1
    have := (List.Nodup.getElem_inj_iff hnodup).mp h2
    omega

/-- Every simple alternating path `vs` from exterior `e₁` to exterior `e₂` induces a total legal
single-soliton configuration trail whose final graph flips exactly the edges of `vs`. -/
public theorem singleTrail_of_isAltSimplePath {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) {vs : List N} (hp : IsAltSimplePath G vs) :
    IsTotalLegalConfigTrail G
      (Burst.single (vs[0]'(by have := hp.length_ge_two; omega),
                     vs[vs.length - 1]'(by have := hp.length_ge_two; omega)))
      (buildSingleTrail G hG.isBinaryWeighted vs) := by
  have hlen := hp.length_ge_two
  have hbin := hG.isBinaryWeighted
  have := hG.finite_nodes
  apply singleTrail_of_dynamicWalk hbin vs hlen rfl rfl
  · -- Intermediate nodes are interior (degree ≥ 2 since they have two distinct neighbors on `vs`).
    intro j hj hj0 hj1
    rcases hG.isExterior_or_isInterior (vs[j]'hj) with hex | hint
    · exfalso
      have huniq := (G.isExterior_iff_existsUnique_adj (vs[j]'hj)).mp hex
      have hprev : G.graph.Adj (vs[j]'hj) (vs[j - 1]'(by omega)) := by
        have := (hp.adj (j - 1) (by omega)).symm
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
      have hnext : G.graph.Adj (vs[j]'hj) (vs[j + 1]'hj1) := hp.adj j hj1
      have heq := huniq.unique hprev hnext
      have := (List.Nodup.getElem_inj_iff hp.nodup).mp heq
      omega
    · exact hint
  · exact hp.adj
  · intro j hj heq
    have := (List.Nodup.getElem_inj_iff hp.nodup).mp heq
    omega
  · -- Because `vs` is `Nodup`, edge `{vs[k], vs[k+1]}` has not been flipped before step `k`.
    intro j hj
    have hw1 : (walkGraphAt G hbin vs j).1.weight (vs[j]'(by omega)) (vs[j + 1]'(by omega)) =
        G.weight (vs[j]'(by omega)) (vs[j + 1]'(by omega)) := by
      apply walkGraphAt_weight_of_not_used
      intro k hk hkj
      exact nodup_step_edges_disjoint hp.nodup hk (by omega) (by omega)
    have hw2 : (walkGraphAt G hbin vs (j + 1)).1.weight (vs[j + 1]'(by omega)) (vs[j + 2]'hj) =
        G.weight (vs[j + 1]'(by omega)) (vs[j + 2]'hj) := by
      apply walkGraphAt_weight_of_not_used
      intro k hk hkj
      exact nodup_step_edges_disjoint hp.nodup hk hj (by omega)
    rw [hw1, hw2]
    exact hp.alt j hj

/-- Final graph of `buildSingleTrail` on a `Nodup` alternating path flips every edge of `vs`
and leaves all other edges unchanged. -/
public theorem result_of_isAltSimplePath {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) {vs : List N} (hp : IsAltSimplePath G vs) :
    let G' := (walkGraphAt G hG.isBinaryWeighted vs (vs.length - 1)).1
    G' ∈ result G (Burst.single (vs[0]'(by have := hp.length_ge_two; omega),
                                 vs[vs.length - 1]'(by have := hp.length_ge_two; omega))) ∧
    G'.graph = G.graph ∧
    (∀ j (hj : j + 1 < vs.length),
      G'.weight (vs[j]'(Nat.lt_of_succ_lt hj)) (vs[j + 1]'hj) =
        3 - G.weight (vs[j]'(Nat.lt_of_succ_lt hj)) (vs[j + 1]'hj)) ∧
    (∀ u v,
      (∀ j (hj : j + 1 < vs.length),
        ¬ ((u = vs[j]'(Nat.lt_of_succ_lt hj) ∧ v = vs[j + 1]'hj) ∨
           (u = vs[j + 1]'hj ∧ v = vs[j]'(Nat.lt_of_succ_lt hj)))) →
      G'.weight u v = G.weight u v) := by
  have hlen := hp.length_ge_two
  have hbin := hG.isBinaryWeighted
  have htot := singleTrail_of_isAltSimplePath hG hp
  set C := buildSingleTrail G hbin vs
  have hClen : C.length = vs.length + 1 := buildSingleTrail_length G hbin vs
  have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨?_, walkGraphAt_graph G hbin vs _, ?_, ?_⟩
  · rw [mem_result_iff]
    refine ⟨C, htot, hne, ?_⟩
    rw [List.getLast_eq_getElem]
    have hidx : C.length - 1 = vs.length := by omega
    have hget : C[C.length - 1]'(by omega) = C[vs.length]'(by omega) := by simp only [hidx]
    rw [hget, buildSingleTrail_getElem_last]
  · intro j hj
    exact walkGraphAt_weight_of_used_once G hbin vs (vs.length - 1) j hj (by omega)
      (hp.adj j hj) (Or.inl ⟨rfl, rfl⟩)
      (fun k hk _ hkj ↦ nodup_step_edges_disjoint hp.nodup hk hj hkj)
  · intro u v hnot
    exact walkGraphAt_weight_of_not_used G hbin vs (vs.length - 1)
      (fun j hj _ ↦ hnot j hj)

/-! ### Single-Soliton Trail Structural Extractor -/

/-- Structural extraction from any total legal single-soliton configuration trail:
gives the sequence of nodes `v : Fin (C.length - 1) → N` traversed before exiting at step
`C.length - 1`, together with adjacency, non-backtracking, interiority, and dynamic alternation. -/
public theorem singleTrail_extract {N : Type*} {G : WeightedGraph N} (hG : G.IsSolitonGraph)
    {e₁ e₂ : N}
    {C : List (Configuration N 1)}
    (htot : IsTotalLegalConfigTrail G (Burst.single (e₁, e₂)) C) :
    ∃ (hlen : 3 ≤ C.length) (v : ∀ j, j + 1 < C.length → N),
      (∀ j (hj : j + 1 < C.length), (C[j]'(Nat.lt_of_succ_lt hj)).pos 0 = .node (v j hj)) ∧
      (C[C.length - 1]'(by omega)).pos 0 = .wait 0 ∧
      v 0 (by omega) = e₁ ∧
      v (C.length - 2) (by omega) = e₂ ∧
      (∀ j (hj : j + 1 < C.length), 0 < j → j + 2 < C.length → G.IsInterior (v j hj)) ∧
      (∀ j (hj : j + 2 < C.length),
        G.graph.Adj (v j (by omega)) (v (j + 1) hj)) ∧
      (∀ j (hj : j + 3 < C.length),
        v (j + 2) (by omega) ≠ v j (by omega)) ∧
      (∀ j (hj : j + 3 < C.length),
        (C[j]'(by omega)).graph.weight (v j (by omega)) (v (j + 1) (by omega)) ≠
        (C[j + 1]'(by omega)).graph.weight (v (j + 1) (by omega)) (v (j + 2) (by omega))) := by
  have := hG.finite_nodes
  rcases (isTotalLegalConfigTrail_iff _ _ _).mp htot with ⟨hC, _, htot_ex⟩
  rcases (isTotalTrail_iff C).mp htot_ex with ⟨hne, hfin⟩
  have hC0 : (C[0]'hC.nonempty).pos 0 = .node e₁ := by
    rw [hC.init]
    change initialPosMap (Burst.single (e₁, e₂)) ⟨0, (Burst.single (e₁, e₂)).length_pos⟩ = .node e₁
    rw [initialPosMap_zero, Burst.single_symbol]
  have hClast : (C[C.length - 1]'(by have := hC.nonempty; omega)).pos 0 = .wait 0 := by
    have hlast_eq : C[C.length - 1]'(by have := hC.nonempty; omega) = C.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    rw [hlast_eq]
    exact (isFinalPosMap_iff _).mp hfin 0
  have hlen2 : 2 ≤ C.length := by
    by_contra hlt
    have hlen1 : C.length = 1 := by have := hC.nonempty; omega
    have h0eq : C[C.length - 1]'(by omega) = C[0]'hC.nonempty := by simp [hlen1]
    rw [h0eq, hC0] at hClast
    cases hClast
  have hC1_node : ∃ u, (C[1]'(by omega)).pos 0 = .node u :=
    (hC.step_one (by omega)).2.1 0 e₁ hC0
  have hlen3 : 3 ≤ C.length := by
    by_contra hlt
    have hlen2' : C.length = 2 := by omega
    obtain ⟨u, hu⟩ := hC1_node
    have h1eq : C[C.length - 1]'(by omega) = C[1]'(by omega) := by simp [hlen2']
    rw [h1eq, hu] at hClast
    cases hClast
  -- Every index `j < C.length - 1` has `C[j].pos 0 = .node _` because `C[j].pos` is not final
  -- and can never enter `.wait (t + 1)` from a node.
  have hall_node :
      ∀ j (hj : j + 1 < C.length), ∃ x, (C[j]'(Nat.lt_of_succ_lt hj)).pos 0 = .node x := by
    intro j
    induction j with
    | zero => intro _; exact ⟨e₁, hC0⟩
    | succ j ih =>
      intro hj
      obtain ⟨x, hx⟩ := ih (by omega)
      by_cases h0 : j = 0
      · subst h0
        exact hC1_node
      · have hnotfin : ¬ IsFinalPosMap (C[j + 1]'(Nat.lt_of_succ_lt hj)).pos :=
          (hC.step_ge_two (j + 2) (by omega) (by omega)).1
        have hp := (isPotentialSuccessor_iff G (Burst.single (e₁, e₂)) _ _).mp
          (hC.potentialSuccessor_step (Nat.lt_of_succ_lt hj) (by omega)) 0
        simp only [Nat.add_sub_cancel] at hp
        rw [hx] at hp
        rcases hp with ⟨w, _, hw⟩ | ⟨_, hw0⟩
        · exact ⟨w, hw⟩
        · exfalso
          apply hnotfin
          rw [isFinalPosMap_iff]
          intro i
          fin_cases i
          exact hw0
  choose v hv using hall_node
  refine ⟨hlen3, v, hv, hClast, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hv 0 (by omega)).symm.trans hC0
    cases this; rfl
  · -- At `j = C.length - 2`, moving to `.wait 0` forces `v (C.length - 2) = e₂`.
    have hp := (isPotentialSuccessor_iff G (Burst.single (e₁, e₂)) _ _).mp
      (hC.potentialSuccessor_step (j := C.length - 1) (by omega) (by omega)) 0
    have heq_sub : C.length - 1 - 1 = C.length - 2 := by omega
    have hv_prev :
        (C[C.length - 1 - 1]'(by omega)).pos 0 = .node (v (C.length - 2) (by omega)) := by
      simpa only [heq_sub] using hv (C.length - 2) (by omega)
    rw [hv_prev, hClast] at hp
    rcases hp with ⟨_, _, hcon⟩ | ⟨he2, _⟩
    · cases hcon
    · rw [Burst.single_symbol] at he2
      exact he2
  · -- Every intermediate vertex `v j` (`0 < j < C.length - 2`) is interior.
    intro j hj hj0 hj2
    rcases hG.isExterior_or_isInterior (v j hj) with hex | hint
    · exfalso
      have hstep := hC.step_ge_two (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hprev : (C[j - 1]'(by omega)).pos 0 = .node (v (j - 1) (by omega)) :=
        hv (j - 1) (by omega)
      have hcur : (C[j]'(Nat.lt_of_succ_lt hj)).pos 0 = .node (v j hj) := hv j hj
      have hnxt : (C[j + 1]'hj).pos 0 = .node (v (j + 1) (by omega)) := hv (j + 1) (by omega)
      have h1 : G.graph.Adj (v (j - 1) (by omega)) (v j hj) :=
        (hC.potentialSuccessor_step (Nat.lt_of_succ_lt hj) (by omega)).adj_of_node_node hprev hcur
      have h2 : G.graph.Adj (v j hj) (v (j + 1) (by omega)) :=
        (hC.potentialSuccessor_step hj (by omega)).adj_of_node_node hcur hnxt
      have huniq := (G.isExterior_iff_existsUnique_adj (v j hj)).mp hex
      have heq_nb : v (j + 1) (by omega) = v (j - 1) (by omega) := huniq.unique h2 h1.symm
      have hne_prev := (hstep.2.2.2.2.2.1 0 (by rw [hnxt]; intro h; cases h)).2
      have hsub2 : j + 1 - 2 = j - 1 := by omega
      have hprev' : (C[j + 1 - 2]'(by omega)).pos 0 = .node (v (j - 1) (by omega)) := by
        simpa only [hsub2] using hprev
      rw [hnxt, hprev', heq_nb] at hne_prev
      exact hne_prev rfl
    · exact hint
  · -- Consecutive adjacency.
    intro j hj
    have hcur := hv j (by omega)
    have hnxt := hv (j + 1) hj
    have hp := hC.potentialSuccessor_step (j := j + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hp
    exact hp.adj_of_node_node hcur hnxt
  · -- Non-backtracking.
    intro j hj heq
    have hstep := hC.step_ge_two (j + 2) (by omega) (by omega)
    have hne := (hstep.2.2.2.2.2.1 0 (by rw [hv (j + 2) (by omega)]; intro h; cases h)).2
    have hsub2 : j + 2 - 2 = j := by omega
    have h0' : (C[j + 2 - 2]'(by omega)).pos 0 = .node (v j (by omega)) := by
      simpa only [hsub2] using hv j (by omega)
    rw [hv (j + 2) (by omega), h0', heq] at hne
    exact hne rfl
  · -- Dynamic weight alternation.
    intro j hj
    have hstep := hC.step_ge_two (j + 2) (by omega) (by omega)
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : j + 2 - 2 = j := by omega
    have h0' : (C[j + 2 - 2]'(by omega)).pos 0 = .node (v j (by omega)) := by
      simpa only [hsub2] using hv j (by omega)
    have h1' : (C[j + 2 - 1]'(by omega)).pos 0 = .node (v (j + 1) (by omega)) := by
      simpa only [hsub1] using hv (j + 1) (by omega)
    have h2' : (C[j + 2]'(by omega)).pos 0 = .node (v (j + 2) (by omega)) := hv (j + 2) (by omega)
    -- `v (j + 1)` is interior because `0 < j + 1` and `(j + 1) + 2 < C.length`.
    have hint1 : G.IsInterior (v (j + 1) (by omega)) := by
      rcases hG.isExterior_or_isInterior (v (j + 1) (by omega)) with hex | hint
      · exfalso
        have h1 : G.graph.Adj (v j (by omega)) (v (j + 1) (by omega)) := by
          have hp := hC.potentialSuccessor_step (j := j + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hp
          exact hp.adj_of_node_node (hv j (by omega)) (hv (j + 1) (by omega))
        have h2 : G.graph.Adj (v (j + 1) (by omega)) (v (j + 2) (by omega)) := by
          have hp := hC.potentialSuccessor_step (j := j + 2) (by omega) (by omega)
          have hcur : (C[j + 2 - 1]'(by omega)).pos 0 = .node (v (j + 1) (by omega)) := h1'
          exact hp.adj_of_node_node hcur h2'
        have huniq := (G.isExterior_iff_existsUnique_adj (v (j + 1) (by omega))).mp hex
        have heq_nb : v (j + 2) (by omega) = v j (by omega) := huniq.unique h2 h1.symm
        have hne := (hstep.2.2.2.2.2.1 0 (by rw [h2']; intro h; cases h)).2
        rw [h2', h0', heq_nb] at hne
        exact hne rfl
      · exact hint
    have hw := hstep.2.2.2.2.1 0 (v j (by omega)) (v (j + 1) (by omega)) (v (j + 2) (by omega))
      h0' h1' hint1 h2'
    simpa only [hsub1, hsub2] using hw

/-- If a single-soliton configuration trail `C` follows vertex sequence `vs` and then exits, its
final graph equals `(walkGraphAt G hbin vs (vs.length - 1)).1`. -/
public theorem last_graph_eq_walkGraphAt {N : Type*} {G : WeightedGraph N}
    (hbin : G.IsBinaryWeighted) {e₁ e₂ : N} {C : List (Configuration N 1)}
    (hC : IsConfigTrail G (Burst.single (e₁, e₂)) C)
    (vs : List N) (hlen : C.length = vs.length + 1)
    (hpos : ∀ j (hj : j < vs.length), (C[j]'(by omega)).pos 0 = .node (vs[j]'hj))
    (hpos_last : (C[vs.length]'(by omega)).pos 0 = .wait 0) :
    ∀ hne : C ≠ [], (C.getLast hne).graph = (walkGraphAt G hbin vs (vs.length - 1)).1 := by
  have hstep : ∀ j (hj : j < vs.length),
      (C[j]'(by omega)).graph = (walkGraphAt G hbin vs j).1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hC.init, walkGraphAt_zero]
    | succ j ih =>
      intro hj
      have hupd := hC.weightUpdate_step (j := j + 1) (by omega) (Nat.succ_pos j)
      simp only [Nat.add_sub_cancel] at hupd
      have hp1 : (C[j]'(by omega)).pos = fun _ ↦ .node (vs[j]'(Nat.lt_of_succ_lt hj)) := by
        funext i; have : i = 0 := Fin.eq_zero i; subst this; exact hpos j (Nat.lt_of_succ_lt hj)
      have hp2 : (C[j + 1]'(by omega)).pos = fun _ ↦ .node (vs[j + 1]'hj) := by
        funext i; have : i = 0 := Fin.eq_zero i; subst this; exact hpos (j + 1) hj
      rw [ih (Nat.lt_of_succ_lt hj), hp1, hp2] at hupd
      rw [walkGraphAt_succ G hbin vs hj]
      exact hupd.unique (isWeightUpdate_flipEdge_single _ _ _ _)
  intro hne
  rw [List.getLast_eq_getElem]
  have hvs_pos : 0 < vs.length := by
    by_contra h0
    have hz : vs.length = 0 := by omega
    have hC0 : (C[0]'(by omega)).pos 0 = .node e₁ := by
      rw [hC.init]
      change initialPosMap (Burst.single (e₁, e₂)) ⟨0, (Burst.single (e₁, e₂)).length_pos⟩ = _
      rw [initialPosMap_zero, Burst.single_symbol]
    have hlast0 : (C[0]'(by omega)).pos 0 = .wait 0 := by simpa [hz] using hpos_last
    rw [hC0] at hlast0; cases hlast0
  have hupd := hC.weightUpdate_step (j := vs.length) (by omega) hvs_pos
  have hp1 : (C[vs.length - 1]'(by omega)).pos =
      fun _ ↦ .node (vs[vs.length - 1]'(by omega)) := by
    funext i; have : i = 0 := Fin.eq_zero i; subst this; exact hpos (vs.length - 1) (by omega)
  have hp2 : (C[vs.length]'(by omega)).pos = fun _ ↦ .wait 0 := by
    funext i; have : i = 0 := Fin.eq_zero i; subst this; exact hpos_last
  rw [hstep (vs.length - 1) (by omega), hp1, hp2] at hupd
  have hlast_eq : (C[vs.length]'(by omega)).graph =
      (walkGraphAt G hbin vs (vs.length - 1)).1 :=
    hupd.unique (isWeightUpdate_exit_single _ _)
  have hidx : C.length - 1 = vs.length := by omega
  simpa only [hidx] using hlast_eq

/-- If edge `{u, w}` is never traversed between steps `t₁` and `t₂` of a single-soliton trail,
its weight at `t₂` equals its weight at `t₁`. -/
public theorem singleTrail_weight_between {N : Type*} {G : WeightedGraph N} {e₁ e₂ : N}
    {C : List (Configuration N 1)} (hC : IsConfigTrail G (Burst.single (e₁, e₂)) C)
    (v : ∀ j, j + 1 < C.length → N)
    (hv : ∀ j (hj : j + 1 < C.length), (C[j]'(Nat.lt_of_succ_lt hj)).pos 0 = .node (v j hj))
    {t₁ t₂ : ℕ} (ht₂ : t₂ + 1 < C.length) (hle : t₁ ≤ t₂) {u w : N}
    (hnot : ∀ j (hj : t₁ ≤ j ∧ j < t₂),
      ¬ ((u = v j (by omega) ∧ w = v (j + 1) (by omega)) ∨
         (u = v (j + 1) (by omega) ∧ w = v j (by omega)))) :
    (C[t₂]'(Nat.lt_of_succ_lt ht₂)).graph.weight u w =
      (C[t₁]'(by omega)).graph.weight u w := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := Nat.le_zero.mp hle
    subst this; rfl
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hupd := (isWeightUpdate_iff _ _ _ _).mp
        (hC.weightUpdate_step (j := t₂ + 1) (Nat.lt_of_succ_lt ht₂) (Nat.succ_pos t₂))
      simp only [Nat.add_sub_cancel] at hupd
      have hnc : ¬ ((∃ i : Fin 1,
          ((C[t₂]'(by omega)).pos i = .node u ∧
            (C[t₂ + 1]'(Nat.lt_of_succ_lt ht₂)).pos i = .node w) ∨
          ((C[t₂]'(by omega)).pos i = .node w ∧
            (C[t₂ + 1]'(Nat.lt_of_succ_lt ht₂)).pos i = .node u)) ∧
          (C[t₂]'(by omega)).graph.graph.Adj u w) := by
        rintro ⟨⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, _⟩
        · have hi : i = 0 := Fin.eq_zero i; subst hi
          rw [hv t₂ (by omega)] at h1; rw [hv (t₂ + 1) ht₂] at h2
          exact hnot t₂ ⟨by omega, Nat.lt_succ_self t₂⟩
            (Or.inl ⟨(SolitonPos.node.inj h1).symm, (SolitonPos.node.inj h2).symm⟩)
        · have hi : i = 0 := Fin.eq_zero i; subst hi
          rw [hv t₂ (by omega)] at h1; rw [hv (t₂ + 1) ht₂] at h2
          exact hnot t₂ ⟨by omega, Nat.lt_succ_self t₂⟩
            (Or.inr ⟨(SolitonPos.node.inj h2).symm, (SolitonPos.node.inj h1).symm⟩)
      rw [(hupd.2 u w).2 hnc]
      exact ih (by omega) (by omega) (fun j hj ↦ hnot j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩)

/-- Specialization of `singleTrail_weight_between` from time `0`. -/
public theorem singleTrail_weight_unchanged {N : Type*} {G : WeightedGraph N} {e₁ e₂ : N}
    {C : List (Configuration N 1)} (hC : IsConfigTrail G (Burst.single (e₁, e₂)) C)
    (v : ∀ j, j + 1 < C.length → N)
    (hv : ∀ j (hj : j + 1 < C.length), (C[j]'(Nat.lt_of_succ_lt hj)).pos 0 = .node (v j hj))
    {t : ℕ} (ht : t + 1 < C.length) {u w : N}
    (hnot : ∀ j (hj : j < t),
      ¬ ((u = v j (by omega) ∧ w = v (j + 1) (by omega)) ∨
         (u = v (j + 1) (by omega) ∧ w = v j (by omega)))) :
    (C[t]'(Nat.lt_of_succ_lt ht)).graph.weight u w = G.weight u w := by
  have := singleTrail_weight_between hC v hv ht (Nat.zero_le t) (fun j hj ↦ hnot j hj.2)
  rw [hC.init] at this
  exact this

end Papers.arxiv_2409_06969

end
