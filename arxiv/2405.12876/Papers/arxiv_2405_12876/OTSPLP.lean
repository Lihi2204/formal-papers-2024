module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs
public import Papers.arxiv_2405_12876.MatchingShrink

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12876.DirectedForest
import Papers.arxiv_2405_12876.LPRelaxation
import Papers.arxiv_2405_12876.RootedForest

/-!
# OTSP Split-Terminal LP Reduction, Symmetrized Cut Bound, and Forest Bound

Formalizes the split-terminal reduction for Ordered TSP (`main.tex:300-348`) on the graph
`V ⊕ Fin k`, where each ordered terminal `o_i` has a colocated target copy `Sum.inr (i - 1)`.

## Main definitions

- `otspSplitProj`, `otspSplitSrc`, `otspSplitDst`: split-terminal projection `π : V ⊕ Fin k → V`
  and its `2k` distinct endpoints (`main.tex:300`).
- `otspSymmetrizedVec`: the symmetrized fractional vector `x̂ / 2` on `Sym2 V` (`main.tex:343`).

## Main results

- `otspSplit_distinctEndpoints`: the `2k` split endpoints are pairwise distinct.
- `otsp_split_lp_validity`: every feasible OTSP tour yields a feasible `(LP-kTSPP)` solution on
  `V ⊕ Fin k` of cost at most `tourCost I.cost tour`.
- `minRootedForestCost_otsp_le_lpObj`: `c_T ≤ OPT_LP` on the original graph `V` with terminal set
  `T = {o_1, …, o_k}` (`main.tex:331`).
- `otsp_symmetrized_cut`: `x̂ / 2` is nonnegative, crosses every nontrivial cut `∅ ⊂ U ⊂ V` to
  weight at least `1`, and has cost `OPT_LP / 2` (`main.tex:343-348`).
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section OTSPSplitGraph

/-- Projection `π : V ⊕ Fin k → V` mapping each colocated target copy `Sum.inr i` to `o_{i+1}`
(`main.tex:300`). -/
@[expose] def otspSplitProj {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) :
    V ⊕ Fin k → V
  | Sum.inl v => v
  | Sum.inr i => I.ordered ⟨(i.1 + 1) % k, Nat.mod_lt _ I.hk⟩

/-- Split-terminal source `s'_i = Sum.inl (o_i)` (`main.tex:300`). -/
@[expose] def otspSplitSrc {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) (i : Fin k) :
    V ⊕ Fin k :=
  Sum.inl (I.ordered i)

/-- Split-terminal target `t'_i = Sum.inr i` (`main.tex:300`). -/
@[expose] def otspSplitDst {V : Type*} [Fintype V] {k : ℕ} (_ : OTSPInstance V k) (i : Fin k) :
    V ⊕ Fin k :=
  Sum.inr i

/-- The `2k` endpoints of the OTSP split-terminal graph are pairwise distinct. -/
theorem otspSplit_distinctEndpoints {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) :
    DistinctEndpoints (otspSplitSrc I) (otspSplitDst I) where
  src_injective _ _ h := I.ordered_injective (Sum.inl.inj h)
  dst_injective _ _ h := Sum.inr.inj h
  disjoint _ _ h := by cases h

private theorem sublist_of_cons_sublist_append_cons {V : Type*} {a : V} {l A B : List V}
    (ha : a ∉ A) (hsub : (a :: l).Sublist (A ++ a :: B)) : l.Sublist B := by
  induction A with
  | nil =>
    rw [List.nil_append] at hsub
    cases hsub with
    | cons _ h' => exact (List.sublist_cons_self a l).trans h'
    | cons_cons _ h' => exact h'
  | cons x xs ih =>
    have hxa : x ≠ a := fun h ↦ ha (h ▸ List.mem_cons_self)
    have ha_xs : a ∉ xs := fun h ↦ ha (List.mem_cons_of_mem x h)
    rw [List.cons_append] at hsub
    cases hsub with
    | cons _ h' => exact ih ha_xs h'
    | cons_cons _ _ => exact (hxa rfl).elim

private theorem split_walk_at_sublist {V : Type*} {c : V → V → ℝ} :
    ∀ {l : List V} {a b : V} {rest : List V}, l.Sublist rest →
      ∃ segs : Fin (l.length + 1) → List V,
        (∀ i : Fin (l.length + 1), 2 ≤ (segs i).length) ∧
        (segs ⟨0, Nat.succ_pos _⟩).head? = some a ∧
        (∀ i : Fin l.length, (segs ⟨i.1, by omega⟩).getLast? = some l[i.1] ∧
          (segs ⟨i.1 + 1, by omega⟩).head? = some l[i.1]) ∧
        (segs ⟨l.length, Nat.lt_succ_self _⟩).getLast? = some b ∧
        (∀ v ∈ a :: rest, ∃ i : Fin (l.length + 1), v ∈ (segs i).dropLast) ∧
        ∑ i : Fin (l.length + 1), pathCost c (segs i) = pathCost c (a :: (rest ++ [b]))
  | [], a, b, rest, _ => by
    refine ⟨fun _ ↦ a :: (rest ++ [b]), fun _ ↦ by simp, rfl, fun i ↦ i.elim0, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    · intro v hv
      refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      have hdrop : (a :: (rest ++ [b])).dropLast = a :: rest := by
        change ((a :: rest) ++ [b]).dropLast = a :: rest
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      rwa [hdrop]
    · simp
  | x :: l', a, b, rest, hsub => by
    have hlen_eq : (x :: l').length = l'.length + 1 := rfl
    have hex_split : ∃ R₁ R₂ : List V, rest = R₁ ++ x :: R₂ ∧ l'.Sublist R₂ := by
      induction rest with
      | nil => cases hsub
      | cons y ys ih =>
        cases hsub with
        | cons _ h' =>
          obtain ⟨R₁, R₂, rfl, hl'⟩ := ih h'
          exact ⟨y :: R₁, R₂, rfl, hl'⟩
        | cons_cons _ h' => exact ⟨[], ys, rfl, h'⟩
    obtain ⟨R₁, R₂, rfl, hl'⟩ := hex_split
    obtain ⟨segs', hlen', hh', hmid', hlast', hcov', hcost'⟩ :=
      split_walk_at_sublist (c := c) (a := x) (b := b) hl'
    let seg0 : List V := a :: (R₁ ++ [x])
    let segs : Fin (l'.length + 1 + 1) → List V := fun i ↦
      if h : i.1 = 0 then seg0 else segs' ⟨i.1 - 1, by omega⟩
    refine ⟨segs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [segs]
      split_ifs with h
      · simp [seg0]
      · exact hlen' ⟨i.1 - 1, by omega⟩
    · simp [segs, seg0]
    · intro i
      have hi_lt : i.1 < l'.length + 1 := by omega
      by_cases hi0 : i.1 = 0
      · have h0 : (⟨i.1, by omega⟩ : Fin (l'.length + 1 + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
        have h1 : (⟨i.1 + 1, by omega⟩ : Fin (l'.length + 1 + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [hi0])
        simp only [h0, h1, segs, ↓reduceDIte, Nat.one_ne_zero, Nat.sub_self, seg0]
        refine ⟨?_, ?_⟩
        · rw [List.getLast?_cons_of_ne_nil
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
          simp [hi0]
        · simpa [hi0] using hh'
      · have hne0 : (⟨i.1, by omega⟩ : Fin (l'.length + 1 + 1)).1 ≠ 0 := hi0
        have hne1 : (⟨i.1 + 1, by omega⟩ : Fin (l'.length + 1 + 1)).1 ≠ 0 := by dsimp; omega
        have hi' : i.1 - 1 < l'.length := by omega
        have hm := hmid' ⟨i.1 - 1, hi'⟩
        simp only [segs, hne0, hne1, ↓reduceDIte]
        have hidx2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin (l'.length + 1)) =
            ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx2]
        have hget : (x :: l')[i.1]'(i.2) = l'[i.1 - 1]'hi' := by
          rcases i with ⟨n, hn⟩
          cases n with
          | zero => exact (hi0 rfl).elim
          | succ m => rfl
        simpa [hget] using hm
    · have hne : (l'.length + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
      simpa [segs, hne] using hlast'
    · intro v hv
      simp only [List.mem_cons, List.mem_append] at hv
      rcases hv with hva | hR₁ | hvx | hR₂
      · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        have hdrop : seg0.dropLast = a :: R₁ := by
          change ((a :: R₁) ++ [x]).dropLast = a :: R₁
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
        simp [segs, hdrop, hva]
      · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        have hdrop : seg0.dropLast = a :: R₁ := by
          change ((a :: R₁) ++ [x]).dropLast = a :: R₁
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
        simp [segs, hdrop, hR₁]
      · obtain ⟨j, hj⟩ := hcov' x List.mem_cons_self
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        simpa [segs, hvx] using hj
      · obtain ⟨j, hj⟩ := hcov' v (List.mem_cons_of_mem x hR₂)
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        simpa [segs] using hj
    · change ∑ i : Fin (l'.length + 1 + 1), pathCost c (segs i) = _
      rw [Fin.sum_univ_succ]
      have h0 : segs 0 = seg0 := by simp only [segs, Fin.val_zero, ↓reduceDIte]
      have hsucc : ∀ j : Fin (l'.length + 1), segs j.succ = segs' j := fun j ↦ by
        simp only [segs, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [h0]
      simp_rw [hsucc]
      rw [hcost']
      have heq : a :: (R₁ ++ x :: R₂ ++ [b]) = (a :: R₁) ++ x :: (R₂ ++ [b]) := by
        simp [List.append_assoc]
      rw [heq, pathCost_append c (a :: R₁) (R₂ ++ [b]) x]
      rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **LP validity for OTSP on the split-terminal graph `V ⊕ Fin k`** (`main.tex:300`): every
feasible OTSP tour induces a feasible `(LP-kTSPP)` solution on `V ⊕ Fin k` of cost at most
`tourCost I.cost tour`. -/
theorem otsp_split_lp_validity {k : ℕ} (I : OTSPInstance V k)
    {tour : List V} (htour : IsOTSPTour I.ordered tour) :
    ∃ (x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ) (z : Fin k → V ⊕ Fin k → ℝ),
      IsLPFeasible (otspSplitSrc I) (otspSplitDst I) x z ∧
      lpObj (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) x ≤
        tourCost I.cost tour := by
  classical
  let o := I.ordered
  have hk := I.hk
  obtain ⟨rot, hord⟩ := htour.ordered
  let T₁ : List V := if (List.ofFn o).Sublist (tour.rotate rot)
    then tour.rotate rot else tour.reverse.rotate rot
  have hT₁_sub : (List.ofFn o).Sublist T₁ := by
    dsimp only [T₁]; split_ifs with h
    · exact h
    · exact hord.resolve_left h
  have hT₁_nd : T₁.Nodup := by
    dsimp only [T₁]; split_ifs
    · exact List.nodup_rotate.2 htour.nodup
    · exact List.nodup_rotate.2 (List.nodup_reverse.2 htour.nodup)
  have hT₁_cov : ∀ v : V, v ∈ T₁ := by
    intro v; dsimp only [T₁]; split_ifs
    · exact List.mem_rotate.2 (htour.covers v)
    · exact List.mem_rotate.2 (List.mem_reverse.2 (htour.covers v))
  have hT₁_cost : tourCost I.cost T₁ = tourCost I.cost tour := by
    dsimp only [T₁]; split_ifs
    · exact tourCost_rotate I.cost tour rot
    · rw [tourCost_rotate, tourCost_reverse I.isPseudometric.symm]
  obtain ⟨A, B, hT₁_eq⟩ := List.append_of_mem (hT₁_cov (o ⟨0, hk⟩))
  let T₂ : List V := o ⟨0, hk⟩ :: (B ++ A)
  have hT₂_cost : tourCost I.cost T₂ = tourCost I.cost tour := by
    rw [← hT₁_cost, hT₁_eq, tourCost_append_comm I.cost A (o ⟨0, hk⟩ :: B)]; rfl
  have hT₂_cov : ∀ v : V, v ∈ T₂ := by
    intro v
    have hv := hT₁_cov v
    rw [hT₁_eq, List.mem_append, List.mem_cons] at hv
    simp only [T₂, List.mem_cons, List.mem_append]; tauto
  let l' : List V := List.ofFn fun i : Fin (k - 1) ↦ o ⟨i.1 + 1, by omega⟩
  have hl'_len : l'.length + 1 = k := by simp [l']; omega
  have hl'_eq : List.ofFn o = o ⟨0, hk⟩ :: l' := by
    refine List.ext_getElem (by simp [l']; omega) fun idx h1 h2 ↦ ?_
    cases idx with
    | zero => simp
    | succ m => simp [l']
  have hl'_get : ∀ i : Fin l'.length, l'[i.1] = o ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    simp [l']
  have ho0_notA : o ⟨0, hk⟩ ∉ A := by
    rw [hT₁_eq, List.nodup_append] at hT₁_nd
    intro hA; exact hT₁_nd.2.2 _ hA _ List.mem_cons_self rfl
  have hl'_sub : l'.Sublist (B ++ A) := by
    rw [hl'_eq, hT₁_eq] at hT₁_sub
    exact (sublist_of_cons_sublist_append_cons ho0_notA hT₁_sub).trans
      (List.sublist_append_left B A)
  obtain ⟨segs, hlen, hhead, hmid, hlast, hcov, hcost⟩ :=
    split_walk_at_sublist (c := I.cost) (a := o ⟨0, hk⟩) (b := o ⟨0, hk⟩) hl'_sub
  let eFin : Fin k ≃ Fin (l'.length + 1) := finCongr hl'_len.symm
  let seg : Fin k → List V := fun i ↦ segs (eFin i)
  let P_split : Fin k → List (V ⊕ Fin k) := fun i ↦ (seg i).dropLast.map Sum.inl ++ [Sum.inr i]
  have hseg_len : ∀ i, 2 ≤ (seg i).length := fun i ↦ hlen (eFin i)
  have hseg_head : ∀ i : Fin k, (seg i).head? = some (o i) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, hk⟩ := Fin.ext hi0
      rw [hi']
      have hi0' : eFin ⟨0, hk⟩ = ⟨0, Nat.succ_pos _⟩ := Fin.ext rfl
      simpa [seg, hi0'] using hhead
    · have hm := (hmid ⟨i.1 - 1, by omega⟩).2
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (l'.length + 1)) = eFin i :=
        Fin.ext (by change i.1 - 1 + 1 = (finCongr hl'_len.symm i).1; simp; omega)
      rw [hidx, hl'_get ⟨i.1 - 1, by omega⟩] at hm
      have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      simpa [seg, hi'] using hm
  have hseg_last : ∀ i : Fin k, (seg i).getLast? = some (o ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
    intro i
    by_cases hil : i.1 + 1 < k
    · have hm := (hmid ⟨i.1, by omega⟩).1
      have hidx : (⟨i.1, by omega⟩ : Fin (l'.length + 1)) = eFin i := Fin.ext rfl
      rw [hidx, hl'_get ⟨i.1, by omega⟩] at hm
      have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hil
      simpa [seg, hmod] using hm
    · have hi_last : i.1 = l'.length := by omega
      have hidx : eFin i = ⟨l'.length, Nat.lt_succ_self _⟩ := Fin.ext hi_last
      have hmod : (i.1 + 1) % k = 0 := by
        have : i.1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      simpa [seg, hidx, hmod] using hlast
  have hsol : IsKTSPPSolution (otspSplitSrc I) (otspSplitDst I) P_split := by
    refine ⟨fun i ↦ ?_, fun i ↦ by
      dsimp only [P_split]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]; rfl,
      fun w ↦ ?_⟩
    · have hne : (seg i).dropLast ≠ [] := by
        have := hseg_len i; intro h0
        have := congrArg List.length h0; simp at this; omega
      obtain ⟨x, xs, hdrop⟩ := List.exists_cons_of_ne_nil hne
      have hx_eq : x = o i := by
        have hh := hseg_head i
        have hlen2 := hseg_len i
        cases hs : seg i with
        | nil => simp [hs] at hlen2
        | cons a as =>
          cases as with
          | nil => simp [hs] at hlen2
          | cons b bs =>
            rw [hs] at hdrop hh
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.cons.injEq] at hdrop
            simp only [List.head?_cons, Option.some.injEq] at hh
            exact hdrop.1.symm.trans hh
      dsimp only [P_split]
      rw [hdrop, List.map_cons, List.cons_append, List.head?_cons, hx_eq]
      rfl
    · cases w with
      | inl v =>
        obtain ⟨j, hj⟩ := hcov v (hT₂_cov v)
        refine ⟨eFin.symm j, ?_⟩
        refine List.mem_append_left _ (List.mem_map.2 ⟨v, ?_, rfl⟩)
        simpa [seg] using hj
      | inr i => exact ⟨i, List.mem_append_right _ List.mem_cons_self⟩
  have hktspp_cost :
      ktsppCost (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) P_split =
        tourCost I.cost tour := by
    rw [ktsppCost_eq_sum]
    have hpi : ∀ i : Fin k, (P_split i).map (otspSplitProj I) = seg i := by
      intro i
      dsimp only [P_split]
      rw [List.map_append, List.map_map, List.map_singleton]
      have h1 : (seg i).dropLast.map (otspSplitProj I ∘ Sum.inl) = (seg i).dropLast := by
        rw [show otspSplitProj I ∘ Sum.inl = id from rfl, List.map_id]
      rw [h1]
      obtain ⟨A', hA'⟩ := List.getLast?_eq_some_iff.1 (hseg_last i)
      have hdrop : (seg i).dropLast = A' := by
        rw [hA', List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      rw [hdrop, hA']; rfl
    have hpc : ∀ i : Fin k,
        pathCost (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) (P_split i) =
          pathCost I.cost (seg i) := by
      have hpc_aux : ∀ L : List (V ⊕ Fin k),
          pathCost (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) L =
            pathCost I.cost (L.map (otspSplitProj I)) := by
        intro L
        induction L with
        | nil => simp
        | cons a l ih =>
          cases l with
          | nil => simp
          | cons b bs =>
            rw [List.map_cons, List.map_cons, pathCost_cons_cons, pathCost_cons_cons,
              ← List.map_cons, ih]
      intro i
      rw [← hpi i, hpc_aux]
    simp_rw [hpc]
    rw [Fintype.sum_equiv eFin (fun i ↦ pathCost I.cost (seg i))
      (fun j ↦ pathCost I.cost (segs j)) (fun _ ↦ rfl), hcost]
    rw [← hT₂_cost, tourCost_cons]
    rfl
  obtain ⟨x, z, hLP, hobj⟩ := exists_lpFeasible_of_ktspp
    (I.isPseudometric.comp (otspSplitProj I)) (otspSplit_distinctEndpoints I) hsol
  exact ⟨x, z, hLP, hobj.trans_eq hktspp_cost⟩

/-- **LP lower bound on `c_T` in the original graph `V` for OTSP** (`main.tex:331`):
`minRootedForestCost ⊤ c {o_1, …, o_k} ≤ lpObj c' x`. -/
theorem minRootedForestCost_otsp_le_lpObj {k : ℕ} (I : OTSPInstance V k)
    {x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ} {z : Fin k → V ⊕ Fin k → ℝ}
    (hLP : IsLPFeasible (otspSplitSrc I) (otspSplitDst I) x z) :
    minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric)
        (Finset.univ.image I.ordered) ≤
      lpObj (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) x := by
  classical
  let π := otspSplitProj I
  let T : Finset V := Finset.univ.image I.ordered
  have hT_ne : T.Nonempty :=
    ⟨I.ordered ⟨0, I.hk⟩, Finset.mem_image.2 ⟨⟨0, I.hk⟩, Finset.mem_univ _, rfl⟩⟩
  let xProj : V × V → ℝ := fun p ↦
    if p.1 = p.2 then 0
    else ∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = p.1),
      ∑ b ∈ Finset.univ.filter (fun w ↦ π w = p.2), x i (a, b)
  have hxProj_mem : xProj ∈ bidirectedCutPolyhedron (bidirectedComplete V) T := by
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨fun p ↦ by
      dsimp only [xProj]; split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hLP.x_nonneg i _,
      fun p hna ↦ by
        rcases p with ⟨u, v⟩
        dsimp only at hna
        rw [bidirectedComplete_adj, not_not] at hna
        subst hna; simp [xProj], ?_⟩
    intro U hUne hdisj
    obtain ⟨v, hvU⟩ := hUne
    have hvT : v ∉ T := Finset.disjoint_left.1 hdisj hvU
    have hv_nt : (Sum.inl v : V ⊕ Fin k) ∉ terminalSet (otspSplitSrc I) (otspSplitDst I) := by
      rw [mem_terminalSet]; push Not
      refine ⟨fun i h ↦ hvT (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Sum.inl.inj h⟩),
        fun i h ↦ by cases h⟩
    let U' : Finset (V ⊕ Fin k) := Finset.univ.filter fun w ↦ π w ∈ U
    have hmemU' : ∀ w, w ∈ U' ↔ π w ∈ U := fun w ↦ by simp [U']
    have hcut_eq : inCutSum (bidirectedComplete V) xProj U =
        ∑ i : Fin k, inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
      have hL : inCutSum (bidirectedComplete V) xProj U =
          ∑ u ∈ Finset.univ \ U, ∑ w ∈ U, xProj (u, w) := by
        rw [inCutSum_eq_sum, ← Finset.sum_product']
        refine (Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)).symm
        · intro p hp
          have hu := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).1).2
          have hw := (Finset.mem_product.1 hp).2
          have hne : p.1 ≠ p.2 := fun h ↦ hu (h ▸ hw)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (bidirectedComplete_adj p.1 p.2).2 hne, hu,
            hw⟩
        · intro p hp
          have h := (Finset.mem_filter.1 hp).2
          exact ⟨p, Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h.2.1⟩, h.2.2⟩,
            rfl⟩
      rw [hL]
      have hterm : ∀ u ∈ Finset.univ \ U, ∀ w ∈ U, xProj (u, w) =
          ∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u),
            ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), x i (a, b) := by
        intro u hu w hw
        have hne : u ≠ w := fun h ↦ (Finset.mem_sdiff.1 hu).2 (h ▸ hw)
        simp [xProj, hne]
      rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun w hw ↦ hterm u hu w hw]
      have hswap : ∑ u ∈ Finset.univ \ U, ∑ w ∈ U, ∑ i : Fin k,
          ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u),
          ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), x i (a, b) =
          ∑ i : Fin k, ∑ u ∈ Finset.univ \ U, ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u),
            ∑ w ∈ U, ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), x i (a, b) := by
        calc
          _ = ∑ u ∈ Finset.univ \ U, ∑ i : Fin k, ∑ w ∈ U,
                ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u),
                ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), x i (a, b) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin k, ∑ u ∈ Finset.univ \ U, ∑ w ∈ U,
                ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u),
                ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), x i (a, b) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfib_b : ∀ f : (V ⊕ Fin k) → ℝ,
          ∑ w ∈ U, ∑ b ∈ Finset.univ.filter (fun z ↦ π z = w), f b = ∑ b ∈ U', f b := by
        intro f
        have h := Finset.sum_fiberwise_of_maps_to (s := U') (t := U) (g := π)
          (fun z hz ↦ (Finset.mem_filter.1 hz).2) f
        rw [← h]
        refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U']
        exact ⟨fun hEq ↦ ⟨hEq.symm ▸ hw, hEq⟩, fun h ↦ h.2⟩
      have hfib_a : ∀ f : (V ⊕ Fin k) → ℝ,
          ∑ u ∈ Finset.univ \ U, ∑ a ∈ Finset.univ.filter (fun z ↦ π z = u), f a =
            ∑ a ∈ Finset.univ \ U', f a := by
        intro f
        have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ U') (t := Finset.univ \ U)
          (g := π) (fun z hz ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
            by simpa [U'] using (Finset.mem_sdiff.1 hz).2⟩) f
        rw [← h]
        refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, U']
        exact ⟨fun hEq ↦ ⟨hEq.symm ▸ (Finset.mem_sdiff.1 hu).2, hEq⟩, fun h ↦ h.2⟩
      simp_rw [hfib_b]
      rw [hfib_a, inCutSum_eq_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
      · intro p hp
        have ha := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).1).2
        have hb := (Finset.mem_product.1 hp).2
        have hne : p.1 ≠ p.2 := fun h ↦ ha (h ▸ hb)
        exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, (bidirectedComplete_adj p.1 p.2).2 hne, ha, hb⟩
      · intro p hp
        have h := (Finset.mem_filter.1 hp).2
        exact ⟨p, Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h.2.1⟩, h.2.2⟩, rfl⟩
    rw [hcut_eq, ← hLP.cover_nonterm (Sum.inl v) hv_nt]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_notU' : otspSplitSrc I i ∉ U' := by
      rw [hmemU']
      exact fun h ↦ Finset.disjoint_left.1 hdisj h
        (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    exact hLP.cut_nonterm i (Sum.inl v) hv_nt U'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvU⟩) hs_notU'
  have hcost_xProj : arcVecCost (bidirectedComplete V) I.cost xProj =
      lpObj (fun a b ↦ I.cost (π a) (π b)) x := by
    rw [arcVecCost_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
    have hterm : ∀ u v : V,
        (if (bidirectedComplete V).Adj u v then I.cost u v * xProj (u, v) else 0) =
        ∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
          ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), I.cost (π a) (π b) * x i (a, b) := by
      intro u v
      by_cases huv : u = v
      · subst huv
        simp only [bidirectedComplete_adj, ne_eq, not_true_eq_false, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a ha ↦
          Finset.sum_eq_zero fun b hb ↦ ?_
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2,
          I.isPseudometric.self_eq_zero, zero_mul]
      · simp only [bidirectedComplete_adj, ne_eq, huv, not_false_eq_true, ↓reduceIte, xProj,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦
          Finset.sum_congr rfl fun b hb ↦ ?_
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    simp_rw [hterm]
    have hcollapse : ∑ u : V, ∑ v : V, ∑ i : Fin k,
        ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
        ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), I.cost (π a) (π b) * x i (a, b) =
        ∑ i : Fin k, ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (a, b) := by
      calc
        _ = ∑ u : V, ∑ i : Fin k, ∑ v : V,
              ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
              ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), I.cost (π a) (π b) * x i (a, b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin k, ∑ u : V, ∑ v : V,
              ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
              ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), I.cost (π a) (π b) * x i (a, b) :=
            Finset.sum_comm
        _ = ∑ i : Fin k, ∑ u : V, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
              ∑ v : V, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                I.cost (π a) (π b) * x i (a, b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hb : ∀ a : V ⊕ Fin k,
                ∑ v : V, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                  I.cost (π a) (π b) * x i (a, b) =
                ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (a, b) := fun a ↦
              Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
            simp_rw [hb]
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hcollapse, lpObj_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [arcVecCost_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a ≠ b
    · simp [bidirectedComplete_adj, hab]
    · push Not at hab; subst hab
      simp [bidirectedComplete_adj, hLP.x_loopless i a]
  obtain ⟨F_dir, hF_dir, hF_cost⟩ :=
    exists_directedRootedSpanningForest_cost_le hxProj_mem I.isPseudometric.nonneg
  obtain ⟨F, hF, hF_eq⟩ := undirected_of_directedRootedSpanningForest I.isPseudometric hF_dir
  have : Nonempty V := ⟨I.ordered ⟨0, I.hk⟩⟩
  have hmin := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
    (edgeCostOfMetric I.cost I.isPseudometric)
    (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top hT_ne)
  have hle := minRootedForestCost_le hF hmin
  linarith

/-- The symmetrized fractional vector `x̂ / 2` on `Sym2 V` projected from a split-terminal LP
solution `x` (`main.tex:343`). -/
noncomputable def otspSymmetrizedVec {k : ℕ} (I : OTSPInstance V k)
    (x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ) : Sym2 V → ℝ :=
  let pairVal : V → V → ℝ := fun u v ↦
    if u = v then 0
    else (∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w : V ⊕ Fin k ↦ otspSplitProj I w = u),
      ∑ b ∈ Finset.univ.filter (fun w : V ⊕ Fin k ↦ otspSplitProj I w = v),
        (x i (a, b) + x i (b, a))) / 2
  Sym2.lift ⟨pairVal, by
    intro u v
    dsimp only [pairVal]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ add_comm _ _⟩

/-- **Symmetrized vector properties for Lemma 6** (`main.tex:343-348`): `x̂ / 2` is nonnegative,
crosses every nontrivial cut `∅ ⊂ U ⊂ V` to weight at least `1`, and has edge cost equal to
`lpObj c' x / 2`. -/
theorem otsp_symmetrized_cut {k : ℕ} (I : OTSPInstance V k)
    {x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ} {z : Fin k → V ⊕ Fin k → ℝ}
    (hLP : IsLPFeasible (otspSplitSrc I) (otspSplitDst I) x z) :
    (∀ e, 0 ≤ otspSymmetrizedVec I x e) ∧
    (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 1 ≤ sym2CutSum U (otspSymmetrizedVec I x)) ∧
    sym2VecCost (edgeCostOfMetric I.cost I.isPseudometric) (otspSymmetrizedVec I x) =
      lpObj (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) x / 2 := by
  classical
  let π := otspSplitProj I
  let y := otspSymmetrizedVec I x
  have hdist := otspSplit_distinctEndpoints I
  have hy_mk : ∀ u v : V, u ≠ v → y s(u, v) =
      (∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
        ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a))) / 2 := by
    intro u v huv; simp [y, otspSymmetrizedVec, huv, π]
  have hy_nn : ∀ e : Sym2 V, 0 ≤ y e := by
    intro e
    obtain ⟨u, v, rfl⟩ := sym2_exists_eq e
    by_cases huv : u = v
    · subst huv; simp [y, otspSymmetrizedVec]
    · rw [hy_mk u v huv]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ add_nonneg (hLP.x_nonneg i _) (hLP.x_nonneg i _)) (by norm_num)
  have hcut_eq : ∀ U : Finset V,
      let U' : Finset (V ⊕ Fin k) := Finset.univ.filter fun w ↦ π w ∈ U
      sym2CutSum U y =
        (∑ i : Fin k, (inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
          outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U')) / 2 := by
    intro U U'
    have h1 : sym2CutSum U y = ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, y s(u, v) :=
      sym2CutSum_eq_sum_prod U y
    rw [h1]
    have h2 : (∑ u ∈ U, ∑ v ∈ Finset.univ \ U, y s(u, v)) =
        (∑ i : Fin k, ∑ a ∈ U', ∑ b ∈ Finset.univ \ U', (x i (a, b) + x i (b, a))) / 2 := by
      have hterm : ∀ u ∈ U, ∀ v ∈ Finset.univ \ U, y s(u, v) =
          (∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
            ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a))) / 2 := by
        intro u hu v hv
        exact hy_mk u v (fun h ↦ (Finset.mem_sdiff.1 hv).2 (h ▸ hu))
      have hcongr : ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, y s(u, v) =
          ∑ u ∈ U, ∑ v ∈ Finset.univ \ U,
            (∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
              ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a))) / 2 :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
      rw [hcongr]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      have hswap : ∑ u ∈ U, ∑ v ∈ Finset.univ \ U,
          ∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
            ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a)) =
          ∑ i : Fin k, ∑ u ∈ U, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
            ∑ v ∈ Finset.univ \ U, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
              (x i (a, b) + x i (b, a)) := by
        calc
          _ = ∑ u ∈ U, ∑ i : Fin k, ∑ v ∈ Finset.univ \ U,
                ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
                  ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin k, ∑ u ∈ U, ∑ v ∈ Finset.univ \ U,
                ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
                  ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), (x i (a, b) + x i (b, a)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfib_a : ∀ f : (V ⊕ Fin k) → ℝ,
          ∑ u ∈ U, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u), f a = ∑ a ∈ U', f a := by
        intro f
        have h := Finset.sum_fiberwise_of_maps_to (s := U') (t := U) (g := π)
          (fun w hw ↦ (Finset.mem_filter.1 hw).2) f
        rw [← h]
        refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U']
        exact ⟨fun hEq ↦ ⟨hEq.symm ▸ hu, hEq⟩, fun h ↦ h.2⟩
      have hfib_b : ∀ f : (V ⊕ Fin k) → ℝ,
          ∑ v ∈ Finset.univ \ U, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v), f b =
            ∑ b ∈ Finset.univ \ U', f b := by
        intro f
        have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ U') (t := Finset.univ \ U)
          (g := π) (fun w hw ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
            by simpa [U'] using (Finset.mem_sdiff.1 hw).2⟩) f
        rw [← h]
        refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, U']
        exact ⟨fun hEq ↦ ⟨hEq.symm ▸ (Finset.mem_sdiff.1 hv).2, hEq⟩, fun h ↦ h.2⟩
      simp_rw [hfib_b]
      exact hfib_a _
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_add : ∑ a ∈ U', ∑ b ∈ Finset.univ \ U', (x i (a, b) + x i (b, a)) =
        (∑ a ∈ U', ∑ b ∈ Finset.univ \ U', x i (b, a)) +
        (∑ a ∈ U', ∑ b ∈ Finset.univ \ U', x i (a, b)) := by
      simp_rw [Finset.sum_add_distrib]; ring
    rw [hsum_add, inCutSum_eq_sum, outCutSum_eq_sum]
    congr 1
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have ha := (Finset.mem_product.1 hp).1
        have hb := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).2).2
        have hne : p.2 ≠ p.1 := fun h ↦ hb (h ▸ ha)
        exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, (bidirectedComplete_adj p.2 p.1).2 hne, hb, ha⟩
      · intro p₁ _ p₂ _ hEq; exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
      · intro p hp
        have h := (Finset.mem_filter.1 hp).2
        exact ⟨(p.2, p.1), Finset.mem_product.2 ⟨h.2.2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
          h.2.1⟩⟩, rfl⟩
      · intro _ _; rfl
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
      · intro p hp
        have ha := (Finset.mem_product.1 hp).1
        have hb := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).2).2
        have hne : p.1 ≠ p.2 := fun h ↦ hb (h ▸ ha)
        exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, (bidirectedComplete_adj p.1 p.2).2 hne, ha, hb⟩
      · intro p hp
        have h := (Finset.mem_filter.1 hp).2
        exact ⟨p, Finset.mem_product.2 ⟨h.2.1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h.2.2⟩⟩, rfl⟩
  refine ⟨hy_nn, ?_, ?_⟩
  · intro U hUne hUuniv
    let U' : Finset (V ⊕ Fin k) := Finset.univ.filter fun w ↦ π w ∈ U
    have hmemU' : ∀ w, w ∈ U' ↔ π w ∈ U := fun w ↦ by simp [U']
    rw [hcut_eq U]
    have hnn_term : ∀ i : Fin k, 0 ≤ inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
        outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := fun i ↦ by
      rw [inCutSum_eq_sum, outCutSum_eq_sum]
      exact add_nonneg (Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg i p)
        (Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg i p)
    by_cases hsep : (∃ i : Fin k, I.ordered i ∈ U) ∧ (∃ j : Fin k, I.ordered j ∉ U)
    · obtain ⟨i₀, hi₀⟩ := hsep.1
      obtain ⟨j₀, hj₀⟩ := hsep.2
      have hex_exit : ∃ i : Fin k, I.ordered i ∈ U ∧
          I.ordered ⟨(i.1 + 1) % k, Nat.mod_lt _ I.hk⟩ ∉ U := by
        by_contra hno
        push Not at hno
        have hall : ∀ m : ℕ, I.ordered ⟨(i₀.1 + m) % k, Nat.mod_lt _ I.hk⟩ ∈ U := by
          intro m
          induction m with
          | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀
          | succ m ih =>
            have hstep := hno ⟨(i₀.1 + m) % k, Nat.mod_lt _ I.hk⟩ ih
            have hmod : ((i₀.1 + m) % k + 1) % k = (i₀.1 + (m + 1)) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            simpa [hmod] using hstep
        have hm := hall ((j₀.1 + k - i₀.1) % k)
        have hmod : (i₀.1 + (j₀.1 + k - i₀.1) % k) % k = j₀.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i₀.1 + (j₀.1 + k - i₀.1) = j₀.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
        have hj_in : I.ordered j₀ ∈ U := by simpa [hmod] using hm
        exact hj₀ hj_in
      have hex_enter : ∃ j : Fin k, I.ordered j ∉ U ∧
          I.ordered ⟨(j.1 + 1) % k, Nat.mod_lt _ I.hk⟩ ∈ U := by
        by_contra hno
        push Not at hno
        have hall : ∀ m : ℕ, I.ordered ⟨(j₀.1 + m) % k, Nat.mod_lt _ I.hk⟩ ∉ U := by
          intro m
          induction m with
          | zero => simpa [Nat.mod_eq_of_lt j₀.2] using hj₀
          | succ m ih =>
            have hstep := hno ⟨(j₀.1 + m) % k, Nat.mod_lt _ I.hk⟩ ih
            have hmod : ((j₀.1 + m) % k + 1) % k = (j₀.1 + (m + 1)) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            simpa [hmod] using hstep
        have hm := hall ((i₀.1 + k - j₀.1) % k)
        have hmod : (j₀.1 + (i₀.1 + k - j₀.1) % k) % k = i₀.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j₀.1 + (i₀.1 + k - j₀.1) = i₀.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
        have hi_out : I.ordered i₀ ∉ U := by simpa [hmod] using hm
        exact hi_out hi₀
      obtain ⟨i, hiU, hi_next⟩ := hex_exit
      obtain ⟨j, hjU, hj_next⟩ := hex_enter
      have hij : i ≠ j := fun h ↦ hjU (h ▸ hiU)
      have hout_i : 1 ≤ outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
        have hbal := inCutSum_sub_outCutSum_of_isLPFeasible hdist hLP i U'
        have hs : otspSplitSrc I i ∈ U' := (hmemU' _).2 hiU
        have ht : otspSplitDst I i ∉ U' := by rw [hmemU']; exact hi_next
        simp only [hs, ht, ↓reduceIte] at hbal
        have hin_nn : 0 ≤ inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
          rw [inCutSum_eq_sum]; exact Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg i p
        linarith
      have hin_j : 1 ≤ inCutSum (bidirectedComplete (V ⊕ Fin k)) (x j) U' := by
        have hbal := inCutSum_sub_outCutSum_of_isLPFeasible hdist hLP j U'
        have hs : otspSplitSrc I j ∉ U' := by rw [hmemU']; exact hjU
        have ht : otspSplitDst I j ∈ U' := (hmemU' _).2 hj_next
        simp only [hs, ht, ↓reduceIte] at hbal
        have hout_nn : 0 ≤ outCutSum (bidirectedComplete (V ⊕ Fin k)) (x j) U' := by
          rw [outCutSum_eq_sum]; exact Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg j p
        linarith
      have hin_i_nn : 0 ≤ inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
        rw [inCutSum_eq_sum]; exact Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg i p
      have hout_j_nn : 0 ≤ outCutSum (bidirectedComplete (V ⊕ Fin k)) (x j) U' := by
        rw [outCutSum_eq_sum]; exact Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg j p
      have htot := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun l : Fin k ↦ inCutSum (bidirectedComplete (V ⊕ Fin k)) (x l) U' +
          outCutSum (bidirectedComplete (V ⊕ Fin k)) (x l) U')
        (Finset.subset_univ ({i, j} : Finset (Fin k))) (fun l _ _ ↦ hnn_term l)
      rw [Finset.sum_pair hij] at htot
      linarith
    · by_cases hall_in : ∀ i : Fin k, I.ordered i ∈ U
      · have hne_compl : (Finset.univ \ U).Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
          exact hUuniv (Finset.Subset.antisymm (Finset.subset_univ U) h0)
        obtain ⟨v, hv⟩ := hne_compl
        have hvU : v ∉ U := (Finset.mem_sdiff.1 hv).2
        have hv_nt : (Sum.inl v : V ⊕ Fin k) ∉ terminalSet (otspSplitSrc I) (otspSplitDst I) := by
          rw [mem_terminalSet]; push Not
          refine ⟨fun i h ↦ hvU (Sum.inl.inj h ▸ hall_in i), fun _ h ↦ by cases h⟩
        have hge : ∀ i : Fin k, 2 * z i (Sum.inl v) ≤
            inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
            outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
          intro i
          have hs : otspSplitSrc I i ∈ U' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hall_in i⟩
          have ht : otspSplitDst I i ∈ U' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hall_in _⟩
          have hbal := inCutSum_sub_outCutSum_of_isLPFeasible hdist hLP i U'
          simp only [hs, ht, ↓reduceIte, sub_self] at hbal
          have hcut := hLP.cut_nonterm i (Sum.inl v) hv_nt (Finset.univ \ U')
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by rw [hmemU']; exact hvU⟩)
            (by simp [hs])
          have hcompl : inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) (Finset.univ \ U') =
              outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
            rw [inCutSum_eq_sum, outCutSum_eq_sum]
            congr 1; ext p; simp [Finset.mem_sdiff]
          linarith
        have hsum : 2 * (∑ i : Fin k, z i (Sum.inl v)) ≤
            ∑ i : Fin k, (inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
              outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U') := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hge i
        rw [hLP.cover_nonterm (Sum.inl v) hv_nt] at hsum
        linarith
      · have hall_out : ∀ i : Fin k, I.ordered i ∉ U := by
          push Not at hall_in
          obtain ⟨j, hj⟩ := hall_in
          intro i hi
          exact hsep ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        obtain ⟨v, hvU⟩ := hUne
        have hv_nt : (Sum.inl v : V ⊕ Fin k) ∉ terminalSet (otspSplitSrc I) (otspSplitDst I) := by
          rw [mem_terminalSet]; push Not
          refine ⟨fun i h ↦ hall_out i (Sum.inl.inj h ▸ hvU), fun _ h ↦ by cases h⟩
        have hge : ∀ i : Fin k, 2 * z i (Sum.inl v) ≤
            inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
            outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' := by
          intro i
          have hs : otspSplitSrc I i ∉ U' := by rw [hmemU']; exact hall_out i
          have ht : otspSplitDst I i ∉ U' := by rw [hmemU']; exact hall_out _
          have hbal := inCutSum_sub_outCutSum_of_isLPFeasible hdist hLP i U'
          simp only [hs, ht, ↓reduceIte, sub_self] at hbal
          have hcut := hLP.cut_nonterm i (Sum.inl v) hv_nt U'
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvU⟩) hs
          linarith
        have hsum : 2 * (∑ i : Fin k, z i (Sum.inl v)) ≤
            ∑ i : Fin k, (inCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U' +
              outCutSum (bidirectedComplete (V ⊕ Fin k)) (x i) U') := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hge i
        rw [hLP.cover_nonterm (Sum.inl v) hv_nt] at hsum
        linarith
  · have hdouble : 2 * sym2VecCost (edgeCostOfMetric I.cost I.isPseudometric) y =
        ∑ u : V, ∑ v : V, if u = v then 0 else I.cost u v * y s(u, v) := by
      rw [two_mul_sym2VecCost_eq_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : u = v <;> simp [h, edgeCostOfMetric_mk]
    have hRHS : ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else I.cost u v * y s(u, v)) =
        lpObj (fun a b ↦ I.cost (π a) (π b)) x := by
      have hterm : ∀ u v : V, (if u = v then (0 : ℝ) else I.cost u v * y s(u, v)) =
          (∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
            ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
              I.cost (π a) (π b) * (x i (a, b) + x i (b, a))) / 2 := by
        intro u v
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          symm
          rw [div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a ha ↦
            Finset.sum_eq_zero fun b hb ↦ ?_
          rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2,
            I.isPseudometric.self_eq_zero, zero_mul]
        · simp only [huv, ↓reduceIte, hy_mk u v huv, ← mul_div_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦
            Finset.sum_congr rfl fun b hb ↦ ?_
          rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
      have hcollapse : ∑ u : V, ∑ v : V, ∑ i : Fin k,
          ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
          ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
            I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) =
          ∑ i : Fin k, ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k,
            I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) := by
        calc
          _ = ∑ u : V, ∑ i : Fin k, ∑ v : V,
                ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
                ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                  I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin k, ∑ u : V, ∑ v : V,
                ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
                ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                  I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) :=
              Finset.sum_comm
          _ = ∑ i : Fin k, ∑ u : V, ∑ a ∈ Finset.univ.filter (fun w ↦ π w = u),
                ∑ v : V, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                  I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hb : ∀ a : V ⊕ Fin k,
                  ∑ v : V, ∑ b ∈ Finset.univ.filter (fun w ↦ π w = v),
                    I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) =
                  ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) := fun a ↦
                Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
              simp_rw [hb]
              exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [hcollapse, lpObj_eq_sum]
      have h2x : ∀ i : Fin k,
          ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) =
          2 * arcVecCost (bidirectedComplete (V ⊕ Fin k)) (fun a b ↦ I.cost (π a) (π b)) (x i) := by
        intro i
        have hsplit : ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k,
            I.cost (π a) (π b) * (x i (a, b) + x i (b, a)) =
            (∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (a, b)) +
            (∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (b, a)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        have hswap : ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (b, a) =
            ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (a, b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [I.isPseudometric.symm]
        have heq_arc : ∑ a : V ⊕ Fin k, ∑ b : V ⊕ Fin k, I.cost (π a) (π b) * x i (a, b) =
            arcVecCost (bidirectedComplete (V ⊕ Fin k)) (fun a b ↦ I.cost (π a) (π b)) (x i) := by
          rw [arcVecCost_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a ≠ b
          · simp [bidirectedComplete_adj, hab]
          · push Not at hab; subst hab
            simp [bidirectedComplete_adj, hLP.x_loopless i a]
        rw [hsplit, hswap, heq_arc]; ring
      simp_rw [h2x, ← Finset.mul_sum]
      ring
    linarith

end OTSPSplitGraph

end Papers.arxiv_2405_12876
