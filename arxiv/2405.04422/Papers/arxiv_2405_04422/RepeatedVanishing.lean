module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04422.WTreeUnion

import Mathlib.Tactic.Group

/-!
# Repeated $w$-Tree Vanishing and Single-Tree Equivalence on Unions

This module establishes Lemma 1.8 of Graff's `Homotopybraidtorsion.tex`
for strand-ordered immersed $w$-tree unions `WTreeUnion n`:

1. **`WTreeUnion.removeTree` & `homotopySurgery_removeTree_of_isRepeated`**: removing any repeated
   immersed $w$-tree from a valid union preserves `Valid` and `homotopySurgery` in
   `HomotopyWeldedBraidGroup n`.
2. **`valid_ofTree` & `ofTree_homotopySurgery`**: single-tree unions `WTreeUnion.ofTree T` are valid
   and their `homotopySurgery` equals `_root_.HomotopyWeldedBraidGroup.mk n T.weldedSurgery`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup ReducedFreeGroup

section RepeatedVanishing

/-- Normal closure of a single `ReducedFreeGroup` generator `of s`. -/
private def normClosureOf {n : ℕ} (s : Fin n) : Subgroup (ReducedFreeGroup n) :=
  Subgroup.normalClosure ({of s} : Set (ReducedFreeGroup n))

private lemma of_mem_normClosureOf {n : ℕ} (s : Fin n) : of s ∈ normClosureOf s :=
  Subgroup.subset_normalClosure (Set.mem_singleton (of s))

private lemma conj_mem_normClosureOf {n : ℕ} (s : Fin n) {c x : ReducedFreeGroup n}
    (hx : x ∈ normClosureOf s) : c⁻¹ * x * c ∈ normClosureOf s := by
  have hn : (normClosureOf s).Normal := Subgroup.normalClosure_normal
  simpa using hn.conj_mem' x hx c

private lemma strandTailAcc?_mem_normClosureOf {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (s : Fin n) :
    ∀ (l : List WTreeEndpoint) (acc res : ReducedFreeGroup n),
      acc ∈ normClosureOf s → strandTailAcc? U env k idx acc l = some res → res ∈ normClosureOf s
  | [], _, _, _, h => by simp [strandTailAcc?_eq_none_of_isEmpty] at h
  | .head m :: rest, acc, res, hacc, h => by
      simp only [strandTailAcc?_head] at h
      exact strandTailAcc?_mem_normClosureOf U env k idx s rest _ res
        (conj_mem_normClosureOf s hacc) h
  | .tail m j :: rest, acc, res, hacc, h => by
      simp only [strandTailAcc?_tail] at h
      split_ifs at h with heq
      · cases h; exact hacc
      · exact strandTailAcc?_mem_normClosureOf U env k idx s rest acc res hacc h

private lemma fixedEnv_mem_normClosureOf {n : ℕ} (U : WTreeUnion n) (k idx : ℕ)
    (hk : k < U.trees.length) (hidx : idx < U.trees[k].tails.length) :
    fixedEnv U k idx ∈ normClosureOf (U.trees[k].tails[idx]) := by
  have hstep : unionStep U (fixedEnv U) k idx = fixedEnv U k idx := by
    rw [unionStep_fixedEnv]
  rw [← hstep]
  have htail : U.trees[k].tailAt idx = U.trees[k].tails[idx] := by
    simp [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx]
  simp only [unionStep_def, List.getElem?_eq_getElem hk, hidx, ↓reduceIte, htail]
  cases hopt : strandTailAcc? U (fixedEnv U) k idx (of U.trees[k].tails[idx])
      (U.strands U.trees[k].tails[idx]) with
  | none => simpa [hopt] using of_mem_normClosureOf U.trees[k].tails[idx]
  | some res =>
      simpa [hopt] using strandTailAcc?_mem_normClosureOf U (fixedEnv U) k idx
        U.trees[k].tails[idx] (U.strands U.trees[k].tails[idx]) _ res
        (of_mem_normClosureOf U.trees[k].tails[idx]) hopt

private lemma evalBranch_mem_normClosureOf {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (offset : ℕ) (b : WTreeBranch n)
    (henv : ∀ j (hj : j < b.tails.length), env (offset + j) ∈ normClosureOf b.tails[j]) :
    ∀ s ∈ b.tails, evalBranch env offset b ∈ normClosureOf s := by
  induction b generalizing offset with
  | leaf tail side twists =>
      intro s hs
      have h0 := henv 0 (by simp)
      simp only [WTreeBranch.tails_leaf, List.getElem_cons_zero, add_zero,
        List.mem_singleton] at h0 hs
      subst hs
      simp only [evalBranch_leaf]
      split_ifs
      · exact h0
      · exact (normClosureOf s).inv_mem h0
  | branch l r twists ihl ihr =>
      intro s hs
      simp only [evalBranch_branch]
      have hl : ∀ j (hj : j < l.tails.length), env (offset + j) ∈ normClosureOf l.tails[j] := by
        intro j hj
        have h := henv j (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simpa [WTreeBranch.tails_branch, List.getElem_append_left hj] using h
      have hr : ∀ j (hj : j < r.tails.length),
          env (offset + l.tails.length + j) ∈ normClosureOf r.tails[j] := by
        intro j hj
        have h := henv (l.tails.length + j)
          (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simp only [WTreeBranch.tails_branch, List.getElem_append_right (by omega : l.tails.length ≤
          l.tails.length + j), Nat.add_sub_cancel_left] at h
        simpa [add_assoc] using h
      have hcomm_mem :
          ∀ {a b : ReducedFreeGroup n},
            (a ∈ normClosureOf s ∨ b ∈ normClosureOf s) →
            a * b⁻¹ * a⁻¹ * b ∈ normClosureOf s := by
        intro a b hab
        have hn : (normClosureOf s).Normal := Subgroup.normalClosure_normal
        rcases hab with ha | hb
        · have hconj : b⁻¹ * a⁻¹ * b ∈ normClosureOf s := by
            simpa using hn.conj_mem' a⁻¹ ((normClosureOf s).inv_mem ha) b
          simpa [mul_assoc] using (normClosureOf s).mul_mem ha hconj
        · have hconj : a * b⁻¹ * a⁻¹ ∈ normClosureOf s :=
            hn.conj_mem b⁻¹ ((normClosureOf s).inv_mem hb) a
          exact (normClosureOf s).mul_mem hconj hb
      have hmem :
          evalBranch env offset l * (evalBranch env (offset + l.tails.length) r)⁻¹ *
            (evalBranch env offset l)⁻¹ * evalBranch env (offset + l.tails.length) r ∈
            normClosureOf s := by
        rcases List.mem_append.mp (by simpa [WTreeBranch.tails_branch] using hs) with hsl | hsr
        · exact hcomm_mem (Or.inl (ihl offset hl s hsl))
        · exact hcomm_mem (Or.inr (ihr (offset + l.tails.length) hr s hsr))
      split_ifs
      · exact hmem
      · exact (normClosureOf s).inv_mem hmem

private lemma evalBranch_eq_one_of_not_nodup {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (offset : ℕ) (b : WTreeBranch n)
    (henv : ∀ j (hj : j < b.tails.length), env (offset + j) ∈ normClosureOf b.tails[j])
    (hnd : ¬ b.tails.Nodup) : evalBranch env offset b = 1 := by
  induction b generalizing offset with
  | leaf tail side twists =>
      simp [WTreeBranch.tails_leaf] at hnd
  | branch l r twists ihl ihr =>
      simp only [WTreeBranch.tails_branch, List.nodup_append] at hnd
      have hl : ∀ j (hj : j < l.tails.length), env (offset + j) ∈ normClosureOf l.tails[j] := by
        intro j hj
        have h := henv j (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simpa [WTreeBranch.tails_branch, List.getElem_append_left hj] using h
      have hr : ∀ j (hj : j < r.tails.length),
          env (offset + l.tails.length + j) ∈ normClosureOf r.tails[j] := by
        intro j hj
        have h := henv (l.tails.length + j)
          (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simp only [WTreeBranch.tails_branch, List.getElem_append_right (by omega : l.tails.length ≤
          l.tails.length + j), Nat.add_sub_cancel_left] at h
        simpa [add_assoc] using h
      have hcomm :
          evalBranch env offset l * (evalBranch env (offset + l.tails.length) r)⁻¹ *
            (evalBranch env offset l)⁻¹ * evalBranch env (offset + l.tails.length) r = 1 := by
        by_cases hndl : l.tails.Nodup
        · by_cases hndr : r.tails.Nodup
          · have hex : ∃ s ∈ l.tails, s ∈ r.tails := by
              by_contra hnone
              push Not at hnone
              exact hnd ⟨hndl, hndr, fun s hsl t htr hst ↦ hnone s hsl (hst ▸ htr)⟩
            rcases hex with ⟨s, hsl, hsr⟩
            have ha := evalBranch_mem_normClosureOf env offset l hl s hsl
            have hb := evalBranch_mem_normClosureOf env (offset + l.tails.length) r hr s hsr
            have hc : Commute (evalBranch env offset l)
                (evalBranch env (offset + l.tails.length) r) :=
              ReducedFreeGroup.commute_of_mem_normalClosure_of s ha hb
            calc
              evalBranch env offset l * (evalBranch env (offset + l.tails.length) r)⁻¹ *
                  (evalBranch env offset l)⁻¹ * evalBranch env (offset + l.tails.length) r
                = evalBranch env offset l * ((evalBranch env (offset + l.tails.length) r)⁻¹ *
                    (evalBranch env offset l)⁻¹) * evalBranch env (offset + l.tails.length) r := by
                    simp only [mul_assoc]
              _ = evalBranch env offset l * ((evalBranch env offset l)⁻¹ *
                    (evalBranch env (offset + l.tails.length) r)⁻¹) *
                    evalBranch env (offset + l.tails.length) r := by rw [hc.inv_inv.eq]
              _ = 1 := by group
          · rw [ihr (offset + l.tails.length) hr hndr]; simp
        · rw [ihl offset hl hndl]; simp
      simp only [evalBranch_branch, hcomm]
      split_ifs <;> simp

private lemma evalTree_mem_normClosureOf_head_of_isRepeated {n : ℕ} (U : WTreeUnion n)
    {k : ℕ} (hk : k < U.trees.length) (hrep : U.trees[k].IsRepeated) :
    evalTreeAt U (fixedEnv U) k ∈ normClosureOf U.trees[k].head := by
  have hmem_env : ∀ j (hj : j < U.trees[k].toWTree.body.tails.length),
      fixedEnv U k (0 + j) ∈ normClosureOf U.trees[k].toWTree.body.tails[j] := by
    intro j hj
    have hj' : j < U.trees[k].tails.length := by
      simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using hj
    simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using
      fixedEnv_mem_normClosureOf U k j hk hj'
  simp only [evalTreeAt_def, List.getElem?_eq_getElem hk, evalTree_def]
  have hrep' : U.trees[k].head ∈ U.trees[k].toWTree.body.tails ∨
      ¬ U.trees[k].toWTree.body.tails.Nodup := by
    rw [ImmersedWTree.isRepeated_iff, WTree.isRepeated_iff, WTree.endpoints_def,
      List.nodup_cons, not_and_or, not_not] at hrep
    exact hrep.imp
      (by simp [ImmersedWTree.head_toWTree, WTree.tails_def])
      (by simp [WTree.tails_def])
  rcases hrep' with hhead | hnd
  · have hb := evalBranch_mem_normClosureOf (fixedEnv U k) 0 U.trees[k].toWTree.body hmem_env
      U.trees[k].head hhead
    cases U.trees[k].headSide
    · exact hb
    · exact (normClosureOf U.trees[k].head).inv_mem hb
  · have hb : evalBranch (fixedEnv U k) 0 U.trees[k].toWTree.body = 1 :=
      evalBranch_eq_one_of_not_nodup (fixedEnv U k) 0 U.trees[k].toWTree.body hmem_env hnd
    rw [hb]
    cases U.trees[k].headSide <;> simp

/-- Drops tree index `k` from a `WTreeEndpoint` and decrements indices above `k`. -/
def WTreeEndpoint.dropIdx (k : ℕ) : WTreeEndpoint → Option WTreeEndpoint
  | .head m => if m < k then some (.head m) else if m = k then none else some (.head (m - 1))
  | .tail m idx =>
      if m < k then some (.tail m idx) else if m = k then none else some (.tail (m - 1) idx)

namespace WTreeUnion

/-- Removes tree `k` and all its endpoints from a `WTreeUnion n`. -/
def removeTree {n : ℕ} (U : WTreeUnion n) (k : ℕ) : WTreeUnion n where
  trees := U.trees.eraseIdx k
  strands := fun s ↦ (U.strands s).filterMap (WTreeEndpoint.dropIdx k)

private lemma removeTree_trees {n : ℕ} (U : WTreeUnion n) (k : ℕ) :
    (U.removeTree k).trees = U.trees.eraseIdx k := rfl

private lemma removeTree_strands {n : ℕ} (U : WTreeUnion n) (k : ℕ) (s : Fin n) :
    (U.removeTree k).strands s = (U.strands s).filterMap (WTreeEndpoint.dropIdx k) := rfl

private def liftIdx (k : ℕ) (m : ℕ) : ℕ := if m < k then m else m + 1

private lemma dropIdx_eq_some_iff {k : ℕ} {e e' : WTreeEndpoint} :
    WTreeEndpoint.dropIdx k e = some e' ↔
      match e' with
      | .head m => e = .head (liftIdx k m)
      | .tail m idx => e = .tail (liftIdx k m) idx := by
  rcases e with m | ⟨m, idx⟩ <;> rcases e' with m' | ⟨m', idx'⟩ <;>
    simp only [WTreeEndpoint.dropIdx, liftIdx]
  · by_cases h1 : m < k
    · simp only [h1, ↓reduceIte, Option.some.injEq, WTreeEndpoint.head.injEq]
      split_ifs <;> constructor <;> intro h <;> omega
    · by_cases h2 : m = k
      · simp only [h2, ↓reduceIte]
        split_ifs <;> constructor <;> intro h <;> first | contradiction | (cases h; omega)
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, WTreeEndpoint.head.injEq]
        split_ifs <;> constructor <;> intro h <;> omega
  · simp only [reduceCtorEq]
    split_ifs <;> simp
  · simp only [reduceCtorEq]
    split_ifs <;> simp
  · by_cases h1 : m < k
    · simp only [h1, ↓reduceIte, Option.some.injEq, WTreeEndpoint.tail.injEq]
      split_ifs <;> constructor <;> rintro ⟨h, rfl⟩ <;> refine ⟨?_, rfl⟩ <;> omega
    · by_cases h2 : m = k
      · simp only [h2, ↓reduceIte]
        split_ifs <;> constructor <;> intro h <;> first | contradiction | (cases h; omega)
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, WTreeEndpoint.tail.injEq]
        split_ifs <;> constructor <;> rintro ⟨h, rfl⟩ <;> refine ⟨?_, rfl⟩ <;> omega

private lemma count_filterMap_dropIdx (k : ℕ) (l : List WTreeEndpoint) (e' : WTreeEndpoint) :
    (l.filterMap (WTreeEndpoint.dropIdx k)).count e' =
      l.count (match e' with
        | .head m => .head (liftIdx k m)
        | .tail m idx => .tail (liftIdx k m) idx) := by
  let pre : WTreeEndpoint := match e' with
    | .head m => .head (liftIdx k m)
    | .tail m idx => .tail (liftIdx k m) idx
  change (l.filterMap (WTreeEndpoint.dropIdx k)).count e' = l.count pre
  have hpre : WTreeEndpoint.dropIdx k pre = some e' := by
    cases e' <;> exact dropIdx_eq_some_iff.mpr rfl
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.filterMap_cons]
      cases h : WTreeEndpoint.dropIdx k a with
      | none =>
          have hne : a ≠ pre := fun ha ↦ by rw [ha, hpre] at h; cases h
          rw [List.count_cons_of_ne hne, ih]
      | some b =>
          simp only [List.count_cons, ih]
          by_cases hbe : b = e'
          · subst hbe
            have heq : a = pre := by
              have h1 := dropIdx_eq_some_iff.mp h
              cases b <;> exact h1
            simp [heq]
          · have hne : a ≠ pre := fun ha ↦ by
              rw [ha, hpre] at h; exact hbe (Option.some.inj h).symm
            simp [hbe, hne]

private lemma getElem_eraseIdx {α : Type*} (l : List α) {k m : ℕ}
    (hm : m < (l.eraseIdx k).length) :
    (l.eraseIdx k)[m] = l[liftIdx k m]'(by
      simp only [List.length_eraseIdx] at hm
      split_ifs at hm with hk <;> simp only [liftIdx] <;> split_ifs <;> omega) := by
  simp only [liftIdx]
  split_ifs with hmk
  · exact List.getElem_eraseIdx_of_lt _ hmk
  · exact List.getElem_eraseIdx_of_ge _ (by omega)

/-- Removing a tree from a valid `WTreeUnion n` preserves `Valid`. -/
theorem valid_removeTree {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) (k : ℕ) :
    (U.removeTree k).Valid := by
  rw [valid_iff] at hU ⊢
  have hlift : ∀ {m : ℕ}, m < (U.trees.eraseIdx k).length → liftIdx k m < U.trees.length := by
    intro m hm
    simp only [List.length_eraseIdx] at hm
    split_ifs at hm with hk <;> simp only [liftIdx] <;> split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro m hm s
    have hm' : m < (U.trees.eraseIdx k).length := by simpa [removeTree_trees] using hm
    have hget : (U.removeTree k).trees[m]'hm = U.trees[liftIdx k m]'(hlift hm') := by
      simpa [removeTree_trees] using getElem_eraseIdx U.trees hm'
    have hhead : ((U.removeTree k).trees[m]'hm).head = (U.trees[liftIdx k m]'(hlift hm')).head :=
      congrArg ImmersedWTree.head hget
    simp only [removeTree_strands, count_filterMap_dropIdx]
    rw [hhead]
    exact hU.1 (liftIdx k m) (hlift hm') s
  · intro m hm idx hidx s
    have hm' : m < (U.trees.eraseIdx k).length := by simpa [removeTree_trees] using hm
    have hget : (U.removeTree k).trees[m]'hm = U.trees[liftIdx k m]'(hlift hm') := by
      simpa [removeTree_trees] using getElem_eraseIdx U.trees hm'
    have htails : ((U.removeTree k).trees[m]'hm).tails =
        (U.trees[liftIdx k m]'(hlift hm')).tails :=
      congrArg ImmersedWTree.tails hget
    have hidx' : idx < (U.trees[liftIdx k m]'(hlift hm')).tails.length := by
      rw [← htails]; exact hidx
    simp only [removeTree_strands, count_filterMap_dropIdx]
    rw [show ((U.removeTree k).trees[m]'hm).tails[idx]'hidx =
        ((U.trees[liftIdx k m]'(hlift hm')).tails[idx]'hidx') by
      simp_rw [htails]]
    exact hU.2.1 (liftIdx k m) (hlift hm') idx hidx' s
  · intro s e he
    simp only [removeTree_strands, List.mem_filterMap] at he
    rcases he with ⟨a, ha, hae⟩
    have hba := hU.2.2 s a ha
    cases e with
    | head m =>
        rw [dropIdx_eq_some_iff] at hae; subst hae
        dsimp only at hba ⊢
        simp only [removeTree_trees, List.length_eraseIdx]
        simp only [liftIdx] at hba ⊢
        split_ifs at hba ⊢ <;> omega
    | tail m idx =>
        rw [dropIdx_eq_some_iff] at hae; subst hae
        rcases hba with ⟨hlt, hidx⟩
        have hlt' : m < (U.trees.eraseIdx k).length := by
          rw [List.length_eraseIdx]
          simp only [liftIdx] at hlt
          split_ifs at hlt ⊢ <;> omega
        refine ⟨by simpa [removeTree_trees] using hlt', ?_⟩
        have hget : (U.removeTree k).trees[m]'(by simpa [removeTree_trees] using hlt') =
            U.trees[liftIdx k m]'(hlift hlt') := by
          simp only [removeTree_trees]; exact getElem_eraseIdx U.trees hlt'
        simpa [hget] using hidx

/-- Removing a repeated tree preserves `homotopySurgery` (Lemma 1.8). -/
theorem homotopySurgery_removeTree_of_isRepeated {n : ℕ} {U : WTreeUnion n} (hU : U.Valid)
    {k : ℕ} (hk : k < U.trees.length) (hrep : U.trees[k].IsRepeated) :
    (U.removeTree k).homotopySurgery = U.homotopySurgery := by
  rw [valid_iff] at hU
  let env' : ℕ → ℕ → ReducedFreeGroup n := fun m idx ↦ fixedEnv U (liftIdx k m) idx
  have heval_k : evalTreeAt U (fixedEnv U) k ∈ normClosureOf U.trees[k].head :=
    evalTree_mem_normClosureOf_head_of_isRepeated U hk hrep
  have heval' : ∀ m, evalTreeAt (U.removeTree k) env' m =
      evalTreeAt U (fixedEnv U) (liftIdx k m) := by
    intro m
    by_cases hm : m < (U.trees.eraseIdx k).length
    · have hm' : liftIdx k m < U.trees.length := by
        simp only [List.length_eraseIdx, hk, ↓reduceIte] at hm
        simp only [liftIdx]; split_ifs <;> omega
      have hget : (U.removeTree k).trees[m]? = some (U.trees[liftIdx k m]) := by
        simp only [removeTree_trees, List.getElem?_eq_getElem hm, getElem_eraseIdx _ hm]
      simp only [evalTreeAt_def, hget, List.getElem?_eq_getElem hm', env']
    · have hm' : ¬ liftIdx k m < U.trees.length := by
        simp only [List.length_eraseIdx, hk, ↓reduceIte] at hm
        simp only [liftIdx]; split_ifs <;> omega
      have h1 : (U.removeTree k).trees[m]? = none :=
        List.getElem?_eq_none (by simpa [removeTree_trees] using Nat.le_of_not_lt hm)
      have h2 : U.trees[liftIdx k m]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hm')
      simp only [evalTreeAt_def, h1, h2]
  have hbot : ∀ (s : Fin n) (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      acc ∈ normClosureOf s →
      (∀ e ∈ l, e = .head k → s = U.trees[k].head) →
      strandBotAcc (U.removeTree k) env' acc (l.filterMap (WTreeEndpoint.dropIdx k)) =
        strandBotAcc U (fixedEnv U) acc l := by
    intro s l acc hacc hkhead
    induction l generalizing acc with
    | nil => simp [strandBotAcc_nil]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e = .head k → s = U.trees[k].head := fun e he ↦
          hkhead e (List.mem_cons_of_mem _ he)
        cases a with
        | head r =>
            by_cases hrk : r = k
            · subst hrk
              have hs : s = U.trees[r].head := hkhead (.head r) List.mem_cons_self rfl
              have hcomm : Commute (evalTreeAt U (fixedEnv U) r) acc :=
                commute_of_mem_normalClosure_of (U.trees[r].head) heval_k (hs ▸ hacc)
              have hconj : (evalTreeAt U (fixedEnv U) r)⁻¹ * acc * evalTreeAt U (fixedEnv U) r =
                  acc := by
                calc (evalTreeAt U (fixedEnv U) r)⁻¹ * acc * evalTreeAt U (fixedEnv U) r
                    = (evalTreeAt U (fixedEnv U) r)⁻¹ * (evalTreeAt U (fixedEnv U) r * acc) := by
                        rw [mul_assoc, hcomm.eq]
                  _ = acc := by simp
              simp only [List.filterMap_cons, WTreeEndpoint.dropIdx, lt_self_iff_false, ↓reduceIte,
                strandBotAcc_head, hconj]
              exact ih acc hacc hrest
            · have hlift : ∃ m, liftIdx k m = r ∧
                  WTreeEndpoint.dropIdx k (.head r) = some (.head m) := by
                by_cases hlt : r < k
                · exact ⟨r, by simp [liftIdx, hlt], by simp [WTreeEndpoint.dropIdx, hlt]⟩
                · refine ⟨r - 1, by simp only [liftIdx]; split_ifs <;> omega, ?_⟩
                  simp only [WTreeEndpoint.dropIdx, hlt, hrk, ↓reduceIte]
              rcases hlift with ⟨m, rfl, hdrop⟩
              simp only [List.filterMap_cons, hdrop, strandBotAcc_head, heval' m]
              exact ih _ (conj_mem_normClosureOf s hacc) hrest
        | tail r j =>
            simp only [List.filterMap_cons]
            cases hdrop : WTreeEndpoint.dropIdx k (.tail r j) with
            | none =>
                simp only [strandBotAcc_tail]
                exact ih acc hacc hrest
            | some e' =>
                have htail_e : ∃ r', e' = .tail r' j := by
                  cases e' with
                  | head m =>
                      have := dropIdx_eq_some_iff.mp hdrop
                      cases this
                  | tail r' j' =>
                      have h1 := dropIdx_eq_some_iff.mp hdrop
                      cases h1
                      exact ⟨r', rfl⟩
                rcases htail_e with ⟨r', rfl⟩
                simp only [strandBotAcc_tail]
                exact ih acc hacc hrest
  have htail : ∀ (s : Fin n) (m idx : ℕ) (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      acc ∈ normClosureOf s →
      (∀ e ∈ l, e = .head k → s = U.trees[k].head) →
      strandTailAcc? (U.removeTree k) env' m idx acc (l.filterMap (WTreeEndpoint.dropIdx k)) =
        strandTailAcc? U (fixedEnv U) (liftIdx k m) idx acc l := by
    intro s m idx l acc hacc hkhead
    induction l generalizing acc with
    | nil => simp [strandTailAcc?_eq_none_of_isEmpty]
    | cons a rest ih =>
        have hrest : ∀ e ∈ rest, e = .head k → s = U.trees[k].head := fun e he ↦
          hkhead e (List.mem_cons_of_mem _ he)
        cases a with
        | head r =>
            by_cases hrk : r = k
            · subst hrk
              have hs : s = U.trees[r].head := hkhead (.head r) List.mem_cons_self rfl
              have hcomm : Commute (evalTreeAt U (fixedEnv U) r) acc :=
                commute_of_mem_normalClosure_of (U.trees[r].head) heval_k (hs ▸ hacc)
              have hconj : (evalTreeAt U (fixedEnv U) r)⁻¹ * acc * evalTreeAt U (fixedEnv U) r =
                  acc := by
                calc (evalTreeAt U (fixedEnv U) r)⁻¹ * acc * evalTreeAt U (fixedEnv U) r
                    = (evalTreeAt U (fixedEnv U) r)⁻¹ * (evalTreeAt U (fixedEnv U) r * acc) := by
                        rw [mul_assoc, hcomm.eq]
                  _ = acc := by simp
              simp only [List.filterMap_cons, WTreeEndpoint.dropIdx, lt_self_iff_false, ↓reduceIte,
                strandTailAcc?_head, hconj]
              exact ih acc hacc hrest
            · have hlift : ∃ m', liftIdx k m' = r ∧
                  WTreeEndpoint.dropIdx k (.head r) = some (.head m') := by
                by_cases hlt : r < k
                · exact ⟨r, by simp [liftIdx, hlt], by simp [WTreeEndpoint.dropIdx, hlt]⟩
                · refine ⟨r - 1, by simp only [liftIdx]; split_ifs <;> omega, ?_⟩
                  simp only [WTreeEndpoint.dropIdx, hlt, hrk, ↓reduceIte]
              rcases hlift with ⟨m', rfl, hdrop⟩
              simp only [List.filterMap_cons, hdrop, strandTailAcc?_head, heval' m']
              exact ih _ (conj_mem_normClosureOf s hacc) hrest
        | tail r j =>
            simp only [List.filterMap_cons]
            by_cases hrk : r = k
            · subst hrk
              have hne : r ≠ liftIdx r m := by simp only [liftIdx]; split_ifs <;> omega
              simp only [WTreeEndpoint.dropIdx, lt_self_iff_false, ↓reduceIte, strandTailAcc?_tail,
                hne, false_and]
              exact ih acc hacc hrest
            · have hlift : ∃ r', liftIdx k r' = r ∧
                  WTreeEndpoint.dropIdx k (.tail r j) = some (.tail r' j) := by
                by_cases hlt : r < k
                · exact ⟨r, by simp [liftIdx, hlt], by simp [WTreeEndpoint.dropIdx, hlt]⟩
                · refine ⟨r - 1, by simp only [liftIdx]; split_ifs <;> omega, ?_⟩
                  simp only [WTreeEndpoint.dropIdx, hlt, hrk, ↓reduceIte]
              rcases hlift with ⟨r', hr'eq, hdrop⟩
              have heq_iff : (r' = m ∧ j = idx) ↔ (r = liftIdx k m ∧ j = idx) := by
                rw [← hr'eq]
                constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
                · rw [h1]
                · simp only [liftIdx] at h1; split_ifs at h1 <;> omega
              simp only [hdrop, strandTailAcc?_tail, heq_iff]
              split_ifs
              · rfl
              · exact ih acc hacc hrest
  have hkhead_strand :
      ∀ (s : Fin n) (e : WTreeEndpoint), e ∈ U.strands s → e = .head k → s = U.trees[k].head := by
    intro s e he hhead
    subst hhead
    have hcnt := hU.1 k hk s
    have hpos : 0 < (U.strands s).count (.head k) := List.count_pos_iff.mpr he
    by_contra hne
    simp [hne] at hcnt
    omega
  have hstep : unionStep (U.removeTree k) env' = env' := by
    funext m idx
    change unionStep (U.removeTree k) env' m idx = fixedEnv U (liftIdx k m) idx
    conv_rhs => rw [← unionStep_fixedEnv U]
    by_cases hm : m < (U.trees.eraseIdx k).length
    · have hm' : liftIdx k m < U.trees.length := by
        simp only [List.length_eraseIdx, hk, ↓reduceIte] at hm
        simp only [liftIdx]; split_ifs <;> omega
      have hrem_get : (U.removeTree k).trees[m]? = some (U.trees[liftIdx k m]) := by
        simp only [removeTree_trees, List.getElem?_eq_getElem hm, getElem_eraseIdx _ hm]
      simp only [unionStep_def, hrem_get, List.getElem?_eq_getElem hm']
      by_cases hidx : idx < U.trees[liftIdx k m].tails.length
      · set s := U.trees[liftIdx k m].tailAt idx
        simp only [hidx, ↓reduceIte, removeTree_strands]
        rw [htail s m idx (U.strands s) (of s) (of_mem_normClosureOf s) (hkhead_strand s)]
      · simp [hidx]
    · have hm' : ¬ liftIdx k m < U.trees.length := by
        simp only [List.length_eraseIdx, hk, ↓reduceIte] at hm
        simp only [liftIdx]; split_ifs <;> omega
      have hrem_none : (U.removeTree k).trees[m]? = none := by
        simp only [removeTree_trees]
        exact List.getElem?_eq_none (Nat.le_of_not_lt hm)
      simp only [unionStep_def, hrem_none, List.getElem?_eq_none (Nat.le_of_not_lt hm')]
  have hfixed : fixedEnv (U.removeTree k) = env' := (eq_fixedEnv_of_unionStep_eq hstep).symm
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro s
  rw [hfixed, removeTree_strands]
  exact hbot s (U.strands s) (of s) (of_mem_normClosureOf s) (hkhead_strand s)

/-- The single-tree union `WTreeUnion.ofTree T` is valid for any `T : ImmersedWTree n`. -/
theorem valid_ofTree {n : ℕ} (T : ImmersedWTree n) : (ofTree T).Valid := by
  rw [valid_iff]
  have hfilter : ∀ (s : Fin n) (len idx : ℕ),
      ((List.range len).filterMap fun j ↦
          if T.tails[j]? = some s then some (WTreeEndpoint.tail 0 j) else none).count
        (.tail 0 idx) = if idx < len ∧ T.tails[idx]? = some s then 1 else 0 := by
    intro s len
    induction len with
    | zero => intro idx; simp
    | succ len ih =>
        intro idx
        rw [List.range_succ, List.filterMap_append, List.count_append, ih idx]
        simp only [List.filterMap_cons, List.filterMap_nil]
        by_cases hlen : len = idx
        · subst hlen
          have hlt : ¬ len < len := by omega
          simp only [hlt, false_and, ↓reduceIte, zero_add, Nat.lt_succ_self, true_and]
          by_cases hmem : T.tails[len]? = some s <;> simp [hmem]
        · have hne : WTreeEndpoint.tail 0 len ≠ WTreeEndpoint.tail 0 idx := fun h ↦
            hlen (by cases h; rfl)
          have hzero : ([WTreeEndpoint.tail 0 len]).count (.tail 0 idx) = 0 := by
            rw [List.count_cons_of_ne hne, List.count_nil]
          have hlt_iff : idx < len + 1 ↔ idx < len := by omega
          by_cases hmem : T.tails[len]? = some s <;> simp [hmem, hzero, hlt_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk s
    simp only [ofTree_trees, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [ofTree_trees, List.getElem_cons_zero, ofTree_strands, List.count_append]
    have hnone : ((List.range T.tails.length).filterMap fun j ↦
        if T.tails[j]? = some s then some (WTreeEndpoint.tail 0 j) else none).count
          (.head 0) = 0 := by
      rw [List.count_eq_zero, List.mem_filterMap]
      rintro ⟨j, _, hj⟩
      split_ifs at hj; cases hj
    rw [hnone, add_zero]
    split_ifs; all_goals simp_all
  · intro k hk idx hidx s
    simp only [ofTree_trees, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [ofTree_trees, List.getElem_cons_zero] at hidx
    simp only [ofTree_trees, List.getElem_cons_zero, ofTree_strands, List.count_append]
    have hhead : (if s = T.head then [WTreeEndpoint.head 0] else []).count (.tail 0 idx) = 0 := by
      split_ifs <;> simp
    rw [hhead, zero_add, hfilter s T.tails.length idx]
    simp only [hidx, true_and, List.getElem?_eq_getElem hidx, Option.some.injEq, eq_comm]
  · intro s e he
    simp only [ofTree_strands, List.mem_append, List.mem_filterMap, List.mem_range] at he
    rcases he with h | ⟨j, hj, hje⟩
    · split_ifs at h <;> simp_all [ofTree_trees]
    · split_ifs at hje
      cases hje
      exact ⟨by simp [ofTree_trees], by simpa [ofTree_trees] using hj⟩

private lemma artinRep_evalBranch_of_headSubgroup {n : ℕ} (head : Fin n) (b : WTreeBranch n)
    (env : ℕ → ReducedFreeGroup n) (offset : ℕ) (hhead : head ∉ b.tails)
    (henv : ∀ j (hj : j < b.tails.length), env (offset + j) = of b.tails[j])
    {u : HomotopyWeldedBraidGroup n} (hu : u ∈ headSubgroup n head) :
    artinRep n u (evalBranch env offset b) = evalBranch env offset b := by
  induction b generalizing offset with
  | leaf tail side twists =>
      have hne : tail ≠ head := fun h ↦ hhead (by simp [h])
      have h0 := henv 0 (by simp)
      simp only [WTreeBranch.tails_leaf, List.getElem_cons_zero, add_zero] at h0
      have hfix := artinRep_of_mem_headSubgroup_ne hne hu
      simp only [evalBranch_leaf, h0]
      split_ifs
      · exact hfix
      · rw [map_inv, hfix]
  | branch l r twists ihl ihr =>
      have hne_l : head ∉ l.tails := fun h ↦ hhead (by simp [WTreeBranch.tails_branch, h])
      have hne_r : head ∉ r.tails := fun h ↦ hhead (by simp [WTreeBranch.tails_branch, h])
      have hl : ∀ j (hj : j < l.tails.length), env (offset + j) = of l.tails[j] := fun j hj ↦ by
        have h := henv j (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simpa [WTreeBranch.tails_branch, List.getElem_append_left hj] using h
      have hr : ∀ j (hj : j < r.tails.length),
          env (offset + l.tails.length + j) = of r.tails[j] := fun j hj ↦ by
        have h := henv (l.tails.length + j)
          (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simp only [WTreeBranch.tails_branch, List.getElem_append_right (by omega :
          l.tails.length ≤ l.tails.length + j), Nat.add_sub_cancel_left] at h
        simpa [add_assoc] using h
      have f1 := ihl offset hne_l hl
      have f2 := ihr (offset + l.tails.length) hne_r hr
      simp only [evalBranch_branch]
      split_ifs <;> simp only [map_mul, map_inv, f1, f2]

private lemma artinRep_branch_of_not_mem {n : ℕ} (head : Fin n) (b : WTreeBranch n)
    (env : ℕ → ReducedFreeGroup n) (offset : ℕ)
    (hhead : head ∉ b.tails)
    (henv : ∀ j (hj : j < b.tails.length), env (offset + j) = of b.tails[j]) :
    artinRep n (b.surgery head) (of head) =
      (evalBranch env offset b)⁻¹ * of head * evalBranch env offset b := by
  have hmem_avoid : ∀ (b' : WTreeBranch n) (off : ℕ),
      (∀ j (hj : j < b'.tails.length), env (off + j) = of b'.tails[j]) →
      head ∉ b'.tails →
      ∀ u : HomotopyWeldedBraidGroup n, u ∈ headSubgroup n head →
        artinRep n u (evalBranch env off b') = evalBranch env off b' :=
    fun b' off hoff hb' _ hu ↦ artinRep_evalBranch_of_headSubgroup head b' env off hb' hoff hu
  induction b generalizing offset with
  | leaf tail side twists =>
      have hne : head ≠ tail := fun h ↦ hhead (by simp [h])
      have h0 := henv 0 (by simp)
      simp only [WTreeBranch.tails_leaf, List.getElem_cons_zero, add_zero] at h0
      simp only [WTreeBranch.surgery_leaf, hne, ↓reduceDIte, evalBranch_leaf, h0]
      split_ifs
      · rw [artinRep_chi]; simp
      · have hact : artinRep n (chi head tail hne) ((of tail) * of head * (of tail)⁻¹) =
            of head := by
          rw [map_mul, map_mul, map_inv, artinRep_chi, artinRep_chi]
          simp [hne.symm, mul_assoc]
        have hinv := congrArg (artinRep n (chi head tail hne)⁻¹) hact
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at hinv
        rw [inv_inv]
        exact hinv.symm
  | branch l r twists ihl ihr =>
      have hne_l : head ∉ l.tails := fun h ↦ hhead (by simp [WTreeBranch.tails_branch, h])
      have hne_r : head ∉ r.tails := fun h ↦ hhead (by simp [WTreeBranch.tails_branch, h])
      have hl : ∀ j (hj : j < l.tails.length), env (offset + j) = of l.tails[j] := fun j hj ↦ by
        have h := henv j (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simpa [WTreeBranch.tails_branch, List.getElem_append_left hj] using h
      have hr : ∀ j (hj : j < r.tails.length),
          env (offset + l.tails.length + j) = of r.tails[j] := fun j hj ↦ by
        have h := henv (l.tails.length + j)
          (by simp only [WTreeBranch.tails_branch, List.length_append]; omega)
        simp only [WTreeBranch.tails_branch, List.getElem_append_right (by omega :
          l.tails.length ≤ l.tails.length + j), Nat.add_sub_cancel_left] at h
        simpa [add_assoc] using h
      have ihl' := ihl offset hne_l hl
      have ihr' := ihr (offset + l.tails.length) hne_r hr
      set a := evalBranch env offset l
      set b' := evalBranch env (offset + l.tails.length) r
      set ua := l.surgery head
      set ub := r.surgery head
      have hua : ua ∈ headSubgroup n head := WTreeBranch.surgery_mem_headSubgroup head l
      have hub : ub ∈ headSubgroup n head := WTreeBranch.surgery_mem_headSubgroup head r
      have fa_b : artinRep n ua b' = b' := hmem_avoid r (offset + l.tails.length) hr hne_r ua hua
      have fa_inv_b : artinRep n ua⁻¹ b' = b' :=
        hmem_avoid r (offset + l.tails.length) hr hne_r ua⁻¹ ((headSubgroup n head).inv_mem hua)
      have ha_inv_fix : artinRep n ua⁻¹ a = a :=
        hmem_avoid l offset hl hne_l ua⁻¹ ((headSubgroup n head).inv_mem hua)
      have fb_inv_b : artinRep n ub⁻¹ b' = b' :=
        hmem_avoid r (offset + l.tails.length) hr hne_r ub⁻¹ ((headSubgroup n head).inv_mem hub)
      have fb_inv_a : artinRep n ub⁻¹ a = a :=
        hmem_avoid l offset hl hne_l ub⁻¹ ((headSubgroup n head).inv_mem hub)
      have iha_inv : artinRep n ua⁻¹ (of head) = a * of head * a⁻¹ := by
        have := congrArg (artinRep n ua⁻¹) ihl'
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
          map_mul, map_mul, map_inv, ha_inv_fix] at this
        calc artinRep n ua⁻¹ (of head)
            = a * (a⁻¹ * artinRep n ua⁻¹ (of head) * a) * a⁻¹ := by group
          _ = a * of head * a⁻¹ := by rw [← this]
      have ihb_inv : artinRep n ub⁻¹ (of head) = b' * of head * b'⁻¹ := by
        have := congrArg (artinRep n ub⁻¹) ihr'
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
          map_mul, map_mul, map_inv, fb_inv_b] at this
        calc artinRep n ub⁻¹ (of head)
            = b' * (b'⁻¹ * artinRep n ub⁻¹ (of head) * b') * b'⁻¹ := by group
          _ = b' * of head * b'⁻¹ := by rw [← this]
      have ha_fix : artinRep n ua a = a := hmem_avoid l offset hl hne_l ua hua
      have hstep1 : artinRep n ua⁻¹ (b'⁻¹ * of head * b') =
          b'⁻¹ * (a * of head * a⁻¹) * b' := by
        rw [map_mul, map_mul, map_inv _ b', fa_inv_b, iha_inv]
      have hstep2 : artinRep n ub⁻¹ (b'⁻¹ * (a * of head * a⁻¹) * b') =
          b'⁻¹ * (a * (b' * of head * b'⁻¹) * a⁻¹) * b' := by
        rw [map_mul, map_mul, map_inv _ b', map_mul, map_mul, map_inv _ a,
          fb_inv_b, fb_inv_a, ihb_inv]
      have hstep3 : artinRep n ua (b'⁻¹ * (a * (b' * of head * b'⁻¹) * a⁻¹) * b') =
          b'⁻¹ * (a * (b' * (a⁻¹ * of head * a) * b'⁻¹) * a⁻¹) * b' := by
        rw [map_mul, map_mul, map_inv _ b', map_mul, map_mul, map_inv _ a,
          map_mul, map_mul, map_inv _ b', fa_b, ha_fix, ihl']
      have hcomm : artinRep n (ua * ub⁻¹ * ua⁻¹ * ub) (of head) =
          (a * b'⁻¹ * a⁻¹ * b')⁻¹ * of head * (a * b'⁻¹ * a⁻¹ * b') := by
        rw [map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply,
          ihr', hstep1, hstep2, hstep3]
        group
      have hc_mem : ua * ub⁻¹ * ua⁻¹ * ub ∈ headSubgroup n head := by
        refine (headSubgroup n head).mul_mem ((headSubgroup n head).mul_mem
          ((headSubgroup n head).mul_mem hua ((headSubgroup n head).inv_mem hub))
          ((headSubgroup n head).inv_mem hua)) hub
      have hc_fix : artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹ (a * b'⁻¹ * a⁻¹ * b') =
          a * b'⁻¹ * a⁻¹ * b' := by
        have hinv_mem := (headSubgroup n head).inv_mem hc_mem
        have hl_fix : artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹ a = a :=
          hmem_avoid l offset hl hne_l _ hinv_mem
        have hr_fix : artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹ b' = b' :=
          hmem_avoid r (offset + l.tails.length) hr hne_r _ hinv_mem
        rw [map_mul, map_mul, map_mul, map_inv _ b', map_inv _ a, hl_fix, hr_fix]
      simp only [WTreeBranch.surgery_branch, evalBranch_branch]
      split_ifs
      · exact hcomm
      · have := congrArg (artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹) hcomm
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
          map_mul, map_mul, map_inv, hc_fix] at this
        calc artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹ (of head)
            = (a * b'⁻¹ * a⁻¹ * b') * ((a * b'⁻¹ * a⁻¹ * b')⁻¹ *
                artinRep n (ua * ub⁻¹ * ua⁻¹ * ub)⁻¹ (of head) * (a * b'⁻¹ * a⁻¹ * b')) *
                (a * b'⁻¹ * a⁻¹ * b')⁻¹ := by group
          _ = (a * b'⁻¹ * a⁻¹ * b') * of head * (a * b'⁻¹ * a⁻¹ * b')⁻¹ := by rw [← this]
          _ = (a * b'⁻¹ * a⁻¹ * b')⁻¹⁻¹ * of head * (a * b'⁻¹ * a⁻¹ * b')⁻¹ := by rw [inv_inv]

private lemma strandTailAcc?_of_no_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n) :
    ∀ l : List WTreeEndpoint, (∀ e ∈ l, ∃ r j, e = .tail r j) →
      strandTailAcc? U env k idx acc l = if .tail k idx ∈ l then some acc else none
  | [], _ => by simp [strandTailAcc?_eq_none_of_isEmpty]
  | e :: rest, hl => by
      rcases hl e List.mem_cons_self with ⟨r, j, rfl⟩
      rw [strandTailAcc?_tail]
      simp only [List.mem_cons]
      by_cases hkj : r = k ∧ j = idx
      · rcases hkj with ⟨rfl, rfl⟩
        simp
      · have hne : WTreeEndpoint.tail k idx ≠ .tail r j := fun h ↦ by
          cases h; exact hkj ⟨rfl, rfl⟩
        simp only [hkj, hne, false_or, ↓reduceIte]
        exact strandTailAcc?_of_no_head U env k idx acc rest fun e' he' ↦
          hl e' (List.mem_cons_of_mem _ he')

private lemma strandBotAcc_of_no_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (acc : ReducedFreeGroup n) :
    ∀ l : List WTreeEndpoint, (∀ e ∈ l, ∃ r j, e = .tail r j) →
      strandBotAcc U env acc l = acc
  | [], _ => strandBotAcc_nil U env acc
  | e :: rest, hl => by
      rcases hl e List.mem_cons_self with ⟨r, j, rfl⟩
      rw [strandBotAcc_tail]
      exact strandBotAcc_of_no_head U env acc rest fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')

/-- Single-tree `WTreeUnion.ofTree T` matches `T.weldedSurgery` in `HomotopyWeldedBraidGroup n`. -/
theorem ofTree_homotopySurgery {n : ℕ} (T : ImmersedWTree n) :
    (ofTree T).homotopySurgery = _root_.HomotopyWeldedBraidGroup.mk n T.weldedSurgery := by
  by_cases hrep : T.IsRepeated
  · have hrem : (ofTree T).removeTree 0 = empty n := by
      apply WTreeUnion.ext
      · simp [removeTree_trees, ofTree_trees, empty_trees]
      · funext s
        simp only [removeTree_strands, ofTree_strands, empty_strands, List.filterMap_eq_nil_iff,
          List.mem_append, List.mem_filterMap, List.mem_range]
        rintro e (h | ⟨j, _, hj⟩)
        · split_ifs at h with hs
          · simp_all [WTreeEndpoint.dropIdx]
          · simp at h
        · split_ifs at hj
          cases hj
          simp [WTreeEndpoint.dropIdx]
    have h0 : 0 < (ofTree T).trees.length := by simp [ofTree_trees]
    have hrep0 : ((ofTree T).trees[0]).IsRepeated := by simpa [ofTree_trees] using hrep
    have h1 := homotopySurgery_removeTree_of_isRepeated (valid_ofTree T) h0 hrep0
    rw [hrem, empty_homotopySurgery] at h1
    rw [← h1, ImmersedWTree.mk_weldedSurgery_eq_one_of_isRepeated hrep]
  · have hhead : T.head ∉ T.tails := by
      intro h
      apply hrep
      rw [ImmersedWTree.isRepeated_iff]
      exact WTree.isRepeated_of_head_mem_tails
        (by simpa [ImmersedWTree.head_toWTree, ImmersedWTree.tails_eq_toWTree] using h)
    let env₀ : ℕ → ℕ → ReducedFreeGroup n := fun m idx ↦
      if m = 0 ∧ idx < T.tails.length then of (T.tailAt idx) else 1
    have hstep : unionStep (ofTree T) env₀ = env₀ := by
      funext m idx
      cases m with
      | zero =>
          simp only [unionStep_def, ofTree_trees, List.getElem?_cons_zero]
          split_ifs with hidx
          · simp only [env₀, true_and, hidx, ↓reduceIte]
            have hne_head : T.tailAt idx ≠ T.head := by
              intro heq; apply hhead
              rw [← heq, ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx]
              exact List.getElem_mem hidx
            rw [ofTree_strands]
            simp only [hne_head, ↓reduceIte, List.nil_append]
            rw [strandTailAcc?_of_no_head]
            · have hmem : WTreeEndpoint.tail 0 idx ∈ (List.range T.tails.length).filterMap fun j ↦
                  if T.tails[j]? = some (T.tailAt idx) then some (.tail 0 j) else none := by
                refine List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩
                simp [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx]
              simp [hmem]
            · intro e he
              rcases List.mem_filterMap.mp he with ⟨j, _, hj⟩
              split_ifs at hj; cases hj; exact ⟨0, j, rfl⟩
          · simp [env₀, hidx]
      | succ m =>
          simp [unionStep_def, ofTree_trees, env₀]
    have hfixed : fixedEnv (ofTree T) = env₀ := (eq_fixedEnv_of_unionStep_eq hstep).symm
    refine Eq.symm (eq_homotopySurgery_of_artinRep fun s ↦ ?_)
    rw [ImmersedWTree.mk_weldedSurgery, hfixed]
    have henv_t : ∀ j (hj : j < T.toWTree.body.tails.length),
        env₀ 0 (0 + j) = of T.toWTree.body.tails[j] := by
      intro j hj
      have hj' : j < T.tails.length := by
        simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using hj
      simp only [zero_add, env₀, hj', true_and, ↓reduceIte]
      rw [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hj']
      simp [ImmersedWTree.tails_eq_toWTree, WTree.tails_def]
    have hhead_artin : artinRep n T.toWTree.surgery (of T.head) =
        (evalTree T (env₀ 0))⁻¹ * of T.head * evalTree T (env₀ 0) := by
      have hb := artinRep_branch_of_not_mem T.head T.toWTree.body (env₀ 0) 0
        (by simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using hhead) henv_t
      rw [evalTree_def, WTree.surgery_def]
      cases hside : T.headSide
      · simpa [ImmersedWTree.headSide_toWTree, ImmersedWTree.head_toWTree,
          ImmersedWTree.body_toWTree, hside] using hb
      · have hact : artinRep n (T.toWTree.body.surgery T.head)⁻¹ (of T.head) =
            evalBranch (env₀ 0) 0 T.toWTree.body * of T.head *
              (evalBranch (env₀ 0) 0 T.toWTree.body)⁻¹ := by
          have hfx : artinRep n (T.toWTree.body.surgery T.head)⁻¹
              (evalBranch (env₀ 0) 0 T.toWTree.body) = evalBranch (env₀ 0) 0 T.toWTree.body :=
            artinRep_evalBranch_of_headSubgroup T.head T.toWTree.body (env₀ 0) 0
              (by simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using hhead) henv_t
              ((headSubgroup n T.head).inv_mem (WTreeBranch.surgery_mem_headSubgroup T.head _))
          have := congrArg (artinRep n (T.toWTree.body.surgery T.head)⁻¹) hb
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
            map_mul, map_mul, map_inv, hfx] at this
          calc artinRep n (T.toWTree.body.surgery T.head)⁻¹ (of T.head)
              = evalBranch (env₀ 0) 0 T.toWTree.body *
                  ((evalBranch (env₀ 0) 0 T.toWTree.body)⁻¹ *
                    artinRep n (T.toWTree.body.surgery T.head)⁻¹ (of T.head) *
                    evalBranch (env₀ 0) 0 T.toWTree.body) *
                  (evalBranch (env₀ 0) 0 T.toWTree.body)⁻¹ := by group
            _ = evalBranch (env₀ 0) 0 T.toWTree.body * of T.head *
                  (evalBranch (env₀ 0) 0 T.toWTree.body)⁻¹ := by rw [← this]
        simpa [ImmersedWTree.headSide_toWTree, ImmersedWTree.head_toWTree,
          ImmersedWTree.body_toWTree, hside] using hact
    by_cases hs : s = T.head
    · subst hs
      have hnone : ∀ e ∈ (List.range T.tails.length).filterMap (fun j ↦
          if T.tails[j]? = some T.head then some (WTreeEndpoint.tail 0 j) else none),
          ∃ r j, e = .tail r j := by
        intro e he
        rcases List.mem_filterMap.mp he with ⟨j, _, hj⟩
        split_ifs at hj; cases hj; exact ⟨0, j, rfl⟩
      rw [ofTree_strands]
      simp only [↓reduceIte, strandBotAcc_append, strandBotAcc_head, strandBotAcc_nil,
        evalTreeAt_def, ofTree_trees, List.getElem?_cons_zero]
      rw [strandBotAcc_of_no_head _ _ _ _ hnone]
      exact hhead_artin
    · have hne : s ≠ T.toWTree.head := by simpa [ImmersedWTree.head_toWTree] using hs
      rw [WTree.artinRep_surgery_of_ne_head hne]
      have hnone : ∀ e ∈ (List.range T.tails.length).filterMap (fun j ↦
          if T.tails[j]? = some s then some (WTreeEndpoint.tail 0 j) else none),
          ∃ r j, e = .tail r j := by
        intro e he
        rcases List.mem_filterMap.mp he with ⟨j, _, hj⟩
        split_ifs at hj; cases hj; exact ⟨0, j, rfl⟩
      rw [ofTree_strands]
      simp only [hs, ↓reduceIte, List.nil_append]
      exact (strandBotAcc_of_no_head _ _ _ _ hnone).symm

end WTreeUnion

end RepeatedVanishing

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
