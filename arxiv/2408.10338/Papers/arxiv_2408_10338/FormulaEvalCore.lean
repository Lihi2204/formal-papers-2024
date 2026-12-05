module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import Papers.arxiv_2408_10338.FormulaEvalDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced 1-Hole Centroid Decomposition and Base-6 DFS Automaton

This module defines the Brent 1-hole centroid split (`splitNode`), the balanced virtual
Ben-Or–Cleve evaluation tree (`EvalTask`), and the two-phase base-6 DFS evaluator
(`dfsStep`, `dfs_eval_correct`) for preorder binary arithmetic formulas.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing.MultiTapeTM

/-! ### Part 4: Centroid Split Node and Balanced Virtual Evaluation Tree -/

/-- One step of the heavy-child walk (for `h = none`) or path-to-hole walk (for `h = some v`)
used to locate the centroid split node `splitNode F u h`. -/
@[expose]
def splitStep (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) : Option ℕ :=
  let nd := F.getD cur default
  if nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 then
    let l := cur + 1
    let r := nd.rightChild
    let ls := (F.getD l default).subSize
    let rs := (F.getD r default).subSize
    match h with
    | none =>
      let us := (F.getD u default).subSize
      if ls ≥ rs then
        if 2 * ls > us then some l else none
      else
        if 2 * rs > us then some r else none
    | some v =>
      if cur = v then none
      else
        let seg := (F.getD u default).subSize - (F.getD v default).subSize
        let vs := (F.getD v default).subSize
        let c := if v < r then l else r
        let cs := (F.getD c default).subSize
        if 2 * (cs - vs) > seg then some c else none
  else none

/-- Fuelled centroid walk computing `splitNode F u h`. -/
@[expose]
def splitWalk (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    match splitStep F u h cur with
    | none => cur
    | some nxt => splitWalk F u h fuel nxt

/-- The centroid split node `p = splitNode F u h` inside the 1-hole segment `(u, h)`. -/
@[expose]
def splitNode (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : ℕ :=
  splitWalk F u h F.length u

/-- One-step centroid expansion `splitStep`. -/
theorem splitStep_eq (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) :
    splitStep F u h cur =
      (let nd := F.getD cur default
       if nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 then
         let l := cur + 1; let r := nd.rightChild
         let ls := (F.getD l default).subSize; let rs := (F.getD r default).subSize
         match h with
         | none =>
           let us := (F.getD u default).subSize
           if ls ≥ rs then if 2 * ls > us then some l else none
           else if 2 * rs > us then some r else none
         | some v =>
           if cur = v then none
           else
             let seg := (F.getD u default).subSize - (F.getD v default).subSize
             let vs := (F.getD v default).subSize
             let c := if v < r then l else r
             let cs := (F.getD c default).subSize
             if 2 * (cs - vs) > seg then some c else none
       else none) := by
  rfl

/-- Zero-fuel base case of `splitWalk`. -/
theorem splitWalk_zero (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) :
    splitWalk F u h 0 cur = cur := by
  rfl

/-- Successor step of `splitWalk`. -/
theorem splitWalk_succ (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (fuel cur : ℕ) :
    splitWalk F u h (fuel + 1) cur =
      match splitStep F u h cur with
      | none => cur
      | some nxt => splitWalk F u h fuel nxt := by
  rfl

/-- Expansion of `splitNode F u h`. -/
theorem splitNode_eq (F : List FormulaNode) (u : ℕ) (h : Option ℕ) :
    splitNode F u h = splitWalk F u h F.length u := by
  rfl

/-- Validity predicate for a segment `(u, h)`: `u < F.length`, and if `h = some v` then `v` lies
strictly inside or at `u`'s subtree. -/
@[expose]
def ValidSeg (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : Prop :=
  ∃ hu : u < F.length, ∀ v, h = some v → u ≤ v ∧ v < u + F[u].subSize

/-- Size of a 1-hole segment `(u, h)`. -/
@[expose]
def segSize (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : ℕ :=
  match h with
  | none => (F.getD u default).subSize
  | some v => (F.getD u default).subSize - (F.getD v default).subSize

theorem splitStep_spec {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {u cur nxt : ℕ} {h : Option ℕ}
    (hu : u < F.length) (hcur : cur < F.length)
    (hlo : u ≤ cur) (hhi : cur < u + F[u].subSize)
    (hh : ∀ v, h = some v → cur ≤ v ∧ v < cur + F[cur].subSize)
    (hstep : splitStep F u h cur = some nxt) :
    cur < nxt ∧ ∃ hnxt : nxt < F.length,
      u ≤ nxt ∧ nxt < u + F[u].subSize ∧
      (∀ v, h = some v → nxt ≤ v ∧ v < nxt + F[nxt].subSize) ∧
      2 * segSize F nxt h > segSize F u h := by
  have hget_u : F.getD u default = F[u] := by simp [List.getD_eq_getElem?_getD, hu]
  have hget_cur : F.getD cur default = F[cur] := by simp [List.getD_eq_getElem?_getD, hcur]
  unfold splitStep at hstep
  dsimp only at hstep
  rw [hget_cur] at hstep
  by_cases hop : F[cur].op = 1 ∨ F[cur].op = 2 ∨ F[cur].op = 3
  · simp only [hop, ↓reduceIte] at hstep
    obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 cur hcur).2.2 hop
    have hl_lt : cur + 1 < F.length := by omega
    have hr_lt : F[cur].rightChild < F.length := by omega
    have hl_sz := hl hl_lt
    have hr_sz := hr hr_lt
    have ⟨_, hcur_nest⟩ := hF.subtree_nested (F.length - u) u cur rfl hu hlo hhi
    have hget_l : F.getD (cur + 1) default = F[cur + 1] := by
      simp [List.getD_eq_getElem?_getD, hl_lt]
    have hget_r : F.getD F[cur].rightChild default = F[F[cur].rightChild] := by
      simp [List.getD_eq_getElem?_getD, hr_lt]
    cases h with
    | none =>
      simp only [hget_u, hget_l, hget_r] at hstep
      split_ifs at hstep with hge hgt1 hgt2
      · injection hstep with hnxt; subst hnxt
        refine ⟨by omega, hl_lt, by omega, by omega, (fun _ hc => by cases hc), ?_⟩
        simp only [segSize, hget_u, hget_l]; exact hgt1
      · injection hstep with hnxt; subst hnxt
        refine ⟨by omega, hr_lt, by omega, by omega, (fun _ hc => by cases hc), ?_⟩
        simp only [segSize, hget_u, hget_r]; exact hgt2
    | some v =>
      obtain ⟨hv_lo, hv_hi⟩ := hh v rfl
      have hv_lt : v < F.length := lt_of_lt_of_le hv_hi (hF.add_subSize_le hcur)
      have hget_v : F.getD v default = F[v] := by simp [List.getD_eq_getElem?_getD, hv_lt]
      simp only [hget_u, hget_v] at hstep
      by_cases heqv : cur = v
      · simp [heqv] at hstep
      · simp only [heqv, ↓reduceIte] at hstep
        by_cases hside : v < F[cur].rightChild
        · simp only [hside, ↓reduceIte, hget_l] at hstep
          split_ifs at hstep with hgt
          injection hstep with hnxt; subst hnxt
          refine ⟨by omega, hl_lt, by omega, by omega, fun w hw => ?_, ?_⟩
          · injection hw with hw; subst hw; omega
          · simp only [segSize, hget_u, hget_v, hget_l]; exact hgt
        · simp only [hside, ↓reduceIte, hget_r] at hstep
          split_ifs at hstep with hgt
          injection hstep with hnxt; subst hnxt
          refine ⟨by omega, hr_lt, by omega, by omega, fun w hw => ?_, ?_⟩
          · injection hw with hw; subst hw; omega
          · simp only [segSize, hget_u, hget_v, hget_r]; exact hgt
  · simp [hop] at hstep

/-- Complete specification of `splitNode F u h`: it lands at an internal node `p` inside `(u, h)`
(when `(u, h)` is non-base) such that `2 * segSize F u (some p) ≤ segSize F u h`, and every child
of `p` has halved size (or, for the side child in the hole case, strictly smaller size with no
hole).
-/
theorem splitNode_spec {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {u : ℕ} {h : Option ℕ} (hu : u < F.length)
    (hh : ∀ v, h = some v → u ≤ v ∧ v < u + F[u].subSize)
    (hnonbase : h ≠ some u ∧ (F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3)) :
    let p := splitNode F u h
    ∃ hp : p < F.length,
      u ≤ p ∧ p < u + F[u].subSize ∧
      (∀ v, h = some v → p ≤ v ∧ v < p + F[p].subSize) ∧
      h ≠ some p ∧
      (F[p].op = 1 ∨ F[p].op = 2 ∨ F[p].op = 3) ∧
      2 * segSize F u (some p) ≤ segSize F u h ∧
      (h = none →
        2 * segSize F (p + 1) none ≤ F[u].subSize ∧
        2 * segSize F F[p].rightChild none ≤ F[u].subSize) ∧
      (∀ v, h = some v →
        let r := F[p].rightChild
        let cIn := if v < r then p + 1 else r
        let cOut := if v < r then r else p + 1
        2 * segSize F cIn (some v) ≤ segSize F u (some v) ∧
        segSize F cOut none < segSize F u (some v)) := by
  have hwalk : ∀ fuel cur (hcur : cur < F.length),
      F.length - cur ≤ fuel →
      u ≤ cur → cur < u + F[u].subSize →
      (∀ v, h = some v → cur ≤ v ∧ v < cur + F[cur].subSize) →
      2 * segSize F cur h > segSize F u h →
      let p := splitWalk F u h fuel cur
      ∃ hp : p < F.length,
        u ≤ p ∧ p < u + F[u].subSize ∧
        (∀ v, h = some v → p ≤ v ∧ v < p + F[p].subSize) ∧
        2 * segSize F p h > segSize F u h ∧
        splitStep F u h p = none := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur hcur hfl; omega
    | succ fuel ih =>
      intro cur hcur hfl hlo hhi hhcur hgt
      rw [splitWalk]
      cases hst : splitStep F u h cur with
      | none => exact ⟨hcur, hlo, hhi, hhcur, hgt, hst⟩
      | some nxt =>
        obtain ⟨hinc, hnxt, hlo', hhi', hh', hgt'⟩ :=
          splitStep_spec hF hu hcur hlo hhi hhcur hst
        exact ih nxt hnxt (by omega) hlo' hhi' hh' hgt'
  have hseg_pos : 0 < segSize F u h := by
    have hget_u : F.getD u default = F[u] := by simp [List.getD_eq_getElem?_getD, hu]
    cases h with
    | none =>
      simp only [segSize, hget_u]
      exact hF.subSize_pos hu
    | some v =>
      obtain ⟨hv_lo, hv_hi⟩ := hh v rfl
      have hv_ne : u ≠ v := fun heq => hnonbase.1 (by simp [heq])
      have hv_lt : v < F.length := lt_of_lt_of_le hv_hi (hF.add_subSize_le hu)
      have hget_v : F.getD v default = F[v] := by simp [List.getD_eq_getElem?_getD, hv_lt]
      have ⟨_, hnest⟩ := hF.subtree_nested (F.length - u) u v rfl hu hv_lo hv_hi
      simp only [segSize, hget_u, hget_v]
      omega
  dsimp only
  set p := splitNode F u h with hp_def
  obtain ⟨hp, hlo, hhi, hhp, hgt, hstop⟩ :=
    hwalk F.length u hu (by omega) le_rfl (by have := hF.subSize_pos hu; omega) hh (by omega)
  change p < F.length at hp
  change u ≤ p at hlo
  change p < u + F[u].subSize at hhi
  change ∀ v, h = some v → p ≤ v ∧ v < p + F[p].subSize at hhp
  change 2 * segSize F p h > segSize F u h at hgt
  change splitStep F u h p = none at hstop
  have hget_u : F.getD u default = F[u] := by simp [List.getD_eq_getElem?_getD, hu]
  have hget_p : F.getD p default = F[p] := by simp [List.getD_eq_getElem?_getD, hp]
  have hne_p : h ≠ some p := by
    intro heq
    rw [heq] at hgt
    simp [segSize] at hgt
  have hp_int : F[p].op = 1 ∨ F[p].op = 2 ∨ F[p].op = 3 := by
    by_contra hnot
    have hleaf := (hF.2.2 p hp).2.1 (by have := (hF.2.2 p hp).1; omega)
    cases h with
    | none =>
      have hsz_u : 2 ≤ F[u].subSize := by
        obtain ⟨a1, a2, _⟩ := (hF.2.2 u hu).2.2 hnonbase.2; omega
      simp only [segSize, hget_u, hget_p, hleaf] at hgt
      omega
    | some v =>
      obtain ⟨hv_lo, hv_hi⟩ := hhp v rfl
      have : p = v := by omega
      exact hne_p (by simp [this])
  obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 p hp).2.2 hp_int
  have hl_lt : p + 1 < F.length := by omega
  have hr_lt : F[p].rightChild < F.length := by omega
  have hl_sz := hl hl_lt
  have hr_sz := hr hr_lt
  have hget_l : F.getD (p + 1) default = F[p + 1] := by simp [List.getD_eq_getElem?_getD, hl_lt]
  have hget_r : F.getD F[p].rightChild default = F[F[p].rightChild] := by
    simp [List.getD_eq_getElem?_getD, hr_lt]
  have hhalf_top : 2 * segSize F u (some p) ≤ segSize F u h := by
    cases h with
    | none =>
      simp only [segSize, hget_u, hget_p] at hgt ⊢
      omega
    | some v =>
      obtain ⟨hv_lo, hv_hi⟩ := hhp v rfl
      have hv_lt : v < F.length := lt_of_lt_of_le hv_hi (hF.add_subSize_le hp)
      have hget_v : F.getD v default = F[v] := by simp [List.getD_eq_getElem?_getD, hv_lt]
      have ⟨_, hnest_p⟩ := hF.subtree_nested (F.length - u) u p rfl hu hlo hhi
      have ⟨_, hnest_v⟩ := hF.subtree_nested (F.length - p) p v rfl hp hv_lo hv_hi
      simp only [segSize, hget_u, hget_p, hget_v] at hgt ⊢
      omega
  refine ⟨hp, hlo, hhi, hhp, hne_p, hp_int, hhalf_top, ?_, ?_⟩
  · intro hnone
    subst hnone
    unfold splitStep at hstop
    dsimp only at hstop
    simp only [hget_p, hp_int, ↓reduceIte, hget_u, hget_l, hget_r] at hstop
    simp only [segSize, hget_l, hget_r]
    split_ifs at hstop with hge hgt1 hgt2
    · omega
    · omega
  · intro v hv
    subst hv
    obtain ⟨hv_lo, hv_hi⟩ := hhp v rfl
    have hv_lt : v < F.length := lt_of_lt_of_le hv_hi (hF.add_subSize_le hp)
    have hget_v : F.getD v default = F[v] := by simp [List.getD_eq_getElem?_getD, hv_lt]
    have hne_pv : p ≠ v := fun heq => hne_p (by simp [heq])
    unfold splitStep at hstop
    dsimp only at hstop
    simp only [hget_p, hp_int, ↓reduceIte, hne_pv, hget_u, hget_v] at hstop
    have hpos_v := hF.subSize_pos hv_lt
    by_cases hside : v < F[p].rightChild
    · simp only [hside, ↓reduceIte, hget_l] at hstop ⊢
      have hnotgt : ¬(2 * (F[p + 1].subSize - F[v].subSize) > F[u].subSize - F[v].subSize) := by
        intro hbad; simp [hbad] at hstop
      have ⟨_, hnest_p⟩ := hF.subtree_nested (F.length - u) u p rfl hu hlo hhi
      have ⟨_, hnest_v⟩ := hF.subtree_nested (F.length - (p + 1)) (p + 1) v rfl hl_lt
        (by omega) (by omega)
      simp only [segSize, hget_u, hget_v, hget_l, hget_r]
      omega
    · simp only [hside, ↓reduceIte, hget_r] at hstop ⊢
      have hnotgt : ¬(2 * (F[F[p].rightChild].subSize - F[v].subSize) >
          F[u].subSize - F[v].subSize) := by
        intro hbad; simp [hbad] at hstop
      have ⟨_, hnest_p⟩ := hF.subtree_nested (F.length - u) u p rfl hu hlo hhi
      have ⟨_, hnest_v⟩ := hF.subtree_nested (F.length - F[p].rightChild)
        F[p].rightChild v rfl hr_lt (by omega) (by omega)
      simp only [segSize, hget_u, hget_v, hget_l, hget_r]
      omega

/-- A node in the balanced virtual Ben-Or–Cleve evaluation tree.
`kind = 0`: `seg(u, hole, b)` — evaluate `evalSeg F u hole (if b then 1 else 0)`;
`kind = 1`: `diff(u, p)` — evaluate `evalSeg F u (some p) 1 - evalSeg F u (some p) 0`;
`kind = 2`: `atNode(p, hole, b)` — evaluate the binary gate at `p` directly on its children. -/
@[ext]
structure EvalTask where
  /-- Task variant (`0`: segment, `1`: 1-hole difference, `2`: direct gate evaluation). -/
  kind : ℕ
  /-- Root preorder index of the formula segment or binary gate. -/
  u : ℕ
  /-- Optional hole preorder index inside the segment. -/
  hole : Option ℕ
  /-- Boolean value plugged into the hole (`false ↦ 0`, `true ↦ 1`). -/
  b : Bool
  /-- Target row index (`< 3`) of the elementary matrix entry. -/
  i : ℕ
  /-- Target column index (`< 3`) of the elementary matrix entry. -/
  j : ℕ
  /-- Sign flip flag (`true` negates the elementary matrix scalar). -/
  neg : Bool
  deriving DecidableEq, Repr, Inhabited

/-- LogSpace encoding of `EvalTask`. -/
enc_structure encEvalTask : EvalTask logspace where
  kind : encNat, u : encNat, hole : (encOption encNat), b : encBool,
  i : encNat, j : encNat, neg : encBool

/-- Root task computing `E_{0, 2}(evalFormula F)`. -/
@[expose]
def rootTask : EvalTask := ⟨0, 0, none, false, 0, 2, false⟩

/-- Mathematical value (in any commutative ring `R`) represented by an `EvalTask`. -/
def evalTaskVal {R : Type*} [CommRing R] (F : List FormulaNode) (t : EvalTask) : R :=
  let raw : R :=
    if t.kind = 0 then
      evalSeg F t.u t.hole (if t.b then 1 else 0)
    else if t.kind = 1 then
      match t.hole with
      | some p => evalSeg F t.u (some p) 1 - evalSeg F t.u (some p) 0
      | none => 0
    else
      evalSeg F t.u t.hole (if t.b then 1 else 0)
  if t.neg then -raw else raw

/-- Elementary `3 × 3` matrix represented by an `EvalTask`. -/
def evalTaskMat {R : Type*} [CommRing R] (F : List FormulaNode) (t : EvalTask) : Mat3 R :=
  elemMat t.i t.j (evalTaskVal F t)

/-- Number of children of `t` in the balanced virtual evaluation tree (always `≤ 5`). -/
@[expose]
def taskNumChildren (F : List FormulaNode) (t : EvalTask) : ℕ :=
  if t.kind = 0 then
    if t.hole = some t.u then 0
    else
      let nd := F.getD t.u default
      if nd.op = 0 ∨ nd.op = 4 then 0
      else if splitNode F t.u t.hole = t.u then 1
      else 5
  else if t.kind = 1 then 2
  else
    let nd := F.getD t.u default
    if nd.op = 3 then 4 else 2

theorem taskNumChildren_le_five (F : List FormulaNode) (t : EvalTask) :
    taskNumChildren F t ≤ 5 := by
  unfold taskNumChildren
  dsimp only
  split_ifs <;> omega

/-- The `c`-th child of `t` in the balanced virtual evaluation tree
(`0 ≤ c < taskNumChildren F t`). -/
@[expose]
def taskChild (F : List FormulaNode) (t : EvalTask) (c : ℕ) : EvalTask :=
  if t.kind = 0 then
    let p := splitNode F t.u t.hole
    if p = t.u then
      ⟨2, t.u, t.hole, t.b, t.i, t.j, t.neg⟩
    else
      let k := thirdIdx t.i t.j
      match c with
      | 0 => ⟨0, t.u, some p, false, t.i, t.j, t.neg⟩
      | 1 => ⟨1, t.u, some p, false, t.i, k, t.neg⟩
      | 2 => ⟨2, p, t.hole, t.b, k, t.j, false⟩
      | 3 => ⟨1, t.u, some p, false, t.i, k, !t.neg⟩
      | _ => ⟨2, p, t.hole, t.b, k, t.j, true⟩
  else if t.kind = 1 then
    match c with
    | 0 => ⟨0, t.u, t.hole, true, t.i, t.j, t.neg⟩
    | _ => ⟨0, t.u, t.hole, false, t.i, t.j, !t.neg⟩
  else
    let nd := F.getD t.u default
    let l := t.u + 1
    let r := nd.rightChild
    let hL : Option ℕ := match t.hole with | some v => if v < r then some v else none | none => none
    let hR : Option ℕ := match t.hole with | some v => if v < r then none else some v | none => none
    if nd.op = 1 then
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
      | _ => ⟨0, r, hR, t.b, t.i, t.j, t.neg⟩
    else if nd.op = 2 then
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
      | _ => ⟨0, r, hR, t.b, t.i, t.j, !t.neg⟩
    else
      let k := thirdIdx t.i t.j
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, k, t.neg⟩
      | 1 => ⟨0, r, hR, t.b, k, t.j, false⟩
      | 2 => ⟨0, l, hL, t.b, t.i, k, !t.neg⟩
      | _ => ⟨0, r, hR, t.b, k, t.j, true⟩

/-- Modular elementary matrix emitted at a leaf `EvalTask` (`taskNumChildren F t = 0`). -/
@[expose]
def leafTaskMatMod (m : ℕ) (F : List FormulaNode) (t : EvalTask) : Mat3Nat :=
  if t.hole = some t.u then
    elemMatMod m t.i t.j t.neg (if t.b then 1 else 0)
  else
    let nd := F.getD t.u default
    if nd.op = 0 then elemMatMod m t.i t.j t.neg nd.val
    else elemMatMod m t.i t.j (!t.neg) nd.val

/-- Components of `rootTask`. -/
theorem rootTask_eq : rootTask = ⟨0, 0, none, false, 0, 2, false⟩ := by
  rfl

/-- Expansion of `taskNumChildren F t`. -/
theorem taskNumChildren_eq (F : List FormulaNode) (t : EvalTask) :
    taskNumChildren F t =
      if t.kind = 0 then
        if t.hole = some t.u then 0
        else
          let nd := F.getD t.u default
          if nd.op = 0 ∨ nd.op = 4 then 0
          else if splitNode F t.u t.hole = t.u then 1 else 5
      else if t.kind = 1 then 2
      else if (F.getD t.u default).op = 3 then 4 else 2 := by
  rfl

/-- Expansion of `taskChild F t c`. -/
theorem taskChild_eq (F : List FormulaNode) (t : EvalTask) (c : ℕ) :
    taskChild F t c =
      if t.kind = 0 then
        let p := splitNode F t.u t.hole
        if p = t.u then ⟨2, t.u, t.hole, t.b, t.i, t.j, t.neg⟩
        else
          let k := thirdIdx t.i t.j
          match c with
          | 0 => ⟨0, t.u, some p, false, t.i, t.j, t.neg⟩
          | 1 => ⟨1, t.u, some p, false, t.i, k, t.neg⟩
          | 2 => ⟨2, p, t.hole, t.b, k, t.j, false⟩
          | 3 => ⟨1, t.u, some p, false, t.i, k, !t.neg⟩
          | _ => ⟨2, p, t.hole, t.b, k, t.j, true⟩
      else if t.kind = 1 then
        match c with
        | 0 => ⟨0, t.u, t.hole, true, t.i, t.j, t.neg⟩
        | _ => ⟨0, t.u, t.hole, false, t.i, t.j, !t.neg⟩
      else
        let nd := F.getD t.u default; let l := t.u + 1; let r := nd.rightChild
        let hL : Option ℕ :=
          match t.hole with | some v => if v < r then some v else none | none => none
        let hR : Option ℕ :=
          match t.hole with | some v => if v < r then none else some v | none => none
        if nd.op = 1 then
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
          | _ => ⟨0, r, hR, t.b, t.i, t.j, t.neg⟩
        else if nd.op = 2 then
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
          | _ => ⟨0, r, hR, t.b, t.i, t.j, !t.neg⟩
        else
          let k := thirdIdx t.i t.j
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, k, t.neg⟩
          | 1 => ⟨0, r, hR, t.b, k, t.j, false⟩
          | 2 => ⟨0, l, hL, t.b, t.i, k, !t.neg⟩
          | _ => ⟨0, r, hR, t.b, k, t.j, true⟩ := by
  rfl

/-- Expansion of `leafTaskMatMod m F t`. -/
theorem leafTaskMatMod_eq (m : ℕ) (F : List FormulaNode) (t : EvalTask) :
    leafTaskMatMod m F t =
      if t.hole = some t.u then elemMatMod m t.i t.j t.neg (if t.b then 1 else 0)
      else
        let nd := F.getD t.u default
        if nd.op = 0 then elemMatMod m t.i t.j t.neg nd.val
        else elemMatMod m t.i t.j (!t.neg) nd.val := by
  rfl

/-- Validity of an `EvalTask` (ensures indices in `{0, 1, 2}`, distinct `i ≠ j`, and well-formed
subtrees). -/
@[expose]
def ValidTask (F : List FormulaNode) (t : EvalTask) : Prop :=
  t.i < 3 ∧ t.j < 3 ∧ t.i ≠ t.j ∧
  ∃ hu : t.u < F.length,
    (t.kind = 0 → ∀ v, t.hole = some v → t.u ≤ v ∧ v < t.u + F[t.u].subSize) ∧
    (t.kind = 1 → ∃ p, t.hole = some p ∧ t.u ≤ p ∧ p < t.u + F[t.u].subSize) ∧
    (t.kind = 2 →
      (F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3) ∧
      t.hole ≠ some t.u ∧
      ∀ v, t.hole = some v → t.u ≤ v ∧ v < t.u + F[t.u].subSize) ∧
    t.kind ≤ 2

/-- Leaf matrix correctness: at any leaf task, `leafTaskMatMod` matches `evalTaskMat`
in `ZMod m`. -/
theorem mat3ToZMod_leafTaskMatMod {F : List FormulaNode}
    {m : ℕ} (hm : 0 < m) {t : EvalTask} (ht : ValidTask F t) (hleaf : taskNumChildren F t = 0) :
    mat3ToZMod m (leafTaskMatMod m F t) = evalTaskMat (R := ZMod m) F t := by
  obtain ⟨_, _, _, hu, _, _, _, hkind⟩ := ht
  have hk0 : t.kind = 0 := by
    unfold taskNumChildren at hleaf
    dsimp only at hleaf
    split_ifs at hleaf <;> omega
  have hget : F.getD t.u default = F[t.u] := by simp [List.getD_eq_getElem?_getD, hu]
  unfold leafTaskMatMod evalTaskMat evalTaskVal
  simp only [hk0, ↓reduceIte]
  by_cases hhole : t.hole = some t.u
  · simp only [hhole, ↓reduceIte, mat3ToZMod_elemMatMod hm]
    rw [evalSeg_unfold]
    simp only [↓reduceIte]
    cases t.b <;> cases t.neg <;> simp
  · simp only [hhole, ↓reduceIte, hget]
    unfold taskNumChildren at hleaf
    simp only [hk0, ↓reduceIte, hhole, hget] at hleaf
    have hop04 : F[t.u].op = 0 ∨ F[t.u].op = 4 := by
      by_cases h04 : F[t.u].op = 0 ∨ F[t.u].op = 4
      · exact h04
      · simp only [h04, ↓reduceIte] at hleaf
        split_ifs at hleaf
    rw [evalSeg_unfold]
    simp only [hhole, ↓reduceIte, hu, ↓reduceDIte]
    rcases hop04 with h0 | h4
    · simp only [h0, ↓reduceIte, mat3ToZMod_elemMatMod hm]
    · simp only [h4, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte, mat3ToZMod_elemMatMod hm]
      cases t.neg <;> simp

/-- Product of `evalTaskMat` over the children of an internal `EvalTask` equals `evalTaskMat` of
the parent task. -/
theorem evalTaskMat_eq_prod_children {R : Type*} [CommRing R] {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {t : EvalTask} (ht : ValidTask F t)
    (hint : 0 < taskNumChildren F t) :
    (List.range (taskNumChildren F t)).foldl
      (fun acc c => mat3Mul acc (evalTaskMat (R := R) F (taskChild F t c))) mat3One =
      evalTaskMat (R := R) F t := by
  obtain ⟨hi, hj, hij, hu, hk0, hk1, hk2, hkind⟩ := ht
  have hget : F.getD t.u default = F[t.u] := by simp [List.getD_eq_getElem?_getD, hu]
  rcases (show t.kind = 0 ∨ t.kind = 1 ∨ t.kind = 2 by omega) with hk | hk | hk
  · -- Case `kind = 0` (`seg`)
    have hne_hole : t.hole ≠ some t.u := by
      intro heq; simp [taskNumChildren, hk, heq] at hint
    have hop_int : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := by
      have h04 : ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) := by
        intro h04
        dsimp only [taskNumChildren] at hint
        simp only [hk, ↓reduceIte, hne_hole, hget, h04] at hint
        omega
      have := (hF.2.2 t.u hu).1; omega
    set p := splitNode F t.u t.hole
    obtain ⟨hp, hlo, hhi, hhp, _, _, _, _, _⟩ :=
      splitNode_spec hF hu (hk0 hk) ⟨hne_hole, hop_int⟩
    by_cases hpu : p = t.u
    · simp only [taskNumChildren, hk, ↓reduceIte, hne_hole, hget,
        show ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) by omega, p, hpu]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, mat3One_mul,
        taskChild, hk, ↓reduceIte, p, hpu, evalTaskMat, evalTaskVal]
      simp
    · simp only [taskNumChildren, hk, ↓reduceIte, hne_hole, hget,
        show ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) by omega, p, hpu]
      have h5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
      rw [h5]
      simp only [List.foldl_cons, List.foldl_nil, mat3One_mul, taskChild, hk, ↓reduceIte, p, hpu,
        evalTaskMat, evalTaskVal]
      have haff := evalSeg_affine (R := R) hF hu hlo hhi t.hole hhp (if t.b then 1 else 0)
      set A : R := evalSeg F t.u (some p) 0
      set B : R := evalSeg F t.u (some p) 1 - evalSeg F t.u (some p) 0
      set C : R := evalSeg F p t.hole (if t.b then 1 else 0)
      have hval : evalSeg F t.u t.hole (if t.b then 1 else 0) = A + B * C := haff
      simp only [Bool.false_eq_true, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      rw [mat3Mul_assoc, mat3Mul_assoc, mat3Mul_assoc]
      rw [← mat3Mul_assoc (elemMat t.i (thirdIdx t.i t.j) _),
          ← mat3Mul_assoc (mat3Mul (elemMat t.i (thirdIdx t.i t.j) _) _)]
      cases t.neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rw [elemMat_mul hi hj hij B C, ← elemMat_add hi hj hij A (B * C), ← hval]
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have hnegB : -(-B) = B := neg_neg B
        rw [show elemMat t.i (thirdIdx t.i t.j) B = elemMat t.i (thirdIdx t.i t.j) (-(-B)) by
          rw [hnegB]]
        rw [elemMat_mul hi hj hij (-B) C, ← elemMat_add hi hj hij (-A) ((-B) * C)]
        congr 1
        rw [hval]; ring
  · -- Case `kind = 1` (`diff`)
    obtain ⟨p, hp, _, _⟩ := hk1 hk
    simp only [taskNumChildren, hk, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    have h2 : List.range 2 = [0, 1] := rfl
    rw [h2]
    simp only [List.foldl_cons, List.foldl_nil, mat3One_mul, taskChild, hk,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, evalTaskMat, evalTaskVal, hp, Bool.false_eq_true]
    cases t.neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [← elemMat_sub hi hj hij]
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [← elemMat_add hi hj hij]
      congr 1; ring
  · -- Case `kind = 2` (`atNode`)
    obtain ⟨hop, hne_hole, hhole⟩ := hk2 hk
    obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 t.u hu).2.2 hop
    have hl_lt : t.u + 1 < F.length := by omega
    have hr_lt : F[t.u].rightChild < F.length := by omega
    have hl_sz := hl hl_lt
    have hr_sz := hr hr_lt
    let hL : Option ℕ :=
      match t.hole with | some v => if v < F[t.u].rightChild then some v else none | none => none
    let hR : Option ℕ :=
      match t.hole with | some v => if v < F[t.u].rightChild then none else some v | none => none
    have hL_eq : evalSeg (R := R) F (t.u + 1) hL (if t.b then 1 else 0) =
        evalSeg (R := R) F (t.u + 1) t.hole (if t.b then 1 else 0) := by
      cases hth : t.hole with
      | none => simp [hL, hth]
      | some v =>
        simp only [hL, hth]
        by_cases hv : v < F[t.u].rightChild
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          exact (evalSeg_of_hole_outside hF hl_lt (fun w hw => Or.inr (by
            have : w = v := Option.some.inj hw.symm; omega)) _ _).symm
    have hR_eq : evalSeg (R := R) F F[t.u].rightChild hR (if t.b then 1 else 0) =
        evalSeg (R := R) F F[t.u].rightChild t.hole (if t.b then 1 else 0) := by
      cases hth : t.hole with
      | none => simp [hR, hth]
      | some v =>
        simp only [hR, hth]
        by_cases hv : v < F[t.u].rightChild
        · simp only [hv, ↓reduceIte]
          exact (evalSeg_of_hole_outside hF hr_lt (fun w hw => Or.inl (by
            have : w = v := Option.some.inj hw.symm; omega)) _ _).symm
        · simp [hv]
    have hunf : evalSeg (R := R) F t.u t.hole (if t.b then 1 else 0) =
        if F[t.u].op = 1 then
          evalSeg F (t.u + 1) hL (if t.b then 1 else 0) +
            evalSeg F F[t.u].rightChild hR (if t.b then 1 else 0)
        else if F[t.u].op = 2 then
          evalSeg F (t.u + 1) hL (if t.b then 1 else 0) -
            evalSeg F F[t.u].rightChild hR (if t.b then 1 else 0)
        else
          evalSeg F (t.u + 1) hL (if t.b then 1 else 0) *
            evalSeg F F[t.u].rightChild hR (if t.b then 1 else 0) := by
      conv_lhs => rw [evalSeg_unfold]
      simp only [hne_hole, ↓reduceIte, hu, ↓reduceDIte, show F[t.u].op ≠ 0 by omega,
        show F[t.u].op ≠ 4 by omega, h1, hr_lt, and_self, hL_eq, hR_eq]
    rcases hop with hop1 | hop2 | hop3
    · simp only [taskNumChildren, hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, hget, hop1, show (1 : ℕ) ≠ 3 by omega]
      have h2l : List.range 2 = [0, 1] := rfl
      rw [h2l]
      simp only [List.foldl_cons, List.foldl_nil, mat3One_mul, taskChild, hk,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hget, hop1,
        evalTaskMat, evalTaskVal, hunf]
      cases t.neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (elemMat_add hi hj hij _ _).symm
      | true =>
        simp only [↓reduceIte]
        rw [← elemMat_add hi hj hij _ _]
        exact congrArg (elemMat t.i t.j) (neg_add _ _).symm
    · simp only [taskNumChildren, hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, hget, hop2, show (2 : ℕ) ≠ 3 by omega]
      have h2l : List.range 2 = [0, 1] := rfl
      rw [h2l]
      simp only [List.foldl_cons, List.foldl_nil, mat3One_mul, taskChild, hk,
        show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, hget, hop2,
        show (2 : ℕ) ≠ 1 by omega, evalTaskMat, evalTaskVal, hunf]
      cases t.neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (elemMat_sub hi hj hij _ _).symm
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [← elemMat_add hi hj hij _ _]
        exact congrArg (elemMat t.i t.j) (by rw [neg_sub, sub_eq_add_neg, add_comm]; rfl)
    · simp only [taskNumChildren, hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, hget, hop3]
      have h4l : List.range 4 = [0, 1, 2, 3] := rfl
      rw [h4l]
      simp only [List.foldl_cons, List.foldl_nil, mat3One_mul, taskChild, hk,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hget, hop3,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, evalTaskMat, evalTaskVal, hunf]
      cases t.neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact elemMat_mul hi hj hij _ _
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        set lv := evalSeg (R := R) F (t.u + 1) hL (if t.b then 1 else 0)
        set rv := evalSeg (R := R) F F[t.u].rightChild hR (if t.b then 1 else 0)
        have h1 : elemMat t.i (thirdIdx t.i t.j) lv = elemMat t.i (thirdIdx t.i t.j) (-(-lv)) := by
          rw [neg_neg]
        change mat3Mul (mat3Mul (mat3Mul (elemMat t.i (thirdIdx t.i t.j) (-lv))
            (elemMat (thirdIdx t.i t.j) t.j rv)) (elemMat t.i (thirdIdx t.i t.j) lv))
            (elemMat (thirdIdx t.i t.j) t.j (-rv)) = elemMat t.i t.j (-(lv * rv))
        rw [h1, elemMat_mul hi hj hij (-lv) rv]
        congr 1; ring

/-! ### Part 5: Logarithmic Depth Bound and Two-Phase Base-6 DFS Automaton -/

private theorem log2_half_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 * b ≤ a) :
    Nat.log2 b + 1 ≤ Nat.log2 a := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · have : 1 ≤ Nat.log2 a := (Nat.le_log2 (by omega)).mpr (by simpa using ha)
    simpa using this
  · exact (Nat.le_log2 (by omega)).mpr (by
      rw [pow_succ']
      have := Nat.log2_self_le hbpos.ne'
      omega)

private theorem log2_mono_core {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha.ne').trans h)

/-- Follow a base-6 encoded path (LSB = deepest child, digits `1..5` represent child `0..4`) from
`t` by decoding its digits from MSB to LSB. -/
def pathDigits : ℕ → List ℕ
  | 0 => []
  | p + 1 => pathDigits ((p + 1) / 6) ++ [(p + 1) % 6 - 1]
termination_by p => p
decreasing_by omega

theorem pathDigits_zero : pathDigits 0 = [] := by simp [pathDigits]

theorem pathDigits_succ (p : ℕ) :
    pathDigits (p + 1) = pathDigits ((p + 1) / 6) ++ [(p + 1) % 6 - 1] := by
  conv_lhs => rw [pathDigits]

theorem pathDigits_push (p c : ℕ) (hc : c < 5) :
    pathDigits (6 * p + (c + 1)) = pathDigits p ++ [c] := by
  have hpos : 6 * p + (c + 1) = (6 * p + c) + 1 := by omega
  conv_lhs => rw [hpos, pathDigits]
  have hdiv : (6 * p + c + 1) / 6 = p := by omega
  have hmod : (6 * p + c + 1) % 6 - 1 = c := by omega
  rw [hdiv, hmod]

theorem path_lt_six_pow (p : ℕ) : p < 6 ^ (pathDigits p).length := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero => simp [pathDigits]
    | succ q =>
      rw [pathDigits, List.length_append, List.length_singleton, pow_succ]
      have h := ih ((q + 1) / 6) (by omega)
      omega

/-- Follow a base-6 path `p` starting at `root` in the virtual evaluation tree of `F`. -/
@[expose]
def followPath (F : List FormulaNode) (root : EvalTask) (p : ℕ) : EvalTask :=
  (pathDigits p).foldl (taskChild F) root

theorem followPath_zero (F : List FormulaNode) (root : EvalTask) :
    followPath F root 0 = root := by
  simp [followPath, pathDigits_zero]

theorem followPath_push (F : List FormulaNode) (root : EvalTask) (p c : ℕ) (hc : c < 5) :
    followPath F root (6 * p + (c + 1)) = taskChild F (followPath F root p) c := by
  simp [followPath, pathDigits_push p c hc]

/-- State of the two-phase base-6 DFS evaluator modulo `m`. -/
@[ext]
structure DFSState where
  /-- Base-6 encoded path from the virtual evaluation tree root to the current task. -/
  path : ℕ
  /-- Traversal direction (`false`: descending, `true`: backtracking). -/
  goingUp : Bool
  /-- Accumulated `3 × 3` matrix product modulo `m`. -/
  acc : Mat3Nat
  deriving DecidableEq, Repr, Inhabited

/-- LogSpace encoding of `DFSState`. -/
enc_structure encDFSState : DFSState logspace where
  path : encNat, goingUp : encBool, acc : encMat3Nat

/-- One step of the two-phase base-6 DFS evaluator modulo `m`. -/
@[expose]
def dfsStep (m : ℕ) (F : List FormulaNode) (s : DFSState) : Option DFSState :=
  if s.goingUp then
    if s.path = 0 then none
    else
      let parentPath := s.path / 6
      let c := s.path % 6 - 1
      let parent := followPath F rootTask parentPath
      if c + 1 < taskNumChildren F parent then
        some ⟨6 * parentPath + (c + 2), false, s.acc⟩
      else
        some ⟨parentPath, true, s.acc⟩
  else
    let cur := followPath F rootTask s.path
    if taskNumChildren F cur = 0 then
      some ⟨s.path, true, mat3MulMod m s.acc (leafTaskMatMod m F cur)⟩
    else
      some ⟨6 * s.path + 1, false, s.acc⟩

/-- Expansion of `dfsStep m F s`. -/
theorem dfsStep_eq (m : ℕ) (F : List FormulaNode) (s : DFSState) :
    dfsStep m F s =
      if s.goingUp then
        if s.path = 0 then none
        else
          let parentPath := s.path / 6; let c := s.path % 6 - 1
          let parent := followPath F rootTask parentPath
          if c + 1 < taskNumChildren F parent then some ⟨6 * parentPath + (c + 2), false, s.acc⟩
          else some ⟨parentPath, true, s.acc⟩
      else
        let cur := followPath F rootTask s.path
        if taskNumChildren F cur = 0 then
          some ⟨s.path, true, mat3MulMod m s.acc (leafTaskMatMod m F cur)⟩
        else some ⟨6 * s.path + 1, false, s.acc⟩ := by
  rfl

/-- Iterating `dfsStep` cleanly across an entire subtree rooted at `p`: if
`t = followPath F rootTask p` is valid with depth bound `D`, then starting at `(p, false, acc)`
reaches `(p, true, acc * mat(t))` in finitely many steps `N`, with all intermediate paths having
length at most `(pathDigits p).length + D`. -/
theorem dfs_subtree_run {F : List FormulaNode} (hF : IsValidPreorderFormula F) {m : ℕ}
    (hm : 0 < m) :
    ∀ D p (t : EvalTask),
      followPath F rootTask p = t →
      ValidTask F t →
      (t.kind = 0 → (t.hole = none → 4 * Nat.log2 (segSize F t.u none) + 1 ≤ D) ∧
        (∀ v, t.hole = some v → 4 * Nat.log2 (segSize F t.u (some v)) + 3 ≤ D)) →
      (t.kind = 1 → ∀ v, t.hole = some v → 4 * Nat.log2 (segSize F t.u (some v)) + 4 ≤ D) →
      (t.kind = 2 →
        (t.hole = none →
          ∀ hu : t.u < F.length,
          ∀ hop : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3,
            4 * max (Nat.log2 (F[t.u + 1]'(by have := (hF.2.2 t.u hu).2.2 hop; omega)).subSize)
              (Nat.log2 (F[F[t.u].rightChild]'(by have := (hF.2.2 t.u hu).2.2 hop; omega)).subSize)
              + 2 ≤ D) ∧
        (∀ v, t.hole = some v →
          ∀ hu : t.u < F.length,
          ∀ hop : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3,
            let r := F[t.u].rightChild
            let cIn := if v < r then t.u + 1 else r
            let cOut := if v < r then r else t.u + 1
            4 * Nat.log2 (segSize F cIn (some v)) + 4 ≤ D ∧
            4 * Nat.log2 (segSize F cOut none) + 2 ≤ D)) →
      ∀ acc : Mat3Nat,
        ∃ (N : ℕ) (traj : ℕ → DFSState),
          traj 0 = ⟨p, false, acc⟩ ∧
          (∀ j < N, dfsStep m F (traj j) = some (traj (j + 1))) ∧
          (traj N).path = p ∧ (traj N).goingUp = true ∧
          mat3ToZMod m (traj N).acc = mat3Mul (mat3ToZMod m acc) (evalTaskMat (R := ZMod m) F t) ∧
          ∀ j ≤ N, (pathDigits (traj j).path).length ≤ (pathDigits p).length + D := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro p t hfp ht hD0 hD1 hD2 acc
    have ⟨hi, hj, hij, hu, hk0, hk1, hk2, hkind⟩ := ht
    by_cases hleaf : taskNumChildren F t = 0
    · -- Leaf case: 1 step!
      refine ⟨1, fun j => if j = 0 then ⟨p, false, acc⟩ else
        ⟨p, true, mat3MulMod m acc (leafTaskMatMod m F t)⟩, rfl, ?_, rfl, rfl, ?_, ?_⟩
      · intro j hj1
        obtain rfl : j = 0 := by omega
        simp [dfsStep, hfp, hleaf]
      · simp only [Nat.one_ne_zero, ↓reduceIte, mat3ToZMod_mat3MulMod,
          mat3ToZMod_leafTaskMatMod hm ht hleaf]
      · intro j hj1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with rfl | rfl <;>
          simp
    · -- Internal node with `k = taskNumChildren F t ∈ {1, 2, 4, 5}`
      have hk_pos : 0 < taskNumChildren F t := Nat.pos_of_ne_zero hleaf
      have hk_le5 : taskNumChildren F t ≤ 5 := taskNumChildren_le_five F t
      -- Show every child `c < k` satisfies `ValidTask` and the IH depth bound at `D - 1`
      have hD_pos : 0 < D := by
        rcases (show t.kind = 0 ∨ t.kind = 1 ∨ t.kind = 2 by omega) with hk | hk | hk
        · cases hh : t.hole with
          | none => have := (hD0 hk).1 hh; omega
          | some v => have := (hD0 hk).2 v hh; omega
        · obtain ⟨q, hq, _⟩ := hk1 hk
          have := hD1 hk q hq; omega
        · obtain ⟨hop, _, _⟩ := hk2 hk
          cases hh : t.hole with
          | none => have := (hD2 hk).1 hh hu hop; omega
          | some v => have := ((hD2 hk).2 v hh hu hop).2; omega
      have hchild_run : ∀ c < taskNumChildren F t, ∀ acc' : Mat3Nat,
          ∃ (N : ℕ) (traj : ℕ → DFSState),
            traj 0 = ⟨6 * p + (c + 1), false, acc'⟩ ∧
            (∀ j < N, dfsStep m F (traj j) = some (traj (j + 1))) ∧
            (traj N).path = 6 * p + (c + 1) ∧ (traj N).goingUp = true ∧
            mat3ToZMod m (traj N).acc =
              mat3Mul (mat3ToZMod m acc') (evalTaskMat (R := ZMod m) F (taskChild F t c)) ∧
            ∀ j ≤ N, (pathDigits (traj j).path).length ≤ (pathDigits p).length + D := by
        intro c hc acc'
        have hc5 : c < 5 := by omega
        have hfp_c : followPath F rootTask (6 * p + (c + 1)) = taskChild F t c := by
          rw [followPath_push F rootTask p c hc5, hfp]
        have hlen_c : (pathDigits (6 * p + (c + 1))).length = (pathDigits p).length + 1 := by
          rw [pathDigits_push p c hc5, List.length_append, List.length_singleton]
        suffices hsub_gen : ∀ tc : EvalTask, tc = taskChild F t c →
            ValidTask F tc ∧
            (tc.kind = 0 →
              (tc.hole = none →
                4 * Nat.log2 (segSize F tc.u none) + 1 ≤ D - 1) ∧
              (∀ v, tc.hole = some v →
                4 * Nat.log2 (segSize F tc.u (some v)) + 3 ≤ D - 1)) ∧
            (tc.kind = 1 →
              ∀ v, tc.hole = some v →
                4 * Nat.log2 (segSize F tc.u (some v)) + 4 ≤ D - 1) ∧
            (tc.kind = 2 →
              (tc.hole = none →
                ∀ hu' : tc.u < F.length,
                ∀ hop' : F[tc.u].op = 1 ∨ F[tc.u].op = 2 ∨
                    F[tc.u].op = 3,
                  4 * max (Nat.log2 (F[tc.u + 1]'(by
                      have := (hF.2.2 _ hu').2.2 hop'; omega)).subSize)
                    (Nat.log2 (F[F[tc.u].rightChild]'(by
                      have := (hF.2.2 _ hu').2.2 hop'; omega)).subSize) + 2 ≤ D - 1) ∧
              (∀ v, tc.hole = some v →
                ∀ hu' : tc.u < F.length,
                ∀ hop' : F[tc.u].op = 1 ∨ F[tc.u].op = 2 ∨
                    F[tc.u].op = 3,
                  let r := F[tc.u].rightChild
                  let cIn := if v < r then tc.u + 1 else r
                  let cOut := if v < r then r else tc.u + 1
                  4 * Nat.log2 (segSize F cIn (some v)) + 4 ≤ D - 1 ∧
                  4 * Nat.log2 (segSize F cOut none) + 2 ≤ D - 1)) by
          have hsub := hsub_gen (taskChild F t c) rfl
          obtain ⟨N, traj, h0, hst, hpN, hgN, hmatN, hbdN⟩ :=
            ih (D - 1) (by omega) (6 * p + (c + 1)) (taskChild F t c) hfp_c
              hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2 acc'
          refine ⟨N, traj, h0, hst, hpN, hgN, hmatN, fun j hjN => ?_⟩
          have hlj := hbdN j hjN
          rw [hlen_c] at hlj
          omega
        intro tc htc
        -- Verify the child validity and depth bound for all 3 `t.kind` cases
        have hget : F.getD t.u default = F[t.u] := by simp [List.getD_eq_getElem?_getD, hu]
        rcases (show t.kind = 0 ∨ t.kind = 1 ∨ t.kind = 2 by omega) with hk | hk | hk
        · -- `t.kind = 0` (`seg`)
          have hne_hole : t.hole ≠ some t.u := by
            intro heq; simp [taskNumChildren, hk, heq] at hk_pos
          have hop_int : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := by
            have h04 : ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) := by
              intro h04
              dsimp only [taskNumChildren] at hk_pos
              simp only [hk, ↓reduceIte, hne_hole, hget, h04] at hk_pos
              omega
            have := (hF.2.2 t.u hu).1; omega
          set q := splitNode F t.u t.hole
          obtain ⟨hq, hlo, hhi, hhq, hne_q, hq_int, hhalf_top, hhalf_none, hhalf_some⟩ :=
            splitNode_spec hF hu (hk0 hk) ⟨hne_hole, hop_int⟩
          have hseg_ge2 : 2 ≤ segSize F t.u t.hole := by
            obtain ⟨a1, a2, a3, al, ar⟩ := (hF.2.2 t.u hu).2.2 hop_int
            cases hh : t.hole with
            | none => simp only [segSize, hget]; omega
            | some v =>
              obtain ⟨hv_lo, hv_hi⟩ := hk0 hk v hh
              have hv_lt : v < F.length := lt_of_lt_of_le hv_hi (hF.add_subSize_le hu)
              have hget_v : F.getD v default = F[v] := by simp [List.getD_eq_getElem?_getD, hv_lt]
              have hne_uv : t.u ≠ v := fun heq => hne_hole (by rw [hh, heq])
              have hside_lt : F[v].subSize + 1 < F[t.u].subSize := by
                have hl_lt : t.u + 1 < F.length := by omega
                have hr_lt : F[t.u].rightChild < F.length := by omega
                have hal := al hl_lt
                have har := ar hr_lt
                by_cases hs : v < F[t.u].rightChild
                · have ⟨_, hn⟩ := hF.subtree_nested (F.length - (t.u + 1)) (t.u + 1) v rfl hl_lt
                    (by omega) (by omega)
                  have := hF.subSize_pos hr_lt; omega
                · have ⟨_, hn⟩ := hF.subtree_nested (F.length - F[t.u].rightChild)
                    F[t.u].rightChild v rfl hr_lt (by omega) (by omega)
                  have := hF.subSize_pos hl_lt; omega
              simp only [segSize, hget, hget_v]; omega
          have hlog_top : Nat.log2 (segSize F t.u (some q)) + 1 ≤ Nat.log2 (segSize F t.u t.hole) :=
            log2_half_lt hseg_ge2 hhalf_top
          have hD_top : 4 * Nat.log2 (segSize F t.u (some q)) + 5 ≤ D := by
            cases hh : t.hole with
            | none =>
              have := (hD0 hk).1 hh
              rw [hh] at hlog_top; omega
            | some v =>
              have := (hD0 hk).2 v hh
              rw [hh] at hlog_top; omega
          have hD_atNode : (t.hole = none →
              4 * max (Nat.log2 (F[q + 1]'(by have := (hF.2.2 q hq).2.2 hq_int; omega)).subSize)
                (Nat.log2 (F[F[q].rightChild]'(by
                  have := (hF.2.2 q hq).2.2 hq_int; omega)).subSize) + 2 ≤ D - 1) ∧
            (∀ v, t.hole = some v →
              let r := F[q].rightChild
              let cIn := if v < r then q + 1 else r
              let cOut := if v < r then r else q + 1
              4 * Nat.log2 (segSize F cIn (some v)) + 4 ≤ D - 1 ∧
              4 * Nat.log2 (segSize F cOut none) + 2 ≤ D - 1) := by
            constructor
            · intro hnone
              have hDn := (hD0 hk).1 hnone
              obtain ⟨hL2, hR2⟩ := hhalf_none hnone
              have hql : q + 1 < F.length := by have := (hF.2.2 q hq).2.2 hq_int; omega
              have hqr : F[q].rightChild < F.length := by have := (hF.2.2 q hq).2.2 hq_int; omega
              have hsegL : segSize F (q + 1) none = F[q + 1].subSize := by
                simp [segSize, List.getD_eq_getElem?_getD, hql]
              have hsegR : segSize F F[q].rightChild none = F[F[q].rightChild].subSize := by
                simp [segSize, List.getD_eq_getElem?_getD, hqr]
              rw [hsegL] at hL2; rw [hsegR] at hR2
              have hsz_u : segSize F t.u none = F[t.u].subSize := by simp only [segSize, hget]
              rw [hsz_u] at hDn
              have hge2 : 2 ≤ F[t.u].subSize := by rw [← hsz_u, ← hnone]; exact hseg_ge2
              have h1 := log2_half_lt hge2 hL2
              have h2 := log2_half_lt hge2 hR2
              omega
            · intro v hv
              have hDv := (hD0 hk).2 v hv
              obtain ⟨hIn, hOut⟩ := hhalf_some v hv
              have hge2 : 2 ≤ segSize F t.u (some v) := by rw [← hv]; exact hseg_ge2
              have h1 : Nat.log2 (segSize F
                  (if v < F[q].rightChild then q + 1 else F[q].rightChild) (some v)) + 1 ≤
                  Nat.log2 (segSize F t.u (some v)) :=
                log2_half_lt hge2 hIn
              have h2 : Nat.log2 (segSize F
                  (if v < F[q].rightChild then F[q].rightChild else q + 1) none) ≤
                  Nat.log2 (segSize F t.u (some v)) :=
                log2_mono_core hOut.le
              dsimp only
              exact ⟨by omega, by omega⟩
          obtain ⟨hk3, hik, hkj⟩ := thirdIdx_spec hi hj hij
          by_cases hqu : q = t.u
          · have htc_eq : tc = { t with kind := 2 } := by
              rw [htc]; unfold taskChild; simp [hk, q, hqu]
            subst htc_eq
            refine ⟨⟨hi, hj, hij, hu, by simp, by simp,
              (fun _ => ⟨hop_int, hne_hole, hk0 hk⟩), by simp⟩, by simp, by simp,
              (fun _ => ⟨fun hnone _ _ => by
                have := hD_atNode.1 hnone; simp only [hqu] at this; exact this,
              fun v hv _ _ => by
                have := hD_atNode.2 v hv; simp only [hqu] at this; exact this⟩)⟩
          · rcases c with _ | _ | _ | _ | c
            · have htc_eq : tc = ⟨0, t.u, some q, false, t.i, t.j, t.neg⟩ := by
                rw [htc]; unfold taskChild; simp [hk, q, hqu]
              subst htc_eq
              refine ⟨⟨hi, hj, hij, hu,
                (fun _ v hv => by injection hv with hv; subst hv; exact ⟨hlo, hhi⟩),
                by simp, by simp, by simp⟩,
                (fun _ => ⟨by simp,
                  (fun v hv => by injection hv with hv; subst hv; dsimp only; omega)⟩),
                by simp, by simp⟩
            · have htc_eq : tc = ⟨1, t.u, some q, false, t.i, thirdIdx t.i t.j, t.neg⟩ := by
                rw [htc]; unfold taskChild; simp [hk, q, hqu]
              subst htc_eq
              refine ⟨⟨hi, hk3, hik, hu, by simp,
                (fun _ => ⟨q, rfl, hlo, hhi⟩), by simp, by simp⟩,
                by simp,
                (fun _ v hv => by injection hv with hv; subst hv; dsimp only; omega), by simp⟩
            · have htc_eq : tc = ⟨2, q, t.hole, t.b, thirdIdx t.i t.j, t.j, false⟩ := by
                rw [htc]; unfold taskChild; simp [hk, q, hqu]
              subst htc_eq
              refine ⟨⟨hk3, hj, hkj, hq, by simp, by simp,
                (fun _ => ⟨hq_int, hne_q, hhq⟩), by simp⟩, by simp, by simp,
                (fun _ => ⟨fun hnone _ _ => hD_atNode.1 hnone,
                  fun v hv _ _ => hD_atNode.2 v hv⟩)⟩
            · have htc_eq : tc = ⟨1, t.u, some q, false, t.i, thirdIdx t.i t.j, !t.neg⟩ := by
                rw [htc]; unfold taskChild; simp [hk, q, hqu]
              subst htc_eq
              refine ⟨⟨hi, hk3, hik, hu, by simp,
                (fun _ => ⟨q, rfl, hlo, hhi⟩), by simp, by simp⟩,
                by simp,
                (fun _ v hv => by injection hv with hv; subst hv; dsimp only; omega), by simp⟩
            · have htc_eq : tc = ⟨2, q, t.hole, t.b, thirdIdx t.i t.j, t.j, true⟩ := by
                rw [htc]; unfold taskChild; simp [hk, q, hqu]
              subst htc_eq
              refine ⟨⟨hk3, hj, hkj, hq, by simp, by simp,
                (fun _ => ⟨hq_int, hne_q, hhq⟩), by simp⟩, by simp, by simp,
                (fun _ => ⟨fun hnone _ _ => hD_atNode.1 hnone,
                  fun v hv _ _ => hD_atNode.2 v hv⟩)⟩
        · -- `t.kind = 1` (`diff`)
          obtain ⟨q, hq, hlo, hhi⟩ := hk1 hk
          have hDq := hD1 hk q hq
          rcases c with _ | c
          · have htc_eq : tc = ⟨0, t.u, t.hole, true, t.i, t.j, t.neg⟩ := by
              rw [htc]; unfold taskChild; simp [hk]
            subst htc_eq
            refine ⟨⟨hi, hj, hij, hu,
              (fun _ v hv => by rw [hq] at hv; injection hv with hv; subst hv; exact ⟨hlo, hhi⟩),
              by simp, by simp, by simp⟩,
              (fun _ => ⟨by simp [hq],
                (fun v hv => by rw [hq] at hv; injection hv with hv; subst hv; dsimp only; omega)⟩),
              by simp, by simp⟩
          · have htc_eq : tc = ⟨0, t.u, t.hole, false, t.i, t.j, !t.neg⟩ := by
              rw [htc]; unfold taskChild; simp [hk]
            subst htc_eq
            refine ⟨⟨hi, hj, hij, hu,
              (fun _ v hv => by rw [hq] at hv; injection hv with hv; subst hv; exact ⟨hlo, hhi⟩),
              by simp, by simp, by simp⟩,
              (fun _ => ⟨by simp [hq],
                (fun v hv => by rw [hq] at hv; injection hv with hv; subst hv; dsimp only; omega)⟩),
              by simp, by simp⟩
        · -- `t.kind = 2` (`atNode`)
          subst htc
          obtain ⟨hop, hne_hole, hhole⟩ := hk2 hk
          obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 t.u hu).2.2 hop
          have hl_lt : t.u + 1 < F.length := by omega
          have hr_lt : F[t.u].rightChild < F.length := by omega
          have hl_sz := hl hl_lt
          have hr_sz := hr hr_lt
          have hget_l : F.getD (t.u + 1) default = F[t.u + 1] := by
            simp [List.getD_eq_getElem?_getD, hl_lt]
          have hget_r : F.getD F[t.u].rightChild default = F[F[t.u].rightChild] := by
            simp [List.getD_eq_getElem?_getD, hr_lt]
          let hL : Option ℕ :=
            match t.hole with
            | some v => if v < F[t.u].rightChild then some v else none
            | none => none
          let hR : Option ℕ :=
            match t.hole with
            | some v => if v < F[t.u].rightChild then none else some v
            | none => none
          have hL_valid : ∀ v, hL = some v → t.u + 1 ≤ v ∧ v < (t.u + 1) + F[t.u + 1].subSize := by
            intro v hv
            cases hh : t.hole with
            | none => simp [hL, hh] at hv
            | some w =>
              simp only [hL, hh] at hv
              by_cases hw : w < F[t.u].rightChild
              · simp only [hw, ↓reduceIte, Option.some.injEq] at hv
                subst hv
                have := hhole w hh
                have hne_uw : t.u ≠ w := fun heq => hne_hole (by rw [hh, heq])
                omega
              · simp [hw] at hv
          have hR_valid : ∀ v, hR = some v →
              F[t.u].rightChild ≤ v ∧ v < F[t.u].rightChild + F[F[t.u].rightChild].subSize := by
            intro v hv
            cases hh : t.hole with
            | none => simp [hR, hh] at hv
            | some w =>
              simp only [hR, hh] at hv
              by_cases hw : w < F[t.u].rightChild
              · simp [hw] at hv
              · simp only [hw, ↓reduceIte, Option.some.injEq] at hv
                subst hv
                have := hhole w hh; omega
          have hL_D : (hL = none → 4 * Nat.log2 (segSize F (t.u + 1) none) + 1 ≤ D - 1) ∧
              (∀ v, hL = some v → 4 * Nat.log2 (segSize F (t.u + 1) (some v)) + 3 ≤ D - 1) := by
            cases hh : t.hole with
            | none =>
              have hDn := (hD2 hk).1 hh hu hop
              refine ⟨(fun _ => by simp only [segSize, hget_l]; omega),
                (fun _ hc => by simp [hL, hh] at hc)⟩
            | some w =>
              obtain ⟨hIn, hOut⟩ := (hD2 hk).2 w hh hu hop
              by_cases hw : w < F[t.u].rightChild
              · have hLeq : hL = some w := by simp [hL, hh, hw]
                simp only [hw, ↓reduceIte] at hIn
                refine ⟨(fun hc => by rw [hLeq] at hc; cases hc),
                  (fun v hv => by rw [hLeq] at hv; injection hv with hv; subst hv; omega)⟩
              · have hLeq : hL = none := by simp [hL, hh, hw]
                simp only [hw, ↓reduceIte] at hOut
                refine ⟨(fun _ => by omega), (fun _ hc => by rw [hLeq] at hc; cases hc)⟩
          have hR_D : (hR = none → 4 * Nat.log2 (segSize F F[t.u].rightChild none) + 1 ≤ D - 1) ∧
              (∀ v, hR = some v →
                4 * Nat.log2 (segSize F F[t.u].rightChild (some v)) + 3 ≤ D - 1) := by
            cases hh : t.hole with
            | none =>
              have hDn := (hD2 hk).1 hh hu hop
              refine ⟨(fun _ => by simp only [segSize, hget_r]; omega),
                (fun _ hc => by simp [hR, hh] at hc)⟩
            | some w =>
              obtain ⟨hIn, hOut⟩ := (hD2 hk).2 w hh hu hop
              by_cases hw : w < F[t.u].rightChild
              · have hReq : hR = none := by simp [hR, hh, hw]
                simp only [hw, ↓reduceIte] at hOut
                refine ⟨(fun _ => by omega), (fun _ hc => by rw [hReq] at hc; cases hc)⟩
              · have hReq : hR = some w := by simp [hR, hh, hw]
                simp only [hw, ↓reduceIte] at hIn
                refine ⟨(fun hc => by rw [hReq] at hc; cases hc),
                  (fun v hv => by rw [hReq] at hv; injection hv with hv; subst hv; omega)⟩
          obtain ⟨hk3, hik, hkj⟩ := thirdIdx_spec hi hj hij
          simp only [taskChild, hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            ↓reduceIte, hget]
          rcases hop with hop1 | hop2 | hop3
          · simp only [hop1, ↓reduceIte]
            match c with
            | 0 => exact ⟨⟨hi, hj, hij, hl_lt, fun _ => hL_valid, by simp, by simp, by simp⟩,
                fun _ => hL_D, by simp, by simp⟩
            | _ + 1 => exact ⟨⟨hi, hj, hij, hr_lt, fun _ => hR_valid, by simp, by simp, by simp⟩,
                fun _ => hR_D, by simp, by simp⟩
          · simp only [hop2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
            match c with
            | 0 => exact ⟨⟨hi, hj, hij, hl_lt, fun _ => hL_valid, by simp, by simp, by simp⟩,
                fun _ => hL_D, by simp, by simp⟩
            | _ + 1 => exact ⟨⟨hi, hj, hij, hr_lt, fun _ => hR_valid, by simp, by simp, by simp⟩,
                fun _ => hR_D, by simp, by simp⟩
          · simp only [hop3, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
            match c with
            | 0 => exact ⟨⟨hi, hk3, hik, hl_lt, fun _ => hL_valid, by simp, by simp, by simp⟩,
                fun _ => hL_D, by simp, by simp⟩
            | 1 => exact ⟨⟨hk3, hj, hkj, hr_lt, fun _ => hR_valid, by simp, by simp, by simp⟩,
                fun _ => hR_D, by simp, by simp⟩
            | 2 => exact ⟨⟨hi, hk3, hik, hl_lt, fun _ => hL_valid, by simp, by simp, by simp⟩,
                fun _ => hL_D, by simp, by simp⟩
            | _ + 3 => exact ⟨⟨hk3, hj, hkj, hr_lt, fun _ => hR_valid, by simp, by simp, by simp⟩,
                fun _ => hR_D, by simp, by simp⟩
      -- Chain the runs across children `0, 1, ..., taskNumChildren F t - 1`
      have hchain : ∀ r (hr : r ≤ taskNumChildren F t) (hrpos : 0 < r),
          ∃ (N : ℕ) (traj : ℕ → DFSState),
            traj 0 = ⟨6 * p + 1, false, acc⟩ ∧
            (∀ j < N, dfsStep m F (traj j) = some (traj (j + 1))) ∧
            (traj N).path = 6 * p + r ∧ (traj N).goingUp = true ∧
            mat3ToZMod m (traj N).acc =
              mat3Mul (mat3ToZMod m acc)
                ((List.range r).foldl
                  (fun a c => mat3Mul a (evalTaskMat (R := ZMod m) F (taskChild F t c)))
                  mat3One) ∧
            ∀ j ≤ N, (pathDigits (traj j).path).length ≤ (pathDigits p).length + D := by
        intro r
        induction r with
        | zero => intro _ h0; omega
        | succ r ihr =>
          intro hr _
          rcases Nat.eq_zero_or_pos r with rfl | hrp
          · obtain ⟨N, traj, h0, hst, hpN, hgN, hmatN, hbdN⟩ := hchild_run 0 hk_pos acc
            refine ⟨N, traj, h0, hst, hpN, hgN, ?_, hbdN⟩
            simpa [List.range_one, mat3One_mul] using hmatN
          · obtain ⟨N₁, tr₁, h0₁, hst₁, hp₁, hg₁, hmat₁, hbd₁⟩ := ihr (by omega) hrp
            obtain ⟨N₂, tr₂, h0₂, hst₂, hp₂, hg₂, hmat₂, hbd₂⟩ :=
              hchild_run r (by omega) (tr₁ N₁).acc
            let tr (j : ℕ) : DFSState := if j ≤ N₁ then tr₁ j else tr₂ (j - (N₁ + 1))
            refine ⟨N₁ + 1 + N₂, tr, by simp [tr, h0₁], ?_, ?_, ?_, ?_, ?_⟩
            · intro j hj
              rcases lt_or_ge j N₁ with hlt | hge
              · simp only [tr, hlt.le, show j + 1 ≤ N₁ by omega, ↓reduceIte]
                exact hst₁ j hlt
              · rcases eq_or_lt_of_le hge with rfl | hgt
                · simp only [tr, le_rfl, show ¬N₁ + 1 ≤ N₁ by omega, Nat.sub_self, ↓reduceIte, h0₂]
                  have hdiv : (6 * p + r) / 6 = p := by omega
                  have hmod : (6 * p + r) % 6 - 1 = r - 1 := by omega
                  have hne0 : 6 * p + r ≠ 0 := by omega
                  have hlt_k : r - 1 + 1 < taskNumChildren F t := by omega
                  simp only [dfsStep, hg₁, ↓reduceIte, hp₁, hne0, hdiv, hmod, hfp, hlt_k]
                  congr 1; ext <;> simp; omega
                · simp only [tr, show ¬j ≤ N₁ by omega, show ¬j + 1 ≤ N₁ by omega, ↓reduceIte,
                    show j + 1 - (N₁ + 1) = (j - (N₁ + 1)) + 1 by omega]
                  exact hst₂ (j - (N₁ + 1)) (by omega)
            · simp only [tr, show ¬N₁ + 1 + N₂ ≤ N₁ by omega, ↓reduceIte,
                show N₁ + 1 + N₂ - (N₁ + 1) = N₂ by omega, hp₂]
            · simp only [tr, show ¬N₁ + 1 + N₂ ≤ N₁ by omega, ↓reduceIte,
                show N₁ + 1 + N₂ - (N₁ + 1) = N₂ by omega, hg₂]
            · simp only [tr, show ¬N₁ + 1 + N₂ ≤ N₁ by omega, ↓reduceIte,
                show N₁ + 1 + N₂ - (N₁ + 1) = N₂ by omega, hmat₂, hmat₁, mat3Mul_assoc,
                List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            · intro j hj
              by_cases hle : j ≤ N₁
              · simp only [tr, hle, ↓reduceIte]
                exact hbd₁ j hle
              · simp only [tr, hle, ↓reduceIte]
                exact hbd₂ (j - (N₁ + 1)) (by omega)
      obtain ⟨Nc, trc, h0c, hstc, hpc, hgc, hmatc, hbdc⟩ :=
        hchain (taskNumChildren F t) le_rfl hk_pos
      let tr (j : ℕ) : DFSState :=
        if j = 0 then ⟨p, false, acc⟩
        else if j ≤ Nc + 1 then trc (j - 1)
        else ⟨p, true, (trc Nc).acc⟩
      refine ⟨Nc + 2, tr, rfl, ?_, by simp [tr], by simp [tr], ?_, ?_⟩
      · intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp [tr, dfsStep, hfp, hleaf, h0c]
        · rcases lt_or_eq_of_le (show j ≤ Nc + 1 by omega) with hlt | rfl
          · simp only [tr, hjpos.ne', hlt.le, show j + 1 ≠ 0 by omega,
              show j + 1 ≤ Nc + 1 by omega, ↓reduceIte,
              show j + 1 - 1 = (j - 1) + 1 by omega]
            exact hstc (j - 1) (by omega)
          · simp only [tr, Nat.succ_ne_zero, le_rfl, show ¬Nc + 2 ≤ Nc + 1 by omega,
              Nat.add_sub_cancel, ↓reduceIte]
            have hdiv : (6 * p + taskNumChildren F t) / 6 = p := by omega
            have hmod : (6 * p + taskNumChildren F t) % 6 - 1 = taskNumChildren F t - 1 := by omega
            have hne0 : 6 * p + taskNumChildren F t ≠ 0 := by omega
            have hnotlt : ¬(taskNumChildren F t - 1 + 1 < taskNumChildren F t) := by omega
            simp only [dfsStep, hgc, ↓reduceIte, hpc, hne0, hdiv, hmod, hfp, hnotlt]
      · simp only [tr, show Nc + 2 ≠ 0 by omega, show ¬Nc + 2 ≤ Nc + 1 by omega, ↓reduceIte]
        rw [hmatc, evalTaskMat_eq_prod_children hF ht hk_pos]
      · intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp [tr]
        · by_cases hle : j ≤ Nc + 1
          · simp only [tr, hjpos.ne', hle, ↓reduceIte]
            exact hbdc (j - 1) (by omega)
          · simp only [tr, hjpos.ne', hle, ↓reduceIte]
            exact Nat.le_add_right _ _

/-- **Main correctness theorem of the balanced DFS evaluator**: for any valid preorder formula `F`
and modulus `m > 0`, starting `dfsStep m F` at `⟨0, false, mat3Mod m mat3One⟩` terminates at a
state whose `(0, 2)` entry equals `evalFormula F` in `ZMod m`, while keeping
`path < 6 ^ (4 * Nat.log2 F.length + 1)` and every matrix entry reduced modulo `m`. -/
theorem dfs_eval_correct {F : List FormulaNode} (hF : IsValidPreorderFormula F) {m : ℕ}
    (hm : 0 < m) :
    ∃ (N : ℕ) (traj : ℕ → DFSState),
      traj 0 = ⟨0, false, mat3Mod m mat3One⟩ ∧
      (∀ j < N, dfsStep m F (traj j) = some (traj (j + 1))) ∧
      dfsStep m F (traj N) = none ∧
      ((traj N).acc.a02 : ZMod m) = evalFormula (R := ZMod m) F ∧
      (∀ j ≤ N, (traj j).path < 6 ^ (4 * Nat.log2 F.length + 1) ∧
        (traj j).acc = mat3Mod m (traj j).acc) := by
  have hroot_valid : ValidTask F rootTask :=
    ⟨by decide, by decide, by decide, hF.1, (fun _ _ h => by cases h), by simp [rootTask],
      by simp [rootTask], by decide⟩
  have hseg0 : segSize F 0 none = F.length := by
    simp [segSize, List.getD_eq_getElem?_getD, hF.1, hF.2.1 hF.1]
  obtain ⟨N, traj, h0, hst, hpN, hgN, hmatN, hbdN⟩ :=
    dfs_subtree_run hF hm (4 * Nat.log2 F.length + 1) 0 rootTask (followPath_zero F rootTask)
      hroot_valid
      (fun _ => ⟨(fun _ => by rw [show rootTask.u = 0 from rfl, hseg0]), (fun _ h => by cases h)⟩)
      (by simp [rootTask]) (by simp [rootTask]) (mat3Mod m mat3One)
  have hmod_inv : ∀ j ≤ N, (traj j).acc = mat3Mod m (traj j).acc := by
    intro j hj
    induction j with
    | zero => rw [h0]; simp [mat3Mod_eq]
    | succ j ih =>
      have hprev := ih (by omega)
      have hstep := hst j (by omega)
      unfold dfsStep at hstep
      dsimp only at hstep
      by_cases h1 : (traj j).goingUp = true
      · simp only [h1, ↓reduceIte] at hstep
        by_cases h2 : (traj j).path = 0
        · simp [h2] at hstep
        · simp only [h2, ↓reduceIte] at hstep
          split_ifs at hstep
          · injection hstep with hs; rw [← hs]; exact hprev
          · injection hstep with hs; rw [← hs]; exact hprev
      · have h1' : (traj j).goingUp = false := Bool.eq_false_iff.mpr h1
        simp only [h1', Bool.false_eq_true, ↓reduceIte] at hstep
        split_ifs at hstep
        · injection hstep with hs; rw [← hs]; simp [mat3MulMod_eq, mat3Mod_eq]
        · injection hstep with hs; rw [← hs]; exact hprev
  refine ⟨N, traj, h0, hst, ?_, ?_, fun j hj => ⟨?_, hmod_inv j hj⟩⟩
  · simp [dfsStep, hgN, hpN]
  · rw [mat3ToZMod_mat3OneMod, mat3One_mul] at hmatN
    have ha02 := congrArg Mat3.a02 hmatN
    simpa [mat3ToZMod_eq, evalTaskMat, evalTaskVal, elemMat_eq, rootTask, evalFormula_eq] using ha02
  · have hlen : (pathDigits (traj j).path).length ≤ 4 * Nat.log2 F.length + 1 := by
      simpa [pathDigits] using hbdN j hj
    exact lt_of_lt_of_le (path_lt_six_pow _) (Nat.pow_le_pow_right (by norm_num) hlen)

end Papers.arxiv_2408_10338
