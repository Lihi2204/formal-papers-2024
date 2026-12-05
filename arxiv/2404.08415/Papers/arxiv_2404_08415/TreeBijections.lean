module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.CompactedPaths
public import Papers.arxiv_2404_08415.OrderedDAG

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Bijections Between Relaxed and Compacted $k$-ary Trees and Decorated Lattice Paths

This module establishes the exact bijections and enumeration formulas connecting isomorphism
classes of relaxed and compacted $k$-ary trees to horizontally $k$-decorated and $C_k$-decorated
lattice paths ending at $((k - 1)n, n)$, following Section 2 of Manosij Ghosh Dastidar and Michael
Wallner, *Asymptotics of relaxed $k$-ary trees* (`arXiv:2404.08415v1`).

## Main declarations

- Relaxed $k$-ary tree bijections and enumeration:
  `postorderRelaxedTreeEquivHorizDecoratedPath`,
  `evalPathStack_postorderRelaxedTree`,
  `relaxedTreeIsoClassEquivHorizDecoratedPath`,
  `card_relaxedTreeIsoClass`,
  `card_relaxedTreeIsoClass_three_two`.
- Compacted $k$-ary tree bijections and enumeration:
  `isCompacted_iff_isCkDecorated`,
  `compactedTreeIsoClassEquivCompactedDecoratedPath`,
  `length_steps_compactedDecoratedPathAt_diag`,
  `card_compactedTreeIsoClass`.
- Fixed-length $C_k$-decorated path enumeration and endpoint-omission witnesses:
  `compactedDecoratedPathLengthEquiv`,
  `instFintypeCompactedDecoratedPathLength`,
  `instFintypeCompactedDecoratedPathSuccLength`,
  `card_compactedTreeIsoClass_two_two`,
  `card_compactedDecoratedPath_length_four`,
  `card_compactedDecoratedPath_succ_length_four`,
  `card_compactedDecoratedPath_length_four_ne`,
  `card_compactedDecoratedPath_succ_length_four_ne`.

## Source correspondence

- Section 2 (`\label{lem:bijectionrelaxed}`,
  `main.tex` lines 226, 320--378): bijection between relaxed $k$-ary trees of size $n + 1$ and
  horizontally $k$-decorated paths ending at $((k - 1)n, n)$, bivariate count $r_{(k - 1)n, n}$,
  and the $7$ ternary relaxed trees with $2$ internal nodes.
- Section 2 (`\label{prop:compacted}`, `main.tex` lines 419--443): equivalence between compacted
  $k$-ary trees and $C_k$-decorated paths ending at $((k - 1)n, n)$, step length $kn$ along the
  diagonal, and bivariate count $c_{(k - 1)n, n}$.

## Formalization Notes

- In `arXiv:2404.08415v1`, Section 2 (`main.tex` line 423), the unlabelled proposition before
  `\label{prop:compacted}` states a bijection between compacted $k$-ary trees of size $n$ and
  $C_k$-decorated paths of length $kn$, omitting the diagonal endpoint condition $((k - 1)n, n)$
  stated in `\label{lem:bijectionrelaxed}` (line 322) and `\label{prop:compacted}` (line 442).
  While every $C_k$-decorated path ending at $((k - 1)n, n)$ has step tail length $kn$
  (`length_steps_compactedDecoratedPathAt_diag`), unconstrained $C_k$-decorated paths
  of length $kn$ also include paths ending at $((k - 1)n + r, n - r)$ for $1 \le r \le n$. At
  $k = 2, n = 2$, there are $3$ compacted binary trees
  (`card_compactedTreeIsoClass_two_two`), whereas there are $11$ $C_2$-decorated
  paths with `steps.length = 4` (`card_compactedDecoratedPath_length_four_ne`) and
  $4$ with `steps.length + 1 = 4` (`card_compactedDecoratedPath_succ_length_four_ne`).
  Including the endpoint $((k - 1)n, n)$ gives the exact bijection
  `compactedTreeIsoClassEquivCompactedDecoratedPath`.
-/

public section
namespace Papers.arxiv_2404_08415

/-! ### Step-Length Identity and Postfix Stack Injectivity -/

private theorem pathEndX_add_pathEndY (s : List PathStep) :
    pathEndX s + pathEndY s = s.length := by
  induction s with | nil => simp | cons step s ih => cases step <;> simp [← ih] <;> omega
private theorem pathEndY_mem_evalPathStack_fst (k : ℕ) (s : List PathStep) :
    pathEndY s ∈ (evalPathStack k s).1 := by
  induction s using List.reverseRecOn with
  | nil => simp [evalPathStack_def]
  | append_singleton s step ih =>
    cases step with
    | horiz c =>
      rw [evalPathStack_def, evalPathStackFrom_append]; simpa [evalPathStack_def] using Or.inr ih
    | up => rw [evalPathStack_def, evalPathStackFrom_append]; simp
private theorem evalPathStack_step_horiz (k : ℕ) (s : List PathStep) (c : ℕ) :
    evalPathStack k (s ++ [.horiz c]) = (c :: (evalPathStack k s).1, (evalPathStack k s).2) := by
  simp [evalPathStack_def]
private theorem evalPathStack_step_up (k : ℕ) (s : List PathStep) :
    evalPathStack k (s ++ [.up]) =
      ((pathEndY s + 1) :: (evalPathStack k s).1.drop k,
        (evalPathStack k s).2 ++ [((evalPathStack k s).1.take k).reverse]) := by
  simp [evalPathStack_def]
private theorem evalPathStack_emitted_length {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    (hs : IsHorizDecoratedFrom k 0 0 s) : (evalPathStack k s).2.length = pathEndY s := by
  have hinv := evalPathStackFrom_invariant hk [0] [] s (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) hs
  simpa [evalPathStack_def] using hinv.2.2.2.1
private theorem evalPathStack_fst_le {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    (hs : IsHorizDecoratedFrom k 0 0 s) : ∀ w ∈ (evalPathStack k s).1, w ≤ pathEndY s := by
  have hinv := evalPathStackFrom_invariant hk [0] [] s (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) hs
  simpa [evalPathStack_def] using hinv.2.2.1
private theorem evalPathStack_ne_nil_of_append {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    {step : PathStep} (hs : IsHorizDecoratedFrom k 0 0 s) :
    evalPathStack k (s ++ [step]) ≠ evalPathStack k [] := by
  intro heq; cases step with
  | up =>
    have h2 := congrArg Prod.snd heq
    rw [evalPathStack_step_up] at h2; simp [evalPathStack_def] at h2
  | horiz c =>
    have h1 := congrArg (fun p ↦ p.1.length) heq
    rw [evalPathStack_step_horiz, List.length_cons] at h1
    have hge : 1 ≤ (evalPathStack k s).1.length := (evalPathStack_stack_length hk ⟨s, hs⟩).2
    rw [evalPathStack_def] at hge
    simp only [evalPathStack_def, evalPathStackFrom_nil, List.length_singleton] at h1; omega
private theorem evalPathStack_horiz_ne_up {k : ℕ} (hk : 2 ≤ k) {s₁ s₂ : List PathStep} {c : ℕ}
    (hs₁ : IsHorizDecoratedFrom k 0 0 s₁) (hs₂ : IsHorizDecoratedFrom k 0 0 s₂) :
    evalPathStack k (s₁ ++ [.horiz c]) ≠ evalPathStack k (s₂ ++ [.up]) := by
  intro heq
  have hlen := congrArg (fun p ↦ p.2.length) heq
  rw [evalPathStack_step_horiz, evalPathStack_step_up, List.length_append, List.length_singleton,
    evalPathStack_emitted_length hk hs₁, evalPathStack_emitted_length hk hs₂] at hlen
  have h1 := congrArg Prod.fst heq
  rw [evalPathStack_step_horiz, evalPathStack_step_up, List.cons.injEq] at h1
  have hmem : pathEndY s₁ ∈ (evalPathStack k s₂).1.drop k :=
    h1.2 ▸ pathEndY_mem_evalPathStack_fst k s₁
  have hle := evalPathStack_fst_le hk hs₂ _ (List.mem_of_mem_drop hmem); omega
private theorem evalPathStack_injective {k : ℕ} (hk : 2 ≤ k) :
    ∀ {s₁ s₂ : List PathStep}, IsHorizDecoratedFrom k 0 0 s₁ → IsHorizDecoratedFrom k 0 0 s₂ →
      evalPathStack k s₁ = evalPathStack k s₂ → s₁ = s₂ := by
  intro s₁; induction s₁ using List.reverseRecOn with
  | nil =>
    intro s₂ _ hs₂ heq; cases s₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton s₂' step =>
      rw [isHorizDecoratedFrom_append] at hs₂
      exact absurd heq.symm (evalPathStack_ne_nil_of_append hk hs₂.1)
  | append_singleton s₁ step₁ ih =>
    intro s₂ hs₁ hs₂ heq; rw [isHorizDecoratedFrom_append] at hs₁
    cases s₂ using List.reverseRecOn with
    | nil => exact absurd heq (evalPathStack_ne_nil_of_append hk hs₁.1)
    | append_singleton s₂ step₂ =>
      rw [isHorizDecoratedFrom_append] at hs₂; cases step₁ with
      | horiz c₁ =>
        cases step₂ with
        | horiz c₂ =>
          rw [evalPathStack_step_horiz, evalPathStack_step_horiz, Prod.mk.injEq,
            List.cons.injEq] at heq
          obtain ⟨⟨rfl, hstk⟩, hem⟩ := heq; rw [ih hs₁.1 hs₂.1 (Prod.ext hstk hem)]
        | up => exact absurd heq (evalPathStack_horiz_ne_up hk hs₁.1 hs₂.1)
      | up =>
        cases step₂ with
        | horiz c₂ => exact absurd heq.symm (evalPathStack_horiz_ne_up hk hs₂.1 hs₁.1)
        | up =>
          rw [evalPathStack_step_up, evalPathStack_step_up, Prod.mk.injEq, List.cons.injEq] at heq
          rcases heq with ⟨⟨_, hdrop⟩, hem⟩
          have hem' := List.append_inj_left' hem (by simp)
          have htop := List.append_inj_right' hem (by simp)
          rw [List.singleton_inj, List.reverse_inj] at htop
          have hstk_eq : (evalPathStack k s₁).1 = (evalPathStack k s₂).1 := by
            rw [← List.take_append_drop k (evalPathStack k s₁).1,
              ← List.take_append_drop k (evalPathStack k s₂).1, htop, hdrop]
          rw [ih hs₁.1 hs₂.1 (Prod.ext hstk_eq hem')]
/-! ### Forward Map: Canonical Postorder Tree to Horizontally $k$-Decorated Path -/
private theorem postorderList_eq_finRange_iff {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) :
    R.postorderList = List.finRange (n + 1) ↔
      ∀ x : Fin (n + 1), Fin.cast (Fintype.card_fin (n + 1)) (R.postorder x) = x := by
  constructor
  · intro hpost x
    let idx : Fin (Fintype.card (Fin (n + 1))) := ⟨x.1, by rw [Fintype.card_fin]; exact x.2⟩
    have hsymm : R.postorder.symm idx = x := by
      rw [R.postorder_symm_apply]
      have hget : R.postorderList[x.1]? = (List.finRange (n + 1))[x.1]? := by rw [hpost]
      rw [List.getElem?_eq_getElem (by rw [R.length_postorderList, Fintype.card_fin]; exact x.2),
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact x.2),
        List.getElem_finRange] at hget
      exact Option.some.inj hget
    have happ : R.postorder x = idx := by rw [← hsymm, R.postorder.apply_symm_apply]
    ext; simp [happ, idx]
  · intro hid
    refine List.ext_getElem (by simp [R.length_postorderList]) fun j hj₁ hj₂ ↦ ?_
    have hj : j < n + 1 := by simpa using hj₂
    let idx : Fin (Fintype.card (Fin (n + 1))) := ⟨j, by rw [Fintype.card_fin]; exact hj⟩
    have hsymm : R.postorderList[j]'hj₁ = R.postorder.symm idx := (R.postorder_symm_apply idx).symm
    have hval : (R.postorder.symm idx).1 = j := by
      have hc := congrArg Fin.val (hid (R.postorder.symm idx))
      rw [Fin.val_cast, R.postorder.apply_symm_apply] at hc; exact hc.symm
    rw [hsymm, List.getElem_finRange]; exact Fin.ext hval
private theorem postorderTree_postorderList {k n : ℕ} (P : PostorderRelaxedTree k n) :
    P.1.postorderList = List.finRange (n + 1) :=
  (postorderList_eq_finRange_iff P.1).mpr P.2
private theorem postorderTree_children_lt {k n : ℕ} (P : PostorderRelaxedTree k n)
    {u w : Fin (n + 1)} (hw : w ∈ P.1.children u) : w < u := by
  have h := P.1.postorder_lt_of_mem_children hw
  rwa [Fin.lt_def, P.postorder_val, P.postorder_val] at h
private def childTupleAt {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) (m : ℕ) : List ℕ :=
  if h : m < n + 1 then (R.children ⟨m, h⟩).map Fin.val else []
private theorem map_range_childTupleAt_eq {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) :
    (List.range n).map (fun j ↦ childTupleAt R (1 + j)) =
      (List.finRange n).map fun i ↦ (R.children i.succ).map Fin.val := by
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  have hj : 1 + j < n + 1 := by simp at hj₁; omega
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, childTupleAt, hj,
    ↓reduceDIte]
  congr 2; ext; simp [Nat.add_comm]
private theorem dfsPrePost_fst_sub {k : ℕ} {V : Type*} [Fintype V] (R : RelaxedTree k V) :
    ∀ (u : V) (pre post : List V) {v : V}, v ∈ pre → v ∈ (R.dfsPrePost u (pre, post)).1 := by
  intro u; refine R.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ (pre post : List V) {v : V}, v ∈ pre → v ∈ (R.dfsPrePost u (pre, post)).1)
    u fun u ih pre post v hv ↦ ?_
  by_cases hu : u ∈ pre
  · rwa [R.dfsPrePost_of_mem (st := (pre, post)) hu]
  · rw [R.dfsPrePost_of_not_mem (st := (pre, post)) hu]
    suffices hf : ∀ (ws : List V) (hw : ∀ w ∈ ws, w ∈ R.children u) (p q : List V),
        v ∈ p → v ∈ (ws.foldl (fun cur w ↦ R.dfsPrePost w cur) (p, q)).1 from
      hf (R.children u) (fun _ h ↦ h) (pre ++ [u]) post (List.mem_append_left _ hv)
    intro ws; induction ws with
    | nil => intro _ _ _ hvp; exact hvp
    | cons w ws ihw =>
      intro hw p q hvp
      exact ihw (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) _ _
        (ih w (hw w List.mem_cons_self) p q hvp)
private theorem foldl_dfsPrePost_fst_sub {k : ℕ} {V : Type*} [Fintype V] (R : RelaxedTree k V)
    (ws : List V) (st : List V × List V) {v : V} (hv : v ∈ st.1) :
    v ∈ (ws.foldl (fun cur w ↦ R.dfsPrePost w cur) st).1 := by
  induction ws generalizing st with
  | nil => exact hv
  | cons w ws ih => exact ih (R.dfsPrePost w st) (dfsPrePost_fst_sub R w st.1 st.2 hv)
private theorem dfsPrePost_snd_append {k : ℕ} {V : Type*} [Fintype V] (R : RelaxedTree k V) :
    ∀ (u : V) (pre post : List V), ∃ dq : List V, (R.dfsPrePost u (pre, post)).2 = post ++ dq := by
  intro u; refine R.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ pre post : List V, ∃ dq, (R.dfsPrePost u (pre, post)).2 = post ++ dq)
    u fun u ih pre post ↦ ?_
  by_cases hu : u ∈ pre
  · exact ⟨[], by rw [R.dfsPrePost_of_mem (st := (pre, post)) hu, List.append_nil]⟩
  · rw [R.dfsPrePost_of_not_mem (st := (pre, post)) hu]
    suffices hf : ∀ (ws : List V) (hw : ∀ w ∈ ws, w ∈ R.children u) (p q : List V),
        ∃ dq, (ws.foldl (fun cur w ↦ R.dfsPrePost w cur) (p, q)).2 = q ++ dq by
      obtain ⟨dq, hdq⟩ := hf (R.children u) (fun _ h ↦ h) (pre ++ [u]) post
      exact ⟨dq ++ [u], by dsimp only; rw [hdq, List.append_assoc]⟩
    intro ws; induction ws with
    | nil => exact fun _ _ _ ↦ ⟨[], by simp⟩
    | cons w ws ihw =>
      intro hw p q
      obtain ⟨dq₁, hdq₁⟩ := ih w (hw w List.mem_cons_self) p q
      obtain ⟨dq₂, hdq₂⟩ := ihw (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz))
        (R.dfsPrePost w (p, q)).1 (R.dfsPrePost w (p, q)).2
      exact ⟨dq₁ ++ dq₂, by simp only [List.foldl_cons]; rw [hdq₂, hdq₁, List.append_assoc]⟩
private theorem foldl_dfsPrePost_snd_prefix {k : ℕ} {V : Type*} [Fintype V] (R : RelaxedTree k V)
    (ws : List V) (st : List V × List V) :
    st.2 <+: (ws.foldl (fun cur w ↦ R.dfsPrePost w cur) st).2 := by
  induction ws generalizing st with
  | nil => exact List.prefix_refl _
  | cons w ws ih =>
    obtain ⟨dq, hdq⟩ := dfsPrePost_snd_append R w st.1 st.2
    exact List.IsPrefix.trans ⟨dq, hdq.symm⟩ (ih (R.dfsPrePost w st))
private theorem val_lt_length_of_prefix_finRange {n : ℕ} {l : List (Fin (n + 1))}
    (hp : l <+: List.finRange (n + 1)) {x : Fin (n + 1)} (hx : x ∈ l) : x.1 < l.length := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx; obtain ⟨t, ht⟩ := hp
  have hlen := congrArg List.length ht; simp only [List.length_append, List.length_finRange] at hlen
  have hget : (l ++ t)[idx]'(by simp; omega) =
      (List.finRange (n + 1))[idx]'(by rw [List.length_finRange]; omega) := by simp [ht]
  rw [List.getElem_append_left hidx, List.getElem_finRange] at hget
  have hv := congrArg Fin.val hget; change (l[idx]'hidx).1 = idx at hv; omega
private theorem zero_mem_of_prefix_finRange {n : ℕ} {l : List (Fin (n + 1))}
    (hp : l <+: List.finRange (n + 1)) (hne : l ≠ []) : (0 : Fin (n + 1)) ∈ l := by
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne; obtain ⟨t, ht⟩ := hp
  have hget : (l ++ t)[0]'(by simp; omega) = (List.finRange (n + 1))[0]'(by simp) := by simp [ht]
  rw [List.getElem_append_left hpos, List.getElem_finRange] at hget
  have h0 : l[0]'hpos = 0 := Fin.ext (congrArg Fin.val hget)
  exact h0 ▸ List.getElem_mem hpos
private theorem eq_length_of_append_singleton_prefix_finRange {n : ℕ} {l : List (Fin (n + 1))}
    {u : Fin (n + 1)} (hp : l ++ [u] <+: List.finRange (n + 1)) :
    l.length < n + 1 ∧ u.1 = l.length := by
  obtain ⟨t, ht⟩ := hp
  have hlen := congrArg List.length ht
  simp only [List.length_append, List.length_singleton, List.length_finRange] at hlen
  have hlt : l.length < n + 1 := by omega
  have hget : ((l ++ [u]) ++ t)[l.length]'(by simp) =
      (List.finRange (n + 1))[l.length]'(by rw [List.length_finRange]; exact hlt) := by simp [ht]
  rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl] at hget
  simp only [Nat.sub_self, List.getElem_singleton, List.getElem_finRange] at hget
  exact ⟨hlt, congrArg Fin.val hget⟩
private noncomputable def dfsEmit {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) :
    Fin (n + 1) → List (Fin (n + 1)) → List (Fin (n + 1)) × List PathStep :=
  R.wellFounded_mem_children.fix fun u rec pre ↦
    @dite _ (u ∈ pre) (Classical.propDecidable _) (fun _ ↦ (pre, [.horiz u.1])) fun _ ↦
      if u = 0 then (pre ++ [0], [])
      else
        let res := (R.children u).attach.foldl
          (fun (cur : List (Fin (n + 1)) × List PathStep) ⟨w, hw⟩ ↦
            let step := rec w hw cur.1; (step.1, cur.2 ++ step.2))
          (pre ++ [u], [])
        (res.1, res.2 ++ [.up])
private theorem dfsEmit_of_mem {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) {u : Fin (n + 1)}
    {pre : List (Fin (n + 1))} (hu : u ∈ pre) : dfsEmit R u pre = (pre, [.horiz u.1]) := by
  unfold dfsEmit; rw [WellFounded.fix_eq]
  exact @dite_eq_left_iff _ (u ∈ pre) (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hu h
private theorem dfsEmit_zero_of_not_mem {k n : ℕ} (R : RelaxedTree k (Fin (n + 1)))
    {pre : List (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ pre) :
    dfsEmit R 0 pre = (pre ++ [0], []) := by
  unfold dfsEmit; rw [WellFounded.fix_eq]
  rw [@dite_eq_right_iff _ ((0 : Fin (n + 1)) ∈ pre) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd h h0, ite_eq_left rfl]
private theorem dfsEmit_of_not_mem_of_ne_zero {k n : ℕ} (R : RelaxedTree k (Fin (n + 1)))
    {u : Fin (n + 1)} {pre : List (Fin (n + 1))} (hu : u ∉ pre) (hu0 : u ≠ 0) :
    dfsEmit R u pre =
      let res := (R.children u).foldl
        (fun (cur : List (Fin (n + 1)) × List PathStep) w ↦
          let step := dfsEmit R w cur.1; (step.1, cur.2 ++ step.2))
        (pre ++ [u], [])
      (res.1, res.2 ++ [.up]) := by
  have hfold : ∀ (l : List { w : Fin (n + 1) // w ∈ R.children u })
      (init : List (Fin (n + 1)) × List PathStep),
      l.foldl (fun (cur : List (Fin (n + 1)) × List PathStep) ⟨w, _⟩ ↦
        let step := dfsEmit R w cur.1; (step.1, cur.2 ++ step.2)) init =
      (l.map Subtype.val).foldl (fun cur w ↦
        let step := dfsEmit R w cur.1; (step.1, cur.2 ++ step.2)) init := by
    intro l; induction l with | nil => simp | cons _ _ ihl => intro init; simp [ihl]
  conv_lhs => unfold dfsEmit; rw [WellFounded.fix_eq]
  rw [@dite_eq_right_iff _ (u ∈ pre) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd h hu, ite_eq_right hu0]
  let stepSub : List (Fin (n + 1)) × List PathStep →
      { w : Fin (n + 1) // w ∈ R.children u } → List (Fin (n + 1)) × List PathStep :=
    fun cur ⟨w, _⟩ ↦ let step := dfsEmit R w cur.1; (step.1, cur.2 ++ step.2)
  change (let r := (R.children u).attach.foldl stepSub (pre ++ [u], []); (r.1, r.2 ++ [.up])) = _
  rw [hfold (R.children u).attach (pre ++ [u], []), List.attach_map_subtype_val]
private structure EmitSpec {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) (u : Fin (n + 1))
    (pre post : List (Fin (n + 1))) : Prop where
  pre_eq : (dfsEmit R u pre).1 = (R.dfsPrePost u (pre, post)).1
  post_sub : ∀ x ∈ (R.dfsPrePost u (pre, post)).2, x ∈ (dfsEmit R u pre).1
  anc_pres : ∀ a ∈ (dfsEmit R u pre).1, a ∉ (R.dfsPrePost u (pre, post)).2 → a ∈ pre ∧ a ∉ post
  case_nil : post = [] →
    1 ≤ (R.dfsPrePost u (pre, post)).2.length ∧
    u.1 = (R.dfsPrePost u (pre, post)).2.length - 1 ∧
    pathEndY (dfsEmit R u pre).2 = (R.dfsPrePost u (pre, post)).2.length - 1 ∧
    pathEndX (dfsEmit R u pre).2 = (k - 1) * ((R.dfsPrePost u (pre, post)).2.length - 1) ∧
    IsHorizDecoratedFrom k 0 0 (dfsEmit R u pre).2 ∧
    evalPathStack k (dfsEmit R u pre).2 =
      ([u.1], (List.range ((R.dfsPrePost u (pre, post)).2.length - 1)).map fun j ↦
        childTupleAt R (1 + j))
  case_nonempty : post ≠ [] →
    (R.dfsPrePost u (pre, post)).2.length =
      (post.length - 1 + 1) + pathEndY (dfsEmit R u pre).2 ∧
    pathEndX (dfsEmit R u pre).2 = (k - 1) * pathEndY (dfsEmit R u pre).2 + 1 ∧
    (∀ x, (k - 1) * (post.length - 1) ≤ x →
      IsHorizDecoratedFrom k x (post.length - 1) (dfsEmit R u pre).2) ∧
    (∀ stk em, evalPathStackFrom k (post.length - 1) stk em (dfsEmit R u pre).2 =
      (u.1 :: stk, em ++ (List.range (pathEndY (dfsEmit R u pre).2)).map fun j ↦
        childTupleAt R (post.length - 1 + 1 + j)))

private theorem foldl_emit_nonempty {k n : ℕ} (P : PostorderRelaxedTree k n)
    (ws : List (Fin (n + 1)))
    (ih : ∀ w ∈ ws, ∀ pre post : List (Fin (n + 1)),
      (∀ x ∈ post, x ∈ pre) → (∀ a ∈ pre, a ∉ post → w < a) →
      (P.1.dfsPrePost w (pre, post)).2 <+: List.finRange (n + 1) → EmitSpec P.1 w pre post)
    (pre₀ post₀ : List (Fin (n + 1))) (acc₀ : List PathStep)
    (hne₀ : post₀ ≠ []) (hsub₀ : ∀ x ∈ post₀, x ∈ pre₀)
    (hanc₀ : ∀ a ∈ pre₀, a ∉ post₀ → ∀ w ∈ ws, w < a)
    (hpref : (ws.foldl (fun cur w ↦ P.1.dfsPrePost w cur) (pre₀, post₀)).2 <+:
      List.finRange (n + 1)) :
    let outE := ws.foldl (fun (cur : List (Fin (n + 1)) × List PathStep) w ↦
      let step := dfsEmit P.1 w cur.1; (step.1, cur.2 ++ step.2)) (pre₀, acc₀)
    let outP := ws.foldl (fun cur w ↦ P.1.dfsPrePost w cur) (pre₀, post₀)
    ∃ ds : List PathStep,
      outE.1 = outP.1 ∧ outE.2 = acc₀ ++ ds ∧
      (∀ x ∈ outP.2, x ∈ outE.1) ∧ (∀ a ∈ outE.1, a ∉ outP.2 → a ∈ pre₀ ∧ a ∉ post₀) ∧
      outP.2.length = (post₀.length - 1 + 1) + pathEndY ds ∧
      pathEndX ds = (k - 1) * pathEndY ds + ws.length ∧
      (∀ x, (k - 1) * (post₀.length - 1) ≤ x → IsHorizDecoratedFrom k x (post₀.length - 1) ds) ∧
      (∀ stk em, evalPathStackFrom k (post₀.length - 1) stk em ds =
        ((ws.map Fin.val).reverse ++ stk,
          em ++ (List.range (pathEndY ds)).map fun j ↦
            childTupleAt P.1 (post₀.length - 1 + 1 + j))) := by
  induction ws generalizing pre₀ post₀ acc₀ with
  | nil =>
    refine ⟨[], rfl, by simp, hsub₀, fun a ha hna ↦ ⟨ha, hna⟩, ?_⟩
    have hy₀ : post₀.length - 1 + 1 = post₀.length :=
      Nat.sub_add_cancel (List.length_pos_iff.mpr hne₀)
    simp [hy₀]
  | cons w ws ihw =>
    have hp_w : (P.1.dfsPrePost w (pre₀, post₀)).2 <+: List.finRange (n + 1) :=
      (foldl_dfsPrePost_snd_prefix P.1 ws (P.1.dfsPrePost w (pre₀, post₀))).trans hpref
    have hspec := ih w List.mem_cons_self pre₀ post₀ hsub₀
      (fun a ha hna ↦ hanc₀ a ha hna w List.mem_cons_self) hp_w
    obtain ⟨hlen₁, hx₁, hdec₁, hev₁⟩ := hspec.case_nonempty hne₀
    let pre₁ := (dfsEmit P.1 w pre₀).1
    let ds₁ := (dfsEmit P.1 w pre₀).2
    let post₁ := (P.1.dfsPrePost w (pre₀, post₀)).2
    have hne₁ : post₁ ≠ [] := by
      intro hnil; change post₁.length = _ at hlen₁; rw [hnil, List.length_nil] at hlen₁; omega
    have hanc₁ : ∀ a ∈ pre₁, a ∉ post₁ → ∀ z ∈ ws, z < a := fun a ha hna z hz ↦ by
      obtain ⟨ha₀, hna₀⟩ := hspec.anc_pres a ha hna
      exact hanc₀ a ha₀ hna₀ z (List.mem_cons_of_mem _ hz)
    have hpref₁ : (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).2 <+:
        List.finRange (n + 1) := by simpa [pre₁, post₁, hspec.pre_eq] using hpref
    obtain ⟨ds₂, hpre₂, hout₂, hsub₂, hanc₂, hlen₂, hx₂, hdec₂, hev₂⟩ :=
      ihw (fun z hz ↦ ih z (List.mem_cons_of_mem _ hz)) pre₁ post₁ (acc₀ ++ ds₁)
        hne₁ hspec.post_sub hanc₁ hpref₁
    have hy₁_eq : post₁.length - 1 = (post₀.length - 1) + pathEndY ds₁ := by
      change post₁.length = (post₀.length - 1 + 1) + pathEndY ds₁ at hlen₁; omega
    refine ⟨ds₁ ++ ds₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.foldl_cons, pre₁, post₁, hspec.pre_eq] using hpre₂
    · simpa [List.foldl_cons, pre₁, ds₁, List.append_assoc] using hout₂
    · simpa [List.foldl_cons, pre₁, post₁, hspec.pre_eq] using hsub₂
    · intro a ha hna
      have ha' : a ∈ (ws.foldl (fun cur z ↦ let step := dfsEmit P.1 z cur.1
          (step.1, cur.2 ++ step.2)) (pre₁, acc₀ ++ ds₁)).1 := by simpa [List.foldl_cons] using ha
      have hna' : a ∉ (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).2 := by
        simpa [List.foldl_cons, pre₁, post₁, hspec.pre_eq] using hna
      obtain ⟨ha₁, hna₁⟩ := hanc₂ a ha' hna'
      exact hspec.anc_pres a ha₁ hna₁
    · simp only [List.foldl_cons, pathEndY_append]
      rw [show P.1.dfsPrePost w (pre₀, post₀) = (pre₁, post₁) from
        Prod.ext hspec.pre_eq.symm rfl, hlen₂, hy₁_eq]; omega
    · rw [pathEndX_append, pathEndY_append, hx₁, hx₂, List.length_cons]
      change (k - 1) * pathEndY ds₁ + 1 + ((k - 1) * pathEndY ds₂ + ws.length) =
        (k - 1) * (pathEndY ds₁ + pathEndY ds₂) + (ws.length + 1); ring
    · intro x hx; rw [isHorizDecoratedFrom_append]; refine ⟨hdec₁ x hx, ?_⟩
      change pathEndX ds₁ = (k - 1) * pathEndY ds₁ + 1 at hx₁
      rw [hx₁, ← hy₁_eq]; apply hdec₂; rw [hy₁_eq]
      have hmul : (k - 1) * ((post₀.length - 1) + pathEndY ds₁) =
          (k - 1) * (post₀.length - 1) + (k - 1) * pathEndY ds₁ := by ring
      omega
    · intro stk em; rw [evalPathStackFrom_append]
      change (let res := evalPathStackFrom k (post₀.length - 1) stk em ds₁
        evalPathStackFrom k ((post₀.length - 1) + pathEndY ds₁) res.1 res.2 ds₂) = _
      rw [hev₁ stk em, ← hy₁_eq, hev₂]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        pathEndY_append]
      refine Prod.ext rfl (congrArg (em ++ ·) ?_)
      change (List.range (pathEndY ds₁)).map (fun j ↦ childTupleAt P.1 (post₀.length - 1 + 1 + j))
          ++ (List.range (pathEndY ds₂)).map (fun j ↦ childTupleAt P.1 (post₁.length - 1 + 1 + j)) =
        (List.range (pathEndY ds₁ + pathEndY ds₂)).map
          (fun j ↦ childTupleAt P.1 (post₀.length - 1 + 1 + j))
      rw [List.range_add, List.map_append, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro j _ _; simp only [List.getElem_map, List.getElem_range, Function.comp_apply, hy₁_eq]
      congr 1; ring

private theorem emitSpec_internal_nil {k n : ℕ} (P : PostorderRelaxedTree k n)
    {u : Fin (n + 1)} {pre : List (Fin (n + 1))} (hu : u ∉ pre) (hu0 : u ≠ 0)
    (ih : ∀ y ∈ P.1.children u, ∀ pre post : List (Fin (n + 1)),
      (∀ x ∈ post, x ∈ pre) → (∀ a ∈ pre, a ∉ post → y < a) →
      (P.1.dfsPrePost y (pre, post)).2 <+: List.finRange (n + 1) → EmitSpec P.1 y pre post)
    (hanc : ∀ a ∈ pre, u < a)
    (hpref : (P.1.dfsPrePost u (pre, [])).2 <+: List.finRange (n + 1)) :
    EmitSpec P.1 u pre [] := by
  have hu_ne_sink : u ≠ P.1.sink := by rwa [P.sink_eq]
  have hlen_ch : (P.1.children u).length = k := P.1.length_children_of_ne_sink u hu_ne_sink
  have hanc_u : ∀ a ∈ pre ++ [u], ∀ w ∈ P.1.children u, w < a := fun a ha w hw ↦ by
    have hwu : w < u := postorderTree_children_lt P hw
    rcases List.mem_append.mp ha with hap | hau
    · exact lt_trans hwu (hanc a hap)
    · rw [List.mem_singleton] at hau; subst hau; exact hwu
  have hpp_u := P.1.dfsPrePost_of_not_mem (st := (pre, [])) hu
  have hpref_fold : ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
      (pre ++ [u], [])).2 ++ [u] <+: List.finRange (n + 1) := by rwa [hpp_u] at hpref
  obtain ⟨hlt_end, hu_val_eq⟩ := eq_length_of_append_singleton_prefix_finRange hpref_fold
  cases hch_eq : P.1.children u with
  | nil =>
    rw [hch_eq, List.foldl_nil, List.length_nil] at hu_val_eq
    exact absurd (Fin.ext hu_val_eq) hu0
  | cons w₀ ws =>
    have hw₀_mem : w₀ ∈ P.1.children u := by simp [hch_eq]
    have hws_len : ws.length = k - 1 := by rw [hch_eq, List.length_cons] at hlen_ch; omega
    have hcons_pref : ((w₀ :: ws).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
        (pre ++ [u], [])).2 <+: List.finRange (n + 1) := by
      have h := (List.prefix_append _ [u]).trans hpref_fold; rwa [hch_eq] at h
    have hp_w₀ : (P.1.dfsPrePost w₀ (pre ++ [u], [])).2 <+: List.finRange (n + 1) :=
      (foldl_dfsPrePost_snd_prefix P.1 ws (P.1.dfsPrePost w₀ (pre ++ [u], []))).trans hcons_pref
    have hspec₀ := ih w₀ hw₀_mem (pre ++ [u]) [] (fun _ h ↦ nomatch h)
      (fun a ha _ ↦ hanc_u a ha w₀ hw₀_mem) hp_w₀
    obtain ⟨hlen_p₀, hw₀_val, hy_ds₀, hx_ds₀, hdec_ds₀, hev_ds₀⟩ := hspec₀.case_nil rfl
    let pre₁ := (dfsEmit P.1 w₀ (pre ++ [u])).1
    let ds₀ := (dfsEmit P.1 w₀ (pre ++ [u])).2
    let post₁ := (P.1.dfsPrePost w₀ (pre ++ [u], [])).2
    have hne₁ : post₁ ≠ [] := by
      intro hnil; change 1 ≤ post₁.length at hlen_p₀; rw [hnil, List.length_nil] at hlen_p₀; omega
    have hanc₁ : ∀ a ∈ pre₁, a ∉ post₁ → ∀ z ∈ ws, z < a := fun a ha hna z hz ↦
      hanc_u a (hspec₀.anc_pres a ha hna).1 z (by simp [hch_eq, hz])
    have hpref_ws : (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).2 <+:
        List.finRange (n + 1) := by
      simpa [List.foldl_cons, pre₁, post₁, hspec₀.pre_eq] using hcons_pref
    obtain ⟨ds_ws, hpre_ws, hout_ws, hsub_ws, hanc_ws, hlen_ws, hx_ws, hdec_ws, hev_ws⟩ :=
      foldl_emit_nonempty P ws (fun z hz ↦ ih z (by simp [hch_eq, hz]))
        pre₁ post₁ ([] ++ ds₀) hne₁ hspec₀.post_sub hanc₁ hpref_ws
    have hemit_u : dfsEmit P.1 u pre =
        ((ws.foldl (fun cur z ↦ let step := dfsEmit P.1 z cur.1; (step.1, cur.2 ++ step.2))
          (pre₁, [] ++ ds₀)).1, (ds₀ ++ ds_ws) ++ [.up]) := by
      rw [dfsEmit_of_not_mem_of_ne_zero P.1 hu hu0, hch_eq, List.foldl_cons]
      exact Prod.ext rfl (by simp only [List.nil_append] at hout_ws ⊢; rw [hout_ws])
    have hpp_u' : P.1.dfsPrePost u (pre, []) =
        ((ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).1,
          (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).2 ++ [u]) := by
      rw [hpp_u, hch_eq, List.foldl_cons,
        show P.1.dfsPrePost w₀ (pre ++ [u], []) = (pre₁, post₁) from
          Prod.ext hspec₀.pre_eq.symm rfl]
    have hu_in_out : u ∈ (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).1 := by
      have hu_in₁ : u ∈ (P.1.dfsPrePost w₀ (pre ++ [u], [])).1 :=
        dfsPrePost_fst_sub P.1 w₀ (pre ++ [u]) [] (by simp)
      rw [← hspec₀.pre_eq] at hu_in₁
      exact foldl_dfsPrePost_fst_sub P.1 ws (pre₁, post₁) hu_in₁
    refine ⟨by rw [hemit_u, hpp_u']; exact hpre_ws, ?_, ?_, fun _ ↦ ?_, fun hne ↦ absurd rfl hne⟩
    · intro x hx; rw [hemit_u, hpre_ws]; rw [hpp_u'] at hx
      rcases List.mem_append.mp hx with hxp | hxu
      · exact hpre_ws ▸ hsub_ws x hxp
      · rw [List.mem_singleton] at hxu; subst hxu; exact hu_in_out
    · intro a ha hna; rw [hemit_u] at ha; rw [hpp_u'] at hna
      have ha_not_p : a ∉ (ws.foldl (fun cur z ↦ P.1.dfsPrePost z cur) (pre₁, post₁)).2 :=
        fun hp ↦ hna (List.mem_append_left _ hp)
      have ha_ne_u : a ≠ u := fun heq ↦ hna (heq ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨ha₁, hna₁⟩ := hanc_ws a ha ha_not_p
      obtain ⟨ha₀, _⟩ := hspec₀.anc_pres a ha₁ hna₁
      rcases List.mem_append.mp ha₀ with hap | hau
      · exact ⟨hap, fun h ↦ nomatch h⟩
      · rw [List.mem_singleton] at hau; exact absurd hau ha_ne_u
    · let y₁ := post₁.length - 1
      let dy := pathEndY ds_ws
      change 1 ≤ post₁.length at hlen_p₀; change w₀.1 = y₁ at hw₀_val
      change pathEndY ds₀ = y₁ at hy_ds₀; change pathEndX ds₀ = (k - 1) * y₁ at hx_ds₀
      change evalPathStack k ds₀ = ([w₀.1], (List.range y₁).map fun j ↦ childTupleAt P.1 (1 + j))
        at hev_ds₀
      have hu_val' : u.1 = y₁ + 1 + dy := by
        have hlen_eq : ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
            (pre ++ [u], [])).2.length = y₁ + 1 + dy := by
          rw [hch_eq, List.foldl_cons,
            show P.1.dfsPrePost w₀ (pre ++ [u], []) = (pre₁, post₁) from
              Prod.ext hspec₀.pre_eq.symm rfl]
          exact hlen_ws
        omega
      have hy'_eq : (P.1.dfsPrePost u (pre, [])).2.length - 1 = y₁ + 1 + dy := by
        rw [hpp_u', List.length_append, List.length_singleton, hlen_ws]; omega
      rw [hemit_u, hy'_eq]
      refine ⟨by omega, hu_val', ?_, ?_, ?_, ?_⟩
      · change pathEndY ((ds₀ ++ ds_ws) ++ [.up]) = y₁ + 1 + dy
        rw [pathEndY_append, pathEndY_append, pathEndY_cons_up, pathEndY_nil, hy_ds₀]
        change y₁ + dy + (0 + 1) = y₁ + 1 + dy; omega
      · change pathEndX ((ds₀ ++ ds_ws) ++ [.up]) = (k - 1) * (y₁ + 1 + dy)
        rw [pathEndX_append, pathEndX_append, pathEndX_cons_up, pathEndX_nil, Nat.add_zero,
          hx_ds₀, hx_ws, hws_len]
        change (k - 1) * y₁ + ((k - 1) * dy + (k - 1)) = (k - 1) * (y₁ + 1 + dy); ring
      · change IsHorizDecoratedFrom k 0 0 ((ds₀ ++ ds_ws) ++ [.up])
        rw [isHorizDecoratedFrom_append, isHorizDecoratedFrom_append]
        refine ⟨⟨hdec_ds₀, ?_⟩, ?_⟩
        · rw [Nat.zero_add, Nat.zero_add, hx_ds₀, hy_ds₀]; exact hdec_ws _ le_rfl
        · simp only [pathEndX_append, pathEndY_append, hx_ds₀, hx_ws, hy_ds₀, hws_len,
            Nat.zero_add, isHorizDecoratedFrom_cons_up, isHorizDecoratedFrom_nil, and_true]
          change (k - 1) * (y₁ + dy + 1) ≤ (k - 1) * y₁ + ((k - 1) * dy + (k - 1))
          have hmul : (k - 1) * (y₁ + dy + 1) = (k - 1) * y₁ + ((k - 1) * dy + (k - 1)) := by ring
          omega
      · change evalPathStack k ((ds₀ ++ ds_ws) ++ [.up]) =
          ([u.1], (List.range (y₁ + 1 + dy)).map fun j ↦ childTupleAt P.1 (1 + j))
        let em₁ := (List.range y₁).map fun j ↦ childTupleAt P.1 (1 + j)
        have hstep₀ : evalPathStackFrom k 0 [0] [] ds₀ = ([w₀.1], em₁) := by
          rw [← evalPathStack_def]; exact hev_ds₀
        have hstep₁ : evalPathStackFrom k 0 [0] [] (ds₀ ++ ds_ws) =
            (((P.1.children u).map Fin.val).reverse,
              em₁ ++ (List.range dy).map fun j ↦ childTupleAt P.1 (y₁ + 1 + j)) := by
          rw [evalPathStackFrom_append]
          change (let res := evalPathStackFrom k 0 [0] [] ds₀
            evalPathStackFrom k (0 + pathEndY ds₀) res.1 res.2 ds_ws) = _
          rw [hstep₀, Nat.zero_add, hy_ds₀]
          change evalPathStackFrom k y₁ [w₀.1] em₁ ds_ws = _
          rw [hev_ws, hch_eq, List.map_cons, List.reverse_cons]
        rw [evalPathStack_def, evalPathStackFrom_append]
        change (let res := evalPathStackFrom k 0 [0] [] (ds₀ ++ ds_ws)
          evalPathStackFrom k (0 + pathEndY (ds₀ ++ ds_ws)) res.1 res.2 [.up]) = _
        rw [hstep₁, pathEndY_append, hy_ds₀, Nat.zero_add]
        have hrev_len : ((P.1.children u).map Fin.val).reverse.length = k := by simp [hlen_ch]
        change evalPathStackFrom k (y₁ + dy) ((P.1.children u).map Fin.val).reverse
          (em₁ ++ (List.range dy).map fun j ↦ childTupleAt P.1 (y₁ + 1 + j)) [.up] = _
        rw [evalPathStackFrom_cons_up, evalPathStackFrom_nil,
          List.take_of_length_le hrev_len.le, List.drop_of_length_le hrev_len.le,
          List.reverse_reverse]
        have hu_lt_n : 1 + (y₁ + dy) < n + 1 := by omega
        have hu_eq : u = ⟨1 + (y₁ + dy), hu_lt_n⟩ :=
          Fin.ext (by change u.1 = 1 + (y₁ + dy); rw [hu_val']; ring)
        have hct : (P.1.children u).map Fin.val = childTupleAt P.1 (1 + (y₁ + dy)) := by
          simp only [childTupleAt, hu_lt_n, ↓reduceDIte, ← hu_eq]
        rw [hct, show y₁ + dy + 1 = u.1 by rw [hu_val']; ring]
        congr 1
        have hr1 : y₁ + 1 + dy = (y₁ + dy) + 1 := by ring
        rw [hr1, List.range_succ, List.map_append, List.map_singleton]
        congr 1; rw [List.range_add, List.map_append, List.map_map]
        congr 1; apply List.ext_getElem (by simp)
        intro j _ _; simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        congr 1; ring

private theorem emitSpec_internal_nonempty {k n : ℕ} (hk : 2 ≤ k) (P : PostorderRelaxedTree k n)
    {u : Fin (n + 1)} {pre post : List (Fin (n + 1))} (hu : u ∉ pre) (hu0 : u ≠ 0)
    (hne : post ≠ [])
    (ih : ∀ y ∈ P.1.children u, ∀ pre post : List (Fin (n + 1)),
      (∀ x ∈ post, x ∈ pre) → (∀ a ∈ pre, a ∉ post → y < a) →
      (P.1.dfsPrePost y (pre, post)).2 <+: List.finRange (n + 1) → EmitSpec P.1 y pre post)
    (hsub : ∀ x ∈ post, x ∈ pre) (hanc : ∀ a ∈ pre, a ∉ post → u < a)
    (hpref : (P.1.dfsPrePost u (pre, post)).2 <+: List.finRange (n + 1)) :
    EmitSpec P.1 u pre post := by
  have hu_ne_sink : u ≠ P.1.sink := by rwa [P.sink_eq]
  have hlen_ch : (P.1.children u).length = k := P.1.length_children_of_ne_sink u hu_ne_sink
  have hsub_u : ∀ x ∈ post, x ∈ pre ++ [u] := fun x hx ↦ List.mem_append_left _ (hsub x hx)
  have hanc_u : ∀ a ∈ pre ++ [u], a ∉ post → ∀ w ∈ P.1.children u, w < a := fun a ha hna w hw ↦ by
    have hwu : w < u := postorderTree_children_lt P hw
    rcases List.mem_append.mp ha with hap | hau
    · exact lt_trans hwu (hanc a hap hna)
    · rw [List.mem_singleton] at hau; subst hau; exact hwu
  have hpp_u := P.1.dfsPrePost_of_not_mem (st := (pre, post)) hu
  have hpref_fold : ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
      (pre ++ [u], post)).2 ++ [u] <+: List.finRange (n + 1) := by rwa [hpp_u] at hpref
  have hpref_ch : ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
      (pre ++ [u], post)).2 <+: List.finRange (n + 1) :=
    (List.prefix_append _ [u]).trans hpref_fold
  obtain ⟨hlt_end, hu_val_eq⟩ := eq_length_of_append_singleton_prefix_finRange hpref_fold
  obtain ⟨ds_ch, hpre_ch, hout_ch, hsub_ch, hanc_ch, hlen_ch_p, hx_ch, hdec_ch, hev_ch⟩ :=
    foldl_emit_nonempty P (P.1.children u) ih (pre ++ [u]) post [] hne hsub_u hanc_u hpref_ch
  rw [List.nil_append] at hout_ch
  have hemit_u : dfsEmit P.1 u pre =
      (((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur) (pre ++ [u], post)).1,
        ds_ch ++ [.up]) := by
    rw [dfsEmit_of_not_mem_of_ne_zero P.1 hu hu0]
    exact Prod.ext hpre_ch (by simp only [hout_ch])
  have hu_in_out : u ∈ ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
      (pre ++ [u], post)).1 :=
    foldl_dfsPrePost_fst_sub P.1 (P.1.children u) (pre ++ [u], post) (by simp)
  refine ⟨by rw [hemit_u, hpp_u], ?_, ?_, fun hnil ↦ absurd hnil hne, fun _ ↦ ?_⟩
  · intro x hx; rw [hemit_u]; rw [hpp_u] at hx
    rcases List.mem_append.mp hx with hxp | hxu
    · exact hpre_ch ▸ hsub_ch x hxp
    · rw [List.mem_singleton] at hxu; subst hxu; exact hu_in_out
  · intro a ha hna; rw [hemit_u] at ha; rw [hpp_u] at hna
    have ha_not_p : a ∉ ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur)
        (pre ++ [u], post)).2 := fun hp ↦ hna (List.mem_append_left _ hp)
    have ha_ne_u : a ≠ u := fun heq ↦ hna (heq ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨ha₀, hna₀⟩ := hanc_ch a (hpre_ch.symm ▸ ha) ha_not_p
    rcases List.mem_append.mp ha₀ with hap | hau
    · exact ⟨hap, hna₀⟩
    · rw [List.mem_singleton] at hau; exact absurd hau ha_ne_u
  · have hu_val' : u.1 = post.length - 1 + 1 + pathEndY ds_ch := by omega
    have h2_u : (dfsEmit P.1 u pre).2 = ds_ch ++ [.up] := congrArg Prod.snd hemit_u
    have hp2_u : (P.1.dfsPrePost u (pre, post)).2 =
        ((P.1.children u).foldl (fun cur w ↦ P.1.dfsPrePost w cur) (pre ++ [u], post)).2 ++ [u] :=
      congrArg Prod.snd hpp_u
    rw [h2_u, hp2_u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, hlen_ch_p, pathEndY_append, pathEndY_cons_up,
        pathEndY_nil]; omega
    · rw [pathEndX_append, pathEndX_cons_up, pathEndX_nil, Nat.add_zero, pathEndY_append,
        pathEndY_cons_up, pathEndY_nil, Nat.zero_add, hx_ch, hlen_ch]
      have hmul : (k - 1) * (pathEndY ds_ch + 1) = (k - 1) * pathEndY ds_ch + (k - 1) := by ring
      omega
    · intro x hx
      rw [isHorizDecoratedFrom_append]
      refine ⟨hdec_ch x hx, ?_⟩
      simp only [hx_ch, hlen_ch, isHorizDecoratedFrom_cons_up, isHorizDecoratedFrom_nil, and_true]
      have hmul : (k - 1) * ((post.length - 1) + pathEndY ds_ch + 1) =
          (k - 1) * (post.length - 1) + (k - 1) * pathEndY ds_ch + (k - 1) := by ring
      omega
    · intro stk em
      rw [evalPathStackFrom_append, pathEndY_append, pathEndY_cons_up, pathEndY_nil, Nat.zero_add]
      change (let res := evalPathStackFrom k (post.length - 1) stk em ds_ch
        evalPathStackFrom k ((post.length - 1) + pathEndY ds_ch) res.1 res.2 [.up]) = _
      rw [hev_ch stk em, evalPathStackFrom_cons_up, evalPathStackFrom_nil]
      have hrev_len : ((P.1.children u).map Fin.val).reverse.length = k := by simp [hlen_ch]
      rw [List.take_left' hrev_len, List.drop_left' hrev_len, List.reverse_reverse]
      have hu_lt_n : post.length - 1 + 1 + pathEndY ds_ch < n + 1 := by omega
      have hu_eq : u = ⟨post.length - 1 + 1 + pathEndY ds_ch, hu_lt_n⟩ := Fin.ext hu_val'
      have hct : (P.1.children u).map Fin.val =
          childTupleAt P.1 (post.length - 1 + 1 + pathEndY ds_ch) := by
        simp only [childTupleAt, hu_lt_n, ↓reduceDIte, ← hu_eq]
      rw [hct, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      exact Prod.ext (by simp [hu_val']; omega) rfl

private theorem emitSpec_of_postorderTree {k n : ℕ} (hk : 2 ≤ k) (P : PostorderRelaxedTree k n) :
    ∀ (u : Fin (n + 1)) (pre post : List (Fin (n + 1))),
      (∀ x ∈ post, x ∈ pre) → (∀ a ∈ pre, a ∉ post → u < a) →
      (P.1.dfsPrePost u (pre, post)).2 <+: List.finRange (n + 1) → EmitSpec P.1 u pre post := by
  intro u; refine P.1.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ pre post : List (Fin (n + 1)),
      (∀ x ∈ post, x ∈ pre) → (∀ a ∈ pre, a ∉ post → u < a) →
      (P.1.dfsPrePost u (pre, post)).2 <+: List.finRange (n + 1) →
      EmitSpec P.1 u pre post) u fun u ih pre post hsub hanc hpref ↦ ?_
  by_cases hu : u ∈ pre
  · have hu_post : u ∈ post := Classical.byContradiction fun hnp ↦ lt_irrefl u (hanc u hu hnp)
    have hne : post ≠ [] := List.ne_nil_of_mem hu_post
    rw [P.1.dfsPrePost_of_mem (st := (pre, post)) hu] at hpref
    have hu_lt : u.1 < post.length := val_lt_length_of_prefix_finRange hpref hu_post
    refine ⟨by rw [dfsEmit_of_mem P.1 hu, P.1.dfsPrePost_of_mem (st := (pre, post)) hu],
      fun x hx ↦ by
        rw [dfsEmit_of_mem P.1 hu]; rw [P.1.dfsPrePost_of_mem (st := (pre, post)) hu] at hx
        exact hsub x hx,
      fun a ha hna ↦ by
        rw [dfsEmit_of_mem P.1 hu] at ha
        rw [P.1.dfsPrePost_of_mem (st := (pre, post)) hu] at hna; exact ⟨ha, hna⟩,
      fun hnil ↦ absurd hnil hne, fun _ ↦ ?_⟩
    have hy : post.length - 1 + 1 = post.length :=
      Nat.sub_add_cancel (List.length_pos_iff.mpr hne)
    simp [dfsEmit_of_mem P.1 hu, P.1.dfsPrePost_of_mem (st := (pre, post)) hu, hy, hu_lt]
  · by_cases hu0 : u = 0
    · subst hu0
      have hpost_nil : post = [] := Classical.byContradiction fun hne ↦ by
        obtain ⟨dq, hdq⟩ := dfsPrePost_snd_append P.1 0 pre post
        exact hu (hsub 0 (zero_mem_of_prefix_finRange
          (List.IsPrefix.trans ⟨dq, hdq.symm⟩ hpref) hne))
      subst hpost_nil
      have hch0 : P.1.children 0 = [] := by rw [← P.sink_eq, P.1.children_sink]
      have hpp0 : P.1.dfsPrePost 0 (pre, []) = (pre ++ [0], [0]) := by
        rw [P.1.dfsPrePost_of_not_mem (st := (pre, [])) hu, hch0]; simp
      refine ⟨by rw [dfsEmit_zero_of_not_mem P.1 hu, hpp0],
        fun x hx ↦ by
          rw [hpp0] at hx; rw [dfsEmit_zero_of_not_mem P.1 hu]
          rw [List.mem_singleton] at hx; subst hx; simp,
        fun a ha hna ↦ by
          rw [dfsEmit_zero_of_not_mem P.1 hu] at ha; rw [hpp0] at hna
          rcases List.mem_append.mp ha with hap | ha0
          · exact ⟨hap, fun h ↦ nomatch h⟩
          · exact absurd ha0 hna,
        fun _ ↦ by simp [dfsEmit_zero_of_not_mem P.1 hu, hpp0, evalPathStack_def],
        fun hne ↦ absurd rfl hne⟩
    · by_cases hpost : post = []
      · subst hpost
        exact emitSpec_internal_nil P hu hu0 ih (fun a ha ↦ hanc a ha (fun h ↦ nomatch h)) hpref
      · exact emitSpec_internal_nonempty hk P hu hu0 hpost ih hsub hanc hpref

private noncomputable def pathOfPostorderTree {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (P : PostorderRelaxedTree k n) : HorizDecoratedPathAt k ((k - 1) * n) n := by
  have hpost_eq : (P.1.dfsPrePost P.1.source ([], [])).2 = List.finRange (n + 1) := by
    rw [← P.1.postorderList_eq_dfsPrePost, postorderTree_postorderList P]
  have hspec := emitSpec_of_postorderTree hk P P.1.source [] []
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (hpost_eq ▸ List.prefix_refl _)
  obtain ⟨_, _, hy, hx, hdec, _⟩ := hspec.case_nil rfl
  have hlen : (P.1.dfsPrePost P.1.source ([], [])).2.length - 1 = n := by
    rw [hpost_eq, List.length_finRange]; omega
  exact ⟨⟨(dfsEmit P.1 P.1.source []).2, hdec⟩,
    by rw [HorizDecoratedPath.endX_def, hx, hlen], by rw [HorizDecoratedPath.endY_def, hy, hlen]⟩
private theorem evalPathStack_pathOfPostorderTree {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (P : PostorderRelaxedTree k n) :
    (evalPathStack k (pathOfPostorderTree hk P).steps).2 =
      (List.finRange n).map fun i ↦ (P.1.children i.succ).map Fin.val := by
  have hpost_eq : (P.1.dfsPrePost P.1.source ([], [])).2 = List.finRange (n + 1) := by
    rw [← P.1.postorderList_eq_dfsPrePost, postorderTree_postorderList P]
  have hspec := emitSpec_of_postorderTree hk P P.1.source [] []
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (hpost_eq ▸ List.prefix_refl _)
  obtain ⟨_, _, _, _, _, hev⟩ := hspec.case_nil rfl
  have hlen : (P.1.dfsPrePost P.1.source ([], [])).2.length - 1 = n := by
    rw [hpost_eq, List.length_finRange]; omega
  have hev2 := congrArg Prod.snd hev
  change (evalPathStack k (dfsEmit P.1 P.1.source []).2).2 = _ at hev2 ⊢
  rw [hev2, hlen, map_range_childTupleAt_eq]

/-! ### Inverse Map: Horizontally $k$-Decorated Path to Canonical Postorder Tree -/

private theorem evalPathStackFrom_emitted_spec {k : ℕ} (hk : 2 ≤ k) :
    ∀ (s : List PathStep) (x y : ℕ) (stk : List ℕ) (em : List (List ℕ)),
      (k - 1) * y ≤ x → stk.length + (k - 1) * y = 1 + x →
      (∀ w ∈ stk, w ≤ y) → em.length = y →
      (∀ idx (h : idx < em.length), (em[idx]'h).length = k ∧ ∀ w ∈ em[idx]'h, w < idx + 1) →
      (∀ m ≤ y, m ∈ stk ∨ ∃ tup ∈ em, m ∈ tup) →
      IsHorizDecoratedFrom k x y s →
      let res := evalPathStackFrom k y stk em s
      res.2.length = y + pathEndY s ∧
        (∀ idx (h : idx < res.2.length),
          (res.2[idx]'h).length = k ∧ ∀ w ∈ res.2[idx]'h, w < idx + 1) ∧
        (∀ m ≤ y + pathEndY s, m ∈ res.1 ∨ ∃ tup ∈ res.2, m ∈ tup) := by
  intro s; induction s with
  | nil =>
    intro x y stk em _ _ _ hem_len hem_lt hcov _
    dsimp only; rw [evalPathStackFrom_nil, pathEndY_nil, Nat.add_zero]
    exact ⟨hem_len, hem_lt, hcov⟩
  | cons step s ih =>
    intro x y stk em hdiag hlen hstk_le hem_len hem_lt hcov hs; cases step with
    | horiz c =>
      have hc : c ≤ y := by have := hs.1; omega
      have hstk' : ∀ w ∈ c :: stk, w ≤ y := fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hc) (hstk_le w)
      have hcov' : ∀ m ≤ y, m ∈ c :: stk ∨ ∃ tup ∈ em, m ∈ tup := fun m hm ↦
        (hcov m hm).elim (fun h ↦ Or.inl (List.mem_cons_of_mem _ h)) Or.inr
      exact ih (x + 1) y (c :: stk) em (by omega) (by simp; omega) hstk' hem_len hem_lt hcov' hs.2
    | up =>
      have hup : (k - 1) * (y + 1) ≤ x := hs.1
      have hmul : (k - 1) * (y + 1) = (k - 1) * y + (k - 1) := by ring
      have hk_le : k ≤ stk.length := by omega
      have htake_len : (stk.take k).reverse.length = k := by
        rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
      have hlen' : ((y + 1) :: stk.drop k).length + (k - 1) * (y + 1) = 1 + x := by
        rw [List.length_cons, List.length_drop]; omega
      have hstk' : ∀ w ∈ (y + 1) :: stk.drop k, w ≤ y + 1 := fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ le_rfl) fun hw' ↦
          (hstk_le w (List.mem_of_mem_drop hw')).trans (Nat.le_succ y)
      let em' := em ++ [(stk.take k).reverse]
      have hem_len' : em'.length = y + 1 := by simp [em', hem_len]
      have hem_lt' : ∀ idx (h : idx < em'.length),
          (em'[idx]'h).length = k ∧ ∀ w ∈ em'[idx]'h, w < idx + 1 := by
        intro idx hidx; by_cases hlt : idx < em.length
        · rw [List.getElem_append_left hlt]; exact hem_lt idx hlt
        · have heq : idx = em.length := by simp [em'] at hidx; omega
          subst heq
          simp only [em', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          exact ⟨htake_len, fun w hw ↦ by
            have := hstk_le w (List.mem_of_mem_take (List.mem_reverse.mp hw)); omega⟩
      have hcov' : ∀ m ≤ y + 1, m ∈ (y + 1) :: stk.drop k ∨ ∃ tup ∈ em', m ∈ tup := by
        intro m hm; by_cases hmy : m = y + 1
        · subst hmy; exact Or.inl List.mem_cons_self
        · rcases hcov m (by omega) with hm_stk | ⟨tup, htup, hmt⟩
          · rw [← List.take_append_drop k stk, List.mem_append] at hm_stk
            exact hm_stk.elim
              (fun htake ↦ Or.inr ⟨(stk.take k).reverse, by simp [em'], List.mem_reverse.mpr htake⟩)
              fun hdrop ↦ Or.inl (List.mem_cons_of_mem _ hdrop)
          · exact Or.inr ⟨tup, List.mem_append_left _ htup, hmt⟩
      have hres := ih x (y + 1) ((y + 1) :: stk.drop k) em' hup hlen' hstk' hem_len'
        hem_lt' hcov' hs.2
      dsimp only at hres ⊢
      have hy_comm : y + (pathEndY s + 1) = y + 1 + pathEndY s := by omega
      rw [evalPathStackFrom_cons_up, pathEndY_cons_up, hy_comm]; exact hres

private theorem diag_emitted_spec {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) :
    (evalPathStack k p.steps).2.length = n ∧
      (∀ idx (h : idx < (evalPathStack k p.steps).2.length),
        ((evalPathStack k p.steps).2[idx]'h).length = k ∧
          ∀ w ∈ (evalPathStack k p.steps).2[idx]'h, w < idx + 1) ∧
      (∀ m < n, ∃ idx : Fin n, m ∈ (evalPathStack k p.steps).2[idx.1]'(by
        rw [(evalPathStack_at_diag hk p).2]; exact idx.2)) := by
  obtain ⟨hstk, hem_len⟩ := evalPathStack_at_diag hk p
  obtain ⟨_, hem_lt, hcov⟩ := evalPathStackFrom_emitted_spec hk p.steps 0 0 [0] []
    (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) rfl
    (fun _ h ↦ nomatch h) (fun m hm ↦ Or.inl (by rw [Nat.le_zero.mp hm]; exact List.mem_cons_self))
    p.decorated
  have hy : pathEndY p.steps = n := p.endY_eq
  refine ⟨hem_len, hem_lt, fun m hm ↦ ?_⟩
  have hcov_m : m ∈ (evalPathStack k p.steps).1 ∨ ∃ tup ∈ (evalPathStack k p.steps).2, m ∈ tup := by
    rw [Nat.zero_add, hy] at hcov; exact hcov m hm.le
  rcases hcov_m with hm_stk | ⟨tup, htup, hmt⟩
  · rw [hstk, List.mem_singleton] at hm_stk; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp htup; exact ⟨⟨idx, by omega⟩, hmt⟩

private def childrenOfPath {k n : ℕ} (_hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) (v : Fin (n + 1)) : List (Fin (n + 1)) :=
  if v.1 = 0 then []
  else
    let idx := v.1 - 1
    let em := (evalPathStack k p.steps).2
    if hidx : idx < em.length then
      (em[idx]'hidx).map fun w ↦ if hw : w < n + 1 then ⟨w, hw⟩ else 0
    else []
private theorem childrenOfPath_zero {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) : childrenOfPath hk p 0 = [] := rfl
private theorem childrenOfPath_succ_map_val {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) (i : Fin n) :
    (childrenOfPath hk p i.succ).map Fin.val =
      (evalPathStack k p.steps).2[i.1]'(by rw [(evalPathStack_at_diag hk p).2]; exact i.2) := by
  obtain ⟨hem_len, hem_lt, _⟩ := diag_emitted_spec hk p
  have hidx : i.1 < (evalPathStack k p.steps).2.length := by rw [hem_len]; exact i.2
  simp only [childrenOfPath, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    hidx, ↓reduceDIte, List.map_map]
  refine List.ext_getElem (by simp) fun j _ hj₂ ↦ ?_
  simp only [List.getElem_map, Function.comp_apply]
  have hw_lt : ((evalPathStack k p.steps).2[i.1]'hidx)[j]'hj₂ < i.1 + 1 :=
    (hem_lt i.1 hidx).2 _ (List.getElem_mem hj₂)
  have hwn : ((evalPathStack k p.steps).2[i.1]'hidx)[j]'hj₂ < n + 1 := by omega
  simp [hwn]
private theorem childrenOfPath_lt {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) {u w : Fin (n + 1)}
    (hw : w ∈ childrenOfPath hk p u) : w < u := by
  cases u using Fin.cases with
  | zero => simp [childrenOfPath_zero] at hw
  | succ i =>
    have hm : w.1 ∈ (childrenOfPath hk p i.succ).map Fin.val := List.mem_map_of_mem hw
    rw [childrenOfPath_succ_map_val hk p i] at hm
    obtain ⟨hem_len, hem_lt, _⟩ := diag_emitted_spec hk p
    exact Fin.lt_def.mpr ((hem_lt i.1 (by rw [hem_len]; exact i.2)).2 w.1 hm)
private def treeOfPath {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) : RelaxedTree k (Fin (n + 1)) where
  children := childrenOfPath hk p
  acyclic := (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl _).mpr fun x htr ↦ by
    have hlt : ∀ {a b : Fin (n + 1)},
        Relation.TransGen (fun u v ↦ v ∈ childrenOfPath hk p u) a b → b < a := by
      intro a b h; induction h with
      | single hm => exact childrenOfPath_lt hk p hm
      | tail _ hm ih => exact lt_trans (childrenOfPath_lt hk p hm) ih
    exact lt_irrefl x (hlt htr)
  source := Fin.last n
  eq_source_iff v := by
    refine ⟨fun hv u hm ↦ ?_, fun hall ↦ ?_⟩
    · subst hv; have hlt := childrenOfPath_lt hk p hm; simp [Fin.lt_def] at hlt; omega
    · by_contra hne
      have hv_lt : v.1 < n := by
        have := v.2; have hv_ne : v.1 ≠ n := fun h ↦ hne (Fin.ext h); omega
      obtain ⟨idx, hmem⟩ := (diag_emitted_spec hk p).2.2 v.1 hv_lt
      rw [← childrenOfPath_succ_map_val hk p idx, List.mem_map] at hmem
      obtain ⟨w, hw_in, hw_val⟩ := hmem; exact hall idx.succ (Fin.ext hw_val ▸ hw_in)
  sink := 0
  eq_sink_iff v := by
    cases v using Fin.cases with
    | zero => simp [childrenOfPath_zero]
    | succ i =>
      simp only [Fin.succ_ne_zero, false_iff]; intro hnil
      have hlen := congrArg List.length (childrenOfPath_succ_map_val hk p i)
      obtain ⟨hem_len, hem_lt, _⟩ := diag_emitted_spec hk p
      rw [hnil, List.map_nil, List.length_nil, (hem_lt i.1 (by rw [hem_len]; exact i.2)).1] at hlen
      omega
  length_children_of_ne_sink v hv := by
    cases v using Fin.cases with
    | zero => exact absurd rfl hv
    | succ i =>
      have hlen := congrArg List.length (childrenOfPath_succ_map_val hk p i)
      obtain ⟨hem_len, hem_lt, _⟩ := diag_emitted_spec hk p
      rw [List.length_map, (hem_lt i.1 (by rw [hem_len]; exact i.2)).1] at hlen; exact hlen

/-! ### Postfix Spine Syntax Trees and Canonical Postorder Verification -/

private inductive SpineEntry (n : ℕ) : Type
  | ptr (c : Fin (n + 1)) : SpineEntry n
  | zero : SpineEntry n
  | node (u : Fin (n + 1)) (kids : List (SpineEntry n)) : SpineEntry n
private def SpineEntry.root {n : ℕ} : SpineEntry n → Fin (n + 1)
  | .ptr c => c | .zero => 0 | .node u _ => u
mutual
private def spineDepth {n : ℕ} : SpineEntry n → ℕ
  | .ptr _ => 0 | .zero => 0 | .node _ kids => 1 + spineListDepth kids
private def spineListDepth {n : ℕ} : List (SpineEntry n) → ℕ
  | [] => 0 | x :: xs => max (spineDepth x) (spineListDepth xs)
end
private theorem spineDepth_lt_of_mem {n : ℕ} {u : Fin (n + 1)} {kids : List (SpineEntry n)}
    {x : SpineEntry n} (hx : x ∈ kids) : spineDepth x < spineDepth (.node u kids) := by
  suffices hle : ∀ l : List (SpineEntry n), x ∈ l → spineDepth x ≤ spineListDepth l by
    have := hle kids hx; rw [spineDepth]; omega
  intro l; induction l with
  | nil => intro h; nomatch h
  | cons z zs ih =>
    intro h; rw [spineListDepth]
    exact (List.mem_cons.mp h).elim (fun hr ↦ hr ▸ Nat.le_max_left _ _) fun hzs ↦
      (ih hzs).trans (Nat.le_max_right _ _)
mutual
private def spinePostList {n : ℕ} : SpineEntry n → List (Fin (n + 1))
  | .ptr _ => [] | .zero => [0] | .node u kids => spinePostListAux kids ++ [u]
private def spinePostListAux {n : ℕ} : List (SpineEntry n) → List (Fin (n + 1))
  | [] => [] | x :: xs => spinePostList x ++ spinePostListAux xs
end
private theorem spinePostListAux_append {n : ℕ} (a b : List (SpineEntry n)) :
    spinePostListAux (a ++ b) = spinePostListAux a ++ spinePostListAux b := by
  induction a with | nil => rfl | cons x xs ih => simp [spinePostListAux, ih, List.append_assoc]
mutual
private def spineValid {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) :
    SpineEntry n → List (Fin (n + 1)) → Prop
  | .ptr c, prev => c ∈ prev
  | .zero, prev => prev = []
  | .node u kids, prev => kids.map SpineEntry.root = R.children u ∧ spineValidList R kids prev
private def spineValidList {k n : ℕ} (R : RelaxedTree k (Fin (n + 1))) :
    List (SpineEntry n) → List (Fin (n + 1)) → Prop
  | [], _ => True
  | x :: xs, prev => spineValid R x prev ∧ spineValidList R xs (prev ++ spinePostList x)
end
private theorem spineValidList_append {k n : ℕ} (R : RelaxedTree k (Fin (n + 1)))
    (a b : List (SpineEntry n)) (prev : List (Fin (n + 1))) :
    spineValidList R (a ++ b) prev ↔
      spineValidList R a prev ∧ spineValidList R b (prev ++ spinePostListAux a) := by
  induction a generalizing prev with
  | nil => simp [spineValidList, spinePostListAux]
  | cons x xs ih =>
    simp only [List.cons_append, spineValidList, spinePostListAux,
      ih (prev ++ spinePostList x), ← List.append_assoc, and_assoc]
private def evalSpineStackFrom (k n y : ℕ) (stk : List (SpineEntry n)) :
    List PathStep → List (SpineEntry n)
  | [] => stk
  | .horiz c :: rest =>
      let cFin : Fin (n + 1) := if h : c < n + 1 then ⟨c, h⟩ else 0
      evalSpineStackFrom k n y (.ptr cFin :: stk) rest
  | .up :: rest =>
      let uFin : Fin (n + 1) := if h : y + 1 < n + 1 then ⟨y + 1, h⟩ else 0
      evalSpineStackFrom k n (y + 1) (.node uFin (stk.take k).reverse :: stk.drop k) rest
private theorem finRange_take_succ {n y : ℕ} (hy : y + 1 < n + 1) :
    (List.finRange (n + 1)).take (y + 2) =
      (List.finRange (n + 1)).take (y + 1) ++ [⟨y + 1, hy⟩] := by
  rw [show y + 2 = (y + 1) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hy), List.getElem_finRange]
  rfl
private theorem evalPathStackFrom_emitted_prefix (k y : ℕ) (stk : List ℕ) (em : List (List ℕ))
    (s : List PathStep) : em <+: (evalPathStackFrom k y stk em s).2 := by
  induction s generalizing y stk em with
  | nil => exact List.prefix_refl _
  | cons step s ih =>
    cases step with
    | horiz c => exact ih y (c :: stk) em
    | up => exact (List.prefix_append em _).trans (ih (y + 1) _ _)
private theorem evalSpineStackFrom_inv {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) :
    ∀ (s : List PathStep) (x y : ℕ) (stk : List (SpineEntry n)) (em : List (List ℕ)),
      y + pathEndY s = n → (k - 1) * y ≤ x → stk.length + (k - 1) * y = 1 + x → em.length = y →
      IsHorizDecoratedFrom k x y s →
      (evalPathStackFrom k y (stk.map fun e ↦ e.root.1) em s).2 = (evalPathStack k p.steps).2 →
      spinePostListAux stk.reverse = (List.finRange (n + 1)).take (y + 1) →
      spineValidList (treeOfPath hk p) stk.reverse [] →
      let stk' := evalSpineStackFrom k n y stk s
      stk'.map (fun e ↦ e.root.1) = (evalPathStackFrom k y (stk.map fun e ↦ e.root.1) em s).1 ∧
        spinePostListAux stk'.reverse = (List.finRange (n + 1)).take (n + 1) ∧
        spineValidList (treeOfPath hk p) stk'.reverse [] := by
  intro s; induction s with
  | nil =>
    intro x y stk em hy _ _ _ _ _ hpost hval
    rw [pathEndY_nil, Nat.add_zero] at hy; subst hy; exact ⟨rfl, hpost, hval⟩
  | cons step s ih =>
    intro x y stk em hy hdiag hlen hem_len hs hemit hpost hval; cases step with
    | horiz c =>
      have hc_lt : c < y + 1 := hs.1
      have hc_n : c < n + 1 := by omega
      let cFin : Fin (n + 1) := ⟨c, hc_n⟩
      have hc_def : (if h : c < n + 1 then (⟨c, h⟩ : Fin (n + 1)) else 0) = cFin := by
        simp [cFin, hc_n]
      have hc_mem : cFin ∈ (List.finRange (n + 1)).take (y + 1) := by
        have hget : ((List.finRange (n + 1)).take (y + 1))[c]'(by simp; omega) = cFin := by
          simp [cFin]
        exact hget ▸ List.getElem_mem (by simp; omega)
      have hpost' : spinePostListAux (SpineEntry.ptr cFin :: stk).reverse =
          (List.finRange (n + 1)).take (y + 1) := by
        rw [List.reverse_cons, spinePostListAux_append, hpost]
        simp [spinePostListAux, spinePostList]
      have hval' : spineValidList (treeOfPath hk p) (SpineEntry.ptr cFin :: stk).reverse [] := by
        rw [List.reverse_cons, spineValidList_append, List.nil_append, hpost]
        exact ⟨hval, hc_mem, trivial⟩
      simp only [evalSpineStackFrom, hc_def, evalPathStackFrom_cons_horiz]
      exact ih (x + 1) y (.ptr cFin :: stk) em hy (by omega) (by simp; omega) hem_len hs.2
        (by simpa [SpineEntry.root] using hemit) hpost' hval'
    | up =>
      rw [pathEndY_cons_up] at hy
      have hy_lt : y + 1 < n + 1 := by omega
      have hy_em_lt : y < (evalPathStack k p.steps).2.length := by
        rw [(evalPathStack_at_diag hk p).2]; omega
      let uFin : Fin (n + 1) := ⟨y + 1, hy_lt⟩
      have hu_def : (if h : y + 1 < n + 1 then (⟨y + 1, h⟩ : Fin (n + 1)) else 0) = uFin := by
        simp [uFin, hy_lt]
      have hup : (k - 1) * (y + 1) ≤ x := hs.1
      let kids := (stk.take k).reverse
      let rest := stk.drop k
      have hrev_split : stk.reverse = rest.reverse ++ kids := by
        conv_lhs => rw [← List.take_append_drop k stk, List.reverse_append]
      have hlen' : (SpineEntry.node uFin kids :: rest).length + (k - 1) * (y + 1) = 1 + x := by
        have : (k - 1) * (y + 1) = (k - 1) * y + (k - 1) := by ring
        simp only [List.length_cons, rest, List.length_drop]; omega
      let numStk := stk.map fun e ↦ e.root.1
      let em' := em ++ [(numStk.take k).reverse]
      have hpref_em : em' <+: (evalPathStack k p.steps).2 := by
        rw [evalPathStackFrom_cons_up] at hemit
        exact hemit ▸ evalPathStackFrom_emitted_prefix k (y + 1) ((y + 1) :: numStk.drop k) em' s
      have hemit_y : (evalPathStack k p.steps).2[y]'hy_em_lt = (numStk.take k).reverse := by
        obtain ⟨t, ht⟩ := hpref_em
        have hget : (em' ++ t)[y]'(by simp [em', hem_len]) =
            (evalPathStack k p.steps).2[y]'hy_em_lt := by simp [ht]
        rw [List.getElem_append_left (by simp [em', hem_len])] at hget
        have hget' : em'[em.length]'(by simp [em']) =
            (evalPathStack k p.steps).2[y]'hy_em_lt := by simpa [hem_len] using hget
        simp only [em', List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton] at hget'
        exact hget'.symm
      have hkids_eq : kids.map SpineEntry.root = (treeOfPath hk p).children uFin := by
        apply List.map_injective_iff.mpr Fin.val_injective
        have h1 : (kids.map SpineEntry.root).map Fin.val = (numStk.take k).reverse := by
          simp [kids, numStk, List.map_reverse, List.map_take, List.map_map, Function.comp_def]
        have hu_succ : uFin = (⟨y, by omega⟩ : Fin n).succ := Fin.ext rfl
        have h2 : ((treeOfPath hk p).children uFin).map Fin.val =
            (evalPathStack k p.steps).2[y]'hy_em_lt := by
          rw [hu_succ]; exact childrenOfPath_succ_map_val hk p ⟨y, by omega⟩
        rw [h1, h2, hemit_y]
      have hpost' : spinePostListAux (SpineEntry.node uFin kids :: rest).reverse =
          (List.finRange (n + 1)).take (y + 2) := by
        have haux1 : spinePostListAux [SpineEntry.node uFin kids] =
            spinePostListAux kids ++ [uFin] := by simp [spinePostListAux, spinePostList]
        rw [List.reverse_cons, spinePostListAux_append, haux1, ← List.append_assoc,
          ← spinePostListAux_append, ← hrev_split, hpost]
        exact (finRange_take_succ hy_lt).symm
      have hval_split := (spineValidList_append (treeOfPath hk p) rest.reverse kids []).mp
        (hrev_split ▸ hval)
      rw [List.nil_append] at hval_split
      have hval' : spineValidList (treeOfPath hk p)
          (SpineEntry.node uFin kids :: rest).reverse [] := by
        rw [List.reverse_cons, spineValidList_append, List.nil_append]
        exact ⟨hval_split.1, ⟨hkids_eq, hval_split.2⟩, trivial⟩
      have hmap_stk' : (SpineEntry.node uFin kids :: rest).map (fun e ↦ e.root.1) =
          (y + 1) :: numStk.drop k := by
        simp [SpineEntry.root, uFin, rest, numStk, List.map_drop]
      simp only [evalSpineStackFrom, hu_def, evalPathStackFrom_cons_up]; rw [← hmap_stk']
      exact ih x (y + 1) (SpineEntry.node uFin kids :: rest) em' (by omega) hup hlen'
        (by simp [em', hem_len]) hs.2
        (by rw [hmap_stk']; simpa [numStk, em'] using hemit) hpost' hval'

private theorem nodup_subslice {α : Type*} {a b c : List α} (h : (a ++ b ++ c).Nodup) :
    (a ++ b).Nodup := by
  rw [List.append_assoc, List.nodup_append] at h
  rw [List.nodup_append]; exact ⟨h.1, h.2.1.of_append_left, fun x hx y hy ↦
    h.2.2 x hx y (List.mem_append_left _ hy)⟩

private theorem spineEntry_dfsPrePost {k n : ℕ} (R : RelaxedTree k (Fin (n + 1)))
    (hch0 : R.children 0 = []) (hlt : ∀ a b : Fin (n + 1), b ∈ R.children a → b < a) :
    ∀ (d : ℕ) (e : SpineEntry n), spineDepth e = d →
      ∀ (pre prev : List (Fin (n + 1))),
        spineValid R e prev → (prev ++ spinePostList e).Nodup →
        (∀ x ∈ prev, x ∈ pre) → (∀ a ∈ pre, a ∉ prev → e.root < a) →
        let out := R.dfsPrePost e.root (pre, prev)
        out.2 = prev ++ spinePostList e ∧
          (∀ x ∈ prev ++ spinePostList e, x ∈ out.1) ∧
          (∀ a ∈ out.1, a ∉ prev ++ spinePostList e → a ∈ pre ∧ a ∉ prev) := by
  intro d; refine Nat.strong_induction_on d fun d ih e hd pre prev hval hnod hsub hanc ↦ ?_
  cases e with
  | ptr c =>
    have hc_pre : c ∈ pre := hsub c hval
    dsimp only [SpineEntry.root, spinePostList]
    rw [R.dfsPrePost_of_mem (st := (pre, prev)) hc_pre, List.append_nil]
    exact ⟨rfl, hsub, fun a ha hna ↦ ⟨ha, hna⟩⟩
  | zero =>
    change prev = [] at hval; subst hval
    dsimp only [SpineEntry.root, spinePostList] at hanc ⊢
    have h0_not_pre : (0 : Fin (n + 1)) ∉ pre := fun h0 ↦
      lt_irrefl 0 (hanc 0 h0 (fun h ↦ nomatch h))
    have hpp0 : R.dfsPrePost 0 (pre, []) = (pre ++ [0], [0]) := by
      rw [R.dfsPrePost_of_not_mem (st := (pre, [])) h0_not_pre, hch0]; simp
    rw [hpp0, List.nil_append]
    refine ⟨rfl, fun x hx ↦ ?_, fun a ha hna ↦ ?_⟩
    · rw [List.mem_singleton] at hx; subst hx; simp
    · rcases List.mem_append.mp ha with hap | ha0
      · exact ⟨hap, fun h ↦ nomatch h⟩
      · exact absurd ha0 hna
  | node u kids =>
    obtain ⟨hkids_map, hkids_val⟩ := hval
    dsimp only [SpineEntry.root] at hanc ⊢
    have hu_not_prev : u ∉ prev := fun hup ↦ by
      rw [spinePostList, ← List.append_assoc, List.nodup_append] at hnod
      exact hnod.2.2 u (List.mem_append_left _ hup) u List.mem_cons_self rfl
    have hu_not_pre : u ∉ pre := fun hup ↦ lt_irrefl u (hanc u hup hu_not_prev)
    have hanc_kids : ∀ a ∈ pre ++ [u], a ∉ prev → ∀ z ∈ kids, z.root < a := fun a ha hna z hz ↦ by
      have hzu : z.root < u := hlt u z.root (hkids_map ▸ List.mem_map_of_mem hz)
      rcases List.mem_append.mp ha with hap | hau
      · exact lt_trans hzu (hanc a hap hna)
      · rw [List.mem_singleton] at hau; subst hau; exact hzu
    suffices hfold : ∀ (ks : List (SpineEntry n)) (hks_ih : ∀ z ∈ ks, spineDepth z < d)
        (p q tail : List (Fin (n + 1))),
        spineValidList R ks q → (q ++ spinePostListAux ks ++ tail).Nodup →
        (∀ x ∈ q, x ∈ p) → (∀ a ∈ p, a ∉ q → ∀ z ∈ ks, z.root < a) →
        let r := (ks.map SpineEntry.root).foldl (fun cur w ↦ R.dfsPrePost w cur) (p, q)
        r.2 = q ++ spinePostListAux ks ∧
          (∀ x ∈ q ++ spinePostListAux ks, x ∈ r.1) ∧
          (∀ a ∈ r.1, a ∉ q ++ spinePostListAux ks → a ∈ p ∧ a ∉ q) by
      have hnod_kids : (prev ++ spinePostListAux kids ++ [u]).Nodup := by
        simpa [spinePostList, List.append_assoc] using hnod
      obtain ⟨hr_post, hr_sub, hr_anc⟩ := hfold kids
        (fun z hz ↦ hd ▸ spineDepth_lt_of_mem hz) (pre ++ [u]) prev [u] hkids_val hnod_kids
        (fun x hx ↦ List.mem_append_left _ (hsub x hx)) hanc_kids
      rw [hkids_map] at hr_post hr_sub hr_anc
      have hu_in_r : u ∈ ((R.children u).foldl (fun cur w ↦ R.dfsPrePost w cur)
          (pre ++ [u], prev)).1 :=
        foldl_dfsPrePost_fst_sub R (R.children u) (pre ++ [u], prev) (by simp)
      rw [R.dfsPrePost_of_not_mem (st := (pre, prev)) hu_not_pre]; dsimp only
      rw [spinePostList, hr_post, ← List.append_assoc]
      refine ⟨rfl, fun x hx ↦ ?_, fun a ha hna ↦ ?_⟩
      · rcases List.mem_append.mp hx with hxk | hxu
        · exact hr_sub x hxk
        · rw [List.mem_singleton] at hxu; subst hxu; exact hu_in_r
      · have ha_nk : a ∉ prev ++ spinePostListAux kids :=
          fun hk_in ↦ hna (List.mem_append_left _ hk_in)
        have ha_nu : a ≠ u := fun heq ↦ hna (heq ▸ List.mem_append_right _ List.mem_cons_self)
        obtain ⟨ha₀, hna₀⟩ := hr_anc a ha ha_nk
        rcases List.mem_append.mp ha₀ with hap | hau
        · exact ⟨hap, hna₀⟩
        · rw [List.mem_singleton] at hau; exact absurd hau ha_nu
    intro ks; induction ks with
    | nil =>
      intro _ p q _ _ _ hqp _
      exact ⟨by simp [spinePostListAux], by simpa [spinePostListAux] using hqp,
        fun a ha hna ↦ ⟨ha, by simpa [spinePostListAux] using hna⟩⟩
    | cons z zs ihks =>
      intro hks_ih p q tail ⟨hz_val, hzs_val⟩ hnod_all hqp hanc_z
      have hnod_z : (q ++ spinePostList z).Nodup := nodup_subslice
        (by simpa [spinePostListAux, List.append_assoc] using hnod_all)
      obtain ⟨hz_post, hz_sub, hz_anc⟩ := ih (spineDepth z) (hks_ih z List.mem_cons_self) z rfl p q
        hz_val hnod_z hqp (fun a ha hna ↦ hanc_z a ha hna z List.mem_cons_self)
      let p₁ := (R.dfsPrePost z.root (p, q)).1
      let q₁ := (R.dfsPrePost z.root (p, q)).2
      have hq₁ : q₁ = q ++ spinePostList z := hz_post
      have hnod_zs : (q₁ ++ spinePostListAux zs ++ tail).Nodup := by
        rw [hq₁]; simpa [spinePostListAux, List.append_assoc] using hnod_all
      have hanc_zs : ∀ a ∈ p₁, a ∉ q₁ → ∀ w ∈ zs, w.root < a := fun a ha hna w hw ↦ by
        obtain ⟨ha₀, hna₀⟩ := hz_anc a ha (hq₁ ▸ hna)
        exact hanc_z a ha₀ hna₀ w (List.mem_cons_of_mem _ hw)
      have hzs_val' : spineValidList R zs q₁ := by rwa [hq₁]
      have hz_sub' : ∀ x ∈ q₁, x ∈ p₁ := by rw [hq₁]; exact hz_sub
      obtain ⟨hzs_post, hzs_sub, hzs_anc⟩ := ihks
        (fun w hw ↦ hks_ih w (List.mem_cons_of_mem _ hw)) p₁ q₁ tail
        hzs_val' hnod_zs hz_sub' hanc_zs
      simp only [List.map_cons, List.foldl_cons, spinePostListAux]
      rw [show R.dfsPrePost z.root (p, q) = (p₁, q₁) from rfl]
      refine ⟨by rw [hzs_post, hq₁, List.append_assoc], fun x hx ↦ ?_, fun a ha hna ↦ ?_⟩
      · rw [← List.append_assoc, ← hq₁] at hx; exact hzs_sub x hx
      · rw [← List.append_assoc, ← hq₁] at hna
        obtain ⟨ha₁, hna₁⟩ := hzs_anc a ha hna; exact hz_anc a ha₁ (hq₁ ▸ hna₁)

private theorem treeOfPath_postorderList {k n : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) :
    (treeOfPath hk p).postorderList = List.finRange (n + 1) := by
  have hy : 0 + pathEndY p.steps = n := by rw [Nat.zero_add]; exact p.endY_eq
  have htake1 : (List.finRange (n + 1)).take 1 = [0] :=
    List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      have hi0 : i = 0 := by simp only [List.length_take, List.length_finRange] at hi₁; omega
      subst hi0; simp
  obtain ⟨hmap_end, hpost_end, hval_end⟩ := evalSpineStackFrom_inv hk p p.steps 0 0 [.zero] []
    hy (Nat.zero_le 0) (by simp) rfl p.decorated rfl
    (by simp [spinePostListAux, spinePostList, htake1]) ⟨rfl, trivial⟩
  have hstk_diag := (evalPathStack_at_diag hk p).1
  change (evalPathStackFrom k 0 [0] [] p.steps).1 = [n] at hstk_diag
  rw [show ([SpineEntry.zero] : List (SpineEntry n)).map (fun e ↦ e.root.1) = [0] from rfl,
    hstk_diag] at hmap_end
  set stk' := evalSpineStackFrom k n 0 [.zero] p.steps
  cases hstk' : stk' with
  | nil => rw [hstk'] at hmap_end; simp at hmap_end
  | cons top rest =>
    cases rest with
    | cons _ _ => rw [hstk'] at hmap_end; simp at hmap_end
    | nil =>
      rw [hstk', List.map_singleton, List.singleton_inj] at hmap_end
      have hpost_top : spinePostList top = List.finRange (n + 1) := by
        rw [hstk', List.reverse_singleton, List.take_of_length_le (by simp)] at hpost_end
        simpa [spinePostListAux] using hpost_end
      rw [hstk', List.reverse_singleton, spineValidList] at hval_end
      have hsrc : top.root = (treeOfPath hk p).source := Fin.ext hmap_end
      have hres := spineEntry_dfsPrePost (treeOfPath hk p) (childrenOfPath_zero hk p)
        (fun _ _ hm ↦ childrenOfPath_lt hk p hm) (spineDepth top) top rfl [] [] hval_end.1
        (by rw [List.nil_append, hpost_top]; exact List.nodup_finRange (n + 1))
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      rw [(treeOfPath hk p).postorderList_eq_dfsPrePost, ← hsrc, hres.1, List.nil_append,
        hpost_top]

private def postorderTreeOfPath {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (p : HorizDecoratedPathAt k ((k - 1) * n) n) : PostorderRelaxedTree k n :=
  ⟨treeOfPath hk p, (postorderList_eq_finRange_iff (treeOfPath hk p)).mp
    (treeOfPath_postorderList hk p)⟩

/-! ### Bijection and Enumeration for Relaxed $k$-ary Trees -/

/-- Explicit bijection between canonical postorder-labeled relaxed `k`-ary trees on `Fin (n + 1)`
and horizontally `k`-decorated lattice paths ending at `((k - 1) * n, n)` (`2 ≤ k`). -/
noncomputable def postorderRelaxedTreeEquivHorizDecoratedPath {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    PostorderRelaxedTree k n ≃ HorizDecoratedPathAt k ((k - 1) * n) n where
  toFun P := pathOfPostorderTree hk P
  invFun p := postorderTreeOfPath hk p
  left_inv P := by
    apply Subtype.ext; refine RelaxedTree.ext fun v ↦ ?_
    cases v using Fin.cases with
    | zero =>
      change childrenOfPath hk (pathOfPostorderTree hk P) 0 = P.1.children 0
      rw [childrenOfPath_zero, ← P.sink_eq, P.1.children_sink]
    | succ i =>
      apply List.map_injective_iff.mpr Fin.val_injective
      change (childrenOfPath hk (pathOfPostorderTree hk P) i.succ).map Fin.val =
        (P.1.children i.succ).map Fin.val
      rw [childrenOfPath_succ_map_val hk (pathOfPostorderTree hk P) i]
      have hget : ((evalPathStack k (pathOfPostorderTree hk P).steps).2)[i.1]? =
          ((List.finRange n).map fun j ↦ (P.1.children j.succ).map Fin.val)[i.1]? := by
        rw [evalPathStack_pathOfPostorderTree hk P]
      rw [List.getElem?_eq_getElem (by
          rw [(evalPathStack_at_diag hk (pathOfPostorderTree hk P)).2]; exact i.2),
        List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact i.2),
        List.getElem_finRange] at hget
      exact Option.some.inj hget
  right_inv p := by
    apply HorizDecoratedPathAt.ext
    let q := pathOfPostorderTree hk (postorderTreeOfPath hk p)
    have hstk : (evalPathStack k q.steps).1 = (evalPathStack k p.steps).1 := by
      rw [(evalPathStack_at_diag hk q).1, (evalPathStack_at_diag hk p).1]
    have hem : (evalPathStack k q.steps).2 = (evalPathStack k p.steps).2 := by
      rw [evalPathStack_pathOfPostorderTree hk (postorderTreeOfPath hk p)]
      refine List.ext_getElem (by simp [(evalPathStack_at_diag hk p).2]) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange]
      exact childrenOfPath_succ_map_val hk p ⟨i, by simpa using hi₁⟩
    exact evalPathStack_injective hk q.decorated p.decorated (Prod.ext hstk hem)
/-- Evaluating `evalPathStack` along the horizontally `k`-decorated path associated with a
postorder-labeled relaxed `k`-ary tree `P` emits the ordered child-index tuples of internal nodes
`1, …, n` in postorder. -/
theorem evalPathStack_postorderRelaxedTree {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (P : PostorderRelaxedTree k n) :
    (evalPathStack k (postorderRelaxedTreeEquivHorizDecoratedPath hk n P).steps).2 =
      (List.finRange n).map fun i ↦ (P.1.children i.succ).map Fin.val :=
  evalPathStack_pathOfPostorderTree hk P
/-- Bijection between isomorphism classes of relaxed `k`-ary trees of total vertex size `n + 1`
and horizontally `k`-decorated lattice paths ending at `((k - 1) * n, n)` (`2 ≤ k`). -/
noncomputable def relaxedTreeIsoClassEquivHorizDecoratedPath {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    RelaxedTreeIsoClass k n ≃ HorizDecoratedPathAt k ((k - 1) * n) n :=
  (relaxedTreeIsoClassEquivPostorder k n).trans
    (postorderRelaxedTreeEquivHorizDecoratedPath hk n)
/-- Definitional unfolding of `relaxedTreeIsoClassEquivHorizDecoratedPath`. -/
theorem relaxedTreeIsoClassEquivHorizDecoratedPath_def {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    relaxedTreeIsoClassEquivHorizDecoratedPath hk n =
      (relaxedTreeIsoClassEquivPostorder k n).trans
        (postorderRelaxedTreeEquivHorizDecoratedPath hk n) := by
  unfold relaxedTreeIsoClassEquivHorizDecoratedPath; rfl
@[simp, grind =] theorem relaxedTreeIsoClassEquivHorizDecoratedPath_apply {k : ℕ} (hk : 2 ≤ k)
    {n : ℕ} (C : RelaxedTreeIsoClass k n) :
    relaxedTreeIsoClassEquivHorizDecoratedPath hk n C =
      postorderRelaxedTreeEquivHorizDecoratedPath hk n
        (relaxedTreeIsoClassEquivPostorder k n C) := by
  unfold relaxedTreeIsoClassEquivHorizDecoratedPath; rfl
@[simp, grind =] theorem relaxedTreeIsoClassEquivHorizDecoratedPath_symm_apply {k : ℕ} (hk : 2 ≤ k)
    {n : ℕ} (p : HorizDecoratedPathAt k ((k - 1) * n) n) :
    (relaxedTreeIsoClassEquivHorizDecoratedPath hk n).symm p =
      Quotient.mk (RelaxedTree.instSetoid k (Fin (n + 1)))
        ((postorderRelaxedTreeEquivHorizDecoratedPath hk n).symm p).1 := by
  unfold relaxedTreeIsoClassEquivHorizDecoratedPath
  rw [Equiv.symm_trans_apply, relaxedTreeIsoClassEquivPostorder_symm_apply]
/-- For `2 ≤ k`, the number of isomorphism classes of relaxed `k`-ary trees with `n` internal
nodes (total size `n + 1`) equals `relaxedPathCount k ((k - 1) * n) n`. -/
theorem card_relaxedTreeIsoClass {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Fintype.card (RelaxedTreeIsoClass k n) = relaxedPathCount k ((k - 1) * n) n := by
  rw [Fintype.card_congr (relaxedTreeIsoClassEquivHorizDecoratedPath hk n),
    card_horizDecoratedPathAt hk]
/-- There are `7` isomorphism classes of ternary relaxed trees with `2` internal nodes. -/
theorem card_relaxedTreeIsoClass_three_two : Fintype.card (RelaxedTreeIsoClass 3 2) = 7 := by
  rw [card_relaxedTreeIsoClass (by omega) 2]
  simpa using Option.some.inj (congrArg (fun l : List ℕ ↦ l[2]?) relaxedPathCount_table_k3)

/-! ### Compacted $k$-ary Trees and $C_k$-Decorated Lattice Paths -/

/-- A canonical postorder-labeled relaxed `k`-ary tree `P` is compacted if and only if its
associated horizontally `k`-decorated path satisfies the $C_k$-condition `IsCkDecorated`. -/
theorem isCompacted_iff_isCkDecorated {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (P : PostorderRelaxedTree k n) :
    P.1.IsCompacted ↔
      IsCkDecorated k (postorderRelaxedTreeEquivHorizDecoratedPath hk n P).steps := by
  rw [← nodup_emitted_iff_ckCondition hk
    (postorderRelaxedTreeEquivHorizDecoratedPath hk n P).decorated,
    evalPathStack_postorderRelaxedTree hk P, List.nodup_map_iff_inj_on (List.nodup_finRange n),
    P.1.isCompacted_iff_children_injective]
  constructor
  · intro hcomp i _ j _ heq
    have hch : P.1.children i.succ = P.1.children j.succ :=
      List.map_injective_iff.mpr Fin.val_injective heq
    have hi : P.1.IsInternalNode i.succ := by
      rw [P.1.isInternalNode_iff, P.sink_eq]; exact Fin.succ_ne_zero i
    have hj : P.1.IsInternalNode j.succ := by
      rw [P.1.isInternalNode_iff, P.sink_eq]; exact Fin.succ_ne_zero j
    exact Fin.succ_injective n (hcomp i.succ j.succ hi hj hch)
  · intro hinj u v hu hv hch
    rw [P.1.isInternalNode_iff, P.sink_eq] at hu hv
    cases u using Fin.cases with
    | zero => exact absurd rfl hu
    | succ i =>
      cases v using Fin.cases with
      | zero => exact absurd rfl hv
      | succ j =>
        exact congrArg Fin.succ (hinj i (List.mem_finRange i) j (List.mem_finRange j)
          (congrArg (List.map Fin.val) hch))
/-- Bijection between isomorphism classes of compacted `k`-ary trees of total vertex size `n + 1`
and $C_k$-decorated lattice paths ending at `((k - 1) * n, n)` (`2 ≤ k`). -/
noncomputable def compactedTreeIsoClassEquivCompactedDecoratedPath {k : ℕ} (hk : 2 ≤ k)
    (n : ℕ) : CompactedTreeIsoClass k n ≃ CompactedDecoratedPathAt k ((k - 1) * n) n := by
  have hcomp_iso : ∀ C : RelaxedTreeIsoClass k n,
      C.IsCompacted ↔ (relaxedTreeIsoClassEquivPostorder k n C).1.IsCompacted := fun C ↦ by
    conv_lhs => rw [← (relaxedTreeIsoClassEquivPostorder k n).symm_apply_apply C,
      relaxedTreeIsoClassEquivPostorder_symm_apply, RelaxedTreeIsoClass.isCompacted_mk]
  exact ((Equiv.subtypeEquiv (relaxedTreeIsoClassEquivPostorder k n) hcomp_iso).trans
    (Equiv.subtypeEquiv (postorderRelaxedTreeEquivHorizDecoratedPath hk n)
      (fun P ↦ isCompacted_iff_isCkDecorated hk P))).trans
    (compactedSubtypeEquiv k ((k - 1) * n) n).symm
/-- Every $C_k$-decorated path ending at the diagonal point `((k - 1) * n, n)` (`2 ≤ k`) has
step tail length `k * n`. -/
theorem length_steps_compactedDecoratedPathAt_diag {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (p : CompactedDecoratedPathAt k ((k - 1) * n) n) : p.steps.length = k * n := by
  rw [← pathEndX_add_pathEndY p.steps, show pathEndX p.steps = (k - 1) * n from p.endX_eq,
    show pathEndY p.steps = n from p.endY_eq]
  calc (k - 1) * n + n = ((k - 1) + 1) * n := by ring
    _ = k * n := by rw [Nat.sub_add_cancel (by omega)]
/-- For `2 ≤ k`, the number of isomorphism classes of compacted `k`-ary trees with `n` internal
nodes (total size `n + 1`) equals `compactedPathCount k ((k - 1) * n) n`. -/
theorem card_compactedTreeIsoClass {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (Fintype.card (CompactedTreeIsoClass k n) : ℤ) = compactedPathCount k ((k - 1) * n) n := by
  rw [Fintype.card_congr (compactedTreeIsoClassEquivCompactedDecoratedPath hk n),
    card_compactedDecoratedPathAt hk]

/-! ### Fixed-Length $C_k$-Decorated Paths and Endpoint-Omission Counterexamples -/

/-- Decomposition of $C_k$-decorated paths of step tail length `L` by vertical endpoint `m ≤ L`. -/
def compactedDecoratedPathLengthEquiv (k L : ℕ) :
    { p : CompactedDecoratedPath k // p.steps.length = L } ≃
      Σ m : Fin (L + 1), CompactedDecoratedPathAt k (L - m.1) m.1 where
  toFun := fun ⟨p, hp⟩ ↦
    have hsum : pathEndX p.steps + pathEndY p.steps = L := (pathEndX_add_pathEndY p.steps).trans hp
    ⟨⟨pathEndY p.steps, by omega⟩, ⟨p, by rw [HorizDecoratedPath.endX_def]; dsimp only; omega, rfl⟩⟩
  invFun := fun ⟨m, q⟩ ↦
    ⟨q.toCompactedDecoratedPath, by
      have hx : pathEndX q.steps = L - m.1 := q.endX_eq
      have hy : pathEndY q.steps = m.1 := q.endY_eq
      rw [← pathEndX_add_pathEndY q.steps, hx, hy]; omega⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (CompactedDecoratedPath.ext rfl)
  right_inv := fun ⟨⟨mv, hmv⟩, ⟨p, hx, hy⟩⟩ ↦ by
    change pathEndY p.steps = mv at hy
    subst hy; rfl

/-- Finite enumeration instance for $C_k$-decorated paths with `steps.length = L`. -/
@[instance_reducible] noncomputable def instFintypeCompactedDecoratedPathLength (k L : ℕ) :
    Fintype { p : CompactedDecoratedPath k // p.steps.length = L } :=
  Fintype.ofEquiv _ (compactedDecoratedPathLengthEquiv k L).symm
attribute [scoped instance] instFintypeCompactedDecoratedPathLength
/-- Finite enumeration instance for $C_k$-decorated paths with total length `steps.length + 1 = L`
(including the mandatory initial upward step from `(0, -1)` to `(0, 0)`). -/
@[instance_reducible] noncomputable def instFintypeCompactedDecoratedPathSuccLength (k : ℕ) :
    ∀ L : ℕ, Fintype { p : CompactedDecoratedPath k // p.steps.length + 1 = L }
  | 0 => ⟨∅, fun ⟨_, h⟩ ↦ absurd h (Nat.succ_ne_zero _)⟩
  | L + 1 => Fintype.ofEquiv { p : CompactedDecoratedPath k // p.steps.length = L }
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, congrArg Nat.succ hp⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, Nat.succ.inj hp⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
attribute [scoped instance] instFintypeCompactedDecoratedPathSuccLength
/-- There are `3` isomorphism classes of compacted binary trees with `2` internal nodes. -/
theorem card_compactedTreeIsoClass_two_two : Fintype.card (CompactedTreeIsoClass 2 2) = 3 := by
  have hz := card_compactedTreeIsoClass (k := 2) (by omega) 2
  have hget := congrArg (fun l : List ℤ ↦ l[2]?) compactedPathCount_table_k2
  have hc : compactedPathCount 2 ((2 - 1) * 2) 2 = 3 := by simpa using Option.some.inj hget
  rw [hc] at hz; exact_mod_cast hz
private theorem compactedPathCount_two_small :
    compactedPathCount 2 4 0 = 1 ∧ compactedPathCount 2 3 1 = 7 ∧
      compactedPathCount 2 2 2 = 3 ∧ compactedPathCount 2 1 3 = 0 ∧
      compactedPathCount 2 0 4 = 0 ∧ compactedPathCount 2 3 0 = 1 ∧
      compactedPathCount 2 2 1 = 3 ∧ compactedPathCount 2 1 2 = 0 ∧
      compactedPathCount 2 0 3 = 0 := by
  have hc01 : compactedPathCount 2 0 1 = 0 := compactedPathCount_eq_zero (by omega)
  have hc11 : compactedPathCount 2 1 1 = 1 := by
    rw [compactedPathCount_eq (by omega) (by omega) (by omega), hc01]; simp
  have hc21 : compactedPathCount 2 2 1 = 3 := by
    rw [compactedPathCount_eq (by omega) (by omega) (by omega), hc11]; simp
  have hc31 : compactedPathCount 2 3 1 = 7 := by
    rw [compactedPathCount_eq (by omega) (by omega) (by omega), hc21]; simp
  have hc22 : compactedPathCount 2 2 2 = 3 := by
    simpa using Option.some.inj (congrArg (fun l : List ℤ ↦ l[2]?) compactedPathCount_table_k2)
  exact ⟨by simp, hc31, hc22, compactedPathCount_eq_zero (by omega),
    compactedPathCount_eq_zero (by omega), by simp, hc21,
    compactedPathCount_eq_zero (by omega), compactedPathCount_eq_zero (by omega)⟩
/-- Without fixing the endpoint `(2, 2)`, there are `11` $C_2$-decorated paths whose step tail
from `(0, 0)` has length `4`. -/
theorem card_compactedDecoratedPath_length_four :
    Fintype.card { p : CompactedDecoratedPath 2 // p.steps.length = 4 } = 11 := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  apply Nat.cast_injective (R := ℤ)
  rw [Fintype.card_congr (compactedDecoratedPathLengthEquiv 2 4), Fintype.card_sigma, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    card_compactedDecoratedPathAt (k := 2) (by omega)]
  obtain ⟨h40, h31, h22, h13, h04, _⟩ := compactedPathCount_two_small
  rw [h40, h31, h22, h13, h04]; decide
/-- Without fixing the endpoint `(2, 2)`, there are `4` $C_2$-decorated paths whose total length
from `(0, -1)` (`steps.length + 1`) equals `4`. -/
theorem card_compactedDecoratedPath_succ_length_four :
    Fintype.card { p : CompactedDecoratedPath 2 // p.steps.length + 1 = 4 } = 4 := by
  have heq : { p : CompactedDecoratedPath 2 // p.steps.length + 1 = 4 } ≃
      { p : CompactedDecoratedPath 2 // p.steps.length = 3 } :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Nat.succ.inj hp⟩, invFun := fun ⟨p, hp⟩ ↦ ⟨p, congrArg Nat.succ hp⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  apply Nat.cast_injective (R := ℤ)
  rw [Fintype.card_congr heq, Fintype.card_congr (compactedDecoratedPathLengthEquiv 2 3),
    Fintype.card_sigma, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    card_compactedDecoratedPathAt (k := 2) (by omega)]
  obtain ⟨_, _, _, _, _, h30, h21, h12, h03⟩ := compactedPathCount_two_small
  rw [h30, h21, h12, h03]; decide
/-- Counterexample to omitting the diagonal endpoint `((k - 1) * n, n)` (`main.tex` line 423) at
`k = 2, n = 2` under step-tail length `steps.length = k * n`: there are `11` such $C_2$-decorated
paths vs. `3` compacted binary trees. -/
theorem card_compactedDecoratedPath_length_four_ne :
    Fintype.card { p : CompactedDecoratedPath 2 // p.steps.length = 4 } ≠
      Fintype.card (CompactedTreeIsoClass 2 2) := by
  rw [card_compactedDecoratedPath_length_four, card_compactedTreeIsoClass_two_two]; decide
/-- Counterexample to omitting the diagonal endpoint `((k - 1) * n, n)` (`main.tex` line 423) at
`k = 2, n = 2` under full path length `steps.length + 1 = k * n` from `(0, -1)`: there are `4`
such $C_2$-decorated paths vs. `3` compacted binary trees. -/
theorem card_compactedDecoratedPath_succ_length_four_ne :
    Fintype.card { p : CompactedDecoratedPath 2 // p.steps.length + 1 = 4 } ≠
      Fintype.card (CompactedTreeIsoClass 2 2) := by
  rw [card_compactedDecoratedPath_succ_length_four, card_compactedTreeIsoClass_two_two]; decide
end Papers.arxiv_2404_08415
