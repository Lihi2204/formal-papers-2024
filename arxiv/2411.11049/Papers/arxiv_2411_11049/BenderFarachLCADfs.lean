module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.BenderFarachLCAProg
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DFS Euler Tour and Floor-Log Table Correctness for BFC00 Word-RAM LCA

Correctness, memory safety, and `O(n)` cost proofs for Phases 1 and 2 (`dfsStep`, `lgStep`, and
`dfsAndLgProg`) of the Bender–Farach-Colton `O(n)`-preprocessing, `O(1)`-query Word-RAM LCA
structure (`main.tex:392–399`), together with reusable `Memory.Prog` execution/cost helpers shared
by `BenderFarachLCA` and `VirtualTreeQuery`.
-/

namespace Papers.arxiv_2411_11049.BfcInternal

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-! ### Reusable `Memory.Prog` Execution and Iteration Helpers -/

private lemma ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

theorem clientState_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientState s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientState_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

theorem clientResult_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientResult_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

theorem memoryCost_iterate_zero {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d 0 a) s = 0 :=
  memoryCost_pure a s

theorem memoryCost_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d (n + 1) a) s =
      memoryCost (body (d, a)) s +
        memoryCost (iterate body d n ((Memory.spec 0).clientResult s (body (d, a))))
          ((Memory.spec 0).clientState s (body (d, a))) :=
  memoryCost_bind (body (d, a)) (iterate body d n) s

theorem memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

theorem validHistory_bind_step {w : ℕ} {α β : Type} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hq : (Memory.spec w).ValidHistory ((Memory.spec 0).clientState s p)
      ((Memory.spec w).clientHistory ((Memory.spec 0).clientState s p)
        (q ((Memory.spec 0).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= q)) := by
  refine (validHistory_bind w p q s).mpr ⟨hp, ?_⟩
  rw [clientState_width w, clientResult_width w]
  exact hq

/-! ### Phase 1: Iterative DFS Euler Tour Correctness and `O(n)` Cost -/

private noncomputable def remChildren (inst : TreeInstance) (u : Fin inst.n) (idx : ℕ) :
    List (Fin inst.n) :=
  ((inst.adj u).drop idx).filter (fun w ↦ decide (w ≠ inst.hT.treeParent inst.s u))

private noncomputable def frameRemTour (inst : TreeInstance) (u : Fin inst.n) (idx : ℕ) :
    List (Fin inst.n) :=
  (remChildren inst u idx).flatMap (fun c ↦ inst.dfsTour c ++ [u])

private noncomputable def stackRemTour (inst : TreeInstance) :
    List (Fin inst.n × ℕ) → List (Fin inst.n)
  | [] => []
  | [(u, idx)] => frameRemTour inst u idx
  | (u, idx) :: (p, idx_p) :: rest =>
      frameRemTour inst u idx ++ [p] ++ stackRemTour inst ((p, idx_p) :: rest)

private noncomputable def frameRemSteps (inst : TreeInstance) (u : Fin inst.n) (idx : ℕ) : ℕ :=
  ((inst.adj u).length - idx) + 1 +
    ((remChildren inst u idx).map fun c ↦ 3 * (inst.subtreeFinset c).card - 1).sum

private noncomputable def stackRemSteps (inst : TreeInstance) (stk : List (Fin inst.n × ℕ)) : ℕ :=
  (stk.map fun f ↦ frameRemSteps inst f.1 f.2).sum

private lemma length_filter_add_not {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x ↦ !p x).length = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih => cases h : p a <;> simp [h] <;> omega

private lemma reverse_cons_getElem_lt {α : Type*} (a : α) (L : List α) {i : ℕ}
    (hi : i < L.length) :
    (a :: L).reverse[i]'(by simp; omega) = L.reverse[i]'(by simpa using hi) := by
  simp only [List.reverse_cons]
  rw [List.getElem_append_left (by simpa using hi)]

private lemma reverse_cons_getElem_last {α : Type*} (a : α) (L : List α) {i : ℕ}
    (hi : i = L.length) :
    (a :: L).reverse[i]'(by simp [hi]) = a := by
  subst hi
  simp only [List.reverse_cons]
  rw [List.getElem_append_right (by simp)]
  simp

private lemma card_subtreeFinset_eq_sum_children (inst : TreeInstance) (u : Fin inst.n) :
    (inst.subtreeFinset u).card =
      1 + ((inst.children u).map fun c ↦ (inst.subtreeFinset c).card).sum := by
  classical
  have hpart : inst.subtreeFinset u =
      insert u ((inst.children u).toFinset.biUnion fun c ↦ inst.subtreeFinset c) := by
    ext x
    simp only [TreeInstance.mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
      List.mem_toFinset, TreeInstance.mem_children_iff]
    constructor
    · intro hux
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hsp := childToward_spec inst.hT hux hxu
        exact ⟨childToward inst.hT inst.s u x, hsp.1, hsp.2⟩
    · rintro (hxu | ⟨c, huc, hcx⟩)
      · rw [hxu]; exact inst.hT.isAncestor_refl inst.s u
      · exact inst.hT.isAncestor_trans huc.isAncestor hcx
  have hu_not : u ∉ (inst.children u).toFinset.biUnion (fun c ↦ inst.subtreeFinset c) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, TreeInstance.mem_children_iff,
      TreeInstance.mem_subtreeFinset_iff, not_exists, not_and]
    intro c huc hcu
    exact huc.ne (inst.hT.isAncestor_antisymm huc.isAncestor hcu)
  have hdisj : Set.PairwiseDisjoint ((inst.children u).toFinset : Set (Fin inst.n))
      (fun c ↦ inst.subtreeFinset c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := (inst.mem_children_iff).mp (List.mem_toFinset.mp hc₁)
    have h₂ := (inst.mem_children_iff).mp (List.mem_toFinset.mp hc₂)
    exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne h₁ h₂ hne)
      ((inst.hT.mem_sector_iff (o := inst.s)).mpr ((inst.mem_subtreeFinset_iff).mp hx₁))
      ((inst.hT.mem_sector_iff (o := inst.s)).mpr ((inst.mem_subtreeFinset_iff).mp hx₂))
  rw [hpart, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj]
  have hsum : ∑ c ∈ (inst.children u).toFinset, (inst.subtreeFinset c).card =
      ((inst.children u).map fun c ↦ (inst.subtreeFinset c).card).sum :=
    List.sum_toFinset _ (inst.children_nodup u)
  omega

private lemma adj_length_eq_children_length (inst : TreeInstance) (u : Fin inst.n) :
    (inst.adj u).length = (inst.children u).length + if u = inst.s then 0 else 1 := by
  classical
  have hcf := inst.children_eq_filter u
  by_cases hus : u = inst.s
  · subst hus
    simp only [↓reduceIte, Nat.add_zero]
    rw [hcf]
    have hall : ∀ w ∈ inst.adj inst.s, decide (w ≠ inst.hT.treeParent inst.s inst.s) = true := by
      intro w hw
      rw [decide_eq_true_eq, inst.hT.treeParent_root]
      exact (inst.T.ne_of_adj ((inst.adj_spec _ _).mp hw)).symm
    rw [List.filter_eq_self.mpr hall]
  · simp only [hus, ↓reduceIte]
    set p := inst.hT.treeParent inst.s u
    have hp_mem : p ∈ inst.adj u :=
      (inst.adj_spec u p).mpr (inst.hT.isChild_treeParent hus).adj.symm
    have hnd := inst.adj_nodup u
    have hpart : ((inst.adj u).filter fun w ↦ decide (w ≠ p)).length +
        ((inst.adj u).filter fun w ↦ decide (w = p)).length = (inst.adj u).length := by
      have h := length_filter_add_not (inst.adj u) (fun w ↦ decide (w ≠ p))
      have heq : (inst.adj u).filter (fun w ↦ !decide (w ≠ p)) =
          (inst.adj u).filter (fun w ↦ decide (w = p)) := by
        congr 1; funext w; by_cases hw : w = p <;> simp [hw]
      rw [heq] at h; exact h
    have hfilt1 : ((inst.adj u).filter fun w ↦ decide (w = p)).length = 1 := by
      have hcount : ((inst.adj u).filter fun w ↦ decide (w = p)).length =
          (inst.adj u).count p := by
        rw [List.count_eq_length_filter]
        congr 2
      rw [hcount]
      exact List.count_eq_one_of_mem hnd hp_mem
    rw [hcf]; omega

private lemma sum_three_card_sub_one (inst : TreeInstance) (L : List (Fin inst.n)) :
    (L.map fun c ↦ 3 * (inst.subtreeFinset c).card - 1).sum + L.length =
      3 * (L.map fun c ↦ (inst.subtreeFinset c).card).sum := by
  induction L with
  | nil => simp
  | cons c tl ih =>
    have hpos := inst.card_subtreeFinset_pos c
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private lemma frameRemSteps_zero_nonroot (inst : TreeInstance) {u : Fin inst.n} (hu : u ≠ inst.s) :
    frameRemSteps inst u 0 = 3 * (inst.subtreeFinset u).card - 1 := by
  unfold frameRemSteps remChildren
  simp only [List.drop_zero, Nat.sub_zero]
  rw [← inst.children_eq_filter u]
  have hcard := card_subtreeFinset_eq_sum_children inst u
  have hadj := adj_length_eq_children_length inst u
  simp only [hu, ↓reduceIte] at hadj
  have hsum := sum_three_card_sub_one inst (inst.children u)
  omega

private lemma frameRemSteps_zero_root (inst : TreeInstance) :
    frameRemSteps inst inst.s 0 = 3 * inst.n - 2 := by
  unfold frameRemSteps remChildren
  simp only [List.drop_zero, Nat.sub_zero]
  rw [← inst.children_eq_filter inst.s]
  have hcard := card_subtreeFinset_eq_sum_children inst inst.s
  rw [inst.subtreeFinset_root, Finset.card_univ, Fintype.card_fin] at hcard
  have hadj := adj_length_eq_children_length inst inst.s
  simp only [↓reduceIte, Nat.add_zero] at hadj
  have hsum := sum_three_card_sub_one inst (inst.children inst.s)
  have hn := inst.hn
  omega

private lemma stackRemSteps_eq_zero_iff (inst : TreeInstance) (stk : List (Fin inst.n × ℕ)) :
    stackRemSteps inst stk = 0 ↔ stk = [] := by
  cases stk with
  | nil => simp [stackRemSteps]
  | cons f tl =>
    have hpos : 1 ≤ frameRemSteps inst f.1 f.2 := by unfold frameRemSteps; omega
    simp only [stackRemSteps, List.map_cons, List.sum_cons, List.cons_ne_nil, iff_false]
    omega

private lemma remChildren_drop_cons (inst : TreeInstance) (u : Fin inst.n) {idx : ℕ}
    (hidx : idx < (inst.adj u).length) :
    let w := (inst.adj u)[idx]'hidx
    remChildren inst u idx =
      if w ≠ inst.hT.treeParent inst.s u then w :: remChildren inst u (idx + 1)
      else remChildren inst u (idx + 1) := by
  dsimp only
  unfold remChildren
  rw [List.drop_eq_getElem_cons hidx, List.filter_cons]
  by_cases h : (inst.adj u)[idx]'hidx ≠ inst.hT.treeParent inst.s u
  · simp [h]
  · simp [h]

private lemma remChildren_nodup (inst : TreeInstance) (u : Fin inst.n) (idx : ℕ) :
    (remChildren inst u idx).Nodup :=
  ((inst.adj_nodup u).sublist (List.drop_sublist idx _)).filter _

private lemma mem_remChildren_isChild (inst : TreeInstance) {u c : Fin inst.n} {idx : ℕ}
    (hc : c ∈ remChildren inst u idx) : inst.hT.IsChild inst.s u c := by
  rw [← inst.mem_children_iff, inst.children_eq_filter u]
  simp only [remChildren, List.mem_filter] at hc ⊢
  exact ⟨List.mem_of_mem_drop hc.1, hc.2⟩

private def IsDfsStack (inst : TreeInstance) : List (Fin inst.n × ℕ) → Prop
  | [] => True
  | [(u, idx)] => u = inst.s ∧ idx ≤ (inst.adj u).length
  | (u, idx) :: (p, idx_p) :: rest =>
      inst.hT.IsChild inst.s p u ∧ idx ≤ (inst.adj u).length ∧
        IsDfsStack inst ((p, idx_p) :: rest)

private lemma isDfsStack_depth_eq (inst : TreeInstance) :
    ∀ {stk : List (Fin inst.n × ℕ)} (_ : IsDfsStack inst stk) (f : Fin inst.n × ℕ)
      (_ : stk.head? = some f),
      inst.T.vertexLength inst.s f.1 + 1 = stk.length := by
  intro stk
  induction stk with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro ⟨has, _⟩ f hf
      simp only [List.head?_cons, Option.some.injEq] at hf
      subst hf; rw [has, vertexLength_self]; simp
    | cons b tail =>
      intro ⟨hba, _, hrest⟩ f hf
      simp only [List.head?_cons, Option.some.injEq] at hf
      subst hf
      have hih := ih hrest b rfl
      have hlen := hba.vertexLength_eq
      simp only [List.length_cons] at hih ⊢
      omega

private lemma isDfsStack_length_le_n (inst : TreeInstance) {stk : List (Fin inst.n × ℕ)}
    (h : IsDfsStack inst stk) : stk.length ≤ inst.n := by
  cases stk with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    have hd := isDfsStack_depth_eq inst h a rfl
    have hlt := inst.vertexLength_lt_n a.1
    omega

private lemma isDfsStack_mem_isAncestor (inst : TreeInstance) :
    ∀ {f : Fin inst.n × ℕ} {rest : List (Fin inst.n × ℕ)},
      IsDfsStack inst (f :: rest) → ∀ g ∈ rest, inst.hT.IsAncestor inst.s g.1 f.1 ∧ g.1 ≠ f.1 := by
  intro f rest
  induction rest generalizing f with
  | nil => intro _ _ h; simp at h
  | cons p tl ih =>
    intro ⟨hpf, _, hrest⟩ g hg
    rcases List.mem_cons.mp hg with rfl | hgtl
    · exact ⟨hpf.isAncestor, hpf.ne⟩
    · obtain ⟨hgp, hne⟩ := ih hrest g hgtl
      refine ⟨inst.hT.isAncestor_trans hgp hpf.isAncestor, fun hEq ↦ ?_⟩
      rw [hEq] at hgp
      exact hpf.ne (inst.hT.isAncestor_antisymm hpf.isAncestor hgp)

private structure DfsInv (inst : TreeInstance) (base : ℕ) (s_alloc1 : Memory.State)
    (stk : List (Fin inst.n × ℕ)) (emitted : List (Fin inst.n)) (s : Memory.State) : Prop where
  frontier_eq : s.frontier = base + (14 * inst.n + 17)
  frame : ∀ x, x < base + 16 ∨
      (base + 16 + 6 * inst.n ≤ x ∧ x < base + 16 + 10 * inst.n + 1) ∨
      base + 14 * inst.n + 17 ≤ x → s.mem x = s_alloc1.mem x
  tour_eq : emitted ++ stackRemTour inst stk = inst.dfsTour inst.s
  emitted_pos : 1 ≤ emitted.length
  stk_ok : IsDfsStack inst stk
  stk_mem : ∀ (i : ℕ) (hi : i < stk.length),
    let f := stk.reverse[i]'(by simpa using hi)
    s.mem (base + 16 + 11 * inst.n + 1 + i) = f.1.val ∧
    s.mem (base + 16 + 12 * inst.n + 1 + i) = TreeInstance.csrOffset inst.adj f.1.val + f.2
  euler_mem : ∀ (k : ℕ) (hk : k < emitted.length),
    s.mem (base + 16 + k) = (emitted[k]'hk).val ∧
    s.mem (base + 16 + 2 * inst.n + k) = inst.T.vertexLength inst.s (emitted[k]'hk)
  stk_in_emitted : ∀ f ∈ stk, f.1 ∈ emitted
  not_emitted : ∀ f ∈ stk, ∀ c ∈ remChildren inst f.1 f.2,
    ∀ x ∈ emitted, ¬ inst.hT.IsAncestor inst.s c x
  visited_mem : ∀ v : Fin inst.n, v ∈ emitted →
    s.mem (base + 16 + 5 * inst.n + v.val) = inst.T.vertexLength inst.s v ∧
    s.mem (base + 16 + 10 * inst.n + 1 + v.val) = (inst.hT.treeParent inst.s v).val ∧
    ∃ (k : ℕ) (hk : k < emitted.length), emitted[k]'hk = v ∧
      s.mem (base + 16 + 4 * inst.n + v.val) = k ∧
      ∀ (j : ℕ) (hj : j < k), emitted[j]'(Nat.lt_trans hj hk) ≠ v

/-- Named memory transform for the DFS push branch (avoids nested `Function.update` blowup). -/
private def dfsPushMem (m : ℕ → ℕ) (base n top1 top eLen u wn du ptrNext wStart : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update m
      (base + 16 + 12 * n + 1 + top1) ptrNext)
      (base + 16 + 10 * n + 1 + wn) u)
      (base + 16 + 5 * n + wn) (du + 1))
      (base + 16 + 4 * n + wn) eLen)
      (base + 16 + 13 * n + 1 + wn) eLen)
      (base + 16 + eLen) wn)
      (base + 16 + 2 * n + eLen) (du + 1))
      (base + 16 + 11 * n + 1 + top) wn)
      (base + 16 + 12 * n + 1 + top) wStart

private lemma dfsPushMem_other {m : ℕ → ℕ} {base n top1 top eLen u wn du ptrNext wStart x : ℕ}
    (h1 : x ≠ base + 16 + 12 * n + 1 + top1) (h2 : x ≠ base + 16 + 10 * n + 1 + wn)
    (h3 : x ≠ base + 16 + 5 * n + wn) (h4 : x ≠ base + 16 + 4 * n + wn)
    (h5 : x ≠ base + 16 + 13 * n + 1 + wn) (h6 : x ≠ base + 16 + eLen)
    (h7 : x ≠ base + 16 + 2 * n + eLen) (h8 : x ≠ base + 16 + 11 * n + 1 + top)
    (h9 : x ≠ base + 16 + 12 * n + 1 + top) :
    dfsPushMem m base n top1 top eLen u wn du ptrNext wStart x = m x := by
  unfold dfsPushMem
  rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h7,
    Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4,
    Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

private lemma dfsPushMem_reads {m : ℕ → ℕ} {base n top1 top eLen u wn du ptrNext wStart : ℕ}
    (htop1 : top1 < top) (htop : top < n) (hwn : wn < n) (heLen : eLen < 2 * n) :
    let m' := dfsPushMem m base n top1 top eLen u wn du ptrNext wStart
    m' (base + 16 + 12 * n + 1 + top) = wStart ∧
    m' (base + 16 + 11 * n + 1 + top) = wn ∧
    m' (base + 16 + 2 * n + eLen) = du + 1 ∧
    m' (base + 16 + eLen) = wn ∧
    m' (base + 16 + 4 * n + wn) = eLen ∧
    m' (base + 16 + 5 * n + wn) = du + 1 ∧
    m' (base + 16 + 10 * n + 1 + wn) = u ∧
    m' (base + 16 + 12 * n + 1 + top1) = ptrNext := by
  dsimp only [dfsPushMem]
  refine ⟨by rw [Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self],
    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]⟩

/-- Named memory transform for the DFS pop-to-parent branch. -/
private def dfsPopMem (m : ℕ → ℕ) (base n eLen p dp : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update m
    (base + 16 + eLen) p) (base + 16 + 2 * n + eLen) dp) (base + 16 + 13 * n + 1 + p) eLen

private lemma dfsPopMem_other {m : ℕ → ℕ} {base n eLen p dp x : ℕ}
    (h1 : x ≠ base + 16 + eLen) (h2 : x ≠ base + 16 + 2 * n + eLen)
    (h3 : x ≠ base + 16 + 13 * n + 1 + p) :
    dfsPopMem m base n eLen p dp x = m x := by
  unfold dfsPopMem
  rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

private lemma dfsStep_push_inv (inst : TreeInstance) {base : ℕ} (s_alloc1 : Memory.State)
    {u : Fin inst.n} {idx : ℕ} {rest : List (Fin inst.n × ℕ)} {emitted : List (Fin inst.n)}
    {s : Memory.State} (hinv : DfsInv inst base s_alloc1 ((u, idx) :: rest) emitted s)
    (hlt : idx < (inst.adj u).length)
    (hne : (inst.adj u)[idx]'hlt ≠ inst.hT.treeParent inst.s u) :
    let top := ((u, idx) :: rest).length
    let wn := (inst.adj u)[idx]'hlt
    DfsInv inst base s_alloc1 ((wn, 0) :: (u, idx + 1) :: rest) (emitted ++ [wn])
      ⟨dfsPushMem s.mem base inst.n (top - 1) top emitted.length u.val wn.val
        (inst.T.vertexLength inst.s u) (TreeInstance.csrOffset inst.adj u.val + idx + 1)
        (TreeInstance.csrOffset inst.adj wn.val), s.frontier⟩ := by
  dsimp only
  set top := ((u, idx) :: rest).length
  let top1 := top - 1
  set wn := (inst.adj u)[idx]'hlt
  have htop_pos : 1 ≤ top := by simp [top]
  have htop1_lt : top1 < top := by omega
  have hrev_last :
      ((u, idx) :: rest).reverse[top1]'(by simpa [top] using htop1_lt) = (u, idx) := by
    simp [top, top1]
  have hread_u : s.mem (base + 16 + 11 * inst.n + 1 + top1) = u.val := by
    have := (hinv.stk_mem top1 htop1_lt).1
    rwa [hrev_last] at this
  have hu_in_em : u ∈ emitted := hinv.stk_in_emitted (u, idx) (by simp)
  have hw_child : inst.hT.IsChild inst.s u wn := by
    rw [← inst.mem_children_iff, inst.children_eq_filter u]
    exact List.mem_filter.mpr ⟨List.getElem_mem hlt, by simp [hne]⟩
  have hrc := remChildren_drop_cons inst u hlt
  dsimp only at hrc; rw [ite_pos' hne] at hrc
  have hw_not_em : wn ∉ emitted := fun hm ↦
    hinv.not_emitted (u, idx) (by simp) wn (hrc ▸ List.mem_cons_self) wn hm
      (inst.hT.isAncestor_refl inst.s wn)
  have hlen_tour :
      emitted.length + (stackRemTour inst ((u, idx) :: rest)).length = 2 * inst.n - 1 := by
    have h := congrArg List.length hinv.tour_eq
    rw [List.length_append, inst.length_dfsTour_root] at h; exact h
  have helen_lt : emitted.length < 2 * inst.n - 1 := by
    have htour_pos : 0 < (stackRemTour inst ((u, idx) :: rest)).length := by
      cases rest with
      | nil =>
        simp only [stackRemTour, frameRemTour, hrc, List.flatMap_cons,
          List.length_append, List.length_cons, List.length_nil]; omega
      | cons _ _ =>
        simp only [stackRemTour, frameRemTour, hrc, List.flatMap_cons,
          List.length_append, List.length_cons, List.length_nil]; omega
    omega
  have htop_lt_n : top < inst.n := by
    have hd := isDfsStack_depth_eq inst hinv.stk_ok (u, idx) rfl
    change inst.T.vertexLength inst.s u + 1 = top at hd
    have hlen_w := hw_child.vertexLength_eq
    have := inst.vertexLength_lt_n wn
    omega
  have hwn_lt := wn.isLt
  have hreads := dfsPushMem_reads (m := s.mem) (base := base) (n := inst.n) (top1 := top1)
    (top := top) (eLen := emitted.length) (u := u.val) (wn := wn.val)
    (du := inst.T.vertexLength inst.s u)
    (ptrNext := TreeInstance.csrOffset inst.adj u.val + idx + 1)
    (wStart := TreeInstance.csrOffset inst.adj wn.val) htop1_lt htop_lt_n hwn_lt (by omega)
  dsimp only at hreads
  refine
    { frontier_eq := hinv.frontier_eq
      frame := fun x hx ↦ by
        dsimp only
        rw [dfsPushMem_other]
        · exact hinv.frame x hx
        all_goals (rcases hx with h | ⟨_, _⟩ | h <;> omega)
      tour_eq := by
        have hwn_tour : inst.dfsTour wn = wn :: frameRemTour inst wn 0 := by
          rw [inst.dfsTour_eq wn]
          unfold frameRemTour remChildren
          rw [List.drop_zero, ← inst.children_eq_filter wn]
        rw [← hinv.tour_eq]
        cases rest with
        | nil =>
          simp only [stackRemTour, frameRemTour]
          rw [hrc, List.flatMap_cons, hwn_tour]
          simp [frameRemTour, List.append_assoc]
        | cons _ _ =>
          simp only [stackRemTour, frameRemTour]
          rw [hrc, List.flatMap_cons, hwn_tour]
          simp [frameRemTour, List.append_assoc]
      emitted_pos := by simp
      stk_ok := by
        refine ⟨hw_child, Nat.zero_le _, ?_⟩
        cases rest with
        | nil => exact ⟨hinv.stk_ok.1, by omega⟩
        | cons _ _ => exact ⟨hinv.stk_ok.1, by omega, hinv.stk_ok.2.2⟩
      stk_mem := fun i hi ↦ by
        dsimp only
        have hi_lt : i < top + 1 := by simp only [List.length_cons] at hi; simp [top]; omega
        by_cases hi_top : i = top
        · subst hi_top
          have hget : (((wn, 0) :: (u, idx + 1) :: rest).reverse[top]'(by
              simp only [List.length_reverse]; exact hi)) = (wn, 0) :=
            reverse_cons_getElem_last (wn, 0) ((u, idx + 1) :: rest) (by simp [top])
          rw [hget, hreads.2.1, hreads.1, Nat.add_zero]
          exact ⟨rfl, rfl⟩
        · have hilt : i < top := by omega
          by_cases hi_u : i = top1
          · subst hi_u
            have hget : (((wn, 0) :: (u, idx + 1) :: rest).reverse[top1]'(by
                simp only [List.length_reverse]; exact hi)) = (u, idx + 1) := by
              rw [reverse_cons_getElem_lt (wn, 0) ((u, idx + 1) :: rest) (by simp [top, top1]),
                reverse_cons_getElem_last (u, idx + 1) rest (by simp [top, top1])]
            rw [hget]; dsimp only
            rw [hreads.2.2.2.2.2.2.2]
            refine ⟨?_, by omega⟩
            rw [dfsPushMem_other (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega), hread_u]
          · have hi_prev : i < rest.length := by simp [top, top1] at hi_u hilt; omega
            have hget : (((wn, 0) :: (u, idx + 1) :: rest).reverse[i]'(by
                simp only [List.length_reverse]; exact hi)) =
                ((u, idx) :: rest).reverse[i]'(by simp only [List.length_reverse]; exact hilt) := by
              rw [reverse_cons_getElem_lt (wn, 0) ((u, idx + 1) :: rest) (by simp; omega),
                reverse_cons_getElem_lt (u, idx + 1) rest hi_prev,
                reverse_cons_getElem_lt (u, idx) rest hi_prev]
            rw [hget]
            have hm := hinv.stk_mem i hilt
            dsimp only at hm
            exact ⟨by rw [dfsPushMem_other]; · exact hm.1
                      all_goals omega,
              by rw [dfsPushMem_other]; · exact hm.2
                 all_goals omega⟩
      euler_mem := fun k hk ↦ by
        dsimp only
        by_cases hkl : k < emitted.length
        · rw [List.getElem_append_left hkl]
          have hm := hinv.euler_mem k hkl
          exact ⟨by rw [dfsPushMem_other]; · exact hm.1
                    all_goals omega,
            by rw [dfsPushMem_other]; · exact hm.2
               all_goals omega⟩
        · have hkeq : k = emitted.length := by simp at hk; omega
          subst hkeq
          have hget : (emitted ++ [wn])[emitted.length]'hk = wn := by simp
          rw [hget, hw_child.vertexLength_eq, hreads.2.2.2.1, hreads.2.2.1]
          exact ⟨rfl, rfl⟩
      stk_in_emitted := fun f hf ↦ by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | hfr
        · exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ hu_in_em
        · exact List.mem_append_left _ (hinv.stk_in_emitted f (List.mem_cons_of_mem _ hfr))
      not_emitted := fun f hf c hc x hx ↦ by
        rcases List.mem_append.mp hx with hxem | hxwn
        · simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hfr
          · have hwc := mem_remChildren_isChild inst hc
            intro hcx
            exact hinv.not_emitted (u, idx) (by simp) wn (hrc ▸ List.mem_cons_self) x hxem
              (inst.hT.isAncestor_trans hwc.isAncestor hcx)
          · exact hinv.not_emitted (u, idx) (by simp) c
              (hrc ▸ List.mem_cons_of_mem _ hc) x hxem
          · exact hinv.not_emitted f (List.mem_cons_of_mem _ hfr) c hc x hxem
        · simp only [List.mem_singleton] at hxwn; subst hxwn
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hfr
          · have hwc := mem_remChildren_isChild inst hc
            intro hcw
            exact hwc.ne (inst.hT.isAncestor_antisymm hwc.isAncestor hcw)
          · have huc := mem_remChildren_isChild inst hc
            have hc_ne_wn : c ≠ wn := by
              have hnd := remChildren_nodup inst u idx
              rw [hrc, List.nodup_cons] at hnd
              intro h; rw [h] at hc; exact hnd.1 hc
            intro hcw
            exact Set.disjoint_left.mp
              (inst.hT.disjoint_sector_of_isChild_ne huc hw_child hc_ne_wn)
              ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcw)
              ((inst.hT.mem_sector_iff (o := inst.s)).mpr (inst.hT.isAncestor_refl inst.s wn))
          · have hfc := mem_remChildren_isChild inst hc
            have hfu := isDfsStack_mem_isAncestor inst hinv.stk_ok f hfr
            intro hcw
            have hcu : inst.hT.IsAncestor inst.s c u := by
              rcases (inst.hT.isAncestor_iff_eq_or_isAncestor_treeParent
                hw_child.ne_root).mp hcw with rfl | h
              · have hfeq : f.1 = u :=
                  (inst.hT.isAncestor_treeParent_of_isChild hfc).symm.trans
                    (inst.hT.isAncestor_treeParent_of_isChild hw_child)
                exact (hfu.2 hfeq).elim
              · rwa [inst.hT.isAncestor_treeParent_of_isChild hw_child] at h
            exact hinv.not_emitted f (List.mem_cons_of_mem _ hfr) c hc u hu_in_em hcu
      visited_mem := fun v hv ↦ by
        dsimp only
        rcases List.mem_append.mp hv with hvem | hvwn
        · have hv_ne_wn : v ≠ wn := fun h ↦ hw_not_em (h ▸ hvem)
          have hv_ne_wn_val : v.val ≠ wn.val := fun h ↦ hv_ne_wn (Fin.ext h)
          have hv_lt := v.isLt
          obtain ⟨hdep, hpar, k, hk, hkeq, hfirst, hmin⟩ := hinv.visited_mem v hvem
          refine ⟨by rw [dfsPushMem_other]; · exact hdep
                     all_goals omega,
            by rw [dfsPushMem_other]; · exact hpar
               all_goals omega,
            k, by simp; omega, by rw [List.getElem_append_left hk]; exact hkeq,
            by rw [dfsPushMem_other]; · exact hfirst
               all_goals omega,
            fun j hj ↦ by rw [List.getElem_append_left (by omega)]; exact hmin j hj⟩
        · simp only [List.mem_singleton] at hvwn; subst hvwn
          rw [hreads.2.2.2.2.2.1, hreads.2.2.2.2.2.2.1, hreads.2.2.2.2.1, hw_child.vertexLength_eq,
            inst.hT.isAncestor_treeParent_of_isChild hw_child]
          refine ⟨rfl, rfl, emitted.length, by simp, by simp, rfl, fun j hj ↦ ?_⟩
          rw [List.getElem_append_left hj]
          exact fun h ↦ hw_not_em (h ▸ List.getElem_mem hj) }

private lemma dfsStep_spec (inst : TreeInstance) {w base : ℕ} (s_alloc1 : Memory.State)
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit17 : Fits w 17) (hfit_fr : Fits w (base + (14 * inst.n + 17)))
    (hoff : ∀ i ≤ inst.n, s_alloc1.mem (3 + i) = TreeInstance.csrOffset inst.adj i)
    (hedge : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_alloc1.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val)
    (hzero_end : s_alloc1.mem (3 * inst.n + 2) = 0)
    {stk : List (Fin inst.n × ℕ)} {emitted : List (Fin inst.n)} {s : Memory.State}
    (hstk_ne : stk ≠ []) (hinv : DfsInv inst base s_alloc1 stk emitted s) :
    let a : DfsArgs :=
      ⟨3, inst.n + 4, base + 16, base + 16 + 2 * inst.n, base + 16 + 4 * inst.n,
        base + 16 + 5 * inst.n, base + 16 + 10 * inst.n + 1, base + 16 + 11 * inst.n + 1,
        base + 16 + 12 * inst.n + 1, base + 16 + 13 * inst.n + 1⟩
    let p := dfsStep (a, (stk.length, emitted.length))
    DfsStepSafe w (a, (stk.length, emitted.length)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 17 ∧
    ∃ stk' emitted',
      (Memory.spec 0).clientResult s p = (stk'.length, emitted'.length) ∧
      stackRemSteps inst stk' + 1 = stackRemSteps inst stk ∧
      DfsInv inst base s_alloc1 stk' emitted' ((Memory.spec 0).clientState s p) := by
  have hn := inst.hn
  have htot := inst.csrOffset_total
  have hbase_big : 3 * inst.n + 2 ≤ base := by rw [inst.encode_length] at hbase_ge; omega
  have hlen_tour : emitted.length + (stackRemTour inst stk).length = 2 * inst.n - 1 := by
    have h := congrArg List.length hinv.tour_eq
    rw [List.length_append, inst.length_dfsTour_root] at h; exact h
  have helen_le : emitted.length ≤ 2 * inst.n - 1 := by omega
  have hstk_le : stk.length ≤ inst.n := isDfsStack_length_le_n inst hinv.stk_ok
  cases hstk_eq : stk with
  | nil => exact (hstk_ne hstk_eq).elim
  | cons topF rest =>
    rcases topF with ⟨u, idx⟩
    subst hstk_eq
    set top := ((u, idx) :: rest).length
    let top1 := top - 1
    have htop_pos : 1 ≤ top := by simp [top]
    have htop1_lt : top1 < top := by omega
    have hrev_last :
        ((u, idx) :: rest).reverse[top1]'(by simpa [top] using htop1_lt) = (u, idx) := by
      simp [top, top1]
    have htop_mem := hinv.stk_mem top1 htop1_lt
    dsimp only at htop_mem; rw [hrev_last] at htop_mem
    have hread_u : s.mem (base + 16 + 11 * inst.n + 1 + top1) = u.val := htop_mem.1
    have hread_ptr : s.mem (base + 16 + 12 * inst.n + 1 + top1) =
        TreeInstance.csrOffset inst.adj u.val + idx := htop_mem.2
    have hidx_le : idx ≤ (inst.adj u).length := by
      cases rest with
      | nil => exact hinv.stk_ok.2
      | cons _ _ => exact hinv.stk_ok.2.1
    have hu_in_em : u ∈ emitted := hinv.stk_in_emitted (u, idx) (by simp)
    have hu_vis := hinv.visited_mem u hu_in_em
    have hu_dep : s.mem (base + 16 + 5 * inst.n + u.val) = inst.T.vertexLength inst.s u := hu_vis.1
    have hu_par : s.mem (base + 16 + 10 * inst.n + 1 + u.val) =
        (inst.hT.treeParent inst.s u).val := hu_vis.2.1
    have hu_dep_lt : inst.T.vertexLength inst.s u < inst.n := inst.vertexLength_lt_n u
    have hu_lt := u.isLt
    have hread_endP : s.mem (3 + u.val + 1) =
        TreeInstance.csrOffset inst.adj u.val + (inst.adj u).length := by
      have h3 : 3 + u.val + 1 = 3 + (u.val + 1) := by omega
      rw [h3, hinv.frame _ (Or.inl (by omega)), hoff (u.val + 1) hu_lt,
        TreeInstance.csrOffset_succ inst.adj hu_lt]
    have hoff_u_le : TreeInstance.csrOffset inst.adj u.val + idx ≤ 2 * (inst.n - 1) := by
      have h1 := TreeInstance.csrOffset_mono inst.adj hu_lt
      rw [TreeInstance.csrOffset_succ inst.adj hu_lt] at h1
      have : (⟨u.val, hu_lt⟩ : Fin inst.n) = u := rfl
      rw [this] at h1; omega
    have hnb_bound :
        s.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + idx)) ≤ inst.n := by
      by_cases hlt_tot : TreeInstance.csrOffset inst.adj u.val + idx < 2 * (inst.n - 1)
      · have hex : ∀ m ≤ inst.n, ∀ k < TreeInstance.csrOffset inst.adj m,
            ∃ (v : Fin inst.n) (j : ℕ) (hj : j < (inst.adj v).length),
              TreeInstance.csrOffset inst.adj v.val + j = k := by
          intro m
          induction m with
          | zero => intro _ k hk; rw [TreeInstance.csrOffset_zero] at hk; omega
          | succ m ih =>
            intro hm k hk
            rw [TreeInstance.csrOffset_succ inst.adj hm] at hk
            by_cases hkm : k < TreeInstance.csrOffset inst.adj m
            · exact ih (Nat.le_of_succ_le hm) k hkm
            · exact ⟨⟨m, hm⟩, k - TreeInstance.csrOffset inst.adj m, by omega, by dsimp only; omega⟩
        obtain ⟨v, j, hj, hvj⟩ :=
          hex inst.n le_rfl (TreeInstance.csrOffset inst.adj u.val + idx) (by omega)
        rw [hinv.frame _ (Or.inl (by omega)), ← hvj, hedge v j hj]
        exact le_of_lt ((inst.adj v)[j]'hj).isLt
      · have hpeq : inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + idx) =
            3 * inst.n + 2 := by omega
        rw [hpeq, hinv.frame _ (Or.inl (by omega)), hzero_end]
        exact Nat.zero_le _
    have hread_p_lt : s.mem (base + 16 + 11 * inst.n + 1 + (top1 - 1)) < inst.n := by
      have hlt_prev : top1 - 1 < top := by omega
      have hm := hinv.stk_mem (top1 - 1) hlt_prev
      dsimp only at hm; rw [hm.1]
      exact (((u, idx) :: rest).reverse[top1 - 1]'(by simpa [top] using hlt_prev)).1.isLt
    set a : DfsArgs :=
      ⟨3, inst.n + 4, base + 16, base + 16 + 2 * inst.n, base + 16 + 4 * inst.n,
        base + 16 + 5 * inst.n, base + 16 + 10 * inst.n + 1, base + 16 + 11 * inst.n + 1,
        base + 16 + 12 * inst.n + 1, base + 16 + 13 * inst.n + 1⟩
    have hsafe : DfsStepSafe w (a, (top, emitted.length)) s :=
      dfsStepSafe_mk (a := a) (top := top) (eLen := emitted.length)
        hread_u hread_ptr hu_dep htop_pos (hfit17.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
        (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by omega))
        (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by dsimp only [a, top1] at hread_p_lt ⊢; omega))
        (hfit_fr.of_le (by dsimp only [a, top1] at hread_p_lt ⊢; omega))
        (hfit_fr.of_le (by dsimp only [a, top1] at hread_p_lt ⊢; omega))
        (by dsimp only [a]; omega) (by dsimp only [a]; omega)
    have hmc : memoryCost (dfsStep (a, (top, emitted.length))) s ≤ 17 :=
      dfsStep_cost_le a top emitted.length s
    by_cases hlt : idx < (inst.adj u).length
    · have hcond : TreeInstance.csrOffset inst.adj u.val + idx <
          TreeInstance.csrOffset inst.adj u.val + (inst.adj u).length := by omega
      let wn := (inst.adj u)[idx]'hlt
      have hwn_lt := wn.isLt
      have hread_w : (Function.update s.mem (base + 16 + 12 * inst.n + 1 + (top - 1))
          (TreeInstance.csrOffset inst.adj u.val + idx + 1))
          (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + idx)) = wn.val := by
        rw [Function.update_of_ne (by omega), hinv.frame _ (Or.inl (by omega)), hedge u idx hlt]
      have hread_pu : (Function.update s.mem (base + 16 + 12 * inst.n + 1 + (top - 1))
          (TreeInstance.csrOffset inst.adj u.val + idx + 1))
          (base + 16 + 10 * inst.n + 1 + u.val) = (inst.hT.treeParent inst.s u).val := by
        rw [Function.update_of_ne (by omega), hu_par]
      by_cases hne : wn ≠ inst.hT.treeParent inst.s u
      · have hne_v : wn.val ≠ (inst.hT.treeParent inst.s u).val := fun h ↦ hne (Fin.ext h)
        have hw_child : inst.hT.IsChild inst.s u wn := by
          rw [← inst.mem_children_iff, inst.children_eq_filter u]
          exact List.mem_filter.mpr ⟨List.getElem_mem hlt, by simp [hne]⟩
        have hrc := remChildren_drop_cons inst u hlt
        dsimp only at hrc; rw [ite_pos' hne] at hrc
        have htop_lt_n : top < inst.n := by
          have hd := isDfsStack_depth_eq inst hinv.stk_ok (u, idx) rfl
          change inst.T.vertexLength inst.s u + 1 = top at hd
          have := hw_child.vertexLength_eq; have := inst.vertexLength_lt_n wn; omega
        have helen_lt : emitted.length < 2 * inst.n - 1 := by
          have htour_pos : 0 < (stackRemTour inst ((u, idx) :: rest)).length := by
            cases rest <;> simp only [stackRemTour, frameRemTour, hrc, List.flatMap_cons,
              List.length_append, List.length_cons, List.length_nil] <;> omega
          omega
        have hread_du : (Function.update s.mem (base + 16 + 12 * inst.n + 1 + (top - 1))
            (TreeInstance.csrOffset inst.adj u.val + idx + 1))
            (base + 16 + 5 * inst.n + u.val) = inst.T.vertexLength inst.s u := by
          rw [Function.update_of_ne (by omega), hu_dep]
        have hread_ws :
            (Function.update (Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update s.mem (base + 16 + 12 * inst.n + 1 + (top - 1))
                (TreeInstance.csrOffset inst.adj u.val + idx + 1))
              (base + 16 + 10 * inst.n + 1 + wn.val) u.val)
              (base + 16 + 5 * inst.n + wn.val) (inst.T.vertexLength inst.s u + 1))
              (base + 16 + 4 * inst.n + wn.val) emitted.length)
              (base + 16 + 13 * inst.n + 1 + wn.val) emitted.length)
              (base + 16 + emitted.length) wn.val)
              (base + 16 + 2 * inst.n + emitted.length) (inst.T.vertexLength inst.s u + 1))
            (3 + wn.val) = TreeInstance.csrOffset inst.adj wn.val := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),
            hinv.frame _ (Or.inl (by omega)), hoff wn.val (le_of_lt hwn_lt)]
        have hws_le : TreeInstance.csrOffset inst.adj wn.val ≤ 2 * (inst.n - 1) :=
          (TreeInstance.csrOffset_mono inst.adj (le_of_lt hwn_lt)).trans (le_of_eq htot)
        obtain ⟨hvh, hres0, hst0⟩ :=
          dfsStep_push_exec (w := w) (a := a) (top := top) (eLen := emitted.length)
            hread_u hread_ptr hread_endP hcond hread_w hread_pu hne_v hread_du hread_ws
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
        have hres : (Memory.spec 0).clientResult s (dfsStep (a, (top, emitted.length))) =
            (((wn, 0) :: (u, idx + 1) :: rest).length, (emitted ++ [wn]).length) :=
          hres0.trans (by simp [top])
        have hst : (Memory.spec 0).clientState s (dfsStep (a, (top, emitted.length))) =
            ⟨dfsPushMem s.mem base inst.n top1 top emitted.length u.val wn.val
              (inst.T.vertexLength inst.s u) (TreeInstance.csrOffset inst.adj u.val + idx + 1)
              (TreeInstance.csrOffset inst.adj wn.val), s.frontier⟩ := hst0
        refine ⟨hsafe, hvh, hmc, (wn, 0) :: (u, idx + 1) :: rest, emitted ++ [wn], hres, ?_, ?_⟩
        · simp only [stackRemSteps, List.map_cons, List.sum_cons]
          rw [frameRemSteps_zero_nonroot inst hw_child.ne_root]
          unfold frameRemSteps; rw [hrc]
          simp only [List.map_cons, List.sum_cons]
          dsimp only [wn]; omega
        · rw [hst]
          exact dfsStep_push_inv inst s_alloc1 hinv hlt hne
      · push Not at hne
        have hrc := remChildren_drop_cons inst u hlt
        dsimp only at hrc; rw [ite_neg' (by intro h; exact h hne)] at hrc
        obtain ⟨hvh, hres0, hst0⟩ :=
          dfsStep_skip_exec (w := w) (a := a) (top := top) (eLen := emitted.length)
            hread_u hread_ptr hread_endP hcond hread_w hread_pu (congrArg Fin.val hne)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (hfit_fr.of_le (by omega))
        have hres : (Memory.spec 0).clientResult s (dfsStep (a, (top, emitted.length))) =
            (((u, idx + 1) :: rest).length, emitted.length) := hres0.trans (by simp [top])
        have hst : (Memory.spec 0).clientState s (dfsStep (a, (top, emitted.length))) =
            ⟨Function.update s.mem (base + 16 + 12 * inst.n + 1 + top1)
              (TreeInstance.csrOffset inst.adj u.val + idx + 1), s.frontier⟩ := hst0
        refine ⟨hsafe, hvh, hmc, (u, idx + 1) :: rest, emitted, hres, ?_, ?_⟩
        · simp only [stackRemSteps, List.map_cons, List.sum_cons]
          unfold frameRemSteps; rw [hrc]; omega
        · rw [hst]
          refine
            { frontier_eq := hinv.frontier_eq
              frame := fun x hx ↦ by
                dsimp only
                rw [Function.update_of_ne (by rcases hx with h | ⟨_, _⟩ | h <;> omega)]
                exact hinv.frame x hx
              tour_eq := by
                rw [← hinv.tour_eq]
                cases rest <;> simp only [stackRemTour, frameRemTour, hrc]
              emitted_pos := hinv.emitted_pos
              stk_ok := by
                cases rest with
                | nil => exact ⟨hinv.stk_ok.1, by omega⟩
                | cons _ _ => exact ⟨hinv.stk_ok.1, by omega, hinv.stk_ok.2.2⟩
              stk_mem := fun i hi ↦ by
                dsimp only
                by_cases hiu : i = top1
                · subst hiu
                  have hget : (((u, idx + 1) :: rest).reverse[top1]'(by
                      simp only [List.length_reverse]; exact hi)) = (u, idx + 1) :=
                    reverse_cons_getElem_last (u, idx + 1) rest (by simp [top, top1])
                  rw [hget]; dsimp only
                  exact ⟨by rw [Function.update_of_ne (by omega)]; exact hread_u,
                    by rw [Function.update_self]; omega⟩
                · have hip : i < rest.length := by simp [top, top1] at hi hiu; omega
                  have hget : (((u, idx + 1) :: rest).reverse[i]'(by
                      simp only [List.length_reverse]; exact hi)) =
                      ((u, idx) :: rest).reverse[i]'(by
                        simp only [List.length_reverse]; exact hi) := by
                    rw [reverse_cons_getElem_lt (u, idx + 1) rest hip,
                      reverse_cons_getElem_lt (u, idx) rest hip]
                  rw [hget]
                  have hm := hinv.stk_mem i hi
                  dsimp only at hm
                  have hi_lt_n : i < inst.n := by have : top = rest.length + 1 := rfl; omega
                  have hne_i : i ≠ top - 1 := hiu
                  exact ⟨by rw [Function.update_of_ne (by omega)]; exact hm.1,
                    by rw [Function.update_of_ne (by omega)]; exact hm.2⟩
              euler_mem := fun k hk ↦ by
                dsimp only
                have hm := hinv.euler_mem k hk
                exact ⟨by rw [Function.update_of_ne (by omega)]; exact hm.1,
                  by rw [Function.update_of_ne (by omega)]; exact hm.2⟩
              stk_in_emitted := fun f hf ↦ by
                rcases List.mem_cons.mp hf with rfl | hfr
                · exact hu_in_em
                · exact hinv.stk_in_emitted f (List.mem_cons_of_mem _ hfr)
              not_emitted := fun f hf c hc x hx ↦ by
                rcases List.mem_cons.mp hf with rfl | hfr
                · exact hinv.not_emitted (u, idx) (by simp) c (hrc.symm ▸ hc) x hx
                · exact hinv.not_emitted f (List.mem_cons_of_mem _ hfr) c hc x hx
              visited_mem := fun v hv ↦ by
                dsimp only
                have hv_lt := v.isLt
                obtain ⟨hdep, hpar, k, hk, hkeq, hfirst, hmin⟩ := hinv.visited_mem v hv
                exact ⟨by rw [Function.update_of_ne (by omega)]; exact hdep,
                  by rw [Function.update_of_ne (by omega)]; exact hpar,
                  k, hk, hkeq, by rw [Function.update_of_ne (by omega)]; exact hfirst, hmin⟩ }
    · have hidx_eq : idx = (inst.adj u).length := by omega
      have hcond : ¬ TreeInstance.csrOffset inst.adj u.val + idx <
          TreeInstance.csrOffset inst.adj u.val + (inst.adj u).length := by omega
      have hrc_nil : remChildren inst u idx = [] := by
        unfold remChildren; rw [hidx_eq, List.drop_length]; rfl
      cases rest with
      | nil =>
        have htop1_0 : ¬ 0 < top1 := by simp [top, top1]
        obtain ⟨hvh, hres0, hst⟩ :=
          dfsStep_finish_exec (w := w) (a := a) (top := top) (eLen := emitted.length)
            hread_u hread_ptr hread_endP hcond htop1_0
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
        have hres : (Memory.spec 0).clientResult s (dfsStep (a, (top, emitted.length))) =
            (([] : List (Fin inst.n × ℕ)).length, emitted.length) := hres0
        refine ⟨hsafe, hvh, hmc, [], emitted, hres, ?_, ?_⟩
        · simp only [stackRemSteps, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
          unfold frameRemSteps; rw [hrc_nil, hidx_eq]; simp
        · rw [hst]
          exact
            { frontier_eq := hinv.frontier_eq
              frame := hinv.frame
              tour_eq := by
                have := hinv.tour_eq
                simp only [stackRemTour, frameRemTour, hrc_nil, List.flatMap_nil] at this ⊢
                exact this
              emitted_pos := hinv.emitted_pos
              stk_ok := trivial
              stk_mem := fun _ hi ↦ by simp at hi
              euler_mem := hinv.euler_mem
              stk_in_emitted := fun _ h ↦ by simp at h
              not_emitted := fun _ h ↦ by simp at h
              visited_mem := hinv.visited_mem }
      | cons pF tail =>
        rcases pF with ⟨p, idx_p⟩
        have hp_lt := p.isLt
        have htop1_pos : 0 < top1 := by simp [top, top1]
        have hprev_lt : top1 - 1 < top := by omega
        have hrev_prev :
            ((u, idx) :: (p, idx_p) :: tail).reverse[top1 - 1]'(by
              simp only [List.length_reverse]; exact hprev_lt) = (p, idx_p) := by
          rw [reverse_cons_getElem_lt (u, idx) ((p, idx_p) :: tail) (by simp [top, top1]),
            reverse_cons_getElem_last (p, idx_p) tail (by simp [top, top1])]
        have hp_mem := hinv.stk_mem (top1 - 1) hprev_lt
        dsimp only at hp_mem; rw [hrev_prev] at hp_mem
        have hread_p : s.mem (base + 16 + 11 * inst.n + 1 + (top1 - 1)) = p.val := hp_mem.1
        have hp_in_em : p ∈ emitted := hinv.stk_in_emitted (p, idx_p) (by simp)
        have hread_dp : s.mem (base + 16 + 5 * inst.n + p.val) = inst.T.vertexLength inst.s p :=
          (hinv.visited_mem p hp_in_em).1
        have hdp_lt : inst.T.vertexLength inst.s p < inst.n := inst.vertexLength_lt_n p
        have helen_lt : emitted.length < 2 * inst.n - 1 := by
          have htour_pos : 0 < (stackRemTour inst ((u, idx) :: (p, idx_p) :: tail)).length := by
            simp only [stackRemTour, List.length_append, List.length_cons, List.length_nil]; omega
          omega
        obtain ⟨hvh, hres0, hst0⟩ :=
          dfsStep_pop_exec (w := w) (a := a) (top := top) (eLen := emitted.length)
            hread_u hread_ptr hread_endP hcond htop1_pos hread_p hread_dp
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
        have hres : (Memory.spec 0).clientResult s (dfsStep (a, (top, emitted.length))) =
            (((p, idx_p) :: tail).length, (emitted ++ [p]).length) :=
          hres0.trans (by simp [top])
        have hst : (Memory.spec 0).clientState s (dfsStep (a, (top, emitted.length))) =
            ⟨dfsPopMem s.mem base inst.n emitted.length p.val (inst.T.vertexLength inst.s p),
             s.frontier⟩ := hst0
        refine ⟨hsafe, hvh, hmc, (p, idx_p) :: tail, emitted ++ [p], hres, ?_, ?_⟩
        · simp only [stackRemSteps, List.map_cons, List.sum_cons]
          unfold frameRemSteps; rw [hrc_nil, hidx_eq]; simp; omega
        · rw [hst]
          refine
            { frontier_eq := hinv.frontier_eq
              frame := fun x hx ↦ by
                dsimp only
                rw [dfsPopMem_other (by rcases hx with h | ⟨_, _⟩ | h <;> omega)
                  (by rcases hx with h | ⟨_, _⟩ | h <;> omega)
                  (by rcases hx with h | ⟨_, _⟩ | h <;> omega)]
                exact hinv.frame x hx
              tour_eq := by
                have := hinv.tour_eq
                simp only [stackRemTour, frameRemTour, hrc_nil, List.flatMap_nil,
                  List.nil_append] at this
                simpa [List.append_assoc] using this
              emitted_pos := by simp
              stk_ok := hinv.stk_ok.2.2
              stk_mem := fun i hi ↦ by
                dsimp only
                have hilt : i < top := by simp [top] at hi ⊢; omega
                have hget : (((p, idx_p) :: tail).reverse[i]'(by
                    simp only [List.length_reverse]; exact hi)) =
                    ((u, idx) :: (p, idx_p) :: tail).reverse[i]'(by
                      simp only [List.length_reverse]; exact hilt) := by
                  symm; exact reverse_cons_getElem_lt (u, idx) ((p, idx_p) :: tail) hi
                rw [hget]
                have hm := hinv.stk_mem i hilt
                dsimp only at hm
                exact ⟨by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hm.1,
                  by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hm.2⟩
              euler_mem := fun k hk ↦ by
                dsimp only
                by_cases hkl : k < emitted.length
                · rw [List.getElem_append_left hkl]
                  have hm := hinv.euler_mem k hkl
                  exact ⟨by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hm.1,
                    by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hm.2⟩
                · have hkeq : k = emitted.length := by simp at hk; omega
                  subst hkeq
                  have hget : (emitted ++ [p])[emitted.length]'hk = p := by simp
                  rw [hget]
                  unfold dfsPopMem
                  exact ⟨by rw [Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), Function.update_self],
                    by rw [Function.update_of_ne (by omega), Function.update_self]⟩
              stk_in_emitted := fun f hf ↦
                List.mem_append_left _ (hinv.stk_in_emitted f (List.mem_cons_of_mem _ hf))
              not_emitted := fun f hf c hc x hx ↦ by
                rcases List.mem_append.mp hx with hxem | hxp
                · exact hinv.not_emitted f (List.mem_cons_of_mem _ hf) c hc x hxem
                · simp only [List.mem_singleton] at hxp; rw [hxp]
                  exact hinv.not_emitted f (List.mem_cons_of_mem _ hf) c hc p hp_in_em
              visited_mem := fun v hv ↦ by
                dsimp only
                have hv_lt := v.isLt
                have hvem : v ∈ emitted := by
                  rcases List.mem_append.mp hv with h | h
                  · exact h
                  · simp only [List.mem_singleton] at h; exact h ▸ hp_in_em
                obtain ⟨hdep, hpar, k, hk, hkeq, hfirst, hmin⟩ := hinv.visited_mem v hvem
                exact ⟨by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hdep,
                  by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hpar,
                  k, by simp; omega, by rw [List.getElem_append_left hk]; exact hkeq,
                  by rw [dfsPopMem_other (by omega) (by omega) (by omega)]; exact hfirst,
                  fun j hj ↦ by rw [List.getElem_append_left (by omega)]; exact hmin j hj⟩ }

private lemma dfs_loop_spec (inst : TreeInstance) {w base : ℕ} (s_alloc1 : Memory.State)
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit17 : Fits w 17) (hfit_fr : Fits w (base + (14 * inst.n + 17)))
    (hoff : ∀ i ≤ inst.n, s_alloc1.mem (3 + i) = TreeInstance.csrOffset inst.adj i)
    (hedge : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_alloc1.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val)
    (hzero_end : s_alloc1.mem (3 * inst.n + 2) = 0) :
    let a : DfsArgs :=
      ⟨3, inst.n + 4, base + 16, base + 16 + 2 * inst.n, base + 16 + 4 * inst.n,
        base + 16 + 5 * inst.n, base + 16 + 10 * inst.n + 1, base + 16 + 11 * inst.n + 1,
        base + 16 + 12 * inst.n + 1, base + 16 + 13 * inst.n + 1⟩
    ∀ (steps : ℕ) (stk : List (Fin inst.n × ℕ)) (emitted : List (Fin inst.n)) (s : Memory.State),
      stackRemSteps inst stk = steps →
      DfsInv inst base s_alloc1 stk emitted s →
      let p := iterate dfsStep a steps (stk.length, emitted.length)
      iterationSafe dfsStep DfsStepSafe w a steps (stk.length, emitted.length) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 17 * steps ∧
      ∃ emitted',
        DfsInv inst base s_alloc1 [] emitted' ((Memory.spec 0).clientState s p) := by
  dsimp only
  intro steps
  induction steps with
  | zero =>
    intro stk emitted s hrem hinv
    have hnil : stk = [] := (stackRemSteps_eq_zero_iff inst stk).mp hrem
    subst hnil
    exact ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero],
      emitted, hinv⟩
  | succ m ih =>
    intro stk emitted s hrem hinv
    have hne : stk ≠ [] := fun h ↦ by
      have := (stackRemSteps_eq_zero_iff inst stk).mpr h; omega
    obtain ⟨hsafe, hvh, hmc, stk', emitted', hres, hdec, hinv'⟩ :=
      dfsStep_spec inst s_alloc1 hbase_ge hfit17 hfit_fr hoff hedge hzero_end hne hinv
    have hrem' : stackRemSteps inst stk' = m := by omega
    obtain ⟨his', hvh', hmc', emittedF, hinvF⟩ := ih stk' emitted' _ hrem' hinv'
    refine ⟨⟨hsafe, by rw [hres]; exact his'⟩,
      validHistory_bind_step hvh (by rw [hres]; exact hvh'), ?_, emittedF, ?_⟩
    · rw [memoryCost_iterate_succ, hres]; omega
    · rw [clientState_iterate_succ, hres]; exact hinvF

/-! ### Phase 2: Floor-Log Table `lg[1..E]` -/

private lemma lg_loop_spec {w bLg E : ℕ} (hfit2 : Fits w 2) (hfit_end : Fits w (bLg + E + 1)) :
    ∀ (rem i : ℕ) (s : Memory.State),
      2 ≤ i → i + rem = E + 1 → bLg + E < s.frontier →
      (∀ k, 1 ≤ k → k < i → s.mem (bLg + k) = Nat.log 2 k) →
      let p := iterate lgStep bLg rem i
      iterationSafe lgStep LgStepSafe w bLg rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 2 * rem ∧
      ((Memory.spec 0).clientState s p).frontier = s.frontier ∧
      (∀ x, x < bLg + i ∨ bLg + E < x → ((Memory.spec 0).clientState s p).mem x = s.mem x) ∧
      (∀ k, 1 ≤ k → k ≤ E → ((Memory.spec 0).clientState s p).mem (bLg + k) = Nat.log 2 k) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hi hsum hfr hlg
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero],
      rfl, fun _ _ ↦ rfl, fun k hk1 hk2 ↦ hlg k hk1 (by omega)⟩
  | succ m ih =>
    intro i s hi hsum hfr hlg
    have hi_le : i ≤ E := by omega
    have hhalf_pos : 1 ≤ i / 2 := by omega
    have hhalf_lt : i / 2 < i := Nat.div_lt_self (by omega) (by omega)
    have hread : s.mem (bLg + i / 2) = Nat.log 2 (i / 2) := hlg (i / 2) hhalf_pos hhalf_lt
    have hlog_eq : Nat.log 2 (i / 2) + 1 = Nat.log 2 i := by
      symm
      rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
      have h1 : 2 ^ Nat.log 2 (i / 2) ≤ i / 2 := Nat.pow_log_le_self 2 (by omega)
      have h2 : i / 2 < 2 ^ (Nat.log 2 (i / 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (i / 2)
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hlog_le : Nat.log 2 i ≤ i := Nat.log_le_self 2 i
    have hsafe : LgStepSafe w (bLg, i) s :=
      lgStepSafe_mk hread hfit2 (hfit_end.of_le (by omega)) (hfit_end.of_le (by omega))
        (hfit_end.of_le (by omega)) (hfit_end.of_le (by omega))
    obtain ⟨hvh1, hst1_raw, hres1, hmc1_eq⟩ :=
      lgStep_exec (w := w) hread (by omega) (by omega) (hfit_end.of_le (by omega))
    have hmc1 : memoryCost (lgStep (bLg, i)) s ≤ 2 := by omega
    have hst1 : (Memory.spec 0).clientState s (lgStep (bLg, i)) =
        ⟨Function.update s.mem (bLg + i) (Nat.log 2 i), s.frontier⟩ := by
      rw [hst1_raw, hlog_eq]
    set s1 := (Memory.spec 0).clientState s (lgStep (bLg, i))
    obtain ⟨his', hvh', hmc', hfr', hframe', hlg'⟩ := ih (i + 1) s1 (by omega) (by omega)
      (by rw [hst1]; exact hfr) (fun k hk1 hk2 ↦ by
        rw [hst1]; dsimp only
        by_cases hki : k = i
        · subst hki; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hlg k hk1 (by omega))
    refine ⟨⟨hsafe, by rw [hres1]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1]; exact hvh'), ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1]
      change memoryCost (lgStep (bLg, i)) s + memoryCost (iterate lgStep bLg m (i + 1)) s1 ≤ _
      omega
    · rw [clientState_iterate_succ, hres1, hfr', hst1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, hframe' x (by omega), hst1]
      dsimp only
      rw [Function.update_of_ne (by omega)]
    · intro k hk1 hk2
      rw [clientState_iterate_succ, hres1]
      exact hlg' k hk1 hk2

/-! ### Combined Phase 1+2 (`dfsAndLgProg`) Specification -/

theorem dfsAndLgProg_spec (inst : TreeInstance) {w base : ℕ} (s_alloc1 : Memory.State)
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit17 : Fits w 17) (hfit_fr : Fits w (base + (14 * inst.n + 17)))
    (hfr_eq : s_alloc1.frontier = base + (14 * inst.n + 17))
    (hoff : ∀ i ≤ inst.n, s_alloc1.mem (3 + i) = TreeInstance.csrOffset inst.adj i)
    (hedge : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_alloc1.mem (inst.n + 4 + (TreeInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val)
    (hzero_end : s_alloc1.mem (3 * inst.n + 2) = 0) :
    let a : PreArgs := ⟨inst.n, inst.s.val⟩
    let p := dfsAndLgProg (a, base)
    let s_lg := (Memory.spec 0).clientState s_alloc1 p
    DfsAndLgSafe w (a, base) s_alloc1 ∧
    (Memory.spec w).ValidHistory s_alloc1 ((Memory.spec w).clientHistory s_alloc1 p) ∧
    memoryCost p s_alloc1 ≤ 55 * inst.n + 12 ∧
    (Memory.spec 0).clientResult s_alloc1 p = Nat.log 2 inst.eulerLen ∧
    s_lg.frontier = base + (14 * inst.n + 17) ∧
    (∀ x, x < base + 16 ∨ (base + 16 + 8 * inst.n + 1 ≤ x ∧ x < base + 16 + 10 * inst.n + 1) ∨
      base + 14 * inst.n + 17 ≤ x → s_lg.mem x = s_alloc1.mem x) ∧
    (∀ k : Fin inst.eulerLen, s_lg.mem (base + 16 + k.val) = (inst.euler k).val) ∧
    (∀ k : Fin inst.eulerLen, s_lg.mem (base + 16 + 2 * inst.n + k.val) = inst.edepth k) ∧
    (∀ v : Fin inst.n, s_lg.mem (base + 16 + 4 * inst.n + v.val) = inst.firstIdx v) ∧
    (∀ v : Fin inst.n, s_lg.mem (base + 16 + 5 * inst.n + v.val) =
      inst.T.vertexLength inst.s v) ∧
    (∀ k, 1 ≤ k → k ≤ inst.eulerLen → s_lg.mem (base + 16 + 6 * inst.n + k) = Nat.log 2 k) := by
  have hn := inst.hn
  have hs_lt := inst.s.isLt
  have htot := inst.csrOffset_total
  have hbase_big : 3 * inst.n + 2 ≤ base := by rw [inst.encode_length] at hbase_ge; omega
  have hE_pos : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hread_sStart : s_alloc1.mem (3 + inst.s.val) = TreeInstance.csrOffset inst.adj inst.s.val :=
    hoff inst.s.val (le_of_lt hs_lt)
  have hsStart_le : TreeInstance.csrOffset inst.adj inst.s.val ≤ 2 * (inst.n - 1) :=
    (TreeInstance.csrOffset_mono inst.adj (le_of_lt hs_lt)).trans (le_of_eq htot)
  let s_init : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s_alloc1.mem
        (base + 16) inst.s.val)
        (base + 16 + 2 * inst.n) 0)
        (base + 16 + 4 * inst.n + inst.s.val) 0)
        (base + 16 + 13 * inst.n + 1 + inst.s.val) 0)
        (base + 16 + 5 * inst.n + inst.s.val) 0)
        (base + 16 + 10 * inst.n + 1 + inst.s.val) inst.s.val)
        (base + 16 + 11 * inst.n + 1) inst.s.val)
        (base + 16 + 12 * inst.n + 1) (s_alloc1.mem (3 + inst.s.val)),
     s_alloc1.frontier⟩
  have hinv0 : DfsInv inst base s_alloc1 [(inst.s, 0)] [inst.s] s_init := by
    refine
      { frontier_eq := hfr_eq
        frame := fun x hx ↦ by
          dsimp only [s_init]
          repeat rw [Function.update_of_ne (by rcases hx with h | ⟨_, _⟩ | h <;> omega)]
        tour_eq := by
          rw [inst.dfsTour_eq inst.s]
          simp only [stackRemTour, frameRemTour, remChildren, List.drop_zero, List.singleton_append]
          rw [← inst.children_eq_filter inst.s]
        emitted_pos := by simp
        stk_ok := ⟨rfl, Nat.zero_le _⟩
        stk_mem := fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          dsimp only [s_init]
          simp only [List.reverse_singleton, List.getElem_singleton, Nat.add_zero]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_self, hread_sStart]⟩
        euler_mem := fun k hk ↦ by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          dsimp only [s_init]
          simp only [List.getElem_singleton, Nat.add_zero, vertexLength_self]
          exact ⟨by repeat rw [Function.update_of_ne (by omega)]
                    rw [Function.update_self],
            by repeat rw [Function.update_of_ne (by omega)]
               rw [Function.update_self]⟩
        stk_in_emitted := fun f hf ↦ by simp only [List.mem_singleton] at hf; rw [hf]; simp
        not_emitted := fun f hf c hc x hx ↦ by
          simp only [List.mem_singleton] at hf hx; subst hf; subst hx
          have hsc := mem_remChildren_isChild inst hc
          intro hcs
          exact hsc.ne (inst.hT.isAncestor_antisymm hsc.isAncestor hcs)
        visited_mem := fun v hv ↦ by
          simp only [List.mem_singleton] at hv; subst hv
          dsimp only [s_init]
          exact ⟨by repeat rw [Function.update_of_ne (by omega)]
                    rw [Function.update_self, vertexLength_self],
            by repeat rw [Function.update_of_ne (by omega)]
               rw [Function.update_self, inst.hT.treeParent_root],
            0, by simp, rfl,
            by repeat rw [Function.update_of_ne (by omega)]
               rw [Function.update_self],
            fun j hj ↦ by omega⟩ }
  have hrem0 : stackRemSteps inst [(inst.s, 0)] = 3 * inst.n - 2 := by
    simp only [stackRemSteps, List.map_singleton, List.sum_singleton, frameRemSteps_zero_root]
  obtain ⟨hdfs_safe, hdfs_vh, hdfs_mc, emittedF, hinvF⟩ :=
    dfs_loop_spec inst s_alloc1 hbase_ge hfit17 hfit_fr hoff hedge hzero_end
      (3 * inst.n - 2) [(inst.s, 0)] [inst.s] s_init hrem0 hinv0
  simp only [List.length_singleton] at hdfs_safe hdfs_vh hdfs_mc hinvF
  have hemF_eq : emittedF = inst.dfsTour inst.s := by
    have := hinvF.tour_eq; simpa [stackRemTour] using this
  let s_dfs := (Memory.spec 0).clientState s_init (iterate dfsStep
    ⟨3, inst.n + 4, base + 16, base + 16 + 2 * inst.n, base + 16 + 4 * inst.n,
      base + 16 + 5 * inst.n, base + 16 + 10 * inst.n + 1, base + 16 + 11 * inst.n + 1,
      base + 16 + 12 * inst.n + 1, base + 16 + 13 * inst.n + 1⟩ (3 * inst.n - 2) (1, 1))
  let s_lg0 : Memory.State :=
    ⟨Function.update s_dfs.mem (base + 16 + 6 * inst.n + 1) 0, s_dfs.frontier⟩
  obtain ⟨hlg_safe, hlg_vh, hlg_mc, hlg_fr, hlg_frame, hlg_vals⟩ :=
    lg_loop_spec (w := w) (bLg := base + 16 + 6 * inst.n) (E := inst.eulerLen)
      (hfit17.of_le (by omega)) (hfit_fr.of_le (by rw [inst.eulerLen_eq]; omega))
      (inst.eulerLen - 1) 2 s_lg0 le_rfl (by omega)
      (by dsimp only [s_lg0]; rw [hinvF.frontier_eq, inst.eulerLen_eq]; omega)
      (fun k hk1 hk2 ↦ by
        have hk1' : k = 1 := by omega
        subst hk1'; dsimp only [s_lg0]; rw [Function.update_self]; simp)
  let s_lg := (Memory.spec 0).clientState s_lg0
    (iterate lgStep (base + 16 + 6 * inst.n) (inst.eulerLen - 1) 2)
  obtain ⟨hvh_all, hst_all0, hres_raw, hmc_all0⟩ :=
    dfsAndLgProg_exec (w := w) (n := inst.n) (s := inst.s.val) (base := base)
      (s_alloc1 := s_alloc1) hfit17 hfit_fr hfr_eq hn hs_lt hbase_big
      (hfit_fr.of_le (by rw [hread_sStart]; omega)) hdfs_vh hinvF.frontier_eq hlg_vh hlg_fr
  have hst_all : (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (⟨inst.n, inst.s.val⟩, base)) =
      s_lg := hst_all0
  have hmc_all : memoryCost (dfsAndLgProg (⟨inst.n, inst.s.val⟩, base)) s_alloc1 =
      11 + memoryCost (iterate dfsStep
        ⟨3, inst.n + 4, base + 16, base + 16 + 2 * inst.n, base + 16 + 4 * inst.n,
          base + 16 + 5 * inst.n, base + 16 + 10 * inst.n + 1, base + 16 + 11 * inst.n + 1,
          base + 16 + 12 * inst.n + 1, base + 16 + 13 * inst.n + 1⟩ (3 * inst.n - 2) (1, 1))
        s_init +
        memoryCost (iterate lgStep (base + 16 + 6 * inst.n) (inst.eulerLen - 1) 2) s_lg0 := hmc_all0
  have hres_all :
      (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (⟨inst.n, inst.s.val⟩, base)) =
        Nat.log 2 inst.eulerLen := hres_raw.trans (hlg_vals inst.eulerLen hE_pos le_rfl)
  refine ⟨⟨hn, hs_lt, hfit17, hfit_fr, hdfs_safe, hlg_safe⟩, hvh_all, ?_, hres_all, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hmc_all, inst.eulerLen_eq]
    rw [inst.eulerLen_eq] at hlg_mc
    dsimp only [s_init, s_lg0] at hdfs_mc hlg_mc ⊢; omega
  · rw [hst_all, hlg_fr]; exact hinvF.frontier_eq
  · intro x hx
    rw [hst_all, hlg_frame x (by
      rw [inst.eulerLen_eq]; rcases hx with h | ⟨_, _⟩ | h <;> omega)]
    dsimp only [s_lg0]
    rw [Function.update_of_ne (by rcases hx with h | ⟨_, _⟩ | h <;> omega)]
    exact hinvF.frame x (by rcases hx with h | ⟨_, _⟩ | h <;> omega)
  · intro k
    have hk : k.val < emittedF.length := by rw [hemF_eq, inst.length_dfsTour_root]; exact k.isLt
    have hk_lt : k.val < 2 * inst.n - 1 := k.isLt
    rw [hst_all, hlg_frame _ (Or.inl (by omega))]
    dsimp only [s_lg0]
    rw [Function.update_of_ne (by omega)]
    have hm := (hinvF.euler_mem k.val hk).1
    rw [hm, inst.euler_eq_getElem k]
    congr 1; simp [hemF_eq]
  · intro k
    have hk : k.val < emittedF.length := by rw [hemF_eq, inst.length_dfsTour_root]; exact k.isLt
    have hk_lt : k.val < 2 * inst.n - 1 := k.isLt
    rw [hst_all, hlg_frame _ (Or.inl (by omega))]
    dsimp only [s_lg0]
    rw [Function.update_of_ne (by omega)]
    have hm := (hinvF.euler_mem k.val hk).2
    rw [hm, inst.edepth_eq k, inst.euler_eq_getElem k]
    congr 1; simp [hemF_eq]
  · intro v
    have hv_mem : v ∈ emittedF := by
      rw [hemF_eq, inst.mem_dfsTour_iff]; exact inst.hT.isAncestor_root inst.s v
    obtain ⟨_, _, k, hk, hkeq, hfirst, hmin⟩ := hinvF.visited_mem v hv_mem
    have hkE : k < inst.eulerLen := by rw [hemF_eq, inst.length_dfsTour_root] at hk; exact hk
    have hfirst_eq : inst.firstIdx v = k := by
      refine inst.firstIdx_eq_of_euler v ⟨k, hkE⟩ ?_ ?_
      · rw [inst.euler_eq_getElem]; simpa [hemF_eq] using hkeq
      · intro j hj
        rw [inst.euler_eq_getElem]
        have := hmin j.val hj
        simpa [hemF_eq] using this
    rw [hst_all, hlg_frame _ (Or.inl (by have := v.isLt; omega))]
    dsimp only [s_lg0]
    rw [Function.update_of_ne (by have := v.isLt; omega)]
    rw [hfirst, hfirst_eq]
  · intro v
    have hv_mem : v ∈ emittedF := by
      rw [hemF_eq, inst.mem_dfsTour_iff]; exact inst.hT.isAncestor_root inst.s v
    rw [hst_all, hlg_frame _ (Or.inl (by have := v.isLt; omega))]
    dsimp only [s_lg0]
    rw [Function.update_of_ne (by have := v.isLt; omega)]
    exact (hinvF.visited_mem v hv_mem).1
  · intro k hk1 hk2
    rw [hst_all]
    exact hlg_vals k hk1 hk2

end

end Papers.arxiv_2411_11049.BfcInternal
