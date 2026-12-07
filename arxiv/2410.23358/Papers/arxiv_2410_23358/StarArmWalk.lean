module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SimplyLacedStarEnum

/-!
# Walk and Arm-Tracing Lemmas for Star-Shaped Trees (§4)

This module provides graph-theoretic walk, cycle, degree, and unbranched arm-tracing
infrastructure for simply-laced trees and star-shaped fission graphs in §4 of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

private theorem walk_last_step {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hne : x ≠ y) :
    ∃ a : V, a ∈ p.support ∧ G.Adj y a ∧ s(a, y) ∈ p.edges := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons x z y hxz p' ih =>
    rcases eq_or_ne z y with rfl | hzy
    · refine ⟨x, ?_, hxz.symm, ?_⟩
      · simp [SimpleGraph.Walk.support_cons]
      · simp [SimpleGraph.Walk.edges_cons]
    · obtain ⟨a, ha_sup, ha_adj, ha_edg⟩ := ih hzy
      refine ⟨a, List.mem_cons_of_mem x ha_sup, ha_adj, ?_⟩
      simp [SimpleGraph.Walk.edges_cons, ha_edg]

private theorem walk_split_at {V : Type*} {G : SimpleGraph V} {v : V} {x y : V}
    (p : G.Walk x y) (hv : v ∈ p.support) :
    ∃ (p₁ : G.Walk x v) (p₂ : G.Walk v y), p.edges = p₁.edges ++ p₂.edges ∧
      p₁.support ⊆ p.support ∧ p₂.support ⊆ p.support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨.nil, .nil, rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  | @cons x z y hxz p' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · refine ⟨.nil, .cons hxz p', rfl, ?_, fun _ h ↦ h⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      simp
    · obtain ⟨p₁, p₂, he, hs₁, hs₂⟩ := ih hv'
      exact ⟨.cons hxz p₁, p₂, by simp [SimpleGraph.Walk.edges_cons, he],
        fun w hw ↦ by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
          rcases hw with rfl | hw
          · exact Or.inl rfl
          · exact Or.inr (hs₁ hw),
        fun w hw ↦ List.mem_cons_of_mem x (hs₂ hw)⟩

/-- Every nonempty list of natural numbers attains its maximum at an element. -/
theorem exists_max_mem_of_ne_nil :
    ∀ {l : List ℕ}, l ≠ [] → ∃ M ∈ l, ∀ x ∈ l, x ≤ M
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.mpr rfl, fun _ hx ↦ by
      rw [List.mem_singleton] at hx; omega⟩
  | a :: b :: l, _ => by
    obtain ⟨M, hM_mem, hM_max⟩ := exists_max_mem_of_ne_nil (l := b :: l) (List.cons_ne_nil _ _)
    rcases Nat.le_total a M with haM | hMa
    · refine ⟨M, List.mem_cons_of_mem a hM_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact haM
      · exact hM_max x hx'
    · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (hM_max x hx').trans hMa

/-- Every vertex on a cycle has at least two distinct neighbors on that cycle. -/
theorem walk_isCycle_exists_two_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u u} (hw : w.IsCycle) (hv : v ∈ w.support) :
    ∃ a b : V, a ∈ w.support ∧ b ∈ w.support ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  rcases eq_or_ne v u with rfl | hvu
  · rcases w with _ | @⟨_, a, y, hva, hay⟩
    · exact absurd rfl hw.ne_nil
    · have ha_ne : a ≠ v := G.ne_of_adj hva.symm
      obtain ⟨b, hb_sup, hb_adj, hb_edg⟩ := walk_last_step hay ha_ne
      refine ⟨a, b, ?_, List.mem_cons_of_mem v hb_sup, ?_, hva, hb_adj⟩
      · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
      · intro hab
        subst hab
        have hnd := hw.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        have hswap : s(v, a) = s(a, v) := Sym2.eq_swap
        exact hnd.1 (hswap ▸ hb_edg)
  · obtain ⟨p₁, p₂, he, hs₁, hs₂⟩ := walk_split_at w hv
    obtain ⟨a, ha_sup, ha_adj, ha_edg⟩ := walk_last_step p₁ hvu.symm
    rcases p₂ with _ | @⟨_, b, z, hvb, hbz⟩
    · exact absurd rfl hvu
    · refine ⟨a, b, hs₁ ha_sup, hs₂ ?_, ?_, ha_adj, hvb⟩
      · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
      · intro hab
        subst hab
        have hnd := hw.edges_nodup
        rw [he, SimpleGraph.Walk.edges_cons, List.nodup_append] at hnd
        have hswap : s(a, v) = s(v, a) := Sym2.eq_swap
        exact hnd.2.2 s(a, v) ha_edg s(v, a) (by simp) hswap

/-- If every neighbor of `v` is equal to `a` or `b`, then `v` has degree at most `2`. -/
theorem card_neighborSet_le_two_of_mem_pair {V : Type*} {G : SimpleGraph V}
    {v a b : V} (hall : ∀ w : V, G.Adj v w → w = a ∨ w = b) :
    Nat.card (G.neighborSet v) ≤ 2 := by
  rcases isEmpty_or_nonempty (G.neighborSet v) with hemp | ⟨⟨w₀, hw₀⟩⟩
  · rw [@Nat.card_of_isEmpty _ hemp]; omega
  · classical
    let f : Bool → G.neighborSet v := fun c ↦
      if c then (if ha : G.Adj v a then ⟨a, ha⟩ else ⟨w₀, hw₀⟩)
      else (if hb : G.Adj v b then ⟨b, hb⟩ else ⟨w₀, hw₀⟩)
    have hsurj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hvw : G.Adj v w := hw
      rcases hall w hvw with rfl | rfl
      · exact ⟨true, by dsimp only [f]; simp only [↓reduceIte, hvw, ↓reduceDIte]⟩
      · exact ⟨false, by
          dsimp only [f]
          simp only [Bool.false_eq_true, ↓reduceIte, hvw, ↓reduceDIte]⟩
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    exact (Nat.card_le_card_of_surjective f hsurj).trans_eq hbool

/-- One step along an unbranched arm of `G`, choosing a neighbor different from the previous
vertex. -/
noncomputable def armStep {V : Type*} (G : SimpleGraph V) (p : V × V) : V × V :=
  (p.2, by classical exact if h : ∃ w : V, G.Adj p.2 w ∧ w ≠ p.1 then h.choose else p.2)

/-- The `k`-th vertex along the arm starting from `(prev₀, cur₀)`. -/
noncomputable def armVert {V : Type*} (G : SimpleGraph V) (prev₀ cur₀ : V) (k : ℕ) : V :=
  if k = 0 then prev₀ else ((armStep G)^[k - 1] (prev₀, cur₀)).2

/-- Predicate that `armVert G prev₀ cur₀ (k + 1)` has a neighbor other than
`armVert G prev₀ cur₀ k`. -/
def armHasNext {V : Type*} (G : SimpleGraph V) (prev₀ cur₀ : V) (k : ℕ) : Prop :=
  ∃ w : V, G.Adj (armVert G prev₀ cur₀ (k + 1)) w ∧ w ≠ armVert G prev₀ cur₀ k

private theorem armStep_iterate {V : Type*} (G : SimpleGraph V) (prev₀ cur₀ : V) (k : ℕ) :
    (armStep G)^[k] (prev₀, cur₀) = (armVert G prev₀ cur₀ k, armVert G prev₀ cur₀ (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : (armStep G)^[k + 1] (prev₀, cur₀) = armStep G ((armStep G)^[k] (prev₀, cur₀)) :=
      Function.iterate_succ_apply' (armStep G) k (prev₀, cur₀)
    have h1 : ((armStep G)^[k + 1] (prev₀, cur₀)).1 = armVert G prev₀ cur₀ (k + 1) := by
      rw [hstep, ih]
      rfl
    have h2 : ((armStep G)^[k + 1] (prev₀, cur₀)).2 = armVert G prev₀ cur₀ (k + 2) := rfl
    exact Prod.ext h1 h2

/-- Adjacency and non-backtracking for `armVert (k + 2)` under `armHasNext k`. -/
theorem armVert_step_of_hasNext {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V} {k : ℕ}
    (h : armHasNext G prev₀ cur₀ k) :
    G.Adj (armVert G prev₀ cur₀ (k + 1)) (armVert G prev₀ cur₀ (k + 2)) ∧
      armVert G prev₀ cur₀ (k + 2) ≠ armVert G prev₀ cur₀ k := by
  have h2 : armVert G prev₀ cur₀ (k + 2) =
      (armStep G ((armStep G)^[k] (prev₀, cur₀))).2 := by
    change ((armStep G)^[k + 1] (prev₀, cur₀)).2 = _
    rw [Function.iterate_succ_apply']
  rw [h2, armStep_iterate]
  dsimp only [armStep]
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

/-- Consecutive vertices along an arm are adjacent. -/
theorem armVert_adj_of_le {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    {r : ℕ} (hr : r ≤ k) :
    G.Adj (armVert G prev₀ cur₀ r) (armVert G prev₀ cur₀ (r + 1)) := by
  rcases r with _ | r
  · exact h01
  · exact (armVert_step_of_hasNext (hnext r (by omega))).1

/-- The walk along an arm from index `i` to index `j`. -/
noncomputable def armWalkFrom {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    (i : ℕ) : ∀ (j : ℕ), i ≤ j → j ≤ k + 1 →
      G.Walk (armVert G prev₀ cur₀ i) (armVert G prev₀ cur₀ j)
  | 0, hij, _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    exact .nil
  | j + 1, hij, hj =>
    if heq : i = j + 1 then by
      subst heq
      exact .nil
    else
      (armWalkFrom h01 hnext i j (by omega) (by omega)).append
        (.cons (armVert_adj_of_le h01 hnext (by omega)) .nil)

private theorem mem_armWalkFrom_support {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) {x : V}
    (hx : x ∈ (armWalkFrom h01 hnext i j hij hj).support) :
    ∃ r : ℕ, i ≤ r ∧ r ≤ j ∧ armVert G prev₀ cur₀ r = x := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [armWalkFrom, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, le_rfl, hx.symm⟩
  | succ j ih =>
    dsimp only [armWalkFrom] at hx
    split_ifs at hx with heq
    · subst heq
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨j + 1, le_rfl, le_rfl, hx.symm⟩
    · rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · obtain ⟨r, hr1, hr2, hrx⟩ := ih (by omega) (by omega) hx1
        exact ⟨r, hr1, by omega, hrx⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hx2
        exact ⟨j + 1, by omega, le_rfl, hx2.symm⟩

private theorem mem_armWalkFrom_edges {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) {e : Sym2 V}
    (he : e ∈ (armWalkFrom h01 hnext i j hij hj).edges) :
    ∃ r : ℕ, i ≤ r ∧ r < j ∧ s(armVert G prev₀ cur₀ r, armVert G prev₀ cur₀ (r + 1)) = e := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [armWalkFrom] at he
  | succ j ih =>
    dsimp only [armWalkFrom] at he
    split_ifs at he with heq
    · subst heq
      simp at he
    · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with he1 | he2
      · obtain ⟨r, hr1, hr2, hre⟩ := ih (by omega) (by omega) he1
        exact ⟨r, hr1, by omega, hre⟩
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_singleton] at he2
        exact ⟨j, by omega, Nat.lt_succ_self j, he2.symm⟩

/-- `armWalkFrom` has no repeated vertices or edges when `armVert` is injective. -/
theorem armWalkFrom_nodup {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    (hinj : ∀ a b, a ≤ k + 1 → b ≤ k + 1 →
      armVert G prev₀ cur₀ a = armVert G prev₀ cur₀ b → a = b)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) :
    (armWalkFrom h01 hnext i j hij hj).support.Nodup ∧
      (armWalkFrom h01 hnext i j hij hj).edges.Nodup := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [armWalkFrom]
  | succ j ih =>
    dsimp only [armWalkFrom]
    split_ifs with heq
    · subst heq
      simp
    · obtain ⟨ih_s, ih_e⟩ := ih (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.support_append, List.nodup_append]
        refine ⟨ih_s, by simp, fun x hx1 y hy2 hxy ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hy2
        subst hy2 hxy
        obtain ⟨r, _, hr2, hrx⟩ := mem_armWalkFrom_support h01 hnext (by omega) (by omega) hx1
        have := hinj r (j + 1) (by omega) hj hrx
        omega
      · rw [SimpleGraph.Walk.edges_append, List.nodup_append]
        refine ⟨ih_e, by simp, fun e1 he1 e2 he2 heq_e ↦ ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_singleton] at he2
        subst he2 heq_e
        obtain ⟨r, _, hr2, hre⟩ := mem_armWalkFrom_edges h01 hnext (by omega) (by omega) he1
        have hjk : j ≤ k + 1 := Nat.le_of_lt (Nat.lt_of_succ_le hj)
        rw [Sym2.eq_iff] at hre
        rcases hre with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h1' : r = j := hinj r j (Nat.le_trans (Nat.le_of_lt hr2) hjk) hjk h1
          exact Nat.ne_of_lt hr2 h1'
        · have h1' : r = j + 1 := hinj r (j + 1) (Nat.le_trans (Nat.le_of_lt hr2) hjk) hj h1
          omega

/-- In an acyclic graph, vertices along a valid arm are pairwise distinct. -/
theorem armVert_inj {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) {k : ℕ}
    (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j) :
    ∀ a b, a ≤ k + 1 → b ≤ k + 1 →
      armVert G prev₀ cur₀ a = armVert G prev₀ cur₀ b → a = b := by
  induction k with
  | zero =>
    intro a b ha hb hab
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact absurd hab (G.ne_of_adj h01)
    · exact absurd hab.symm (G.ne_of_adj h01)
    · rfl
  | succ k ih =>
    have hnext' : ∀ j < k, armHasNext G prev₀ cur₀ j := fun j hj ↦ hnext j (by omega)
    have ih' := ih hnext'
    have hstep := armVert_step_of_hasNext (hnext k (Nat.lt_succ_self k))
    have hnot_prev : ∀ i ≤ k + 1, armVert G prev₀ cur₀ (k + 2) ≠ armVert G prev₀ cur₀ i := by
      intro i hi heq
      by_cases hik1 : i = k + 1
      · subst hik1; exact G.ne_of_adj hstep.1 heq.symm
      · by_cases hik : i = k
        · subst hik; exact hstep.2 heq
        · have hilt : i < k := by omega
          let p := armWalkFrom h01 hnext' i (k + 1) (by omega) le_rfl
          have hadj_back : G.Adj (armVert G prev₀ cur₀ (k + 1)) (armVert G prev₀ cur₀ i) :=
            heq ▸ hstep.1
          let w : G.Walk (armVert G prev₀ cur₀ (k + 1)) (armVert G prev₀ cur₀ (k + 1)) :=
            .cons hadj_back p
          obtain ⟨hp_s, hp_e⟩ := armWalkFrom_nodup h01 hnext' ih' (by omega) le_rfl
          have hw_cyc : w.IsCycle :=
            { edges_nodup := by
                simp only [w, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                refine ⟨fun hmem ↦ ?_, hp_e⟩
                obtain ⟨r, hr1, hr2, hre⟩ := mem_armWalkFrom_edges h01 hnext' (by omega) le_rfl hmem
                rw [Sym2.eq_iff] at hre
                rcases hre with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact Nat.ne_of_lt hr2 (ih' r (k + 1) (Nat.le_of_lt hr2) le_rfl h1)
                · have hri : r = i := ih' r i (Nat.le_of_lt hr2) hi h1
                  have hrk : r + 1 = k + 1 :=
                    ih' (r + 1) (k + 1) (Nat.succ_le_of_lt hr2) le_rfl h2
                  omega
              ne_nil := by simp [w]
              support_nodup := by
                simp only [w, SimpleGraph.Walk.support_cons, List.tail_cons]
                exact hp_s }
          exact hacyc w hw_cyc
    intro a b ha hb hab
    by_cases ha2 : a = k + 2 <;> by_cases hb2 : b = k + 2
    · exact ha2.trans hb2.symm
    · subst ha2; exact absurd hab (hnot_prev b (by omega))
    · subst hb2; exact absurd hab.symm (hnot_prev a (by omega))
    · exact ih' a b (by omega) (by omega) hab

/-- Every arm in a finite acyclic graph terminates in fewer than `Fintype.card V` steps. -/
theorem exists_not_armHasNext {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) :
    ∃ m < Fintype.card V, ¬ armHasNext G prev₀ cur₀ m := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) ↦ armVert G prev₀ cur₀ i.val) :=
    fun i j e ↦ Fin.ext (armVert_inj hacyc h01 h i.val j.val (by omega) (by omega) e)
  have hle := Fintype.card_le_of_injective _ hinj
  simp at hle

/-- First index where the arm starting at `(prev₀, cur₀)` terminates in an acyclic graph. -/
noncomputable def armEnd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) : ℕ :=
  by classical exact Nat.find (exists_not_armHasNext hacyc h01)

private theorem armEnd_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) :
    armEnd hacyc h01 < Fintype.card V := by
  classical
  dsimp only [armEnd]
  exact (Nat.find_spec (exists_not_armHasNext hacyc h01)).1

/-- At `armEnd`, the arm has no further vertex. -/
theorem armEnd_not_hasNext {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) :
    ¬ armHasNext G prev₀ cur₀ (armEnd hacyc h01) := by
  classical
  dsimp only [armEnd]
  exact (Nat.find_spec (exists_not_armHasNext hacyc h01)).2

/-- Before `armEnd`, every step along the arm continues. -/
theorem armEnd_hasNext_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) {j : ℕ}
    (hj : j < armEnd hacyc h01) :
    armHasNext G prev₀ cur₀ j := by
  classical
  have hlt := hj.trans (armEnd_lt hacyc h01)
  dsimp only [armEnd] at hj
  by_contra hnot
  exact Nat.find_min (exists_not_armHasNext hacyc h01) hj ⟨hlt, hnot⟩

/-- Constructs a `FissionGraph.Iso` between simply-laced graphs from support adjacency. -/
def fissionGraphIso_of_maxMult_eq_one {G₁ G₂ : FissionGraph}
    (hm₁ : G₁.maxMult ≤ 1) (hm₂ : G₂.maxMult ≤ 1)
    (e : G₁.V ≃ G₂.V)
    (hadj : ∀ u v : G₁.V,
      G₁.supportSimpleGraph.Adj u v ↔ G₂.supportSimpleGraph.Adj (e u) (e v)) :
    G₁.Iso G₂ where
  equiv := e
  mult_comm u v := by
    by_cases huv : u = v
    · subst huv; rw [G₁.loopless, G₂.loopless]
    · have h1_le : G₁.mult u v ≤ 1 := (G₁.mult_le_maxMult u v).trans hm₁
      have h2_le : G₂.mult (e u) (e v) ≤ 1 := (G₂.mult_le_maxMult (e u) (e v)).trans hm₂
      have hpos : 0 < G₁.mult u v ↔ 0 < G₂.mult (e u) (e v) := hadj u v
      omega

/-- Every vertex in a connected finite graph with at least two vertices has degree `≥ 1`. -/
theorem card_neighborSet_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ Nat.card (G.neighborSet v) := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall; push Not at hall
    have : Subsingleton V := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this; omega
  obtain ⟨w, hwv⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hadj _ =>
    have : Nonempty (G.neighborSet v) := ⟨⟨u, hadj⟩⟩
    exact Nat.card_pos

/-- A vertex of degree `≤ 1` with neighbor `a` has no other neighbors. -/
theorem neighborSet_eq_single_of_card_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {v a : V} (ha : G.Adj v a) (hcard : Nat.card (G.neighborSet v) ≤ 1)
    (w : V) (hw : G.Adj v w) : w = a := by
  by_contra hwa
  let f : Bool → G.neighborSet v := fun b ↦ if b then ⟨a, ha⟩ else ⟨w, hw⟩
  have hinj : Function.Injective f := by
    intro b₁ b₂ heq; cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val heq) hwa
    · exact absurd (congrArg Subtype.val heq).symm hwa
    · rfl
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

/-- A vertex of degree `≤ 2` with distinct neighbors `a, b` has no other neighbors. -/
theorem neighborSet_eq_pair_of_card_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hcard : Nat.card (G.neighborSet v) ≤ 2) (w : V) (hw : G.Adj v w) :
    w = a ∨ w = b := by
  by_contra hnot; push Not at hnot
  let f : Fin 3 → G.neighborSet v := fun i ↦
    if i = 0 then ⟨a, ha⟩ else if i = 1 then ⟨b, hb⟩ else ⟨w, hw⟩
  have hinj : Function.Injective f := by
    intro i j heq
    have hval := congrArg Subtype.val heq
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hval <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] at hval
    · rfl
    · exact absurd hval hab
    · exact absurd hval hnot.1.symm
    · exact absurd hval hab.symm
    · rfl
    · exact absurd hval hnot.2.symm
    · exact absurd hval hnot.1
    · exact absurd hval hnot.2
    · rfl
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Every finite connected acyclic graph with `≥ 2` vertices has a leaf. -/
theorem exists_endpoint_of_deg_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ v₀ : V, Nat.card (G.neighborSet v₀) ≤ 1 := by
  by_contra hall; push Not at hall
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos0 := card_neighborSet_pos_of_connected hconn hcard v₀
  obtain ⟨⟨v₁, h01⟩⟩ : Nonempty (G.neighborSet v₀) := (Nat.card_pos_iff.mp (by omega)).1
  have hnext : ∀ k : ℕ, armHasNext G v₀ v₁ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_contra hno
      have hadj_prev : G.Adj (armVert G v₀ v₁ (k + 1)) (armVert G v₀ v₁ k) :=
        (armVert_adj_of_le h01 ih le_rfl).symm
      have hle1 : Nat.card (G.neighborSet (armVert G v₀ v₁ (k + 1))) ≤ 1 := by
        have hsub : ∀ x : G.neighborSet (armVert G v₀ v₁ (k + 1)),
            x = ⟨armVert G v₀ v₁ k, hadj_prev⟩ := by
          rintro ⟨w, hw⟩; apply Subtype.ext; by_contra hne; exact hno ⟨w, hw, hne⟩
        have hinj : Function.Injective (fun _ : G.neighborSet (armVert G v₀ v₁ (k + 1)) ↦ ()) :=
          fun a b _ ↦ (hsub a).trans (hsub b).symm
        exact (Nat.card_le_card_of_injective _ hinj).trans (by rw [Nat.card_unique])
      have := hall (armVert G v₀ v₁ (k + 1)); omega
  obtain ⟨m, _, hm⟩ := exists_not_armHasNext hacyc h01
  exact hm (hnext m)

/-- Classifies all neighbors of `armVert G prev₀ cur₀ (r + 1)` along an arm of length `m`. -/
theorem arm_neighbor_cases {V : Type*} [Finite V] {G : SimpleGraph V}
    {prev₀ cur₀ : V} (h01 : G.Adj prev₀ cur₀) {m : ℕ}
    (hnext : ∀ j < m, armHasNext G prev₀ cur₀ j)
    (hstop : ¬ armHasNext G prev₀ cur₀ m)
    (hdeg : ∀ r, r < m → Nat.card (G.neighborSet (armVert G prev₀ cur₀ (r + 1))) ≤ 2)
    {r : ℕ} (hr : r ≤ m) (w : V) (hw : G.Adj (armVert G prev₀ cur₀ (r + 1)) w) :
    w = armVert G prev₀ cur₀ r ∨ (r < m ∧ w = armVert G prev₀ cur₀ (r + 2)) := by
  have hadj_prev : G.Adj (armVert G prev₀ cur₀ (r + 1)) (armVert G prev₀ cur₀ r) :=
    (armVert_adj_of_le h01 hnext hr).symm
  by_cases hrm : r < m
  · have hstep := armVert_step_of_hasNext (hnext r hrm)
    rcases neighborSet_eq_pair_of_card_le_two hadj_prev hstep.1 hstep.2.symm
        (hdeg r hrm) w hw with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨hrm, h2⟩
  · have hrm_eq : r = m := by omega
    subst hrm_eq; left; by_contra hne; exact hstop ⟨w, hw, hne⟩

end Papers.arxiv_2410_23358
