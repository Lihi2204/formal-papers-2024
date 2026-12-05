module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs

public import Papers.arxiv_2408_04599.HighGirthCounterexample

import Mathlib.Tactic.FinCases

/-!
# Slow-Growth Cubic Graph Family for the Local Expansion Counterexample

Auxiliary construction for `Papers/arxiv_2408_04599/BallGrowthCounterexample.lean`: two rooted
`16`-ary trees of depth `k` built from `17`-vertex gadgets (a `5`-cycle with four attached
binary-tree leaves), with `2 · 16^{k+1}` disjoint high-girth cubic expanders attached at the
leaves to obtain a `3`-regular graph `slowBallGraph k g` whose root ball of radius `4 k` is
confined inside the tree core.

## Main declarations

- `Papers.arxiv_2408_04599.slowBallGraph`: `3`-regular graph on `SlowBallVert k g`.
- `Papers.arxiv_2408_04599.slowBallGraph_isRegularOfDegree`: proof that
  `slowBallGraph k g` is `3`-regular.
- `Papers.arxiv_2408_04599.slowBallGraph_ball_subset_tree`: containment of the root
  `4 k`-ball inside the tree core `Set.range Sum.inl`.
- `Papers.arxiv_2408_04599.connected_two_cycles_card_add_one_le_edgeFinset`: edge
  lower bound `|V| + 1 ≤ |E|` for connected graphs containing two distinct cycles.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

/-- Vertex set of the two rooted `16`-ary trees of depth `k` built from `17`-vertex gadgets. -/
abbrev SlowTreeVert (k : ℕ) :=
  Bool × Σ l : Fin (k + 1), Fin (16 ^ l.1) × Fin 17

/-- Vertex set of the `3`-regular slow-ball graph: tree core plus `16^{k+1}` high-girth cubic
expanders. -/
abbrev SlowBallVert (k g : ℕ) :=
  SlowTreeVert k ⊕ (Fin (16 ^ (k + 1)) × (SL2Mod (3 ^ (g + 1)) × Bool))

/-- First portal vertex in each high-girth cubic expander copy. -/
def expPortalA (g : ℕ) : SL2Mod (3 ^ (g + 1)) × Bool := (⟨1, Matrix.det_one⟩, false)

/-- Second portal vertex in each high-girth cubic expander copy. -/
def expPortalB (g : ℕ) : SL2Mod (3 ^ (g + 1)) × Bool := (⟨1, Matrix.det_one⟩, true)

lemma expPortalA_ne_expPortalB (g : ℕ) : expPortalA g ≠ expPortalB g := by
  intro h; have := congrArg Prod.snd h; simp [expPortalA, expPortalB] at this

lemma expPortalA_adj_expPortalB (g : ℕ) :
    (highGirthCubicGraph g).Adj (expPortalA g) (expPortalB g) := by
  rw [highGirthCubicGraph_adj_iff]; exact Or.inl ⟨rfl, rfl⟩

/-- Adjacency relation on the `17`-vertex gadget (`5`-cycle `0-1-2-3-4-0` with binary trees
attached at `1, 2, 3, 4`). -/
def gadget17Adj (x y : Fin 17) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 4)) ∨
  (x = 1 ∧ (y = 0 ∨ y = 2 ∨ y = 5)) ∨
  (x = 2 ∧ (y = 1 ∨ y = 3 ∨ y = 6)) ∨
  (x = 3 ∧ (y = 2 ∨ y = 4 ∨ y = 7)) ∨
  (x = 4 ∧ (y = 3 ∨ y = 0 ∨ y = 8)) ∨
  (x = 5 ∧ (y = 1 ∨ y = 9 ∨ y = 10)) ∨
  (x = 6 ∧ (y = 2 ∨ y = 11 ∨ y = 12)) ∨
  (x = 7 ∧ (y = 3 ∨ y = 13 ∨ y = 14)) ∨
  (x = 8 ∧ (y = 4 ∨ y = 15 ∨ y = 16)) ∨
  (x = 9 ∧ y = 5) ∨ (x = 10 ∧ y = 5) ∨
  (x = 11 ∧ y = 6) ∨ (x = 12 ∧ y = 6) ∨
  (x = 13 ∧ y = 7) ∨ (x = 14 ∧ y = 7) ∨
  (x = 15 ∧ y = 8) ∨ (x = 16 ∧ y = 8)

instance (x y : Fin 17) : Decidable (gadget17Adj x y) := by
  unfold gadget17Adj; infer_instance

lemma gadget17Adj_symm {x y : Fin 17} (h : gadget17Adj x y) : gadget17Adj y x := by
  revert x y h; decide

lemma gadget17Adj_loopless (x : Fin 17) : ¬ gadget17Adj x x := by
  revert x; decide

/-- Leaf slot `9..16` of a `17`-vertex gadget serving child `b : Fin 16`. -/
def slotOfChild16 (b : Fin 16) : Fin 17 :=
  ⟨9 + b.1 / 2, by have := b.2; omega⟩

/-- Adjacency relation of `slowBallGraph k g`. -/
def slowBallAdj (k g : ℕ) (u v : SlowBallVert k g) : Prop :=
  (∃ (s : Bool) (l : Fin (k + 1)) (idx : Fin (16 ^ l.1)) (x y : Fin 17),
    u = Sum.inl (s, ⟨l, ⟨idx, x⟩⟩) ∧ v = Sum.inl (s, ⟨l, ⟨idx, y⟩⟩) ∧ gadget17Adj x y) ∨
  ((u = Sum.inl (false, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩) ∧
      v = Sum.inl (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩)) ∨
    (u = Sum.inl (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩) ∧
      v = Sum.inl (false, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩))) ∨
  (∃ (s : Bool) (l : Fin (k + 1)) (hl : l.1 < k) (idx : Fin (16 ^ l.1)) (b : Fin 16),
    let l' : Fin (k + 1) := ⟨l.1 + 1, Nat.succ_lt_succ hl⟩
    let idx' : Fin (16 ^ l'.1) :=
      ⟨16 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩
    let u₀ : SlowBallVert k g := Sum.inl (s, ⟨l, ⟨idx, slotOfChild16 b⟩⟩)
    let v₀ : SlowBallVert k g := Sum.inl (s, ⟨l', ⟨idx', 0⟩⟩)
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (s : Bool) (idx : Fin (16 ^ k)) (b : Fin 16),
    let m : Fin (16 ^ (k + 1)) :=
      ⟨16 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩
    let u₀ : SlowBallVert k g :=
      Sum.inl (s, ⟨⟨k, Nat.lt_succ_self k⟩, ⟨idx, slotOfChild16 b⟩⟩)
    let v₀ : SlowBallVert k g := Sum.inr (m, if s then expPortalB g else expPortalA g)
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (m : Fin (16 ^ (k + 1))) (x y : SL2Mod (3 ^ (g + 1)) × Bool),
    u = Sum.inr (m, x) ∧ v = Sum.inr (m, y) ∧
      (highGirthCubicGraph g).Adj x y ∧ s(x, y) ≠ s(expPortalA g, expPortalB g))

lemma slowBallAdj_symm (k g : ℕ) {u v : SlowBallVert k g}
    (h : slowBallAdj k g u v) : slowBallAdj k g v u := by
  rcases h with ⟨s, l, idx, x, y, rfl, rfl, hxy⟩ | (h | h) |
    ⟨s, l, hl, idx, b, h | h⟩ | ⟨s, idx, b, h | h⟩ | ⟨m, x, y, rfl, rfl, hadj, hne⟩
  · exact Or.inl ⟨s, l, idx, y, x, rfl, rfl, gadget17Adj_symm hxy⟩
  · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s, l, hl, idx, b, Or.inr ⟨h.2, h.1⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s, l, hl, idx, b, Or.inl ⟨h.2, h.1⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, idx, b, Or.inr ⟨h.2, h.1⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, idx, b, Or.inl ⟨h.2, h.1⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, y, x, rfl, rfl, hadj.symm, by rwa [Sym2.eq_swap]⟩)))

lemma slowBallAdj_loopless (k g : ℕ) (u : SlowBallVert k g) :
    ¬ slowBallAdj k g u u := by
  rintro (⟨s, l, idx, x, y, hu, hv, hxy⟩ | (h | h) |
    ⟨s, l, hl, idx, b, h | h⟩ | ⟨s, idx, b, h | h⟩ | ⟨m, x, y, hu, hv, hadj, _⟩)
  · rw [hu] at hv
    have hy : x = y := congrArg (fun z : SlowTreeVert k ↦ z.2.2.2) (Sum.inl.inj hv)
    subst hy; exact gadget17Adj_loopless x hxy
  · cases h.1.symm.trans h.2
  · cases h.1.symm.trans h.2
  · have h2 := congrArg (fun z : SlowTreeVert k ↦ z.2.1.1) (Sum.inl.inj (h.1.symm.trans h.2))
    dsimp at h2; omega
  · have h2 := congrArg (fun z : SlowTreeVert k ↦ z.2.1.1) (Sum.inl.inj (h.1.symm.trans h.2))
    dsimp at h2; omega
  · cases h.1.symm.trans h.2
  · cases h.1.symm.trans h.2
  · rw [hu] at hv
    have hy : x = y := congrArg Prod.snd (Sum.inr.inj hv)
    subst hy; exact (highGirthCubicGraph g).loopless.irrefl x hadj

/-- `3`-regular graph obtained by joining two `k`-level `16`-ary gadget trees at their roots and
attaching `16^{k+1}` high-girth cubic expanders at the leaves. -/
def slowBallGraph (k g : ℕ) : SimpleGraph (SlowBallVert k g) where
  Adj := slowBallAdj k g
  symm := ⟨fun _ _ h ↦ slowBallAdj_symm k g h⟩
  loopless := ⟨fun u h ↦ slowBallAdj_loopless k g u h⟩

private def pot17 (x : Fin 17) : ℕ :=
  match x.1 with
  | 0 => 0
  | 1 | 4 => 1
  | 2 | 3 | 5 | 8 => 2
  | 6 | 7 | 9 | 10 | 15 | 16 => 3
  | _ => 4

private lemma pot17_diff_le_one {x y : Fin 17} (h : gadget17Adj x y) :
    pot17 y ≤ pot17 x + 1 := by
  revert x y h; decide

private lemma pot17_slotOfChild16 (b : Fin 16) : 3 ≤ pot17 (slotOfChild16 b) := by
  fin_cases b <;> decide

private lemma pot17_slotOfChild16_le (b : Fin 16) : pot17 (slotOfChild16 b) ≤ 4 := by
  fin_cases b <;> decide

private def treeDepthPotential {k g : ℕ} : SlowBallVert k g → ℕ
  | Sum.inl (_, ⟨l, ⟨_, x⟩⟩) => 4 * l.1 + pot17 x
  | Sum.inr _ => 4 * k + 4

private lemma treeDepthPotential_diff_le_one {k g : ℕ} {u v : SlowBallVert k g}
    (h : (slowBallGraph k g).Adj u v) :
    treeDepthPotential v ≤ treeDepthPotential u + 1 := by
  rcases h with ⟨s, l, idx, x, y, rfl, rfl, hxy⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨s, l, hl, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨s, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨m, x, y, rfl, rfl, _, _⟩
  · simp only [treeDepthPotential]; have := pot17_diff_le_one hxy; omega
  · simp [treeDepthPotential, pot17]
  · simp [treeDepthPotential, pot17]
  · have := pot17_slotOfChild16 b
    simp only [treeDepthPotential]; have : pot17 0 = 0 := rfl; omega
  · have := pot17_slotOfChild16_le b
    simp only [treeDepthPotential]; have : pot17 0 = 0 := rfl; omega
  · have := pot17_slotOfChild16 b; simp only [treeDepthPotential]; omega
  · have := pot17_slotOfChild16_le b; simp only [treeDepthPotential]; omega
  · simp [treeDepthPotential]

private lemma treeDepthPotential_walk_le {k g : ℕ} {u v : SlowBallVert k g}
    (p : (slowBallGraph k g).Walk u v) :
    treeDepthPotential v ≤ treeDepthPotential u + p.length := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have h1 := treeDepthPotential_diff_le_one hadj
    simp only [Walk.length_cons]; omega

lemma slowBallGraph_ball_subset_tree (k g : ℕ) :
    let v₀ : SlowBallVert k g :=
      Sum.inl (false, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩)
    (slowBallGraph k g).metricBall v₀ (4 * k) ⊆ Set.range Sum.inl := by
  intro v₀ u hu
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hu
  have hpot := treeDepthPotential_walk_le p
  have hv₀_pot : treeDepthPotential v₀ = 0 := by simp [v₀, treeDepthPotential, pot17]
  rw [hv₀_pot] at hpot
  cases u with
  | inl t => exact ⟨t, rfl⟩
  | inr e => simp only [treeDepthPotential] at hpot; omega

lemma card_slowTreeVert_le (k : ℕ) :
    Fintype.card (SlowTreeVert k) ≤ 3 * 16 ^ (k + 1) := by
  have hsum : ∀ n : ℕ, (∑ l ∈ Finset.range (n + 1), 16 ^ l) * 15 = 16 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hpos : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']; omega
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hsig :
      (∑ l : Fin (k + 1), 16 ^ l.1 * 17) = 17 * ∑ l ∈ Finset.range (k + 1), 16 ^ l := by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ 16 ^ l * 17), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsig]
  have hs := hsum k
  omega

lemma isAcyclic_card_edgeFinset_add_two_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hacyc : H.IsAcyclic) {a b : W} (hnot : ¬ H.Reachable a b) :
    H.edgeFinset.card + 2 ≤ Fintype.card W := by
  classical
  have hform := hacyc.ncard_edgeSet_add_card_connectedComponent
  have he_eq : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [he_eq] at hform
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hform
  have hne_cc : H.connectedComponentMk a ≠ H.connectedComponentMk b :=
    ConnectedComponent.eq.not.mpr hnot
  have h2_cc : 2 ≤ Fintype.card H.ConnectedComponent :=
    Fintype.one_lt_card_iff.mpr
      ⟨H.connectedComponentMk a, H.connectedComponentMk b, hne_cc⟩
  omega

/-- The three neighbor slots inside `gadget17` of a middle vertex `x ∈ {1, ..., 8}`. -/
def midNbr17 (x : Fin 17) : Fin 17 × Fin 17 × Fin 17 :=
  match x with
  | 1 => (0, 2, 5)
  | 2 => (1, 3, 6)
  | 3 => (2, 4, 7)
  | 4 => (3, 0, 8)
  | 5 => (1, 9, 10)
  | 6 => (2, 11, 12)
  | 7 => (3, 13, 14)
  | 8 => (4, 15, 16)
  | _ => (0, 1, 4)

lemma midNbr17_spec {x : Fin 17} (hx1 : 1 ≤ x.1) (hx8 : x.1 ≤ 8) :
    let t := midNbr17 x
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ∀ y : Fin 17, gadget17Adj x y ↔ y = t.1 ∨ y = t.2.1 ∨ y = t.2.2 := by
  fin_cases x <;> simp at hx1 hx8 <;> decide

/-- Parent slot in `{5, 6, 7, 8}` of a leaf slot `x ∈ {9, ..., 16}` in `gadget17`. -/
def leafParent17 (x : Fin 17) : Fin 17 :=
  ⟨5 + (x.1 - 9) / 2, by have := x.2; omega⟩

/-- First outgoing child index `2 * (x - 9) ∈ Fin 16` of a leaf slot `x ∈ {9, ..., 16}`. -/
def leafChild0 (x : Fin 17) : Fin 16 :=
  ⟨2 * (x.1 - 9), by have := x.2; omega⟩

/-- Second outgoing child index `2 * (x - 9) + 1 ∈ Fin 16` of a leaf slot `x ∈ {9, ..., 16}`. -/
def leafChild1 (x : Fin 17) : Fin 16 :=
  ⟨2 * (x.1 - 9) + 1, by have := x.2; omega⟩

private lemma leaf17_spec {x : Fin 17} (hx9 : 9 ≤ x.1) :
    leafChild0 x ≠ leafChild1 x ∧
      (∀ y : Fin 17, gadget17Adj x y ↔ y = leafParent17 x) ∧
      (∀ b : Fin 16, x = slotOfChild16 b ↔ b = leafChild0 x ∨ b = leafChild1 x) := by
  fin_cases x <;> simp at hx9 <;> decide

lemma slowTreeVert_inj {k g : ℕ} {s s' : Bool} {l l' : Fin (k + 1)}
    {idx : Fin (16 ^ l.1)} {idx' : Fin (16 ^ l'.1)} {x x' : Fin 17}
    (h : (Sum.inl (s, ⟨l, ⟨idx, x⟩⟩) : SlowBallVert k g) =
      Sum.inl (s', ⟨l', ⟨idx', x'⟩⟩)) :
    s = s' ∧ l = l' ∧ x = x' ∧ HEq idx idx' := by
  rcases Prod.mk.inj (Sum.inl.inj h) with ⟨rfl, hsig⟩
  rcases Sigma.mk.inj hsig with ⟨rfl, hpair⟩
  rcases Prod.mk.inj (eq_of_heq hpair) with ⟨hidx, hx⟩
  exact ⟨rfl, rfl, hx, heq_of_eq hidx⟩

lemma div16_lt_pow {l idx : ℕ} (hl : l ≠ 0) (hidx : idx < 16 ^ l) :
    idx / 16 < 16 ^ (l - 1) := by
  have hl_eq : l = (l - 1) + 1 := by omega
  rw [hl_eq, pow_succ'] at hidx
  omega

/-- Explicit `3`-element neighbor finset of a vertex `u` in `slowBallGraph k g`. -/
noncomputable def slowBallNeighbors (k g : ℕ) (u : SlowBallVert k g) :
    Finset (SlowBallVert k g) := by
  classical
  exact match u with
  | Sum.inl (s, ⟨l, ⟨idx, x⟩⟩) =>
    if hx0 : x = 0 then
      let n₁ : SlowBallVert k g := Sum.inl (s, ⟨l, ⟨idx, 1⟩⟩)
      let n₂ : SlowBallVert k g := Sum.inl (s, ⟨l, ⟨idx, 4⟩⟩)
      let n₃ : SlowBallVert k g :=
        if hl0 : l.1 = 0 then
          Sum.inl (!s, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩)
        else
          Sum.inl (s, ⟨⟨l.1 - 1, by omega⟩, ⟨⟨idx.1 / 16, div16_lt_pow hl0 idx.2⟩,
            slotOfChild16 ⟨idx.1 % 16, Nat.mod_lt _ (by decide)⟩⟩⟩)
      {n₁, n₂, n₃}
    else if hx9 : 9 ≤ x.1 then
      let n₁ : SlowBallVert k g := Sum.inl (s, ⟨l, ⟨idx, leafParent17 x⟩⟩)
      let childNbr (b : Fin 16) : SlowBallVert k g :=
        have hm : 16 * idx.1 + b.1 < 16 ^ (l.1 + 1) := by
          rw [pow_succ']; have := idx.2; have := b.2; omega
        if hlk : l.1 < k then
          Sum.inl (s, ⟨⟨l.1 + 1, Nat.succ_lt_succ hlk⟩, ⟨⟨16 * idx.1 + b.1, hm⟩, 0⟩⟩)
        else
          Sum.inr (⟨16 * idx.1 + b.1, by
            have hle : l.1 + 1 ≤ k + 1 := by omega
            exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hle)⟩,
            if s then expPortalB g else expPortalA g)
      {n₁, childNbr (leafChild0 x), childNbr (leafChild1 x)}
    else
      let t := midNbr17 x
      {Sum.inl (s, ⟨l, ⟨idx, t.1⟩⟩), Sum.inl (s, ⟨l, ⟨idx, t.2.1⟩⟩),
        Sum.inl (s, ⟨l, ⟨idx, t.2.2⟩⟩)}
  | Sum.inr (m, x) =>
    let treeNbr (s : Bool) : SlowBallVert k g :=
      Sum.inl (s, ⟨⟨k, Nat.lt_succ_self k⟩, ⟨⟨m.1 / 16, div16_lt_pow (Nat.succ_ne_zero k) m.2⟩,
        slotOfChild16 ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩⟩⟩)
    let H := highGirthCubicGraph g
    if x = expPortalA g then
      insert (treeNbr false)
        (((H.neighborFinset x).erase (expPortalB g)).image fun y ↦ Sum.inr (m, y))
    else if x = expPortalB g then
      insert (treeNbr true)
        (((H.neighborFinset x).erase (expPortalA g)).image fun y ↦ Sum.inr (m, y))
    else
      (H.neighborFinset x).image fun y ↦ Sum.inr (m, y)

lemma mem_slowBallNeighbors_iff (k g : ℕ) (u w : SlowBallVert k g) :
    w ∈ slowBallNeighbors k g u ↔ (slowBallGraph k g).Adj u w := by
  classical
  cases u with
  | inl t =>
    rcases t with ⟨s, l, idx, x⟩
    simp only [slowBallNeighbors]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | h3)
        · exact Or.inl ⟨s, l, idx, 0, 1, rfl, rfl, by decide⟩
        · exact Or.inl ⟨s, l, idx, 0, 4, rfl, rfl, by decide⟩
        · by_cases hl0 : l.1 = 0
          · simp only [hl0, ↓reduceDIte] at h3
            subst h3
            have hlz : l = ⟨0, Nat.succ_pos k⟩ := Fin.ext hl0
            subst hlz
            have hidxz : idx = ⟨0, pow_pos (by decide) 0⟩ :=
              Fin.ext (by have := idx.2; simp at this; omega)
            subst hidxz
            cases s
            · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
          · simp only [hl0, ↓reduceDIte] at h3
            subst h3
            rcases l with ⟨lv, hlv⟩
            change lv ≠ 0 at hl0
            obtain ⟨m, rfl⟩ : ∃ m, lv = m + 1 := ⟨lv - 1, by omega⟩
            let l' : Fin (k + 1) := ⟨m, by omega⟩
            have hl' : l'.1 < k := by dsimp [l']; omega
            let idx' : Fin (16 ^ l'.1) := ⟨idx.1 / 16, div16_lt_pow hl0 idx.2⟩
            let b : Fin 16 := ⟨idx.1 % 16, Nat.mod_lt _ (by decide)⟩
            have hidx_eq : idx.1 = 16 * idx'.1 + b.1 := (Nat.div_add_mod idx.1 16).symm
            refine Or.inr (Or.inr (Or.inl ⟨s, l', hl', idx', b, Or.inr ⟨?_, rfl⟩⟩))
            congr 2
            exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hidx_eq) rfl))
      · rintro (⟨s', l', idx', x', y', hu, rfl, hxy⟩ | (⟨hu, rfl⟩ | ⟨hu, rfl⟩) |
          ⟨s', l', hl', idx', b, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ |
          ⟨s', idx', b, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ | ⟨_, _, _, hu, _, _, _⟩)
        · obtain ⟨rfl, rfl, rfl, hidx⟩ := slowTreeVert_inj hu
          cases eq_of_heq hidx
          have hy : y' = 1 ∨ y' = 4 := by revert y' hxy; decide
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · obtain ⟨rfl, rfl, _, _⟩ := slowTreeVert_inj hu
          right; right; simp
        · obtain ⟨rfl, rfl, _, _⟩ := slowTreeVert_inj hu
          right; right; simp
        · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu
          exfalso; fin_cases b <;> cases hx
        · obtain ⟨rfl, rfl, _, hidx⟩ := slowTreeVert_inj hu
          cases eq_of_heq hidx
          have hdiv : (16 * idx'.1 + b.1) / 16 = idx'.1 := by have := b.2; omega
          have hmod : (16 * idx'.1 + b.1) % 16 = b.1 := by have := b.2; omega
          right; right
          have hne0 : l'.1 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 2
          exact Sigma.ext rfl (heq_of_eq
            (Prod.ext (Fin.ext hdiv.symm) (congrArg slotOfChild16 (Fin.ext hmod.symm))))
        · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu
          exfalso; fin_cases b <;> cases hx
        · cases hu
        · cases hu
    · by_cases hx9 : 9 ≤ x.1
      · simp only [hx0, hx9, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        obtain ⟨_, hgad, hch⟩ := leaf17_spec hx9
        constructor
        · rintro (rfl | h2 | h3)
          · exact Or.inl ⟨s, l, idx, x, leafParent17 x, rfl, rfl, (hgad _).mpr rfl⟩
          · have hx_eq : x = slotOfChild16 (leafChild0 x) := (hch _).mpr (Or.inl rfl)
            by_cases hlk : l.1 < k
            · simp only [hlk, ↓reduceDIte] at h2
              subst h2
              exact Or.inr (Or.inr (Or.inl ⟨s, l, hlk, idx, leafChild0 x,
                Or.inl ⟨by rw [← hx_eq], rfl⟩⟩))
            · simp only [hlk, ↓reduceDIte] at h2
              subst h2
              have hlk_eq : l = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := l.2; dsimp; omega)
              subst hlk_eq
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, idx, leafChild0 x,
                Or.inl ⟨by rw [← hx_eq], rfl⟩⟩)))
          · have hx_eq : x = slotOfChild16 (leafChild1 x) := (hch _).mpr (Or.inr rfl)
            by_cases hlk : l.1 < k
            · simp only [hlk, ↓reduceDIte] at h3
              subst h3
              exact Or.inr (Or.inr (Or.inl ⟨s, l, hlk, idx, leafChild1 x,
                Or.inl ⟨by rw [← hx_eq], rfl⟩⟩))
            · simp only [hlk, ↓reduceDIte] at h3
              subst h3
              have hlk_eq : l = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := l.2; dsimp; omega)
              subst hlk_eq
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, idx, leafChild1 x,
                Or.inl ⟨by rw [← hx_eq], rfl⟩⟩)))
        · rintro (⟨s', l', idx', x', y', hu, rfl, hxy⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨s', l', hl', idx', b, ⟨hu, rfl⟩ | ⟨hu, _⟩⟩ |
            ⟨s', idx', b, ⟨hu, rfl⟩ | ⟨hu, _⟩⟩ | ⟨_, _, _, hu, _, _, _⟩)
          · obtain ⟨rfl, rfl, rfl, hidx⟩ := slowTreeVert_inj hu
            cases eq_of_heq hidx
            rw [(hgad y').mp hxy]; exact Or.inl rfl
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨rfl, rfl, hx, hidx⟩ := slowTreeVert_inj hu
            cases eq_of_heq hidx
            rcases (hch b).mp hx with rfl | rfl
            · right; left; simp [hl']
            · right; right; simp [hl']
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨rfl, rfl, hx, hidx⟩ := slowTreeVert_inj hu
            cases eq_of_heq hidx
            rcases (hch b).mp hx with rfl | rfl
            · right; left; simp
            · right; right; simp
          · cases hu
          · cases hu
      · simp only [hx0, hx9, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        have hx1 : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h); omega
        have hx8 : x.1 ≤ 8 := by omega
        obtain ⟨_, _, _, hgad⟩ := midNbr17_spec hx1 hx8
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨s, l, idx, x, (midNbr17 x).1, rfl, rfl, (hgad _).mpr (Or.inl rfl)⟩
          · exact Or.inl ⟨s, l, idx, x, (midNbr17 x).2.1, rfl, rfl,
              (hgad _).mpr (Or.inr (Or.inl rfl))⟩
          · exact Or.inl ⟨s, l, idx, x, (midNbr17 x).2.2, rfl, rfl,
              (hgad _).mpr (Or.inr (Or.inr rfl))⟩
        · rintro (⟨s', l', idx', x', y', hu, rfl, hxy⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨_, _, _, _, b, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨_, _, b, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | ⟨_, _, _, hu, _, _, _⟩)
          · obtain ⟨rfl, rfl, rfl, hidx⟩ := slowTreeVert_inj hu
            cases eq_of_heq hidx
            rcases (hgad y').mp hxy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu
            have h9 : 9 ≤ (slotOfChild16 b).1 := by fin_cases b <;> decide
            subst hx; omega
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu; subst hx; omega
          · obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj hu
            have h9 : 9 ≤ (slotOfChild16 b).1 := by fin_cases b <;> decide
            subst hx; omega
          · cases hu
          · cases hu
  | inr p =>
    rcases p with ⟨m, x⟩
    simp only [slowBallNeighbors]
    by_cases hxA : x = expPortalA g
    · subst hxA
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨y, ⟨hyB, hadj⟩, rfl⟩)
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨false, ⟨m.1 / 16, ?_⟩,
            ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩, Or.inr ⟨?_, rfl⟩⟩)))
          · exact div16_lt_pow (Nat.succ_ne_zero k) m.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; exact Prod.ext (Fin.ext (Nat.div_add_mod m.1 16).symm) rfl
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m, expPortalA g, y, rfl, rfl, hadj, ?_⟩)))
          intro hsym; rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hyB rfl
          · exact expPortalA_ne_expPortalB g h1
      · rintro (⟨_, _, _, _, _, hu, _, _⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
          ⟨_, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
          ⟨s', idx', b, ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ | ⟨m', x', y', hu, rfl, hadj, hne⟩)
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · have h1 := Sum.inr.inj hu
          have hm : m = ⟨16 * idx'.1 + b.1, by
              rw [pow_succ']; have := idx'.2; have := b.2; omega⟩ := congrArg Prod.fst h1
          have hx : expPortalA g = (if s' then expPortalB g else expPortalA g) :=
            congrArg Prod.snd h1
          rcases s' with _ | _
          · left
            have hm_eq : m.1 = 16 * idx'.1 + b.1 := congrArg Fin.val hm
            have hdiv : m.1 / 16 = idx'.1 := by have := b.2; omega
            have hmod : m.1 % 16 = b.1 := by have := b.2; omega
            congr 2
            exact Sigma.ext rfl (heq_of_eq
              (Prod.ext (Fin.ext hdiv.symm) (congrArg slotOfChild16 (Fin.ext hmod.symm))))
          · exact absurd hx (expPortalA_ne_expPortalB g)
        · have h1 := Sum.inr.inj hu
          have hm : m = m' := congrArg Prod.fst h1
          have hx : expPortalA g = x' := congrArg Prod.snd h1
          subst m'; subst hx; right
          exact ⟨y', ⟨fun hyB ↦ hne (by subst hyB; rfl), hadj⟩, rfl⟩
    · by_cases hxB : x = expPortalB g
      · subst hxB
        simp only [hxA, ↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          mem_neighborFinset]
        constructor
        · rintro (rfl | ⟨y, ⟨hyA, hadj⟩, rfl⟩)
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨true, ⟨m.1 / 16, ?_⟩,
              ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩, Or.inr ⟨?_, rfl⟩⟩)))
            · exact div16_lt_pow (Nat.succ_ne_zero k) m.2
            · simp only [↓reduceIte]
              congr 1; exact Prod.ext (Fin.ext (Nat.div_add_mod m.1 16).symm) rfl
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m, expPortalB g, y, rfl, rfl, hadj, ?_⟩)))
            intro hsym; rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact expPortalA_ne_expPortalB g h1.symm
            · exact hyA rfl
        · rintro (⟨_, _, _, _, _, hu, _, _⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨_, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨s', idx', b, ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ | ⟨m', x', y', hu, rfl, hadj, hne⟩)
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · have h1 := Sum.inr.inj hu
            have hm : m = ⟨16 * idx'.1 + b.1, by
                rw [pow_succ']; have := idx'.2; have := b.2; omega⟩ := congrArg Prod.fst h1
            have hx : expPortalB g = (if s' then expPortalB g else expPortalA g) :=
              congrArg Prod.snd h1
            rcases s' with _ | _
            · exact absurd hx (expPortalA_ne_expPortalB g).symm
            · left
              have hm_eq : m.1 = 16 * idx'.1 + b.1 := congrArg Fin.val hm
              have hdiv : m.1 / 16 = idx'.1 := by have := b.2; omega
              have hmod : m.1 % 16 = b.1 := by have := b.2; omega
              congr 2
              exact Sigma.ext rfl (heq_of_eq
                (Prod.ext (Fin.ext hdiv.symm) (congrArg slotOfChild16 (Fin.ext hmod.symm))))
          · have h1 := Sum.inr.inj hu
            have hm : m = m' := congrArg Prod.fst h1
            have hx : expPortalB g = x' := congrArg Prod.snd h1
            subst m'; subst hx; right
            exact ⟨y', ⟨fun hyA ↦ hne (by subst hyA; exact Sym2.eq_swap), hadj⟩, rfl⟩
      · simp only [hxA, hxB, ↓reduceIte, Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨y, hadj, rfl⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m, x, y, rfl, rfl, hadj, ?_⟩)))
          intro hsym; rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxA h1
          · exact hxB h1
        · rintro (⟨_, _, _, _, _, hu, _, _⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨_, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨s', idx', b, ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ | ⟨m', x', y', hu, rfl, hadj, _⟩)
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · have h1 := Sum.inr.inj hu
            have hx : x = (if s' then expPortalB g else expPortalA g) := congrArg Prod.snd h1
            cases s' <;> simp_all
          · have h1 := Sum.inr.inj hu
            have hm : m = m' := congrArg Prod.fst h1
            have hx : x = x' := congrArg Prod.snd h1
            subst m'; subst hx
            exact ⟨y', hadj, rfl⟩

noncomputable instance (k g : ℕ) : (slowBallGraph k g).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (slowBallNeighbors k g u) (mem_slowBallNeighbors_iff k g u)

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact hbc
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩

lemma slowBallGraph_isRegularOfDegree (k g : ℕ) :
    (slowBallGraph k g).IsRegularOfDegree 3 := by
  classical
  intro u
  have hnb : (slowBallGraph k g).neighborFinset u = slowBallNeighbors k g u := by
    ext w; rw [mem_neighborFinset, mem_slowBallNeighbors_iff]
  rw [← card_neighborFinset_eq_degree, hnb]
  cases u with
  | inl t =>
    rcases t with ⟨s, l, idx, x⟩
    simp only [slowBallNeighbors]
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceDIte]
      by_cases hl0 : l.1 = 0
      · simp only [hl0, ↓reduceDIte]
        refine card_triple_of_ne ?_ ?_ ?_
        · intro h; obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj h; contradiction
        · intro h; obtain ⟨hs, _, _, _⟩ := slowTreeVert_inj h; cases s <;> simp at hs
        · intro h; obtain ⟨hs, _, _, _⟩ := slowTreeVert_inj h; cases s <;> simp at hs
      · simp only [hl0, ↓reduceDIte]
        refine card_triple_of_ne ?_ ?_ ?_
        · intro h; obtain ⟨_, _, hx, _⟩ := slowTreeVert_inj h; contradiction
        · intro h; obtain ⟨_, hl, _, _⟩ := slowTreeVert_inj h
          have := congrArg Fin.val hl; dsimp at this; omega
        · intro h; obtain ⟨_, hl, _, _⟩ := slowTreeVert_inj h
          have := congrArg Fin.val hl; dsimp at this; omega
    · by_cases hx9 : 9 ≤ x.1
      · simp only [hx0, hx9, ↓reduceDIte]
        obtain ⟨hb01, _, _⟩ := leaf17_spec hx9
        by_cases hlk : l.1 < k
        · simp only [hlk, ↓reduceDIte]
          refine card_triple_of_ne ?_ ?_ ?_
          · intro h; obtain ⟨_, hl, _, _⟩ := slowTreeVert_inj h
            have := congrArg Fin.val hl; dsimp at this; omega
          · intro h; obtain ⟨_, hl, _, _⟩ := slowTreeVert_inj h
            have := congrArg Fin.val hl; dsimp at this; omega
          · intro h; obtain ⟨_, _, _, hidx⟩ := slowTreeVert_inj h
            have hidx_val := congrArg Fin.val (eq_of_heq hidx)
            dsimp at hidx_val; exact hb01 (Fin.ext (by omega))
        · simp only [hlk, ↓reduceDIte]
          refine card_triple_of_ne (by simp) (by simp) ?_
          intro h
          have hm := congrArg (fun p : Fin (16 ^ (k + 1)) × _ ↦ p.1.1) (Sum.inr.inj h)
          dsimp at hm; exact hb01 (Fin.ext (by omega))
      · simp only [hx0, hx9, ↓reduceDIte]
        have hx1 : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h); omega
        have hx8 : x.1 ≤ 8 := by omega
        obtain ⟨h12, h13, h23, _⟩ := midNbr17_spec hx1 hx8
        exact card_triple_of_ne
          (fun h ↦ h12 (slowTreeVert_inj h).2.2.1)
          (fun h ↦ h13 (slowTreeVert_inj h).2.2.1)
          (fun h ↦ h23 (slowTreeVert_inj h).2.2.1)
  | inr p =>
    rcases p with ⟨m, x⟩
    simp only [slowBallNeighbors]
    have hdeg := highGirthCubicGraph_isRegularOfDegree g x
    rw [← card_neighborFinset_eq_degree] at hdeg
    have hinj : Function.Injective (fun y : SL2Mod (3 ^ (g + 1)) × Bool ↦
        (Sum.inr (m, y) : SlowBallVert k g)) :=
      fun _ _ h ↦ congrArg Prod.snd (Sum.inr.inj h)
    by_cases hxA : x = expPortalA g
    · subst hxA
      simp only [↓reduceIte]
      have hB_mem : expPortalB g ∈ (highGirthCubicGraph g).neighborFinset (expPortalA g) :=
        (mem_neighborFinset _ _ _).mpr (expPortalA_adj_expPortalB g)
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem hB_mem, hdeg]
    · by_cases hxB : x = expPortalB g
      · subst hxB
        simp only [hxA, ↓reduceIte]
        have hA_mem : expPortalA g ∈ (highGirthCubicGraph g).neighborFinset (expPortalB g) :=
          (mem_neighborFinset _ _ _).mpr (expPortalA_adj_expPortalB g).symm
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
          Finset.card_erase_of_mem hA_mem, hdeg]
      · simp only [hxA, hxB, ↓reduceIte]
        rw [Finset.card_image_of_injective _ hinj, hdeg]

/-- The `i`-th edge of the central `5`-cycle in the `17`-vertex gadget. -/
def cycle5Pair (i : Fin 5) : Fin 17 × Fin 17 :=
  match i with
  | 0 => (0, 4)
  | 1 => (0, 1)
  | 2 => (1, 2)
  | 3 => (2, 3)
  | 4 => (3, 4)

/-- Definitional equation for `cycle5Pair`. -/
theorem cycle5Pair_def (i : Fin 5) :
    cycle5Pair i = match i with
      | 0 => (0, 4)
      | 1 => (0, 1)
      | 2 => (1, 2)
      | 3 => (2, 3)
      | 4 => (3, 4) := rfl

/-- Spanning tree of the `17`-vertex gadget obtained by deleting `cycle5Pair i`. -/
def tree17Graph (i : Fin 5) : SimpleGraph (Fin 17) where
  Adj x y := gadget17Adj x y ∧ s(x, y) ≠ s((cycle5Pair i).1, (cycle5Pair i).2)
  symm := ⟨fun _ _ h ↦ ⟨gadget17Adj_symm h.1, fun h2 ↦ h.2 (Sym2.eq_swap.trans h2)⟩⟩
  loopless := ⟨fun x h ↦ gadget17Adj_loopless x h.1⟩

instance (i : Fin 5) : DecidableRel (tree17Graph i).Adj := by
  intro x y; unfold tree17Graph; dsimp only; infer_instance

private def parent17 (i : Fin 5) (x : Fin 17) : Fin 17 :=
  match x.1 with
  | 0 => 0
  | 1 => if i = 1 then 2 else 0
  | 2 => if i = 1 ∨ i = 2 then 3 else 1
  | 3 => if i = 0 ∨ i = 4 then 2 else 4
  | 4 => if i = 0 then 3 else 0
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | _ => leafParent17 x

private def depth17 (i : Fin 5) (x : Fin 17) : ℕ :=
  match x.1 with
  | 0 => 0
  | 1 => if i = 1 then 4 else 1
  | 2 => if i = 1 ∨ i = 2 then 3 else 2
  | 3 => if i = 0 ∨ i = 4 then 3 else 2
  | 4 => if i = 0 then 4 else 1
  | 5 => (if i = 1 then 4 else 1) + 1
  | 6 => (if i = 1 ∨ i = 2 then 3 else 2) + 1
  | 7 => (if i = 0 ∨ i = 4 then 3 else 2) + 1
  | 8 => (if i = 0 then 4 else 1) + 1
  | 9 | 10 => (if i = 1 then 4 else 1) + 2
  | 11 | 12 => (if i = 1 ∨ i = 2 then 3 else 2) + 2
  | 13 | 14 => (if i = 0 ∨ i = 4 then 3 else 2) + 2
  | _ => (if i = 0 then 4 else 1) + 2

private lemma parent17_spec :
    ∀ (i : Fin 5) (x : Fin 17),
      x ≠ 0 → (tree17Graph i).Adj x (parent17 i x) ∧ depth17 i (parent17 i x) < depth17 i x := by
  decide

private lemma depth17_eq_zero_iff :
    ∀ (i : Fin 5) (x : Fin 17), depth17 i x = 0 ↔ x = 0 := by
  decide

private lemma depth17_le_six :
    ∀ (i : Fin 5) (x : Fin 17), depth17 i x ≤ 6 := by
  decide

private def tree17Pairs (i : Fin 5) : Finset (Fin 17 × Fin 17) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (tree17Graph i).Adj p.1 p.2

private lemma tree17Pairs_card : ∀ i : Fin 5, (tree17Pairs i).card = 16 := by
  decide

private lemma tree17Graph_edgeFinset_card (i : Fin 5) :
    (tree17Graph i).edgeFinset.card = 16 := by
  have heq : (tree17Graph i).edgeFinset = (tree17Pairs i).image (fun p ↦ s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, Finset.mem_image, tree17Pairs, Finset.mem_filter,
        Finset.mem_univ, true_and, Sym2.eq_iff]
      constructor
      · intro hadj
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact ⟨(x, y), ⟨hlt, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact absurd hadj ((tree17Graph i).loopless.irrefl x)
        · exact ⟨(y, x), ⟨hgt, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨_, hadj⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj
        · exact hadj.symm
  rw [heq, Finset.card_image_of_injOn, tree17Pairs_card]
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hpair
  have hlt₁ : a₁ < b₁ := (Finset.mem_filter.mp h₁).2.1
  have hlt₂ : a₂ < b₂ := (Finset.mem_filter.mp h₂).2.1
  simp only [Sym2.eq_iff] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

lemma tree17Graph_isAcyclic (i : Fin 5) : (tree17Graph i).IsAcyclic := by
  have hreach_aux : ∀ (n : ℕ) (x : Fin 17), depth17 i x ≤ n → (tree17Graph i).Reachable 0 x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := (depth17_eq_zero_iff i x).mp (Nat.le_zero.mp hx)
      subst hx0; exact Reachable.refl _
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Reachable.refl _
      · obtain ⟨hadj, hlt⟩ := parent17_spec i x hx0
        exact (ih (parent17 i x) (by omega)).trans hadj.symm.reachable
  have hconn : (tree17Graph i).Connected :=
    ⟨fun x y ↦ (hreach_aux 6 x (depth17_le_six i x)).symm.trans
      (hreach_aux 6 y (depth17_le_six i y))⟩
  have htree : (tree17Graph i).IsTree :=
    (tree17Graph i).isTree_iff_connected_and_card.mpr ⟨hconn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← (tree17Graph i).edgeFinset_card,
        tree17Graph_edgeFinset_card i, Fintype.card_fin]⟩
  exact htree.isAcyclic

end Papers.arxiv_2408_04599
