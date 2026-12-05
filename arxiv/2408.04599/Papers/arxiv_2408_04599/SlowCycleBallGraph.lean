module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Michael Krivelevich,
   "Components, large and small, Are as They Should Be II: Supercritical Percolation on Regular
   Graphs of Constant Degree", arXiv:2408.04599, https://arxiv.org/abs/2408.04599, DOI:
   https://doi.org/10.1093/imrn/rnaf167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs
public import Papers.arxiv_2408_04599.HighGirthCounterexample
public import Papers.arxiv_2408_04599.SlowBallGraph

import Mathlib.Tactic.FinCases

/-!
# Super-Block `C₄`-Tree Graph Family for the Local Expansion Counterexample

Auxiliary construction for `Papers/arxiv_2408_04599/BallGrowthCounterexample.lean`: a `3`-regular
graph `slowCycleBallGraph k g` formed as a depth-`k` `486`-ary tree of `969`-vertex super-blocks
(each joining two depth-`5` `3`-ary trees of `4`-cycles) attached at its `486^{k+1}` leaves to
disjoint high-girth cubic expanders `highGirthCubicGraph g`.

## Main declarations

- `Papers.arxiv_2408_04599.slowCycleBallGraph`: `3`-regular graph on `SlowCycleBallVert k g`.
- `Papers.arxiv_2408_04599.slowCycleBallGraph_isRegularOfDegree`: proof of `3`-regularity.
- `Papers.arxiv_2408_04599.slowCycleBallGraph_ball_ncard_le`: supermartingale upper bound
  `|B(v₀, R)| ≤ 1938 * (R + 1) * (1647 / 1000)^R` for `R ≤ 11 * k`.

## Source correspondence

- Supports `Papers/arxiv_2408_04599/BallGrowthCounterexample.lean` in disproving the unquantified
  statement of Lemma `\label{l: assumption to vtx expanson}`
  (`main.tex`, lines 158–168) at `d = 3`,
  `c = 2499 / 10000 < 1 / 4`.

## Formalization Notes

- None (auxiliary counterexample construction; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

section SlowCycleBallGraph

open SimpleGraph

/-! ### 1. Super-Block `C₄`-Tree Graph Construction & `3`-Regularity -/

/-- Index of a `4`-cycle inside a super-block: half `s : Bool`, depth `l : Fin 5`, and branch
`idx : Fin (3 ^ l)`. -/
abbrev C4Key := Bool × Σ l : Fin 5, Fin (3 ^ l.1)

/-- Number of `C₄` gadgets in a single super-block. -/
lemma card_c4Key_eq : Fintype.card C4Key = 242 := by
  have hsum : ∑ l : Fin 5, 3 ^ l.1 = 121 := by decide
  simp only [C4Key, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact congrArg (2 * ·) hsum

/-- Vertex inside a `969`-vertex super-block: either the central hub `Sum.inl ()` or a vertex
of one of the `242` `4`-cycles. -/
abbrev SBInner := Unit ⊕ (C4Key × Fin 4)

/-- Identifier of a super-block in the two depth-`k` `486`-ary trees. -/
abbrev SBId (k : ℕ) := Bool × Σ L : Fin (k + 1), Fin (486 ^ L.1)

/-- Number of super-block identifiers at depth `≤ k`. -/
lemma card_sbId_eq (k : ℕ) :
    Fintype.card (SBId k) = 2 * ∑ L : Fin (k + 1), 486 ^ L.1 := by
  simp only [SBId, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]

/-- Vertex of the super-block tree core. -/
abbrev SlowCycleTreeVert (k : ℕ) := SBId k × SBInner

/-- Vertex type of `slowCycleBallGraph k g`: tree core plus `486^{k+1}` expander copies. -/
abbrev SlowCycleBallVert (k g : ℕ) :=
  SlowCycleTreeVert k ⊕ (Fin (486 ^ (k + 1)) × (SL2Mod (3 ^ (g + 1)) × Bool))

/-- Adjacency relation on a `4`-cycle `0-1-3-2-0` in `Fin 4`. -/
def c4Adj (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨
  (x = 1 ∧ (y = 0 ∨ y = 3)) ∨
  (x = 2 ∧ (y = 0 ∨ y = 3)) ∨
  (x = 3 ∧ (y = 1 ∨ y = 2))

/-- Decidable instance for `c4Adj`. -/
instance instDecidableC4Adj (x y : Fin 4) : Decidable (c4Adj x y) := by
  unfold c4Adj; infer_instance

/-- Symmetry of `c4Adj`. -/
lemma c4Adj_symm {x y : Fin 4} (h : c4Adj x y) : c4Adj y x := by
  revert x y h; decide

/-- Irreflexivity of `c4Adj`. -/
lemma c4Adj_loopless (x : Fin 4) : ¬ c4Adj x x := by
  revert x; decide

/-- Encode an outgoing leaf port `(s, idx, b)` of a super-block into `Fin 486`. -/
def portOfSB (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) : Fin 486 :=
  ⟨(if s then 243 else 0) + 3 * idx.1 + b.1, by
    have := idx.2; have := b.2; split_ifs <;> omega⟩

/-- Decode the tree side `s : Bool` from a super-block port `p : Fin 486`. -/
def portS (p : Fin 486) : Bool := decide (243 ≤ p.1)

/-- Decode the depth-`4` `C₄` index from a super-block port `p : Fin 486`. -/
def portIdx (p : Fin 486) : Fin (3 ^ 4) :=
  ⟨(p.1 % 243) / 3, by have := p.2; omega⟩

/-- Decode the outgoing branch `Fin 3` from a super-block port `p : Fin 486`. -/
def portDigit (p : Fin 486) : Fin 3 :=
  ⟨(p.1 % 243) % 3, Nat.mod_lt _ (by decide)⟩

private lemma portOfSB_decode (p : Fin 486) :
    portOfSB (portS p) (portIdx p) (portDigit p) = p := by
  ext
  have hp : p.1 < 486 := p.2
  have hdiv_mod : 3 * ((p.1 % 243) / 3) + (p.1 % 243) % 3 = p.1 % 243 :=
    Nat.div_add_mod (p.1 % 243) 3
  by_cases hp243 : 243 ≤ p.1
  · have hdec : portS p = true := by simp [portS, hp243]
    have hmod : p.1 % 243 = p.1 - 243 := by omega
    simp only [portOfSB, hdec, ↓reduceIte, portIdx, portDigit]
    omega
  · have hlt : p.1 < 243 := Nat.lt_of_not_ge hp243
    have hdec : portS p = false := by simp [portS, hp243]
    have hmod : p.1 % 243 = p.1 := Nat.mod_eq_of_lt hlt
    simp only [portOfSB, hdec, Bool.false_eq_true, ↓reduceIte, portIdx, portDigit]
    omega

/-- `portS` recovers `s` from `portOfSB s idx b`. -/
lemma portS_portOfSB (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) :
    portS (portOfSB s idx b) = s := by
  have h1 : idx.1 < 81 := idx.2
  have h2 := b.2
  cases s <;> simp only [portS, portOfSB, Bool.false_eq_true, ↓reduceIte]
  · exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)

/-- `portIdx` recovers `idx` from `portOfSB s idx b`. -/
lemma portIdx_portOfSB (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) :
    portIdx (portOfSB s idx b) = idx := by
  ext
  have h1 : idx.1 < 81 := idx.2
  have h2 := b.2
  cases s <;> simp only [portIdx, portOfSB, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · have hm : (3 * idx.1 + b.1) % 243 = 3 * idx.1 + b.1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega
  · have hm : (243 + 3 * idx.1 + b.1) % 243 = 3 * idx.1 + b.1 := by
      rw [show 243 + 3 * idx.1 + b.1 = 243 + (3 * idx.1 + b.1) by omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega

/-- `portDigit` recovers `b` from `portOfSB s idx b`. -/
lemma portDigit_portOfSB (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) :
    portDigit (portOfSB s idx b) = b := by
  ext
  have h1 : idx.1 < 81 := idx.2
  have h2 := b.2
  cases s <;> simp only [portDigit, portOfSB, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · have hm : (3 * idx.1 + b.1) % 243 = 3 * idx.1 + b.1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega
  · have hm : (243 + 3 * idx.1 + b.1) % 243 = 3 * idx.1 + b.1 := by
      rw [show 243 + 3 * idx.1 + b.1 = 243 + (3 * idx.1 + b.1) by omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega

/-- Port vertex inside `SBInner` corresponding to `(s, idx, b)`. -/
def portVert (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) : SBInner :=
  Sum.inr ((s, ⟨⟨4, by decide⟩, idx⟩), ⟨1 + b.1, by have := b.2; omega⟩)

/-- Root `C₄` entry vertex `0` on half `s` of a super-block. -/
def c4Root (s : Bool) : SBInner :=
  Sum.inr ((s, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), 0)

/-- Definitional expansion of `c4Root`. -/
theorem c4Root_def (s : Bool) :
    c4Root s = Sum.inr ((s, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), 0) := rfl

/-- Adjacency relation of `slowCycleBallGraph k g`. -/
def slowCycleBallAdj (k g : ℕ) (u v : SlowCycleBallVert k g) : Prop :=
  (∃ (sb : SBId k) (ck : C4Key) (x y : Fin 4),
    u = Sum.inl (sb, Sum.inr (ck, x)) ∧ v = Sum.inl (sb, Sum.inr (ck, y)) ∧ c4Adj x y) ∨
  (∃ (sb : SBId k) (s : Bool),
    let u₀ : SlowCycleBallVert k g := Sum.inl (sb, Sum.inl ())
    let v₀ : SlowCycleBallVert k g := Sum.inl (sb, c4Root s)
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (sb : SBId k) (s : Bool) (l : Fin 5) (hl : l.1 < 4) (idx : Fin (3 ^ l.1)) (b : Fin 3),
    let l' : Fin 5 := ⟨l.1 + 1, by omega⟩
    let idx' : Fin (3 ^ l'.1) :=
      ⟨3 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩
    let u₀ : SlowCycleBallVert k g :=
      Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), ⟨1 + b.1, by have := b.2; omega⟩))
    let v₀ : SlowCycleBallVert k g := Sum.inl (sb, Sum.inr ((s, ⟨l', idx'⟩), 0))
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (let u₀ : SlowCycleBallVert k g :=
      Sum.inl ((false, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
   let v₀ : SlowCycleBallVert k g :=
      Sum.inl ((true, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
   (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (st : Bool) (L : Fin (k + 1)) (hL : L.1 < k) (I : Fin (486 ^ L.1))
      (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3),
    let p := portOfSB s idx b
    let L' : Fin (k + 1) := ⟨L.1 + 1, Nat.succ_lt_succ hL⟩
    let I' : Fin (486 ^ L'.1) :=
      ⟨486 * I.1 + p.1, by rw [pow_succ']; have := I.2; have := p.2; omega⟩
    let u₀ : SlowCycleBallVert k g := Sum.inl ((st, ⟨L, I⟩), portVert s idx b)
    let v₀ : SlowCycleBallVert k g := Sum.inl ((st, ⟨L', I'⟩), Sum.inl ())
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (st : Bool) (I : Fin (486 ^ k)) (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3),
    let p := portOfSB s idx b
    let m : Fin (486 ^ (k + 1)) :=
      ⟨486 * I.1 + p.1, by rw [pow_succ']; have := I.2; have := p.2; omega⟩
    let u₀ : SlowCycleBallVert k g :=
      Sum.inl ((st, ⟨⟨k, Nat.lt_succ_self k⟩, I⟩), portVert s idx b)
    let v₀ : SlowCycleBallVert k g := Sum.inr (m, if st then expPortalB g else expPortalA g)
    (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) ∨
  (∃ (m : Fin (486 ^ (k + 1))) (x y : SL2Mod (3 ^ (g + 1)) × Bool),
    u = Sum.inr (m, x) ∧ v = Sum.inr (m, y) ∧
      (highGirthCubicGraph g).Adj x y ∧ s(x, y) ≠ s(expPortalA g, expPortalB g))

/-- Symmetry of `slowCycleBallAdj`. -/
lemma slowCycleBallAdj_symm (k g : ℕ) {u v : SlowCycleBallVert k g}
    (h : slowCycleBallAdj k g u v) : slowCycleBallAdj k g v u := by
  rcases h with ⟨sb, ck, x, y, rfl, rfl, hxy⟩ | ⟨sb, s, h | h⟩ |
    ⟨sb, s, l, hl, idx, b, h | h⟩ | (h | h) |
    ⟨st, L, hL, I, s, idx, b, h | h⟩ | ⟨st, I, s, idx, b, h | h⟩ |
    ⟨m, x, y, rfl, rfl, hadj, hne⟩
  · exact Or.inl ⟨sb, ck, y, x, rfl, rfl, c4Adj_symm hxy⟩
  · exact Or.inr (Or.inl ⟨sb, s, Or.inr ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inl ⟨sb, s, Or.inl ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨sb, s, l, hl, idx, b, Or.inr ⟨h.2, h.1⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sb, s, l, hl, idx, b, Or.inl ⟨h.2, h.1⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨st, L, hL, I, s, idx, b, Or.inr ⟨h.2, h.1⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨st, L, hL, I, s, idx, b, Or.inl ⟨h.2, h.1⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨st, I, s, idx, b, Or.inr ⟨h.2, h.1⟩⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨st, I, s, idx, b, Or.inl ⟨h.2, h.1⟩⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨m, y, x, rfl, rfl, hadj.symm, by rwa [Sym2.eq_swap]⟩)))))

/-- Irreflexivity of `slowCycleBallAdj`. -/
lemma slowCycleBallAdj_loopless (k g : ℕ) (u : SlowCycleBallVert k g) :
    ¬ slowCycleBallAdj k g u u := by
  rintro (⟨sb, ck, x, y, hu, hv, hxy⟩ | ⟨sb, s, h | h⟩ |
    ⟨sb, s, l, hl, idx, b, h | h⟩ | (h | h) |
    ⟨st, L, hL, I, s, idx, b, h | h⟩ | ⟨st, I, s, idx, b, h | h⟩ |
    ⟨m, x, y, hu, hv, hadj, _⟩)
  · have h1 := Prod.mk.inj (Sum.inl.inj (hu.symm.trans hv))
    have hy : x = y := congrArg Prod.snd (Sum.inr.inj h1.2)
    subst hy; exact c4Adj_loopless x hxy
  · have h1 := (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).2
    cases h1
  · have h1 := (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).2
    cases h1
  · have h1 := Sum.inr.inj (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).2
    have h2 := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1) h1
    dsimp at h2; omega
  · have h1 := Sum.inr.inj (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).2
    have h2 := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1) h1
    dsimp at h2; omega
  · cases h.1.symm.trans h.2
  · cases h.1.symm.trans h.2
  · have h1 := (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).1
    have h2 := congrArg (fun z : SBId k ↦ z.2.1.1) h1
    dsimp at h2; omega
  · have h1 := (Prod.mk.inj (Sum.inl.inj (h.1.symm.trans h.2))).1
    have h2 := congrArg (fun z : SBId k ↦ z.2.1.1) h1
    dsimp at h2; omega
  · cases h.1.symm.trans h.2
  · cases h.1.symm.trans h.2
  · rw [hu] at hv
    have hy : x = y := congrArg Prod.snd (Sum.inr.inj hv)
    subst hy; exact (highGirthCubicGraph g).loopless.irrefl x hadj

/-- `3`-regular super-block `C₄`-tree graph attached to `486^{k+1}` copies of
`highGirthCubicGraph g`. -/
def slowCycleBallGraph (k g : ℕ) : SimpleGraph (SlowCycleBallVert k g) where
  Adj := slowCycleBallAdj k g
  symm := ⟨fun _ _ h ↦ slowCycleBallAdj_symm k g h⟩
  loopless := ⟨fun u h ↦ slowCycleBallAdj_loopless k g u h⟩

private lemma c4Key_inj {s s' : Bool} {l l' : Fin 5} {idx : Fin (3 ^ l.1)}
    {idx' : Fin (3 ^ l'.1)} {x x' : Fin 4}
    (h : (((s, (⟨l, idx⟩ : Σ m : Fin 5, Fin (3 ^ m.1))), x) : C4Key × Fin 4) =
      ((s', (⟨l', idx'⟩ : Σ m : Fin 5, Fin (3 ^ m.1))), x')) :
    s = s' ∧ l = l' ∧ x = x' ∧ HEq idx idx' := by
  rcases Prod.mk.inj h with ⟨hck, rfl⟩
  rcases Prod.mk.inj hck with ⟨rfl, hsig⟩
  rcases Sigma.mk.inj hsig with ⟨rfl, hidx⟩
  exact ⟨rfl, rfl, rfl, hidx⟩

private lemma sbId_inj {k : ℕ} {st st' : Bool} {L L' : Fin (k + 1)}
    {I : Fin (486 ^ L.1)} {I' : Fin (486 ^ L'.1)}
    (h : ((st, (⟨L, I⟩ : Σ M : Fin (k + 1), Fin (486 ^ M.1))) : SBId k) =
      (st', (⟨L', I'⟩ : Σ M : Fin (k + 1), Fin (486 ^ M.1)))) :
    st = st' ∧ L = L' ∧ HEq I I' := by
  rcases Prod.mk.inj h with ⟨rfl, hsig⟩
  rcases Sigma.mk.inj hsig with ⟨rfl, hI⟩
  exact ⟨rfl, rfl, hI⟩

/-- Third neighbor of the central hub `Sum.inl ()` of super-block `sb` (parent port or partner
root hub). -/
def sbRootNbr (k g : ℕ) (sb : SBId k) : SlowCycleBallVert k g :=
  if hL0 : sb.2.1.1 = 0 then
    Sum.inl ((!sb.1, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
  else
    let p : Fin 486 := ⟨sb.2.2.1 % 486, Nat.mod_lt _ (by decide)⟩
    let I_par : Fin (486 ^ (sb.2.1.1 - 1)) :=
      ⟨sb.2.2.1 / 486, Nat.div_lt_of_lt_mul (by
        have hL_eq : sb.2.1.1 = (sb.2.1.1 - 1) + 1 := by omega
        have hlt : sb.2.2.1 < 486 ^ ((sb.2.1.1 - 1) + 1) := hL_eq ▸ sb.2.2.2
        rwa [pow_succ'] at hlt)⟩
    Sum.inl ((sb.1, ⟨⟨sb.2.1.1 - 1, by omega⟩, I_par⟩),
      portVert (portS p) (portIdx p) (portDigit p))

/-- Definitional expansion of `sbRootNbr`. -/
theorem sbRootNbr_def (k g : ℕ) (sb : SBId k) :
    sbRootNbr k g sb =
      if hL0 : sb.2.1.1 = 0 then
        Sum.inl ((!sb.1, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
      else
        let p : Fin 486 := ⟨sb.2.2.1 % 486, Nat.mod_lt _ (by decide)⟩
        let I_par : Fin (486 ^ (sb.2.1.1 - 1)) :=
          ⟨sb.2.2.1 / 486, Nat.div_lt_of_lt_mul (by
            have hL_eq : sb.2.1.1 = (sb.2.1.1 - 1) + 1 := by omega
            have hlt : sb.2.2.1 < 486 ^ ((sb.2.1.1 - 1) + 1) := hL_eq ▸ sb.2.2.2
            rwa [pow_succ'] at hlt)⟩
        Sum.inl ((sb.1, ⟨⟨sb.2.1.1 - 1, by omega⟩, I_par⟩),
          portVert (portS p) (portIdx p) (portDigit p)) := rfl

/-- Parent neighbor of vertex `0` of `4`-cycle `(s, l, idx)` inside super-block `sb`. -/
def c4ZeroNbr (k g : ℕ) (sb : SBId k) (s : Bool) (l : Fin 5) (idx : Fin (3 ^ l.1)) :
    SlowCycleBallVert k g :=
  if hl0 : l.1 = 0 then
    Sum.inl (sb, Sum.inl ())
  else
    let idx_par : Fin (3 ^ (l.1 - 1)) :=
      ⟨idx.1 / 3, Nat.div_lt_of_lt_mul (by
        have hl_eq : l.1 = (l.1 - 1) + 1 := by omega
        have hlt : idx.1 < 3 ^ ((l.1 - 1) + 1) := hl_eq ▸ idx.2
        rwa [pow_succ'] at hlt)⟩
    let b : Fin 3 := ⟨idx.1 % 3, Nat.mod_lt _ (by decide)⟩
    Sum.inl (sb, Sum.inr ((s, ⟨⟨l.1 - 1, by omega⟩, idx_par⟩), ⟨1 + b.1, by have := b.2; omega⟩))

/-- Definitional expansion of `c4ZeroNbr`. -/
theorem c4ZeroNbr_def (k g : ℕ) (sb : SBId k) (s : Bool) (l : Fin 5) (idx : Fin (3 ^ l.1)) :
    c4ZeroNbr k g sb s l idx =
      if hl0 : l.1 = 0 then
        Sum.inl (sb, Sum.inl ())
      else
        let idx_par : Fin (3 ^ (l.1 - 1)) :=
          ⟨idx.1 / 3, Nat.div_lt_of_lt_mul (by
            have hl_eq : l.1 = (l.1 - 1) + 1 := by omega
            have hlt : idx.1 < 3 ^ ((l.1 - 1) + 1) := hl_eq ▸ idx.2
            rwa [pow_succ'] at hlt)⟩
        let b : Fin 3 := ⟨idx.1 % 3, Nat.mod_lt _ (by decide)⟩
        Sum.inl (sb, Sum.inr ((s, ⟨⟨l.1 - 1, by omega⟩, idx_par⟩),
          ⟨1 + b.1, by have := b.2; omega⟩)) := rfl

/-- Child neighbor along branch `b` of exit vertex `1 + b` of `4`-cycle `(s, l, idx)`. -/
def c4ChildNbr (k g : ℕ) (sb : SBId k) (s : Bool) (l : Fin 5) (idx : Fin (3 ^ l.1))
    (b : Fin 3) : SlowCycleBallVert k g :=
  if hl4 : l.1 < 4 then
    Sum.inl (sb, Sum.inr ((s, ⟨⟨l.1 + 1, by omega⟩,
      ⟨3 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩⟩), 0))
  else
    let idx4 : Fin (3 ^ 4) := ⟨idx.1, by
      have : l.1 = 4 := by have := l.2; omega
      simpa [this] using idx.2⟩
    let p := portOfSB s idx4 b
    if hLk : sb.2.1.1 < k then
      Sum.inl ((sb.1, ⟨⟨sb.2.1.1 + 1, Nat.succ_lt_succ hLk⟩,
        ⟨486 * sb.2.2.1 + p.1, by rw [pow_succ']; have := sb.2.2.2; have := p.2; omega⟩⟩),
        Sum.inl ())
    else
      Sum.inr (⟨486 * sb.2.2.1 + p.1, by
        have hLk_eq : sb.2.1.1 = k := by have := sb.2.1.2; omega
        have hlt : sb.2.2.1 < 486 ^ k := by simpa [hLk_eq] using sb.2.2.2
        rw [pow_succ']; have := p.2; omega⟩,
        if sb.1 then expPortalB g else expPortalA g)

/-- Explicit neighbor finset of a vertex in `slowCycleBallGraph k g`. -/
noncomputable def slowCycleBallNeighbors (k g : ℕ) (u : SlowCycleBallVert k g) :
    Finset (SlowCycleBallVert k g) := by
  classical
  exact match u with
  | Sum.inl (sb, Sum.inl ()) =>
    {Sum.inl (sb, c4Root false), Sum.inl (sb, c4Root true), sbRootNbr k g sb}
  | Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), x)) =>
    if x = 0 then
      {Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 1)),
       Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 2)),
       c4ZeroNbr k g sb s l idx}
    else if x = 1 then
      {Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 0)),
       Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 3)),
       c4ChildNbr k g sb s l idx 0}
    else if x = 2 then
      {Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 0)),
       Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 3)),
       c4ChildNbr k g sb s l idx 1}
    else
      {Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 1)),
       Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 2)),
       c4ChildNbr k g sb s l idx 2}
  | Sum.inr (m, x) =>
    let p : Fin 486 := ⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩
    let I : Fin (486 ^ k) :=
      ⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩
    let treeNbr : SlowCycleBallVert k g :=
      Sum.inl ((decide (x = expPortalB g), ⟨⟨k, Nat.lt_succ_self k⟩, I⟩),
        portVert (portS p) (portIdx p) (portDigit p))
    let base := ((highGirthCubicGraph g).neighborFinset x).image
      (fun y ↦ (Sum.inr (m, y) : SlowCycleBallVert k g))
    if x = expPortalA g then insert treeNbr (base.erase (Sum.inr (m, expPortalB g)))
    else if x = expPortalB g then insert treeNbr (base.erase (Sum.inr (m, expPortalA g)))
    else base

private lemma sbInner_c4_mk_eq {s : Bool} {l₁ l₂ : Fin 5} {idx₁ : Fin (3 ^ l₁.1)}
    {idx₂ : Fin (3 ^ l₂.1)} {x₁ x₂ : Fin 4}
    (hl : l₁ = l₂) (hidx : idx₁.1 = idx₂.1) (hx : x₁ = x₂) :
    (Sum.inr ((s, ⟨l₁, idx₁⟩), x₁) : SBInner) = Sum.inr ((s, ⟨l₂, idx₂⟩), x₂) := by
  subst hl; subst hx
  have hidx' : idx₁ = idx₂ := Fin.ext hidx
  subst hidx'; rfl

private lemma sbVert_root_eq {k : ℕ} {st : Bool} {L₁ L₂ : Fin (k + 1)}
    {I₁ : Fin (486 ^ L₁.1)} {I₂ : Fin (486 ^ L₂.1)}
    (hL : L₁ = L₂) (hI : I₁.1 = I₂.1) :
    (((st, ⟨L₁, I₁⟩), Sum.inl ()) : SlowCycleTreeVert k) = ((st, ⟨L₂, I₂⟩), Sum.inl ()) := by
  subst hL
  have hI' : I₁ = I₂ := Fin.ext hI
  subst hI'; rfl

private lemma c4ZeroNbr_adj (k g : ℕ) (sb : SBId k) (s : Bool) (l : Fin 5) (idx : Fin (3 ^ l.1)) :
    slowCycleBallAdj k g (Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), 0)))
      (c4ZeroNbr k g sb s l idx) := by
  simp only [c4ZeroNbr]
  by_cases hl0 : l.1 = 0
  · simp only [hl0, ↓reduceDIte]
    have hl_eq : l = ⟨0, by decide⟩ := Fin.ext hl0
    subst hl_eq
    have hidx_eq : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.2)
    subst hidx_eq
    exact Or.inr (Or.inl ⟨sb, s, Or.inr ⟨rfl, rfl⟩⟩)
  · simp only [hl0, ↓reduceDIte]
    let l_par : Fin 5 := ⟨l.1 - 1, by omega⟩
    have hl_lt : l_par.1 < 4 := by dsimp [l_par]; have := l.2; omega
    let idx_par : Fin (3 ^ l_par.1) :=
      ⟨idx.1 / 3, Nat.div_lt_of_lt_mul (by
        have hl_eq : l.1 = l_par.1 + 1 := by dsimp [l_par]; omega
        have hlt : idx.1 < 3 ^ (l_par.1 + 1) := hl_eq ▸ idx.2
        rwa [pow_succ'] at hlt)⟩
    let b : Fin 3 := ⟨idx.1 % 3, Nat.mod_lt _ (by decide)⟩
    refine Or.inr (Or.inr (Or.inl ⟨sb, s, l_par, hl_lt, idx_par, b, Or.inr ⟨?_, rfl⟩⟩))
    have hl_eq : (⟨l_par.1 + 1, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp [l_par]; omega)
    have hidx_eq : 3 * idx_par.1 + b.1 = idx.1 := Nat.div_add_mod idx.1 3
    congr 2; exact sbInner_c4_mk_eq hl_eq.symm hidx_eq.symm rfl

private lemma c4ChildNbr_adj (k g : ℕ) (sb : SBId k) (s : Bool) (l : Fin 5)
    (idx : Fin (3 ^ l.1)) (b : Fin 3) :
    slowCycleBallAdj k g
      (Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), ⟨1 + b.1, by have := b.2; omega⟩)))
      (c4ChildNbr k g sb s l idx b) := by
  simp only [c4ChildNbr]
  by_cases hl4 : l.1 < 4
  · simp only [hl4, ↓reduceDIte]
    exact Or.inr (Or.inr (Or.inl ⟨sb, s, l, hl4, idx, b, Or.inl ⟨rfl, rfl⟩⟩))
  · simp only [hl4, ↓reduceDIte]
    have hl_val : l.1 = 4 := by have := l.2; omega
    have hl_eq : l = ⟨4, by decide⟩ := Fin.ext hl_val
    subst hl_eq
    let idx4 : Fin (3 ^ 4) := idx
    by_cases hLk : sb.2.1.1 < k
    · simp only [hLk, ↓reduceDIte]
      rcases sb with ⟨st, L, I⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨st, L, hLk, I, s, idx4, b, Or.inl ⟨rfl, rfl⟩⟩))))
    · simp only [hLk, ↓reduceDIte]
      rcases sb with ⟨st, L, I⟩
      have hL_val : L.1 = k := by have hlt := L.2; dsimp at hLk; omega
      have hLk_eq : L = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hL_val
      subst hLk_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨st, I, s, idx4, b, Or.inl ⟨rfl, rfl⟩⟩)))))

/-- Characterization of membership in `slowCycleBallNeighbors k g u`. -/
lemma mem_slowCycleBallNeighbors_iff (k g : ℕ) (u w : SlowCycleBallVert k g) :
    w ∈ slowCycleBallNeighbors k g u ↔ (slowCycleBallGraph k g).Adj u w := by
  classical
  change w ∈ slowCycleBallNeighbors k g u ↔ slowCycleBallAdj k g u w
  cases u with
  | inl t =>
    rcases t with ⟨sb, vi⟩
    cases vi with
    | inl unitVal =>
      cases unitVal
      simp only [slowCycleBallNeighbors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl ⟨sb, false, Or.inl ⟨rfl, rfl⟩⟩)
        · exact Or.inr (Or.inl ⟨sb, true, Or.inl ⟨rfl, rfl⟩⟩)
        · rcases sb with ⟨st, L, I⟩
          simp only [sbRootNbr]
          by_cases hL0 : L.1 = 0
          · simp only [hL0, ↓reduceDIte]
            have hL_eq : L = ⟨0, Nat.succ_pos k⟩ := Fin.ext hL0
            subst hL_eq
            have hI_eq : I = ⟨0, pow_pos (by decide) 0⟩ := Fin.ext (Nat.lt_one_iff.mp I.2)
            subst hI_eq
            rcases st with _ | _
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
          · simp only [hL0, ↓reduceDIte]
            let L_par : Fin (k + 1) := ⟨L.1 - 1, by omega⟩
            have hL_lt : L_par.1 < k := by dsimp [L_par]; have := L.2; omega
            let I_par : Fin (486 ^ L_par.1) :=
              ⟨I.1 / 486, Nat.div_lt_of_lt_mul (by
                have hL_eq : L.1 = L_par.1 + 1 := by dsimp [L_par]; omega
                have hlt : I.1 < 486 ^ (L_par.1 + 1) := hL_eq ▸ I.2
                rwa [pow_succ'] at hlt)⟩
            let p : Fin 486 := ⟨I.1 % 486, Nat.mod_lt _ (by decide)⟩
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨st, L_par, hL_lt, I_par, portS p, portIdx p, portDigit p, Or.inr ⟨?_, rfl⟩⟩))))
            have hp_eq : (portOfSB (portS p) (portIdx p) (portDigit p)).1 = I.1 % 486 :=
              congrArg Fin.val (portOfSB_decode p)
            have hL_eq : L = ⟨L_par.1 + 1, Nat.succ_lt_succ hL_lt⟩ :=
              Fin.ext (by dsimp [L_par]; omega)
            have hI_eq :
                I.1 = 486 * I_par.1 + (portOfSB (portS p) (portIdx p) (portDigit p)).1 := by
              dsimp [I_par]; rw [hp_eq]; exact (Nat.div_add_mod I.1 486).symm
            exact congrArg Sum.inl (sbVert_root_eq hL_eq hI_eq)
      · rintro (⟨_, _, _, _, hu, _, _⟩ | ⟨sb', s', ⟨hu, rfl⟩ | ⟨hu, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | (⟨hu, rfl⟩ | ⟨hu, rfl⟩) |
          ⟨st', L', hL', I', s', idx', b', ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ |
          ⟨_, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | ⟨_, _, _, hu, _, _, _⟩)
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inl.inj hu)
          cases s' <;> simp
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨hsb, _⟩ := Prod.mk.inj (Sum.inl.inj hu)
          subst hsb; right; right; simp [sbRootNbr]
        · obtain ⟨hsb, _⟩ := Prod.mk.inj (Sum.inl.inj hu)
          subst hsb; right; right; simp [sbRootNbr]
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨hsb, _⟩ := Prod.mk.inj (Sum.inl.inj hu)
          rcases sb with ⟨st, L, I⟩
          obtain ⟨rfl, hL, hI⟩ := sbId_inj hsb
          have hL_val : L.1 = L'.1 + 1 := congrArg Fin.val hL
          subst hL
          have hI_val : I.1 = 486 * I'.1 + (portOfSB s' idx' b').1 :=
            congrArg Fin.val (eq_of_heq hI)
          have hne0 : (⟨L'.1 + 1, Nat.succ_lt_succ hL'⟩ : Fin (k + 1)).1 ≠ 0 := by dsimp; omega
          have hp := (portOfSB s' idx' b').2
          have hdiv : I.1 / 486 = I'.1 := by omega
          have hmod : I.1 % 486 = (portOfSB s' idx' b').1 := by omega
          right; right; simp only [sbRootNbr, hne0, ↓reduceDIte]
          have hp_eq : (⟨I.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) =
              portOfSB s' idx' b' := Fin.ext hmod
          rw [hp_eq, portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB]
          have hL_eq : (⟨(⟨L'.1 + 1, Nat.succ_lt_succ hL'⟩ : Fin (k + 1)).1 - 1,
              by omega⟩ : Fin (k + 1)) = L' := Fin.ext rfl
          congr 1
          exact Prod.ext (Prod.ext rfl (Sigma.ext hL_eq (heq_of_eq (Fin.ext hdiv.symm)))) rfl
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · cases hu
        · cases hu
    | inr p =>
      rcases p with ⟨⟨s, ⟨l, idx⟩⟩, x⟩
      have h_adj_elim' :
          ∀ {w : SlowCycleBallVert k g},
            slowCycleBallAdj k g (Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), x))) w →
              (∃ y : Fin 4, c4Adj x y ∧ w = Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), y))) ∨
              (x = 0 ∧ w = c4ZeroNbr k g sb s l idx) ∨
              (∃ b : Fin 3, x.1 = 1 + b.1 ∧ w = c4ChildNbr k g sb s l idx b) := by
        intro w hw
        rcases hw with ⟨sb', ck', x', y', hu, rfl, hxy⟩ | ⟨sb', s', ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ |
          ⟨sb', s', l', hl', idx', b', ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
          ⟨st', L', hL', I', s', idx', b', ⟨hu, rfl⟩ | ⟨hu, _⟩⟩ |
          ⟨st', I', s', idx', b', ⟨hu, rfl⟩ | ⟨hu, _⟩⟩ | ⟨_, _, _, hu, _, _, _⟩
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          obtain ⟨rfl, rfl, rfl, hidx⟩ := c4Key_inj (Sum.inr.inj h2); subst hidx
          exact Or.inl ⟨y', hxy, rfl⟩
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          obtain ⟨rfl, hl0, rfl, _⟩ := c4Key_inj (Sum.inr.inj h2)
          have hl_val : l.1 = 0 := congrArg Fin.val hl0
          exact Or.inr (Or.inl ⟨rfl, by simp [c4ZeroNbr, hl_val]⟩)
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          obtain ⟨rfl, rfl, hx, hidx⟩ := c4Key_inj (Sum.inr.inj h2); subst hidx
          exact Or.inr (Or.inr ⟨b', congrArg Fin.val hx, by simp [c4ChildNbr, hl']⟩)
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          obtain ⟨rfl, hl_eq, rfl, hidx⟩ := c4Key_inj (Sum.inr.inj h2)
          have hl_val : l.1 = l'.1 + 1 := congrArg Fin.val hl_eq
          subst hl_eq
          have hidx_val : idx.1 = 3 * idx'.1 + b'.1 := congrArg Fin.val (eq_of_heq hidx)
          have hl0 : (⟨l'.1 + 1, by omega⟩ : Fin 5).1 ≠ 0 := by dsimp; omega
          have hb := b'.2
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          simp only [c4ZeroNbr, hl0, ↓reduceDIte]
          have hl_sub : (⟨(⟨l'.1 + 1, by omega⟩ : Fin 5).1 - 1, by omega⟩ : Fin 5) = l' :=
            Fin.ext rfl
          have hdiv : idx.1 / 3 = idx'.1 := by omega
          have hmod : (⟨1 + idx.1 % 3, by have := Nat.mod_lt idx.1 (by decide : 0 < 3); omega⟩ :
              Fin 4) = ⟨1 + b'.1, by omega⟩ := Fin.ext (by dsimp; omega)
          congr 2; exact sbInner_c4_mk_eq hl_sub.symm hdiv.symm hmod.symm
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨hsb, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          subst hsb
          obtain ⟨rfl, hl4, hx, hidx⟩ := c4Key_inj (Sum.inr.inj h2)
          subst hl4
          have hnl4 : ¬ (⟨4, by decide⟩ : Fin 5).1 < 4 := by decide
          refine Or.inr (Or.inr ⟨b', congrArg Fin.val hx, ?_⟩)
          simp only [c4ChildNbr, hnl4, ↓reduceDIte, hL']
          have hidx' : idx = idx' := eq_of_heq hidx
          subst hidx'
          rfl
        · cases (Prod.mk.inj (Sum.inl.inj hu)).2
        · obtain ⟨hsb, h2⟩ := Prod.mk.inj (Sum.inl.inj hu)
          subst hsb
          obtain ⟨rfl, hl4, hx, hidx⟩ := c4Key_inj (Sum.inr.inj h2)
          subst hl4
          have hnl4 : ¬ (⟨4, by decide⟩ : Fin 5).1 < 4 := by decide
          have hnlk : ¬ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 < k := by dsimp; omega
          refine Or.inr (Or.inr ⟨b', congrArg Fin.val hx, ?_⟩)
          simp only [c4ChildNbr, hnl4, ↓reduceDIte, hnlk]
          have hidx' : idx = idx' := eq_of_heq hidx
          subst hidx'
          rfl
        · cases hu
        · cases hu
      fin_cases x
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 0, 1, rfl, rfl, by decide⟩
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 0, 2, rfl, rfl, by decide⟩
            · exact c4ZeroNbr_adj k g sb s l idx
          · intro hw
            rcases h_adj_elim' hw with ⟨y, hxy, rfl⟩ | ⟨_, rfl⟩ | ⟨b, hb, _⟩
            · fin_cases y <;> simp_all [c4Adj]
            · exact Or.inr (Or.inr rfl)
            · have : (0 : ℕ) = 1 + b.1 := hb; omega
        all_goals exact absurd rfl h0
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 1, 0, rfl, rfl, by decide⟩
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 1, 3, rfl, rfl, by decide⟩
            · exact c4ChildNbr_adj k g sb s l idx 0
          · intro hw
            rcases h_adj_elim' hw with ⟨y, hxy, rfl⟩ | ⟨h0', _⟩ | ⟨b, hb, rfl⟩
            · fin_cases y <;> simp_all [c4Adj]
            · cases h0'
            · have hb0 : b = 0 := Fin.ext (by dsimp at hb; omega)
              subst hb0; exact Or.inr (Or.inr rfl)
        all_goals exact absurd rfl h1
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 2, 0, rfl, rfl, by decide⟩
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 2, 3, rfl, rfl, by decide⟩
            · exact c4ChildNbr_adj k g sb s l idx 1
          · intro hw
            rcases h_adj_elim' hw with ⟨y, hxy, rfl⟩ | ⟨h0', _⟩ | ⟨b, hb, rfl⟩
            · fin_cases y <;> simp_all [c4Adj]
            · cases h0'
            · have hb1 : b = 1 := Fin.ext (by dsimp at hb; omega)
              subst hb1; exact Or.inr (Or.inr rfl)
        · exact absurd rfl h2
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 3, 1, rfl, rfl, by decide⟩
            · exact Or.inl ⟨sb, (s, ⟨l, idx⟩), 3, 2, rfl, rfl, by decide⟩
            · exact c4ChildNbr_adj k g sb s l idx 2
          · intro hw
            rcases h_adj_elim' hw with ⟨y, hxy, rfl⟩ | ⟨h0', _⟩ | ⟨b, hb, rfl⟩
            · fin_cases y <;> simp_all [c4Adj]
            · cases h0'
            · have hb2 : b = 2 := Fin.ext (by dsimp at hb; omega)
              subst hb2; exact Or.inr (Or.inr rfl)
  | inr q =>
    rcases q with ⟨m, x⟩
    simp only [slowCycleBallNeighbors]
    by_cases hxA : x = expPortalA g
    · subst hxA
      simp only [↓reduceIte, expPortalA_ne_expPortalB g, decide_false, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨hne, y, hadj, rfl⟩)
        · let p : Fin 486 := ⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩
          let I : Fin (486 ^ k) :=
            ⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨false, I, portS p, portIdx p, portDigit p, Or.inr ⟨?_, rfl⟩⟩)))))
          have hp_eq : (portOfSB (portS p) (portIdx p) (portDigit p)).1 = m.1 % 486 :=
            congrArg Fin.val (portOfSB_decode p)
          congr 1; refine Prod.ext (Fin.ext ?_) rfl
          dsimp [I]; rw [hp_eq]; exact (Nat.div_add_mod m.1 486).symm
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨m, expPortalA g, y, rfl, rfl, hadj, ?_⟩)))))
          intro hsym; rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hne rfl
          · exact expPortalA_ne_expPortalB g h1
      · rintro (⟨_, _, _, _, hu, _, _⟩ | ⟨_, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
          ⟨_, _, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
          ⟨st', I', s', idx', b', ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ |
          ⟨m', x', y', hu, rfl, hadj, hne⟩)
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · cases hu
        · have h1 := Sum.inr.inj hu
          have hm : m = ⟨486 * I'.1 + (portOfSB s' idx' b').1, by
              rw [pow_succ']; have := I'.2; have := (portOfSB s' idx' b').2; omega⟩ :=
            congrArg Prod.fst h1
          have hx : expPortalA g = (if st' then expPortalB g else expPortalA g) :=
            congrArg Prod.snd h1
          rcases st' with _ | _
          · left
            have hm_eq : m.1 = 486 * I'.1 + (portOfSB s' idx' b').1 := congrArg Fin.val hm
            have hp_lt := (portOfSB s' idx' b').2
            have hdiv : m.1 / 486 = I'.1 := by omega
            have hmod : m.1 % 486 = (portOfSB s' idx' b').1 := by omega
            have hp_eq : (⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) =
                portOfSB s' idx' b' := Fin.ext hmod
            rw [hp_eq, portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB]
            have hI_eq : (⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩ :
                Fin (486 ^ k)) = I' := Fin.ext hdiv
            congr 2
            exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq hI_eq.symm))
          · exact absurd hx (expPortalA_ne_expPortalB g)
        · have h1 := Sum.inr.inj hu
          have hm : m = m' := congrArg Prod.fst h1
          have hx : expPortalA g = x' := congrArg Prod.snd h1
          subst m'; subst hx; right
          refine ⟨fun hyB ↦ hne ?_, y', hadj, rfl⟩
          have hyB' : y' = expPortalB g := congrArg Prod.snd (Sum.inr.inj hyB)
          rw [hyB']
    · by_cases hxB : x = expPortalB g
      · subst hxB
        simp only [hxA, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
          mem_neighborFinset]
        constructor
        · rintro (rfl | ⟨hne, y, hadj, rfl⟩)
          · let p : Fin 486 := ⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩
            let I : Fin (486 ^ k) :=
              ⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨true, I, portS p, portIdx p, portDigit p, Or.inr ⟨?_, rfl⟩⟩)))))
            have hp_eq : (portOfSB (portS p) (portIdx p) (portDigit p)).1 = m.1 % 486 :=
              congrArg Fin.val (portOfSB_decode p)
            congr 1; refine Prod.ext (Fin.ext ?_) rfl
            dsimp [I]; rw [hp_eq]; exact (Nat.div_add_mod m.1 486).symm
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨m, expPortalB g, y, rfl, rfl, hadj, ?_⟩)))))
            intro hsym; rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact expPortalA_ne_expPortalB g h1.symm
            · exact hne rfl
        · rintro (⟨_, _, _, _, hu, _, _⟩ | ⟨_, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨_, _, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨st', I', s', idx', b', ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ |
            ⟨m', x', y', hu, rfl, hadj, hne⟩)
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · have h1 := Sum.inr.inj hu
            have hm : m = ⟨486 * I'.1 + (portOfSB s' idx' b').1, by
                rw [pow_succ']; have := I'.2; have := (portOfSB s' idx' b').2; omega⟩ :=
              congrArg Prod.fst h1
            have hx : expPortalB g = (if st' then expPortalB g else expPortalA g) :=
              congrArg Prod.snd h1
            rcases st' with _ | _
            · exact absurd hx (expPortalA_ne_expPortalB g).symm
            · left
              have hm_eq : m.1 = 486 * I'.1 + (portOfSB s' idx' b').1 := congrArg Fin.val hm
              have hp_lt := (portOfSB s' idx' b').2
              have hdiv : m.1 / 486 = I'.1 := by omega
              have hmod : m.1 % 486 = (portOfSB s' idx' b').1 := by omega
              have hp_eq : (⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) =
                  portOfSB s' idx' b' := Fin.ext hmod
              rw [hp_eq, portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB]
              have hI_eq : (⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩ :
                  Fin (486 ^ k)) = I' := Fin.ext hdiv
              congr 2
              exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq hI_eq.symm))
          · have h1 := Sum.inr.inj hu
            have hm : m = m' := congrArg Prod.fst h1
            have hx : expPortalB g = x' := congrArg Prod.snd h1
            subst m'; subst hx; right
            refine ⟨fun hyA ↦ hne ?_, y', hadj, rfl⟩
            have hyA' : y' = expPortalA g := congrArg Prod.snd (Sum.inr.inj hyA)
            rw [hyA', Sym2.eq_swap]
      · simp only [hxA, hxB, ↓reduceIte, Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨y, hadj, rfl⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, x, y, rfl, rfl, hadj, ?_⟩)))))
          intro hsym; rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxA h1
          · exact hxB h1
        · rintro (⟨_, _, _, _, hu, _, _⟩ | ⟨_, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | (⟨hu, _⟩ | ⟨hu, _⟩) |
            ⟨_, _, _, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
            ⟨st', _, _, _, _, ⟨hu, _⟩ | ⟨hu, rfl⟩⟩ |
            ⟨m', x', y', hu, rfl, hadj, _⟩)
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · have h1 := Sum.inr.inj hu
            have hx : x = (if st' then expPortalB g else expPortalA g) := congrArg Prod.snd h1
            cases st' <;> simp_all
          · have h1 := Sum.inr.inj hu
            have hm : m = m' := congrArg Prod.fst h1
            have hx : x = x' := congrArg Prod.snd h1
            subst m'; subst hx; exact ⟨y', hadj, rfl⟩

/-- Locally finite instance for `slowCycleBallGraph k g`. -/
noncomputable instance instSlowCycleBallLocallyFinite (k g : ℕ) :
    (slowCycleBallGraph k g).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (slowCycleBallNeighbors k g u) (mem_slowCycleBallNeighbors_iff k g u)

private lemma c4ChildNbr_ne_c4Vert {k g : ℕ} (sb : SBId k) (s : Bool) (l : Fin 5)
    (idx : Fin (3 ^ l.1)) (b : Fin 3) (y : Fin 4) :
    c4ChildNbr k g sb s l idx b ≠ Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), y)) := by
  intro h
  simp only [c4ChildNbr] at h
  split_ifs at h
  · obtain ⟨_, h2⟩ := Prod.mk.inj (Sum.inl.inj h)
    have hl_val := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1) (Sum.inr.inj h2)
    dsimp at hl_val; omega
  · cases (Prod.mk.inj (Sum.inl.inj h)).2

/-- `slowCycleBallGraph k g` is `3`-regular. -/
lemma slowCycleBallGraph_isRegularOfDegree (k g : ℕ) :
    (slowCycleBallGraph k g).IsRegularOfDegree 3 := by
  classical
  intro u
  have hnb : (slowCycleBallGraph k g).neighborFinset u = slowCycleBallNeighbors k g u := by
    ext w; rw [mem_neighborFinset, mem_slowCycleBallNeighbors_iff]
  rw [← card_neighborFinset_eq_degree, hnb]
  cases u with
  | inl t =>
    rcases t with ⟨sb, vi⟩
    cases vi with
    | inl unitVal =>
      cases unitVal
      simp only [slowCycleBallNeighbors]
      have h12 : (Sum.inl (sb, c4Root false) : SlowCycleBallVert k g) ≠
          Sum.inl (sb, c4Root true) := by
        intro h
        have := congrArg (fun z : C4Key × Fin 4 ↦ z.1.1)
          (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj h)).2)
        simp at this
      have h13 : (Sum.inl (sb, c4Root false) : SlowCycleBallVert k g) ≠ sbRootNbr k g sb := by
        intro h; simp only [sbRootNbr] at h
        split_ifs at h
        · cases (Prod.mk.inj (Sum.inl.inj h)).2
        · have h1 := (Prod.mk.inj (Sum.inl.inj h)).2
          have h2 := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1) (Sum.inr.inj h1)
          dsimp [c4Root, portVert] at h2; omega
      have h23 : (Sum.inl (sb, c4Root true) : SlowCycleBallVert k g) ≠ sbRootNbr k g sb := by
        intro h; simp only [sbRootNbr] at h
        split_ifs at h
        · cases (Prod.mk.inj (Sum.inl.inj h)).2
        · have h1 := (Prod.mk.inj (Sum.inl.inj h)).2
          have h2 := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1) (Sum.inr.inj h1)
          dsimp [c4Root, portVert] at h2; omega
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    | inr p =>
      rcases p with ⟨⟨s, ⟨l, idx⟩⟩, x⟩
      have h03 : ∀ {x₁ x₂ : Fin 4}, x₁ ≠ x₂ →
          (Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), x₁)) : SlowCycleBallVert k g) ≠
          Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), x₂)) := fun hne h ↦
        hne (congrArg Prod.snd (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj h)).2))
      have hz_ne : ∀ y : Fin 4,
          (Sum.inl (sb, Sum.inr ((s, ⟨l, idx⟩), y)) : SlowCycleBallVert k g) ≠
          c4ZeroNbr k g sb s l idx := by
        intro y h; simp only [c4ZeroNbr] at h
        split_ifs at h
        · cases (Prod.mk.inj (Sum.inl.inj h)).2
        · have hl_val := congrArg (fun z : C4Key × Fin 4 ↦ z.1.2.1.1)
            (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj h)).2)
          dsimp at hl_val; omega
      fin_cases x
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · rw [Finset.card_insert_of_notMem (by simp [h03 (by decide : (1 : Fin 4) ≠ 2), hz_ne 1]),
            Finset.card_insert_of_notMem (by simp [hz_ne 2]), Finset.card_singleton]
        all_goals exact absurd rfl h0
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · rw [Finset.card_insert_of_notMem (by
              simp [h03 (by decide : (0 : Fin 4) ≠ 3), (c4ChildNbr_ne_c4Vert sb s l idx 0 0).symm]),
            Finset.card_insert_of_notMem (by simp [(c4ChildNbr_ne_c4Vert sb s l idx 0 3).symm]),
            Finset.card_singleton]
        all_goals exact absurd rfl h1
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · rw [Finset.card_insert_of_notMem (by
              simp [h03 (by decide : (0 : Fin 4) ≠ 3), (c4ChildNbr_ne_c4Vert sb s l idx 1 0).symm]),
            Finset.card_insert_of_notMem (by simp [(c4ChildNbr_ne_c4Vert sb s l idx 1 3).symm]),
            Finset.card_singleton]
        · exact absurd rfl h2
      · dsimp only [slowCycleBallNeighbors]
        split_ifs with h0 h1 h2
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · rw [Finset.card_insert_of_notMem (by
              simp [h03 (by decide : (1 : Fin 4) ≠ 2), (c4ChildNbr_ne_c4Vert sb s l idx 2 1).symm]),
            Finset.card_insert_of_notMem (by simp [(c4ChildNbr_ne_c4Vert sb s l idx 2 2).symm]),
            Finset.card_singleton]
  | inr q =>
    rcases q with ⟨m, x⟩
    simp only [slowCycleBallNeighbors]
    have hdeg := highGirthCubicGraph_isRegularOfDegree g x
    rw [← card_neighborFinset_eq_degree] at hdeg
    have hinj : Function.Injective (fun y : SL2Mod (3 ^ (g + 1)) × Bool ↦
        (Sum.inr (m, y) : SlowCycleBallVert k g)) :=
      fun _ _ h ↦ congrArg Prod.snd (Sum.inr.inj h)
    by_cases hxA : x = expPortalA g
    · subst hxA; simp only [↓reduceIte]
      have hB_mem : expPortalB g ∈ (highGirthCubicGraph g).neighborFinset (expPortalA g) :=
        (mem_neighborFinset _ _ _).mpr (expPortalA_adj_expPortalB g)
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hB_mem),
        Finset.card_image_of_injective _ hinj, hdeg]
    · by_cases hxB : x = expPortalB g
      · subst hxB; simp only [hxA, ↓reduceIte]
        have hA_mem : expPortalA g ∈ (highGirthCubicGraph g).neighborFinset (expPortalB g) :=
          (mem_neighborFinset _ _ _).mpr (expPortalA_adj_expPortalB g).symm
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hA_mem),
          Finset.card_image_of_injective _ hinj, hdeg]
      · simp only [hxA, hxB, ↓reduceIte]
        rw [Finset.card_image_of_injective _ hinj, hdeg]

/-! ### 2. Depth Potential & Supermartingale Ball Bound -/

private def c4Offset : (l : ℕ) → ℕ → ℕ
  | 0, _ => 1
  | l + 1, idx => c4Offset l (idx / 3) + if idx % 3 = 2 then 3 else 2

private lemma c4Offset_ge (l idx : ℕ) : 1 + 2 * l ≤ c4Offset l idx := by
  induction l generalizing idx with
  | zero => simp [c4Offset]
  | succ l ih =>
    simp only [c4Offset]
    have := ih (idx / 3)
    split_ifs <;> omega

private lemma c4Offset_le (l idx : ℕ) : c4Offset l idx ≤ 1 + 3 * l := by
  induction l generalizing idx with
  | zero => simp [c4Offset]
  | succ l ih =>
    simp only [c4Offset]
    have := ih (idx / 3)
    split_ifs <;> omega

private def portDepth (p : ℕ) : ℕ := c4Offset 5 (p % 243)

private lemma eleven_le_portDepth (p : ℕ) : 11 ≤ portDepth p := by
  simpa [portDepth] using c4Offset_ge 5 (p % 243)

private def sbRootPot : (L : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | L + 1, I => sbRootPot L (I / 486) + portDepth (I % 486)

private lemma mul_eleven_le_sbRootPot (L I : ℕ) : 11 * L ≤ sbRootPot L I := by
  induction L generalizing I with
  | zero => simp [sbRootPot]
  | succ L ih =>
    simp only [sbRootPot]
    have h1 := ih (I / 486)
    have h2 := eleven_le_portDepth (I % 486)
    omega

private def c4InnerPot (x : Fin 4) : ℕ :=
  match x.1 with | 0 => 0 | 1 | 2 => 1 | _ => 2

private lemma c4InnerPot_diff_le_one {x y : Fin 4} (h : c4Adj x y) :
    c4InnerPot y ≤ c4InnerPot x + 1 := by
  revert x y h; decide

private def sbBallPot {k g : ℕ} : SlowCycleBallVert k g → ℕ
  | Sum.inl ((_, ⟨L, I⟩), Sum.inl ()) => sbRootPot L.1 I.1
  | Sum.inl ((_, ⟨L, I⟩), Sum.inr ((_, ⟨l, idx⟩), x)) =>
    sbRootPot L.1 I.1 + c4Offset l.1 idx.1 + c4InnerPot x
  | Sum.inr (m, _) =>
    sbRootPot k (m.1 / 486) + portDepth (m.1 % 486)

private lemma sbBallPot_root_le {k g R : ℕ} (st : Bool) (L : Fin (k + 1)) (I : Fin (486 ^ L.1))
    (v : SBInner) (hv : sbBallPot (Sum.inl ((st, ⟨L, I⟩), v) : SlowCycleBallVert k g) ≤ R) :
    sbRootPot L.1 I.1 ≤ R := by
  cases v with
  | inl _ => simpa [sbBallPot] using hv
  | inr q =>
    rcases q with ⟨⟨_, ⟨_, _⟩⟩, _⟩
    simp only [sbBallPot] at hv; omega

private lemma portDepth_portOfSB_eq (s : Bool) (idx : Fin (3 ^ 4)) (b : Fin 3) :
    portDepth (portOfSB s idx b).1 = c4Offset 4 idx.1 + if b.1 = 2 then 3 else 2 := by
  have h1 : idx.1 < 81 := idx.2
  have h2 := b.2
  have hpm : (portOfSB s idx b).1 % 243 = 3 * idx.1 + b.1 := by
    cases s <;> simp only [portOfSB, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show 243 + 3 * idx.1 + b.1 = 243 + (3 * idx.1 + b.1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (3 * idx.1 + b.1) / 3 = idx.1 := by omega
  have hmod : (3 * idx.1 + b.1) % 3 = b.1 := by omega
  dsimp only [portDepth]
  rw [hpm, show (5 : ℕ) = 4 + 1 by rfl, c4Offset, hdiv, hmod]

private lemma sbBallPot_diff_le_one {k g : ℕ} {u v : SlowCycleBallVert k g}
    (h : (slowCycleBallGraph k g).Adj u v) :
    sbBallPot v ≤ sbBallPot u + 1 := by
  rcases h with ⟨sb, ck, x, y, rfl, rfl, hxy⟩ | ⟨sb, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨sb, s, l, hl, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨st, L, hL, I, s, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨st, I, s, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨m, x, y, rfl, rfl, _, _⟩
  · rcases sb with ⟨st, L, I⟩; rcases ck with ⟨s, ⟨l, idx⟩⟩
    simp only [sbBallPot]; have := c4InnerPot_diff_le_one hxy; omega
  · rcases sb with ⟨st, L, I⟩
    simp [sbBallPot, c4Root, c4Offset, c4InnerPot]
  · rcases sb with ⟨st, L, I⟩
    simp [sbBallPot, c4Root, c4Offset, c4InnerPot]; omega
  · rcases sb with ⟨st, L, I⟩
    simp only [sbBallPot, c4Offset]
    have hb := b.2
    have hdiv : (3 * idx.1 + b.1) / 3 = idx.1 := by omega
    have hmod : (3 * idx.1 + b.1) % 3 = b.1 := by omega
    rw [hdiv, hmod]
    fin_cases b <;> simp [c4InnerPot] <;> omega
  · rcases sb with ⟨st, L, I⟩
    simp only [sbBallPot, c4Offset]
    have hb := b.2
    have hdiv : (3 * idx.1 + b.1) / 3 = idx.1 := by omega
    have hmod : (3 * idx.1 + b.1) % 3 = b.1 := by omega
    rw [hdiv, hmod]
    fin_cases b <;> simp [c4InnerPot]
  · simp [sbBallPot, sbRootPot]
  · simp [sbBallPot, sbRootPot]
  · simp only [sbBallPot, sbRootPot, portVert]
    have hp := (portOfSB s idx b).2
    have hdiv : (486 * I.1 + (portOfSB s idx b).1) / 486 = I.1 := by omega
    have hmod : (486 * I.1 + (portOfSB s idx b).1) % 486 = (portOfSB s idx b).1 := by omega
    rw [hdiv, hmod, portDepth_portOfSB_eq]
    fin_cases b <;> simp [c4InnerPot] <;> omega
  · simp only [sbBallPot, sbRootPot, portVert]
    have hp := (portOfSB s idx b).2
    have hdiv : (486 * I.1 + (portOfSB s idx b).1) / 486 = I.1 := by omega
    have hmod : (486 * I.1 + (portOfSB s idx b).1) % 486 = (portOfSB s idx b).1 := by omega
    rw [hdiv, hmod, portDepth_portOfSB_eq]
    fin_cases b <;> simp [c4InnerPot]
  · simp only [sbBallPot, portVert]
    have hp := (portOfSB s idx b).2
    have hdiv : (486 * I.1 + (portOfSB s idx b).1) / 486 = I.1 := by omega
    have hmod : (486 * I.1 + (portOfSB s idx b).1) % 486 = (portOfSB s idx b).1 := by omega
    rw [hdiv, hmod, portDepth_portOfSB_eq]
    fin_cases b <;> simp [c4InnerPot] <;> omega
  · simp only [sbBallPot, portVert]
    have hp := (portOfSB s idx b).2
    have hdiv : (486 * I.1 + (portOfSB s idx b).1) / 486 = I.1 := by omega
    have hmod : (486 * I.1 + (portOfSB s idx b).1) % 486 = (portOfSB s idx b).1 := by omega
    rw [hdiv, hmod, portDepth_portOfSB_eq]
    fin_cases b <;> simp [c4InnerPot]
  · simp [sbBallPot]

private lemma sbBallPot_walk_le {k g : ℕ} {u v : SlowCycleBallVert k g}
    (p : (slowCycleBallGraph k g).Walk u v) :
    sbBallPot v ≤ sbBallPot u + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih => have := sbBallPot_diff_le_one hadj; simp; omega

private lemma sum_c4Offset_pow (lam : ℝ) (hlam : 0 < lam) (l : ℕ) :
    ∑ idx : Fin (3 ^ l), lam ^ (-((c4Offset l idx.1 : ℕ) : ℝ)) =
      lam ^ (-1 : ℝ) * (2 * lam ^ (-2 : ℝ) + lam ^ (-3 : ℝ)) ^ l := by
  induction l with
  | zero =>
    have heq : (∑ idx : Fin (3 ^ 0), lam ^ (-((c4Offset 0 idx.1 : ℕ) : ℝ))) =
        lam ^ (-((c4Offset 0 0 : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam ^ (-((c4Offset 0 i : ℕ) : ℝ))),
        pow_zero, Finset.sum_range_one]
    rw [heq, c4Offset, Nat.cast_one, pow_zero, mul_one]
  | succ l ih =>
    let eqv : Fin (3 ^ (l + 1)) ≃ Fin (3 ^ l) × Fin 3 :=
      { toFun := fun idx ↦
          (⟨idx.1 / 3, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using idx.2)⟩,
           ⟨idx.1 % 3, Nat.mod_lt _ (by decide)⟩)
        invFun := fun p ↦
          ⟨3 * p.1.1 + p.2.1, by rw [pow_succ']; have := p.1.2; have := p.2.2; omega⟩
        left_inv := fun idx ↦ Fin.ext (Nat.div_add_mod idx.1 3)
        right_inv := fun p ↦ Prod.ext
          (Fin.ext (by have := p.2.2; dsimp; omega))
          (Fin.ext (by have := p.2.2; dsimp; omega)) }
    have hbij : ∑ idx : Fin (3 ^ (l + 1)), lam ^ (-((c4Offset (l + 1) idx.1 : ℕ) : ℝ)) =
        ∑ p : Fin (3 ^ l) × Fin 3,
          lam ^ (-((c4Offset l p.1.1 + (if p.2.1 = 2 then 3 else 2) : ℕ) : ℝ)) := by
      refine Fintype.sum_equiv eqv _ _ fun idx ↦ ?_
      simp [eqv, c4Offset]
    rw [hbij, Fintype.sum_prod_type]
    have hsplit :
        (∑ q : Fin (3 ^ l), ∑ r : Fin 3,
          lam ^ (-((c4Offset l q.1 + (if r.1 = 2 then 3 else 2) : ℕ) : ℝ))) =
        (∑ q : Fin (3 ^ l), lam ^ (-((c4Offset l q.1 : ℕ) : ℝ))) *
          (2 * lam ^ (-2 : ℝ) + lam ^ (-3 : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, OfNat.zero_ne_ofNat, ↓reduceIte,
        OfNat.one_ne_ofNat, Nat.cast_add, Nat.cast_ofNat, neg_add, Real.rpow_add hlam]
      ring
    rw [hsplit, ih, pow_succ]; ring

private lemma sum_portDepth_le_one :
    ∑ p : Fin 486, ((1647 : ℝ) / 1000) ^ (-((portDepth p.1 : ℕ) : ℝ)) ≤ 1 := by
  let lam : ℝ := 1647 / 1000
  have hlam : 0 < lam := by norm_num [lam]
  let eqv : Fin 486 ≃ Fin 2 × Fin 243 :=
    { toFun := fun p ↦
        (⟨p.1 / 243, by have := p.2; omega⟩, ⟨p.1 % 243, Nat.mod_lt _ (by decide)⟩)
      invFun := fun q ↦ ⟨243 * q.1.1 + q.2.1, by have := q.1.2; have := q.2.2; omega⟩
      left_inv := fun p ↦ Fin.ext (Nat.div_add_mod p.1 243)
      right_inv := fun q ↦ Prod.ext
        (Fin.ext (by have := q.2.2; dsimp; omega))
        (Fin.ext (by have := q.2.2; dsimp; omega)) }
  have hbij : ∑ p : Fin 486, lam ^ (-((portDepth p.1 : ℕ) : ℝ)) =
      ∑ q : Fin 2 × Fin 243, lam ^ (-((c4Offset 5 q.2.1 : ℕ) : ℝ)) := by
    refine Fintype.sum_equiv eqv _ _ fun p ↦ ?_
    simp [eqv, portDepth]
  rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_two, ← two_mul,
    show (243 : ℕ) = 3 ^ 5 by decide, sum_c4Offset_pow lam hlam 5]
  have h1 : lam ^ (-1 : ℝ) = 1000 / 1647 := by
    rw [Real.rpow_neg_one]; norm_num [lam]
  have h2 : lam ^ (-2 : ℝ) = (1000 / 1647) ^ 2 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
    norm_num [lam]
  have h3 : lam ^ (-3 : ℝ) = (1000 / 1647) ^ 3 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    norm_num [lam]
  rw [h1, h2, h3]
  norm_num

private lemma sum_sbRootPot_le_two (k : ℕ) (L : Fin (k + 1)) :
    ∑ p : Bool × Fin (486 ^ L.1), ((1647 : ℝ) / 1000) ^ (-((sbRootPot L.1 p.2.1 : ℕ) : ℝ)) ≤ 2 := by
  let lam : ℝ := 1647 / 1000
  have hlam : 0 < lam := by norm_num [lam]
  have hfin : ∀ l : ℕ, ∑ I : Fin (486 ^ l), lam ^ (-((sbRootPot l I.1 : ℕ) : ℝ)) ≤ 1 := by
    intro l
    induction l with
    | zero =>
      have heq : (∑ I : Fin (486 ^ 0), lam ^ (-((sbRootPot 0 I.1 : ℕ) : ℝ))) =
          lam ^ (-((sbRootPot 0 0 : ℕ) : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam ^ (-((sbRootPot 0 i : ℕ) : ℝ))),
          pow_zero, Finset.sum_range_one]
      rw [heq, sbRootPot, Nat.cast_zero, neg_zero, Real.rpow_zero]
    | succ l ih =>
      let eqv : Fin (486 ^ (l + 1)) ≃ Fin (486 ^ l) × Fin 486 :=
        { toFun := fun I ↦
            (⟨I.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using I.2)⟩,
             ⟨I.1 % 486, Nat.mod_lt _ (by decide)⟩)
          invFun := fun q ↦
            ⟨486 * q.1.1 + q.2.1, by rw [pow_succ']; have := q.1.2; have := q.2.2; omega⟩
          left_inv := fun I ↦ Fin.ext (Nat.div_add_mod I.1 486)
          right_inv := fun q ↦ Prod.ext
            (Fin.ext (by have := q.2.2; dsimp; omega))
            (Fin.ext (by have := q.2.2; dsimp; omega)) }
      have hbij : ∑ I : Fin (486 ^ (l + 1)), lam ^ (-((sbRootPot (l + 1) I.1 : ℕ) : ℝ)) =
          ∑ q : Fin (486 ^ l) × Fin 486,
            lam ^ (-((sbRootPot l q.1.1 + portDepth q.2.1 : ℕ) : ℝ)) := by
        refine Fintype.sum_equiv eqv _ _ fun I ↦ ?_
        simp [eqv, sbRootPot]
      rw [hbij, Fintype.sum_prod_type]
      have hprod :
          (∑ I : Fin (486 ^ l), ∑ p : Fin 486,
            lam ^ (-((sbRootPot l I.1 + portDepth p.1 : ℕ) : ℝ))) =
          (∑ I : Fin (486 ^ l), lam ^ (-((sbRootPot l I.1 : ℕ) : ℝ))) *
            (∑ p : Fin 486, lam ^ (-((portDepth p.1 : ℕ) : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Nat.cast_add, neg_add, Real.rpow_add hlam]
      rw [hprod]
      have hnn : 0 ≤ ∑ I : Fin (486 ^ l), lam ^ (-((sbRootPot l I.1 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc (∑ I : Fin (486 ^ l), lam ^ (-((sbRootPot l I.1 : ℕ) : ℝ))) *
            (∑ p : Fin 486, lam ^ (-((portDepth p.1 : ℕ) : ℝ)))
          ≤ (∑ I : Fin (486 ^ l), lam ^ (-((sbRootPot l I.1 : ℕ) : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left sum_portDepth_le_one hnn
        _ ≤ 1 := by linarith
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul]
  linarith [hfin L.1]

/-- Exact number of vertices in a single super-block. -/
lemma card_sbInner_eq : Fintype.card SBInner = 969 := by
  have hsum : ∑ l : Fin 5, 3 ^ l.1 = 121 := by decide
  simp only [SBInner, C4Key, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  rw [hsum]

/-- Supermartingale upper bound on balls of radius `R ≤ 11 * k` from the root hub of
`slowCycleBallGraph k g`. -/
lemma slowCycleBallGraph_ball_ncard_le (k g R : ℕ) (hR : R ≤ 11 * k) :
    let v₀ : SlowCycleBallVert k g :=
      Sum.inl ((false, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
    (((slowCycleBallGraph k g).metricBall v₀ R).ncard : ℝ) ≤
      1938 * ((R : ℝ) + 1) * ((1647 : ℝ) / 1000) ^ R := by
  classical
  intro v₀
  let lam : ℝ := 1647 / 1000
  have hlam : 1 ≤ lam := by norm_num [lam]
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hpot_v0 : sbBallPot v₀ = 0 := by simp [v₀, sbBallPot, sbRootPot]
  have hmem_bound : ∀ u ∈ (slowCycleBallGraph k g).metricBall v₀ R, sbBallPot u ≤ R := by
    intro u hu
    obtain ⟨p, _⟩ := mem_metricBall_iff_exists_walk.mp hu
    have hpot := sbBallPot_walk_le p
    rw [hpot_v0] at hpot; omega
  let goodBlocks (L : Fin (k + 1)) : Finset (Bool × Fin (486 ^ L.1)) :=
    Finset.univ.filter fun p ↦ sbRootPot L.1 p.2.1 ≤ R
  have hgood_card : ∀ L : Fin (k + 1), ((goodBlocks L).card : ℝ) ≤ 2 * lam ^ R := by
    intro L
    have hsum_le : ((goodBlocks L).card : ℝ) * lam ^ (-(R : ℝ)) ≤ 2 := by
      calc ((goodBlocks L).card : ℝ) * lam ^ (-(R : ℝ))
          = ∑ _p ∈ goodBlocks L, lam ^ (-(R : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ goodBlocks L, lam ^ (-((sbRootPot L.1 p.2.1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpR : sbRootPot L.1 p.2.1 ≤ R := (Finset.mem_filter.mp hp).2
            exact Real.rpow_le_rpow_of_exponent_le hlam
              (by exact_mod_cast Int.neg_le_neg (Nat.cast_le.mpr hpR))
        _ ≤ ∑ p : Bool × Fin (486 ^ L.1), lam ^ (-((sbRootPot L.1 p.2.1 : ℕ) : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ ≤ 2 := sum_sbRootPot_le_two k L
    calc ((goodBlocks L).card : ℝ)
        = ((goodBlocks L).card : ℝ) * lam ^ (-(R : ℝ)) * lam ^ (R : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ 2 * lam ^ (R : ℝ) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 2 * lam ^ R := by rw [Real.rpow_natCast]
  let layerSet : Finset (Fin (k + 1)) := Finset.univ.filter fun L : Fin (k + 1) ↦ L.1 ≤ R
  let coverSet : Finset (SlowCycleBallVert k g) :=
    layerSet.biUnion fun L ↦
      (goodBlocks L).biUnion fun p ↦
        (Finset.univ : Finset SBInner).image fun v ↦
          (Sum.inl ((p.1, ⟨L, p.2⟩), v) : SlowCycleBallVert k g)
  have hball_sub :
      (slowCycleBallGraph k g).metricBall v₀ R ⊆ (coverSet : Set (SlowCycleBallVert k g)) := by
    intro u hu
    have huR := hmem_bound u hu
    cases u with
    | inr e =>
      rcases e with ⟨m, y⟩
      simp only [sbBallPot] at huR
      have h1 := mul_eleven_le_sbRootPot k (m.1 / 486)
      have h2 := eleven_le_portDepth (m.1 % 486)
      omega
    | inl t =>
      rcases t with ⟨⟨st, ⟨L, I⟩⟩, v⟩
      have hpot_L : sbRootPot L.1 I.1 ≤ R := sbBallPot_root_le st L I v huR
      have hL_le : L.1 ≤ R := by
        have := mul_eleven_le_sbRootPot L.1 I.1
        omega
      simp only [coverSet, goodBlocks, layerSet, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨L, hL_le, (st, I), hpot_L, v, rfl⟩
  have hnc_le : ((slowCycleBallGraph k g).metricBall v₀ R).ncard ≤ coverSet.card :=
    (Set.ncard_le_ncard hball_sub).trans (by rw [Set.ncard_coe_finset])
  have hcov_card : (coverSet.card : ℝ) ≤ 1938 * ((R : ℝ) + 1) * lam ^ R := by
    have hnat : coverSet.card ≤ ∑ L ∈ layerSet, (goodBlocks L).card * 969 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun L _ ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc (∑ _p ∈ goodBlocks L, ((Finset.univ : Finset SBInner).image
              (fun v ↦ (Sum.inl ((_p.1, ⟨L, _p.2⟩), v) : SlowCycleBallVert k g))).card)
          ≤ ∑ _p ∈ goodBlocks L, 969 := Finset.sum_le_sum fun p _ ↦
            Finset.card_image_le.trans (by
              rw [Finset.card_univ, card_sbInner_eq])
        _ = (goodBlocks L).card * 969 := by rw [Finset.sum_const, smul_eq_mul]
    have hlayer_card : layerSet.card ≤ R + 1 := by
      have hinj : Function.Injective (fun L : Fin (k + 1) ↦ L.1) := fun _ _ h ↦ Fin.ext h
      calc layerSet.card
          = (layerSet.image Fin.val).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.range (R + 1)).card := Finset.card_le_card fun n hn ↦ by
            rcases Finset.mem_image.mp hn with ⟨L, hL, rfl⟩
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hL).2)
        _ = R + 1 := Finset.card_range (R + 1)
    have hreal : (coverSet.card : ℝ) ≤ ∑ L ∈ layerSet, ((goodBlocks L).card : ℝ) * 969 := by
      exact_mod_cast hnat
    calc (coverSet.card : ℝ)
        ≤ ∑ L ∈ layerSet, ((goodBlocks L).card : ℝ) * 969 := hreal
      _ ≤ ∑ _L ∈ layerSet, (2 * lam ^ R) * 969 :=
          Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_right (hgood_card L) (by norm_num)
      _ = (layerSet.card : ℝ) * (1938 * lam ^ R) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((R : ℝ) + 1) * (1938 * lam ^ R) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hlayer_card) (by positivity)
      _ = 1938 * ((R : ℝ) + 1) * lam ^ R := by ring
  exact (Nat.cast_le.mpr hnc_le).trans hcov_card


end SlowCycleBallGraph

end Papers.arxiv_2408_04599
