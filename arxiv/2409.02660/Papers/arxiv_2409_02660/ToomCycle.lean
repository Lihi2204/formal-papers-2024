module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.GameGraph

import Mathlib.Data.Finset.Card

/-!
# Toom Cycles on Min-Max Game-Graphs

Formalizes the definitions and structural properties of Toom cycles from Section 2.4 of
Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Step types and transition rules** (`ToomStep`, `toomStepOfEdge`, `ToomStep.ruleInterior`,
   `ToomStep.ruleBoundary`): classification of directed and reversed edges into `su`, `sd`, `ru`,
   `rd`, `lu`, `ld` (`minmax.tex` L998–1002) and transition rules `\eqref{steprules1}` and
   `\eqref{steprules2}`.
2. **Vertex-visit partition and Toom cycles** (`VisitKind`, `visitKindAt`, `IsWeakToomCycle`,
   `IsToomCycle`, `ToomCycle`, `ToomCycle.Present`): partition into $N_\uparrow, N_\circ,
   N_\downarrow, N_\ast$ (`\eqref{NNNN}`), requirements `(i)` and `(ii)` (L1031–1034), and
   presence of a Toom cycle in $(G, x)$ (L1045–1048).
3. **Concrete specialization to the four game-graphs** (`bobCoordLtimes`, `bobCoordRtimes`,
   `turn_eq_of_adj_same_target_truncateGraph`, `turn_eq_of_adj_same_target_truncateGraph'`):
   exact step-type characterization on $G_n(D_1 \ltimes \mathbb{N}^2)$ and
   $G'_n(D_1 \rtimes \mathbb{N}^2)$ (`\eqref{Abgr}`).

## Main declarations

- `Papers.arxiv_2409_02660.ToomStep`, `Papers.arxiv_2409_02660.toomStepOfEdge`
- `Papers.arxiv_2409_02660.ToomStep.ruleInterior`,
  `Papers.arxiv_2409_02660.ToomStep.ruleBoundary`
- `Papers.arxiv_2409_02660.VisitKind`, `Papers.arxiv_2409_02660.visitKindAt`
- `Papers.arxiv_2409_02660.IsWeakToomCycle`, `Papers.arxiv_2409_02660.IsToomCycle`,
  `Papers.arxiv_2409_02660.ToomCycle`, `Papers.arxiv_2409_02660.ToomCycle.boundarySet`,
  `Papers.arxiv_2409_02660.ToomCycle.Present`

## Source correspondence

- `minmax.tex` §2.4 (`\eqref{steprules1}`, `\eqref{steprules2}`,
  `\eqref{NNNN}`, `\eqref{Abgr}`, `\eqref{moves}`, L959–1049).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Step Types and Transition Rules (`\eqref{steprules1}`, `\eqref{steprules2}`) -/

section StepTypes

/-- The six oriented step types of a walk in a game-graph whose second decision graph is
$\mathbb{N}^2$ (`minmax.tex` L998–1002). -/
inductive ToomStep : Type
  | su
  | sd
  | ru
  | rd
  | lu
  | ld
  deriving DecidableEq, Repr

instance : Fintype ToomStep :=
  ⟨{.su, .sd, .ru, .rd, .lu, .ld}, fun s ↦ by cases s <;> simp⟩

namespace ToomStep

/-- Whether a step goes away from the root (`su`, `ru`, or `lu`). -/
def isUp : ToomStep → Bool
  | .su | .ru | .lu => true
  | .sd | .rd | .ld => false

/-- Whether a step goes toward the root (`sd`, `rd`, or `ld`). -/
def isDown (s : ToomStep) : Bool := !s.isUp

/-- Whether a step is straight (`su` or `sd`), moving Alice's coordinate only. -/
def isStraight : ToomStep → Bool
  | .su | .sd => true
  | _ => false

/-- Whether a step moves Bob rightward (`ru` or `rd`), increasing $i - j$ by $1$. -/
def isRight : ToomStep → Bool
  | .ru | .rd => true
  | _ => false

/-- Whether a step moves Bob leftward (`lu` or `ld`), decreasing $i - j$ by $1$. -/
def isLeft : ToomStep → Bool
  | .lu | .ld => true
  | _ => false

@[simp] lemma isUp_su : isUp .su = true := rfl
@[simp] lemma isUp_ru : isUp .ru = true := rfl
@[simp] lemma isUp_lu : isUp .lu = true := rfl
@[simp] lemma isUp_sd : isUp .sd = false := rfl
@[simp] lemma isUp_rd : isUp .rd = false := rfl
@[simp] lemma isUp_ld : isUp .ld = false := rfl

@[simp] lemma isDown_eq_not_isUp (s : ToomStep) : s.isDown = !s.isUp := rfl

lemma not_isUp_iff_isDown (s : ToomStep) : s.isUp = false ↔ s.isDown = true := by
  cases s <;> simp

/-- Allowed consecutive step-pair transitions at interior vertices (`\eqref{steprules1}`). -/
def ruleInterior : ToomStep → ToomStep → Bool
  | .su, .ru => true
  | .ru, .su => true
  | .lu, .su => true
  | .sd, .rd => true
  | .sd, .ld => true
  | .rd, .sd => true
  | .ld, .lu => true
  | _, _ => false

/-- Allowed consecutive step-pair transitions at boundary vertices (`\eqref{steprules2}`). -/
def ruleBoundary : ToomStep → ToomStep → Bool
  | .su, .sd => true
  | .ru, .rd => true
  | .ru, .ld => true
  | .lu, .rd => true
  | .lu, .ld => true
  | _, _ => false

lemma ruleInterior_eq_true_iff (s₁ s₂ : ToomStep) :
    s₁.ruleInterior s₂ = true ↔
      (s₁ = .su ∧ s₂ = .ru) ∨ (s₁ = .ru ∧ s₂ = .su) ∨ (s₁ = .lu ∧ s₂ = .su) ∨
      (s₁ = .sd ∧ s₂ = .rd) ∨ (s₁ = .sd ∧ s₂ = .ld) ∨ (s₁ = .rd ∧ s₂ = .sd) ∨
      (s₁ = .ld ∧ s₂ = .lu) := by
  cases s₁ <;> cases s₂ <;> decide

lemma ruleBoundary_eq_true_iff (s₁ s₂ : ToomStep) :
    s₁.ruleBoundary s₂ = true ↔
      (s₁ = .su ∧ s₂ = .sd) ∨ ((s₁ = .ru ∨ s₁ = .lu) ∧ (s₂ = .rd ∨ s₂ = .ld)) := by
  cases s₁ <;> cases s₂ <;> decide

lemma isUp_of_ruleBoundary {s₁ s₂ : ToomStep} (h : ruleBoundary s₁ s₂ = true) :
    s₁.isUp = true ∧ s₂.isDown = true := by
  cases s₁ <;> cases s₂ <;> simp_all [ruleBoundary]

lemma not_up_down_of_ruleInterior {s₁ s₂ : ToomStep} (h : ruleInterior s₁ s₂ = true) :
    ¬ (s₁.isUp = true ∧ s₂.isDown = true) := by
  cases s₁ <;> cases s₂ <;> simp_all [ruleInterior]

/-- Delta of Bob's balance function $f(a, (i, j)) = i - j$ (`minmax.tex` L1137) under a step. -/
def lrDelta : ToomStep → ℤ
  | .ru | .rd => 1
  | .lu | .ld => -1
  | .su | .sd => 0

@[simp] lemma lrDelta_ru : lrDelta .ru = 1 := rfl
@[simp] lemma lrDelta_rd : lrDelta .rd = 1 := rfl
@[simp] lemma lrDelta_lu : lrDelta .lu = -1 := rfl
@[simp] lemma lrDelta_ld : lrDelta .ld = -1 := rfl
@[simp] lemma lrDelta_su : lrDelta .su = 0 := rfl
@[simp] lemma lrDelta_sd : lrDelta .sd = 0 := rfl

/-- Delta of depth $|v|$ (`minmax.tex` L1133) under a step. -/
def depthDelta : ToomStep → ℤ
  | .su | .ru | .lu => 1
  | .sd | .rd | .ld => -1

@[simp] lemma depthDelta_su : depthDelta .su = 1 := rfl
@[simp] lemma depthDelta_ru : depthDelta .ru = 1 := rfl
@[simp] lemma depthDelta_lu : depthDelta .lu = 1 := rfl
@[simp] lemma depthDelta_sd : depthDelta .sd = -1 := rfl
@[simp] lemma depthDelta_rd : depthDelta .rd = -1 := rfl
@[simp] lemma depthDelta_ld : depthDelta .ld = -1 := rfl

end ToomStep

/-- Step-type classification of an oriented pair `(v, w)` in `G` given Bob's $\mathbb{N}^2$
coordinate `bobCoord : V → ℕ × ℕ`. -/
def toomStepOfEdge {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ) (v w : V) :
    Option ToomStep := by
  classical
  exact if G.graph.Adj v w then
    match G.turn v with
    | .alice => some .su
    | .bob => if bobCoord w = gridStep (bobCoord v) 0 then some .ru else some .lu
  else if G.graph.Adj w v then
    match G.turn w with
    | .alice => some .sd
    | .bob => if bobCoord v = gridStep (bobCoord w) 0 then some .ld else some .rd
  else none

lemma toomStepOfEdge_of_adj_alice {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    {v w : V} (hadj : G.graph.Adj v w) (ht : G.turn v = .alice) :
    toomStepOfEdge G bobCoord v w = some .su := by
  classical
  simp [toomStepOfEdge, hadj, ht]

lemma toomStepOfEdge_of_adj_bob_zero {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    {v w : V} (hadj : G.graph.Adj v w) (ht : G.turn v = .bob)
    (hb : bobCoord w = gridStep (bobCoord v) 0) :
    toomStepOfEdge G bobCoord v w = some .ru := by
  classical
  simp [toomStepOfEdge, hadj, ht, hb]

lemma toomStepOfEdge_of_adj_bob_one {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    {v w : V} (hadj : G.graph.Adj v w) (ht : G.turn v = .bob)
    (hb : bobCoord w ≠ gridStep (bobCoord v) 0) :
    toomStepOfEdge G bobCoord v w = some .lu := by
  classical
  simp [toomStepOfEdge, hadj, ht, hb]

lemma toomStepOfEdge_of_rev_alice {V : Type*} {G : GameGraph V} [hG : IsGameGraph G]
    {bobCoord : V → ℕ × ℕ} {v w : V} (hadj : G.graph.Adj w v) (ht : G.turn w = .alice) :
    toomStepOfEdge G bobCoord v w = some .sd := by
  classical
  have hNo : ¬ G.graph.Adj v w := fun hvw ↦
    hG.acyclic v ((Relation.TransGen.single hvw).tail hadj)
  simp [toomStepOfEdge, hNo, hadj, ht]

lemma toomStepOfEdge_of_rev_bob_zero {V : Type*} {G : GameGraph V} [hG : IsGameGraph G]
    {bobCoord : V → ℕ × ℕ} {v w : V} (hadj : G.graph.Adj w v) (ht : G.turn w = .bob)
    (hb : bobCoord v = gridStep (bobCoord w) 0) :
    toomStepOfEdge G bobCoord v w = some .ld := by
  classical
  have hNo : ¬ G.graph.Adj v w := fun hvw ↦
    hG.acyclic v ((Relation.TransGen.single hvw).tail hadj)
  simp [toomStepOfEdge, hNo, hadj, ht, hb]

lemma toomStepOfEdge_of_rev_bob_one {V : Type*} {G : GameGraph V} [hG : IsGameGraph G]
    {bobCoord : V → ℕ × ℕ} {v w : V} (hadj : G.graph.Adj w v) (ht : G.turn w = .bob)
    (hb : bobCoord v ≠ gridStep (bobCoord w) 0) :
    toomStepOfEdge G bobCoord v w = some .rd := by
  classical
  have hNo : ¬ G.graph.Adj v w := fun hvw ↦
    hG.acyclic v ((Relation.TransGen.single hvw).tail hadj)
  simp [toomStepOfEdge, hNo, hadj, ht, hb]

lemma isUp_iff_adj_of_toomStepOfEdge {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    {v w : V} {s : ToomStep} (hs : toomStepOfEdge G bobCoord v w = some s) :
    (s.isUp = true ↔ G.graph.Adj v w) ∧
      (s.isDown = true ↔ ¬ G.graph.Adj v w ∧ G.graph.Adj w v) := by
  classical
  dsimp [toomStepOfEdge] at hs
  by_cases h1 : G.graph.Adj v w
  · simp only [h1, ↓reduceIte] at hs
    cases htv : G.turn v
    · rw [htv] at hs; cases hs; simp [h1]
    · rw [htv] at hs; dsimp only at hs
      split_ifs at hs <;> cases hs <;> simp [h1]
  · simp only [h1, ↓reduceIte] at hs
    by_cases h2 : G.graph.Adj w v
    · simp only [h2, ↓reduceIte] at hs
      cases htw : G.turn w
      · rw [htw] at hs; cases hs; simp [h1, h2]
      · rw [htw] at hs; dsimp only at hs
        split_ifs at hs <;> cases hs <;> simp [h1, h2]
    · simp only [h2, ↓reduceIte] at hs
      cases hs

lemma ruleBoundary_of_up_down {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    {u v w : V} {s₁ s₂ : ToomStep}
    (hs₁ : toomStepOfEdge G bc u v = some s₁) (hu : s₁.isUp = true)
    (hs₂ : toomStepOfEdge G bc v w = some s₂) (hd : s₂.isDown = true)
    (hTurn : G.turn u = G.turn w) :
    s₁.ruleBoundary s₂ = true := by
  classical
  have hadj1 : G.graph.Adj u v := (isUp_iff_adj_of_toomStepOfEdge hs₁).1.mp hu
  have h2 := (isUp_iff_adj_of_toomStepOfEdge hs₂).2.mp hd
  have hadj2 : G.graph.Adj w v := h2.2
  have hNo2 : ¬ G.graph.Adj v w := h2.1
  dsimp [toomStepOfEdge] at hs₁ hs₂
  simp only [hadj1, ↓reduceIte, hNo2, hadj2] at hs₁ hs₂
  cases htu : G.turn u <;> rw [htu] at hs₁ hTurn <;> rw [← hTurn] at hs₂
  · cases hs₁; cases hs₂; rfl
  · dsimp only at hs₁ hs₂
    split_ifs at hs₁ <;> split_ifs at hs₂ <;> cases hs₁ <;> cases hs₂ <;> rfl

lemma toomStepOfEdge_lift {V₁ V₂ : Type*} {G₁ : GameGraph V₁} {G₂ : GameGraph V₂}
    {bc₁ : V₁ → ℕ × ℕ} {bc₂ : V₂ → ℕ × ℕ} (f : V₁ → V₂)
    (hAdj : ∀ u w : V₁, G₂.graph.Adj (f u) (f w) ↔ G₁.graph.Adj u w)
    (hTurn : ∀ u : V₁, G₂.turn (f u) = G₁.turn u)
    (hBC : ∀ u : V₁, bc₂ (f u) = bc₁ u)
    (u w : V₁) :
    toomStepOfEdge G₂ bc₂ (f u) (f w) = toomStepOfEdge G₁ bc₁ u w := by
  classical
  simp only [toomStepOfEdge, hAdj, hTurn, hBC]

end StepTypes

/-! ### Visit-Kind Partition (`\eqref{NNNN}`) and Toom Cycles -/

section ToomWalks

/-- Interior visit states (`minmax.tex` L1033) ordered as `up < circ < down`. -/
inductive VisitKind : Type
  | up
  | circ
  | down
  deriving DecidableEq, Repr

namespace VisitKind

/-- Canonical numerical rank `0 < 1 < 2` encoding `up < circ < down`. -/
def rank : VisitKind → ℕ
  | .up => 0
  | .circ => 1
  | .down => 2

@[simp] lemma rank_up : rank .up = 0 := rfl
@[simp] lemma rank_circ : rank .circ = 1 := rfl
@[simp] lemma rank_down : rank .down = 2 := rfl

instance : LinearOrder VisitKind := LinearOrder.lift' rank (fun a b h ↦ by
  cases a <;> cases b <;> simp_all [rank])

lemma le_iff_rank_le (a b : VisitKind) : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl

end VisitKind

/-- Step type at edge index `k` (`k + 1 < ψ.length`) of a walk `ψ : List V`, defaulting to
`ToomStep.su` when `toomStepOfEdge` is `none`. -/
noncomputable def walkStep {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ) (ψ : List V)
    (k : ℕ) : ToomStep :=
  if hk : k + 1 < ψ.length then
    (toomStepOfEdge G bobCoord ψ[k] ψ[k + 1]).getD .su
  else .su

lemma walkStep_eq_of_toomStepOfEdge {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk : k + 1 < ψ.length) {s : ToomStep}
    (hs : toomStepOfEdge G bobCoord ψ[k] ψ[k + 1] = some s) :
    walkStep G bobCoord ψ k = s := by
  simp [walkStep, hk, hs]

lemma walkStep_eq_of_adj_eq {V₁ V₂ : Type*} {G₁ : GameGraph V₁} {G₂ : GameGraph V₂}
    {bc₁ : V₁ → ℕ × ℕ} {bc₂ : V₂ → ℕ × ℕ} {ψ₁ : List V₁} {ψ₂ : List V₂} {k₁ k₂ : ℕ}
    (hk₁ : k₁ + 1 < ψ₁.length) (hk₂ : k₂ + 1 < ψ₂.length)
    (hStep : toomStepOfEdge G₁ bc₁ ψ₁[k₁] ψ₁[k₁ + 1] =
      toomStepOfEdge G₂ bc₂ ψ₂[k₂] ψ₂[k₂ + 1]) :
    walkStep G₁ bc₁ ψ₁ k₁ = walkStep G₂ bc₂ ψ₂ k₂ := by
  simp only [walkStep, hk₁, hk₂, ↓reduceDIte, hStep]

lemma walkStep_eq_getD_toomStepOfEdge {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk : k + 1 < ψ.length) :
    walkStep G bc ψ k = (toomStepOfEdge G bc ψ[k] ψ[k + 1]).getD .su := by
  simp [walkStep, hk]

/-- Classifies vertex index `k < ψ.length` into $N_\uparrow, N_\circ, N_\downarrow$ (`some`) or
$N_\ast$ (`none`, i.e., `up` followed by `down`) according to `\eqref{NNNN}`. -/
noncomputable def visitKindAt {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : List V) (k : ℕ) : Option VisitKind :=
  if k = 0 then some .up
  else if k + 1 = ψ.length then some .down
  else
    let prevUp := (walkStep G bobCoord ψ (k - 1)).isUp
    let nextUp := (walkStep G bobCoord ψ k).isUp
    if prevUp then
      if nextUp then some .up else none
    else
      if nextUp then some .circ else some .down

lemma visitKindAt_zero {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ) (ψ : List V) :
    visitKindAt G bobCoord ψ 0 = some .up := by
  simp [visitKindAt]

lemma visitKindAt_last {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ) {ψ : List V}
    (hlen : 2 ≤ ψ.length) :
    visitKindAt G bobCoord ψ (ψ.length - 1) = some .down := by
  have h1 : ψ.length - 1 ≠ 0 := by omega
  have h2 : (ψ.length - 1) + 1 = ψ.length := by omega
  simp [visitKindAt, h1, h2]

lemma visitKindAt_interior_eq_none_iff {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk0 : 0 < k) (hkLast : k + 1 < ψ.length) :
    visitKindAt G bobCoord ψ k = none ↔
      (walkStep G bobCoord ψ (k - 1)).isUp = true ∧
        (walkStep G bobCoord ψ k).isDown = true := by
  have hne0 : k ≠ 0 := by omega
  have hneLast : k + 1 ≠ ψ.length := by omega
  simp only [visitKindAt, hne0, ↓reduceIte, hneLast, ToomStep.isDown_eq_not_isUp]
  cases (walkStep G bobCoord ψ (k - 1)).isUp <;> cases (walkStep G bobCoord ψ k).isUp <;> simp

lemma visitKindAt_interior_eq_some_up_iff {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk0 : 0 < k) (hkLast : k + 1 < ψ.length) :
    visitKindAt G bobCoord ψ k = some .up ↔
      (walkStep G bobCoord ψ (k - 1)).isUp = true ∧
        (walkStep G bobCoord ψ k).isUp = true := by
  have hne0 : k ≠ 0 := by omega
  have hneLast : k + 1 ≠ ψ.length := by omega
  simp only [visitKindAt, hne0, ↓reduceIte, hneLast]
  cases (walkStep G bobCoord ψ (k - 1)).isUp <;> cases (walkStep G bobCoord ψ k).isUp <;> simp

lemma visitKindAt_interior_eq_some_circ_iff {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk0 : 0 < k) (hkLast : k + 1 < ψ.length) :
    visitKindAt G bobCoord ψ k = some .circ ↔
      (walkStep G bobCoord ψ (k - 1)).isUp = false ∧
        (walkStep G bobCoord ψ k).isUp = true := by
  have hne0 : k ≠ 0 := by omega
  have hneLast : k + 1 ≠ ψ.length := by omega
  simp only [visitKindAt, hne0, ↓reduceIte, hneLast]
  cases (walkStep G bobCoord ψ (k - 1)).isUp <;> cases (walkStep G bobCoord ψ k).isUp <;> simp

lemma visitKindAt_interior_eq_some_down_iff {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    {ψ : List V} {k : ℕ} (hk0 : 0 < k) (hkLast : k + 1 < ψ.length) :
    visitKindAt G bobCoord ψ k = some .down ↔
      (walkStep G bobCoord ψ (k - 1)).isUp = false ∧
        (walkStep G bobCoord ψ k).isUp = false := by
  have hne0 : k ≠ 0 := by omega
  have hneLast : k + 1 ≠ ψ.length := by omega
  simp only [visitKindAt, hne0, ↓reduceIte, hneLast]
  cases (walkStep G bobCoord ψ (k - 1)).isUp <;> cases (walkStep G bobCoord ψ k).isUp <;> simp

lemma visitKindAt_eq_of_step_eq {V₁ V₂ : Type*} {G₁ : GameGraph V₁} {G₂ : GameGraph V₂}
    {bc₁ : V₁ → ℕ × ℕ} {bc₂ : V₂ → ℕ × ℕ} {ψ₁ : List V₁} {ψ₂ : List V₂} {k₁ k₂ : ℕ}
    (hz : k₁ = 0 ↔ k₂ = 0) (hl : k₁ + 1 = ψ₁.length ↔ k₂ + 1 = ψ₂.length)
    (hp : walkStep G₁ bc₁ ψ₁ (k₁ - 1) = walkStep G₂ bc₂ ψ₂ (k₂ - 1))
    (hn : walkStep G₁ bc₁ ψ₁ k₁ = walkStep G₂ bc₂ ψ₂ k₂) :
    visitKindAt G₁ bc₁ ψ₁ k₁ = visitKindAt G₂ bc₂ ψ₂ k₂ := by
  by_cases h0 : k₁ = 0
  · have h0' := hz.mp h0
    subst h0 h0'
    simp [visitKindAt_zero]
  · have h0' : k₂ ≠ 0 := mt hz.mpr h0
    by_cases hL : k₁ + 1 = ψ₁.length
    · have hL' := hl.mp hL
      simp [visitKindAt, h0, h0', hL, hL']
    · have hL' : k₂ + 1 ≠ ψ₂.length := mt hl.mpr hL
      simp [visitKindAt, h0, h0', hL, hL', hp, hn]

/-- Pre-Toom cycle (all Toom cycle axioms except vertex-distinctness requirement `(i)` on
$N_\ast$), used as the invariant before loop erasion in the proof of Theorem `T:Toom`. -/
structure IsWeakToomCycle {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : List V) : Prop where
  /-- Walk length $l = \psi.\mathrm{length} - 1 \ge 2$. -/
  len_ge : 3 ≤ ψ.length
  /-- Walk starts at the root $0$. -/
  head_eq : ∀ h : 0 < ψ.length, ψ[0] = G.root
  /-- Walk ends at the root $0$. -/
  last_eq : ∀ h : ψ.length - 1 < ψ.length, ψ[ψ.length - 1] = G.root
  /-- Every consecutive pair `(ψ[k], ψ[k + 1])` is an oriented edge in $\vec E \cup
  \overleftarrow E$. -/
  step_valid : ∀ k (hk : k + 1 < ψ.length),
    (toomStepOfEdge G bobCoord ψ[k] ψ[k + 1]).isSome
  /-- First step is `su` or `ru`. -/
  first_step : walkStep G bobCoord ψ 0 = .su ∨ walkStep G bobCoord ψ 0 = .ru
  /-- Last step is `sd` or `rd`. -/
  last_step :
    walkStep G bobCoord ψ (ψ.length - 2) = .sd ∨ walkStep G bobCoord ψ (ψ.length - 2) = .rd
  /-- Interior transitions obey `\eqref{steprules1}` and boundary transitions obey
  `\eqref{steprules2}`. -/
  rules : ∀ k, 0 < k → ∀ (hk : k + 1 < ψ.length),
    (ψ[k]'(Nat.lt_of_succ_lt hk) ∈ G.interior →
      (walkStep G bobCoord ψ (k - 1)).ruleInterior (walkStep G bobCoord ψ k) = true) ∧
    (ψ[k]'(Nat.lt_of_succ_lt hk) ∈ G.boundary →
      (walkStep G bobCoord ψ (k - 1)).ruleBoundary (walkStep G bobCoord ψ k) = true)
  /-- Requirement `(ii)` (`minmax.tex` L1033): repeated visits across $N_\uparrow < N_\circ <
  N_\downarrow$ occur in nondecreasing index order. -/
  visit_order : ∀ {k m : ℕ} (hk : k < ψ.length) (hm : m < ψ.length) {sk sm : VisitKind},
    visitKindAt G bobCoord ψ k = some sk → visitKindAt G bobCoord ψ m = some sm →
    sk ≤ sm → ψ[k] = ψ[m] → k ≤ m

/-- Full Toom cycle predicate (`minmax.tex` L1011–1034): a weak Toom cycle satisfying
requirement `(i)` that $N_\ast$ visits distinct vertices of $\partial G$. -/
structure IsToomCycle {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : List V) : Prop extends IsWeakToomCycle G bobCoord ψ where
  /-- Requirement `(i)`: indices in $N_\ast$ visit distinct boundary outcomes. -/
  peak_inj : ∀ {k m : ℕ}, 0 < k → ∀ (hk : k + 1 < ψ.length),
    0 < m → ∀ (hm : m + 1 < ψ.length),
    visitKindAt G bobCoord ψ k = none → visitKindAt G bobCoord ψ m = none →
    ψ[k]'(Nat.lt_of_succ_lt hk) = ψ[m]'(Nat.lt_of_succ_lt hm) → k = m

lemma IsWeakToomCycle.root_interior {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    {ψ : List V} (hψ : IsWeakToomCycle G bobCoord ψ) : G.root ∈ G.interior := by
  have hLen := hψ.len_ge
  have h01 : 0 + 1 < ψ.length := by omega
  have hStep := hψ.step_valid 0 h01
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hStep
  have hw := walkStep_eq_of_toomStepOfEdge G bobCoord h01 hs
  have hUp : s.isUp = true := by
    rcases hψ.first_step with hsu | hru
    · rw [hw] at hsu; subst hsu; rfl
    · rw [hw] at hru; subst hru; rfl
  have hAdj := (isUp_iff_adj_of_toomStepOfEdge hs).1.mp hUp
  rw [hψ.head_eq (by omega)] at hAdj
  exact ⟨ψ[1], hAdj⟩

lemma IsWeakToomCycle.visitKindAt_eq_none_iff_mem_boundary {V : Type*} {G : GameGraph V}
    {bobCoord : V → ℕ × ℕ} {ψ : List V} (hψ : IsWeakToomCycle G bobCoord ψ)
    {k : ℕ} (hk : k < ψ.length) :
    visitKindAt G bobCoord ψ k = none ↔ 0 < k ∧ k + 1 < ψ.length ∧ ψ[k] ∈ G.boundary := by
  have hLen := hψ.len_ge
  by_cases hk0 : k = 0
  · subst hk0
    rw [visitKindAt_zero]
    simp
  · by_cases hkLast : k + 1 = ψ.length
    · have hkEq : k = ψ.length - 1 := by omega
      subst hkEq
      rw [visitKindAt_last G bobCoord (by omega)]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hLt
      omega
    · have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkLt : k + 1 < ψ.length := by omega
      rw [visitKindAt_interior_eq_none_iff G bobCoord hkPos hkLt]
      have hRules := hψ.rules k hkPos hkLt
      constructor
      · intro hUpDown
        refine ⟨hkPos, hkLt, ?_⟩
        by_contra hNotB
        have hInt : ψ[k] ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hNotB
        exact ToomStep.not_up_down_of_ruleInterior (hRules.1 hInt) hUpDown
      · rintro ⟨_, _, hB⟩
        exact ToomStep.isUp_of_ruleBoundary (hRules.2 hB)

lemma IsWeakToomCycle.visitKindAt_isSome_iff_mem_interior {V : Type*} {G : GameGraph V}
    {bobCoord : V → ℕ × ℕ} {ψ : List V} (hψ : IsWeakToomCycle G bobCoord ψ)
    {k : ℕ} (hk : k < ψ.length) :
    (visitKindAt G bobCoord ψ k).isSome ↔ ψ[k] ∈ G.interior := by
  have hLen := hψ.len_ge
  rw [Option.isSome_iff_ne_none, ne_eq, hψ.visitKindAt_eq_none_iff_mem_boundary hk,
    ← G.not_mem_boundary_iff_mem_interior]
  constructor
  · intro hNot hB
    apply hNot
    by_cases hk0 : k = 0
    · exfalso; subst hk0; rw [hψ.head_eq hk] at hB
      exact (G.not_mem_boundary_iff_mem_interior.mpr hψ.root_interior) hB
    · by_cases hkLast : k + 1 = ψ.length
      · exfalso
        have hkEq : k = ψ.length - 1 := by omega
        have hV : ψ[k] = ψ[ψ.length - 1] := by congr 1
        rw [hV, hψ.last_eq (by omega)] at hB
        exact (G.not_mem_boundary_iff_mem_interior.mpr hψ.root_interior) hB
      · exact ⟨Nat.pos_of_ne_zero hk0, by omega, hB⟩
  · rintro hInt ⟨_, _, hB⟩
    exact hInt hB

/-- Bundled Toom cycle in a game-graph `G` with Bob coordinate map `bobCoord`. -/
@[ext]
structure ToomCycle {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ) where
  /-- Vertex sequence $\psi_0 \psi_1 \cdots \psi_l$. -/
  vertices : List V
  /-- Proof that `vertices` satisfies the Toom-cycle axioms. -/
  isToomCycle : IsToomCycle G bobCoord vertices

namespace ToomCycle

/-- Walk length $l = \psi.\mathrm{vertices.length} - 1 \ge 2$. -/
def length {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    (ψ : ToomCycle G bobCoord) : ℕ :=
  ψ.vertices.length - 1

lemma length_def {V : Type*} {G : GameGraph V} {bobCoord : V → ℕ × ℕ}
    (ψ : ToomCycle G bobCoord) :
    ψ.length = ψ.vertices.length - 1 := rfl

/-- Set $Z_\psi = \{\psi_k \mid 0 < k < l,\ \psi_k \in \partial G\}$ (`minmax.tex` L1078) of
boundary outcomes visited by `ψ`. -/
def boundarySet {V : Type*} (G : GameGraph V) [hG : IsGameGraph G] (bobCoord : V → ℕ × ℕ)
    (ψ : ToomCycle G bobCoord) : Finset G.boundary := by
  classical
  have := G.finite_boundary
  let _ := Fintype.ofFinite G.boundary
  exact Finset.univ.filter fun v : G.boundary ↦
    ∃ (k : ℕ) (hk : k < ψ.vertices.length),
      0 < k ∧ k + 1 < ψ.vertices.length ∧ ψ.vertices[k] = v.1

@[simp, grind =] lemma mem_boundarySet_iff {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (bobCoord : V → ℕ × ℕ) (ψ : ToomCycle G bobCoord) {v : G.boundary} :
    v ∈ ψ.boundarySet G bobCoord ↔
      ∃ (k : ℕ) (hk : k < ψ.vertices.length),
        0 < k ∧ k + 1 < ψ.vertices.length ∧ ψ.vertices[k] = v.1 := by
  classical
  simp [boundarySet]

/-- Whether Toom cycle `ψ` is present in `(G, x)` (`minmax.tex` L1045–1048): every boundary
outcome visited by `ψ` is a win for Alice (`x(v) = false`). -/
def Present {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : ToomCycle G bobCoord) (x : G.boundary → Bool) : Prop :=
  ∀ (k : ℕ) (hk : k < ψ.vertices.length) (hb : ψ.vertices[k] ∈ G.boundary),
    x ⟨ψ.vertices[k], hb⟩ = false

lemma present_iff_forall_mem_boundarySet {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (bobCoord : V → ℕ × ℕ) (ψ : ToomCycle G bobCoord) (x : G.boundary → Bool) :
    ψ.Present G bobCoord x ↔ ∀ v ∈ ψ.boundarySet G bobCoord, x v = false := by
  constructor
  · intro hP v hv
    obtain ⟨k, hk, _, _, hEq⟩ := (mem_boundarySet_iff G bobCoord ψ).mp hv
    have hv' : (⟨ψ.vertices[k], by rw [hEq]; exact v.2⟩ : G.boundary) = v := Subtype.ext hEq
    simpa [hv'] using hP k hk (by rw [hEq]; exact v.2)
  · intro hAll k hk hb
    have hLen := ψ.isToomCycle.len_ge
    by_cases hk0 : k = 0
    · exfalso; subst hk0
      rw [ψ.isToomCycle.head_eq hk] at hb
      exact (G.not_mem_boundary_iff_mem_interior.mpr ψ.isToomCycle.root_interior) hb
    · by_cases hkLast : k + 1 = ψ.vertices.length
      · exfalso
        have hkEq : k = ψ.vertices.length - 1 := by omega
        have hV : ψ.vertices[k] = ψ.vertices[ψ.vertices.length - 1] := by congr 1
        rw [hV, ψ.isToomCycle.last_eq (by omega)] at hb
        exact (G.not_mem_boundary_iff_mem_interior.mpr ψ.isToomCycle.root_interior) hb
      · exact hAll ⟨ψ.vertices[k], hb⟩
          ((mem_boundarySet_iff G bobCoord ψ).mpr ⟨k, hk, Nat.pos_of_ne_zero hk0, by omega, rfl⟩)

end ToomCycle

end ToomWalks

/-! ### Specialization to Semidirect-Product Game-Graphs (`\eqref{Abgr}`) -/

section SemidirectBobCoords

/-- Bob's $\mathbb{N}^2$ coordinate map on `(D₁.ltimes gridGraph).LeDepth n`. -/
def bobCoordLtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :
    (D₁.ltimes gridGraph).LeDepth n → ℕ × ℕ :=
  fun v ↦ v.1.1.2

/-- Bob's $\mathbb{N}^2$ coordinate map on `(D₁.rtimes gridGraph).LeDepth n`. -/
def bobCoordRtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :
    (D₁.rtimes gridGraph).LeDepth n → ℕ × ℕ :=
  fun v ↦ v.1.1.2

@[simp] lemma bobCoordLtimes_apply {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ)
    (v : (D₁.ltimes gridGraph).LeDepth n) :
    bobCoordLtimes D₁ n v = v.1.1.2 := rfl

@[simp] lemma bobCoordRtimes_apply {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ)
    (v : (D₁.rtimes gridGraph).LeDepth n) :
    bobCoordRtimes D₁ n v = v.1.1.2 := rfl

/-- Any two vertices with an edge into the same vertex of `(D.truncateGraph n)` have equal
depth and therefore the same player turn. -/
lemma turn_eq_of_adj_same_target_truncateGraph {α : Type*} (D : DecisionGraph α)
    [hD : IsDecisionGraph D] (n : ℕ) {u₁ u₂ v : D.LeDepth n}
    (h1 : (D.truncateGraph n).graph.Adj u₁ v) (h2 : (D.truncateGraph n).graph.Adj u₂ v) :
    (D.truncateGraph n).turn u₁ = (D.truncateGraph n).turn u₂ := by
  have hd1 := hD.depth_adj ((D.truncateGraph_adj n u₁ v).mp h1)
  have hd2 := hD.depth_adj ((D.truncateGraph_adj n u₂ v).mp h2)
  have hEq : D.depth u₁.1 = D.depth u₂.1 := by omega
  simp [DecisionGraph.truncateGraph_turn, hEq]

/-- Any two vertices with an edge into the same vertex of `(D.truncateGraph' n)` have equal
depth and therefore the same player turn. -/
lemma turn_eq_of_adj_same_target_truncateGraph' {α : Type*} (D : DecisionGraph α)
    [hD : IsDecisionGraph D] (n : ℕ) {u₁ u₂ v : D.LeDepth n}
    (h1 : (D.truncateGraph' n).graph.Adj u₁ v) (h2 : (D.truncateGraph' n).graph.Adj u₂ v) :
    (D.truncateGraph' n).turn u₁ = (D.truncateGraph' n).turn u₂ := by
  have hd1 := hD.depth_adj ((D.truncateGraph'_adj n u₁ v).mp h1)
  have hd2 := hD.depth_adj ((D.truncateGraph'_adj n u₂ v).mp h2)
  have hEq : D.depth u₁.1 = D.depth u₂.1 := by omega
  simp [DecisionGraph.truncateGraph'_turn, hEq]

end SemidirectBobCoords

end Papers.arxiv_2409_02660
