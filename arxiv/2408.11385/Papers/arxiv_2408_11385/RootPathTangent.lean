module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11385.TangentSpace

/-!
# Upward Root-Path Tangent Construction and Height Preservation (`lemHP`)

Step-by-step ancestor tracking `rootPathStep`, off-path and on-path unit vectors `uPlus` and
`uMinus`, the upward root-path tangent construction `rootPathTangent`, membership of
`rootPathTangent` in `tangentSpace leaves β`, the height-derivative formula, and the
height-preserving direction lemma `lemHP` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».rootPathStep`, `Papers.«arxiv-2408.11385».rootPathStep_self`,
  `Papers.«arxiv-2408.11385».innerDepth_lt_of_rootPathStep`,
  `Papers.«arxiv-2408.11385».rootPathStep_eq_some_iff`,
  `Papers.«arxiv-2408.11385».child_eq_of_rootPathStep`,
  `Papers.«arxiv-2408.11385».innerDepth_child_of_rootPathStep`.
- `Papers.«arxiv-2408.11385».uPlus`, `Papers.«arxiv-2408.11385».uMinus`,
  `Papers.«arxiv-2408.11385».rootPathTangent`, `Papers.«arxiv-2408.11385».rootPathTangent_self`,
  `Papers.«arxiv-2408.11385».rootPathTangent_of_not_anc`,
  `Papers.«arxiv-2408.11385».rootPathTangent_of_step`.
- `Papers.«arxiv-2408.11385».rootPathTangent_mem_tangentSpace`,
  `Papers.«arxiv-2408.11385».fderiv_vertexHeight_rootPathTangent`,
  `Papers.«arxiv-2408.11385».hpDir`,
  `Papers.«arxiv-2408.11385».inner_uMinus_sub_uPlus_hpDir_ne_zero`,
  `Papers.«arxiv-2408.11385».lemHP`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secMovingInsideOmega}`):

- `\label{secMovingInsideOmega}`, `\label{notRootPath}`: `rootPathStep`, `uPlus`, `uMinus`,
  `uChildMinus`, `admissibleTangents`.
- `\label{eqSpeedq}`: `rootPathTangent`, `rootPathTangent_of_step`,
  `rootPathTangent_mem_tangentSpace`.
- `\label{lemHP}`, `\label{eqDhij}`: `fderiv_vertexHeight_rootPathTangent`, `hpDir`,
  `inner_uMinus_sub_uPlus_hpDir_ne_zero`, `lemHP`.
-/

public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped RealInnerProductSpace Topology ContDiff

section RootPathAndLemHP

variable {t : BinaryTree Unit} {n : ℕ}

private def subtreeRoot : ∀ {l : BinaryTree Unit}, InnerVertex l → InnerVertex l
  | .node () _ _, _ => .root

private lemma subtreeRoot_root {l r : BinaryTree Unit} (x : InnerVertex (.node () l r)) :
    subtreeRoot x = .root := by
  cases x <;> rfl

private lemma rootVertex_eq_inl_subtreeRoot {l : BinaryTree Unit} (x : InnerVertex l) :
    rootVertex l = Sum.inl (subtreeRoot x) := by
  cases l with
  | nil => exact nomatch x
  | node u _ _ => cases u; rfl

@[simp] private lemma innerDepth_subtreeRoot {l : BinaryTree Unit} (x : InnerVertex l) :
    innerDepth (subtreeRoot x) = 0 := by
  cases l with
  | nil => exact nomatch x
  | node u _ _ => cases u; rw [subtreeRoot_root]; rfl

/-- Given inner vertices `k, i : InnerVertex t`, returns `some (b, c)` when `k` is a strict
ancestor of `i`, where `c` is the immediate inner child of `k` on the root path of `i` and
`child k b = Sum.inl c`. -/
def rootPathStep :
    ∀ {t : BinaryTree Unit}, InnerVertex t → InnerVertex t → Option (Bool × InnerVertex t)
  | .node () _ _, .root, .root => none
  | .node () _ _, .root, .left x => some (false, .left (subtreeRoot x))
  | .node () _ _, .root, .right x => some (true, .right (subtreeRoot x))
  | .node () _ _, .left _, .root => none
  | .node () _ _, .left k, .left i => (rootPathStep k i).map fun (b, c) ↦ (b, .left c)
  | .node () _ _, .left _, .right _ => none
  | .node () _ _, .right _, .root => none
  | .node () _ _, .right _, .left _ => none
  | .node () _ _, .right k, .right i => (rootPathStep k i).map fun (b, c) ↦ (b, .right c)

/-- `rootPathStep i i = none`. -/
@[simp] theorem rootPathStep_self :
    ∀ {t : BinaryTree Unit} (i : InnerVertex t), rootPathStep i i = none
  | .node () _ _, .root => rfl
  | .node () _ _, .left k => by simp [rootPathStep, rootPathStep_self k]
  | .node () _ _, .right k => by simp [rootPathStep, rootPathStep_self k]

private lemma rootPathStep_subtreeRoot_or {l : BinaryTree Unit} (x : InnerVertex l) :
    subtreeRoot x = x ∨ (rootPathStep (subtreeRoot x) x).isSome := by
  cases l with
  | nil => exact nomatch x
  | node u _ _ =>
    cases u; cases x with
    | root => exact Or.inl (subtreeRoot_root _)
    | left _ => right; simp [subtreeRoot_root, rootPathStep]
    | right _ => right; simp [subtreeRoot_root, rootPathStep]

private lemma innerDepth_lt_card :
    ∀ {t : BinaryTree Unit} (k : InnerVertex t), innerDepth k < Fintype.card (InnerVertex t)
  | .node () _ _, .root => by simp [card_innerVertex, BinaryTree.numNodes]
  | .node () _ _, .left kl => by
    have h := innerDepth_lt_card kl
    simp only [innerDepth_left, card_innerVertex, BinaryTree.numNodes] at h ⊢; omega
  | .node () _ _, .right kr => by
    have h := innerDepth_lt_card kr
    simp only [innerDepth_right, card_innerVertex, BinaryTree.numNodes] at h ⊢; omega

private lemma innerVertex_left_inj {l r : BinaryTree Unit} {a b : InnerVertex l}
    (h : (InnerVertex.left a : InnerVertex (.node () l r)) = InnerVertex.left b) : a = b := by
  cases h; rfl

private lemma innerVertex_right_inj {l r : BinaryTree Unit} {a b : InnerVertex r}
    (h : (InnerVertex.right a : InnerVertex (.node () l r)) = InnerVertex.right b) : a = b := by
  cases h; rfl

/-- If `rootPathStep k i = some (b, c)`, then `innerDepth k < innerDepth i`. -/
theorem innerDepth_lt_of_rootPathStep :
    ∀ {t : BinaryTree Unit} {k i : InnerVertex t} {b : Bool} {c : InnerVertex t},
      rootPathStep k i = some (b, c) → innerDepth k < innerDepth i
  | .node () _ _, .root, .left x, _, _, _ => by simp
  | .node () _ _, .root, .right x, _, _, _ => by simp
  | .node () _ _, .left kl, .left il, _, _, h => by
    simp only [rootPathStep, Option.map_eq_some_iff, Prod.exists] at h
    rcases h with ⟨b', c', h', _⟩
    simpa using innerDepth_lt_of_rootPathStep h'
  | .node () _ _, .right kr, .right ir, _, _, h => by
    simp only [rootPathStep, Option.map_eq_some_iff, Prod.exists] at h
    rcases h with ⟨b', c', h', _⟩
    simpa using innerDepth_lt_of_rootPathStep h'

/-- Exact characterization: `rootPathStep k i = some (b, c)` iff `child k b = Sum.inl c` and `c`
lies on the root path of `i` (`c = i ∨ (rootPathStep c i).isSome`). -/
theorem rootPathStep_eq_some_iff :
    ∀ {t : BinaryTree Unit} (k i : InnerVertex t) (b : Bool) (c : InnerVertex t),
      rootPathStep k i = some (b, c) ↔
        child k b = Sum.inl c ∧ (c = i ∨ (rootPathStep c i).isSome) := by
  intro t
  induction t with
  | nil => intro k; exact nomatch k
  | node u l r ihl ihr =>
    cases u; intro k i b c
    cases k with
    | root =>
      cases i with
      | root =>
        refine ⟨fun h ↦ by simp at h, ?_⟩
        rintro ⟨hch, rfl | hs⟩
        · exact absurd hch (by rw [← rootVertex_node l r]; exact child_ne_rootVertex _ _)
        · cases c <;> cases b <;> simp [rootPathStep] at hs hch
      | left x =>
        constructor
        · intro h
          simp only [rootPathStep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp [child_false, rootVertex_eq_inl_subtreeRoot x], ?_⟩
          rcases rootPathStep_subtreeRoot_or x with heq | hsome
          · exact Or.inl (congrArg InnerVertex.left heq)
          · right; simpa [rootPathStep] using hsome
        · rintro ⟨hch, rfl | hs⟩
          · cases b
            · simp only [child_false, leftChild_root, rootVertex_eq_inl_subtreeRoot x,
                Sum.map_inl, Sum.inl.injEq] at hch
              rw [rootPathStep, hch]
            · cases r with
              | nil => simp [child_true] at hch
              | node ur _ _ =>
                cases ur
                simp [child_true, rootVertex_node] at hch
          · cases b
            · simp only [child_false, leftChild_root, rootVertex_eq_inl_subtreeRoot x,
                Sum.map_inl, Sum.inl.injEq] at hch
              subst hch; rfl
            · cases r with
              | nil => simp [child_true] at hch
              | node ur _ _ =>
                cases ur
                simp only [child_true, rightChild_root, rootVertex_node, Sum.map_inl,
                  Sum.inl.injEq] at hch
                subst hch; simp [rootPathStep] at hs
      | right x =>
        constructor
        · intro h
          simp only [rootPathStep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp [child_true, rootVertex_eq_inl_subtreeRoot x], ?_⟩
          rcases rootPathStep_subtreeRoot_or x with heq | hsome
          · exact Or.inl (congrArg InnerVertex.right heq)
          · right; simpa [rootPathStep] using hsome
        · rintro ⟨hch, rfl | hs⟩
          · cases b
            · cases l with
              | nil => simp [child_false] at hch
              | node ul _ _ =>
                cases ul
                simp [child_false, rootVertex_node] at hch
            · simp only [child_true, rightChild_root, rootVertex_eq_inl_subtreeRoot x,
                Sum.map_inl, Sum.inl.injEq] at hch
              rw [rootPathStep, hch]
          · cases b
            · cases l with
              | nil => simp [child_false] at hch
              | node ul _ _ =>
                cases ul
                simp only [child_false, leftChild_root, rootVertex_node, Sum.map_inl,
                  Sum.inl.injEq] at hch
                subst hch; simp [rootPathStep] at hs
            · simp only [child_true, rightChild_root, rootVertex_eq_inl_subtreeRoot x,
                Sum.map_inl, Sum.inl.injEq] at hch
              subst hch; rfl
    | left kl =>
      cases i with
      | left il =>
        simp only [rootPathStep, Option.map_eq_some_iff, Prod.exists]
        constructor
        · rintro ⟨b', c', hst, hp⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          obtain ⟨hch', hs⟩ := (ihl kl il b' c').1 hst
          refine ⟨by rw [child_left, hch']; rfl, ?_⟩
          rcases hs with rfl | hsome
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using hsome
        · rintro ⟨hch, hs⟩
          cases hsub : child kl b with
          | inr _ => rw [child_left, hsub] at hch; simp at hch
          | inl cl =>
            rw [child_left, hsub, Sum.map_inl, Sum.inl.injEq] at hch
            subst hch
            refine ⟨b, cl, (ihl kl il b cl).2 ⟨hsub, ?_⟩, rfl⟩
            rcases hs with heq | hsome
            · exact Or.inl (innerVertex_left_inj heq)
            · right; simpa [rootPathStep] using hsome
      | root =>
        refine ⟨fun h ↦ by simp [rootPathStep] at h, ?_⟩
        rintro ⟨hch, hs⟩
        cases hsub : child kl b with
        | inr _ => rw [child_left, hsub] at hch; simp at hch
        | inl cl =>
          rw [child_left, hsub, Sum.map_inl, Sum.inl.injEq] at hch
          subst hch
          rcases hs with heq | hs
          · cases heq
          · simp [rootPathStep] at hs
      | right ir =>
        refine ⟨fun h ↦ by simp [rootPathStep] at h, ?_⟩
        rintro ⟨hch, hs⟩
        cases hsub : child kl b with
        | inr _ => rw [child_left, hsub] at hch; simp at hch
        | inl cl =>
          rw [child_left, hsub, Sum.map_inl, Sum.inl.injEq] at hch
          subst hch
          rcases hs with heq | hs
          · cases heq
          · simp [rootPathStep] at hs
    | right kr =>
      cases i with
      | right ir =>
        simp only [rootPathStep, Option.map_eq_some_iff, Prod.exists]
        constructor
        · rintro ⟨b', c', hst, hp⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          obtain ⟨hch', hs⟩ := (ihr kr ir b' c').1 hst
          refine ⟨by rw [child_right, hch']; rfl, ?_⟩
          rcases hs with rfl | hsome
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using hsome
        · rintro ⟨hch, hs⟩
          cases hsub : child kr b with
          | inr _ => rw [child_right, hsub] at hch; simp at hch
          | inl cr =>
            rw [child_right, hsub, Sum.map_inl, Sum.inl.injEq] at hch
            subst hch
            refine ⟨b, cr, (ihr kr ir b cr).2 ⟨hsub, ?_⟩, rfl⟩
            rcases hs with heq | hsome
            · exact Or.inl (innerVertex_right_inj heq)
            · right; simpa [rootPathStep] using hsome
      | root =>
        refine ⟨fun h ↦ by simp [rootPathStep] at h, ?_⟩
        rintro ⟨hch, hs⟩
        cases hsub : child kr b with
        | inr _ => rw [child_right, hsub] at hch; simp at hch
        | inl cr =>
          rw [child_right, hsub, Sum.map_inl, Sum.inl.injEq] at hch
          subst hch
          rcases hs with heq | hs
          · cases heq
          · simp [rootPathStep] at hs
      | left il =>
        refine ⟨fun h ↦ by simp [rootPathStep] at h, ?_⟩
        rintro ⟨hch, hs⟩
        cases hsub : child kr b with
        | inr _ => rw [child_right, hsub] at hch; simp at hch
        | inl cr =>
          rw [child_right, hsub, Sum.map_inl, Sum.inl.injEq] at hch
          subst hch
          rcases hs with heq | hs
          · cases heq
          · simp [rootPathStep] at hs

/-- If `rootPathStep k i = some (b, c)`, then `child k b = Sum.inl c`. -/
theorem child_eq_of_rootPathStep {k i : InnerVertex t} {b : Bool} {c : InnerVertex t}
    (h : rootPathStep k i = some (b, c)) : child k b = Sum.inl c :=
  ((rootPathStep_eq_some_iff k i b c).1 h).1

/-- If `rootPathStep k i = some (b, c)`, then `c` is strictly deeper than `k`. -/
theorem innerDepth_child_of_rootPathStep {k i : InnerVertex t} {b : Bool} {c : InnerVertex t}
    (h : rootPathStep k i = some (b, c)) : innerDepth k < innerDepth c :=
  innerDepth_lt_of_child_eq_inl k b c (child_eq_of_rootPathStep h)

/-- Unit vector `u_k^+` along the root-path edge `(k, b)`. -/
noncomputable def uPlus (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) : EuclideanSpace ℝ (Fin n) :=
  if b then uRight leaves β k else uLeft leaves β k

/-- Definitional unfolding of `uPlus`. -/
theorem uPlus_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    uPlus leaves β k b = if b then uRight leaves β k else uLeft leaves β k := by rfl

/-- `uPlus` on `false` is `uLeft`. -/
@[simp] theorem uPlus_false (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) :
    uPlus leaves β k false = uLeft leaves β k := by rfl

/-- `uPlus` on `true` is `uRight`. -/
@[simp] theorem uPlus_true (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) :
    uPlus leaves β k true = uRight leaves β k := by rfl

/-- Unit vector `u_k^-` along the off-path edge `(k, !b)`. -/
noncomputable def uMinus (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) : EuclideanSpace ℝ (Fin n) :=
  if b then uLeft leaves β k else uRight leaves β k

/-- Definitional unfolding of `uMinus`. -/
theorem uMinus_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) (b : Bool) :
    uMinus leaves β k b = if b then uLeft leaves β k else uRight leaves β k := by rfl

/-- `uMinus` on `false` is `uRight`. -/
@[simp] theorem uMinus_false (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) :
    uMinus leaves β k false = uRight leaves β k := by rfl

/-- `uMinus` on `true` is `uLeft`. -/
@[simp] theorem uMinus_true (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (k : InnerVertex t) :
    uMinus leaves β k true = uLeft leaves β k := by rfl

/-- Child off-path unit direction along the root path of `i`: `u_i^L` at `i`, `u_c^-` at any
strict ancestor `c` of `i`, and `0` otherwise. -/
noncomputable def uChildMinus (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i c : InnerVertex t) : EuclideanSpace ℝ (Fin n) :=
  if c = i then uLeft leaves β i
  else
    match rootPathStep c i with
    | some (bc, _) => uMinus leaves β c bc
    | none => 0

/-- Definitional unfolding of `uChildMinus`. -/
theorem uChildMinus_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i c : InnerVertex t) :
    uChildMinus leaves β i c =
      if c = i then uLeft leaves β i
      else
        match rootPathStep c i with
        | some (bc, _) => uMinus leaves β c bc
        | none => 0 := by rfl

/-- At `i`, `uChildMinus` is `uLeft leaves β i`. -/
@[simp] theorem uChildMinus_self (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) :
    uChildMinus leaves β i i = uLeft leaves β i := by simp [uChildMinus]

/-- At any strict ancestor `c` of `i`, `uChildMinus` is `uMinus leaves β c bc`. -/
theorem uChildMinus_of_step (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) {i c c' : InnerVertex t} {bc : Bool}
    (hstep : rootPathStep c i = some (bc, c')) :
    uChildMinus leaves β i c = uMinus leaves β c bc := by
  have hne : c ≠ i := fun h ↦ by subst h; simp at hstep
  simp [uChildMinus, hne, hstep]

private noncomputable def rootPathTangentAux (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    ℕ → InnerVertex t → EuclideanSpace ℝ (Fin n)
  | 0, _ => 0
  | d + 1, k =>
    if k = i then w₀
    else
      match rootPathStep k i with
      | none => 0
      | some (b, c) =>
        let tc := rootPathTangentAux leaves β i w₀ dir d c
        let ak := dir k
        let qk := ⟪uChildMinus leaves β i c + uUp β c, tc⟫ /
          ⟪uMinus leaves β k b - uPlus leaves β k b, ak⟫
        qk • ak

private lemma rootPathTangentAux_mono (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    ∀ (d₁ d₂ : ℕ) (k : InnerVertex t),
      Fintype.card (InnerVertex t) - innerDepth k ≤ d₁ → d₁ ≤ d₂ →
      rootPathTangentAux leaves β i w₀ dir d₁ k =
        rootPathTangentAux leaves β i w₀ dir d₂ k := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ k hle _
    exfalso; have := innerDepth_lt_card k; omega
  | succ d₁ ih =>
    intro d₂ k hle hd
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      simp only [rootPathTangentAux]
      split_ifs with hki
      · rfl
      · cases hstep : rootPathStep k i with
        | none => rfl
        | some bc =>
          rcases bc with ⟨b, c⟩
          have hlt_c := innerDepth_child_of_rootPathStep hstep
          have hle_c : Fintype.card (InnerVertex t) - innerDepth c ≤ d₁ := by omega
          simp only
          rw [ih d₂ c hle_c (by omega)]

/-- Upward root-path tangent vector `τ` constructed from `w₀` at `i` and direction choice `dir`
along strict ancestors of `i` via the root-path speed recursion. -/
noncomputable def rootPathTangent (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) : ConfigSpace t n :=
  rootPathTangentAux leaves β i w₀ dir (Fintype.card (InnerVertex t) + 1)

/-- At `i`, `rootPathTangent` evaluates to `w₀`. -/
@[simp] theorem rootPathTangent_self (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    rootPathTangent leaves β i w₀ dir i = w₀ := by
  unfold rootPathTangent
  simp [rootPathTangentAux]

/-- Outside `i` and its strict ancestors, `rootPathTangent` vanishes. -/
theorem rootPathTangent_of_not_anc (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) {i k : InnerVertex t} (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hne : k ≠ i) (hnone : rootPathStep k i = none) :
    rootPathTangent leaves β i w₀ dir k = 0 := by
  unfold rootPathTangent
  simp [rootPathTangentAux, hne, hnone]

/-- Speed recursion satisfied by `rootPathTangent` at any strict ancestor `k` of `i`. -/
theorem rootPathTangent_of_step (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) {i k c : InnerVertex t} {b : Bool}
    (w₀ : EuclideanSpace ℝ (Fin n)) (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hstep : rootPathStep k i = some (b, c)) :
    rootPathTangent leaves β i w₀ dir k =
      (⟪uChildMinus leaves β i c + uUp β c, rootPathTangent leaves β i w₀ dir c⟫ /
        ⟪uMinus leaves β k b - uPlus leaves β k b, dir k⟫) • dir k := by
  have hne : k ≠ i := fun heq ↦ by subst heq; simp at hstep
  have hlt_c : innerDepth c < Fintype.card (InnerVertex t) := innerDepth_lt_card c
  have hmono := rootPathTangentAux_mono leaves β i w₀ dir
    (Fintype.card (InnerVertex t)) (Fintype.card (InnerVertex t) + 1) c (by omega) (Nat.le_succ _)
  conv_lhs =>
    unfold rootPathTangent
    simp only [rootPathTangentAux, hne, ↓reduceIte, hstep]
  rw [hmono]
  rfl

private lemma anc_of_mem_leftLeafPathEdges :
    ∀ {t : BinaryTree Unit} {m i : InnerVertex t} {e : TreeEdge t},
      e ∈ leftLeafPathEdges (Sum.inl m) →
      (e.1 = i ∨ (rootPathStep e.1 i).isSome) →
      (m = i ∨ (rootPathStep m i).isSome) := by
  intro t
  induction t with
  | nil => intro m; exact nomatch m
  | node u l r ihl ihr =>
    cases u; intro m i e he hanc
    cases m with
    | root =>
      cases i with
      | root => exact Or.inl rfl
      | left _ => right; simp [rootPathStep]
      | right _ => right; simp [rootPathStep]
    | left ml =>
      rw [leftLeafPathEdges_node_left_inl, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩
      cases i with
      | root =>
        rcases hanc with h0 | h0
        · cases h0
        · simp [rootPathStep] at h0
      | left il =>
        have ih := ihl (m := ml) (i := il) he'
        rcases hanc with heq | hsome
        · have heql := innerVertex_left_inj heq; subst heql
          rcases ih (Or.inl rfl) with rfl | h1
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using h1
        · simp only [rootPathStep, Option.isSome_map] at hsome
          rcases ih (Or.inr hsome) with rfl | h1
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using h1
      | right ir =>
        rcases hanc with heq | hsome
        · cases heq
        · simp [rootPathStep] at hsome
    | right mr =>
      rw [leftLeafPathEdges_node_right_inl, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩
      cases i with
      | root =>
        rcases hanc with h0 | h0
        · cases h0
        · simp [rootPathStep] at h0
      | left il =>
        rcases hanc with heq | hsome
        · cases heq
        · simp [rootPathStep] at hsome
      | right ir =>
        have ih := ihr (m := mr) (i := ir) he'
        rcases hanc with heq | hsome
        · have heqr := innerVertex_right_inj heq; subst heqr
          rcases ih (Or.inl rfl) with rfl | h1
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using h1
        · simp only [rootPathStep, Option.isSome_map] at hsome
          rcases ih (Or.inr hsome) with rfl | h1
          · exact Or.inl rfl
          · right; simpa [rootPathStep] using h1

private lemma anc_of_mem_leftLeafPathEdges_child {m i : InnerVertex t} {e : TreeEdge t}
    {j : InnerVertex t} (he : e ∈ leftLeafPathEdges (Sum.inl m))
    (hch : child e.1 e.2 = Sum.inl j) (hj : j = i ∨ (rootPathStep j i).isSome) :
    m = i ∨ (rootPathStep m i).isSome := by
  refine anc_of_mem_leftLeafPathEdges he (Or.inr ?_)
  rw [Option.isSome_iff_exists]
  exact ⟨(e.2, j), (rootPathStep_eq_some_iff e.1 i e.2 j).2 ⟨hch, hj⟩⟩

private lemma rootPathTangent_eq_zero_of_not_anc
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n)
    {i j : InnerVertex t} (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hnot : ¬ (j = i ∨ (rootPathStep j i).isSome)) :
    rootPathTangent leaves β i w₀ dir j = 0 := by
  refine rootPathTangent_of_not_anc leaves β w₀ dir (fun h ↦ hnot (Or.inl h)) ?_
  cases hst : rootPathStep j i with
  | none => rfl
  | some _ => exfalso; exact hnot (Or.inr (by simp [hst]))

private lemma edgeGrad_rootPathTangent_of_not_anc
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {i m : InnerVertex t} (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hnot : ¬ (m = i ∨ (rootPathStep m i).isSome)) :
    ∑ e ∈ leftLeafPathEdges (Sum.inl m),
      edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) = 0 := by
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have he1 : ¬ (e.1 = i ∨ (rootPathStep e.1 i).isSome) := fun h ↦
    hnot (anc_of_mem_leftLeafPathEdges he h)
  have h1 := rootPathTangent_eq_zero_of_not_anc leaves β w₀ dir he1
  simp only [edgeGrad_apply, dFullPos_apply]
  cases hch : child e.1 e.2 with
  | inr _ => simp [h1]
  | inl j =>
    have h2 := rootPathTangent_eq_zero_of_not_anc leaves β w₀ dir fun h ↦
      hnot (anc_of_mem_leftLeafPathEdges_child he hch h)
    simp [h1, h2]

private lemma off_branch_zero_of_rootPathTangent
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {i k : InnerVertex t} (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) {b' : Bool}
    (hoff : k = i ∨ ∃ b c, rootPathStep k i = some (b, c) ∧ b' = !b) :
    ∑ e ∈ leftLeafPathEdges (child k b'),
      edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) = 0 ∧
      (match child k b' with
        | Sum.inl j => rootPathTangent leaves β i w₀ dir j
        | Sum.inr _ => 0) = 0 := by
  cases hch : child k b' with
  | inr _ => simp
  | inl j =>
    have hnot : ¬ (j = i ∨ (rootPathStep j i).isSome) := by
      intro hj
      rcases hoff with rfl | ⟨b, c, hstep, rfl⟩
      · have h1 := innerDepth_lt_of_child_eq_inl k b' j hch
        rcases hj with rfl | hs
        · omega
        · rcases Option.isSome_iff_exists.1 hs with ⟨⟨b₀, c₀⟩, hst⟩
          have h2 := innerDepth_lt_of_rootPathStep hst
          omega
      · have hst' := (rootPathStep_eq_some_iff k i (!b) j).2 ⟨hch, hj⟩
        rw [hstep] at hst'
        cases b <;> simp at hst'
    exact ⟨edgeGrad_rootPathTangent_of_not_anc w₀ dir hnot,
      rootPathTangent_eq_zero_of_not_anc leaves β w₀ dir hnot⟩

private lemma leafPaths_rootPathTangent_aux
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {i : InnerVertex t} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hdir : ∀ k b c, rootPathStep k i = some (b, c) →
      ⟪uMinus leaves β k b - uPlus leaves β k b, dir k⟫ ≠ 0) :
    ∀ d (k : InnerVertex t), Fintype.card (InnerVertex t) - innerDepth k ≤ d →
      (k = i →
        ∑ e ∈ leftLeafPath i, edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) =
          ⟪uLeft leaves β i, w₀⟫ ∧
        ∑ e ∈ rightLeafPath i, edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) =
          ⟪uLeft leaves β i, w₀⟫) ∧
      (∀ b c, rootPathStep k i = some (b, c) →
        ∑ e ∈ leftLeafPath k, edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) =
          ⟪uMinus leaves β k b, rootPathTangent leaves β i w₀ dir k⟫ ∧
        ∑ e ∈ rightLeafPath k, edgeGrad leaves β e (rootPathTangent leaves β i w₀ dir) =
          ⟪uMinus leaves β k b, rootPathTangent leaves β i w₀ dir k⟫) := by
  let τ := rootPathTangent leaves β i w₀ dir
  intro d
  induction d with
  | zero =>
    intro k hle
    exfalso; have := innerDepth_lt_card k; omega
  | succ d ih =>
    intro k hle
    constructor
    · intro hk
      subst hk
      obtain ⟨htL, hcL⟩ := off_branch_zero_of_rootPathTangent
        (leaves := leaves) (β := β) (i := k) (k := k) (b' := false) w₀ dir (Or.inl rfl)
      obtain ⟨htR, hcR⟩ := off_branch_zero_of_rootPathTangent
        (leaves := leaves) (β := β) (i := k) (k := k) (b' := true) w₀ dir (Or.inl rfl)
      have hL : ∑ e ∈ leftLeafPath k, edgeGrad leaves β e τ = ⟪uLeft leaves β k, w₀⟫ := by
        rw [leftLeafPath_def, Finset.sum_insert
          (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self k false)]
        dsimp only [τ] at *
        rw [← child_false]
        rw [htL, add_zero, edgeGrad_apply, dFullPos_apply]
        dsimp only
        cases hch : child k false with
        | inr _ =>
          simp [rootPathTangent_self, ← hch, child_false, ← uLeft_def]
        | inl j =>
          have hj0 : rootPathTangent leaves β k w₀ dir j = 0 := by simpa [hch] using hcL
          simp [hj0, rootPathTangent_self, ← hch, child_false, ← uLeft_def]
      have hR : ∑ e ∈ rightLeafPath k, edgeGrad leaves β e τ = ⟪uLeft leaves β k, w₀⟫ := by
        rw [rightLeafPath_def, Finset.sum_insert
          (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self k true)]
        dsimp only [τ] at *
        rw [← child_true]
        rw [htR, add_zero, edgeGrad_apply, dFullPos_apply]
        dsimp only
        rw [inner_sub_left, sub_eq_zero] at hw₀
        cases hch : child k true with
        | inr _ =>
          simp [rootPathTangent_self, ← hch, child_true, ← uRight_def, hw₀]
        | inl j =>
          have hj0 : rootPathTangent leaves β k w₀ dir j = 0 := by simpa [hch] using hcR
          simp [hj0, rootPathTangent_self, ← hch, child_true, ← uRight_def, hw₀]
      exact ⟨hL, hR⟩
    · intro b c hstep
      have hlt_c := innerDepth_child_of_rootPathStep hstep
      have hc_anc := ((rootPathStep_eq_some_iff k i b c).1 hstep).2
      have hch_c : child k b = Sum.inl c := child_eq_of_rootPathStep hstep
      have hih_c := ih c (by omega)
      have hsum_c : ∑ e ∈ leftLeafPath c, edgeGrad leaves β e τ =
          ⟪uChildMinus leaves β i c, τ c⟫ := by
        rcases hc_anc with rfl | hsome
        · simpa [uChildMinus, τ] using (hih_c.1 rfl).1
        · rcases Option.isSome_iff_exists.1 hsome with ⟨⟨bc, cc⟩, hstc⟩
          have hne_ci : c ≠ i := fun h ↦ by subst h; simp at hstc
          simpa [uChildMinus, hne_ci, hstc, τ] using (hih_c.2 bc cc hstc).1
      have hstep_dot :
          ⟪uMinus leaves β k b - uPlus leaves β k b, τ k⟫ =
            ⟪uChildMinus leaves β i c + uUp β c, τ c⟫ := by
        have hτk := rootPathTangent_of_step leaves β w₀ dir hstep
        have hne := hdir k b c hstep
        dsimp only [τ]
        rw [hτk, real_inner_smul_right, div_mul_cancel₀ _ hne]
      have hdot_on :
          ⟪uPlus leaves β k b, τ k⟫ + ⟪uUp β c, τ c⟫ + ⟪uChildMinus leaves β i c, τ c⟫ =
            ⟪uMinus leaves β k b, τ k⟫ := by
        rw [inner_sub_left] at hstep_dot
        rw [inner_add_left] at hstep_dot
        linarith
      obtain ⟨ht_off, hc_off⟩ := off_branch_zero_of_rootPathTangent
        (leaves := leaves) (β := β) (i := i) (k := k) (b' := !b) w₀ dir
        (Or.inr ⟨b, c, hstep, rfl⟩)
      cases b
      · have hR : ∑ e ∈ rightLeafPath k, edgeGrad leaves β e τ =
            ⟪uMinus leaves β k false, τ k⟫ := by
          rw [rightLeafPath_def, Finset.sum_insert
            (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self k true)]
          have htR : ∑ e ∈ leftLeafPathEdges (rightChild k), edgeGrad leaves β e τ = 0 := by
            simpa [child_true, τ] using ht_off
          rw [htR, add_zero, edgeGrad_apply, dFullPos_apply]
          dsimp only
          rw [child_true]
          cases hch : rightChild k with
          | inr _ => simp [uMinus, uRight_def, hch]
          | inl j =>
            have hj0 : τ j = 0 := by simpa [child_true, hch, τ] using hc_off
            simp [hj0, uMinus, uRight_def, hch]
        have hL : ∑ e ∈ leftLeafPath k, edgeGrad leaves β e τ =
            ⟪uMinus leaves β k false, τ k⟫ := by
          rw [leftLeafPath_def, Finset.sum_insert
            (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self k false)]
          have hchL : leftChild k = Sum.inl c := by simpa [child_false] using hch_c
          rw [hchL, leftLeafPathEdges_inl_eq_leftLeafPath c, hsum_c,
            edgeGrad_apply, dFullPos_apply]
          dsimp only
          rw [child_false, hchL, fullPos_inl]
          dsimp only
          rw [inner_sub_right, sub_eq_add_neg (⟪unitDir (β k) (β c), τ k⟫)]
          have hu_up : -unitDir (β k) (β c) = uUp β c := by
            rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch_c), unitDir_swap, neg_neg]
          rw [show -⟪unitDir (β k) (β c), τ c⟫ = ⟪uUp β c, τ c⟫ by
            rw [← inner_neg_left, hu_up]]
          have hu_plus : unitDir (β k) (β c) = uPlus leaves β k false := by
            simp [uPlus, uLeft_def, hchL]
          rw [hu_plus]; linarith [hdot_on]
        exact ⟨hL, hR⟩
      · have hL : ∑ e ∈ leftLeafPath k, edgeGrad leaves β e τ =
            ⟪uMinus leaves β k true, τ k⟫ := by
          rw [leftLeafPath_def, Finset.sum_insert
            (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self k false)]
          have htL : ∑ e ∈ leftLeafPathEdges (leftChild k), edgeGrad leaves β e τ = 0 := by
            simpa [child_false, τ] using ht_off
          rw [htL, add_zero, edgeGrad_apply, dFullPos_apply]
          dsimp only
          rw [child_false]
          cases hch : leftChild k with
          | inr _ => simp [uMinus, uLeft_def, hch]
          | inl j =>
            have hj0 : τ j = 0 := by simpa [child_false, hch, τ] using hc_off
            simp [hj0, uMinus, uLeft_def, hch]
        have hR : ∑ e ∈ rightLeafPath k, edgeGrad leaves β e τ =
            ⟪uMinus leaves β k true, τ k⟫ := by
          rw [rightLeafPath_def, Finset.sum_insert
            (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self k true)]
          have hchR : rightChild k = Sum.inl c := by simpa [child_true] using hch_c
          rw [hchR, leftLeafPathEdges_inl_eq_leftLeafPath c, hsum_c,
            edgeGrad_apply, dFullPos_apply]
          dsimp only
          rw [child_true, hchR, fullPos_inl]
          dsimp only
          rw [inner_sub_right, sub_eq_add_neg (⟪unitDir (β k) (β c), τ k⟫)]
          have hu_up : -unitDir (β k) (β c) = uUp β c := by
            rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch_c), unitDir_swap, neg_neg]
          rw [show -⟪unitDir (β k) (β c), τ c⟫ = ⟪uUp β c, τ c⟫ by
            rw [← inner_neg_left, hu_up]]
          have hu_plus : unitDir (β k) (β c) = uPlus leaves β k true := by
            simp [uPlus, uRight_def, hchR]
          rw [hu_plus]; linarith [hdot_on]
        exact ⟨hL, hR⟩

/-- Any upward root-path vector `rootPathTangent leaves β i w₀ dir` built from `w₀ ∈ T_{v_i} H_i`
and admissible directions `dir` lies in `tangentSpace leaves β`. -/
theorem rootPathTangent_mem_tangentSpace
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {i : InnerVertex t} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hdir : ∀ k b c, rootPathStep k i = some (b, c) →
      ⟪uMinus leaves β k b - uPlus leaves β k b, dir k⟫ ≠ 0) :
    rootPathTangent leaves β i w₀ dir ∈ tangentSpace leaves β := by
  rw [mem_tangentSpace_iff_components hpos]
  intro m
  rw [fderiv_constraintComponent_apply_paths hpos m]
  let τ := rootPathTangent leaves β i w₀ dir
  by_cases hanc : m = i ∨ (rootPathStep m i).isSome
  · have haux := leafPaths_rootPathTangent_aux hw₀ dir hdir (Fintype.card (InnerVertex t)) m
      (by omega)
    rcases hanc with rfl | hsome
    · obtain ⟨hL, hR⟩ := haux.1 rfl
      rw [hL, hR, sub_self]
    · rcases Option.isSome_iff_exists.1 hsome with ⟨⟨b, c⟩, hst⟩
      obtain ⟨hL, hR⟩ := haux.2 b c hst
      rw [hL, hR, sub_self]
  · have hsum_off : ∀ b' : Bool,
        ∑ e ∈ insert (m, b') (leftLeafPathEdges (child m b')), edgeGrad leaves β e τ = 0 := by
      intro b'
      rw [Finset.sum_insert (not_mem_leftLeafPathEdges_self m b')]
      have hm0 := rootPathTangent_eq_zero_of_not_anc leaves β w₀ dir hanc
      have htail : ∑ e ∈ leftLeafPathEdges (child m b'), edgeGrad leaves β e τ = 0 ∧
          (match child m b' with | Sum.inl j => τ j | Sum.inr _ => 0) = 0 := by
        cases hch : child m b' with
        | inr _ => simp
        | inl j =>
          have hj : ¬ (j = i ∨ (rootPathStep j i).isSome) := fun hj' ↦ hanc <| Or.inr <| by
            rw [Option.isSome_iff_exists]
            exact ⟨(b', j), (rootPathStep_eq_some_iff m i b' j).2 ⟨hch, hj'⟩⟩
          exact ⟨edgeGrad_rootPathTangent_of_not_anc w₀ dir hj,
            rootPathTangent_eq_zero_of_not_anc leaves β w₀ dir hj⟩
      rw [htail.1, add_zero, edgeGrad_apply, dFullPos_apply]
      dsimp only [τ] at *
      cases hch : child m b' with
      | inr _ => simp [hm0]
      | inl j =>
        have hj0 : rootPathTangent leaves β i w₀ dir j = 0 := by simpa [hch] using htail.2
        simp [hm0, hj0]
    rw [leftLeafPath_def, rightLeafPath_def, ← child_false, ← child_true]
    change (∑ e ∈ insert (m, false) (leftLeafPathEdges (child m false)), edgeGrad leaves β e τ) -
      ∑ e ∈ insert (m, true) (leftLeafPathEdges (child m true)), edgeGrad leaves β e τ = 0
    rw [hsum_off false, hsum_off true, sub_self]

/-- Derivative of vertex height `h_k(β)` along `rootPathTangent` at any strict ancestor `k` of `i`
equals `⟪uMinus leaves β k b, rootPathTangent leaves β i w₀ dir k⟫`. -/
theorem fderiv_vertexHeight_rootPathTangent
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {i k c : InnerVertex t} {b : Bool} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n))
    (hdir : ∀ k' b' c', rootPathStep k' i = some (b', c') →
      ⟪uMinus leaves β k' b' - uPlus leaves β k' b', dir k'⟫ ≠ 0)
    (hstep : rootPathStep k i = some (b, c)) :
    fderiv ℝ (fun β' ↦ vertexHeight leaves β' (Sum.inl k)) β
        (rootPathTangent leaves β i w₀ dir) =
      ⟪uMinus leaves β k b, rootPathTangent leaves β i w₀ dir k⟫ := by
  have heq : (fun β' ↦ vertexHeight leaves β' (Sum.inl k)) =
      ∑ e ∈ leftLeafPath k, (fun β' ↦ edgeLen leaves β' e) := by
    funext β'
    simp [vertexHeight_def, leftLeafPathEdges_inl_eq_leftLeafPath]
  rw [heq]
  have hf : HasFDerivAt (∑ e ∈ leftLeafPath k, fun β' ↦ edgeLen leaves β' e)
      (∑ e ∈ leftLeafPath k, edgeGrad leaves β e) β :=
    HasFDerivAt.sum fun e _ ↦ hasFDerivAt_edgeLen (hpos e)
  rw [hf.fderiv, FunLike.coe_sum, Finset.sum_apply]
  exact ((leafPaths_rootPathTangent_aux hw₀ dir hdir (Fintype.card (InnerVertex t)) k
    (by omega)).2 b c hstep).1

/-- Family `𝒯(w₀)` of tangent vectors constructed from `w₀ ∈ T_{v_i} H_i` by choosing an
admissible unit vector `α_k` (`‖α_k‖ = 1` and `⟪u_k^- - u_k^+, α_k⟫ ≠ 0`) at each strict
ancestor `k` of `i` and solving the upward root-path speed recursion. -/
def admissibleTangents (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n)) :
    Set (ConfigSpace t n) :=
  {τ | ∃ dir : InnerVertex t → EuclideanSpace ℝ (Fin n),
    (∀ k b c, rootPathStep k i = some (b, c) →
      ‖dir k‖ = 1 ∧ ⟪uMinus leaves β k b - uPlus leaves β k b, dir k⟫ ≠ 0) ∧
    τ = rootPathTangent leaves β i w₀ dir}

/-- Height-preserving orthogonal projection direction `hpDir`: when `u_k^+ ≠ -u_k^-`, projects
`u_k^+` orthogonally onto `(u_k^-)ᗮ`; otherwise defaults to `u_k^- - u_k^+`. -/
noncomputable def hpDir (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i k : InnerVertex t) : EuclideanSpace ℝ (Fin n) :=
  match rootPathStep k i with
  | none => 0
  | some (b, _) =>
    let uP := uPlus leaves β k b
    let uM := uMinus leaves β k b
    if uP = -uM then uM - uP else uP - ⟪uP, uM⟫ • uM

/-- Unit-normalized height-preserving direction `α_k = hpDir / ‖hpDir‖`. -/
noncomputable def hpUnitDir (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i k : InnerVertex t) : EuclideanSpace ℝ (Fin n) :=
  unitDir (hpDir leaves β i k) 0

private lemma uPlus_norm_eq_one {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (k : InnerVertex t) (b : Bool) : ‖uPlus leaves β k b‖ = 1 := by
  cases b <;> simp [uPlus, norm_uLeft (hpos _), norm_uRight (hpos _)]

private lemma uMinus_norm_eq_one {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (k : InnerVertex t) (b : Bool) : ‖uMinus leaves β k b‖ = 1 := by
  cases b <;> simp [uMinus, norm_uRight (hpos _), norm_uLeft (hpos _)]

private lemma uPlus_ne_uMinus_of_isRegular {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hreg : IsRegular leaves β) (k : InnerVertex t) (b : Bool) :
    uPlus leaves β k b ≠ uMinus leaves β k b := by
  have hne := ((isRegular_iff leaves β).1 hreg).2.2 k
  cases b
  · exact hne
  · exact hne.symm

/-- Admissibility of `hpDir`: at any regular point, `⟪u_k^- - u_k^+, hpDir k⟫ ≠ 0`. -/
theorem inner_uMinus_sub_uPlus_hpDir_ne_zero {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hreg : IsRegular leaves β) (i k : InnerVertex t) {b : Bool}
    {c : InnerVertex t} (hstep : rootPathStep k i = some (b, c)) :
    ⟪uMinus leaves β k b - uPlus leaves β k b, hpDir leaves β i k⟫ ≠ 0 := by
  obtain ⟨_, hpos, _⟩ := (isRegular_iff leaves β).1 hreg
  have hne_reg := uPlus_ne_uMinus_of_isRegular hreg k b
  simp only [hpDir, hstep]
  split_ifs with heq
  · rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne_reg.symm))
  · have hP := uPlus_norm_eq_one hpos k b
    have hM := uMinus_norm_eq_one hpos k b
    have hdir_ne : uPlus leaves β k b - ⟪uPlus leaves β k b, uMinus leaves β k b⟫ •
        uMinus leaves β k b ≠ 0 := by
      intro h0
      have hPe : uPlus leaves β k b =
          ⟪uPlus leaves β k b, uMinus leaves β k b⟫ • uMinus leaves β k b := sub_eq_zero.1 h0
      have hnorm := (congrArg norm hPe).symm
      rw [hP, norm_smul, hM, mul_one, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hnorm
      rcases hnorm with hc | hc
      · exact hne_reg (by rw [hPe, hc, one_smul])
      · exact heq (by rw [hPe, hc, neg_one_smul])
    have horth : ⟪uMinus leaves β k b,
        uPlus leaves β k b - ⟪uPlus leaves β k b, uMinus leaves β k b⟫ •
          uMinus leaves β k b⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hM,
        real_inner_comm (uMinus leaves β k b)]
      ring
    have horth' : ⟪uPlus leaves β k b - ⟪uPlus leaves β k b, uMinus leaves β k b⟫ •
        uMinus leaves β k b, uMinus leaves β k b⟫ = 0 := by
      rw [real_inner_comm, horth]
    have hnorm_sq : ⟪uPlus leaves β k b,
        uPlus leaves β k b - ⟪uPlus leaves β k b, uMinus leaves β k b⟫ •
          uMinus leaves β k b⟫ =
        ‖uPlus leaves β k b - ⟪uPlus leaves β k b, uMinus leaves β k b⟫ •
          uMinus leaves β k b‖ ^ 2 := by
      conv_rhs =>
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_smul_right, horth',
          mul_zero, sub_zero]
      rw [real_inner_comm]
    rw [inner_sub_left, horth, zero_sub, hnorm_sq, neg_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hdir_ne)

private lemma rootPathTangent_scale_dir (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (w₀ : EuclideanSpace ℝ (Fin n))
    (dir : InnerVertex t → EuclideanSpace ℝ (Fin n)) (s : InnerVertex t → ℝ)
    (hs : ∀ k b c, rootPathStep k i = some (b, c) → s k ≠ 0) :
    rootPathTangent leaves β i w₀ (fun k ↦ s k • dir k) =
      rootPathTangent leaves β i w₀ dir := by
  have haux : ∀ d (k : InnerVertex t), Fintype.card (InnerVertex t) - innerDepth k ≤ d →
      rootPathTangentAux leaves β i w₀ (fun m ↦ s m • dir m) d k =
        rootPathTangentAux leaves β i w₀ dir d k := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro k hle
      simp only [rootPathTangentAux]
      split_ifs with hki
      · rfl
      · cases hstep : rootPathStep k i with
        | none => rfl
        | some bc =>
          rcases bc with ⟨b, c⟩
          have hlt_c := innerDepth_child_of_rootPathStep hstep
          have hsk := hs k b c hstep
          simp only
          rw [ih c (by omega), real_inner_smul_right, smul_smul, div_mul_eq_div_div_swap,
            div_mul_cancel₀ _ hsk]
  ext k m
  unfold rootPathTangent
  rw [haux (Fintype.card (InnerVertex t) + 1) k (by omega)]

/-- Height-preserving root-path direction: at a regular point `β`, for any inner vertex `i` and
any `w₀ ∈ T_{v_i} H_i`, the height-preserving tangent vector
`τ = rootPathTangent leaves β i w₀ (hpDir ...)` lies in both `admissibleTangents leaves β i w₀`
(`𝒯(w_i)` with unit vectors `α_k`) and `tangentSpace leaves β`, and satisfies `∇_τ h_k(β) = 0` at
every strict ancestor `k` of `i` for which `u_k^+ ≠ -u_k^-`. -/
theorem lemHP {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) {i : InnerVertex t} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0) :
    let τ := rootPathTangent leaves β i w₀ (hpDir leaves β i)
    τ ∈ admissibleTangents leaves β i w₀ ∧
      τ ∈ tangentSpace leaves β ∧ τ i = w₀ ∧
      ∀ k b c, rootPathStep k i = some (b, c) →
        uPlus leaves β k b ≠ -uMinus leaves β k b →
        fderiv ℝ (fun β' ↦ vertexHeight leaves β' (Sum.inl k)) β τ = 0 := by
  have hpos := ((isRegular_iff leaves β).1 hreg).2.1
  have hdir : ∀ k b c, rootPathStep k i = some (b, c) →
      ⟪uMinus leaves β k b - uPlus leaves β k b, hpDir leaves β i k⟫ ≠ 0 :=
    fun k _ _ hst ↦ inner_uMinus_sub_uPlus_hpDir_ne_zero hreg i k hst
  have hhp_ne : ∀ k b c, rootPathStep k i = some (b, c) → hpDir leaves β i k ≠ 0 := by
    intro k b c hst h0
    exact hdir k b c hst (by rw [h0, inner_zero_right])
  have hadm : rootPathTangent leaves β i w₀ (hpDir leaves β i) ∈
      admissibleTangents leaves β i w₀ := by
    refine ⟨hpUnitDir leaves β i, fun k b c hst ↦ ?_, ?_⟩
    · have hne0 := hhp_ne k b c hst
      refine ⟨norm_unitDir hne0, ?_⟩
      rw [hpUnitDir, unitDir_def, sub_zero, real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne0)) (hdir k b c hst)
    · have heq := rootPathTangent_scale_dir leaves β i w₀ (hpDir leaves β i)
        (fun k ↦ ‖hpDir leaves β i k‖⁻¹)
        (fun k b c hst ↦ inv_ne_zero (norm_ne_zero_iff.2 (hhp_ne k b c hst)))
      have hfn : hpUnitDir leaves β i = fun k ↦ ‖hpDir leaves β i k‖⁻¹ • hpDir leaves β i k :=
        funext fun k ↦ by simp [hpUnitDir, unitDir_def]
      rw [hfn, heq]
  refine ⟨hadm, rootPathTangent_mem_tangentSpace hpos hw₀ _ hdir, rootPathTangent_self _ _ _ _ _,
    fun k b c hst hne ↦ ?_⟩
  rw [fderiv_vertexHeight_rootPathTangent hpos hw₀ _ hdir hst]
  have hτk := rootPathTangent_of_step leaves β w₀ (hpDir leaves β i) hst
  change ⟪uMinus leaves β k b, rootPathTangent leaves β i w₀ (hpDir leaves β i) k⟫ = 0
  rw [hτk, real_inner_smul_right]
  have horth : ⟪uMinus leaves β k b, hpDir leaves β i k⟫ = 0 := by
    simp only [hpDir, hst, hne, ↓reduceIte]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      uMinus_norm_eq_one hpos k b, real_inner_comm (uMinus leaves β k b)]
    ring
  rw [horth, mul_zero]

end RootPathAndLemHP

end Papers.arxiv_2408_11385
