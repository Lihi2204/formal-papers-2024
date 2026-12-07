module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2401_14076.AccessTree
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Probability.PMF.Uniform

/-!
# Pre-Order Access Tree Codec and Polynomial-Time Secret Sharing

Provides a flat pre-order word representation `List TreeOp` (`TreeOp = Bool × ℕ × ℕ`) for
`AccessTree ℕ`, exact round-trip equivalence with `AccessTree.IsWellFormed`,
`AccessTree.HasDistinctLeaves`, `AccessTree.evalSat`, and `shareMap`, together with uniform
`ComputableInPolyTime` certificates for validation, satisfaction checking, and top-down sharing.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- Pre-order instruction for an access tree: `(false, attr, 0)` for `.leaf attr`, and
`(true, threshold, arity)` for `.node threshold children` with `arity = children.length`. -/
abbrev TreeOp : Type := Bool × ℕ × ℕ

/-- Framing encoding for a single pre-order access-tree instruction using unary fields. -/
abbrev encTreeOp : TreeOp ↪ List Bool :=
  encPair encBool (encPair encUnary encUnary)

/-- Bit-length of `encTreeOp op`. -/
theorem length_encTreeOp (op : TreeOp) :
    (encTreeOp op).length = 4 + 2 * op.2.1 + op.2.2 := by
  simp only [encTreeOp, length_encPair, encBool_apply, List.length_singleton,
    encUnary_apply, List.length_replicate]
  omega

/-- Serialize an `AccessTree ℕ` into its flat pre-order instruction list. -/
@[expose] def preOrderOfTree : AccessTree ℕ → List TreeOp
  | .leaf a => [(false, a, 0)]
  | .node k cs => (true, k, cs.length) :: cs.flatMap preOrderOfTree

/-- Equation lemma for `preOrderOfTree` at a leaf. -/
theorem preOrderOfTree_leaf (a : ℕ) :
    preOrderOfTree (.leaf a) = [(false, a, 0)] := by
  rw [preOrderOfTree]

/-- Equation lemma for `preOrderOfTree` at a node. -/
theorem preOrderOfTree_node (k : ℕ) (cs : List (AccessTree ℕ)) :
    preOrderOfTree (.node k cs) = (true, k, cs.length) :: cs.flatMap preOrderOfTree := by
  rw [preOrderOfTree]

private theorem length_preOrderOfTree_pos (T : AccessTree ℕ) :
    0 < (preOrderOfTree T).length := by
  cases T <;> simp [preOrderOfTree]

private theorem preOrderOfTree_append_inj :
    ∀ (T₁ T₂ : AccessTree ℕ) (s₁ s₂ : List TreeOp),
      preOrderOfTree T₁ ++ s₁ = preOrderOfTree T₂ ++ s₂ → T₁ = T₂ ∧ s₁ = s₂ := by
  intro T₁
  induction T₁ using AccessTree.recOn' with
  | leaf a₁ =>
    intro T₂ s₁ s₂ h
    cases T₂ with
    | leaf a₂ =>
      simp only [preOrderOfTree, List.singleton_append, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true] at h
      exact ⟨congrArg AccessTree.leaf h.1, h.2⟩
    | node k₂ cs₂ =>
      simp [preOrderOfTree] at h
  | node k₁ cs₁ ih₁ =>
    intro T₂ s₁ s₂ h
    cases T₂ with
    | leaf a₂ =>
      simp [preOrderOfTree] at h
    | node k₂ cs₂ =>
      simp only [preOrderOfTree, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        true_and] at h
      rcases h with ⟨⟨hk, hlen⟩, hflat⟩
      have hlist :
          ∀ (l₁ l₂ : List (AccessTree ℕ)) (r₁ r₂ : List TreeOp),
            (∀ c ∈ l₁, ∀ T₂ s₁ s₂,
              preOrderOfTree c ++ s₁ = preOrderOfTree T₂ ++ s₂ → c = T₂ ∧ s₁ = s₂) →
            l₁.length = l₂.length →
            l₁.flatMap preOrderOfTree ++ r₁ = l₂.flatMap preOrderOfTree ++ r₂ →
            l₁ = l₂ ∧ r₁ = r₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ r₁ r₂ _ hlen' hf
          cases l₂ with
          | nil => exact ⟨rfl, by simpa using hf⟩
          | cons _ _ => simp at hlen'
        | cons c₁ rest₁ ihr =>
          intro l₂ r₁ r₂ hc hlen' hf
          cases l₂ with
          | nil => simp at hlen'
          | cons c₂ rest₂ =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen'
            simp only [List.flatMap_cons, List.append_assoc] at hf
            obtain ⟨hc_eq, htail⟩ := hc c₁ List.mem_cons_self c₂ _ _ hf
            obtain ⟨hr_eq, hs_eq⟩ := ihr rest₂ r₁ r₂
              (fun c hm => hc c (List.mem_cons_of_mem _ hm)) hlen' htail
            exact ⟨congrArg₂ List.cons hc_eq hr_eq, hs_eq⟩
      obtain ⟨hcs, hs⟩ := hlist cs₁ cs₂ s₁ s₂ ih₁ hlen hflat
      subst hk; subst hcs
      exact ⟨rfl, hs⟩

/-- `preOrderOfTree` is injective. -/
theorem preOrderOfTree_injective : Function.Injective preOrderOfTree := by
  intro T₁ T₂ h
  have := preOrderOfTree_append_inj T₁ T₂ [] [] (by simpa using h)
  exact this.1

/-- One stack-counter step validating a pre-order tree instruction list. -/
@[expose] def preOrderValidStep (st : Bool × ℕ) (op : TreeOp) : Bool × ℕ :=
  if !st.1 || st.2 == 0 then (false, 0)
  else if op.1 then (true, st.2 - 1 + op.2.2)
  else if op.2.2 == 0 then (true, st.2 - 1)
  else (false, 0)

/-- Equation lemma for `preOrderValidStep`. -/
theorem preOrderValidStep_eq (st : Bool × ℕ) (op : TreeOp) :
    preOrderValidStep st op =
      if !st.1 || st.2 == 0 then (false, 0)
      else if op.1 then (true, st.2 - 1 + op.2.2)
      else if op.2.2 == 0 then (true, st.2 - 1)
      else (false, 0) := rfl

/-- Check whether `ops : List TreeOp` is the exact pre-order encoding of some `AccessTree ℕ`. -/
@[expose] def isValidPreOrder (ops : List TreeOp) : Bool :=
  let fin := ops.foldl preOrderValidStep (true, 1)
  fin.1 && fin.2 == 0

private lemma foldl_preOrderValidStep_false (ops : List TreeOp) (m : ℕ) :
    ops.foldl preOrderValidStep (false, m) = (false, 0) ∨
      ops = [] ∧ ops.foldl preOrderValidStep (false, m) = (false, m) := by
  cases ops with
  | nil => right; simp
  | cons op rest =>
    left
    simp only [List.foldl_cons, preOrderValidStep, Bool.not_false, Bool.true_or, ite_true]
    induction rest generalizing op with
    | nil => rfl
    | cons op' rs ih =>
      simp only [List.foldl_cons, preOrderValidStep, Bool.not_false, Bool.true_or, ite_true]
      exact ih op'

private lemma foldl_preOrderValidStep_zero (op : TreeOp) (rest : List TreeOp) :
    ((op :: rest).foldl preOrderValidStep (true, 0)).1 = false := by
  simp only [List.foldl_cons, preOrderValidStep, Bool.not_true, Bool.false_or, beq_self_eq_true,
    ite_true]
  rcases foldl_preOrderValidStep_false rest 0 with h | ⟨_, h⟩ <;> simp [h]

private lemma foldl_preOrderValidStep_tree (T : AccessTree ℕ) (p : ℕ) :
    (preOrderOfTree T).foldl preOrderValidStep (true, p + 1) = (true, p) := by
  induction T using AccessTree.recOn' generalizing p with
  | leaf a =>
    simp [preOrderOfTree, preOrderValidStep]
  | node k cs ih =>
    have hp0 : (p + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero p)
    simp only [preOrderOfTree, List.foldl_cons, preOrderValidStep, Bool.not_true, Bool.false_or,
      hp0, Bool.false_eq_true, ite_true, ite_false, Nat.add_sub_cancel]
    have hlist : ∀ (l : List (AccessTree ℕ)) (q : ℕ),
        (∀ c ∈ l, ∀ r, (preOrderOfTree c).foldl preOrderValidStep (true, r + 1) = (true, r)) →
        (l.flatMap preOrderOfTree).foldl preOrderValidStep (true, q + l.length) = (true, q) := by
      intro l
      induction l with
      | nil => intro q _; simp
      | cons c rest ihr =>
        intro q hc
        simp only [List.flatMap_cons, List.foldl_append, List.length_cons]
        have hstep : (preOrderOfTree c).foldl preOrderValidStep (true, q + (rest.length + 1)) =
            (true, q + rest.length) := by
          rw [show q + (rest.length + 1) = (q + rest.length) + 1 by omega]
          exact hc c List.mem_cons_self (q + rest.length)
        rw [hstep]
        exact ihr q (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    exact hlist cs p ih

private lemma isValidPreOrder_sound_aux :
    ∀ (k : ℕ) (ops : List TreeOp) (m : ℕ), ops.length ≤ k →
      ops.foldl preOrderValidStep (true, m) = (true, 0) →
      ∃ ts : List (AccessTree ℕ), ts.length = m ∧ ops = ts.flatMap preOrderOfTree := by
  intro k
  induction k with
  | zero =>
    intro ops m hk hfold
    have hnil : ops = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    subst hnil
    simp only [List.foldl_nil, Prod.mk.injEq, true_and] at hfold
    subst hfold
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro ops m hk hfold
    cases ops with
    | nil =>
      simp only [List.foldl_nil, Prod.mk.injEq, true_and] at hfold
      subst hfold
      exact ⟨[], rfl, rfl⟩
    | cons op rest =>
      cases m with
      | zero =>
        have hf := foldl_preOrderValidStep_zero op rest
        rw [hfold] at hf
        cases hf
      | succ m' =>
        have hm0 : (m' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m')
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
        simp only [List.foldl_cons, preOrderValidStep, Bool.not_true, Bool.false_or, hm0,
          Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hfold
        rcases op with ⟨isNode, val, arity⟩
        cases isNode with
        | false =>
          dsimp only [Bool.false_eq_true, ite_false] at hfold
          by_cases ha0 : arity = 0
          · subst ha0
            simp only [beq_self_eq_true, ite_true] at hfold
            obtain ⟨ts, hlen, hflat⟩ := ih rest m' hk hfold
            exact ⟨.leaf val :: ts, by simp [hlen], by simp [preOrderOfTree, hflat]⟩
          · have hbe : (arity == 0) = false := beq_false_of_ne ha0
            simp only [hbe, Bool.false_eq_true, ite_false] at hfold
            rcases foldl_preOrderValidStep_false rest 0 with h | ⟨_, h⟩ <;> rw [h] at hfold <;>
              cases hfold
        | true =>
          dsimp only [ite_true] at hfold
          obtain ⟨allTs, hlen, hflat⟩ := ih rest (m' + arity) hk hfold
          refine ⟨.node val (allTs.take arity) :: allTs.drop arity, ?_, ?_⟩
          · simp [List.length_drop, hlen]
          · have htake_len : (allTs.take arity).length = arity := by
              rw [List.length_take]; omega
            simp only [List.flatMap_cons, preOrderOfTree, List.cons_append, List.cons.injEq,
              true_and, htake_len]
            rw [← List.flatMap_append, List.take_append_drop, hflat]

/-- Characterization of `isValidPreOrder`: `ops` is valid iff it encodes some `AccessTree ℕ`. -/
theorem isValidPreOrder_eq_true_iff (ops : List TreeOp) :
    isValidPreOrder ops = true ↔ ∃ T : AccessTree ℕ, ops = preOrderOfTree T := by
  constructor
  · intro h
    simp only [isValidPreOrder, Bool.and_eq_true, beq_iff_eq] at h
    have hst : ops.foldl preOrderValidStep (true, 1) = (true, 0) :=
      Prod.ext h.1 h.2
    obtain ⟨ts, hlen, hflat⟩ := isValidPreOrder_sound_aux ops.length ops 1 le_rfl hst
    cases ts with
    | nil => simp at hlen
    | cons T rest =>
      cases rest with
      | nil => exact ⟨T, by simpa using hflat⟩
      | cons _ _ => simp at hlen
  · rintro ⟨T, rfl⟩
    simp [isValidPreOrder, foldl_preOrderValidStep_tree T 0]

/-- Well-formedness and attribute range `< U` check directly on pre-order instructions. -/
@[expose] def isWellFormedPreOrder (q U : ℕ) (ops : List TreeOp) : Bool :=
  isValidPreOrder ops &&
    ops.all fun op =>
      if op.1 then decide (1 ≤ op.2.1 ∧ op.2.1 ≤ op.2.2 ∧ op.2.2 < q)
      else decide (op.2.1 < U)

/-- A well-formed pre-order instruction list is a valid pre-order encoding. -/
theorem isValidPreOrder_of_isWellFormedPreOrder {q U : ℕ} {ops : List TreeOp}
    (hw : isWellFormedPreOrder q U ops = true) : isValidPreOrder ops = true := by
  simp only [isWellFormedPreOrder, Bool.and_eq_true] at hw
  exact hw.1

/-- Collect leaf attribute labels from pre-order instructions. -/
@[expose] def preOrderLeaves (ops : List TreeOp) : List ℕ :=
  ops.flatMap fun op => if op.1 then [] else [op.2.1]

/-- Equation lemma for `preOrderLeaves`. -/
theorem preOrderLeaves_eq (ops : List TreeOp) :
    preOrderLeaves ops = ops.flatMap fun op => if op.1 then [] else [op.2.1] := rfl

/-- Distinct-leaves predicate on pre-order instructions. -/
@[expose] def hasDistinctLeavesPreOrder (ops : List TreeOp) : Bool :=
  let leaves := preOrderLeaves ops
  leaves.all fun a => leaves.count a == 1

theorem preOrderLeaves_preOrderOfTree (T : AccessTree ℕ) :
    preOrderLeaves (preOrderOfTree T) = T.leafList := by
  induction T using AccessTree.recOn' with
  | leaf a => simp [preOrderLeaves, preOrderOfTree, AccessTree.leafList_leaf]
  | node k cs ih =>
    simp only [preOrderLeaves, preOrderOfTree, List.flatMap_cons, ite_true, List.nil_append,
      AccessTree.leafList_node]
    have hsub : ∀ l : List (AccessTree ℕ),
        (∀ c ∈ l, (preOrderOfTree c).flatMap (fun op => if op.1 then [] else [op.2.1]) =
          c.leafList) →
        (l.flatMap preOrderOfTree).flatMap (fun op => if op.1 then [] else [op.2.1]) =
          l.flatMap AccessTree.leafList := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ihr =>
        simp only [List.flatMap_cons, List.flatMap_append]
        rw [hl c List.mem_cons_self, ihr fun d hd => hl d (List.mem_cons_of_mem _ hd)]
    exact hsub cs ih

/-- Convert `AccessTree ℕ` into `AccessTree (Fin U)`, defaulting out-of-range leaves to `0`. -/
def toFinTree (U : ℕ) (hU : 0 < U) : AccessTree ℕ → AccessTree (Fin U)
  | .leaf a => .leaf (if h : a < U then ⟨a, h⟩ else ⟨0, hU⟩)
  | .node k cs => .node k (cs.map (toFinTree U hU))

@[simp]
theorem toFinTree_leaf (U : ℕ) (hU : 0 < U) (a : ℕ) :
    toFinTree U hU (.leaf a) = .leaf (if h : a < U then ⟨a, h⟩ else ⟨0, hU⟩) := by
  rw [toFinTree]

@[simp]
theorem toFinTree_node (U : ℕ) (hU : 0 < U) (k : ℕ) (cs : List (AccessTree ℕ)) :
    toFinTree U hU (.node k cs) = .node k (cs.map (toFinTree U hU)) := by
  rw [toFinTree]

theorem isWellFormed_toFinTree (q U : ℕ) (hU : 0 < U) (T : AccessTree ℕ) :
    (toFinTree U hU T).IsWellFormed q ↔ T.IsWellFormed q := by
  induction T using AccessTree.recOn' with
  | leaf a => simp
  | node k cs ih =>
    simp only [toFinTree_node, AccessTree.isWellFormed_node, List.length_map]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h i
      have hget : (cs.map (toFinTree U hU)).get ⟨i.val, by simp⟩ =
          toFinTree U hU (cs.get i) := by simp
      have hi := h ⟨i.val, by simp⟩
      rw [hget] at hi
      exact (ih (cs.get i) (List.get_mem _ _)).mp hi
    · intro h i
      have hi : i.val < cs.length := by simpa using i.isLt
      have hget : (cs.map (toFinTree U hU)).get i = toFinTree U hU (cs.get ⟨i.val, hi⟩) := by
        simp
      rw [hget]
      exact (ih (cs.get ⟨i.val, hi⟩) (List.get_mem _ _)).mpr (h ⟨i.val, hi⟩)

theorem leafList_toFinTree {U : ℕ} (hU : 0 < U) (T : AccessTree ℕ)
    (hlt : ∀ a ∈ T.leafList, a < U) :
    (toFinTree U hU T).leafList.map Fin.val = T.leafList := by
  induction T using AccessTree.recOn' with
  | leaf a =>
    have ha : a < U := hlt a (by simp)
    simp [AccessTree.leafList_leaf, ha]
  | node k cs ih =>
    simp only [toFinTree_node, AccessTree.leafList_node, List.flatMap_map, List.map_flatMap]
    have hlist : ∀ l : List (AccessTree ℕ),
        (∀ c ∈ l, (∀ a ∈ c.leafList, a < U) →
          (toFinTree U hU c).leafList.map Fin.val = c.leafList) →
        (∀ c ∈ l, ∀ a ∈ c.leafList, a < U) →
        l.flatMap (fun c => (toFinTree U hU c).leafList.map Fin.val) =
          l.flatMap AccessTree.leafList := by
      intro l hl hall
      induction l with
      | nil => simp
      | cons c rest ihr =>
        simp only [List.flatMap_cons]
        rw [hl c List.mem_cons_self (hall c List.mem_cons_self),
          ihr (fun d hd => hl d (List.mem_cons_of_mem _ hd))
            (fun d hd => hall d (List.mem_cons_of_mem _ hd))]
    refine hlist cs ih fun c hc a ha => hlt a ?_
    rw [AccessTree.leafList_node]
    exact List.mem_flatMap.mpr ⟨c, hc, ha⟩

theorem isWellFormedPreOrder_iff (q U : ℕ) (_hU : 0 < U) (T : AccessTree ℕ) :
    isWellFormedPreOrder q U (preOrderOfTree T) = true ↔
      T.IsWellFormed q ∧ ∀ a ∈ T.leafList, a < U := by
  have hval : isValidPreOrder (preOrderOfTree T) = true :=
    (isValidPreOrder_eq_true_iff _).mpr ⟨T, rfl⟩
  simp only [isWellFormedPreOrder, hval, Bool.true_and, List.all_eq_true]
  induction T using AccessTree.recOn' with
  | leaf a =>
    simp [preOrderOfTree, AccessTree.leafList_leaf]
  | node k cs ih =>
    simp only [preOrderOfTree, List.mem_cons, forall_eq_or_imp, ite_true, decide_eq_true_eq,
      AccessTree.isWellFormed_node, List.mem_flatMap, AccessTree.leafList_node]
    constructor
    · rintro ⟨⟨hk1, hk2, hq⟩, hrest⟩
      refine ⟨⟨hk1, hk2, hq, fun i => ?_⟩, fun a ⟨c, hc, ha⟩ => ?_⟩
      · have hci := (ih (cs.get i) (List.get_mem _ _)
          ((isValidPreOrder_eq_true_iff _).mpr ⟨_, rfl⟩)).mp
          (fun op hop => hrest op ⟨cs.get i, List.get_mem _ _, hop⟩)
        exact hci.1
      · have hc' := (ih c hc ((isValidPreOrder_eq_true_iff _).mpr ⟨_, rfl⟩)).mp
          (fun op hop => hrest op ⟨c, hc, hop⟩)
        exact hc'.2 a ha
    · rintro ⟨⟨hk1, hk2, hq, hwf⟩, hlt⟩
      refine ⟨⟨hk1, hk2, hq⟩, fun op ⟨c, hc, hop⟩ => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
      exact (ih (cs.get i) (List.get_mem _ _)
        ((isValidPreOrder_eq_true_iff _).mpr ⟨_, rfl⟩)).mpr
        ⟨hwf i, fun a ha => hlt a ⟨cs.get i, List.get_mem _ _, ha⟩⟩ _ hop

theorem hasDistinctLeavesPreOrder_iff (T : AccessTree ℕ) :
    hasDistinctLeavesPreOrder (preOrderOfTree T) = true ↔ T.HasDistinctLeaves := by
  simp only [hasDistinctLeavesPreOrder, preOrderLeaves_preOrderOfTree,
    AccessTree.hasDistinctLeaves_iff, List.all_eq_true, beq_iff_eq]
  generalize T.leafList = L
  constructor
  · intro h
    induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      refine List.Nodup.cons ?_ (ih fun y hy => ?_)
      · intro hxmem
        have hc := h x List.mem_cons_self
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr hxmem
        simp only [List.count_cons_self] at hc
        omega
      · have hc := h y (List.mem_cons_of_mem x hy)
        by_cases hxy : x == y
        · have heq : x = y := beq_iff_eq.mp hxy
          subst heq
          have hpos : 0 < xs.count x := List.count_pos_iff.mpr hy
          simp only [List.count_cons_self] at hc
          omega
        · have hne : x ≠ y := fun h0 => hxy (beq_iff_eq.mpr h0)
          have hbe : (x == y) = false := beq_false_of_ne hne
          simp only [List.count_cons, hbe, Bool.false_eq_true, ite_false, Nat.add_zero] at hc
          exact hc
  · intro hnodup a ha
    exact List.count_eq_one_of_mem hnodup ha

/-- Reverse-postorder stack step evaluating `F_T(queried)`. -/
@[expose] def evalSatPreOrderStep (queried : List ℕ) (st : List Bool) (op : TreeOp) : List Bool :=
  if op.1 then
    let k := op.2.1
    let arity := op.2.2
    let trues := (st.take arity).count true
    decide (k ≤ trues) :: st.drop arity
  else
    decide (op.2.1 ∈ queried) :: st

/-- Equation lemma for `evalSatPreOrderStep`. -/
theorem evalSatPreOrderStep_eq (queried : List ℕ) (st : List Bool) (op : TreeOp) :
    evalSatPreOrderStep queried st op =
      if op.1 then
        let k := op.2.1
        let arity := op.2.2
        let trues := (st.take arity).count true
        decide (k ≤ trues) :: st.drop arity
      else
        decide (op.2.1 ∈ queried) :: st := rfl

/-- Evaluate access tree satisfaction `F_T(queried)` directly on pre-order instructions. -/
@[expose] def evalSatPreOrder (ops : List TreeOp) (queried : List ℕ) : Bool :=
  (ops.reverse.foldl (evalSatPreOrderStep queried) []).headD false

private theorem evalSatPreOrder_foldl_eq (U : ℕ) (hU : 0 < U) (queried : List ℕ)
    (T : AccessTree ℕ) (hlt : ∀ a ∈ T.leafList, a < U) (st : List Bool) :
    (preOrderOfTree T).reverse.foldl (evalSatPreOrderStep queried) st =
      (toFinTree U hU T).evalSat ((queried.filter (· < U)).pmap (fun a h => ⟨a, h⟩)
        (fun _a ha => of_decide_eq_true (List.mem_filter.mp ha).2)).toFinset :: st := by
  set Qfin : Finset (Fin U) :=
    ((queried.filter (· < U)).pmap (fun a h => ⟨a, h⟩)
      (fun _a ha => of_decide_eq_true (List.mem_filter.mp ha).2)).toFinset
  have hmemQ : ∀ (a : ℕ) (haU : a < U), (⟨a, haU⟩ : Fin U) ∈ Qfin ↔ a ∈ queried := by
    intro a haU
    simp only [Qfin, List.mem_toFinset, List.mem_pmap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨b, ⟨hb, _⟩, heq⟩
      have : b = a := congrArg Fin.val heq
      rwa [← this]
    · intro ha
      exact ⟨a, ⟨ha, haU⟩, rfl⟩
  induction T using AccessTree.recOn' generalizing st with
  | leaf a =>
    have haU : a < U := hlt a (by simp)
    simp only [preOrderOfTree, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
      evalSatPreOrderStep, Bool.false_eq_true, ite_false, toFinTree, haU, dite_true,
      AccessTree.evalSat_leaf]
    have heq : decide (a ∈ queried) = decide ((⟨a, haU⟩ : Fin U) ∈ Qfin) := by
      simp [hmemQ a haU]
    rw [heq]
  | node k cs ih =>
    have hchildren : ∀ (l : List (AccessTree ℕ)) (s0 : List Bool),
        (∀ c ∈ l, ∀ s', (preOrderOfTree c).reverse.foldl (evalSatPreOrderStep queried) s' =
          (toFinTree U hU c).evalSat Qfin :: s') →
        (l.flatMap preOrderOfTree).reverse.foldl (evalSatPreOrderStep queried) s0 =
          l.map (fun c => (toFinTree U hU c).evalSat Qfin) ++ s0 := by
      intro l
      induction l with
      | nil => intro s0 _; simp
      | cons c rest ihr =>
        intro s0 hc
        simp only [List.flatMap_cons, List.reverse_append, List.foldl_append, List.map_cons,
          List.cons_append]
        rw [ihr s0 (fun d hd => hc d (List.mem_cons_of_mem _ hd))]
        exact hc c List.mem_cons_self _
    have hc_mem : ∀ c ∈ cs, ∀ s',
        (preOrderOfTree c).reverse.foldl (evalSatPreOrderStep queried) s' =
          (toFinTree U hU c).evalSat Qfin :: s' := by
      intro c hc s'
      refine ih c hc (fun a ha => hlt a ?_) s'
      rw [AccessTree.leafList_node]
      exact List.mem_flatMap.mpr ⟨c, hc, ha⟩
    simp only [preOrderOfTree, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [hchildren cs st hc_mem]
    simp only [evalSatPreOrderStep, ite_true, List.take_left' (by simp :
      (cs.map fun c => (toFinTree U hU c).evalSat Qfin).length = cs.length),
      List.drop_left' (by simp :
      (cs.map fun c => (toFinTree U hU c).evalSat Qfin).length = cs.length)]
    have hmap_eq : cs.map (fun c => (toFinTree U hU c).evalSat Qfin) =
        (cs.map (toFinTree U hU)).map (·.evalSat Qfin) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap_eq, toFinTree, AccessTree.evalSat_node_count]

theorem evalSatPreOrder_eq (U : ℕ) (hU : 0 < U) (queried : List ℕ) (T : AccessTree ℕ)
    (hlt : ∀ a ∈ T.leafList, a < U) :
    evalSatPreOrder (preOrderOfTree T) queried =
      (toFinTree U hU T).evalSat ((queried.filter (· < U)).pmap (fun a h => ⟨a, h⟩)
        (fun _a ha => of_decide_eq_true (List.mem_filter.mp ha).2)).toFinset := by
  simp [evalSatPreOrder, evalSatPreOrder_foldl_eq U hU queried T hlt []]

/-! ### Top-Down Pre-Order Polynomial Secret Sharing -/

/-- Zero polynomial of length `n` in residue-list form. -/
@[expose] def zerosList (n : ℕ) : List ℕ :=
  List.replicate n 0

/-- Scalar multiplication modulo `q` of a length-`n` residue list. -/
@[expose] def smulResidues (n q c : ℕ) (a : List ℕ) : List ℕ :=
  (List.range n).map fun i => (c * a.getD i 0) % q

/-- Padded addition modulo `q` of two length-`n` residue lists. -/
@[expose] def addResiduesPad (n q : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range n).map fun i => (a.getD i 0 + b.getD i 0) % q

/-- Evaluate `q_v(x) = r + ∑_{j=0}^{k-2} tail[j] * x^{j+1}` modulo `q` on length-`n` lists. -/
@[expose] def evalSharePolyList (n q : ℕ) (r : List ℕ) (tail : List (List ℕ)) (x : ℕ) :
    List ℕ :=
  if q = 0 then zerosList n
  else
    let powers := tail.zipIdx.map fun (tj, j) =>
      let xp := (x ^ (j + 1)) % q
      smulResidues n q xp tj
    (List.range n).map fun i =>
      (r.getD i 0 + (powers.map fun t => t.getD i 0).sum) % q

/-- Total number of `tail` randomness polynomials required by a pre-order tree. -/
@[expose] def tailCountPreOrder (ops : List TreeOp) : ℕ :=
  (ops.map fun op => if op.1 then op.2.1 - 1 else 0).sum

/-- One step of deterministic top-down pre-order secret sharing. -/
@[expose] def sharePreOrderStep (n q : ℕ)
    (st : List (List ℕ) × List (List ℕ) × List (ℕ × List ℕ)) (op : TreeOp) :
    List (List ℕ) × List (List ℕ) × List (ℕ × List ℕ) :=
  let s := st.1.headD (zerosList n)
  let restStack := st.1.tail
  if op.1 then
    let k := op.2.1
    let arity := op.2.2
    let tail := st.2.1.take (k - 1)
    let remTail := st.2.1.drop (k - 1)
    let childSecrets := (List.range arity).map fun i =>
      evalSharePolyList n q s tail (i + 1)
    (childSecrets ++ restStack, remTail, st.2.2)
  else
    (restStack, st.2.1, st.2.2 ++ [(op.2.1, s)])

/-- Deterministic top-down pre-order sharing consuming a pre-sampled tape of `tail` polynomials. -/
@[expose] def sharePreOrderDet (n q : ℕ) (r : List ℕ) (ops : List TreeOp)
    (allTail : List (List ℕ)) : List (ℕ × List ℕ) :=
  (ops.foldl (sharePreOrderStep n q) ([r], allTail, [])).2.2

/-- Equation lemma for `zerosList`. -/
theorem zerosList_eq (n : ℕ) : zerosList n = List.replicate n 0 := rfl

/-- Equation lemma for `smulResidues`. -/
theorem smulResidues_eq (n q c : ℕ) (a : List ℕ) :
    smulResidues n q c a = (List.range n).map fun i => (c * a.getD i 0) % q := rfl

/-- Equation lemma for `addResiduesPad`. -/
theorem addResiduesPad_eq (n q : ℕ) (a b : List ℕ) :
    addResiduesPad n q a b = (List.range n).map fun i => (a.getD i 0 + b.getD i 0) % q := rfl

/-- Length of `addResiduesPad n q a b` is `n`. -/
@[simp] theorem length_addResiduesPad (n q : ℕ) (a b : List ℕ) :
    (addResiduesPad n q a b).length = n := by
  simp [addResiduesPad]

/-- Every coefficient in `addResiduesPad n q a b` is strictly less than `q` when `0 < q`. -/
theorem mem_addResiduesPad_lt {n q : ℕ} (hq : 0 < q) (a b : List ℕ) :
    ∀ z ∈ addResiduesPad n q a b, z < q := by
  intro z hz
  rw [addResiduesPad_eq] at hz
  rcases List.mem_map.mp hz with ⟨_, _, rfl⟩
  exact Nat.mod_lt _ hq

/-- Equation lemma for `evalSharePolyList`. -/
theorem evalSharePolyList_eq (n q : ℕ) (r : List ℕ) (tail : List (List ℕ)) (x : ℕ) :
    evalSharePolyList n q r tail x =
      if q = 0 then zerosList n
      else
        let powers := tail.zipIdx.map fun (tj, j) =>
          let xp := (x ^ (j + 1)) % q
          smulResidues n q xp tj
        (List.range n).map fun i =>
          (r.getD i 0 + (powers.map fun t => t.getD i 0).sum) % q := rfl

/-- Equation lemma for `tailCountPreOrder`. -/
theorem tailCountPreOrder_eq (ops : List TreeOp) :
    tailCountPreOrder ops = (ops.map fun op => if op.1 then op.2.1 - 1 else 0).sum := rfl

/-- Equation lemma for `sharePreOrderStep`. -/
theorem sharePreOrderStep_eq (n q : ℕ)
    (st : List (List ℕ) × List (List ℕ) × List (ℕ × List ℕ)) (op : TreeOp) :
    sharePreOrderStep n q st op =
      let s := st.1.headD (zerosList n)
      let restStack := st.1.tail
      if op.1 then
        let k := op.2.1
        let arity := op.2.2
        let tail := st.2.1.take (k - 1)
        let remTail := st.2.1.drop (k - 1)
        let childSecrets := (List.range arity).map fun i =>
          evalSharePolyList n q s tail (i + 1)
        (childSecrets ++ restStack, remTail, st.2.2)
      else
        (restStack, st.2.1, st.2.2 ++ [(op.2.1, s)]) := rfl

/-- Equation lemma for `sharePreOrderDet`. -/
theorem sharePreOrderDet_eq (n q : ℕ) (r : List ℕ) (ops : List TreeOp)
    (allTail : List (List ℕ)) :
    sharePreOrderDet n q r ops allTail =
      (ops.foldl (sharePreOrderStep n q) ([r], allTail, [])).2.2 := rfl

/-- Look up the leaf share polynomial assigned to attribute `attr`, defaulting to `zerosList n`. -/
@[expose] def lookupLeafShare (n : ℕ) (leaves : List (ℕ × List ℕ)) (attr : ℕ) : List ℕ :=
  leaves.foldl (fun acc kv => if kv.1 == attr then kv.2 else acc) (zerosList n)

theorem evalSharePolyList_eq_polyResidues {n q k : ℕ} [NeZero q]
    (r : Rq n q) (tail : Fin (k - 1) → Rq n q) (x : ℕ) :
    evalSharePolyList n q (polyResidues r.coeffs)
      (List.ofFn fun j => polyResidues (tail j).coeffs) x =
      polyResidues (evalSharePoly r tail (x : ZMod q)).coeffs := by
  have hq0 : q ≠ 0 := NeZero.ne q
  simp only [evalSharePolyList, hq0, ite_false]
  apply List.ext_getElem
  · simp [polyResidues]
  · intro i hi1 hi2
    have hi : i < n := by simpa [polyResidues] using hi2
    have hr_get : (List.ofFn fun i => (r.coeffs i).val).getD i 0 = (r.coeffs ⟨i, hi⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
      evalSharePoly_eq, Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ZMod.val_natCast (n := q)]
    congr 1
    rw [Nat.cast_add, hr_get, ZMod.natCast_zmod_val]
    congr 1
    set L := (List.ofFn fun j => List.ofFn fun i => ((tail j).coeffs i).val).zipIdx
    have hzip : L = List.ofFn fun j : Fin (k - 1) =>
        (List.ofFn fun i => ((tail j).coeffs i).val, j.val) := by
      apply List.ext_getElem
      · simp [L]
      · intro m hm1 _
        simp [L]
    rw [hzip, List.map_map, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlen_ofFn : i < (List.ofFn fun i : Fin n => ((tail j).coeffs i).val).length := by
      simpa using hi
    simp only [Function.comp_apply, smulResidues, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hlen_ofFn, List.getElem_ofFn, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Decode a pre-sampled tape of polynomial vectors into `TreeRandomness (Rq n q) T`. -/
def buildTreeRand {n q : ℕ} : (T : AccessTree ℕ) → List (List ℕ) → TreeRandomness (Rq n q) T
  | .leaf a, _ => .leaf a
  | .node k cs, tape =>
      let tailList := tape.take (k - 1)
      let tail : Fin (k - 1) → Rq n q := fun j =>
        let pList := tailList.getD j.val []
        Negacyclic.ofCoeffs fun i => ((pList.getD i.val 0 : ℕ) : ZMod q)
      .node tail (buildChildren cs (tape.drop (k - 1)))
where
  /-- Helper decoding child subtrees sequentially from the remaining tail tape. -/
  buildChildren {n q : ℕ} :
      (cs : List (AccessTree ℕ)) → List (List ℕ) →
        (i : Fin cs.length) → TreeRandomness (Rq n q) (cs.get i)
    | [], _, i => Fin.elim0 i
    | c :: _, tape, ⟨0, _⟩ =>
        buildTreeRand c (tape.take (tailCountPreOrder (preOrderOfTree c)))
    | c :: rest, tape, ⟨k' + 1, hk'⟩ =>
        buildChildren rest (tape.drop (tailCountPreOrder (preOrderOfTree c)))
          ⟨k', Nat.lt_of_succ_lt_succ hk'⟩

private theorem tailCountPreOrder_node (k : ℕ) (cs : List (AccessTree ℕ)) :
    tailCountPreOrder (preOrderOfTree (.node k cs)) =
      (k - 1) + (cs.map fun c => tailCountPreOrder (preOrderOfTree c)).sum := by
  simp only [tailCountPreOrder, preOrderOfTree, List.map_cons, ite_true, List.sum_cons,
    List.map_flatMap]
  congr 1
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem buildTreeRand_take {n q : ℕ} (T : AccessTree ℕ) (tape : List (List ℕ)) (m : ℕ)
    (hm : tailCountPreOrder (preOrderOfTree T) ≤ m) :
    buildTreeRand (n := n) (q := q) T (tape.take m) = buildTreeRand T tape := by
  induction T using AccessTree.recOn' generalizing tape m with
  | leaf a => rfl
  | node k cs ih =>
    have hcnt := tailCountPreOrder_node k cs
    have hk1 : k - 1 ≤ m := by omega
    simp only [buildTreeRand, List.take_take, Nat.min_eq_left hk1, List.drop_take]
    congr 1
    funext i
    have hsub :
        ∀ (l : List (AccessTree ℕ)) (tp : List (List ℕ)) (mm : ℕ)
          (j : Fin l.length),
          (∀ c ∈ l, ∀ tp' m', tailCountPreOrder (preOrderOfTree c) ≤ m' →
            buildTreeRand (n := n) (q := q) c (tp'.take m') = buildTreeRand c tp') →
          (l.map fun c => tailCountPreOrder (preOrderOfTree c)).sum ≤ mm →
          buildTreeRand.buildChildren (n := n) (q := q) l (tp.take mm) j =
            buildTreeRand.buildChildren (n := n) (q := q) l tp j := by
      intro l
      induction l with
      | nil => intro tp mm j _ _; exact Fin.elim0 j
      | cons c rest ihr =>
        intro tp mm j hc hsum
        simp only [List.map_cons, List.sum_cons] at hsum
        rcases j with ⟨_ | k', hk'⟩
        · simp only [buildTreeRand.buildChildren, List.take_take,
            Nat.min_eq_left (by omega : tailCountPreOrder (preOrderOfTree c) ≤ mm)]
        · simp only [buildTreeRand.buildChildren, List.drop_take]
          exact ihr (tp.drop _) (mm - tailCountPreOrder (preOrderOfTree c))
            ⟨k', Nat.lt_of_succ_lt_succ hk'⟩
            (fun d hd => hc d (List.mem_cons_of_mem _ hd)) (by omega)
    exact hsub cs (tape.drop (k - 1)) (m - (k - 1)) i ih (by omega)

/-- Flat list of `(leafAttr, leafShare)` pairs produced by top-down secret sharing. -/
def shareList {n q : ℕ} :
    (T : AccessTree ℕ) → Rq n q → TreeRandomness (Rq n q) T → List (ℕ × Rq n q)
  | .leaf a, r, .leaf _ => [(a, r)]
  | .node _ cs, r, .node tail ch =>
      (List.finRange cs.length).flatMap fun i =>
        shareList (cs.get i) (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) (ch i)

private lemma flatMap_finRange_cons {α β : Type*} (x : α) (xs : List α)
    (f : Fin (x :: xs).length → List β) :
    (List.finRange (x :: xs).length).flatMap f =
      f ⟨0, Nat.zero_lt_succ _⟩ ++
        (List.finRange xs.length).flatMap fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
  change (List.finRange (xs.length + 1)).flatMap f = _
  simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  rfl

private theorem sharePreOrderStep_tree {n q : ℕ} [NeZero q]
    (T : AccessTree ℕ) (r : Rq n q) (stack : List (List ℕ))
    (tape : List (List ℕ)) (hlen : tailCountPreOrder (preOrderOfTree T) ≤ tape.length)
    (htape : ∀ l ∈ tape, l.length = n ∧ ∀ x ∈ l, x < q)
    (leaves : List (ℕ × List ℕ)) :
    (preOrderOfTree T).foldl (sharePreOrderStep n q)
        (polyResidues r.coeffs :: stack, tape, leaves) =
      (stack, tape.drop (tailCountPreOrder (preOrderOfTree T)),
        leaves ++ (shareList T r (buildTreeRand T tape)).map fun kv =>
          (kv.1, polyResidues kv.2.coeffs)) := by
  induction T using AccessTree.recOn' generalizing r stack tape leaves with
  | leaf a =>
    simp [preOrderOfTree, sharePreOrderStep, tailCountPreOrder, shareList, buildTreeRand]
  | node k cs ih =>
    have hcnt := tailCountPreOrder_node k cs
    have htail_len : k - 1 ≤ tape.length := by omega
    set tailFn : Fin (k - 1) → Rq n q := fun j =>
      Negacyclic.ofCoeffs fun c =>
        (((tape.take (k - 1)).getD j.val []).getD c.val 0 : ZMod q)
    have hhead :
        sharePreOrderStep n q (polyResidues r.coeffs :: stack, tape, leaves) (true, k, cs.length) =
          (List.ofFn (fun i : Fin cs.length =>
            polyResidues (evalSharePoly r tailFn ((i.val + 1 : ℕ) : ZMod q)).coeffs) ++ stack,
            tape.drop (k - 1), leaves) := by
      simp only [sharePreOrderStep, List.headD_cons, List.tail_cons, ite_true]
      congr 1
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < cs.length := by simpa using hi1
        have hofFn : (List.ofFn fun j => polyResidues (tailFn j).coeffs) = tape.take (k - 1) := by
          apply List.ext_getElem
          · simp [List.length_take, htail_len]
          · intro j hj1 _
            have hj_lt : j < k - 1 := by simpa using hj1
            have hj_tape : j < tape.length := by omega
            have hmem : tape[j] ∈ tape := List.getElem_mem hj_tape
            obtain ⟨hj_len, hj_q⟩ := htape _ hmem
            apply List.ext_getElem
            · simp [polyResidues, hj_len]
            · intro c hc1 _
              have hc_lt : c < n := by simpa [polyResidues] using hc1
              simp only [List.getElem_ofFn, polyResidues, tailFn, List.getElem_take]
              have hget : ((tape.take (k - 1)).getD j []).getD c 0 = tape[j][c] := by
                simp [List.getD_eq_getElem?_getD, hj_lt, htail_len, hc_lt, hj_len]
              rw [hget]
              have hc_tape : c < tape[j].length := by rw [hj_len]; exact hc_lt
              exact ZMod.val_natCast_of_lt (hj_q _ (List.getElem_mem hc_tape))
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rw [← hofFn, evalSharePolyList_eq_polyResidues r tailFn (i + 1)]
    have hchildren :
        ∀ (l : List (AccessTree ℕ)) (r_fn : Fin l.length → Rq n q)
          (sk : List (List ℕ)) (tp : List (List ℕ)) (lvs : List (ℕ × List ℕ)),
          (∀ c ∈ l, ∀ (rc : Rq n q) sk' tp' lvs',
            tailCountPreOrder (preOrderOfTree c) ≤ tp'.length →
            (∀ x ∈ tp', x.length = n ∧ ∀ y ∈ x, y < q) →
            (preOrderOfTree c).foldl (sharePreOrderStep n q)
              (polyResidues rc.coeffs :: sk', tp', lvs') =
              (sk', tp'.drop (tailCountPreOrder (preOrderOfTree c)),
                lvs' ++ (shareList c rc (buildTreeRand c tp')).map fun kv =>
                  (kv.1, polyResidues kv.2.coeffs))) →
          (l.map fun c => tailCountPreOrder (preOrderOfTree c)).sum ≤ tp.length →
          (∀ x ∈ tp, x.length = n ∧ ∀ y ∈ x, y < q) →
          (l.flatMap preOrderOfTree).foldl (sharePreOrderStep n q)
            (List.ofFn (fun i => polyResidues (r_fn i).coeffs) ++ sk, tp, lvs) =
            (sk, tp.drop (l.map fun c => tailCountPreOrder (preOrderOfTree c)).sum,
              lvs ++ ((List.finRange l.length).flatMap fun i =>
                shareList (l.get i) (r_fn i)
                  (buildTreeRand.buildChildren (n := n) (q := q) l tp i)).map
                fun kv => (kv.1, polyResidues kv.2.coeffs)) := by
      intro l
      induction l with
      | nil =>
        intro r_fn sk tp lvs _ _ _
        simp
      | cons c rest ihr =>
        intro r_fn sk tp lvs hc hsum htp
        simp only [List.map_cons, List.sum_cons] at hsum
        simp only [List.flatMap_cons, List.foldl_append, List.ofFn_succ, List.cons_append]
        have hc0 := hc c List.mem_cons_self (r_fn 0)
          (List.ofFn (fun i : Fin rest.length => polyResidues (r_fn i.succ).coeffs) ++ sk)
          tp lvs (by omega) htp
        rw [hc0]
        set tp1 := tp.drop (tailCountPreOrder (preOrderOfTree c))
        have htp1 : ∀ x ∈ tp1, x.length = n ∧ ∀ y ∈ x, y < q :=
          fun x hx => htp x (List.mem_of_mem_drop hx)
        have hrest := ihr (fun i => r_fn i.succ) sk tp1
          (lvs ++ (shareList c (r_fn 0) (buildTreeRand c tp)).map fun kv =>
            (kv.1, polyResidues kv.2.coeffs))
          (fun d hd => hc d (List.mem_cons_of_mem _ hd))
          (by simp [tp1, List.length_drop]; omega) htp1
        rw [hrest]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp [tp1, List.drop_drop]
        · rw [List.append_assoc]
          dsimp only
          rw [flatMap_finRange_cons, List.map_append]
          congr 2
          · dsimp only [buildTreeRand.buildChildren]
            rw [buildTreeRand_take c tp _ le_rfl]
            rfl
    simp only [preOrderOfTree, List.foldl_cons, hhead]
    rw [hchildren cs (fun i => evalSharePoly r tailFn ((i.val + 1 : ℕ) : ZMod q))
      stack (tape.drop (k - 1)) leaves
      (fun c hc rc sk' tp' lvs' h1 h2 => ih c hc rc sk' tp' h1 h2 lvs')
      (by simp [List.length_drop]; omega)
      (fun x hx => htape x (List.mem_of_mem_drop hx))]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have hcnt' : tailCountPreOrder ((true, k, cs.length) :: cs.flatMap preOrderOfTree) =
          (k - 1) + (cs.map fun c => tailCountPreOrder (preOrderOfTree c)).sum := by
        simpa [preOrderOfTree] using hcnt
      rw [List.drop_drop, ← hcnt']
    · simp only [buildTreeRand, shareList, List.map_flatMap]
      rfl

private def castTreeRand {Attr : Type*} {R : Type*} :
    {T₁ T₂ : AccessTree Attr} → T₁ = T₂ → TreeRandomness R T₁ → TreeRandomness R T₂
  | _, _, rfl, rand => rand

private lemma shareMap_castTreeRand {Attr : Type*} [DecidableEq Attr] {n q : ℕ}
    {T₁ T₂ : AccessTree Attr} (hT : T₁ = T₂) (r : Rq n q)
    (rand : TreeRandomness (Rq n q) T₁) (x : Attr) :
    shareMap T₂ r (castTreeRand hT rand) x = shareMap T₁ r rand x := by
  subst hT; rfl

/-- Map `TreeRandomness` along `toFinTree U hU`. -/
def toFinTreeRand (U : ℕ) (hU : 0 < U) {R : Type*} :
    (T : AccessTree ℕ) → TreeRandomness R T → TreeRandomness R (toFinTree U hU T)
  | .leaf a, .leaf _ =>
      castTreeRand (toFinTree_leaf U hU a).symm
        (.leaf (if h : a < U then (⟨a, h⟩ : Fin U) else ⟨0, hU⟩))
  | .node k cs, .node tail ch =>
      castTreeRand (toFinTree_node U hU k cs).symm
        (.node tail fun i =>
          let j : Fin cs.length := ⟨i.val, by simpa using i.isLt⟩
          have hget : toFinTree U hU (cs.get j) = (cs.map (toFinTree U hU)).get i := by
            simp [j]
          castTreeRand hget (toFinTreeRand U hU (cs.get j) (ch j)))

theorem shareMap_toFinTree {U n q : ℕ} (hU : 0 < U) (T : AccessTree ℕ)
    (hlt : ∀ a ∈ T.leafList, a < U) (r : Rq n q) (rand : TreeRandomness (Rq n q) T)
    (x : Fin U) :
    shareMap (toFinTree U hU T) r (toFinTreeRand U hU T rand) x = shareMap T r rand x.val := by
  induction T using AccessTree.recOn' generalizing r with
  | leaf a =>
    cases rand
    have ha : a < U := hlt a (by simp)
    simp only [toFinTreeRand]
    rw [shareMap_castTreeRand]
    simp only [shareMap_leaf, ha, dite_true]
    have hx : x = ⟨a, ha⟩ ↔ x.val = a := by
      constructor
      · intro h; simp [h]
      · intro h; exact Fin.ext h
    simp [hx]
  | node k cs ih =>
    cases rand with
    | node tail ch =>
      simp only [toFinTreeRand]
      rw [shareMap_castTreeRand]
      simp only [shareMap_node]
      have hlen : (cs.map (toFinTree U hU)).length = cs.length := List.length_map _
      refine Fintype.sum_equiv (finCongr hlen)
        (fun i => shareMap ((cs.map (toFinTree U hU)).get i)
          (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q))
          (castTreeRand (by simp) (toFinTreeRand U hU _ (ch _))) x)
        (fun j => shareMap (cs.get j) (evalSharePoly r tail ((j.val + 1 : ℕ) : ZMod q))
          (ch j) x.val)
        fun i => ?_
      have hc : cs.get (finCongr hlen i) ∈ cs := List.get_mem _ _
      have hlt_c : ∀ a ∈ (cs.get (finCongr hlen i)).leafList, a < U := by
        intro a ha
        apply hlt a
        rw [AccessTree.leafList_node]
        exact List.mem_flatMap.mpr ⟨_, hc, ha⟩
      rw [shareMap_castTreeRand]
      have hval : ((i.val + 1 : ℕ) : ZMod q) = (((finCongr hlen i).val + 1 : ℕ) : ZMod q) := rfl
      rw [hval]
      exact ih _ hc hlt_c _ (ch _)

/-- Top-level equivalence between `sharePreOrderDet` and `shareList` with `buildTreeRand`. -/
theorem sharePreOrderDet_preOrderOfTree {n q : ℕ} [NeZero q]
    (T : AccessTree ℕ) (r : Rq n q) (tape : List (List ℕ))
    (hlen : tailCountPreOrder (preOrderOfTree T) ≤ tape.length)
    (htape : ∀ l ∈ tape, l.length = n ∧ ∀ x ∈ l, x < q) :
    sharePreOrderDet n q (polyResidues r.coeffs) (preOrderOfTree T) tape =
      (shareList T r (buildTreeRand T tape)).map fun kv =>
        (kv.1, polyResidues kv.2.coeffs) := by
  simp [sharePreOrderDet, sharePreOrderStep_tree T r [] tape hlen htape []]

private theorem shareList_map_fst {n q : ℕ}
    (T : AccessTree ℕ) (r : Rq n q) (rand : TreeRandomness (Rq n q) T) :
    (shareList T r rand).map Prod.fst = T.leafList := by
  induction T using AccessTree.recOn' generalizing r with
  | leaf a =>
    cases rand
    simp [shareList, AccessTree.leafList_leaf]
  | node k cs ih =>
    cases rand with
    | node tail ch =>
      simp only [shareList, AccessTree.leafList_node, List.map_flatMap]
      have hlist :
          ∀ (l : List (AccessTree ℕ))
            (ch' : ∀ i : Fin l.length, TreeRandomness (Rq n q) (l.get i))
            (r_fn : Fin l.length → Rq n q),
            (∀ c ∈ l, ∀ (rc : Rq n q) (randc : TreeRandomness (Rq n q) c),
              (shareList c rc randc).map Prod.fst = c.leafList) →
            ((List.finRange l.length).flatMap fun i =>
              (shareList (l.get i) (r_fn i) (ch' i)).map Prod.fst) =
              l.flatMap AccessTree.leafList := by
        intro l
        induction l with
        | nil => intro _ _ _; simp
        | cons c rest ihr =>
          intro ch' r_fn hc
          rw [flatMap_finRange_cons, List.flatMap_cons]
          have hz : (⟨0, Nat.zero_lt_succ _⟩ : Fin (c :: rest).length) = 0 := rfl
          have h0 := hc c List.mem_cons_self (r_fn 0) (ch' 0)
          have htail := ihr (fun j => ch' j.succ) (fun j => r_fn j.succ)
            (fun d hd => hc d (List.mem_cons_of_mem _ hd))
          rw [hz]
          exact congrArg₂ (· ++ ·) h0 htail
      exact hlist cs ch (fun i => evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) ih

private theorem lookupLeafShare_foldl_of_not_mem (v : List ℕ)
    (l : List (ℕ × List ℕ)) (x : ℕ) (hx : x ∉ l.map Prod.fst) :
    l.foldl (fun acc kv => if kv.1 == x then kv.2 else acc) v = v := by
  induction l generalizing v with
  | nil => rfl
  | cons p rest ih =>
    have hne : p.1 ≠ x := fun h => hx (by simp [h])
    have hbe : (p.1 == x) = false := beq_false_of_ne hne
    simp only [List.foldl_cons, hbe, Bool.false_eq_true, ite_false]
    exact ih v (fun h => hx (List.mem_cons_of_mem _ h))

private theorem lookupLeafShare_foldl {n q : ℕ}
    (T : AccessTree ℕ) (hdist : T.HasDistinctLeaves) (r : Rq n q)
    (rand : TreeRandomness (Rq n q) T) (x : ℕ) (init : List ℕ) :
    ((shareList T r rand).map fun kv => (kv.1, polyResidues kv.2.coeffs)).foldl
        (fun acc kv => if kv.1 == x then kv.2 else acc) init =
      if x ∈ T.leafList then polyResidues (shareMap T r rand x).coeffs else init := by
  induction T using AccessTree.recOn' generalizing r init with
  | leaf a =>
    cases rand
    simp only [shareList, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      AccessTree.leafList_leaf, List.mem_singleton, shareMap_leaf]
    by_cases hxa : a = x
    · subst hxa; simp
    · have hbe : (a == x) = false := beq_false_of_ne hxa
      simp [hbe, Ne.symm hxa]
  | node k cs ih =>
    cases rand with
    | node tail ch =>
      have hlist :
          ∀ (l : List (AccessTree ℕ))
            (hnodup : (l.flatMap AccessTree.leafList).Nodup)
            (r_fn : Fin l.length → Rq n q)
            (ch' : ∀ i : Fin l.length, TreeRandomness (Rq n q) (l.get i))
            (v : List ℕ),
            (∀ c ∈ l, c.HasDistinctLeaves →
              ∀ (rc : Rq n q) (randc : TreeRandomness (Rq n q) c) (v' : List ℕ),
              ((shareList c rc randc).map fun kv => (kv.1, polyResidues kv.2.coeffs)).foldl
                (fun acc kv => if kv.1 == x then kv.2 else acc) v' =
                if x ∈ c.leafList then polyResidues (shareMap c rc randc x).coeffs else v') →
            ((List.finRange l.length).flatMap (fun i =>
              (shareList (l.get i) (r_fn i) (ch' i)).map fun kv =>
                (kv.1, polyResidues kv.2.coeffs))).foldl
              (fun acc kv => if kv.1 == x then kv.2 else acc) v =
              if x ∈ l.flatMap AccessTree.leafList then
                polyResidues (∑ i : Fin l.length, shareMap (l.get i) (r_fn i) (ch' i) x).coeffs
              else v := by
        intro l
        induction l with
        | nil =>
          intro _ _ _ v _
          simp
        | cons c rest ihr =>
          intro hnodup r_fn ch' v hc
          simp only [List.flatMap_cons] at hnodup
          have hc_nodup : c.HasDistinctLeaves := by
            rw [AccessTree.hasDistinctLeaves_iff]; exact hnodup.of_append_left
          have hrest_nodup : (rest.flatMap AccessTree.leafList).Nodup := hnodup.of_append_right
          have hdisj := List.disjoint_of_nodup_append hnodup
          rw [flatMap_finRange_cons, List.foldl_append]
          have hz : (⟨0, Nat.zero_lt_succ _⟩ : Fin (c :: rest).length) = 0 := Fin.ext (by simp)
          have hhead :
              ((shareList ((c :: rest).get ⟨0, Nat.zero_lt_succ _⟩)
                (r_fn ⟨0, Nat.zero_lt_succ _⟩) (ch' ⟨0, Nat.zero_lt_succ _⟩)).map fun kv =>
                (kv.1, polyResidues kv.2.coeffs)).foldl
                (fun acc kv => if kv.1 == x then kv.2 else acc) v =
                if x ∈ c.leafList then
                  polyResidues (shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x).coeffs
                else v := by
            have h0 := hc c List.mem_cons_self hc_nodup (r_fn ⟨0, Nat.zero_lt_succ _⟩)
              (ch' ⟨0, Nat.zero_lt_succ _⟩) v
            change ((shareList c (r_fn ⟨0, Nat.zero_lt_succ _⟩)
                (ch' ⟨0, Nat.zero_lt_succ _⟩)).map fun kv => (kv.1, polyResidues kv.2.coeffs)).foldl
                (fun acc kv => if kv.1 == x then kv.2 else acc) v =
                if x ∈ c.leafList then
                  polyResidues (shareMap c (r_fn ⟨0, Nat.zero_lt_succ _⟩)
                    (ch' ⟨0, Nat.zero_lt_succ _⟩) x).coeffs
                else v
            exact h0
          rw [hhead]
          have hrest_eq :
              ((List.finRange rest.length).flatMap fun i =>
                (shareList ((c :: rest).get ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (r_fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                  (ch' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).map fun kv =>
                  (kv.1, polyResidues kv.2.coeffs)).foldl
                (fun acc kv => if kv.1 == x then kv.2 else acc)
                (if x ∈ c.leafList then
                  polyResidues (shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x).coeffs
                  else v) =
                if x ∈ rest.flatMap AccessTree.leafList then
                  polyResidues (∑ j : Fin rest.length,
                    shareMap (rest.get j) (r_fn j.succ) (ch' j.succ) x).coeffs
                else if x ∈ c.leafList then
                  polyResidues (shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x).coeffs
                  else v :=
            ihr hrest_nodup (fun j => r_fn j.succ) (fun j => ch' j.succ)
              (if x ∈ c.leafList then
                polyResidues (shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x).coeffs else v)
              (fun d hd => hc d (List.mem_cons_of_mem _ hd))
          have hsum_univ :
              (∑ i : Fin (c :: rest).length, shareMap ((c :: rest).get i) (r_fn i) (ch' i) x) =
                shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x +
                  ∑ j : Fin rest.length,
                    shareMap (rest.get j) (r_fn j.succ) (ch' j.succ) x :=
            Fin.sum_univ_succ (n := rest.length)
              (fun i : Fin (rest.length + 1) =>
                shareMap ((c :: rest).get i) (r_fn i) (ch' i) x)
          rw [hrest_eq, hsum_univ]
          simp only [List.flatMap_cons, List.mem_append]
          by_cases hxc : x ∈ c.leafList
          · have hxrest : x ∉ rest.flatMap AccessTree.leafList := hdisj hxc
            have hsum0 : ∑ j : Fin rest.length,
                shareMap (rest.get j) (r_fn j.succ) (ch' j.succ) x = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              apply shareMap_eq_zero_of_not_mem
              intro hmem
              exact hxrest (List.mem_flatMap.mpr ⟨rest.get j, List.get_mem _ _, hmem⟩)
            rw [hsum0, add_zero]
            simp [hxc, hxrest]
          · have hc0 : shareMap ((c :: rest).get 0) (r_fn 0) (ch' 0) x = 0 := by
              rw [← hz]
              exact shareMap_eq_zero_of_not_mem c (r_fn ⟨0, Nat.zero_lt_succ _⟩)
                (ch' ⟨0, Nat.zero_lt_succ _⟩) hxc
            rw [hc0, zero_add]
            simp [hxc]
      simp only [shareList, List.map_flatMap, AccessTree.leafList_node, shareMap_node]
      have hnodup : (cs.flatMap AccessTree.leafList).Nodup := by
        simpa [AccessTree.hasDistinctLeaves_iff, AccessTree.leafList_node] using hdist
      exact hlist cs hnodup (fun i => evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) ch init ih

/-- Looking up an attribute `x` in the output of `sharePreOrderDet` recovers `shareMap` for
distinct-leaf trees, and `zerosList n` outside `T.leafList`. -/
theorem lookupLeafShare_shareList {n q : ℕ}
    (T : AccessTree ℕ) (hdist : T.HasDistinctLeaves) (r : Rq n q)
    (rand : TreeRandomness (Rq n q) T) (x : ℕ) :
    lookupLeafShare n
      ((shareList T r rand).map fun kv => (kv.1, polyResidues kv.2.coeffs)) x =
      if x ∈ T.leafList then polyResidues (shareMap T r rand x).coeffs else zerosList n :=
  lookupLeafShare_foldl T hdist r rand x (zerosList n)

private def splitPiFinEquiv {a b : ℕ} (α : Type*) :
    (Fin a → α) × (Fin b → α) ≃ (Fin (a + b) → α) where
  toFun p j := if h : j.val < a then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - a, by omega⟩
  invFun f := (fun i => f ⟨i.val, by omega⟩, fun i => f ⟨a + i.val, by omega⟩)
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    funext j
    dsimp only
    split_ifs with hj
    · rfl
    · have hjeq : (⟨a + (j.val - a), by omega⟩ : Fin (a + b)) = j := Fin.ext (by dsimp; omega)
      rw [hjeq]

private theorem splitPiFinEquiv_apply {a b : ℕ} {α : Type*} (p : (Fin a → α) × (Fin b → α))
    (j : Fin (a + b)) :
    splitPiFinEquiv α p j =
      if h : j.val < a then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - a, by omega⟩ := rfl

private theorem fin_cases_succ_val {m : ℕ} {P : Fin (m + 1) → Type*}
    (z : P 0) (s : ∀ i : Fin m, P i.succ) (k : ℕ) (hk : k + 1 < m + 1) :
    Fin.cases (motive := P) z s ⟨k + 1, hk⟩ = s ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
  change Fin.cases (motive := P) z s (Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩) = _
  simp

private theorem list_ofFn_take_add {α : Type*} {a b m : ℕ} (hm : m = a + b) (f : Fin m → α) :
    (List.ofFn f).take a = List.ofFn fun i : Fin a => f ⟨i.val, by omega⟩ := by
  subst hm
  apply List.ext_getElem
  · simp [List.length_take]
  · intro i hi1 _
    simp

private theorem list_ofFn_drop_add {α : Type*} {a b m : ℕ} (hm : m = a + b) (f : Fin m → α) :
    (List.ofFn f).drop a = List.ofFn fun i : Fin b => f ⟨a + i.val, by omega⟩ := by
  subst hm
  apply List.ext_getElem
  · simp [List.length_drop]
  · intro i hi1 _
    simp

/-- Uniformly sampling `tailCountPreOrder (preOrderOfTree T)` polynomials and decoding them via
`buildTreeRand` produces the exact distribution `ProbComp.eval (sampleTreeRandomness T)`. -/
theorem sampleTreeRandomness_eq_buildTreeRand {n q : ℕ} [NeZero q] (T : AccessTree ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype
        (Fin (tailCountPreOrder (preOrderOfTree T)) → Rq n q)).map
        (fun v => buildTreeRand (n := n) (q := q) T
          (List.ofFn fun j => polyResidues (v j).coeffs)) =
      ProbComp.eval (sampleTreeRandomness T) := by
  induction T using AccessTree.recOn' with
  | leaf a =>
    simp [buildTreeRand, sampleTreeRandomness_leaf, PMF.map, Function.comp_def, PMF.bind_const]
  | node k cs ih =>
    have hcnt := tailCountPreOrder_node k cs
    set mTail := k - 1
    set mCs := (cs.map fun c => tailCountPreOrder (preOrderOfTree c)).sum
    have hchildren :
        ∀ (l : List (AccessTree ℕ)),
          (∀ c ∈ l,
            (Cslib.Probability.PMF.uniformOfFintype
              (Fin (tailCountPreOrder (preOrderOfTree c)) → Rq n q)).map
              (fun v => buildTreeRand (n := n) (q := q) c
                (List.ofFn fun j => polyResidues (v j).coeffs)) =
              ProbComp.eval (sampleTreeRandomness c)) →
          (Cslib.Probability.PMF.uniformOfFintype
            (Fin (l.map fun c => tailCountPreOrder (preOrderOfTree c)).sum → Rq n q)).map
              (fun w => buildTreeRand.buildChildren (n := n) (q := q) l
                (List.ofFn fun j => polyResidues (w j).coeffs)) =
            ProbComp.eval (sampleTreeChildren l) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [sampleChildren_nil, ProbComp.eval_pure]
        ext f
        have hf : f = fun i : Fin 0 => Fin.elim0 i := by funext i; exact Fin.elim0 i
        subst hf
        rw [PMF.map_apply, PMF.pure_apply]
        simp [Subsingleton.elim _ (fun i : Fin 0 => Fin.elim0 i)]
      | cons c rest ihr =>
        intro hl
        set cCount := tailCountPreOrder (preOrderOfTree c)
        set restSum := (rest.map fun d => tailCountPreOrder (preOrderOfTree d)).sum
        let e : (Fin cCount → Rq n q) × (Fin restSum → Rq n q) ≃
            (Fin ((c :: rest).map fun d => tailCountPreOrder (preOrderOfTree d)).sum → Rq n q) :=
          splitPiFinEquiv (Rq n q)
        simp only [PMF.map, Function.comp_def]
        rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv e]
        have hc_eq := hl c List.mem_cons_self
        have hrest_eq := ihr (fun d hd => hl d (List.mem_cons_of_mem _ hd))
        simp only [sampleChildren_cons, ProbComp.eval_bind, ProbComp.eval_pure]
        rw [← hc_eq, ← hrest_eq]
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        congr 1; funext wHead
        congr 1; funext wTail
        congr 1
        funext i
        have hsum_cons : ((c :: rest).map fun d => tailCountPreOrder (preOrderOfTree d)).sum =
            cCount + restSum := rfl
        have htake :
            (List.ofFn fun j => polyResidues ((e (wHead, wTail)) j).coeffs).take cCount =
              List.ofFn fun j => polyResidues (wHead j).coeffs := by
          rw [list_ofFn_take_add hsum_cons]
          apply List.ext_getElem
          · simp
          · intro idx hi1 _
            have hidx : idx < cCount := by simpa using hi1
            have hval : e (wHead, wTail) ⟨idx, by omega⟩ = wHead ⟨idx, hidx⟩ := by
              change splitPiFinEquiv (Rq n q) (wHead, wTail) ⟨idx, _⟩ = _
              simp [splitPiFinEquiv_apply, hidx]
            simp [hval]
        have hdrop :
            (List.ofFn fun j => polyResidues ((e (wHead, wTail)) j).coeffs).drop cCount =
              List.ofFn fun j => polyResidues (wTail j).coeffs := by
          rw [list_ofFn_drop_add hsum_cons]
          apply List.ext_getElem
          · simp
          · intro idx hi1 _
            have hidx : idx < restSum := by simpa using hi1
            have hval : e (wHead, wTail) ⟨cCount + idx, by omega⟩ = wTail ⟨idx, hidx⟩ := by
              change splitPiFinEquiv (Rq n q) (wHead, wTail) ⟨cCount + idx, _⟩ = _
              have hnot : ¬ cCount + idx < cCount := by omega
              simp [splitPiFinEquiv_apply, hnot]
            simp [hval]
        rcases i with ⟨_ | k', hk'⟩
        · dsimp only [buildTreeRand.buildChildren]
          rw [htake]
          rfl
        · dsimp only [buildTreeRand.buildChildren]
          rw [hdrop]
          exact (fin_cases_succ_val (m := rest.length)
            (P := fun i : Fin (rest.length + 1) =>
              TreeRandomness (Rq n q) ((c :: rest).get i))
            _ _ k' hk').symm
    let eTop : (Fin mTail → Rq n q) × (Fin mCs → Rq n q) ≃
        (Fin (tailCountPreOrder (preOrderOfTree (.node k cs))) → Rq n q) :=
      (splitPiFinEquiv (Rq n q)).trans
        (Equiv.piCongrLeft (fun _ => Rq n q) (Fin.castOrderIso hcnt.symm).toEquiv)
    simp only [PMF.map, Function.comp_def]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv eTop]
    simp only [sampleTreeRandomness_node, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [← hchildren cs ih]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext tail
    congr 1; funext rest
    have hfull :
        (List.ofFn fun j => polyResidues ((eTop (tail, rest)) j).coeffs) =
          List.ofFn fun j : Fin (mTail + mCs) =>
            polyResidues ((splitPiFinEquiv (Rq n q) (tail, rest)) j).coeffs := by
      apply List.ext_getElem
      · simp [hcnt]
      · intro idx hi1 _
        simp [eTop, Equiv.piCongrLeft_apply]
    have htakeTop :
        (List.ofFn fun j : Fin (mTail + mCs) =>
            polyResidues ((splitPiFinEquiv (Rq n q) (tail, rest)) j).coeffs).take mTail =
          List.ofFn fun j : Fin mTail => polyResidues (tail j).coeffs := by
      rw [list_ofFn_take_add rfl]
      apply List.ext_getElem
      · simp
      · intro idx hi1 _
        have hidx : idx < mTail := by simpa using hi1
        have hval : splitPiFinEquiv (Rq n q) (tail, rest) ⟨idx, by omega⟩ =
            tail ⟨idx, hidx⟩ := by
          simp [splitPiFinEquiv_apply, hidx]
        simp [hval]
    have hdropTop :
        (List.ofFn fun j : Fin (mTail + mCs) =>
            polyResidues ((splitPiFinEquiv (Rq n q) (tail, rest)) j).coeffs).drop mTail =
          List.ofFn fun j : Fin mCs => polyResidues (rest j).coeffs := by
      rw [list_ofFn_drop_add rfl]
      apply List.ext_getElem
      · simp
      · intro idx hi1 _
        have hidx : idx < mCs := by simpa using hi1
        have hval : splitPiFinEquiv (Rq n q) (tail, rest) ⟨mTail + idx, by omega⟩ =
            rest ⟨idx, hidx⟩ := by
          have hnot : ¬ mTail + idx < mTail := by omega
          simp [splitPiFinEquiv_apply, hnot]
        simp [hval]
    have htail_eq :
        (fun j : Fin mTail => Negacyclic.ofCoeffs fun i : Fin n =>
          (((((List.ofFn fun j => polyResidues ((eTop (tail, rest)) j).coeffs).take mTail).getD
            j.val []).getD i.val 0 : ℕ) : ZMod q)) = tail := by
      funext j
      rw [hfull, htakeTop]
      apply Negacyclic.ext
      funext i
      simp [polyResidues, List.getD_eq_getElem?_getD]
    congr 1
    simp only [buildTreeRand]
    rw [htail_eq, hfull, hdropTop]

end Papers.arxiv_2401_14076

