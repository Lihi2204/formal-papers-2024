module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2405_08379.GluedSDG

import Mathlib.Tactic.Ring

/-!
# Expression-Tree Symmetry Detection Graphs

Formalizes raw and preprocessed expression trees, domain-centering preprocessing, commutative and
ordered (non-commutative) evaluation, derived colored graphs `G_k`, Proposition 4.3, and Remark
4.4 from Christopher Hojny, *"Detecting and Handling
Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`) under
standard Lean axioms.

## Source correspondence & errata

- Section 3 (lines 955–975) & Section 4.1 (`\label{sec:basicdetection}`, lines 1272–1568):
  `RawExprTree`, `PreprocTree`, `OrdPreprocTree`, `evalComm`, `evalOrd`, `OccursIn`, `preprocess`,
  `evalComm_preprocess`, `ExprTreeSkeleton`, `TreeNode`, `ExprSDGVertex`, `OrdExprSDGVertex`,
  `ExprNodeColor`, `ExprEdgeColor`, `exprTreeDistNode`, `exprTreeAnchor`, `exprTreeSDG`.
- Section 4.1, Proposition 4.3 (`\label{prop:basicSDG}`, lines 1569–1654):
  `exprTreeSDG_isVarColorCompatible`, `exprTreeSDG_hasOnlyReflectedVarEdges`,
  `exprTreeSDG_isAnchored`, `exprTreeSDG_isStronglyAnchored`, `evalComm_eq_of_exprTreeSDG_iso`,
  `prop_basicSDG`, `prop_basicSDG_buildSDG`, `prop_basicSDG_buildSDG_connected`.
- Section 4.1, Remark 4.4 (lines 1656–1664): `OrdPreprocTree`, `orderedExprTreeSDG`,
  `orderedExprTreeSDG_isVarColorCompatible`, `orderedExprTreeSDG_hasOnlyReflectedVarEdges`,
  `orderedExprTreeSDG_isAnchored`, `evalOrd_eq_of_orderedExprTreeSDG_iso`, `prop_basicSDG_ordered`,
  `prop_basicSDG_ordered_buildSDG`.
- **Errata**: (1) Since `G_k` is a simple graph identifying copies of `x_i` into `v^k_i`, duplicate
  variable children under a single operator combine weights in `PreprocTree`
  (`varWeights : Fin n → Option ℝ`) and occupy distinct local operand slots at each operator node
  in `OrdPreprocTree`. (2) `prop_basicSDG` and `prop_basicSDG_ordered` prove
  `AreSignedConstraintCompatible` under `MINLP.IntegralBoundsOnIntVars`; `exprTreeSDG_isAnchored`
  holds unconditionally while `exprTreeSDG_isStronglyAnchored` holds when all variables occur.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

section ExpressionTrees

variable {n : ℕ} {Op : Type*}

/-- Preprocessed commutative expression tree on `n` shifted variables with operators in `Op`. -/
inductive PreprocTree (n : ℕ) (Op : Type*) where
  /-- Numerical constant leaf holding value `c : ℝ`. -/
  | val (c : ℝ) : PreprocTree n Op
  /-- Operator node `o` with `k` child subtrees and optional variable edge weights. -/
  | op (o : Op) (k : ℕ) (subtrees : Fin k → PreprocTree n Op)
      (varWeights : Fin n → Option ℝ) : PreprocTree n Op

/-- Commutative bottom-up evaluation of `PreprocTree n Op` at shifted coordinates `u`. -/
def PreprocTree.evalComm (evalOp : Op → Multiset ℝ → ℝ) (u : Fin n → ℝ) : PreprocTree n Op → ℝ
  | .val c => c
  | .op o k sub vw =>
    evalOp o (((Finset.univ : Finset (Fin k)).val.map fun idx ↦ (sub idx).evalComm evalOp u) +
      (Finset.univ : Finset (Fin n)).val.filterMap fun i ↦ (vw i).map (· * u i))

@[simp, grind =] lemma PreprocTree.evalComm_val (evalOp : Op → Multiset ℝ → ℝ) (u : Fin n → ℝ)
    (c : ℝ) : (PreprocTree.val c : PreprocTree n Op).evalComm evalOp u = c := rfl

@[simp, grind =] lemma PreprocTree.evalComm_op (evalOp : Op → Multiset ℝ → ℝ) (u : Fin n → ℝ)
    (o : Op) (k : ℕ) (sub : Fin k → PreprocTree n Op) (vw : Fin n → Option ℝ) :
    (PreprocTree.op o k sub vw).evalComm evalOp u =
      evalOp o (((Finset.univ : Finset (Fin k)).val.map fun idx ↦ (sub idx).evalComm evalOp u) +
        (Finset.univ : Finset (Fin n)).val.filterMap fun i ↦ (vw i).map (· * u i)) := rfl

/-- Predicate that variable `i : Fin n` appears with a `some` weight at some node of `T`. -/
def PreprocTree.OccursIn (i : Fin n) : PreprocTree n Op → Prop
  | .val _ => False
  | .op _ _ sub vw => (∃ α : ℝ, vw i = some α) ∨ ∃ idx, PreprocTree.OccursIn i (sub idx)

/-- Preprocessed ordered expression tree on `n` shifted variables for possibly non-commutative
operators in `Op`: an operator node `o` of arity `r` assigns each local operand slot `s : Fin r`
either a direct weighted variable `some (i, α)` (with pairwise distinct variables among direct
variable attachments of that single node) or `none` (a child subtree in `subtrees`). -/
inductive OrdPreprocTree (n : ℕ) (Op : Type*) where
  /-- Numerical constant leaf holding value `c : ℝ`. -/
  | val (c : ℝ) : OrdPreprocTree n Op
  /-- Ordered operator node `o` of arity `r` with local slot-indexed variable and subtree inputs. -/
  | op (o : Op) (r : ℕ) (varArg : Fin r → Option (Fin n × ℝ))
      (hDistinct : ∀ (s₁ s₂ : Fin r) (i : Fin n) (α₁ α₂ : ℝ),
        varArg s₁ = some (i, α₁) → varArg s₂ = some (i, α₂) → s₁ = s₂)
      (subtrees : {s : Fin r // varArg s = none} → OrdPreprocTree n Op) : OrdPreprocTree n Op

/-- Evaluates a single local operand slot `s : Fin r` given shifted coordinates `u` and recursive
child evaluations `subVal`. -/
def ordEvalSlot {r : ℕ} (varArg : Fin r → Option (Fin n × ℝ))
    (subVal : {s : Fin r // varArg s = none} → ℝ) (u : Fin n → ℝ) (s : Fin r) : ℝ :=
  match h : varArg s with
  | some (i, α) => α * u i
  | none => subVal ⟨s, h⟩

/-- Ordered (non-commutative) bottom-up evaluation of `OrdPreprocTree n Op` at shifted coordinates
`u`, evaluating each `r`-ary operator via `evalOrdOp : Op → List ℝ → ℝ` on its `r` ordered inputs.
-/
def OrdPreprocTree.evalOrd (evalOrdOp : Op → List ℝ → ℝ) (u : Fin n → ℝ) :
    OrdPreprocTree n Op → ℝ
  | .val c => c
  | .op o _ varArg _ sub =>
    evalOrdOp o <| List.ofFn <|
      ordEvalSlot varArg (fun idx ↦ (sub idx).evalOrd evalOrdOp u) u

@[simp, grind =] lemma OrdPreprocTree.evalOrd_val (evalOrdOp : Op → List ℝ → ℝ) (u : Fin n → ℝ)
    (c : ℝ) : (OrdPreprocTree.val c : OrdPreprocTree n Op).evalOrd evalOrdOp u = c := rfl

@[simp, grind =] lemma OrdPreprocTree.evalOrd_op (evalOrdOp : Op → List ℝ → ℝ) (u : Fin n → ℝ)
    (o : Op) {r : ℕ} (varArg : Fin r → Option (Fin n × ℝ))
    (hDist : ∀ (s₁ s₂ : Fin r) (i : Fin n) (α₁ α₂ : ℝ),
      varArg s₁ = some (i, α₁) → varArg s₂ = some (i, α₂) → s₁ = s₂)
    (sub : {s : Fin r // varArg s = none} → OrdPreprocTree n Op) :
    (OrdPreprocTree.op o r varArg hDist sub).evalOrd evalOrdOp u =
      evalOrdOp o (List.ofFn (ordEvalSlot varArg (fun idx ↦ (sub idx).evalOrd evalOrdOp u) u)) :=
  rfl

/-- Raw expression tree on `n` variables before domain-centering preprocessing. -/
inductive RawExprTree (n : ℕ) (Op : Type*) where
  /-- Numerical constant leaf `c`. -/
  | val (c : ℝ) : RawExprTree n Op
  /-- Unscaled variable leaf `x_i`. -/
  | var (i : Fin n) : RawExprTree n Op
  /-- Scaled variable expression `α * x_i`. -/
  | scaleVar (α : ℝ) (i : Fin n) : RawExprTree n Op
  /-- General `k`-ary operator node `o` applied to `k` child expression trees. -/
  | op (o : Op) (k : ℕ) (subtrees : Fin k → RawExprTree n Op) : RawExprTree n Op

/-- Bottom-up commutative evaluation of a raw expression tree at `x : Fin n → ℝ`. -/
def RawExprTree.evalComm (evalOp : Op → Multiset ℝ → ℝ) (x : Fin n → ℝ) : RawExprTree n Op → ℝ
  | .val c => c | .var i => x i | .scaleVar α i => α * x i
  | .op o k sub =>
    evalOp o ((Finset.univ : Finset (Fin k)).val.map fun idx ↦ (sub idx).evalComm evalOp x)

/-- Domain-centering and weight-absorption preprocessing relative to center `ξ : Fin n → ℝ` using
addition operator `addOp : Op`. -/
noncomputable def RawExprTree.preprocess (addOp : Op) (ξ : Fin n → ℝ) :
    RawExprTree n Op → PreprocTree n Op
  | .val c => .val c
  | .var i => .op addOp 1 (fun _ ↦ .val (ξ i)) (fun j ↦ if j = i then some 1 else none)
  | .scaleVar α i => .op addOp 1 (fun _ ↦ .val (α * ξ i)) (fun j ↦ if j = i then some α else none)
  | .op o k sub => .op o k (fun idx ↦ (sub idx).preprocess addOp ξ) (fun _ ↦ none)

private lemma filterMap_single_varWeight (i : Fin n) (α : ℝ) (u : Fin n → ℝ) :
    ((Finset.univ : Finset (Fin n)).val.filterMap
      fun j ↦ (if j = i then some α else none).map (· * u j)) = {α * u i} := by
  let f : Fin n → Option ℝ := fun j ↦ if j = i then some (α * u i) else none
  have hfun : (fun j : Fin n ↦ (if j = i then some α else none).map (· * u j)) = f := by
    ext j; dsimp only [f]; split_ifs with h <;> simp [h]
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem (Finset.mem_def.mp (Finset.mem_univ i))
  have hi_not : i ∉ m' := fun him ↦
    ((Multiset.nodup_cons.mp (hm' ▸ (Finset.univ : Finset (Fin n)).nodup)).1 him)
  rw [hfun, hm', Multiset.filterMap_cons_some f i m' (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)]
  have hzero : Multiset.filterMap f m' = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro y hy; rw [Multiset.mem_filterMap] at hy
    obtain ⟨j, hj, hj_eq⟩ := hy; dsimp only [f] at hj_eq
    simp [show j ≠ i from fun h ↦ hi_not (h ▸ hj)] at hj_eq
  rw [hzero]; rfl

/-- Evaluating `R.preprocess addOp ξ` at `x - ξ` recovers `R.evalComm evalOp x` when `evalOp addOp`
sums its input multiset. -/
theorem evalComm_preprocess (evalOp : Op → Multiset ℝ → ℝ) (addOp : Op)
    (hadd : ∀ m : Multiset ℝ, evalOp addOp m = m.sum) (ξ x : Fin n → ℝ) (R : RawExprTree n Op) :
    (R.preprocess addOp ξ).evalComm evalOp (fun i ↦ x i - ξ i) = R.evalComm evalOp x := by
  have huniv1 : (Finset.univ : Finset (Fin 1)).val = {0} := rfl
  induction R with
  | val _ => rfl
  | var _ | scaleVar _ _ =>
    simp only [RawExprTree.preprocess, PreprocTree.evalComm_op, hadd, filterMap_single_varWeight,
      RawExprTree.evalComm, huniv1, Multiset.map_singleton, PreprocTree.evalComm_val,
      Multiset.singleton_add, Multiset.sum_cons, Multiset.sum_singleton]; ring
  | op o k _ ih =>
    simp only [RawExprTree.preprocess, PreprocTree.evalComm_op, RawExprTree.evalComm]
    have hnone : ((Finset.univ : Finset (Fin n)).val.filterMap
        fun i : Fin n ↦ (none : Option ℝ).map (· * (x i - ξ i))) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; simp
    rw [hnone, add_zero]; exact congrArg (evalOp o) (Multiset.map_congr rfl fun idx _ ↦ ih idx)

end ExpressionTrees

section DerivedSDG

variable {n m : ℕ} {Op : Type*}

/-- Common slot-annotated tree skeleton underlying both commutative (`PreprocTree`) and ordered
(`OrdPreprocTree`) expression-tree symmetry detection graphs. -/
inductive ExprTreeSkeleton (n : ℕ) (Op : Type*) where
  /-- Numerical constant leaf `c : ℝ`. -/
  | val (c : ℝ) : ExprTreeSkeleton n Op
  /-- Operator node `o` with `r` slots, Boolean child-subtree mask `hasSub`, child subtrees at
  `hasSub s = true`, and per-variable `(slot, weight)` attachments `vw`. -/
  | op (o : Op) (r : ℕ) (hasSub : Fin r → Bool)
      (sub : (s : Fin r) → hasSub s = true → ExprTreeSkeleton n Op)
      (vw : Fin n → Option (ℕ × ℝ)) : ExprTreeSkeleton n Op

/-- Lowers a commutative `PreprocTree n Op` to `ExprTreeSkeleton n Op`. -/
def PreprocTree.toSkeleton : PreprocTree n Op → ExprTreeSkeleton n Op
  | .val c => .val c
  | .op o k sub vw =>
    .op o k (fun _ ↦ true) (fun idx _ ↦ (sub idx).toSkeleton) (fun i ↦ (vw i).map (0, ·))

/-- Extracts the unique local `(slot, weight)` pair of variable `i` at an ordered operator node, if
present. -/
noncomputable def ordVarSlotWeight {r : ℕ} (varArg : Fin r → Option (Fin n × ℝ))
    (i : Fin n) : Option (ℕ × ℝ) := by
  classical
  exact if h : ∃ (s : Fin r) (α : ℝ), varArg s = some (i, α) then
    some (h.choose.val, h.choose_spec.choose)
  else none

private lemma ordVarSlotWeight_eq_some_iff {r : ℕ} {varArg : Fin r → Option (Fin n × ℝ)}
    (hDist : ∀ (s₁ s₂ : Fin r) (i : Fin n) (α₁ α₂ : ℝ),
      varArg s₁ = some (i, α₁) → varArg s₂ = some (i, α₂) → s₁ = s₂)
    (i : Fin n) (pos : ℕ) (α : ℝ) :
    ordVarSlotWeight varArg i = some (pos, α) ↔
      ∃ s : Fin r, s.val = pos ∧ varArg s = some (i, α) := by
  classical
  unfold ordVarSlotWeight
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with hp
      injection hp with hpos hα
      exact ⟨hex.choose, hpos, hα ▸ hex.choose_spec.choose_spec⟩
  · rintro ⟨s, rfl, hs⟩
    have hex : ∃ (s' : Fin r) (α' : ℝ), varArg s' = some (i, α') := ⟨s, α, hs⟩
    simp only [hex, ↓reduceDIte]
    have hs_eq : hex.choose = s :=
      hDist hex.choose s i hex.choose_spec.choose α hex.choose_spec.choose_spec hs
    have hspec : varArg s = some (i, hex.choose_spec.choose) :=
      hs_eq ▸ hex.choose_spec.choose_spec
    rw [hs] at hspec
    injection hspec with hpair
    injection hpair with _ hα
    simp [hs_eq, hα]

/-- Lowers an ordered `OrdPreprocTree n Op` to `ExprTreeSkeleton n Op`. -/
noncomputable def OrdPreprocTree.toSkeleton : OrdPreprocTree n Op → ExprTreeSkeleton n Op
  | .val c => .val c
  | .op o r varArg _ sub =>
    .op o r (fun s ↦ (varArg s).isNone)
      (fun s hs ↦ (sub ⟨s, Option.isNone_iff_eq_none.mp hs⟩).toSkeleton)
      (ordVarSlotWeight varArg)

/-- Node of the trimmed non-variable arborescence of `S : ExprTreeSkeleton n Op`. -/
inductive TreeNode : ExprTreeSkeleton n Op → Type _ where
  /-- Root node of the current subtree. -/
  | root {S : ExprTreeSkeleton n Op} : TreeNode S
  /-- Node `u` inside the child subtree at slot `s` (`hs : hasSub s = true`). -/
  | child {o : Op} {r : ℕ} {hasSub : Fin r → Bool}
      {sub : (s : Fin r) → hasSub s = true → ExprTreeSkeleton n Op}
      {vw : Fin n → Option (ℕ × ℝ)} (s : Fin r) (hs : hasSub s = true)
      (u : TreeNode (sub s hs)) : TreeNode (.op o r hasSub sub vw)

/-- Subtree of `S` rooted at `u : TreeNode S`. -/
def TreeNode.subtree : {S : ExprTreeSkeleton n Op} → TreeNode S → ExprTreeSkeleton n Op
  | S, .root => S | .op _ _ _ _ _, .child _ _ u => u.subtree

/-- Position-labeled direct parent-child relation in `TreeNode S`. -/
inductive TreeNode.IsChildAt : {S : ExprTreeSkeleton n Op} → ℕ → TreeNode S → TreeNode S → Prop
    where
  /-- The root of the child subtree at slot `s` is a direct child of `.root` at slot `s.val`. -/
  | rootChild {o : Op} {r : ℕ} {hasSub : Fin r → Bool}
      {sub : (s : Fin r) → hasSub s = true → ExprTreeSkeleton n Op}
      {vw : Fin n → Option (ℕ × ℝ)} (s : Fin r) (hs : hasSub s = true) :
      TreeNode.IsChildAt s.val (.root : TreeNode (.op o r hasSub sub vw)) (.child s hs .root)
  /-- Direct parenthood at slot `pos` is preserved upon descending into `.child s hs`. -/
  | step {o : Op} {r : ℕ} {hasSub : Fin r → Bool}
      {sub : (s : Fin r) → hasSub s = true → ExprTreeSkeleton n Op}
      {vw : Fin n → Option (ℕ × ℝ)} (s : Fin r) (hs : hasSub s = true)
      {pos : ℕ} {u v : TreeNode (sub s hs)} (h : TreeNode.IsChildAt pos u v) :
      TreeNode.IsChildAt pos (.child s hs u : TreeNode (.op o r hasSub sub vw)) (.child s hs v)

/-- Unlabeled direct parent-child relation in `TreeNode S`. -/
def TreeNode.IsChild {S : ExprTreeSkeleton n Op} (u v : TreeNode S) : Prop :=
  ∃ pos : ℕ, TreeNode.IsChildAt pos u v

/-- Depth of a node in `TreeNode S` (`0` at `.root`). -/
def TreeNode.depth : {S : ExprTreeSkeleton n Op} → TreeNode S → ℕ
  | _, .root => 0 | _, .child _ _ u => u.depth + 1

private lemma TreeNode.depth_childAt_eq :
    ∀ {S : ExprTreeSkeleton n Op} {pos : ℕ} {u v : TreeNode S},
      TreeNode.IsChildAt pos u v → v.depth = u.depth + 1
  | _, _, _, _, .rootChild _ _ => rfl
  | _, _, _, _, .step _ _ h => congrArg (· + 1) (TreeNode.depth_childAt_eq h)

private lemma TreeNode.isChildAt_slot_unique :
    ∀ {S : ExprTreeSkeleton n Op} {s₁ s₂ : ℕ} {u v : TreeNode S},
      TreeNode.IsChildAt s₁ u v → TreeNode.IsChildAt s₂ u v → s₁ = s₂
  | _, _, _, _, _, .rootChild _ _, .rootChild _ _ => rfl
  | _, _, _, _, _, .step _ _ h1, .step _ _ h2 => TreeNode.isChildAt_slot_unique h1 h2

private lemma TreeNode.eq_root_or_exists_parent :
    ∀ {S : ExprTreeSkeleton n Op} (u : TreeNode S),
      u = .root ∨ ∃ p : TreeNode S, TreeNode.IsChild p u
  | _, .root => Or.inl rfl
  | .op _ _ _ _ _, .child s hs w =>
    match TreeNode.eq_root_or_exists_parent w with
    | Or.inl h => Or.inr ⟨.root, s.val, h ▸ .rootChild s hs⟩
    | Or.inr ⟨p, pos, hp⟩ => Or.inr ⟨.child s hs p, pos, .step s hs hp⟩

private lemma childrenAt_spec :
    ∀ {S : ExprTreeSkeleton n Op} (u : TreeNode S) {o : Op} {r : ℕ} {hasSub : Fin r → Bool}
      {sub : (s : Fin r) → hasSub s = true → ExprTreeSkeleton n Op}
      {vw : Fin n → Option (ℕ × ℝ)}, u.subtree = .op o r hasSub sub vw →
      ∃ c : {s : Fin r // hasSub s = true} → TreeNode S, Function.Injective c ∧
        (∀ idx : {s : Fin r // hasSub s = true},
          (c idx).subtree = sub idx.1 idx.2 ∧ TreeNode.IsChildAt idx.1.val u (c idx)) ∧
        (∀ w : TreeNode S, TreeNode.IsChild u w → ∃ idx, c idx = w)
  | .val _, .root, _, _, _, _, _, h => by cases h
  | .op o' r' hasSub' sub' vw', .root, _, _, _, _, _, h => by
    injection h with ho hr hmask hsub _
    subst ho; subst hr
    have hm := eq_of_heq hmask; subst hm
    have hs := eq_of_heq hsub; subst hs
    refine ⟨fun idx ↦ .child idx.1 idx.2 .root, fun i₁ i₂ heq ↦ Subtype.ext ?_,
      fun idx ↦ ⟨rfl, .rootChild idx.1 idx.2⟩, fun w ⟨_, hw⟩ ↦ ?_⟩
    · let proj : TreeNode (.op o' r' hasSub' sub' vw') → Option (Fin r')
        | .root => none | .child s _ _ => some s
      exact Option.some.inj (congrArg proj heq)
    · cases hw with | rootChild s hs => exact ⟨⟨s, hs⟩, rfl⟩
  | .op o' r' hasSub' sub' vw', .child j hj u', _, _, _, _, _, h => by
    obtain ⟨c, hInj, hc, hSurj⟩ := childrenAt_spec u' h
    refine ⟨fun idx ↦ .child j hj (c idx), fun i₁ i₂ heq ↦ hInj ?_,
      fun idx ↦ ⟨(hc idx).1, .step j hj (hc idx).2⟩, fun w ⟨_, hw⟩ ↦ ?_⟩
    · let proj : TreeNode (.op o' r' hasSub' sub' vw') → Option (TreeNode (sub' j hj))
        | .root => none
        | .child i _ y => if hi : i = j then some (by subst hi; exact y) else none
      have hp := congrArg proj heq; dsimp only [proj] at hp
      simp only [↓reduceDIte, Option.some.injEq] at hp; exact hp
    · cases hw with | step _ _ hw' => obtain ⟨idx, rfl⟩ := hSurj _ ⟨_, hw'⟩; exact ⟨idx, rfl⟩

/-- Local `(slot, weight)` lookup at `u : TreeNode S` for coordinate `i : Fin n`. -/
def TreeNode.varSlotWeightAt {S : ExprTreeSkeleton n Op} (u : TreeNode S) (i : Fin n) :
    Option (ℕ × ℝ) :=
  match u.subtree with | .val _ => none | .op _ _ _ _ vw => vw i

/-- Signed `(slot, weight)` lookup at `u : TreeNode S` for `p : SignedIdx n`. -/
def TreeNode.signedSlotWeightAt {S : ExprTreeSkeleton n Op} (u : TreeNode S) (p : SignedIdx n) :
    Option (ℕ × ℝ) :=
  (u.varSlotWeightAt p.2).map fun sc ↦ (sc.1, if p.1 then -sc.2 else sc.2)

/-- Vertex type of skeleton-derived expression-tree SDGs: `SignedIdx n ⊕ Unit ⊕ TreeNode S`. -/
abbrev SkeletonSDGVertex (n : ℕ) {Op : Type*} (S : ExprTreeSkeleton n Op) :=
  SignedIdx n ⊕ Unit ⊕ TreeNode S

/-- Vertex type of derived commutative expression-tree SDGs. -/
abbrev ExprSDGVertex (n : ℕ) {Op : Type*} (T : PreprocTree n Op) :=
  SkeletonSDGVertex n T.toSkeleton

/-- Vertex type of derived ordered expression-tree SDGs. -/
noncomputable abbrev OrdExprSDGVertex (n : ℕ) {Op : Type*} (T : OrdPreprocTree n Op) :=
  SkeletonSDGVertex n T.toSkeleton

/-- Node color palette for expression-tree symmetry detection graphs. -/
inductive ExprNodeColor (Op : Type*) where
  /-- Color of a distinguished signed-variable node encoding its `VarType`. -/
  | varType (vt : VarType) : ExprNodeColor Op
  /-- Unique color of the constraint anchor node. -/
  | anchor : ExprNodeColor Op
  /-- Color of a numerical constant leaf. -/
  | val (c : ℝ) : ExprNodeColor Op
  /-- Color of an operator node. -/
  | op (o : Op) : ExprNodeColor Op

/-- Edge color palette for commutative and ordered expression-tree SDGs. -/
inductive ExprEdgeColor where
  /-- Edge connecting a reflected pair `{v_i, v_{-i}}` of distinguished variable nodes. -/
  | reflPair : ExprEdgeColor
  /-- Unordered tree arc (anchor-to-root or parent-to-child in commutative trees). -/
  | treeArc : ExprEdgeColor
  /-- Weighted edge `{u, v_{±i}}` carrying real coefficient `c` in commutative trees. -/
  | varWeight (c : ℝ) : ExprEdgeColor
  /-- Child-position-labeled tree arc at local operand slot `pos` in ordered trees. -/
  | orderedTreeArc (pos : ℕ) : ExprEdgeColor
  /-- Child-position-labeled variable edge at local operand slot `pos` with weight `c`. -/
  | orderedVarWeight (pos : ℕ) (c : ℝ) : ExprEdgeColor

/-- Distinguished signed-variable node injection into `SkeletonSDGVertex n S`. -/
def skelDistNode {S : ExprTreeSkeleton n Op} (p : SignedIdx n) : SkeletonSDGVertex n S := .inl p

/-- Constraint anchor vertex in `SkeletonSDGVertex n S`. -/
def skelAnchor {S : ExprTreeSkeleton n Op} : SkeletonSDGVertex n S := .inr (.inl ())

/-- Distinguished signed-variable node injection into `ExprSDGVertex n T`. -/
abbrev exprTreeDistNode {T : PreprocTree n Op} : SignedIdx n → ExprSDGVertex n T := skelDistNode

/-- Constraint anchor vertex in `ExprSDGVertex n T`. -/
abbrev exprTreeAnchor {T : PreprocTree n Op} : ExprSDGVertex n T := skelAnchor

/-- Distinguished signed-variable node injection into `OrdExprSDGVertex n T`. -/
noncomputable abbrev ordExprTreeDistNode {T : OrdPreprocTree n Op} :
    SignedIdx n → OrdExprSDGVertex n T := skelDistNode

/-- Constraint anchor vertex in `OrdExprSDGVertex n T`. -/
noncomputable abbrev ordExprTreeAnchor {T : OrdPreprocTree n Op} : OrdExprSDGVertex n T :=
  skelAnchor

/-- Adjacency predicate of the derived expression-tree graph on `SkeletonSDGVertex n S`. -/
def skelTreeAdj (S : ExprTreeSkeleton n Op) :
    SkeletonSDGVertex n S → SkeletonSDGVertex n S → Prop
  | .inl p, .inl q => q = SignedIdx.neg p
  | .inl p, .inr (.inr u) | .inr (.inr u), .inl p => (u.signedSlotWeightAt p).isSome
  | .inr (.inl ()), .inr (.inr u) | .inr (.inr u), .inr (.inl ()) => u = .root
  | .inr (.inr u), .inr (.inr v) => TreeNode.IsChild u v ∨ TreeNode.IsChild v u
  | _, _ => False

/-- Symmetric edge-color assignment on pairs of vertices in `SkeletonSDGVertex n S`, using local
operand-slot labels when `ordered = true`. -/
noncomputable def skelTreeEdgePair (ordered : Bool) (S : ExprTreeSkeleton n Op) :
    SkeletonSDGVertex n S → SkeletonSDGVertex n S → ExprEdgeColor
  | .inl _, .inl _ => .reflPair
  | .inl p, .inr (.inr u) | .inr (.inr u), .inl p =>
    match u.signedSlotWeightAt p with
    | some (pos, c) => if ordered then .orderedVarWeight pos c else .varWeight c
    | none => .treeArc
  | .inr (.inr u), .inr (.inr v) => by
    classical
    exact if ordered then
      if h : TreeNode.IsChild u v then .orderedTreeArc h.choose
      else if h' : TreeNode.IsChild v u then .orderedTreeArc h'.choose else .treeArc
    else .treeArc
  | _, _ => .treeArc

/-- Node color of a tree node `u : TreeNode S` determined by the root label of `u.subtree`. -/
def treeNodeColor {S : ExprTreeSkeleton n Op} (u : TreeNode S) : ExprNodeColor Op :=
  match u.subtree with | .val c => .val c | .op o _ _ _ _ => .op o

/-- Unified derived colored graph constructor for commutative and ordered tree skeletons. -/
noncomputable def mkSkelSDG (ordered : Bool) (P : MINLP n m) (S : ExprTreeSkeleton n Op) :
    ColoredGraph (SkeletonSDGVertex n S) (ExprNodeColor Op) ExprEdgeColor where
  graph :=
    { Adj := skelTreeAdj S
      symm := ⟨fun a b h ↦ by
        rcases a with p | ⟨⟨⟩⟩ | u <;> rcases b with q | ⟨⟨⟩⟩ | v
        · change p = SignedIdx.neg q; rw [show q = SignedIdx.neg p from h, signedIdx_neg_neg]
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases a with p | ⟨⟨⟩⟩ | u
        · have h1 := congrArg Prod.fst h; simp only [signedIdx_neg_fst] at h1
          cases p.1 <;> simp at h1
        · exact h
        · rcases h with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
            exact Nat.succ_ne_self u.depth (TreeNode.depth_childAt_eq hc).symm⟩ }
  nodeColor := fun
    | .inl p => .varType (P.varType p)
    | .inr (.inl ()) => .anchor
    | .inr (.inr u) => treeNodeColor u
  edgeColor := Sym2.lift ⟨skelTreeEdgePair ordered S, fun a b ↦ by
    rcases a with p | ⟨⟨⟩⟩ | u <;> rcases b with q | ⟨⟨⟩⟩ | v <;> try rfl
    dsimp only [skelTreeEdgePair]; cases ordered
    · rfl
    · simp only [↓reduceIte]; by_cases h1 : TreeNode.IsChild u v
      · have h2 : ¬ TreeNode.IsChild v u := fun ⟨_, hvu⟩ ↦ by
          obtain ⟨_, huv⟩ := h1
          have d1 := TreeNode.depth_childAt_eq huv; have d2 := TreeNode.depth_childAt_eq hvu; omega
        simp [h1, h2]
      · by_cases h2 : TreeNode.IsChild v u <;> simp [h1, h2]⟩

/-- Derived node- and edge-colored graph `G_k` for a commutative preprocessed tree `T`. -/
noncomputable abbrev exprTreeSDG (P : MINLP n m) (T : PreprocTree n Op) :
    ColoredGraph (ExprSDGVertex n T) (ExprNodeColor Op) ExprEdgeColor :=
  mkSkelSDG false P T.toSkeleton

/-- Derived node- and edge-colored graph for an ordered preprocessed tree `T`, coloring outgoing
operator arcs by their local operand-slot positions. -/
noncomputable abbrev orderedExprTreeSDG (P : MINLP n m) (T : OrdPreprocTree n Op) :
    ColoredGraph (OrdExprSDGVertex n T) (ExprNodeColor Op) ExprEdgeColor :=
  mkSkelSDG true P T.toSkeleton

/-- `exprTreeDistNode` is injective. -/
theorem exprTreeDistNode_injective {T : PreprocTree n Op} :
    Function.Injective (exprTreeDistNode (T := T)) := Sum.inl_injective

/-- `ordExprTreeDistNode` is injective. -/
theorem ordExprTreeDistNode_injective {T : OrdPreprocTree n Op} :
    Function.Injective (ordExprTreeDistNode (T := T)) := Sum.inl_injective

private lemma mkSkelSDG_isVarColorCompatible (ordered : Bool) (P : MINLP n m) (k : Fin m)
    (S : ExprTreeSkeleton n Op) :
    IsVarColorCompatible (P.singleConstraint k) (mkSkelSDG ordered P S)
      skelDistNode ExprNodeColor.varType := by
  refine ⟨fun _ _ h ↦ by cases h; rfl, fun p ↦ ?_, fun v hv vt ↦ ?_⟩
  · change ExprNodeColor.varType (P.varType p) =
      ExprNodeColor.varType ((P.singleConstraint k).varType p)
    rw [P.singleConstraint_varType k]
  · rcases v with p | ⟨⟨⟩⟩ | u
    · exact absurd ⟨p, rfl⟩ hv
    · rintro ⟨⟩
    · intro hcol; change treeNodeColor u = .varType vt at hcol
      unfold treeNodeColor at hcol; cases hs : u.subtree <;> rw [hs] at hcol <;> cases hcol

/-- `exprTreeSDG P T` is variable-color compatible with respect to `ExprNodeColor.varType`. -/
theorem exprTreeSDG_isVarColorCompatible (P : MINLP n m) (k : Fin m) (T : PreprocTree n Op) :
    IsVarColorCompatible (P.singleConstraint k) (exprTreeSDG P T)
      exprTreeDistNode ExprNodeColor.varType :=
  mkSkelSDG_isVarColorCompatible false P k T.toSkeleton

/-- `orderedExprTreeSDG P T` is variable-color compatible with respect to `ExprNodeColor.varType`.
-/
theorem orderedExprTreeSDG_isVarColorCompatible (P : MINLP n m) (k : Fin m)
    (T : OrdPreprocTree n Op) :
    IsVarColorCompatible (P.singleConstraint k) (orderedExprTreeSDG P T)
      ordExprTreeDistNode ExprNodeColor.varType :=
  mkSkelSDG_isVarColorCompatible true P k T.toSkeleton

/-- Distinguished variable edges in `exprTreeSDG P T` are strictly reflected pairs. -/
theorem exprTreeSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (T : PreprocTree n Op) :
    HasOnlyReflectedVarEdges (exprTreeSDG P T) exprTreeDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

/-- Distinguished variable edges in `orderedExprTreeSDG P T` are strictly reflected pairs. -/
theorem orderedExprTreeSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (T : OrdPreprocTree n Op) :
    HasOnlyReflectedVarEdges (orderedExprTreeSDG P T) ordExprTreeDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

private lemma mkSkelSDG_isAnchored (ordered : Bool) (P : MINLP n m) (S : ExprTreeSkeleton n Op) :
    IsAnchored (mkSkelSDG ordered P S) skelDistNode skelAnchor := by
  have hA : (skelAnchor : SkeletonSDGVertex n S) ∉ Set.range skelDistNode := by rintro ⟨_, ⟨⟩⟩
  have hWalk : ∀ (d : ℕ) (u : TreeNode S), u.depth = d →
      ∃ w : (mkSkelSDG ordered P S).graph.Walk (.inr (.inr .root)) (.inr (.inr u)),
        ∀ z ∈ w.support, ∃ t : TreeNode S, z = .inr (.inr t) := by
    intro d; induction d with
    | zero => intro v hv; cases v with
      | root => exact ⟨.nil, fun z hz ↦ ⟨.root, by simpa using hz⟩⟩ | child _ _ _ => cases hv
    | succ d ih =>
      intro v hv
      obtain ⟨p, pos, hps⟩ := (TreeNode.eq_root_or_exists_parent v).resolve_left fun h ↦ by
        rw [h] at hv; cases hv
      obtain ⟨wp, hwp⟩ := ih p (Nat.succ.inj ((TreeNode.depth_childAt_eq hps).symm.trans hv))
      have hadj : (mkSkelSDG ordered P S).graph.Adj (.inr (.inr p)) (.inr (.inr v)) :=
        Or.inl ⟨pos, hps⟩
      refine ⟨wp.append (.cons hadj .nil), fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hwp z) fun hz' ↦ ⟨v, hz'⟩
  refine ⟨hA, fun v hv ↦ ?_⟩; rcases v with p | ⟨⟨⟩⟩ | u
  · exact absurd ⟨p, rfl⟩ hv
  · exact ⟨.nil, fun z hz ↦ (by simpa [skelAnchor] using hz : z = _) ▸ hA⟩
  · obtain ⟨wTree, hTree⟩ := hWalk u.depth u rfl
    have hadjA : (mkSkelSDG ordered P S).graph.Adj skelAnchor (.inr (.inr .root)) := rfl
    refine ⟨.cons hadjA wTree, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hA
    · obtain ⟨t, rfl⟩ := hTree z hz'; rintro ⟨_, ⟨⟩⟩

/-- Every `exprTreeSDG P T` is anchored at `exprTreeAnchor` unconditionally. -/
theorem exprTreeSDG_isAnchored (P : MINLP n m) (T : PreprocTree n Op) :
    IsAnchored (exprTreeSDG P T) exprTreeDistNode exprTreeAnchor :=
  mkSkelSDG_isAnchored false P T.toSkeleton

/-- Every `orderedExprTreeSDG P T` is anchored at `ordExprTreeAnchor` unconditionally. -/
theorem orderedExprTreeSDG_isAnchored (P : MINLP n m) (T : OrdPreprocTree n Op) :
    IsAnchored (orderedExprTreeSDG P T) ordExprTreeDistNode ordExprTreeAnchor :=
  mkSkelSDG_isAnchored true P T.toSkeleton

private lemma exists_treeNode_varWeight_of_occursIn {i : Fin n} :
    ∀ {T : PreprocTree n Op}, T.OccursIn i →
      ∃ (u : TreeNode T.toSkeleton) (α : ℝ), u.varSlotWeightAt i = some (0, α)
  | .val _, h => False.elim h
  | .op _ _ _ vw, Or.inl ⟨α, hα⟩ =>
    ⟨.root, α, by simp [PreprocTree.toSkeleton, TreeNode.varSlotWeightAt, TreeNode.subtree, hα]⟩
  | .op _ _ _ _, Or.inr ⟨idx, hsub⟩ => by
    obtain ⟨u, α, hα⟩ := exists_treeNode_varWeight_of_occursIn hsub
    exact ⟨.child idx rfl u, α, hα⟩

/-- When every variable `i : Fin n` occurs in `T`, `exprTreeSDG P T` is strongly anchored. -/
theorem exprTreeSDG_isStronglyAnchored (P : MINLP n m) (T : PreprocTree n Op)
    (hOcc : ∀ i : Fin n, T.OccursIn i) :
    IsStronglyAnchored (exprTreeSDG P T) exprTreeDistNode exprTreeAnchor := by
  have hAnch := exprTreeSDG_isAnchored P T; refine ⟨hAnch.1, fun v hv ↦ ?_⟩
  rcases v with p | ⟨⟨⟩⟩ | u
  · obtain ⟨u, α, hα⟩ := exists_treeNode_varWeight_of_occursIn (hOcc p.2)
    obtain ⟨w, hw⟩ := hAnch.2 (.inr (.inr u)) (by rintro ⟨_, ⟨⟩⟩)
    have hadjVar : (exprTreeSDG P T).graph.Adj (.inr (.inr u)) (.inl p) := by
      change (u.signedSlotWeightAt p).isSome = true
      simp [TreeNode.signedSlotWeightAt, hα]
    refine ⟨w.append (.cons hadjVar .nil), fun z hz ↦ ?_⟩
    have hsupp : (w.append (.cons hadjVar .nil)).support = w.support ++ [Sum.inl p] := by
      simp [SimpleGraph.Walk.support_append]
    rw [hsupp] at hz; cases hws : w.support with
    | nil => exact absurd hws w.support_ne_nil
    | cons a ws =>
      rw [hws, List.cons_append, List.tail_cons, List.dropLast_concat] at hz
      exact hw z (hws ▸ List.mem_cons_of_mem a hz)
  · exact absurd rfl hv
  · obtain ⟨w, hw⟩ := hAnch.2 (.inr (.inr u)) (by rintro ⟨_, ⟨⟩⟩)
    exact ⟨w, fun z hz ↦ hw z (List.mem_of_mem_tail ((List.dropLast_sublist _).subset hz))⟩

section IsoHelpers

variable {ord : Bool} {P : MINLP n m} {S₁ S₂ : ExprTreeSkeleton n Op}
  (φ : ColoredGraphIso (mkSkelSDG ord P S₁) (mkSkelSDG ord P S₂))

private lemma iso_maps_treeNode (u : TreeNode S₁) :
    ∃ v : TreeNode S₂, φ (.inr (.inr u)) = .inr (.inr v) := by
  rcases h : φ (.inr (.inr u)) with q | ⟨⟨⟩⟩ | v
  · have hc := φ.map_nodeColor (.inr (.inr u)); rw [h] at hc
    change .varType (P.varType q) = treeNodeColor u at hc
    unfold treeNodeColor at hc; cases hs : u.subtree <;> rw [hs] at hc <;> cases hc
  · have hc := φ.map_nodeColor (.inr (.inr u)); rw [h] at hc
    change .anchor = treeNodeColor u at hc
    unfold treeNodeColor at hc; cases hs : u.subtree <;> rw [hs] at hc <;> cases hc
  · exact ⟨v, rfl⟩

private noncomputable def treeIsoMap (u : TreeNode S₁) : TreeNode S₂ :=
  (iso_maps_treeNode φ u).choose

private lemma treeIsoMap_spec (u : TreeNode S₁) :
    φ (.inr (.inr u)) = .inr (.inr (treeIsoMap φ u)) := (iso_maps_treeNode φ u).choose_spec

private lemma treeIsoMap_symm_apply (u : TreeNode S₁) :
    treeIsoMap φ.symm (treeIsoMap φ u) = u := by
  have h : (Sum.inr (Sum.inr (treeIsoMap φ.symm (treeIsoMap φ u))) : SkeletonSDGVertex n S₁) =
      .inr (.inr u) := by rw [← treeIsoMap_spec φ.symm, ← treeIsoMap_spec φ, φ.symm_apply_apply]
  exact Sum.inr.inj (Sum.inr.inj h)

private lemma treeIsoMap_root : treeIsoMap φ .root = .root := by
  have hA : φ skelAnchor = skelAnchor := by
    rcases h : φ skelAnchor with q | ⟨⟨⟩⟩ | u
    · have hc := φ.map_nodeColor skelAnchor; rw [h] at hc; cases hc
    · rfl
    · have hc := φ.map_nodeColor skelAnchor; rw [h] at hc
      change treeNodeColor u = .anchor at hc
      unfold treeNodeColor at hc; cases hs : u.subtree <;> rw [hs] at hc <;> cases hc
  have hadj₁ : (mkSkelSDG ord P S₁).graph.Adj skelAnchor (.inr (.inr .root)) := rfl
  have hadj₂ := φ.map_adj_iff.mpr hadj₁; rw [hA, treeIsoMap_spec φ .root] at hadj₂; exact hadj₂

private lemma treeIsoMap_depth_le (u : TreeNode S₁) : (treeIsoMap φ u).depth ≤ u.depth := by
  suffices ∀ (d : ℕ) (w : TreeNode S₁), w.depth = d → (treeIsoMap φ w).depth ≤ d from
    this u.depth u rfl
  intro d; induction d with
  | zero => intro w hd; cases w with
    | root => rw [treeIsoMap_root φ]; exact le_rfl | child _ _ _ => cases hd
  | succ d ih =>
    intro w hd
    obtain ⟨p, pos, hps⟩ := (TreeNode.eq_root_or_exists_parent w).resolve_left fun h ↦ by
      rw [h] at hd; cases hd
    have hp_le := ih p (Nat.succ.inj ((TreeNode.depth_childAt_eq hps).symm.trans hd))
    have hadj₁ : (mkSkelSDG ord P S₁).graph.Adj (.inr (.inr p)) (.inr (.inr w)) :=
      Or.inl ⟨pos, hps⟩
    have hadj₂ := φ.map_adj_iff.mpr hadj₁; rw [treeIsoMap_spec φ p, treeIsoMap_spec φ w] at hadj₂
    rcases hadj₂ with ⟨_, hfwd⟩ | ⟨_, hbwd⟩
    · rw [TreeNode.depth_childAt_eq hfwd]; exact Nat.succ_le_succ hp_le
    · have heq := TreeNode.depth_childAt_eq hbwd; omega

private lemma treeIsoMap_isChild {u v : TreeNode S₁} (h : TreeNode.IsChild u v) :
    TreeNode.IsChild (treeIsoMap φ u) (treeIsoMap φ v) := by
  have hdepth : ∀ w : TreeNode S₁, (treeIsoMap φ w).depth = w.depth := fun w ↦ by
    have h2 := treeIsoMap_depth_le φ.symm (treeIsoMap φ w); rw [treeIsoMap_symm_apply φ w] at h2
    exact le_antisymm (treeIsoMap_depth_le φ w) h2
  have hadj₁ : (mkSkelSDG ord P S₁).graph.Adj (.inr (.inr u)) (.inr (.inr v)) := Or.inl h
  have hadj₂ := φ.map_adj_iff.mpr hadj₁; rw [treeIsoMap_spec φ u, treeIsoMap_spec φ v] at hadj₂
  rcases hadj₂ with hfwd | ⟨_, hbwd⟩
  · exact hfwd
  · obtain ⟨_, hs⟩ := h; have hd1 := TreeNode.depth_childAt_eq hs
    have hd2 := TreeNode.depth_childAt_eq hbwd; rw [hdepth u, hdepth v] at hd2; omega

private lemma signedSlotWeightAt_iso_eq {γ : SignedPerm n}
    (hγ : ∀ p : SignedIdx n, φ (skelDistNode p) = skelDistNode (toSignedEquiv γ p))
    (u : TreeNode S₁) (p : SignedIdx n) :
    ((treeIsoMap φ u).signedSlotWeightAt (toSignedEquiv γ p)).map Prod.snd =
        (u.signedSlotWeightAt p).map Prod.snd ∧
      (ord = true →
        (treeIsoMap φ u).signedSlotWeightAt (toSignedEquiv γ p) = u.signedSlotWeightAt p) := by
  let q := toSignedEquiv γ p
  cases hw₁ : u.signedSlotWeightAt p with
  | none =>
    cases hw₂ : (treeIsoMap φ u).signedSlotWeightAt q with
    | none => exact ⟨rfl, fun _ ↦ rfl⟩
    | some _ =>
      have hadj₂ : (mkSkelSDG ord P S₂).graph.Adj (skelDistNode q) (.inr (.inr (treeIsoMap φ u))) :=
        by change ((treeIsoMap φ u).signedSlotWeightAt q).isSome = true; rw [hw₂]; rfl
      rw [← hγ p, ← treeIsoMap_spec φ u, φ.map_adj_iff] at hadj₂
      change (u.signedSlotWeightAt p).isSome = true at hadj₂; rw [hw₁] at hadj₂; cases hadj₂
  | some sc₁ =>
    have hadj₁ : (mkSkelSDG ord P S₁).graph.Adj (skelDistNode p) (.inr (.inr u)) := by
      change (u.signedSlotWeightAt p).isSome = true; rw [hw₁]; rfl
    have hadj₂ := φ.map_adj_iff.mpr hadj₁; have hedge := φ.map_edgeColor hadj₁
    rw [hγ p, treeIsoMap_spec φ u] at hadj₂ hedge
    change ((treeIsoMap φ u).signedSlotWeightAt q).isSome = true at hadj₂
    cases hw₂ : (treeIsoMap φ u).signedSlotWeightAt q with
    | none => rw [hw₂] at hadj₂; cases hadj₂
    | some sc₂ =>
      rcases sc₁ with ⟨pos₁, c₁⟩; rcases sc₂ with ⟨pos₂, c₂⟩
      change skelTreeEdgePair ord S₂ (.inl q) (.inr (.inr (treeIsoMap φ u))) =
        skelTreeEdgePair ord S₁ (.inl p) (.inr (.inr u)) at hedge
      dsimp only [skelTreeEdgePair] at hedge; rw [hw₁, hw₂] at hedge; cases ord
      · simp only [Bool.false_eq_true, ↓reduceIte] at hedge
        injection hedge with hc; exact ⟨congrArg some hc, fun h ↦ by cases h⟩
      · simp only [↓reduceIte] at hedge
        injection hedge with hpos hc
        exact ⟨congrArg some hc, fun _ ↦ by simp [hpos, hc]⟩

private lemma skel_iso_node_step {γ : SignedPerm n}
    (hγ : ∀ p : SignedIdx n, φ (skelDistNode p) = skelDistNode (toSignedEquiv γ p))
    (u : TreeNode S₁) {o₁ o₂ : Op} {r₁ r₂ : ℕ} {hasSub₁ : Fin r₁ → Bool} {hasSub₂ : Fin r₂ → Bool}
    {sub₁ : (s : Fin r₁) → hasSub₁ s = true → ExprTreeSkeleton n Op}
    {sub₂ : (s : Fin r₂) → hasSub₂ s = true → ExprTreeSkeleton n Op}
    {vw₁ vw₂ : Fin n → Option (ℕ × ℝ)}
    (hu : u.subtree = .op o₁ r₁ hasSub₁ sub₁ vw₁)
    (hv : (treeIsoMap φ u).subtree = .op o₂ r₂ hasSub₂ sub₂ vw₂) :
    o₁ = o₂ ∧
      (∀ p : SignedIdx n,
        ((vw₂ (toSignedEquiv γ p).2).map fun sc ↦ if (toSignedEquiv γ p).1 then -sc.2 else sc.2) =
          (vw₁ p.2).map fun sc ↦ if p.1 then -sc.2 else sc.2) ∧
      (ord = true → ∀ p : SignedIdx n,
        ((vw₂ (toSignedEquiv γ p).2).map fun sc ↦
          (sc.1, if (toSignedEquiv γ p).1 then -sc.2 else sc.2)) =
          (vw₁ p.2).map fun sc ↦ (sc.1, if p.1 then -sc.2 else sc.2)) ∧
      ∃ (e : {s : Fin r₁ // hasSub₁ s = true} ≃ {s : Fin r₂ // hasSub₂ s = true})
        (c₁ : {s : Fin r₁ // hasSub₁ s = true} → TreeNode S₁),
        (ord = true → ∀ idx, (e idx).1.val = idx.1.val) ∧
        ∀ idx, (c₁ idx).subtree = sub₁ idx.1 idx.2 ∧
          (treeIsoMap φ (c₁ idx)).subtree = sub₂ (e idx).1 (e idx).2 := by
  let v := treeIsoMap φ u
  have hcol := φ.map_nodeColor (.inr (.inr u)); rw [treeIsoMap_spec φ u] at hcol
  change treeNodeColor v = treeNodeColor u at hcol; unfold treeNodeColor at hcol
  rw [hu, hv] at hcol; injection hcol with ho
  obtain ⟨c₁, hInj₁, hc₁, hSurj₁⟩ := childrenAt_spec u hu
  obtain ⟨c₂, hInj₂, hc₂, hSurj₂⟩ := childrenAt_spec v hv
  have hvu : treeIsoMap φ.symm v = u := treeIsoMap_symm_apply φ u
  have hcfwd (i : {s : Fin r₁ // hasSub₁ s = true}) : v.IsChild (treeIsoMap φ (c₁ i)) :=
    treeIsoMap_isChild φ ⟨i.1.val, (hc₁ i).2⟩
  let fwd : {s : Fin r₁ // hasSub₁ s = true} → {s : Fin r₂ // hasSub₂ s = true} :=
    fun i ↦ (hSurj₂ (treeIsoMap φ (c₁ i)) (hcfwd i)).choose
  have hfwd (i) : c₂ (fwd i) = treeIsoMap φ (c₁ i) :=
    (hSurj₂ (treeIsoMap φ (c₁ i)) (hcfwd i)).choose_spec
  have hcbwd (j : {s : Fin r₂ // hasSub₂ s = true}) : u.IsChild (treeIsoMap φ.symm (c₂ j)) :=
    hvu ▸ treeIsoMap_isChild φ.symm ⟨j.1.val, (hc₂ j).2⟩
  let bwd : {s : Fin r₂ // hasSub₂ s = true} → {s : Fin r₁ // hasSub₁ s = true} :=
    fun j ↦ (hSurj₁ (treeIsoMap φ.symm (c₂ j)) (hcbwd j)).choose
  have hbwd (j) : c₁ (bwd j) = treeIsoMap φ.symm (c₂ j) :=
    (hSurj₁ (treeIsoMap φ.symm (c₂ j)) (hcbwd j)).choose_spec
  let eChild : {s : Fin r₁ // hasSub₁ s = true} ≃ {s : Fin r₂ // hasSub₂ s = true} :=
    { toFun := fwd, invFun := bwd
      left_inv := fun i ↦ hInj₁ (by rw [hbwd, hfwd, treeIsoMap_symm_apply])
      right_inv := fun j ↦ hInj₂ (by
        rw [hfwd, hbwd]; apply Sum.inr.inj ∘ Sum.inr.inj
        change (Sum.inr (Sum.inr _) : SkeletonSDGVertex n S₂) = .inr (.inr _)
        rw [← treeIsoMap_spec φ, ← treeIsoMap_spec φ.symm, φ.apply_symm_apply]) }
  refine ⟨ho.symm, fun p ↦ ?_, fun hord p ↦ ?_, eChild, c₁, fun hord i ↦ ?_, fun i ↦ ?_⟩
  · simpa [TreeNode.signedSlotWeightAt, TreeNode.varSlotWeightAt, Option.map_map,
      Function.comp_def, hu, hv, v] using (signedSlotWeightAt_iso_eq φ hγ u p).1
  · simpa [TreeNode.signedSlotWeightAt, TreeNode.varSlotWeightAt, hu, hv, v] using
      (signedSlotWeightAt_iso_eq φ hγ u p).2 hord
  · subst hord; let w := treeIsoMap φ (c₁ i)
    have hex₁ : TreeNode.IsChild u (c₁ i) := ⟨i.1.val, (hc₁ i).2⟩
    have hex₂ : TreeNode.IsChild v w := treeIsoMap_isChild φ hex₁
    have hadj₁ : (mkSkelSDG true P S₁).graph.Adj (.inr (.inr u)) (.inr (.inr (c₁ i))) :=
      Or.inl hex₁
    have hedge := φ.map_edgeColor hadj₁; rw [treeIsoMap_spec φ u, treeIsoMap_spec φ] at hedge
    change skelTreeEdgePair true S₂ (.inr (.inr v)) (.inr (.inr w)) =
      skelTreeEdgePair true S₁ (.inr (.inr u)) (.inr (.inr (c₁ i))) at hedge
    dsimp only [skelTreeEdgePair] at hedge; simp only [↓reduceIte, hex₁, hex₂] at hedge
    injection hedge with hseq
    have h1 : TreeNode.IsChildAt i.1.val v w :=
      (hseq.trans (TreeNode.isChildAt_slot_unique hex₁.choose_spec (hc₁ i).2)) ▸ hex₂.choose_spec
    have h2 := (hc₂ (fwd i)).2; rw [hfwd i] at h2
    exact TreeNode.isChildAt_slot_unique h2 h1
  · refine ⟨(hc₁ i).1, ?_⟩
    change (treeIsoMap φ (c₁ i)).subtree = sub₂ (fwd i).1 (fwd i).2
    rw [← hfwd i, (hc₂ (fwd i)).1]

end IsoHelpers

private lemma varTerm_refl_eq {vw₁ vw₂ : Fin n → Option ℝ} {γ : SignedPerm n} {ξ x : Fin n → ℝ}
    (hsw : ∀ p : SignedIdx n,
      ((vw₂ (toSignedEquiv γ p).2).map fun c ↦ if (toSignedEquiv γ p).1 then -c else c) =
        (vw₁ p.2).map fun c ↦ if p.1 then -c else c)
    (i : Fin n) : (vw₁ i).map (· * (x i - ξ i)) =
      (vw₂ (γ.perm i)).map (· * (reflAction ξ γ x (γ.perm i) - ξ (γ.perm i))) := by
  have hi := hsw (false, i); have hr := reflAction_apply_perm ξ γ x i
  simp only [toSignedEquiv_apply, Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
    Option.map_id'] at hi
  cases hvw₂ : vw₂ (γ.perm i) with
  | none => rw [hvw₂, Option.map_none] at hi; rw [← hi]; rfl
  | some c =>
    rw [hvw₂, Option.map_some] at hi; rw [← hi, Option.map_some, Option.map_some, hr]; congr 1
    cases γ.sign i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private lemma mkBasicSDG_props {ord : Bool} {P : MINLP n m}
    (Sk : Fin m → ExprTreeSkeleton n Op) (hInt : P.IntegralBoundsOnIntVars)
    (hInv : ∀ (k₁ k₂ : Fin m)
      (ψ : ColoredGraphIso (mkSkelSDG ord P (Sk k₁)) (mkSkelSDG ord P (Sk k₂)))
      (γ : SignedPerm n),
      (∀ p : SignedIdx n, ψ (skelDistNode p) = skelDistNode (toSignedEquiv γ p)) →
      ∀ x : Fin n → ℝ, P.g k₂ (reflAction P.center γ x) = P.g k₁ x) :
    (∀ k : Fin m, IsAnchored (mkSkelSDG ord P (Sk k)) skelDistNode skelAnchor) ∧
      (∀ k : Fin m, IsSDGCore (P.singleConstraint k) (mkSkelSDG ord P (Sk k)) skelDistNode) ∧
      (∀ k : Fin m, IsVarColorCompatible (P.singleConstraint k) (mkSkelSDG ord P (Sk k))
        skelDistNode ExprNodeColor.varType) ∧
      (∀ k : Fin m, HasOnlyReflectedVarEdges (mkSkelSDG ord P (Sk k)) skelDistNode .reflPair) ∧
      AreSignedConstraintCompatible P (fun k ↦ mkSkelSDG ord P (Sk k)) (fun _ ↦ skelDistNode) := by
  have hVar := fun k ↦ mkSkelSDG_isVarColorCompatible ord P k (Sk k)
  have hRefl : ∀ k, HasOnlyReflectedVarEdges (mkSkelSDG ord P (Sk k)) skelDistNode .reflPair :=
    fun _ ↦ ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  have hCompat := areSignedConstraintCompatible_of_eq hInv
  exact ⟨fun k ↦ mkSkelSDG_isAnchored ord P (Sk k),
    fun k ↦ isSDGCore_singleConstraint_of_compat hInt hCompat k Sum.inl_injective (hVar k)
      (hRefl k), hVar, hRefl, hCompat⟩

/-- Evaluation-invariance theorem for derived commutative expression-tree colored graphs. -/
theorem evalComm_eq_of_exprTreeSDG_iso {P : MINLP n m} (evalOp : Op → Multiset ℝ → ℝ)
    {T₁ T₂ : PreprocTree n Op} (φ : ColoredGraphIso (exprTreeSDG P T₁) (exprTreeSDG P T₂))
    {γ : SignedPerm n}
    (hγ : ∀ p : SignedIdx n, φ (exprTreeDistNode p) = exprTreeDistNode (toSignedEquiv γ p))
    (x : Fin n → ℝ) :
    T₁.evalComm evalOp (fun i ↦ x i - P.center i) =
      T₂.evalComm evalOp (fun i ↦ reflAction P.center γ x i - P.center i) := by
  suffices h : ∀ (A : PreprocTree n Op) (B : PreprocTree n Op) (u : TreeNode T₁.toSkeleton),
      u.subtree = A.toSkeleton → (treeIsoMap φ u).subtree = B.toSkeleton →
      A.evalComm evalOp (fun i ↦ x i - P.center i) =
        B.evalComm evalOp (fun i ↦ reflAction P.center γ x i - P.center i) from
    h T₁ T₂ .root rfl (by rw [treeIsoMap_root φ]; rfl)
  intro A; induction A with
  | val c₁ =>
    intro B u hu hv
    have hcol := φ.map_nodeColor (.inr (.inr u)); rw [treeIsoMap_spec φ u] at hcol
    change treeNodeColor (treeIsoMap φ u) = treeNodeColor u at hcol
    unfold treeNodeColor at hcol; rw [hu, hv] at hcol
    cases B with
    | val c₂ => dsimp only [PreprocTree.toSkeleton] at hcol; injection hcol with hc; rw [hc]; rfl
    | op _ _ _ _ => cases hcol
  | op o₁ k₁ sub₁ vw₁ ih =>
    intro B u hu hv
    cases B with
    | val _ =>
      have hcol := φ.map_nodeColor (.inr (.inr u)); rw [treeIsoMap_spec φ u] at hcol
      change treeNodeColor (treeIsoMap φ u) = treeNodeColor u at hcol
      unfold treeNodeColor at hcol; rw [hu, hv] at hcol; cases hcol
    | op o₂ k₂ sub₂ vw₂ =>
      obtain ⟨rfl, hsw, _, eSub, c₁, _, hsub⟩ := skel_iso_node_step φ hγ u hu hv
      let eFin : Fin k₁ ≃ Fin k₂ :=
        { toFun := fun idx ↦ (eSub ⟨idx, rfl⟩).1
          invFun := fun j ↦ (eSub.symm ⟨j, rfl⟩).1
          left_inv := fun idx ↦ congrArg Subtype.val (eSub.symm_apply_apply ⟨idx, rfl⟩)
          right_inv := fun j ↦ congrArg Subtype.val (eSub.apply_symm_apply ⟨j, rfl⟩) }
      have hsw' : ∀ p : SignedIdx n,
          ((vw₂ (toSignedEquiv γ p).2).map fun c ↦ if (toSignedEquiv γ p).1 then -c else c) =
            (vw₁ p.2).map fun c ↦ if p.1 then -c else c := fun p ↦ by
        simpa [Option.map_map, Function.comp_def] using hsw p
      have hpt : ∀ idx : Fin k₁,
          (sub₁ idx).evalComm evalOp (fun i ↦ x i - P.center i) =
            (sub₂ (eFin idx)).evalComm evalOp
              (fun i ↦ reflAction P.center γ x i - P.center i) := fun idx ↦
        ih idx (sub₂ (eFin idx)) (c₁ ⟨idx, rfl⟩) (hsub ⟨idx, rfl⟩).1 (hsub ⟨idx, rfl⟩).2
      simp only [PreprocTree.evalComm_op]; congr 1
      let gVar : Fin n → Option ℝ := fun j ↦
        (vw₂ j).map (· * (reflAction P.center γ x j - P.center j))
      have hvf : (fun i : Fin n ↦ (vw₁ i).map (· * (x i - P.center i))) = gVar ∘ γ.perm :=
        funext fun i ↦ varTerm_refl_eq (ξ := P.center) (x := x) hsw' i
      let gSub : Fin k₂ → ℝ := fun j ↦
        (sub₂ j).evalComm evalOp (fun i ↦ reflAction P.center γ x i - P.center i)
      rw [show (fun idx ↦ _) = gSub ∘ eFin from funext hpt, ← Multiset.map_map gSub eFin,
        Multiset.map_univ_val_equiv eFin, hvf, ← Multiset.filterMap_map γ.perm gVar,
        Multiset.map_univ_val_equiv γ.perm]

/-- Commutative expression-tree SDG proposition under `P.IntegralBoundsOnIntVars`. -/
theorem prop_basicSDG {P : MINLP n m} (evalOp : Op → Multiset ℝ → ℝ) (Tk : Fin m → PreprocTree n Op)
    (hInt : P.IntegralBoundsOnIntVars)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ),
      P.g k x = (Tk k).evalComm evalOp (fun i ↦ x i - P.center i)) :
    (∀ k : Fin m, IsAnchored (exprTreeSDG P (Tk k)) exprTreeDistNode exprTreeAnchor) ∧
      (∀ k : Fin m, IsSDGCore (P.singleConstraint k) (exprTreeSDG P (Tk k)) exprTreeDistNode) ∧
      (∀ k : Fin m, IsVarColorCompatible (P.singleConstraint k) (exprTreeSDG P (Tk k))
        exprTreeDistNode ExprNodeColor.varType) ∧
      (∀ k : Fin m, HasOnlyReflectedVarEdges (exprTreeSDG P (Tk k)) exprTreeDistNode .reflPair) ∧
      AreSignedConstraintCompatible P (fun k ↦ exprTreeSDG P (Tk k)) (fun _ ↦ exprTreeDistNode) :=
  mkBasicSDG_props (fun k ↦ (Tk k).toSkeleton) hInt fun k₁ k₂ ψ _ hψ x ↦ by
    rw [hg k₂, hg k₁]; exact (evalComm_eq_of_exprTreeSDG_iso evalOp ψ hψ x).symm

/-- Gluing `exprTreeSDG P (Tk k)` across `0 < m` constraints yields a global SDG for `P`. -/
theorem prop_basicSDG_buildSDG {P : MINLP n m} (evalOp : Op → Multiset ℝ → ℝ)
    (Tk : Fin m → PreprocTree n Op) (hm : 0 < m) (hInt : P.IntegralBoundsOnIntVars)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ),
      P.g k x = (Tk k).evalComm evalOp (fun i ↦ x i - P.center i)) :
    IsSDGCore P (buildSDG P (fun k ↦ ExprSDGVertex n (Tk k)) (fun k ↦ exprTreeSDG P (Tk k))
      (fun _ ↦ exprTreeDistNode) ExprNodeColor.varType .reflPair) gluedDistNode := by
  obtain ⟨hAnch, hSDG, hVar, hRefl, hCompat⟩ := prop_basicSDG evalOp Tk hInt hg
  exact thm_buildSDG hm hInt hSDG (fun k ↦ ⟨exprTreeAnchor, hAnch k⟩) hVar hRefl hCompat

/-- Connected glued SDG corollary when every variable occurs in every `Tk k` (`0 < m`, `0 < n`). -/
theorem prop_basicSDG_buildSDG_connected {P : MINLP n m} (evalOp : Op → Multiset ℝ → ℝ)
    (Tk : Fin m → PreprocTree n Op) (hm : 0 < m) (hn : 0 < n) (hInt : P.IntegralBoundsOnIntVars)
    (hOcc : ∀ (k : Fin m) (i : Fin n), (Tk k).OccursIn i)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ),
      P.g k x = (Tk k).evalComm evalOp (fun i ↦ x i - P.center i)) :
    IsConnectedSDG P (buildSDG P (fun k ↦ ExprSDGVertex n (Tk k)) (fun k ↦ exprTreeSDG P (Tk k))
      (fun _ ↦ exprTreeDistNode) ExprNodeColor.varType .reflPair) gluedDistNode := by
  obtain ⟨_, hSDG, hVar, hRefl, hCompat⟩ := prop_basicSDG evalOp Tk hInt hg
  exact thm_buildSDG_connected hm hn hInt hSDG
    (fun k ↦ ⟨exprTreeAnchor, exprTreeSDG_isStronglyAnchored P (Tk k) (hOcc k)⟩) hVar hRefl hCompat

/-- Evaluation-invariance theorem for ordered (non-commutative) expression-tree colored graphs,
using local operand-slot edge colors with zero global variable-ordering assumptions. -/
theorem evalOrd_eq_of_orderedExprTreeSDG_iso {P : MINLP n m} (evalOrdOp : Op → List ℝ → ℝ)
    {T₁ T₂ : OrdPreprocTree n Op}
    (φ : ColoredGraphIso (orderedExprTreeSDG P T₁) (orderedExprTreeSDG P T₂))
    {γ : SignedPerm n}
    (hγ : ∀ p : SignedIdx n, φ (ordExprTreeDistNode p) = ordExprTreeDistNode (toSignedEquiv γ p))
    (x : Fin n → ℝ) :
    T₁.evalOrd evalOrdOp (fun i ↦ x i - P.center i) =
      T₂.evalOrd evalOrdOp (fun i ↦ reflAction P.center γ x i - P.center i) := by
  suffices h : ∀ (A : OrdPreprocTree n Op) (B : OrdPreprocTree n Op)
      (u : TreeNode T₁.toSkeleton), u.subtree = A.toSkeleton →
      (treeIsoMap φ u).subtree = B.toSkeleton →
      A.evalOrd evalOrdOp (fun i ↦ x i - P.center i) =
        B.evalOrd evalOrdOp (fun i ↦ reflAction P.center γ x i - P.center i) from
    h T₁ T₂ .root rfl (by rw [treeIsoMap_root φ]; rfl)
  intro A; induction A with
  | val c₁ =>
    intro B u hu hv
    have hcol := φ.map_nodeColor (.inr (.inr u)); rw [treeIsoMap_spec φ u] at hcol
    change treeNodeColor (treeIsoMap φ u) = treeNodeColor u at hcol
    unfold treeNodeColor at hcol; rw [hu, hv] at hcol
    cases B with
    | val c₂ => dsimp only [OrdPreprocTree.toSkeleton] at hcol; injection hcol with hc; rw [hc]; rfl
    | op _ _ _ _ _ => cases hcol
  | op o₁ r₁ varArg₁ hDist₁ sub₁ ih =>
    intro B u hu hv
    cases B with
    | val _ =>
      have hcol := φ.map_nodeColor (.inr (.inr u)); rw [treeIsoMap_spec φ u] at hcol
      change treeNodeColor (treeIsoMap φ u) = treeNodeColor u at hcol
      unfold treeNodeColor at hcol; rw [hu, hv] at hcol; cases hcol
    | op o₂ r₂ varArg₂ hDist₂ sub₂ =>
      obtain ⟨rfl, _, hswOrd, eSub, c₁, hslot, hsub⟩ := skel_iso_node_step φ hγ u hu hv
      have hsw := hswOrd rfl; have hsl := hslot rfl
      have hlt_iff : ∀ pos : ℕ, pos < r₁ ↔ pos < r₂ := fun pos ↦ ⟨fun hp ↦ by
        let s₁ : Fin r₁ := ⟨pos, hp⟩
        cases hs₁ : varArg₁ s₁ with
        | none =>
          let idx₁ : {s : Fin r₁ // (varArg₁ s).isNone = true} := ⟨s₁, by simp [hs₁]⟩
          have heq : (eSub idx₁).1.val = pos := hsl idx₁
          have hlt := (eSub idx₁).1.isLt; omega
        | some ia =>
          have hw₁ : ordVarSlotWeight varArg₁ ia.1 = some (pos, ia.2) :=
            (ordVarSlotWeight_eq_some_iff hDist₁ ia.1 pos ia.2).mpr ⟨s₁, rfl, hs₁⟩
          have hi := hsw (false, ia.1)
          simp only [toSignedEquiv_apply, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, hw₁] at hi
          cases hw₂ : ordVarSlotWeight varArg₂ (γ.perm ia.1) with
          | none => rw [hw₂] at hi; cases hi
          | some pc =>
            rw [hw₂, Option.map_some] at hi; injection hi with hpair
            injection hpair with hpos _
            obtain ⟨s₂, hs₂, _⟩ :=
              (ordVarSlotWeight_eq_some_iff hDist₂ (γ.perm ia.1) pc.1 pc.2).mp hw₂
            have hlt := s₂.isLt; dsimp only at hpos; omega,
        fun hp ↦ by
        let s₂ : Fin r₂ := ⟨pos, hp⟩
        cases hs₂ : varArg₂ s₂ with
        | none =>
          let idx₂ : {s : Fin r₂ // (varArg₂ s).isNone = true} := ⟨s₂, by simp [hs₂]⟩
          have heq := hsl (eSub.symm idx₂); rw [eSub.apply_symm_apply] at heq
          have heq' : (eSub.symm idx₂).1.val = pos := heq.symm
          have hlt := (eSub.symm idx₂).1.isLt; omega
        | some jb =>
          have hw₂ : ordVarSlotWeight varArg₂ jb.1 = some (pos, jb.2) :=
            (ordVarSlotWeight_eq_some_iff hDist₂ jb.1 pos jb.2).mpr ⟨s₂, rfl, hs₂⟩
          let i := γ.perm.symm jb.1
          have hgi : γ.perm i = jb.1 := γ.perm.apply_symm_apply jb.1
          have hi := hsw (false, i)
          simp only [toSignedEquiv_apply, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, hgi,
            hw₂, Option.map_some] at hi
          cases hw₁ : ordVarSlotWeight varArg₁ i with
          | none => rw [hw₁] at hi; cases hi
          | some pc =>
            rw [hw₁, Option.map_some] at hi; injection hi with hpair
            injection hpair with hpos _
            obtain ⟨s₁, hs₁, _⟩ := (ordVarSlotWeight_eq_some_iff hDist₁ i pc.1 pc.2).mp hw₁
            have hlt := s₁.isLt; omega⟩
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Nat.lt_irrefl r₁ ((hlt_iff r₁).mpr h1)
        · exact Nat.lt_irrefl r₂ ((hlt_iff r₂).mp h2)
      subst hr_eq
      simp only [OrdPreprocTree.evalOrd_op]; congr 2; funext s
      unfold ordEvalSlot
      split
      · rename_i i α hs₁
        have hw₁ : ordVarSlotWeight varArg₁ i = some (s.val, α) :=
          (ordVarSlotWeight_eq_some_iff hDist₁ i s.val α).mpr ⟨s, rfl, hs₁⟩
        have hi := hsw (false, i)
        simp only [toSignedEquiv_apply, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, hw₁,
          Option.map_some] at hi
        cases hw₂ : ordVarSlotWeight varArg₂ (γ.perm i) with
        | none => rw [hw₂] at hi; cases hi
        | some pc =>
          rcases pc with ⟨pos₂, c₂⟩
          rw [hw₂, Option.map_some] at hi; injection hi with hpair
          injection hpair with hpos hc
          obtain ⟨s₂, hs₂_pos, hs₂⟩ :=
            (ordVarSlotWeight_eq_some_iff hDist₂ (γ.perm i) pos₂ c₂).mp hw₂
          have hs₂_eq : s₂ = s := Fin.ext (hs₂_pos.trans hpos)
          subst hs₂_eq
          split
          · rename_i i' α' hs₂'
            rw [hs₂] at hs₂'; injection hs₂' with hp'
            rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
            dsimp only at hc ⊢
            rw [reflAction_apply_perm, ← hc]
            cases γ.sign i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
          · rename_i hs₂'
            rw [hs₂] at hs₂'; cases hs₂'
      · rename_i hs₁
        let idx₁ : {t : Fin r₁ // (varArg₁ t).isNone = true} := ⟨s, by simp [hs₁]⟩
        have hidx₂_val : (eSub idx₁).1 = s := Fin.ext (hsl idx₁)
        have hs₂ : varArg₂ s = none :=
          Option.isNone_iff_eq_none.mp (hidx₂_val ▸ (eSub idx₁).2)
        split
        · rename_i i' α' hs₂'
          rw [hs₂] at hs₂'; cases hs₂'
        · rename_i hs₂'
          have hsub_step := hsub idx₁
          have hsub_eq :
              sub₂ ⟨(eSub idx₁).1, Option.isNone_iff_eq_none.mp (eSub idx₁).2⟩ =
                sub₂ ⟨s, hs₂'⟩ :=
            congrArg sub₂ (Subtype.ext hidx₂_val)
          exact ih ⟨s, hs₁⟩ (sub₂ ⟨s, hs₂'⟩) (c₁ idx₁) hsub_step.1 (hsub_eq ▸ hsub_step.2)

/-- Ordered (non-commutative) expression-tree SDG proposition under `P.IntegralBoundsOnIntVars`,
with zero global variable-ordering hypotheses. -/
theorem prop_basicSDG_ordered {P : MINLP n m} (evalOrdOp : Op → List ℝ → ℝ)
    (Tk : Fin m → OrdPreprocTree n Op) (hInt : P.IntegralBoundsOnIntVars)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ),
      P.g k x = (Tk k).evalOrd evalOrdOp (fun i ↦ x i - P.center i)) :
    (∀ k : Fin m, IsAnchored (orderedExprTreeSDG P (Tk k)) ordExprTreeDistNode ordExprTreeAnchor) ∧
      (∀ k : Fin m, IsSDGCore (P.singleConstraint k)
        (orderedExprTreeSDG P (Tk k)) ordExprTreeDistNode) ∧
      (∀ k : Fin m, IsVarColorCompatible (P.singleConstraint k)
        (orderedExprTreeSDG P (Tk k)) ordExprTreeDistNode ExprNodeColor.varType) ∧
      (∀ k : Fin m, HasOnlyReflectedVarEdges (orderedExprTreeSDG P (Tk k))
        ordExprTreeDistNode .reflPair) ∧
      AreSignedConstraintCompatible P (fun k ↦ orderedExprTreeSDG P (Tk k))
        (fun _ ↦ ordExprTreeDistNode) :=
  mkBasicSDG_props (fun k ↦ (Tk k).toSkeleton) hInt fun k₁ k₂ ψ _ hψ x ↦ by
    rw [hg k₂, hg k₁]; exact (evalOrd_eq_of_orderedExprTreeSDG_iso evalOrdOp ψ hψ x).symm

/-- Glued global SDG soundness for ordered (non-commutative) expression-tree SDGs (`0 < m`). -/
theorem prop_basicSDG_ordered_buildSDG {P : MINLP n m} (evalOrdOp : Op → List ℝ → ℝ)
    (Tk : Fin m → OrdPreprocTree n Op) (hm : 0 < m) (hInt : P.IntegralBoundsOnIntVars)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ),
      P.g k x = (Tk k).evalOrd evalOrdOp (fun i ↦ x i - P.center i)) :
    IsSDGCore P (buildSDG P (fun k ↦ OrdExprSDGVertex n (Tk k))
      (fun k ↦ orderedExprTreeSDG P (Tk k)) (fun _ ↦ ordExprTreeDistNode)
      ExprNodeColor.varType .reflPair) gluedDistNode := by
  obtain ⟨hAnch, hSDG, hVar, hRefl, hCompat⟩ := prop_basicSDG_ordered evalOrdOp Tk hInt hg
  exact thm_buildSDG hm hInt hSDG (fun k ↦ ⟨ordExprTreeAnchor, hAnch k⟩) hVar hRefl hCompat

end DerivedSDG

end Papers.arxiv_2405_08379
