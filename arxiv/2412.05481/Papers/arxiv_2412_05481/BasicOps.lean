module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Basic Operators: Aggregation, Mapping, Support Mapping, and `X`-Compatibility

This module formalizes the unary basic operators and related results from
*"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`, Section 3 & Appendix A):

- **Algorithm 1 (`aggCircuit`) & Theorem 1 (`thm:agg`, `tractable_aggregation`)**:
  Linear-size aggregation of any variable subset `W ⊆ C.vars` on smooth, decomposable circuits.
- **Proposition 1 (`prop:xcompat_properties`, `isXCompatible_of_subset`)**:
  Monotonicity of `X`-compatibility under subsets `X' ⊆ X` (for reachable circuits), together
  with the counterexample `counterexample_prop1_literal` showing why `X`-splitting compatibility
  is required over literal Definition 6 (`IsXCompatibleLiteral`).
- **Algorithm 4 (`mapCircuit`) & Theorem 4 (`thm:tract-map`, `tractable_mapping`)**:
  Linear-size elementwise mapping under `(Additive ∨ Det) ∧ (Multiplicative ∨ Prod01)`.
- **Corollary 1 (`cor:support_mapping`, `support_mapping_tractable`)**:
  Tractability of the support mapping `⟦·⟧_{S → S'}` under `[NoZeroDivisors S]` (with either
  zero-sum-free `S` and idempotent `S'`, or deterministic `C`), together with the counterexample
  `counterexample_cor1_zero_divisors` showing `[NoZeroDivisors S]` cannot be dropped.
- **Examples 1–3 (`main.tex:467-472, 569-579`)**:
  Marginal MAP compositional decomposition, Partition Function & MAP, and the power mapping
  `powMap` on `ℝ≥0` and `MaxTimesSemiring`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N : Type*} [Fintype N]

/-! ## Algorithm 1 (`AGG`) and Theorem 1 (Tractable Aggregation) -/

/-- Algorithm 1 (`alg:marg`, `main.tex:858-873`): aggregate a circuit `C` over variables `W`.
Input nodes aggregate over `W ∩ scope`; internal nodes whose entire scope lies inside `W`
collapse to scalar input nodes with empty scope; all remaining internal nodes keep their
structure. -/
noncomputable def aggCircuit [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι) : AlgCircuit ι Dom S N where
  kind u :=
    match C.kind u with
    | .input s fn dep =>
        .input (s \ W) (aggFn fn (W ∩ s)) fun x y hxy ↦ by
          apply aggFn_congr dep
          intro i hi
          have hmem : i ∈ s \ W := by
            obtain ⟨hs, hnot⟩ := Finset.mem_sdiff.mp hi
            exact Finset.mem_sdiff.mpr ⟨hs, fun hW ↦ hnot (Finset.mem_inter.mpr ⟨hW, hs⟩)⟩
          exact hxy i hmem
    | .sum cs hne =>
        if C.scope u ⊆ W then
          .input ∅ (aggFn (C.eval u) (C.scope u)) fun x y _ ↦
            aggFn_congr (fun a b hab ↦ C.eval_congr u hab) (by simp)
        else
          .sum cs hne
    | .prod l r =>
        if C.scope u ⊆ W then
          .input ∅ (aggFn (C.eval u) (C.scope u)) fun x y _ ↦
            aggFn_congr (fun a b hab ↦ C.eval_congr u hab) (by simp)
        else
          .prod l r
  rank := C.rank
  root := C.root
  sum_lt u cs hne v hk hv := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | prod _ _ =>
      rw [hku] at hk
      split_ifs at hk
    | sum cs' hne' =>
      rw [hku] at hk
      split_ifs at hk
      cases hk
      exact C.sum_lt u cs hne v hku hv
  prod_lt u l r hk := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | sum _ _ =>
      rw [hku] at hk
      split_ifs at hk
    | prod l' r' =>
      rw [hku] at hk
      split_ifs at hk
      cases hk
      exact C.prod_lt u l r hku

theorem aggCircuit_root [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N) (W : Finset ι) :
    (C.aggCircuit W).root = C.root := by
  unfold aggCircuit; rfl

theorem aggCircuit_kind_input [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N) (W : Finset ι)
    {u : N} {s : Finset ι} {fn : (∀ i, Dom i) → S} {dep}
    (hk : C.kind u = .input s fn dep) :
    ∃ d, (C.aggCircuit W).kind u = .input (s \ W) (aggFn fn (W ∩ s)) d := by
  refine ⟨fun x y hxy ↦ ?_, by unfold aggCircuit; dsimp only; rw [hk]⟩
  apply aggFn_congr dep
  intro i hi
  obtain ⟨hs, hnot⟩ := Finset.mem_sdiff.mp hi
  exact hxy i (Finset.mem_sdiff.mpr ⟨hs, fun hW ↦ hnot (Finset.mem_inter.mpr ⟨hW, hs⟩)⟩)

theorem aggCircuit_kind_sum_of_not_subset [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι)
    {u : N} {cs : List N} {hne : cs ≠ []}
    (hk : C.kind u = .sum cs hne) (hnot : ¬(C.scope u ⊆ W)) :
    (C.aggCircuit W).kind u = .sum cs hne := by
  unfold aggCircuit; dsimp only; rw [hk]; simp [hnot]

theorem aggCircuit_kind_sum_of_subset [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι)
    {u : N} {cs : List N} {hne : cs ≠ []}
    (hk : C.kind u = .sum cs hne) (hsub : C.scope u ⊆ W) :
    ∃ d, (C.aggCircuit W).kind u = .input ∅ (aggFn (C.eval u) (C.scope u)) d := by
  refine ⟨fun _ _ _ ↦ aggFn_congr (fun _ _ hab ↦ C.eval_congr u hab) (by simp), ?_⟩
  unfold aggCircuit; dsimp only; rw [hk]; simp [hsub]

theorem aggCircuit_kind_prod_of_not_subset [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι)
    {u l r : N} (hk : C.kind u = .prod l r) (hnot : ¬(C.scope u ⊆ W)) :
    (C.aggCircuit W).kind u = .prod l r := by
  unfold aggCircuit; dsimp only; rw [hk]; simp [hnot]

theorem aggCircuit_kind_prod_of_subset [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι)
    {u l r : N} (hk : C.kind u = .prod l r) (hsub : C.scope u ⊆ W) :
    ∃ d, (C.aggCircuit W).kind u = .input ∅ (aggFn (C.eval u) (C.scope u)) d := by
  refine ⟨fun _ _ _ ↦ aggFn_congr (fun _ _ hab ↦ C.eval_congr u hab) (by simp), ?_⟩
  unfold aggCircuit; dsimp only; rw [hk]; simp [hsub]

theorem aggCircuit_numEdges_le [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (W : Finset ι) :
    (C.aggCircuit W).numEdges ≤ C.numEdges := by
  rw [numEdges_eq, numEdges_eq]
  apply Finset.sum_le_sum
  intro u _
  cases hku : C.kind u with
  | input s fn dep =>
    obtain ⟨d, hk'⟩ := C.aggCircuit_kind_input W hku
    rw [outDegree_input _ hk', outDegree_input _ hku]
  | sum cs hne =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub
      rw [outDegree_input _ hk']
      exact Nat.zero_le _
    · have hk' := C.aggCircuit_kind_sum_of_not_subset W hku hsub
      rw [outDegree_sum _ hk', outDegree_sum _ hku]
  | prod l r =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub
      rw [outDegree_input _ hk']
      exact Nat.zero_le _
    · have hk' := C.aggCircuit_kind_prod_of_not_subset W hku hsub
      rw [outDegree_prod _ hk', outDegree_prod _ hku]

theorem aggCircuit_numNodes [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N) (W : Finset ι) :
    (C.aggCircuit W).numNodes = C.numNodes := by
  rw [numNodes_eq, numNodes_eq]

private theorem foldr_union_sdiff (l : List (Finset ι)) (W : Finset ι) :
    (l.map fun s ↦ s \ W).foldr (· ∪ ·) ∅ = (l.foldr (· ∪ ·) ∅) \ W := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih, Finset.union_sdiff_distrib]

/-- Scope preservation for `aggCircuit`: `vars(AGG(α; W)) = vars(α) \ W`. -/
theorem aggCircuit_scope [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (W : Finset ι) (u : N) :
    (C.aggCircuit W).scope u = C.scope u \ W := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨d, hk'⟩ := C.aggCircuit_kind_input W hk
      rw [(C.aggCircuit W).scope_input hk', C.scope_input hk]
    | prod l r =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_prod_of_subset W hk hsub
        rw [(C.aggCircuit W).scope_input hk', (Finset.sdiff_eq_empty_iff_subset.mpr hsub).symm]
      · have hk' := C.aggCircuit_kind_prod_of_not_subset W hk hsub
        have hlt := C.prod_lt u l r hk
        rw [(C.aggCircuit W).scope_prod hk', C.scope_prod hk,
            ih l hlt.1, ih r hlt.2, Finset.union_sdiff_distrib]
    | sum cs hne =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_sum_of_subset W hk hsub
        rw [(C.aggCircuit W).scope_input hk', (Finset.sdiff_eq_empty_iff_subset.mpr hsub).symm]
      · have hk' := C.aggCircuit_kind_sum_of_not_subset W hk hsub
        rw [(C.aggCircuit W).scope_sum hk', C.scope_sum hk]
        have hmap : cs.map (C.aggCircuit W).scope = (cs.map C.scope).map (· \ W) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          exact ih v (C.sum_lt u cs hne v hk hv)
        rw [hmap, foldr_union_sdiff]

theorem aggCircuit_vars [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N) (W : Finset ι) :
    (C.aggCircuit W).vars = C.vars \ W := by
  rw [vars_eq, vars_eq, C.aggCircuit_root, C.aggCircuit_scope]

theorem aggCircuit_isSmooth [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) (W : Finset ι) :
    (C.aggCircuit W).IsSmooth := by
  rw [isSmooth_iff] at hsm ⊢
  intro u cs hne hk v hv w hw
  cases hku : C.kind u with
  | input _ _ _ =>
    obtain ⟨_, hki⟩ := C.aggCircuit_kind_input W hku
    rw [hki] at hk; cases hk
  | prod _ _ =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub
      rw [hkp] at hk; cases hk
    · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk; cases hk
  | sum cs' hne' =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub
      rw [hks] at hk; cases hk
    · rw [C.aggCircuit_kind_sum_of_not_subset W hku hsub] at hk
      cases hk
      rw [C.aggCircuit_scope, C.aggCircuit_scope, hsm u cs hne hku v hv w hw]

theorem aggCircuit_isDecomposable [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (hdec : C.IsDecomposable) (W : Finset ι) :
    (C.aggCircuit W).IsDecomposable := by
  rw [isDecomposable_iff] at hdec ⊢
  intro u l r hk
  cases hku : C.kind u with
  | input _ _ _ =>
    obtain ⟨_, hki⟩ := C.aggCircuit_kind_input W hku
    rw [hki] at hk; cases hk
  | sum _ _ =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub
      rw [hks] at hk; cases hk
    · rw [C.aggCircuit_kind_sum_of_not_subset W hku hsub] at hk; cases hk
  | prod l' r' =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub
      rw [hkp] at hk; cases hk
    · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk
      cases hk
      rw [C.aggCircuit_scope, C.aggCircuit_scope]
      exact (hdec u l r hku).mono Finset.sdiff_subset Finset.sdiff_subset

theorem aggCircuit_isUnivariate [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (huni : C.IsUnivariate) (W : Finset ι) :
    (C.aggCircuit W).IsUnivariate := by
  rw [isUnivariate_iff] at huni ⊢
  intro u s fn dep hk
  cases hku : C.kind u with
  | input s' fn' dep' =>
    obtain ⟨d, hki⟩ := C.aggCircuit_kind_input W hku
    rw [hki] at hk; cases hk
    exact (Finset.card_le_card Finset.sdiff_subset).trans (huni u s' fn' dep' hku)
  | sum cs hne =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨d, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub
      rw [hks] at hk; cases hk
      simp
    · rw [C.aggCircuit_kind_sum_of_not_subset W hku hsub] at hk; cases hk
  | prod l r =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨d, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub
      rw [hkp] at hk; cases hk
      simp
    · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk; cases hk

/-- Nodewise correctness of Algorithm 1 (`aggCircuit`): for every node `u` of a smooth,
decomposable circuit `C`, `AGG(u; W)` evaluates to `⨁_{w ∈ Assign(W ∩ scope u)} p_u`. -/
theorem aggCircuit_eval [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (W : Finset ι) (u : N) (x : ∀ i, Dom i) :
    (C.aggCircuit W).eval u x = aggFn (C.eval u) (W ∩ C.scope u) x := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨d, hk'⟩ := C.aggCircuit_kind_input W hk
      rw [(C.aggCircuit W).eval_input hk', C.scope_input hk, aggFn_eq_sum, aggFn_eq_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact (C.eval_input hk _).symm
    | prod l r =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_prod_of_subset W hk hsub
        rw [(C.aggCircuit W).eval_input hk', Finset.inter_eq_right.mpr hsub]
      · have hk' := C.aggCircuit_kind_prod_of_not_subset W hk hsub
        have hlt := C.prod_lt u l r hk
        rw [(C.aggCircuit W).eval_prod hk', ih l hlt.1, ih r hlt.2]
        have hfun : C.eval u = prodFn (C.eval l) (C.eval r) := by
          funext y; rw [prodFn_eq]; exact C.eval_prod hk y
        rw [hfun]
        have hsub' : W ∩ C.scope u ⊆ C.scope l ∪ C.scope r := by
          rw [← C.scope_prod hk]; exact Finset.inter_subset_right
        have hdlr : Disjoint (C.scope l) (C.scope r) := (isDecomposable_iff C).mp hdec u l r hk
        rw [aggFn_mul_of_disjoint (fun a b hab ↦ C.eval_congr l hab)
          (fun a b hab ↦ C.eval_congr r hab) hdlr hsub']
        have hl_eq : W ∩ C.scope u ∩ C.scope l = W ∩ C.scope l := by
          ext i; simp only [Finset.mem_inter, C.scope_prod hk, Finset.mem_union]; tauto
        have hr_eq : W ∩ C.scope u ∩ C.scope r = W ∩ C.scope r := by
          ext i; simp only [Finset.mem_inter, C.scope_prod hk, Finset.mem_union]; tauto
        rw [hl_eq, hr_eq]
    | sum cs hne =>
      by_cases hsub : C.scope u ⊆ W
      · obtain ⟨d, hk'⟩ := C.aggCircuit_kind_sum_of_subset W hk hsub
        rw [(C.aggCircuit W).eval_input hk', Finset.inter_eq_right.mpr hsub]
      · have hk' := C.aggCircuit_kind_sum_of_not_subset W hk hsub
        rw [(C.aggCircuit W).eval_sum hk']
        have hfun : C.eval u = fun y ↦ (cs.map fun v ↦ C.eval v y).sum := by
          funext y; exact C.eval_sum hk y
        rw [hfun, aggFn_list_sum]
        congr 1
        apply List.map_congr_left
        intro v hv
        rw [ih v (C.sum_lt u cs hne v hk hv), C.scope_child_eq_of_smooth hsm hk hv]

/-- **Theorem 1 (Tractable Aggregation)** (`thm:agg`, `main.tex:483-485`):
Given a smooth and decomposable algebraic circuit `C` and any subset `W ⊆ C.vars`,
`aggCircuit C W` is a smooth and decomposable circuit representing `aggFn C.evalRoot W`
with scope `C.vars \ W`, edge count `≤ |C|`, and node count `= C.numNodes`. -/
theorem tractable_aggregation [∀ i, Fintype (Dom i)] (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) {W : Finset ι} (hW : W ⊆ C.vars) :
    (C.aggCircuit W).IsSmooth ∧
    (C.aggCircuit W).IsDecomposable ∧
    (C.aggCircuit W).vars = C.vars \ W ∧
    (∀ x, (C.aggCircuit W).evalRoot x = aggFn C.evalRoot W x) ∧
    (C.aggCircuit W).numEdges ≤ C.numEdges ∧
    (C.aggCircuit W).numNodes = C.numNodes := by
  refine ⟨C.aggCircuit_isSmooth hsm W, C.aggCircuit_isDecomposable hdec W,
    C.aggCircuit_vars W, ?_, C.aggCircuit_numEdges_le W, C.aggCircuit_numNodes W⟩
  intro x
  rw [evalRoot_eq, C.aggCircuit_root, C.aggCircuit_eval hsm hdec W C.root x,
      ← vars_eq, Finset.inter_eq_left.mpr hW, aggFn_eq_sum, aggFn_eq_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (evalRoot_eq C _).symm

/-! ## Algorithm 4 (`MAPPING`) and Theorem 4 (Tractable Mapping) -/

/-- Nodewise determinism: at every sum node, at most one child evaluates to a nonzero value on
any given assignment (`main.tex:1059`). Note that on reachable circuits with nonempty sum-node
scopes, `IsDeterministic` implies `IsNodeDeterministic`. -/
def IsNodeDeterministic (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u cs hne, C.kind u = .sum cs hne →
    ∀ (i j : Fin cs.length), i ≠ j →
      ∀ x : ∀ k, Dom k, C.eval (cs.get i) x ≠ 0 → C.eval (cs.get j) x = 0

/-- Unfolding characterization of `IsNodeDeterministic`. -/
theorem isNodeDeterministic_iff (C : AlgCircuit ι Dom S N) :
    C.IsNodeDeterministic ↔
      ∀ u cs hne, C.kind u = .sum cs hne →
        ∀ (i j : Fin cs.length), i ≠ j →
          ∀ x : ∀ k, Dom k, C.eval (cs.get i) x ≠ 0 → C.eval (cs.get j) x = 0 := by
  unfold IsNodeDeterministic; rfl

/-- Every sum node in the circuit has nonempty scope. -/
def HasNonemptySumScopes (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u cs hne, C.kind u = .sum cs hne → (C.scope u).Nonempty

/-- Unfolding characterization of `HasNonemptySumScopes`. -/
theorem hasNonemptySumScopes_iff (C : AlgCircuit ι Dom S N) :
    C.HasNonemptySumScopes ↔
      ∀ u cs hne, C.kind u = .sum cs hne → (C.scope u).Nonempty := by
  unfold HasNonemptySumScopes; rfl

/-- For a reachable circuit whose sum nodes have nonempty scopes, `V`-determinism implies
nodewise determinism. -/
theorem IsDeterministic.isNodeDeterministic (C : AlgCircuit ι Dom S N)
    (hreach : C.IsReachable) (hnes : C.HasNonemptySumScopes)
    (hdet : C.IsDeterministic) : C.IsNodeDeterministic := by
  rw [isReachable_iff] at hreach
  rw [isDeterministic_iff, isXDeterministic_iff] at hdet
  intro u cs hne hk i j hij x hne₁
  have hndisj : ¬Disjoint (C.scope u) C.vars := by
    rw [Finset.not_disjoint_iff]
    obtain ⟨v, hv⟩ := hnes u cs hne hk
    exact ⟨v, hv, C.scope_subset_vars_of_reachable (hreach u) hv⟩
  have hbranch := (hdet u cs hne hk).resolve_left hndisj
  exact hbranch i j hij x x (fun _ _ ↦ rfl) hne₁

/-- `aggCircuit C W` has no empty-scope sum nodes (since Algorithm 1 collapses any sum node
with `scope u ⊆ W` into a scalar input node). -/
theorem aggCircuit_hasNonemptySumScopes [∀ i, Fintype (Dom i)]
    (C : AlgCircuit ι Dom S N) (W : Finset ι) :
    (C.aggCircuit W).HasNonemptySumScopes := by
  intro u cs hne hk
  cases hku : C.kind u with
  | input _ _ _ =>
    obtain ⟨_, hki⟩ := C.aggCircuit_kind_input W hku; rw [hki] at hk; cases hk
  | prod _ _ =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hkp⟩ := C.aggCircuit_kind_prod_of_subset W hku hsub; rw [hkp] at hk; cases hk
    · rw [C.aggCircuit_kind_prod_of_not_subset W hku hsub] at hk; cases hk
  | sum cs' hne' =>
    by_cases hsub : C.scope u ⊆ W
    · obtain ⟨_, hks⟩ := C.aggCircuit_kind_sum_of_subset W hku hsub; rw [hks] at hk; cases hk
    · rw [C.aggCircuit_scope]
      exact Finset.sdiff_nonempty.mpr hsub

/-- `(Additive)` condition (`main.tex:545`): `τ` is an additive homomorphism. -/
def IsAdditive {S' : Type*} [Add S'] (τ : S → S') : Prop :=
  ∀ a b : S, τ (a + b) = τ a + τ b

/-- Unfolding characterization of `IsAdditive`. -/
theorem isAdditive_iff {S' : Type*} [Add S'] (τ : S → S') :
    IsAdditive τ ↔ ∀ a b : S, τ (a + b) = τ a + τ b := by unfold IsAdditive; rfl

/-- `(Multiplicative)` condition (`main.tex:547`): `τ` is a multiplicative homomorphism. -/
def IsMultiplicative {S' : Type*} [Mul S'] (τ : S → S') : Prop :=
  ∀ a b : S, τ (a * b) = τ a * τ b

/-- Unfolding characterization of `IsMultiplicative`. -/
theorem isMultiplicative_iff {S' : Type*} [Mul S'] (τ : S → S') :
    IsMultiplicative τ ↔ ∀ a b : S, τ (a * b) = τ a * τ b := by unfold IsMultiplicative; rfl

/-- `(Prod 0/1)` condition on a circuit (`main.tex:547-548`): at every product node `l × r`,
for every assignment `x`, at least one child evaluates to `0` or `1`. -/
def SatisfiesProdZeroOne (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u l r, C.kind u = .prod l r →
    ∀ x : ∀ i, Dom i,
      (C.eval l x = 0 ∨ C.eval l x = 1) ∨ (C.eval r x = 0 ∨ C.eval r x = 1)

/-- Unfolding characterization of `SatisfiesProdZeroOne`. -/
theorem satisfiesProdZeroOne_iff (C : AlgCircuit ι Dom S N) :
    C.SatisfiesProdZeroOne ↔
      ∀ u l r, C.kind u = .prod l r →
        ∀ x : ∀ i, Dom i,
          (C.eval l x = 0 ∨ C.eval l x = 1) ∨ (C.eval r x = 0 ∨ C.eval r x = 1) := by
  unfold SatisfiesProdZeroOne; rfl

/-- `τ` distributes over sums in `C` (`main.tex:545`): either `(Additive)` or `(Det)`. -/
def DistributesOverSums {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') : Prop :=
  IsAdditive τ ∨ C.IsNodeDeterministic

/-- Unfolding characterization of `DistributesOverSums`. -/
theorem distributesOverSums_iff {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') :
    C.DistributesOverSums τ ↔ IsAdditive τ ∨ C.IsNodeDeterministic := by
  unfold DistributesOverSums; rfl

/-- `τ` distributes over products in `C` (`main.tex:547-548`): either `(Multiplicative)`
or `(Prod 0/1)` with `τ 1 = 1`. -/
def DistributesOverProds {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') : Prop :=
  IsMultiplicative τ ∨ (τ 1 = 1 ∧ C.SatisfiesProdZeroOne)

/-- Unfolding characterization of `DistributesOverProds`. -/
theorem distributesOverProds_iff {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') :
    C.DistributesOverProds τ ↔ IsMultiplicative τ ∨ (τ 1 = 1 ∧ C.SatisfiesProdZeroOne) := by
  unfold DistributesOverProds; rfl

/-- Algorithm 4 (`alg:mapping`, `main.tex:919-930`): apply an elementwise mapping `τ : S → S'`
to every input node of circuit `C`, preserving the DAG structure and scopes. -/
def mapCircuit {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') : AlgCircuit ι Dom S' N where
  kind u :=
    match C.kind u with
    | .input s fn dep =>
        .input s (mapFn τ fn) fun x y hxy ↦ by
          rw [mapFn_eq, mapFn_eq, dep x y hxy]
    | .sum cs hne => .sum cs hne
    | .prod l r => .prod l r
  rank := C.rank
  root := C.root
  sum_lt u cs hne v hk hv := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | prod _ _ => rw [hku] at hk; cases hk
    | sum cs' hne' => rw [hku] at hk; cases hk; exact C.sum_lt u cs hne v hku hv
  prod_lt u l r hk := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | sum _ _ => rw [hku] at hk; cases hk
    | prod l' r' => rw [hku] at hk; cases hk; exact C.prod_lt u l r hku

theorem mapCircuit_root {S' : Type*} [CommSemiring S'] (C : AlgCircuit ι Dom S N) (τ : S → S') :
    (C.mapCircuit τ).root = C.root := by
  unfold mapCircuit; rfl

theorem mapCircuit_kind_input {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S')
    {u : N} {s : Finset ι} {fn : (∀ i, Dom i) → S} {dep}
    (hk : C.kind u = .input s fn dep) :
    ∃ d, (C.mapCircuit τ).kind u = .input s (mapFn τ fn) d := by
  refine ⟨fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy],
    by unfold mapCircuit; dsimp only; rw [hk]⟩

theorem mapCircuit_kind_prod {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') {u l r : N} (hk : C.kind u = .prod l r) :
    (C.mapCircuit τ).kind u = .prod l r := by
  unfold mapCircuit; dsimp only; rw [hk]

theorem mapCircuit_kind_sum {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') {u : N} {cs : List N} {hne : cs ≠ []}
    (hk : C.kind u = .sum cs hne) :
    (C.mapCircuit τ).kind u = .sum cs hne := by
  unfold mapCircuit; dsimp only; rw [hk]

theorem mapCircuit_numEdges {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') :
    (C.mapCircuit τ).numEdges = C.numEdges := by
  rw [numEdges_eq, numEdges_eq]
  apply Finset.sum_congr rfl
  intro u _
  cases hku : C.kind u with
  | input s fn dep =>
    obtain ⟨_, hk'⟩ := C.mapCircuit_kind_input τ hku
    rw [outDegree_input _ hk', outDegree_input _ hku]
  | prod l r =>
    rw [outDegree_prod _ (C.mapCircuit_kind_prod τ hku), outDegree_prod _ hku]
  | sum cs hne =>
    rw [outDegree_sum _ (C.mapCircuit_kind_sum τ hku), outDegree_sum _ hku]

theorem mapCircuit_numNodes {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') :
    (C.mapCircuit τ).numNodes = C.numNodes := by
  rw [numNodes_eq, numNodes_eq]

theorem mapCircuit_scope {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') (u : N) :
    (C.mapCircuit τ).scope u = C.scope u := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨_, hk'⟩ := C.mapCircuit_kind_input τ hk
      rw [(C.mapCircuit τ).scope_input hk', C.scope_input hk]
    | prod l r =>
      have hk' := C.mapCircuit_kind_prod τ hk
      have hlt := C.prod_lt u l r hk
      rw [(C.mapCircuit τ).scope_prod hk', C.scope_prod hk, ih l hlt.1, ih r hlt.2]
    | sum cs hne =>
      have hk' := C.mapCircuit_kind_sum τ hk
      rw [(C.mapCircuit τ).scope_sum hk', C.scope_sum hk]
      congr 1
      apply List.map_congr_left
      intro v hv
      exact ih v (C.sum_lt u cs hne v hk hv)

theorem mapCircuit_vars {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (τ : S → S') :
    (C.mapCircuit τ).vars = C.vars := by
  rw [vars_eq, vars_eq, C.mapCircuit_root, C.mapCircuit_scope]

theorem mapCircuit_isSmooth {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) (τ : S → S') :
    (C.mapCircuit τ).IsSmooth := by
  rw [isSmooth_iff] at hsm ⊢
  intro u cs hne hk v hv w hw
  cases hku : C.kind u with
  | input _ _ _ => obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku; rw [hki] at hk; cases hk
  | prod _ _ => rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
  | sum cs' hne' =>
    rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
    rw [C.mapCircuit_scope, C.mapCircuit_scope]
    exact hsm u cs hne hku v hv w hw

theorem mapCircuit_isDecomposable {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (hdec : C.IsDecomposable) (τ : S → S') :
    (C.mapCircuit τ).IsDecomposable := by
  rw [isDecomposable_iff] at hdec ⊢
  intro u l r hk
  cases hku : C.kind u with
  | input _ _ _ => obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku; rw [hki] at hk; cases hk
  | sum _ _ => rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
  | prod l' r' =>
    rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
    rw [C.mapCircuit_scope, C.mapCircuit_scope]
    exact hdec u l r hku

theorem mapCircuit_isUnivariate {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (huni : C.IsUnivariate) (τ : S → S') :
    (C.mapCircuit τ).IsUnivariate := by
  rw [isUnivariate_iff] at huni ⊢
  intro u s fn dep hk
  cases hku : C.kind u with
  | sum _ _ => rw [C.mapCircuit_kind_sum τ hku] at hk; cases hk
  | prod _ _ => rw [C.mapCircuit_kind_prod τ hku] at hk; cases hk
  | input s' fn' dep' =>
    obtain ⟨_, hki⟩ := C.mapCircuit_kind_input τ hku
    rw [hki] at hk; cases hk
    exact huni u s fn' dep' hku

private theorem map_list_sum_of_additive {S' : Type*} [CommSemiring S']
    {τ : S → S'} (h0 : τ 0 = 0) (hadd : IsAdditive τ) (l : List S) :
    τ l.sum = (l.map τ).sum := by
  induction l with
  | nil => simp [h0]
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [hadd a l.sum, ih]

private theorem map_list_sum_of_at_most_one_nonzero {S' : Type*} [CommSemiring S']
    {τ : S → S'} (h0 : τ 0 = 0) (l : List S)
    (huniq : ∀ i j : Fin l.length, i ≠ j → l.get i ≠ 0 → l.get j = 0) :
    τ l.sum = (l.map τ).sum := by
  induction l with
  | nil => simp [h0]
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    by_cases ha : a = 0
    · subst ha
      rw [zero_add, h0, zero_add]
      apply ih
      intro i j hij hni
      exact huniq i.succ j.succ (by simpa using hij) hni
    · have htail_zero : ∀ x ∈ l, x = 0 := by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
        exact huniq ⟨0, Nat.zero_lt_succ _⟩ j.succ (Fin.succ_ne_zero j).symm ha
      have hl_sum : l.sum = 0 := by
        clear ih huniq ha
        induction l with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.sum_cons, htail_zero b (List.mem_cons_self ..), zero_add]
          exact ihb fun y hy ↦ htail_zero y (List.mem_cons_of_mem _ hy)
      have hmap_sum : (l.map τ).sum = 0 := by
        clear ih huniq ha hl_sum
        induction l with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.map_cons, List.sum_cons, htail_zero b (List.mem_cons_self ..), h0, zero_add]
          exact ihb fun y hy ↦ htail_zero y (List.mem_cons_of_mem _ hy)
      rw [hl_sum, hmap_sum, add_zero, add_zero]

/-- Nodewise correctness of Algorithm 4 (`mapCircuit`). -/
theorem mapCircuit_eval {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) {τ : S → S'} (h0 : τ 0 = 0)
    (hsum : C.DistributesOverSums τ) (hprod : C.DistributesOverProds τ)
    (u : N) (x : ∀ i, Dom i) :
    (C.mapCircuit τ).eval u x = τ (C.eval u x) := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨_, hk'⟩ := C.mapCircuit_kind_input τ hk
      rw [(C.mapCircuit τ).eval_input hk', C.eval_input hk, mapFn_eq]
    | prod l r =>
      have hk' := C.mapCircuit_kind_prod τ hk
      have hlt := C.prod_lt u l r hk
      rw [(C.mapCircuit τ).eval_prod hk', C.eval_prod hk, ih l hlt.1, ih r hlt.2]
      rcases hprod with hmul | ⟨h1, hp01⟩
      · exact (hmul (C.eval l x) (C.eval r x)).symm
      · rcases hp01 u l r hk x with (hl | hl) | (hr | hr)
        · rw [hl, h0, zero_mul, zero_mul, h0]
        · rw [hl, h1, one_mul, one_mul]
        · rw [hr, h0, mul_zero, mul_zero, h0]
        · rw [hr, h1, mul_one, mul_one]
    | sum cs hne =>
      have hk' := C.mapCircuit_kind_sum τ hk
      rw [(C.mapCircuit τ).eval_sum hk', C.eval_sum hk]
      have hmap : cs.map (fun v ↦ (C.mapCircuit τ).eval v x) =
          (cs.map fun v ↦ C.eval v x).map τ := by
        rw [List.map_map]
        apply List.map_congr_left
        intro v hv
        exact ih v (C.sum_lt u cs hne v hk hv)
      rw [hmap]
      rcases hsum with hadd | hdet
      · exact (map_list_sum_of_additive h0 hadd _).symm
      · symm
        apply map_list_sum_of_at_most_one_nonzero h0
        intro i j hij hni
        have hi : (cs.map fun v ↦ C.eval v x).get i =
            C.eval (cs.get (i.cast (List.length_map _))) x := by simp
        have hj : (cs.map fun v ↦ C.eval v x).get j =
            C.eval (cs.get (j.cast (List.length_map _))) x := by simp
        rw [hi] at hni
        rw [hj]
        have hij' : i.cast (List.length_map _) ≠ j.cast (List.length_map _) := fun h ↦
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        exact hdet u cs hne hk _ _ hij' x hni

/-- **Theorem 4 (Tractable Mapping)** (`thm:tract-map`, `main.tex:542-549`):
Given a smooth and decomposable circuit `C` over `S` and an elementwise mapping `τ : S → S'`
with `τ 0 = 0` that distributes over sums (`Additive ∨ Det`) and products
(`Multiplicative ∨ Prod01`), `mapCircuit C τ` is a smooth and decomposable circuit representing
`mapFn τ C.evalRoot` with the same scope, edge count `|C|`, and node count. -/
theorem tractable_mapping {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    {τ : S → S'} (h0 : τ 0 = 0)
    (hsum : C.DistributesOverSums τ) (hprod : C.DistributesOverProds τ) :
    (C.mapCircuit τ).IsSmooth ∧
    (C.mapCircuit τ).IsDecomposable ∧
    (C.mapCircuit τ).vars = C.vars ∧
    (∀ x, (C.mapCircuit τ).evalRoot x = mapFn τ C.evalRoot x) ∧
    (C.mapCircuit τ).numEdges = C.numEdges ∧
    (C.mapCircuit τ).numNodes = C.numNodes := by
  refine ⟨C.mapCircuit_isSmooth hsm τ, C.mapCircuit_isDecomposable hdec τ,
    C.mapCircuit_vars τ, ?_, C.mapCircuit_numEdges τ, C.mapCircuit_numNodes τ⟩
  intro x
  rw [evalRoot_eq, mapFn_eq, evalRoot_eq, C.mapCircuit_root]
  exact C.mapCircuit_eval h0 hsum hprod C.root x

/-! ## Corollary 1 (Support Mapping) and Sharpness Counterexample -/

/-- **Corollary 1 (Support Mapping)** (`cor:support_mapping`, `main.tex:556-563`),
with the necessary `[NoZeroDivisors S]` hypothesis ensuring `supportMap` is multiplicative.
Given a smooth, decomposable circuit `C` over a commutative semiring `S` without zero divisors
and any target commutative semiring `S'`, `mapCircuit C supportMap` computes
`⟦p_C⟧_{S → S'}` in `O(|C|)` if either (i) `S` is zero-sum-free and `S'` is idempotent
(`1 + 1 = 1`), or (ii) `C` is deterministic. -/
theorem support_mapping_tractable {S' : Type*} [CommSemiring S'] [NoZeroDivisors S]
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    (hcond : ((∀ a b : S, a + b = 0 → a = 0 ∧ b = 0) ∧ (1 : S') + 1 = 1) ∨
      C.IsNodeDeterministic) :
    (C.mapCircuit (supportMap (S := S) (S' := S'))).IsSmooth ∧
    (C.mapCircuit (supportMap (S := S) (S' := S'))).IsDecomposable ∧
    (C.mapCircuit (supportMap (S := S) (S' := S'))).vars = C.vars ∧
    (∀ x, (C.mapCircuit (supportMap (S := S) (S' := S'))).evalRoot x =
      supportMap (S := S) (S' := S') (C.evalRoot x)) ∧
    (C.mapCircuit (supportMap (S := S) (S' := S'))).numEdges = C.numEdges := by
  have hsum : C.DistributesOverSums (supportMap (S := S) (S' := S')) := by
    rcases hcond with ⟨hzsf, hidem⟩ | hdet
    · exact Or.inl (supportMap_add hzsf hidem)
    · exact Or.inr hdet
  have hprod : C.DistributesOverProds (supportMap (S := S) (S' := S')) :=
    Or.inl (supportMap_mul (S := S) (S' := S'))
  obtain ⟨h1, h2, h3, h4, h5, _⟩ :=
    C.tractable_mapping hsm hdec (supportMap_zero (S := S) (S' := S')) hsum hprod
  exact ⟨h1, h2, h3, fun x ↦ by simpa only [mapFn_eq] using h4 x, h5⟩

/-- **Counterexample to literal Corollary 1 without `[NoZeroDivisors S]`**
(`Formalization Notes` for `cor:support_mapping`, `main.tex:556-563`):
Take `S = ℕ × ℕ` (a commutative semiring that is zero-sum-free, yet has zero divisors
`(1, 0) * (0, 1) = (0, 0)`), `S' = BoolSemiring` (idempotent), and the 3-node smooth,
decomposable, deterministic, univariate product circuit `C = l₁(0) × l₂(1)` with constant
leaves `(1, 0)` and `(0, 1)`. Both branch (i) and branch (ii) of literal Corollary 1 hold, yet
`mapCircuit C supportMap` evaluates to `1 : BoolSemiring` whereas `supportMap (C.evalRoot x) = 0`.
Moreover, `supportMap` fails `(Multiplicative)` on `ℕ × ℕ`. -/
theorem counterexample_cor1_zero_divisors :
    (∀ a b : ℕ × ℕ, a + b = 0 → a = 0 ∧ b = 0) ∧
    ((1 : BoolSemiring) + 1 = 1) ∧
    ∃ (C : AlgCircuit (Fin 2) (fun _ ↦ Bool) (ℕ × ℕ) (Fin 3)),
      C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧ C.IsNodeDeterministic ∧
      C.IsDeterministic ∧
      (∀ x, (C.mapCircuit (supportMap (S := ℕ × ℕ) (S' := BoolSemiring))).evalRoot x ≠
        supportMap (S := ℕ × ℕ) (S' := BoolSemiring) (C.evalRoot x)) := by
  refine ⟨?_, BoolSemiring.one_add_one, ?_⟩
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    have h1 : a₁ + b₁ = 0 := congrArg Prod.fst h
    have h2 : a₂ + b₂ = 0 := congrArg Prod.snd h
    exact ⟨Prod.ext (Nat.eq_zero_of_add_eq_zero_right h1) (Nat.eq_zero_of_add_eq_zero_right h2),
      Prod.ext (Nat.eq_zero_of_add_eq_zero_left h1) (Nat.eq_zero_of_add_eq_zero_left h2)⟩
  · let C : AlgCircuit (Fin 2) (fun _ ↦ Bool) (ℕ × ℕ) (Fin 3) :=
      { kind := fun u ↦
          match u with
          | ⟨0, _⟩ => .input {0} (fun _ ↦ (1, 0)) (fun _ _ _ ↦ rfl)
          | ⟨1, _⟩ => .input {1} (fun _ ↦ (0, 1)) (fun _ _ _ ↦ rfl)
          | ⟨2, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
        rank := fun u ↦ u.1
        root := ⟨2, by omega⟩
        sum_lt := fun u cs hne v hk _ ↦ by fin_cases u <;> cases hk
        prod_lt := fun u l r hk ↦ by
          fin_cases u
          · cases hk
          · cases hk
          · cases hk; exact ⟨by decide, by decide⟩ }
    refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isSmooth_iff]; intro u cs hne hk; fin_cases u <;> cases hk
    · rw [isDecomposable_iff]
      intro u l r hk
      fin_cases u
      · cases hk
      · cases hk
      · cases hk
        have h0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
        have h1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
        rw [h0, h1]
        decide
    · rw [isUnivariate_iff]
      intro u s fn dep hk
      fin_cases u <;> cases hk <;> simp
    · intro u cs hne hk; fin_cases u <;> cases hk
    · rw [isDeterministic_iff, isXDeterministic_iff]
      intro u cs hne hk; fin_cases u <;> cases hk
    · intro x
      have hk2 : C.kind C.root = .prod ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
      have hk0 : C.kind ⟨0, by omega⟩ = .input {0} (fun _ ↦ (1, 0)) (fun _ _ _ ↦ rfl) := rfl
      have hk1 : C.kind ⟨1, by omega⟩ = .input {1} (fun _ ↦ (0, 1)) (fun _ _ _ ↦ rfl) := rfl
      have hevC : C.evalRoot x = (0, 0) := by
        rw [evalRoot_eq, C.eval_prod hk2, C.eval_input hk0, C.eval_input hk1]
        rfl
      have hm2 := C.mapCircuit_kind_prod (supportMap (S := ℕ × ℕ) (S' := BoolSemiring)) hk2
      obtain ⟨_, hm0⟩ := C.mapCircuit_kind_input (supportMap (S := ℕ × ℕ) (S' := BoolSemiring)) hk0
      obtain ⟨_, hm1⟩ := C.mapCircuit_kind_input (supportMap (S := ℕ × ℕ) (S' := BoolSemiring)) hk1
      have hevM : (C.mapCircuit (supportMap (S := ℕ × ℕ) (S' := BoolSemiring))).evalRoot x = 1 := by
        rw [evalRoot_eq, C.mapCircuit_root,
            (C.mapCircuit _).eval_prod hm2,
            (C.mapCircuit _).eval_input hm0,
            (C.mapCircuit _).eval_input hm1,
            mapFn_eq, mapFn_eq,
            supportMap_of_ne_zero (by decide : (1, 0) ≠ (0, 0)),
            supportMap_of_ne_zero (by decide : (0, 1) ≠ (0, 0)),
            one_mul]
      rw [hevM, hevC]
      change (1 : BoolSemiring) ≠ supportMap (S := ℕ × ℕ) (S' := BoolSemiring) 0
      rw [supportMap_zero]
      exact BoolSemiring.one_ne_zero

/-! ## Proposition 1 (`prop:xcompat_properties`) and Literal Counterexample -/

/-- Reachability of node `v` starting from node `a` in a circuit DAG. -/
inductive ReachFrom (C : AlgCircuit ι Dom S N) : N → N → Prop
  | refl (a : N) : ReachFrom C a a
  | sum {a u cs hne v} : ReachFrom C a u → C.kind u = .sum cs hne → v ∈ cs → ReachFrom C a v
  | prod_left {a u l r} : ReachFrom C a u → C.kind u = .prod l r → ReachFrom C a l
  | prod_right {a u l r} : ReachFrom C a u → C.kind u = .prod l r → ReachFrom C a r

private theorem ReachFrom.trans {C : AlgCircuit ι Dom S N} {a b c : N}
    (h1 : C.ReachFrom a b) (h2 : C.ReachFrom b c) : C.ReachFrom a c := by
  induction h2 with
  | refl => exact h1
  | sum _ hk hv ih => exact ReachFrom.sum ih hk hv
  | prod_left _ hk ih => exact ReachFrom.prod_left ih hk
  | prod_right _ hk ih => exact ReachFrom.prod_right ih hk

private theorem reachFrom_root_iff (C : AlgCircuit ι Dom S N) {u : N} :
    C.ReachFrom C.root u ↔ C.Reachable u := by
  constructor
  · intro h
    induction h with
    | refl => exact Reachable.root
    | sum _ hk hv ih => exact Reachable.sum ih hk hv
    | prod_left _ hk ih => exact Reachable.prod_left ih hk
    | prod_right _ hk ih => exact Reachable.prod_right ih hk
  · intro h
    induction h with
    | root => exact ReachFrom.refl C.root
    | sum _ hk hv ih => exact ReachFrom.sum ih hk hv
    | prod_left _ hk ih => exact ReachFrom.prod_left ih hk
    | prod_right _ hk ih => exact ReachFrom.prod_right ih hk

private theorem ReachFrom.scope_subset {C : AlgCircuit ι Dom S N} {a u : N}
    (h : C.ReachFrom a u) : C.scope u ⊆ C.scope a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | sum _ hk hv ih =>
    intro i hi
    exact ih ((C.mem_scope_sum_iff hk).mpr ⟨_, hv, hi⟩)
  | prod_left _ hk ih =>
    intro i hi
    exact ih (by rw [C.scope_prod hk]; exact Finset.mem_union_left _ hi)
  | prod_right _ hk ih =>
    intro i hi
    exact ih (by rw [C.scope_prod hk]; exact Finset.mem_union_right _ hi)

private theorem ReachFrom.cases_head {C : AlgCircuit ι Dom S N} {a u : N}
    (h : C.ReachFrom a u) :
    u = a ∨
    (∃ cs hne, C.kind a = .sum cs hne ∧ ∃ v ∈ cs, C.ReachFrom v u) ∨
    (∃ l r, C.kind a = .prod l r ∧ (C.ReachFrom l u ∨ C.ReachFrom r u)) := by
  induction h with
  | refl => exact Or.inl rfl
  | sum _ hk hv ih =>
    rcases ih with rfl | ⟨cs', hne', hk', w, hw, hwu⟩ | ⟨l, r, hk', hlr⟩
    · exact Or.inr (Or.inl ⟨_, _, hk, _, hv, ReachFrom.refl _⟩)
    · exact Or.inr (Or.inl ⟨cs', hne', hk', w, hw, ReachFrom.sum hwu hk hv⟩)
    · exact Or.inr (Or.inr ⟨l, r, hk', hlr.elim (fun h ↦ Or.inl (ReachFrom.sum h hk hv))
        (fun h ↦ Or.inr (ReachFrom.sum h hk hv))⟩)
  | prod_left _ hk ih =>
    rcases ih with rfl | ⟨cs', hne', hk', w, hw, hwu⟩ | ⟨l', r', hk', hlr⟩
    · exact Or.inr (Or.inr ⟨_, _, hk, Or.inl (ReachFrom.refl _)⟩)
    · exact Or.inr (Or.inl ⟨cs', hne', hk', w, hw, ReachFrom.prod_left hwu hk⟩)
    · exact Or.inr (Or.inr ⟨l', r', hk', hlr.elim (fun h ↦ Or.inl (ReachFrom.prod_left h hk))
        (fun h ↦ Or.inr (ReachFrom.prod_left h hk))⟩)
  | prod_right _ hk ih =>
    rcases ih with rfl | ⟨cs', hne', hk', w, hw, hwu⟩ | ⟨l', r', hk', hlr⟩
    · exact Or.inr (Or.inr ⟨_, _, hk, Or.inr (ReachFrom.refl _)⟩)
    · exact Or.inr (Or.inl ⟨cs', hne', hk', w, hw, ReachFrom.prod_right hwu hk⟩)
    · exact Or.inr (Or.inr ⟨l', r', hk', hlr.elim (fun h ↦ Or.inl (ReachFrom.prod_right h hk))
        (fun h ↦ Or.inr (ReachFrom.prod_right h hk))⟩)

/-- Along any path from `a` to an `X`-splitting product node `u`, there is a first `X`-splitting
product node `p = p₁ × p₂` with `C.scope p ∩ X = C.scope a ∩ X` from which `u` is reachable. -/
private theorem exists_first_split_of_reachFrom (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) {X : Finset ι} {a u l u_r : N}
    (hreach : C.ReachFrom a u) (hku : C.kind u = .prod l u_r) (hsp : C.Splits X l u_r) :
    ∃ p p₁ p₂, C.kind p = .prod p₁ p₂ ∧ C.Splits X p₁ p₂ ∧
      C.scope p ∩ X = C.scope a ∩ X ∧
      (u = p ∨ C.ReachFrom p₁ u ∨ C.ReachFrom p₂ u) := by
  induction a using C.induction_on with
  | h a ih =>
    have hu_nonempty : (C.scope u ∩ X).Nonempty := by
      obtain ⟨v, hv⟩ := ((splits_iff C X l u_r).mp hsp).1
      exact ⟨v, Finset.mem_inter.mpr
        ⟨by rw [C.scope_prod hku]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
         (Finset.mem_inter.mp hv).2⟩⟩
    rcases hreach.cases_head with rfl | ⟨cs, hne, hka, v, hv, hvu⟩ | ⟨l', r', hka, hlr⟩
    · exact ⟨u, l, u_r, hku, hsp, rfl, Or.inl rfl⟩
    · obtain ⟨p, p₁, p₂, hkp, hspp, hscp, htail⟩ :=
        ih v (C.sum_lt a cs hne v hka hv) hvu
      rw [C.scope_child_eq_of_smooth hsm hka hv] at hscp
      exact ⟨p, p₁, p₂, hkp, hspp, hscp, htail⟩
    · by_cases hspa : C.Splits X l' r'
      · exact ⟨a, l', r', hka, hspa, rfl, Or.inr hlr⟩
      · have hlt := C.prod_lt a l' r' hka
        rcases hlr with hlu | hru
        · have hl_ne : (C.scope l' ∩ X).Nonempty :=
            hu_nonempty.mono (Finset.inter_subset_inter_right hlu.scope_subset)
          have hr_emp : C.scope r' ∩ X = ∅ := by
            by_contra hne'
            exact hspa ((splits_iff C X l' r').mpr
              ⟨hl_ne, Finset.nonempty_iff_ne_empty.mpr hne'⟩)
          obtain ⟨p, p₁, p₂, hkp, hspp, hscp, htail⟩ := ih l' hlt.1 hlu
          have hsc_eq : C.scope l' ∩ X = C.scope a ∩ X := by
            rw [C.scope_prod hka, Finset.union_inter_distrib_right, hr_emp, Finset.union_empty]
          exact ⟨p, p₁, p₂, hkp, hspp, hscp.trans hsc_eq, htail⟩
        · have hr_ne : (C.scope r' ∩ X).Nonempty :=
            hu_nonempty.mono (Finset.inter_subset_inter_right hru.scope_subset)
          have hl_emp : C.scope l' ∩ X = ∅ := by
            by_contra hne'
            exact hspa ((splits_iff C X l' r').mpr
              ⟨Finset.nonempty_iff_ne_empty.mpr hne', hr_ne⟩)
          obtain ⟨p, p₁, p₂, hkp, hspp, hscp, htail⟩ := ih r' hlt.2 hru
          have hsc_eq : C.scope r' ∩ X = C.scope a ∩ X := by
            rw [C.scope_prod hka, Finset.union_inter_distrib_right, hl_emp, Finset.empty_union]
          exact ⟨p, p₁, p₂, hkp, hspp, hscp.trans hsc_eq, htail⟩

private theorem split_subset_aux {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N')
    {X X' : Finset ι} (hcmp : C.IsXCompatible C' X) (hX' : X' ⊆ X)
    {u l r : N} (hku : C.kind u = .prod l r) (hspu : C.Splits X' l r)
    {u' l' r' : N'} (hku' : C'.kind u' = .prod l' r') (hspu' : C'.Splits X' l' r')
    (hscu : C.scope u ∩ X' = C'.scope u' ∩ X') :
    ∀ k (a : N) (a' : N'),
      (C.scope a ∩ X).card ≤ k →
      C.scope a ∩ X = C'.scope a' ∩ X →
      C.ReachFrom a u → C'.ReachFrom a' u' →
      C.scope l ∩ X' = C'.scope l' ∩ X' ∧ C.scope r ∩ X' = C'.scope r' ∩ X' := by
  obtain ⟨hsm, hdec, hsm', hdec', _, hprod_cmp⟩ := (isXCompatible_iff C C' X).mp hcmp
  have hspu_p := (splits_iff C X' l r).mp hspu
  have hspu'_p := (splits_iff C' X' l' r').mp hspu'
  have hspuX : C.Splits X l r := (splits_iff C X l r).mpr
    ⟨hspu_p.1.mono (Finset.inter_subset_inter_left hX'),
     hspu_p.2.mono (Finset.inter_subset_inter_left hX')⟩
  have hspu'X : C'.Splits X l' r' := (splits_iff C' X l' r').mpr
    ⟨hspu'_p.1.mono (Finset.inter_subset_inter_left hX'),
     hspu'_p.2.mono (Finset.inter_subset_inter_left hX')⟩
  intro k
  induction k with
  | zero =>
    intro a a' hcard _ hau _
    exfalso
    have hne : (C.scope a ∩ X).Nonempty := by
      obtain ⟨v, hv⟩ := ((splits_iff C X l r).mp hspuX).1
      have hv_u : v ∈ C.scope u := by
        rw [C.scope_prod hku]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1
      exact ⟨v, Finset.mem_inter.mpr ⟨hau.scope_subset hv_u, (Finset.mem_inter.mp hv).2⟩⟩
    exact absurd (Nat.le_zero.mp hcard) (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    intro a a' hcard hsca hau hau'
    obtain ⟨p, p₁, p₂, hkp, hspp, hscp, htail⟩ :=
      C.exists_first_split_of_reachFrom hsm hau hku hspuX
    obtain ⟨p', p'₁, p'₂, hkp', hspp', hscp', htail'⟩ :=
      C'.exists_first_split_of_reachFrom hsm' hau' hku' hspu'X
    have hspp_p := (splits_iff C X p₁ p₂).mp hspp
    have hpeq : C.scope p ∩ X = C'.scope p' ∩ X := hscp.trans (hsca.trans hscp'.symm)
    obtain ⟨h1eq, h2eq⟩ := hprod_cmp p p₁ p₂ hkp hspp p' p'₁ p'₂ hkp' hspp' hpeq
    have hdisj : Disjoint (C.scope p₁ ∩ X) (C.scope p₂ ∩ X) :=
      ((isDecomposable_iff C).mp hdec p p₁ p₂ hkp).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hunion : (C.scope p₁ ∩ X) ∪ (C.scope p₂ ∩ X) = C.scope a ∩ X := by
      rw [← Finset.union_inter_distrib_right, ← C.scope_prod hkp, hscp]
    have hcard_add : (C.scope p₁ ∩ X).card + (C.scope p₂ ∩ X).card = (C.scope a ∩ X).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard1 : (C.scope p₁ ∩ X).card ≤ k := by
      have hpos2 : 0 < (C.scope p₂ ∩ X).card := Finset.card_pos.mpr hspp_p.2
      omega
    have hcard2 : (C.scope p₂ ∩ X).card ≤ k := by
      have hpos1 : 0 < (C.scope p₁ ∩ X).card := Finset.card_pos.mpr hspp_p.1
      omega
    have hcontra_l_r : ¬(C.ReachFrom p₁ u ∧ C'.ReachFrom p'₂ u') := by
      rintro ⟨h1, h2⟩
      obtain ⟨v, hv⟩ := hspu_p.1
      have hv_u : v ∈ C.scope u ∩ X' := Finset.mem_inter.mpr
        ⟨by rw [C.scope_prod hku]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
         (Finset.mem_inter.mp hv).2⟩
      have hv1 : v ∈ C.scope p₁ ∩ X := Finset.mem_inter.mpr
        ⟨h1.scope_subset (Finset.mem_inter.mp hv_u).1, hX' (Finset.mem_inter.mp hv_u).2⟩
      have hv_u' : v ∈ C'.scope u' ∩ X' := hscu ▸ hv_u
      have hv2' : v ∈ C'.scope p'₂ ∩ X := Finset.mem_inter.mpr
        ⟨h2.scope_subset (Finset.mem_inter.mp hv_u').1, hX' (Finset.mem_inter.mp hv_u').2⟩
      exact Finset.disjoint_left.mp hdisj hv1 (h2eq.symm ▸ hv2')
    have hcontra_r_l : ¬(C.ReachFrom p₂ u ∧ C'.ReachFrom p'₁ u') := by
      rintro ⟨h1, h2⟩
      obtain ⟨v, hv⟩ := hspu_p.1
      have hv_u : v ∈ C.scope u ∩ X' := Finset.mem_inter.mpr
        ⟨by rw [C.scope_prod hku]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
         (Finset.mem_inter.mp hv).2⟩
      have hv2 : v ∈ C.scope p₂ ∩ X := Finset.mem_inter.mpr
        ⟨h1.scope_subset (Finset.mem_inter.mp hv_u).1, hX' (Finset.mem_inter.mp hv_u).2⟩
      have hv_u' : v ∈ C'.scope u' ∩ X' := hscu ▸ hv_u
      have hv1' : v ∈ C'.scope p'₁ ∩ X := Finset.mem_inter.mpr
        ⟨h2.scope_subset (Finset.mem_inter.mp hv_u').1, hX' (Finset.mem_inter.mp hv_u').2⟩
      exact Finset.disjoint_left.mp hdisj (h1eq.symm ▸ hv1') hv2
    have hcontra_eq_sub : ∀ (hup : u = p),
        ¬(C'.ReachFrom p'₁ u' ∨ C'.ReachFrom p'₂ u') := by
      intro hup hsub'
      subst hup
      rw [hku] at hkp; cases hkp
      rcases hsub' with h1' | h2'
      · obtain ⟨v, hv⟩ := hspu_p.2
        have hv_u : v ∈ C.scope u ∩ X' := Finset.mem_inter.mpr
          ⟨by rw [C.scope_prod hku]; exact Finset.mem_union_right _ (Finset.mem_inter.mp hv).1,
           (Finset.mem_inter.mp hv).2⟩
        have hv2 : v ∈ C.scope r ∩ X := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, hX' (Finset.mem_inter.mp hv).2⟩
        have hv_u' : v ∈ C'.scope u' ∩ X' := hscu ▸ hv_u
        have hv1' : v ∈ C'.scope p'₁ ∩ X := Finset.mem_inter.mpr
          ⟨h1'.scope_subset (Finset.mem_inter.mp hv_u').1, hX' (Finset.mem_inter.mp hv_u').2⟩
        exact Finset.disjoint_left.mp hdisj (h1eq.symm ▸ hv1') hv2
      · obtain ⟨v, hv⟩ := hspu_p.1
        have hv_u : v ∈ C.scope u ∩ X' := Finset.mem_inter.mpr
          ⟨by rw [C.scope_prod hku]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
           (Finset.mem_inter.mp hv).2⟩
        have hv1 : v ∈ C.scope l ∩ X := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, hX' (Finset.mem_inter.mp hv).2⟩
        have hv_u' : v ∈ C'.scope u' ∩ X' := hscu ▸ hv_u
        have hv2' : v ∈ C'.scope p'₂ ∩ X := Finset.mem_inter.mpr
          ⟨h2'.scope_subset (Finset.mem_inter.mp hv_u').1, hX' (Finset.mem_inter.mp hv_u').2⟩
        exact Finset.disjoint_left.mp hdisj hv1 (h2eq.symm ▸ hv2')
    have hcontra_sub_eq : ∀ (hup' : u' = p'),
        ¬(C.ReachFrom p₁ u ∨ C.ReachFrom p₂ u) := by
      intro hup' hsub
      subst hup'
      rw [hku'] at hkp'; cases hkp'
      rcases hsub with h1 | h2
      · obtain ⟨v, hv⟩ := hspu'_p.2
        have hv_u' : v ∈ C'.scope u' ∩ X' := Finset.mem_inter.mpr
          ⟨by rw [C'.scope_prod hku']; exact Finset.mem_union_right _ (Finset.mem_inter.mp hv).1,
           (Finset.mem_inter.mp hv).2⟩
        have hv2' : v ∈ C'.scope r' ∩ X := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, hX' (Finset.mem_inter.mp hv).2⟩
        have hv_u : v ∈ C.scope u ∩ X' := hscu.symm ▸ hv_u'
        have hv1 : v ∈ C.scope p₁ ∩ X := Finset.mem_inter.mpr
          ⟨h1.scope_subset (Finset.mem_inter.mp hv_u).1, hX' (Finset.mem_inter.mp hv_u).2⟩
        exact Finset.disjoint_left.mp hdisj hv1 (h2eq.symm ▸ hv2')
      · obtain ⟨v, hv⟩ := hspu'_p.1
        have hv_u' : v ∈ C'.scope u' ∩ X' := Finset.mem_inter.mpr
          ⟨by rw [C'.scope_prod hku']; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
           (Finset.mem_inter.mp hv).2⟩
        have hv1' : v ∈ C'.scope l' ∩ X := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, hX' (Finset.mem_inter.mp hv).2⟩
        have hv_u : v ∈ C.scope u ∩ X' := hscu.symm ▸ hv_u'
        have hv2 : v ∈ C.scope p₂ ∩ X := Finset.mem_inter.mpr
          ⟨h2.scope_subset (Finset.mem_inter.mp hv_u).1, hX' (Finset.mem_inter.mp hv_u).2⟩
        exact Finset.disjoint_left.mp hdisj (h1eq.symm ▸ hv1') hv2
    rcases htail with rfl | h1 | h2
    · rcases htail' with rfl | h1' | h2'
      · rw [hku] at hkp; cases hkp
        rw [hku'] at hkp'; cases hkp'
        constructor
        · ext i; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hi1, hi2⟩
            have hiX : i ∈ C'.scope l' ∩ X := h1eq ▸ Finset.mem_inter.mpr ⟨hi1, hX' hi2⟩
            exact ⟨(Finset.mem_inter.mp hiX).1, hi2⟩
          · rintro ⟨hi1, hi2⟩
            have hiX : i ∈ C.scope l ∩ X := h1eq.symm ▸ Finset.mem_inter.mpr ⟨hi1, hX' hi2⟩
            exact ⟨(Finset.mem_inter.mp hiX).1, hi2⟩
        · ext i; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hi1, hi2⟩
            have hiX : i ∈ C'.scope r' ∩ X := h2eq ▸ Finset.mem_inter.mpr ⟨hi1, hX' hi2⟩
            exact ⟨(Finset.mem_inter.mp hiX).1, hi2⟩
          · rintro ⟨hi1, hi2⟩
            have hiX : i ∈ C.scope r ∩ X := h2eq.symm ▸ Finset.mem_inter.mpr ⟨hi1, hX' hi2⟩
            exact ⟨(Finset.mem_inter.mp hiX).1, hi2⟩
      · exact (hcontra_eq_sub rfl (Or.inl h1')).elim
      · exact (hcontra_eq_sub rfl (Or.inr h2')).elim
    · rcases htail' with rfl | h1' | h2'
      · exact (hcontra_sub_eq rfl (Or.inl h1)).elim
      · exact ih p₁ p'₁ hcard1 h1eq h1 h1'
      · exact (hcontra_l_r ⟨h1, h2'⟩).elim
    · rcases htail' with rfl | h1' | h2'
      · exact (hcontra_sub_eq rfl (Or.inr h2)).elim
      · exact (hcontra_r_l ⟨h2, h1'⟩).elim
      · exact ih p₂ p'₂ hcard2 h2eq h2 h2'

/-- **Proposition 1 (Properties of `X`-Compatibility)** (`prop:xcompat_properties`,
`main.tex:509-511`): if two reachable circuits `C, C'` are `X`-compatible, then they are
`X'`-compatible for every subset `X' ⊆ X`. -/
theorem isXCompatible_of_subset {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N')
    (hreach : C.IsReachable) (hreach' : C'.IsReachable)
    {X X' : Finset ι} (hcmp : C.IsXCompatible C' X) (hX' : X' ⊆ X) :
    C.IsXCompatible C' X' := by
  obtain ⟨hsm, hdec, hsm', hdec', hX, _⟩ := (isXCompatible_iff C C' X).mp hcmp
  rw [isReachable_iff] at hreach hreach'
  rw [isXCompatible_iff]
  refine ⟨hsm, hdec, hsm', hdec', hX'.trans hX, ?_⟩
  intro u l r hku hspu u' l' r' hku' hspu' hscu
  have hroot_eq : C.scope C.root ∩ X = C'.scope C'.root ∩ X := by
    have hX1 : X ⊆ C.scope C.root := by rw [← vars_eq]; exact hX.trans Finset.inter_subset_left
    have hX2 : X ⊆ C'.scope C'.root := by rw [← vars_eq]; exact hX.trans Finset.inter_subset_right
    rw [Finset.inter_eq_right.mpr hX1, Finset.inter_eq_right.mpr hX2]
  exact split_subset_aux C C' hcmp hX' hku hspu hku' hspu' hscu
    (C.scope C.root ∩ X).card C.root C'.root le_rfl hroot_eq
    ((C.reachFrom_root_iff).mpr (hreach u)) ((C'.reachFrom_root_iff).mpr (hreach' u'))

/-- **Counterexample to literal Proposition 1 under `IsXCompatibleLiteral`**
(`Formalization Notes` for `prop:xcompat_properties`, `main.tex:493-496, 509-511`):
For the 3-variable circuit `C = (l(0) × l(1)) × l(2)` (which is reachable, smooth,
decomposable, univariate, and literally `{0, 1, 2}`-compatible with itself), `C` is **not**
literally `{0, 1}`-compatible with itself because the outer product node has `{0, 1}`-scope
`{0, 1}` split as `({0, 1}, ∅)` whereas the inner product node splits `{0, 1}` as `({0}, {1})`. -/
theorem counterexample_prop1_literal :
    ∃ (C : AlgCircuit (Fin 3) (fun _ ↦ Bool) ℕ (Fin 5)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsXCompatibleLiteral C ({0, 1, 2} : Finset (Fin 3)) ∧
      ¬C.IsXCompatibleLiteral C ({0, 1} : Finset (Fin 3)) := by
  let C : AlgCircuit (Fin 3) (fun _ ↦ Bool) ℕ (Fin 5) :=
    { kind := fun u ↦
        match u with
        | ⟨0, _⟩ => .input {0} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨1, _⟩ => .input {1} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨2, _⟩ => .input {2} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨3, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
        | ⟨4, _⟩ => .prod ⟨3, by omega⟩ ⟨2, by omega⟩
      rank := fun u ↦ u.1
      root := ⟨4, by omega⟩
      sum_lt := fun u cs hne v hk _ ↦ by fin_cases u <;> cases hk
      prod_lt := fun u l r hk ↦ by
        fin_cases u
        · cases hk
        · cases hk
        · cases hk
        · cases hk; exact ⟨by decide, by decide⟩
        · cases hk; exact ⟨by decide, by decide⟩ }
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hs2 : C.scope ⟨2, by omega⟩ = {2} := C.scope_input (u := ⟨2, by omega⟩) rfl
  have hs3 : C.scope ⟨3, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨3, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, hs0, hs1]
    rfl
  have hs4 : C.scope ⟨4, by omega⟩ = {0, 1, 2} := by
    rw [C.scope_prod (u := ⟨4, by omega⟩) (l := ⟨3, by omega⟩) (r := ⟨2, by omega⟩) rfl, hs3, hs2]
    decide
  have hsm : C.IsSmooth := (isSmooth_iff C).mpr fun u cs hne hk ↦ by fin_cases u <;> cases hk
  have hdec : C.IsDecomposable := (isDecomposable_iff C).mpr fun u l r hk ↦ by
    fin_cases u
    · cases hk
    · cases hk
    · cases hk
    · cases hk; rw [hs0, hs1]; decide
    · cases hk; rw [hs3, hs2]; decide
  refine ⟨C, ?_, hsm, hdec, ?_, ?_, ?_⟩
  · rw [isReachable_iff]
    intro u
    have hr4 : C.Reachable ⟨4, by omega⟩ := Reachable.root
    have hr3 : C.Reachable ⟨3, by omega⟩ := Reachable.prod_left hr4 rfl
    have hr2 : C.Reachable ⟨2, by omega⟩ := Reachable.prod_right hr4 rfl
    have hr0 : C.Reachable ⟨0, by omega⟩ := Reachable.prod_left hr3 rfl
    have hr1 : C.Reachable ⟨1, by omega⟩ := Reachable.prod_right hr3 rfl
    fin_cases u
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  · rw [isUnivariate_iff]
    intro u s fn dep hk
    fin_cases u <;> cases hk <;> simp
  · rw [isXCompatibleLiteral_iff]
    refine ⟨hsm, hdec, hsm, hdec, ?_, ?_⟩
    · rw [Finset.inter_self, vars_eq]; exact le_of_eq hs4.symm
    · intro u l r hk u' l' r' hk' hsc
      fin_cases u <;> cases hk <;> fin_cases u' <;> cases hk'
      · exact ⟨rfl, rfl⟩
      · rw [hs3, hs4] at hsc; exact (by decide : ({0, 1} : Finset (Fin 3)) ∩ {0, 1, 2} ≠
          {0, 1, 2} ∩ {0, 1, 2}) hsc |> False.elim
      · rw [hs4, hs3] at hsc; exact (by decide : ({0, 1, 2} : Finset (Fin 3)) ∩ {0, 1, 2} ≠
          {0, 1} ∩ {0, 1, 2}) hsc |> False.elim
      · exact ⟨rfl, rfl⟩
  · intro hlit
    have hpair := ((isXCompatibleLiteral_iff C C {0, 1}).mp hlit).2.2.2.2.2
      ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ rfl
      ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
      (by rw [hs4, hs3]; decide)
    have hl : C.scope ⟨3, by omega⟩ ∩ ({0, 1} : Finset (Fin 3)) =
        C.scope ⟨0, by omega⟩ ∩ ({0, 1} : Finset (Fin 3)) := hpair.1
    rw [hs3, hs0] at hl
    exact (by decide : ({0, 1} : Finset (Fin 3)) ∩ {0, 1} ≠ {0} ∩ {0, 1}) hl

/-! ## Examples 1–3 (`main.tex:467-472, 569-579`) -/

/-- **Example 1 (Marginal MAP decomposition)** (`main.tex:467-472`):
For a Boolean function `φ(X, Y)` and nonnegative weight function `w(X, Y)`, the marginal MAP
value `max_x ∑_y ⟦φ(x, y)⟧ · w(x, y)` coincides with the compositional expression
`⨁_x τ_{id, P → M} (⨁_y ⟦φ(x, y)⟧_{B → P} ⊗ w(x, y))`. -/
theorem example_mmap_decomposition [∀ i, Fintype (Dom i)]
    (X Y : Finset ι) (φ : (∀ i, Dom i) → BoolSemiring) (w : (∀ i, Dom i) → ℝ≥0)
    (x₀ : ∀ i, Dom i) :
    (aggFn
      (mapFn (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring))
        (aggFn
          (prodFn (mapFn (supportMap (S := BoolSemiring) (S' := ℝ≥0)) φ) w) Y)) X x₀).val =
    Finset.univ.sup fun x : Assign Dom X ↦
      ∑ y : Assign Dom Y,
        supportMap (S := BoolSemiring) (S' := ℝ≥0) (φ (override (override x₀ x) y)) *
          w (override (override x₀ x) y) := by
  rw [aggFn_eq_sum, MaxTimesSemiring.val_sum_eq_sup]
  congr 1
  funext x
  rw [mapFn_eq, aggFn_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [prodFn_eq, mapFn_eq]

/-- **Example 2 (Partition Function and MAP)** (`main.tex:569-573`):
1. For a smooth, decomposable probabilistic circuit `C`, the partition function `∑_v p_C(v)`
   is computed in `O(|C|)` by `aggCircuit C C.vars`.
2. For a smooth, decomposable Boolean circuit `C` (without determinism!), mapping into the
   idempotent max-times semiring `MaxTimesSemiring` via `supportMap` is tractable in `O(|C|)`.
3. For a smooth, decomposable, nodewise-deterministic probabilistic circuit `C`, MAP
   `max_v p_C(v)` is computed in `O(|C|)` by mapping to `MaxTimesSemiring` and aggregating. -/
theorem example_partition_and_map [∀ i, Fintype (Dom i)] :
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N), C.IsSmooth → C.IsDecomposable →
      (∀ x, (C.aggCircuit C.vars).evalRoot x = aggFn C.evalRoot C.vars x) ∧
      (C.aggCircuit C.vars).numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom BoolSemiring N), C.IsSmooth → C.IsDecomposable →
      (∀ x, (C.mapCircuit (supportMap (S := BoolSemiring) (S' := MaxTimesSemiring))).evalRoot x =
        supportMap (S := BoolSemiring) (S' := MaxTimesSemiring) (C.evalRoot x)) ∧
      (C.mapCircuit (supportMap (S := BoolSemiring) (S' := MaxTimesSemiring))).numEdges =
        C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N), C.IsSmooth → C.IsDecomposable → C.IsNodeDeterministic →
      let C' := (C.mapCircuit (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring))).aggCircuit C.vars
      (∀ x, (C'.evalRoot x).val =
        Finset.univ.sup fun v : Assign Dom C.vars ↦ C.evalRoot (override x v)) ∧
      C'.numEdges ≤ C.numEdges) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hsm hdec
    obtain ⟨_, _, _, hev, hsz, _⟩ := C.tractable_aggregation hsm hdec Finset.Subset.rfl
    exact ⟨hev, hsz⟩
  · intro C hsm hdec
    obtain ⟨_, _, _, hev, hsz⟩ := C.support_mapping_tractable (S' := MaxTimesSemiring) hsm hdec
      (Or.inl ⟨fun a b h ↦ (BoolSemiring.add_eq_zero_iff a b).mp h, MaxTimesSemiring.one_add_one⟩)
    exact ⟨hev, hsz⟩
  · intro C hsm hdec hdet
    let τ : ℝ≥0 → MaxTimesSemiring := fun a ↦ ⟨a⟩
    have h0 : τ 0 = 0 := rfl
    have hmul : IsMultiplicative τ := fun _ _ ↦ rfl
    obtain ⟨hsm1, hdec1, hvars1, hev1, hsz1, _⟩ :=
      C.tractable_mapping hsm hdec h0 (Or.inr hdet) (Or.inl hmul)
    have hsub : C.vars ⊆ (C.mapCircuit τ).vars := le_of_eq hvars1.symm
    obtain ⟨_, _, _, hev2, hsz2, _⟩ :=
      (C.mapCircuit τ).tractable_aggregation hsm1 hdec1 hsub
    refine ⟨fun x ↦ ?_, hsz2.trans hsz1.le⟩
    rw [hev2 x, aggFn_eq_sum, MaxTimesSemiring.val_sum_eq_sup]
    congr 1
    funext v
    rw [hev1, mapFn_eq]

/-- **Example 3 (Power Function in Probability and Max-Times Semirings)** (`main.tex:576-579`):
1. For any `β : ℝ`, `powMap β` on `ℝ≥0` is `(Multiplicative)` and hence tractable in `O(|C|)`
   on smooth, decomposable, deterministic probabilistic circuits.
2. For any `β ≥ 0`, the power map on `MaxTimesSemiring` is a semiring homomorphism (both
   `(Additive)` and `(Multiplicative)`), hence tractable in `O(|C|)` on any smooth,
   decomposable max-times circuit without determinism. -/
theorem example_power_function :
    (∀ (β : ℝ) (C : AlgCircuit ι Dom ℝ≥0 N),
      C.IsSmooth → C.IsDecomposable → C.IsNodeDeterministic →
      (∀ x, (C.mapCircuit (powMap β)).evalRoot x = powMap β (C.evalRoot x)) ∧
      (C.mapCircuit (powMap β)).numEdges = C.numEdges) ∧
    (∀ (β : ℝ) (_hβ : 0 ≤ β) (C : AlgCircuit ι Dom MaxTimesSemiring N),
      C.IsSmooth → C.IsDecomposable →
      let τM : MaxTimesSemiring → MaxTimesSemiring := fun a ↦ ⟨powMap β a.val⟩
      (∀ x, (C.mapCircuit τM).evalRoot x = τM (C.evalRoot x)) ∧
      (C.mapCircuit τM).numEdges = C.numEdges) := by
  constructor
  · intro β C hsm hdec hdet
    obtain ⟨_, _, _, hev, hsz, _⟩ :=
      C.tractable_mapping hsm hdec (powMap_zero β) (Or.inr hdet) (Or.inl (powMap_mul β))
    exact ⟨fun x ↦ by simpa only [mapFn_eq] using hev x, hsz⟩
  · intro β hβ C hsm hdec
    let τM : MaxTimesSemiring → MaxTimesSemiring := fun a ↦ ⟨powMap β a.val⟩
    have h0 : τM 0 = 0 := by apply MaxTimesSemiring.ext; exact powMap_zero β
    have hmul : IsMultiplicative τM := fun a b ↦ by
      apply MaxTimesSemiring.ext; exact powMap_mul β a.val b.val
    have hmono : Monotone (powMap β) := by
      intro a b hab
      by_cases ha : a = 0
      · subst ha; rw [powMap_zero]; exact zero_le
      · have hb : b ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ hab) zero_le)
        rw [powMap_of_ne_zero β ha, powMap_of_ne_zero β hb]
        exact NNReal.rpow_le_rpow hab hβ
    have hadd : IsAdditive τM := fun a b ↦ by
      apply MaxTimesSemiring.ext
      exact hmono.map_max
    obtain ⟨_, _, _, hev, hsz, _⟩ :=
      C.tractable_mapping hsm hdec h0 (Or.inl hadd) (Or.inl hmul)
    exact ⟨fun x ↦ by simpa only [mapFn_eq] using hev x, hsz⟩

end AlgCircuit

end Papers.arxiv_2412_05481
