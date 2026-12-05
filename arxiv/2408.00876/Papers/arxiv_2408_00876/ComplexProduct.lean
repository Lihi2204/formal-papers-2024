module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_00876.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Conjugation, Squared Complex PCs (Proposition 1), and Complex Log-Sum-Exp (Appendix B)

This module formalizes:
- **Proposition 1 (`prop:conjugation`, `main.tex:206-208`)**:
  1. Given a smooth and decomposable complex PC `C`, `conjCircuit C` is a smooth and decomposable
     circuit with the exact same DAG (`size = C.size`) computing `star (C.eval x)`.
  2. Given a smooth, structured-decomposable complex PC `C` (with proper internal nodes and
     nonempty input scopes), `squareComplexCircuit C dflt` is a smooth, structured-decomposable
     circuit of quadratic size `≤ 3 * C.size^2 + 2 * C.size` computing
     `star (C.eval x) * C.eval x = ↑‖C.eval x‖^2`.
- **Normalized probability distributions (`main.tex:180, 201-203`)**: `monotoneProb`,
  `squaredRealProb`, `squaredComplexProb`, together with their normalization identities.
- **Appendix B (`apx:logsumexp_complex`, `main.tex:571-580`)**: the numerically stable log-sum-exp
  identity for sums of complex numbers stored in `(log-modulus, argument)` form.

## Main definitions

- `conjCircuit`: complex-conjugate circuit `C̄`.
- `squareComplexCircuit`: squared complex circuit `C^2` computing `star (C.eval x) * C.eval x`.
- `monotoneProb`, `squaredRealProb`, `squaredComplexProb`: induced probability distributions.
- `complexLogSumExpMod`, `complexLogSumExpArg`: Appendix B log-modulus and principal argument.

## Main results

- `conjCircuit_eval`, `conjCircuit_size`, `conjCircuit_isSmooth`, `conjCircuit_isDecomposable`,
  `conjCircuit_isStructuredDecomposable`.
- `squareComplexCircuit_eval`, `squareComplexCircuit_size_le`,
  `squareComplexCircuit_isStructuredDecomposable`.
- `prop_conjugation`: Proposition 1 (`prop:conjugation`, `main.tex:206-208`).
- `complexLogSumExp_spec`, `complexLogSumExpArg_mem_Ioc`: Appendix B (`main.tex:576-580`).
-/

public section

namespace Papers.arxiv_2408_00876

section ComplexConjugation

variable {V : Type*} [DecidableEq V] {Dom : V → Type*}

private abbrev conjCircuitImpl (C : ProbabilisticCircuit ℂ Dom) : ProbabilisticCircuit ℂ Dom :=
  { numNodes := C.numNodes
    nodes := fun i =>
      match C.nodes i with
      | .input sc fn => .input sc (fun a => starRingEnd ℂ (fn a))
      | .prod cs => .prod cs
      | .sum cs => .sum (cs.map (fun p => (starRingEnd ℂ p.1, p.2)))
    root := C.root }

/-- Complex-conjugate probabilistic circuit `C̄` (`main.tex:205-208`), preserving the DAG. -/
def conjCircuit (C : ProbabilisticCircuit ℂ Dom) : ProbabilisticCircuit ℂ Dom :=
  conjCircuitImpl C

private theorem conjCircuit_scopeNode (C : ProbabilisticCircuit ℂ Dom) (i : Fin C.numNodes) :
    (conjCircuitImpl C).scopeNode i = C.scopeNode i := by
  induction h : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst h
    cases hn : C.nodes i with
    | input sc fn =>
      have hn' : (conjCircuitImpl C).nodes i = .input sc (fun a => starRingEnd ℂ (fn a)) := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).scopeNode_input i _ _ hn', C.scopeNode_input i _ _ hn]
    | prod cs =>
      have hn' : (conjCircuitImpl C).nodes i = .prod cs := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).scopeNode_prod i _ hn', C.scopeNode_prod i _ hn]
      apply Finset.biUnion_congr rfl
      intro c _
      exact ih c.1 c.2 ⟨c.1, lt_trans c.2 i.2⟩ rfl
    | sum cs =>
      have hn' : (conjCircuitImpl C).nodes i =
          .sum (cs.map (fun p => (starRingEnd ℂ p.1, p.2))) := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).scopeNode_sum i _ hn', C.scopeNode_sum i _ hn]
      have hmap : (cs.map (fun p => (starRingEnd ℂ p.1, p.2))).map Prod.snd = cs.map Prod.snd := by
        rw [List.map_map]; rfl
      rw [hmap]
      apply Finset.biUnion_congr rfl
      intro c _
      exact ih c.1 c.2 ⟨c.1, lt_trans c.2 i.2⟩ rfl

/-- `conjCircuit C` has the same root scope as `C`. -/
theorem conjCircuit_scope (C : ProbabilisticCircuit ℂ Dom) :
    (conjCircuit C).scope = C.scope := by
  change (conjCircuitImpl C).scope = C.scope
  rw [ProbabilisticCircuit.scope_eq_scopeNode_root, ProbabilisticCircuit.scope_eq_scopeNode_root]
  exact conjCircuit_scopeNode C C.root

private theorem conjCircuit_evalNode (C : ProbabilisticCircuit ℂ Dom) (x : ∀ v : V, Dom v)
    (i : Fin C.numNodes) :
    (conjCircuitImpl C).evalNode x i = starRingEnd ℂ (C.evalNode x i) := by
  induction h : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst h
    cases hn : C.nodes i with
    | input sc fn =>
      have hn' : (conjCircuitImpl C).nodes i = .input sc (fun a => starRingEnd ℂ (fn a)) := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).evalNode_input x i _ _ hn', C.evalNode_input x i _ _ hn]
    | prod cs =>
      have hn' : (conjCircuitImpl C).nodes i = .prod cs := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).evalNode_prod x i _ hn', C.evalNode_prod x i _ hn, map_list_prod,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      exact ih c.1 c.2 ⟨c.1, lt_trans c.2 i.2⟩ rfl
    | sum cs =>
      have hn' : (conjCircuitImpl C).nodes i =
          .sum (cs.map (fun p => (starRingEnd ℂ p.1, p.2))) := by
        dsimp [conjCircuitImpl]; rw [hn]
      rw [(conjCircuitImpl C).evalNode_sum x i _ hn', C.evalNode_sum x i _ hn, map_list_sum,
        List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp only [Function.comp_apply]
      rw [map_mul, ih p.2.1 p.2.2 ⟨p.2.1, lt_trans p.2.2 i.2⟩ rfl]

/-- `conjCircuit C` computes `star (C.eval x)`. -/
theorem conjCircuit_eval (C : ProbabilisticCircuit ℂ Dom) (x : ∀ v : V, Dom v) :
    (conjCircuit C).eval x = starRingEnd ℂ (C.eval x) := by
  change (conjCircuitImpl C).eval x = _
  rw [ProbabilisticCircuit.eval_eq_evalNode_root, ProbabilisticCircuit.eval_eq_evalNode_root]
  exact conjCircuit_evalNode C x C.root

/-- `conjCircuit C` has the exact same size as `C`. -/
theorem conjCircuit_size (C : ProbabilisticCircuit ℂ Dom) :
    (conjCircuit C).size = C.size := by
  change (conjCircuitImpl C).size = C.size
  rw [ProbabilisticCircuit.size_eq_sum_outDegree, ProbabilisticCircuit.size_eq_sum_outDegree]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [conjCircuitImpl]
  cases C.nodes i <;> simp

/-- `conjCircuit` preserves smoothness. -/
theorem conjCircuit_isSmooth (C : ProbabilisticCircuit ℂ Dom) (h : C.IsSmooth) :
    (conjCircuit C).IsSmooth := by
  change (conjCircuitImpl C).IsSmooth
  rw [ProbabilisticCircuit.isSmooth_iff]
  intro i cs' hn' c' hc'
  dsimp only [conjCircuitImpl] at hn'
  cases hn : C.nodes i with
  | input sc fn => rw [hn] at hn'; cases hn'
  | prod cs => rw [hn] at hn'; cases hn'
  | sum cs =>
    rw [hn] at hn'; cases hn'
    rcases List.mem_map.mp hc' with ⟨p, hp, rfl⟩
    rw [conjCircuit_scopeNode, conjCircuit_scopeNode]
    exact h.apply hn (c := p) hp

/-- `conjCircuit` preserves decomposability. -/
theorem conjCircuit_isDecomposable (C : ProbabilisticCircuit ℂ Dom) (h : C.IsDecomposable) :
    (conjCircuit C).IsDecomposable := by
  change (conjCircuitImpl C).IsDecomposable
  rw [ProbabilisticCircuit.isDecomposable_iff]
  intro i cs' hn'
  dsimp only [conjCircuitImpl] at hn'
  cases hn : C.nodes i with
  | input sc fn => rw [hn] at hn'; cases hn'
  | sum cs => rw [hn] at hn'; cases hn'
  | prod cs =>
    rw [hn] at hn'; cases hn'
    exact (h.apply hn).imp (fun {c₁ c₂} hdisj => by
      rw [conjCircuit_scopeNode, conjCircuit_scopeNode]
      exact hdisj)

/-- `conjCircuit` preserves structured decomposability. -/
theorem conjCircuit_isStructuredDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (h : C.IsStructuredDecomposable) :
    (conjCircuit C).IsStructuredDecomposable := by
  change (conjCircuitImpl C).IsStructuredDecomposable
  refine ⟨conjCircuit_isSmooth C h.smooth, conjCircuit_isDecomposable C h.decomposable, ?_⟩
  intro i j cs₁ cs₂ hn₁' hn₂' hsc
  dsimp only [conjCircuitImpl] at hn₁' hn₂'
  cases hn₁ : C.nodes i with
  | input _ _ => rw [hn₁] at hn₁'; cases hn₁'
  | sum _ => rw [hn₁] at hn₁'; cases hn₁'
  | prod cs₁' =>
    rw [hn₁] at hn₁'; cases hn₁'
    cases hn₂ : C.nodes j with
    | input _ _ => rw [hn₂] at hn₂'; cases hn₂'
    | sum _ => rw [hn₂] at hn₂'; cases hn₂'
    | prod cs₂' =>
      rw [hn₂] at hn₂'; cases hn₂'
      rw [conjCircuit_scopeNode, conjCircuit_scopeNode] at hsc
      have hpeq := h.structured i j cs₁ cs₂ hn₁ hn₂ hsc
      ext S
      rw [(conjCircuitImpl C).mem_prodChildScopes_iff, (conjCircuitImpl C).mem_prodChildScopes_iff]
      simp only [conjCircuit_scopeNode]
      simpa [C.mem_prodChildScopes_iff] using Finset.ext_iff.mp hpeq S

end ComplexConjugation

section SquaredComplexCircuit

variable {V : Type*} [DecidableEq V] {Dom : V → Type*}

/-- Every reachable node has a nonempty scope when reachable inputs are nonempty and internal nodes
are proper. -/
theorem reachable_scopeNode_nonempty (C : ProbabilisticCircuit ℂ Dom)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty) :
    ∀ u : Fin C.numNodes, C.IsReachable u → (C.scopeNode u).Nonempty := by
  intro u
  induction h : u.1 using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    subst h
    intro hreach
    cases hn : C.nodes u with
    | input sc fn =>
      rw [C.scopeNode_input u sc fn hn]
      exact hne_in u sc fn hreach hn
    | prod cs =>
      have hlen : 2 ≤ cs.length :=
        (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).2 u cs hn
      cases cs with
      | nil => simp at hlen
      | cons c tail =>
        have hch : C.IsReachable ⟨c.1, lt_trans c.2 u.2⟩ :=
          C.isReachable_tail hreach ((C.isChild_prod_iff hn).mpr
            ⟨c, List.mem_cons_self, rfl⟩)
        obtain ⟨v, hv⟩ := ih c.1 c.2 ⟨c.1, lt_trans c.2 u.2⟩ rfl hch
        rw [C.scopeNode_prod u _ hn]
        exact ⟨v, Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr List.mem_cons_self, hv⟩⟩
    | sum cs =>
      have hne : cs ≠ [] :=
        (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u cs hn
      cases cs with
      | nil => exact (hne rfl).elim
      | cons p tail =>
        have hch : C.IsReachable ⟨p.2.1, lt_trans p.2.2 u.2⟩ :=
          C.isReachable_tail hreach ((C.isChild_sum_iff hn).mpr
            ⟨p, List.mem_cons_self, rfl⟩)
        obtain ⟨v, hv⟩ := ih p.2.1 p.2.2 ⟨p.2.1, lt_trans p.2.2 u.2⟩ rfl hch
        rw [C.scopeNode_sum u _ hn]
        exact ⟨v, Finset.mem_biUnion.mpr ⟨p.2, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, List.mem_cons_self, rfl⟩), hv⟩⟩

-- A pairwise-disjoint list of nonempty-scoped items has no duplicates and injective scope map.
omit [DecidableEq V] in
private theorem list_nodup_and_scope_inj {α : Type*} (f : α → Finset V) (l : List α)
    (hpw : l.Pairwise (fun a b => Disjoint (f a) (f b)))
    (hne : ∀ a ∈ l, (f a).Nonempty) :
    l.Nodup ∧ ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hnd, hinj⟩ := ih hpw.2 (fun a ha => hne a (List.mem_cons_of_mem x ha))
    have hnot_eq : ∀ y ∈ xs, f x ≠ f y := by
      intro y hy heq
      have hd : Disjoint (f x) (f x) := heq ▸ hpw.1 y hy
      have hempty : f x = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp hd
      exact (hne x List.mem_cons_self).ne_empty hempty
    constructor
    · refine List.nodup_cons.mpr ⟨fun hx => hnot_eq x hx rfl, hnd⟩
    · intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnot_eq b hb' heq).elim
      · exact (hnot_eq a ha' heq.symm).elim
      · exact hinj a ha' b hb' heq

/-- Index of the pair `(u₁, u₂)` inside `Fin (C.numNodes * C.numNodes)`. -/
private abbrev pairIdx (C : ProbabilisticCircuit ℂ Dom) (u₁ u₂ : Fin C.numNodes) :
    Fin (C.numNodes * C.numNodes) :=
  ⟨u₁.1 * C.numNodes + u₂.1, by
    have h1 : u₁.1 + 1 ≤ C.numNodes := u₁.2
    have h2 : (u₁.1 + 1) * C.numNodes ≤ C.numNodes * C.numNodes :=
      Nat.mul_le_mul_right _ h1
    linarith [u₂.2]⟩

private theorem pairIdx_lt_of_left {M : ℕ} {u₁ u₂ : Fin M} (c₁ : Fin u₁.1) (u₂' : Fin M) :
    c₁.1 * M + u₂'.1 < u₁.1 * M + u₂.1 := by
  have h1 : c₁.1 + 1 ≤ u₁.1 := c₁.2
  have h2 : (c₁.1 + 1) * M ≤ u₁.1 * M := Nat.mul_le_mul_right M h1
  linarith [u₂'.2]

private theorem pairIdx_lt_of_right {M : ℕ} {u₁ u₂ : Fin M} (c₂ : Fin u₂.1) :
    u₁.1 * M + c₂.1 < u₁.1 * M + u₂.1 := by
  linarith [c₂.2]

/-- Matching child-pair list for two product nodes `(u₁, u₂)` in `squareComplexCircuit`. -/
private def matchProdPairs (C : ProbabilisticCircuit ℂ Dom)
    (u₁ u₂ : Fin C.numNodes) (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1)) :
    List (Fin (u₁.1 * C.numNodes + u₂.1)) :=
  cs₁.filterMap (fun c₁ =>
    (cs₂.find? (fun c₂ =>
      decide (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))).map
      (fun c₂ =>
        ⟨c₁.1 * C.numNodes + c₂.1, pairIdx_lt_of_left c₁ ⟨c₂.1, lt_trans c₂.2 u₂.2⟩⟩))

/-- Pair-node specification at `(u₁, u₂)` directly (independent of `div`/`mod` decoding). -/
private noncomputable def squareComplexPairNode (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v) (u₁ u₂ : Fin C.numNodes) :
    NodeKind ℂ Dom (u₁.1 * C.numNodes + u₂.1) := by
  classical
  exact if hact : C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂ then
    match C.nodes u₁, C.nodes u₂ with
    | .input sc₁ fn₁, .input sc₂ fn₂ =>
      if hsc : sc₁ = sc₂ then
        .input sc₁ (fun a => fn₁ a * starRingEnd ℂ (fn₂ (fun v => a ⟨v.1, hsc ▸ v.2⟩)))
      else
        .input ∅ (fun _ => 0)
    | .input sc₁ fn₁, .prod _ =>
      .input sc₁ (fun a => fn₁ a * starRingEnd ℂ (C.evalNode (extendAssignment dflt a) u₂))
    | .prod _, .input sc₂ fn₂ =>
      .input sc₂ (fun a => C.evalNode (extendAssignment dflt a) u₁ * starRingEnd ℂ (fn₂ a))
    | .prod cs₁, .prod cs₂ =>
      .prod (matchProdPairs C u₁ u₂ cs₁ cs₂)
    | .sum cs₁, .sum cs₂ =>
      .sum (cs₁.flatMap (fun p₁ => cs₂.map (fun p₂ =>
        (p₁.1 * starRingEnd ℂ p₂.1,
          ⟨p₁.2.1 * C.numNodes + p₂.2.1,
            pairIdx_lt_of_left p₁.2 ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩⟩))))
    | .sum cs₁, .input _ _ =>
      .sum (cs₁.map (fun p₁ => (p₁.1, ⟨p₁.2.1 * C.numNodes + u₂.1,
        pairIdx_lt_of_left p₁.2 u₂⟩)))
    | .sum cs₁, .prod _ =>
      .sum (cs₁.map (fun p₁ => (p₁.1, ⟨p₁.2.1 * C.numNodes + u₂.1,
        pairIdx_lt_of_left p₁.2 u₂⟩)))
    | .input _ _, .sum cs₂ =>
      .sum (cs₂.map (fun p₂ => (starRingEnd ℂ p₂.1, ⟨u₁.1 * C.numNodes + p₂.2.1,
        pairIdx_lt_of_right p₂.2⟩)))
    | .prod _, .sum cs₂ =>
      .sum (cs₂.map (fun p₂ => (starRingEnd ℂ p₂.1, ⟨u₁.1 * C.numNodes + p₂.2.1,
        pairIdx_lt_of_right p₂.2⟩)))
  else
    .input ∅ (fun _ => 0)

/-- Node specification for `squareComplexCircuit C dflt` at encoded index `i`. -/
private noncomputable def squareComplexNode (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v) (i : Fin (C.numNodes * C.numNodes)) :
    NodeKind ℂ Dom i.1 :=
  have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
  let u₁ : Fin C.numNodes := ⟨i.1 / C.numNodes, Nat.div_lt_of_lt_mul i.2⟩
  let u₂ : Fin C.numNodes := ⟨i.1 % C.numNodes, Nat.mod_lt _ hM⟩
  have hidx : u₁.1 * C.numNodes + u₂.1 = i.1 := by
    have hdiv := Nat.div_add_mod i.1 C.numNodes
    dsimp only [u₁, u₂]; linarith [mul_comm (i.1 / C.numNodes) C.numNodes]
  hidx ▸ squareComplexPairNode C dflt u₁ u₂

/-- Internal implementation of `squareComplexCircuit` (kept private and reducible for transparent
`numNodes` projection within this module). -/
private noncomputable abbrev squareComplexCircuitImpl (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v) : ProbabilisticCircuit ℂ Dom :=
  { numNodes := C.numNodes * C.numNodes
    nodes := squareComplexNode C dflt
    root := pairIdx C C.root C.root }

/-- Squared complex probabilistic circuit `C^2` (`prop:conjugation`, `main.tex:206-208`) computing
`f_C(x) * star (f_C(x)) = ↑‖f_C(x)‖^2` with quadratic size `≤ 3 * |C|^2 + 2 * |C|`. -/
noncomputable def squareComplexCircuit (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v) :
    ProbabilisticCircuit ℂ Dom :=
  squareComplexCircuitImpl C dflt

private theorem pairIdx_div_mod (C : ProbabilisticCircuit ℂ Dom) (u₁ u₂ : Fin C.numNodes) :
    (pairIdx C u₁ u₂).1 / C.numNodes = u₁.1 ∧ (pairIdx C u₁ u₂).1 % C.numNodes = u₂.1 := by
  have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
  dsimp only [pairIdx]
  constructor
  · rw [mul_comm u₁.1 C.numNodes, Nat.mul_add_div hM, Nat.div_eq_of_lt u₂.2, add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.2]

private theorem squareComplexNode_pairIdx (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v) (u₁ u₂ : Fin C.numNodes) :
    (squareComplexCircuitImpl C dflt).nodes (pairIdx C u₁ u₂) =
      squareComplexPairNode C dflt u₁ u₂ := by
  change squareComplexNode C dflt (pairIdx C u₁ u₂) = _
  unfold squareComplexNode
  dsimp only
  have hdiv := pairIdx_div_mod C u₁ u₂
  generalize_proofs hp1 hp2 hp3
  revert hp1 hp2 hp3
  rw [hdiv.1, hdiv.2]
  intro hp1 hp2 hp3
  rfl

/-- Matching helper for two reachable product nodes with the same scope. -/
private theorem matchProdPairs_spec (C : ProbabilisticCircuit ℂ Dom)
    (hstruct : C.IsStructuredDecomposable)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (u₁ u₂ : Fin C.numNodes) (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂)
    (hsc : C.scopeNode u₁ = C.scopeNode u₂)
    (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1))
    (hn₁ : C.nodes u₁ = .prod cs₁) (hn₂ : C.nodes u₂ = .prod cs₂) :
    ∃ (matchFn : Fin u₁.1 → Fin u₂.1),
      (∀ c₁ ∈ cs₁, matchFn c₁ ∈ cs₂ ∧
        C.scopeNode ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ =
          C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩) ∧
      (∀ c₂ ∈ cs₂, ∃! c₁, c₁ ∈ cs₁ ∧ matchFn c₁ = c₂) ∧
      cs₁.Nodup ∧ cs₂.Nodup ∧
      matchProdPairs C u₁ u₂ cs₁ cs₂ =
        cs₁.map (fun c₁ =>
          ⟨c₁.1 * C.numNodes + (matchFn c₁).1,
            pairIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩⟩) := by
  have hpw₁ := hstruct.decomposable.apply hn₁
  have hpw₂ := hstruct.decomposable.apply hn₂
  have hne₁ : ∀ c ∈ cs₁, (C.scopeNode ⟨c.1, lt_trans c.2 u₁.2⟩).Nonempty := fun c hc =>
    reachable_scopeNode_nonempty C hproper hne_in _
      (C.isReachable_tail hr₁ ((C.isChild_prod_iff hn₁).mpr ⟨c, hc, rfl⟩))
  have hne₂ : ∀ c ∈ cs₂, (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩).Nonempty := fun c hc =>
    reachable_scopeNode_nonempty C hproper hne_in _
      (C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨c, hc, rfl⟩))
  obtain ⟨hnd₁, hinj₁⟩ := list_nodup_and_scope_inj
    (fun c : Fin u₁.1 => C.scopeNode ⟨c.1, lt_trans c.2 u₁.2⟩) cs₁ hpw₁ hne₁
  obtain ⟨hnd₂, hinj₂⟩ := list_nodup_and_scope_inj
    (fun c : Fin u₂.1 => C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩) cs₂ hpw₂ hne₂
  have hpeq := hstruct.structured u₁ u₂ cs₁ cs₂ hn₁ hn₂ hsc
  have hfind : ∀ c₁ ∈ cs₁, ∃ c₂ ∈ cs₂,
      cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩)) = some c₂ ∧
      C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ = C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ := by
    intro c₁ hc₁
    have hmem : C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ ∈ C.prodChildScopes cs₂ := by
      rw [← hpeq, C.mem_prodChildScopes_iff]
      exact ⟨c₁, hc₁, rfl⟩
    rcases (C.mem_prodChildScopes_iff).mp hmem with ⟨c₂', hc₂', hsc'⟩
    have hsome : (cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))).isSome :=
      List.find?_isSome.mpr ⟨c₂', hc₂', decide_eq_true hsc'⟩
    cases hopt : cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩)) with
    | none => rw [hopt] at hsome; simp at hsome
    | some c₂ =>
      have hpred := List.find?_some hopt
      exact ⟨c₂, List.mem_of_find?_eq_some hopt, rfl, of_decide_eq_true hpred⟩
  have hne_cs₂ : cs₂.length ≠ 0 := by
    have := (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).2 u₂ cs₂ hn₂; omega
  have hdef_c₂ : Fin u₂.1 := match cs₂, hne_cs₂ with | c :: _, _ => c
  let matchFn : Fin u₁.1 → Fin u₂.1 := fun c₁ =>
    (cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
      C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))).getD hdef_c₂
  refine ⟨matchFn, ?_, ?_, hnd₁, hnd₂, ?_⟩
  · intro c₁ hc₁
    obtain ⟨c₂, hc₂, hopt, hsc_eq⟩ := hfind c₁ hc₁
    have hm : matchFn c₁ = c₂ := by simp [matchFn, hopt]
    rw [hm]; exact ⟨hc₂, hsc_eq⟩
  · intro c₂ hc₂
    have hmem : C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ ∈ C.prodChildScopes cs₁ := by
      rw [hpeq, C.mem_prodChildScopes_iff]
      exact ⟨c₂, hc₂, rfl⟩
    rcases (C.mem_prodChildScopes_iff).mp hmem with ⟨c₁, hc₁, hsc₁⟩
    obtain ⟨c₂', hc₂', hopt, hsc₂'⟩ := hfind c₁ hc₁
    have hc₂_eq : c₂' = c₂ := hinj₂ c₂' hc₂' c₂ hc₂ (hsc₂'.trans hsc₁)
    refine ⟨c₁, ⟨hc₁, by simp [matchFn, hopt, hc₂_eq]⟩, ?_⟩
    rintro c₁' ⟨hc₁', hmeq⟩
    obtain ⟨c₂'', hc₂'', hopt'', hsc₂''⟩ := hfind c₁' hc₁'
    have hmeq' : c₂'' = c₂ := by simpa [matchFn, hopt''] using hmeq
    subst hmeq'
    exact hinj₁ c₁' hc₁' c₁ hc₁ (hsc₂''.symm.trans hsc₁.symm)
  · unfold matchProdPairs
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro c₁ hc₁
    obtain ⟨c₂, _, hopt, _⟩ := hfind c₁ hc₁
    simp [matchFn, hopt]

private theorem list_mul_sum {α : Type*} (a : ℂ) (l : List α) (f : α → ℂ) :
    a * (l.map f).sum = (l.map (fun x => a * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem list_sum_mul {α : Type*} (l : List α) (f : α → ℂ) (a : ℂ) :
    (l.map f).sum * a = (l.map (fun x => f x * a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Active pair scope and evaluation invariants for `squareComplexCircuitImpl C dflt`. -/
private theorem squareComplexCircuit_scope_and_eval (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty) :
    ∀ (u₁ u₂ : Fin C.numNodes),
      C.IsReachable u₁ → C.IsReachable u₂ → C.scopeNode u₁ = C.scopeNode u₂ →
      (squareComplexCircuitImpl C dflt).scopeNode (pairIdx C u₁ u₂) = C.scopeNode u₁ ∧
      ∀ x, (squareComplexCircuitImpl C dflt).evalNode x (pairIdx C u₁ u₂) =
        C.evalNode x u₁ * starRingEnd ℂ (C.evalNode x u₂) := by
  let S := squareComplexCircuitImpl C dflt
  intro u₁ u₂
  induction h : (pairIdx C u₁ u₂).1 using Nat.strong_induction_on generalizing u₁ u₂ with
  | ind k ih =>
    intro hr₁ hr₂ hsc
    have hact : C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂ :=
      ⟨hr₁, hr₂, hsc⟩
    have hnode_eq : S.nodes (pairIdx C u₁ u₂) = squareComplexPairNode C dflt u₁ u₂ :=
      squareComplexNode_pairIdx C dflt u₁ u₂
    unfold squareComplexPairNode at hnode_eq
    simp only [hact, and_self, ↓reduceDIte] at hnode_eq
    cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
    · -- (input, input)
      rename_i sc₁ fn₁ sc₂ fn₂
      have hsc12 : sc₁ = sc₂ := by
        rw [← C.scopeNode_input u₁ sc₁ fn₁ hn₁, ← C.scopeNode_input u₂ sc₂ fn₂ hn₂]
        exact hsc
      simp only [hn₁, hn₂, hsc12, ↓reduceDIte] at hnode_eq
      constructor
      · rw [S.scopeNode_input _ _ _ hnode_eq, C.scopeNode_input u₁ _ _ hn₁]
      · intro x
        rw [S.evalNode_input x _ _ _ hnode_eq, C.evalNode_input x u₁ _ _ hn₁,
          C.evalNode_input x u₂ _ _ hn₂]
    · -- (input, prod)
      rename_i sc₁ fn₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      constructor
      · rw [S.scopeNode_input _ _ _ hnode_eq, C.scopeNode_input u₁ _ _ hn₁]
      · intro x
        rw [S.evalNode_input x _ _ _ hnode_eq, C.evalNode_input x u₁ _ _ hn₁]
        congr 1; congr 1
        apply C.evalNode_congr
        intro v hv
        have hv' : v ∈ sc₁ := by rw [← C.scopeNode_input u₁ sc₁ fn₁ hn₁, hsc]; exact hv
        exact extendAssignment_of_mem dflt _ hv'
    · -- (input, sum)
      rename_i sc₁ fn₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      have hch : ∀ p₂ ∈ cs₂,
          S.scopeNode (pairIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) = C.scopeNode u₁ ∧
          ∀ x, S.evalNode x (pairIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) =
            C.evalNode x u₁ * starRingEnd ℂ (C.evalNode x ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) := by
        intro p₂ hp₂
        have hr₂' : C.IsReachable ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩)
        have hsc' : C.scopeNode u₁ = C.scopeNode ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          hsc.trans (hstruct.smooth.apply hn₂ hp₂).symm
        exact ih _ (h ▸ pairIdx_lt_of_right p₂.2) u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩
          rfl hr₁ hr₂' hsc'
      constructor
      · rw [S.scopeNode_sum _ _ hnode_eq]
        have hne_cs₂ : cs₂ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₂ cs₂ hn₂
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨c, ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩, hv⟩
          exact (hch p₂ hp₂).1 ▸ hv
        · intro hv
          cases cs₂ with
          | nil => exact (hne_cs₂ rfl).elim
          | cons p₂ _ =>
            exact ⟨⟨u₁.1 * C.numNodes + p₂.2.1, pairIdx_lt_of_right p₂.2⟩,
              ⟨_, ⟨p₂, List.mem_cons_self, rfl⟩, rfl⟩,
              (hch p₂ List.mem_cons_self).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_sum x _ _ hnode_eq, C.evalNode_sum x u₂ cs₂ hn₂, map_list_sum,
          List.map_map, List.map_map, list_mul_sum]
        congr 1
        apply List.map_congr_left
        intro p₂ hp₂
        dsimp only [Function.comp_apply]
        rw [(hch p₂ hp₂).2 x, map_mul]
        ring
    · -- (prod, input)
      rename_i cs₁ sc₂ fn₂
      simp only [hn₁, hn₂] at hnode_eq
      constructor
      · rw [S.scopeNode_input _ _ _ hnode_eq, ← C.scopeNode_input u₂ sc₂ fn₂ hn₂, hsc]
      · intro x
        rw [S.evalNode_input x _ _ _ hnode_eq, C.evalNode_input x u₂ _ _ hn₂]
        congr 1
        apply C.evalNode_congr
        intro v hv
        have hv' : v ∈ sc₂ := by rw [← C.scopeNode_input u₂ sc₂ fn₂ hn₂, ← hsc]; exact hv
        exact extendAssignment_of_mem dflt _ hv'
    · -- (prod, prod)
      rename_i cs₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      obtain ⟨matchFn, hmatch, hbij, hnd₁, hnd₂, hlist⟩ :=
        matchProdPairs_spec C hstruct hproper hne_in u₁ u₂ hr₁ hr₂ hsc cs₁ cs₂ hn₁ hn₂
      have hch : ∀ c₁ ∈ cs₁,
          S.scopeNode (pairIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) =
            C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ ∧
          ∀ x, S.evalNode x (pairIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) =
            C.evalNode x ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ *
              starRingEnd ℂ (C.evalNode x ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) := by
        intro c₁ hc₁
        obtain ⟨hm₂, hmsc⟩ := hmatch c₁ hc₁
        have hr₁' : C.IsReachable ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_prod_iff hn₁).mpr ⟨c₁, hc₁, rfl⟩)
        have hr₂' : C.IsReachable ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨matchFn c₁, hm₂, rfl⟩)
        exact ih _ (h ▸ pairIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩)
          _ _ rfl hr₁' hr₂' hmsc.symm
      constructor
      · rw [S.scopeNode_prod _ _ hnode_eq, C.scopeNode_prod u₁ cs₁ hn₁, hlist]
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨c, ⟨c₁, hc₁, rfl⟩, hv⟩
          exact ⟨c₁, hc₁, (hch c₁ hc₁).1 ▸ hv⟩
        · rintro ⟨c₁, hc₁, hv⟩
          exact ⟨⟨c₁.1 * C.numNodes + (matchFn c₁).1,
            pairIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩⟩,
            ⟨c₁, hc₁, rfl⟩, (hch c₁ hc₁).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_prod x _ _ hnode_eq, C.evalNode_prod x u₁ cs₁ hn₁,
          C.evalNode_prod x u₂ cs₂ hn₂, hlist, List.map_map, map_list_prod, List.map_map]
        have hlist_eval :
            (cs₁.map (fun c₁ => S.evalNode x (pairIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩))).prod =
            (cs₁.map (fun c₁ => C.evalNode x ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ *
              starRingEnd ℂ
                (C.evalNode x ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩))).prod := by
          congr 1
          apply List.map_congr_left
          intro c₁ hc₁
          exact (hch c₁ hc₁).2 x
        change (cs₁.map (fun c₁ => S.evalNode x (pairIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩))).prod = _
        rw [hlist_eval, ← List.prod_toFinset _ hnd₁, ← List.prod_toFinset _ hnd₁,
          ← List.prod_toFinset _ hnd₂, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun c₁ _ => matchFn c₁) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro c₁ hc₁; exact List.mem_toFinset.mpr (hmatch c₁ (List.mem_toFinset.mp hc₁)).1
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁' := List.mem_toFinset.mp ha₁
          have ha₂' := List.mem_toFinset.mp ha₂
          obtain ⟨c, _, huniq⟩ := hbij (matchFn a₁) (hmatch a₁ ha₁').1
          exact (huniq a₁ ⟨ha₁', rfl⟩).trans (huniq a₂ ⟨ha₂', heq.symm⟩).symm
        · intro c₂ hc₂
          obtain ⟨c₁, ⟨hc₁, hm⟩, _⟩ := hbij c₂ (List.mem_toFinset.mp hc₂)
          exact ⟨c₁, List.mem_toFinset.mpr hc₁, hm⟩
    · -- (prod, sum)
      rename_i cs₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      have hch : ∀ p₂ ∈ cs₂,
          S.scopeNode (pairIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) = C.scopeNode u₁ ∧
          ∀ x, S.evalNode x (pairIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) =
            C.evalNode x u₁ * starRingEnd ℂ (C.evalNode x ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) := by
        intro p₂ hp₂
        have hr₂' : C.IsReachable ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩)
        have hsc' : C.scopeNode u₁ = C.scopeNode ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          hsc.trans (hstruct.smooth.apply hn₂ hp₂).symm
        exact ih _ (h ▸ pairIdx_lt_of_right p₂.2) u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩
          rfl hr₁ hr₂' hsc'
      constructor
      · rw [S.scopeNode_sum _ _ hnode_eq]
        have hne_cs₂ : cs₂ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₂ cs₂ hn₂
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨c, ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩, hv⟩
          exact (hch p₂ hp₂).1 ▸ hv
        · intro hv
          cases cs₂ with
          | nil => exact (hne_cs₂ rfl).elim
          | cons p₂ _ =>
            exact ⟨⟨u₁.1 * C.numNodes + p₂.2.1, pairIdx_lt_of_right p₂.2⟩,
              ⟨_, ⟨p₂, List.mem_cons_self, rfl⟩, rfl⟩,
              (hch p₂ List.mem_cons_self).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_sum x _ _ hnode_eq, C.evalNode_sum x u₂ cs₂ hn₂, map_list_sum,
          List.map_map, List.map_map, list_mul_sum]
        congr 1
        apply List.map_congr_left
        intro p₂ hp₂
        dsimp only [Function.comp_apply]
        rw [(hch p₂ hp₂).2 x, map_mul]
        ring
    · -- (sum, input)
      rename_i cs₁ sc₂ fn₂
      simp only [hn₁, hn₂] at hnode_eq
      have hch : ∀ p₁ ∈ cs₁,
          S.scopeNode (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂) = C.scopeNode u₁ ∧
          ∀ x, S.evalNode x (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂) =
            C.evalNode x ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ * starRingEnd ℂ (C.evalNode x u₂) := by
        intro p₁ hp₁
        have hr₁' : C.IsReachable ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩)
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        have res := ih _ (h ▸ pairIdx_lt_of_left p₁.2 u₂)
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ rfl hr₁' hr₂ (hsc₁.trans hsc)
        exact ⟨res.1.trans hsc₁, res.2⟩
      constructor
      · rw [S.scopeNode_sum _ _ hnode_eq]
        have hne_cs₁ : cs₁ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₁ cs₁ hn₁
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨c, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, hv⟩
          exact (hch p₁ hp₁).1 ▸ hv
        · intro hv
          cases cs₁ with
          | nil => exact (hne_cs₁ rfl).elim
          | cons p₁ _ =>
            exact ⟨⟨p₁.2.1 * C.numNodes + u₂.1, pairIdx_lt_of_left p₁.2 u₂⟩,
              ⟨_, ⟨p₁, List.mem_cons_self, rfl⟩, rfl⟩,
              (hch p₁ List.mem_cons_self).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_sum x _ _ hnode_eq, C.evalNode_sum x u₁ cs₁ hn₁,
          List.map_map, list_sum_mul]
        congr 1
        apply List.map_congr_left
        intro p₁ hp₁
        dsimp only [Function.comp_apply]
        rw [(hch p₁ hp₁).2 x]
        ring
    · -- (sum, prod)
      rename_i cs₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      have hch : ∀ p₁ ∈ cs₁,
          S.scopeNode (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂) = C.scopeNode u₁ ∧
          ∀ x, S.evalNode x (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂) =
            C.evalNode x ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ * starRingEnd ℂ (C.evalNode x u₂) := by
        intro p₁ hp₁
        have hr₁' : C.IsReachable ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩)
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        have res := ih _ (h ▸ pairIdx_lt_of_left p₁.2 u₂)
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ rfl hr₁' hr₂ (hsc₁.trans hsc)
        exact ⟨res.1.trans hsc₁, res.2⟩
      constructor
      · rw [S.scopeNode_sum _ _ hnode_eq]
        have hne_cs₁ : cs₁ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₁ cs₁ hn₁
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨c, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, hv⟩
          exact (hch p₁ hp₁).1 ▸ hv
        · intro hv
          cases cs₁ with
          | nil => exact (hne_cs₁ rfl).elim
          | cons p₁ _ =>
            exact ⟨⟨p₁.2.1 * C.numNodes + u₂.1, pairIdx_lt_of_left p₁.2 u₂⟩,
              ⟨_, ⟨p₁, List.mem_cons_self, rfl⟩, rfl⟩,
              (hch p₁ List.mem_cons_self).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_sum x _ _ hnode_eq, C.evalNode_sum x u₁ cs₁ hn₁,
          List.map_map, list_sum_mul]
        congr 1
        apply List.map_congr_left
        intro p₁ hp₁
        dsimp only [Function.comp_apply]
        rw [(hch p₁ hp₁).2 x]
        ring
    · -- (sum, sum)
      rename_i cs₁ cs₂
      simp only [hn₁, hn₂] at hnode_eq
      have hch : ∀ p₁ ∈ cs₁, ∀ p₂ ∈ cs₂,
          S.scopeNode (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩
              ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) = C.scopeNode u₁ ∧
          ∀ x, S.evalNode x (pairIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩
              ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) =
            C.evalNode x ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ *
              starRingEnd ℂ (C.evalNode x ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩) := by
        intro p₁ hp₁ p₂ hp₂
        have hr₁' : C.IsReachable ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩)
        have hr₂' : C.IsReachable ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩)
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        have hsc₂ := hstruct.smooth.apply hn₂ hp₂
        have res := ih _ (h ▸ pairIdx_lt_of_left p₁.2 ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩)
          _ _ rfl hr₁' hr₂' (hsc₁.trans (hsc.trans hsc₂.symm))
        exact ⟨res.1.trans hsc₁, res.2⟩
      constructor
      · rw [S.scopeNode_sum _ _ hnode_eq]
        have hne_cs₁ : cs₁ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₁ cs₁ hn₁
        have hne_cs₂ : cs₂ ≠ [] :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).1 u₂ cs₂ hn₂
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_flatMap]
        constructor
        · rintro ⟨c, ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩, hv⟩
          exact (hch p₁ hp₁ p₂ hp₂).1 ▸ hv
        · intro hv
          cases cs₁ with
          | nil => exact (hne_cs₁ rfl).elim
          | cons p₁ _ =>
            cases cs₂ with
            | nil => exact (hne_cs₂ rfl).elim
            | cons p₂ _ =>
              exact ⟨⟨p₁.2.1 * C.numNodes + p₂.2.1,
                  pairIdx_lt_of_left p₁.2 ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩⟩,
                ⟨_, ⟨p₁, List.mem_cons_self, p₂, List.mem_cons_self, rfl⟩, rfl⟩,
                (hch p₁ List.mem_cons_self p₂ List.mem_cons_self).1.symm ▸ hv⟩
      · intro x
        rw [S.evalNode_sum x _ _ hnode_eq, C.evalNode_sum x u₁ cs₁ hn₁,
          C.evalNode_sum x u₂ cs₂ hn₂, map_list_sum, list_sum_flatMap, List.map_map,
          list_sum_mul]
        congr 1
        apply List.map_congr_left
        intro p₁ hp₁
        dsimp only [Function.comp_apply]
        rw [List.map_map, list_mul_sum]
        congr 1
        apply List.map_congr_left
        intro p₂ hp₂
        dsimp only [Function.comp_apply]
        rw [(hch p₁ hp₁ p₂ hp₂).2 x, map_mul]
        ring

/-- `squareComplexCircuit C dflt` has the same root scope as `C`. -/
theorem squareComplexCircuit_scope (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty) :
    (squareComplexCircuit C dflt).scope = C.scope := by
  change (squareComplexCircuitImpl C dflt).scope = C.scope
  rw [ProbabilisticCircuit.scope_eq_scopeNode_root, ProbabilisticCircuit.scope_eq_scopeNode_root]
  exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in C.root C.root
    C.isReachable_root C.isReachable_root rfl).1

/-- `squareComplexCircuit C dflt` evaluates to `star (C.eval x) * C.eval x`. -/
theorem squareComplexCircuit_eval (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (x : ∀ v : V, Dom v) :
    (squareComplexCircuit C dflt).eval x = starRingEnd ℂ (C.eval x) * C.eval x := by
  change (squareComplexCircuitImpl C dflt).eval x = _
  rw [ProbabilisticCircuit.eval_eq_evalNode_root, ProbabilisticCircuit.eval_eq_evalNode_root]
  change (squareComplexCircuitImpl C dflt).evalNode x (pairIdx C C.root C.root) = _
  rw [(squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in C.root C.root
    C.isReachable_root C.isReachable_root rfl).2 x, mul_comm]

/-- `squareComplexCircuit C dflt` evaluates to the non-negative real squared modulus
`↑‖C.eval x‖^2`. -/
theorem squareComplexCircuit_eval_norm_sq (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (x : ∀ v : V, Dom v) :
    (squareComplexCircuit C dflt).eval x = ((‖C.eval x‖ ^ 2 : ℝ) : ℂ) := by
  rw [squareComplexCircuit_eval C dflt hstruct hproper hne_in x, mul_comm, Complex.mul_conj',
    Complex.ofReal_pow]

/-- `squareComplexCircuit C dflt` is smooth, decomposable, and structured-decomposable. -/
theorem squareComplexCircuit_isStructuredDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty) :
    (squareComplexCircuit C dflt).IsStructuredDecomposable := by
  change (squareComplexCircuitImpl C dflt).IsStructuredDecomposable
  let S := squareComplexCircuitImpl C dflt
  have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
  have hdecode : ∀ i : Fin S.numNodes,
      ∃ u₁ u₂ : Fin C.numNodes, i = pairIdx C u₁ u₂ := fun i =>
    ⟨⟨i.1 / C.numNodes, Nat.div_lt_of_lt_mul i.2⟩,
     ⟨i.1 % C.numNodes, Nat.mod_lt _ hM⟩, by
      ext; dsimp [pairIdx]
      have hdiv := Nat.div_add_mod i.1 C.numNodes
      linarith [mul_comm (i.1 / C.numNodes) C.numNodes]⟩
  have hprod_info : ∀ (i : Fin S.numNodes) (cs : List (Fin i.1)),
      S.nodes i = .prod cs →
      ∃ (u₁ u₂ : Fin C.numNodes) (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1)),
        i = pairIdx C u₁ u₂ ∧ C.IsReachable u₁ ∧ C.IsReachable u₂ ∧
        C.scopeNode u₁ = C.scopeNode u₂ ∧
        C.nodes u₁ = .prod cs₁ ∧ C.nodes u₂ = .prod cs₂ ∧
        S.scopeNode i = C.scopeNode u₁ ∧
        S.prodChildScopes cs = C.prodChildScopes cs₁ ∧
        cs.Pairwise (fun c₁ c₂ =>
          Disjoint (S.scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
            (S.scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩)) := by
    intro i cs hn
    obtain ⟨u₁, u₂, rfl⟩ := hdecode i
    have hnd : squareComplexPairNode C dflt u₁ u₂ = .prod cs := by
      rw [← squareComplexNode_pairIdx C dflt u₁ u₂]; exact hn
    unfold squareComplexPairNode at hnd
    by_cases hact : C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂
    · simp only [hact, and_self, ↓reduceDIte] at hnd
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
      all_goals simp only [hn₁, hn₂] at hnd
      · split_ifs at hnd
      · cases hnd
      · cases hnd
      · cases hnd
      · rename_i cs₁ cs₂
        cases hnd
        obtain ⟨matchFn, hmatch, _, _, _, hlist⟩ :=
          matchProdPairs_spec C hstruct hproper hne_in u₁ u₂ hact.1 hact.2.1 hact.2.2
            cs₁ cs₂ hn₁ hn₂
        have hsc_ch : ∀ c₁ ∈ cs₁,
            S.scopeNode (pairIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) =
              C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ := by
          intro c₁ hc₁
          obtain ⟨hm₂, hmsc⟩ := hmatch c₁ hc₁
          exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in
            _ _ (C.isReachable_tail hact.1 ((C.isChild_prod_iff hn₁).mpr ⟨c₁, hc₁, rfl⟩))
            (C.isReachable_tail hact.2.1 ((C.isChild_prod_iff hn₂).mpr
              ⟨matchFn c₁, hm₂, rfl⟩)) hmsc.symm).1
        refine ⟨u₁, u₂, cs₁, cs₂, rfl, hact.1, hact.2.1, hact.2.2, hn₁, hn₂, ?_, ?_, ?_⟩
        · exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in u₁ u₂
            hact.1 hact.2.1 hact.2.2).1
        · ext T
          rw [S.mem_prodChildScopes_iff, C.mem_prodChildScopes_iff, hlist]
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, rfl⟩
            exact ⟨c₁, hc₁, (hsc_ch c₁ hc₁).symm⟩
          · rintro ⟨c₁, hc₁, rfl⟩
            exact ⟨_, ⟨c₁, hc₁, rfl⟩, hsc_ch c₁ hc₁⟩
        · rw [hlist, List.pairwise_map]
          have hpw := hstruct.decomposable.apply hn₁
          exact hpw.imp_of_mem (fun {a b} ha hb hdisj => by
            change Disjoint (S.scopeNode (pairIdx C ⟨a.1, lt_trans a.2 u₁.2⟩
                ⟨(matchFn a).1, lt_trans (matchFn a).2 u₂.2⟩))
              (S.scopeNode (pairIdx C ⟨b.1, lt_trans b.2 u₁.2⟩
                ⟨(matchFn b).1, lt_trans (matchFn b).2 u₂.2⟩))
            rw [hsc_ch a ha, hsc_ch b hb]
            exact hdisj)
      · cases hnd
      · cases hnd
      · cases hnd
      · cases hnd
    · simp only [hact, ↓reduceDIte] at hnd; cases hnd
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro i cs hn c hc
    obtain ⟨u₁, u₂, rfl⟩ := hdecode i
    have hnd : squareComplexPairNode C dflt u₁ u₂ = .sum cs := by
      rw [← squareComplexNode_pairIdx C dflt u₁ u₂]; exact hn
    unfold squareComplexPairNode at hnd
    by_cases hact : C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂
    · have hsc_i : S.scopeNode (pairIdx C u₁ u₂) = C.scopeNode u₁ :=
        (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in u₁ u₂
          hact.1 hact.2.1 hact.2.2).1
      simp only [hact, and_self, ↓reduceDIte] at hnd
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
      all_goals simp only [hn₁, hn₂] at hnd
      · split_ifs at hnd
      · cases hnd
      · -- (input, sum)
        rename_i sc₁ fn₁ cs₂
        cases hnd
        rcases List.mem_map.mp hc with ⟨p₂, hp₂, rfl⟩
        rw [hsc_i]
        exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in u₁
          ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ hact.1
          (C.isReachable_tail hact.2.1 ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩))
          (hact.2.2.trans (hstruct.smooth.apply hn₂ hp₂).symm)).1
      · cases hnd
      · cases hnd
      · -- (prod, sum)
        rename_i cs₁ cs₂
        cases hnd
        rcases List.mem_map.mp hc with ⟨p₂, hp₂, rfl⟩
        rw [hsc_i]
        exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in u₁
          ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ hact.1
          (C.isReachable_tail hact.2.1 ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩))
          (hact.2.2.trans (hstruct.smooth.apply hn₂ hp₂).symm)).1
      · -- (sum, input)
        rename_i cs₁ sc₂ fn₂
        cases hnd
        rcases List.mem_map.mp hc with ⟨p₁, hp₁, rfl⟩
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        rw [hsc_i, ← hsc₁]
        exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂
          (C.isReachable_tail hact.1 ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩))
          hact.2.1 (hsc₁.trans hact.2.2)).1
      · -- (sum, prod)
        rename_i cs₁ cs₂
        cases hnd
        rcases List.mem_map.mp hc with ⟨p₁, hp₁, rfl⟩
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        rw [hsc_i, ← hsc₁]
        exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂
          (C.isReachable_tail hact.1 ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩))
          hact.2.1 (hsc₁.trans hact.2.2)).1
      · -- (sum, sum)
        rename_i cs₁ cs₂
        cases hnd
        rcases List.mem_flatMap.mp hc with ⟨p₁, hp₁, hc₂⟩
        rcases List.mem_map.mp hc₂ with ⟨p₂, hp₂, rfl⟩
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        have hsc₂ := hstruct.smooth.apply hn₂ hp₂
        rw [hsc_i, ← hsc₁]
        exact (squareComplexCircuit_scope_and_eval C dflt hstruct hproper hne_in
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩
          (C.isReachable_tail hact.1 ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩))
          (C.isReachable_tail hact.2.1 ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩))
          (hsc₁.trans (hact.2.2.trans hsc₂.symm))).1
    · simp only [hact, ↓reduceDIte] at hnd; cases hnd
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro i cs hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩ := hprod_info i cs hn
    exact hpw
  · intro i j cs₁ cs₂ hn₁ hn₂ hsc
    obtain ⟨u₁, _, csu₁, _, _, _, _, _, hnu₁, _, hsc₁, hpcs₁, _⟩ := hprod_info i cs₁ hn₁
    obtain ⟨v₁, _, csv₁, _, _, _, _, _, hnv₁, _, hsc₂, hpcs₂, _⟩ := hprod_info j cs₂ hn₂
    rw [hpcs₁, hpcs₂]
    exact hstruct.structured u₁ v₁ csu₁ csv₁ hnu₁ hnv₁ (hsc₁.symm.trans (hsc.trans hsc₂))

/-- Quadratic size upper bound `|(squareComplexCircuit C dflt)| ≤ 3 * |C|^2 + 2 * |C|`. -/
theorem squareComplexCircuit_size_le (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v) :
    (squareComplexCircuit C dflt).size ≤ 3 * C.size ^ 2 + 2 * C.size := by
  classical
  change (squareComplexCircuitImpl C dflt).size ≤ 3 * C.size ^ 2 + 2 * C.size
  rw [ProbabilisticCircuit.size_eq_sum_outDegree]
  let ePair : Fin C.numNodes × Fin C.numNodes ≃ Fin (C.numNodes * C.numNodes) :=
    { toFun := fun p => pairIdx C p.1 p.2
      invFun := fun i =>
        have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
        (⟨i.1 / C.numNodes, Nat.div_lt_of_lt_mul i.2⟩,
         ⟨i.1 % C.numNodes, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨u₁, u₂⟩ => by
        have h := pairIdx_div_mod C u₁ u₂
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      right_inv := fun i => by
        ext; dsimp [pairIdx]
        have hdiv := Nat.div_add_mod i.1 C.numNodes
        linarith [mul_comm (i.1 / C.numNodes) C.numNodes] }
  have hsum_eq : ∑ i : Fin (squareComplexCircuitImpl C dflt).numNodes,
      ((squareComplexCircuitImpl C dflt).nodes i).outDegree =
      ∑ p : Fin C.numNodes × Fin C.numNodes,
        (squareComplexPairNode C dflt p.1 p.2).outDegree := by
    refine (Fintype.sum_equiv ePair _ _ (fun p => ?_)).symm
    exact (congrArg NodeKind.outDegree (squareComplexNode_pairIdx C dflt p.1 p.2)).symm
  rw [hsum_eq]
  have hout_le : ∀ p : Fin C.numNodes × Fin C.numNodes,
      (squareComplexPairNode C dflt p.1 p.2).outDegree ≤
        if C.IsReachable p.1 ∧ C.IsReachable p.2 then
          (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
            (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
        else 0 := by
    intro ⟨u₁, u₂⟩
    unfold squareComplexPairNode
    by_cases hact : C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂
    · simp only [hact, and_self, ↓reduceDIte, ↓reduceIte]
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
      · dsimp only; split_ifs <;> simp
      · simp
      · simp
      · simp
      · rename_i cs₁ cs₂
        simp only [NodeKind.outDegree_prod]
        have hfm : (matchProdPairs C u₁ u₂ cs₁ cs₂).length ≤ cs₁.length :=
          List.length_filterMap_le _ _
        omega
      · simp
      · simp
      · simp; omega
      · rename_i cs₁ cs₂
        simp only [NodeKind.outDegree_sum, List.length_flatMap, List.length_map]
        have hlen : (cs₁.map (fun _ => cs₂.length)).sum = cs₁.length * cs₂.length := by simp
        rw [hlen]
        omega
    · simp only [hact, ↓reduceDIte, NodeKind.outDegree_input]
      exact Nat.zero_le _
  let R := C.reachableNodes
  have hsum_deg_R : ∑ u ∈ R, (C.nodes u).outDegree ≤ C.size := by
    rw [ProbabilisticCircuit.size_eq_sum_outDegree]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcard_R : R.card ≤ C.size + 1 := C.card_reachableNodes_le_size_add_one
  have hfilter : ∑ p : Fin C.numNodes × Fin C.numNodes,
      (if C.IsReachable p.1 ∧ C.IsReachable p.2 then
        (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
          (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
      else 0) =
      (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) +
      (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * R.card +
      R.card * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) := by
    rw [← Finset.sum_filter]
    have heqR : (Finset.univ : Finset (Fin C.numNodes × Fin C.numNodes)).filter
        (fun p => C.IsReachable p.1 ∧ C.IsReachable p.2) = R ×ˢ R := by
      ext ⟨u₁, u₂⟩
      simp [R, ProbabilisticCircuit.mem_reachableNodes_iff]
    rw [heqR, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      smul_eq_mul]
    ring
  calc ∑ p : Fin C.numNodes × Fin C.numNodes,
        (squareComplexPairNode C dflt p.1 p.2).outDegree
      ≤ ∑ p : Fin C.numNodes × Fin C.numNodes,
          if C.IsReachable p.1 ∧ C.IsReachable p.2 then
            (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
              (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
          else 0 := Finset.sum_le_sum (fun p _ => hout_le p)
    _ = (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) +
        (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * R.card +
        R.card * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) := hfilter
    _ ≤ C.size * C.size + C.size * (C.size + 1) + (C.size + 1) * C.size := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hsum_deg_R hsum_deg_R)
          (Nat.mul_le_mul hsum_deg_R hcard_R)) (Nat.mul_le_mul hcard_R hsum_deg_R)
    _ = 3 * C.size ^ 2 + 2 * C.size := by ring

/-- Proposition 1 (`prop:conjugation`, `main.tex:206-208`):
1. Given a smooth and decomposable complex PC `C`, there exists a smooth and decomposable PC `C̄`
   of size `|C̄| = |C|` computing `f_{C̄}(x) = star (f_C(x))`.
2. Given a smooth, structured-decomposable complex PC `C` (with proper internal nodes, nonempty
   reachable input scopes, and nonempty variable domains), there exists a smooth,
   structured-decomposable PC `C²` of size `|C²| ≤ 3 * |C|^2 + 2 * |C|` computing
   `f_{C²}(x) = star (f_C(x)) * f_C(x) = ↑‖f_C(x)‖^2`. -/
theorem prop_conjugation (C : ProbabilisticCircuit ℂ Dom) :
    (C.IsSmooth → C.IsDecomposable →
      ∃ Cbar : ProbabilisticCircuit ℂ Dom,
        Cbar.IsSmooth ∧ Cbar.IsDecomposable ∧ Cbar.scope = C.scope ∧
        Cbar.size = C.size ∧ ∀ x, Cbar.eval x = starRingEnd ℂ (C.eval x)) ∧
    ([∀ v : V, Nonempty (Dom v)] →
      C.IsStructuredDecomposable →
      C.HasProperInternalNodes →
      (∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty) →
      ∃ Csq : ProbabilisticCircuit ℂ Dom,
        Csq.IsStructuredDecomposable ∧ Csq.scope = C.scope ∧
        Csq.size ≤ 3 * C.size ^ 2 + 2 * C.size ∧
        ∀ x, Csq.eval x = starRingEnd ℂ (C.eval x) * C.eval x ∧
          Csq.eval x = ((‖C.eval x‖ ^ 2 : ℝ) : ℂ)) := by
  constructor
  · intro hsm hdec
    exact ⟨conjCircuit C, conjCircuit_isSmooth C hsm, conjCircuit_isDecomposable C hdec,
      conjCircuit_scope C, conjCircuit_size C, conjCircuit_eval C⟩
  · intro hne hstruct hproper hne_in
    let dflt : ∀ v : V, Dom v := fun v => Classical.choice (hne v)
    exact ⟨squareComplexCircuit C dflt,
      squareComplexCircuit_isStructuredDecomposable C dflt hstruct hproper hne_in,
      squareComplexCircuit_scope C dflt hstruct hproper hne_in,
      squareComplexCircuit_size_le C dflt,
      fun x => ⟨squareComplexCircuit_eval C dflt hstruct hproper hne_in x,
        squareComplexCircuit_eval_norm_sq C dflt hstruct hproper hne_in x⟩⟩

end SquaredComplexCircuit

section ProbabilityDistributions

variable {V : Type*} [Fintype V] [DecidableEq V] {Dom : V → Type*} [∀ v, Fintype (Dom v)]

/-- Probability distribution `p_1(x) = f_C(x) / Z_C` induced by a monotone real PC
(`main.tex:180`). -/
noncomputable def monotoneProb (C : ProbabilisticCircuit ℝ Dom) (x : ∀ v : V, Dom v) : ℝ :=
  C.eval x / C.partitionFunc

/-- Probability distribution `p_2(x) = f_C(x)^2 / ∑_y f_C(y)^2` induced by a squared real PC
(`main.tex:180`). -/
noncomputable def squaredRealProb (C : ProbabilisticCircuit ℝ Dom) (x : ∀ v : V, Dom v) : ℝ :=
  (C.eval x) ^ 2 / ∑ y : ∀ v : V, Dom v, (C.eval y) ^ 2

/-- Probability distribution `p_2(x) = |f_C(x)|^2 / ∑_y |f_C(y)|^2` induced by a squared complex
PC (`main.tex:201-203`). -/
noncomputable def squaredComplexProb (C : ProbabilisticCircuit ℂ Dom) (x : ∀ v : V, Dom v) : ℝ :=
  ‖C.eval x‖ ^ 2 / ∑ y : ∀ v : V, Dom v, ‖C.eval y‖ ^ 2

/-- `monotoneProb` is non-negative and sums to `1` when the partition function is positive. -/
theorem monotoneProb_nonneg_and_sum (C : ProbabilisticCircuit ℝ Dom) (hmono : C.IsMonotone)
    (hZ : 0 < C.partitionFunc) :
    (∀ x, 0 ≤ monotoneProb C x) ∧ (∑ x : ∀ v : V, Dom v, monotoneProb C x) = 1 := by
  constructor
  · intro x
    exact div_nonneg (C.eval_nonneg_of_isMonotone hmono x) (le_of_lt hZ)
  · simp only [monotoneProb, ← Finset.sum_div, ← ProbabilisticCircuit.partitionFunc_eq_sum]
    exact div_self (ne_of_gt hZ)

/-- `squaredComplexProb` is non-negative, sums to `1` whenever some value is nonzero, and agrees
with the normalized evaluation of `squareComplexCircuit C dflt`. -/
theorem squaredComplexProb_spec (C : ProbabilisticCircuit ℂ Dom) (dflt : ∀ v : V, Dom v)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hZ : 0 < ∑ y : ∀ v : V, Dom v, ‖C.eval y‖ ^ 2) :
    (∀ x, 0 ≤ squaredComplexProb C x) ∧
    (∑ x : ∀ v : V, Dom v, squaredComplexProb C x) = 1 ∧
    (∀ x, ((squaredComplexProb C x : ℝ) : ℂ) =
      (squareComplexCircuit C dflt).eval x / (squareComplexCircuit C dflt).partitionFunc) := by
  refine ⟨fun x => div_nonneg (sq_nonneg _) (le_of_lt hZ), ?_, ?_⟩
  · simp only [squaredComplexProb, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  · intro x
    unfold squaredComplexProb
    rw [Complex.ofReal_div,
      ← squareComplexCircuit_eval_norm_sq C dflt hstruct hproper hne_in x]
    congr 1
    rw [Complex.ofReal_sum, ProbabilisticCircuit.partitionFunc_eq_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact (squareComplexCircuit_eval_norm_sq C dflt hstruct hproper hne_in y).symm

end ProbabilityDistributions

section ComplexLogSumExp

/-- Appendix B (`apx:logsumexp_complex`, Eq. 9, `main.tex:577`): numerically stabilized
log-modulus `u = log |∑_k exp((u_k - u_max) + i v_k)| + u_max`. -/
noncomputable def complexLogSumExpMod {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u v : ι → ℝ) : ℝ :=
  let uMax := s.sup' hs u
  Real.log ‖∑ k ∈ s, Complex.exp ((u k - uMax : ℝ) + (v k : ℝ) * Complex.I)‖ + uMax

/-- Appendix B (`apx:logsumexp_complex`, Eq. 10, `main.tex:578`): numerically stabilized
principal argument `v = arg (∑_k exp((u_k - u_max) + i v_k))`. -/
noncomputable def complexLogSumExpArg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u v : ι → ℝ) : ℝ :=
  let uMax := s.sup' hs u
  Complex.arg (∑ k ∈ s, Complex.exp ((u k - uMax : ℝ) + (v k : ℝ) * Complex.I))

/-- Appendix B (`main.tex:580`): the returned argument lies in the principal branch `(-π, π]`. -/
theorem complexLogSumExpArg_mem_Ioc {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ) :
    complexLogSumExpArg s hs u v ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- Appendix B (`apx:logsumexp_complex`, `main.tex:575-580`): whenever
`∑_{k ∈ s} exp(u_k + i v_k) ≠ 0`, the stabilized log-modulus `u` and argument `v` satisfy
`exp(u + i v) = ∑_{k ∈ s} exp(u_k + i v_k)`. -/
theorem complexLogSumExp_spec {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ)
    (hne : ∑ k ∈ s, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I) ≠ 0) :
    Complex.exp ((complexLogSumExpMod s hs u v : ℝ) +
      (complexLogSumExpArg s hs u v : ℝ) * Complex.I) =
      ∑ k ∈ s, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I) := by
  let uMax := s.sup' hs u
  let zShift : ℂ := ∑ k ∈ s, Complex.exp ((u k - uMax : ℝ) + (v k : ℝ) * Complex.I)
  have hfactor : ∑ k ∈ s, Complex.exp ((u k : ℝ) + (v k : ℝ) * Complex.I) =
      Complex.exp (uMax : ℂ) * zShift := by
    dsimp only [zShift]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_ne : zShift ≠ 0 := by
    intro hz0
    rw [hfactor, hz0, mul_zero] at hne
    exact hne rfl
  have hnorm_pos : 0 < ‖zShift‖ := norm_pos_iff.mpr hz_ne
  unfold complexLogSumExpMod complexLogSumExpArg
  dsimp only
  rw [hfactor]
  have harg_split : (((Real.log ‖zShift‖ + uMax : ℝ) : ℂ) + (Complex.arg zShift : ℂ) * Complex.I) =
      (uMax : ℂ) + ((Real.log ‖zShift‖ : ℂ) + (Complex.arg zShift : ℂ) * Complex.I) := by
    push_cast; ring
  change Complex.exp (((Real.log ‖zShift‖ + uMax : ℝ) : ℂ) +
      (Complex.arg zShift : ℂ) * Complex.I) = _
  rw [harg_split, Complex.exp_add, Complex.exp_add,
    show Complex.exp (Real.log ‖zShift‖ : ℂ) = ↑(Real.exp (Real.log ‖zShift‖)) from
      (Complex.ofReal_exp _).symm,
    Real.exp_log hnorm_pos, Complex.norm_mul_exp_arg_mul_I]

end ComplexLogSumExp

end Papers.arxiv_2408_00876

end
