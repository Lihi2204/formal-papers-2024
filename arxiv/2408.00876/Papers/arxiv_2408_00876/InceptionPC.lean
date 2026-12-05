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
public import Papers.arxiv_2408_00876.AugmentedPC
public import Papers.arxiv_2408_00876.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_00876.ComplexProduct
import Papers.arxiv_2408_00876.InceptionForm

/-!
# Tractability of InceptionPC (Theorem 3) and Special-Case Recoveries

This module formalizes Theorem 3 (`thm:tract_model`, `main.tex:338-344`) and the monotone and
squared-complex special cases (`main.tex:346`) of Wang & Van den Broeck, *"On the Relationship
Between Monotone and Squared Probabilistic Circuits"* (`arXiv:2408.00876`).

## Main definitions

- `inceptionCircuit`: explicit smooth, structured-decomposable complex PC `C_Inception` of size
  `≤ 4 * |C|^2 + 3 * |C|` computing `∑_u |∑_w f_{C_aug}(x, u, w)|^2` (`main.tex:338-344`).
- `sqNormMonotoneCircuit`: monotone real PC with the exact same DAG as `C` (`size = |C|`),
  replacing sum weights `θ ↦ ‖θ‖^2` and input functions `f ↦ ‖f‖^2` (`main.tex:346`).

## Main results

- `inceptionCircuit_eval`, `inceptionCircuit_scope`, `inceptionCircuit_isStructuredDecomposable`,
  `inceptionCircuit_size_le`: evaluation, scope, structural, and quadratic-size guarantees for
  `inceptionCircuit`.
- `thm_tract_model`: Theorem 3 (`thm:tract_model`, `main.tex:338-344`).
- `inception_monotone_recovery`: when `K_W = 1`, InceptionPC recovers the linear-size monotone
  real PC `sqNormMonotoneCircuit C` (`main.tex:346`).
- `inception_squared_recovery`: when `K_U = 1`, InceptionPC recovers the squared complex PC
  `‖C.eval x‖^2` (`main.tex:346`).
-/

public section

namespace Papers.arxiv_2408_00876

universe u

section InceptionCircuit

variable {V : Type*} [DecidableEq V] {Dom : V → Type u}

private theorem mul_add_lt_of_eq {a b n : ℕ} (i : Fin a) (j : Fin b) (h : n = a * b) :
    i.1 * b + j.1 < n := by
  rw [h]
  have h1 : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.2
  linarith [j.2]

private abbrev incIdx (C : ProbabilisticCircuit ℂ Dom) (u₁ u₂ : Fin C.numNodes) (b : Fin 2) :
    Fin (2 * (C.numNodes * C.numNodes)) :=
  ⟨(u₁.1 * C.numNodes + u₂.1) * 2 + b.1, by
    have h1 : (u₁.1 + 1) * C.numNodes ≤ C.numNodes * C.numNodes :=
      Nat.mul_le_mul_right _ u₁.2
    linarith [u₂.2, b.2]⟩

private theorem incIdx_lt_of_left {M : ℕ} {u₁ u₂ : Fin M} (c₁ : Fin u₁.1) (u₂' : Fin M)
    (b b' : Fin 2) :
    (c₁.1 * M + u₂'.1) * 2 + b'.1 < (u₁.1 * M + u₂.1) * 2 + b.1 := by
  have h1 : (c₁.1 + 1) * M ≤ u₁.1 * M := Nat.mul_le_mul_right M c₁.2
  linarith [u₂'.2, b'.2]

private theorem incIdx_lt_of_right {M : ℕ} {u₁ u₂ : Fin M} (c₂ : Fin u₂.1) (b b' : Fin 2) :
    (u₁.1 * M + c₂.1) * 2 + b'.1 < (u₁.1 * M + u₂.1) * 2 + b.1 := by
  linarith [c₂.2, b'.2]

/-- Active-state predicate for a node `(u₁, u₂, b)` of `inceptionCircuit`. -/
private def IncActive (C : ProbabilisticCircuit ℂ Dom) (u₁ u₂ : Fin C.numNodes)
    (b : Fin 2) : Prop :=
  C.IsReachable u₁ ∧ C.IsReachable u₂ ∧ C.scopeNode u₁ = C.scopeNode u₂ ∧
    if b.1 = 0 then
      (∀ cs, C.nodes u₁ ≠ .sum cs) ∧ (∀ cs, C.nodes u₂ ≠ .sum cs)
    else
      ((∀ cs, C.nodes u₁ ≠ .prod cs) ∧ (∀ cs, C.nodes u₂ ≠ .prod cs)) ∨
        ((∃ cs, C.nodes u₁ = .prod cs) ∧ (∃ cs, C.nodes u₂ = .prod cs) ∧
          C.scopeNode u₁ ∉ sumScopeFinset C)

/-- Matched child-pair list for two product nodes `(u₁, u₂)` pointing into layer `1`. -/
private def incMatchProdPairs (C : ProbabilisticCircuit ℂ Dom)
    (u₁ u₂ : Fin C.numNodes) (b : Fin 2) (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1)) :
    List (Fin ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1)) :=
  cs₁.filterMap (fun c₁ =>
    (cs₂.find? (fun c₂ =>
      decide (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))).map
      (fun c₂ =>
        ⟨(c₁.1 * C.numNodes + c₂.1) * 2 + 1,
          incIdx_lt_of_left c₁ ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ b 1⟩))

/-- Direct node specification for `(u₁, u₂, b)` in `inceptionCircuit C K_U K_W`. -/
private noncomputable def incPairNode (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (u₁ u₂ : Fin C.numNodes) (b : Fin 2) :
    NodeKind ℂ Dom ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1) := by
  classical
  exact if hact : IncActive C u₁ u₂ b then
    match C.nodes u₁, C.nodes u₂ with
    | .input sc₁ fn₁, .input sc₂ fn₂ =>
      if hsc : sc₁ = sc₂ then
        let factor : ℂ :=
          if b.1 = 1 ∧ sc₁ ∈ sumScopeFinset C then (K_U : ℂ) * (K_W : ℂ) ^ 2 else 1
        .input sc₁ (fun a => factor * (fn₁ a * starRingEnd ℂ (fn₂ (fun v => a ⟨v.1, hsc ▸ v.2⟩))))
      else .input ∅ (fun _ => 0)
    | .prod cs₁, .prod cs₂ =>
      .prod (incMatchProdPairs C u₁ u₂ b cs₁ cs₂)
    | .sum cs₁, .sum cs₂ =>
      if hdeg : cs₁.length = K_U * K_W ∧ cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W then
        .sum ((List.finRange K_U).flatMap (fun iU =>
          (List.finRange K_W).flatMap (fun j₁ =>
            (List.finRange K_W).map (fun j₂ =>
              let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hdeg.1)
              let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hdeg.2.1)
              (p₁.1 * starRingEnd ℂ p₂.1,
                ⟨(p₁.2.1 * C.numNodes + p₂.2.1) * 2 + 0,
                  incIdx_lt_of_left p₁.2 ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ b 0⟩)))))
      else .input ∅ (fun _ => 0)
    | .sum cs₁, .input _ _ =>
      if hdeg : cs₁.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W then
        .sum ((List.finRange K_U).flatMap (fun iU =>
          (List.finRange K_W).map (fun j₁ =>
            let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hdeg.1)
            (p₁.1 * (K_W : ℂ),
              ⟨(p₁.2.1 * C.numNodes + u₂.1) * 2 + 0, incIdx_lt_of_left p₁.2 u₂ b 0⟩))))
      else .input ∅ (fun _ => 0)
    | .input _ _, .sum cs₂ =>
      if hdeg : cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W then
        .sum ((List.finRange K_U).flatMap (fun iU =>
          (List.finRange K_W).map (fun j₂ =>
            let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hdeg.1)
            ((K_W : ℂ) * starRingEnd ℂ p₂.1,
              ⟨(u₁.1 * C.numNodes + p₂.2.1) * 2 + 0, incIdx_lt_of_right p₂.2 b 0⟩))))
      else .input ∅ (fun _ => 0)
    | _, _ => .input ∅ (fun _ => 0)
  else .input ∅ (fun _ => 0)

private noncomputable abbrev inceptionCircuitImpl (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ) :
    ProbabilisticCircuit ℂ Dom :=
  { numNodes := 2 * (C.numNodes * C.numNodes)
    nodes := fun idx =>
      have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
      let q : ℕ := idx.1 / 2
      have hq : q < C.numNodes * C.numNodes := by have := idx.2; omega
      let u₁ : Fin C.numNodes := ⟨q / C.numNodes, Nat.div_lt_of_lt_mul hq⟩
      let u₂ : Fin C.numNodes := ⟨q % C.numNodes, Nat.mod_lt _ hM⟩
      let b : Fin 2 := ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩
      have hidx : (u₁.1 * C.numNodes + u₂.1) * 2 + b.1 = idx.1 := by
        have h1 : C.numNodes * (q / C.numNodes) + q % C.numNodes = q := Nat.div_add_mod q C.numNodes
        have h2 : 2 * q + idx.1 % 2 = idx.1 := Nat.div_add_mod idx.1 2
        dsimp only [u₁, u₂, b]
        linarith [mul_comm (q / C.numNodes) C.numNodes]
      hidx ▸ incPairNode C K_U K_W u₁ u₂ b
    root := incIdx C C.root C.root 1 }

/-- Theorem 3 (`thm:tract_model`, `main.tex:338-344`): explicit smooth, structured-decomposable
complex PC `C_Inception` computing `∑_u |∑_w f_{C_aug}(x, u, w)|^2` in size `O(|C|^2)`. -/
noncomputable def inceptionCircuit (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ) :
    ProbabilisticCircuit ℂ Dom :=
  inceptionCircuitImpl C K_U K_W

private theorem incIdx_decode (C : ProbabilisticCircuit ℂ Dom) (u₁ u₂ : Fin C.numNodes)
    (b : Fin 2) :
    (incIdx C u₁ u₂ b).1 / 2 = u₁.1 * C.numNodes + u₂.1 ∧
    (incIdx C u₁ u₂ b).1 % 2 = b.1 ∧
    ((incIdx C u₁ u₂ b).1 / 2) / C.numNodes = u₁.1 ∧
    ((incIdx C u₁ u₂ b).1 / 2) % C.numNodes = u₂.1 := by
  have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
  have hq : ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1) / 2 = u₁.1 * C.numNodes + u₂.1 := by
    have := b.2; omega
  have hr : ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1) % 2 = b.1 := by
    have := b.2; omega
  refine ⟨hq, hr, ?_, ?_⟩
  · rw [hq, mul_comm u₁.1 C.numNodes, Nat.mul_add_div hM, Nat.div_eq_of_lt u₂.2, add_zero]
  · rw [hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.2]

private theorem inceptionCircuit_nodes_incIdx (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (u₁ u₂ : Fin C.numNodes) (b : Fin 2) :
    (inceptionCircuitImpl C K_U K_W).nodes (incIdx C u₁ u₂ b) =
      incPairNode C K_U K_W u₁ u₂ b := by
  dsimp only [inceptionCircuitImpl]
  obtain ⟨_, h2, h3, h4⟩ := incIdx_decode C u₁ u₂ b
  have haux : ∀ (a₁ a₂ : Fin C.numNodes) (c : Fin 2)
      (heq : (a₁.1 * C.numNodes + a₂.1) * 2 + c.1 = (u₁.1 * C.numNodes + u₂.1) * 2 + b.1),
      a₁.1 = u₁.1 → a₂.1 = u₂.1 → c.1 = b.1 →
      (heq ▸ incPairNode C K_U K_W a₁ a₂ c :
        NodeKind ℂ Dom ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1)) =
        incPairNode C K_U K_W u₁ u₂ b := by
    intro a₁ a₂ c heq ha₁ ha₂ hc
    have h1' : a₁ = u₁ := Fin.ext ha₁
    have h2' : a₂ = u₂ := Fin.ext ha₂
    have h3' : c = b := Fin.ext hc
    subst h1'; subst h2'; subst h3'; rfl
  apply haux
  · exact h3
  · exact h4
  · exact h2

private theorem inc_idx_decode_exists (C : ProbabilisticCircuit ℂ Dom)
    (idx : Fin (2 * (C.numNodes * C.numNodes))) :
    ∃ u₁ u₂ : Fin C.numNodes, ∃ b : Fin 2, idx = incIdx C u₁ u₂ b := by
  have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
  let q := idx.1 / 2
  have hq : q < C.numNodes * C.numNodes := by have := idx.2; omega
  refine ⟨⟨q / C.numNodes, Nat.div_lt_of_lt_mul hq⟩, ⟨q % C.numNodes, Nat.mod_lt _ hM⟩,
    ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
  have h1 : C.numNodes * (q / C.numNodes) + q % C.numNodes = q := Nat.div_add_mod q C.numNodes
  have h2 : 2 * q + idx.1 % 2 = idx.1 := Nat.div_add_mod idx.1 2
  dsimp only [incIdx]
  linarith [mul_comm (q / C.numNodes) C.numNodes]

/-- List-sum identity for `List.finRange n`. -/
private theorem list_sum_finRange {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_def]

private theorem list_sum_flatMap_c {α β : Type*} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

omit [DecidableEq V] in
private theorem list_nodup_inj_of_pairwise_disjoint {α : Type} (f : α → Finset V) (l : List α)
    (hpw : l.Pairwise (fun x y => Disjoint (f x) (f y))) (hne : ∀ x ∈ l, (f x).Nonempty) :
    l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hnd, hinj⟩ := ih hpw.2 (fun a ha => hne a (List.mem_cons_of_mem x ha))
    have hne_xs : ∀ y ∈ xs, f x ≠ f y := fun y hy heq =>
      (hne x List.mem_cons_self).ne_empty
        (Finset.bot_eq_empty ▸ disjoint_self.mp (heq ▸ hpw.1 y hy))
    refine ⟨List.nodup_cons.mpr ⟨fun hx => hne_xs x hx rfl, hnd⟩, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hne_xs b hb' heq).elim
    · exact (hne_xs a ha' heq.symm).elim
    · exact hinj a ha' b hb' heq

/-- Matching helper for `incMatchProdPairs` (identical scope-bijection as `ComplexProduct`). -/
private theorem incMatchProdPairs_spec (C : ProbabilisticCircuit ℂ Dom)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (u₁ u₂ : Fin C.numNodes) (b : Fin 2) (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂)
    (hsc : C.scopeNode u₁ = C.scopeNode u₂)
    (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1))
    (hn₁ : C.nodes u₁ = .prod cs₁) (hn₂ : C.nodes u₂ = .prod cs₂) :
    ∃ (matchFn : Fin u₁.1 → Fin u₂.1),
      (∀ c₁ ∈ cs₁, matchFn c₁ ∈ cs₂ ∧
        C.scopeNode ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ =
          C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩) ∧
      (∀ c₂ ∈ cs₂, ∃! c₁, c₁ ∈ cs₁ ∧ matchFn c₁ = c₂) ∧
      cs₁.Nodup ∧ cs₂.Nodup ∧
      incMatchProdPairs C u₁ u₂ b cs₁ cs₂ =
        cs₁.map (fun c₁ =>
          ⟨(c₁.1 * C.numNodes + (matchFn c₁).1) * 2 + 1,
            incIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ b 1⟩) := by
  have hne₁ : ∀ c ∈ cs₁, (C.scopeNode ⟨c.1, lt_trans c.2 u₁.2⟩).Nonempty := fun c hc =>
    reachable_scopeNode_nonempty C hproper hne_in _
      (C.isReachable_tail hr₁ ((C.isChild_prod_iff hn₁).mpr ⟨c, hc, rfl⟩))
  have hne₂ : ∀ c ∈ cs₂, (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩).Nonempty := fun c hc =>
    reachable_scopeNode_nonempty C hproper hne_in _
      (C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨c, hc, rfl⟩))
  obtain ⟨hnd₁, hinj₁⟩ := list_nodup_inj_of_pairwise_disjoint
    (fun c : Fin u₁.1 => C.scopeNode ⟨c.1, lt_trans c.2 u₁.2⟩) cs₁
    (hstruct.decomposable.apply hn₁) hne₁
  obtain ⟨hnd₂, hinj₂⟩ := list_nodup_inj_of_pairwise_disjoint
    (fun c : Fin u₂.1 => C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩) cs₂
    (hstruct.decomposable.apply hn₂) hne₂
  have hpeq := hstruct.structured u₁ u₂ cs₁ cs₂ hn₁ hn₂ hsc
  have hfind : ∀ c₁ ∈ cs₁, ∃ c₂ ∈ cs₂,
      cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩)) = some c₂ ∧
      C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ = C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ := by
    intro c₁ hc₁
    have hmem : C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ ∈ C.prodChildScopes cs₂ := by
      rw [← hpeq, C.mem_prodChildScopes_iff]; exact ⟨c₁, hc₁, rfl⟩
    rcases C.mem_prodChildScopes_iff.mp hmem with ⟨c₂', hc₂', hsc'⟩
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
      rw [hpeq, C.mem_prodChildScopes_iff]; exact ⟨c₂, hc₂, rfl⟩
    rcases C.mem_prodChildScopes_iff.mp hmem with ⟨c₁, hc₁, hsc₁⟩
    obtain ⟨c₂', hc₂', hopt, hsc₂'⟩ := hfind c₁ hc₁
    have hc₂_eq : c₂' = c₂ := hinj₂ c₂' hc₂' c₂ hc₂ (hsc₂'.trans hsc₁)
    refine ⟨c₁, ⟨hc₁, by simp [matchFn, hopt, hc₂_eq]⟩, fun c₁' ⟨hc₁', hm'⟩ => ?_⟩
    obtain ⟨c₂'', hc₂'', hopt'', hsc₂''⟩ := hfind c₁' hc₁'
    have hm'' : matchFn c₁' = c₂'' := by simp [matchFn, hopt'']
    have hsc_eq' : C.scopeNode ⟨c₁'.1, lt_trans c₁'.2 u₁.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ := by
      rw [← hsc₂'', ← hm'', hm', ← hsc₁]
    exact hinj₁ c₁' hc₁' c₁ hc₁ hsc_eq'
  · unfold incMatchProdPairs
    have hfm : ∀ l : List (Fin u₁.1), (∀ c₁ ∈ l, ∃ c₂ ∈ cs₂,
        cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
          C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩)) = some c₂ ∧ matchFn c₁ = c₂) →
        l.filterMap (fun c₁ =>
          (cs₂.find? (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 u₂.2⟩ =
            C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))).map
            (fun c₂ => (⟨(c₁.1 * C.numNodes + c₂.1) * 2 + 1,
              incIdx_lt_of_left c₁ ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ b 1⟩ :
                Fin ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1)))) =
        l.map (fun c₁ => (⟨(c₁.1 * C.numNodes + (matchFn c₁).1) * 2 + 1,
          incIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ b 1⟩ :
            Fin ((u₁.1 * C.numNodes + u₂.1) * 2 + b.1))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨c₂, _, hopt, hm⟩ := hl x List.mem_cons_self
        simp only [List.filterMap_cons, hopt, Option.map_some, List.map_cons]
        rw [ih (fun c hc => hl c (List.mem_cons_of_mem x hc)), hm]
    exact hfm cs₁ (fun c₁ hc₁ => by
      obtain ⟨c₂, hc₂, hopt, _⟩ := hfind c₁ hc₁
      exact ⟨c₂, hc₂, hopt, by simp [matchFn, hopt]⟩)

/-- Core scope and evaluation invariant for every active node `(u₁, u₂, b)` of
`inceptionCircuit`. -/
private theorem inceptionCircuit_scope_and_eval (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    ∀ (u₁ u₂ : Fin C.numNodes) (b : Fin 2), IncActive C u₁ u₂ b →
      (inceptionCircuitImpl C K_U K_W).scopeNode (incIdx C u₁ u₂ b) = C.scopeNode u₁ ∧
      ∀ x, (inceptionCircuitImpl C K_U K_W).evalNode x (incIdx C u₁ u₂ b) =
        inceptionForm C K_U K_W hKU hKW
          (if b.1 = 0 then latLt C (C.scopeNode u₁) else latLe C (C.scopeNode u₁)) u₁ u₂ x := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  let I := inceptionCircuitImpl C K_U K_W
  suffices hmain : ∀ k : ℕ, ∀ (u₁ u₂ : Fin C.numNodes) (b : Fin 2),
      (incIdx C u₁ u₂ b).1 = k → IncActive C u₁ u₂ b →
      I.scopeNode (incIdx C u₁ u₂ b) = C.scopeNode u₁ ∧
      ∀ x, I.evalNode x (incIdx C u₁ u₂ b) =
        inceptionForm C K_U K_W hKU hKW
          (if b.1 = 0 then latLt C (C.scopeNode u₁) else latLe C (C.scopeNode u₁)) u₁ u₂ x from
    fun u₁ u₂ b hact => hmain _ u₁ u₂ b rfl hact
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u₁ u₂ b hk hact
    obtain ⟨hr₁, hr₂, hsc, hlayer⟩ := hact
    have hnd : I.nodes (incIdx C u₁ u₂ b) = incPairNode C K_U K_W u₁ u₂ b :=
      inceptionCircuit_nodes_incIdx C K_U K_W u₁ u₂ b
    unfold incPairNode at hnd
    have hact' : IncActive C u₁ u₂ b := ⟨hr₁, hr₂, hsc, hlayer⟩
    simp only [hact', ↓reduceDIte] at hnd
    cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
    · -- (input, input)
      rename_i sc₁ fn₁ sc₂ fn₂
      have hsc12 : sc₁ = sc₂ := by
        rw [← C.scopeNode_input u₁ sc₁ fn₁ hn₁, ← C.scopeNode_input u₂ sc₂ fn₂ hn₂]; exact hsc
      subst hsc12
      simp only [hn₁, hn₂, ↓reduceDIte] at hnd
      constructor
      · rw [I.scopeNode_input _ _ _ hnd, C.scopeNode_input u₁ sc₁ fn₁ hn₁]
      · intro x
        rw [I.evalNode_input x _ _ _ hnd]
        obtain ⟨hlt, hle⟩ := inceptionForm_input_input C K_U K_W hKU hKW hproper huniv
          hr₁ hr₂ hn₁ hn₂ x
        by_cases hb0 : b.1 = 0
        · simp only [hb0, zero_ne_one, false_and, ↓reduceIte, one_mul, hlt]
        · have hb1 : b.1 = 1 := by have := b.2; omega
          simp only [hb1, one_ne_zero, true_and, ↓reduceIte]
          rw [hle, C.scopeNode_input u₁ sc₁ fn₁ hn₁]
    · -- (input, prod) impossible
      rename_i sc₁ fn₁ cs₂
      exact (prod_ne_input_scope C hstruct.decomposable hproper huniv hr₂ hn₂ hn₁ hsc.symm).elim
    · -- (input, sum)
      rename_i sc₁ fn₁ cs₂
      have hb0 : b.1 ≠ 0 := by
        intro h0; simp only [h0, ↓reduceIte] at hlayer; exact hlayer.2 cs₂ hn₂
      have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hr₂ hn₂
      have hdeg₂ : cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen₂, hKU, hKW⟩
      simp only [hn₁, hn₂, hdeg₂, and_self, ↓reduceDIte] at hnd
      have hch : ∀ (iU : Fin K_U) (j₂ : Fin K_W),
          let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hlen₂)
          I.scopeNode (incIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0) = C.scopeNode u₁ ∧
          ∀ x, I.evalNode x (incIdx C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0) =
            inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁)) u₁
              ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ x := by
        intro iU j₂ p₂
        have hp₂ : p₂ ∈ cs₂ := List.getElem_mem (mul_add_lt_of_eq iU j₂ hlen₂)
        have hr₂' : C.IsReachable ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩)
        have hsc' : C.scopeNode u₁ = C.scopeNode ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          hsc.trans (hstruct.smooth.apply hn₂ hp₂).symm
        have hact_c : IncActive C u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0 :=
          ⟨hr₁, hr₂', hsc', by
            simp only [Fin.val_zero, ↓reduceIte]
            exact ⟨(fun cs h => by rw [hn₁] at h; cases h),
              (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ cs₂ hn₂ p₂ hp₂⟩⟩
        have hres := ih _ (hk ▸ incIdx_lt_of_right p₂.2 b 0) u₁
          ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0 rfl hact_c
        simpa using hres
      constructor
      · rw [I.scopeNode_sum _ _ hnd]
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and]
        constructor
        · rintro ⟨_, ⟨_, ⟨iU, j₂, rfl⟩, rfl⟩, hv⟩
          exact (hch iU j₂).1 ▸ hv
        · intro hv
          let i0 : Fin K_U := ⟨0, hKU⟩
          let j0 : Fin K_W := ⟨0, hKW⟩
          let p0 := cs₂[i0.1 * K_W + j0.1]'(mul_add_lt_of_eq i0 j0 hlen₂)
          refine ⟨⟨(u₁.1 * C.numNodes + p0.2.1) * 2 + 0, incIdx_lt_of_right p0.2 b 0⟩,
            ⟨_, ⟨i0, j0, rfl⟩, rfl⟩, (hch i0 j0).1.symm ▸ hv⟩
      · intro x
        simp only [hb0, ↓reduceIte]
        rw [I.evalNode_sum x _ _ hnd,
          inceptionForm_input_sum C K_U K_W hKU hKW hstruct.smooth hstruct.decomposable halt
            hproper hne_in hdeg hr₁ hr₂ hsc hn₁ hn₂ x,
          list_sum_flatMap_c, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro iU _
        rw [List.map_map, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro j₂ _
        dsimp only [Function.comp_apply]
        exact congrArg _ ((hch iU j₂).2 x)
    · -- (prod, input) impossible
      rename_i cs₁ sc₂ fn₂
      exact (prod_ne_input_scope C hstruct.decomposable hproper huniv hr₁ hn₁ hn₂ hsc).elim
    · -- (prod, prod)
      rename_i cs₁ cs₂
      simp only [hn₁, hn₂] at hnd
      obtain ⟨matchFn, hmatch, hbij, hnd₁, hnd₂, hlist⟩ :=
        incMatchProdPairs_spec C hstruct hproper hne_in u₁ u₂ b hr₁ hr₂ hsc cs₁ cs₂ hn₁ hn₂
      have hch : ∀ c₁ ∈ cs₁,
          I.scopeNode (incIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ 1) =
            C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ ∧
          ∀ x, I.evalNode x (incIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ 1) =
            inceptionForm C K_U K_W hKU hKW
              (latLe C (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))
              ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ x := by
        intro c₁ hc₁
        obtain ⟨hm₂, hmsc⟩ := hmatch c₁ hc₁
        have hr₁' : C.IsReachable ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_prod_iff hn₁).mpr ⟨c₁, hc₁, rfl⟩)
        have hr₂' : C.IsReachable ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨matchFn c₁, hm₂, rfl⟩)
        have hact_c : IncActive C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
            ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ 1 :=
          ⟨hr₁', hr₂', hmsc.symm, by
            simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
            exact Or.inl ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).2 u₁ cs₁ hn₁ c₁ hc₁,
              (ProbabilisticCircuit.isAlternating_iff.mp halt).2 u₂ cs₂ hn₂ (matchFn c₁) hm₂⟩⟩
        have hres := ih _
          (hk ▸ incIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ b 1)
          _ _ 1 rfl hact_c
        simpa using hres
      constructor
      · rw [I.scopeNode_prod _ _ hnd, C.scopeNode_prod u₁ cs₁ hn₁, hlist]
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, hv⟩
          exact ⟨c₁, hc₁, (hch c₁ hc₁).1 ▸ hv⟩
        · rintro ⟨c₁, hc₁, hv⟩
          exact ⟨⟨(c₁.1 * C.numNodes + (matchFn c₁).1) * 2 + 1,
            incIdx_lt_of_left c₁ ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ b 1⟩,
            ⟨c₁, hc₁, rfl⟩, (hch c₁ hc₁).1.symm ▸ hv⟩
      · intro x
        have hA_eq : (if b.1 = 0 then latLt C (C.scopeNode u₁) else latLe C (C.scopeNode u₁)) =
            latLt C (C.scopeNode u₁) := by
          by_cases hb0 : b.1 = 0
          · simp [hb0]
          · simp only [hb0, ↓reduceIte] at hlayer ⊢
            rcases hlayer with ⟨hnp, _⟩ | ⟨_, _, hnot_sum⟩
            · exact (hnp cs₁ hn₁).elim
            · exact latLe_eq_latLt_of_notMem C _ hnot_sum
        rw [hA_eq, I.evalNode_prod x _ _ hnd, hlist, List.map_map,
          inceptionForm_prod_prod C K_U K_W hKU hKW hstruct hproper hne_in hdeg hr₁ hr₂ hsc
            hn₁ hn₂ hnd₁ hnd₂ matchFn hmatch hbij x]
        congr 1
        apply List.map_congr_left
        intro c₁ hc₁
        exact (hch c₁ hc₁).2 x
    · -- (prod, sum) impossible by `IncActive`
      rename_i cs₁ cs₂
      by_cases hb0 : b.1 = 0
      · simp only [hb0, ↓reduceIte] at hlayer; exact (hlayer.2 cs₂ hn₂).elim
      · simp only [hb0, ↓reduceIte] at hlayer
        rcases hlayer with ⟨hnp, _⟩ | ⟨_, ⟨cs', hcs'⟩, _⟩
        · exact (hnp cs₁ hn₁).elim
        · rw [hn₂] at hcs'; cases hcs'
    · -- (sum, input)
      rename_i cs₁ sc₂ fn₂
      have hb0 : b.1 ≠ 0 := by
        intro h0; simp only [h0, ↓reduceIte] at hlayer; exact hlayer.1 cs₁ hn₁
      have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hr₁ hn₁
      have hdeg₁ : cs₁.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen₁, hKU, hKW⟩
      simp only [hn₁, hn₂, hdeg₁, and_self, ↓reduceDIte] at hnd
      have hch : ∀ (iU : Fin K_U) (j₁ : Fin K_W),
          let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hlen₁)
          I.scopeNode (incIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ 0) = C.scopeNode u₁ ∧
          ∀ x, I.evalNode x (incIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ 0) =
            inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁))
              ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ x := by
        intro iU j₁ p₁
        have hp₁ : p₁ ∈ cs₁ := List.getElem_mem (mul_add_lt_of_eq iU j₁ hlen₁)
        have hr₁' : C.IsReachable ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩)
        have hsc₁ : C.scopeNode ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ = C.scopeNode u₁ :=
          hstruct.smooth.apply hn₁ hp₁
        have hact_c : IncActive C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ 0 :=
          ⟨hr₁', hr₂, hsc₁.trans hsc, by
            simp only [Fin.val_zero, ↓reduceIte]
            exact ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₁ cs₁ hn₁ p₁ hp₁,
              (fun cs h => by rw [hn₂] at h; cases h)⟩⟩
        have hres := ih _ (hk ▸ incIdx_lt_of_left p₁.2 u₂ b 0)
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ 0 rfl hact_c
        simpa [hsc₁] using hres
      constructor
      · rw [I.scopeNode_sum _ _ hnd]
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and]
        constructor
        · rintro ⟨_, ⟨_, ⟨iU, j₁, rfl⟩, rfl⟩, hv⟩
          exact (hch iU j₁).1 ▸ hv
        · intro hv
          let i0 : Fin K_U := ⟨0, hKU⟩
          let j0 : Fin K_W := ⟨0, hKW⟩
          let p0 := cs₁[i0.1 * K_W + j0.1]'(mul_add_lt_of_eq i0 j0 hlen₁)
          refine ⟨⟨(p0.2.1 * C.numNodes + u₂.1) * 2 + 0, incIdx_lt_of_left p0.2 u₂ b 0⟩,
            ⟨_, ⟨i0, j0, rfl⟩, rfl⟩, (hch i0 j0).1.symm ▸ hv⟩
      · intro x
        simp only [hb0, ↓reduceIte]
        rw [I.evalNode_sum x _ _ hnd,
          inceptionForm_sum_input C K_U K_W hKU hKW hstruct.smooth hstruct.decomposable halt
            hproper hne_in hdeg hr₁ hr₂ hn₁ hn₂ x,
          list_sum_flatMap_c, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro iU _
        rw [List.map_map, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro j₁ _
        dsimp only [Function.comp_apply]
        exact congrArg _ ((hch iU j₁).2 x)
    · -- (sum, prod) impossible by `IncActive`
      rename_i cs₁ cs₂
      by_cases hb0 : b.1 = 0
      · simp only [hb0, ↓reduceIte] at hlayer; exact (hlayer.1 cs₁ hn₁).elim
      · simp only [hb0, ↓reduceIte] at hlayer
        rcases hlayer with ⟨_, hnp⟩ | ⟨⟨cs', hcs'⟩, _, _⟩
        · exact (hnp cs₂ hn₂).elim
        · rw [hn₁] at hcs'; cases hcs'
    · -- (sum, sum)
      rename_i cs₁ cs₂
      have hb0 : b.1 ≠ 0 := by
        intro h0; simp only [h0, ↓reduceIte] at hlayer; exact hlayer.1 cs₁ hn₁
      have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hr₁ hn₁
      have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hr₂ hn₂
      have hdeg12 : cs₁.length = K_U * K_W ∧ cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W :=
        ⟨hlen₁, hlen₂, hKU, hKW⟩
      simp only [hn₁, hn₂, hdeg12, and_self, ↓reduceDIte] at hnd
      have hch : ∀ (iU : Fin K_U) (j₁ j₂ : Fin K_W),
          let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hlen₁)
          let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hlen₂)
          I.scopeNode (incIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩
              ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0) = C.scopeNode u₁ ∧
          ∀ x, I.evalNode x (incIdx C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩
              ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0) =
            inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁))
              ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ x := by
        intro iU j₁ j₂ p₁ p₂
        have hp₁ : p₁ ∈ cs₁ := List.getElem_mem (mul_add_lt_of_eq iU j₁ hlen₁)
        have hp₂ : p₂ ∈ cs₂ := List.getElem_mem (mul_add_lt_of_eq iU j₂ hlen₂)
        have hr₁' : C.IsReachable ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ :=
          C.isReachable_tail hr₁ ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩)
        have hr₂' : C.IsReachable ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩)
        have hsc₁ : C.scopeNode ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ = C.scopeNode u₁ :=
          hstruct.smooth.apply hn₁ hp₁
        have hsc₂ : C.scopeNode ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ = C.scopeNode u₂ :=
          hstruct.smooth.apply hn₂ hp₂
        have hact_c : IncActive C ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩
            ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0 :=
          ⟨hr₁', hr₂', hsc₁.trans (hsc.trans hsc₂.symm), by
            simp only [Fin.val_zero, ↓reduceIte]
            exact ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₁ cs₁ hn₁ p₁ hp₁,
              (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ cs₂ hn₂ p₂ hp₂⟩⟩
        have hres := ih _
          (hk ▸ incIdx_lt_of_left p₁.2 ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ b 0)
          _ _ 0 rfl hact_c
        simpa [hsc₁] using hres
      constructor
      · rw [I.scopeNode_sum _ _ hnd]
        ext v
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and]
        constructor
        · rintro ⟨_, ⟨_, ⟨iU, j₁, j₂, rfl⟩, rfl⟩, hv⟩
          exact (hch iU j₁ j₂).1 ▸ hv
        · intro hv
          let i0 : Fin K_U := ⟨0, hKU⟩
          let j0 : Fin K_W := ⟨0, hKW⟩
          let p1 := cs₁[i0.1 * K_W + j0.1]'(mul_add_lt_of_eq i0 j0 hlen₁)
          let p2 := cs₂[i0.1 * K_W + j0.1]'(mul_add_lt_of_eq i0 j0 hlen₂)
          refine ⟨⟨(p1.2.1 * C.numNodes + p2.2.1) * 2 + 0,
            incIdx_lt_of_left p1.2 ⟨p2.2.1, lt_trans p2.2.2 u₂.2⟩ b 0⟩,
            ⟨_, ⟨i0, j0, j0, rfl⟩, rfl⟩, (hch i0 j0 j0).1.symm ▸ hv⟩
      · intro x
        simp only [hb0, ↓reduceIte]
        rw [I.evalNode_sum x _ _ hnd,
          inceptionForm_sum_sum C K_U K_W hKU hKW hstruct.smooth hstruct.decomposable halt
            hproper hne_in hdeg hr₁ hr₂ hsc hn₁ hn₂ x,
          list_sum_flatMap_c, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro iU _
        rw [list_sum_flatMap_c, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro j₁ _
        rw [List.map_map, list_sum_finRange]
        apply Finset.sum_congr rfl
        intro j₂ _
        dsimp only [Function.comp_apply]
        exact congrArg _ ((hch iU j₁ j₂).2 x)

private theorem incActive_root (C : ProbabilisticCircuit ℂ Dom)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs) :
    IncActive C C.root C.root 1 := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  refine ⟨C.isReachable_root, C.isReachable_root, rfl, ?_⟩
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
  cases hn : C.nodes C.root with
  | input _ _ =>
    exact Or.inl ⟨(fun cs h => by cases h), (fun cs h => by cases h)⟩
  | sum _ =>
    exact Or.inl ⟨(fun cs h => by cases h), (fun cs h => by cases h)⟩
  | prod cs =>
    exact Or.inr ⟨⟨cs, rfl⟩, ⟨cs, rfl⟩,
      ProbabilisticCircuit.scope_eq_scopeNode_root C ▸
        root_scope_notMem_sumScope_of_prod C hdec hproper hne_in hn⟩

/-- `inceptionCircuit C K_U K_W` preserves the root scope `C.scope`. -/
theorem inceptionCircuit_scope (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    (inceptionCircuit C K_U K_W).scope = C.scope := by
  change (inceptionCircuitImpl C K_U K_W).scope = C.scope
  rw [ProbabilisticCircuit.scope_eq_scopeNode_root, ProbabilisticCircuit.scope_eq_scopeNode_root]
  exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
    C.root C.root 1 (incActive_root C hstruct.decomposable hproper huniv)).1

/-- `inceptionCircuit C K_U K_W` computes the exact unnormalized InceptionPC value
`∑_u |∑_w f_{C_aug}(x, u, w)|^2` (`main.tex:339`). -/
theorem inceptionCircuit_eval (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) (x : ∀ v : V, Dom v) :
    (inceptionCircuit C K_U K_W).eval x = ((inceptionUnnorm C K_U K_W x : ℝ) : ℂ) := by
  change (inceptionCircuitImpl C K_U K_W).eval x = _
  rw [ProbabilisticCircuit.eval_eq_evalNode_root]
  have h1 := (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
    C.root C.root 1 (incActive_root C hstruct.decomposable hproper huniv)).2 x
  change (inceptionCircuitImpl C K_U K_W).evalNode x (incIdx C C.root C.root 1) = _
  rw [h1]
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte, ← ProbabilisticCircuit.scope_eq_scopeNode_root,
    latLe_root, inceptionForm_univ_root]

/-- `inceptionCircuit C K_U K_W` is smooth, decomposable, and structured-decomposable
(`main.tex:339`). -/
theorem inceptionCircuit_isStructuredDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    (inceptionCircuit C K_U K_W).IsStructuredDecomposable := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  change (inceptionCircuitImpl C K_U K_W).IsStructuredDecomposable
  let I := inceptionCircuitImpl C K_U K_W
  have hprod_info : ∀ (idx : Fin I.numNodes) (cs : List (Fin idx.1)),
      I.nodes idx = .prod cs →
      ∃ (u₁ u₂ : Fin C.numNodes) (b : Fin 2) (cs₁ : List (Fin u₁.1)) (cs₂ : List (Fin u₂.1)),
        idx = incIdx C u₁ u₂ b ∧ IncActive C u₁ u₂ b ∧
        C.nodes u₁ = .prod cs₁ ∧ C.nodes u₂ = .prod cs₂ ∧
        I.scopeNode idx = C.scopeNode u₁ ∧
        I.prodChildScopes cs = C.prodChildScopes cs₁ ∧
        cs.Pairwise (fun c₁ c₂ =>
          Disjoint (I.scopeNode ⟨c₁.1, lt_trans c₁.2 idx.2⟩)
            (I.scopeNode ⟨c₂.1, lt_trans c₂.2 idx.2⟩)) := by
    intro idx cs hn
    obtain ⟨u₁, u₂, b, rfl⟩ := inc_idx_decode_exists C idx
    have hnd : incPairNode C K_U K_W u₁ u₂ b = .prod cs := by
      rw [← inceptionCircuit_nodes_incIdx C K_U K_W u₁ u₂ b]; exact hn
    unfold incPairNode at hnd
    by_cases hact : IncActive C u₁ u₂ b
    · simp only [hact, ↓reduceDIte] at hnd
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
      all_goals simp only [hn₁, hn₂] at hnd
      · split_ifs at hnd
      · cases hnd
      · split_ifs at hnd
      · cases hnd
      · rename_i cs₁ cs₂
        cases hnd
        obtain ⟨matchFn, hmatch, _, _, _, hlist⟩ :=
          incMatchProdPairs_spec C hstruct hproper hne_in u₁ u₂ b hact.1 hact.2.1 hact.2.2.1
            cs₁ cs₂ hn₁ hn₂
        have hsc_ch : ∀ c₁ ∈ cs₁,
            I.scopeNode (incIdx C ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
              ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ 1) =
            C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ := by
          intro c₁ hc₁
          obtain ⟨hm₂, hmsc⟩ := hmatch c₁ hc₁
          exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
            _ _ 1 ⟨C.isReachable_tail hact.1 ((C.isChild_prod_iff hn₁).mpr ⟨c₁, hc₁, rfl⟩),
              C.isReachable_tail hact.2.1 ((C.isChild_prod_iff hn₂).mpr ⟨matchFn c₁, hm₂, rfl⟩),
              hmsc.symm, by
                simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
                exact Or.inl ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).2 u₁ cs₁ hn₁ c₁ hc₁,
                  (ProbabilisticCircuit.isAlternating_iff.mp halt).2 u₂ cs₂ hn₂ (matchFn c₁)
                    hm₂⟩⟩).1
        refine ⟨u₁, u₂, b, cs₁, cs₂, rfl, hact, hn₁, hn₂, ?_, ?_, ?_⟩
        · exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
            u₁ u₂ b hact).1
        · ext T
          rw [I.mem_prodChildScopes_iff, C.mem_prodChildScopes_iff, hlist]
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, rfl⟩; exact ⟨c₁, hc₁, (hsc_ch c₁ hc₁).symm⟩
          · rintro ⟨c₁, hc₁, rfl⟩; exact ⟨_, ⟨c₁, hc₁, rfl⟩, hsc_ch c₁ hc₁⟩
        · rw [hlist, List.pairwise_map]
          exact (hstruct.decomposable.apply hn₁).imp_of_mem (fun {a a'} ha ha' hdisj => by
            change Disjoint (I.scopeNode (incIdx C ⟨a.1, lt_trans a.2 u₁.2⟩
                ⟨(matchFn a).1, lt_trans (matchFn a).2 u₂.2⟩ 1))
              (I.scopeNode (incIdx C ⟨a'.1, lt_trans a'.2 u₁.2⟩
                ⟨(matchFn a').1, lt_trans (matchFn a').2 u₂.2⟩ 1))
            rw [hsc_ch a ha, hsc_ch a' ha']; exact hdisj)
      · cases hnd
      · split_ifs at hnd
      · cases hnd
      · split_ifs at hnd
    · simp only [hact, ↓reduceDIte] at hnd; cases hnd
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro idx cs hn c hc
    obtain ⟨u₁, u₂, b, rfl⟩ := inc_idx_decode_exists C idx
    have hnd : incPairNode C K_U K_W u₁ u₂ b = .sum cs := by
      rw [← inceptionCircuit_nodes_incIdx C K_U K_W u₁ u₂ b]; exact hn
    unfold incPairNode at hnd
    by_cases hact : IncActive C u₁ u₂ b
    · have hsc_i : I.scopeNode (incIdx C u₁ u₂ b) = C.scopeNode u₁ :=
        (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
          u₁ u₂ b hact).1
      simp only [hact, ↓reduceDIte] at hnd
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
      all_goals simp only [hn₁, hn₂] at hnd
      · split_ifs at hnd
      · cases hnd
      · -- (input, sum)
        rename_i sc₁ fn₁ cs₂
        have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hact.2.1 hn₂
        have hdeg₂ : cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen₂, hKU, hKW⟩
        simp only [hdeg₂, and_self, ↓reduceDIte] at hnd; cases hnd
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨iU, j₂, rfl⟩
        let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hlen₂)
        have hp₂ : p₂ ∈ cs₂ := List.getElem_mem (mul_add_lt_of_eq iU j₂ hlen₂)
        rw [hsc_i]
        exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
          u₁ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0 ⟨hact.1,
            C.isReachable_tail hact.2.1 ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩),
            hact.2.2.1.trans (hstruct.smooth.apply hn₂ hp₂).symm, by
              simp only [Fin.val_zero, ↓reduceIte]
              exact ⟨(fun cs' h => by rw [hn₁] at h; cases h),
                (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ cs₂ hn₂ p₂ hp₂⟩⟩).1
      · cases hnd
      · cases hnd
      · cases hnd
      · -- (sum, input)
        rename_i cs₁ sc₂ fn₂
        have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hact.1 hn₁
        have hdeg₁ : cs₁.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen₁, hKU, hKW⟩
        simp only [hdeg₁, and_self, ↓reduceDIte] at hnd; cases hnd
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨iU, j₁, rfl⟩
        let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hlen₁)
        have hp₁ : p₁ ∈ cs₁ := List.getElem_mem (mul_add_lt_of_eq iU j₁ hlen₁)
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        rw [hsc_i, ← hsc₁]
        exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ u₂ 0 ⟨
            C.isReachable_tail hact.1 ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩),
            hact.2.1, hsc₁.trans hact.2.2.1, by
              simp only [Fin.val_zero, ↓reduceIte]
              exact ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₁ cs₁ hn₁ p₁ hp₁,
                (fun cs' h => by rw [hn₂] at h; cases h)⟩⟩).1
      · cases hnd
      · -- (sum, sum)
        rename_i cs₁ cs₂
        have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hact.1 hn₁
        have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hact.2.1 hn₂
        have hdeg12 : cs₁.length = K_U * K_W ∧ cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W :=
          ⟨hlen₁, hlen₂, hKU, hKW⟩
        simp only [hdeg12, and_self, ↓reduceDIte] at hnd; cases hnd
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨iU, j₁, j₂, rfl⟩
        let p₁ := cs₁[iU.1 * K_W + j₁.1]'(mul_add_lt_of_eq iU j₁ hlen₁)
        let p₂ := cs₂[iU.1 * K_W + j₂.1]'(mul_add_lt_of_eq iU j₂ hlen₂)
        have hp₁ : p₁ ∈ cs₁ := List.getElem_mem (mul_add_lt_of_eq iU j₁ hlen₁)
        have hp₂ : p₂ ∈ cs₂ := List.getElem_mem (mul_add_lt_of_eq iU j₂ hlen₂)
        have hsc₁ := hstruct.smooth.apply hn₁ hp₁
        have hsc₂ := hstruct.smooth.apply hn₂ hp₂
        rw [hsc_i, ← hsc₁]
        exact (inceptionCircuit_scope_and_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg
          ⟨p₁.2.1, lt_trans p₁.2.2 u₁.2⟩ ⟨p₂.2.1, lt_trans p₂.2.2 u₂.2⟩ 0 ⟨
            C.isReachable_tail hact.1 ((C.isChild_sum_iff hn₁).mpr ⟨p₁, hp₁, rfl⟩),
            C.isReachable_tail hact.2.1 ((C.isChild_sum_iff hn₂).mpr ⟨p₂, hp₂, rfl⟩),
            hsc₁.trans (hact.2.2.1.trans hsc₂.symm), by
              simp only [Fin.val_zero, ↓reduceIte]
              exact ⟨(ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₁ cs₁ hn₁ p₁ hp₁,
                (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ cs₂ hn₂ p₂ hp₂⟩⟩).1
    · simp only [hact, ↓reduceDIte] at hnd; cases hnd
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro idx cs hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpw⟩ := hprod_info idx cs hn
    exact hpw
  · intro i j cs₁ cs₂ hn₁ hn₂ hsc
    obtain ⟨u₁, _, _, csu₁, _, _, _, hnu₁, _, hsc₁, hpcs₁, _⟩ := hprod_info i cs₁ hn₁
    obtain ⟨v₁, _, _, csv₁, _, _, _, hnv₁, _, hsc₂, hpcs₂, _⟩ := hprod_info j cs₂ hn₂
    rw [hpcs₁, hpcs₂]
    exact hstruct.structured u₁ v₁ csu₁ csv₁ hnu₁ hnv₁ (hsc₁.symm.trans (hsc.trans hsc₂))

/-- Quadratic size upper bound `|inceptionCircuit C K_U K_W| ≤ 4 * |C|^2 + 3 * |C|`
(`main.tex:339`). -/
theorem inceptionCircuit_size_le (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ) :
    (inceptionCircuit C K_U K_W).size ≤ 4 * C.size ^ 2 + 3 * C.size := by
  classical
  change (inceptionCircuitImpl C K_U K_W).size ≤ 4 * C.size ^ 2 + 3 * C.size
  rw [ProbabilisticCircuit.size_eq_sum_outDegree]
  let eTriple : (Fin C.numNodes × Fin C.numNodes) × Fin 2 ≃ Fin (2 * (C.numNodes * C.numNodes)) :=
    { toFun := fun p => incIdx C p.1.1 p.1.2 p.2
      invFun := fun idx =>
        have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
        have hq : idx.1 / 2 < C.numNodes * C.numNodes := by have := idx.2; omega
        ((⟨(idx.1 / 2) / C.numNodes, Nat.div_lt_of_lt_mul hq⟩,
          ⟨(idx.1 / 2) % C.numNodes, Nat.mod_lt _ hM⟩),
         ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨⟨u₁, u₂⟩, b⟩ => by
        obtain ⟨_, h2, h3, h4⟩ := incIdx_decode C u₁ u₂ b
        exact Prod.ext (Prod.ext (Fin.ext h3) (Fin.ext h4)) (Fin.ext h2)
      right_inv := fun idx => by
        have hM : 0 < C.numNodes := Nat.pos_of_ne_zero (fun h0 => by have := C.root.2; omega)
        ext; dsimp only [incIdx]
        have h1 : C.numNodes * (idx.1 / 2 / C.numNodes) + idx.1 / 2 % C.numNodes = idx.1 / 2 :=
          Nat.div_add_mod (idx.1 / 2) C.numNodes
        have h2 : 2 * (idx.1 / 2) + idx.1 % 2 = idx.1 := Nat.div_add_mod idx.1 2
        linarith [mul_comm (idx.1 / 2 / C.numNodes) C.numNodes] }
  have hsum_eq : ∑ i : Fin (inceptionCircuitImpl C K_U K_W).numNodes,
      ((inceptionCircuitImpl C K_U K_W).nodes i).outDegree =
      ∑ p : Fin C.numNodes × Fin C.numNodes,
        ((incPairNode C K_U K_W p.1 p.2 0).outDegree +
          (incPairNode C K_U K_W p.1 p.2 1).outDegree) := by
    rw [← Fintype.sum_equiv eTriple
      (fun p => (incPairNode C K_U K_W p.1.1 p.1.2 p.2).outDegree)
      (fun i => ((inceptionCircuitImpl C K_U K_W).nodes i).outDegree)
      (fun p => (congrArg NodeKind.outDegree
        (inceptionCircuit_nodes_incIdx C K_U K_W p.1.1 p.1.2 p.2)).symm),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.sum_univ_two]
  rw [hsum_eq]
  have hpair_le : ∀ p : Fin C.numNodes × Fin C.numNodes,
      (incPairNode C K_U K_W p.1 p.2 0).outDegree +
        (incPairNode C K_U K_W p.1 p.2 1).outDegree ≤
      if C.IsReachable p.1 ∧ C.IsReachable p.2 then
        (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
          2 * (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
      else 0 := by
    intro ⟨u₁, u₂⟩
    have hsingle : ∀ b : Fin 2,
        (incPairNode C K_U K_W u₁ u₂ b).outDegree ≤
          if C.IsReachable u₁ ∧ C.IsReachable u₂ then
            if b.1 = 0 then
              match C.nodes u₁, C.nodes u₂ with
              | .prod cs₁, .prod _ => cs₁.length
              | _, _ => 0
            else
              match C.nodes u₁, C.nodes u₂ with
              | .prod cs₁, .prod _ => cs₁.length
              | .sum cs₁, .sum cs₂ => cs₁.length * cs₂.length
              | .sum cs₁, .input _ _ => cs₁.length
              | .input _ _, .sum cs₂ => cs₂.length
              | _, _ => 0
          else 0 := by
      intro b
      unfold incPairNode
      by_cases hact : IncActive C u₁ u₂ b
      · have hr : C.IsReachable u₁ ∧ C.IsReachable u₂ := ⟨hact.1, hact.2.1⟩
        simp only [hact, ↓reduceDIte, hr, and_self, ↓reduceIte]
        cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂
        · dsimp only; split_ifs <;> simp
        · dsimp only; split_ifs <;> simp
        · rename_i sc₁ fn₁ cs₂
          by_cases hb0 : b.1 = 0
          · have hns := hact.2.2.2; simp only [hb0, ↓reduceIte] at hns
            exact (hns.2 cs₂ hn₂).elim
          · dsimp only; simp only [hb0, ↓reduceIte]
            split_ifs with hdeg
            · simp only [NodeKind.outDegree_sum, List.length_flatMap, List.length_map,
                List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
              omega
            · simp
        · dsimp only; split_ifs <;> simp
        · rename_i cs₁ cs₂
          dsimp only; split_ifs
          all_goals exact List.length_filterMap_le _ _
        · dsimp only; split_ifs <;> simp
        · rename_i cs₁ sc₂ fn₂
          by_cases hb0 : b.1 = 0
          · have hns := hact.2.2.2; simp only [hb0, ↓reduceIte] at hns
            exact (hns.1 cs₁ hn₁).elim
          · dsimp only; simp only [hb0, ↓reduceIte]
            split_ifs with hdeg
            · simp only [NodeKind.outDegree_sum, List.length_flatMap, List.length_map,
                List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
              omega
            · simp
        · dsimp only; split_ifs <;> simp
        · rename_i cs₁ cs₂
          by_cases hb0 : b.1 = 0
          · have hns := hact.2.2.2; simp only [hb0, ↓reduceIte] at hns
            exact (hns.1 cs₁ hn₁).elim
          · dsimp only; simp only [hb0, ↓reduceIte]
            split_ifs with hdeg
            · simp only [NodeKind.outDegree_sum, List.length_flatMap, List.length_map,
                List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
              have hle : K_U * (K_W * K_W) ≤ (K_U * K_W) * (K_U * K_W) := by
                have h1 : K_U * (K_W * K_W) = (K_U * K_W) * K_W := by ring
                have h2 : K_W ≤ K_U * K_W := Nat.le_mul_of_pos_left K_W hdeg.2.2.1
                rw [h1]; exact Nat.mul_le_mul_left (K_U * K_W) h2
              rw [hdeg.1, hdeg.2.1]; exact hle
            · simp
      · simp only [hact, ↓reduceDIte, NodeKind.outDegree_input]; exact Nat.zero_le _
    have h0 := hsingle 0
    have h1 := hsingle 1
    by_cases hr : C.IsReachable u₁ ∧ C.IsReachable u₂
    · simp only [hr, and_self, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero] at h0 h1 ⊢
      cases hn₁ : C.nodes u₁ <;> cases hn₂ : C.nodes u₂ <;>
        simp only [hn₁, hn₂, NodeKind.outDegree_input, NodeKind.outDegree_prod,
          NodeKind.outDegree_sum] at h0 h1 ⊢ <;>
        first
        | exact le_trans (Nat.add_le_add h0 h1) (by omega)
        | exact le_trans (Nat.add_le_add h0 h1)
            (by rw [zero_add, add_assoc]; exact Nat.le_add_right _ _)
    · simp only [hr, ↓reduceIte] at h0 h1 ⊢; omega
  let R := C.reachableNodes
  have hsum_deg_R : ∑ u ∈ R, (C.nodes u).outDegree ≤ C.size := by
    rw [ProbabilisticCircuit.size_eq_sum_outDegree]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcard_R : R.card ≤ C.size + 1 := C.card_reachableNodes_le_size_add_one
  have hfilter : ∑ p : Fin C.numNodes × Fin C.numNodes,
      (if C.IsReachable p.1 ∧ C.IsReachable p.2 then
        (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
          2 * (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
      else 0) =
      (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) +
      2 * ((∑ u₁ ∈ R, (C.nodes u₁).outDegree) * R.card) +
      R.card * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) := by
    rw [← Finset.sum_filter]
    have heqR : (Finset.univ : Finset (Fin C.numNodes × Fin C.numNodes)).filter
        (fun p => C.IsReachable p.1 ∧ C.IsReachable p.2) = R ×ˢ R := by
      ext ⟨u₁, u₂⟩; simp [R, ProbabilisticCircuit.mem_reachableNodes_iff]
    rw [heqR, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      smul_eq_mul]
    ring
  calc ∑ p : Fin C.numNodes × Fin C.numNodes,
        ((incPairNode C K_U K_W p.1 p.2 0).outDegree +
          (incPairNode C K_U K_W p.1 p.2 1).outDegree)
      ≤ ∑ p : Fin C.numNodes × Fin C.numNodes,
          if C.IsReachable p.1 ∧ C.IsReachable p.2 then
            (C.nodes p.1).outDegree * (C.nodes p.2).outDegree +
              2 * (C.nodes p.1).outDegree + (C.nodes p.2).outDegree
          else 0 := Finset.sum_le_sum (fun p _ => hpair_le p)
    _ = (∑ u₁ ∈ R, (C.nodes u₁).outDegree) * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) +
        2 * ((∑ u₁ ∈ R, (C.nodes u₁).outDegree) * R.card) +
        R.card * (∑ u₂ ∈ R, (C.nodes u₂).outDegree) := hfilter
    _ ≤ C.size * C.size + 2 * (C.size * (C.size + 1)) + (C.size + 1) * C.size := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul hsum_deg_R hsum_deg_R)
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hsum_deg_R hcard_R)))
          (Nat.mul_le_mul hcard_R hsum_deg_R)
    _ = 4 * C.size ^ 2 + 3 * C.size := by ring

/-- Theorem 3 (`thm:tract_model`, `main.tex:338-344`): given a smooth, structured-decomposable,
alternating complex PC `C` (with proper internal nodes, univariate inputs, and uniform sum
out-degree `K_U * K_W`), there exists a smooth, structured-decomposable complex PC `C_Inception`
of quadratic size `≤ 4 * |C|^2 + 3 * |C|` computing `∑_u |∑_w f_{C_aug}(x, u, w)|^2`. -/
theorem thm_tract_model (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    ∃ Cinc : ProbabilisticCircuit ℂ Dom,
      Cinc.IsStructuredDecomposable ∧ Cinc.scope = C.scope ∧
      Cinc.size ≤ 4 * C.size ^ 2 + 3 * C.size ∧
      ∀ x, Cinc.eval x = ((inceptionUnnorm C K_U K_W x : ℝ) : ℂ) :=
  ⟨inceptionCircuit C K_U K_W,
    inceptionCircuit_isStructuredDecomposable C K_U K_W hKU hKW hstruct halt hproper huniv hdeg,
    inceptionCircuit_scope C K_U K_W hKU hKW hstruct halt hproper huniv hdeg,
    inceptionCircuit_size_le C K_U K_W,
    inceptionCircuit_eval C K_U K_W hKU hKW hstruct halt hproper huniv hdeg⟩

end InceptionCircuit

section SpecialCases

variable {V : Type*} [DecidableEq V] {Dom : V → Type u}

private noncomputable abbrev sqNormMonotoneCircuitImpl (C : ProbabilisticCircuit ℂ Dom) :
    ProbabilisticCircuit ℝ Dom :=
  { numNodes := C.numNodes
    nodes := fun i =>
      match C.nodes i with
      | .input sc fn => .input sc (fun a => ‖fn a‖ ^ 2)
      | .prod cs => .prod cs
      | .sum cs => .sum (cs.map (fun p => (‖p.1‖ ^ 2, p.2)))
    root := C.root }

/-- Monotone real PC obtained from a complex PC `C` by squaring the modulus of every sum-node
weight and input function while keeping the exact same DAG (`main.tex:346`). -/
noncomputable def sqNormMonotoneCircuit (C : ProbabilisticCircuit ℂ Dom) :
    ProbabilisticCircuit ℝ Dom :=
  sqNormMonotoneCircuitImpl C

private theorem sqNormMonotoneCircuit_scopeNode (C : ProbabilisticCircuit ℂ Dom)
    (i : Fin C.numNodes) :
    (sqNormMonotoneCircuitImpl C).scopeNode i = C.scopeNode i := by
  induction h : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst h
    cases hn : C.nodes i with
    | input sc fn =>
      have hn' : (sqNormMonotoneCircuitImpl C).nodes i = .input sc (fun a => ‖fn a‖ ^ 2) := by
        dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
      rw [(sqNormMonotoneCircuitImpl C).scopeNode_input i _ _ hn', C.scopeNode_input i _ _ hn]
    | prod cs =>
      have hn' : (sqNormMonotoneCircuitImpl C).nodes i = .prod cs := by
        dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
      rw [(sqNormMonotoneCircuitImpl C).scopeNode_prod i _ hn', C.scopeNode_prod i _ hn]
      exact Finset.biUnion_congr rfl (fun c _ => ih c.1 c.2 ⟨c.1, lt_trans c.2 i.2⟩ rfl)
    | sum cs =>
      have hn' : (sqNormMonotoneCircuitImpl C).nodes i =
          .sum (cs.map (fun p => (‖p.1‖ ^ 2, p.2))) := by
        dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
      rw [(sqNormMonotoneCircuitImpl C).scopeNode_sum i _ hn', C.scopeNode_sum i _ hn]
      have hmap : (cs.map (fun p => (‖p.1‖ ^ 2, p.2))).map Prod.snd = cs.map Prod.snd := by
        rw [List.map_map]; rfl
      rw [hmap]
      exact Finset.biUnion_congr rfl (fun c _ => ih c.1 c.2 ⟨c.1, lt_trans c.2 i.2⟩ rfl)

/-- `sqNormMonotoneCircuit C` has the exact same size as `C`. -/
theorem sqNormMonotoneCircuit_size (C : ProbabilisticCircuit ℂ Dom) :
    (sqNormMonotoneCircuit C).size = C.size := by
  change (sqNormMonotoneCircuitImpl C).size = C.size
  rw [ProbabilisticCircuit.size_eq_sum_outDegree, ProbabilisticCircuit.size_eq_sum_outDegree]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [sqNormMonotoneCircuitImpl]
  cases C.nodes i <;> simp

/-- `sqNormMonotoneCircuit C` is monotone (all input values and sum weights are non-negative). -/
theorem sqNormMonotoneCircuit_isMonotone (C : ProbabilisticCircuit ℂ Dom) :
    (sqNormMonotoneCircuit C).IsMonotone := by
  change (sqNormMonotoneCircuitImpl C).IsMonotone
  rw [ProbabilisticCircuit.isMonotone_iff]
  constructor
  · intro i sc fn hn' a
    dsimp only [sqNormMonotoneCircuitImpl] at hn'
    cases hn : C.nodes i with
    | input sc₀ fn₀ => rw [hn] at hn'; cases hn'; exact sq_nonneg _
    | prod _ => rw [hn] at hn'; cases hn'
    | sum _ => rw [hn] at hn'; cases hn'
  · intro i cs' hn' c' hc'
    dsimp only [sqNormMonotoneCircuitImpl] at hn'
    cases hn : C.nodes i with
    | input _ _ => rw [hn] at hn'; cases hn'
    | prod _ => rw [hn] at hn'; cases hn'
    | sum cs =>
      rw [hn] at hn'; cases hn'
      rcases List.mem_map.mp hc' with ⟨p, _, rfl⟩
      exact sq_nonneg _

/-- `sqNormMonotoneCircuit C` retains structured decomposability. -/
theorem sqNormMonotoneCircuit_isStructuredDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (h : C.IsStructuredDecomposable) :
    (sqNormMonotoneCircuit C).IsStructuredDecomposable := by
  change (sqNormMonotoneCircuitImpl C).IsStructuredDecomposable
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilisticCircuit.isSmooth_iff]
    intro i cs' hn' c' hc'
    dsimp only [sqNormMonotoneCircuitImpl] at hn'
    cases hn : C.nodes i with
    | input _ _ => rw [hn] at hn'; cases hn'
    | prod _ => rw [hn] at hn'; cases hn'
    | sum cs =>
      rw [hn] at hn'; cases hn'
      rcases List.mem_map.mp hc' with ⟨p, hp, rfl⟩
      rw [sqNormMonotoneCircuit_scopeNode, sqNormMonotoneCircuit_scopeNode]
      exact h.smooth.apply hn (c := p) hp
  · rw [ProbabilisticCircuit.isDecomposable_iff]
    intro i cs' hn'
    dsimp only [sqNormMonotoneCircuitImpl] at hn'
    cases hn : C.nodes i with
    | input _ _ => rw [hn] at hn'; cases hn'
    | sum _ => rw [hn] at hn'; cases hn'
    | prod cs =>
      rw [hn] at hn'; cases hn'
      exact (h.decomposable.apply hn).imp (fun {c₁ c₂} hd => by
        rw [sqNormMonotoneCircuit_scopeNode, sqNormMonotoneCircuit_scopeNode]; exact hd)
  · intro i j cs₁ cs₂ hn₁' hn₂' hsc
    dsimp only [sqNormMonotoneCircuitImpl] at hn₁' hn₂'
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
        rw [sqNormMonotoneCircuit_scopeNode, sqNormMonotoneCircuit_scopeNode] at hsc
        have hpeq := h.structured i j cs₁ cs₂ hn₁ hn₂ hsc
        ext S
        rw [(sqNormMonotoneCircuitImpl C).mem_prodChildScopes_iff,
          (sqNormMonotoneCircuitImpl C).mem_prodChildScopes_iff]
        simp only [sqNormMonotoneCircuit_scopeNode]
        simpa [C.mem_prodChildScopes_iff] using Finset.ext_iff.mp hpeq S

private theorem ofReal_list_prod (l : List ℝ) :
    ((l.prod : ℝ) : ℂ) = (l.map (fun r : ℝ => (r : ℂ))).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem ofReal_list_sum (l : List ℝ) :
    ((l.sum : ℝ) : ℂ) = (l.map (fun r : ℝ => (r : ℂ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Special Case 1 (`main.tex:346`): setting `K_W = 1` recovers the linear-size monotone real PC
`sqNormMonotoneCircuit C` (same DAG, squared weights and input functions, `size = C.size`). -/
theorem inception_monotone_recovery (C : ProbabilisticCircuit ℂ Dom)
    (K_U : ℕ) (hKU : 0 < K_U)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * 1))
    (hcons : C.HasSumConsistentProdChildren) (x : ∀ v : V, Dom v) :
    (sqNormMonotoneCircuit C).eval x = inceptionUnnorm C K_U 1 x := by
  classical
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  have hnode : ∀ k : ℕ, ∀ u : Fin C.numNodes, u.1 = k → C.IsReachable u →
      (((sqNormMonotoneCircuitImpl C).evalNode x u : ℝ) : ℂ) =
        inceptionForm C K_U 1 hKU Nat.one_pos
          (if (∃ cs, C.nodes u = .sum cs) then latLe C (C.scopeNode u)
           else latLt C (C.scopeNode u)) u u x := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu hru
      subst hu
      cases hn : C.nodes u with
      | input sc fn =>
        have hn' : (sqNormMonotoneCircuitImpl C).nodes u = .input sc (fun a => ‖fn a‖ ^ 2) := by
          dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
        rw [(sqNormMonotoneCircuitImpl C).evalNode_input x u _ _ hn']
        simp only [reduceCtorEq, exists_false, ↓reduceIte]
        rw [(inceptionForm_input_input C K_U 1 hKU Nat.one_pos hproper huniv hru hru hn hn x).1,
          Complex.mul_conj', Complex.ofReal_pow]
      | prod cs =>
        have hn' : (sqNormMonotoneCircuitImpl C).nodes u = .prod cs := by
          dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
        rw [(sqNormMonotoneCircuitImpl C).evalNode_prod x u _ hn', ofReal_list_prod, List.map_map]
        simp only [reduceCtorEq, exists_false, ↓reduceIte]
        have hnd : cs.Nodup := by
          obtain ⟨_, _, _, hnd, _, _⟩ :=
            incMatchProdPairs_spec C hstruct hproper hne_in u u 0 hru hru rfl cs cs hn hn
          exact hnd
        rw [inceptionForm_prod_prod C K_U 1 hKU Nat.one_pos hstruct hproper hne_in hdeg
          hru hru rfl hn hn hnd hnd id (fun c hc => ⟨hc, rfl⟩)
          (fun c hc => ⟨c, ⟨hc, rfl⟩, fun _ ⟨_, h⟩ => h⟩) x]
        congr 1
        apply List.map_congr_left
        intro c hc
        dsimp only [Function.comp_apply]
        let c' : Fin C.numNodes := ⟨c.1, lt_trans c.2 u.2⟩
        have hrc' : C.IsReachable c' :=
          C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
        rw [ih c.1 c.2 c' rfl hrc']
        cases hnc : C.nodes c' with
        | sum cs_c =>
          simp only [NodeKind.sum.injEq, exists_eq', ↓reduceIte]
          rfl
        | prod cs_c =>
          exact ((ProbabilisticCircuit.isAlternating_iff.mp halt).2 u cs hn c hc cs_c hnc).elim
        | input sc_c fn_c =>
          simp only [reduceCtorEq, exists_false, ↓reduceIte]
          have hnot_sum : C.scopeNode c' ∉ sumScopeFinset C := by
            intro hmem
            rcases mem_sumScopeFinset_iff.mp hmem with ⟨s, hrs, ⟨cs_s, hns⟩, hsc_s⟩
            rw [C.scopeNode_input c' sc_c fn_c hnc] at hsc_s
            exact (ProbabilisticCircuit.hasSumConsistentProdChildren_iff.mp hcons)
              u cs hru hn c hc sc_c fn_c hnc s cs_s hrs hns hsc_s
          rw [latLe_eq_latLt_of_notMem C _ hnot_sum]
          rfl
      | sum cs =>
        have hn' : (sqNormMonotoneCircuitImpl C).nodes u =
            .sum (cs.map (fun p => (‖p.1‖ ^ 2, p.2))) := by
          dsimp [sqNormMonotoneCircuitImpl]; rw [hn]
        have hlen : cs.length = K_U * 1 := hdeg.apply hru hn
        rw [(sqNormMonotoneCircuitImpl C).evalNode_sum x u _ hn', List.map_map,
          ofReal_list_sum, List.map_map]
        simp only [NodeKind.sum.injEq, exists_eq', ↓reduceIte]
        rw [inceptionForm_sum_sum C K_U 1 hKU Nat.one_pos hstruct.smooth hstruct.decomposable halt
          hproper hne_in hdeg hru hru rfl hn hn x]
        have hlist_fin :
            (cs.map (fun p => ((‖p.1‖ ^ 2 *
              (sqNormMonotoneCircuitImpl C).evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩ : ℝ) : ℂ))).sum =
            ∑ iU : Fin K_U,
              let p := cs[iU.1]'(by have := iU.2; omega)
              ((‖p.1‖ ^ 2 *
                (sqNormMonotoneCircuitImpl C).evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩ : ℝ) : ℂ) := by
          rw [← List.sum_ofFn (f := fun iU : Fin K_U =>
            let p := cs[iU.1]'(by have := iU.2; omega)
            ((‖p.1‖ ^ 2 *
              (sqNormMonotoneCircuitImpl C).evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩ : ℝ) : ℂ))]
          congr 1
          apply List.ext_getElem
          · simp [hlen]
          · intro idx h1 h2
            simp [List.getElem_ofFn]
        change (cs.map (fun p => ((‖p.1‖ ^ 2 *
            (sqNormMonotoneCircuitImpl C).evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩ : ℝ) : ℂ))).sum = _
        rw [hlist_fin]
        apply Finset.sum_congr rfl
        intro iU _
        simp only [Fin.sum_univ_one, Fin.val_zero, mul_one, add_zero]
        let p := cs[iU.1]'(by have := iU.2; omega)
        have hpmem : p ∈ cs := List.getElem_mem _
        have hrp : C.IsReachable ⟨p.2.1, lt_trans p.2.2 u.2⟩ :=
          C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨p, hpmem, rfl⟩)
        have hns : ¬ ∃ cs', C.nodes ⟨p.2.1, lt_trans p.2.2 u.2⟩ = .sum cs' := fun ⟨cs', h⟩ =>
          (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn p hpmem cs' h
        have hsc_p : C.scopeNode ⟨p.2.1, lt_trans p.2.2 u.2⟩ = C.scopeNode u :=
          hstruct.smooth.apply hn hpmem
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
          ih p.2.1 p.2.2 ⟨p.2.1, lt_trans p.2.2 u.2⟩ rfl hrp]
        simp only [hns, ↓reduceIte, hsc_p]
        rfl
  have hroot := hnode C.root.1 C.root rfl C.isReachable_root
  have hroot_eq :
      (if (∃ cs, C.nodes C.root = .sum cs) then latLe C (C.scopeNode C.root)
       else latLt C (C.scopeNode C.root)) = Finset.univ := by
    rw [← ProbabilisticCircuit.scope_eq_scopeNode_root, ← latLe_root C]
    split_ifs with hsum
    · rfl
    · cases hn : C.nodes C.root with
      | sum cs => exact (hsum ⟨cs, hn⟩).elim
      | prod cs =>
        exact (latLe_eq_latLt_of_notMem C C.scope
          (root_scope_notMem_sumScope_of_prod C hstruct.decomposable hproper hne_in hn)).symm
      | input sc fn =>
        have hnot : C.scope ∉ sumScopeFinset C := by
          intro hmem
          rcases mem_sumScopeFinset_iff.mp hmem with ⟨s, hrs, ⟨cs_s, hns⟩, _⟩
          rw [ProbabilisticCircuit.isReachable_iff] at hrs
          cases hrs using Relation.ReflTransGen.head_induction_on with
          | refl => rw [hn] at hns; cases hns
          | head hab _ => exact (C.not_isChild_of_input hn hab).elim
        exact (latLe_eq_latLt_of_notMem C C.scope hnot).symm
  rw [hroot_eq, inceptionForm_univ_root] at hroot
  change (sqNormMonotoneCircuitImpl C).eval x = inceptionUnnorm C K_U 1 x
  rw [ProbabilisticCircuit.eval_eq_evalNode_root]
  exact Complex.ofReal_injective hroot

/-- Special Case 2 (`main.tex:346`): setting `K_U = 1` marginalizes all latent variables `W` back
to `C.eval x`, so `inceptionUnnorm C 1 K_W x = ‖C.eval x‖ ^ 2`. -/
theorem inception_squared_recovery (C : ProbabilisticCircuit ℂ Dom)
    (K_W : ℕ) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (1 * K_W))
    (hcons : C.HasSumConsistentProdChildren) (x : ∀ v : V, Dom v) :
    inceptionUnnorm C 1 K_W x = ‖C.eval x‖ ^ 2 := by
  classical
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  have hnode : ∀ k : ℕ, ∀ u : Fin C.numNodes, ∀ A : Finset (SumScope C),
      u.1 = k → C.IsReachable u →
      A = (if (∃ cs, C.nodes u = .sum cs) then latLe C (C.scopeNode u)
           else latLt C (C.scopeNode u)) →
      (∑ wA : ↥A → Fin K_W,
        (augmentedCircuit C 1 K_W).evalNode
          (augAssign C x (fun _ => 0) (extLat wA ⟨0, hKW⟩)) (augOrigIdx C 1 K_W u)) =
      C.evalNode x u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u A hu hru hA
      subst hu
      cases hn : C.nodes u with
      | input sc fn =>
        have hAe : A = latLt C (C.scopeNode u) := hA.trans (by simp [hn])
        subst hAe
        have hlt_e : latLt C (C.scopeNode u) = ∅ :=
          latLt_eq_empty_of_card_one C hproper hne_in _
            (by rw [C.scopeNode_input u sc fn hn]; exact huniv.apply hn)
        simp only [augmentedCircuit_evalNode_input C 1 K_W x _ _ u hru sc fn hn,
          C.evalNode_input x u sc fn hn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, hlt_e, Finset.card_empty, pow_zero, one_nsmul]
      | prod cs =>
        have hAe : A = latLt C (C.scopeNode u) := hA.trans (by simp [hn])
        subst hAe
        have hnd : cs.Nodup := by
          obtain ⟨_, _, _, hnd, _, _⟩ :=
            incMatchProdPairs_spec C hstruct hproper hne_in u u 0 hru hru rfl cs cs hn hn
          exact hnd
        have hu0 : (fun _ : SumScope C => (0 : Fin 1)) =
            extLat (fun _ : ↥(latLt C (C.scopeNode u)) => (0 : Fin 1)) ⟨0, Nat.one_pos⟩ := by
          funext T; exact (Fin.eq_zero _).symm
        rw [hu0, sum_w_prod_biUnion C 1 K_W Nat.one_pos hKW hstruct hproper hne_in hdeg hru hn
          hnd x, C.evalNode_prod x u cs hn, ← List.prod_toFinset _ hnd]
        apply Finset.prod_congr rfl
        intro c hc
        have hcmem : c ∈ cs := List.mem_toFinset.mp hc
        let c' : Fin C.numNodes := ⟨c.1, lt_trans c.2 u.2⟩
        have hrc' : C.IsReachable c' :=
          C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c, hcmem, rfl⟩)
        rw [← hu0]
        cases hnc : C.nodes c' with
        | sum cs_c =>
          exact ih c.1 c.2 c' (latLe C (C.scopeNode c')) rfl hrc' (by simp [hnc])
        | prod cs_c =>
          exact ((ProbabilisticCircuit.isAlternating_iff.mp halt).2 u cs hn c hcmem cs_c hnc).elim
        | input sc_c fn_c =>
          have hnot_sum : C.scopeNode c' ∉ sumScopeFinset C := by
            intro hmem
            rcases mem_sumScopeFinset_iff.mp hmem with ⟨s, hrs, ⟨cs_s, hns⟩, hsc_s⟩
            rw [C.scopeNode_input c' sc_c fn_c hnc] at hsc_s
            exact (ProbabilisticCircuit.hasSumConsistentProdChildren_iff.mp hcons)
              u cs hru hn c hcmem sc_c fn_c hnc s cs_s hrs hns hsc_s
          exact ih c.1 c.2 c' (latLe C (C.scopeNode c')) rfl hrc' (by
            simp [hnc, latLe_eq_latLt_of_notMem C _ hnot_sum])
      | sum cs =>
        have hlen : cs.length = 1 * K_W := hdeg.apply hru hn
        have hS : C.scopeNode u ∈ sumScopeFinset C :=
          mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩
        obtain ⟨hins, hnot⟩ := latLe_eq_insert_latLt C (C.scopeNode u) hS
        have hAe : A = insert ⟨C.scopeNode u, hS⟩ (latLt C (C.scopeNode u)) :=
          (hA.trans (by simp [hn])).trans hins
        subst hAe
        have hu0 : (fun _ : SumScope C => (0 : Fin 1)) =
            extLat ((piInsertEquiv hnot (Fin 1)).symm (0, fun _ => 0)) ⟨0, Nat.one_pos⟩ := by
          funext T; exact (Fin.eq_zero _).symm
        rw [hu0, sum_w_insert_sum C 1 K_W Nat.one_pos hKW hstruct.smooth hstruct.decomposable halt
          hproper hne_in hdeg hru hn x 0 (fun _ => 0), C.evalNode_sum x u cs hn]
        have hlist_fin :
            (cs.map (fun p => p.1 * C.evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩)).sum =
            ∑ jW : Fin K_W,
              let p := cs[jW.1]'(by have := jW.2; omega)
              p.1 * C.evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩ := by
          rw [← List.sum_ofFn (f := fun jW : Fin K_W =>
            let p := cs[jW.1]'(by have := jW.2; omega)
            p.1 * C.evalNode x ⟨p.2.1, lt_trans p.2.2 u.2⟩)]
          congr 1
          apply List.ext_getElem
          · simp [hlen]
          · intro idx h1 h2; simp [List.getElem_ofFn]
        rw [hlist_fin]
        apply Finset.sum_congr rfl
        intro jW _
        simp only [Fin.val_zero, zero_mul, zero_add]
        congr 1
        let p := cs[jW.1]'(by have := jW.2; omega)
        have hpmem : p ∈ cs := List.getElem_mem _
        have hrp : C.IsReachable ⟨p.2.1, lt_trans p.2.2 u.2⟩ :=
          C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨p, hpmem, rfl⟩)
        have hns : ¬ ∃ cs', C.nodes ⟨p.2.1, lt_trans p.2.2 u.2⟩ = .sum cs' := fun ⟨cs', h⟩ =>
          (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn p hpmem cs' h
        have hsc_p : C.scopeNode ⟨p.2.1, lt_trans p.2.2 u.2⟩ = C.scopeNode u :=
          hstruct.smooth.apply hn hpmem
        have hu0' : extLat (fun _ : ↥(latLt C (C.scopeNode u)) => (0 : Fin 1)) ⟨0, Nat.one_pos⟩ =
            fun _ => 0 := by funext T; exact Fin.eq_zero _
        rw [hu0']
        exact ih p.2.1 p.2.2 ⟨p.2.1, lt_trans p.2.2 u.2⟩ (latLt C (C.scopeNode u)) rfl hrp
          (by simp [hns, hsc_p])
  have hroot_eq :
      (if (∃ cs, C.nodes C.root = .sum cs) then latLe C (C.scopeNode C.root)
       else latLt C (C.scopeNode C.root)) = Finset.univ := by
    rw [← ProbabilisticCircuit.scope_eq_scopeNode_root, ← latLe_root C]
    split_ifs with hsum
    · rfl
    · cases hn : C.nodes C.root with
      | sum cs => exact (hsum ⟨cs, hn⟩).elim
      | prod cs =>
        exact (latLe_eq_latLt_of_notMem C C.scope
          (root_scope_notMem_sumScope_of_prod C hstruct.decomposable hproper hne_in hn)).symm
      | input sc fn =>
        have hnot : C.scope ∉ sumScopeFinset C := by
          intro hmem
          rcases mem_sumScopeFinset_iff.mp hmem with ⟨s, hrs, ⟨cs_s, hns⟩, _⟩
          rw [ProbabilisticCircuit.isReachable_iff] at hrs
          cases hrs using Relation.ReflTransGen.head_induction_on with
          | refl => rw [hn] at hns; cases hns
          | head hab _ => exact (C.not_isChild_of_input hn hab).elim
        exact (latLe_eq_latLt_of_notMem C C.scope hnot).symm
  have hroot := hnode C.root.1 C.root Finset.univ rfl C.isReachable_root hroot_eq.symm
  rw [inceptionUnnorm_eq, Fintype.sum_unique]
  let eW : (↥(Finset.univ : Finset (SumScope C)) → Fin K_W) ≃ (SumScope C → Fin K_W) :=
    { toFun := fun f T => f ⟨T, Finset.mem_univ T⟩
      invFun := fun g a => g a.1
      left_inv := fun f => by funext ⟨T, hT⟩; rfl
      right_inv := fun g => rfl }
  have hsum_w :
      (∑ wA : SumScope C → Fin K_W,
        (augmentedCircuit C 1 K_W).eval (augAssign C x (default : SumScope C → Fin 1) wA)) =
      C.eval x := by
    rw [← Fintype.sum_equiv eW _ _ (fun wA => ?_)]
    · rw [ProbabilisticCircuit.eval_eq_evalNode_root]; exact hroot
    · rw [ProbabilisticCircuit.eval_eq_evalNode_root, ← augOrigIdx_root]
      have hw : extLat wA ⟨0, hKW⟩ = eW wA := by
        funext T; exact extLat_apply_of_mem wA ⟨0, hKW⟩ (Finset.mem_univ T)
      have hd : (default : SumScope C → Fin 1) = fun _ => 0 := by
        funext T; exact Fin.eq_zero _
      rw [hw, hd]
  rw [hsum_w]

end SpecialCases

end Papers.arxiv_2408_00876

end
