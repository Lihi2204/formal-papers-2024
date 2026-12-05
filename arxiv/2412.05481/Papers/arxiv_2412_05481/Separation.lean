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

public import Papers.arxiv_2412_05481.Composition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Separation between `X`-Determinism and `X`-Firstness (Theorem 9)

This module formalizes Theorem 9 (`thm:succinct`, `main.tex:779-781`) and Appendix A.6
(`main.tex:1405-1473`) of *"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`):

* `hmmCircuit`: the linear-size (`≤ 8n` edges) smooth, structured decomposable, deterministic,
  `X`-deterministic, univariate HMM probabilistic circuit (`fig:separation_1`).
* `xFirst_eval_eq_linear_comb_Y_nodes` & `xFirst_Y_nodes_span`: Appendix A.6 linear-combination
  lemma and spanning-set corollary showing that every `X`-first univariate circuit computing
  `hmmCircuit` has at least `2^n` nodes of scope `Y_n`.
* `exponential_separation`: **Theorem 9** (`2^n` lower bound vs. `≤ 8n` upper bound).
* `counterexample_thm9_without_univariate`: sharpness witness showing `IsUnivariate` is necessary.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

namespace AlgCircuit

/-! ## Theorem 9 (Exponential Separation between `X`-Determinism and `X`-Firstness) -/

/-- Node space for the linear-size HMM circuit `hmmCircuit n` over `X_n ∪ Y_n` (`Fin n ⊕ Fin n`),
following Figure 4 (`fig:separation_1`, `main.tex:1228-1366`).
Each index `i : Fin n` has 7 local nodes (`xT, yT, xF, yF, pT, pF, sum`) and 1 chain node
`chain i`. -/
inductive HmmNode (n : ℕ) where
  | xT (i : Fin n)
  | yT (i : Fin n)
  | xF (i : Fin n)
  | yF (i : Fin n)
  | pT (i : Fin n)
  | pF (i : Fin n)
  | sum (i : Fin n)
  | chain (i : Fin n)
  deriving DecidableEq

/-- Equivalence between `HmmNode n` and `Fin 8 × Fin n`. -/
def hmmNodeEquiv (n : ℕ) : HmmNode n ≃ Fin 8 × Fin n where
  toFun
    | .xT i => (0, i)
    | .yT i => (1, i)
    | .xF i => (2, i)
    | .yF i => (3, i)
    | .pT i => (4, i)
    | .pF i => (5, i)
    | .sum i => (6, i)
    | .chain i => (7, i)
  invFun
    | (⟨0, _⟩, i) => .xT i
    | (⟨1, _⟩, i) => .yT i
    | (⟨2, _⟩, i) => .xF i
    | (⟨3, _⟩, i) => .yF i
    | (⟨4, _⟩, i) => .pT i
    | (⟨5, _⟩, i) => .pF i
    | (⟨6, _⟩, i) => .sum i
    | (⟨7, _⟩, i) => .chain i
  left_inv u := by cases u <;> rfl
  right_inv := fun ⟨k, i⟩ ↦ by fin_cases k <;> rfl

instance (n : ℕ) : Fintype (HmmNode n) :=
  Fintype.ofEquiv (Fin 8 × Fin n) (hmmNodeEquiv n).symm

/-- Linear-size smooth, structured decomposable, deterministic, `X`-deterministic, univariate HMM
probabilistic circuit (`n ≥ 1`) computing `p(x, y) = 2^{-n} 𝟙_{y = x}` over `Fin n ⊕ Fin n`
(`main.tex:1410-1416`, Figure 4). -/
noncomputable def hmmCircuit (n : ℕ) (hn : 0 < n) :
    AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) ℝ≥0 (HmmNode n) where
  kind
    | .xT i => .input {Sum.inl i} (fun z ↦ if z (Sum.inl i) then (1 / 2 : ℝ≥0) else 0)
        fun a b hab ↦ by rw [hab (Sum.inl i) (by simp)]
    | .yT i => .input {Sum.inr i} (fun z ↦ if z (Sum.inr i) then (1 : ℝ≥0) else 0)
        fun a b hab ↦ by rw [hab (Sum.inr i) (by simp)]
    | .xF i => .input {Sum.inl i} (fun z ↦ if !z (Sum.inl i) then (1 / 2 : ℝ≥0) else 0)
        fun a b hab ↦ by rw [hab (Sum.inl i) (by simp)]
    | .yF i => .input {Sum.inr i} (fun z ↦ if !z (Sum.inr i) then (1 : ℝ≥0) else 0)
        fun a b hab ↦ by rw [hab (Sum.inr i) (by simp)]
    | .pT i => .prod (.xT i) (.yT i)
    | .pF i => .prod (.xF i) (.yF i)
    | .sum i => .sum [.pT i, .pF i] (by simp)
    | .chain i =>
        if h : i.1 + 1 < n then .prod (.sum i) (.chain ⟨i.1 + 1, h⟩)
        else .sum [.sum i] (by simp)
  rank
    | .xT _ => 0
    | .yT _ => 0
    | .xF _ => 0
    | .yF _ => 0
    | .pT _ => 1
    | .pF _ => 1
    | .sum _ => 2
    | .chain i => 3 + (n - 1 - i.1)
  root := .chain ⟨0, hn⟩
  sum_lt u cs hne v hk hv := by
    cases u with
    | xT _ | yT _ | xF _ | yF _ | pT _ | pF _ => cases hk
    | sum i =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
    | chain i =>
      by_cases h : i.1 + 1 < n
      · simp only [h, ↓reduceDIte] at hk; cases hk
      · simp only [h, ↓reduceDIte] at hk; cases hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        subst hv; dsimp only; omega
  prod_lt u l r hk := by
    cases u with
    | xT _ | yT _ | xF _ | yF _ | sum _ => cases hk
    | pT _ => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | pF _ => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | chain i =>
      by_cases h : i.1 + 1 < n
      · simp only [h, ↓reduceDIte] at hk; cases hk
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · simp only [h, ↓reduceDIte] at hk; cases hk

/-- Variable set `X_n = {Sum.inl i | i : Fin n}`. -/
def hmmX (n : ℕ) : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl

/-- Variable set `Y_n = {Sum.inr i | i : Fin n}`. -/
def hmmY (n : ℕ) : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inr

/-- Tail variable set `{Sum.inl j, Sum.inr j | j ≥ k}`. -/
def hmmTail (n k : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.filter fun v ↦ k ≤ v.elim Fin.val Fin.val

private theorem hmmCircuit_scope_aux (n : ℕ) (hn : 0 < n) :
    (∀ i : Fin n, (hmmCircuit n hn).scope (.xT i) = {Sum.inl i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.yT i) = {Sum.inr i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.xF i) = {Sum.inl i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.yF i) = {Sum.inr i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.pT i) = {Sum.inl i, Sum.inr i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.pF i) = {Sum.inl i, Sum.inr i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.sum i) = {Sum.inl i, Sum.inr i}) ∧
    (∀ i : Fin n, (hmmCircuit n hn).scope (.chain i) = hmmTail n i.1) := by
  set C := hmmCircuit n hn
  have hxT : ∀ i, C.scope (.xT i) = {Sum.inl i} := fun i ↦ C.scope_input (u := .xT i) rfl
  have hyT : ∀ i, C.scope (.yT i) = {Sum.inr i} := fun i ↦ C.scope_input (u := .yT i) rfl
  have hxF : ∀ i, C.scope (.xF i) = {Sum.inl i} := fun i ↦ C.scope_input (u := .xF i) rfl
  have hyF : ∀ i, C.scope (.yF i) = {Sum.inr i} := fun i ↦ C.scope_input (u := .yF i) rfl
  have hpT : ∀ i, C.scope (.pT i) = {Sum.inl i, Sum.inr i} := fun i ↦ by
    rw [C.scope_prod (u := .pT i) (l := .xT i) (r := .yT i) rfl, hxT, hyT]; ext v; simp
  have hpF : ∀ i, C.scope (.pF i) = {Sum.inl i, Sum.inr i} := fun i ↦ by
    rw [C.scope_prod (u := .pF i) (l := .xF i) (r := .yF i) rfl, hxF, hyF]; ext v; simp
  have hsum : ∀ i, C.scope (.sum i) = {Sum.inl i, Sum.inr i} := fun i ↦ by
    rw [C.scope_sum (u := .sum i) (cs := [.pT i, .pF i]) (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hpT, hpF,
      Finset.union_empty, Finset.union_idempotent]
  have hchain : ∀ i : Fin n, C.scope (.chain i) = hmmTail n i.1 := by
    intro i
    suffices ∀ d (i : Fin n), n - 1 - i.1 = d → C.scope (.chain i) = hmmTail n i.1 from
      this (n - 1 - i.1) i rfl
    intro d
    induction d with
    | zero =>
      intro i hd
      have hnot : ¬(i.1 + 1 < n) := by omega
      have hk : C.kind (.chain i) = .sum [.sum i] (by simp) := by
        simp [C, hmmCircuit, hnot]
      rw [C.scope_sum hk]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hsum,
        Finset.union_empty]
      ext v; rcases v with j | j <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or, hmmTail, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> intro h
      · subst h; exact le_rfl
      · exact Fin.ext (by omega)
      · subst h; exact le_rfl
      · exact Fin.ext (by omega)
    | succ d ih =>
      intro i hd
      have hlt : i.1 + 1 < n := by omega
      have hk : C.kind (.chain i) = .prod (.sum i) (.chain ⟨i.1 + 1, hlt⟩) := by
        simp [C, hmmCircuit, hlt]
      rw [C.scope_prod hk, hsum, ih ⟨i.1 + 1, hlt⟩ (by dsimp only; omega)]
      ext v; rcases v with j | j <;> simp only [Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_false, false_or,
        hmmTail, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, Sum.elim_inr] <;>
        constructor <;> intro h
      · rcases h with rfl | h' <;> omega
      · by_cases heq : j.1 = i.1
        · left; exact Fin.ext heq
        · right; omega
      · rcases h with rfl | h' <;> omega
      · by_cases heq : j.1 = i.1
        · left; exact Fin.ext heq
        · right; omega
  exact ⟨hxT, hyT, hxF, hyF, hpT, hpF, hsum, hchain⟩

/-- Evaluation of `hmmCircuit n hn` at the root equals `2^{-n} 𝟙_{y = x}`. -/
theorem hmmCircuit_evalRoot (n : ℕ) (hn : 0 < n) (z : Fin n ⊕ Fin n → Bool) :
    (hmmCircuit n hn).evalRoot z =
      if (∀ i : Fin n, z (Sum.inl i) = z (Sum.inr i)) then (1 / 2 : ℝ≥0) ^ n else 0 := by
  set C := hmmCircuit n hn
  have hsum : ∀ i : Fin n, C.eval (.sum i) z =
      if z (Sum.inl i) = z (Sum.inr i) then (1 / 2 : ℝ≥0) else 0 := fun i ↦ by
    rw [C.eval_sum (u := .sum i) (cs := [.pT i, .pF i]) (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [C.eval_prod (u := .pT i) (l := .xT i) (r := .yT i) rfl,
        C.eval_prod (u := .pF i) (l := .xF i) (r := .yF i) rfl,
        C.eval_input (u := .xT i) rfl, C.eval_input (u := .yT i) rfl,
        C.eval_input (u := .xF i) rfl, C.eval_input (u := .yF i) rfl]
    cases z (Sum.inl i) <;> cases z (Sum.inr i) <;> simp
  have hchain : ∀ d (i : Fin n), n - 1 - i.1 = d →
      C.eval (.chain i) z =
        if (∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j))
        then (1 / 2 : ℝ≥0) ^ (n - i.1) else 0 := by
    intro d
    induction d with
    | zero =>
      intro i hd
      have hnot : ¬(i.1 + 1 < n) := by omega
      have hk : C.kind (.chain i) = .sum [.sum i] (by simp) := by simp [C, hmmCircuit, hnot]
      rw [C.eval_sum hk]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsum]
      have hni : n - i.1 = 1 := by omega
      rw [hni, pow_one]
      by_cases h : z (Sum.inl i) = z (Sum.inr i)
      · have hall : ∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j) := fun j hj ↦ by
          have : j = i := Fin.ext (by omega); subst this; exact h
        simp only [h, ↓reduceIte]
        split_ifs
        rfl
      · have hnot' : ¬(∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j)) :=
          fun hall ↦ h (hall i le_rfl)
        simp only [h, hnot', ↓reduceIte]
    | succ d ih =>
      intro i hd
      have hlt : i.1 + 1 < n := by omega
      have hk : C.kind (.chain i) = .prod (.sum i) (.chain ⟨i.1 + 1, hlt⟩) := by
        simp [C, hmmCircuit, hlt]
      rw [C.eval_prod hk, hsum, ih ⟨i.1 + 1, hlt⟩ (by dsimp only; omega)]
      have hni : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      by_cases h1 : z (Sum.inl i) = z (Sum.inr i)
      · by_cases h2 : ∀ j : Fin n, i.1 + 1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j)
        · have hall : ∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j) := fun j hj ↦ by
            by_cases heq : j.1 = i.1
            · exact (Fin.ext heq : j = i) ▸ h1
            · exact h2 j (by omega)
          simp only [h1, ↓reduceIte, hni, pow_succ']
          split_ifs
          rfl
        · have hnot : ¬(∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j)) :=
            fun hall ↦ h2 fun j hj ↦ hall j (by omega)
          simp only [h1, h2, hnot, ↓reduceIte, mul_zero]
      · have hnot : ¬(∀ j : Fin n, i.1 ≤ j.1 → z (Sum.inl j) = z (Sum.inr j)) :=
          fun hall ↦ h1 (hall i le_rfl)
        simp only [h1, hnot, ↓reduceIte, zero_mul]
  rw [evalRoot_eq]
  change C.eval (.chain ⟨0, hn⟩) z = _
  rw [hchain (n - 1) ⟨0, hn⟩ (by dsimp only; omega)]
  simp only [Nat.sub_zero, Nat.zero_le, forall_const]

/-- Structural properties and linear edge bound `|hmmCircuit n| ≤ 8 * n` of `hmmCircuit`. -/
theorem hmmCircuit_properties (n : ℕ) (hn : 0 < n) :
    let C := hmmCircuit n hn
    C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsStructuredDecomposable ∧
    C.IsUnivariate ∧ C.IsDeterministic ∧ C.IsXDeterministic (hmmX n) ∧
    C.vars = Finset.univ ∧ C.numEdges ≤ 8 * n ∧ C.numNodes = 8 * n := by
  set C := hmmCircuit n hn
  obtain ⟨hxT, hyT, hxF, hyF, hpT, hpF, hsum, hchain⟩ := hmmCircuit_scope_aux n hn
  have hvars : C.vars = Finset.univ := by
    rw [vars_eq]; change C.scope (.chain ⟨0, hn⟩) = _; rw [hchain]
    ext v; rcases v with j | j <;> simp [hmmTail]
  have hreach : C.IsReachable := by
    rw [isReachable_iff]
    have hrc : ∀ k (hk : k < n), C.Reachable (.chain ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro hk; exact Reachable.root
      | succ k ih =>
        intro hk
        have hk0 : k < n := by omega
        have hkind : C.kind (.chain ⟨k, hk0⟩) = .prod (.sum ⟨k, hk0⟩) (.chain ⟨k + 1, hk⟩) := by
          simp [C, hmmCircuit, hk]
        exact Reachable.prod_right (ih hk0) hkind
    have hrs : ∀ i : Fin n, C.Reachable (.sum i) := fun i ↦ by
      by_cases hlt : i.1 + 1 < n
      · have hkind : C.kind (.chain i) = .prod (.sum i) (.chain ⟨i.1 + 1, hlt⟩) := by
          simp [C, hmmCircuit, hlt]
        exact Reachable.prod_left (hrc i.1 i.2) hkind
      · have hkind : C.kind (.chain i) = .sum [.sum i] (by simp) := by
          simp [C, hmmCircuit, hlt]
        exact Reachable.sum (hrc i.1 i.2) hkind (by simp)
    have rpT : ∀ i : Fin n, C.Reachable (.pT i) := fun i ↦ Reachable.sum (hrs i) rfl (by simp)
    have rpF : ∀ i : Fin n, C.Reachable (.pF i) := fun i ↦ Reachable.sum (hrs i) rfl (by simp)
    intro u
    cases u with
    | chain i => exact hrc i.1 i.2
    | sum i => exact hrs i
    | pT i => exact rpT i
    | pF i => exact rpF i
    | xT i => exact Reachable.prod_left (rpT i) rfl
    | yT i => exact Reachable.prod_right (rpT i) rfl
    | xF i => exact Reachable.prod_left (rpF i) rfl
    | yF i => exact Reachable.prod_right (rpF i) rfl
  have hsm : C.IsSmooth := by
    rw [isSmooth_iff]; intro u cs hne hk v hv w hw
    cases u with
    | xT _ | yT _ | xF _ | yF _ | pT _ | pF _ => cases hk
    | sum i =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · rfl
      · rw [hpT, hpF]
      · rw [hpT, hpF]
      · rfl
    | chain i =>
      by_cases h : i.1 + 1 < n
      · simp only [C, hmmCircuit, h, ↓reduceDIte] at hk; cases hk
      · simp only [C, hmmCircuit, h, ↓reduceDIte] at hk; cases hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
        subst hv; subst hw; rfl
  have hdec : C.IsDecomposable := by
    rw [isDecomposable_iff]; intro u l r hk
    cases u with
    | xT _ | yT _ | xF _ | yF _ | sum _ => cases hk
    | pT i => cases hk; rw [hxT, hyT]; simp
    | pF i => cases hk; rw [hxF, hyF]; simp
    | chain i =>
      by_cases h : i.1 + 1 < n
      · simp only [C, hmmCircuit, h, ↓reduceDIte] at hk; cases hk
        rw [hsum, hchain, Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        simp only [hmmTail, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
        rcases hv1 with rfl | rfl <;> (simp only [Sum.elim_inl, Sum.elim_inr] at hv2; omega)
      · simp only [C, hmmCircuit, h, ↓reduceDIte] at hk; cases hk
  have hsd : C.IsStructuredDecomposable := by
    rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm, hdec, hsm, hdec, Finset.Subset.rfl, ?_⟩
    intro u l r hk _ u' l' r' hk' _ hsc
    rw [hvars, Finset.inter_self, Finset.inter_univ, Finset.inter_univ] at hsc ⊢
    have hprod_char : ∀ w wl wr, C.kind w = .prod wl wr →
        (∃ i, C.scope w = {Sum.inl i, Sum.inr i} ∧
            C.scope wl = {Sum.inl i} ∧ C.scope wr = {Sum.inr i}) ∨
        (∃ (i : Fin n) (_ : i.1 + 1 < n), C.scope w = hmmTail n i.1 ∧
            C.scope wl = {Sum.inl i, Sum.inr i} ∧ C.scope wr = hmmTail n (i.1 + 1)) := by
      intro w wl wr hkw
      cases w with
      | xT _ | yT _ | xF _ | yF _ | sum _ => cases hkw
      | pT i => cases hkw; exact Or.inl ⟨i, hpT i, hxT i, hyT i⟩
      | pF i => cases hkw; exact Or.inl ⟨i, hpF i, hxF i, hyF i⟩
      | chain i =>
        by_cases hlt : i.1 + 1 < n
        · simp only [C, hmmCircuit, hlt, ↓reduceDIte] at hkw; cases hkw
          exact Or.inr ⟨i, hlt, hchain i, hsum i, hchain ⟨i.1 + 1, hlt⟩⟩
        · simp only [C, hmmCircuit, hlt, ↓reduceDIte] at hkw; cases hkw
    rcases hprod_char u l r hk with ⟨i, hw, hl, hr⟩ | ⟨i, hlt, hw, hl, hr⟩ <;>
      rcases hprod_char u' l' r' hk' with ⟨j, hw', hl', hr'⟩ | ⟨j, hlt', hw', hl', hr'⟩
    · have hij : i = j := by
        have hm : Sum.inl i ∈ C.scope u := by rw [hw]; simp
        rw [hsc, hw'] at hm; simpa using hm
      subst hij; rw [hl, hr, hl', hr']; exact ⟨rfl, rfl⟩
    · exfalso
      have h1 : Sum.inl j ∈ hmmTail n j.1 := by simp [hmmTail]
      have h2 : Sum.inl ⟨j.1 + 1, hlt'⟩ ∈ hmmTail n j.1 := by simp [hmmTail]
      rw [← hw', ← hsc, hw] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
        or_false] at h1 h2
      have := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at this
      omega
    · exfalso
      have h1 : Sum.inl i ∈ hmmTail n i.1 := by simp [hmmTail]
      have h2 : Sum.inl ⟨i.1 + 1, hlt⟩ ∈ hmmTail n i.1 := by simp [hmmTail]
      rw [← hw, hsc, hw'] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
        or_false] at h1 h2
      have := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at this
      omega
    · have hij : i = j := by
        have hle1 : j.1 ≤ i.1 := by
          have : Sum.inl i ∈ hmmTail n j.1 := by rw [← hw', ← hsc, hw]; simp [hmmTail]
          simpa [hmmTail] using this
        have hle2 : i.1 ≤ j.1 := by
          have : Sum.inl j ∈ hmmTail n i.1 := by rw [← hw, hsc, hw']; simp [hmmTail]
          simpa [hmmTail] using this
        exact Fin.ext (le_antisymm hle2 hle1)
      subst hij; rw [hl, hr, hl', hr']; exact ⟨rfl, rfl⟩
  have huni : C.IsUnivariate := by
    rw [isUnivariate_iff]; intro u s fn dep hk
    cases u with
    | xT _ | yT _ | xF _ | yF _ => cases hk; simp
    | pT _ | pF _ | sum _ => cases hk
    | chain i =>
      by_cases h : i.1 + 1 < n <;> simp only [C, hmmCircuit, h, ↓reduceDIte] at hk <;> cases hk
  have hxdet_of_sub : ∀ X : Finset (Fin n ⊕ Fin n), hmmX n ⊆ X → C.IsXDeterministic X :=
    fun X hsubX ↦ by
      rw [isXDeterministic_iff]; intro u cs hne hk
      cases u with
      | xT _ | yT _ | xF _ | yF _ | pT _ | pF _ => cases hk
      | sum i =>
        cases hk; right
        intro a b hab y₁ y₂ hagree hne1
        have hiX : Sum.inl i ∈ X := hsubX (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · have heq : y₁ (Sum.inl i) = y₂ (Sum.inl i) := by
            apply hagree (Sum.inl i)
            change Sum.inl i ∈ C.scope (.pT i) ∩ X
            exact Finset.mem_inter.mpr ⟨by rw [hpT]; simp, hiX⟩
          change C.eval (.pT i) y₁ ≠ 0 at hne1
          change C.eval (.pF i) y₂ = 0
          rw [C.eval_prod (u := .pT i) (l := .xT i) (r := .yT i) rfl,
              C.eval_input (u := .xT i) rfl] at hne1
          rw [C.eval_prod (u := .pF i) (l := .xF i) (r := .yF i) rfl,
              C.eval_input (u := .xF i) rfl, ← heq]
          cases hy : y₁ (Sum.inl i) <;> simp_all
        · have heq : y₁ (Sum.inl i) = y₂ (Sum.inl i) := by
            apply hagree (Sum.inl i)
            change Sum.inl i ∈ C.scope (.pF i) ∩ X
            exact Finset.mem_inter.mpr ⟨by rw [hpF]; simp, hiX⟩
          change C.eval (.pF i) y₁ ≠ 0 at hne1
          change C.eval (.pT i) y₂ = 0
          rw [C.eval_prod (u := .pF i) (l := .xF i) (r := .yF i) rfl,
              C.eval_input (u := .xF i) rfl] at hne1
          rw [C.eval_prod (u := .pT i) (l := .xT i) (r := .yT i) rfl,
              C.eval_input (u := .xT i) rfl, ← heq]
          cases hy : y₁ (Sum.inl i) <;> simp_all
        · exact (hab rfl).elim
      | chain i =>
        by_cases hlt : i.1 + 1 < n
        · simp only [C, hmmCircuit, hlt, ↓reduceDIte] at hk; cases hk
        · simp only [C, hmmCircuit, hlt, ↓reduceDIte] at hk; cases hk; right
          intro a b hab; fin_cases a; fin_cases b; exact (hab rfl).elim
  have hnodes : C.numNodes = 8 * n := by
    rw [numNodes_eq, Fintype.card_congr (hmmNodeEquiv n), Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
  have hedges : C.numEdges ≤ 8 * n := by
    rw [numEdges_eq, Fintype.sum_equiv (hmmNodeEquiv n) C.outDegree
      (fun p ↦ C.outDegree ((hmmNodeEquiv n).symm p)) (fun u ↦ by simp)]
    rw [Fintype.sum_prod_type]
    have hdeg_le : ∀ (k : Fin 8) (i : Fin n),
        C.outDegree ((hmmNodeEquiv n).symm (k, i)) ≤
          match k with | 0 | 1 | 2 | 3 => 0 | 4 | 5 | 6 | 7 => 2 := by
      intro k i
      fin_cases k
      · exact le_of_eq (C.outDegree_input (u := .xT i) rfl)
      · exact le_of_eq (C.outDegree_input (u := .yT i) rfl)
      · exact le_of_eq (C.outDegree_input (u := .xF i) rfl)
      · exact le_of_eq (C.outDegree_input (u := .yF i) rfl)
      · exact le_of_eq (C.outDegree_prod (u := .pT i) rfl)
      · exact le_of_eq (C.outDegree_prod (u := .pF i) rfl)
      · exact le_of_eq (C.outDegree_sum (u := .sum i) rfl)
      · change C.outDegree (.chain i) ≤ 2
        by_cases hlt : i.1 + 1 < n
        · have hk : C.kind (.chain i) = .prod (.sum i) (.chain ⟨i.1 + 1, hlt⟩) := by
            simp [C, hmmCircuit, hlt]
          exact le_of_eq (C.outDegree_prod hk)
        · have hk : C.kind (.chain i) = .sum [.sum i] (by simp) := by
            simp [C, hmmCircuit, hlt]
          rw [C.outDegree_sum hk]; simp
    calc ∑ k : Fin 8, ∑ i : Fin n, C.outDegree ((hmmNodeEquiv n).symm (k, i))
        ≤ ∑ k : Fin 8, ∑ _i : Fin n,
            (match k with | 0 | 1 | 2 | 3 => 0 | 4 | 5 | 6 | 7 => 2) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hdeg_le k i
      _ = 8 * n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Fin.sum_univ_eight]
          omega
  exact ⟨hreach, hsm, hdec, hsd, huni,
    by
      rw [isDeterministic_iff]
      exact hxdet_of_sub C.vars (by rw [hvars]; exact Finset.subset_univ _),
    hxdet_of_sub (hmmX n) Finset.Subset.rfl, hvars, hedges, hnodes⟩

/-- **Appendix A.6 Linear-Combination Lemma (`main.tex:1420-1425`)**:
For any smooth, decomposable, `X_n`-first, univariate bounded-scope circuit `C'` over
`X_n ∪ Y_n` (`Fin n ⊕ Fin n`, `n ≥ 1`), every node `u` whose scope contains `Y_n` evaluates (for
each fixed `x : Fin n → Bool`) as a nonnegative linear combination of the nodes in
`S_Y = { k | C'.scope k = Y_n }`. -/
theorem xFirst_eval_eq_linear_comb_Y_nodes {S : Type*} [CommSemiring S]
    {N' : Type*} [Fintype N'] (n : ℕ) (hn : 0 < n)
    (C' : AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) S N')
    (hsm : C'.IsSmooth) (huni : C'.IsUnivariate) (hxf : C'.IsXFirst (hmmX n) (hmmY n))
    (u : N') (hYu : hmmY n ⊆ C'.scope u) (x : Fin n → Bool) :
    ∃ c : N' → S, ∀ y : Fin n → Bool,
      C'.eval u (Sum.elim x y) =
        ∑ k ∈ Finset.univ.filter (fun k : N' ↦ C'.scope k = hmmY n),
          c k * C'.eval k (Sum.elim x y) := by
  classical
  set SY := Finset.univ.filter (fun k : N' ↦ C'.scope k = hmmY n)
  have hdisjXY : Disjoint (hmmX n) (hmmY n) := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvX
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvY
    cases hj
  induction u using C'.induction_on with
  | h u ih =>
    cases hk : C'.kind u with
    | input s fn dep =>
      have hcard : s.card ≤ 1 := (isUnivariate_iff C').mp huni u s fn dep hk
      have hYs : hmmY n ⊆ s := by rwa [← C'.scope_input hk]
      have hcardY : (hmmY n).card = n := by
        rw [hmmY, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
      have hle : n ≤ s.card := by have := Finset.card_le_card hYs; omega
      have hcard_eq : (hmmY n).card = s.card := by omega
      have hs_eq : C'.scope u = hmmY n := by
        rw [C'.scope_input hk]
        exact (Finset.eq_of_subset_of_card_le hYs (le_of_eq hcard_eq.symm)).symm
      refine ⟨fun k ↦ if k = u then 1 else 0, fun y ↦ ?_⟩
      have hu_mem : u ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_eq⟩
      rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hku; simp [hku]
      · intro hu; exact (hu hu_mem).elim
    | sum cs hne =>
      have hch : ∀ v ∈ cs, ∃ c : N' → S, ∀ y : Fin n → Bool,
          C'.eval v (Sum.elim x y) = ∑ k ∈ SY, c k * C'.eval k (Sum.elim x y) := fun v hv ↦
        ih v (C'.sum_lt u cs hne v hk hv) (by rw [C'.scope_child_eq_of_smooth hsm hk hv]; exact hYu)
      choose cf hcf using hch
      refine ⟨fun k ↦ (cs.attach.map fun ⟨v, hv⟩ ↦ cf v hv k).sum, fun y ↦ ?_⟩
      rw [C'.eval_sum hk]
      have hsum_list : ∀ (l : List { v : N' // v ∈ cs }),
          (l.map fun v ↦ C'.eval v.1 (Sum.elim x y)).sum =
            ∑ k ∈ SY, (l.map fun v ↦ cf v.1 v.2 k).sum * C'.eval k (Sum.elim x y) := by
        intro l
        induction l with
        | nil => simp
        | cons v l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl, hcf v.1 v.2 y, add_mul,
            Finset.sum_add_distrib]
      have hattach : cs.map (fun v ↦ C'.eval v (Sum.elim x y)) =
          cs.attach.map (fun v ↦ C'.eval v.1 (Sum.elim x y)) :=
        List.attach_map_val.symm
      rw [hattach, hsum_list]
    | prod l r =>
      have hlt := C'.prod_lt u l r hk
      rcases (isXFirst_iff C' (hmmX n) (hmmY n)).mp hxf u l r hk with hlX | hrX | ⟨hlY, hrY⟩
      · have hYr : hmmY n ⊆ C'.scope r := by
          intro v hv
          have hv' : v ∈ C'.scope l ∪ C'.scope r := by rw [← C'.scope_prod hk]; exact hYu hv
          rcases Finset.mem_union.mp hv' with hvl | hvr
          · exact (Finset.disjoint_left.mp hdisjXY (hlX hvl) hv).elim
          · exact hvr
        obtain ⟨cr, hcr⟩ := ih r hlt.2 hYr
        let a : S := C'.eval l (Sum.elim x (fun _ ↦ false))
        have hl_const : ∀ y : Fin n → Bool, C'.eval l (Sum.elim x y) = a := fun y ↦
          C'.eval_congr l fun v hv ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hlX hv); rfl
        refine ⟨fun k ↦ a * cr k, fun y ↦ ?_⟩
        rw [C'.eval_prod hk, hl_const y, hcr y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · have hYl : hmmY n ⊆ C'.scope l := by
          intro v hv
          have hv' : v ∈ C'.scope l ∪ C'.scope r := by rw [← C'.scope_prod hk]; exact hYu hv
          rcases Finset.mem_union.mp hv' with hvl | hvr
          · exact hvl
          · exact (Finset.disjoint_left.mp hdisjXY (hrX hvr) hv).elim
        obtain ⟨cl, hcl⟩ := ih l hlt.1 hYl
        let a : S := C'.eval r (Sum.elim x (fun _ ↦ false))
        have hr_const : ∀ y : Fin n → Bool, C'.eval r (Sum.elim x y) = a := fun y ↦
          C'.eval_congr r fun v hv ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hrX hv); rfl
        refine ⟨fun k ↦ a * cl k, fun y ↦ ?_⟩
        rw [C'.eval_prod hk, hr_const y, hcl y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · have huY : C'.scope u = hmmY n :=
          Finset.Subset.antisymm (by rw [C'.scope_prod hk]; exact Finset.union_subset hlY hrY) hYu
        refine ⟨fun k ↦ if k = u then 1 else 0, fun y ↦ ?_⟩
        have hu_mem : u ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huY⟩
        rw [Finset.sum_eq_single u]
        · simp
        · intro k _ hku; simp [hku]
        · intro hu; exact (hu hu_mem).elim

/-- **Appendix A.6 Spanning-Set Corollary (`main.tex:1457-1459`)**:
For any smooth, decomposable, `X_n`-first, univariate circuit `C'` computing the HMM distribution
`hmmCircuit n hn`, the real vectors `{ v_k | C'.scope k = Y_n }` (where `v_k(y) = p_k(y)`) span
`(Fin n → Bool) → ℝ`. -/
theorem xFirst_Y_nodes_span {N' : Type*} [Fintype N'] (n : ℕ) (hn : 0 < n)
    (C' : AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) ℝ≥0 N')
    (hsm : C'.IsSmooth) (huni : C'.IsUnivariate) (hxf : C'.IsXFirst (hmmX n) (hmmY n))
    (hvars : hmmY n ⊆ C'.vars)
    (heq : ∀ z, C'.evalRoot z = (hmmCircuit n hn).evalRoot z) :
    let SY := Finset.univ.filter (fun k : N' ↦ C'.scope k = hmmY n)
    let vec : ↥SY → (Fin n → Bool) → ℝ :=
      fun k y ↦ (C'.eval k.1 (Sum.elim (fun _ ↦ false) y) : ℝ)
    Submodule.span ℝ (Set.range vec) = ⊤ := by
  classical
  set SY := Finset.univ.filter (fun k : N' ↦ C'.scope k = hmmY n)
  let vec : ↥SY → (Fin n → Bool) → ℝ :=
    fun k y ↦ (C'.eval k.1 (Sum.elim (fun _ ↦ false) y) : ℝ)
  have hsingle : ∀ x : Fin n → Bool,
      Pi.single x (1 : ℝ) ∈ Submodule.span ℝ (Set.range vec) := by
    intro x
    obtain ⟨c, hc⟩ := xFirst_eval_eq_linear_comb_Y_nodes n hn C' hsm huni hxf C'.root
      (by rwa [← vars_eq]) x
    have heq_vec : Pi.single x (1 : ℝ) =
        ∑ k : ↥SY, ((2 : ℝ) ^ n * (c k.1 : ℝ)) • vec k := by
      funext y
      have hroot := hc y
      rw [← evalRoot_eq, heq, hmmCircuit_evalRoot] at hroot
      have hiff : (∀ i : Fin n, Sum.elim x y (Sum.inl i) = Sum.elim x y (Sum.inr i)) ↔ y = x := by
        simp [funext_iff, eq_comm]
      rw [if_congr hiff rfl rfl] at hroot
      have hcast := congrArg (NNReal.toReal) hroot
      simp only [NNReal.coe_sum, NNReal.coe_mul] at hcast
      have hval_k : ∀ k ∈ SY,
          C'.eval k (Sum.elim x y) = C'.eval k (Sum.elim (fun _ ↦ false) y) := fun k hk ↦
        C'.eval_congr k fun v hv ↦ by
          rw [(Finset.mem_filter.mp hk).2] at hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; rfl
      have hsum_eq : (∑ k : ↥SY, ((2 : ℝ) ^ n * (c k.1 : ℝ)) • vec k) y =
          (2 : ℝ) ^ n * ∑ k ∈ SY, (c k : ℝ) * (C'.eval k (Sum.elim x y) : ℝ) := by
        rw [Finset.sum_apply, Finset.mul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, vec]
        rw [Finset.sum_coe_sort SY
          (fun k ↦ (2 : ℝ) ^ n * (c k : ℝ) * (C'.eval k (Sum.elim (fun _ ↦ false) y) : ℝ))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hval_k k hk]; ring
      rw [hsum_eq, ← hcast]
      by_cases hyx : y = x
      · subst hyx
        simp only [Pi.single_eq_same, ↓reduceIte, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
          NNReal.coe_ofNat]
        rw [← mul_pow]; norm_num
      · simp [hyx]
    rw [heq_vec]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ x : Fin n → Bool, f x • Pi.single x (1 : ℝ) := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  rw [hf]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (hsingle x)

/-- **Theorem 9 (Exponential Separation)** (`thm:succinct`, `main.tex:779-781`, `1405-1473`):
For every `n ≥ 1`, `hmmCircuit n hn` is a smooth, structured decomposable, deterministic,
`X_n`-deterministic, univariate circuit over `X_n ∪ Y_n` (`Fin n ⊕ Fin n`) with at most `8 * n`
edges (`8 * n` nodes), whereas **every** smooth, decomposable, `X_n`-first, univariate circuit
`C'` over `X_n ∪ Y_n` representing the same distribution has at least `2 ^ n` nodes (and at least
`2 ^ n` edges whenever `C'` is reachable). -/
theorem exponential_separation (n : ℕ) (hn : 0 < n) :
    let C := hmmCircuit n hn
    C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsStructuredDecomposable ∧
    C.IsUnivariate ∧ C.IsDeterministic ∧ C.IsXDeterministic (hmmX n) ∧
    C.vars = Finset.univ ∧ C.numEdges ≤ 8 * n ∧ C.numNodes = 8 * n ∧
    (∀ {N' : Type*} [Fintype N'] (C' : AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) ℝ≥0 N'),
      C'.IsSmooth → C'.IsDecomposable → C'.IsUnivariate →
      C'.IsXFirst (hmmX n) (hmmY n) → C'.vars = Finset.univ →
      (∀ z, C'.evalRoot z = C.evalRoot z) →
      2 ^ n ≤ C'.numNodes ∧ (C'.IsReachable → 2 ^ n ≤ C'.numEdges)) := by
  have hp := hmmCircuit_properties n hn
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2, ?_⟩
  intro N' _ C' hsm' _ huni' hxf' hvars' heq
  classical
  set SY := Finset.univ.filter (fun k : N' ↦ C'.scope k = hmmY n)
  let vec : ↥SY → (Fin n → Bool) → ℝ :=
    fun k y ↦ (C'.eval k.1 (Sum.elim (fun _ ↦ false) y) : ℝ)
  have hspan : Submodule.span ℝ (Set.range vec) = ⊤ :=
    xFirst_Y_nodes_span n hn C' hsm' huni' hxf' (by rw [hvars']; exact Finset.subset_univ _) heq
  have h2n_le_SY : 2 ^ n ≤ SY.card := by
    have hdim : Module.finrank ℝ ((Fin n → Bool) → ℝ) = 2 ^ n := by
      rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle1 : Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) ≤
        (Set.range vec).toFinset.card := finrank_span_le_card (Set.range vec)
    rw [hspan, finrank_top, hdim] at hle1
    have hle2 : (Set.range vec).toFinset.card ≤ Fintype.card ↥SY := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    rw [Fintype.card_coe] at hle2
    exact hle1.trans hle2
  have hnodes : 2 ^ n ≤ C'.numNodes := by
    rw [numNodes_eq]
    exact h2n_le_SY.trans (Finset.card_filter_le _ _)
  refine ⟨hnodes, fun hreach ↦ ?_⟩
  have hroot_not_mem : C'.root ∉ SY := by
    intro hmem
    have hsc := (Finset.mem_filter.mp hmem).2
    rw [← vars_eq, hvars'] at hsc
    have h0 : Sum.inl ⟨0, hn⟩ ∈ hmmY n := by rw [← hsc]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h0
    cases hj
  have hsub : SY ⊆ Finset.univ.erase C'.root :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hroot_not_mem⟩
  have hcard_lt : SY.card + 1 ≤ Fintype.card N' := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ C'.root), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card N' := Fintype.card_pos_iff.mpr ⟨C'.root⟩
    omega
  have hreach_bound := C'.numNodes_le_numEdges_add_one hreach
  rw [numNodes_eq] at hreach_bound
  omega

/-- **Sharpness counterexample to Theorem 9 without `IsUnivariate`** (`Formalization Notes`):
If input nodes are allowed to have arbitrary multi-variable scopes, then for every `n ≥ 1` a
single input node (`numEdges = 0`, `numNodes = 1`) computes `hmmCircuit n hn` while being
reachable, smooth, structured decomposable, deterministic, `X_n`-deterministic, and `X_n`-first. -/
theorem counterexample_thm9_without_univariate (n : ℕ) (hn : 0 < n) :
    ∃ (C' : AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) ℝ≥0 Unit),
      C'.IsReachable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧ C'.IsStructuredDecomposable ∧
      C'.IsDeterministic ∧ C'.IsXDeterministic (hmmX n) ∧ C'.IsXFirst (hmmX n) (hmmY n) ∧
      C'.vars = Finset.univ ∧
      (∀ z, C'.evalRoot z = (hmmCircuit n hn).evalRoot z) ∧
      C'.numEdges = 0 ∧ C'.numNodes = 1 := by
  let C' : AlgCircuit (Fin n ⊕ Fin n) (fun _ ↦ Bool) ℝ≥0 Unit :=
    { kind := fun _ ↦ .input Finset.univ (hmmCircuit n hn).evalRoot fun x y hxy ↦ by
        have h : x = y := funext fun v ↦ hxy v (Finset.mem_univ v)
        rw [h]
      rank := fun _ ↦ 0
      root := ()
      sum_lt := fun _ _ _ _ hk _ ↦ by cases hk
      prod_lt := fun _ _ _ hk ↦ by cases hk }
  have hsm : C'.IsSmooth := (isSmooth_iff C').mpr fun _ _ _ hk ↦ by cases hk
  have hdec : C'.IsDecomposable := (isDecomposable_iff C').mpr fun _ _ _ hk ↦ by cases hk
  refine ⟨C', (isReachable_iff C').mpr fun _ ↦ Reachable.root, hsm, hdec,
    (isStructuredDecomposable_iff C').mpr ((isCompatible_iff ..).mpr
      ((isXCompatible_iff ..).mpr ⟨hsm, hdec, hsm, hdec, Finset.Subset.rfl,
        fun _ _ _ hk ↦ by cases hk⟩)),
    ((isDeterministic_iff C').mpr ((isXDeterministic_iff ..).mpr fun _ _ _ hk ↦ by cases hk)),
    ((isXDeterministic_iff ..).mpr fun _ _ _ hk ↦ by cases hk),
    ((isXFirst_iff ..).mpr fun _ _ _ hk ↦ by cases hk),
    by rw [vars_eq]; exact C'.scope_input (u := ()) rfl,
    fun z ↦ by rw [evalRoot_eq]; exact C'.eval_input (u := ()) rfl z,
    by rw [numEdges_eq, Fintype.sum_unique]; exact C'.outDegree_input (u := ()) rfl,
    by rw [numNodes_eq]; rfl⟩

end AlgCircuit

end Papers.arxiv_2412_05481
