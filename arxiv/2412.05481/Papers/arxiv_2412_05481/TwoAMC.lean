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
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Model Counting (AMC) and 2AMC Tractability (Theorem 8)

This module formalizes Section 4.1 and Appendix A.5 of *"A Compositional Atlas for Algebraic
Circuits"* (`arXiv:2412.05481`):

* **AMC tractability** (`main.tex:663-668`, `amc_tractable`).
* **Figures 1 & 2 concrete circuits** (`fig1a_not_xDet`, `fig1b_xDet_not_xFirst`) illustrating
  smooth, decomposable, deterministic, `X`-first circuits that fail `X`-determinism (and the
  failure of naive 2AMC evaluation on `(X ∧ Y) ∨ (X ∧ ¬Y)`), and `X`-deterministic circuits that
  are not `X`-first.
* **Algorithm 5 (`twoAMCCircuit`)** and **Theorem 8 (`thm:2amc-tractability-conditions`,
  `twoAMCCircuit_correct`, `twoAMC_tractable`)**: both literal Algorithm 5 (for `τ 0 = 0, τ 1 = 1`,
  together with `counterexample_alg5_tau_one` showing literal Algorithm 5 requires `τ 1 = 1`) and
  the unrestricted `O(|C|)` construction (`mapCircuitXFirst` / `scaleRootCircuit`) proving
  Theorem 8 for every elementwise mapping `τ : SY → SX` satisfying `τ 0 = 0`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}

/-! ## Algebraic Model Counting (AMC) Tractability (`main.tex:663-668`) -/

/-- **AMC Tractability** (`main.tex:663-668`):
Given a smooth, decomposable Boolean circuit `C` over `V = C.vars`, a commutative semiring `S`,
and a fully factorized labeling `ω : ∀ i, Dom i → S`, if either `S` is idempotent (`1 + 1 = 1`)
or `C` is node-deterministic, then the `O(|C|)` pipeline
`aggCircuit (factorizedMul (mapCircuit C supportMap) C.vars ω) C.vars` computes `amcValue`. -/
theorem amc_tractable [∀ i, Fintype (Dom i)] {S : Type*} [CommSemiring S]
    {N : Type*} [Fintype N] (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (ω : ∀ i, Dom i → S)
    (hcond : (1 : S) + 1 = 1 ∨ C.IsNodeDeterministic) :
    let C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := S))
    let C₂ := C₁.factorizedMul C.vars ω
    let C₃ := C₂.aggCircuit C.vars
    C₃.IsSmooth ∧
    C₃.IsDecomposable ∧
    C₃.vars = ∅ ∧
    (∀ x₀, C₃.evalRoot x₀ = amcValue C.vars C.evalRoot ω x₀) ∧
    C₃.numEdges ≤ C.numEdges ∧
    C₃.numNodes = C.numNodes := by
  have hcond' : ((∀ a b : BoolSemiring, a + b = 0 → a = 0 ∧ b = 0) ∧ (1 : S) + 1 = 1) ∨
      C.IsNodeDeterministic := by
    rcases hcond with hidem | hdet
    · exact Or.inl ⟨fun a b h ↦ (BoolSemiring.add_eq_zero_iff a b).mp h, hidem⟩
    · exact Or.inr hdet
  have hsup := C.support_mapping_tractable (S' := S) hsm hdec hcond'
  set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := S))
  have hsm₁ : C₁.IsSmooth := hsup.1
  have hdec₁ : C₁.IsDecomposable := hsup.2.1
  have hv₁ : C₁.vars = C.vars := hsup.2.2.1
  have hev₁ : ∀ x, C₁.evalRoot x = supportMap (S := BoolSemiring) (S' := S) (C.evalRoot x) :=
    hsup.2.2.2.1
  set C₂ := C₁.factorizedMul C.vars ω
  have hsm₂ : C₂.IsSmooth := C₁.factorizedMul_isSmooth hsm₁ C.vars ω
  have hdec₂ : C₂.IsDecomposable := C₁.factorizedMul_isDecomposable hdec₁ C.vars ω
  have hv₂ : C₂.vars = C.vars := by rw [C₁.factorizedMul_vars, hv₁]
  have hev₂ : ∀ x, C₂.evalRoot x = prodFn C₁.evalRoot (factorizedFn C.vars ω) x :=
    C₁.factorizedMul_evalRoot hsm₁ hdec₁ (by rw [hv₁]) ω
  set C₃ := C₂.aggCircuit C.vars
  have hagg := C₂.tractable_aggregation hsm₂ hdec₂ (by rw [hv₂])
  refine ⟨hagg.1, hagg.2.1, by rw [hagg.2.2.1, hv₂, Finset.sdiff_self], ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg.2.2.2.1 x₀, aggFn_eq_sum, amcValue_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hev₂, prodFn_eq, factorizedFn_eq_prod, hev₁]
  · calc C₃.numEdges ≤ C₂.numEdges := hagg.2.2.2.2.1
      _ = C₁.numEdges := C₁.factorizedMul_numEdges C.vars ω
      _ = C.numEdges := hsup.2.2.2.2
  · rw [hagg.2.2.2.2.2, C₁.factorizedMul_numNodes, C.mapCircuit_numNodes]

private theorem boolSemiring_true_ne_zero : (⟨true⟩ : BoolSemiring) ≠ 0 := by
  intro h
  have := congrArg BoolSemiring.val h
  rw [BoolSemiring.zero_val] at this
  exact Bool.noConfusion this

private theorem supportMap_bool_nat (b : Bool) :
    supportMap (S := BoolSemiring) (S' := ℕ) ⟨b⟩ = if b then 1 else 0 := by
  cases b
  · exact supportMap_zero
  · exact supportMap_of_ne_zero boolSemiring_true_ne_zero

/-! ## Figures 1 & 2 Concrete Circuits (`fig:circuit1`, `fig:circuit2`, `fig:2amc`) -/

private def fig1aCircuit : AlgCircuit (Fin 2) (fun _ ↦ Bool) BoolSemiring (Fin 6) where
  kind
    | ⟨0, _⟩ => .input {0} (fun x ↦ ⟨x 0⟩) (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨1, _⟩ => .input {1} (fun x ↦ ⟨x 1⟩) (fun _ _ h ↦ by rw [h 1 (by simp)])
    | ⟨2, _⟩ => .input {1} (fun x ↦ ⟨!x 1⟩) (fun _ _ h ↦ by rw [h 1 (by simp)])
    | ⟨3, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
    | ⟨4, _⟩ => .prod ⟨0, by omega⟩ ⟨2, by omega⟩
    | ⟨5, _⟩ => .sum [⟨3, by omega⟩, ⟨4, by omega⟩] (by simp)
  rank u := u.1
  root := ⟨5, by omega⟩
  sum_lt u _ _ v hk hv := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 => cases hk
    | 5 =>
      cases hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 5 => cases hk
    | 3 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 4 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **Figure 1a / Figure 2a (`fig:circuit1`, `fig:2amc`, `main.tex:323-345, 685-688`)**:
The Boolean circuit `φ(X, Y) = (X ∧ Y) ∨ (X ∧ ¬Y)` over `{0, 1}` (`X = {0}`, `Y = {1}`) is
reachable, smooth, decomposable, deterministic, `{0}`-first, and univariate, yet **not**
`{0}`-deterministic. Under the probability inner semiring `ℝ≥0`, `(max, ·)` outer semiring
`MaxTimesSemiring`, unit weights, and identity mapping, its true 2AMC value is `2`, whereas
evaluating `(X ∧ Y) ∨ (X ∧ ¬Y)` by pushing `max` past `Y`-aggregation yields `1 ≠ 2`. -/
theorem fig1a_not_xDet :
    ∃ (C : AlgCircuit (Fin 2) (fun _ ↦ Bool) BoolSemiring (Fin 6)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsDeterministic ∧ C.IsXFirst {0} {1} ∧
      ¬C.IsXDeterministic {0} ∧
      twoAMCValue (Dom := fun _ : Fin 2 ↦ Bool) {0} {1} C.evalRoot
        (fun _ _ ↦ (1 : ℝ≥0)) (fun _ _ ↦ (1 : MaxTimesSemiring))
        (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring)) (fun _ ↦ false) = ⟨2⟩ := by
  let C := fig1aCircuit
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hs2 : C.scope ⟨2, by omega⟩ = {1} := C.scope_input (u := ⟨2, by omega⟩) rfl
  have hs3 : C.scope ⟨3, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨3, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, hs0, hs1]
    rfl
  have hs4 : C.scope ⟨4, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨4, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨2, by omega⟩) rfl, hs0, hs2]
    rfl
  have hs5 : C.scope ⟨5, by omega⟩ = {0, 1} := by
    rw [C.scope_sum (u := ⟨5, by omega⟩) (cs := [⟨3, by omega⟩, ⟨4, by omega⟩]) (hne := by simp)
        rfl]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hs3, hs4]
    decide
  have hv : C.vars = {0, 1} := by rw [vars_eq]; exact hs5
  have he0 : ∀ x, C.eval ⟨0, by omega⟩ x = ⟨x 0⟩ := fun x ↦ C.eval_input (u := ⟨0, by omega⟩) rfl x
  have he1 : ∀ x, C.eval ⟨1, by omega⟩ x = ⟨x 1⟩ := fun x ↦ C.eval_input (u := ⟨1, by omega⟩) rfl x
  have he2 : ∀ x, C.eval ⟨2, by omega⟩ x = ⟨!x 1⟩ := fun x ↦ C.eval_input (u := ⟨2, by omega⟩) rfl x
  have he3 : ∀ x, C.eval ⟨3, by omega⟩ x = ⟨x 0 && x 1⟩ := fun x ↦ by
    rw [C.eval_prod (u := ⟨3, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, he0, he1]
    rfl
  have he4 : ∀ x, C.eval ⟨4, by omega⟩ x = ⟨x 0 && !x 1⟩ := fun x ↦ by
    rw [C.eval_prod (u := ⟨4, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨2, by omega⟩) rfl, he0, he2]
    rfl
  have heRoot : ∀ x, C.evalRoot x = ⟨x 0⟩ := fun x ↦ by
    rw [evalRoot_eq]
    change C.eval ⟨5, by omega⟩ x = ⟨x 0⟩
    rw [C.eval_sum (u := ⟨5, by omega⟩) (cs := [⟨3, by omega⟩, ⟨4, by omega⟩])
        (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he3, he4]
    apply BoolSemiring.ext
    cases x 0 <;> cases x 1 <;> rfl
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isReachable_iff]; intro u
    have r5 : C.Reachable ⟨5, by omega⟩ := Reachable.root
    have r3 : C.Reachable ⟨3, by omega⟩ := Reachable.sum r5 rfl (by simp)
    have r4 : C.Reachable ⟨4, by omega⟩ := Reachable.sum r5 rfl (by simp)
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r3 rfl
    | 1 => exact Reachable.prod_right r3 rfl
    | 2 => exact Reachable.prod_right r4 rfl
    | 3 => exact r3
    | 4 => exact r4
    | 5 => exact r5
  · rw [isSmooth_iff]; intro u cs hne hk v hv' w hw'
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 => cases hk
    | 5 =>
      cases hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · rfl
      · rw [hs3, hs4]
      · rw [hs3, hs4]
      · rfl
  · rw [isDecomposable_iff]; intro u l r hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 5 => cases hk
    | 3 => cases hk; rw [hs0, hs1]; decide
    | 4 => cases hk; rw [hs0, hs2]; decide
  · rw [isUnivariate_iff]; intro u s fn dep hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 => cases hk; simp
    | 3 | 4 | 5 => cases hk
  · rw [isDeterministic_iff, isXDeterministic_iff]; intro u cs hne hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 => cases hk
    | 5 =>
      cases hk; right
      intro i j hij y₁ y₂ hagree hne1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have h1 : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 2) ∈ C.scope ⟨3, by omega⟩ ∩ C.vars
          rw [hs3, hv]; decide
        have h2 : y₁ 1 = y₂ 1 := by
          apply hagree 1
          change (1 : Fin 2) ∈ C.scope ⟨3, by omega⟩ ∩ C.vars
          rw [hs3, hv]; decide
        change C.eval ⟨3, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨4, by omega⟩ y₂ = 0
        rw [he3] at hne1; rw [he4, ← h1, ← h2]
        cases hy0 : y₁ 0 <;> cases hy1 : y₁ 1 <;> simp_all [BoolSemiring.ext_iff]
      · have h1 : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 2) ∈ C.scope ⟨4, by omega⟩ ∩ C.vars
          rw [hs4, hv]; decide
        have h2 : y₁ 1 = y₂ 1 := by
          apply hagree 1
          change (1 : Fin 2) ∈ C.scope ⟨4, by omega⟩ ∩ C.vars
          rw [hs4, hv]; decide
        change C.eval ⟨4, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨3, by omega⟩ y₂ = 0
        rw [he4] at hne1; rw [he3, ← h1, ← h2]
        cases hy0 : y₁ 0 <;> cases hy1 : y₁ 1 <;> simp_all [BoolSemiring.ext_iff]
      · exact (hij rfl).elim
  · rw [isXFirst_iff]; intro u l r hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 5 => cases hk
    | 3 => cases hk; left; rw [hs0]
    | 4 => cases hk; left; rw [hs0]
  · intro hxdet
    have hbranch := (isXDeterministic_iff C {0}).mp hxdet ⟨5, by omega⟩
      [⟨3, by omega⟩, ⟨4, by omega⟩] (by simp) rfl
    rcases hbranch with hdisj | hsupp
    · rw [hs5] at hdisj; revert hdisj; decide
    · have hzero := hsupp ⟨0, by simp⟩ ⟨1, by simp⟩ (by decide)
        (fun _ ↦ true) (fun k ↦ k == 0)
        (fun k hk ↦ by
          have hk0 : k = 0 := by
            have := (Finset.mem_inter.mp hk).2; simpa using this
          subst hk0; rfl)
        (by
          change C.eval ⟨3, by omega⟩ (fun _ ↦ true) ≠ 0
          rw [he3]
          intro h; exact Bool.noConfusion (congrArg BoolSemiring.val h))
      change C.eval ⟨4, by omega⟩ (fun k ↦ k == 0) = 0 at hzero
      rw [he4] at hzero
      exact Bool.noConfusion (congrArg BoolSemiring.val hzero)
  · rw [twoAMCValue_eq_sum]
    have hinner : ∀ x : Fin 2 → Bool,
        ∑ wY : Assign (fun _ : Fin 2 ↦ Bool) {1},
          supportMap (S := BoolSemiring) (S' := ℝ≥0) (C.evalRoot (override x wY)) =
            if x 0 then 2 else 0 := fun x ↦ by
      let e1 : Assign (fun _ : Fin 2 ↦ Bool) {1} ≃ Bool :=
        { toFun := fun w ↦ w ⟨1, by simp⟩
          invFun := fun b _ ↦ b
          left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
            have hk1 : k = 1 := by simpa using hk
            subst hk1; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e1 _ (fun _ ↦ if x 0 then (1 : ℝ≥0) else 0) (fun w ↦ by
        have hov : override x w 0 = x 0 := override_not_mem x w (by decide)
        rw [heRoot, hov]
        cases x 0
        · change supportMap (S := BoolSemiring) (S' := ℝ≥0) (0 : BoolSemiring) = 0
          exact supportMap_zero
        · exact supportMap_of_ne_zero boolSemiring_true_ne_zero)]
      rw [Fintype.sum_bool]; cases x 0 <;> norm_num
    let e0 : Assign (fun _ : Fin 2 ↦ Bool) {0} ≃ Bool :=
      { toFun := fun w ↦ w ⟨0, by simp⟩
        invFun := fun b _ ↦ b
        left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
          have hk0 : k = 0 := by simpa using hk
          subst hk0; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e0 _
      (fun b ↦ (⟨if b then (2 : ℝ≥0) else 0⟩ : MaxTimesSemiring)) (fun w ↦ by
        simp only [Finset.prod_const_one, mul_one, hinner]
        have hov : override (fun _ : Fin 2 ↦ false) w 0 = w ⟨0, by simp⟩ :=
          override_mem _ w (by simp)
        rw [hov]; rfl)]
    rw [Fintype.sum_bool]
    apply MaxTimesSemiring.ext
    simp [MaxTimesSemiring.add_val]

private def fig1bInd (i : Fin 4) (b : Bool) (x : Fin 4 → Bool) : ℝ≥0 :=
  if x i = b then 1 else 0

private def fig1bCircuit : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℝ≥0 (Fin 15) where
  kind
    | ⟨0, _⟩ => .input {0} (fig1bInd 0 true) (fun _ _ h ↦ by simp [fig1bInd, h 0 (by simp)])
    | ⟨1, _⟩ => .input {1} (fig1bInd 1 true) (fun _ _ h ↦ by simp [fig1bInd, h 1 (by simp)])
    | ⟨2, _⟩ => .input {0} (fig1bInd 0 false) (fun _ _ h ↦ by simp [fig1bInd, h 0 (by simp)])
    | ⟨3, _⟩ => .input {1} (fig1bInd 1 false) (fun _ _ h ↦ by simp [fig1bInd, h 1 (by simp)])
    | ⟨4, _⟩ => .input {2} (fig1bInd 2 true) (fun _ _ h ↦ by simp [fig1bInd, h 2 (by simp)])
    | ⟨5, _⟩ => .input {3} (fig1bInd 3 true) (fun _ _ h ↦ by simp [fig1bInd, h 3 (by simp)])
    | ⟨6, _⟩ => .input {2} (fig1bInd 2 false) (fun _ _ h ↦ by simp [fig1bInd, h 2 (by simp)])
    | ⟨7, _⟩ => .input {3} (fig1bInd 3 false) (fun _ _ h ↦ by simp [fig1bInd, h 3 (by simp)])
    | ⟨8, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
    | ⟨9, _⟩ => .prod ⟨2, by omega⟩ ⟨3, by omega⟩
    | ⟨10, _⟩ => .prod ⟨4, by omega⟩ ⟨5, by omega⟩
    | ⟨11, _⟩ => .prod ⟨6, by omega⟩ ⟨7, by omega⟩
    | ⟨12, _⟩ => .sum [⟨8, by omega⟩, ⟨9, by omega⟩] (by simp)
    | ⟨13, _⟩ => .sum [⟨10, by omega⟩, ⟨11, by omega⟩] (by simp)
    | ⟨14, _⟩ => .prod ⟨12, by omega⟩ ⟨13, by omega⟩
  rank u := u.1
  root := ⟨14, by omega⟩
  sum_lt u _ _ v hk hv := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 14 => cases hk
    | 12 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
    | 13 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 12 | 13 => cases hk
    | 8 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 9 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 10 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 11 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 14 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **Figure 1b (`fig:circuit2`, `main.tex:346-377, 776`)**:
The circuit `((X₁ ∧ Y₁) + (¬X₁ ∧ ¬Y₁)) × ((X₂ ∧ Y₂) + (¬X₂ ∧ ¬Y₂))` over `{0, 1, 2, 3}`
(`X = {0, 2}`, `Y = {1, 3}`) is reachable, smooth, decomposable, univariate, deterministic, and
`{0, 2}`-deterministic, yet **not** `{0, 2}`-first. -/
theorem fig1b_xDet_not_xFirst :
    ∃ (C : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℝ≥0 (Fin 15)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsDeterministic ∧ C.IsXDeterministic {0, 2} ∧
      ¬C.IsXFirst {0, 2} {1, 3} := by
  let C := fig1bCircuit
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hs2 : C.scope ⟨2, by omega⟩ = {0} := C.scope_input (u := ⟨2, by omega⟩) rfl
  have hs3 : C.scope ⟨3, by omega⟩ = {1} := C.scope_input (u := ⟨3, by omega⟩) rfl
  have hs4 : C.scope ⟨4, by omega⟩ = {2} := C.scope_input (u := ⟨4, by omega⟩) rfl
  have hs5 : C.scope ⟨5, by omega⟩ = {3} := C.scope_input (u := ⟨5, by omega⟩) rfl
  have hs6 : C.scope ⟨6, by omega⟩ = {2} := C.scope_input (u := ⟨6, by omega⟩) rfl
  have hs7 : C.scope ⟨7, by omega⟩ = {3} := C.scope_input (u := ⟨7, by omega⟩) rfl
  have hs8 : C.scope ⟨8, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨8, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, hs0, hs1]
    rfl
  have hs9 : C.scope ⟨9, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨9, by omega⟩) (l := ⟨2, by omega⟩) (r := ⟨3, by omega⟩) rfl, hs2, hs3]
    rfl
  have hs10 : C.scope ⟨10, by omega⟩ = {2, 3} := by
    rw [C.scope_prod (u := ⟨10, by omega⟩) (l := ⟨4, by omega⟩) (r := ⟨5, by omega⟩) rfl, hs4, hs5]
    rfl
  have hs11 : C.scope ⟨11, by omega⟩ = {2, 3} := by
    rw [C.scope_prod (u := ⟨11, by omega⟩) (l := ⟨6, by omega⟩) (r := ⟨7, by omega⟩) rfl, hs6, hs7]
    rfl
  have hs12 : C.scope ⟨12, by omega⟩ = {0, 1} := by
    rw [C.scope_sum (u := ⟨12, by omega⟩) (cs := [⟨8, by omega⟩, ⟨9, by omega⟩])
        (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hs8, hs9]; decide
  have hs13 : C.scope ⟨13, by omega⟩ = {2, 3} := by
    rw [C.scope_sum (u := ⟨13, by omega⟩) (cs := [⟨10, by omega⟩, ⟨11, by omega⟩])
        (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hs10, hs11]; decide
  have hs14 : C.scope ⟨14, by omega⟩ = {0, 1, 2, 3} := by
    rw [C.scope_prod (u := ⟨14, by omega⟩) (l := ⟨12, by omega⟩) (r := ⟨13, by omega⟩) rfl,
        hs12, hs13]
    decide
  have hv : C.vars = {0, 1, 2, 3} := by rw [vars_eq]; exact hs14
  have he8 : ∀ x, C.eval ⟨8, by omega⟩ x = fig1bInd 0 true x * fig1bInd 1 true x := fun x ↦ by
    rw [C.eval_prod (u := ⟨8, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl,
        C.eval_input (u := ⟨0, by omega⟩) rfl, C.eval_input (u := ⟨1, by omega⟩) rfl]
  have he9 : ∀ x, C.eval ⟨9, by omega⟩ x = fig1bInd 0 false x * fig1bInd 1 false x := fun x ↦ by
    rw [C.eval_prod (u := ⟨9, by omega⟩) (l := ⟨2, by omega⟩) (r := ⟨3, by omega⟩) rfl,
        C.eval_input (u := ⟨2, by omega⟩) rfl, C.eval_input (u := ⟨3, by omega⟩) rfl]
  have he10 : ∀ x, C.eval ⟨10, by omega⟩ x = fig1bInd 2 true x * fig1bInd 3 true x := fun x ↦ by
    rw [C.eval_prod (u := ⟨10, by omega⟩) (l := ⟨4, by omega⟩) (r := ⟨5, by omega⟩) rfl,
        C.eval_input (u := ⟨4, by omega⟩) rfl, C.eval_input (u := ⟨5, by omega⟩) rfl]
  have he11 : ∀ x, C.eval ⟨11, by omega⟩ x = fig1bInd 2 false x * fig1bInd 3 false x := fun x ↦ by
    rw [C.eval_prod (u := ⟨11, by omega⟩) (l := ⟨6, by omega⟩) (r := ⟨7, by omega⟩) rfl,
        C.eval_input (u := ⟨6, by omega⟩) rfl, C.eval_input (u := ⟨7, by omega⟩) rfl]
  have hxdet_gen : ∀ X : Finset (Fin 4), (0 : Fin 4) ∈ X → (2 : Fin 4) ∈ X →
      C.IsXDeterministic X := fun X h0X h2X ↦ by
    rw [isXDeterministic_iff]; intro u cs hne hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 14 => cases hk
    | 12 =>
      cases hk; right
      intro i j hij y₁ y₂ hagree hne1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have h0eq : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 4) ∈ C.scope ⟨8, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs8]; decide, h0X⟩
        change C.eval ⟨8, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨9, by omega⟩ y₂ = 0
        rw [he8] at hne1; rw [he9]; dsimp only [fig1bInd] at hne1 ⊢; rw [← h0eq]
        cases hy : y₁ 0 <;> simp_all
      · have h0eq : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 4) ∈ C.scope ⟨9, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs9]; decide, h0X⟩
        change C.eval ⟨9, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨8, by omega⟩ y₂ = 0
        rw [he9] at hne1; rw [he8]; dsimp only [fig1bInd] at hne1 ⊢; rw [← h0eq]
        cases hy : y₁ 0 <;> simp_all
      · exact (hij rfl).elim
    | 13 =>
      cases hk; right
      intro i j hij y₁ y₂ hagree hne1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have h2eq : y₁ 2 = y₂ 2 := by
          apply hagree 2
          change (2 : Fin 4) ∈ C.scope ⟨10, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs10]; decide, h2X⟩
        change C.eval ⟨10, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨11, by omega⟩ y₂ = 0
        rw [he10] at hne1; rw [he11]; dsimp only [fig1bInd] at hne1 ⊢; rw [← h2eq]
        cases hy : y₁ 2 <;> simp_all
      · have h2eq : y₁ 2 = y₂ 2 := by
          apply hagree 2
          change (2 : Fin 4) ∈ C.scope ⟨11, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs11]; decide, h2X⟩
        change C.eval ⟨11, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨10, by omega⟩ y₂ = 0
        rw [he11] at hne1; rw [he10]; dsimp only [fig1bInd] at hne1 ⊢; rw [← h2eq]
        cases hy : y₁ 2 <;> simp_all
      · exact (hij rfl).elim
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, hxdet_gen {0, 2} (by simp) (by simp), ?_⟩
  · rw [isReachable_iff]; intro u
    have r14 : C.Reachable ⟨14, by omega⟩ := Reachable.root
    have r12 : C.Reachable ⟨12, by omega⟩ := Reachable.prod_left r14 rfl
    have r13 : C.Reachable ⟨13, by omega⟩ := Reachable.prod_right r14 rfl
    have r8 : C.Reachable ⟨8, by omega⟩ := Reachable.sum r12 rfl (by simp)
    have r9 : C.Reachable ⟨9, by omega⟩ := Reachable.sum r12 rfl (by simp)
    have r10 : C.Reachable ⟨10, by omega⟩ := Reachable.sum r13 rfl (by simp)
    have r11 : C.Reachable ⟨11, by omega⟩ := Reachable.sum r13 rfl (by simp)
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r8 rfl
    | 1 => exact Reachable.prod_right r8 rfl
    | 2 => exact Reachable.prod_left r9 rfl
    | 3 => exact Reachable.prod_right r9 rfl
    | 4 => exact Reachable.prod_left r10 rfl
    | 5 => exact Reachable.prod_right r10 rfl
    | 6 => exact Reachable.prod_left r11 rfl
    | 7 => exact Reachable.prod_right r11 rfl
    | 8 => exact r8
    | 9 => exact r9
    | 10 => exact r10
    | 11 => exact r11
    | 12 => exact r12
    | 13 => exact r13
    | 14 => exact r14
  · rw [isSmooth_iff]; intro u cs hne hk v hv' w hw'
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 14 => cases hk
    | 12 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · rfl
      · rw [hs8, hs9]
      · rw [hs8, hs9]
      · rfl
    | 13 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · rfl
      · rw [hs10, hs11]
      · rw [hs10, hs11]
      · rfl
  · rw [isDecomposable_iff]; intro u l r hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 12 | 13 => cases hk
    | 8 => cases hk; rw [hs0, hs1]; decide
    | 9 => cases hk; rw [hs2, hs3]; decide
    | 10 => cases hk; rw [hs4, hs5]; decide
    | 11 => cases hk; rw [hs6, hs7]; decide
    | 14 => cases hk; rw [hs12, hs13]; decide
  · rw [isUnivariate_iff]; intro u s fn dep hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases hk; simp
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 => cases hk
  · rw [isDeterministic_iff]; exact hxdet_gen C.vars (by rw [hv]; simp) (by rw [hv]; simp)
  · intro hxf
    have h := (isXFirst_iff C {0, 2} {1, 3}).mp hxf ⟨14, by omega⟩
      ⟨12, by omega⟩ ⟨13, by omega⟩ rfl
    rw [hs12, hs13] at h
    revert h; decide

/-! ## Algorithm 5 (`twoAMCCircuit`) and Theorem 8 (`thm:2amc-tractability-conditions`) -/

private lemma supportMap_distributes {SY : Type*} [CommSemiring SY] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N) (hdet : C.IsNodeDeterministic) :
    C.DistributesOverSums (supportMap (S := BoolSemiring) (S' := SY)) ∧
      C.DistributesOverProds (supportMap (S := BoolSemiring) (S' := SY)) :=
  ⟨(distributesOverSums_iff ..).mpr (Or.inr hdet),
    (distributesOverProds_iff ..).mpr
      (Or.inl ((isMultiplicative_iff _).mpr (supportMap_mul (S := BoolSemiring) (S' := SY))))⟩

/-- Key structural lemma for Theorem 8 (`main.tex:1392`):
after support-mapping a smooth, decomposable, node-deterministic, `X`-first Boolean circuit `C`
to `SY`, multiplying by `ωY(Y)`, and aggregating out `Y` (with `Disjoint X Y`), the resulting
circuit `C₃` satisfies `(Prod 0/1)`. -/
theorem twoAMC_agg_satisfiesProdZeroOne [∀ i, Fintype (Dom i)]
    {SY : Type*} [CommSemiring SY] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hxf : C.IsXFirst X Y)
    (ωY : ∀ i, Dom i → SY) :
    let C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))
    let C₂ := C₁.factorizedMul Y ωY
    let C₃ := C₂.aggCircuit Y
    C₃.SatisfiesProdZeroOne := by
  set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))
  set C₂ := C₁.factorizedMul Y ωY
  set C₃ := C₂.aggCircuit Y
  have hsm₁ := C.mapCircuit_isSmooth hsm (supportMap (S := BoolSemiring) (S' := SY))
  have hdec₁ := C.mapCircuit_isDecomposable hdec (supportMap (S := BoolSemiring) (S' := SY))
  have hsm₂ := C₁.factorizedMul_isSmooth hsm₁ Y ωY
  have hdec₂ := C₁.factorizedMul_isDecomposable hdec₁ Y ωY
  obtain ⟨hdsum, hdprod⟩ := supportMap_distributes (SY := SY) C hdet
  have hev₁ : ∀ u x, C₁.eval u x = supportMap (S := BoolSemiring) (S' := SY) (C.eval u x) :=
    fun u x ↦ C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod u x
  have hsc₂ : ∀ u, C₂.scope u = C.scope u := fun u ↦ by
    rw [C₁.factorizedMul_scope, C.mapCircuit_scope]
  have h01_of_subX : ∀ u, C.scope u ⊆ X → ∀ x, C₃.eval u x = 0 ∨ C₃.eval u x = 1 := by
    intro u huX x
    have hdYu : Disjoint Y (C.scope u) := hdXY.symm.mono_right huX
    have hinter : Y ∩ C.scope u = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdYu
    rw [C₂.aggCircuit_eval hsm₂ hdec₂ Y u x, hsc₂ u, hinter, aggFn_empty,
        C₁.factorizedMul_eval hsm₁ hdec₁ Y ωY u x, C.mapCircuit_scope, hinter,
        factorizedFn_empty, mul_one, hev₁]
    exact supportMap_mem_zero_one (C.eval u x)
  rw [satisfiesProdZeroOne_iff]
  intro u l r hk x
  cases hku : C.kind u with
  | input _ _ _ =>
    obtain ⟨_, h1⟩ := C.mapCircuit_kind_input (supportMap (S := BoolSemiring) (S' := SY)) hku
    obtain ⟨_, h2⟩ := C₁.factorizedMul_kind_input Y ωY h1
    obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_input Y h2
    rw [h3] at hk; cases hk
  | sum cs hne =>
    have h1 := C.mapCircuit_kind_sum (supportMap (S := BoolSemiring) (S' := SY)) hku
    have h2 := C₁.factorizedMul_kind_sum Y ωY h1
    by_cases hsub : C₂.scope u ⊆ Y
    · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_sum_of_subset Y h2 hsub
      rw [h3] at hk; cases hk
    · rw [C₂.aggCircuit_kind_sum_of_not_subset Y h2 hsub] at hk; cases hk
  | prod l' r' =>
    have h1 := C.mapCircuit_kind_prod (supportMap (S := BoolSemiring) (S' := SY)) hku
    have h2 := C₁.factorizedMul_kind_prod Y ωY h1
    by_cases hsub : C₂.scope u ⊆ Y
    · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_prod_of_subset Y h2 hsub
      rw [h3] at hk; cases hk
    · rw [C₂.aggCircuit_kind_prod_of_not_subset Y h2 hsub] at hk; cases hk
      rcases (isXFirst_iff C X Y).mp hxf u l r hku with hlX | hrX | ⟨hlY, hrY⟩
      · exact Or.inl (h01_of_subX l hlX x)
      · exact Or.inr (h01_of_subX r hrX x)
      · exfalso; apply hsub
        rw [hsc₂ u, C.scope_prod hku]
        exact Finset.union_subset hlY hrY

/-- **Algorithm 5 (`alg:2amc`, `main.tex:1368-1380`)**:
Compositional 2AMC circuit construction:
`supportMap → factorizedMul Y ωY → aggCircuit Y → mapCircuit τ → factorizedMul X ωX → aggCircuit X`.
-/
@[expose] noncomputable def twoAMCCircuit [∀ i, Fintype (Dom i)]
    {SY SX : Type*} [CommSemiring SY] [CommSemiring SX] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N) (X Y : Finset ι)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX) (τ : SY → SX) :
    AlgCircuit ι Dom SX N :=
  ((((C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))).factorizedMul Y ωY).aggCircuit Y
    ).mapCircuit τ).factorizedMul X ωX |>.aggCircuit X

/-- **Theorem 8 (Algorithm 5 correctness when `τ 0 = 0` and `τ 1 = 1`)**
(`thm:2amc-tractability-conditions`, `main.tex:694-696, 1368-1403`):
For a smooth, decomposable, node-deterministic, `X`-deterministic, `X`-first bounded-scope Boolean
circuit `C` over `X ∪ Y` (`Disjoint X Y`), Algorithm 5 (`twoAMCCircuit`) computes `twoAMCValue`
in `O(|C|)` (`≤ |C|` edges, same node count) for every mapping `τ` with `τ 0 = 0` and `τ 1 = 1`. -/
theorem twoAMCCircuit_correct [∀ i, Fintype (Dom i)]
    {SY SX : Type*} [CommSemiring SY] [CommSemiring SX] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X) (hxf : C.IsXFirst X Y)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX)
    {τ : SY → SX} (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    let P := C.twoAMCCircuit X Y ωY ωX τ
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.vars = ∅ ∧
    (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX τ x₀) ∧
    P.numEdges ≤ C.numEdges ∧
    P.numNodes = C.numNodes := by
  set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))
  set C₂ := C₁.factorizedMul Y ωY
  set C₃ := C₂.aggCircuit Y
  set C₄ := C₃.mapCircuit τ
  set C₅ := C₄.factorizedMul X ωX
  set C₆ := C₅.aggCircuit X
  obtain ⟨hdsum, hdprod⟩ := supportMap_distributes (SY := SY) C hdet
  have hsm₁ := C.mapCircuit_isSmooth hsm (supportMap (S := BoolSemiring) (S' := SY))
  have hdec₁ := C.mapCircuit_isDecomposable hdec (supportMap (S := BoolSemiring) (S' := SY))
  have hb₁ := C.mapCircuit_hasBoundedScopes hb (supportMap (S := BoolSemiring) (S' := SY))
  have hv₁ : C₁.vars = X ∪ Y := by rw [C.mapCircuit_vars, hvars]
  have hxdet₁ : C₁.IsXDeterministic X :=
    C.mapCircuit_isXDeterministic (supportMap_zero ..) hdsum hdprod hxdet
  have hev₁ : ∀ x, C₁.evalRoot x = supportMap (S := BoolSemiring) (S' := SY) (C.evalRoot x) :=
    fun x ↦ by
      rw [evalRoot_eq, evalRoot_eq, C.mapCircuit_root]
      exact C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod C.root x
  have hsm₂ := C₁.factorizedMul_isSmooth hsm₁ Y ωY
  have hdec₂ := C₁.factorizedMul_isDecomposable hdec₁ Y ωY
  have hb₂ := C₁.factorizedMul_hasBoundedScopes hb₁ Y ωY
  have hv₂ : C₂.vars = X ∪ Y := by rw [C₁.factorizedMul_vars, hv₁]
  have hxdet₂ : C₂.IsXDeterministic X := C₁.factorizedMul_isXDeterministic hsm₁ hdec₁ hxdet₁ Y ωY
  have hev₂ : ∀ x, C₂.evalRoot x = prodFn C₁.evalRoot (factorizedFn Y ωY) x :=
    C₁.factorizedMul_evalRoot hsm₁ hdec₁ (by rw [hv₁]; exact Finset.subset_union_right) ωY
  have hsm₃ := C₂.aggCircuit_isSmooth hsm₂ Y
  have hdec₃ := C₂.aggCircuit_isDecomposable hdec₂ Y
  have hb₃ := C₂.aggCircuit_hasBoundedScopes hb₂ Y
  have hv₃ : C₃.vars = X := by
    rw [C₂.aggCircuit_vars, hv₂, Finset.union_sdiff_cancel_right hdXY]
  have hxdet₃ : C₃.IsXDeterministic X := C₂.aggCircuit_isXDeterministic hsm₂ hdec₂ hdXY.symm hxdet₂
  have hdet₃ : C₃.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₃ (C₂.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₃]) hxdet₃
  have hp01₃ : C₃.SatisfiesProdZeroOne :=
    C.twoAMC_agg_satisfiesProdZeroOne hsm hdec hdet hdXY hxf ωY
  have hev₃ : ∀ x, C₃.evalRoot x = aggFn C₂.evalRoot Y x :=
    (C₂.tractable_aggregation hsm₂ hdec₂ (by rw [hv₂]; exact Finset.subset_union_right)).2.2.2.1
  have hmap₄ := C₃.tractable_mapping hsm₃ hdec₃ h0
    ((distributesOverSums_iff ..).mpr (Or.inr hdet₃))
    ((distributesOverProds_iff ..).mpr (Or.inr ⟨h1, hp01₃⟩))
  have hsm₄ : C₄.IsSmooth := hmap₄.1
  have hdec₄ : C₄.IsDecomposable := hmap₄.2.1
  have hv₄ : C₄.vars = X := by rw [hmap₄.2.2.1, hv₃]
  have hev₄ : ∀ x, C₄.evalRoot x = mapFn τ C₃.evalRoot x := hmap₄.2.2.2.1
  have hsm₅ := C₄.factorizedMul_isSmooth hsm₄ X ωX
  have hdec₅ := C₄.factorizedMul_isDecomposable hdec₄ X ωX
  have hv₅ : C₅.vars = X := by rw [C₄.factorizedMul_vars, hv₄]
  have hev₅ : ∀ x, C₅.evalRoot x = prodFn C₄.evalRoot (factorizedFn X ωX) x :=
    C₄.factorizedMul_evalRoot hsm₄ hdec₄ (by rw [hv₄]) ωX
  have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (by rw [hv₅])
  change C₆.IsSmooth ∧ C₆.IsDecomposable ∧ C₆.vars = ∅ ∧
    (∀ x₀, C₆.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX τ x₀) ∧
    C₆.numEdges ≤ C.numEdges ∧ C₆.numNodes = C.numNodes
  refine ⟨hagg₆.1, hagg₆.2.1, by rw [hagg₆.2.2.1, hv₅, Finset.sdiff_self], ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg₆.2.2.2.1 x₀, aggFn_eq_sum, twoAMCValue_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hev₅, prodFn_eq, factorizedFn_eq_prod, hev₄, mapFn_eq, hev₃, aggFn_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [hev₂, prodFn_eq, factorizedFn_eq_prod, hev₁]
  · calc C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
      _ = C₄.numEdges := C₄.factorizedMul_numEdges X ωX
      _ = C₃.numEdges := hmap₄.2.2.2.2.1
      _ ≤ C₂.numEdges := C₂.aggCircuit_numEdges_le Y
      _ = C₁.numEdges := C₁.factorizedMul_numEdges Y ωY
      _ = C.numEdges := C.mapCircuit_numEdges _
  · rw [hagg₆.2.2.2.2.2, C₄.factorizedMul_numNodes, hmap₄.2.2.2.2.2, C₂.aggCircuit_numNodes,
        C₁.factorizedMul_numNodes, C.mapCircuit_numNodes]

private def alg5CounterCircuit : AlgCircuit (Fin 2) (fun _ ↦ Bool) BoolSemiring (Fin 3) where
  kind
    | ⟨0, _⟩ => .input {0} (fun x ↦ ⟨x 0⟩) (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨1, _⟩ => .input {1} (fun x ↦ ⟨x 1⟩) (fun _ _ h ↦ by rw [h 1 (by simp)])
    | ⟨2, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
  rank u := u.1
  root := ⟨2, by omega⟩
  sum_lt u _ _ _ hk _ := by fin_cases u <;> cases hk
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **Sharpness note for literal Algorithm 5**
(`Formalization Notes` for `thm:2amc-tractability-conditions`):
When `τ 0 = 0` but `τ 1 ≠ 1` (e.g., `τ(a) = 2 * a` on `ℕ`), literal Algorithm 5 (`twoAMCCircuit`)
applies `τ` to both the `X`-only child and the `Y`-child of `X ∧ Y`, yielding
`τ 1 * τ 1 = 4 ≠ 2`. -/
theorem counterexample_alg5_tau_one :
    ∃ (C : AlgCircuit (Fin 2) (fun _ ↦ Bool) BoolSemiring (Fin 3)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsNodeDeterministic ∧ C.IsXDeterministic {0} ∧ C.IsXFirst {0} {1} ∧
      C.vars = {0} ∪ {1} ∧
      (C.twoAMCCircuit (SY := ℕ) (SX := ℕ) {0} {1}
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun a ↦ 2 * a)).evalRoot (fun _ ↦ false) ≠
      twoAMCValue (SY := ℕ) (SX := ℕ) {0} {1} C.evalRoot
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun a ↦ 2 * a) (fun _ ↦ false) := by
  let C := alg5CounterCircuit
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hs2 : C.scope ⟨2, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨2, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, hs0, hs1]
    rfl
  have hv : C.vars = {0} ∪ {1} := by
    rw [vars_eq]; change C.scope ⟨2, by omega⟩ = _; rw [hs2]; decide
  have heRoot : ∀ x, C.evalRoot x = ⟨x 0 && x 1⟩ := fun x ↦ by
    rw [evalRoot_eq]; change C.eval ⟨2, by omega⟩ x = _
    rw [C.eval_prod (u := ⟨2, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩)
        rfl, C.eval_input (u := ⟨0, by omega⟩) rfl, C.eval_input (u := ⟨1, by omega⟩) rfl]
    rfl
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv, ?_⟩
  · rw [isReachable_iff]; intro u
    have r2 : C.Reachable ⟨2, by omega⟩ := Reachable.root
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r2 rfl
    | 1 => exact Reachable.prod_right r2 rfl
    | 2 => exact r2
  · rw [isSmooth_iff]; intro u _ _ hk; fin_cases u <;> cases hk
  · rw [isDecomposable_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 => cases hk; rw [hs0, hs1]; decide
  · rw [isUnivariate_iff]; intro u _ _ _ hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk; simp
    | 2 => cases hk
  · rw [isNodeDeterministic_iff]; intro u _ _ hk; fin_cases u <;> cases hk
  · rw [isXDeterministic_iff]; intro u _ _ hk; fin_cases u <;> cases hk
  · rw [isXFirst_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 => cases hk; left; rw [hs0]
  · have hrhs : twoAMCValue (SY := ℕ) (SX := ℕ) {0} {1} C.evalRoot
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun a ↦ 2 * a) (fun _ ↦ false) = 2 := by
      rw [twoAMCValue_eq_sum]
      have hinner : ∀ x : Fin 2 → Bool,
          ∑ wY : Assign (fun _ : Fin 2 ↦ Bool) {1},
            supportMap (S := BoolSemiring) (S' := ℕ) (C.evalRoot (override x wY)) =
              if x 0 then 1 else 0 := fun x ↦ by
        let e1 : Assign (fun _ : Fin 2 ↦ Bool) {1} ≃ Bool :=
          { toFun := fun w ↦ w ⟨1, by simp⟩
            invFun := fun b _ ↦ b
            left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
              have : k = 1 := by simpa using hk
              subst this; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv e1 _ (fun b ↦ if x 0 && b then (1 : ℕ) else 0) (fun w ↦ by
          rw [heRoot, override_not_mem x w (by decide), override_mem x w (by simp)]
          exact supportMap_bool_nat (x 0 && w ⟨1, by simp⟩))]
        rw [Fintype.sum_bool]; cases x 0 <;> simp
      let e0 : Assign (fun _ : Fin 2 ↦ Bool) {0} ≃ Bool :=
        { toFun := fun w ↦ w ⟨0, by simp⟩
          invFun := fun b _ ↦ b
          left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
            have : k = 0 := by simpa using hk
            subst this; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e0 _ (fun b ↦ 2 * if b then 1 else 0) (fun w ↦ by
        simp only [Finset.prod_const_one, mul_one, hinner]
        rw [override_mem _ w (by simp)]; rfl)]
      rw [Fintype.sum_bool]; simp
    have hlhs : (C.twoAMCCircuit (SY := ℕ) (SX := ℕ) {0} {1}
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun a ↦ 2 * a)).evalRoot (fun _ ↦ false) = 4 := by
      unfold twoAMCCircuit
      set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := ℕ))
      set C₂ := C₁.factorizedMul {1} (fun _ _ ↦ (1 : ℕ))
      set C₃ := C₂.aggCircuit {1}
      set C₄ := C₃.mapCircuit (fun a ↦ 2 * a)
      set C₅ := C₄.factorizedMul {0} (fun _ _ ↦ (1 : ℕ))
      set C₆ := C₅.aggCircuit {0}
      have hsm : C.IsSmooth := (isSmooth_iff C).mpr fun u _ _ hk ↦ by fin_cases u <;> cases hk
      have hdec : C.IsDecomposable := (isDecomposable_iff C).mpr fun u _ _ hk ↦ by
        rcases u with ⟨u, hu⟩
        match u with
        | 0 | 1 => cases hk
        | 2 => cases hk; rw [hs0, hs1]; decide
      have hdet : C.IsNodeDeterministic := (isNodeDeterministic_iff C).mpr fun u _ _ hk ↦ by
        fin_cases u <;> cases hk
      have hdsum : C.DistributesOverSums (supportMap (S := BoolSemiring) (S' := ℕ)) :=
        (distributesOverSums_iff ..).mpr (Or.inr hdet)
      have hdprod : C.DistributesOverProds (supportMap (S := BoolSemiring) (S' := ℕ)) :=
        (distributesOverProds_iff ..).mpr
          (Or.inl ((isMultiplicative_iff _).mpr (supportMap_mul (S := BoolSemiring) (S' := ℕ))))
      have hsm₁ := C.mapCircuit_isSmooth hsm (supportMap (S := BoolSemiring) (S' := ℕ))
      have hdec₁ := C.mapCircuit_isDecomposable hdec (supportMap (S := BoolSemiring) (S' := ℕ))
      have hsm₂ := C₁.factorizedMul_isSmooth hsm₁ {1} (fun _ _ ↦ (1 : ℕ))
      have hdec₂ := C₁.factorizedMul_isDecomposable hdec₁ {1} (fun _ _ ↦ (1 : ℕ))
      have hsm₃ := C₂.aggCircuit_isSmooth hsm₂ {1}
      have hdec₃ := C₂.aggCircuit_isDecomposable hdec₂ {1}
      have hsm₄ := C₃.mapCircuit_isSmooth hsm₃ (fun a ↦ 2 * a)
      have hdec₄ := C₃.mapCircuit_isDecomposable hdec₃ (fun a ↦ 2 * a)
      have hsm₅ := C₄.factorizedMul_isSmooth hsm₄ {0} (fun _ _ ↦ (1 : ℕ))
      have hdec₅ := C₄.factorizedMul_isDecomposable hdec₄ {0} (fun _ _ ↦ (1 : ℕ))
      have hsc₂2 : C₂.scope ⟨2, by omega⟩ = {0, 1} := by
        rw [C₁.factorizedMul_scope, C.mapCircuit_scope, hs2]
      have hns2 : ¬(C₂.scope ⟨2, by omega⟩ ⊆ {1}) := by rw [hsc₂2]; decide
      have hk₃2 : C₃.kind ⟨2, by omega⟩ = .prod ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        C₂.aggCircuit_kind_prod_of_not_subset {1}
          (C₁.factorizedMul_kind_prod {1} _ (C.mapCircuit_kind_prod _ (u := ⟨2, by omega⟩) rfl))
          hns2
      have hk₄2 : C₄.kind ⟨2, by omega⟩ = .prod ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        C₃.mapCircuit_kind_prod _ hk₃2
      have he₃0 : ∀ x, C₃.eval ⟨0, by omega⟩ x = if x 0 then 1 else 0 := fun x ↦ by
        rw [C₂.aggCircuit_eval hsm₂ hdec₂ {1} ⟨0, by omega⟩ x, C₁.factorizedMul_scope,
            C.mapCircuit_scope, hs0]
        have hinter : ({1} : Finset (Fin 2)) ∩ {0} = ∅ := by decide
        rw [hinter, aggFn_empty, C₁.factorizedMul_eval hsm₁ hdec₁ {1} _ ⟨0, by omega⟩ x,
            C.mapCircuit_scope, hs0, hinter, factorizedFn_empty, mul_one,
            C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod,
            C.eval_input (u := ⟨0, by omega⟩) rfl]
        cases x 0
        · exact supportMap_zero
        · exact supportMap_of_ne_zero (by
            intro h; exact Bool.noConfusion (congrArg BoolSemiring.val h))
      have he₃1 : ∀ x, C₃.eval ⟨1, by omega⟩ x = 1 := fun x ↦ by
        rw [C₂.aggCircuit_eval hsm₂ hdec₂ {1} ⟨1, by omega⟩ x, C₁.factorizedMul_scope,
            C.mapCircuit_scope, hs1, Finset.inter_self, aggFn_eq_sum]
        let e1 : Assign (fun _ : Fin 2 ↦ Bool) {1} ≃ Bool :=
          { toFun := fun w ↦ w ⟨1, by simp⟩
            invFun := fun b _ ↦ b
            left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
              have : k = 1 := by simpa using hk
              subst this; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv e1 _ (fun b ↦ if b then (1 : ℕ) else 0) (fun w ↦ by
          rw [C₁.factorizedMul_eval hsm₁ hdec₁ {1} _ ⟨1, by omega⟩, factorizedFn_eq_prod,
              Finset.prod_const_one, mul_one,
              C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod,
              C.eval_input (u := ⟨1, by omega⟩) rfl, override_mem _ w (by simp)]
          exact supportMap_bool_nat (w ⟨1, by simp⟩))]
        rw [Fintype.sum_bool]; simp
      have he₄0 : ∀ x, C₄.eval ⟨0, by omega⟩ x = if x 0 then 2 else 0 := fun x ↦ by
        obtain ⟨_, h1⟩ := C.mapCircuit_kind_input (supportMap (S := BoolSemiring) (S' := ℕ))
          (u := ⟨0, by omega⟩) rfl
        obtain ⟨_, h2⟩ := C₁.factorizedMul_kind_input {1} _ h1
        obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_input {1} h2
        obtain ⟨_, h4⟩ := C₃.mapCircuit_kind_input (fun a ↦ 2 * a) h3
        rw [C₄.eval_input h4, mapFn_eq, ← C₃.eval_input h3, he₃0]
        cases x 0 <;> simp
      have he₄1 : ∀ x, C₄.eval ⟨1, by omega⟩ x = 2 := fun x ↦ by
        obtain ⟨_, h1⟩ := C.mapCircuit_kind_input (supportMap (S := BoolSemiring) (S' := ℕ))
          (u := ⟨1, by omega⟩) rfl
        obtain ⟨_, h2⟩ := C₁.factorizedMul_kind_input {1} _ h1
        obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_input {1} h2
        obtain ⟨_, h4⟩ := C₃.mapCircuit_kind_input (fun a ↦ 2 * a) h3
        rw [C₄.eval_input h4, mapFn_eq, ← C₃.eval_input h3, he₃1]
      have hroot4 : C₄.root = ⟨2, by omega⟩ := by
        rw [C₃.mapCircuit_root, C₂.aggCircuit_root, C₁.factorizedMul_root, C.mapCircuit_root]
        rfl
      have he₄Root : ∀ x, C₄.evalRoot x = if x 0 then 4 else 0 := fun x ↦ by
        rw [evalRoot_eq, hroot4, C₄.eval_prod hk₄2, he₄0, he₄1]
        cases x 0 <;> simp
      have hv₄ : C₄.vars = {0} := by
        rw [C₃.mapCircuit_vars, C₂.aggCircuit_vars, C₁.factorizedMul_vars, C.mapCircuit_vars, hv]
        decide
      have hv₅ : C₅.vars = {0} := by rw [C₄.factorizedMul_vars, hv₄]
      rw [(C₅.tractable_aggregation hsm₅ hdec₅ (by rw [hv₅])).2.2.2.1, aggFn_eq_sum]
      let e0 : Assign (fun _ : Fin 2 ↦ Bool) {0} ≃ Bool :=
        { toFun := fun w ↦ w ⟨0, by simp⟩
          invFun := fun b _ ↦ b
          left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
            have : k = 0 := by simpa using hk
            subst this; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e0 _ (fun b ↦ if b then 4 else 0) (fun w ↦ by
        rw [C₄.factorizedMul_evalRoot hsm₄ hdec₄ (by rw [hv₄]), prodFn_eq,
            factorizedFn_eq_prod, Finset.prod_const_one, mul_one, he₄Root,
            override_mem _ w (by simp)]; rfl)]
      rw [Fintype.sum_bool]; simp
    rw [hlhs, hrhs]; decide

/-- `X`-first-aware elementwise mapping on `C₃ = aggCircuit (factorizedMul (mapCircuit C ...) Y) Y`
for unrestricted `τ : SY → SX` with `τ 0 = 0` (no `τ 1 = 1` assumption):
applies `supportMap` to `X`-only input nodes (whose `C₃`-values lie in `{0, 1}`) and `τ` to input
nodes whose original scope in `C` is not contained in `X`. -/
noncomputable def mapCircuitXFirst {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    {N : Type*} [Fintype N]
    (Corig : AlgCircuit ι Dom BoolSemiring N) (C₃ : AlgCircuit ι Dom SY N)
    (X : Finset ι) (τ : SY → SX) : AlgCircuit ι Dom SX N where
  kind u :=
    match C₃.kind u with
    | .input s fn dep =>
        if Corig.scope u ⊆ X then
          .input s (mapFn (supportMap (S := SY) (S' := SX)) fn)
            fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]
        else
          .input s (mapFn τ fn)
            fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]
    | .sum cs hne => .sum cs hne
    | .prod l r => .prod l r
  rank := C₃.rank
  root := C₃.root
  sum_lt u cs hne v hk hv := by
    cases hku : C₃.kind u with
    | input _ _ _ => simp only [hku] at hk; split_ifs at hk
    | prod _ _ => simp only [hku] at hk; cases hk
    | sum cs' hne' => simp only [hku] at hk; cases hk; exact C₃.sum_lt u cs hne v hku hv
  prod_lt u l r hk := by
    cases hku : C₃.kind u with
    | input _ _ _ => simp only [hku] at hk; split_ifs at hk
    | sum _ _ => simp only [hku] at hk; cases hk
    | prod l' r' => simp only [hku] at hk; cases hk; exact C₃.prod_lt u l r hku

private theorem mapCircuitXFirst_scope {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    {N : Type*} [Fintype N] (Corig : AlgCircuit ι Dom BoolSemiring N) (C₃ : AlgCircuit ι Dom SY N)
    (X : Finset ι) (τ : SY → SX) (u : N) :
    (mapCircuitXFirst Corig C₃ X τ).scope u = C₃.scope u := by
  induction u using C₃.induction_on with
  | h u ih =>
    cases hk : C₃.kind u with
    | input s fn dep =>
      by_cases hsub : Corig.scope u ⊆ X
      · have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u =
            .input s (mapFn (supportMap (S := SY) (S' := SX)) fn)
              (fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]) := by
          simp [mapCircuitXFirst, hk, hsub]
        rw [(mapCircuitXFirst Corig C₃ X τ).scope_input hk', C₃.scope_input hk]
      · have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u =
            .input s (mapFn τ fn)
              (fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]) := by
          simp [mapCircuitXFirst, hk, hsub]
        rw [(mapCircuitXFirst Corig C₃ X τ).scope_input hk', C₃.scope_input hk]
    | prod l r =>
      have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u = .prod l r := by
        simp [mapCircuitXFirst, hk]
      have hlt := C₃.prod_lt u l r hk
      rw [(mapCircuitXFirst Corig C₃ X τ).scope_prod hk', C₃.scope_prod hk, ih l hlt.1, ih r hlt.2]
    | sum cs hne =>
      have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u = .sum cs hne := by
        simp [mapCircuitXFirst, hk]
      rw [(mapCircuitXFirst Corig C₃ X τ).scope_sum hk', C₃.scope_sum hk]
      congr 1
      exact List.map_congr_left fun v hv ↦ ih v (C₃.sum_lt u cs hne v hk hv)

private theorem mapCircuitXFirst_numEdges {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    {N : Type*} [Fintype N] (Corig : AlgCircuit ι Dom BoolSemiring N) (C₃ : AlgCircuit ι Dom SY N)
    (X : Finset ι) (τ : SY → SX) :
    (mapCircuitXFirst Corig C₃ X τ).numEdges = C₃.numEdges := by
  rw [numEdges_eq, numEdges_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  cases hk : C₃.kind u with
  | input s fn dep =>
    by_cases hsub : Corig.scope u ⊆ X
    · have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u =
          .input s (mapFn (supportMap (S := SY) (S' := SX)) fn)
            (fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]) := by
        simp [mapCircuitXFirst, hk, hsub]
      rw [outDegree_input _ hk', outDegree_input _ hk]
    · have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u =
          .input s (mapFn τ fn)
            (fun x y hxy ↦ by rw [mapFn_eq, mapFn_eq, dep x y hxy]) := by
        simp [mapCircuitXFirst, hk, hsub]
      rw [outDegree_input _ hk', outDegree_input _ hk]
  | prod l r =>
    have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u = .prod l r := by
      simp [mapCircuitXFirst, hk]
    rw [outDegree_prod _ hk', outDegree_prod _ hk]
  | sum cs hne =>
    have hk' : (mapCircuitXFirst Corig C₃ X τ).kind u = .sum cs hne := by
      simp [mapCircuitXFirst, hk]
    rw [outDegree_sum _ hk', outDegree_sum _ hk]

private theorem map_list_sum_at_most_one {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    {f : SY → SX} (h0 : f 0 = 0) (l : List SY)
    (huniq : ∀ i j : Fin l.length, i ≠ j → l.get i ≠ 0 → l.get j = 0) :
    f l.sum = (l.map f).sum := by
  induction l with
  | nil => simp [h0]
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    by_cases ha : a = 0
    · subst ha; rw [zero_add, h0, zero_add]
      exact ih fun i j hij hni ↦ huniq i.succ j.succ (by simpa using hij) hni
    · have htz : ∀ x ∈ l, x = 0 := fun x hx ↦ by
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
        exact huniq ⟨0, Nat.zero_lt_succ _⟩ j.succ (Fin.succ_ne_zero j).symm ha
      have hl0 : l.sum = 0 := by
        clear ih huniq ha; induction l with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.sum_cons, htz b (List.mem_cons_self ..), zero_add]
          exact ihb fun y hy ↦ htz y (List.mem_cons_of_mem _ hy)
      have hm0 : (l.map f).sum = 0 := by
        clear ih huniq ha hl0; induction l with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.map_cons, List.sum_cons, htz b (List.mem_cons_self ..), h0, zero_add]
          exact ihb fun y hy ↦ htz y (List.mem_cons_of_mem _ hy)
      rw [hl0, hm0, add_zero, add_zero]

/-- Scale a circuit's root output by a scalar `c : S` (adding 2 nodes and 2 edges in the same
universe as `N`). Used for the degenerate `Y = ∅` case of Theorem 8. -/
def scaleRootCircuit.{uN} {S : Type*} [CommSemiring S] {N : Type uN} [Fintype N]
    (C : AlgCircuit ι Dom S N) (c : S) : AlgCircuit ι Dom S (N ⊕ ULift.{uN} (Fin 2)) where
  kind
    | Sum.inl u =>
      match C.kind u with
      | .input s fn dep => .input s fn dep
      | .prod l r => .prod (Sum.inl l) (Sum.inl r)
      | .sum cs hne => .sum (cs.map Sum.inl) (by simp [hne])
    | Sum.inr ⟨⟨0, _⟩⟩ => .input ∅ (fun _ ↦ c) (fun _ _ _ ↦ rfl)
    | Sum.inr ⟨⟨1, _⟩⟩ => .prod (Sum.inr ⟨⟨0, by omega⟩⟩) (Sum.inl C.root)
  rank
    | Sum.inl u => C.rank u
    | Sum.inr ⟨⟨0, _⟩⟩ => 0
    | Sum.inr ⟨⟨1, _⟩⟩ => C.rank C.root + 1
  root := Sum.inr ⟨⟨1, by omega⟩⟩
  sum_lt u cs hne v hk hv := by
    cases u with
    | inl u =>
      cases hku : C.kind u with
      | input _ _ _ => simp only [hku] at hk; cases hk
      | prod _ _ => simp only [hku] at hk; cases hk
      | sum cs' hne' =>
        simp only [hku] at hk; cases hk
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact C.sum_lt u cs' hne' w hku hw
    | inr i => rcases i with ⟨i⟩; fin_cases i <;> cases hk
  prod_lt u l r hk := by
    cases u with
    | inl u =>
      cases hku : C.kind u with
      | input _ _ _ => simp only [hku] at hk; cases hk
      | sum _ _ => simp only [hku] at hk; cases hk
      | prod l' r' => simp only [hku] at hk; cases hk; exact C.prod_lt u l' r' hku
    | inr i =>
      rcases i with ⟨i⟩
      fin_cases i
      · cases hk
      · cases hk; exact ⟨Nat.zero_lt_succ _, Nat.lt_succ_self _⟩

/-- **Theorem 8 (Full Unrestricted 2AMC Tractability for all `τ` with `τ 0 = 0`)**
(`thm:2amc-tractability-conditions`, `main.tex:694-696`):
For any smooth, decomposable, node-deterministic, `X`-deterministic, `X`-first bounded-scope
Boolean circuit `C` over `X ∪ Y` (`Disjoint X Y`), any commutative semirings `SY, SX`, any
factorized weights `ωY, ωX`, and **any** elementwise mapping `τ : SY → SX` satisfying `τ 0 = 0`
(with no `τ 1 = 1` restriction), there is a smooth, decomposable circuit `P` computing
`twoAMCValue X Y C.evalRoot ωY ωX τ` in `O(|C|)` (`≤ |C| + 2` edges and `≤ C.numNodes +
  2` nodes). -/
theorem twoAMC_tractable.{uN} [∀ i, Fintype (Dom i)]
    {SY SX : Type*} [CommSemiring SY] [CommSemiring SX] {N : Type uN} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X) (hxf : C.IsXFirst X Y)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX)
    {τ : SY → SX} (h0 : τ 0 = 0) :
    ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom SX N'),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.vars = ∅ ∧
      (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX τ x₀) ∧
      P.numEdges ≤ C.numEdges + 2 ∧
      P.numNodes ≤ C.numNodes + 2 := by
  set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))
  set C₂ := C₁.factorizedMul Y ωY
  set C₃ := C₂.aggCircuit Y
  obtain ⟨hdsum, hdprod⟩ := supportMap_distributes (SY := SY) C hdet
  have hsm₁ := C.mapCircuit_isSmooth hsm (supportMap (S := BoolSemiring) (S' := SY))
  have hdec₁ := C.mapCircuit_isDecomposable hdec (supportMap (S := BoolSemiring) (S' := SY))
  have hb₁ := C.mapCircuit_hasBoundedScopes hb (supportMap (S := BoolSemiring) (S' := SY))
  have hv₁ : C₁.vars = X ∪ Y := by rw [C.mapCircuit_vars, hvars]
  have hxdet₁ : C₁.IsXDeterministic X :=
    C.mapCircuit_isXDeterministic (supportMap_zero ..) hdsum hdprod hxdet
  have hev₁_node : ∀ u x, C₁.eval u x = supportMap (S := BoolSemiring) (S' := SY) (C.eval u x) :=
    fun u x ↦ C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod u x
  have hsm₂ := C₁.factorizedMul_isSmooth hsm₁ Y ωY
  have hdec₂ := C₁.factorizedMul_isDecomposable hdec₁ Y ωY
  have hb₂ := C₁.factorizedMul_hasBoundedScopes hb₁ Y ωY
  have hv₂ : C₂.vars = X ∪ Y := by rw [C₁.factorizedMul_vars, hv₁]
  have hxdet₂ : C₂.IsXDeterministic X := C₁.factorizedMul_isXDeterministic hsm₁ hdec₁ hxdet₁ Y ωY
  have hsm₃ := C₂.aggCircuit_isSmooth hsm₂ Y
  have hdec₃ := C₂.aggCircuit_isDecomposable hdec₂ Y
  have hb₃ := C₂.aggCircuit_hasBoundedScopes hb₂ Y
  have hv₃ : C₃.vars = X := by rw [C₂.aggCircuit_vars, hv₂, Finset.union_sdiff_cancel_right hdXY]
  have hroot₃ : C₃.root = C.root := by
    rw [C₂.aggCircuit_root, C₁.factorizedMul_root, C.mapCircuit_root]
  have hxdet₃ : C₃.IsXDeterministic X := C₂.aggCircuit_isXDeterministic hsm₂ hdec₂ hdXY.symm hxdet₂
  have hdet₃ : C₃.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₃ (C₂.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₃]) hxdet₃
  have h01_subX : ∀ u, C.scope u ⊆ X → ∀ x, C₃.eval u x = 0 ∨ C₃.eval u x = 1 := fun u huX x ↦ by
    have hinter : Y ∩ C.scope u = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hdXY.symm.mono_right huX)
    rw [C₂.aggCircuit_eval hsm₂ hdec₂ Y u x, C₁.factorizedMul_scope, C.mapCircuit_scope, hinter,
        aggFn_empty, C₁.factorizedMul_eval hsm₁ hdec₁ Y ωY u x, C.mapCircuit_scope, hinter,
        factorizedFn_empty, mul_one, hev₁_node]
    exact supportMap_mem_zero_one (C.eval u x)
  set C₄ := mapCircuitXFirst C C₃ X τ
  have hroot₄ : C₄.root = C.root := hroot₃
  have hsm₄ : C₄.IsSmooth := by
    rw [isSmooth_iff]; intro u cs hne hk v hv w hw
    cases hk₃ : C₃.kind u with
    | input _ _ _ => simp only [C₄, mapCircuitXFirst, hk₃] at hk; split_ifs at hk
    | prod _ _ => simp only [C₄, mapCircuitXFirst, hk₃] at hk; cases hk
    | sum cs' hne' =>
      simp only [C₄, mapCircuitXFirst, hk₃] at hk; cases hk
      rw [mapCircuitXFirst_scope, mapCircuitXFirst_scope]
      exact (isSmooth_iff C₃).mp hsm₃ u cs hne hk₃ v hv w hw
  have hdec₄ : C₄.IsDecomposable := by
    rw [isDecomposable_iff]; intro u l r hk
    cases hk₃ : C₃.kind u with
    | input _ _ _ => simp only [C₄, mapCircuitXFirst, hk₃] at hk; split_ifs at hk
    | sum _ _ => simp only [C₄, mapCircuitXFirst, hk₃] at hk; cases hk
    | prod l' r' =>
      simp only [C₄, mapCircuitXFirst, hk₃] at hk; cases hk
      rw [mapCircuitXFirst_scope, mapCircuitXFirst_scope]
      exact (isDecomposable_iff C₃).mp hdec₃ u l r hk₃
  have hv₄ : C₄.vars = X := by
    rw [vars_eq, show C₄.root = C₃.root from rfl, mapCircuitXFirst_scope, ← vars_eq, hv₃]
  have hev₄ : ∀ u x, C₄.eval u x =
      if C.scope u ⊆ X then supportMap (S := SY) (S' := SX) (C₃.eval u x) else τ (C₃.eval u x) := by
    intro u x
    induction u using C₃.induction_on with
    | h u ih =>
      cases hk₃ : C₃.kind u with
      | input s fn dep =>
        by_cases hsub : C.scope u ⊆ X
        · have hk₄ : C₄.kind u = .input s (mapFn (supportMap (S := SY) (S' := SX)) fn)
              (fun a b hab ↦ by rw [mapFn_eq, mapFn_eq, dep a b hab]) := by
            simp [C₄, mapCircuitXFirst, hk₃, hsub]
          rw [C₄.eval_input hk₄, C₃.eval_input hk₃, mapFn_eq]; simp [hsub]
        · have hk₄ : C₄.kind u = .input s (mapFn τ fn)
              (fun a b hab ↦ by rw [mapFn_eq, mapFn_eq, dep a b hab]) := by
            simp [C₄, mapCircuitXFirst, hk₃, hsub]
          rw [C₄.eval_input hk₄, C₃.eval_input hk₃, mapFn_eq]; simp [hsub]
      | sum cs hne =>
        have hk₄ : C₄.kind u = .sum cs hne := by simp [C₄, mapCircuitXFirst, hk₃]
        have hku : C.kind u = .sum cs hne := by
          cases hk0 : C.kind u with
          | input _ _ _ =>
            obtain ⟨_, h1⟩ := C.mapCircuit_kind_input (supportMap (S := BoolSemiring) (S' :=
              SY)) hk0
            obtain ⟨_, h2⟩ := C₁.factorizedMul_kind_input Y ωY h1
            obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_input Y h2
            rw [h3] at hk₃; cases hk₃
          | prod _ _ =>
            have h1 := C.mapCircuit_kind_prod (supportMap (S := BoolSemiring) (S' := SY)) hk0
            have h2 := C₁.factorizedMul_kind_prod Y ωY h1
            by_cases hsubY : C₂.scope u ⊆ Y
            · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_prod_of_subset Y h2 hsubY
              rw [h3] at hk₃; cases hk₃
            · rw [C₂.aggCircuit_kind_prod_of_not_subset Y h2 hsubY] at hk₃; cases hk₃
          | sum cs0 hne0 =>
            have h1 := C.mapCircuit_kind_sum (supportMap (S := BoolSemiring) (S' := SY)) hk0
            have h2 := C₁.factorizedMul_kind_sum Y ωY h1
            by_cases hsubY : C₂.scope u ⊆ Y
            · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_sum_of_subset Y h2 hsubY
              rw [h3] at hk₃; cases hk₃
            · rw [C₂.aggCircuit_kind_sum_of_not_subset Y h2 hsubY] at hk₃; cases hk₃; rfl
        rw [C₄.eval_sum hk₄, C₃.eval_sum hk₃]
        have huniq : ∀ i j : Fin (cs.map fun v ↦ C₃.eval v x).length, i ≠ j →
            (cs.map fun v ↦ C₃.eval v x).get i ≠ 0 → (cs.map fun v ↦ C₃.eval v x).get j = 0 := by
          intro i j hij hni
          have hi : (cs.map fun v ↦ C₃.eval v x).get i =
              C₃.eval (cs.get (i.cast (List.length_map _))) x := by simp
          have hj : (cs.map fun v ↦ C₃.eval v x).get j =
              C₃.eval (cs.get (j.cast (List.length_map _))) x := by simp
          rw [hi] at hni; rw [hj]
          exact (isNodeDeterministic_iff C₃).mp hdet₃ u cs hne hk₃ _ _
            (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))) x hni
        by_cases hsub : C.scope u ⊆ X
        · simp only [hsub, ↓reduceIte]
          have hmap : cs.map (fun v ↦ C₄.eval v x) =
              (cs.map fun v ↦ C₃.eval v x).map (supportMap (S := SY) (S' := SX)) := by
            rw [List.map_map]
            refine List.map_congr_left fun v hv ↦ ?_
            rw [ih v (C₃.sum_lt u cs hne v hk₃ hv), C.scope_child_eq_of_smooth hsm hku hv]
            simp [hsub]
          rw [hmap, ← map_list_sum_at_most_one (supportMap_zero ..) _ huniq]
        · simp only [hsub, ↓reduceIte]
          have hmap : cs.map (fun v ↦ C₄.eval v x) = (cs.map fun v ↦ C₃.eval v x).map τ := by
            rw [List.map_map]
            refine List.map_congr_left fun v hv ↦ ?_
            rw [ih v (C₃.sum_lt u cs hne v hk₃ hv), C.scope_child_eq_of_smooth hsm hku hv]
            simp [hsub]
          rw [hmap, ← map_list_sum_at_most_one h0 _ huniq]
      | prod l r =>
        have hk₄ : C₄.kind u = .prod l r := by simp [C₄, mapCircuitXFirst, hk₃]
        have hku_and_ns : C.kind u = .prod l r ∧ ¬(C.scope u ⊆ Y) := by
          cases hk0 : C.kind u with
          | input _ _ _ =>
            obtain ⟨_, h1⟩ := C.mapCircuit_kind_input (supportMap (S := BoolSemiring) (S' :=
              SY)) hk0
            obtain ⟨_, h2⟩ := C₁.factorizedMul_kind_input Y ωY h1
            obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_input Y h2
            rw [h3] at hk₃; cases hk₃
          | sum cs0 hne0 =>
            have h1 := C.mapCircuit_kind_sum (supportMap (S := BoolSemiring) (S' := SY)) hk0
            have h2 := C₁.factorizedMul_kind_sum Y ωY h1
            by_cases hsubY : C₂.scope u ⊆ Y
            · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_sum_of_subset Y h2 hsubY
              rw [h3] at hk₃; cases hk₃
            · rw [C₂.aggCircuit_kind_sum_of_not_subset Y h2 hsubY] at hk₃; cases hk₃
          | prod l0 r0 =>
            have h1 := C.mapCircuit_kind_prod (supportMap (S := BoolSemiring) (S' := SY)) hk0
            have h2 := C₁.factorizedMul_kind_prod Y ωY h1
            by_cases hsubY : C₂.scope u ⊆ Y
            · obtain ⟨_, h3⟩ := C₂.aggCircuit_kind_prod_of_subset Y h2 hsubY
              rw [h3] at hk₃; cases hk₃
            · rw [C₂.aggCircuit_kind_prod_of_not_subset Y h2 hsubY] at hk₃; cases hk₃
              rw [C₁.factorizedMul_scope, C.mapCircuit_scope] at hsubY
              exact ⟨rfl, hsubY⟩
        obtain ⟨hku, hnsY⟩ := hku_and_ns
        have hlt := C₃.prod_lt u l r hk₃
        rw [C₄.eval_prod hk₄, C₃.eval_prod hk₃, ih l hlt.1, ih r hlt.2]
        by_cases hsub : C.scope u ⊆ X
        · have hlX : C.scope l ⊆ X := (C.scope_left_subset_prod hku).trans hsub
          have hrX : C.scope r ⊆ X := (C.scope_right_subset_prod hku).trans hsub
          simp only [hsub, hlX, hrX, ↓reduceIte]
          rcases h01_subX l hlX x with hl0 | hl1 <;> rcases h01_subX r hrX x with hr0 | hr1
          · rw [hl0, hr0, mul_zero, supportMap_zero, mul_zero]
          · rw [hl0, hr1, zero_mul, supportMap_zero, zero_mul]
          · rw [hl1, hr0, mul_zero, supportMap_zero, mul_zero]
          · by_cases h10 : (1 : SY) = 0
            · rw [hl1, hr1, h10, mul_zero, supportMap_zero, mul_zero]
            · rw [hl1, hr1, mul_one, supportMap_of_ne_zero h10, mul_one]
        · simp only [hsub, ↓reduceIte]
          rcases (isXFirst_iff C X Y).mp hxf u l r hku with hlX | hrX | ⟨hlY, hrY⟩
          · have hnrX : ¬(C.scope r ⊆ X) := fun hrX ↦ hsub (by
              rw [C.scope_prod hku]; exact Finset.union_subset hlX hrX)
            simp only [hlX, hnrX, ↓reduceIte]
            rcases h01_subX l hlX x with hl0 | hl1
            · rw [hl0, supportMap_zero, zero_mul, zero_mul, h0]
            · by_cases h10 : (1 : SY) = 0
              · rw [hl1, h10, supportMap_zero, zero_mul, zero_mul, h0]
              · rw [hl1, supportMap_of_ne_zero h10, one_mul, one_mul]
          · have hnlX : ¬(C.scope l ⊆ X) := fun hlX ↦ hsub (by
              rw [C.scope_prod hku]; exact Finset.union_subset hlX hrX)
            simp only [hrX, hnlX, ↓reduceIte]
            rcases h01_subX r hrX x with hr0 | hr1
            · rw [hr0, supportMap_zero, mul_zero, mul_zero, h0]
            · by_cases h10 : (1 : SY) = 0
              · rw [hr1, h10, supportMap_zero, mul_zero, mul_zero, h0]
              · rw [hr1, supportMap_of_ne_zero h10, mul_one, mul_one]
          · exfalso; apply hnsY; rw [C.scope_prod hku]; exact Finset.union_subset hlY hrY
  have hev₃_root : ∀ x, C₃.evalRoot x =
      ∑ wY : Assign Dom Y,
        supportMap (S := BoolSemiring) (S' := SY) (C.evalRoot (override x wY)) *
          ∏ j ∈ Y, ωY j (override x wY j) := fun x ↦ by
    have hagg₂ := C₂.tractable_aggregation hsm₂ hdec₂ (W := Y)
      (by rw [hv₂]; exact Finset.subset_union_right)
    rw [hagg₂.2.2.2.1, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [C₁.factorizedMul_evalRoot hsm₁ hdec₁ (by rw [hv₁]; exact Finset.subset_union_right),
        prodFn_eq, factorizedFn_eq_prod, evalRoot_eq, evalRoot_eq, C.mapCircuit_root, hev₁_node]
  by_cases hrootX : C.scope C.root ⊆ X
  · -- Degenerate case `Y = ∅`: root is `X`-only (`C₃.evalRoot x ∈ {0, 1}`), scale root by `τ 1`
    set C₄' := C₄.scaleRootCircuit (τ 1)
    have hsc4' : ∀ u, C₄'.scope (Sum.inl u) = C₄.scope u := fun u ↦ by
      induction u using C₄.induction_on with
      | h u ih =>
        cases hk : C₄.kind u with
        | input s fn dep =>
          have hk' : C₄'.kind (Sum.inl u) = .input s fn dep := by simp [C₄', scaleRootCircuit, hk]
          rw [C₄'.scope_input hk', C₄.scope_input hk]
        | prod l r =>
          have hk' : C₄'.kind (Sum.inl u) = .prod (Sum.inl l) (Sum.inl r) := by
            simp [C₄', scaleRootCircuit, hk]
          have hlt := C₄.prod_lt u l r hk
          rw [C₄'.scope_prod hk', C₄.scope_prod hk, ih l hlt.1, ih r hlt.2]
        | sum cs hne =>
          have hk' : C₄'.kind (Sum.inl u) = .sum (cs.map Sum.inl) (by simp [hne]) := by
            simp [C₄', scaleRootCircuit, hk]
          rw [C₄'.scope_sum hk', C₄.scope_sum hk]
          congr 1; rw [List.map_map]
          exact List.map_congr_left fun v hv ↦ ih v (C₄.sum_lt u cs hne v hk hv)
    have hev4' : ∀ u x, C₄'.eval (Sum.inl u) x = C₄.eval u x := fun u x ↦ by
      induction u using C₄.induction_on with
      | h u ih =>
        cases hk : C₄.kind u with
        | input s fn dep =>
          have hk' : C₄'.kind (Sum.inl u) = .input s fn dep := by simp [C₄', scaleRootCircuit, hk]
          rw [C₄'.eval_input hk', C₄.eval_input hk]
        | prod l r =>
          have hk' : C₄'.kind (Sum.inl u) = .prod (Sum.inl l) (Sum.inl r) := by
            simp [C₄', scaleRootCircuit, hk]
          have hlt := C₄.prod_lt u l r hk
          rw [C₄'.eval_prod hk', C₄.eval_prod hk, ih l hlt.1, ih r hlt.2]
        | sum cs hne =>
          have hk' : C₄'.kind (Sum.inl u) = .sum (cs.map Sum.inl) (by simp [hne]) := by
            simp [C₄', scaleRootCircuit, hk]
          rw [C₄'.eval_sum hk', C₄.eval_sum hk]
          congr 1; rw [List.map_map]
          exact List.map_congr_left fun v hv ↦ ih v (C₄.sum_lt u cs hne v hk hv)
    have hsm4' : C₄'.IsSmooth := by
      rw [isSmooth_iff]; intro u cs hne hk v hv w hw
      cases u with
      | inl u =>
        cases hku : C₄.kind u with
        | input _ _ _ => simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
        | prod _ _ => simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
        | sum cs0 hne0 =>
          simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
          obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
          obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          rw [hsc4', hsc4']; exact (isSmooth_iff C₄).mp hsm₄ u cs0 hne0 hku v0 hv0 w0 hw0
      | inr i => rcases i with ⟨i⟩; fin_cases i <;> cases hk
    have hdec4' : C₄'.IsDecomposable := by
      rw [isDecomposable_iff]; intro u l r hk
      cases u with
      | inl u =>
        cases hku : C₄.kind u with
        | input _ _ _ => simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
        | sum _ _ => simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
        | prod l0 r0 =>
          simp only [C₄', scaleRootCircuit, hku] at hk; cases hk
          rw [hsc4', hsc4']; exact (isDecomposable_iff C₄).mp hdec₄ u l0 r0 hku
      | inr i =>
        rcases i with ⟨i⟩; fin_cases i
        · cases hk
        · cases hk
          have h0s : C₄'.scope (Sum.inr ⟨⟨0, by omega⟩⟩) = ∅ := C₄'.scope_input rfl
          rw [h0s]; simp
    have hv4' : C₄'.vars = X := by
      rw [vars_eq]
      have hk1 : C₄'.kind C₄'.root = .prod (Sum.inr ⟨⟨0, by omega⟩⟩) (Sum.inl C₄.root) := rfl
      have h0s : C₄'.scope (Sum.inr ⟨⟨0, by omega⟩⟩) = ∅ := C₄'.scope_input rfl
      rw [C₄'.scope_prod hk1, h0s, Finset.empty_union, hsc4', ← vars_eq, hv₄]
    have hev4'_root : ∀ x, C₄'.evalRoot x = τ (C₃.evalRoot x) := fun x ↦ by
      rw [evalRoot_eq]
      have hk1 : C₄'.kind C₄'.root = .prod (Sum.inr ⟨⟨0, by omega⟩⟩) (Sum.inl C₄.root) := rfl
      rw [C₄'.eval_prod hk1, C₄'.eval_input (u := Sum.inr ⟨⟨0, by omega⟩⟩) rfl, hev4',
          hroot₄, hev₄]
      simp only [hrootX, ↓reduceIte]
      rw [evalRoot_eq, hroot₃]
      rcases h01_subX C.root hrootX x with hc0 | hc1
      · rw [hc0, supportMap_zero, mul_zero, h0]
      · by_cases h10 : (1 : SY) = 0
        · rw [hc1, h10, supportMap_zero, mul_zero, h0]
        · rw [hc1, supportMap_of_ne_zero h10, mul_one]
    have hed4' : C₄'.numEdges ≤ C.numEdges + 2 := by
      have h1 : C₄'.numEdges = C₄.numEdges + 2 := by
        rw [numEdges_eq, Fintype.sum_sum_type]
        have hright : ∑ i : ULift.{uN} (Fin 2), C₄'.outDegree (Sum.inr i) = 2 := by
          rw [Fintype.sum_equiv Equiv.ulift (fun i ↦ C₄'.outDegree (Sum.inr i))
              (fun j : Fin 2 ↦ C₄'.outDegree (Sum.inr ⟨j⟩)) (fun _ ↦ rfl), Fin.sum_univ_two]
          have hr0 : C₄'.outDegree (Sum.inr ⟨0⟩) = 0 := C₄'.outDegree_input rfl
          have hr1 : C₄'.outDegree (Sum.inr ⟨1⟩) = 2 := C₄'.outDegree_prod rfl
          rw [hr0, hr1]
        have hleft : ∑ u : N, C₄'.outDegree (Sum.inl u) = C₄.numEdges := by
          rw [numEdges_eq]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          cases hku : C₄.kind u with
          | input s fn dep =>
            have hk' : C₄'.kind (Sum.inl u) = .input s fn dep := by
              simp [C₄', scaleRootCircuit, hku]
            rw [C₄'.outDegree_input hk', C₄.outDegree_input hku]
          | prod l r =>
            have hk' : C₄'.kind (Sum.inl u) = .prod (Sum.inl l) (Sum.inl r) := by
              simp [C₄', scaleRootCircuit, hku]
            rw [C₄'.outDegree_prod hk', C₄.outDegree_prod hku]
          | sum cs hne =>
            have hk' : C₄'.kind (Sum.inl u) = .sum (cs.map Sum.inl) (by simp [hne]) := by
              simp [C₄', scaleRootCircuit, hku]
            rw [C₄'.outDegree_sum hk', C₄.outDegree_sum hku, List.length_map]
        rw [hleft, hright]
      have h2 : C₄.numEdges ≤ C.numEdges := by
        rw [mapCircuitXFirst_numEdges]
        exact (C₂.aggCircuit_numEdges_le Y).trans
          (by rw [C₁.factorizedMul_numEdges, C.mapCircuit_numEdges])
      omega
    set C₅ := C₄'.factorizedMul X ωX
    set C₆ := C₅.aggCircuit X
    have hsm₅ := C₄'.factorizedMul_isSmooth hsm4' X ωX
    have hdec₅ := C₄'.factorizedMul_isDecomposable hdec4' X ωX
    have hv₅ : C₅.vars = X := by rw [C₄'.factorizedMul_vars, hv4']
    have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (by rw [hv₅])
    refine ⟨N ⊕ ULift.{uN} (Fin 2), inferInstance, C₆, hagg₆.1, hagg₆.2.1,
      by rw [hagg₆.2.2.1, hv₅, Finset.sdiff_self], ?_, ?_, ?_⟩
    · intro x₀
      rw [hagg₆.2.2.2.1 x₀, aggFn_eq_sum, twoAMCValue_eq_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [C₄'.factorizedMul_evalRoot hsm4' hdec4' (by rw [hv4']), prodFn_eq,
          factorizedFn_eq_prod, hev4'_root, hev₃_root]
    · calc C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
        _ = C₄'.numEdges := C₄'.factorizedMul_numEdges X ωX
        _ ≤ C.numEdges + 2 := hed4'
    · rw [hagg₆.2.2.2.2.2, C₄'.factorizedMul_numNodes, numNodes_eq, numNodes_eq, Fintype.card_sum,
          Fintype.card_ulift, Fintype.card_fin]
  · -- Main case `¬(C.scope C.root ⊆ X)`: root already evaluates to `τ (C₃.evalRoot x)` directly!
    set C₅ := C₄.factorizedMul X ωX
    set C₆ := C₅.aggCircuit X
    have hsm₅ := C₄.factorizedMul_isSmooth hsm₄ X ωX
    have hdec₅ := C₄.factorizedMul_isDecomposable hdec₄ X ωX
    have hv₅ : C₅.vars = X := by rw [C₄.factorizedMul_vars, hv₄]
    have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (by rw [hv₅])
    refine ⟨N, inferInstance, C₆, hagg₆.1, hagg₆.2.1,
      by rw [hagg₆.2.2.1, hv₅, Finset.sdiff_self], ?_, ?_, ?_⟩
    · intro x₀
      rw [hagg₆.2.2.2.1 x₀, aggFn_eq_sum, twoAMCValue_eq_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [C₄.factorizedMul_evalRoot hsm₄ hdec₄ (by rw [hv₄]), prodFn_eq, factorizedFn_eq_prod,
          evalRoot_eq, hroot₄, hev₄]
      simp only [hrootX, ↓reduceIte]
      rw [← hroot₃, ← evalRoot_eq, hev₃_root]
    · calc C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
        _ = C₄.numEdges := C₄.factorizedMul_numEdges X ωX
        _ = C₃.numEdges := mapCircuitXFirst_numEdges C C₃ X τ
        _ ≤ C₂.numEdges := C₂.aggCircuit_numEdges_le Y
        _ = C₁.numEdges := C₁.factorizedMul_numEdges Y ωY
        _ = C.numEdges := C.mapCircuit_numEdges _
        _ ≤ C.numEdges + 2 := Nat.le_add_right _ 2
    · rw [hagg₆.2.2.2.2.2, C₄.factorizedMul_numNodes, numNodes_eq, numNodes_eq]
      exact Nat.le_add_right _ 2

end AlgCircuit

end Papers.arxiv_2412_05481
