module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19012.Semantics

import Mathlib.Tactic.Linarith

/-!
# Termination and Reversibility of `For_est` (`arXiv:2402.19012`, Section 3)

This module formalizes Section 3 of Matteo Palazzo and Luca Roversi (`arXiv:2402.19012`):

- **Fact 1 (`fact:read-only-preservation`)**: `read_only_preservation` proves that every
  non-failing evaluation of `P` preserves all variables outside `P.wdom`, together with
  `literal_fact1_counterexample` documenting the double-negation typo `x ∉ (V \ WDom(P))` in
  `main.tex:1051`.
- **Theorem 1 (`theorem:termination`)**: `forest_termination` proves that every well-formed term
  `P` (`P.IsWF`) terminates from every initial state `σ` (either succeeding in some `τ` or
  failing in `none`), together with `literal_termination_counterexample` showing that literal
  Definition 2 (`IsLiteralWF`, omitting `i ∉ e_u.dom ∪ e_v.dom`) admits a diverging term.
- **Theorem 2 (`theorem:forestReversibility`)**: `forest_reversibility` proves that for every
  well-formed term `P` (`P.IsWF`), `EvalF σ P (some τ) ↔ EvalF τ P.inv (some σ)`, together with
  `literal_reversibility_counterexample` showing that literal Definition 2 admits a
  non-reversible term.
-/

namespace Papers.arxiv_2402_19012

public section

universe u

variable {V : Type u}

/-! ## Fact 1: Read-Only Variable Preservation -/

private theorem read_only_preservation_aux [DecidableEq V] :
    ∀ n : ℕ, ∀ {P : ForestTerm V}, P.size ≤ n → ∀ {σ τ : State V},
      EvalF σ P (some τ) → ∀ x, x ∉ P.wdom → τ x = σ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro P hsz σ τ h x hx
      cases P with
      | skip =>
          have hEq := evalF_skip_inv h
          cases hEq
          rfl
      | inc y e =>
          have hEq := evalF_inc_inv h
          cases hEq
          have hne : x ≠ y := by
            simp only [ForestTerm.wdom_inc, Finset.mem_singleton] at hx
            exact hx
          simp [Function.update, hne]
      | dec y e =>
          have hEq := evalF_dec_inv h
          cases hEq
          have hne : x ≠ y := by
            simp only [ForestTerm.wdom_dec, Finset.mem_singleton] at hx
            exact hx
          simp [Function.update, hne]
      | seq P₁ P₂ =>
          rcases evalF_seq_some_inv h with ⟨μ, h₁, h₂⟩
          simp only [ForestTerm.size_seq] at hsz
          simp only [ForestTerm.wdom_seq, Finset.mem_union, not_or] at hx
          have hμ : μ x = σ x := ih P₁.size (by omega) le_rfl h₁ x hx.1
          have hτ : τ x = μ x := ih P₂.size (by omega) le_rfl h₂ x hx.2
          exact hτ.trans hμ
      | ite b P₁ P₂ =>
          simp only [ForestTerm.size_ite] at hsz
          simp only [ForestTerm.wdom_ite, Finset.mem_union, not_or] at hx
          rcases evalF_ite_inv h with ⟨_, h₁⟩ | ⟨_, h₂⟩
          · exact ih P₁.size (by omega) le_rfl h₁ x hx.1
          · exact ih P₂.size (by omega) le_rfl h₂ x hx.2
      | fromTo i e_u e_in e_v e_out Q =>
          simp only [ForestTerm.size_fromTo] at hsz
          simp only [ForestTerm.wdom_fromTo, Finset.mem_union, Finset.mem_singleton, not_or] at hx
          rcases evalF_fromTo_some_inv h with ⟨_, _, _, _, hloop⟩ | ⟨_, _, _, _, hloop⟩
          · refine evalFExt_forwardLoop_some_rec
              (motive := fun s t => t x = s x)
              (fun _ _ => rfl)
              (fun s μ t _ _ hQ _ _ hrec => ?_)
              hloop
            have hμ : μ x = s x := ih Q.size (by omega) le_rfl hQ x hx.1
            have hupd : Function.update μ i (μ i + 1) x = μ x := by
              simp [Function.update, hx.2]
            exact hrec.trans (hupd.trans hμ)
          · refine evalFExt_backwardLoop_some_rec
              (motive := fun s t => t x = s x)
              (fun _ _ => rfl)
              (fun s μ t _ _ hQ _ _ hrec => ?_)
              hloop
            have hxinv : x ∉ Q.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hx.1
            have hszinv : Q.inv.size < n := by
              rw [ForestTerm.size_inv]
              omega
            have hμ : μ x = Function.update s i (s i - 1) x :=
              ih Q.inv.size hszinv le_rfl hQ x hxinv
            have hupd : Function.update s i (s i - 1) x = s x := by
              simp [Function.update, hx.2]
            exact hrec.trans (hμ.trans hupd)

/-- **Fact 1 (`fact:read-only-preservation`, `main.tex:1048-1053`)**: every non-failing evaluation
of `P ∈ ℱ` preserves all read-only variables `x ∉ P.wdom`. -/
theorem read_only_preservation [DecidableEq V] {P : ForestTerm V} {σ τ : State V}
    (h : EvalF σ P (some τ)) {x : V} (hx : x ∉ P.wdom) : τ x = σ x :=
  read_only_preservation_aux P.size le_rfl h x hx

/-- Helper: if `e.dom` is disjoint from `P.wdom`, then `evalA` is preserved by `P`. -/
theorem evalA_preserved [DecidableEq V] {P : ForestTerm V} {σ τ : State V}
    (h : EvalF σ P (some τ)) {e : AExpr V} (hdisj : Disjoint e.dom P.wdom) :
    evalA τ e = evalA σ e := by
  refine evalA_congr (fun x hx => read_only_preservation h ?_)
  exact Finset.disjoint_left.mp hdisj hx

/-- Helper: if `b.dom` is disjoint from `P.wdom`, then `evalB` is preserved by `P`. -/
theorem evalB_preserved [DecidableEq V] {P : ForestTerm V} {σ τ : State V}
    (h : EvalF σ P (some τ)) {b : BExpr V} (hdisj : Disjoint b.dom P.wdom) :
    evalB τ b = evalB σ b := by
  refine evalB_congr (fun x hx => read_only_preservation h ?_)
  exact Finset.disjoint_left.mp hdisj hx

/-- Helper: updating variable `i ∉ e.dom` preserves `evalA`. -/
theorem evalA_update_of_notMem [DecidableEq V] (σ : State V) {i : V} {e : AExpr V}
    (hi : i ∉ e.dom) (v : ℤ) : evalA (Function.update σ i v) e = evalA σ e := by
  refine evalA_congr (fun x hx => ?_)
  have hne : x ≠ i := fun hEq => hi (hEq ▸ hx)
  simp [Function.update, hne]

/-- Counterexample to the literal formula of Fact 1 (`main.tex:1051`), which wrote
`∀ x ∉ (V \ WDom(P)), τ x = σ x` (equivalently `∀ x ∈ P.wdom, τ x = σ x`) instead of
`∀ x ∈ V \ WDom(P), τ x = σ x`. -/
theorem literal_fact1_counterexample :
    ¬ (∀ (P : ForestTerm ℕ), P.IsWF → ∀ (σ τ : State ℕ),
        EvalF σ P (some τ) → ∀ x ∈ P.wdom, τ x = σ x) := by
  intro h
  let P : ForestTerm ℕ := .inc 0 (.const 1)
  have hWF : P.IsWF := .inc (by simp)
  let σ : State ℕ := fun _ => 0
  let τ : State ℕ := Function.update σ 0 (σ 0 + evalA σ (.const 1))
  have heval : EvalF σ P (some τ) := evalF_inc σ 0 (.const 1)
  have h0 : τ 0 = σ 0 := h P hWF σ τ heval 0 (by simp [P])
  simp [τ, σ] at h0

/-! ## Theorem 1: Termination -/

private theorem forwardLoop_terminates [DecidableEq V]
    {i : V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (htermP : ∀ s : State V, (∃ t, EvalF s P (some t)) ∨ EvalF s P none)
    (hiP : i ∉ P.wdom)
    (hvP : Disjoint e_v.dom P.wdom)
    (hiv : i ∉ e_v.dom) :
    ∀ n : ℕ, ∀ σ : State V,
      σ i ≤ evalA σ e_v → (evalA σ e_v - σ i).toNat ≤ n →
      (∃ τ : State V, EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) (some τ)) ∨
        EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) none := by
  intro n
  induction n with
  | zero =>
      intro σ hle hdist
      have hEq : σ i = evalA σ e_v := by omega
      exact Or.inl ⟨σ, evalFExt_forwardLoop_base (Or.inl hEq)⟩
  | succ n ih =>
      intro σ hle hdist
      by_cases hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1
      · exact Or.inl ⟨σ, evalFExt_forwardLoop_base hexit⟩
      · push Not at hexit
        have hneq : σ i ≠ evalA σ e_v := hexit.1
        have hout : evalB σ e_out = 0 := by
          rcases evalB_zero_or_one σ e_out with h0 | h1
          · exact h0
          · exact absurd h1 hexit.2
        rcases htermP σ with ⟨μ, hP⟩ | hPnone
        · have hμi : μ i = σ i := read_only_preservation hP hiP
          have hμv : evalA μ e_v = evalA σ e_v := evalA_preserved hP hvP
          let μ' : State V := Function.update μ i (μ i + 1)
          rcases evalB_zero_or_one μ' e_in with hin0 | hin1
          · have hμ'v : evalA μ' e_v = evalA σ e_v := by
              simpa only [hμv] using evalA_update_of_notMem μ hiv (μ i + 1)
            have hμ'i : μ' i = σ i + 1 := by simp [μ', hμi]
            have hle' : μ' i ≤ evalA μ' e_v := by omega
            have hdist' : (evalA μ' e_v - μ' i).toNat ≤ n := by omega
            rcases ih μ' hle' hdist' with ⟨τ, hrest⟩ | hrestnone
            · exact Or.inl ⟨τ, evalFExt_forwardLoop_step hneq hout hP hin0 hrest⟩
            · exact Or.inr (evalFExt_forwardLoop_step hneq hout hP hin0 hrestnone)
          · exact Or.inr (evalFExt_forwardLoop_fail_assert hneq hout hP hin1)
        · exact Or.inr (evalFExt_forwardLoop_fail_body hneq hout hPnone)

private theorem backwardLoop_terminates [DecidableEq V]
    {i : V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (htermPinv : ∀ s : State V, (∃ t, EvalF s P.inv (some t)) ∨ EvalF s P.inv none)
    (hiP : i ∉ P.wdom)
    (hvP : Disjoint e_v.dom P.wdom)
    (hiv : i ∉ e_v.dom) :
    ∀ n : ℕ, ∀ σ : State V,
      evalA σ e_v ≤ σ i → (σ i - evalA σ e_v).toNat ≤ n →
      (∃ τ : State V, EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) (some τ)) ∨
        EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) none := by
  intro n
  induction n with
  | zero =>
      intro σ hle hdist
      have hEq : σ i = evalA σ e_v := by omega
      exact Or.inl ⟨σ, evalFExt_backwardLoop_base (Or.inl hEq)⟩
  | succ n ih =>
      intro σ hle hdist
      by_cases hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1
      · exact Or.inl ⟨σ, evalFExt_backwardLoop_base hexit⟩
      · push Not at hexit
        have hneq : σ i ≠ evalA σ e_v := hexit.1
        have hout : evalB σ e_out = 0 := by
          rcases evalB_zero_or_one σ e_out with h0 | h1
          · exact h0
          · exact absurd h1 hexit.2
        let σ' : State V := Function.update σ i (σ i - 1)
        rcases htermPinv σ' with ⟨μ, hPinv⟩ | hPnone
        · have hiPinv : i ∉ P.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hiP
          have hvPinv : Disjoint e_v.dom P.inv.wdom := by
            simpa only [ForestTerm.wdom_inv] using hvP
          have hμi : μ i = σ i - 1 := by
            have := read_only_preservation hPinv hiPinv
            simpa [σ'] using this
          have hσ'v : evalA σ' e_v = evalA σ e_v := evalA_update_of_notMem σ hiv (σ i - 1)
          have hμv : evalA μ e_v = evalA σ e_v := (evalA_preserved hPinv hvPinv).trans hσ'v
          rcases evalB_zero_or_one μ e_in with hin0 | hin1
          · have hle' : evalA μ e_v ≤ μ i := by omega
            have hdist' : (μ i - evalA μ e_v).toNat ≤ n := by omega
            rcases ih μ hle' hdist' with ⟨τ, hrest⟩ | hrestnone
            · exact Or.inl ⟨τ, evalFExt_backwardLoop_step hneq hout hPinv hin0 hrest⟩
            · exact Or.inr (evalFExt_backwardLoop_step hneq hout hPinv hin0 hrestnone)
          · exact Or.inr (evalFExt_backwardLoop_fail_assert hneq hout hPinv hin1)
        · exact Or.inr (evalFExt_backwardLoop_fail_body hneq hout hPnone)

private theorem forest_termination_aux [DecidableEq V] :
    ∀ n : ℕ, ∀ {P : ForestTerm V}, P.size ≤ n → P.IsWF → ∀ σ : State V,
      (∃ τ : State V, EvalF σ P (some τ)) ∨ EvalF σ P none := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro P hsz hWF σ
      cases hWF with
      | skip => exact Or.inl ⟨σ, evalF_skip σ⟩
      | inc _ => exact Or.inl ⟨_, evalF_inc σ _ _⟩
      | dec _ => exact Or.inl ⟨_, evalF_dec σ _ _⟩
      | seq hP₁ hP₂ =>
          simp only [ForestTerm.size_seq] at hsz
          rcases ih _ (by omega) le_rfl hP₁ σ with ⟨μ, h₁⟩ | h₁none
          · rcases ih _ (by omega) le_rfl hP₂ μ with ⟨τ, h₂⟩ | h₂none
            · exact Or.inl ⟨τ, evalF_seq_some h₁ h₂⟩
            · exact Or.inr (evalF_seq_some h₁ h₂none)
          · exact Or.inr (evalF_seq_none h₁none)
      | ite hP₁ hP₂ _ =>
          simp only [ForestTerm.size_ite] at hsz
          rcases evalB_zero_or_one σ _ with hb0 | hb1
          · rcases ih _ (by omega) le_rfl hP₂ σ with ⟨τ, h₂⟩ | h₂none
            · exact Or.inl ⟨τ, evalF_ite_false hb0 h₂⟩
            · exact Or.inr (evalF_ite_false hb0 h₂none)
          · rcases ih _ (by omega) le_rfl hP₁ σ with ⟨τ, h₁⟩ | h₁none
            · exact Or.inl ⟨τ, evalF_ite_true hb1 h₁⟩
            · exact Or.inr (evalF_ite_true hb1 h₁none)
      | @fromTo i e_u e_in e_v e_out Q hQ hdisj hiu hiv =>
          simp only [ForestTerm.size_fromTo] at hsz
          have hiQ : i ∉ Q.wdom :=
            Finset.disjoint_left.mp hdisj (by simp)
          have hvQ : Disjoint e_v.dom Q.wdom := by
            rw [Finset.disjoint_left] at hdisj ⊢
            intro x hx
            exact hdisj (by simp [hx])
          by_cases huv : evalA σ e_u ≤ evalA σ e_v
          · by_cases hbounds : evalA σ e_u ≤ σ i ∧ σ i ≤ evalA σ e_v
            · by_cases hentry : σ i = evalA σ e_u ∨ evalB σ e_in = 1
              · have htermQ : ∀ s, (∃ t, EvalF s Q (some t)) ∨ EvalF s Q none :=
                  fun s => ih Q.size (by omega) le_rfl hQ s
                rcases forwardLoop_terminates htermQ hiQ hvQ hiv
                    (evalA σ e_v - σ i).toNat σ hbounds.2 le_rfl with ⟨τ, hloop⟩ | hfail
                · exact Or.inl ⟨τ, evalF_fromTo_fwd huv hbounds.1 hbounds.2 hentry hloop⟩
                · exact Or.inr (evalF_fromTo_fwd huv hbounds.1 hbounds.2 hentry hfail)
              · push Not at hentry
                have hin0 : evalB σ e_in = 0 := by
                  rcases evalB_zero_or_one σ e_in with h0 | h1
                  · exact h0
                  · exact absurd h1 hentry.2
                exact Or.inr (evalF_fromTo_fwd_fail_entry huv hbounds.1 hbounds.2 hentry.1 hin0)
            · exact Or.inr (evalF_fromTo_fwd_fail_bounds huv hbounds)
          · have hvu : evalA σ e_v < evalA σ e_u := by omega
            by_cases hbounds : evalA σ e_v ≤ σ i ∧ σ i ≤ evalA σ e_u
            · by_cases hentry : σ i = evalA σ e_u ∨ evalB σ e_in = 1
              · have htermQinv : ∀ s, (∃ t, EvalF s Q.inv (some t)) ∨ EvalF s Q.inv none :=
                  fun s => ih Q.inv.size (by rw [ForestTerm.size_inv]; omega) le_rfl hQ.inv s
                rcases backwardLoop_terminates htermQinv hiQ hvQ hiv
                    (σ i - evalA σ e_v).toNat σ hbounds.1 le_rfl with ⟨τ, hloop⟩ | hfail
                · exact Or.inl ⟨τ, evalF_fromTo_bwd hvu hbounds.1 hbounds.2 hentry hloop⟩
                · exact Or.inr (evalF_fromTo_bwd hvu hbounds.1 hbounds.2 hentry hfail)
              · push Not at hentry
                have hin0 : evalB σ e_in = 0 := by
                  rcases evalB_zero_or_one σ e_in with h0 | h1
                  · exact h0
                  · exact absurd h1 hentry.2
                exact Or.inr (evalF_fromTo_bwd_fail_entry hvu hbounds.1 hbounds.2 hentry.1 hin0)
            · exact Or.inr (evalF_fromTo_bwd_fail_bounds hvu hbounds)

/-- **Theorem 1 (`theorem:termination`, `main.tex:1055-1058`)**: every well-formed `For_est` term
`P` (`P.IsWF`) terminates from every initial state `σ`, either yielding a state `τ` or failing
with `none` ($\bot$). -/
theorem forest_termination [DecidableEq V] {P : ForestTerm V} (hP : P.IsWF) (σ : State V) :
    (∃ τ : State V, EvalF σ P (some τ)) ∨ EvalF σ P none :=
  forest_termination_aux P.size le_rfl hP σ

/-- Counterexample to Theorem 1 under literal Definition 2 (`IsLiteralWF`, omitting
`i ∉ e_u.dom ∪ e_v.dom`): the term `from (i = 0 or 0) to (i = i + 1 or 0) { skip }` satisfies
literal Definition 2, yet neither succeeds nor fails from the all-zero state. -/
theorem literal_termination_counterexample :
    ∃ (P : ForestTerm ℕ) (σ : State ℕ),
      P.IsLiteralWF ∧ ¬ ((∃ τ : State ℕ, EvalF σ P (some τ)) ∨ EvalF σ P none) := by
  let P : ForestTerm ℕ :=
    .fromTo 0 (.const 0) .false (.add (.var 0) (.const 1)) .false .skip
  let σ : State ℕ := fun _ => 0
  refine ⟨P, σ, .fromTo .skip (by simp), ?_⟩
  have hne : ∀ s : State ℕ, s 0 ≠ evalA s (.add (.var 0) (.const 1)) := by
    intro s
    simp only [evalA_add, evalA_var, evalA_const]
    omega
  intro hterm
  rcases hterm with ⟨τ, h⟩ | h
  · have hloop := evalF_fromTo_fwd_inv (by simp [σ]) (by simp [σ]) (by simp [σ])
      (Or.inl (by simp [σ])) h
    exact evalFExt_forwardLoop_skip_false_never hne hloop
  · have hloop := evalF_fromTo_fwd_inv (by simp [σ]) (by simp [σ]) (by simp [σ])
      (Or.inl (by simp [σ])) h
    exact evalFExt_forwardLoop_skip_false_never hne hloop

/-! ## Theorem 2: Reversibility -/

private theorem forwardLoop_reverse_to_backward [DecidableEq V]
    {i : V} {e_u : AExpr V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V}
    {P : ForestTerm V} {u v : ℤ}
    (hrevP : ∀ a b : State V, EvalF a P (some b) → EvalF b P.inv (some a))
    (hiP : i ∉ P.wdom)
    (huP : Disjoint e_u.dom P.wdom)
    (hvP : Disjoint e_v.dom P.wdom)
    (hiu : i ∉ e_u.dom) (hiv : i ∉ e_v.dom)
    {σ τ : State V}
    (hloop : EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) (some τ))
    (hu : evalA σ e_u = u) (hv : evalA σ e_v = v)
    (hlo : u ≤ σ i) (hhi : σ i ≤ v) :
    (∀ ω, EvalFExt (some σ) (backwardLoopTerm i e_out e_u e_in P) (some ω) →
      EvalFExt (some τ) (backwardLoopTerm i e_out e_u e_in P) (some ω)) ∧
    evalA τ e_u = u ∧ evalA τ e_v = v ∧ u ≤ τ i ∧ τ i ≤ v ∧
    (τ i = v ∨ evalB τ e_out = 1) := by
  refine evalFExt_forwardLoop_some_rec
    (motive := fun s t =>
      evalA s e_u = u → evalA s e_v = v → u ≤ s i → s i ≤ v →
      (∀ ω, EvalFExt (some s) (backwardLoopTerm i e_out e_u e_in P) (some ω) →
        EvalFExt (some t) (backwardLoopTerm i e_out e_u e_in P) (some ω)) ∧
      evalA t e_u = u ∧ evalA t e_v = v ∧ u ≤ t i ∧ t i ≤ v ∧
      (t i = v ∨ evalB t e_out = 1))
    (fun s hexit hsu hsv hslo hshi => by
      refine ⟨fun _ h => h, hsu, hsv, hslo, hshi, ?_⟩
      simpa only [hsv] using hexit)
    (fun s μ t hneq hout hP hin _ hrec hsu hsv hslo hshi => by
      have hμi : μ i = s i := read_only_preservation hP hiP
      have hμu : evalA μ e_u = u := (evalA_preserved hP huP).trans hsu
      have hμv : evalA μ e_v = v := (evalA_preserved hP hvP).trans hsv
      let μ' : State V := Function.update μ i (μ i + 1)
      have hμ'u : evalA μ' e_u = u := (evalA_update_of_notMem μ hiu (μ i + 1)).trans hμu
      have hμ'v : evalA μ' e_v = v := (evalA_update_of_notMem μ hiv (μ i + 1)).trans hμv
      have hμ'i : μ' i = s i + 1 := by simp [μ', hμi]
      have hμ'lo : u ≤ μ' i := by omega
      have hμ'hi : μ' i ≤ v := by omega
      rcases hrec hμ'u hμ'v hμ'lo hμ'hi with ⟨hcont, htu, htv, htlo, hthi, htexit⟩
      refine ⟨fun ω hω => hcont ω ?_, htu, htv, htlo, hthi, htexit⟩
      have hne_u : μ' i ≠ evalA μ' e_u := by omega
      have hdec_eq : Function.update μ' i (μ' i - 1) = μ := by
        ext y
        by_cases hy : y = i
        · subst hy
          simp [μ']
        · simp [μ', Function.update, hy]
      have hPinv : EvalF (Function.update μ' i (μ' i - 1)) P.inv (some s) := by
        rw [hdec_eq]
        exact hrevP s μ hP
      exact evalFExt_backwardLoop_step hne_u hin hPinv hout hω)
    hloop hu hv hlo hhi

private theorem backwardLoop_reverse_to_forward [DecidableEq V]
    {i : V} {e_u : AExpr V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V}
    {P : ForestTerm V} {u v : ℤ}
    (hrevPinv : ∀ a b : State V, EvalF a P.inv (some b) → EvalF b P (some a))
    (hiP : i ∉ P.wdom)
    (huP : Disjoint e_u.dom P.wdom)
    (hvP : Disjoint e_v.dom P.wdom)
    (hiu : i ∉ e_u.dom) (hiv : i ∉ e_v.dom)
    {σ τ : State V}
    (hloop : EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) (some τ))
    (hu : evalA σ e_u = u) (hv : evalA σ e_v = v)
    (hlo : v ≤ σ i) (hhi : σ i ≤ u) :
    (∀ ω, EvalFExt (some σ) (forwardLoopTerm i e_out e_u e_in P) (some ω) →
      EvalFExt (some τ) (forwardLoopTerm i e_out e_u e_in P) (some ω)) ∧
    evalA τ e_u = u ∧ evalA τ e_v = v ∧ v ≤ τ i ∧ τ i ≤ u ∧
    (τ i = v ∨ evalB τ e_out = 1) := by
  have hiPinv : i ∉ P.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hiP
  have huPinv : Disjoint e_u.dom P.inv.wdom := by simpa only [ForestTerm.wdom_inv] using huP
  have hvPinv : Disjoint e_v.dom P.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hvP
  refine evalFExt_backwardLoop_some_rec
    (motive := fun s t =>
      evalA s e_u = u → evalA s e_v = v → v ≤ s i → s i ≤ u →
      (∀ ω, EvalFExt (some s) (forwardLoopTerm i e_out e_u e_in P) (some ω) →
        EvalFExt (some t) (forwardLoopTerm i e_out e_u e_in P) (some ω)) ∧
      evalA t e_u = u ∧ evalA t e_v = v ∧ v ≤ t i ∧ t i ≤ u ∧
      (t i = v ∨ evalB t e_out = 1))
    (fun s hexit hsu hsv hslo hshi => by
      refine ⟨fun _ h => h, hsu, hsv, hslo, hshi, ?_⟩
      simpa only [hsv] using hexit)
    (fun s μ t hneq hout hPinv hin _ hrec hsu hsv hslo hshi => by
      let s' : State V := Function.update s i (s i - 1)
      have hs'u : evalA s' e_u = u := (evalA_update_of_notMem s hiu (s i - 1)).trans hsu
      have hs'v : evalA s' e_v = v := (evalA_update_of_notMem s hiv (s i - 1)).trans hsv
      have hμi : μ i = s i - 1 := by
        have := read_only_preservation hPinv hiPinv
        simpa [s'] using this
      have hμu : evalA μ e_u = u := (evalA_preserved hPinv huPinv).trans hs'u
      have hμv : evalA μ e_v = v := (evalA_preserved hPinv hvPinv).trans hs'v
      have hμlo : v ≤ μ i := by omega
      have hμhi : μ i ≤ u := by omega
      rcases hrec hμu hμv hμlo hμhi with ⟨hcont, htu, htv, htlo, hthi, htexit⟩
      refine ⟨fun ω hω => hcont ω ?_, htu, htv, htlo, hthi, htexit⟩
      have hne_u : μ i ≠ evalA μ e_u := by omega
      have hP : EvalF μ P (some s') := hrevPinv s' μ hPinv
      have hinc_eq : Function.update s' i (s' i + 1) = s := by
        ext y
        by_cases hy : y = i
        · subst hy
          simp [s']
        · simp [s', Function.update, hy]
      have hout' : evalB (Function.update s' i (s' i + 1)) e_out = 0 := by
        rwa [hinc_eq]
      have hω' : EvalFExt (some (Function.update s' i (s' i + 1)))
          (forwardLoopTerm i e_out e_u e_in P) (some ω) := by
        rwa [hinc_eq]
      exact evalFExt_forwardLoop_step hne_u hin hP hout' hω')
    hloop hu hv hlo hhi

private theorem forest_reversibility_mp_aux [DecidableEq V] :
    ∀ n : ℕ, ∀ {P : ForestTerm V}, P.size ≤ n → P.IsWF → ∀ {σ τ : State V},
      EvalF σ P (some τ) → EvalF τ P.inv (some σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro P hsz hWF σ τ h
      cases hWF with
      | skip =>
          have hEq := evalF_skip_inv h
          cases hEq
          rw [ForestTerm.inv_skip]
          exact evalF_skip σ
      | @inc x e hx =>
          have hEq := evalF_inc_inv h
          cases hEq
          have he : evalA (Function.update σ x (σ x + evalA σ e)) e = evalA σ e :=
            evalA_update_of_notMem σ hx (σ x + evalA σ e)
          have hrest :
              Function.update (Function.update σ x (σ x + evalA σ e)) x
                (Function.update σ x (σ x + evalA σ e) x -
                  evalA (Function.update σ x (σ x + evalA σ e)) e) = σ := by
            ext y
            by_cases hy : y = x
            · subst hy
              simp [he]
            · simp [Function.update, hy]
          rw [ForestTerm.inv_inc]
          have hdec := evalF_dec (Function.update σ x (σ x + evalA σ e)) x e
          rwa [hrest] at hdec
      | @dec x e hx =>
          have hEq := evalF_dec_inv h
          cases hEq
          have he : evalA (Function.update σ x (σ x - evalA σ e)) e = evalA σ e :=
            evalA_update_of_notMem σ hx (σ x - evalA σ e)
          have hrest :
              Function.update (Function.update σ x (σ x - evalA σ e)) x
                (Function.update σ x (σ x - evalA σ e) x +
                  evalA (Function.update σ x (σ x - evalA σ e)) e) = σ := by
            ext y
            by_cases hy : y = x
            · subst hy
              simp [he]
            · simp [Function.update, hy]
          rw [ForestTerm.inv_dec]
          have hinc := evalF_inc (Function.update σ x (σ x - evalA σ e)) x e
          rwa [hrest] at hinc
      | @seq P₁ P₂ hP₁ hP₂ =>
          simp only [ForestTerm.size_seq] at hsz
          rcases evalF_seq_some_inv h with ⟨μ, h₁, h₂⟩
          have h₁' := ih P₁.size (by omega) le_rfl hP₁ h₁
          have h₂' := ih P₂.size (by omega) le_rfl hP₂ h₂
          rw [ForestTerm.inv_seq]
          exact evalF_seq_some h₂' h₁'
      | @ite b P₁ P₂ hP₁ hP₂ hdisj =>
          simp only [ForestTerm.size_ite] at hsz
          have hdisj₁ : Disjoint b.dom P₁.wdom := by
            rw [Finset.disjoint_left] at hdisj ⊢
            intro x hx
            exact fun hmem => hdisj hx (Finset.mem_union_left _ hmem)
          have hdisj₂ : Disjoint b.dom P₂.wdom := by
            rw [Finset.disjoint_left] at hdisj ⊢
            intro x hx
            exact fun hmem => hdisj hx (Finset.mem_union_right _ hmem)
          rw [ForestTerm.inv_ite]
          rcases evalF_ite_inv h with ⟨hb, h₁⟩ | ⟨hb, h₂⟩
          · have hbτ : evalB τ b = 1 := (evalB_preserved h₁ hdisj₁).trans hb
            exact evalF_ite_true hbτ (ih P₁.size (by omega) le_rfl hP₁ h₁)
          · have hbτ : evalB τ b = 0 := (evalB_preserved h₂ hdisj₂).trans hb
            exact evalF_ite_false hbτ (ih P₂.size (by omega) le_rfl hP₂ h₂)
      | @fromTo i e_u e_in e_v e_out Q hQ hdisj hiu hiv =>
          simp only [ForestTerm.size_fromTo] at hsz
          have hiQ : i ∉ Q.wdom := Finset.disjoint_left.mp hdisj (by simp)
          have huQ : Disjoint e_u.dom Q.wdom := by
            rw [Finset.disjoint_left] at hdisj ⊢
            intro x hx
            exact hdisj (by simp [hx])
          have hvQ : Disjoint e_v.dom Q.wdom := by
            rw [Finset.disjoint_left] at hdisj ⊢
            intro x hx
            exact hdisj (by simp [hx])
          rw [ForestTerm.inv_fromTo]
          rcases evalF_fromTo_some_inv h with
            ⟨huv, hlo, hhi, hin, hloop⟩ | ⟨hvu, hlo, hhi, hin, hloop⟩
          · by_cases heq : evalA σ e_u = evalA σ e_v
            · have hσi : σ i = evalA σ e_v := by omega
              have hbase : EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out Q) (some σ) :=
                evalFExt_forwardLoop_base (Or.inl hσi)
              have hτeq := evalFExt_deterministic hloop hbase
              cases hτeq
              exact evalF_fromTo_fwd (by omega) (by omega) (by omega) (Or.inl hσi)
                (evalFExt_forwardLoop_base (Or.inl (by omega)))
            · have huv_lt : evalA σ e_u < evalA σ e_v := by omega
              have hrevQ : ∀ a b, EvalF a Q (some b) → EvalF b Q.inv (some a) :=
                fun _ _ hQeval => ih Q.size (by omega) le_rfl hQ hQeval
              rcases forwardLoop_reverse_to_backward hrevQ hiQ huQ hvQ hiu hiv hloop
                  rfl rfl hlo hhi with ⟨hcont, htu, htv, htlo, hthi, htexit⟩
              have hbase : EvalFExt (some σ) (backwardLoopTerm i e_out e_u e_in Q) (some σ) :=
                evalFExt_backwardLoop_base hin
              exact evalF_fromTo_bwd (by omega) (by omega) (by omega)
                (by simpa only [htv] using htexit) (hcont σ hbase)
          · have hrevQinv : ∀ a b, EvalF a Q.inv (some b) → EvalF b Q (some a) := by
              intro a b hQinv
              have := ih Q.inv.size (by rw [ForestTerm.size_inv]; omega) le_rfl hQ.inv hQinv
              rwa [ForestTerm.inv_inv] at this
            rcases backwardLoop_reverse_to_forward hrevQinv hiQ huQ hvQ hiu hiv hloop
                rfl rfl hlo hhi with ⟨hcont, htu, htv, htlo, hthi, htexit⟩
            have hbase : EvalFExt (some σ) (forwardLoopTerm i e_out e_u e_in Q) (some σ) :=
              evalFExt_forwardLoop_base hin
            exact evalF_fromTo_fwd (by omega) (by omega) (by omega)
              (by simpa only [htv] using htexit) (hcont σ hbase)

/-- **Theorem 2 (`theorem:forestReversibility`, `main.tex:1077-1081`)**: for every well-formed
`For_est` term `P` (`P.IsWF`) and states `σ, τ`, `P` maps `σ` to `τ` if and only if its syntactic
inverse `P.inv` maps `τ` back to `σ`. -/
theorem forest_reversibility [DecidableEq V] {P : ForestTerm V} (hP : P.IsWF) (σ τ : State V) :
    EvalF σ P (some τ) ↔ EvalF τ P.inv (some σ) := by
  constructor
  · exact forest_reversibility_mp_aux P.size le_rfl hP
  · intro h
    have h' := forest_reversibility_mp_aux P.inv.size le_rfl hP.inv h
    rwa [ForestTerm.inv_inv] at h'

/-- Counterexample to Theorem 2 under literal Definition 2 (`IsLiteralWF`, omitting
`i ∉ e_u.dom ∪ e_v.dom`): `P = from (i = i or 0) to (i = 2 or 0) { skip }` maps `i = 0` to `i = 2`,
while `P.inv = from (i = 2 or 0) to (i = i or 0) { skip }` maps `i = 2` to `i = 2 ≠ 0`. -/
theorem literal_reversibility_counterexample :
    ∃ (P : ForestTerm ℕ) (σ τ : State ℕ),
      P.IsLiteralWF ∧ EvalF σ P (some τ) ∧ ¬ EvalF τ P.inv (some σ) := by
  let P : ForestTerm ℕ := .fromTo 0 (.var 0) .false (.const 2) .false .skip
  let σ : State ℕ := fun _ => 0
  let σ₁ : State ℕ := Function.update σ 0 1
  let τ : State ℕ := Function.update σ 0 2
  have hWF : P.IsLiteralWF := .fromTo .skip (by simp)
  have hupd1 : Function.update σ 0 (σ 0 + 1) = σ₁ := by
    ext y; by_cases hy : y = 0 <;> simp [σ, σ₁, Function.update, hy]
  have hupd2 : Function.update σ₁ 0 (σ₁ 0 + 1) = τ := by
    ext y; by_cases hy : y = 0 <;> simp [σ, σ₁, τ, Function.update, hy]
  have hloop2 : EvalFExt (some τ) (forwardLoopTerm 0 .false (.const 2) .false .skip) (some τ) :=
    evalFExt_forwardLoop_base (Or.inl (by simp [τ]))
  have hloop1 : EvalFExt (some σ₁) (forwardLoopTerm 0 .false (.const 2) .false .skip) (some τ) := by
    refine evalFExt_forwardLoop_step (by simp [σ₁]) (by simp) (evalF_skip σ₁) (by simp) ?_
    rwa [hupd2]
  have hloop0 : EvalFExt (some σ) (forwardLoopTerm 0 .false (.const 2) .false .skip) (some τ) := by
    refine evalFExt_forwardLoop_step (by simp [σ]) (by simp) (evalF_skip σ) (by simp) ?_
    rwa [hupd1]
  have hfwd : EvalF σ P (some τ) :=
    evalF_fromTo_fwd (by simp [σ]) (by simp [σ]) (by simp [σ]) (Or.inl (by simp [σ])) hloop0
  have hinv_id : EvalF τ P.inv (some τ) := by
    rw [ForestTerm.inv_fromTo]
    exact evalF_fromTo_fwd (by simp [τ]) (by simp [τ]) (by simp [τ]) (Or.inl (by simp [τ]))
      (evalFExt_forwardLoop_base (Or.inl (by simp [τ])))
  refine ⟨P, σ, τ, hWF, hfwd, ?_⟩
  intro hrev
  have hEq := evalF_deterministic hrev hinv_id
  have h0 : σ 0 = τ 0 := congrArg (fun f => f 0) (Option.some.inj hEq)
  simp [σ, τ] at h0

end

end Papers.arxiv_2402_19012
