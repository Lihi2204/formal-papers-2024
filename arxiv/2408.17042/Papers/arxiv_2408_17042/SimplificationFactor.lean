module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2408_17042.Circuit

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
# Circuit Factoring Simplification Rule (Proposition 4.1, Rule 5)

This module formalizes Rule 5 (Factoring) of Proposition 4.1 (`main.tex:331, 345-354`, Fig. 4) of
"E-Graphs as Circuits, and Optimal Extraction via Treewidth" (`arXiv:2408.17042`).

As witnessed by compiling counterexamples in `Papers.arxiv_2408_17042.FactorCounterexamples`,
factoring requires that each `v ∈ S` is not an output, has sole out-neighbor `u`, and has
at least one in-neighbor distinct from `w`. Moreover, while the dual OR-over-AND form
(`g(u) = OR`, `g(v) = AND`) preserves acyclicity on arbitrary cyclic circuits, the primary
AND-over-OR form (`g(u) = AND`, `g(v) = OR`) can break a forced cycle when there is directed
feedback from `u` to `S`; it is sound when no vertex of `S` is reachable from `u`.

## Main definitions

* `Papers.arxiv_2408_17042.WeightedCircuit.factorCircuit`: the factored circuit on `V ⊕ Bool`.
* `Papers.arxiv_2408_17042.WeightedCircuit.factorFwdEval`, `factorBwdEval`: exact mutual-inverse
  evaluation maps between `G` and `G.factorCircuit w u S g₀`.

## Main results

* `Papers.arxiv_2408_17042.WeightedCircuit.rule5_dual_factor_equiv`: dual OR-over-AND factoring
  on arbitrary cyclic circuits.
* `Papers.arxiv_2408_17042.WeightedCircuit.rule5_primary_factor_equiv`: primary AND-over-OR
  factoring without directed feedback from `u` to `S`.
-/

public section

namespace Papers.arxiv_2408_17042

namespace WeightedCircuit

variable {V : Type*}

private theorem transGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h using Relation.TransGen.head_induction_on with
  | single h1 => exact Or.inl h1
  | head h1 hrest _ => exact Or.inr ⟨_, h1, hrest⟩

/-- The factored circuit `G'` on `V ⊕ Bool` (`Sum.inr false` = `a`, `Sum.inr true` = `b`) for
Rule 5 (`main.tex:331`), parameterized by the gate type `g₀` of `u` (`g₀ = .and` for the primary
AND-over-OR rule, `g₀ = .or` for the dual OR-over-AND rule). -/
def factorCircuit (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType) :
    WeightedCircuit (V ⊕ Bool) where
  graph := ⟨fun x y ↦
    match x, y with
    | .inl a, .inl b => G.graph.Adj a b ∧ ¬ (a = w ∧ b ∈ S) ∧ ¬ (a ∈ S ∧ b = u)
    | .inl a, .inr false => a ∈ S
    | .inr false, .inr true => True
    | .inl a, .inr true => a = w
    | .inr true, .inl b => b = u
    | _, _ => False⟩
  outputs := {z | ∃ x ∈ G.outputs, z = Sum.inl x}
  gate := fun z ↦
    match z with
    | .inl x => G.gate x
    | .inr false => g₀
    | .inr true => g₀.swap
  cost := fun z ↦
    match z with
    | .inl x => G.cost x
    | .inr _ => 0

theorem factorCircuit_adj_inl_inl (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (a b : V) :
    (G.factorCircuit w u S g₀).graph.Adj (.inl a) (.inl b) ↔
      G.graph.Adj a b ∧ ¬ (a = w ∧ b ∈ S) ∧ ¬ (a ∈ S ∧ b = u) := by rfl

theorem factorCircuit_adj_inl_inr (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (a : V) (b : Bool) :
    (G.factorCircuit w u S g₀).graph.Adj (.inl a) (.inr b) ↔
      match b with | false => a ∈ S | true => a = w := by cases G; cases b <;> rfl

theorem factorCircuit_adj_inr_inl (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (a : Bool) (b : V) :
    (G.factorCircuit w u S g₀).graph.Adj (.inr a) (.inl b) ↔
      match a with | false => False | true => b = u := by cases G; cases a <;> rfl

theorem factorCircuit_adj_inr_inr (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (a b : Bool) :
    (G.factorCircuit w u S g₀).graph.Adj (.inr a) (.inr b) ↔ (a = false ∧ b = true) := by
  cases G; cases a <;> cases b <;> simp [factorCircuit]

theorem factorCircuit_outputs (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (z : V ⊕ Bool) :
    z ∈ (G.factorCircuit w u S g₀).outputs ↔ ∃ x ∈ G.outputs, z = Sum.inl x := by rfl

theorem factorCircuit_gate_inl (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (x : V) : (G.factorCircuit w u S g₀).gate (.inl x) = G.gate x := by cases G; rfl

theorem factorCircuit_gate_inr (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (b : Bool) :
    (G.factorCircuit w u S g₀).gate (.inr b) = match b with | false => g₀ | true => g₀.swap := by
  cases G; cases b <;> rfl

theorem factorCircuit_cost_inl (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (x : V) : (G.factorCircuit w u S g₀).cost (.inl x) = G.cost x := by cases G; rfl

theorem factorCircuit_cost_inr (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType)
    (b : Bool) : (G.factorCircuit w u S g₀).cost (.inr b) = 0 := by cases G; rfl

/-- Forward map from an evaluation `α` of `G` to an evaluation of `G.factorCircuit w u S g₀`. -/
noncomputable def factorFwdEval (G : WeightedCircuit V) (w : V) (S : Set V) (g₀ : GateType)
    (α : V → Bool) : V ⊕ Bool → Bool := by
  classical
  let αS : V → Bool := fun v ↦
    match g₀.swap with
    | .and => decide (∀ x, x ≠ w → G.graph.Adj x v → α x = true)
    | .or => decide (∃ x, x ≠ w ∧ G.graph.Adj x v ∧ α x = true)
  let valA : Bool :=
    match g₀ with
    | .and => decide (∀ v ∈ S, αS v = true)
    | .or => decide (∃ v ∈ S, αS v = true)
  let valB : Bool :=
    match g₀.swap with
    | .and => α w && valA
    | .or => α w || valA
  exact fun z ↦
    match z with
    | .inl x => if x ∈ S then αS x else α x
    | .inr false => valA
    | .inr true => valB

/-- Backward recovery map from an evaluation `α'` of `G.factorCircuit w u S g₀` to `G`. -/
noncomputable def factorBwdEval (w : V) (S : Set V) (g₀ : GateType)
    (α' : V ⊕ Bool → Bool) : V → Bool := by
  classical
  exact fun x ↦
    if x ∈ S then
      match g₀.swap with
      | .and => α' (.inl w) && α' (.inl x)
      | .or => α' (.inl w) || α' (.inl x)
    else α' (.inl x)

private def FactorCoreSpec (G : WeightedCircuit V) (w u : V) (S : Set V) (g₀ : GateType) : Prop :=
  let G' := G.factorCircuit w u S g₀
  let fwd := G.factorFwdEval w S g₀
  let bwd := factorBwdEval w S g₀
  (∀ x, G'.IsInput (.inl x) ↔ G.IsInput x) ∧
  (∀ b, ¬ G'.IsInput (.inr b)) ∧
  (∀ α, G.IsValidEval α → bwd (fwd α) = α) ∧
  (∀ α', G'.IsValidEval α' → fwd (bwd α') = α') ∧
  (∀ α, G.IsValidEval α → G'.IsValidEval (fwd α)) ∧
  (∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α')) ∧
  (∀ α, G.Satisfies α ↔ G'.Satisfies (fwd α)) ∧
  (∀ [Fintype V] (α : V → Bool), G.evalCost α = G'.evalCost (fwd α))

private theorem factorCircuit_core (G : WeightedCircuit V) {w u : V} {S : Set V} {g₀ : GateType}
    (hS : S.Nonempty) (hw : w ∉ S) (hu : u ∉ S)
    (hAdj_wv : ∀ v ∈ S, G.graph.Adj w v) (hAdj_vu : ∀ v ∈ S, G.graph.Adj v u)
    (hgate_u : G.gate u = g₀) (hgate_S : ∀ v ∈ S, G.gate v = g₀.swap)
    (hnot_out : ∀ v ∈ S, v ∉ G.outputs)
    (hsole : ∀ v ∈ S, ∀ z, G.graph.Adj v z → z = u)
    (hother : ∀ v ∈ S, ∃ x, x ≠ w ∧ G.graph.Adj x v) :
    FactorCoreSpec G w u S g₀ := by
  classical
  unfold FactorCoreSpec
  intro G' fwd bwd
  have hS_indep : ∀ v ∈ S, ∀ v' ∈ S, ¬ G.graph.Adj v v' := fun v hv v' hv' h ↦
    hu ((hsole v hv v' h) ▸ hv')
  have hin_inl : ∀ x, G'.IsInput (.inl x) ↔ G.IsInput x := by
    intro x
    simp only [isInput_iff, G', factorCircuit]
    constructor
    · intro h y hyx
      by_cases hxS : x ∈ S
      · obtain ⟨z, hzw, hzx⟩ := hother x hxS
        have hzu : ¬ (z ∈ S ∧ x = u) := fun ⟨_, heq⟩ ↦ hu (heq ▸ hxS)
        exact h (.inl z) ⟨hzx, fun ⟨heq, _⟩ ↦ hzw heq, hzu⟩
      · by_cases hxu : x = u
        · exact h (.inr true) hxu
        · have hyS : ¬ (y ∈ S ∧ x = u) := fun ⟨_, heq⟩ ↦ hxu heq
          exact h (.inl y) ⟨hyx, fun ⟨_, heq⟩ ↦ hxS heq, hyS⟩
    · rintro h (y | b) hyx
      · exact h y hyx.1
      · cases b with
        | false => exact hyx
        | true =>
          subst hyx
          obtain ⟨v, hv⟩ := hS
          exact h v (hAdj_vu v hv)
  have hin_inr : ∀ b, ¬ G'.IsInput (.inr b) := by
    rintro (_ | _) h
    · obtain ⟨v, hv⟩ := hS
      exact (isInput_iff G').mp h (.inl v) hv
    · exact (isInput_iff G').mp h (.inl w) rfl
  have hfwd_notS : ∀ (α : V → Bool) {x}, x ∉ S → fwd α (.inl x) = α x := fun α _ hx ↦ by
    simp [fwd, factorFwdEval, hx]
  have hbwd_notS : ∀ (α' : V ⊕ Bool → Bool) {x}, x ∉ S → bwd α' x = α' (.inl x) :=
    fun α' _ hx ↦ by simp [bwd, factorBwdEval, hx]
  have hfwd_val : ∀ α, G.IsValidEval α → G'.IsValidEval (fwd α) := by
    intro α hval
    rw [isValidEval_iff]
    intro z
    rw [isValidAt_iff]
    intro hz
    cases z with
    | inl x =>
      by_cases hxS : x ∈ S
      · have hgx : G'.gate (.inl x) = g₀.swap := hgate_S x hxS
        rw [hgx]
        have hfx : fwd α (.inl x) = match g₀.swap with
            | .and => decide (∀ y, y ≠ w → G.graph.Adj y x → α y = true)
            | .or => decide (∃ y, y ≠ w ∧ G.graph.Adj y x ∧ α y = true) := by
          simp [fwd, factorFwdEval, hxS]
        rw [hfx]
        cases hg : g₀.swap with
        | and =>
          simp only [decide_eq_true_eq]
          constructor
          · rintro hall (y | b) hyx
            · have hyS : y ∉ S := fun hy ↦ hS_indep y hy x hxS hyx.1
              have hyw : y ≠ w := fun heq ↦ hyx.2.1 ⟨heq, hxS⟩
              rw [hfwd_notS α hyS]
              exact hall y hyw hyx.1
            · cases b with
              | false => cases hyx
              | true => exact absurd (hyx ▸ hxS) hu
          · intro hall y hyw hyx
            have hyS : y ∉ S := fun hy ↦ hS_indep y hy x hxS hyx
            have h := hall (.inl y) ⟨hyx, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hxS)⟩
            rwa [hfwd_notS α hyS] at h
        | or =>
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨y, hyw, hyx, hαy⟩
            have hyS : y ∉ S := fun hy ↦ hS_indep y hy x hxS hyx
            exact ⟨.inl y, ⟨hyx, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hxS)⟩,
              by rwa [hfwd_notS α hyS]⟩
          · rintro ⟨y | b, hyx, hy⟩
            · have hyS : y ∉ S := fun hy ↦ hS_indep y hy x hxS hyx.1
              have hyw : y ≠ w := fun heq ↦ hyx.2.1 ⟨heq, hxS⟩
              exact ⟨y, hyw, hyx.1, by rwa [hfwd_notS α hyS] at hy⟩
            · cases b with
              | false => cases hyx
              | true => exact absurd (hyx ▸ hxS) hu
      · have hxG : ¬ G.IsInput x := fun hi ↦ hz ((hin_inl x).mpr hi)
        have hvx := (isValidAt_iff G α x).mp ((isValidEval_iff G α).mp hval x) hxG
        rw [hfwd_notS α hxS]
        by_cases hxu : x = u
        · subst hxu
          have hαS_v : ∀ v ∈ S, α v = true ↔
              (match g₀.swap with
              | .and => α w = true ∧ fwd α (.inl v) = true
              | .or => α w = true ∨ fwd α (.inl v) = true) := by
            intro v hv
            have hvv := (isValidAt_iff G α v).mp ((isValidEval_iff G α).mp hval v)
              (fun hi ↦ (isInput_iff G).mp hi w (hAdj_wv v hv))
            rw [hgate_S v hv] at hvv
            have hfv : fwd α (.inl v) = match g₀.swap with
                | .and => decide (∀ y, y ≠ w → G.graph.Adj y v → α y = true)
                | .or => decide (∃ y, y ≠ w ∧ G.graph.Adj y v ∧ α y = true) := by
              simp [fwd, factorFwdEval, hv]
            rw [hfv]
            cases hg : g₀.swap with
            | and =>
              rw [hg] at hvv
              simp only [decide_eq_true_eq, hvv]
              exact ⟨fun hall ↦ ⟨hall w (hAdj_wv v hv), fun y _ hy ↦ hall y hy⟩,
                fun ⟨hαw, hall⟩ y hy ↦ if hyw : y = w then hyw ▸ hαw else hall y hyw hy⟩
            | or =>
              rw [hg] at hvv
              simp only [decide_eq_true_eq, hvv]
              exact ⟨fun ⟨y, hy, hαy⟩ ↦
                  if hyw : y = w then Or.inl (hyw ▸ hαy) else Or.inr ⟨y, hyw, hy, hαy⟩,
                fun h ↦ h.elim (fun hαw ↦ ⟨w, hAdj_wv v hv, hαw⟩)
                  (fun ⟨y, _, hy, hαy⟩ ↦ ⟨y, hy, hαy⟩)⟩
          have hvalB : fwd α (.inr true) = true ↔
              match g₀ with
              | .and => ∀ v ∈ S, α v = true
              | .or => ∃ v ∈ S, α v = true := by
            cases g₀ with
            | and =>
              simp only [fwd, factorFwdEval, GateType.swap_and, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (hαw | hall) v hv
                · exact (hαS_v v hv).mpr (Or.inl hαw)
                · exact (hαS_v v hv).mpr
                    (Or.inr (by simpa [fwd, factorFwdEval, hv] using hall v hv))
              · intro hall
                by_cases hαw : α w = true
                · exact Or.inl hαw
                · refine Or.inr fun v hv ↦ ?_
                  rcases (hαS_v v hv).mp (hall v hv) with h | h
                  · exact absurd h hαw
                  · simpa [fwd, factorFwdEval, hv] using h
            | or =>
              simp only [fwd, factorFwdEval, GateType.swap_or, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨hαw, v, hv, hvS⟩
                exact ⟨v, hv, (hαS_v v hv).mpr
                  ⟨hαw, by simpa [fwd, factorFwdEval, hv] using hvS⟩⟩
              · rintro ⟨v, hv, hαv⟩
                obtain ⟨hαw, hvS⟩ := (hαS_v v hv).mp hαv
                exact ⟨hαw, v, hv, by simpa [fwd, factorFwdEval, hv] using hvS⟩
          simp only [G', factorCircuit, hgate_u] at hvx ⊢
          cases g₀ with
          | and =>
            rw [hvx]
            constructor
            · rintro hall (y | b) hyx
              · have hyS : y ∉ S := fun hy ↦ hyx.2.2 ⟨hy, rfl⟩
                rw [hfwd_notS α hyS]; exact hall y hyx.1
              · cases b with
                | false => cases hyx
                | true => exact hvalB.mpr fun v hv ↦ hall v (hAdj_vu v hv)
            · intro hall y hyx
              by_cases hyS : y ∈ S
              · exact (hvalB.mp (hall (.inr true) rfl)) y hyS
              · have h := hall (.inl y) ⟨hyx, fun ⟨_, h⟩ ↦ hu h, fun ⟨h, _⟩ ↦ hyS h⟩
                rwa [hfwd_notS α hyS] at h
          | or =>
            rw [hvx]
            constructor
            · rintro ⟨y, hyx, hαy⟩
              by_cases hyS : y ∈ S
              · exact ⟨.inr true, rfl, hvalB.mpr ⟨y, hyS, hαy⟩⟩
              · exact ⟨.inl y, ⟨hyx, fun ⟨_, h⟩ ↦ hu h, fun ⟨h, _⟩ ↦ hyS h⟩,
                  by rwa [hfwd_notS α hyS]⟩
            · rintro ⟨y | b, hyx, hy⟩
              · have hyS : y ∉ S := fun h ↦ hyx.2.2 ⟨h, rfl⟩
                exact ⟨y, hyx.1, by rwa [hfwd_notS α hyS] at hy⟩
              · cases b with
                | false => cases hyx
                | true =>
                  obtain ⟨v, hv, hαv⟩ := hvalB.mp hy
                  exact ⟨v, hAdj_vu v hv, hαv⟩
        · simp only [G', factorCircuit] at hvx ⊢
          cases hg : G.gate x with
          | and =>
            rw [hg] at hvx
            rw [hvx]
            constructor
            · rintro hall (y | b) hyx
              · have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx.1)
                rw [hfwd_notS α hyS]; exact hall y hyx.1
              · cases b with
                | false => cases hyx
                | true => exact absurd hyx hxu
            · intro hall y hyx
              have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx)
              have h := hall (.inl y) ⟨hyx, fun ⟨_, h⟩ ↦ hxS h, fun ⟨_, h⟩ ↦ hxu h⟩
              rwa [hfwd_notS α hyS] at h
          | or =>
            rw [hg] at hvx
            rw [hvx]
            constructor
            · rintro ⟨y, hyx, hαy⟩
              have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx)
              exact ⟨.inl y, ⟨hyx, fun ⟨_, h⟩ ↦ hxS h, fun ⟨_, h⟩ ↦ hxu h⟩,
                by rwa [hfwd_notS α hyS]⟩
            · rintro ⟨y | b, hyx, hy⟩
              · have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx.1)
                exact ⟨y, hyx.1, by rwa [hfwd_notS α hyS] at hy⟩
              · cases b with
                | false => cases hyx
                | true => exact absurd hyx hxu
    | inr b =>
      cases b with
      | false =>
        simp only [G', factorCircuit]
        cases hg : g₀ with
        | and =>
          have hfa : fwd α (.inr false) =
              decide (∀ v ∈ S, fwd α (.inl v) = true) := by
            simp only [fwd, factorFwdEval, hg]
            congr 1; apply propext
            exact forall₂_congr fun v hv ↦ by simp [hv]
          rw [hfa, decide_eq_true_eq]
          constructor
          · rintro hall (y | b) hy
            · exact hall y hy
            · cases b <;> cases hy
          · intro hall v hv
            exact hall (.inl v) hv
        | or =>
          have hfa : fwd α (.inr false) =
              decide (∃ v ∈ S, fwd α (.inl v) = true) := by
            simp only [fwd, factorFwdEval, hg]
            congr 1; apply propext
            exact exists_congr fun v ↦ and_congr_right fun hv ↦ by simp [hv]
          rw [hfa, decide_eq_true_eq]
          constructor
          · rintro ⟨v, hv, hαv⟩; exact ⟨.inl v, hv, hαv⟩
          · rintro ⟨y | b, hy, hαy⟩
            · exact ⟨y, hy, hαy⟩
            · cases b <;> cases hy
      | true =>
        simp only [G', factorCircuit]
        cases hg : g₀.swap with
        | and =>
          have hfb : fwd α (.inr true) = (α w && fwd α (.inr false)) := by
            simp [fwd, factorFwdEval, hg]
          rw [hfb, Bool.and_eq_true]
          constructor
          · rintro ⟨hαw, hA⟩ (y | b) hy
            · subst hy; rw [hfwd_notS α hw]; exact hαw
            · cases b with
              | false => exact hA
              | true => cases hy
          · intro hall
            exact ⟨by have h := hall (.inl w) rfl; rwa [hfwd_notS α hw] at h,
              hall (.inr false) trivial⟩
        | or =>
          have hfb : fwd α (.inr true) = (α w || fwd α (.inr false)) := by
            simp [fwd, factorFwdEval, hg]
          rw [hfb, Bool.or_eq_true]
          constructor
          · rintro (hαw | hA)
            · exact ⟨.inl w, rfl, by rw [hfwd_notS α hw]; exact hαw⟩
            · exact ⟨.inr false, trivial, hA⟩
          · rintro ⟨y | b, hy, h⟩
            · subst hy; exact Or.inl (by rwa [hfwd_notS α hw] at h)
            · cases b with
              | false => exact Or.inr h
              | true => cases hy
  have hfg : ∀ α, G.IsValidEval α → bwd (fwd α) = α := by
    intro α hval
    funext x
    by_cases hxS : x ∈ S
    · apply Bool.eq_iff_iff.mpr
      have hvx := (isValidAt_iff G α x).mp ((isValidEval_iff G α).mp hval x)
        (fun hi ↦ (isInput_iff G).mp hi w (hAdj_wv x hxS))
      rw [hgate_S x hxS] at hvx
      simp only [bwd, factorBwdEval, fwd, factorFwdEval, hxS, hw, ↓reduceIte]
      cases hg : g₀.swap with
      | and =>
        rw [hg] at hvx
        simp only [Bool.and_eq_true, decide_eq_true_eq, hvx]
        exact ⟨fun ⟨hαw, hall⟩ y hy ↦ if hyw : y = w then hyw ▸ hαw else hall y hyw hy,
          fun hall ↦ ⟨hall w (hAdj_wv x hxS), fun y _ hy ↦ hall y hy⟩⟩
      | or =>
        rw [hg] at hvx
        simp only [Bool.or_eq_true, decide_eq_true_eq, hvx]
        exact ⟨fun h ↦ h.elim (fun hαw ↦ ⟨w, hAdj_wv x hxS, hαw⟩)
            (fun ⟨y, _, hy, hαy⟩ ↦ ⟨y, hy, hαy⟩),
          fun ⟨y, hy, hαy⟩ ↦
            if hyw : y = w then Or.inl (hyw ▸ hαy) else Or.inr ⟨y, hyw, hy, hαy⟩⟩
    · rw [hbwd_notS _ hxS, hfwd_notS _ hxS]
  have hgf : ∀ α', G'.IsValidEval α' → fwd (bwd α') = α' := by
    intro α' hval'
    have hS_eq : ∀ v ∈ S, fwd (bwd α') (.inl v) = α' (.inl v) := by
      intro v hv
      have hvv := (isValidAt_iff G' α' (.inl v)).mp ((isValidEval_iff G' α').mp hval' (.inl v))
        (fun hi ↦ (isInput_iff G).mp ((hin_inl v).mp hi) w (hAdj_wv v hv))
      simp only [G', factorCircuit, hgate_S v hv] at hvv
      apply Bool.eq_iff_iff.mpr
      have hfv : fwd (bwd α') (.inl v) = match g₀.swap with
          | .and => decide (∀ y, y ≠ w → G.graph.Adj y v → bwd α' y = true)
          | .or => decide (∃ y, y ≠ w ∧ G.graph.Adj y v ∧ bwd α' y = true) := by
        simp [fwd, factorFwdEval, hv]
      rw [hfv]
      cases hg : g₀.swap with
      | and =>
        rw [hg] at hvv
        simp only [decide_eq_true_eq, hvv]
        constructor
        · rintro hall (y | b) hy
          · have hyS : y ∉ S := fun h ↦ hS_indep y h v hv hy.1
            have hyw : y ≠ w := fun heq ↦ hy.2.1 ⟨heq, hv⟩
            have h := hall y hyw hy.1
            rwa [hbwd_notS α' hyS] at h
          · cases b with
            | false => cases hy
            | true => exact absurd (hy ▸ hv) hu
        · intro hall y hyw hyv
          have hyS : y ∉ S := fun h ↦ hS_indep y h v hv hyv
          rw [hbwd_notS α' hyS]
          exact hall (.inl y) ⟨hyv, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hv)⟩
      | or =>
        rw [hg] at hvv
        simp only [decide_eq_true_eq, hvv]
        constructor
        · rintro ⟨y, hyw, hyv, hy⟩
          have hyS : y ∉ S := fun h ↦ hS_indep y h v hv hyv
          rw [hbwd_notS α' hyS] at hy
          exact ⟨.inl y, ⟨hyv, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hv)⟩, hy⟩
        · rintro ⟨y | b, hy, hαy⟩
          · have hyS : y ∉ S := fun h ↦ hS_indep y h v hv hy.1
            have hyw : y ≠ w := fun heq ↦ hy.2.1 ⟨heq, hv⟩
            exact ⟨y, hyw, hy.1, by rwa [hbwd_notS α' hyS]⟩
          · cases b with
            | false => cases hy
            | true => exact absurd (hy ▸ hv) hu
    have hA_eq : fwd (bwd α') (.inr false) = α' (.inr false) := by
      have hvA := (isValidAt_iff G' α' (.inr false)).mp
        ((isValidEval_iff G' α').mp hval' (.inr false)) (hin_inr false)
      simp only [G', factorCircuit] at hvA
      apply Bool.eq_iff_iff.mpr
      rw [hvA]
      cases g₀ with
      | and =>
        have hfa : fwd (bwd α') (.inr false) =
            decide (∀ v ∈ S, fwd (bwd α') (.inl v) = true) := by
          simp only [fwd, factorFwdEval]
          congr 1; apply propext
          exact forall₂_congr fun v hv ↦ by simp [hv]
        rw [hfa, decide_eq_true_eq]
        constructor
        · rintro hall (y | b) hy
          · rw [← hS_eq y hy]; exact hall y hy
          · cases b <;> cases hy
        · intro hall v hv
          have h := hall (.inl v) hv
          rwa [← hS_eq v hv] at h
      | or =>
        have hfa : fwd (bwd α') (.inr false) =
            decide (∃ v ∈ S, fwd (bwd α') (.inl v) = true) := by
          simp only [fwd, factorFwdEval]
          congr 1; apply propext
          exact exists_congr fun v ↦ and_congr_right fun hv ↦ by simp [hv]
        rw [hfa, decide_eq_true_eq]
        constructor
        · rintro ⟨v, hv, h⟩
          exact ⟨.inl v, hv, by rwa [← hS_eq v hv]⟩
        · rintro ⟨y | b, hy, h⟩
          · rw [← hS_eq y hy] at h
            exact ⟨y, hy, h⟩
          · cases b <;> cases hy
    funext z
    cases z with
    | inl x =>
      by_cases hxS : x ∈ S
      · exact hS_eq x hxS
      · rw [hfwd_notS _ hxS, hbwd_notS _ hxS]
    | inr b =>
      cases b with
      | false => exact hA_eq
      | true =>
        have hvB := (isValidAt_iff G' α' (.inr true)).mp
          ((isValidEval_iff G' α').mp hval' (.inr true)) (hin_inr true)
        simp only [G', factorCircuit] at hvB
        apply Bool.eq_iff_iff.mpr
        cases hg : g₀.swap with
        | and =>
          rw [hg] at hvB
          rw [hvB]
          have hfb : fwd (bwd α') (.inr true) =
              (bwd α' w && fwd (bwd α') (.inr false)) := by
            simp [fwd, factorFwdEval, hg]
          rw [hfb, Bool.and_eq_true, hbwd_notS α' hw, hA_eq]
          constructor
          · rintro ⟨h1, h2⟩ (y | b) hy
            · subst hy; exact h1
            · cases b with
              | false => exact h2
              | true => cases hy
          · intro hall
            exact ⟨hall (.inl w) rfl, hall (.inr false) trivial⟩
        | or =>
          rw [hg] at hvB
          rw [hvB]
          have hfb : fwd (bwd α') (.inr true) =
              (bwd α' w || fwd (bwd α') (.inr false)) := by
            simp [fwd, factorFwdEval, hg]
          rw [hfb, Bool.or_eq_true, hbwd_notS α' hw, hA_eq]
          constructor
          · rintro (h1 | h2)
            · exact ⟨.inl w, rfl, h1⟩
            · exact ⟨.inr false, trivial, h2⟩
          · rintro ⟨y | b, hy, h⟩
            · subst hy; exact Or.inl h
            · cases b with
              | false => exact Or.inr h
              | true => cases hy
  have hbwd_val : ∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α') := by
    intro α' hval'
    rw [isValidEval_iff]
    intro x
    rw [isValidAt_iff]
    intro hx
    by_cases hxS : x ∈ S
    · have hvx' := (isValidAt_iff G' α' (.inl x)).mp ((isValidEval_iff G' α').mp hval' (.inl x))
        (fun hi ↦ hx ((hin_inl x).mp hi))
      simp only [G', factorCircuit, hgate_S x hxS] at hvx' ⊢
      have hbx : bwd α' x = match g₀.swap with
          | .and => α' (.inl w) && α' (.inl x)
          | .or => α' (.inl w) || α' (.inl x) := by
        simp [bwd, factorBwdEval, hxS]
      rw [hbx]
      cases hg : g₀.swap with
      | and =>
        rw [hg] at hvx'
        simp only [Bool.and_eq_true, hvx']
        constructor
        · rintro ⟨hαw, hall⟩ y hyx
          by_cases hyw : y = w
          · subst hyw; rw [hbwd_notS α' hw]; exact hαw
          · have hyS : y ∉ S := fun h ↦ hS_indep y h x hxS hyx
            rw [hbwd_notS α' hyS]
            exact hall (.inl y) ⟨hyx, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hxS)⟩
        · intro hall
          refine ⟨by simpa [hbwd_notS α' hw] using hall w (hAdj_wv x hxS), ?_⟩
          rintro (y | b) hy
          · have hyS : y ∉ S := fun h ↦ hS_indep y h x hxS hy.1
            have h := hall y hy.1
            rwa [hbwd_notS α' hyS] at h
          · cases b with
            | false => cases hy
            | true => exact absurd (hy ▸ hxS) hu
      | or =>
        rw [hg] at hvx'
        simp only [Bool.or_eq_true, hvx']
        constructor
        · rintro (hαw | ⟨y | b, hy, hαy⟩)
          · exact ⟨w, hAdj_wv x hxS, by rw [hbwd_notS α' hw]; exact hαw⟩
          · have hyS : y ∉ S := fun h ↦ hS_indep y h x hxS hy.1
            exact ⟨y, hy.1, by rw [hbwd_notS α' hyS]; exact hαy⟩
          · cases b with
            | false => cases hy
            | true => exact absurd (hy ▸ hxS) hu
        · rintro ⟨y, hyx, hαy⟩
          by_cases hyw : y = w
          · subst hyw; exact Or.inl (by rwa [hbwd_notS α' hw] at hαy)
          · have hyS : y ∉ S := fun h ↦ hS_indep y h x hxS hyx
            rw [hbwd_notS α' hyS] at hαy
            exact Or.inr ⟨.inl y, ⟨hyx, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hxS)⟩, hαy⟩
    · have hvx' := (isValidAt_iff G' α' (.inl x)).mp ((isValidEval_iff G' α').mp hval' (.inl x))
        (fun hi ↦ hx ((hin_inl x).mp hi))
      rw [hbwd_notS α' hxS]
      by_cases hxu : x = u
      · subst hxu
        have hvA := (isValidAt_iff G' α' (.inr false)).mp
          ((isValidEval_iff G' α').mp hval' (.inr false)) (hin_inr false)
        have hvB := (isValidAt_iff G' α' (.inr true)).mp
          ((isValidEval_iff G' α').mp hval' (.inr true)) (hin_inr true)
        simp only [G', factorCircuit, hgate_u] at hvx' hvA hvB ⊢
        have hB_iff : α' (.inr true) = true ↔
            match g₀ with
            | .and => ∀ v ∈ S, bwd α' v = true
            | .or => ∃ v ∈ S, bwd α' v = true := by
          cases g₀ with
          | and =>
            dsimp only
            simp only [GateType.swap_and] at hvB
            rw [hvB]
            simp only [bwd, factorBwdEval, GateType.swap_and]
            constructor
            · rintro ⟨y | b, hy, h⟩ v hv
              · subst hy; simp [hv, h]
              · cases b with
                | false =>
                  rw [hvA] at h
                  simp [hv, h (.inl v) hv]
                | true => cases hy
            · intro hall
              by_cases hαw : α' (.inl w) = true
              · exact ⟨.inl w, rfl, hαw⟩
              · refine ⟨.inr false, trivial, hvA.mpr ?_⟩
                rintro (v | b) hv
                · have h := hall v hv
                  simp only [hv, ↓reduceIte, Bool.or_eq_true] at h
                  exact h.resolve_left hαw
                · cases b <;> cases hv
          | or =>
            dsimp only
            simp only [GateType.swap_or] at hvB
            rw [hvB]
            simp only [bwd, factorBwdEval, GateType.swap_or]
            constructor
            · intro hall
              have hαw := hall (.inl w) rfl
              have hA := hvA.mp (hall (.inr false) trivial)
              obtain ⟨y | b, hy, hαy⟩ := hA
              · exact ⟨y, hy, by simp [hy, hαw, hαy]⟩
              · cases b <;> cases hy
            · rintro ⟨v, hv, h⟩
              simp only [hv, ↓reduceIte, Bool.and_eq_true] at h
              rintro (y | b) hy
              · subst hy; exact h.1
              · cases b with
                | false => exact hvA.mpr ⟨.inl v, hv, h.2⟩
                | true => cases hy
        cases g₀ with
        | and =>
          rw [hvx']
          constructor
          · intro hall y hyx
            by_cases hyS : y ∈ S
            · exact (hB_iff.mp (hall (.inr true) rfl)) y hyS
            · rw [hbwd_notS α' hyS]
              exact hall (.inl y) ⟨hyx, fun ⟨_, h⟩ ↦ hu h, fun ⟨h, _⟩ ↦ hyS h⟩
          · rintro hall (y | b) hy
            · have hyS : y ∉ S := fun h ↦ hy.2.2 ⟨h, rfl⟩
              have h := hall y hy.1
              rwa [hbwd_notS α' hyS] at h
            · cases b with
              | false => cases hy
              | true => exact hB_iff.mpr fun v hv ↦ hall v (hAdj_vu v hv)
        | or =>
          rw [hvx']
          constructor
          · rintro ⟨y | b, hy, hαy⟩
            · have hyS : y ∉ S := fun h ↦ hy.2.2 ⟨h, rfl⟩
              exact ⟨y, hy.1, by rw [hbwd_notS α' hyS]; exact hαy⟩
            · cases b with
              | false => cases hy
              | true =>
                obtain ⟨v, hv, hαv⟩ := hB_iff.mp hαy
                exact ⟨v, hAdj_vu v hv, hαv⟩
          · rintro ⟨y, hyx, hαy⟩
            by_cases hyS : y ∈ S
            · exact ⟨.inr true, rfl, hB_iff.mpr ⟨y, hyS, hαy⟩⟩
            · rw [hbwd_notS α' hyS] at hαy
              exact ⟨.inl y, ⟨hyx, fun ⟨_, h⟩ ↦ hu h, fun ⟨h, _⟩ ↦ hyS h⟩, hαy⟩
      · simp only [G', factorCircuit] at hvx'
        cases hg : G.gate x with
        | and =>
          rw [hg] at hvx'
          rw [hvx']
          constructor
          · intro hall y hyx
            have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx)
            rw [hbwd_notS α' hyS]
            exact hall (.inl y) ⟨hyx, fun ⟨_, h⟩ ↦ hxS h, fun ⟨_, h⟩ ↦ hxu h⟩
          · rintro hall (y | b) hy
            · have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hy.1)
              have h := hall y hy.1
              rwa [hbwd_notS α' hyS] at h
            · cases b with
              | false => cases hy
              | true => exact absurd hy hxu
        | or =>
          rw [hg] at hvx'
          rw [hvx']
          constructor
          · rintro ⟨y | b, hy, hαy⟩
            · have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hy.1)
              exact ⟨y, hy.1, by rw [hbwd_notS α' hyS]; exact hαy⟩
            · cases b with
              | false => cases hy
              | true => exact absurd hy hxu
          · rintro ⟨y, hyx, hαy⟩
            have hyS : y ∉ S := fun h ↦ hxu (hsole y h x hyx)
            rw [hbwd_notS α' hyS] at hαy
            exact ⟨.inl y, ⟨hyx, fun ⟨_, h⟩ ↦ hxS h, fun ⟨_, h⟩ ↦ hxu h⟩, hαy⟩
  refine ⟨hin_inl, hin_inr, hfg, hgf, hfwd_val, hbwd_val, ?_, ?_⟩
  · intro α
    simp only [satisfies_iff, G', factorCircuit]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      rw [hfwd_notS α (fun hxS ↦ hnot_out x hxS hx)]
      exact h x hx
    · intro h x hx
      have hxS : x ∉ S := fun h' ↦ hnot_out x h' hx
      have h' := h (.inl x) ⟨x, hx, rfl⟩
      rwa [hfwd_notS α hxS] at h'
  · intro _ α
    rw [evalCost_eq_sum_ite, evalCost_eq_sum_ite, Fintype.sum_sum_type]
    have hzero : (∑ b : Bool,
        if G'.IsInput (.inr b) ∧ fwd α (.inr b) = true then G'.cost (.inr b) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hin_inr b]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · have hnot : ¬ G.IsInput x := fun hi ↦ (isInput_iff G).mp hi w (hAdj_wv x hxS)
      simp [hnot, hin_inl x]
    · simp only [hin_inl x, hfwd_notS α hxS]
      rfl

/-- **Proposition 4.1, Rule 5 (dual OR-over-AND form, `main.tex:331`)**: factoring
`g(u) = OR`, `g(v) = AND` (`v ∈ S`) into `a = OR`, `b = AND` gives an exact cost- and
acyclicity-preserving bijection on valid and satisfying evaluations for **arbitrary cyclic
circuits**, under the sharp local conditions (`S.Nonempty`, `w, u ∉ S`, `v ∈ S → v ∉ G.outputs`,
sole out-neighbor `u`, and another in-neighbor besides `w`). -/
theorem rule5_dual_factor_equiv (G : WeightedCircuit V) {w u : V} {S : Set V}
    (hS : S.Nonempty) (hw : w ∉ S) (hu : u ∉ S)
    (hAdj_wv : ∀ v ∈ S, G.graph.Adj w v) (hAdj_vu : ∀ v ∈ S, G.graph.Adj v u)
    (hgate_u : G.gate u = .or) (hgate_S : ∀ v ∈ S, G.gate v = .and)
    (hnot_out : ∀ v ∈ S, v ∉ G.outputs)
    (hsole : ∀ v ∈ S, ∀ z, G.graph.Adj v z → z = u)
    (hother : ∀ v ∈ S, ∃ x, x ≠ w ∧ G.graph.Adj x v) :
    let G' := G.factorCircuit w u S .or
    let fwd := G.factorFwdEval w S .or
    let bwd := factorBwdEval w S .or
    (∀ α, G.IsValidEval α → bwd (fwd α) = α) ∧
    (∀ α', G'.IsValidEval α' → fwd (bwd α') = α') ∧
    (∀ α, G.IsValidEval α → G'.IsValidEval (fwd α)) ∧
    (∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α')) ∧
    (∀ α, G.Satisfies α ↔ G'.Satisfies (fwd α)) ∧
    (∀ α, G.IsValidEval α → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α))) ∧
    (∀ [Fintype V] (α : V → Bool), G.evalCost α = G'.evalCost (fwd α)) := by
  classical
  intro G' fwd bwd
  obtain ⟨_, hin_inr, hfg, hgf, hfwd_val, hbwd_val, hsat_iff, hcost_eq⟩ :=
    factorCircuit_core G hS hw hu hAdj_wv hAdj_vu hgate_u hgate_S hnot_out hsole hother
  have hfwd_notS : ∀ (α : V → Bool) {x}, x ∉ S → fwd α (.inl x) = α x := fun α _ hx ↦ by
    simp [fwd, factorFwdEval, hx]
  refine ⟨hfg, hgf, hfwd_val, hbwd_val, hsat_iff, fun α hval ↦ ?_, hcost_eq⟩
  have hval' := hfwd_val α hval
  have hα_of_bwd : ∀ x, bwd (fwd α) x = α x := congrFun (hfg α hval)
  have hα_S : ∀ v ∈ S, α v = (α w && fwd α (.inl v)) := by
    intro v hv
    rw [← hα_of_bwd v]
    simp [bwd, factorBwdEval, hv, hfwd_notS α hw]
  rw [isAcyclicEval_iff, isAcyclicEval_iff]
  constructor
  · intro hacyc z hz
    have hmain : ∀ {x : V} (_ : x ∉ S) {q : V ⊕ Bool},
        Relation.TransGen (G'.inducedEdge (fwd α)) (.inl x) q →
        match q with
        | .inl y =>
          if y ∈ S then
            ∃ z, z ∉ S ∧ (z = x ∨ Relation.TransGen (G.inducedEdge α) x z) ∧
              G.graph.Adj z y ∧ α z = true
          else Relation.TransGen (G.inducedEdge α) x y
        | .inr false =>
          ∃ v ∈ S, fwd α (.inl v) = true ∧
            ∃ z, z ∉ S ∧ (z = x ∨ Relation.TransGen (G.inducedEdge α) x z) ∧
              G.graph.Adj z v ∧ α z = true
        | .inr true =>
          ∃ v ∈ S, α v = true ∧ Relation.TransGen (G.inducedEdge α) x v := by
      intro x hxS q h
      induction h with
      | @single q' h1 =>
        obtain ⟨h1a, h1b, h1c⟩ := (inducedEdge_iff G' (fwd α)).mp h1
        cases q' with
        | inl y =>
          by_cases hyS : y ∈ S
          · simp only [hyS, ↓reduceIte]
            exact ⟨x, hxS, Or.inl rfl, h1c.1, (hfwd_notS α hxS).symm.trans h1a⟩
          · simp only [hyS, ↓reduceIte]
            exact Relation.TransGen.single ((inducedEdge_iff G α).mpr
              ⟨(hfwd_notS α hxS).symm.trans h1a, (hfwd_notS α hyS).symm.trans h1b, h1c.1⟩)
        | inr b =>
          cases b with
          | false => exact absurd h1c hxS
          | true =>
            have hxw : x = w := h1c
            have hvB := (isValidAt_iff G' (fwd α) (.inr true)).mp
              ((isValidEval_iff G' (fwd α)).mp hval' (.inr true)) (hin_inr true)
            simp only [G', factorCircuit, GateType.swap_or] at hvB
            have hA : fwd α (.inr false) = true := (hvB.mp h1b) (.inr false) trivial
            have hvA := (isValidAt_iff G' (fwd α) (.inr false)).mp
              ((isValidEval_iff G' (fwd α)).mp hval' (.inr false)) (hin_inr false)
            simp only [G', factorCircuit] at hvA
            obtain ⟨v | b, hv, hαv'⟩ := hvA.mp hA
            · have hαw : α w = true := by
                rw [hxw, hfwd_notS α hw] at h1a; exact h1a
              have hαv : α v = true := by rw [hα_S v hv, hαw, hαv']; rfl
              exact ⟨v, hv, hαv, Relation.TransGen.single
                ((inducedEdge_iff G α).mpr ⟨hxw ▸ hαw, hαv, hxw ▸ hAdj_wv v hv⟩)⟩
            · cases b <;> cases hv
      | @tail c d hprev h1 ih =>
        obtain ⟨h1a, h1b, h1c⟩ := (inducedEdge_iff G' (fwd α)).mp h1
        cases c with
        | inl y =>
          by_cases hyS : y ∈ S
          · simp only [hyS, ↓reduceIte] at ih
            cases d with
            | inl d' =>
              have hd_ne : d' ≠ u := fun heq ↦ h1c.2.2 ⟨hyS, heq⟩
              exact absurd (hsole y hyS d' h1c.1) hd_ne
            | inr b =>
              cases b with
              | false => exact ⟨y, hyS, h1a, ih⟩
              | true =>
                have : y = w := h1c
                exact absurd (this ▸ hyS) hw
          · simp only [hyS, ↓reduceIte] at ih
            cases d with
            | inl d' =>
              by_cases hdS : d' ∈ S
              · simp only [hdS, ↓reduceIte]
                exact ⟨y, hyS, Or.inr ih, h1c.1, (hfwd_notS α hyS).symm.trans h1a⟩
              · simp only [hdS, ↓reduceIte]
                exact ih.tail ((inducedEdge_iff G α).mpr
                  ⟨(hfwd_notS α hyS).symm.trans h1a, (hfwd_notS α hdS).symm.trans h1b, h1c.1⟩)
            | inr b =>
              cases b with
              | false => exact absurd h1c hyS
              | true =>
                have hyw : y = w := h1c
                have hvB := (isValidAt_iff G' (fwd α) (.inr true)).mp
                  ((isValidEval_iff G' (fwd α)).mp hval' (.inr true)) (hin_inr true)
                simp only [G', factorCircuit, GateType.swap_or] at hvB
                have hA : fwd α (.inr false) = true := (hvB.mp h1b) (.inr false) trivial
                have hvA := (isValidAt_iff G' (fwd α) (.inr false)).mp
                  ((isValidEval_iff G' (fwd α)).mp hval' (.inr false)) (hin_inr false)
                simp only [G', factorCircuit] at hvA
                obtain ⟨v | b, hv, hαv'⟩ := hvA.mp hA
                · have hαw : α w = true := by
                    rw [hyw, hfwd_notS α hw] at h1a; exact h1a
                  have hαv : α v = true := by rw [hα_S v hv, hαw, hαv']; rfl
                  exact ⟨v, hv, hαv, ih.tail ((inducedEdge_iff G α).mpr
                    ⟨hyw ▸ hαw, hαv, hyw ▸ hAdj_wv v hv⟩)⟩
                · cases b <;> cases hv
        | inr bc =>
          cases bc with
          | false =>
            cases d with
            | inl _ => cases h1c
            | inr bd =>
              cases bd with
              | false => cases h1c
              | true =>
                obtain ⟨v, hv, hαv', z, _, hxz, hzv, hαz⟩ := ih
                have hvB := (isValidAt_iff G' (fwd α) (.inr true)).mp
                  ((isValidEval_iff G' (fwd α)).mp hval' (.inr true)) (hin_inr true)
                simp only [G', factorCircuit, GateType.swap_or] at hvB
                have hαw : α w = true := by
                  have := (hvB.mp h1b) (.inl w) rfl
                  rwa [hfwd_notS α hw] at this
                have hαv : α v = true := by rw [hα_S v hv, hαw, hαv']; rfl
                refine ⟨v, hv, hαv, ?_⟩
                rcases hxz with rfl | htr
                · exact Relation.TransGen.single ((inducedEdge_iff G α).mpr ⟨hαz, hαv, hzv⟩)
                · exact htr.tail ((inducedEdge_iff G α).mpr ⟨hαz, hαv, hzv⟩)
          | true =>
            cases d with
            | inl d' =>
              have hdu : d' = u := h1c
              subst hdu
              simp only [hu, ↓reduceIte]
              obtain ⟨v, hv, hαv, hxv⟩ := ih
              exact hxv.tail ((inducedEdge_iff G α).mpr
                ⟨hαv, (hfwd_notS α hu).symm.trans h1b, hAdj_vu v hv⟩)
            | inr bd => cases bd <;> cases h1c
    have hstep2 : ∀ {q}, G'.inducedEdge (fwd α) (.inr false) q → q = .inr true := by
      intro q hq
      have hq' := (inducedEdge_iff G' (fwd α)).mp hq
      cases q with
      | inl _ => cases hq'.2.2
      | inr b => cases b with | false => cases hq'.2.2 | true => rfl
    have hstep3 : ∀ {q}, G'.inducedEdge (fwd α) (.inr true) q → q = .inl u := by
      intro q hq
      have hq' := (inducedEdge_iff G' (fwd α)).mp hq
      cases q with
      | inl _ => exact congrArg Sum.inl hq'.2.2
      | inr b => cases b <;> cases hq'.2.2
    have hcycle_u : ∀ {r}, Relation.TransGen (G'.inducedEdge (fwd α)) r r →
        ∃ x, x ∉ S ∧ Relation.TransGen (G'.inducedEdge (fwd α)) (.inl x) (.inl x) := by
      intro r hr
      cases r with
      | inl x =>
        by_cases hxS : x ∈ S
        · have hstep1 : ∀ {q}, G'.inducedEdge (fwd α) (.inl x) q → q = .inr false := by
            intro q hq
            have hq' := (inducedEdge_iff G' (fwd α)).mp hq
            cases q with
            | inl y => exact absurd (hsole x hxS y hq'.2.2.1) (fun heq ↦ hq'.2.2.2.2 ⟨hxS, heq⟩)
            | inr b =>
              cases b with
              | false => rfl
              | true => exact absurd (hq'.2.2 ▸ hxS) hw
          rcases transGen_cases_head hr with h1 | ⟨b, h1, hrest⟩
          · exact absurd (hstep1 h1) (by simp)
          · have hb := hstep1 h1; subst hb
            rcases transGen_cases_head hrest with h2 | ⟨c, h2, hrest2⟩
            · exact absurd (hstep2 h2) (by simp)
            · have hc := hstep2 h2; subst hc
              rcases transGen_cases_head hrest2 with h3 | ⟨d, h3, hrest3⟩
              · exact absurd (Sum.inl.inj (hstep3 h3) ▸ hxS) hu
              · have hd := hstep3 h3; subst hd
                exact ⟨u, hu, hrest3.trans (Relation.TransGen.head h1
                  (Relation.TransGen.head h2 (Relation.TransGen.single h3)))⟩
        · exact ⟨x, hxS, hr⟩
      | inr br =>
        cases br with
        | false =>
          rcases transGen_cases_head hr with h1 | ⟨c, h1, hrest⟩
          · exact absurd (hstep2 h1) (by simp)
          · have hc := hstep2 h1; subst hc
            rcases transGen_cases_head hrest with h2 | ⟨d, h2, hrest2⟩
            · exact absurd (hstep3 h2) (by simp)
            · have hd := hstep3 h2; subst hd
              exact ⟨u, hu, hrest2.trans (Relation.TransGen.head h1 (Relation.TransGen.single h2))⟩
        | true =>
          rcases transGen_cases_head hr with h1 | ⟨d, h1, hrest⟩
          · exact absurd (hstep3 h1) (by simp)
          · have hd := hstep3 h1; subst hd
            exact ⟨u, hu, hrest.trans (Relation.TransGen.single h1)⟩
    obtain ⟨x, hxS, hxx⟩ := hcycle_u hz
    have hres := hmain hxS hxx
    simp only [hxS, ↓reduceIte] at hres
    exact hacyc x hres
  · intro hacyc' x hx
    have hbridge_v : ∀ {v}, v ∈ S → α v = true →
        α w = true ∧ fwd α (.inl v) = true ∧
        fwd α (.inr false) = true ∧ fwd α (.inr true) = true := by
      intro v hv hαv
      have h' := hα_S v hv
      rw [hαv, eq_comm, Bool.and_eq_true] at h'
      have hA : fwd α (.inr false) = true := by
        have hvA := (isValidAt_iff G' (fwd α) (.inr false)).mp
          ((isValidEval_iff G' (fwd α)).mp hval' (.inr false)) (hin_inr false)
        simp only [G', factorCircuit] at hvA
        exact hvA.mpr ⟨.inl v, hv, h'.2⟩
      have hB : fwd α (.inr true) = true := by
        have hvB := (isValidAt_iff G' (fwd α) (.inr true)).mp
          ((isValidEval_iff G' (fwd α)).mp hval' (.inr true)) (hin_inr true)
        simp only [G', factorCircuit, GateType.swap_or] at hvB
        refine hvB.mpr ?_
        rintro (y | b) hy
        · subst hy; rw [hfwd_notS α hw]; exact h'.1
        · cases b with
          | false => exact hA
          | true => cases hy
      exact ⟨h'.1, h'.2, hA, hB⟩
    have hx_notS : ∃ y, y ∉ S ∧ Relation.TransGen (G.inducedEdge α) y y := by
      by_cases hxS : x ∈ S
      · rcases transGen_cases_head hx with h1 | ⟨b, h1, hrest⟩
        · exact absurd (hsole x hxS x ((inducedEdge_iff G α).mp h1).2.2 ▸ hxS) hu
        · have hbu : b = u := hsole x hxS b ((inducedEdge_iff G α).mp h1).2.2
          exact ⟨u, hu, (hbu ▸ hrest).tail (hbu ▸ h1)⟩
      · exact ⟨x, hxS, hx⟩
    obtain ⟨y, hyS, hyy⟩ := hx_notS
    have hlift : ∀ {z}, Relation.TransGen (G.inducedEdge α) y z →
        if z ∈ S then Relation.TransGen (G'.inducedEdge (fwd α)) (.inl y) (.inr true)
        else Relation.TransGen (G'.inducedEdge (fwd α)) (.inl y) (.inl z) := by
      intro z h
      induction h with
      | @single z' h1 =>
        have h1' := (inducedEdge_iff G α).mp h1
        by_cases hzS : z' ∈ S
        · simp only [hzS, ↓reduceIte]
          obtain ⟨hαw, hαz', hA, hB⟩ := hbridge_v hzS h1'.2.1
          by_cases hyw : y = w
          · exact Relation.TransGen.single ((inducedEdge_iff G' (fwd α)).mpr
              ⟨by rw [hyw, hfwd_notS α hw]; exact hαw, hB, hyw⟩)
          · exact Relation.TransGen.head
              ((inducedEdge_iff G' (fwd α)).mpr ⟨by rw [hfwd_notS α hyS]; exact h1'.1, hαz',
                ⟨h1'.2.2, fun ⟨heq, _⟩ ↦ hyw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hzS)⟩⟩)
              (Relation.TransGen.head ((inducedEdge_iff G' (fwd α)).mpr ⟨hαz', hA, hzS⟩)
                (Relation.TransGen.single ((inducedEdge_iff G' (fwd α)).mpr ⟨hA, hB, trivial⟩)))
        · simp only [hzS, ↓reduceIte]
          exact Relation.TransGen.single ((inducedEdge_iff G' (fwd α)).mpr
            ⟨by rw [hfwd_notS α hyS]; exact h1'.1,
             by rw [hfwd_notS α hzS]; exact h1'.2.1,
             ⟨h1'.2.2, fun ⟨_, h⟩ ↦ hzS h, fun ⟨h, _⟩ ↦ hyS h⟩⟩)
      | @tail c d hprev h1 ih =>
        have h1' := (inducedEdge_iff G α).mp h1
        by_cases hcS : c ∈ S
        · simp only [hcS, ↓reduceIte] at ih
          have hdu : d = u := hsole c hcS d h1'.2.2
          subst hdu
          simp only [hu, ↓reduceIte]
          obtain ⟨_, _, _, hB⟩ := hbridge_v hcS h1'.1
          exact ih.tail ((inducedEdge_iff G' (fwd α)).mpr
            ⟨hB, by rw [hfwd_notS α hu]; exact h1'.2.1, rfl⟩)
        · simp only [hcS, ↓reduceIte] at ih
          by_cases hdS : d ∈ S
          · simp only [hdS, ↓reduceIte]
            obtain ⟨hαw, hαd', hA, hB⟩ := hbridge_v hdS h1'.2.1
            by_cases hcw : c = w
            · exact ih.tail ((inducedEdge_iff G' (fwd α)).mpr
                ⟨by rw [hcw, hfwd_notS α hw]; exact hαw, hB, hcw⟩)
            · exact ((ih.tail ((inducedEdge_iff G' (fwd α)).mpr
                ⟨by rw [hfwd_notS α hcS]; exact h1'.1, hαd',
                 ⟨h1'.2.2, fun ⟨heq, _⟩ ↦ hcw heq, fun ⟨_, heq⟩ ↦ hu (heq ▸ hdS)⟩⟩)).tail
                ((inducedEdge_iff G' (fwd α)).mpr ⟨hαd', hA, hdS⟩)).tail
                ((inducedEdge_iff G' (fwd α)).mpr ⟨hA, hB, trivial⟩)
          · simp only [hdS, ↓reduceIte]
            exact ih.tail ((inducedEdge_iff G' (fwd α)).mpr
              ⟨by rw [hfwd_notS α hcS]; exact h1'.1,
               by rw [hfwd_notS α hdS]; exact h1'.2.1,
               ⟨h1'.2.2, fun ⟨_, h⟩ ↦ hdS h, fun ⟨h, _⟩ ↦ hcS h⟩⟩)
    have hres := hlift hyy
    simp only [hyS, ↓reduceIte] at hres
    exact hacyc' (.inl y) hres

/-- **Proposition 4.1, Rule 5 (primary AND-over-OR form, `main.tex:331`)**: factoring
`g(u) = AND`, `g(v) = OR` (`v ∈ S`) into `a = AND`, `b = OR` gives an exact cost- and
acyclicity-preserving bijection on valid and satisfying evaluations under the sharp local
conditions plus absence of directed feedback from `u` to `S`. -/
theorem rule5_primary_factor_equiv (G : WeightedCircuit V) {w u : V} {S : Set V}
    (hS : S.Nonempty) (hw : w ∉ S) (hu : u ∉ S)
    (hAdj_wv : ∀ v ∈ S, G.graph.Adj w v) (hAdj_vu : ∀ v ∈ S, G.graph.Adj v u)
    (hgate_u : G.gate u = .and) (hgate_S : ∀ v ∈ S, G.gate v = .or)
    (hnot_out : ∀ v ∈ S, v ∉ G.outputs)
    (hsole : ∀ v ∈ S, ∀ z, G.graph.Adj v z → z = u)
    (hother : ∀ v ∈ S, ∃ x, x ≠ w ∧ G.graph.Adj x v)
    (hno_fb : ∀ v ∈ S, ¬ Relation.ReflTransGen G.graph.Adj u v) :
    let G' := G.factorCircuit w u S .and
    let fwd := G.factorFwdEval w S .and
    let bwd := factorBwdEval w S .and
    (∀ α, G.IsValidEval α → bwd (fwd α) = α) ∧
    (∀ α', G'.IsValidEval α' → fwd (bwd α') = α') ∧
    (∀ α, G.IsValidEval α → G'.IsValidEval (fwd α)) ∧
    (∀ α', G'.IsValidEval α' → G.IsValidEval (bwd α')) ∧
    (∀ α, G.Satisfies α ↔ G'.Satisfies (fwd α)) ∧
    (∀ α, G.IsValidEval α → (G.IsAcyclicEval α ↔ G'.IsAcyclicEval (fwd α))) ∧
    (∀ [Fintype V] (α : V → Bool), G.evalCost α = G'.evalCost (fwd α)) := by
  classical
  intro G' fwd bwd
  obtain ⟨_, _, hfg, hgf, hfwd_val, hbwd_val, hsat_iff, hcost_eq⟩ :=
    factorCircuit_core G hS hw hu hAdj_wv hAdj_vu hgate_u hgate_S hnot_out hsole hother
  have hfwd_notS : ∀ (α : V → Bool) {x}, x ∉ S → fwd α (.inl x) = α x := fun α _ hx ↦ by
    simp [fwd, factorFwdEval, hx]
  have hG'_to_G : ∀ {x y : V},
      Relation.ReflTransGen G'.graph.Adj (.inl x) (.inl y) →
      Relation.ReflTransGen G.graph.Adj x y := by
    obtain ⟨v₀, hv₀⟩ := hS
    let φ : V ⊕ Bool → V := fun z ↦ match z with | .inl a => a | .inr _ => u
    have hstep : ∀ p q, G'.graph.Adj p q → Relation.ReflTransGen G.graph.Adj (φ p) (φ q) := by
      rintro (a | ba) (b | bb) hab
      · exact Relation.ReflTransGen.single hab.1
      · cases bb with
        | false => exact Relation.ReflTransGen.single (hAdj_vu a hab)
        | true =>
          have haw : a = w := hab
          change Relation.ReflTransGen G.graph.Adj a u
          rw [haw]
          exact Relation.ReflTransGen.head (hAdj_wv v₀ hv₀)
            (Relation.ReflTransGen.single (hAdj_vu v₀ hv₀))
      · cases ba with
        | false => cases hab
        | true =>
          have hbu : b = u := hab
          change Relation.ReflTransGen G.graph.Adj u b
          rw [hbu]
      · exact Relation.ReflTransGen.refl
    have hφ : ∀ {p q}, Relation.ReflTransGen G'.graph.Adj p q →
        Relation.ReflTransGen G.graph.Adj (φ p) (φ q) := by
      intro p q hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h1 ih => exact ih.trans (hstep _ _ h1)
    intro x y h
    exact hφ h
  have hno_G'_cycle_b : ¬ Relation.TransGen G'.graph.Adj (.inr true) (.inr true) := by
    intro h
    rcases transGen_cases_head h with h1 | ⟨p, h1, hrest⟩
    · cases h1
    · have hp : p = .inl u := by
        cases p with
        | inl _ => exact congrArg Sum.inl h1
        | inr b => cases b <;> cases h1
      subst hp
      cases hrest with
      | single h2 =>
        have huw : u = w := h2
        obtain ⟨v₀, hv₀⟩ := hS
        exact hno_fb v₀ hv₀ (huw ▸ Relation.ReflTransGen.single (hAdj_wv v₀ hv₀))
      | @tail q _ hmid h2 =>
        cases q with
        | inl y =>
          have hyw : y = w := h2
          obtain ⟨v₀, hv₀⟩ := hS
          have huw := hG'_to_G hmid.to_reflTransGen
          exact hno_fb v₀ hv₀ (huw.tail (hyw ▸ hAdj_wv v₀ hv₀))
        | inr b =>
          cases b with
          | true => cases h2
          | false =>
            cases hmid with
            | single h3 => exact hu h3
            | @tail r _ hmid2 h3 =>
              cases r with
              | inr b' => cases b' <;> cases h3
              | inl v =>
                have hvS : v ∈ S := h3
                cases hmid2 with
                | single h4 =>
                  exact hno_fb v hvS (Relation.ReflTransGen.single h4.1)
                | @tail s _ hmid3 h4 =>
                  cases s with
                  | inr b' =>
                    cases b' with
                    | false => cases h4
                    | true => exact hu (h4 ▸ hvS)
                  | inl x =>
                    have hux := hG'_to_G hmid3.to_reflTransGen
                    exact hno_fb v hvS (hux.tail h4.1)
  have hno_G'_cycle_a : ¬ Relation.TransGen G'.graph.Adj (.inr false) (.inr false) := by
    intro h
    rcases transGen_cases_head h with h1 | ⟨p, h1, hrest⟩
    · cases h1
    · have hp : p = .inr true := by
        cases p with
        | inl _ => cases h1
        | inr b => cases b with | false => cases h1 | true => rfl
      subst hp
      exact hno_G'_cycle_b (hrest.tail h1)
  have hno_G'_cycle_S : ∀ v ∈ S, ¬ Relation.TransGen G'.graph.Adj (.inl v) (.inl v) := by
    intro v hv h
    rcases transGen_cases_head h with h1 | ⟨p, h1, hrest⟩
    · exact hu (hsole v hv v h1.1 ▸ hv)
    · have hp : p = .inr false := by
        cases p with
        | inl y => exact absurd (hsole v hv y h1.1) (fun heq ↦ h1.2.2 ⟨hv, heq⟩)
        | inr b => cases b with | false => rfl | true => exact absurd (h1 ▸ hv) hw
      subst hp
      exact hno_G'_cycle_a (hrest.tail h1)
  refine ⟨hfg, hgf, hfwd_val, hbwd_val, hsat_iff, fun α _ ↦ ?_, hcost_eq⟩
  rw [isAcyclicEval_iff, isAcyclicEval_iff]
  constructor
  · intro hacyc z hz
    have hstay : ∀ {p q}, Relation.ReflTransGen (G'.inducedEdge (fwd α)) z p →
        G'.inducedEdge (fwd α) p q →
        Relation.ReflTransGen (G'.inducedEdge (fwd α)) q z →
        ∃ x y, p = .inl x ∧ q = .inl y ∧ x ∉ S ∧ y ∉ S ∧ G.inducedEdge α x y := by
      intro p q hzp hpq hqz
      have hcycle_p : Relation.TransGen G'.graph.Adj p p :=
        Relation.TransGen.mono (fun _ _ h ↦ ((inducedEdge_iff G' (fwd α)).mp h).2.2) p p
          (Relation.TransGen.head' hpq (hqz.trans hzp))
      have hcycle_q : Relation.TransGen G'.graph.Adj q q :=
        Relation.TransGen.mono (fun _ _ h ↦ ((inducedEdge_iff G' (fwd α)).mp h).2.2) q q
          (Relation.TransGen.tail' (hqz.trans hzp) hpq)
      have hnot_bad : ∀ r, Relation.TransGen G'.graph.Adj r r → ∃ x, r = .inl x ∧ x ∉ S := by
        rintro (x | b) hr
        · exact ⟨x, rfl, fun hxS ↦ hno_G'_cycle_S x hxS hr⟩
        · cases b with
          | false => exact absurd hr hno_G'_cycle_a
          | true => exact absurd hr hno_G'_cycle_b
      obtain ⟨x, rfl, hxS⟩ := hnot_bad p hcycle_p
      obtain ⟨y, rfl, hyS⟩ := hnot_bad q hcycle_q
      obtain ⟨hpq1, hpq2, hpq3⟩ := (inducedEdge_iff G' (fwd α)).mp hpq
      exact ⟨x, y, rfl, rfl, hxS, hyS, (inducedEdge_iff G α).mpr
        ⟨(hfwd_notS α hxS).symm.trans hpq1, (hfwd_notS α hyS).symm.trans hpq2, hpq3.1⟩⟩
    have hnot_z : ∃ x, z = .inl x ∧ x ∉ S := by
      have hz' := Relation.TransGen.mono
        (fun _ _ h ↦ ((inducedEdge_iff G' (fwd α)).mp h).2.2) z z hz
      cases z with
      | inl x => exact ⟨x, rfl, fun hxS ↦ hno_G'_cycle_S x hxS hz'⟩
      | inr b =>
        cases b with
        | false => exact absurd hz' hno_G'_cycle_a
        | true => exact absurd hz' hno_G'_cycle_b
    obtain ⟨x, rfl, hxS⟩ := hnot_z
    have hlift : ∀ {p q}, Relation.ReflTransGen (G'.inducedEdge (fwd α)) (.inl x) p →
        Relation.TransGen (G'.inducedEdge (fwd α)) p q →
        Relation.ReflTransGen (G'.inducedEdge (fwd α)) q (.inl x) →
        ∃ a b, p = .inl a ∧ q = .inl b ∧ Relation.TransGen (G.inducedEdge α) a b := by
      intro p q hxp hpq hqx
      induction hpq with
      | single h1 =>
        obtain ⟨a, b, rfl, rfl, _, _, he⟩ := hstay hxp h1 hqx
        exact ⟨a, b, rfl, rfl, Relation.TransGen.single he⟩
      | @tail c d hprev h1 ih =>
        obtain ⟨a, c', rfl, rfl, htr⟩ := ih (Relation.ReflTransGen.head h1 hqx)
        obtain ⟨c'', d', hc, rfl, _, _, he⟩ :=
          hstay (hxp.trans hprev.to_reflTransGen) h1 hqx
        cases hc
        exact ⟨a, d', rfl, rfl, htr.tail he⟩
    obtain ⟨a, b, ha, hb, htr⟩ :=
      hlift Relation.ReflTransGen.refl hz Relation.ReflTransGen.refl
    cases ha; cases hb
    exact hacyc x htr
  · intro hacyc' x hx
    have hnotS_cyc : ∀ z, Relation.TransGen (G.inducedEdge α) z z → z ∉ S := by
      intro z hz hzS
      have hz' := Relation.TransGen.mono (fun _ _ h ↦ ((inducedEdge_iff G α).mp h).2.2) z z hz
      rcases transGen_cases_head hz' with h1 | ⟨b, h1, hrest⟩
      · exact hu (hsole z hzS z h1 ▸ hzS)
      · have hbu : b = u := hsole z hzS b h1
        subst hbu
        exact hno_fb z hzS hrest.to_reflTransGen
    have hlift : ∀ {p q}, Relation.ReflTransGen (G.inducedEdge α) x p →
        Relation.TransGen (G.inducedEdge α) p q →
        Relation.ReflTransGen (G.inducedEdge α) q x →
        Relation.TransGen (G'.inducedEdge (fwd α)) (.inl p) (.inl q) := by
      intro p q hxp hpq hqx
      induction hpq with
      | @single q' h1 =>
        have hpS : p ∉ S := hnotS_cyc p (Relation.TransGen.head' h1 (hqx.trans hxp))
        have hqS : q' ∉ S := hnotS_cyc q' (Relation.TransGen.tail' (hqx.trans hxp) h1)
        have h1' := (inducedEdge_iff G α).mp h1
        exact Relation.TransGen.single ((inducedEdge_iff G' (fwd α)).mpr
          ⟨by rw [hfwd_notS α hpS]; exact h1'.1,
           by rw [hfwd_notS α hqS]; exact h1'.2.1,
           ⟨h1'.2.2, fun ⟨_, h⟩ ↦ hqS h, fun ⟨h, _⟩ ↦ hpS h⟩⟩)
      | @tail c d hprev h1 ih =>
        have hcS : c ∉ S := hnotS_cyc c
          (Relation.TransGen.head' h1 (hqx.trans (hxp.trans hprev.to_reflTransGen)))
        have hdS : d ∉ S := hnotS_cyc d
          (Relation.TransGen.tail' (hqx.trans (hxp.trans hprev.to_reflTransGen)) h1)
        have h1' := (inducedEdge_iff G α).mp h1
        exact (ih (Relation.ReflTransGen.head h1 hqx)).tail ((inducedEdge_iff G' (fwd α)).mpr
          ⟨by rw [hfwd_notS α hcS]; exact h1'.1,
           by rw [hfwd_notS α hdS]; exact h1'.2.1,
           ⟨h1'.2.2, fun ⟨_, h⟩ ↦ hdS h, fun ⟨h, _⟩ ↦ hcS h⟩⟩)
    exact hacyc' (.inl x) (hlift Relation.ReflTransGen.refl hx Relation.ReflTransGen.refl)

end WeightedCircuit

end Papers.arxiv_2408_17042
