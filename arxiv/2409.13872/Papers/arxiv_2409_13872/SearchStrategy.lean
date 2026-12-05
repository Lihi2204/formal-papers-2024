module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Liam Verter, Tomas Petricek, "Don't
   Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
   Programming Language Theory", arXiv:2409.13872, https://arxiv.org/abs/2409.13872. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2409_13872.MetaFormula

/-!
# Goal-Directed Automatic Proof Search Strategy (Section 3)

Formalizes the five-case automatic proof-search strategy specified in Section 3
(`main.tex:486–511`) of Verter and Petricek (`arXiv:2409.13872`):

1. **Literal goal** (`main.tex:494–499`): unify against the active context `Γ`, against a
   rule schema in `env.rules` (recursively solving premises), or against a named theorem in
   `env.theorems` (peeling leading `∀` and `⇒`).
2. **Conjunction / disjunction** (`main.tex:501`): split conjunction threading unification
   substitutions, or try either disjunct.
3. **Implication** (`main.tex:503`): move the antecedent into the local scope and search the
   consequent.
4. **Existential** (`main.tex:505`): instantiate with a fresh unification metavariable.
5. **Universal** (`main.tex:507`): apply structural induction (when an inductive datatype
   signature is active) or universal introduction with eigen-variable freshness checking.

## Main definitions

- `Papers.arxiv_2409_13872.autoSearch`: fuel-bounded five-case automatic search strategy.
- `Papers.arxiv_2409_13872.proveAuto`: top-level `prove` command on rigid sequents `(Γ, φ)`.

## Main results

- `Papers.arxiv_2409_13872.autoSearch_sound`: soundness of `autoSearch` with full
  rigid/metavariable hygiene under arbitrary quantifier alternations.
- `Papers.arxiv_2409_13872.proveAuto_sound`: whenever `proveAuto env ind fuel Γ φ = true`,
  the sequent `(Γ, φ)` is derivable in `FOND env ind`.
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

universe u v

section SearchHelpers

variable {L : Language.{u, v}}

/-- Check eigen-variable freshness: no metavariable `< nm` is bound by `σ` to a term
mentioning rigid variable `c`. -/
@[expose] def eigenFreshCheck (c nm : ℕ) (σ : Subst L ℕ) : Bool :=
  (List.range nm).all fun m => !rigidOccurs c (applySubst σ (.var (.inr m)))

/-- Sequentially solve a list of subgoals threading substitutions, given a single-goal
search routine `searchOne`. -/
@[expose] def searchGoalList
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (nr : ℕ) (nm : ℕ) (Γ : List (MFormula L)) (goals : List (MFormula L)) :
    Option (Subst L ℕ × ℕ) :=
  match goals with
  | [] => some ([], nm)
  | g :: gs =>
      match searchOne nr nm Γ g with
      | none => none
      | some (σ₁, nm₁) =>
          let Γ₁ := Γ.map (applySubstFormula σ₁)
          let gs₁ := gs.map (applySubstFormula σ₁)
          match searchGoalList searchOne nr nm₁ Γ₁ gs₁ with
          | none => none
          | some (σ₂, nm₂) => some (σ₁ ++ σ₂, nm₂)
termination_by goals.length
decreasing_by
  simp

@[simp]
theorem searchGoalList_nil
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (nr nm : ℕ) (Γ : List (MFormula L)) :
    searchGoalList searchOne nr nm Γ [] = some ([], nm) := by
  simp [searchGoalList]

theorem searchGoalList_cons
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (nr nm : ℕ) (Γ : List (MFormula L)) (g : MFormula L) (gs : List (MFormula L)) :
    searchGoalList searchOne nr nm Γ (g :: gs) =
      match searchOne nr nm Γ g with
      | none => none
      | some (σ₁, nm₁) =>
          match searchGoalList searchOne nr nm₁ (Γ.map (applySubstFormula σ₁))
              (gs.map (applySubstFormula σ₁)) with
          | none => none
          | some (σ₂, nm₂) => some (σ₁ ++ σ₂, nm₂) := by
  simp [searchGoalList]

/-- Strengthening `SubstBelow (nr + 1) nm nm'` to `SubstBelow nr nm nm'` via
`eigenFreshCheck`. -/
private theorem substBelow_of_eigenFreshCheck {nr nm nm' : ℕ} {σ : Subst L ℕ}
    (hsub : SubstBelow (nr + 1) nm nm' σ) (hchk : eigenFreshCheck nr nm σ = true) :
    SubstBelow nr nm nm' σ := by
  simp only [eigenFreshCheck, List.all_eq_true, Bool.not_eq_true'] at hchk
  exact hsub.of_not_rigidOccurs (fun m hm => hchk m (List.mem_range.mpr hm))

/-- Grounding a formula with `FormulaMetaBelow nm` under the clipped composition
equals grounding after `applySubstFormula (σ₁ ++ σ₂)`. -/
private theorem groundFormula_clip_compose {nm : ℕ} {σ₁ σ₂ : Subst L ℕ}
    {g : ℕ → L.Term ℕ} {φ : MFormula L} (hφ : FormulaMetaBelow nm (applySubstFormula σ₁ φ)) :
    groundFormula
        (fun m => if m < nm then groundTerm g (applySubst σ₂ (.var (.inr m))) else g m)
        (applySubstFormula σ₁ φ) =
      groundFormula g (applySubstFormula (σ₁ ++ σ₂) φ) := by
  rw [← applySubstFormula_append, groundFormula_applySubstFormula g σ₂]
  refine groundFormula_congr_of_metaBelow ?_ hφ
  intro m hm
  simp [hm]

/-- Soundness specification for a single-goal search callback `searchOne`. -/
private def SearchOneSound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ)) : Prop :=
  ∀ {nr nm nm' : ℕ} {Γ : List (MFormula L)} {goal : MFormula L} {σ : Subst L ℕ},
    searchOne nr nm Γ goal = some (σ, nm') →
    (∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ) →
    FormulaRigidBelow nr goal → FormulaMetaBelow nm goal →
    nm ≤ nm' ∧ SubstBelow nr nm nm' σ ∧
      ∀ g : ℕ → L.Term ℕ, GroundingBelow nr g →
        InferenceSystem.DerivableIn (FOND env ind)
          (Γ.map (fun γ => groundFormula g (applySubstFormula σ γ)),
            groundFormula g (applySubstFormula σ goal))

/-- Soundness of `searchGoalList` given soundness of `searchOne`. -/
private theorem searchGoalList_sound {env : TheoryEnv L} {ind : Option (InductiveNatSig L)}
    {searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ)}
    (hOne : SearchOneSound env ind searchOne) {nr : ℕ}
    (goals : List (MFormula L)) {nm nm' : ℕ} {Γ : List (MFormula L)} {σ : Subst L ℕ}
    (h : searchGoalList searchOne nr nm Γ goals = some (σ, nm'))
    (hΓ : ∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ)
    (hgoals : ∀ q ∈ goals, FormulaRigidBelow nr q ∧ FormulaMetaBelow nm q) :
    nm ≤ nm' ∧ SubstBelow nr nm nm' σ ∧
      ∀ g : ℕ → L.Term ℕ, GroundingBelow nr g →
        ∀ q ∈ goals,
          InferenceSystem.DerivableIn (FOND env ind)
            (Γ.map (fun γ => groundFormula g (applySubstFormula σ γ)),
              groundFormula g (applySubstFormula σ q)) := by
  match goals with
  | [] =>
      simp only [searchGoalList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, substBelow_nil nr nm, fun _ _ _ hq => False.elim (List.not_mem_nil hq)⟩
  | q :: qs =>
      simp only [searchGoalList] at h
      cases h1 : searchOne nr nm Γ q with
      | none => simp [h1] at h
      | some res1 =>
          rcases res1 with ⟨σ₁, nm₁⟩
          simp only [h1] at h
          have hq := hgoals q List.mem_cons_self
          obtain ⟨hle1, hsub1, hder1⟩ := hOne h1 hΓ hq.1 hq.2
          have hΓ₁ : ∀ γ ∈ Γ.map (applySubstFormula σ₁),
              FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm₁ γ := by
            intro γ hγ
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact applySubstFormula_below hsub1 (hΓ γ₀ hγ₀).1 (hΓ γ₀ hγ₀).2
          have hqs₁ : ∀ p ∈ qs.map (applySubstFormula σ₁),
              FormulaRigidBelow nr p ∧ FormulaMetaBelow nm₁ p := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
            have hp0 := hgoals p₀ (List.mem_cons_of_mem _ hp₀)
            exact applySubstFormula_below hsub1 hp0.1 hp0.2
          cases h2 : searchGoalList searchOne nr nm₁ (Γ.map (applySubstFormula σ₁))
              (qs.map (applySubstFormula σ₁)) with
          | none => simp [h2] at h
          | some res2 =>
              rcases res2 with ⟨σ₂, nm₂⟩
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hle2, hsub2, hder2⟩ :=
                searchGoalList_sound hOne (qs.map (applySubstFormula σ₁)) h2 hΓ₁ hqs₁
              refine ⟨le_trans hle1 hle2, substBelow_append hsub1 hsub2, fun g hg p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hmem
              · let g₁ : ℕ → L.Term ℕ :=
                  fun m => if m < nm₁ then groundTerm g (applySubst σ₂ (.var (.inr m))) else g m
                have hg₁ : GroundingBelow nr g₁ := hg.compose_subst hsub2
                have hd := hder1 g₁ hg₁
                have hctx : Γ.map (fun γ => groundFormula g₁ (applySubstFormula σ₁ γ)) =
                    Γ.map (fun γ => groundFormula g (applySubstFormula (σ₁ ++ σ₂) γ)) := by
                  refine List.map_congr_left fun γ hγ => ?_
                  exact groundFormula_clip_compose
                    (applySubstFormula_below hsub1 (hΓ γ hγ).1 (hΓ γ hγ).2).2
                have hgoal : groundFormula g₁ (applySubstFormula σ₁ p) =
                    groundFormula g (applySubstFormula (σ₁ ++ σ₂) p) :=
                  groundFormula_clip_compose (applySubstFormula_below hsub1 hq.1 hq.2).2
                rw [hctx, hgoal] at hd
                exact hd
              · have hd := hder2 g hg (applySubstFormula σ₁ p) (List.mem_map.mpr ⟨p, hmem, rfl⟩)
                simpa only [List.map_map, Function.comp_def, applySubstFormula_append] using hd
termination_by goals.length
decreasing_by
  simp

end SearchHelpers

section AutoSearch

variable {L : Language.{u, v}}
  [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]

/-- Try unifying a literal `goal` against each formula in `Γ` (`main.tex:496`). -/
@[expose] def tryEnvMatch (unifyBudget : ℕ) (goal : MFormula L) :
    List (MFormula L) → Option (Subst L ℕ)
  | [] => none
  | γ :: rest =>
      match unifyLit unifyBudget γ goal with
      | some σ => some σ
      | none => tryEnvMatch unifyBudget goal rest

/-- Try applying each rule schema in `rs` whose conclusion unifies with `litGoal`, solving
its instantiated premises via `searchOne` (`main.tex:497`). -/
@[expose] def tryRuleSchemas
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L) :
    List (RuleSchema L) → Option (Subst L ℕ × ℕ)
  | [] => none
  | r :: rs =>
      let nm1 := nm + ruleVarSpan r
      let concl := freshenRuleFormula nm r.conclusion
      match unifyLit uFuel concl litGoal with
      | none => tryRuleSchemas searchOne uFuel nr nm Γ litGoal rs
      | some σ₀ =>
          let prems := r.premises.map fun p => applySubstFormula σ₀ (freshenRuleFormula nm p)
          let Γ₀ := Γ.map (applySubstFormula σ₀)
          match searchGoalList searchOne nr nm1 Γ₀ prems with
          | some (σ₁, nm₂) => some (σ₀ ++ σ₁, nm₂)
          | none => tryRuleSchemas searchOne uFuel nr nm Γ litGoal rs

/-- Try applying each named theorem in `ts` (peeling leading `∀` and `⇒`) whose conclusion
unifies with `litGoal`, solving its premises via `searchOne` (`main.tex:498`). -/
@[expose] def tryNamedTheorems
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L) :
    List (NamedTheorem L) → Option (Subst L ℕ × ℕ)
  | [] => none
  | t :: ts =>
      let (prems, head, nm1) := peelTheorem nm t.formula.openClosed
      match unifyLit uFuel head litGoal with
      | none => tryNamedTheorems searchOne uFuel nr nm Γ litGoal ts
      | some σ₀ =>
          let prems' := prems.map (applySubstFormula σ₀)
          let Γ₀ := Γ.map (applySubstFormula σ₀)
          match searchGoalList searchOne nr nm1 Γ₀ prems' with
          | some (σ₁, nm₂) => some (σ₀ ++ σ₁, nm₂)
          | none => tryNamedTheorems searchOne uFuel nr nm Γ litGoal ts

/-- Five-case goal-directed proof search strategy (`main.tex:493–508`) with fuel `fuel`.
Returns `some (σ, nextMeta')` when `goal` is proved under `Γ` producing substitution `σ`. -/
@[expose] def autoSearch (env : TheoryEnv L) (ind : Option (InductiveNatSig L)) :
    ℕ → ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, nr, nm, Γ, goal =>
      let recSearch := autoSearch env ind fuel
      match goal with
      | .lit R ts =>
          let litGoal := FOFormula.lit R ts
          let uFuel := fuel + 16
          match tryEnvMatch uFuel litGoal Γ with
          | some σ => some (σ, nm)
          | none =>
              match tryRuleSchemas recSearch uFuel nr nm Γ litGoal env.rules with
              | some res => some res
              | none => tryNamedTheorems recSearch uFuel nr nm Γ litGoal env.theorems
      | .and φ ψ =>
          match recSearch nr nm Γ φ with
          | none => none
          | some (σ₁, nm₁) =>
              let Γ₁ := Γ.map (applySubstFormula σ₁)
              let ψ₁ := applySubstFormula σ₁ ψ
              match recSearch nr nm₁ Γ₁ ψ₁ with
              | none => none
              | some (σ₂, nm₂) => some (σ₁ ++ σ₂, nm₂)
      | .or φ ψ =>
          match recSearch nr nm Γ φ with
          | some res => some res
          | none => recSearch nr nm Γ ψ
      | .imp φ ψ => recSearch nr nm (φ :: Γ) ψ
      | .ex φ => recSearch nr (nm + 1) Γ (φ.openBound (.var (.inr nm)))
      | .all φ =>
          match ind with
          | some sig =>
              match recSearch nr nm Γ (φ.openBound sig.zeroTerm) with
              | none => none
              | some (σ₀, nm₀) =>
                  let Γ₀ := Γ.map (applySubstFormula σ₀)
                  let φ₀ := applySubstFormula σ₀ φ
                  let ih := φ₀.openBound (.var (.inl nr))
                  let stepGoal := φ₀.openBound (sig.succTerm (.var (.inl nr)))
                  match recSearch (nr + 1) nm₀ (ih :: Γ₀) stepGoal with
                  | none => none
                  | some (σ₁, nm₁) =>
                      if eigenFreshCheck nr nm₀ σ₁ then
                        some (σ₀ ++ σ₁, nm₁)
                      else none
          | none =>
              match recSearch (nr + 1) nm Γ (φ.openBound (.var (.inl nr))) with
              | none => none
              | some (σ, nm₁) =>
                  if eigenFreshCheck nr nm σ then
                    some (σ, nm₁)
                  else none

/-- Top-level `prove` command (`main.tex:360, 373, 384, 423`): runs `autoSearch` on a rigid
sequent `(Γ, goal)` starting strictly above all occurring rigid variables and `0`. -/
@[expose] def proveAuto (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (fuel : ℕ) (Γ : List (FOFormula L ℕ 0)) (goal : FOFormula L ℕ 0) : Bool :=
  let nr := max (nextRigidOfCtx Γ) (nextRigidOfFormula goal) + 1
  (autoSearch env ind fuel nr 0 (Γ.map liftRigidFormula) (liftRigidFormula goal)).isSome

@[simp]
theorem tryEnvMatch_nil (uFuel : ℕ) (goal : MFormula L) :
    tryEnvMatch uFuel goal [] = none := rfl

theorem tryEnvMatch_cons (uFuel : ℕ) (goal γ : MFormula L) (rest : List (MFormula L)) :
    tryEnvMatch uFuel goal (γ :: rest) =
      match unifyLit uFuel γ goal with
      | some σ => some σ
      | none => tryEnvMatch uFuel goal rest := rfl

@[simp]
theorem tryRuleSchemas_nil
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L) :
    tryRuleSchemas searchOne uFuel nr nm Γ litGoal [] = none := rfl

theorem tryRuleSchemas_cons
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L)
    (r : RuleSchema L) (rs : List (RuleSchema L)) :
    tryRuleSchemas searchOne uFuel nr nm Γ litGoal (r :: rs) =
      match unifyLit uFuel (freshenRuleFormula nm r.conclusion) litGoal with
      | none => tryRuleSchemas searchOne uFuel nr nm Γ litGoal rs
      | some σ₀ =>
          match searchGoalList searchOne nr (nm + ruleVarSpan r) (Γ.map (applySubstFormula σ₀))
              (r.premises.map fun p => applySubstFormula σ₀ (freshenRuleFormula nm p)) with
          | some (σ₁, nm₂) => some (σ₀ ++ σ₁, nm₂)
          | none => tryRuleSchemas searchOne uFuel nr nm Γ litGoal rs := rfl

@[simp]
theorem tryNamedTheorems_nil
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L) :
    tryNamedTheorems searchOne uFuel nr nm Γ litGoal [] = none := rfl

theorem tryNamedTheorems_cons
    (searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ))
    (uFuel nr nm : ℕ) (Γ : List (MFormula L)) (litGoal : MFormula L)
    (t : NamedTheorem L) (ts : List (NamedTheorem L)) :
    tryNamedTheorems searchOne uFuel nr nm Γ litGoal (t :: ts) =
      let (prems, head, nm1) := peelTheorem nm t.formula.openClosed
      match unifyLit uFuel head litGoal with
      | none => tryNamedTheorems searchOne uFuel nr nm Γ litGoal ts
      | some σ₀ =>
          match searchGoalList searchOne nr nm1 (Γ.map (applySubstFormula σ₀))
              (prems.map (applySubstFormula σ₀)) with
          | some (σ₁, nm₂) => some (σ₀ ++ σ₁, nm₂)
          | none => tryNamedTheorems searchOne uFuel nr nm Γ litGoal ts := rfl

@[simp]
theorem autoSearch_zero (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (nr nm : ℕ) (Γ : List (MFormula L)) (goal : MFormula L) :
    autoSearch env ind 0 nr nm Γ goal = none := rfl

theorem autoSearch_succ_lit (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (fuel nr nm : ℕ) (Γ : List (MFormula L)) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) :
    autoSearch env ind (fuel + 1) nr nm Γ (.lit R ts) =
      match tryEnvMatch (fuel + 16) (.lit R ts) Γ with
      | some σ => some (σ, nm)
      | none =>
          match tryRuleSchemas (autoSearch env ind fuel) (fuel + 16) nr nm Γ (.lit R ts)
              env.rules with
          | some res => some res
          | none => tryNamedTheorems (autoSearch env ind fuel) (fuel + 16) nr nm Γ (.lit R ts)
              env.theorems := rfl

theorem autoSearch_succ_and (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (fuel nr nm : ℕ) (Γ : List (MFormula L)) (φ ψ : MFormula L) :
    autoSearch env ind (fuel + 1) nr nm Γ (.and φ ψ) =
      match autoSearch env ind fuel nr nm Γ φ with
      | none => none
      | some (σ₁, nm₁) =>
          match autoSearch env ind fuel nr nm₁ (Γ.map (applySubstFormula σ₁))
              (applySubstFormula σ₁ ψ) with
          | none => none
          | some (σ₂, nm₂) => some (σ₁ ++ σ₂, nm₂) := rfl

theorem autoSearch_succ_ex (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (fuel nr nm : ℕ) (Γ : List (MFormula L)) (φ : FOFormula L (ℕ ⊕ ℕ) 1) :
    autoSearch env ind (fuel + 1) nr nm Γ (.ex φ) =
      autoSearch env ind fuel nr (nm + 1) Γ (φ.openBound (.var (.inr nm))) := rfl

theorem autoSearch_succ_all_some (env : TheoryEnv L) (sig : InductiveNatSig L)
    (fuel nr nm : ℕ) (Γ : List (MFormula L)) (φ : FOFormula L (ℕ ⊕ ℕ) 1) :
    autoSearch env (some sig) (fuel + 1) nr nm Γ (.all φ) =
      match autoSearch env (some sig) fuel nr nm Γ (φ.openBound sig.zeroTerm) with
      | none => none
      | some (σ₀, nm₀) =>
          let φ₀ := applySubstFormula σ₀ φ
          match autoSearch env (some sig) fuel (nr + 1) nm₀
              (φ₀.openBound (.var (.inl nr)) :: Γ.map (applySubstFormula σ₀))
              (φ₀.openBound (sig.succTerm (.var (.inl nr)))) with
          | none => none
          | some (σ₁, nm₁) =>
              if eigenFreshCheck nr nm₀ σ₁ then some (σ₀ ++ σ₁, nm₁) else none := rfl

/-- `proveAuto` returns `false` whenever the underlying `autoSearch` returns `none`. -/
theorem proveAuto_eq_false_of_autoSearch_none (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) (fuel : ℕ)
    (Γ : List (FOFormula L ℕ 0)) (goal : FOFormula L ℕ 0)
    (h : autoSearch env ind fuel (max (nextRigidOfCtx Γ) (nextRigidOfFormula goal) + 1) 0
      (Γ.map liftRigidFormula) (liftRigidFormula goal) = none) :
    proveAuto env ind fuel Γ goal = false := by
  simp [proveAuto, h]

/-- Helper: `tryEnvMatch` succeeds only when unifying with an element of `Γ`. -/
private theorem tryEnvMatch_spec {uFuel nr nm : ℕ} {goal : MFormula L}
    {Γ : List (MFormula L)} {σ : Subst L ℕ}
    (h : tryEnvMatch uFuel goal Γ = some σ)
    (hΓr : ∀ γ ∈ Γ, FormulaRigidBelow nr γ) (hΓm : ∀ γ ∈ Γ, FormulaMetaBelow nm γ)
    (hgr : FormulaRigidBelow nr goal) (hgm : FormulaMetaBelow nm goal) :
    SubstBelow nr nm nm σ ∧ ∃ γ ∈ Γ, applySubstFormula σ γ = applySubstFormula σ goal := by
  induction Γ with
  | nil => simp [tryEnvMatch] at h
  | cons γ rest ih =>
      simp only [tryEnvMatch] at h
      cases hu : unifyLit uFuel γ goal with
      | some σ' =>
          simp only [hu, Option.some.injEq] at h
          subst h
          exact ⟨unifyLit_substBelow hu (hΓr γ List.mem_cons_self)
              (hΓm γ List.mem_cons_self) hgr hgm,
            ⟨γ, List.mem_cons_self, unifyLit_sound hu⟩⟩
      | none =>
          simp only [hu] at h
          obtain ⟨hsub, γ', hmem, heq⟩ := ih h
            (fun x hx => hΓr x (List.mem_cons_of_mem _ hx))
            (fun x hx => hΓm x (List.mem_cons_of_mem _ hx))
          exact ⟨hsub, γ', List.mem_cons_of_mem _ hmem, heq⟩

/-- Soundness of `tryRuleSchemas` given soundness of `searchOne`. -/
private theorem tryRuleSchemas_sound {env : TheoryEnv L} {ind : Option (InductiveNatSig L)}
    {searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ)}
    (hOne : SearchOneSound env ind searchOne) {uFuel nr nm : ℕ}
    {Γ : List (MFormula L)} {litGoal : MFormula L} :
    ∀ {rs : List (RuleSchema L)} {σ : Subst L ℕ} {nm' : ℕ},
      (∀ r ∈ rs, r ∈ env.rules) →
      tryRuleSchemas searchOne uFuel nr nm Γ litGoal rs = some (σ, nm') →
      (∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ) →
      FormulaRigidBelow nr litGoal → FormulaMetaBelow nm litGoal →
      nm ≤ nm' ∧ SubstBelow nr nm nm' σ ∧
        ∀ g : ℕ → L.Term ℕ, GroundingBelow nr g →
          InferenceSystem.DerivableIn (FOND env ind)
            (Γ.map (fun γ => groundFormula g (applySubstFormula σ γ)),
              groundFormula g (applySubstFormula σ litGoal))
  | [], _, _, _, h, _, _, _ => by simp [tryRuleSchemas] at h
  | r :: rs, σ, nm', hrs, h, hΓ, hgr, hgm => by
      simp only [tryRuleSchemas] at h
      have hspan_c : nextRigidOfFormula r.conclusion ≤ ruleVarSpan r :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hconcl_bd := freshenRuleFormula_below (base := nm) r.conclusion hspan_c nr
      have hnm_le : nm ≤ nm + ruleVarSpan r := Nat.le_add_right nm (ruleVarSpan r)
      cases hu : unifyLit uFuel (freshenRuleFormula nm r.conclusion) litGoal with
      | none =>
          simp only [hu] at h
          exact tryRuleSchemas_sound hOne (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) h
            hΓ hgr hgm
      | some σ₀ =>
          simp only [hu] at h
          have hsub0 : SubstBelow nr (nm + ruleVarSpan r) (nm + ruleVarSpan r) σ₀ :=
            unifyLit_substBelow hu hconcl_bd.1 hconcl_bd.2 hgr (hgm.mono hnm_le)
          have hΓ₀ : ∀ γ ∈ Γ.map (applySubstFormula σ₀),
              FormulaRigidBelow nr γ ∧ FormulaMetaBelow (nm + ruleVarSpan r) γ := by
            intro γ hγ
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact applySubstFormula_below hsub0 (hΓ γ₀ hγ₀).1 ((hΓ γ₀ hγ₀).2.mono hnm_le)
          have hprems₀ : ∀ q ∈ r.premises.map (fun p =>
              applySubstFormula σ₀ (freshenRuleFormula nm p)),
              FormulaRigidBelow nr q ∧ FormulaMetaBelow (nm + ruleVarSpan r) q := by
            intro q hq
            rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
            have hspan_p : nextRigidOfFormula p ≤ ruleVarSpan r :=
              le_trans (le_foldl_max_of_mem nextRigidOfFormula hp 0)
                (le_trans (le_max_right _ _) (le_max_right _ _))
            have hpbd := freshenRuleFormula_below (base := nm) p hspan_p nr
            exact applySubstFormula_below hsub0 hpbd.1 hpbd.2
          cases hrec : searchGoalList searchOne nr (nm + ruleVarSpan r)
              (Γ.map (applySubstFormula σ₀))
              (r.premises.map fun p => applySubstFormula σ₀ (freshenRuleFormula nm p)) with
          | none =>
              simp only [hrec] at h
              exact tryRuleSchemas_sound hOne (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) h
                hΓ hgr hgm
          | some res =>
              rcases res with ⟨σ₁, nm₂⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hle1, hsub1, hder1⟩ := searchGoalList_sound hOne _ hrec hΓ₀ hprems₀
              have hsub_all : SubstBelow nr nm nm₂ (σ₀ ++ σ₁) :=
                (substBelow_append hsub0 hsub1).mono_dom hnm_le
              refine ⟨le_trans hnm_le hle1, hsub_all, fun g hg => ?_⟩
              let inst : ℕ → L.Term ℕ :=
                fun k => groundTerm g (applySubst (σ₀ ++ σ₁) (.var (.inr (nm + k))))
              have hconcl_eq :
                  r.conclusion.substFree inst =
                    groundFormula g (applySubstFormula (σ₀ ++ σ₁) litGoal) := by
                rw [← groundFormula_freshenRuleFormula
                  (fun m => groundTerm g (applySubst (σ₀ ++ σ₁) (.var (.inr m)))) nm r.conclusion,
                  ← groundFormula_applySubstFormula g (σ₀ ++ σ₁),
                  ← applySubstFormula_append, unifyLit_sound hu, applySubstFormula_append]
              rw [← hconcl_eq]
              refine ⟨FONatDed.rule (hrs r List.mem_cons_self) inst fun p hp => ?_⟩
              have hd := hder1 g hg (applySubstFormula σ₀ (freshenRuleFormula nm p))
                (List.mem_map.mpr ⟨p, hp, rfl⟩)
              have hd' : InferenceSystem.DerivableIn (FOND env ind)
                  (Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)),
                    p.substFree inst) := by
                have hp_eq : groundFormula g (applySubstFormula σ₁
                    (applySubstFormula σ₀ (freshenRuleFormula nm p))) = p.substFree inst := by
                  rw [applySubstFormula_append, groundFormula_applySubstFormula,
                    groundFormula_freshenRuleFormula]
                have hctx_eq :
                    (Γ.map (applySubstFormula σ₀)).map
                      (fun γ => groundFormula g (applySubstFormula σ₁ γ)) =
                    Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)) := by
                  simp only [List.map_map, Function.comp_def, applySubstFormula_append]
                rwa [hctx_eq, hp_eq] at hd
              exact Classical.choice hd'

/-- Soundness of `tryNamedTheorems` given soundness of `searchOne`. -/
private theorem tryNamedTheorems_sound {env : TheoryEnv L} {ind : Option (InductiveNatSig L)}
    {searchOne : ℕ → ℕ → List (MFormula L) → MFormula L → Option (Subst L ℕ × ℕ)}
    (hOne : SearchOneSound env ind searchOne) {uFuel nr nm : ℕ}
    {Γ : List (MFormula L)} {litGoal : MFormula L} :
    ∀ {ts : List (NamedTheorem L)} {σ : Subst L ℕ} {nm' : ℕ},
      (∀ t ∈ ts, t ∈ env.theorems) →
      tryNamedTheorems searchOne uFuel nr nm Γ litGoal ts = some (σ, nm') →
      (∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ) →
      FormulaRigidBelow nr litGoal → FormulaMetaBelow nm litGoal →
      nm ≤ nm' ∧ SubstBelow nr nm nm' σ ∧
        ∀ g : ℕ → L.Term ℕ, GroundingBelow nr g →
          InferenceSystem.DerivableIn (FOND env ind)
            (Γ.map (fun γ => groundFormula g (applySubstFormula σ γ)),
              groundFormula g (applySubstFormula σ litGoal))
  | [], _, _, _, h, _, _, _ => by simp [tryNamedTheorems] at h
  | t :: ts, σ, nm', hts, h, hΓ, hgr, hgm => by
      simp only [tryNamedTheorems] at h
      have hopen_eq :
          (t.formula.openClosed : MFormula L) = liftRigidFormula t.formula.openClosed :=
        (liftRigidFormula_openClosed t.formula).symm
      have hopen_rig : FormulaRigidBelow nr (t.formula.openClosed : MFormula L) := by
        rw [hopen_eq]
        exact formulaRigidBelow_liftRigidFormula _
          (by rw [nextRigidOfFormula_openClosed]; exact Nat.zero_le nr)
      have hopen_meta : FormulaMetaBelow nm (t.formula.openClosed : MFormula L) := by
        rw [hopen_eq]
        exact formulaMetaBelow_liftRigidFormula _ nm
      have hpeel := peelTheorem_spec (env := env) (ind := ind) (nr := nr)
        (t.formula.openClosed : MFormula L) nm hopen_rig hopen_meta
      rcases hpeel_eq : peelTheorem nm (t.formula.openClosed : MFormula L) with ⟨prems, head, nm1⟩
      rw [hpeel_eq] at h hpeel
      obtain ⟨hnm_le, hprems_bd, hhead_rig, hhead_meta, hpeel_der⟩ := hpeel
      dsimp only at h
      cases hu : unifyLit uFuel head litGoal with
      | none =>
          simp only [hu] at h
          exact tryNamedTheorems_sound hOne (fun x hx => hts x (List.mem_cons_of_mem _ hx)) h
            hΓ hgr hgm
      | some σ₀ =>
          simp only [hu] at h
          have hsub0 : SubstBelow nr nm1 nm1 σ₀ :=
            unifyLit_substBelow hu hhead_rig hhead_meta hgr (hgm.mono hnm_le)
          have hΓ₀ : ∀ γ ∈ Γ.map (applySubstFormula σ₀),
              FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm1 γ := by
            intro γ hγ
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact applySubstFormula_below hsub0 (hΓ γ₀ hγ₀).1 ((hΓ γ₀ hγ₀).2.mono hnm_le)
          have hprems₀ : ∀ q ∈ prems.map (applySubstFormula σ₀),
              FormulaRigidBelow nr q ∧ FormulaMetaBelow nm1 q := by
            intro q hq
            rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
            exact applySubstFormula_below hsub0 (hprems_bd p hp).1 (hprems_bd p hp).2
          cases hrec : searchGoalList searchOne nr nm1 (Γ.map (applySubstFormula σ₀))
              (prems.map (applySubstFormula σ₀)) with
          | none =>
              simp only [hrec] at h
              exact tryNamedTheorems_sound hOne (fun x hx => hts x (List.mem_cons_of_mem _ hx)) h
                hΓ hgr hgm
          | some res =>
              rcases res with ⟨σ₁, nm₂⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hle1, hsub1, hder1⟩ := searchGoalList_sound hOne _ hrec hΓ₀ hprems₀
              have hsub_all : SubstBelow nr nm nm₂ (σ₀ ++ σ₁) :=
                (substBelow_append hsub0 hsub1).mono_dom hnm_le
              refine ⟨le_trans hnm_le hle1, hsub_all, fun g hg => ?_⟩
              let g' : ℕ → L.Term ℕ :=
                fun m => groundTerm g (applySubst (σ₀ ++ σ₁) (.var (.inr m)))
              have hhead_eq : groundFormula g' head =
                  groundFormula g (applySubstFormula (σ₀ ++ σ₁) litGoal) := by
                rw [← groundFormula_applySubstFormula g (σ₀ ++ σ₁),
                  ← applySubstFormula_append, unifyLit_sound hu, applySubstFormula_append]
              rw [← hhead_eq]
              refine hpeel_der (Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)))
                g' ?_ ?_
              · have hthm_eq : groundFormula g' (t.formula.openClosed : MFormula L) =
                    t.formula.openClosed := groundFormula_openClosed g' t.formula
                rw [hthm_eq]
                exact ⟨FONatDed.thm (hts t List.mem_cons_self)⟩
              · intro p hp
                have hd := hder1 g hg (applySubstFormula σ₀ p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
                have hctx_eq :
                    (Γ.map (applySubstFormula σ₀)).map
                      (fun γ => groundFormula g (applySubstFormula σ₁ γ)) =
                    Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)) := by
                  simp only [List.map_map, Function.comp_def, applySubstFormula_append]
                have hp_eq : groundFormula g (applySubstFormula σ₁ (applySubstFormula σ₀ p)) =
                    groundFormula g' p := by
                  rw [applySubstFormula_append, groundFormula_applySubstFormula]
                rwa [hctx_eq, hp_eq] at hd

/-- **Soundness of the five-case automatic proof search strategy** (`Section 3`,
`main.tex:486–511`): every successful search returns a substitution preserving rigid/meta
bounds and certifies derivability in `FOND env ind` under every rigid-bounded grounding `g`. -/
theorem autoSearch_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L)) :
    ∀ (fuel : ℕ) {nr nm nm' : ℕ} {Γ : List (MFormula L)} {goal : MFormula L} {σ : Subst L ℕ},
      autoSearch env ind fuel nr nm Γ goal = some (σ, nm') →
      (∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ) →
      FormulaRigidBelow nr goal → FormulaMetaBelow nm goal →
      nm ≤ nm' ∧ SubstBelow nr nm nm' σ ∧
        ∀ g : ℕ → L.Term ℕ, GroundingBelow nr g →
          InferenceSystem.DerivableIn (FOND env ind)
            (Γ.map (fun γ => groundFormula g (applySubstFormula σ γ)),
              groundFormula g (applySubstFormula σ goal))
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [autoSearch] at h
  | fuel + 1, nr, nm, nm', Γ, goal, σ, h, hΓ, hgr, hgm => by
      have ih : SearchOneSound env ind (autoSearch env ind fuel) :=
        fun hrec => autoSearch_sound env ind fuel hrec
      cases goal with
      | lit R ts =>
          dsimp only [autoSearch] at h
          cases henvM : tryEnvMatch (fuel + 16) (.lit R ts) Γ with
          | some σ' =>
              simp only [henvM, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hsub, γ, hγ, heq⟩ := tryEnvMatch_spec henvM
                (fun x hx => (hΓ x hx).1) (fun x hx => (hΓ x hx).2) hgr hgm
              refine ⟨le_rfl, hsub, fun g _ => ?_⟩
              refine ⟨FONatDed.ass ?_⟩
              rw [← heq]
              exact List.mem_map.mpr ⟨γ, hγ, rfl⟩
          | none =>
              simp only [henvM] at h
              cases hrules : tryRuleSchemas (autoSearch env ind fuel)
                  (fuel + 16) nr nm Γ (.lit R ts) env.rules with
              | some res =>
                  simp only [hrules, Option.some.injEq] at h
                  subst h
                  exact tryRuleSchemas_sound ih (fun _ hr => hr) hrules hΓ hgr hgm
              | none =>
                  simp only [hrules] at h
                  exact tryNamedTheorems_sound ih (fun _ ht => ht) h hΓ hgr hgm
      | and φ ψ =>
          dsimp only [autoSearch] at h
          cases h1 : autoSearch env ind fuel nr nm Γ φ with
          | none => simp [h1] at h
          | some res1 =>
              rcases res1 with ⟨σ₁, nm₁⟩
              simp only [h1] at h
              obtain ⟨hle1, hsub1, hder1⟩ := ih h1 hΓ hgr.1 hgm.1
              have hΓ₁ : ∀ γ ∈ Γ.map (applySubstFormula σ₁),
                  FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm₁ γ := by
                intro γ hγ
                rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
                exact applySubstFormula_below hsub1 (hΓ γ₀ hγ₀).1 (hΓ γ₀ hγ₀).2
              have hψ₁ := applySubstFormula_below hsub1 hgr.2 hgm.2
              cases h2 : autoSearch env ind fuel nr nm₁
                  (Γ.map (applySubstFormula σ₁)) (applySubstFormula σ₁ ψ) with
              | none => simp [h2] at h
              | some res2 =>
                  rcases res2 with ⟨σ₂, nm₂⟩
                  simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hle2, hsub2, hder2⟩ := ih h2 hΓ₁ hψ₁.1 hψ₁.2
                  refine ⟨le_trans hle1 hle2, substBelow_append hsub1 hsub2, fun g hg => ?_⟩
                  let g₁ : ℕ → L.Term ℕ :=
                    fun m => if m < nm₁ then groundTerm g (applySubst σ₂ (.var (.inr m))) else g m
                  have hg₁ : GroundingBelow nr g₁ := hg.compose_subst hsub2
                  have hd1 := hder1 g₁ hg₁
                  have hctx1 : Γ.map (fun γ => groundFormula g₁ (applySubstFormula σ₁ γ)) =
                      Γ.map (fun γ => groundFormula g (applySubstFormula (σ₁ ++ σ₂) γ)) := by
                    refine List.map_congr_left fun γ hγ => ?_
                    exact groundFormula_clip_compose
                      (applySubstFormula_below hsub1 (hΓ γ hγ).1 (hΓ γ hγ).2).2
                  have hφ1 : groundFormula g₁ (applySubstFormula σ₁ φ) =
                      groundFormula g (applySubstFormula (σ₁ ++ σ₂) φ) :=
                    groundFormula_clip_compose (applySubstFormula_below hsub1 hgr.1 hgm.1).2
                  rw [hctx1, hφ1] at hd1
                  have hd2 := hder2 g hg
                  have hctx2 : (Γ.map (applySubstFormula σ₁)).map
                      (fun γ => groundFormula g (applySubstFormula σ₂ γ)) =
                      Γ.map (fun γ => groundFormula g (applySubstFormula (σ₁ ++ σ₂) γ)) := by
                    simp only [List.map_map, Function.comp_def, applySubstFormula_append]
                  have hψ2 : groundFormula g (applySubstFormula σ₂ (applySubstFormula σ₁ ψ)) =
                      groundFormula g (applySubstFormula (σ₁ ++ σ₂) ψ) := by
                    rw [applySubstFormula_append]
                  rw [hctx2, hψ2] at hd2
                  exact ⟨FONatDed.andIntro (Classical.choice hd1) (Classical.choice hd2)⟩
      | or φ ψ =>
          dsimp only [autoSearch] at h
          cases h1 : autoSearch env ind fuel nr nm Γ φ with
          | some res =>
              simp only [h1, Option.some.injEq] at h
              subst h
              obtain ⟨hle, hsub, hder⟩ := ih h1 hΓ hgr.1 hgm.1
              exact ⟨hle, hsub, fun g hg => ⟨FONatDed.orIntroL (Classical.choice (hder g hg))⟩⟩
          | none =>
              simp only [h1] at h
              obtain ⟨hle, hsub, hder⟩ := ih h hΓ hgr.2 hgm.2
              exact ⟨hle, hsub, fun g hg => ⟨FONatDed.orIntroR (Classical.choice (hder g hg))⟩⟩
      | imp φ ψ =>
          dsimp only [autoSearch] at h
          have hΓ' : ∀ γ ∈ φ :: Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow nm γ := by
            intro γ hγ
            rcases List.mem_cons.mp hγ with rfl | hmem
            · exact ⟨hgr.1, hgm.1⟩
            · exact hΓ γ hmem
          obtain ⟨hle, hsub, hder⟩ := ih h hΓ' hgr.2 hgm.2
          exact ⟨hle, hsub, fun g hg => ⟨FONatDed.impIntro (Classical.choice (hder g hg))⟩⟩
      | ex φ =>
          dsimp only [autoSearch] at h
          have hop := openBound_below (TermRigidBelow.var_inr nr nm)
            (TermMetaBelow.var_inr (Nat.lt_succ_self nm)) hgr (hgm.mono (Nat.le_succ nm))
          have hΓ' : ∀ γ ∈ Γ, FormulaRigidBelow nr γ ∧ FormulaMetaBelow (nm + 1) γ :=
            fun γ hγ => ⟨(hΓ γ hγ).1, (hΓ γ hγ).2.mono (Nat.le_succ nm)⟩
          obtain ⟨hle, hsub, hder⟩ := ih h hΓ' hop.1 hop.2
          have hsub' : SubstBelow nr nm nm' σ := hsub.mono_dom (Nat.le_succ nm)
          refine ⟨le_trans (Nat.le_succ nm) hle, hsub', fun g hg => ?_⟩
          have hd := Classical.choice (hder g hg)
          rw [applySubstFormula_openBound, groundFormula_openBound] at hd
          exact ⟨FONatDed.exIntro (groundTerm g (applySubst σ (.var (.inr nm)))) hd⟩
      | all φ =>
          dsimp only [autoSearch] at h
          cases hind : ind with
          | none =>
              simp only [hind] at h
              have hop := openBound_below (TermRigidBelow.var_inl (Nat.lt_succ_self nr))
                (TermMetaBelow.var_inl nm nr) (hgr.mono (Nat.le_succ nr)) hgm
              have hΓ' : ∀ γ ∈ Γ, FormulaRigidBelow (nr + 1) γ ∧ FormulaMetaBelow nm γ :=
                fun γ hγ => ⟨(hΓ γ hγ).1.mono (Nat.le_succ nr), (hΓ γ hγ).2⟩
              cases hrec : autoSearch env none fuel (nr + 1) nm Γ
                  (φ.openBound (.var (.inl nr))) with
              | none => simp [hrec] at h
              | some res =>
                  rcases res with ⟨σ', nm₁⟩
                  simp only [hrec] at h
                  split_ifs at h with hchk
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hle, hsub, hder⟩ := autoSearch_sound env none fuel hrec hΓ' hop.1 hop.2
                  have hsub' := substBelow_of_eigenFreshCheck hsub hchk
                  refine ⟨hle, hsub', fun g hg => ?_⟩
                  have hd := Classical.choice (hder g (hg.mono (Nat.le_succ nr)))
                  rw [applySubstFormula_openBound, applySubst_var_inl, groundFormula_openBound,
                    groundTerm_var_inl] at hd
                  refine ⟨FONatDed.allIntro nr ?_ ?_ hd⟩
                  · intro γ' hγ'
                    rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
                    exact freeOccurs_groundFormula_false hg
                      (applySubstFormula_below hsub' (hΓ γ hγ).1 (hΓ γ hγ).2).1 nr le_rfl
                  · exact freeOccurs_groundFormula_false hg
                      (applySubstFormula_below hsub' hgr hgm).1 nr le_rfl
          | some sig =>
              simp only [hind] at h
              have hop0 := openBound_below (TermRigidBelow.zeroTerm nr sig)
                (TermMetaBelow.zeroTerm nm sig) hgr hgm
              cases h0 : autoSearch env (some sig) fuel nr nm Γ (φ.openBound sig.zeroTerm) with
              | none => simp [h0] at h
              | some res0 =>
                  rcases res0 with ⟨σ₀, nm₀⟩
                  simp only [h0] at h
                  obtain ⟨hle0, hsub0, hder0⟩ :=
                    autoSearch_sound env (some sig) fuel h0 hΓ hop0.1 hop0.2
                  have hφ₀ := applySubstFormula_below hsub0 hgr hgm
                  have hih_bd := openBound_below (TermRigidBelow.var_inl (Nat.lt_succ_self nr))
                    (TermMetaBelow.var_inl nm₀ nr) (hφ₀.1.mono (Nat.le_succ nr)) hφ₀.2
                  have hstep_bd := openBound_below
                    (TermRigidBelow.succTerm_var_inl (Nat.lt_succ_self nr) sig)
                    (TermMetaBelow.succTerm_var_inl nm₀ nr sig)
                    (hφ₀.1.mono (Nat.le_succ nr)) hφ₀.2
                  have hΓ₁ : ∀ γ ∈ (applySubstFormula σ₀ φ).openBound (.var (.inl nr)) ::
                      Γ.map (applySubstFormula σ₀),
                      FormulaRigidBelow (nr + 1) γ ∧ FormulaMetaBelow nm₀ γ := by
                    intro γ hγ
                    rcases List.mem_cons.mp hγ with rfl | hmem
                    · exact hih_bd
                    · rcases List.mem_map.mp hmem with ⟨γ₀, hγ₀, rfl⟩
                      have hbd := applySubstFormula_below hsub0 (hΓ γ₀ hγ₀).1 (hΓ γ₀ hγ₀).2
                      exact ⟨hbd.1.mono (Nat.le_succ nr), hbd.2⟩
                  cases h1 : autoSearch env (some sig) fuel (nr + 1) nm₀
                      ((applySubstFormula σ₀ φ).openBound (.var (.inl nr)) ::
                        Γ.map (applySubstFormula σ₀))
                      ((applySubstFormula σ₀ φ).openBound (sig.succTerm (.var (.inl nr)))) with
                  | none => simp [h1] at h
                  | some res1 =>
                      rcases res1 with ⟨σ₁, nm₁⟩
                      simp only [h1] at h
                      split_ifs at h with hchk
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨hle1, hsub1, hder1⟩ :=
                        autoSearch_sound env (some sig) fuel h1 hΓ₁ hstep_bd.1 hstep_bd.2
                      have hsub1' := substBelow_of_eigenFreshCheck hsub1 hchk
                      have hsub_all := substBelow_append hsub0 hsub1'
                      refine ⟨le_trans hle0 hle1, hsub_all, fun g hg => ?_⟩
                      let g₀ : ℕ → L.Term ℕ := fun m =>
                        if m < nm₀ then groundTerm g (applySubst σ₁ (.var (.inr m))) else g m
                      have hg₀ : GroundingBelow nr g₀ := hg.compose_subst hsub1'
                      have hd0 := hder0 g₀ hg₀
                      have hctx0 : Γ.map (fun γ => groundFormula g₀ (applySubstFormula σ₀ γ)) =
                          Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)) := by
                        refine List.map_congr_left fun γ hγ => ?_
                        exact groundFormula_clip_compose
                          (applySubstFormula_below hsub0 (hΓ γ hγ).1 (hΓ γ hγ).2).2
                      have hbase0 :
                          groundFormula g₀ (applySubstFormula σ₀ (φ.openBound sig.zeroTerm)) =
                            (groundFormula g (applySubstFormula (σ₀ ++ σ₁) φ)).openBound
                              sig.zeroTerm := by
                        rw [groundFormula_clip_compose
                              (applySubstFormula_below hsub0 hop0.1 hop0.2).2,
                          applySubstFormula_openBound, groundFormula_openBound]
                        congr 1
                        simp only [InductiveNatSig.zeroTerm_eq_func, applySubst_func,
                          groundTerm_func]
                        congr 1
                        funext i
                        exact Fin.elim0 i
                      rw [hctx0, hbase0] at hd0
                      have hd1 := hder1 g (hg.mono (Nat.le_succ nr))
                      have hctx1 :
                          ((applySubstFormula σ₀ φ).openBound (.var (.inl nr)) ::
                            Γ.map (applySubstFormula σ₀)).map
                            (fun γ => groundFormula g (applySubstFormula σ₁ γ)) =
                          (groundFormula g (applySubstFormula (σ₀ ++ σ₁) φ)).openBound (.var nr) ::
                            Γ.map (fun γ => groundFormula g (applySubstFormula (σ₀ ++ σ₁) γ)) := by
                        simp only [List.map_cons, List.map_map, Function.comp_def,
                          applySubstFormula_append, applySubstFormula_openBound,
                          applySubst_var_inl, groundFormula_openBound, groundTerm_var_inl]
                      have hstep1 :
                          groundFormula g (applySubstFormula σ₁
                            ((applySubstFormula σ₀ φ).openBound (sig.succTerm (.var (.inl nr))))) =
                          (groundFormula g (applySubstFormula (σ₀ ++ σ₁) φ)).openBound
                            (sig.succTerm (.var nr)) := by
                        rw [applySubstFormula_openBound, groundFormula_openBound,
                          applySubstFormula_append]
                        congr 1
                        simp only [InductiveNatSig.succTerm_eq_func, applySubst_func,
                          groundTerm_func]
                        congr 1
                        funext i
                        have hi : i = 0 := Subsingleton.elim i 0
                        subst hi
                        simp
                      rw [hctx1, hstep1] at hd1
                      refine ⟨FONatDed.natInd rfl nr ?_ ?_ (Classical.choice hd0)
                        (Classical.choice hd1)⟩
                      · intro γ' hγ'
                        rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
                        exact freeOccurs_groundFormula_false hg
                          (applySubstFormula_below hsub_all (hΓ γ hγ).1 (hΓ γ hγ).2).1 nr le_rfl
                      · exact freeOccurs_groundFormula_false hg
                          (applySubstFormula_below hsub_all hgr hgm).1 nr le_rfl

/-- **Soundness of the top-level `prove` command**: whenever `proveAuto env ind fuel Γ goal`
returns `true`, the sequent `(Γ, goal)` is derivable in `FOND env ind`. -/
theorem proveAuto_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (fuel : ℕ) (Γ : List (FOFormula L ℕ 0)) (goal : FOFormula L ℕ 0)
    (h : proveAuto env ind fuel Γ goal = true) :
    InferenceSystem.DerivableIn (FOND env ind) (Γ, goal) := by
  simp only [proveAuto, Option.isSome_iff_exists] at h
  rcases h with ⟨⟨σ, nm'⟩, hsearch⟩
  let nr := max (nextRigidOfCtx Γ) (nextRigidOfFormula goal) + 1
  have hΓ : ∀ γ ∈ Γ.map liftRigidFormula,
      FormulaRigidBelow nr γ ∧ FormulaMetaBelow 0 γ := by
    intro γ hγ
    rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
    refine ⟨formulaRigidBelow_liftRigidFormula γ₀ ?_, formulaMetaBelow_liftRigidFormula γ₀ 0⟩
    exact le_trans (le_trans (le_foldl_max_of_mem nextRigidOfFormula hγ₀ 0) (le_max_left _ _))
      (Nat.le_succ _)
  have hgr : FormulaRigidBelow nr (liftRigidFormula goal) :=
    formulaRigidBelow_liftRigidFormula goal (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hgm : FormulaMetaBelow 0 (liftRigidFormula goal) :=
    formulaMetaBelow_liftRigidFormula goal 0
  obtain ⟨_, _, hder⟩ := autoSearch_sound env ind fuel hsearch hΓ hgr hgm
  have hg : GroundingBelow (L := L) nr (fun _ => Term.var 0) :=
    GroundingBelow.const_var_zero (Nat.succ_pos _)
  have hd := hder (fun _ => Term.var 0) hg
  have hctx : (Γ.map liftRigidFormula).map
      (fun γ => groundFormula (fun _ => Term.var 0) (applySubstFormula σ γ)) = Γ := by
    simp [List.map_map, Function.comp_def, applySubstFormula_liftRigidFormula,
      groundFormula_liftRigidFormula]
  have hgoal : groundFormula (fun _ => Term.var 0)
      (applySubstFormula σ (liftRigidFormula goal)) = goal := by
    rw [applySubstFormula_liftRigidFormula, groundFormula_liftRigidFormula]
  rwa [hctx, hgoal] at hd

end AutoSearch

end Papers.arxiv_2409_13872
