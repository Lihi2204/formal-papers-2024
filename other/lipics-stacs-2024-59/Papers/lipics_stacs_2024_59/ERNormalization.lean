module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.ProofSystems
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# ER Proof Normalization and Variable Relabeling Invariance

Provides two technical foundations for Sections 3 and 4:
* **ER Proof Normalization**: Every extended resolution proof `(Λ, Π)` of `Γ` can be transformed
  without increasing size into a normalized ER proof `(steps, added)` where each extension step
  `(xᵢ, pᵢ, qᵢ)` satisfies `pᵢ ≠ qᵢ`, `pᵢ ≠ q̄ᵢ`, `|Λ| = 3 * steps.length`, the variables of `pᵢ`
  and `qᵢ` lie in `var(Γ) ∪ {x₁, …, xᵢ₋₁}`, and all clauses in `Π` use only variables in
  `var(Γ) ∪ {x₁, …, xₜ}`. In particular, every unsatisfiable formula has a minimum-size normalized
  ER proof achieving `sizeER Γ`.
* **Variable Relabeling Invariance**: Mapping formulas along an injective map `f : V → W` preserves
  satisfiability and transfers ER upper bounds and `SBC⁻` lower bounds cleanly across variable
  types.

## Main definitions

* `IsNormalizedExtSeq`, `IsNormalizedERProof`: normalized ER extensions and proofs matching the
  Section 4 convention (`|Λ| = 3 * t(Γ)`, prefix variable dependency).
* `mapLit`, `mapClause`, `mapFormula`: variable relabeling along `f : V → W`.

## Main results

* `erProof_normalize`: every ER proof normalizes without increasing size.
* `exists_minNormalizedERProof`: every unsatisfiable formula admits a minimum-size normalized ER
  proof.
* `sizeER_mapFormula_le`, `sizeSBCMinus_le_mapFormula`: transfer of ER upper bounds and `SBC⁻`
  lower bounds along injective variable embeddings.
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

variable {V W : Type*}

/-! ### Literal-value substitution for ER normalization -/

/-- Value assigned to a variable during ER normalization: either a Boolean constant or a literal. -/
inductive LitVal (V : Type*) where
  | const (b : Bool)
  | lit (l : Literal V)
  deriving DecidableEq

/-- Negation of a `LitVal`. -/
@[expose] def LitVal.neg : LitVal V → LitVal V
  | .const b => .const (!b)
  | .lit l => .lit l.negate

theorem LitVal.neg_neg (x : LitVal V) : x.neg.neg = x := by
  cases x with
  | const b => simp [LitVal.neg]
  | lit l => simp [LitVal.neg]

/-- Evaluate a literal under an environment `env : V → LitVal V`. -/
@[expose] def evalLit (env : V → LitVal V) (l : Literal V) : LitVal V :=
  if l.2 then env l.1 else (env l.1).neg

theorem evalLit_negate (env : V → LitVal V) (l : Literal V) :
    evalLit env l.negate = (evalLit env l).neg := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [evalLit, Std.Sat.Literal.negate, LitVal.neg_neg]

/-- Collect all literal outputs produced by evaluating literals of `C` under `env`. -/
@[expose] def substClauseImg [DecidableEq V] (env : V → LitVal V)
    (C : Finset (Literal V)) : Finset (Literal V) :=
  C.biUnion fun l => match evalLit env l with
    | .const _ => ∅
    | .lit l' => {l'}

theorem mem_substClauseImg [DecidableEq V] {env : V → LitVal V}
    {C : Finset (Literal V)} {l' : Literal V} :
    l' ∈ substClauseImg env C ↔ ∃ l ∈ C, evalLit env l = .lit l' := by
  simp only [substClauseImg, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, h⟩
    cases hev : evalLit env l with
    | const _ => simp [hev] at h
    | lit a =>
      simp only [hev, Finset.mem_singleton] at h
      exact ⟨l, hl, h.symm ▸ hev⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, hl, by simp [hev]⟩

/-- Substitute `env` into a clause `C`. Returns `none` if `C` becomes satisfied or tautological,
and `some C'` otherwise. -/
@[expose] def substClauseOpt [DecidableEq V] (env : V → LitVal V)
    (C : Finset (Literal V)) : Option (Finset (Literal V)) :=
  if ∃ l ∈ C, evalLit env l = .const true then none
  else
    let C' := substClauseImg env C
    if IsTautological C' then none else some C'

/-- Substitute `env` into a formula `Γ`, dropping satisfied or tautological clauses. -/
@[expose] def substFormula [DecidableEq V] (env : V → LitVal V) (Γ : ClauseSet V) : ClauseSet V :=
  Γ.biUnion fun C => match substClauseOpt env C with
    | none => ∅
    | some D => {D}

private theorem mem_substFormula [DecidableEq V] {env : V → LitVal V} {Γ : ClauseSet V}
    {D : Finset (Literal V)} :
    D ∈ substFormula env Γ ↔ ∃ C ∈ Γ, substClauseOpt env C = some D := by
  simp only [substFormula, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, hD⟩
    cases h : substClauseOpt env C with
    | none => simp [h] at hD
    | some E =>
      simp only [h, Finset.mem_singleton] at hD
      exact ⟨C, hC, hD.symm ▸ h⟩
  · rintro ⟨C, hC, hD⟩
    exact ⟨C, hC, by simp [hD]⟩

private theorem substClauseOpt_eq_none_of_sat [DecidableEq V] {env : V → LitVal V}
    {C : Finset (Literal V)} (h : ∃ l ∈ C, evalLit env l = .const true) :
    substClauseOpt env C = none := by
  unfold substClauseOpt
  simp [h]

private theorem substClauseOpt_eq_none_of_taut [DecidableEq V] {env : V → LitVal V}
    {C : Finset (Literal V)} {l₁ l₂ a : Literal V}
    (h1 : l₁ ∈ C) (h2 : l₂ ∈ C)
    (he1 : evalLit env l₁ = .lit a) (he2 : evalLit env l₂ = .lit a.negate) :
    substClauseOpt env C = none := by
  unfold substClauseOpt
  by_cases hs : ∃ l ∈ C, evalLit env l = .const true
  · simp [hs]
  · have ht : IsTautological (substClauseImg env C) :=
      ⟨a, mem_substClauseImg.2 ⟨l₁, h1, he1⟩, mem_substClauseImg.2 ⟨l₂, h2, he2⟩⟩
    simp [hs, ht]

private theorem substClauseOpt_eq_some_iff [DecidableEq V] {env : V → LitVal V}
    {C D : Finset (Literal V)} :
    substClauseOpt env C = some D ↔
      (∀ l ∈ C, evalLit env l ≠ .const true) ∧
      IsClause D ∧
      ∀ l', l' ∈ D ↔ ∃ l ∈ C, evalLit env l = .lit l' := by
  unfold substClauseOpt
  by_cases hsat : ∃ l ∈ C, evalLit env l = .const true
  · simp only [hsat, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hno _ _
    rcases hsat with ⟨l, hl, hev⟩
    exact hno l hl hev
  · simp only [hsat, ↓reduceIte]
    by_cases ht : IsTautological (substClauseImg env C)
    · simp only [ht, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hDc hiff
      apply hDc
      have heq : D = substClauseImg env C := by ext l'; rw [hiff, mem_substClauseImg]
      exact heq ▸ ht
    · simp only [ht, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨fun l hl h => hsat ⟨l, hl, h⟩, ht, fun _ => mem_substClauseImg⟩
      · rintro ⟨_, _, hiff⟩
        ext l'
        rw [mem_substClauseImg, ← hiff]

private theorem substClauseOpt_empty [DecidableEq V] (env : V → LitVal V) :
    substClauseOpt env ∅ = some ∅ := by
  rw [substClauseOpt_eq_some_iff]
  exact ⟨fun _ h => absurd h (Finset.notMem_empty _), isClause_empty, fun _ => by simp⟩

private theorem substClauseOpt_subset [DecidableEq V] {env : V → LitVal V}
    {C₀ C D : Finset (Literal V)} (hsub : C₀ ⊆ C) (hD : substClauseOpt env C = some D) :
    ∃ D₀, substClauseOpt env C₀ = some D₀ ∧ D₀ ⊆ D := by
  rw [substClauseOpt_eq_some_iff] at hD
  rcases hD with ⟨hno, hDc, hiff⟩
  have hsubD : substClauseImg env C₀ ⊆ D := by
    intro l' hl'
    rcases mem_substClauseImg.1 hl' with ⟨l, hl, hev⟩
    exact (hiff l').2 ⟨l, hsub hl, hev⟩
  refine ⟨substClauseImg env C₀, ?_, hsubD⟩
  rw [substClauseOpt_eq_some_iff]
  exact ⟨fun l hl => hno l (hsub hl), isClause_subset hDc hsubD, fun _ => mem_substClauseImg⟩

private theorem substClauseOpt_of_vars_fixed [DecidableEq V] {env : V → LitVal V}
    {C : Finset (Literal V)} (hC : IsClause C)
    (hfix : ∀ v ∈ litSetVars C, env v = .lit (v, true)) :
    substClauseOpt env C = some C := by
  have hev : ∀ l ∈ C, evalLit env l = .lit l := by
    intro ⟨v, b⟩ hl
    have hv : env v = .lit (v, true) := hfix v (mem_litSetVars.2 ⟨b, hl⟩)
    cases b <;> simp [evalLit, hv, LitVal.neg, Std.Sat.Literal.negate]
  rw [substClauseOpt_eq_some_iff]
  refine ⟨fun l hl => by rw [hev l hl]; simp, hC, fun l' => ?_⟩
  constructor
  · intro hl'; exact ⟨l', hl', hev l' hl'⟩
  · rintro ⟨l, hl, h⟩
    rw [hev l hl] at h
    injection h with h'
    exact h' ▸ hl

private theorem litSetVars_of_substClauseOpt [DecidableEq V] {env : V → LitVal V}
    {S : Finset V} (henv : ∀ v l, env v = .lit l → l.1 ∈ S)
    {C D : Finset (Literal V)} (hD : substClauseOpt env C = some D) :
    litSetVars D ⊆ S := by
  rw [substClauseOpt_eq_some_iff] at hD
  intro u hu
  rcases mem_litSetVars.1 hu with ⟨b, hb⟩
  rcases (hD.2.2 (u, b)).1 hb with ⟨⟨v, c⟩, _, hev⟩
  cases c
  · simp only [evalLit, Bool.false_eq_true, ↓reduceIte] at hev
    cases hv : env v with
    | const _ => simp [hv, LitVal.neg] at hev
    | lit a =>
      simp only [hv, LitVal.neg, LitVal.lit.injEq] at hev
      have h1 := henv v a hv
      have h2 : a.1 = u := by
        have := congrArg Prod.fst hev
        simpa [Std.Sat.Literal.negate] using this
      exact h2 ▸ h1
  · simp only [evalLit, ↓reduceIte] at hev
    exact henv v (u, b) hev

/-- Subsumption relation on formulas: every clause in `A` is subsumed by some clause in `B`. -/
private def Subsumes (A B : ClauseSet V) : Prop :=
  ∀ C ∈ A, ∃ D ∈ B, D ⊆ C

/-- Helper: if `substClauseOpt env C₁ = none` despite no literal in `C₁` evaluating to `true`,
and `C₁.erase p ⊆ C` with `substClauseOpt env C = some D` and `evalLit env p = .lit a`, then
`a.negate ∈ D`. -/
private theorem neg_mem_of_taut_parent [DecidableEq V] {env : V → LitVal V}
    {C₁ C D : Finset (Literal V)} {p a : Literal V}
    (hsub : C₁.erase p ⊆ C) (hno1 : ∀ l ∈ C₁, evalLit env l ≠ .const true)
    (hp : evalLit env p = .lit a) (hCopt : substClauseOpt env C = some D)
    (hnone : substClauseOpt env C₁ = none) :
    a.negate ∈ D := by
  rw [substClauseOpt_eq_some_iff] at hCopt
  rcases hCopt with ⟨_, hDc, hiffD⟩
  unfold substClauseOpt at hnone
  have hns : ¬ ∃ l ∈ C₁, evalLit env l = .const true := fun ⟨l, hl, h⟩ => hno1 l hl h
  simp only [hns, ↓reduceIte] at hnone
  have htaut : IsTautological (substClauseImg env C₁) := by
    by_contra hnt; simp [hnt] at hnone
  rcases htaut with ⟨x, hx, hnx⟩
  rcases mem_substClauseImg.1 hx with ⟨la, hla, heva⟩
  rcases mem_substClauseImg.1 hnx with ⟨lna, hlna, hevna⟩
  by_cases h1 : la = p
  · subst h1
    rw [hp] at heva; injection heva with hax
    have h2 : lna ≠ la := by
      intro h; subst h; rw [hp] at hevna; injection hevna with hax'
      have hcontra : x = x.negate := hax.symm.trans hax'
      rcases x with ⟨va, ba⟩; cases ba <;> simp [Std.Sat.Literal.negate] at hcontra
    exact (hiffD a.negate).2 ⟨lna, hsub (Finset.mem_erase.2 ⟨h2, hlna⟩), hax ▸ hevna⟩
  · by_cases h2 : lna = p
    · subst h2
      rw [hp] at hevna; injection hevna with hax
      have hax' : x = a.negate := by
        have := congrArg Std.Sat.Literal.negate hax; simpa using this.symm
      exact (hiffD a.negate).2 ⟨la, hsub (Finset.mem_erase.2 ⟨h1, hla⟩), hax' ▸ heva⟩
    · exfalso
      exact hDc ⟨x, (hiffD x).2 ⟨la, hsub (Finset.mem_erase.2 ⟨h1, hla⟩), heva⟩,
        (hiffD x.negate).2 ⟨lna, hsub (Finset.mem_erase.2 ⟨h2, hlna⟩), hevna⟩⟩

/-- Resolution refutations are closed under literal-value substitution without increasing size,
and every derived clause uses only variables in the range of `env`. -/
private theorem isResProof_subst [DecidableEq V] (env : V → LitVal V) (S : Finset V)
    (henv : ∀ v l, env v = .lit l → l.1 ∈ S)
    {Γ Φ : ClauseSet V} {added : List (Finset (Literal V))}
    (hsub : Subsumes (substFormula env Γ) Φ)
    (hp : IsResProof Γ added) :
    ∃ added', IsResProof Φ added' ∧ added'.length ≤ added.length ∧
      ∀ C ∈ added', litSetVars C ⊆ S := by
  induction added generalizing Γ Φ with
  | nil =>
    have hmem : (∅ : Finset (Literal V)) ∈ substFormula env Γ :=
      mem_substFormula.2 ⟨∅, hp, substClauseOpt_empty env⟩
    rcases hsub ∅ hmem with ⟨D, hD, hDsub⟩
    have hDeq : D = ∅ := Finset.subset_empty.1 hDsub
    subst hDeq
    exact ⟨[], hD, le_rfl, fun _ h => by simp at h⟩
  | cons C rest ih =>
    have hsub_insert : ∀ {D : Finset (Literal V)} {Ψ : ClauseSet V},
        substClauseOpt env C = some D →
        (∃ B ∈ Ψ, B ⊆ D) →
        Subsumes (substFormula env Γ) Ψ →
        Subsumes (substFormula env (insert C Γ)) Ψ := by
      intro D Ψ hD ⟨B, hB, hBD⟩ hΨ E hE
      rcases mem_substFormula.1 hE with ⟨A, hA, hAopt⟩
      rcases Finset.mem_insert.1 hA with rfl | hAΓ
      · rw [hD] at hAopt; injection hAopt with hDE; exact ⟨B, hB, hDE ▸ hBD⟩
      · exact hΨ E (mem_substFormula.2 ⟨A, hAΓ, hAopt⟩)
    cases hCopt : substClauseOpt env C with
    | none =>
      have hsub' : Subsumes (substFormula env (insert C Γ)) Φ := by
        intro E hE
        rcases mem_substFormula.1 hE with ⟨A, hA, hAopt⟩
        rcases Finset.mem_insert.1 hA with rfl | hAΓ
        · simp [hCopt] at hAopt
        · exact hsub E (mem_substFormula.2 ⟨A, hAΓ, hAopt⟩)
      obtain ⟨r', hr', hlen', hvars'⟩ := ih hsub' hp.2
      exact ⟨r', hr', by simp; omega, hvars'⟩
    | some D =>
      have hDvars : litSetVars D ⊆ S := litSetVars_of_substClauseOpt henv hCopt
      rcases hp.1 with ⟨_, C₁, h₁, C₂, h₂, v, hv₁, hv₂, hCeq⟩ | ⟨_, C₀, h₀, hC₀sub⟩
      · have hC1sub : C₁.erase (v, true) ⊆ C := by
          rw [hCeq]; exact Finset.subset_union_left
        have hC2sub : C₂.erase (v, false) ⊆ C := by
          rw [hCeq]; exact Finset.subset_union_right
        have hCopt' := hCopt
        rw [substClauseOpt_eq_some_iff] at hCopt
        rcases hCopt with ⟨hnoD, hDc, hiffD⟩
        cases hval : env v with
        | const b =>
          cases b
          · have hsub1 : substClauseImg env C₁ ⊆ D := by
              intro l' hl'
              rcases mem_substClauseImg.1 hl' with ⟨l, hl, he⟩
              have hne : l ≠ (v, true) := by
                intro h; subst h; simp [evalLit, hval] at he
              exact (hiffD l').2 ⟨l, hC1sub (Finset.mem_erase.2 ⟨hne, hl⟩), he⟩
            have hD₁opt : substClauseOpt env C₁ = some (substClauseImg env C₁) := by
              rw [substClauseOpt_eq_some_iff]
              refine ⟨fun l hl => ?_, isClause_subset hDc hsub1, fun _ => mem_substClauseImg⟩
              by_cases hlt : l = (v, true)
              · subst hlt; simp [evalLit, hval]
              · exact hnoD l (hC1sub (Finset.mem_erase.2 ⟨hlt, hl⟩))
            rcases hsub _ (mem_substFormula.2 ⟨C₁, h₁, hD₁opt⟩) with ⟨B, hB, hBD₁⟩
            obtain ⟨r', hr', hlen', hvars'⟩ := ih
              (hsub_insert hCopt' ⟨B, hB, hBD₁.trans hsub1⟩ hsub) hp.2
            exact ⟨r', hr', by simp; omega, hvars'⟩
          · have hsub2 : substClauseImg env C₂ ⊆ D := by
              intro l' hl'
              rcases mem_substClauseImg.1 hl' with ⟨l, hl, he⟩
              have hne : l ≠ (v, false) := by
                intro h; subst h; simp [evalLit, hval, LitVal.neg] at he
              exact (hiffD l').2 ⟨l, hC2sub (Finset.mem_erase.2 ⟨hne, hl⟩), he⟩
            have hD₂opt : substClauseOpt env C₂ = some (substClauseImg env C₂) := by
              rw [substClauseOpt_eq_some_iff]
              refine ⟨fun l hl => ?_, isClause_subset hDc hsub2, fun _ => mem_substClauseImg⟩
              by_cases hlf : l = (v, false)
              · subst hlf; simp [evalLit, hval, LitVal.neg]
              · exact hnoD l (hC2sub (Finset.mem_erase.2 ⟨hlf, hl⟩))
            rcases hsub _ (mem_substFormula.2 ⟨C₂, h₂, hD₂opt⟩) with ⟨B, hB, hBD₂⟩
            obtain ⟨r', hr', hlen', hvars'⟩ := ih
              (hsub_insert hCopt' ⟨B, hB, hBD₂.trans hsub2⟩ hsub) hp.2
            exact ⟨r', hr', by simp; omega, hvars'⟩
        | lit l₀ =>
          rcases l₀ with ⟨w, b⟩
          have hno1 : ∀ l ∈ C₁, evalLit env l ≠ .const true := fun l hl => by
            by_cases hlt : l = (v, true)
            · subst hlt; simp [evalLit, hval]
            · exact hnoD l (hC1sub (Finset.mem_erase.2 ⟨hlt, hl⟩))
          have hno2 : ∀ l ∈ C₂, evalLit env l ≠ .const true := fun l hl => by
            by_cases hlf : l = (v, false)
            · subst hlf; simp [evalLit, hval, LitVal.neg]
            · exact hnoD l (hC2sub (Finset.mem_erase.2 ⟨hlf, hl⟩))
          have h1_lit : evalLit env (v, true) = .lit (w, b) := by simp [evalLit, hval]
          have h2_lit : evalLit env (v, false) = .lit (w, !b) := by
            simp [evalLit, hval, LitVal.neg, Std.Sat.Literal.negate]
          cases hD1 : substClauseOpt env C₁ with
          | none =>
            have hneg_in_D : (w, !b) ∈ D :=
              neg_mem_of_taut_parent hC1sub hno1 h1_lit hCopt' hD1
            have hD₂sub : substClauseImg env C₂ ⊆ D := by
              intro l' hl'
              rcases mem_substClauseImg.1 hl' with ⟨l, hl, he⟩
              by_cases hlf : l = (v, false)
              · subst hlf; rw [h2_lit] at he; injection he with heq; exact heq ▸ hneg_in_D
              · exact (hiffD l').2 ⟨l, hC2sub (Finset.mem_erase.2 ⟨hlf, hl⟩), he⟩
            have hD₂opt : substClauseOpt env C₂ = some (substClauseImg env C₂) :=
              substClauseOpt_eq_some_iff.2 ⟨hno2, isClause_subset hDc hD₂sub,
                fun _ => mem_substClauseImg⟩
            rcases hsub _ (mem_substFormula.2 ⟨C₂, h₂, hD₂opt⟩) with ⟨B, hB, hBD₂⟩
            obtain ⟨r', hr', hlen', hvars'⟩ := ih
              (hsub_insert hCopt' ⟨B, hB, hBD₂.trans hD₂sub⟩ hsub) hp.2
            exact ⟨r', hr', by simp; omega, hvars'⟩
          | some D₁ =>
            cases hD2 : substClauseOpt env C₂ with
            | none =>
              have hpos_in_D : (w, b) ∈ D := by
                have h := neg_mem_of_taut_parent hC2sub hno2 h2_lit hCopt' hD2
                simpa [Std.Sat.Literal.negate] using h
              have hD₁sub : D₁ ⊆ D := by
                intro l' hl'
                rcases ((substClauseOpt_eq_some_iff.1 hD1).2.2 l').1 hl' with ⟨l, hl, he⟩
                by_cases hlt : l = (v, true)
                · subst hlt; rw [h1_lit] at he; injection he with heq; exact heq ▸ hpos_in_D
                · exact (hiffD l').2 ⟨l, hC1sub (Finset.mem_erase.2 ⟨hlt, hl⟩), he⟩
              rcases hsub D₁ (mem_substFormula.2 ⟨C₁, h₁, hD1⟩) with ⟨B, hB, hBD₁⟩
              obtain ⟨r', hr', hlen', hvars'⟩ := ih
                (hsub_insert hCopt' ⟨B, hB, hBD₁.trans hD₁sub⟩ hsub) hp.2
              exact ⟨r', hr', by simp; omega, hvars'⟩
            | some D₂ =>
              have hD1_erase : D₁.erase (w, b) ⊆ D := by
                intro l' hl'
                rcases Finset.mem_erase.1 hl' with ⟨hne, hl'⟩
                rcases ((substClauseOpt_eq_some_iff.1 hD1).2.2 l').1 hl' with ⟨l, hl, he⟩
                have hlt : l ≠ (v, true) := by
                  intro h; subst h; rw [h1_lit] at he; injection he with heq; exact hne heq.symm
                exact (hiffD l').2 ⟨l, hC1sub (Finset.mem_erase.2 ⟨hlt, hl⟩), he⟩
              have hD2_erase : D₂.erase (w, !b) ⊆ D := by
                intro l' hl'
                rcases Finset.mem_erase.1 hl' with ⟨hne, hl'⟩
                rcases ((substClauseOpt_eq_some_iff.1 hD2).2.2 l').1 hl' with ⟨l, hl, he⟩
                have hlf : l ≠ (v, false) := by
                  intro h; subst h; rw [h2_lit] at he; injection he with heq; exact hne heq.symm
                exact (hiffD l').2 ⟨l, hC2sub (Finset.mem_erase.2 ⟨hlf, hl⟩), he⟩
              rcases hsub D₁ (mem_substFormula.2 ⟨C₁, h₁, hD1⟩) with ⟨B₁, hB₁, hB₁sub⟩
              rcases hsub D₂ (mem_substFormula.2 ⟨C₂, h₂, hD2⟩) with ⟨B₂, hB₂, hB₂sub⟩
              by_cases hwb1 : (w, b) ∈ B₁
              · by_cases hwb2 : (w, !b) ∈ B₂
                · let R := if b then B₁.erase (w, true) ∪ B₂.erase (w, false)
                           else B₂.erase (w, true) ∪ B₁.erase (w, false)
                  have hRsub : R ⊆ D := by
                    intro l' hl'
                    cases b
                    · simp only [R, Bool.false_eq_true, ↓reduceIte, Finset.mem_union] at hl'
                      rcases hl' with h2' | h1'
                      · exact hD2_erase (Finset.erase_subset_erase _ hB₂sub h2')
                      · exact hD1_erase (Finset.erase_subset_erase _ hB₁sub h1')
                    · simp only [R, ↓reduceIte, Finset.mem_union] at hl'
                      rcases hl' with h1' | h2'
                      · exact hD1_erase (Finset.erase_subset_erase _ hB₁sub h1')
                      · exact hD2_erase (Finset.erase_subset_erase _ hB₂sub h2')
                  have hRstep : IsResStep Φ R := by
                    left
                    cases b
                    · exact ⟨isClause_subset hDc hRsub, B₂, hB₂, B₁, hB₁, w, hwb2, hwb1, rfl⟩
                    · exact ⟨isClause_subset hDc hRsub, B₁, hB₁, B₂, hB₂, w, hwb1, hwb2, rfl⟩
                  have hsub' : Subsumes (substFormula env (insert C Γ)) (insert R Φ) :=
                    hsub_insert hCopt' ⟨R, Finset.mem_insert_self _ _, hRsub⟩
                      (fun E hE => let ⟨B, hB, hBE⟩ := hsub E hE
                        ⟨B, Finset.mem_insert_of_mem hB, hBE⟩)
                  obtain ⟨r', hr', hlen', hvars'⟩ := ih hsub' hp.2
                  refine ⟨R :: r', ⟨hRstep, hr'⟩, by simp; omega, ?_⟩
                  intro E hE
                  rcases List.mem_cons.1 hE with rfl | hE
                  · exact (litSetVars_mono hRsub).trans hDvars
                  · exact hvars' E hE
                · have hB2D : B₂ ⊆ D := fun l' hl' =>
                    hD2_erase (Finset.mem_erase.2 ⟨fun h => hwb2 (h ▸ hl'), hB₂sub hl'⟩)
                  obtain ⟨r', hr', hlen', hvars'⟩ := ih
                    (hsub_insert hCopt' ⟨B₂, hB₂, hB2D⟩ hsub) hp.2
                  exact ⟨r', hr', by simp; omega, hvars'⟩
              · have hB1D : B₁ ⊆ D := fun l' hl' =>
                  hD1_erase (Finset.mem_erase.2 ⟨fun h => hwb1 (h ▸ hl'), hB₁sub hl'⟩)
                obtain ⟨r', hr', hlen', hvars'⟩ := ih
                  (hsub_insert hCopt' ⟨B₁, hB₁, hB1D⟩ hsub) hp.2
                exact ⟨r', hr', by simp; omega, hvars'⟩
      · obtain ⟨D₀, hD₀opt, hD₀sub⟩ := substClauseOpt_subset hC₀sub hCopt
        rcases hsub D₀ (mem_substFormula.2 ⟨C₀, h₀, hD₀opt⟩) with ⟨B, hB, hBD₀⟩
        obtain ⟨r', hr', hlen', hvars'⟩ := ih
          (hsub_insert hCopt ⟨B, hB, hBD₀.trans hD₀sub⟩ hsub) hp.2
        exact ⟨r', hr', by simp; omega, hvars'⟩

/-! ### Normalized ER extensions and proofs -/

/-- A normalized extension sequence for `Γ` (matching Section 4):
each step `(xᵢ, pᵢ, qᵢ)` is valid, satisfies `pᵢ ≠ qᵢ` (so `|extTriple| = 3` and `|Λ| = 3 * t`),
and the variables of `pᵢ` and `qᵢ` lie in `var(Γ) ∪ {x₁, …, xᵢ₋₁}`. -/
@[expose] def IsNormalizedExtSeq [DecidableEq V] (Γ : ClauseSet V)
    (steps : List (V × Literal V × Literal V)) : Prop :=
  IsExtSeq Γ steps ∧
  (∀ i (hi : i < steps.length), (steps[i]'hi).2.1 ≠ (steps[i]'hi).2.2) ∧
  (∀ i (hi : i < steps.length),
    (steps[i]'hi).2.1.1 ∈ formulaVars Γ ∪ ((extVars steps).take i).toFinset ∧
    (steps[i]'hi).2.2.1 ∈ formulaVars Γ ∪ ((extVars steps).take i).toFinset)

/-- A normalized ER proof `(steps, added)` of `Γ`. -/
@[expose] def IsNormalizedERProof [DecidableEq V] (Γ : ClauseSet V)
    (steps : List (V × Literal V × Literal V)) (added : List (Finset (Literal V))) : Prop :=
  IsNormalizedExtSeq Γ steps ∧
  IsResProof (Γ ∪ extFormula steps) added ∧
  (∀ C ∈ added, litSetVars C ⊆ formulaVars Γ ∪ (extVars steps).toFinset)

theorem card_extFormula_of_normalized [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsNormalizedExtSeq Γ steps) :
    (extFormula steps).card = 3 * steps.length := by
  have haux : ∀ (Δ : ClauseSet V) (st : List (V × Literal V × Literal V)),
      IsExtSeq Δ st →
      (∀ i (hi : i < st.length), (st[i]'hi).2.1 ≠ (st[i]'hi).2.2) →
      (extFormula st).card = 3 * st.length := by
    intro Δ st
    induction st generalizing Δ with
    | nil => intro _ _; simp [extFormula_nil]
    | cons s rest ih =>
      rcases s with ⟨x, p, q⟩
      intro hseq hne
      have hdisj := extSeq_disjoint_head_tail hseq
      rcases hseq with ⟨_, hxp, hxq, _, hrest⟩
      have hpq : p ≠ q := hne 0 (by simp)
      have hrest_ne : ∀ i (hi : i < rest.length), (rest[i]'hi).2.1 ≠ (rest[i]'hi).2.2 :=
        fun i hi => hne (i + 1) (by simp; omega)
      simp only [extFormula_cons, List.length_cons]
      rw [Finset.card_union_of_disjoint hdisj, extTriple_card_eq hxp hxq,
        ite_eq_right_iff.2 (fun h => absurd h hpq), ih _ hrest hrest_ne]
      omega
  exact haux Γ steps h.1 h.2.1

private theorem isNormalizedExtSeq_cons [DecidableEq V] {Γ : ClauseSet V}
    {x : V} {p q : Literal V} {rest : List (V × Literal V × Literal V)}
    (hx : x ∉ formulaVars Γ) (hxp : x ≠ p.1) (hxq : x ≠ q.1)
    (hpq_neg : p ≠ q.negate) (hpq_ne : p ≠ q)
    (hpΓ : p.1 ∈ formulaVars Γ) (hqΓ : q.1 ∈ formulaVars Γ)
    (hrest : IsNormalizedExtSeq (Γ ∪ extTriple x p q) rest) :
    IsNormalizedExtSeq Γ ((x, p, q) :: rest) := by
  have hseq : IsExtSeq Γ ((x, p, q) :: rest) := ⟨hx, hxp, hxq, hpq_neg, hrest.1⟩
  refine ⟨hseq, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact hpq_ne
    | succ j => exact hrest.2.1 j (by simpa using hi)
  · intro i hi
    cases i with
    | zero => simpa [extVars_cons] using ⟨hpΓ, hqΓ⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      obtain ⟨h1, h2⟩ := hrest.2.2 j hj
      have hsub : formulaVars (Γ ∪ extTriple x p q) ∪ ((extVars rest).take j).toFinset ⊆
          formulaVars Γ ∪ ((extVars ((x, p, q) :: rest)).take (j + 1)).toFinset := by
        intro v hv
        simp only [formulaVars_union, Finset.mem_union, List.mem_toFinset] at hv ⊢
        rcases hv with (hvΓ | hvT) | hvR
        · exact Or.inl hvΓ
        · rcases mem_formulaVars_extTriple.1 hvT with rfl | rfl | rfl
          · exact Or.inr (by
              rw [extVars_cons, List.take_succ_cons]
              exact List.mem_cons_self)
          · exact Or.inl hpΓ
          · exact Or.inl hqΓ
        · exact Or.inr (by
            rw [extVars_cons, List.take_succ_cons]
            exact List.mem_cons_of_mem _ hvR)
      exact ⟨hsub h1, hsub h2⟩

private theorem extTriple_subst_const_false [DecidableEq V] {env : V → LitVal V}
    {x : V} {p q : Literal V} (hx : env x = .const false)
    (hkill : evalLit env p = .const false ∨ evalLit env q = .const false ∨
      evalLit env p = (evalLit env q).neg) :
    ∀ C ∈ extTriple x p q, substClauseOpt env C = none := by
  intro C hC
  simp only [mem_extTriple] at hC
  rcases hC with rfl | rfl | rfl
  · exact substClauseOpt_eq_none_of_sat
      ⟨(x, false), Finset.mem_insert_self _ _, by simp [evalLit, hx, LitVal.neg]⟩
  · exact substClauseOpt_eq_none_of_sat
      ⟨(x, false), Finset.mem_insert_self _ _, by simp [evalLit, hx, LitVal.neg]⟩
  · rcases hkill with hp | hq | hneg
    · exact substClauseOpt_eq_none_of_sat
        ⟨p.negate, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by rw [evalLit_negate, hp]; rfl⟩
    · exact substClauseOpt_eq_none_of_sat
        ⟨q.negate,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          by rw [evalLit_negate, hq]; rfl⟩
    · cases hqev : evalLit env q with
      | const b =>
        cases b
        · exact substClauseOpt_eq_none_of_sat
            ⟨q.negate, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)), by rw [evalLit_negate, hqev]; rfl⟩
        · exact substClauseOpt_eq_none_of_sat
            ⟨p.negate, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              by rw [evalLit_negate, hneg, hqev]; rfl⟩
      | lit lq =>
        exact substClauseOpt_eq_none_of_taut (a := lq)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (by rw [evalLit_negate, hneg, LitVal.neg_neg, hqev])
          (by rw [evalLit_negate, hqev]; rfl)

private theorem extTriple_subst_const_true [DecidableEq V] {env : V → LitVal V}
    {x : V} {p q : Literal V} (hx : env x = .const true)
    (hp : evalLit env p = .const true) (hq : evalLit env q = .const true) :
    ∀ C ∈ extTriple x p q, substClauseOpt env C = none := by
  intro C hC
  simp only [mem_extTriple] at hC
  rcases hC with rfl | rfl | rfl
  · exact substClauseOpt_eq_none_of_sat
      ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hp⟩
  · exact substClauseOpt_eq_none_of_sat
      ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hq⟩
  · exact substClauseOpt_eq_none_of_sat
      ⟨(x, true), Finset.mem_insert_self _ _, by simp [evalLit, hx]⟩

private theorem extTriple_subst_lit_eq [DecidableEq V] {env : V → LitVal V}
    {x : V} {p q l₀ : Literal V} (hx : env x = .lit l₀)
    (hp : evalLit env p = .const true ∨ evalLit env p = .lit l₀)
    (hq : evalLit env q = .const true ∨ evalLit env q = .lit l₀)
    (heither : evalLit env p = .lit l₀ ∨ evalLit env q = .lit l₀) :
    ∀ C ∈ extTriple x p q, substClauseOpt env C = none := by
  intro C hC
  simp only [mem_extTriple] at hC
  rcases hC with rfl | rfl | rfl
  · rcases hp with hp | hp
    · exact substClauseOpt_eq_none_of_sat
        ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hp⟩
    · exact substClauseOpt_eq_none_of_taut (a := l₀)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _) hp (by simp [evalLit, hx, LitVal.neg])
  · rcases hq with hq | hq
    · exact substClauseOpt_eq_none_of_sat
        ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hq⟩
    · exact substClauseOpt_eq_none_of_taut (a := l₀)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _) hq (by simp [evalLit, hx, LitVal.neg])
  · rcases heither with hp' | hq'
    · exact substClauseOpt_eq_none_of_taut (a := l₀)
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by simp [evalLit, hx]) (by rw [evalLit_negate, hp']; rfl)
    · exact substClauseOpt_eq_none_of_taut (a := l₀)
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (by simp [evalLit, hx]) (by rw [evalLit_negate, hq']; rfl)

private theorem extTriple_subst_keep [DecidableEq V] {env : V → LitVal V}
    {x : V} {p q l₁ l₂ : Literal V}
    (hx : env x = .lit (x, true))
    (hp : evalLit env p = .lit l₁) (hq : evalLit env q = .lit l₂)
    (hxl1 : x ≠ l₁.1) (hxl2 : x ≠ l₂.1) (hl12 : l₁ ≠ l₂.negate) :
    substFormula env (extTriple x p q) = extTriple x l₁ l₂ := by
  have hf := isFormula_extTriple hxl1 hxl2 hl12
  have hc1 : substClauseOpt env {(x, false), p} = some {(x, false), l₁} := by
    rw [substClauseOpt_eq_some_iff]
    refine ⟨?_, hf _ (Finset.mem_insert_self _ _), fun l' => ?_⟩
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [evalLit, hx, LitVal.neg]
      · simp [hp]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨(x, false), Or.inl rfl, by simp [evalLit, hx, LitVal.neg, Std.Sat.Literal.negate]⟩
        · exact ⟨p, Or.inr rfl, hp⟩
      · rintro ⟨l, rfl | rfl, he⟩
        · simp [evalLit, hx, LitVal.neg, Std.Sat.Literal.negate] at he; exact Or.inl he.symm
        · rw [hp] at he; injection he with h; exact Or.inr h.symm
  have hc2 : substClauseOpt env {(x, false), q} = some {(x, false), l₂} := by
    rw [substClauseOpt_eq_some_iff]
    refine ⟨?_, hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), fun l' => ?_⟩
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [evalLit, hx, LitVal.neg]
      · simp [hq]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨(x, false), Or.inl rfl, by simp [evalLit, hx, LitVal.neg, Std.Sat.Literal.negate]⟩
        · exact ⟨q, Or.inr rfl, hq⟩
      · rintro ⟨l, rfl | rfl, he⟩
        · simp [evalLit, hx, LitVal.neg, Std.Sat.Literal.negate] at he; exact Or.inl he.symm
        · rw [hq] at he; injection he with h; exact Or.inr h.symm
  have hc3 : substClauseOpt env {(x, true), p.negate, q.negate} =
      some {(x, true), l₁.negate, l₂.negate} := by
    rw [substClauseOpt_eq_some_iff]
    refine ⟨?_, hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))), fun l' => ?_⟩
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · simp [evalLit, hx]
      · rw [evalLit_negate, hp]; simp [LitVal.neg]
      · rw [evalLit_negate, hq]; simp [LitVal.neg]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨(x, true), Or.inl rfl, by simp [evalLit, hx]⟩
        · exact ⟨p.negate, Or.inr (Or.inl rfl), by rw [evalLit_negate, hp]; rfl⟩
        · exact ⟨q.negate, Or.inr (Or.inr rfl), by rw [evalLit_negate, hq]; rfl⟩
      · rintro ⟨l, rfl | rfl | rfl, he⟩
        · simp [evalLit, hx] at he; exact Or.inl he.symm
        · rw [evalLit_negate, hp] at he; simp [LitVal.neg] at he; exact Or.inr (Or.inl he.symm)
        · rw [evalLit_negate, hq] at he; simp [LitVal.neg] at he; exact Or.inr (Or.inr he.symm)
  ext D
  rw [mem_substFormula]
  simp only [mem_extTriple]
  constructor
  · rintro ⟨C, rfl | rfl | rfl, hopt⟩
    · rw [hc1] at hopt; injection hopt with h; exact Or.inl h.symm
    · rw [hc2] at hopt; injection hopt with h; exact Or.inr (Or.inl h.symm)
    · rw [hc3] at hopt; injection hopt with h; exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, hc1⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hc2⟩
    · exact ⟨_, Or.inr (Or.inr rfl), hc3⟩

private theorem evalLit_eq_of_eq_var {env₁ env₂ : V → LitVal V} {l : Literal V}
    (h : env₁ l.1 = env₂ l.1) : evalLit env₁ l = evalLit env₂ l := by
  simp [evalLit, h]

private theorem evalLit_update_ne [DecidableEq V] {env : V → LitVal V} {x : V} {val : LitVal V}
    {l : Literal V} (hne : l.1 ≠ x) :
    evalLit (fun v => if v = x then val else env v) l = evalLit env l :=
  evalLit_eq_of_eq_var (by simp [hne])

private theorem substClauseOpt_congr [DecidableEq V] {env₁ env₂ : V → LitVal V}
    {C : Finset (Literal V)} (h : ∀ v ∈ litSetVars C, env₁ v = env₂ v) :
    substClauseOpt env₁ C = substClauseOpt env₂ C := by
  have hev : ∀ l ∈ C, evalLit env₁ l = evalLit env₂ l := fun l hl =>
    evalLit_eq_of_eq_var (h l.1 (mem_litSetVars.2 ⟨l.2, hl⟩))
  unfold substClauseOpt
  have h1 : (∃ l ∈ C, evalLit env₁ l = .const true) ↔ (∃ l ∈ C, evalLit env₂ l = .const true) := by
    constructor <;> rintro ⟨l, hl, he⟩ <;> exact ⟨l, hl, by rw [← hev l hl] at *; exact he⟩
  have h2 : substClauseImg env₁ C = substClauseImg env₂ C :=
    Finset.biUnion_congr rfl fun l hl => by rw [hev l hl]
  by_cases hs : ∃ l ∈ C, evalLit env₁ l = .const true
  · simp [hs, h1.1 hs]
  · simp [hs, mt h1.2 hs, h2]

private theorem substExtSeq_aux [DecidableEq V] (steps : List (V × Literal V × Literal V)) :
    ∀ (Γ₀ Δ : ClauseSet V) (env : V → LitVal V),
      IsFormula Δ →
      IsExtSeq Γ₀ steps →
      (∀ v ∈ formulaVars Δ, env v = .lit (v, true)) →
      (∀ v l, env v = .lit l → l.1 ∈ formulaVars Δ) →
      (∀ x ∈ extVars steps, x ∉ formulaVars Δ) →
      (∀ C ∈ Γ₀, substClauseOpt env C = none ∨ ∃ D ∈ Δ, substClauseOpt env C = some D) →
      ∃ (steps' : List (V × Literal V × Literal V)) (env' : V → LitVal V),
        IsNormalizedExtSeq Δ steps' ∧
        (extFormula steps').card ≤ (extFormula steps).card ∧
        (∀ v, v ∉ extVars steps → env' v = env v) ∧
        (∀ v l, env' v = .lit l → l.1 ∈ formulaVars Δ ∪ (extVars steps').toFinset) ∧
        substFormula env' (Γ₀ ∪ extFormula steps) ⊆ Δ ∪ extFormula steps' := by
  induction steps with
  | nil =>
    intro Γ₀ Δ env _ _ _ henv_ran _ hΓ₀
    refine ⟨[], env, ⟨trivial, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩,
      le_rfl, fun _ _ => rfl, fun v l h => Finset.mem_union_left _ (henv_ran v l h), ?_⟩
    intro D hD
    simp only [extFormula_nil, Finset.union_empty] at hD ⊢
    rcases mem_substFormula.1 hD with ⟨C, hC, hopt⟩
    rcases hΓ₀ C hC with hnone | ⟨E, hE, hEopt⟩
    · simp [hnone] at hopt
    · rw [hEopt] at hopt; injection hopt with h; exact h ▸ hE
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    intro Γ₀ Δ env hΔf hseq hfix henv_ran hdisj hΓ₀
    have hdisj_ht := extSeq_disjoint_head_tail hseq
    have hnodup := isExtSeq_vars_nodup hseq
    rcases hseq with ⟨hxΓ₀, hxp, hxq, hpq_neg, hrest⟩
    have hxΔ : x ∉ formulaVars Δ := hdisj x List.mem_cons_self
    have hx_not_rest : x ∉ extVars rest := (List.nodup_cons.1 hnodup.1).1
    have hrest_disj_Δ : ∀ y ∈ extVars rest, y ∉ formulaVars Δ := fun y hy =>
      hdisj y (List.mem_cons_of_mem _ hy)
    have hlit_var : ∀ r l, evalLit env r = .lit l → l.1 ∈ formulaVars Δ := fun ⟨vr, br⟩ l hl => by
      cases br
      · simp only [evalLit, Bool.false_eq_true, ↓reduceIte] at hl
        cases hv : env vr with
        | const _ => simp [hv, LitVal.neg] at hl
        | lit a =>
          simp only [hv, LitVal.neg, LitVal.lit.injEq] at hl
          have h1 := henv_ran vr a hv
          have h2 : a.1 = l.1 := by
            have := congrArg Prod.fst hl; simpa [Std.Sat.Literal.negate] using this
          exact h2 ▸ h1
      · simp only [evalLit, ↓reduceIte] at hl
        exact henv_ran vr l hl
    have hdrop : ∀ (val : LitVal V),
        (∀ l, val = .lit l → l.1 ∈ formulaVars Δ) →
        (∀ C ∈ extTriple x p q,
          substClauseOpt (fun v => if v = x then val else env v) C = none) →
        ∃ (steps' : List (V × Literal V × Literal V)) (env' : V → LitVal V),
          IsNormalizedExtSeq Δ steps' ∧
          (extFormula steps').card ≤ (extFormula ((x, p, q) :: rest)).card ∧
          (∀ v, v ∉ extVars ((x, p, q) :: rest) → env' v = env v) ∧
          (∀ v l, env' v = .lit l → l.1 ∈ formulaVars Δ ∪ (extVars steps').toFinset) ∧
          substFormula env' (Γ₀ ∪ extFormula ((x, p, q) :: rest)) ⊆ Δ ∪ extFormula steps' := by
      intro val hval_ran hkill
      let env₁ : V → LitVal V := fun v => if v = x then val else env v
      have hfix1 : ∀ v ∈ formulaVars Δ, env₁ v = .lit (v, true) := fun v hv => by
        have hne : v ≠ x := fun h => hxΔ (h ▸ hv)
        simp [env₁, hne, hfix v hv]
      have hran1 : ∀ v l, env₁ v = .lit l → l.1 ∈ formulaVars Δ := fun v l hl => by
        by_cases hv : v = x
        · simp only [env₁, hv, ↓reduceIte] at hl; exact hval_ran l hl
        · simp only [env₁, hv, ↓reduceIte] at hl; exact henv_ran v l hl
      have hΓ₁ : ∀ C ∈ Γ₀ ∪ extTriple x p q,
          substClauseOpt env₁ C = none ∨ ∃ D ∈ Δ, substClauseOpt env₁ C = some D := by
        intro C hC
        rcases Finset.mem_union.1 hC with hCΓ₀ | hCT
        · have hcongr : substClauseOpt env₁ C = substClauseOpt env C :=
            substClauseOpt_congr fun v hv => by
              have hne : v ≠ x := fun h => hxΓ₀ (Finset.mem_biUnion.2 ⟨C, hCΓ₀, h ▸ hv⟩)
              simp [env₁, hne]
          rw [hcongr]
          exact hΓ₀ C hCΓ₀
        · exact Or.inl (hkill C hCT)
      obtain ⟨steps', env', hnorm', hcard', heq', hran', hsub'⟩ :=
        ih (Γ₀ ∪ extTriple x p q) Δ env₁ hΔf hrest hfix1 hran1 hrest_disj_Δ hΓ₁
      refine ⟨steps', env', hnorm', ?_, ?_, hran', ?_⟩
      · simp only [extFormula_cons]
        rw [Finset.card_union_of_disjoint hdisj_ht]
        omega
      · intro v hv
        simp only [extVars_cons, List.mem_cons, not_or] at hv
        rw [heq' v hv.2]
        simp [env₁, hv.1]
      · simpa [extFormula_cons, Finset.union_assoc] using hsub'
    cases hp : evalLit env p with
    | const bp =>
      cases bp
      · refine hdrop (.const false) (fun _ h => by simp at h) ?_
        apply extTriple_subst_const_false (by simp)
        left; rw [evalLit_update_ne hxp.symm, hp]
      · cases hq : evalLit env q with
        | const bq =>
          cases bq
          · refine hdrop (.const false) (fun _ h => by simp at h) ?_
            apply extTriple_subst_const_false (by simp)
            right; left; rw [evalLit_update_ne hxq.symm, hq]
          · refine hdrop (.const true) (fun _ h => by simp at h) ?_
            apply extTriple_subst_const_true (by simp)
            · rw [evalLit_update_ne hxp.symm, hp]
            · rw [evalLit_update_ne hxq.symm, hq]
        | lit lq =>
          refine hdrop (.lit lq) (fun l h => by injection h with h'; exact h' ▸ hlit_var q lq hq) ?_
          apply extTriple_subst_lit_eq (l₀ := lq) (by simp)
          · left; rw [evalLit_update_ne hxp.symm, hp]
          · right; rw [evalLit_update_ne hxq.symm, hq]
          · right; rw [evalLit_update_ne hxq.symm, hq]
    | lit lp =>
      cases hq : evalLit env q with
      | const bq =>
        cases bq
        · refine hdrop (.const false) (fun _ h => by simp at h) ?_
          apply extTriple_subst_const_false (by simp)
          right; left; rw [evalLit_update_ne hxq.symm, hq]
        · refine hdrop (.lit lp)
            (fun l h => by injection h with h'; exact h' ▸ hlit_var p lp hp) ?_
          apply extTriple_subst_lit_eq (l₀ := lp) (by simp)
          · right; rw [evalLit_update_ne hxp.symm, hp]
          · left; rw [evalLit_update_ne hxq.symm, hq]
          · left; rw [evalLit_update_ne hxp.symm, hp]
      | lit lq =>
        by_cases hneg : lp = lq.negate
        · refine hdrop (.const false) (fun _ h => by simp at h) ?_
          apply extTriple_subst_const_false (by simp)
          right; right
          rw [evalLit_update_ne hxp.symm, evalLit_update_ne hxq.symm, hp, hq, hneg]
          rfl
        · by_cases heq : lp = lq
          · subst heq
            refine hdrop (.lit lp)
              (fun l h => by injection h with h'; exact h' ▸ hlit_var p lp hp) ?_
            apply extTriple_subst_lit_eq (l₀ := lp) (by simp)
            · right; rw [evalLit_update_ne hxp.symm, hp]
            · right; rw [evalLit_update_ne hxq.symm, hq]
            · left; rw [evalLit_update_ne hxp.symm, hp]
          · have hxlp : x ≠ lp.1 := fun h => hxΔ (h ▸ hlit_var p lp hp)
            have hxlq : x ≠ lq.1 := fun h => hxΔ (h ▸ hlit_var q lq hq)
            have hpq_orig : p ≠ q := fun h => by
              rw [h, hq] at hp
              injection hp with heq'
              exact heq heq'.symm
            let env₁ : V → LitVal V := fun v => if v = x then .lit (x, true) else env v
            let Δ₁ : ClauseSet V := Δ ∪ extTriple x lp lq
            have hΔ₁f : IsFormula Δ₁ := fun C hC =>
              (Finset.mem_union.1 hC).elim (hΔf C) (isFormula_extTriple hxlp hxlq hneg C)
            have hfix1 : ∀ v ∈ formulaVars Δ₁, env₁ v = .lit (v, true) := fun v hv => by
              rw [formulaVars_union, Finset.mem_union] at hv
              rcases hv with hvΔ | hvT
              · have hne : v ≠ x := fun h => hxΔ (h ▸ hvΔ)
                simp [env₁, hne, hfix v hvΔ]
              · rcases mem_formulaVars_extTriple.1 hvT with rfl | hvp | hvq
                · simp [env₁]
                · rw [hvp]
                  have hne : lp.1 ≠ x := hxlp.symm
                  simp [env₁, hne, hfix _ (hlit_var p lp hp)]
                · rw [hvq]
                  have hne : lq.1 ≠ x := hxlq.symm
                  simp [env₁, hne, hfix _ (hlit_var q lq hq)]
            have hran1 : ∀ v l, env₁ v = .lit l → l.1 ∈ formulaVars Δ₁ := fun v l hl => by
              by_cases hv : v = x
              · simp only [env₁, hv, ↓reduceIte, LitVal.lit.injEq] at hl
                subst hl
                exact formulaVars_mono Finset.subset_union_right
                  (mem_formulaVars_extTriple.2 (Or.inl rfl))
              · simp only [env₁, hv, ↓reduceIte] at hl
                exact formulaVars_mono Finset.subset_union_left (henv_ran v l hl)
            have hrest_disj_Δ₁ : ∀ y ∈ extVars rest, y ∉ formulaVars Δ₁ := fun y hy hyΔ₁ => by
              rw [formulaVars_union, Finset.mem_union] at hyΔ₁
              rcases hyΔ₁ with hyΔ | hyT
              · exact hrest_disj_Δ y hy hyΔ
              · rcases mem_formulaVars_extTriple.1 hyT with rfl | hyp | hyq
                · exact hx_not_rest hy
                · exact hrest_disj_Δ y hy (hyp ▸ hlit_var p lp hp)
                · exact hrest_disj_Δ y hy (hyq ▸ hlit_var q lq hq)
            have hsubst_T : substFormula env₁ (extTriple x p q) = extTriple x lp lq :=
              extTriple_subst_keep (by simp [env₁])
                (by rw [evalLit_update_ne hxp.symm, hp])
                (by rw [evalLit_update_ne hxq.symm, hq])
                hxlp hxlq hneg
            have hΓ₁ : ∀ C ∈ Γ₀ ∪ extTriple x p q,
                substClauseOpt env₁ C = none ∨ ∃ D ∈ Δ₁, substClauseOpt env₁ C = some D := by
              intro C hC
              rcases Finset.mem_union.1 hC with hCΓ₀ | hCT
              · have hcongr : substClauseOpt env₁ C = substClauseOpt env C :=
                  substClauseOpt_congr fun v hv => by
                    have hne : v ≠ x := fun h => hxΓ₀ (Finset.mem_biUnion.2 ⟨C, hCΓ₀, h ▸ hv⟩)
                    simp [env₁, hne]
                rw [hcongr]
                rcases hΓ₀ C hCΓ₀ with hnone | ⟨D, hD, hDopt⟩
                · exact Or.inl hnone
                · exact Or.inr ⟨D, Finset.mem_union_left _ hD, hDopt⟩
              · cases hopt : substClauseOpt env₁ C with
                | none => exact Or.inl rfl
                | some D =>
                  have hDmem : D ∈ extTriple x lp lq := by
                    rw [← hsubst_T]
                    exact mem_substFormula.2 ⟨C, hCT, hopt⟩
                  exact Or.inr ⟨D, Finset.mem_union_right _ hDmem, rfl⟩
            obtain ⟨steps', env', hnorm', hcard', heq', hran', hsub'⟩ :=
              ih (Γ₀ ∪ extTriple x p q) Δ₁ env₁ hΔ₁f hrest hfix1 hran1 hrest_disj_Δ₁ hΓ₁
            have hnorm_full : IsNormalizedExtSeq Δ ((x, lp, lq) :: steps') :=
              isNormalizedExtSeq_cons hxΔ hxlp hxlq hneg heq
                (hlit_var p lp hp) (hlit_var q lq hq) hnorm'
            refine ⟨(x, lp, lq) :: steps', env', hnorm_full, ?_, ?_, ?_, ?_⟩
            · have hdisj' := extSeq_disjoint_head_tail hnorm_full.1
              simp only [extFormula_cons]
              rw [Finset.card_union_of_disjoint hdisj', Finset.card_union_of_disjoint hdisj_ht,
                extTriple_card_eq hxlp hxlq, ite_eq_right_iff.2 (fun h => absurd h heq),
                extTriple_card_eq hxp hxq, ite_eq_right_iff.2 (fun h => absurd h hpq_orig)]
              omega
            · intro v hv
              simp only [extVars_cons, List.mem_cons, not_or] at hv
              rw [heq' v hv.2]
              simp [env₁, hv.1]
            · intro v l hl
              have h1 := hran' v l hl
              simp only [Δ₁, formulaVars_union, Finset.mem_union, List.mem_toFinset] at h1 ⊢
              rcases h1 with (hΔv | hTv) | hSv
              · exact Or.inl hΔv
              · rcases mem_formulaVars_extTriple.1 hTv with hlx | hlp | hlq
                · exact Or.inr (by rw [hlx, extVars_cons]; exact List.mem_cons_self)
                · exact Or.inl (hlp ▸ hlit_var p lp hp)
                · exact Or.inl (hlq ▸ hlit_var q lq hq)
              · exact Or.inr (by rw [extVars_cons]; exact List.mem_cons_of_mem _ hSv)
            · simpa [Δ₁, extFormula_cons, Finset.union_assoc] using hsub'

/-- Every ER proof of a CNF formula `Γ` normalizes without increasing proof size. -/
theorem erProof_normalize [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {steps : List (V × Literal V × Literal V)} {added : List (Finset (Literal V))}
    (hseq : IsExtSeq Γ steps) (hres : IsResProof (Γ ∪ extFormula steps) added) :
    ∃ (steps' : List (V × Literal V × Literal V)) (added' : List (Finset (Literal V))),
      IsNormalizedERProof Γ steps' added' ∧
      erProofSize (extFormula steps') added' ≤ erProofSize (extFormula steps) added := by
  let env₀ : V → LitVal V := fun v =>
    if v ∈ formulaVars Γ then .lit (v, true) else .const false
  have hfix : ∀ v ∈ formulaVars Γ, env₀ v = .lit (v, true) := fun v hv => by simp [env₀, hv]
  have hran : ∀ v l, env₀ v = .lit l → l.1 ∈ formulaVars Γ := fun v l hl => by
    by_cases hv : v ∈ formulaVars Γ
    · simp only [env₀, hv, ↓reduceIte, LitVal.lit.injEq] at hl
      exact hl ▸ hv
    · simp [env₀, hv] at hl
  have hdisj : ∀ x ∈ extVars steps, x ∉ formulaVars Γ := (isExtSeq_vars_nodup hseq).2
  have hΓ₀ : ∀ C ∈ Γ, substClauseOpt env₀ C = none ∨ ∃ D ∈ Γ, substClauseOpt env₀ C = some D :=
    fun C hC => Or.inr ⟨C, hC, substClauseOpt_of_vars_fixed (hΓ C hC) fun v hv =>
      hfix v (Finset.mem_biUnion.2 ⟨C, hC, hv⟩)⟩
  obtain ⟨steps', env', hnorm', hcard', _, hran', hsub'⟩ :=
    substExtSeq_aux steps Γ Γ env₀ hΓ hseq hfix hran hdisj hΓ₀
  have hsubsumes : Subsumes (substFormula env' (Γ ∪ extFormula steps)) (Γ ∪ extFormula steps') :=
    fun C hC => ⟨C, hsub' hC, Finset.Subset.rfl⟩
  obtain ⟨added', hres', hlen', hvars'⟩ :=
    isResProof_subst env' (formulaVars Γ ∪ (extVars steps').toFinset) hran' hsubsumes hres
  refine ⟨steps', added', ⟨hnorm', hres', hvars'⟩, ?_⟩
  simp only [erProofSize_eq, proofSize_eq]
  omega

/-- Every unsatisfiable CNF formula `Γ` admits a minimum-size normalized ER proof achieving
`sizeER Γ`. -/
theorem exists_minNormalizedERProof [DecidableEq V] {Γ : ClauseSet V}
    (hΓ : IsFormula Γ) (hunsat : ¬ Satisfiable Γ) :
    ∃ (steps : List (V × Literal V × Literal V)) (added : List (Finset (Literal V))),
      IsNormalizedERProof Γ steps added ∧
      (erProofSize (extFormula steps) added : ℕ∞) = sizeER Γ := by
  classical
  have hex : ∃ n : ℕ, ∃ steps added,
      IsExtSeq Γ steps ∧ IsResProof (Γ ∪ extFormula steps) added ∧
      erProofSize (extFormula steps) added = n := by
    obtain ⟨added, hres, _⟩ := exists_resProof_noNewVars_of_unsat hunsat
    exact ⟨erProofSize ∅ added, [], added, trivial,
      by simpa [extFormula_nil] using isClauseProof_mono_step (fun _ _ h => h.1) hres, rfl⟩
  let m := Nat.find hex
  obtain ⟨steps₀, added₀, hseq₀, hres₀, hsize₀⟩ := Nat.find_spec hex
  obtain ⟨steps, added, hnorm, hle⟩ := erProof_normalize hΓ hseq₀ hres₀
  refine ⟨steps, added, hnorm, ?_⟩
  apply le_antisymm
  · refine le_sInf ?_
    rintro n ⟨Λ, ad, ⟨⟨st, hst, rfl⟩, hr⟩, rfl⟩
    have hmle : erProofSize (extFormula steps₀) added₀ ≤ erProofSize (extFormula st) ad := by
      have hm : m ≤ erProofSize (extFormula st) ad := Nat.find_min' hex ⟨st, ad, hst, hr, rfl⟩
      simpa [m, hsize₀] using hm
    exact_mod_cast (hle.trans hmle)
  · exact sizeER_le_of_proof ⟨⟨steps, hnorm.1.1, rfl⟩, hnorm.2.1⟩

/-! ### Variable relabeling along injective maps -/

/-- Relabel a literal along `f : V → W`. -/
@[expose] def mapLit (f : V → W) (l : Literal V) : Literal W :=
  (f l.1, l.2)

/-- Relabel a clause along `f : V → W`. -/
@[expose] def mapClause [DecidableEq W] (f : V → W) (C : Finset (Literal V)) :
    Finset (Literal W) :=
  C.image (mapLit f)

/-- Relabel a CNF formula along `f : V → W`. -/
@[expose] def mapFormula [DecidableEq W] (f : V → W) (Γ : ClauseSet V) : ClauseSet W :=
  Γ.image (mapClause f)

theorem mapLit_eq (f : V → W) (l : Literal V) : mapLit f l = (f l.1, l.2) := rfl

theorem mem_mapClause [DecidableEq W] {f : V → W} {C : Finset (Literal V)} {l : Literal W} :
    l ∈ mapClause f C ↔ ∃ a ∈ C, mapLit f a = l := by
  simp [mapClause]

theorem mapLit_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (mapLit f) := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  simp only [mapLit, Prod.mk.injEq] at h
  exact Prod.ext (hf h.1) h.2

theorem mapLit_negate (f : V → W) (l : Literal V) :
    mapLit f l.negate = (mapLit f l).negate := by
  rcases l with ⟨v, b⟩; rfl

theorem mapClause_injective [DecidableEq W] {f : V → W} (hf : Function.Injective f) :
    Function.Injective (mapClause f) := by
  intro C₁ C₂ h
  ext l
  have := Finset.ext_iff.1 h (mapLit f l)
  simpa [mapClause, (mapLit_injective hf).eq_iff] using this

theorem mapClause_empty [DecidableEq W] (f : V → W) : mapClause f ∅ = ∅ := by
  simp [mapClause]

theorem mapClause_union [DecidableEq V] [DecidableEq W] (f : V → W) (C D : Finset (Literal V)) :
    mapClause f (C ∪ D) = mapClause f C ∪ mapClause f D :=
  Finset.image_union _ _

theorem mapClause_erase [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (C : Finset (Literal V)) (l : Literal V) :
    mapClause f (C.erase l) = (mapClause f C).erase (mapLit f l) := by
  ext x
  simp only [mapClause, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    exact ⟨fun h => hne (mapLit_injective hf h), a, ha, rfl⟩
  · rintro ⟨hne, a, ha, rfl⟩
    exact ⟨a, ⟨fun h => hne (h ▸ rfl), ha⟩, rfl⟩

theorem isTautological_mapClause_iff [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {C : Finset (Literal V)} : IsTautological (mapClause f C) ↔ IsTautological C := by
  constructor
  · rintro ⟨l, hl, hnl⟩
    rcases Finset.mem_image.1 hl with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hnl with ⟨b, hb, hbeq⟩
    have hba : b = a.negate := mapLit_injective hf (hbeq.trans (mapLit_negate f a).symm)
    exact ⟨a, ha, hba ▸ hb⟩
  · rintro ⟨a, ha, hna⟩
    exact ⟨mapLit f a, Finset.mem_image_of_mem _ ha,
      mapLit_negate f a ▸ Finset.mem_image_of_mem _ hna⟩

theorem isClause_mapClause_iff [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {C : Finset (Literal V)} : IsClause (mapClause f C) ↔ IsClause C :=
  not_congr (isTautological_mapClause_iff hf)

theorem isFormula_mapFormula [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {Γ : ClauseSet V} (hΓ : IsFormula Γ) : IsFormula (mapFormula f Γ) := by
  intro D hD
  rcases Finset.mem_image.1 hD with ⟨C, hC, rfl⟩
  exact (isClause_mapClause_iff hf).2 (hΓ C hC)

theorem litSetVars_mapClause [DecidableEq V] [DecidableEq W] (f : V → W)
    (C : Finset (Literal V)) : litSetVars (mapClause f C) = (litSetVars C).image f := by
  ext w
  simp only [mem_litSetVars, mem_mapClause, mapLit_eq, Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, heq⟩⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨a.1, ⟨a.2, ha⟩, rfl⟩
  · rintro ⟨v, ⟨b, hb⟩, rfl⟩
    exact ⟨b, (v, b), hb, rfl⟩

theorem formulaVars_mapFormula [DecidableEq V] [DecidableEq W] (f : V → W)
    (Γ : ClauseSet V) : formulaVars (mapFormula f Γ) = (formulaVars Γ).image f := by
  ext w
  simp only [mem_formulaVars, mapFormula, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, b, hb⟩
    rcases mem_mapClause.1 hb with ⟨a, ha, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨a.1, ⟨C, hC, a.2, ha⟩, rfl⟩
  · rintro ⟨v, ⟨C, hC, b, hb⟩, rfl⟩
    exact ⟨mapClause f C, ⟨C, hC, rfl⟩, b, mem_mapClause.2 ⟨(v, b), hb, rfl⟩⟩

theorem satisfiable_mapFormula_iff [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {Γ : ClauseSet V} : Satisfiable (mapFormula f Γ) ↔ Satisfiable Γ := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (f v), fun C hC => ?_⟩
    rcases hτ (mapClause f C) (Finset.mem_image_of_mem _ hC) with ⟨l, hl, hsat⟩
    rcases Finset.mem_image.1 hl with ⟨a, ha, rfl⟩
    exact ⟨a, ha, hsat⟩
  · rintro ⟨σ, hσ⟩
    let τ : W → Bool := fun w => if h : ∃ v, f v = w then σ (Classical.choose h) else false
    refine ⟨τ, fun D hD => ?_⟩
    rcases Finset.mem_image.1 hD with ⟨C, hC, rfl⟩
    rcases hσ C hC with ⟨a, ha, hsat⟩
    refine ⟨mapLit f a, Finset.mem_image_of_mem _ ha, ?_⟩
    have hex : ∃ v, f v = f a.1 := ⟨a.1, rfl⟩
    have hch : Classical.choose hex = a.1 := hf (Classical.choose_spec hex)
    simpa [mapLit, τ, hex, hch] using hsat

theorem isResStep_map [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {Γ : ClauseSet V} {C : Finset (Literal V)} (h : IsResStep Γ C) :
    IsResStep (mapFormula f Γ) (mapClause f C) := by
  rcases h with ⟨hCc, C₁, h₁, C₂, h₂, v, hv₁, hv₂, rfl⟩ | ⟨hCc, C₀, h₀, hsub⟩
  · left
    refine ⟨(isClause_mapClause_iff hf).2 hCc, mapClause f C₁, Finset.mem_image_of_mem _ h₁,
      mapClause f C₂, Finset.mem_image_of_mem _ h₂, f v,
      Finset.mem_image_of_mem _ hv₁, Finset.mem_image_of_mem _ hv₂, ?_⟩
    rw [mapClause_union, mapClause_erase hf, mapClause_erase hf]
    rfl
  · right
    exact ⟨(isClause_mapClause_iff hf).2 hCc, mapClause f C₀, Finset.mem_image_of_mem _ h₀,
      Finset.image_subset_image hsub⟩

theorem isResProof_map [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {Γ : ClauseSet V} {added : List (Finset (Literal V))} (hp : IsResProof Γ added) :
    IsResProof (mapFormula f Γ) (added.map (mapClause f)) := by
  induction added generalizing Γ with
  | nil => exact Finset.mem_image.2 ⟨∅, hp, mapClause_empty f⟩
  | cons C rest ih =>
    refine ⟨isResStep_map hf hp.1, ?_⟩
    have hins : mapFormula f (insert C Γ) = insert (mapClause f C) (mapFormula f Γ) :=
      Finset.image_insert _ _ _
    simpa [hins] using ih hp.2

theorem mapFormula_union [DecidableEq V] [DecidableEq W] (f : V → W) (Γ Δ : ClauseSet V) :
    mapFormula f (Γ ∪ Δ) = mapFormula f Γ ∪ mapFormula f Δ :=
  Finset.image_union _ _

private def mapExtStep (f : V → W) (s : V × Literal V × Literal V) : W × Literal W × Literal W :=
  (f s.1, mapLit f s.2.1, mapLit f s.2.2)

private theorem mapFormula_extTriple [DecidableEq V] [DecidableEq W] (f : V → W)
    (x : V) (p q : Literal V) :
    mapFormula f (extTriple x p q) = extTriple (f x) (mapLit f p) (mapLit f q) := by
  rcases p with ⟨vp, bp⟩; rcases q with ⟨vq, bq⟩
  ext D
  simp only [mapFormula, Finset.mem_image, mem_extTriple]
  constructor
  · rintro ⟨C, rfl | rfl | rfl, rfl⟩
    · left; simp [mapClause, mapLit]
    · right; left; simp [mapClause, mapLit]
    · right; right; simp [mapClause, mapLit, Std.Sat.Literal.negate]
  · rintro (rfl | rfl | rfl)
    · exact ⟨{(x, false), (vp, bp)}, Or.inl rfl, by simp [mapClause, mapLit]⟩
    · exact ⟨{(x, false), (vq, bq)}, Or.inr (Or.inl rfl), by simp [mapClause, mapLit]⟩
    · exact ⟨{(x, true), (vp, !bp), (vq, !bq)}, Or.inr (Or.inr rfl),
        by simp [mapClause, mapLit, Std.Sat.Literal.negate]⟩

private theorem mapFormula_extFormula [DecidableEq V] [DecidableEq W] (f : V → W)
    (steps : List (V × Literal V × Literal V)) :
    mapFormula f (extFormula steps) = extFormula (steps.map (mapExtStep f)) := by
  induction steps with
  | nil => simp [mapFormula, extFormula_nil]
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    simp [extFormula_cons, mapFormula_union, mapFormula_extTriple, mapExtStep, ih]

private theorem isExtSeq_map [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {Γ : ClauseSet V} {steps : List (V × Literal V × Literal V)}
    (h : IsExtSeq Γ steps) : IsExtSeq (mapFormula f Γ) (steps.map (mapExtStep f)) := by
  induction steps generalizing Γ with
  | nil => trivial
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h with ⟨hx, hxp, hxq, hpq, hrest⟩
    refine ⟨?_, fun h => hxp (hf h), fun h => hxq (hf h),
      fun h => hpq (mapLit_injective hf (h.trans (mapLit_negate f q).symm)), ?_⟩
    · intro hmem
      rw [formulaVars_mapFormula, Finset.mem_image] at hmem
      rcases hmem with ⟨v, hv, hfv⟩
      have heq : v = x := hf hfv
      exact hx (heq ▸ hv)
    · simpa [mapFormula_union, mapFormula_extTriple] using ih hrest

/-- Injective variable relabeling does not increase ER proof size. -/
theorem sizeER_mapFormula_le [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (Γ : ClauseSet V) :
    sizeER (mapFormula f Γ) ≤ sizeER Γ := by
  refine le_sInf ?_
  rintro n ⟨Λ, added, ⟨⟨steps, hseq, rfl⟩, hres⟩, rfl⟩
  have her : IsERProof (mapFormula f Γ) (mapFormula f (extFormula steps))
      (added.map (mapClause f)) := by
    refine ⟨⟨steps.map (mapExtStep f), isExtSeq_map hf hseq,
      mapFormula_extFormula f steps⟩, ?_⟩
    rw [← mapFormula_union]
    exact isResProof_map hf hres
  have hcard : (mapFormula f (extFormula steps)).card = (extFormula steps).card :=
    Finset.card_image_of_injective _ (mapClause_injective hf)
  have hle := sizeER_le_of_proof her
  simpa [erProofSize_eq, proofSize_eq, hcard] using hle

private theorem mapLit_injOn_image [DecidableEq W] {f : V → W} {g : W → V}
    (hfg : ∀ v, g (f v) = v) {S : Finset V} {l₁ l₂ : Literal W}
    (h1 : l₁.1 ∈ S.image f) (h2 : l₂.1 ∈ S.image f) (heq : mapLit g l₁ = mapLit g l₂) :
    l₁ = l₂ := by
  rcases Finset.mem_image.1 h1 with ⟨v₁, _, hv₁⟩
  rcases Finset.mem_image.1 h2 with ⟨v₂, _, hv₂⟩
  rcases l₁ with ⟨w₁, b₁⟩; rcases l₂ with ⟨w₂, b₂⟩
  simp only at hv₁ hv₂
  subst hv₁; subst hv₂
  simp only [mapLit, hfg, Prod.mk.injEq] at heq
  exact Prod.ext (heq.1 ▸ rfl) heq.2

private theorem isClause_mapClause_inv [DecidableEq V] [DecidableEq W]
    {f : V → W} {g : W → V} (hfg : ∀ v, g (f v) = v)
    {C : Finset (Literal W)} {S : Finset V} (hvars : litSetVars C ⊆ S.image f)
    (hC : IsClause C) : IsClause (mapClause g C) := by
  rintro ⟨a, ha, hna⟩
  rcases Finset.mem_image.1 ha with ⟨l₁, hl₁, heq₁⟩
  rcases Finset.mem_image.1 hna with ⟨l₂, hl₂, heq₂⟩
  have h1 := hvars (mem_litSetVars.2 ⟨l₁.2, hl₁⟩)
  have h2 := hvars (mem_litSetVars.2 ⟨l₂.2, hl₂⟩)
  have hneg : mapLit g l₁.negate = mapLit g l₂ := by
    rw [mapLit_negate, heq₁, heq₂]
  have h1n : l₁.negate.1 ∈ S.image f := by
    rcases l₁ with ⟨w₁, b₁⟩; exact h1
  have hl2eq : l₁.negate = l₂ := mapLit_injOn_image hfg h1n h2 hneg
  exact hC ⟨l₁, hl₁, hl2eq ▸ hl₂⟩

private theorem isTautological_mapClause_inv [DecidableEq V]
    {g : W → V} {L : Finset (Literal W)} (ht : IsTautological L) :
    IsTautological (mapClause g L) := by
  rcases ht with ⟨l, hl, hnl⟩
  exact ⟨mapLit g l, Finset.mem_image_of_mem _ hl,
    mapLit_negate g l ▸ Finset.mem_image_of_mem _ hnl⟩

private theorem isSBCStep_pullback [DecidableEq V] [DecidableEq W]
    {f : V → W} {g : W → V} (hfg : ∀ v, g (f v) = v)
    {S : Finset V} {Φ : ClauseSet W} {C : Finset (Literal W)}
    (hΦvars : formulaVars Φ ⊆ S.image f) (hCvars : litSetVars C ⊆ S.image f)
    (hstep : IsSBCStep Φ C) :
    IsSBCStep (mapFormula g Φ) (mapClause g C) := by
  rcases hstep with (⟨hCc, C₁, h₁, C₂, h₂, w, hw₁, hw₂, rfl⟩ | ⟨hCc, C₀, h₀, hsub⟩) |
      ⟨L, hCc, hLne, hLsub, hblk⟩
  · left; left
    have h1vars : litSetVars C₁ ⊆ S.image f :=
      (Finset.subset_biUnion_of_mem litSetVars h₁).trans hΦvars
    have h2vars : litSetVars C₂ ⊆ S.image f :=
      (Finset.subset_biUnion_of_mem litSetVars h₂).trans hΦvars
    have hw_in : w ∈ S.image f := h1vars (mem_litSetVars.2 ⟨true, hw₁⟩)
    refine ⟨isClause_mapClause_inv hfg hCvars hCc, mapClause g C₁, Finset.mem_image_of_mem _ h₁,
      mapClause g C₂, Finset.mem_image_of_mem _ h₂, g w,
      Finset.mem_image_of_mem _ hw₁, Finset.mem_image_of_mem _ hw₂, ?_⟩
    ext a
    simp only [mapClause, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨l, ⟨hne, hl₁⟩ | ⟨hne, hl₂⟩, rfl⟩
      · left
        refine ⟨fun heq => hne (mapLit_injOn_image hfg
          (h1vars (mem_litSetVars.2 ⟨l.2, hl₁⟩)) hw_in heq), l, hl₁, rfl⟩
      · right
        refine ⟨fun heq => hne (mapLit_injOn_image hfg
          (h2vars (mem_litSetVars.2 ⟨l.2, hl₂⟩)) hw_in heq), l, hl₂, rfl⟩
    · rintro (⟨hne, l, hl₁, rfl⟩ | ⟨hne, l, hl₂, rfl⟩)
      · exact ⟨l, Or.inl ⟨fun h => hne (by subst h; rfl), hl₁⟩, rfl⟩
      · exact ⟨l, Or.inr ⟨fun h => hne (by subst h; rfl), hl₂⟩, rfl⟩
  · left; right
    exact ⟨isClause_mapClause_inv hfg hCvars hCc, mapClause g C₀, Finset.mem_image_of_mem _ h₀,
      Finset.image_subset_image hsub⟩
  · right
    refine ⟨mapClause g L, isClause_mapClause_inv hfg hCvars hCc, Finset.Nonempty.image hLne _,
      Finset.image_subset_image hLsub, ?_⟩
    intro D' hD' hneg hdisj
    rcases Finset.mem_image.1 hD' with ⟨D, hD, rfl⟩
    have hDvars : litSetVars D ⊆ S.image f :=
      (Finset.subset_biUnion_of_mem litSetVars hD).trans hΦvars
    have hLvars : litSetVars L ⊆ S.image f := (litSetVars_mono hLsub).trans hCvars
    have hnegW : ¬ Disjoint D (negateLitSet L) := by
      intro hd
      apply hneg
      rw [Finset.disjoint_left] at hd ⊢
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨l₁, hl₁, rfl⟩
      rw [mem_negateLitSet, mapClause, Finset.mem_image] at hx2
      rcases hx2 with ⟨l₂, hl₂, hbeq⟩
      have h1 := hDvars (mem_litSetVars.2 ⟨l₁.2, hl₁⟩)
      have h2 := hLvars (mem_litSetVars.2 ⟨l₂.2, hl₂⟩)
      have h2n : l₂.negate.1 ∈ S.image f := by rcases l₂ with ⟨w₂, b₂⟩; exact h2
      have heq : l₁ = l₂.negate := mapLit_injOn_image hfg h1 h2n (by
        rw [mapLit_negate]
        simpa using (congrArg Std.Sat.Literal.negate hbeq).symm)
      exact hd hl₁ (heq ▸ mem_negateLitSet.2 (by simpa using hl₂))
    have hdisjW : Disjoint D L := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro l hlD hlL
      exact hdisj (Finset.mem_image_of_mem _ hlD) (Finset.mem_image_of_mem _ hlL)
    have htW := hblk D hD hnegW hdisjW
    have hsub_taut : mapClause g ((C \ L) ∪ (D \ negateLitSet L)) ⊆
        (mapClause g C \ mapClause g L) ∪ (mapClause g D \ negateLitSet (mapClause g L)) := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨l, hl, rfl⟩
      rcases Finset.mem_union.1 hl with hCL | hDL
      · rcases Finset.mem_sdiff.1 hCL with ⟨hlC, hlL⟩
        apply Finset.mem_union_left
        refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hlC, fun hmem => hlL ?_⟩
        rcases Finset.mem_image.1 hmem with ⟨l₂, hl₂, heq⟩
        have heq' := mapLit_injOn_image hfg (hCvars (mem_litSetVars.2 ⟨l.2, hlC⟩))
          (hLvars (mem_litSetVars.2 ⟨l₂.2, hl₂⟩)) heq.symm
        exact heq' ▸ hl₂
      · rcases Finset.mem_sdiff.1 hDL with ⟨hlD, hlNL⟩
        apply Finset.mem_union_right
        refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hlD, fun hmem => hlNL ?_⟩
        rw [mem_negateLitSet, mapClause, Finset.mem_image] at hmem
        rcases hmem with ⟨l₂, hl₂, hba⟩
        have h2n : l₂.negate.1 ∈ S.image f := by
          have h := hLvars (mem_litSetVars.2 ⟨l₂.2, hl₂⟩)
          rcases l₂ with ⟨w₂, b₂⟩; exact h
        have heq' := mapLit_injOn_image hfg (hDvars (mem_litSetVars.2 ⟨l.2, hlD⟩)) h2n
          (by rw [mapLit_negate]; simpa using (congrArg Std.Sat.Literal.negate hba).symm)
        exact heq' ▸ mem_negateLitSet.2 (by simpa using hl₂)
    exact isTautological_mono hsub_taut (isTautological_mapClause_inv htW)

/-- `SBC⁻` proof size does not decrease under injective variable relabeling. -/
theorem sizeSBCMinus_le_mapFormula [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (Γ : ClauseSet V) :
    sizeSBCMinus Γ ≤ sizeSBCMinus (mapFormula f Γ) := by
  classical
  by_cases hne : Nonempty V
  · rcases hne with ⟨v₀⟩
    let g : W → V := fun w => if h : ∃ v, f v = w then Classical.choose h else v₀
    have hfg : ∀ v, g (f v) = v := fun v => by
      have hex : ∃ u, f u = f v := ⟨v, rfl⟩
      simpa [g, hex] using hf (Classical.choose_spec hex)
    have hmap_back : mapFormula g (mapFormula f Γ) = Γ := by
      ext C
      simp only [mapFormula, Finset.mem_image]
      constructor
      · rintro ⟨D, ⟨A, hA, rfl⟩, rfl⟩
        have heq : mapClause g (mapClause f A) = A := by
          ext l; simp only [mapClause, Finset.mem_image]
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa [mapLit, hfg] using hb
          · intro hl; exact ⟨mapLit f l, ⟨l, hl, rfl⟩, by simp [mapLit, hfg]⟩
        rw [heq]; exact hA
      · intro hC
        refine ⟨mapClause f C, ⟨C, hC, rfl⟩, ?_⟩
        ext l; simp only [mapClause, Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa [mapLit, hfg] using hb
        · intro hl; exact ⟨mapLit f l, ⟨l, hl, rfl⟩, by simp [mapLit, hfg]⟩
    refine le_minProofSize_of_forall fun added hp => ?_
    suffices hgen : ∀ (Φ : ClauseSet W) (ad : List (Finset (Literal W))),
        formulaVars Φ ⊆ (formulaVars Γ).image f →
        IsClauseProof (NoNewVars (mapFormula f Γ) IsSBCStep) Φ ad →
        IsClauseProof (NoNewVars Γ IsSBCStep) (mapFormula g Φ) (ad.map (mapClause g)) by
      have hp' := hgen (mapFormula f Γ) added (by rw [formulaVars_mapFormula]) hp
      rw [hmap_back] at hp'
      simpa [proofSize_eq] using sizeSBCMinus_le_of_proof hp'
    intro Φ ad
    induction ad generalizing Φ with
    | nil =>
      intro _ h0
      exact Finset.mem_image.2 ⟨∅, h0, mapClause_empty g⟩
    | cons C rest ih =>
      intro hΦvars h
      have hCvars : litSetVars C ⊆ (formulaVars Γ).image f := by
        simpa [formulaVars_mapFormula] using h.1.2
      have hstep' : IsSBCStep (mapFormula g Φ) (mapClause g C) :=
        isSBCStep_pullback hfg hΦvars hCvars h.1.1
      have hvars' : litSetVars (mapClause g C) ⊆ formulaVars Γ := by
        intro v hv
        rw [litSetVars_mapClause, Finset.mem_image] at hv
        rcases hv with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.1 (hCvars hw) with ⟨u, hu, rfl⟩
        simpa [hfg] using hu
      have hΦ' : formulaVars (insert C Φ) ⊆ (formulaVars Γ).image f := by
        rw [formulaVars_insert]
        exact Finset.union_subset hCvars hΦvars
      have hins : mapFormula g (insert C Φ) = insert (mapClause g C) (mapFormula g Φ) :=
        Finset.image_insert _ _ _
      exact ⟨⟨hstep', hvars'⟩, by simpa [hins] using ih (insert C Φ) hΦ' h.2⟩
  · rw [not_nonempty_iff] at hne
    by_cases h0 : (∅ : Finset (Literal V)) ∈ Γ
    · have h1 : IsSBCMinusProof Γ [] := h0
      have hle := sizeSBCMinus_le_of_proof h1
      refine hle.trans (le_minProofSize_of_forall fun added _ => ?_)
      simp [proofSize_eq]
    · have hsat : Satisfiable (mapFormula f Γ) := by
        refine ⟨fun _ => false, fun D hD => ?_⟩
        rcases Finset.mem_image.1 hD with ⟨C, hC, rfl⟩
        have hCe : C = ∅ := by ext ⟨v, _⟩; exact isEmptyElim v
        exact absurd (hCe ▸ hC) h0
      have hΓf : IsFormula (mapFormula f Γ) := by
        intro D hD
        rcases Finset.mem_image.1 hD with ⟨C, _, rfl⟩
        have hCe : C = ∅ := by ext ⟨v, _⟩; exact isEmptyElim v
        rw [hCe, mapClause_empty]; exact isClause_empty
      rw [sizeSBCMinus_eq_top_of_sat hΓf hsat]
      exact le_top

end Papers.lipics_stacs_2024_59

end
