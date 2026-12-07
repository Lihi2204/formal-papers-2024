module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.BaseCalculi

/-!
# Height-Preserving Parameter Substitution (`Lemma 1.2`)

This module formalizes Lemma 1.2 of Andrzej Indrzejczak,
*"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming Operators"*
(`arXiv:2412.01414`, Section 3.1, line 495):

If `⊢_k Γ ⇒ Δ` in a sequent calculus `spec` whose extra axioms, stratification condition, and
optional Tennant relations are preserved under parameter renaming `[b₁ / b₂]`, then
`⊢_k Γ[b₁/b₂] ⇒ Δ[b₁/b₂]` with the exact same derivation height bound `k`.

## Main declarations

- `ParamSubstClosed`: closure of a `CalcSpec` under parameter renaming `[b₁ / b₂]`.
- `paramSubstClosed_of_standard`: automatic `ParamSubstClosed` instance for calculi without
  extra axioms, Tennant relations, or custom stratification predicates.
- `exists_substParam_deriv`: constructive height-preserving parameter substitution on
  `TFODeriv` trees (renaming eigenvariables via `freshParam` to avoid capture).
- `substParam_provesWithin`: Lemma 1.2 (`ProvesWithin spec k s →
  ProvesWithin spec k (substParamSequent b₁ b₂ s)`).
- `substParam_proves`: parameter substitution admissibility for `Proves`.

## Source correspondence

- `main.tex` (`Lemma 1.2`, lines 490–501):
  `exists_substParam_deriv`, `substParam_provesWithin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section ParamSubst

variable {P : Type u} {ar : P → ℕ}

/-! ### Multiset and Freshness Helpers for `substParam` -/

@[simp]
theorem substParamMultiset_singleton (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
    substParamMultiset b₁ b₂ {φ} = {substParamFormula b₁ b₂ φ} :=
  Multiset.map_singleton _ _

theorem not_mem_paramsTerm_substParamTerm {b₁ b₂ c : ℕ} {t : TFOTerm P ar}
    (hc : c ∉ paramsTerm t) (hcb₂ : c ≠ b₂) :
    c ∉ paramsTerm (substParamTerm b₁ b₂ t) := by
  intro h
  have := paramsTerm_substParamTerm_subset b₁ b₂ t h
  simp only [Finset.mem_union, Finset.mem_singleton] at this
  rcases this with h₁ | h₂
  · exact hc h₁
  · exact hcb₂ h₂

@[simp]
theorem isThreeLLPair_substParam {memPred : P} {hmem : ar memPred = 2}
    (b₁ b₂ : ℕ) {t t' : TFOTerm P ar} {φ₁ φ₂ : TFOFormula P ar}
    (h : IsThreeLLPair memPred hmem t t' φ₁ φ₂) :
    IsThreeLLPair memPred hmem (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
      (substParamFormula b₁ b₂ φ₁) (substParamFormula b₁ b₂ φ₂) := by
  rcases h with ⟨t'', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · refine ⟨substParamTerm b₁ b₂ t'', Or.inl ⟨?_, ?_⟩⟩
    · rw [h₁]; simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> simp
    · rw [h₂]; simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> simp
  · refine ⟨substParamTerm b₁ b₂ t'', Or.inr ⟨?_, ?_⟩⟩
    · rw [h₁]; simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> simp
    · rw [h₂]; simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> simp

@[simp]
theorem atLeastTwoComplex_substParam (b₁ b₂ : ℕ) {t t' t'' : TFOTerm P ar}
    (h : AtLeastTwoComplex t t' t'') :
    AtLeastTwoComplex (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
      (substParamTerm b₁ b₂ t'') := by
  simp only [atLeastTwoComplex_def, isParamTerm_substParam] at h ⊢
  exact h

/-! ### Closure of `CalcSpec` Under Parameter Renaming -/

/-- Closure condition ensuring that a `CalcSpec` is invariant under parameter renaming
`[b₁ / b₂]`. -/
structure ParamSubstClosed (spec : CalcSpec P ar) : Prop where
  /-- Extra axiomatic sequents are closed under parameter renaming. -/
  extraAxioms_closed :
    ∀ {b₁ b₂ : ℕ} {s : Sequent P ar},
      s ∈ spec.extraAxioms → substParamSequent b₁ b₂ s ∈ spec.extraAxioms
  /-- Stratification predicate is closed under parameter renaming. -/
  isStratified_closed :
    ∀ {b₁ b₂ : ℕ} {φ : TFOFormula P ar},
      φ ∈ spec.isStratified → substParamFormula b₁ b₂ φ ∈ spec.isStratified
  /-- Optional Tennant relations commute with parameter renaming. -/
  tennantRel_closed :
    ∀ {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar},
      (spec.freeTennantRel = some R ∨ spec.classicalTennantRel = some R) →
      ∀ (b₁ b₂ : ℕ) (s t : TFOTerm P ar),
        substParamFormula b₁ b₂ (R s t) = R (substParamTerm b₁ b₂ s) (substParamTerm b₁ b₂ t)

/-- Automatic `ParamSubstClosed` proof for calculi without extra axioms, Tennant relations,
or custom stratification predicates. -/
theorem paramSubstClosed_of_standard {spec : CalcSpec P ar}
    (hex : spec.extraAxioms = ∅)
    (hstrat : spec.isStratified = ∅)
    (hft : spec.freeTennantRel = none)
    (hct : spec.classicalTennantRel = none) :
    ParamSubstClosed spec where
  extraAxioms_closed := by simp [hex]
  isStratified_closed := by simp [hstrat]
  tennantRel_closed := by simp [hft, hct]

/-! ### Height-Preserving Parameter Substitution (`Lemma 1.2`) -/

private theorem rename_eigenvariable_inst {x a c : ℕ} {φ : TFOFormula P ar}
    (ha : a ∉ paramsFormula φ) :
    substParamFormula a c (instBVarFormula x (.param a) φ) =
      instBVarFormula x (.param c) φ :=
  substParamFormula_instBVar_fresh ha

private def castSeq {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_castSeq {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeq d h).height = d.height := by
  subst h; rfl

/-- Constructive height-preserving parameter substitution on derivation trees (`Lemma 1.2` of
`main.tex`, line 495): given a derivation `d` of `Γ ⇒ Δ` of height `≤ k`, there is a derivation
`d'` of `Γ[b₁/b₂] ⇒ Δ[b₁/b₂]` of height `≤ k`. -/
theorem exists_substParam_deriv {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec) :
    ∀ (k : ℕ) {Γ Δ : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨Γ, Δ⟩),
      d.height ≤ k →
      ∀ (b₁ b₂ : ℕ),
        ∃ d' : TFODeriv spec ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩,
          d'.height ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Γ Δ d hk b₁ b₂
    cases d with
    | ax φ Γ₀ Δ₀ =>
      exact ⟨castSeq (.ax (substParamFormula b₁ b₂ φ) (substParamMultiset b₁ b₂ Γ₀)
        (substParamMultiset b₁ b₂ Δ₀)) (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; exact hk⟩
    | extraAx hs =>
      exact ⟨.extraAx (hclosed.extraAxioms_closed hs), hk⟩
    | cut hcut d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.cut hcut hd₁c hd₂c) (by simp only [substParamMultiset_add]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | weakL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      exact ⟨castSeq (.weakL (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; change _ + 1 ≤ k; omega⟩
    | weakR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      exact ⟨castSeq (.weakR (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; change _ + 1 ≤ k; omega⟩
    | contrL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.contrL (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | contrR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.contrR (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | negL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.negL hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | negR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.negR hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | andL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.andL hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | andR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.andR hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | orL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.orL hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | orR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.orR hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | impL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.impL hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | impR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.impR hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | iffL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.iffL hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | iffR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨castSeq (.iffR hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | @allL hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.allL hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | @allR hclass x a φ Γ Δ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_not_mem haΓ, substParamMultiset_cons,
          substParamMultiset_not_mem haΔ, rename_eigenvariable_inst haφ])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeq (.allR hclass x c hfresh' hd₁'')
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁'', height_castSeq]; omega⟩
    | @exL hclass x a φ Γ Δ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_not_mem haΔ, rename_eigenvariable_inst haφ])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeq (.exL hclass x c hfresh' hd₁'')
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁'', height_castSeq]; omega⟩
    | @exR hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.exR hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | @allLF hfree x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.allLF hfree x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula, ← existsTerm_substParam]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | @allRF hfree x a φ Γ Δ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ, ← existsTerm_substParam,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          ← existsTerm_substParam, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeq (.allRF hfree x c hfresh' hd₁'')
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁'', height_castSeq]; omega⟩
    | @exLF hfree x a φ Γ Δ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          ← existsTerm_substParam, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          ← existsTerm_substParam, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeq (.exLF hfree x c hfresh' hd₁'')
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁'', height_castSeq]; omega⟩
    | @exRF hfree x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.exRF hfree x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula, ← existsTerm_substParam]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | strict hstr t ht hatom d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, ← existsTerm_substParam]; rfl)
      exact ⟨castSeq (.strict hstr (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (isAtomicWithArg_substParam hatom) hd₁c)
        (by simp only [substParamMultiset_cons]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | ref href t ht d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      exact ⟨.ref href (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c,
        by change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | refPrime href b d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c : TFODeriv spec
          { ant := .eq (.param (if b = b₁ then b₂ else b)) (.param (if b = b₁ then b₂ else b)) ::ₘ
              substParamMultiset b₁ b₂ Γ,
            suc := substParamMultiset b₁ b₂ Δ } :=
        castSeq d₁' (by
          simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
            ← apply_ite TFOTerm.param])
      exact ⟨.refPrime href (if b = b₁ then b₂ else b) hd₁c,
        by change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | refN href t ht d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      exact ⟨castSeq (.refN href (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c)
        (by simp only [substParamMultiset_cons, ← existsTerm_substParam]),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.twoLL h2ll x (substParamTerm b₁ b₂ t₁) (substParamTerm b₁ b₂ t₂)
        ((locallyClosedTerm_substParam b₁ b₂ t₁).mpr ht₁)
        ((locallyClosedTerm_substParam b₁ b₂ t₂).mpr ht₂)
        ((isAtomic_substParam b₁ b₂ _).mpr hatom) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | twoLLRestricted h2llr x t₁ t₂ ht₁ ht₂ hcond d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.twoLLRestricted h2llr x (substParamTerm b₁ b₂ t₁)
        (substParamTerm b₁ b₂ t₂)
        ((locallyClosedTerm_substParam b₁ b₂ t₁).mpr ht₁)
        ((locallyClosedTerm_substParam b₁ b₂ t₂).mpr ht₂)
        (isTwoLLRestricted_substParam hcond) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁c, hd₂c, height_castSeq]; omega⟩
    | oneLL h1ll x t₁ t₂ ht₁ ht₂ hcond d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeq (.oneLL h1ll x (substParamTerm b₁ b₂ t₁) (substParamTerm b₁ b₂ t₂)
        ((locallyClosedTerm_substParam b₁ b₂ t₁).mpr ht₁)
        ((locallyClosedTerm_substParam b₁ b₂ t₂).mpr ht₂)
        (isOneLLAllowed_substParam hcond) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | @ext hext x a φ ψ htφ htψ Γ Δ hfresh d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, haψ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsFormula ψ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsFormula ψ ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcψ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a c with ⟨d₂c, hd₂c⟩
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, rename_eigenvariable_inst haψ])
      let hd₂c' := castSeq d₂c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, rename_eigenvariable_inst haψ])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) hd₂c' (by simp only [hd₂c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      let hd₂'' := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsFormula (substParamFormula b₁ b₂ ψ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcψ hcb₂⟩
      exact ⟨castSeq (.ext hext x c ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr htφ)
          ((locallyClosedTerm_substParam b₁ b₂ (.tfo x ψ)).mpr htψ) hfresh' hd₁'' hd₂'')
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁'', hd₂'', height_castSeq]; omega⟩
    | av hav x y ht₁ ht₂ halpha d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula, substParamTerm]; rfl)
      exact ⟨.av hav x y ((locallyClosedTerm_substParam b₁ b₂ _).mpr ht₁)
          ((locallyClosedTerm_substParam b₁ b₂ _).mpr ht₂)
          (isAlphaVariant_substParam halpha) hd₁c,
        by change _ + 1 ≤ k; simp only [hd₁c, height_castSeq]; omega⟩
    | @extAV hextav x y a b φ ψ ht₁ ht₂ Γ Δ hab hfa hfb d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfa hfb
      rcases hfa with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, haψ⟩
      rcases hfb with ⟨⟨⟨hbΓ, hbΔ⟩, hbφ⟩, hbψ⟩
      let ca := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsFormula ψ ∪ {b₁, b₂, b})
      have hca : ca ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsFormula ψ ∪ {b₁, b₂, b} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hca
      rcases hca with ⟨⟨⟨⟨hcaΓ, hcaΔ⟩, hcaφ⟩, hcaψ⟩, hcab₁, hcab₂, hcab⟩
      let cb := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsFormula ψ ∪ {b₁, b₂, ca})
      have hcb : cb ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsFormula ψ ∪ {b₁, b₂, ca} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hcb
      rcases hcb with ⟨⟨⟨⟨hcbΓ, hcbΔ⟩, hcbφ⟩, hcbψ⟩, hcbb₁, hcbb₂, hcbca⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a ca with ⟨d₁a, hd₁a⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a ca with ⟨d₂a, hd₂a⟩
      have ha_inst_ψ : substParamFormula a ca (instBVarFormula y (.param b) ψ) =
          instBVarFormula y (.param b) ψ := by
        apply substParamFormula_not_mem
        intro h
        have := paramsFormula_instBVarFormula_subset y (.param b) ψ h
        simp [paramsTerm, haψ, hab] at this
      have ha_inst_φ : substParamFormula a ca (instBVarFormula x (.param a) φ) =
          instBVarFormula x (.param ca) φ := rename_eigenvariable_inst haφ
      let hd₁a' := castSeq d₁a (by
        simp only [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_not_mem haΔ, substParamFormula, substParamTerm, ↓reduceIte,
          hab.symm, ha_inst_φ, ha_inst_ψ]; rfl)
      let hd₂a' := castSeq d₂a (by
        simp only [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_not_mem haΔ, substParamFormula, substParamTerm, ↓reduceIte,
          hab.symm, ha_inst_φ, ha_inst_ψ]; rfl)
      rcases ih (k - 1) (by omega) hd₁a' (by simp only [hd₁a', height_castSeq]; omega) b cb with
        ⟨d₁ab, hd₁ab⟩
      rcases ih (k - 1) (by omega) hd₂a' (by simp only [hd₂a', height_castSeq]; omega) b cb with
        ⟨d₂ab, hd₂ab⟩
      have hb_inst_φ : substParamFormula b cb (instBVarFormula x (.param ca) φ) =
          instBVarFormula x (.param ca) φ := by
        apply substParamFormula_not_mem
        intro h
        have := paramsFormula_instBVarFormula_subset x (.param ca) φ h
        simp [paramsTerm, hbφ, Ne.symm hcab] at this
      have hb_inst_ψ : substParamFormula b cb (instBVarFormula y (.param b) ψ) =
          instBVarFormula y (.param cb) ψ := rename_eigenvariable_inst hbψ
      let hd₁ab' := castSeq d₁ab (by
        simp only [substParamMultiset_cons, substParamMultiset_not_mem hbΓ,
          substParamMultiset_not_mem hbΔ, substParamFormula, substParamTerm, ↓reduceIte,
          hcab, hb_inst_φ, hb_inst_ψ]; rfl)
      let hd₂ab' := castSeq d₂ab (by
        simp only [substParamMultiset_cons, substParamMultiset_not_mem hbΓ,
          substParamMultiset_not_mem hbΔ, substParamFormula, substParamTerm, ↓reduceIte,
          hcab, hb_inst_φ, hb_inst_ψ]; rfl)
      rcases ih (k - 1) (by omega) hd₁ab' (by simp only [hd₁ab', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) hd₂ab' (by simp only [hd₂ab', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamFormula_instBVarFormula,
          substParamTerm, hcab₁, hcbb₁, ↓reduceIte]; rfl)
      let hd₂'' := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamFormula_instBVarFormula,
          substParamTerm, hcab₁, hcbb₁, ↓reduceIte]; rfl)
      have hfa' : ca ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsFormula (substParamFormula b₁ b₂ ψ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcaΓ hcab₂,
          not_mem_paramsMultiset_substParamMultiset hcaΔ hcab₂⟩,
          not_mem_paramsFormula_substParamFormula hcaφ hcab₂⟩,
          not_mem_paramsFormula_substParamFormula hcaψ hcab₂⟩
      have hfb' : cb ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsFormula (substParamFormula b₁ b₂ ψ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcbΓ hcbb₂,
          not_mem_paramsMultiset_substParamMultiset hcbΔ hcbb₂⟩,
          not_mem_paramsFormula_substParamFormula hcbφ hcbb₂⟩,
          not_mem_paramsFormula_substParamFormula hcbψ hcbb₂⟩
      exact ⟨castSeq (.extAV hextav x y ca cb
          ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr ht₁)
          ((locallyClosedTerm_substParam b₁ b₂ (.tfo y ψ)).mpr ht₂)
          (Ne.symm hcbca) hfa' hfb' hd₁'' hd₂'')
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]; change max _ _ + 1 ≤ k
          simp only [hd₁'', hd₂'', height_castSeq]; omega⟩
    | @witnessParam hwit a x φ ht Γ Δ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      let hd₁c' := castSeq d₁c (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm, ↓reduceIte,
          substParamMultiset_not_mem (b₂ := c) haΓ,
          substParamMultiset_not_mem (b₂ := c) haΔ,
          substParamFormula_not_mem (b₂ := c) haφ]; rfl)
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm, hcb₁, ↓reduceIte]
         ; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeq (.witnessParam hwit c x
        ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr ht) hfresh' hd₁'') (by rfl),
        by rw [height_castSeq]; change _ + 1 ≤ k; simp only [hd₁'', height_castSeq]; omega⟩
    | @tennantFreeR R hrel x a t ht φ Γ Δ hfresh d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, hat⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsTerm t ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsTerm t ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hct⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a c with ⟨d₂c, hd₂c⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) a c with ⟨d₃c, hd₃c⟩
      have hR := hclosed.tennantRel_closed (Or.inl hrel)
      let hd₂c' := castSeq d₂c (by
        rw [substParamMultiset_cons, substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          ← existsTerm_substParam, rename_eigenvariable_inst haφ, hR, substParamTerm_not_mem hat]
       )
      let hd₃c' := castSeq d₃c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, hR, substParamTerm_not_mem hat]
       )
      rcases ih (k - 1) (by omega) hd₂c' (by simp only [hd₂c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) hd₃c' (by simp only [hd₃c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₃', hd₃'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, ← existsTerm_substParam]; rfl)
      let hd₂'' := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          ← existsTerm_substParam, hR, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      let hd₃'' := castSeq d₃' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          hR, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsTerm (substParamTerm b₁ b₂ t) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩
      exact ⟨castSeq (.tennantFreeR hrel x c (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hfresh' hd₁'' hd₂'' hd₃'')
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩
    | @tennantFreeE1 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃', hd₃'⟩
      have hR := hclosed.tennantRel_closed (Or.inl hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, ← existsTerm_substParam, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₃c := castSeq d₃' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm]; rfl)
      exact ⟨castSeq (.tennantFreeE1 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c hd₃c)
        (by simp only [substParamMultiset_cons, hR, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl),
        by
          rw [height_castSeq]
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩
    | @tennantFreeE2 R hrel x t ht φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm]; rfl)
      exact ⟨castSeq (.tennantFreeE2 hrel x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c)
        (by simp only [substParamMultiset_cons, ← existsTerm_substParam]),
        by
          rw [height_castSeq]
          change _ + 1 ≤ k
          rw [height_castSeq]
          omega⟩
    | @tennantFreeE3 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      have hR := hclosed.tennantRel_closed (Or.inl hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, hR, substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm]; rfl)
      exact ⟨castSeq (.tennantFreeE3 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @tennantFreeL1 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃', hd₃'⟩
      have hR := hclosed.tennantRel_closed (Or.inl hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, ← existsTerm_substParam, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₃c := castSeq d₃' (by
        simp only [substParamMultiset_cons, hR, substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.tennantFreeL1 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c hd₃c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩
    | @tennantFreeL2 R hrel x t ht φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, ← existsTerm_substParam]; rfl)
      exact ⟨castSeq (.tennantFreeL2 hrel x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change _ + 1 ≤ k
          rw [height_castSeq]
          omega⟩
    | @tennantFreeL3 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      have hR := hclosed.tennantRel_closed (Or.inl hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, hR, substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.tennantFreeL3 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @tennantClassR R hrel x a t ht φ Γ Δ hfresh d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, hat⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsTerm t ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsTerm t ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hct⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a c with ⟨d₂c, hd₂c⟩
      have hR := hclosed.tennantRel_closed (Or.inr hrel)
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, hR, substParamTerm_not_mem hat]
       )
      let hd₂c' := castSeq d₂c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, hR, substParamTerm_not_mem hat]
       )
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) hd₂c' (by simp only [hd₂c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          hR, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      let hd₂'' := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          hR, substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsTerm (substParamTerm b₁ b₂ t) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩
      exact ⟨castSeq (.tennantClassR hrel x c (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hfresh' hd₁'' hd₂'')
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @tennantClassL1 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      have hR := hclosed.tennantRel_closed (Or.inr hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, hR, substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.tennantClassL1 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @tennantClassL2 R hrel x b t ht φ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      have hR := hclosed.tennantRel_closed (Or.inr hrel)
      let b' := if b = b₁ then b₂ else b
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, hR, substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.tennantClassL2 hrel x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @quineEqR memPred hmem hnf hq a t t' ht ht' Γ Δ hfresh d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, hat⟩, hat'⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪
        paramsTerm t' ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪
          paramsTerm t' ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hct⟩, hct'⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a c with ⟨d₂c, hd₂c⟩
      have hmem_ac (u : TFOTerm P ar) (hau : a ∉ paramsTerm u) :
          substParamFormula a c (.pred memPred (fun i ↦ if i.val = 0 then .param a else u)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param c else u) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm, substParamTerm_not_mem hau]
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          hmem_ac t hat, hmem_ac t' hat'])
      let hd₂c' := castSeq d₂c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          hmem_ac t' hat', hmem_ac t hat])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) hd₂c' (by simp only [hd₂c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      have hmem_cb (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then .param c else u)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param c else substParamTerm b₁ b₂ u) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm, hcb₁]
      let hd₁'' := castSeq d₁' (by
        rw [substParamMultiset_cons, substParamMultiset_cons, hmem_cb t, hmem_cb t'])
      let hd₂'' := castSeq d₂' (by
        rw [substParamMultiset_cons, substParamMultiset_cons, hmem_cb t', hmem_cb t])
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsTerm (substParamTerm b₁ b₂ t) ∪
          paramsTerm (substParamTerm b₁ b₂ t') := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct' hcb₂⟩
      exact ⟨castSeq (.quineEqR hnf hq c (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hfresh' hd₁'' hd₂'')
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @quineEqL memPred hmem hnf hq b t t' ht ht' Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let b' := if b = b₁ then b₂ else b
      have hmem_b (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then .param b else u)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param b' else substParamTerm b₁ b₂ u) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp only [substParamTerm, b', apply_ite TFOTerm.param]
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      exact ⟨castSeq (.quineEqL hnf hq b' (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @nfAbsL memPred hmem hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      have hmem_abs :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then t else .tfo x φ)) =
            .pred memPred (fun i ↦ if i.val = 0 then substParamTerm b₁ b₂ t else
              .tfo x (substParamFormula b₁ b₂ φ)) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm]
      exact ⟨castSeq (.nfAbsL hnf habs x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (hclosed.isStratified_closed hstrat) hd₁c)
        (by simp only [substParamMultiset_cons, hmem_abs]),
        by
          rw [height_castSeq]
          change _ + 1 ≤ k
          rw [height_castSeq]
          omega⟩
    | @nfAbsR memPred hmem hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      let hd₁c := castSeq d₁'
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      have hmem_abs :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then t else .tfo x φ)) =
            .pred memPred (fun i ↦ if i.val = 0 then substParamTerm b₁ b₂ t else
              .tfo x (substParamFormula b₁ b₂ φ)) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm]
      exact ⟨castSeq (.nfAbsR hnf habs x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (hclosed.isStratified_closed hstrat) hd₁c)
        (by simp only [substParamMultiset_cons, hmem_abs]),
        by
          rw [height_castSeq]
          change _ + 1 ≤ k
          rw [height_castSeq]
          omega⟩
    | @threeLL memPred hmem hnf h3 t t' ht ht' φ₁ φ₂ hpair Γ₀ Δ₀ d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃', hd₃'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons]; rfl)
      let hd₃c := castSeq d₃' (by simp only [substParamMultiset_cons]; rfl)
      exact ⟨.threeLL hnf h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        (isThreeLLPair_substParam b₁ b₂ hpair) hd₁c hd₂c hd₃c,
        by
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩
    | @nfTennantR memPred hmem hnf htn x a t ht φ htφ hstrat Γ Δ hfresh d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, hat⟩
      let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
        paramsTerm t ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪
          paramsTerm t ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hct⟩, hcb₁, hcb₂⟩
      rcases ih (k - 1) (by omega) d₁ (by omega) a c with ⟨d₁c, hd₁c⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) a c with ⟨d₂c, hd₂c⟩
      have hmem_at :
          substParamFormula a c (.pred memPred (fun i ↦ if i.val = 0 then .param a else t)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param c else t) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm, substParamTerm_not_mem hat]
      let hd₁c' := castSeq d₁c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, hmem_at])
      let hd₂c' := castSeq d₂c (by
        rw [substParamMultiset_cons, substParamMultiset_not_mem haΓ,
          substParamMultiset_cons, substParamMultiset_not_mem haΔ,
          rename_eigenvariable_inst haφ, hmem_at])
      rcases ih (k - 1) (by omega) hd₁c' (by simp only [hd₁c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) hd₂c' (by simp only [hd₂c', height_castSeq]; omega) b₁ b₂ with
        ⟨d₂', hd₂'⟩
      have hmem_ct :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then .param c else t)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param c else substParamTerm b₁ b₂ t) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm, hcb₁]
      let hd₁'' := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, hmem_ct,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      let hd₂'' := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula, hmem_ct,
          substParamTerm, hcb₁, ↓reduceIte]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) ∪
          paramsTerm (substParamTerm b₁ b₂ t) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩
      exact ⟨castSeq (.nfTennantR hnf htn x c (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr htφ)
        (hclosed.isStratified_closed hstrat) hfresh' hd₁'' hd₂'')
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @nfTennantL1 memPred hmem hnf htn x b t ht φ htφ hstrat Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let b' := if b = b₁ then b₂ else b
      have hmem_bt :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then .param b else t)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param b' else substParamTerm b₁ b₂ t) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp only [substParamTerm, b', apply_ite TFOTerm.param]
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons, hmem_bt]; rfl)
      exact ⟨castSeq (.nfTennantL1 hnf htn x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr htφ)
        (hclosed.isStratified_closed hstrat) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @nfTennantL2 memPred hmem hnf htn x b t ht φ htφ hstrat Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let b' := if b = b₁ then b₂ else b
      have hmem_bt :
          substParamFormula b₁ b₂ (.pred memPred (fun i ↦ if i.val = 0 then .param b else t)) =
            .pred memPred (fun i ↦ if i.val = 0 then .param b' else substParamTerm b₁ b₂ t) := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp only [substParamTerm, b', apply_ite TFOTerm.param]
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, hmem_bt]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamTerm, ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.nfTennantL2 hnf htn x b' (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ (.tfo x φ)).mpr htφ)
        (hclosed.isStratified_closed hstrat) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula]; rfl),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | @twoLLPrime memPred hmem hnf h2 x t t' ht ht' args Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamFormula]; rfl)
      exact ⟨castSeq (.twoLLPrime hnf h2 x (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        (fun i ↦ substParamTerm b₁ b₂ (args i)) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula,
          substParamFormula]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | threeLLPrime h3 t t' t'' ht ht' ht'' d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃', hd₃'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₃c := castSeq d₃' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      exact ⟨.threeLLPrime h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        (substParamTerm b₁ b₂ t'')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        ((locallyClosedTerm_substParam b₁ b₂ t'').mpr ht'') hd₁c hd₂c hd₃c,
        by
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩
    | @twoLLDoublePrime memPred hmem hnf h2 x t t' ht ht' φ hφ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]; rfl)
      have hφ' : (∃ args, substParamFormula b₁ b₂ φ = .pred memPred args) ∨
          (∃ b c, instBVarFormula x (substParamTerm b₁ b₂ t') (substParamFormula b₁ b₂ φ) =
            .eq (.param b) (.param c)) := by
        rcases hφ with ⟨args, rfl⟩ | ⟨b, c, heq⟩
        · exact Or.inl ⟨fun i ↦ substParamTerm b₁ b₂ (args i), rfl⟩
        · right
          rw [← substParamFormula_instBVarFormula, heq]
          simp only [substParamFormula, substParamTerm]
          exact ⟨if b = b₁ then b₂ else b, if c = b₁ then b₂ else c, by split_ifs <;> rfl⟩
      exact ⟨castSeq (.twoLLDoublePrime hnf h2 x (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hφ' hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula_instBVarFormula]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | trRule htr a b t ht d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.trRule htr _ _ (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | eRule he a b t ht d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      let hd₁c := castSeq d₁' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      let hd₂c := castSeq d₂' (by
        simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]; rfl)
      exact ⟨castSeq (.eRule he _ _ (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁c hd₂c)
        (by simp only [substParamMultiset_cons, substParamFormula, substParamTerm,
          ← apply_ite TFOTerm.param]),
        by
          rw [height_castSeq]
          change max _ _ + 1 ≤ k
          rw [height_castSeq, height_castSeq]
          omega⟩
    | threeLLPrimeRestricted h3 t t' t'' ht ht' ht'' hcomp d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁', hd₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂', hd₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃', hd₃'⟩
      let hd₁c := castSeq d₁' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeq d₂' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      let hd₃c := castSeq d₃' (by simp only [substParamMultiset_cons, substParamFormula]; rfl)
      exact ⟨.threeLLPrimeRestricted h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        (substParamTerm b₁ b₂ t'')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        ((locallyClosedTerm_substParam b₁ b₂ t'').mpr ht'')
        (atLeastTwoComplex_substParam b₁ b₂ hcomp) hd₁c hd₂c hd₃c,
        by
          change max _ (max _ _) + 1 ≤ k
          rw [height_castSeq, height_castSeq, height_castSeq]
          omega⟩

/-- **Lemma 1.2** (`main.tex`, line 495): height-preserving parameter substitution
`⊢_k Γ ⇒ Δ` implies `⊢_k Γ[b₁/b₂] ⇒ Δ[b₁/b₂]`. -/
theorem substParam_provesWithin {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    {k : ℕ} {s : Sequent P ar} (h : ProvesWithin spec k s) (b₁ b₂ : ℕ) :
    ProvesWithin spec k (substParamSequent b₁ b₂ s) := by
  rcases h with ⟨d, hd⟩
  exact exists_substParam_deriv hclosed k d hd b₁ b₂

/-- Parameter substitution admissibility for provability
(`⊢ Γ ⇒ Δ` implies `⊢ Γ[b₁/b₂] ⇒ Δ[b₁/b₂]`). -/
theorem substParam_proves {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    {s : Sequent P ar} (h : Proves spec s) (b₁ b₂ : ℕ) :
    Proves spec (substParamSequent b₁ b₂ s) := by
  rcases h with ⟨d⟩
  rcases exists_substParam_deriv hclosed d.height d le_rfl b₁ b₂ with ⟨d', _⟩
  exact ⟨d'⟩

end ParamSubst

end Papers.arxiv_2412_01414
