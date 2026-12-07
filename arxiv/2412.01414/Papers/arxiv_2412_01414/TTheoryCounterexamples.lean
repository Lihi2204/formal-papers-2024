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

public import Papers.arxiv_2412_01414.TTheory

/-!
# Counterexamples for Unconditional `EXT` and `AV` in `GTNFFOLI` (`Section 3.2`)

Formalizes the empty-domain countermodels showing that, contrary to the literal prose statement in
`main.tex` line 746, the unconditional principles `EXT` and `AV` (without the existence antecedent
`E(τx φ(x))`) are unprovable in the negative free T-theory calculus `GTNFFOLI R`.

## Main declarations

- `not_gt_nffoli_proves_unconditional_av`: unconditional `AV`
  (`⇒ τ 0 (0 = 0) = τ 0 (0 = 0)`) is unprovable in `GTNFFOLI R`.
- `not_gt_nffoli_proves_unconditional_ext`: unconditional `EXT`
  (`∀ 0 (0 = 0 ↔ 0 = 0) ⇒ τ 0 (0 = 0) = τ 0 (0 = 0)`) is unprovable in `GTNFFOLI R`.

## Source correspondence

- `main.tex` (`\subsection{The Formalisation of T-theory}`, line 746, `arXiv:2412.01414`).

## Formalization Notes

- See `README.md#formalization-notes` for the `E(τx φ(x))` requirement on `EXT` and `AV` in
  `GTNFFOLI`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section TTheoryCounterexamples

variable {P : Type u} {ar : P → ℕ}

private def emptyDomainEval : TFOFormula P ar → Bool
  | .pred _ _ => false
  | .eq _ _ => false
  | .neg φ => !emptyDomainEval φ
  | .and φ ψ => emptyDomainEval φ && emptyDomainEval ψ
  | .or φ ψ => emptyDomainEval φ || emptyDomainEval ψ
  | .imp φ ψ => !emptyDomainEval φ || emptyDomainEval ψ
  | .iff φ ψ => emptyDomainEval φ == emptyDomainEval ψ
  | .all _ _ => true
  | .ex _ _ => false

private def EmptyValid (s : Sequent P ar) : Prop :=
  (∀ φ ∈ s.ant, emptyDomainEval φ = true) → ∃ ψ ∈ s.suc, emptyDomainEval ψ = true

private theorem emptyDomainEval_existsTerm (t : TFOTerm P ar) :
    emptyDomainEval (existsTerm t) = false := by
  rw [existsTerm_def]; simp [emptyDomainEval]

private theorem emptyDomain_sound_gtnffoli
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {s : Sequent P ar} (d : TFODeriv (GTNFFOLI R) s) : EmptyValid s := by
  induction d with
  | ax φ Γ Δ =>
    intro h; exact ⟨φ, Multiset.mem_cons_self _ _, h φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs =>
    cases hs
  | cut _ _ _ ih1 ih2 =>
    intro h
    have hΓ : ∀ ψ ∈ _, emptyDomainEval ψ = true :=
      fun ψ hψ ↦ h ψ (Multiset.mem_add.mpr (Or.inl hψ))
    have hΓ' : ∀ ψ ∈ _, emptyDomainEval ψ = true :=
      fun ψ hψ ↦ h ψ (Multiset.mem_add.mpr (Or.inr hψ))
    rcases ih1 hΓ with ⟨χ, hχ, hval⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχΔ
    · rcases ih2 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact hval
        · exact hΓ' ψ hψ') with ⟨ξ, hξ, hξv⟩
      exact ⟨ξ, Multiset.mem_add.mpr (Or.inr hξ), hξv⟩
    · exact ⟨χ, Multiset.mem_add.mpr (Or.inl hχΔ), hval⟩
  | weakL _ _ ih =>
    intro h; exact ih (fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ))
  | weakR _ _ ih =>
    intro h; rcases ih h with ⟨ψ, hψ, hv⟩; exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    intro h; exact ih (fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | hψ'
      · exact h _ (Multiset.mem_cons_self _ _)
      · exact h ψ hψ')
  | contrR _ _ ih =>
    intro h; rcases ih h with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, hψ', hv⟩
  | negL _ ih =>
    intro h
    have hneg := h _ (Multiset.mem_cons_self _ _)
    simp only [emptyDomainEval, Bool.not_eq_true'] at hneg
    rcases ih (fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hψ'
    · simp [hneg] at hv
    · exact ⟨ψ, hψ', hv⟩
  | @negR φ _ _ _ ih =>
    intro h
    by_cases hφ : emptyDomainEval φ = true
    · rcases ih (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact hφ
        · exact h ψ hψ') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      simp [emptyDomainEval, hφ]
  | andL _ ih =>
    intro h
    have hand := h _ (Multiset.mem_cons_self _ _)
    simp only [emptyDomainEval, Bool.and_eq_true] at hand
    exact ih (fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | hψ'
      · exact hand.1
      · rcases Multiset.mem_cons.mp hψ' with rfl | hψ''
        · exact hand.2
        · exact h ψ (Multiset.mem_cons_of_mem hψ''))
  | andR _ _ ih1 ih2 =>
    intro h
    rcases ih1 h with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hψ₁'
    · rcases ih2 h with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hψ₂'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hψ₂', hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hψ₁', hv₁⟩
  | orL _ _ ih1 ih2 =>
    intro h
    have hor := h _ (Multiset.mem_cons_self _ _)
    simp only [emptyDomainEval, Bool.or_eq_true] at hor
    rcases hor with h1 | h2
    · exact ih1 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact h1
        · exact h ψ (Multiset.mem_cons_of_mem hψ'))
    · exact ih2 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact h2
        · exact h ψ (Multiset.mem_cons_of_mem hψ'))
  | orR _ ih =>
    intro h; rcases ih h with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hv]⟩
    · rcases Multiset.mem_cons.mp hψ' with rfl | hψ''
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem hψ'', hv⟩
  | impL _ _ ih1 ih2 =>
    intro h
    have himp := h _ (Multiset.mem_cons_self _ _)
    simp only [emptyDomainEval, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with h1 | h2
    · rcases ih1 (fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hψ'
      · simp [h1] at hv
      · exact ⟨ψ, hψ', hv⟩
    · exact ih2 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact h2
        · exact h ψ (Multiset.mem_cons_of_mem hψ'))
  | @impR φ _ _ _ _ ih =>
    intro h
    by_cases hφ : emptyDomainEval φ = true
    · rcases ih (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact hφ
        · exact h ψ hψ') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hψ'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem hψ', hv⟩
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hφ]⟩
  | @iffL φ ψ₀ _ _ _ _ ih1 ih2 =>
    intro h
    have hiff := h _ (Multiset.mem_cons_self _ _)
    simp only [emptyDomainEval, beq_iff_eq] at hiff
    by_cases hφ : emptyDomainEval φ = true
    · exact ih2 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact hφ
        · rcases Multiset.mem_cons.mp hψ' with rfl | hψ''
          · exact hiff ▸ hφ
          · exact h ψ (Multiset.mem_cons_of_mem hψ''))
    · have hφf : emptyDomainEval φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : emptyDomainEval ψ₀ = false := hiff ▸ hφf
      rcases ih1 (fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ)) with ⟨χ, hχ, hv⟩
      rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · simp [hφf] at hv
      · rcases Multiset.mem_cons.mp hχ' with rfl | hχ''
        · simp [hψf] at hv
        · exact ⟨χ, hχ'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih1 ih2 =>
    intro h
    by_cases hφ : emptyDomainEval φ = true
    · rcases ih1 (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hψ'
        · exact hφ
        · exact h ψ hψ') with ⟨χ, hχ, hv⟩
      rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hφ, hv]⟩
      · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
    · have hφf : emptyDomainEval φ = false := Bool.eq_false_iff.mpr hφ
      by_cases hψ : emptyDomainEval ψ₀ = true
      · rcases ih2 (fun χ hχ ↦ by
          rcases Multiset.mem_cons.mp hχ with rfl | hχ'
          · exact hψ
          · exact h χ hχ') with ⟨χ, hχ, hv⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ'
        · simp [hφf] at hv
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
      · have hψf : emptyDomainEval ψ₀ = false := Bool.eq_false_iff.mpr hψ
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [emptyDomainEval, hφf, hψf]⟩
  | allL hc | allR hc | exL hc | exR hc => cases hc
  | allLF _ _ _ _ _ _ =>
    intro h; have := h _ (Multiset.mem_cons_self _ _)
    rw [emptyDomainEval_existsTerm] at this; cases this
  | allRF _ _ _ _ _ =>
    intro _; exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩
  | exLF _ _ _ _ _ =>
    intro h; have := h _ (Multiset.mem_cons_self _ _); cases this
  | exRF _ _ _ _ _ _ =>
    intro h; have := h _ (Multiset.mem_cons_self _ _)
    rw [emptyDomainEval_existsTerm] at this; cases this
  | strict _ _ _ hatom _ =>
    intro h; have h1 := h _ (Multiset.mem_cons_self _ _)
    cases ‹TFOFormula P ar› with
    | pred _ _ | eq _ _ => cases h1
    | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ => cases hatom
  | ref hr | refPrime hr | twoLLRestricted hr | oneLL hr | ext hr | av hr | extAV hr
  | witnessParam hr
  | tennantClassR hr | tennantClassL1 hr | tennantClassL2 hr
  | quineEqR _ hr | quineEqL _ hr | nfAbsL _ hr | nfAbsR _ hr | threeLL _ hr
  | nfTennantR _ hr | nfTennantL1 _ hr | nfTennantL2 _ hr | twoLLPrime _ hr
  | threeLLPrime hr | twoLLDoublePrime _ hr | trRule hr | eRule hr
  | threeLLPrimeRestricted hr =>
    cases hr
  | refN _ _ _ _ =>
    intro h; have := h _ (Multiset.mem_cons_self _ _)
    rw [emptyDomainEval_existsTerm] at this; cases this
  | twoLL _ _ _ _ _ _ _ _ _ ih1 _ =>
    intro h; rcases ih1 h with ⟨χ, hχ, hv⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · cases hv
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
  | tennantFreeR _ _ _ _ _ _ _ _ _ ih1 _ _ =>
    intro h; rcases ih1 h with ⟨χ, hχ, hv⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · rw [emptyDomainEval_existsTerm] at hv; cases hv
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
  | tennantFreeE1 _ _ _ _ _ _ _ _ _ _ ih3 =>
    intro h; rcases ih3 h with ⟨χ, hχ, hv⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · cases hv
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
  | tennantFreeE2 _ _ _ _ _ ih =>
    intro h; rcases ih h with ⟨χ, hχ, hv⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · cases hv
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
  | tennantFreeE3 _ _ _ _ _ _ _ _ ih2 =>
    intro h; rcases ih2 h with ⟨χ, hχ, hv⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · cases hv
    · exact ⟨χ, Multiset.mem_cons_of_mem hχ', hv⟩
  | tennantFreeL1 _ _ _ _ _ _ _ _ | tennantFreeL2 _ _ _ _ _ | tennantFreeL3 _ _ _ _ _ _ _ =>
    intro h; have := h _ (Multiset.mem_cons_self _ _); cases this

/-- Counterexample (`main.tex`, line 746): unconditional `AV` (`⇒ τx (x = x) = τx (x = x)`) is
not provable in `GTNFFOLI R` without the existence antecedent `E(τx (x = x))`. -/
theorem not_gt_nffoli_proves_unconditional_av
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} :
    ¬ Proves (GTNFFOLI R)
        ⟨0, {.eq (.tfo 0 (.eq (.bvar 0) (.bvar 0))) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  rintro ⟨d⟩
  have hv := emptyDomain_sound_gtnffoli d (fun _ h ↦ by cases h)
  rcases hv with ⟨ψ, hψ, hval⟩
  rw [Multiset.mem_singleton] at hψ; subst hψ; cases hval

/-- Counterexample (`main.tex`, line 746): unconditional `EXT`
(`∀x (x = x ↔ x = x) ⇒ τx (x = x) = τx (x = x)`) is not provable in `GTNFFOLI R` without
the existence antecedent `E(τx (x = x))`. -/
theorem not_gt_nffoli_proves_unconditional_ext
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} :
    ¬ Proves (GTNFFOLI R)
        ⟨{.all 0 (.iff (.eq (.bvar 0) (.bvar 0)) (.eq (.bvar 0) (.bvar 0)))},
         {.eq (.tfo 0 (.eq (.bvar 0) (.bvar 0))) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  rintro ⟨d⟩
  have hv := emptyDomain_sound_gtnffoli d (fun ψ h ↦ by
    rw [Multiset.mem_singleton] at h; subst h; rfl)
  rcases hv with ⟨ψ, hψ, hval⟩
  rw [Multiset.mem_singleton] at hψ; subst hψ; cases hval

end TTheoryCounterexamples

end Papers.arxiv_2412_01414
