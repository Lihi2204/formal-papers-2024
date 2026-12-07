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

public import Papers.arxiv_2412_01414.NFTCalculi

/-!
# Counterexamples and Side-Condition Sharpness for `GTNF` and `GTNF'`

Formalizes counterexamples and side-condition sharpness results for Section 4 (*Application to
Set-abstracts*, `main.tex`, lines 1024–1175) of Andrzej
Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming
Operators"* (`arXiv:2412.01414`), under standard Lean axioms.

## Main declarations

- `not_atLeastTwoComplex_mainTex_case3`: shows the `(3LL')` step on `(b, t, b)` in the
  `(E)`-only proof of Case 3 (`main.tex`, lines 1158–1170) violates the `AtLeastTwoComplex`
  restriction of `GTNF'` (`main.tex`, lines 1173–1174).
- `GTNFPrimeEWithoutAbs`, `not_proves_gtnfPrimeEWithoutAbs_case3`,
  `not_proves_gtnfPrimeEWithoutAbs_symm`: unconditional countermodel (`asymEqEval`) showing
  Case 3 `a = b, a = t ⇒ t = b` and `b = t ⇒ t = b` are unprovable in the equality/membership
  fragment of `(E)`-only `GTNF'` without Tennant abstraction.
- `gtnfPrimeE_proves_symm_univ`: cut-free derivation of `b = {x : x = x} ⇒ {x : x = x} = b` in
  `GTNFPrimeE` via `(2LL'')`, `(:⇒)_1`, `(:⇒)_2`, and `(Ref)`, showing how shiftably-stratified
  terms bypass the missing `(Tr)` rule while general terms require `(Tr)` as in `GTNFPrime`.
- `NFRightWithoutTermFresh`, `nfRightWithoutTermFresh_derives_param_collapse`,
  `nfRightWithoutTermFresh_inconsistent_with_distinct`: source erratum witness showing omission
  of `a ∉ params(t)` in `(⇒:)` (`main.tex`, lines 583, 646, 1054) collapses all parameters.
- `NFRightWithoutEigenFresh`, `nfRightWithoutEigenFresh_derives_param_collapse`,
  `nfRightWithoutEigenFresh_inconsistent_with_distinct`: side-condition necessity witness
  showing eigenvariable freshness `a ∉ params(Γ) ∪ params(Δ)` in `(⇒:)` is essential.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTCounterexamples

variable {P : Type u} {ar : P → ℕ}

private theorem lct_tfo_of_freeBVars {x : ℕ} {φ : TFOFormula P ar}
    (h : freeBVarsFormula φ ⊆ {x}) : LocallyClosedTerm (.tfo x φ) := by
  rw [locallyClosedTerm_def, freeBVarsTerm]
  ext y
  simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
  intro hyx hy
  exact hyx (Finset.mem_singleton.mp (h hy))

/-! ### `(E)`-Only `GTNF'` Case 3 Analysis (`main.tex` lines 1156–1175) -/

/-- The `(3LL')` step `b = t, ⇒ b = b, t = b ⇒ t = b / b = t ⇒ t = b` in `main.tex` lines
1158–1170 violates `AtLeastTwoComplex` whenever `t = .tfo x φ` is complex and `b` is a
parameter (`main.tex`, lines 1173–1174). -/
theorem not_atLeastTwoComplex_mainTex_case3 (b x : ℕ) (φ : TFOFormula P ar) :
    ¬ AtLeastTwoComplex (.param b : TFOTerm P ar) (.tfo x φ) (.param b) := by
  rw [atLeastTwoComplex_def]; simp [isParamTerm_param]

/-- Equality-and-membership fragment of `(E)`-only `GTNF'` (`GTNFPrimeE` without Tennant
abstraction rules `(⇒:)` and `(:⇒)`). -/
@[expose]
def GTNFPrimeEWithoutAbs (memPred : P) (hmem : ar memPred = 2) : CalcSpec P ar :=
  { GTNFPrimeE memPred hmem with hasNFTennant := false }

private def isComplexTerm : TFOTerm P ar → Bool
  | .tfo _ _ => true
  | _ => false

private def isSimpleTerm : TFOTerm P ar → Bool
  | .bvar _ | .param _ => true
  | .tfo _ _ => false

private def asymEqEval : TFOFormula P ar → Bool
  | .pred _ _ => true
  | .eq t₁ t₂ => !(isComplexTerm t₁ && isSimpleTerm t₂)
  | .neg φ => !asymEqEval φ
  | .and φ ψ => asymEqEval φ && asymEqEval ψ
  | .or φ ψ => asymEqEval φ || asymEqEval ψ
  | .imp φ ψ => !asymEqEval φ || asymEqEval ψ
  | .iff φ ψ => asymEqEval φ == asymEqEval ψ
  | .all _ φ | .ex _ φ => asymEqEval φ

private theorem isComplexTerm_instBVar_param (x a : ℕ) (t : TFOTerm P ar) :
    isComplexTerm (instBVarTerm x (.param a) t) = isComplexTerm t := by
  cases t with
  | bvar _ => simp only [instBVarTerm]; split_ifs <;> rfl
  | param _ => rfl
  | tfo _ _ => simp only [instBVarTerm]; split_ifs <;> rfl

private theorem isSimpleTerm_instBVar_param (x a : ℕ) (t : TFOTerm P ar) :
    isSimpleTerm (instBVarTerm x (.param a) t) = isSimpleTerm t := by
  cases t with
  | bvar _ => simp only [instBVarTerm]; split_ifs <;> rfl
  | param _ => rfl
  | tfo _ _ => simp only [instBVarTerm]; split_ifs <;> rfl

private theorem asymEqEval_instBVar_param (x a : ℕ) :
    ∀ φ : TFOFormula P ar, asymEqEval (instBVarFormula x (.param a) φ) = asymEqEval φ
  | .pred _ _ => rfl
  | .eq _ _ => by
    simp [instBVarFormula, asymEqEval, isComplexTerm_instBVar_param, isSimpleTerm_instBVar_param]
  | .neg φ => by simp [instBVarFormula, asymEqEval, asymEqEval_instBVar_param x a φ]
  | .and φ ψ => by
    simp [instBVarFormula, asymEqEval,
      asymEqEval_instBVar_param x a φ, asymEqEval_instBVar_param x a ψ]
  | .or φ ψ => by
    simp [instBVarFormula, asymEqEval,
      asymEqEval_instBVar_param x a φ, asymEqEval_instBVar_param x a ψ]
  | .imp φ ψ => by
    simp [instBVarFormula, asymEqEval,
      asymEqEval_instBVar_param x a φ, asymEqEval_instBVar_param x a ψ]
  | .iff φ ψ => by
    simp [instBVarFormula, asymEqEval,
      asymEqEval_instBVar_param x a φ, asymEqEval_instBVar_param x a ψ]
  | .all y φ => by
    simp only [instBVarFormula]
    split_ifs <;> simp [asymEqEval, asymEqEval_instBVar_param x a φ]
  | .ex y φ => by
    simp only [instBVarFormula]
    split_ifs <;> simp [asymEqEval, asymEqEval_instBVar_param x a φ]

private theorem asymEqEval_sound {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GTNFPrimeEWithoutAbs memPred hmem) s) :
    (∀ ψ ∈ s.ant, asymEqEval ψ = true) →
      ∃ ψ ∈ s.suc, asymEqEval ψ = true := by
  induction d with
  | ax φ _ _ => exact fun hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs => cases hs
  | cut _ _ _ ih₁ ih₂ =>
    intro hΓ
    rcases ih₁ (fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ (fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | hΓ'
        · exact hv
        · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΓ'))) with ⟨χ, hχ, hχv⟩
      exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχ), hχv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih => exact fun hΓ ↦ ih (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ))
  | weakR _ _ ih =>
    intro hΓ
    rcases ih hΓ with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    exact fun hΓ ↦ ih (fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h')
  | contrR _ _ ih =>
    intro hΓ
    rcases ih hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro hΓ
    have hneg := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [asymEqEval, Bool.not_eq_true'] at hneg
    rcases ih (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · exact absurd hv (by simp [hneg])
    · exact ⟨ψ, hΔ, hv⟩
  | @negR φ _ _ _ ih =>
    intro hΓ
    by_cases hφ : asymEqEval φ = true
    · rcases ih (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · simp only [Bool.not_eq_true] at hφ
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, hφ]⟩
  | andL _ ih =>
    intro hΓ
    have hand := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [asymEqEval, Bool.and_eq_true] at hand
    refine ih (fun ψ hψ ↦ ?_)
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact hand.1
    · rcases Multiset.mem_cons.mp h' with rfl | h''
      · exact hand.2
      · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
  | andR _ _ ih₁ ih₂ =>
    intro hΓ
    rcases ih₁ hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases ih₂ hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro hΓ
    have hor := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [asymEqEval, Bool.or_eq_true] at hor
    rcases hor with h₁ | h₂
    · exact ih₁ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h'))
    · exact ih₂ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h'))
  | orR _ ih =>
    intro hΓ
    rcases ih hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro hΓ
    have himp := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [asymEqEval, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with h₁ | h₂
    · rcases ih₁ (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · exact ⟨ψ, h', hv⟩
    · exact ih₂ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h'))
  | @impR φ _ _ _ _ ih =>
    intro hΓ
    by_cases h₁ : asymEqEval φ = true
    · rcases ih (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, h₁]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro hΓ
    have hiff := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [asymEqEval, beq_iff_eq] at hiff
    by_cases h₁ : asymEqEval φ = true
    · have h₂ : asymEqEval _ = true := hiff ▸ h₁
      exact ih₂ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact h₂
          · exact hΓ ψ (Multiset.mem_cons_of_mem h''))
    · simp only [Bool.not_eq_true] at h₁
      have h₂ : asymEqEval _ = false := hiff ▸ h₁
      rcases ih₁ (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact absurd hv (by simp [h₂])
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro hΓ
    by_cases h₁ : asymEqEval φ = true
    · rcases ih₁ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, h₁, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases h₂ : asymEqEval ψ₀ = true
      · rcases ih₂ (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, h₂, hv]⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · simp only [Bool.not_eq_true] at h₁ h₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [asymEqEval, h₁, h₂]⟩
  | @allL _ x t _ hp φ _ _ _ ih =>
    intro hΓ
    have hparam := hp rfl
    cases t with
    | bvar _ | tfo _ _ => cases hparam
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      refine ih (fun ψ hψ ↦ ?_)
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [asymEqEval_instBVar_param]; exact hall
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | allR _ x a _ _ ih =>
    intro hΓ
    rcases ih hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [asymEqEval_instBVar_param] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | @exL _ x a φ _ _ _ _ ih =>
    intro hΓ
    have hex := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    refine ih (fun ψ hψ ↦ ?_)
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [asymEqEval_instBVar_param]; exact hex
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | exR _ x t _ hp _ ih =>
    intro hΓ
    have hparam := hp rfl
    cases t with
    | bvar _ | tfo _ _ => cases hparam
    | param a =>
      rcases ih hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [asymEqEval_instBVar_param] at hv
        exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro hΓ
    refine ih (fun ψ hψ ↦ ?_)
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · cases t <;> simp [asymEqEval, isComplexTerm, isSimpleTerm]
    · exact hΓ ψ h'
  | twoLLDoublePrime _ _ x _ t' _ _ hφ _ _ _ _ =>
    intro _
    refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
    rcases hφ with ⟨args, rfl⟩ | ⟨b, c, heq⟩
    · simp [instBVarFormula, asymEqEval]
    · rw [heq]; simp [asymEqEval, isComplexTerm]
  | eRule _ _ b t _ _ _ _ ih₂ =>
    intro hΓ
    refine ih₂ (fun ψ hψ ↦ ?_)
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · simp [asymEqEval, isComplexTerm]
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | threeLLPrimeRestricted _ t t' t'' ht ht' ht'' hcomp _ _ _ ih₁ ih₂ ih₃ =>
    intro hΓ
    cases t <;> cases t' <;> cases t''
    all_goals try first
      | exact absurd ht (not_locallyClosedTerm_bvar _)
      | exact absurd ht' (not_locallyClosedTerm_bvar _)
      | exact absurd ht'' (not_locallyClosedTerm_bvar _)
    all_goals try
      { rw [atLeastTwoComplex_def] at hcomp; simp [isParamTerm_param] at hcomp }
    · rcases ih₃ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · simp [asymEqEval, isComplexTerm, isSimpleTerm]
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, hψ, hv⟩
    · rcases ih₁ hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · simp [asymEqEval, isComplexTerm, isSimpleTerm] at hv
      · exact ⟨ψ, h', hv⟩
    · rcases ih₂ hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · simp [asymEqEval, isComplexTerm, isSimpleTerm] at hv
      · exact ⟨ψ, h', hv⟩
    · rcases ih₃ (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · simp [asymEqEval, isComplexTerm, isSimpleTerm]
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, hψ, hv⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h
  | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | threeLLPrime h
  | trRule h => cases h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h => cases h

/-- Unconditional counterexample: Case 3 (`a = b, a = t ⇒ t = b`) is unprovable in
`GTNFPrimeEWithoutAbs` for every complex term `t = .tfo x φ`. -/
theorem not_proves_gtnfPrimeEWithoutAbs_case3 (memPred : P) (hmem : ar memPred = 2)
    (a b x : ℕ) (φ : TFOFormula P ar) :
    ¬ Proves (GTNFPrimeEWithoutAbs memPred hmem)
      ⟨{.eq (.param a) (.param b), .eq (.param a) (.tfo x φ)}, {.eq (.tfo x φ) (.param b)}⟩ := by
  rintro ⟨d⟩
  rcases asymEqEval_sound d (fun ψ hψ ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hψ
    rcases hψ with rfl | rfl <;> simp [asymEqEval, isComplexTerm]) with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ] at hv
  simp [asymEqEval, isComplexTerm, isSimpleTerm] at hv

/-- Unconditional counterexample: the intermediate symmetry step `b = t ⇒ t = b` (`main.tex`,
line 1167) is unprovable in `GTNFPrimeEWithoutAbs` for every complex term `t = .tfo x φ`. -/
theorem not_proves_gtnfPrimeEWithoutAbs_symm (memPred : P) (hmem : ar memPred = 2)
    (b x : ℕ) (φ : TFOFormula P ar) :
    ¬ Proves (GTNFPrimeEWithoutAbs memPred hmem)
      ⟨{.eq (.param b) (.tfo x φ)}, {.eq (.tfo x φ) (.param b)}⟩ := by
  rintro ⟨d⟩
  rcases asymEqEval_sound d (fun ψ hψ ↦ by
    rw [Multiset.mem_singleton.mp hψ]
    simp [asymEqEval, isComplexTerm]) with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ] at hv
  simp [asymEqEval, isComplexTerm, isSimpleTerm] at hv

/-- In full `GTNFPrimeE` (with Tennant abstraction), shiftably-stratified terms such as
`V := {x : x = x}` unexpectedly recover `b = V ⇒ V = b` cut-free via `(2LL'')` on `0 ∈ {w : x = b}`
and `(:⇒)_2` on `{w : V = b} = {w : V = b}`, whereas arbitrary `t` requires `(Tr)` as in
`GTNFPrime`. -/
theorem gtnfPrimeE_proves_symm_univ (memPred : P) (hmem : ar memPred = 2) (b : ℕ) :
    CutFreeProves (GTNFPrimeE memPred hmem)
      ⟨{.eq (.param b) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))},
        {.eq (.tfo 0 (.eq (.bvar 0) (.bvar 0))) (.param b)}⟩ := by
  let G := (GTNFPrimeE memPred hmem).withoutCut
  let V : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.bvar 0))
  let Tb : TFOTerm P ar := .tfo 1 (.eq (.param b) (.param b))
  let TV : TFOTerm P ar := .tfo 1 (.eq V (.param b))
  have hV : LocallyClosedTerm V :=
    lct_tfo_of_freeBVars (by simp [freeBVarsFormula, freeBVarsTerm])
  have hTb : LocallyClosedTerm Tb :=
    lct_tfo_of_freeBVars (by simp [freeBVarsFormula, freeBVarsTerm])
  have hV0 : freeBVarsTerm V = ∅ := hV
  have hTV : LocallyClosedTerm TV :=
    lct_tfo_of_freeBVars (by simp [freeBVarsFormula, freeBVarsTerm, hV0])
  have hs_bb : IsStratified memPred hmem (.eq (.param b) (.param b)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, rfl, rfl⟩
  have hs_Vb : IsStratified memPred hmem (.eq V (.param b)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, ⟨-1, by simp, by simp⟩, rfl⟩
  have d_bb : TFODeriv G
      ⟨{.eq (.param b) V},
        .eq (.param b) (.param b) ::ₘ {.eq V (.param b), memAtom memPred hmem (.param 0) Tb}⟩ :=
    .ref rfl (.param b) (locallyClosedTerm_param b)
      (.ax (.eq (.param b) (.param b)) {.eq (.param b) V}
        {.eq V (.param b), memAtom memPred hmem (.param 0) Tb})
  have d_memTb : TFODeriv G
      ⟨{.eq (.param b) V}, {.eq V (.param b), memAtom memPred hmem (.param 0) Tb}⟩ :=
    .ref rfl Tb hTb (.nfTennantL1 rfl rfl 1 0 Tb hTb hTb hs_bb d_bb
      (by rw [Multiset.pair_comm]; exact .ax _ _ _))
  let φ_mem : TFOFormula P ar := memAtom memPred hmem (.param 0) (.tfo 1 (.eq (.bvar 2) (.param b)))
  have hinst_b : instBVarFormula 2 (.param b) φ_mem = memAtom memPred hmem (.param 0) Tb := by
    simp [φ_mem, Tb, instBVarFormula_memAtom, instBVarTerm, instBVarFormula]
  have hinst_V : instBVarFormula 2 V φ_mem = memAtom memPred hmem (.param 0) TV := by
    simp [φ_mem, TV, instBVarFormula_memAtom, instBVarTerm, instBVarFormula]
  have d_memTV : TFODeriv G
      ⟨{.eq (.param b) V}, memAtom memPred hmem (.param 0) TV ::ₘ {.eq V (.param b)}⟩ := by
    rw [← hinst_V]
    refine .twoLLDoublePrime (φ := φ_mem) rfl rfl 2 (.param b) V (locallyClosedTerm_param b) hV
      (Or.inl ⟨_, rfl⟩) (.ax _ 0 _) ?_
    rw [hinst_b]
    exact TFODeriv.castSuc (Multiset.pair_comm _ _) d_memTb
  have hV_not1 : (1 : ℕ) ∉ freeBVarsTerm V := by rw [hV]; simp
  have hinst_TV : instBVarFormula 1 (.param 0) (.eq V (.param b)) = .eq V (.param b) := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hV_not1]
  refine ⟨.ref rfl TV hTV (.nfTennantL2 rfl rfl 1 0 TV hTV hTV hs_Vb d_memTV ?_)⟩
  rw [hinst_TV]
  exact .ax (.eq V (.param b)) {.eq (.param b) V} 0

/-! ### Source Erratum Witness (`main.tex` line 1054) and Side-Condition Sharpness -/

private def gtnf_twoLLPrime_mem_param {memPred : P} {hmem : ar memPred = 2}
    (s₁ s₂ : TFOTerm P ar) (hs₁ : LocallyClosedTerm s₁) (hs₂ : LocallyClosedTerm s₂) (b : ℕ) :
    TFODeriv (GTNF memPred hmem)
      ⟨{.eq s₁ s₂, memAtom memPred hmem (.param b) s₁},
        {memAtom memPred hmem (.param b) s₂}⟩ := by
  have heq (s : TFOTerm P ar) : instBVarFormula 0 s
      (.pred memPred fun i ↦ if i.val = 0 then .param b else .bvar 0) =
      memAtom memPred hmem (.param b) s := by
    simp only [memAtom_def, instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> rfl
  rw [← heq s₂]; refine .twoLLPrime rfl rfl 0 s₁ s₂ hs₁ hs₂
    (fun i ↦ if i.val = 0 then .param b else .bvar 0) (.ax _ _ 0) ?_
  rw [heq s₁, Multiset.pair_comm]; exact .ax _ _ 0

/-- Unguarded extension of `GTNF` omitting `a ∉ paramsTerm t` from `(⇒:)`, matching `main.tex`
line 1054 ("where $a$ is not in $\Gamma, \Delta, \varphi$"). -/
inductive NFRightWithoutTermFresh (memPred : P) (hmem : ar memPred = 2) :
    Sequent P ar → Type u
  | base {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem) s) :
      NFRightWithoutTermFresh memPred hmem s
  | cut {φ : TFOFormula P ar} {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
      (d₁ : NFRightWithoutTermFresh memPred hmem ⟨Γ, φ ::ₘ Δ⟩)
      (d₂ : NFRightWithoutTermFresh memPred hmem ⟨φ ::ₘ Γ', Δ'⟩) :
      NFRightWithoutTermFresh memPred hmem ⟨Γ + Γ', Δ + Δ'⟩
  | nfTennantRNoTermFresh (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
      (hstrat : IsStratified memPred hmem φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d₁ : NFRightWithoutTermFresh memPred hmem
        ⟨instBVarFormula x (.param a) φ ::ₘ Γ, memAtom memPred hmem (.param a) t ::ₘ Δ⟩)
      (d₂ : NFRightWithoutTermFresh memPred hmem
        ⟨memAtom memPred hmem (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      NFRightWithoutTermFresh memPred hmem ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩

/-- **Source erratum witness** (`main.tex`, line 1054): omitting `a ∉ paramsTerm t` in `(⇒:)`
derives `{y : ¬(y = a)} = {x : ¬(x = x)}` and `b = a` for every parameter `b` using a
stratified `φ`. -/
theorem nfRightWithoutTermFresh_derives_param_collapse (memPred : P) (hmem : ar memPred = 2)
    (a b : ℕ) :
    Nonempty (NFRightWithoutTermFresh memPred hmem ⟨0, {.eq (.param b) (.param a)}⟩) := by
  let G := GTNF memPred hmem
  let φ : TFOFormula P ar := .neg (.eq (.bvar 0) (.bvar 0))
  let ψ : TFOFormula P ar := .neg (.eq (.bvar 1) (.param a))
  have hstrat : IsStratified memPred hmem φ := ⟨fun _ ↦ 0, fun _ ↦ 0, 0, rfl, rfl⟩
  have hstratψ : IsStratified memPred hmem ψ := ⟨fun _ ↦ 0, fun _ ↦ 0, 0, rfl, rfl⟩
  let t : TFOTerm P ar := .tfo 1 ψ; let u₀ : TFOTerm P ar := .tfo 0 φ
  have ht : LocallyClosedTerm t :=
    lct_tfo_of_freeBVars (by simp [ψ, freeBVarsFormula, freeBVarsTerm])
  have hu₀ : LocallyClosedTerm u₀ :=
    lct_tfo_of_freeBVars (by simp [φ, freeBVarsFormula, freeBVarsTerm])
  have hrefl (c : ℕ) : TFODeriv G ⟨0, {.eq (.param c) (.param c)}⟩ :=
    .ref rfl (.param c) (locallyClosedTerm_param c) (.ax _ 0 0)
  have h1 : TFODeriv G
      ⟨{instBVarFormula 0 (.param a) φ}, {memAtom memPred hmem (.param a) t}⟩ := by
    simp only [φ, instBVarFormula, instBVarTerm, ↓reduceIte]
    have hw0 : TFODeriv G
        ⟨0, .eq (.param a) (.param a) ::ₘ {memAtom memPred hmem (.param a) t}⟩ := by
      simpa only [← Multiset.singleton_add, add_comm] using
        TFODeriv.weakR (memAtom memPred hmem (.param a) t) (hrefl a)
    exact .negL hw0
  have h2 : TFODeriv G
      ⟨{memAtom memPred hmem (.param a) t}, {instBVarFormula 0 (.param a) φ}⟩ :=
    .ref rfl t ht (.nfTennantL2 rfl rfl 1 a t ht ht hstratψ (.ax _ 0 _) (.ax _ _ 0))
  have heq_tu₀ : NFRightWithoutTermFresh memPred hmem ⟨0, {.eq t u₀}⟩ :=
    .nfTennantRNoTermFresh 0 a t ht hu₀ hstrat (by simp [φ, paramsFormula, paramsTerm])
      (.base h1) (.base h2)
  have hb_in_t : TFODeriv G
      ⟨{.neg (.eq (.param b) (.param a))}, {memAtom memPred hmem (.param b) t}⟩ :=
    .ref rfl t ht (.nfTennantL1 rfl rfl 1 b t ht ht hstratψ (.ax _ 0 _) (.ax _ _ 0))
  have hb_in_u₀ : TFODeriv G ⟨{memAtom memPred hmem (.param b) u₀}, 0⟩ :=
    .ref rfl u₀ hu₀
      (.nfTennantL2 rfl rfl 0 b u₀ hu₀ hu₀ hstrat (.ax _ 0 0) (.negL (.weakL _ (hrefl b))))
  have c1 := by simpa using
    NFRightWithoutTermFresh.cut heq_tu₀ (.base (gtnf_twoLLPrime_mem_param t u₀ ht hu₀ b))
  have c2 := by simpa using NFRightWithoutTermFresh.cut c1 (.base hb_in_u₀)
  have c3 := by simpa using NFRightWithoutTermFresh.cut (.base hb_in_t) c2
  exact ⟨by simpa using NFRightWithoutTermFresh.cut (.base (.negR (.ax _ 0 0))) c3⟩

/-- Corollary: `NFRightWithoutTermFresh` derives the empty sequent `⟨0, 0⟩` from `¬(b = a)`. -/
theorem nfRightWithoutTermFresh_inconsistent_with_distinct (memPred : P) (hmem : ar memPred = 2)
    (a b : ℕ)
    (hneq : NFRightWithoutTermFresh memPred hmem ⟨0, {.neg (.eq (.param b) (.param a))}⟩) :
    Nonempty (NFRightWithoutTermFresh memPred hmem ⟨0, 0⟩) := by
  rcases nfRightWithoutTermFresh_derives_param_collapse memPred hmem a b with ⟨heq⟩
  have d1 : TFODeriv (GTNF memPred hmem)
      ⟨{.eq (.param b) (.param a), .neg (.eq (.param b) (.param a))}, 0⟩ := by
    rw [Multiset.pair_comm]; exact .negL (.ax _ 0 0)
  have h1 : NFRightWithoutTermFresh memPred hmem
      ⟨{.neg (.eq (.param b) (.param a))}, 0⟩ := by
    simpa only [zero_add] using NFRightWithoutTermFresh.cut heq (.base d1)
  exact ⟨by simpa only [zero_add] using NFRightWithoutTermFresh.cut hneq h1⟩

/-- Unguarded extension of `GTNF` omitting the eigenvariable freshness side condition in
`(⇒:)`. -/
inductive NFRightWithoutEigenFresh (memPred : P) (hmem : ar memPred = 2) :
    Sequent P ar → Type u
  | base {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem) s) :
      NFRightWithoutEigenFresh memPred hmem s
  | cut {φ : TFOFormula P ar} {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
      (d₁ : NFRightWithoutEigenFresh memPred hmem ⟨Γ, φ ::ₘ Δ⟩)
      (d₂ : NFRightWithoutEigenFresh memPred hmem ⟨φ ::ₘ Γ', Δ'⟩) :
      NFRightWithoutEigenFresh memPred hmem ⟨Γ + Γ', Δ + Δ'⟩
  | nfTennantRNoFresh (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
      (hstrat : IsStratified memPred hmem φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : NFRightWithoutEigenFresh memPred hmem
        ⟨instBVarFormula x (.param a) φ ::ₘ Γ, memAtom memPred hmem (.param a) t ::ₘ Δ⟩)
      (d₂ : NFRightWithoutEigenFresh memPred hmem
        ⟨memAtom memPred hmem (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      NFRightWithoutEigenFresh memPred hmem ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩

/-- **Side-condition necessity witness**: without eigenvariable freshness
`a ∉ paramsMultiset Γ ∪ paramsMultiset Δ` in `(⇒:)`, choosing `t = {x : x = x}`, `φ = (x = a)`,
and `Γ = {a ∈ t}` derives `t = {x : x = a}` and `b = a` for every pair of parameters `a, b`. -/
theorem nfRightWithoutEigenFresh_derives_param_collapse (memPred : P) (hmem : ar memPred = 2)
    (a b : ℕ) :
    Nonempty (NFRightWithoutEigenFresh memPred hmem ⟨0, {.eq (.param b) (.param a)}⟩) := by
  let G := GTNF memPred hmem
  let univTerm : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.bvar 0))
  have huniv_lc : LocallyClosedTerm univTerm :=
    lct_tfo_of_freeBVars (by simp [freeBVarsFormula, freeBVarsTerm])
  have hrefl (c : ℕ) : TFODeriv G ⟨0, {.eq (.param c) (.param c)}⟩ :=
    .ref rfl (.param c) (locallyClosedTerm_param c) (.ax _ 0 0)
  have hstrat_p (c : ℕ) : IsStratified memPred hmem (.eq (.bvar 0) (.param c)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, rfl, rfl⟩
  have hlct_p (c : ℕ) :
      LocallyClosedTerm (P := P) (ar := ar) (.tfo 0 (.eq (.bvar 0) (.param c))) :=
    lct_tfo_of_freeBVars (by simp [freeBVarsFormula, freeBVarsTerm])
  have hin_self {ψ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo 0 ψ))
      (hs : IsStratified memPred hmem ψ)
      (c : ℕ) (hinst : instBVarFormula 0 (.param c) ψ = .eq (.param c) (.param c)) :
      TFODeriv G ⟨0, {memAtom memPred hmem (.param c) (.tfo 0 ψ)}⟩ := by
    have hstep : TFODeriv G
        ⟨{instBVarFormula 0 (.param c) ψ}, {memAtom memPred hmem (.param c) (.tfo 0 ψ)}⟩ :=
      .ref rfl (.tfo 0 ψ) ht (.nfTennantL1 rfl rfl 0 c (.tfo 0 ψ) ht ht hs (.ax _ 0 _) (.ax _ _ 0))
    simpa [hinst] using TFODeriv.cut (spec := G) rfl (hrefl c) (by simpa [hinst] using hstep)
  have hsingle_univ (c : ℕ) : NFRightWithoutEigenFresh memPred hmem
      ⟨0, {.eq univTerm (.tfo 0 (.eq (.bvar 0) (.param c)))}⟩ := by
    have hc_in_univ := hin_self huniv_lc (isStratified_eq_bvar_self memPred hmem 0) c
      (by simp [instBVarFormula, instBVarTerm])
    have hcond : NFRightWithoutEigenFresh memPred hmem ⟨{memAtom memPred hmem (.param c) univTerm},
        {.eq univTerm (.tfo 0 (.eq (.bvar 0) (.param c)))}⟩ := by
      refine .nfTennantRNoFresh 0 c univTerm huniv_lc (hlct_p c) (hstrat_p c) ?_ ?_ <;>
        simp only [instBVarFormula, instBVarTerm, ↓reduceIte]
      · exact .base (.weakL (.eq (.param c) (.param c)) (.ax _ 0 0))
      · exact .base (.weakL _ (.weakL _ (hrefl c)))
    simpa using NFRightWithoutEigenFresh.cut (.base hc_in_univ) hcond
  let sa : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.param a))
  let sb : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.param b))
  have hsa : LocallyClosedTerm sa := hlct_p a
  have hsb : LocallyClosedTerm sb := hlct_p b
  rcases cutFreeToProves ⟨gtnfSymmEqCutFree (memPred := memPred) (hmem := hmem)
    univTerm sb huniv_lc hsb⟩ with ⟨dsym_b⟩
  rcases cutFreeToProves ⟨gtnfTransEqCutFree (memPred := memPred) (hmem := hmem)
    sb univTerm sa hsb huniv_lc hsa⟩ with ⟨dtrans_ba⟩
  have hsb_univ := by simpa using NFRightWithoutEigenFresh.cut (hsingle_univ b) (.base dsym_b)
  have hsb_sa := by
    have c1 := by simpa using NFRightWithoutEigenFresh.cut hsb_univ (.base dtrans_ba)
    simpa using NFRightWithoutEigenFresh.cut (hsingle_univ a) c1
  have hb_in_sb := hin_self hsb (hstrat_p b) b (by simp [instBVarFormula, instBVarTerm])
  have hb_in_sa := by
    have c1 := by simpa using
      NFRightWithoutEigenFresh.cut hsb_sa (.base (gtnf_twoLLPrime_mem_param sb sa hsb hsa b))
    simpa using NFRightWithoutEigenFresh.cut (.base hb_in_sb) c1
  have hab_step : TFODeriv G
      ⟨{memAtom memPred hmem (.param b) sa}, {.eq (.param b) (.param a)}⟩ :=
    .ref rfl sa hsa (.nfTennantL2 rfl rfl 0 b sa hsa hsa (hstrat_p a) (.ax _ 0 _) (.ax _ _ 0))
  exact ⟨by simpa using NFRightWithoutEigenFresh.cut hb_in_sa (.base hab_step)⟩

/-- Corollary: `NFRightWithoutEigenFresh` derives the empty sequent `⟨0, 0⟩` from `¬(b = a)`. -/
theorem nfRightWithoutEigenFresh_inconsistent_with_distinct (memPred : P) (hmem : ar memPred = 2)
    (a b : ℕ)
    (hneq : NFRightWithoutEigenFresh memPred hmem ⟨0, {.neg (.eq (.param b) (.param a))}⟩) :
    Nonempty (NFRightWithoutEigenFresh memPred hmem ⟨0, 0⟩) := by
  rcases nfRightWithoutEigenFresh_derives_param_collapse memPred hmem a b with ⟨heq⟩
  have d1 : TFODeriv (GTNF memPred hmem)
      ⟨{.eq (.param b) (.param a), .neg (.eq (.param b) (.param a))}, 0⟩ := by
    rw [Multiset.pair_comm]; exact .negL (.ax _ 0 0)
  have h1 : NFRightWithoutEigenFresh memPred hmem
      ⟨{.neg (.eq (.param b) (.param a))}, 0⟩ := by
    simpa only [zero_add] using NFRightWithoutEigenFresh.cut heq (.base d1)
  exact ⟨by simpa only [zero_add] using NFRightWithoutEigenFresh.cut hneq h1⟩

end NFTCounterexamples

end Papers.arxiv_2412_01414
