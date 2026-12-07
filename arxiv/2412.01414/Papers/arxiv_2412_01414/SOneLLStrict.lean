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

public import Papers.arxiv_2412_01414.STheoryEquiv

/-!
# Strict `(1LL)` + Restricted `(2LL)` Variant of `GS` and `GS'`

Formalizes the proof-search restriction suggested in `main.tex`, Section 3.1 (lines 532–540),
where Negri–von Plato's `(1LL)` replaces `(2LL)` in the cases `IsOneLLAllowed` and `(2LL)` is
retained only in the complementary cases (`IsTwoLLRestricted`), yielding `GSOneLLStrict` and
`GS'OneLLStrict`:

- `gs_oneLLStrict_iff_gs`, `gs'_oneLLStrict_iff_gs'`: full calculi (with `(Cut)`) remain
  deductively equivalent to `GS` and `GS'`.
- `not_gs_oneLLStrict_cutFree_complete`, `not_gs'_oneLLStrict_cutFree_complete`: constructive
  separation showing that cut-free `GSOneLLStrict` and `GS'OneLLStrict` are strictly weaker than
  `GS` and `GS'` (and hence cut elimination fails for `GSOneLLStrict` and `GS'OneLLStrict`),
  explaining why retaining unrestricted `(2LL)` in `GSOneLL` / `GS'OneLL` is required for cut-free
  completeness.
-/

public section

namespace Papers.arxiv_2412_01414

section SOneLLStrict

variable {P : Type*} {ar : P → ℕ}

private theorem lift_gs_strict {spec₁ spec₂ : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec₁ := by exact isBasicSTheorySpec_rfl)
    (hex : spec₁.extraAxioms = ∅ := by rfl)
    (hcut : spec₁.allowCut = true → spec₂.allowCut = true := by intro h; exact h)
    (hfree : spec₁.freeLogic = spec₂.freeLogic := by rfl)
    (hpure : spec₂.pureQuant = true → spec₁.pureQuant = true := by intro h; exact h)
    (hext : spec₁.hasExt = true → spec₂.hasExt = true := by intro h; exact h)
    (hav : spec₁.hasAV = true → spec₂.hasAV = true := by intro h; exact h)
    (hextAV : spec₁.hasExtAV = true → spec₂.hasExtAV = true := by intro h; exact h)
    (hwit : spec₁.hasWitnessParam = true → spec₂.hasWitnessParam = true := by intro h; exact h)
    (hrefC : spec₁.hasRef = true → ∀ (t : TFOTerm P ar), LocallyClosedTerm t →
      ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨.eq t t ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩ := by intro h; nomatch h)
    (hrefPC : spec₁.hasRefPrime = true → ∀ (b : ℕ) {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨.eq (.param b) (.param b) ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩ := by
      intro h; nomatch h)
    (h2llC : spec₁.has2LL = true → ∀ (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ → ∀ {φ : TFOFormula P ar}, IsAtomic φ →
      ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, instBVarFormula x t₁ φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩ := by intro h; nomatch h)
    (h2llrC : spec₁.has2LLRestricted = true → ∀ (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ → ∀ {φ : TFOFormula P ar},
      IsTwoLLRestricted x t₁ t₂ φ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, instBVarFormula x t₁ φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩ := by intro h; nomatch h)
    (h1llC : spec₁.has1LL = true → ∀ (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ → ∀ (φ : TFOFormula P ar),
      IsOneLLAllowed x t₁ t₂ φ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨instBVarFormula x t₂ φ ::ₘ Γ, Δ⟩ →
      Proves spec₂ ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩ := by intro h; nomatch h)
    {s : Sequent P ar} (h : Proves spec₁ s) : Proves spec₂ s := by
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  rcases h with ⟨d⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => rw [hex] at hs; exact False.elim hs
  | cut hc _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.cut (hcut hc) d₁' d₂'⟩
  | weakL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrR φ d'⟩
  | negL _ ih => rcases ih with ⟨d'⟩; exact ⟨.negL d'⟩
  | negR _ ih => rcases ih with ⟨d'⟩; exact ⟨.negR d'⟩
  | andL _ ih => rcases ih with ⟨d'⟩; exact ⟨.andL d'⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.andR d₁' d₂'⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.orL d₁' d₂'⟩
  | orR _ ih => rcases ih with ⟨d'⟩; exact ⟨.orR d'⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.impL d₁' d₂'⟩
  | impR _ ih => rcases ih with ⟨d'⟩; exact ⟨.impR d'⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.iffL d₁' d₂'⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.iffR d₁' d₂'⟩
  | allL h x t ht hp _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨.allL (hfree ▸ h) x t ht (fun h₂ ↦ hp (hpure h₂)) d'⟩
  | allR h x a hf _ ih => rcases ih with ⟨d'⟩; exact ⟨.allR (hfree ▸ h) x a hf d'⟩
  | exL h x a hf _ ih => rcases ih with ⟨d'⟩; exact ⟨.exL (hfree ▸ h) x a hf d'⟩
  | exR h x t ht hp _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨.exR (hfree ▸ h) x t ht (fun h₂ ↦ hp (hpure h₂)) d'⟩
  | ref h t ht _ ih => exact hrefC h t ht ih
  | refPrime h b _ ih => exact hrefPC h b ih
  | twoLL h x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ => exact h2llC h x t₁ t₂ ht₁ ht₂ ha ih₁ ih₂
  | twoLLRestricted h x t₁ t₂ ht₁ ht₂ hr _ _ ih₁ ih₂ =>
    exact h2llrC h x t₁ t₂ ht₁ ht₂ hr ih₁ ih₂
  | oneLL h x t₁ t₂ ht₁ ht₂ hc _ ih => exact h1llC h x t₁ t₂ ht₁ ht₂ _ hc ih
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.ext (hext h) x a htφ htψ hf d₁' d₂'⟩
  | av h x y ht₁ ht₂ ha _ ih => rcases ih with ⟨d'⟩; exact ⟨.av (hav h) x y ht₁ ht₂ ha d'⟩
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    exact ⟨.extAV (hextAV h) x y a b ht₁ ht₂ hab hfa hfb d₁' d₂'⟩
  | witnessParam h a x ht hf _ ih =>
    rcases ih with ⟨d'⟩; exact ⟨.witnessParam (hwit h) a x ht hf d'⟩
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refN h => simp [hrefN] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

private theorem isAtomic_instBVar {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
    (h : IsAtomic φ) : IsAtomic (instBVarFormula x t φ) := by
  cases φ with
  | pred _ _ | eq _ _ => trivial
  | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ => exact False.elim h

/-- Replacing `(2LL)` by `(1LL)` plus restricted `(2LL)` (`IsTwoLLRestricted`) preserves
deductive equivalence with `GS` (`main.tex`, lines 532–540). -/
theorem gs_oneLLStrict_iff_gs (s : Sequent P ar) :
    Proves (GSOneLLStrict (P := P) (ar := ar)) s ↔ Proves (GS (P := P) (ar := ar)) s :=
  ⟨lift_gs_strict
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h2llrC := fun _ x t₁ t₂ ht₁ ht₂ {_} hr {_ _} ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
        exact ⟨.twoLL rfl x t₁ t₂ ht₁ ht₂ hr.1 d₁' d₂'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ _ {_ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact oneLL_derivable_of_leibniz rfl rfl rfl x t₁ t₂ ht₁ ht₂ φ d'),
   lift_gs_strict
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h2llC := fun _ x t₁ t₂ ht₁ ht₂ {φ} ha {Γ Δ} ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
        by_cases h1 : IsOneLLAllowed x t₁ t₂ φ
        · have done : TFODeriv (GSOneLLStrict (P := P) (ar := ar))
              ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
            .oneLL rfl x t₁ t₂ ht₁ ht₂ h1 (.ax _ 0 0)
          have dc1 : TFODeriv (GSOneLLStrict (P := P) (ar := ar))
              ⟨instBVarFormula x t₁ φ ::ₘ Γ, Δ + {instBVarFormula x t₂ φ}⟩ :=
            TFODeriv.castAnt (by rw [add_comm, Multiset.singleton_add])
              (.cut rfl d₁' done)
          have dc2 : TFODeriv (GSOneLLStrict (P := P) (ar := ar))
              ⟨Γ + Γ, (Δ + Δ) + {instBVarFormula x t₂ φ}⟩ :=
            TFODeriv.castSuc (by rw [add_assoc]) (.cut rfl d₂' dc1)
          exact ⟨TFODeriv.castAnt (add_zero _)
            (TFODeriv.castSuc (by rw [add_comm, Multiset.singleton_add])
              (sContrLMultiset (Γ := 0) Γ (sContrRMultiset (Δ := {instBVarFormula x t₂ φ}) Δ
                (TFODeriv.castAnt (by simp) dc2))))⟩
        · exact ⟨.twoLLRestricted rfl x t₁ t₂ ht₁ ht₂ ⟨ha, h1⟩ d₁' d₂'⟩)⟩

/-- Replacing `(2LL)` by `(1LL)` plus restricted `(2LL)` (`IsTwoLLRestricted`) preserves
deductive equivalence with `GS'` (`main.tex`, lines 532–540). -/
theorem gs'_oneLLStrict_iff_gs' (s : Sequent P ar) :
    Proves (GS'OneLLStrict (P := P) (ar := ar)) s ↔ Proves (GS' (P := P) (ar := ar)) s :=
  ⟨lift_gs_strict
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h2llrC := fun _ x t₁ t₂ ht₁ ht₂ {_} hr {_ _} ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
        exact ⟨.twoLL rfl x t₁ t₂ ht₁ ht₂ hr.1 d₁' d₂'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ _ {_ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact oneLL_derivable_of_leibniz rfl rfl rfl x t₁ t₂ ht₁ ht₂ φ d'),
   lift_gs_strict
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h2llC := fun _ x t₁ t₂ ht₁ ht₂ {φ} ha {Γ Δ} ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
        by_cases h1 : IsOneLLAllowed x t₁ t₂ φ
        · have done : TFODeriv (GS'OneLLStrict (P := P) (ar := ar))
              ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
            .oneLL rfl x t₁ t₂ ht₁ ht₂ h1 (.ax _ 0 0)
          have dc1 : TFODeriv (GS'OneLLStrict (P := P) (ar := ar))
              ⟨instBVarFormula x t₁ φ ::ₘ Γ, Δ + {instBVarFormula x t₂ φ}⟩ :=
            TFODeriv.castAnt (by rw [add_comm, Multiset.singleton_add])
              (.cut rfl d₁' done)
          have dc2 : TFODeriv (GS'OneLLStrict (P := P) (ar := ar))
              ⟨Γ + Γ, (Δ + Δ) + {instBVarFormula x t₂ φ}⟩ :=
            TFODeriv.castSuc (by rw [add_assoc]) (.cut rfl d₂' dc1)
          exact ⟨TFODeriv.castAnt (add_zero _)
            (TFODeriv.castSuc (by rw [add_comm, Multiset.singleton_add])
              (sContrLMultiset (Γ := 0) Γ (sContrRMultiset (Δ := {instBVarFormula x t₂ φ}) Δ
                (TFODeriv.castAnt (by simp) dc2))))⟩
        · exact ⟨.twoLLRestricted rfl x t₁ t₂ ht₁ ht₂ ⟨ha, h1⟩ d₁' d₂'⟩)⟩

private def strictT0 : TFOTerm Unit (fun _ ↦ 1) := .tfo 0 (.eq (.bvar 0) (.bvar 0))
private def strictT1 : TFOTerm Unit (fun _ ↦ 1) := .tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))
private def strictP (t : TFOTerm Unit (fun _ ↦ 1)) : TFOFormula Unit (fun _ ↦ 1) :=
  .pred () (fun _ ↦ t)
private def strictSeq : Sequent Unit (fun _ ↦ 1) :=
  ⟨{.eq strictT0 strictT1, strictP strictT0, .eq strictT1 (.param 0)}, {strictP (.param 0)}⟩

mutual
  private def strictEvalTerm (benv env : ℕ → Bool) : TFOTerm Unit (fun _ ↦ 1) → Bool
    | .bvar x => benv x
    | .param a => env a
    | .tfo x φ =>
      !(strictEvalFormula (Function.update benv x false) env φ &&
        strictEvalFormula (Function.update benv x true) env φ)

  private def strictEvalFormula (benv env : ℕ → Bool) : TFOFormula Unit (fun _ ↦ 1) → Bool
    | .pred () args => !(strictEvalTerm benv env (args 0))
    | .eq t₁ t₂ => strictEvalTerm benv env t₁ == strictEvalTerm benv env t₂
    | .neg φ => !(strictEvalFormula benv env φ)
    | .and φ ψ => strictEvalFormula benv env φ && strictEvalFormula benv env ψ
    | .or φ ψ => strictEvalFormula benv env φ || strictEvalFormula benv env ψ
    | .imp φ ψ => !(strictEvalFormula benv env φ) || strictEvalFormula benv env ψ
    | .iff φ ψ => strictEvalFormula benv env φ == strictEvalFormula benv env ψ
    | .all x φ =>
      strictEvalFormula (Function.update benv x false) env φ &&
        strictEvalFormula (Function.update benv x true) env φ
    | .ex x φ =>
      strictEvalFormula (Function.update benv x false) env φ ||
        strictEvalFormula (Function.update benv x true) env φ
end

mutual
  private theorem strictEvalTerm_param_indep (benv env₁ env₂ : ℕ → Bool)
      (t : TFOTerm Unit (fun _ ↦ 1)) (h : ∀ a ∈ paramsTerm t, env₁ a = env₂ a) :
      strictEvalTerm benv env₁ t = strictEvalTerm benv env₂ t := by
    cases t with
    | bvar _ => rfl
    | param a => exact h a (Finset.mem_singleton_self a)
    | tfo x φ =>
      simp only [strictEvalTerm]
      rw [strictEvalFormula_param_indep _ env₁ env₂ φ h,
        strictEvalFormula_param_indep _ env₁ env₂ φ h]

  private theorem strictEvalFormula_param_indep (benv env₁ env₂ : ℕ → Bool)
      (φ : TFOFormula Unit (fun _ ↦ 1)) (h : ∀ a ∈ paramsFormula φ, env₁ a = env₂ a) :
      strictEvalFormula benv env₁ φ = strictEvalFormula benv env₂ φ := by
    cases φ with
    | pred p args =>
      rcases p with ⟨⟩
      simp only [strictEvalFormula]
      congr 1; exact strictEvalTerm_param_indep benv env₁ env₂ (args 0) fun a ha ↦
        h a (by
          simp only [paramsFormula, mem_finUnion_iff]
          exact ⟨0, ha⟩)
    | eq t₁ t₂ =>
      simp only [strictEvalFormula]
      rw [strictEvalTerm_param_indep benv env₁ env₂ t₁ fun a ha ↦ h a (Finset.mem_union_left _ ha),
        strictEvalTerm_param_indep benv env₁ env₂ t₂ fun a ha ↦ h a (Finset.mem_union_right _ ha)]
    | neg ψ =>
      simp only [strictEvalFormula]
      rw [strictEvalFormula_param_indep benv env₁ env₂ ψ h]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [strictEvalFormula]
      rw [strictEvalFormula_param_indep benv env₁ env₂ ψ₁ fun a ha ↦
          h a (Finset.mem_union_left _ ha),
        strictEvalFormula_param_indep benv env₁ env₂ ψ₂ fun a ha ↦
          h a (Finset.mem_union_right _ ha)]
    | all x ψ | ex x ψ =>
      simp only [strictEvalFormula]
      rw [strictEvalFormula_param_indep _ env₁ env₂ ψ h,
        strictEvalFormula_param_indep _ env₁ env₂ ψ h]
end

mutual
  private theorem strictEvalTerm_update_unused (benv env : ℕ → Bool) (w : ℕ) (v : Bool)
      (t : TFOTerm Unit (fun _ ↦ 1)) (hw : w ∉ freeBVarsTerm t) :
      strictEvalTerm (Function.update benv w v) env t = strictEvalTerm benv env t := by
    cases t with
    | bvar x =>
      have hne : x ≠ w := fun he ↦ hw (by simp [freeBVarsTerm, he])
      simp [strictEvalTerm, Function.update_of_ne hne]
    | param _ => rfl
    | tfo x φ =>
      by_cases hwx : x = w
      · subst hwx
        simp only [strictEvalTerm, Function.update_idem]
      · simp only [strictEvalTerm]
        have hwφ : w ∉ freeBVarsFormula φ := fun hm ↦
          hw (by simp [freeBVarsTerm, hm, Ne.symm hwx])
        rw [Function.update_comm (Ne.symm hwx), Function.update_comm (Ne.symm hwx),
          strictEvalFormula_update_unused _ env w v φ hwφ,
          strictEvalFormula_update_unused _ env w v φ hwφ]

  private theorem strictEvalFormula_update_unused (benv env : ℕ → Bool) (w : ℕ) (v : Bool)
      (φ : TFOFormula Unit (fun _ ↦ 1)) (hw : w ∉ freeBVarsFormula φ) :
      strictEvalFormula (Function.update benv w v) env φ = strictEvalFormula benv env φ := by
    cases φ with
    | pred p args =>
      rcases p with ⟨⟩
      simp only [strictEvalFormula]
      congr 1
      exact strictEvalTerm_update_unused benv env w v (args 0) fun hm ↦
        hw (by
          simp only [freeBVarsFormula, mem_finUnion_iff]
          exact ⟨0, hm⟩)
    | eq t₁ t₂ =>
      simp only [strictEvalFormula]
      rw [strictEvalTerm_update_unused benv env w v t₁ fun hm ↦ hw (Finset.mem_union_left _ hm),
        strictEvalTerm_update_unused benv env w v t₂ fun hm ↦ hw (Finset.mem_union_right _ hm)]
    | neg ψ =>
      simp only [strictEvalFormula]
      rw [strictEvalFormula_update_unused benv env w v ψ hw]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [strictEvalFormula]
      rw [strictEvalFormula_update_unused benv env w v ψ₁ fun hm ↦
          hw (Finset.mem_union_left _ hm),
        strictEvalFormula_update_unused benv env w v ψ₂ fun hm ↦
          hw (Finset.mem_union_right _ hm)]
    | all x ψ | ex x ψ =>
      by_cases hwx : x = w
      · subst hwx
        simp only [strictEvalFormula, Function.update_idem]
      · simp only [strictEvalFormula]
        have hwψ : w ∉ freeBVarsFormula ψ := fun hm ↦
          hw (by simp [freeBVarsFormula, hm, Ne.symm hwx])
        rw [Function.update_comm (Ne.symm hwx), Function.update_comm (Ne.symm hwx),
          strictEvalFormula_update_unused _ env w v ψ hwψ,
          strictEvalFormula_update_unused _ env w v ψ hwψ]
end

mutual
  private theorem strictEvalTerm_instBVar (benv env : ℕ → Bool) (x : ℕ)
      (t : TFOTerm Unit (fun _ ↦ 1)) (ht : LocallyClosedTerm t)
      (s : TFOTerm Unit (fun _ ↦ 1)) :
      strictEvalTerm benv env (instBVarTerm x t s) =
        strictEvalTerm (Function.update benv x (strictEvalTerm benv env t)) env s := by
    cases s with
    | bvar y =>
      by_cases hyx : y = x
      · subst hyx; simp [instBVarTerm, strictEvalTerm]
      · simp [instBVarTerm, hyx, strictEvalTerm]
    | param _ => rfl
    | tfo w φ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarTerm, strictEvalTerm, Function.update_idem]
      · simp only [instBVarTerm, hwx, ↓reduceIte, strictEvalTerm]
        rw [locallyClosedTerm_def] at ht
        have hw_false : w ∉ freeBVarsTerm t := by rw [ht]; simp
        have htf := strictEvalTerm_update_unused benv env w false t hw_false
        have htt := strictEvalTerm_update_unused benv env w true t hw_false
        rw [strictEvalFormula_instBVar (Function.update benv w false) env x t
            (by rw [locallyClosedTerm_def]; exact ht) φ,
          strictEvalFormula_instBVar (Function.update benv w true) env x t
            (by rw [locallyClosedTerm_def]; exact ht) φ,
          htf, htt, Function.update_comm (Ne.symm hwx), Function.update_comm (Ne.symm hwx)]

  private theorem strictEvalFormula_instBVar (benv env : ℕ → Bool) (x : ℕ)
      (t : TFOTerm Unit (fun _ ↦ 1)) (ht : LocallyClosedTerm t)
      (φ : TFOFormula Unit (fun _ ↦ 1)) :
      strictEvalFormula benv env (instBVarFormula x t φ) =
        strictEvalFormula (Function.update benv x (strictEvalTerm benv env t)) env φ := by
    cases φ with
    | pred p args =>
      rcases p with ⟨⟩
      simp only [instBVarFormula, strictEvalFormula]
      congr 1; exact strictEvalTerm_instBVar benv env x t ht (args 0)
    | eq t₁ t₂ =>
      simp only [instBVarFormula, strictEvalFormula]
      rw [strictEvalTerm_instBVar benv env x t ht t₁, strictEvalTerm_instBVar benv env x t ht t₂]
    | neg ψ =>
      simp only [instBVarFormula, strictEvalFormula]
      rw [strictEvalFormula_instBVar benv env x t ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, strictEvalFormula]
      rw [strictEvalFormula_instBVar benv env x t ht ψ₁,
        strictEvalFormula_instBVar benv env x t ht ψ₂]
    | all w ψ | ex w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarFormula, strictEvalFormula, Function.update_idem]
      · simp only [instBVarFormula, hwx, ↓reduceIte, strictEvalFormula]
        rw [locallyClosedTerm_def] at ht
        have hw_false : w ∉ freeBVarsTerm t := by rw [ht]; simp
        have htf := strictEvalTerm_update_unused benv env w false t hw_false
        have htt := strictEvalTerm_update_unused benv env w true t hw_false
        rw [strictEvalFormula_instBVar (Function.update benv w false) env x t
            (by rw [locallyClosedTerm_def]; exact ht) ψ,
          strictEvalFormula_instBVar (Function.update benv w true) env x t
            (by rw [locallyClosedTerm_def]; exact ht) ψ,
          htf, htt, Function.update_comm (Ne.symm hwx), Function.update_comm (Ne.symm hwx)]
end

private def StrictInv (s : Sequent Unit (fun _ ↦ 1)) : Prop :=
  (∀ χ ∈ s.suc, χ = strictP (.param 0)) ∧
  (∀ ψ ∈ s.ant, IsAtomic ψ) ∧
  ∃ env : ℕ → Bool,
    (strictP (.param 0) ∈ s.suc → env 0 = true) ∧
    (∀ ψ ∈ s.ant, strictEvalFormula (fun _ ↦ false) env ψ = true ∨
      ∃ u v, ¬ IsParamTerm u ∧ ¬ IsParamTerm v ∧ ψ = .eq u v)

private theorem strictInv_absurd {spec : CalcSpec Unit (fun _ ↦ 1)}
    (hbase : IsBasicSTheorySpec spec := by exact isBasicSTheorySpec_rfl)
    (hcut : spec.allowCut = false := by rfl)
    (hex : spec.extraAxioms = ∅ := by rfl)
    (hrefP : spec.hasRefPrime = false := by rfl)
    (h2ll : spec.has2LL = false := by rfl)
    {s : Sequent Unit (fun _ ↦ 1)} (d : TFODeriv spec s) (hinv : StrictInv s) : False := by
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  induction d with
  | ax φ Γ₀ Δ₀ =>
    rcases hinv with ⟨hΔ, _, env, henv0, hΓ⟩
    have hP0 : φ = strictP (.param 0) := hΔ φ (Multiset.mem_cons_self _ _)
    subst hP0
    have he0 : env 0 = true := henv0 (Multiset.mem_cons_self _ _)
    rcases hΓ (strictP (.param 0)) (Multiset.mem_cons_self _ _) with hv | ⟨u, v, _, _, heq⟩
    · simp [strictP, strictEvalFormula, strictEvalTerm, he0] at hv
    · cases heq
  | extraAx hs => rw [hex] at hs; exact False.elim hs
  | cut hc _ _ => simp [hcut] at hc
  | weakL ψ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    exact ih ⟨hΔ, fun χ hχ ↦ hΓat χ (Multiset.mem_cons_of_mem hχ), env, henv0,
      fun χ hχ ↦ hΓ χ (Multiset.mem_cons_of_mem hχ)⟩
  | weakR ψ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    exact ih ⟨fun χ hχ ↦ hΔ χ (Multiset.mem_cons_of_mem hχ), hΓat, env,
      fun hm ↦ henv0 (Multiset.mem_cons_of_mem hm), hΓ⟩
  | contrL ψ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    exact ih ⟨hΔ, fun χ hχ ↦ hΓat χ (by
        rcases Multiset.mem_cons.mp hχ with rfl | hχ'
        · exact Multiset.mem_cons_self _ _
        · exact hχ'),
      env, henv0, fun χ hχ ↦ hΓ χ (by
        rcases Multiset.mem_cons.mp hχ with rfl | hχ'
        · exact Multiset.mem_cons_self _ _
        · exact hχ')⟩
  | contrR ψ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    exact ih ⟨fun χ hχ ↦ hΔ χ (by
        rcases Multiset.mem_cons.mp hχ with rfl | hχ'
        · exact Multiset.mem_cons_self _ _
        · exact hχ'),
      hΓat, env, fun hm ↦ henv0 (by
        rcases Multiset.mem_cons.mp hm with heq | hm'
        · exact heq ▸ Multiset.mem_cons_self _ _
        · exact hm'), hΓ⟩
  | negL _ | andL _ | orL _ _ | impL _ _ | iffL _ _ | allL _ _ _ _ _ _ | exL _ _ _ _ _ =>
    have := hinv.2.1 _ (Multiset.mem_cons_self _ _)
    cases this
  | negR _ | andR _ _ | orR _ | impR _ | iffR _ _ | allR _ _ _ _ _ | exR _ _ _ _ _ _
  | ext _ _ _ _ _ _ _ _ | extAV _ _ _ _ _ _ _ _ _ _ _ _ =>
    have := hinv.1 _ (Multiset.mem_cons_self _ _)
    cases this
  | ref _ t _ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    refine ih ⟨hΔ, fun χ hχ ↦ ?_, env, henv0, fun χ hχ ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact trivial
      · exact hΓat χ hχ'
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · left; simp [strictEvalFormula]
      · exact hΓ χ hχ'
  | @av _ x y φ₁ φ₂ _ _ _ Γ₀ Δ₀ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    refine ih ⟨hΔ, fun χ hχ ↦ ?_, env, henv0, fun χ hχ ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact trivial
      · exact hΓat χ hχ'
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact Or.inr ⟨.tfo x φ₁, .tfo y φ₂, id, id, rfl⟩
      · exact hΓ χ hχ'
  | @witnessParam _ a x φ ht Γ₀ Δ₀ hfresh _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    let env' := Function.update env a (strictEvalTerm (fun _ ↦ false) env (.tfo x φ))
    simp only [Finset.mem_union, not_or] at hfresh
    refine ih ⟨hΔ, fun χ hχ ↦ ?_, env', fun hm ↦ ?_, fun χ hχ ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact trivial
      · exact hΓat χ hχ'
    · have h0Δ : 0 ∈ paramsMultiset Δ₀ := mem_paramsMultiset_iff.mpr
        ⟨strictP (.param 0), hm, by simp [strictP, paramsFormula, mem_finUnion_iff, paramsTerm]⟩
      have ha0 : a ≠ 0 := fun ha0 ↦ hfresh.1.2 (ha0 ▸ h0Δ)
      dsimp only [env']
      rw [Function.update_of_ne (Ne.symm ha0)]
      exact henv0 hm
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · left
        have heq_tfo : strictEvalTerm (fun _ ↦ false) env' (.tfo x φ) =
            strictEvalTerm (fun _ ↦ false) env (.tfo x φ) := by
          simp only [strictEvalTerm]
          have heq_f : ∀ b : Bool,
              strictEvalFormula (Function.update (fun _ ↦ false) x b) env' φ =
              strictEvalFormula (Function.update (fun _ ↦ false) x b) env φ := fun b ↦
            strictEvalFormula_param_indep _ env' env φ fun c hc ↦
              Function.update_of_ne (fun hca : c = a ↦ hfresh.2 (hca ▸ hc)) _ _
          rw [heq_f false, heq_f true]
        simp only [strictEvalFormula, beq_iff_eq]
        rw [heq_tfo]
        simp [strictEvalTerm, env']
      · rcases hΓ χ hχ' with hv | ⟨u, v, hu, hv, rfl⟩
        · left
          rw [← hv]
          exact strictEvalFormula_param_indep _ env' env χ fun c hc ↦
            Function.update_of_ne
              (fun hca : c = a ↦ hfresh.1.1 (hca ▸ mem_paramsMultiset_iff.mpr ⟨χ, hχ', hc⟩)) _ _
        · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  | @oneLL _ x t₁ t₂ ht₁ ht₂ φ hc Γ₀ Δ₀ _ ih =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    refine ih ⟨hΔ, fun χ hχ ↦ ?_, env, henv0, fun χ hχ ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact isAtomic_instBVar hc.1
      · exact hΓat χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ'))
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · left
        have heq12 : strictEvalFormula (fun _ ↦ false) env (.eq t₁ t₂) = true := by
          rcases hΓ (.eq t₁ t₂) (Multiset.mem_cons_self _ _) with hv | ⟨u, v, hu, hv, heq⟩
          · exact hv
          · rcases TFOFormula.eq.inj heq with ⟨rfl, rfl⟩
            exact False.elim (hc.2.1.elim hu hv)
        have hterm : strictEvalTerm (fun _ ↦ false) env t₁ =
            strictEvalTerm (fun _ ↦ false) env t₂ := by
          simpa [strictEvalFormula] using heq12
        have hinst1 : strictEvalFormula (fun _ ↦ false) env
            (instBVarFormula x t₁ φ) = true := by
          rcases hΓ (instBVarFormula x t₁ φ)
              (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with
              hv | ⟨u, v, hu, hv, heq⟩
          · exact hv
          · exact False.elim ((hc.2.2 u v heq).elim hu hv)
        rw [← hinst1, strictEvalFormula_instBVar _ _ x t₂ ht₂ φ,
          strictEvalFormula_instBVar _ _ x t₁ ht₁ φ, hterm]
      · exact hΓ χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ'))
  | @twoLLRestricted _ x t₁ t₂ ht₁ ht₂ φ hr Γ₀ Δ₀ _ _ _ ih₂ =>
    rcases hinv with ⟨hΔ, hΓat, env, henv0, hΓ⟩
    have hP0 := hΔ _ (Multiset.mem_cons_self _ _)
    cases φ with
    | pred p args =>
      rcases p with ⟨⟩
      have harg : instBVarTerm x t₂ (args 0) = .param 0 := by
        have := congrArg (fun ψ ↦ match ψ with | .pred _ g => g 0 | _ => .bvar 0) hP0
        exact this
      have hinst1 : instBVarFormula x t₁ (.pred () args) = strictP (.param 0) := by
        cases h0 : args 0 with
        | bvar y =>
          rw [h0] at harg
          by_cases hyx : y = x
          · subst hyx
            simp only [instBVarTerm, ↓reduceIte] at harg
            exfalso; apply hr.2
            refine ⟨hr.1, Or.inr (harg ▸ isParamTerm_param 0), fun s₁ s₂ heq ↦ ?_⟩
            simp [instBVarFormula] at heq
          · simp [instBVarTerm, hyx] at harg
        | param b =>
          rw [h0] at harg
          simp only [instBVarTerm, TFOTerm.param.injEq] at harg
          subst harg
          simp only [strictP, instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, h0]
          rfl
        | tfo w ψ =>
          rw [h0] at harg
          simp only [instBVarTerm] at harg
          split_ifs at harg
      refine ih₂ ⟨fun χ hχ ↦ ?_, hΓat, env, fun hm ↦ henv0 ?_, hΓ⟩
      · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
        · exact hinst1
        · exact hΔ χ (Multiset.mem_cons_of_mem hχ')
      · rcases Multiset.mem_cons.mp hm with _ | hm'
        · rw [hP0]
          exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem hm'
    | eq _ _ => cases hP0
    | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ =>
      exact False.elim hr.1
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refPrime h => simp [hrefP] at h
  | refN h => simp [hrefN] at h
  | twoLL h => simp [h2ll] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

private theorem strictSeq_inv : StrictInv strictSeq := by
  refine ⟨?_, ?_, fun _ ↦ true, fun _ ↦ rfl, ?_⟩
  · intro χ hχ
    simp only [strictSeq, Multiset.mem_singleton] at hχ
    exact hχ
  · intro ψ hψ
    simp only [strictSeq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hψ
    rcases hψ with rfl | rfl | rfl <;> trivial
  · intro ψ hψ
    simp only [strictSeq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hψ
    rcases hψ with rfl | rfl | rfl
    · right
      refine ⟨strictT0, strictT1, ?_, ?_, rfl⟩
      · exact not_false
      · exact not_false
    · left; simp [strictT0, strictP, strictEvalFormula, strictEvalTerm]
    · left; simp [strictT1, strictEvalFormula, strictEvalTerm]

private theorem strictSeq_cutFree_deriv {spec : CalcSpec Unit (fun _ ↦ 1)}
    (h2ll : spec.has2LL = true) :
    CutFreeProves spec strictSeq := by
  have ht0 : LocallyClosedTerm strictT0 := by
    simp [strictT0, locallyClosedTerm_def, freeBVarsTerm, freeBVarsFormula]
  have ht1 : LocallyClosedTerm strictT1 := by
    simp [strictT1, locallyClosedTerm_def, freeBVarsTerm, freeBVarsFormula]
  have hp0 : LocallyClosedTerm (P := Unit) (ar := fun _ ↦ 1) (.param 0) :=
    locallyClosedTerm_param 0
  have ha : IsAtomic (strictP (.bvar 0)) := trivial
  have dax1 :
      TFODeriv spec.withoutCut ⟨strictSeq.ant, {.eq strictT0 strictT1, strictP (.param 0)}⟩ :=
    TFODeriv.castAnt (by simp [strictSeq])
      (TFODeriv.castSuc (by simp)
        (.ax (.eq strictT0 strictT1) {strictP strictT0, .eq strictT1 (.param 0)}
          {strictP (.param 0)}))
  have dax2 : TFODeriv spec.withoutCut ⟨strictSeq.ant, {strictP strictT0, strictP (.param 0)}⟩ :=
    TFODeriv.castAnt (by simp [strictSeq, ← Multiset.singleton_add]; ac_rfl)
      (TFODeriv.castSuc (by simp)
        (.ax (strictP strictT0) {.eq strictT0 strictT1, .eq strictT1 (.param 0)}
          {strictP (.param 0)}))
  have dmid : TFODeriv spec.withoutCut ⟨strictSeq.ant, {strictP strictT1, strictP (.param 0)}⟩ :=
    .twoLL (spec := spec.withoutCut) h2ll 0 strictT0 strictT1 ht0 ht1 ha dax1 dax2
  have dax3 :
      TFODeriv spec.withoutCut ⟨strictSeq.ant, {.eq strictT1 (.param 0), strictP (.param 0)}⟩ :=
    TFODeriv.castAnt (by simp [strictSeq, ← Multiset.singleton_add]; ac_rfl)
      (TFODeriv.castSuc (by simp)
        (.ax (.eq strictT1 (.param 0)) {.eq strictT0 strictT1, strictP strictT0}
          {strictP (.param 0)}))
  exact ⟨.contrR (strictP (.param 0))
    (.twoLL (spec := spec.withoutCut) h2ll 0 strictT1 (.param 0) ht1 hp0 ha dax3 dmid)⟩

private theorem strict_cutFreeToProves (spec : CalcSpec Unit (fun _ ↦ 1))
    (hbase : IsBasicSTheorySpec spec.withoutCut := by exact isBasicSTheorySpec_rfl)
    (hex : spec.withoutCut.extraAxioms = ∅ := by rfl)
    {s : Sequent Unit (fun _ ↦ 1)} (h : CutFreeProves spec s) : Proves spec s :=
  let ⟨d⟩ := h
  lift_gs_strict (spec₁ := spec.withoutCut) (spec₂ := spec)
    (hbase := hbase) (hex := hex) (hcut := fun hc ↦ nomatch hc)
    (hrefC := fun h _ _ {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref (spec := spec) h _ ‹_› d'⟩)
    (hrefPC := fun h b {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.refPrime (spec := spec) h b d'⟩)
    (h2llC := fun h x t₁ t₂ ht₁ ht₂ {_} ha {_ _} ih₁ ih₂ ↦ by
      rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
      exact ⟨.twoLL (spec := spec) h x t₁ t₂ ht₁ ht₂ ha d₁' d₂'⟩)
    (h2llrC := fun h x t₁ t₂ ht₁ ht₂ {_} hr {_ _} ih₁ ih₂ ↦ by
      rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
      exact ⟨.twoLLRestricted (spec := spec) h x t₁ t₂ ht₁ ht₂ hr d₁' d₂'⟩)
    (h1llC := fun h x t₁ t₂ ht₁ ht₂ _ hc {_ _} ih ↦ by
      rcases ih with ⟨d'⟩; exact ⟨.oneLL (spec := spec) h x t₁ t₂ ht₁ ht₂ hc d'⟩)
    (h := ⟨d⟩)

/-- Cut-free `GSOneLLStrict` is strictly weaker than `GS`: `strictSeq` is cut-free provable in
`GS` and provable in `GSOneLLStrict` (via `(Cut)`), yet has no cut-free proof in
`GSOneLLStrict`. -/
theorem not_gs_oneLLStrict_cutFree_complete :
    ∃ s : Sequent Unit (fun _ ↦ 1),
      Proves (GSOneLLStrict (P := Unit) (ar := fun _ ↦ 1)) s ∧
      CutFreeProves (GS (P := Unit) (ar := fun _ ↦ 1)) s ∧
      ¬ CutFreeProves (GSOneLLStrict (P := Unit) (ar := fun _ ↦ 1)) s := by
  have hcf : CutFreeProves (GS (P := Unit) (ar := fun _ ↦ 1)) strictSeq :=
    strictSeq_cutFree_deriv rfl
  refine ⟨strictSeq, (gs_oneLLStrict_iff_gs strictSeq).mpr (strict_cutFreeToProves _ (h := hcf)),
    hcf, ?_⟩
  rintro ⟨d⟩
  exact @strictInv_absurd (GSOneLLStrict (P := Unit) (ar := fun _ ↦ 1)).withoutCut
    isBasicSTheorySpec_rfl rfl rfl rfl rfl _ d strictSeq_inv

/-- Cut-free `GS'OneLLStrict` is strictly weaker than `GS'`: `strictSeq` is cut-free provable in
`GS'` and provable in `GS'OneLLStrict` (via `(Cut)`), yet has no cut-free proof in
`GS'OneLLStrict`. -/
theorem not_gs'_oneLLStrict_cutFree_complete :
    ∃ s : Sequent Unit (fun _ ↦ 1),
      Proves (GS'OneLLStrict (P := Unit) (ar := fun _ ↦ 1)) s ∧
      CutFreeProves (GS' (P := Unit) (ar := fun _ ↦ 1)) s ∧
      ¬ CutFreeProves (GS'OneLLStrict (P := Unit) (ar := fun _ ↦ 1)) s := by
  have hcf : CutFreeProves (GS' (P := Unit) (ar := fun _ ↦ 1)) strictSeq :=
    strictSeq_cutFree_deriv rfl
  refine ⟨strictSeq, (gs'_oneLLStrict_iff_gs' strictSeq).mpr (strict_cutFreeToProves _ (h := hcf)),
    hcf, ?_⟩
  rintro ⟨d⟩
  exact @strictInv_absurd (GS'OneLLStrict (P := Unit) (ar := fun _ ↦ 1)).withoutCut
    isBasicSTheorySpec_rfl rfl rfl rfl rfl _ d strictSeq_inv

end SOneLLStrict

end Papers.arxiv_2412_01414
