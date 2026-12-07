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

public import Papers.arxiv_2412_01414.NFGSNFSubstParam
import Papers.arxiv_2412_01414.STheory

/-!
# Unconditional Full Cut Elimination for `GSNF` on Locally Closed Sequents

Proves unconditional Gentzen mix and full cut elimination for Quine's S-approach calculus `GSNF`
(`main.tex`, Section 4.1, line 1022) on all locally closed sequents (`LocallyClosedSequent`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `gsnf_mix_elim_lc`: unconditional cut-free Gentzen mix elimination for locally closed sequents in
  `GSNFCF`, combining local-closure normalization (`gsnf_normalize_lc`) with unconditional cut-free
  parameter substitution (`gsnf_substParam_cutFree_locallyClosed`).
- `gsnf_cut_elim`: unconditional full cut elimination for `GSNF` on all locally closed sequents.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFGSNFCutElim

variable {P : Type u} {ar : P → ℕ}

private theorem substParamSequent_mk (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamSequent b₁ b₂ ⟨Γ, Δ⟩ =
      ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩ := rfl

private theorem locallyClosedFormula_instBVar_param_of_all {x b : ℕ} {ψ : TFOFormula P ar}
    (h : LocallyClosedFormula (.all x ψ)) :
    LocallyClosedFormula (instBVarFormula x (.param b) ψ) := by
  rw [locallyClosedFormula_def, freeBVarsFormula_instBVar_param]
  rw [locallyClosedFormula_def, freeBVarsFormula] at h
  exact h

private theorem locallyClosedFormula_instBVar_param_of_ex {x b : ℕ} {ψ : TFOFormula P ar}
    (h : LocallyClosedFormula (.ex x ψ)) :
    LocallyClosedFormula (instBVarFormula x (.param b) ψ) := by
  rw [locallyClosedFormula_def, freeBVarsFormula_instBVar_param]
  rw [locallyClosedFormula_def, freeBVarsFormula] at h
  exact h

private theorem locallyClosedTerm_tfo_of_memAtom_r {memPred : P} {hmem : ar memPred = 2}
    {t : TFOTerm P ar} {x : ℕ} {ψ : TFOFormula P ar}
    (h : LocallyClosedFormula (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x ψ)) :
    LocallyClosedTerm (.tfo x ψ) := by
  rw [locallyClosedFormula_def, freeBVarsFormula] at h
  rw [locallyClosedTerm_def, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact Finset.notMem_empty w
    (h ▸ mem_finUnion_iff.mpr ⟨Fin.cast hmem.symm 1, by simpa using hw⟩)

private theorem locallyClosedFormula_instBVar_param_swap {x a c : ℕ} {ψ : TFOFormula P ar}
    (h : LocallyClosedFormula (instBVarFormula x (.param a) ψ)) :
    LocallyClosedFormula (instBVarFormula x (.param c) ψ) := by
  simpa only [locallyClosedFormula_def, freeBVarsFormula_instBVar_param] using h

private theorem locallyClosedFormula_memAtom_param_swap {memPred : P}
    {a c : ℕ} {u : TFOTerm P ar}
    (h : LocallyClosedFormula (.pred memPred fun i ↦ if i.val = 0 then .param a else u)) :
    LocallyClosedFormula (.pred memPred fun i ↦ if i.val = 0 then .param c else u) := by
  rw [locallyClosedFormula_def, freeBVarsFormula, Finset.eq_empty_iff_forall_notMem] at h ⊢
  intro w hw
  rcases mem_finUnion_iff.mp hw with ⟨i, hi⟩
  apply h w (mem_finUnion_iff.mpr ⟨i, ?_⟩)
  split_ifs at hi ⊢
  · simp [freeBVarsTerm] at hi
  · exact hi

private theorem locallyClosedSequent_instR_swap {x a c : ℕ} {ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)}
    (h : LocallyClosedSequent ⟨Γ, instBVarFormula x (.param a) ψ ::ₘ Δ⟩) :
    LocallyClosedSequent ⟨Γ, instBVarFormula x (.param c) ψ ::ₘ Δ⟩ :=
  ⟨h.1, locallyClosedMultiset_cons.mpr ⟨locallyClosedFormula_instBVar_param_swap
    (locallyClosedMultiset_cons.mp h.2).1, (locallyClosedMultiset_cons.mp h.2).2⟩⟩

private theorem locallyClosedSequent_instL_swap {x a c : ℕ} {ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)}
    (h : LocallyClosedSequent ⟨instBVarFormula x (.param a) ψ ::ₘ Γ, Δ⟩) :
    LocallyClosedSequent ⟨instBVarFormula x (.param c) ψ ::ₘ Γ, Δ⟩ :=
  ⟨locallyClosedMultiset_cons.mpr ⟨locallyClosedFormula_instBVar_param_swap
    (locallyClosedMultiset_cons.mp h.1).1, (locallyClosedMultiset_cons.mp h.1).2⟩, h.2⟩

private theorem locallyClosedSequent_memAtom_swap {memPred : P} {a c : ℕ} {t t' : TFOTerm P ar}
    {Γ Δ : Multiset (TFOFormula P ar)}
    (h : LocallyClosedSequent
      ⟨(.pred memPred fun i ↦ if i.val = 0 then .param a else t) ::ₘ Γ,
        (.pred memPred fun i ↦ if i.val = 0 then .param a else t') ::ₘ Δ⟩) :
    LocallyClosedSequent
      ⟨(.pred memPred fun i ↦ if i.val = 0 then .param c else t) ::ₘ Γ,
        (.pred memPred fun i ↦ if i.val = 0 then .param c else t') ::ₘ Δ⟩ :=
  ⟨locallyClosedMultiset_cons.mpr ⟨locallyClosedFormula_memAtom_param_swap
    (locallyClosedMultiset_cons.mp h.1).1, (locallyClosedMultiset_cons.mp h.1).2⟩,
   locallyClosedMultiset_cons.mpr ⟨locallyClosedFormula_memAtom_param_swap
    (locallyClosedMultiset_cons.mp h.2).1, (locallyClosedMultiset_cons.mp h.2).2⟩⟩

private theorem nfEraseAll_self_le_add {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    M + nfEraseAll χ (χ ::ₘ M) ≤ M + M := by
  rw [nfEraseAll_cons_self]; exact add_le_add le_rfl (nfEraseAll_le _ _)

private theorem nfEraseAll_self_le_add' {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    nfEraseAll χ (χ ::ₘ M) + M ≤ M + M := by
  rw [nfEraseAll_cons_self]; exact add_le_add (nfEraseAll_le _ _) le_rfl

private theorem nfEraseAll_twice_le (χ₁ χ₂ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    nfEraseAll χ₂ (nfEraseAll χ₁ M) ≤ M :=
  le_trans (nfEraseAll_le _ _) (nfEraseAll_le _ _)

private theorem nfEraseAll_erase_cons_le (χ₁ χ₂ : TFOFormula P ar)
    (M : Multiset (TFOFormula P ar)) :
    nfEraseAll χ₂ (nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ M)) ≤ M := by
  rw [nfEraseAll_cons_self]
  by_cases h : χ₂ = χ₁
  · subst h; rw [nfEraseAll_cons_self]; exact nfEraseAll_twice_le _ _ _
  · rw [nfEraseAll_cons_of_ne h, nfEraseAll_cons_self]; exact nfEraseAll_twice_le _ _ _

/-! ### Local-Closure Principal Clash Helpers -/

private theorem nfClashNegLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} {χ : TFOFormula P ar} (hχ : LocallyClosedFormula χ)
    (hdeg : degreeFormula (.neg χ) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΓ₀ : LocallyClosedMultiset Γ₀)
    (hΔ₀ : LocallyClosedMultiset Δ₀) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (ih₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨χ ::ₘ Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) Δ₀ + Δ₂⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) (χ ::ₘ Δ₀) + Δ₂⟩)
    (ih_cut : ∀ ψ, degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem)
      ⟨Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) Δ₀ + Δ₂⟩ := by
  have hdeg' : degreeFormula χ < deg := by
    change degreeFormula χ + 1 ≤ deg at hdeg; omega
  have hne : χ ≠ .neg χ := nfNeOfDegreeFormulaLt (by change degreeFormula χ < _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne] at ih₂
  let G' := Γ + nfEraseAll (.neg χ) Γ₀
  let D' := nfEraseAll (.neg χ) Δ₀ + Δ₂
  have hG' : LocallyClosedMultiset G' :=
    locallyClosedMultiset_add.mpr ⟨hΓ, locallyClosedMultiset_nfEraseAll hΓ₀⟩
  have hD' : LocallyClosedMultiset D' :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll hΔ₀, hΔ₂⟩
  have ih₁' : TFODeriv (GSNFCF memPred hmem) ⟨χ ::ₘ G', D'⟩ :=
    nfCastMix ih₁ (by simp only [G', Multiset.cons_add]) rfl
  have ih₂' : TFODeriv (GSNFCF memPred hmem) ⟨G', χ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  rcases ih_cut χ hdeg' hG' (locallyClosedMultiset_cons.mpr ⟨hχ, hD'⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ, hG'⟩) hD' ih₂' ih₁' with ⟨dcut⟩
  exact ⟨nfContractTwoCopies G' D' (nfMixContractStep χ dcut)⟩

private theorem nfClashAndLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hχ₁ : LocallyClosedFormula χ₁) (hχ₂ : LocallyClosedFormula χ₂)
    (hdeg : degreeFormula (.and χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΓ₀ : LocallyClosedMultiset Γ₀)
    (hΔ₀ : LocallyClosedMultiset Δ₀) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (ih₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀, nfEraseAll (.and χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀, nfEraseAll (.and χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.and χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Γ₀), nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem)
      ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀, nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hne₁ : χ₁ ≠ .and χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .and χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₁] at ih₁
  rw [nfEraseAll_cons_of_ne hne₂] at ih₂
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₃
  let G' := Γ + nfEraseAll (.and χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂
  have hG' : LocallyClosedMultiset G' :=
    locallyClosedMultiset_add.mpr ⟨hΓ, locallyClosedMultiset_nfEraseAll hΓ₀⟩
  have hD' : LocallyClosedMultiset D' :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll hΔ₀, hΔ₂⟩
  have ih₁' : TFODeriv (GSNFCF memPred hmem) ⟨G', χ₁ ::ₘ D'⟩ :=
    nfCastMix ih₁ rfl (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv (GSNFCF memPred hmem) ⟨G', χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  have ih₃' : TFODeriv (GSNFCF memPred hmem) ⟨χ₁ ::ₘ χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (by omega) hG' (locallyClosedMultiset_cons.mpr ⟨hχ₁, hD'⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hG'⟩⟩)
    hD' ih₁' ih₃' with ⟨dc₁⟩
  have hdc₁G : LocallyClosedMultiset (G' + nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ G')) :=
    locallyClosedMultiset_add.mpr ⟨hG', locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hG'⟩⟩)⟩
  have hdc₁D : LocallyClosedMultiset (nfEraseAll χ₁ (χ₁ ::ₘ D') + D') :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, hD'⟩), hD'⟩
  rcases ih_cut χ₂ (by omega) hG' (locallyClosedMultiset_cons.mpr ⟨hχ₂, hD'⟩)
    hdc₁G hdc₁D ih₂' dc₁ with ⟨dc₂⟩
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (congrArg (G' + ·) (nfEraseAll_add _ _ _)) dc₂)
    (add_le_add le_rfl (add_le_add (nfEraseAll_le _ _) (nfEraseAll_erase_cons_le χ₁ χ₂ G')))
    (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _)) le_rfl))⟩

private theorem nfClashOrLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hχ₁ : LocallyClosedFormula χ₁) (hχ₂ : LocallyClosedFormula χ₂)
    (hdeg : degreeFormula (.or χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΓ₀ : LocallyClosedMultiset Γ₀)
    (hΔ₀ : LocallyClosedMultiset Δ₀) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (ih₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.or χ₁ χ₂) Γ₀, nfEraseAll (.or χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.or χ₁ χ₂) (χ₁ ::ₘ Γ₀), nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih₃ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.or χ₁ χ₂) (χ₂ ::ₘ Γ₀), nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem)
      ⟨Γ + nfEraseAll (.or χ₁ χ₂) Γ₀, nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hne₁ : χ₁ ≠ .or χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .or χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₁
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  rw [nfEraseAll_cons_of_ne hne₂] at ih₃
  let G' := Γ + nfEraseAll (.or χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂
  have hG' : LocallyClosedMultiset G' :=
    locallyClosedMultiset_add.mpr ⟨hΓ, locallyClosedMultiset_nfEraseAll hΓ₀⟩
  have hD' : LocallyClosedMultiset D' :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll hΔ₀, hΔ₂⟩
  have ih₁' : TFODeriv (GSNFCF memPred hmem) ⟨G', χ₁ ::ₘ χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₁ rfl (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv (GSNFCF memPred hmem) ⟨χ₁ ::ₘ G', D'⟩ :=
    nfCastMix ih₂ (by simp only [G', Multiset.add_cons]) rfl
  have ih₃' : TFODeriv (GSNFCF memPred hmem) ⟨χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (by omega) hG'
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hD'⟩⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, hG'⟩) hD' ih₁' ih₂' with ⟨dc₁⟩
  have hdc₁G : LocallyClosedMultiset (G' + nfEraseAll χ₁ (χ₁ ::ₘ G')) :=
    locallyClosedMultiset_add.mpr ⟨hG', locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, hG'⟩)⟩
  have hdc₁D : LocallyClosedMultiset (nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ D') + D') :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hD'⟩⟩), hD'⟩
  rcases ih_cut χ₂ (by omega) hdc₁G hdc₁D
    (locallyClosedMultiset_cons.mpr ⟨hχ₂, hG'⟩) hD' dc₁ ih₃' with ⟨dc₂⟩
  have hD₁ : nfEraseAll χ₂ (nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ D')) ≤ D' :=
    nfEraseAll_erase_cons_le χ₁ χ₂ D'
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (add_assoc _ _ _)
      (TFODeriv.castSuc (by rw [nfEraseAll_add, add_assoc]) dc₂))
    (add_le_add le_rfl (add_le_add
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))))
    (add_le_add hD₁ (add_le_add (nfEraseAll_le _ _) le_rfl))⟩

private theorem nfClashImpLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hχ₁ : LocallyClosedFormula χ₁) (hχ₂ : LocallyClosedFormula χ₂)
    (hdeg : degreeFormula (.imp χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΓ₀ : LocallyClosedMultiset Γ₀)
    (hΔ₀ : LocallyClosedMultiset Δ₀) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (ih₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨χ₁ ::ₘ Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀, nfEraseAll (.imp χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀, nfEraseAll (.imp χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.imp χ₁ χ₂) (χ₂ ::ₘ Γ₀), nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem)
      ⟨Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀, nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hne₁ : χ₁ ≠ .imp χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .imp χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₂] at ih₁ ih₃
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  let G' := Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂
  have hG' : LocallyClosedMultiset G' :=
    locallyClosedMultiset_add.mpr ⟨hΓ, locallyClosedMultiset_nfEraseAll hΓ₀⟩
  have hD' : LocallyClosedMultiset D' :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll hΔ₀, hΔ₂⟩
  have ih₁' : TFODeriv (GSNFCF memPred hmem) ⟨χ₁ ::ₘ G', χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₁ (by simp only [G', Multiset.cons_add]) (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv (GSNFCF memPred hmem) ⟨G', χ₁ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  have ih₃' : TFODeriv (GSNFCF memPred hmem) ⟨χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (by omega) hG' (locallyClosedMultiset_cons.mpr ⟨hχ₁, hD'⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, hG'⟩) (locallyClosedMultiset_cons.mpr ⟨hχ₂, hD'⟩)
    ih₂' ih₁' with ⟨dc₁⟩
  have hdc₁G : LocallyClosedMultiset (G' + nfEraseAll χ₁ (χ₁ ::ₘ G')) :=
    locallyClosedMultiset_add.mpr ⟨hG', locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, hG'⟩)⟩
  have hdc₁D : LocallyClosedMultiset (nfEraseAll χ₁ (χ₁ ::ₘ D') + (χ₂ ::ₘ D')) :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll
      (locallyClosedMultiset_cons.mpr ⟨hχ₁, hD'⟩), locallyClosedMultiset_cons.mpr ⟨hχ₂, hD'⟩⟩
  rcases ih_cut χ₂ (by omega) hdc₁G hdc₁D
    (locallyClosedMultiset_cons.mpr ⟨hχ₂, hG'⟩) hD' dc₁ ih₃' with ⟨dc₂⟩
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (add_assoc _ _ _)
      (TFODeriv.castSuc (by rw [nfEraseAll_add, add_assoc]) dc₂))
    (add_le_add le_rfl (add_le_add
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))))
    (add_le_add (le_of_eq_of_le (by rw [nfEraseAll_cons_self]) (nfEraseAll_twice_le χ₁ χ₂ D'))
      (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _)) le_rfl))⟩

private theorem nfClashIffLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hχ₁ : LocallyClosedFormula χ₁) (hχ₂ : LocallyClosedFormula χ₂)
    (hdeg : degreeFormula (.iff χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΓ₀ : LocallyClosedMultiset Γ₀)
    (hΔ₀ : LocallyClosedMultiset Δ₀) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (ih₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨χ₁ ::ₘ Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀, nfEraseAll (.iff χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨χ₂ ::ₘ Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀, nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀, nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₄ : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ + nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Γ₀), nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem)
      ⟨Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀, nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hne₁ : χ₁ ≠ .iff χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .iff χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₂] at ih₁
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₃ ih₄
  let G := Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀
  let D := nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂
  have hG : LocallyClosedMultiset G :=
    locallyClosedMultiset_add.mpr ⟨hΓ, locallyClosedMultiset_nfEraseAll hΓ₀⟩
  have hD : LocallyClosedMultiset D :=
    locallyClosedMultiset_add.mpr ⟨locallyClosedMultiset_nfEraseAll hΔ₀, hΔ₂⟩
  have ih₁' : TFODeriv (GSNFCF memPred hmem) ⟨χ₁ ::ₘ G, χ₂ ::ₘ D⟩ :=
    nfCastMix ih₁ (by simp only [G, Multiset.cons_add]) (by simp only [D, Multiset.cons_add])
  have ih₂' : TFODeriv (GSNFCF memPred hmem) ⟨χ₂ ::ₘ G, χ₁ ::ₘ D⟩ :=
    nfCastMix ih₂ (by simp only [G, Multiset.cons_add]) (by simp only [D, Multiset.cons_add])
  have ih₃' : TFODeriv (GSNFCF memPred hmem) ⟨G, χ₁ ::ₘ χ₂ ::ₘ D⟩ :=
    nfCastMix ih₃ rfl (by simp only [D, Multiset.cons_add])
  have ih₄' : TFODeriv (GSNFCF memPred hmem) ⟨χ₁ ::ₘ χ₂ ::ₘ G, D⟩ :=
    nfCastMix ih₄ (by simp only [G, Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (by omega) hG
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hD⟩⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, hG⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₂, hD⟩) ih₃' ih₁' with ⟨da⟩
  have ha₂ : nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ D) + (χ₂ ::ₘ D) ≤ χ₂ ::ₘ χ₂ ::ₘ (D + D) := by
    rw [nfEraseAll_cons_self]
    exact le_of_le_of_eq (add_le_add (nfEraseAll_le _ _) le_rfl)
      ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
  rcases exists_add_of_le (nfEraseAll_self_le_add (M := G) χ₁) with ⟨Ra₁, hRa₁⟩
  rcases exists_add_of_le ha₂ with ⟨Ra₂, hRa₂⟩
  have da' : TFODeriv (GSNFCF memPred hmem) ⟨G + G, χ₂ ::ₘ (D + D)⟩ := by
    refine .contrR χ₂ ?_; rw [hRa₁, hRa₂]
    exact nfCastMix (weakLMultiset Ra₁ (weakRMultiset Ra₂ (nfCastMix da (by ac_rfl) (by ac_rfl))))
      (by ac_rfl) (by ac_rfl)
  rcases ih_cut χ₁ (by omega) (locallyClosedMultiset_cons.mpr ⟨hχ₂, hG⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, hD⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₁, locallyClosedMultiset_cons.mpr ⟨hχ₂, hG⟩⟩)
    hD ih₂' ih₄' with ⟨db⟩
  have hb₁ : (χ₂ ::ₘ G) + nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ G) ≤ χ₂ ::ₘ χ₂ ::ₘ (G + G) := by
    rw [nfEraseAll_cons_self]
    exact le_of_le_of_eq (add_le_add le_rfl (nfEraseAll_le _ _))
      ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
  rcases exists_add_of_le hb₁ with ⟨Rb₁, hRb₁⟩
  rcases exists_add_of_le (nfEraseAll_self_le_add' (M := D) χ₁) with ⟨Rb₂, hRb₂⟩
  have db' : TFODeriv (GSNFCF memPred hmem) ⟨χ₂ ::ₘ (G + G), D + D⟩ := by
    refine .contrL χ₂ ?_; rw [hRb₁, hRb₂]
    exact nfCastMix (weakLMultiset Rb₁ (weakRMultiset Rb₂ (nfCastMix db (by ac_rfl) (by ac_rfl))))
      (by ac_rfl) (by ac_rfl)
  have hGG : LocallyClosedMultiset (G + G) := locallyClosedMultiset_add.mpr ⟨hG, hG⟩
  have hDD : LocallyClosedMultiset (D + D) := locallyClosedMultiset_add.mpr ⟨hD, hD⟩
  rcases ih_cut χ₂ (by omega) hGG (locallyClosedMultiset_cons.mpr ⟨hχ₂, hDD⟩)
    (locallyClosedMultiset_cons.mpr ⟨hχ₂, hGG⟩) hDD da' db' with ⟨dc⟩
  exact ⟨TFODeriv.castAnt (add_zero _) (TFODeriv.castSuc (add_zero _)
    (sContrLMultiset (Γ := 0) G (sContrRMultiset (Δ := 0) D (sContrLMultiset (Γ := 0) (G + G)
      (sContrRMultiset (Δ := 0) (D + D)
        (nfCastMix (nfMixContractStep χ₂ dc) (by ac_rfl) (by ac_rfl)))))))⟩

private theorem nfClashInstLC {memPred : P} {hmem : ar memPred = 2}
    {deg : ℕ} (x b : ℕ) {ψ : TFOFormula P ar}
    (hinst_lc : LocallyClosedFormula (instBVarFormula x (.param b) ψ))
    (hdeg : degreeFormula ψ < deg)
    {G' D' : Multiset (TFOFormula P ar)}
    (hG' : LocallyClosedMultiset G') (hD' : LocallyClosedMultiset D')
    (ih₁ : TFODeriv (GSNFCF memPred hmem) ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩)
    (ih₂ : TFODeriv (GSNFCF memPred hmem) ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩)
    (ih_cut : ∀ χ, degreeFormula χ < deg →
      ∀ {G₁ D₁ G₂ D₂},
        LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
        LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
        TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
        CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll χ G₂, nfEraseAll χ D₁ + D₂⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨G', D'⟩ := by
  let instb := instBVarFormula x (.param b) ψ
  have hdeg_inst : degreeFormula instb < deg := by
    dsimp only [instb]; rw [degreeFormula_instBVar_param]; exact hdeg
  rcases ih_cut instb hdeg_inst hG' (locallyClosedMultiset_cons.mpr ⟨hinst_lc, hD'⟩)
    (locallyClosedMultiset_cons.mpr ⟨hinst_lc, hG'⟩) hD' ih₁ ih₂ with ⟨dcut⟩
  exact ⟨nfContractTwoCopies G' D' (nfMixContractStep instb dcut)⟩

/-! ### Right-Premise Mix Reduction Tracking Local Closure -/

private theorem nfMixRightReduceLC {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨Γ₂, Δ₂⟩)
    (hlc₂ : AllLocallyClosedDeriv d₂)
    (hφΔ : φ ∈ Δ)
    (ih_right : ∀ {Γ₃ Δ₃} (d₂' : TFODeriv (GSNFCF memPred hmem) ⟨Γ₃, Δ₃⟩),
      LocallyClosedMultiset Γ₃ → LocallyClosedMultiset Δ₃ →
      d₂'.height < d₂.height →
      CutFreeProves (GSNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₃, nfEraseAll φ Δ + Δ₃⟩)
    (hclash : IsLeftPrincipalNF φ d₂ →
      CutFreeProves (GSNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ := by
  classical
  have hclosed := permParamClosed_GSNFCF memPred hmem
  cases d₂ with
  | ax ψ Γ₀ Δ₀ =>
    by_cases hψ : ψ = φ
    · subst hψ; rw [nfEraseAll_cons_self]
      exact ⟨nfCastMix (weakLMultiset (nfEraseAll ψ Γ₀) (weakRMultiset Δ₀
        (nfContractToSingleRight hφΔ d₁))) (h₁ := add_comm _ _)⟩
    · refine ⟨nfAxOfMem (Multiset.mem_add.mpr (Or.inr ?_))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))⟩
      rw [nfEraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
  | extraAx hs => cases hs
  | cut hcut => cases hcut
  | weakL ψ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; rw [nfEraseAll_cons_self]; exact ⟨ih⟩
    · rw [nfEraseAll_cons_of_ne hψ]; exact ⟨nfCastMix (.weakL ψ ih) (h₂ := rfl)⟩
  | weakR ψ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.weakR ψ ih) (h₁ := rfl)⟩
  | contrL ψ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; simp only [nfEraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
    · simp only [nfEraseAll_cons_of_ne hψ] at ih ⊢
      exact ⟨nfCastMix (.contrL ψ (Γ := Γ + nfEraseAll φ _) (nfCastMix ih (h₂ := rfl)))
        (h₂ := rfl)⟩
  | @contrR ψ _ Δ₀ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.contrR ψ (Δ := nfEraseAll φ Δ + Δ₀) (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | negR d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.negR (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₁ := rfl)⟩
  | @andR χ₁ χ₂ _ Δ₀ d₂₁ d₂₂ =>
    have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
    have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
    rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨nfCastMix (.andR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih₁ (h₁ := rfl)) (nfCastMix ih₂ (h₁ := rfl))) (h₁ := rfl)⟩
  | @orR χ₁ χ₂ _ Δ₀ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.orR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @impR χ₁ χ₂ _ Δ₀ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.impR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix (nfMixConsAntTail ih))) (h₁ := rfl)⟩
  | @iffR χ₁ χ₂ _ Δ₀ d₂₁ d₂₂ =>
    have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
    have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
    rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨nfCastMix (.iffR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix (nfMixConsAntTail ih₁)) (nfCastMix (nfMixConsAntTail ih₂)))
      (h₁ := rfl)⟩
  | @allR hclass x a ψ₀ _ Δ₀ hfresh d₂' =>
    rcases nfFreshQuantRenameWith hclosed φ Γ Δ _ _ ∅ hfresh with
      ⟨c, _, hfresh', _, hren, _⟩
    rcases hren d₂' with ⟨d₂c, hht⟩
    have hsub_c := locallyClosedSequent_instR_swap (c := c)
      (allLocallyClosedDeriv_conclusion hlc₂.2)
    rcases ih_right d₂c hsub_c.1 hsub_c.2 (Nat.lt_succ_of_le hht) with ⟨ih⟩
    exact ⟨nfCastMix (.allR hclass x c hfresh' (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @exR hclass x t ht hpure ψ₀ _ Δ₀ d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.exR hclass x t ht hpure (φ := ψ₀) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @negL χ _ _ d₂' =>
    by_cases hχ : TFOFormula.neg χ = φ
    · exact hclash hχ
    · have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
      rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.negL (nfCastMix ih (h₁ := rfl))) (h₂ := rfl)⟩
  | @andL χ₁ χ₂ Γ₀ _ d₂' =>
    by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
    · exact hclash hχ
    · have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
      rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.andL (φ := χ₁) (ψ := χ₂) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixTwoConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @orL χ₁ χ₂ Γ₀ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
    · exact hclash hχ
    · have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
      have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
      rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.orL (φ := χ₁) (ψ := χ₂) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixConsAntTail ih₁) (h₂ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @impL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
    · exact hclash hχ
    · have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
      have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
      rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.impL (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @iffL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
    · exact hclash hχ
    · have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
      have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
      rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.iffL (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixTwoConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @allL hclass x t ht hpure ψ₀ Γ₀ _ d₂' =>
    by_cases hχ : TFOFormula.all x ψ₀ = φ
    · exact hclash hχ
    · have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
      rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.allL hclass x t ht hpure (φ := ψ₀) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @exL hclass x a ψ₀ Γ₂₀ _ hfresh d₂' =>
    by_cases hχ : TFOFormula.ex x ψ₀ = φ
    · exact hclash hχ
    · rcases nfFreshQuantRenameWith hclosed φ Γ Δ _ _ ∅ hfresh with
        ⟨c, _, hfresh', _, _, hren⟩
      rcases hren d₂' with ⟨d₂c, hht⟩
      have hsub_c := locallyClosedSequent_instL_swap (c := c)
        (allLocallyClosedDeriv_conclusion hlc₂.2)
      rcases ih_right d₂c hsub_c.1 hsub_c.2 (Nat.lt_succ_of_le hht) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.exL hclass x c hfresh'
        (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @quineEqR memPred' hmem' hnf hq a t t' ht ht' _ Δ₀ hfresh d₂₁ d₂₂ =>
    rcases nfFreshQuineEqRRename (memPred := memPred') (hmem := hmem')
      hclosed φ Γ Δ _ _ ∅ hfresh d₂₁ d₂₂ with ⟨c, _, hfresh', _, d₂₁c, d₂₂c, h₁, h₂⟩
    have hsub₁_c := locallyClosedSequent_memAtom_swap (c := c)
      (allLocallyClosedDeriv_conclusion hlc₂.2.1)
    have hsub₂_c := locallyClosedSequent_memAtom_swap (c := c)
      (allLocallyClosedDeriv_conclusion hlc₂.2.2)
    rcases ih_right d₂₁c hsub₁_c.1 hsub₁_c.2
      (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
    rcases ih_right d₂₂c hsub₂_c.1 hsub₂_c.2
      (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
    exact ⟨nfCastMix (.quineEqR hnf hq c t t' ht ht' hfresh'
      (nfCastMix (nfMixConsAntTail ih₁) (by rw [memAtom_def, Multiset.add_cons])
        (by rw [memAtom_def, Multiset.add_cons]))
      (nfCastMix (nfMixConsAntTail ih₂) (by rw [memAtom_def, Multiset.add_cons])
        (by rw [memAtom_def, Multiset.add_cons])))
      rfl (Multiset.add_cons _ _ _).symm⟩
  | @quineEqL memPred' hmem' hnf hq b t t' ht ht' Γ₀ Δ₂₀ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.eq t t' = φ
    · exact hclash hχ
    · have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
      have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2
      rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.quineEqL hnf hq b t t' ht ht'
        (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixTwoConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @nfAbsL memPred' hmem' hnf habs x t ht ψ₀ hstrat Γ₀ Δ₂₀ d₂' =>
    by_cases hχ : (TFOFormula.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x ψ₀) = φ
    · exact hclash hχ
    · have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
      rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.nfAbsL hnf habs x t ht hstrat
        (nfCastMix (nfMixConsAntTail ih) (Multiset.add_cons _ _ _) rfl))
        (Multiset.add_cons _ _ _).symm rfl⟩
  | nfAbsR hnf habs x t ht hstrat d₂' =>
    have hsub := allLocallyClosedDeriv_conclusion hlc₂.2
    rcases ih_right d₂' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.nfAbsR hnf habs x t ht hstrat
      (nfCastMix ih rfl (Multiset.add_cons _ _ _))) rfl (Multiset.add_cons _ _ _).symm⟩
  | threeLL hnf h3 t t' ht ht' hpair d₂₁ d₂₂ d₂₃ =>
    have hsub₁ := allLocallyClosedDeriv_conclusion hlc₂.2.1
    have hsub₂ := allLocallyClosedDeriv_conclusion hlc₂.2.2.1
    have hsub₃ := allLocallyClosedDeriv_conclusion hlc₂.2.2.2
    rcases ih_right d₂₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ hsub₂.1 hsub₂.2
      (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) with ⟨ih₂⟩
    rcases ih_right d₂₃ hsub₃.1 hsub₃.2
      (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) with ⟨ih₃⟩
    exact ⟨.threeLL hnf h3 t t' ht ht' hpair
      (nfCastMix ih₁ (h₁ := rfl)) (nfCastMix ih₂ (h₁ := rfl))
      (nfCastMix (nfMixConsAntTail ih₃) (h₂ := rfl))⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
  | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
  | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

/-! ### Unconditional Gentzen Mix Elimination and Full Cut Elimination in `GSNF` -/

private theorem gsnf_normalize_lc_cf {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GSNFCF memPred hmem) s)
    (hs : LocallyClosedSequent s) :
    ∃ d' : TFODeriv (GSNFCF memPred hmem) s,
      d'.height ≤ d.height ∧ AllLocallyClosedDeriv d' :=
  gsnf_normalize_lc (hc := false) d hs

private theorem gsnf_mix_elim_lc_aux {memPred : P} {hmem : ar memPred = 2} :
    ∀ (deg : ℕ) (φ : TFOFormula P ar), degreeFormula φ ≤ deg →
      ∀ (hgt : ℕ) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)},
        LocallyClosedMultiset Γ → LocallyClosedMultiset Δ →
        LocallyClosedMultiset Γ₂ → LocallyClosedMultiset Δ₂ →
        (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, Δ⟩) →
        (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨Γ₂, Δ₂⟩) →
        d₁.height + d₂.height ≤ hgt →
        CutFreeProves (GSNF memPred hmem)
          ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ := by
  classical
  intro deg
  induction deg using Nat.strong_induction_on with
  | ind deg ih_deg =>
    intro φ hdeg hgt
    induction hgt using Nat.strong_induction_on with
    | ind hgt ih_hgt =>
      intro Γ Δ Γ₂ Δ₂ hΓ hΔ hΓ₂ hΔ₂ d₁ d₂ hhgt
      rcases gsnf_normalize_lc_cf d₁ ⟨hΓ, hΔ⟩ with ⟨d₁n, hd₁n_h, hd₁n_lc⟩
      rcases gsnf_normalize_lc_cf d₂ ⟨hΓ₂, hΔ₂⟩ with ⟨d₂n, hd₂n_h, hd₂n_lc⟩
      have hhgt_n : d₁n.height + d₂n.height ≤ hgt := by omega
      clear hd₁n_h hd₂n_h hhgt
      have hclosed := permParamClosed_GSNFCF memPred hmem
      have ih_wd : ∀ ψ, degreeFormula ψ < deg →
          ∀ {G₁ D₁ G₂ D₂},
            LocallyClosedMultiset G₁ → LocallyClosedMultiset D₁ →
            LocallyClosedMultiset G₂ → LocallyClosedMultiset D₂ →
            TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
            TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
            CutFreeProves (GSNF memPred hmem)
              ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩ :=
        fun ψ hψd {_ _ _ _} hG₁ hD₁ hG₂ hD₂ d₁' d₂' ↦
          ih_deg (degreeFormula ψ) hψd ψ le_rfl (d₁'.height + d₂'.height)
            hG₁ hD₁ hG₂ hD₂ d₁' d₂' le_rfl
      have ihL : ∀ {Γ₀ Δ₀} (d₁' : TFODeriv (GSNFCF memPred hmem) ⟨Γ₀, Δ₀⟩),
          LocallyClosedMultiset Γ₀ → LocallyClosedMultiset Δ₀ →
          d₁'.height < d₁n.height →
          CutFreeProves (GSNF memPred hmem) ⟨Γ₀ + nfEraseAll φ Γ₂, nfEraseAll φ Δ₀ + Δ₂⟩ :=
        fun d₁' hΓ₀ hΔ₀ hd₁' ↦
          ih_hgt (d₁'.height + d₂n.height) (by omega) hΓ₀ hΔ₀ hΓ₂ hΔ₂ d₁' d₂n le_rfl
      by_cases hφΔ : φ ∈ Δ
      · by_cases hφΓ₂ : φ ∈ Γ₂
        · cases d₁n with
          | ax ψ Γ₀ Δ₀ =>
            by_cases hψ : ψ = φ
            · subst hψ; rw [nfEraseAll_cons_self]
              exact ⟨nfCastMix (weakLMultiset Γ₀ (weakRMultiset (nfEraseAll ψ Δ₀)
                (nfContractToSingleLeft hφΓ₂ d₂n))) (h₂ := rfl)⟩
            · refine ⟨nfAxOfMem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
                (Multiset.mem_add.mpr (Or.inl ?_))⟩
              rw [nfEraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
          | extraAx hs => cases hs
          | cut hcut => cases hcut
          | weakL ψ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨nfCastMix (.weakL ψ ih) (h₂ := rfl)⟩
          | weakR ψ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            by_cases hψ : ψ = φ
            · subst hψ; rw [nfEraseAll_cons_self]; exact ⟨ih⟩
            · rw [nfEraseAll_cons_of_ne hψ]; exact ⟨nfCastMix (.weakR ψ ih) (h₁ := rfl)⟩
          | @contrL ψ Γ₀ _ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨nfCastMix (.contrL ψ (Γ := Γ₀ + nfEraseAll φ Γ₂) (nfCastMix ih (h₂ := rfl)))
              (h₂ := rfl)⟩
          | contrR ψ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            by_cases hψ : ψ = φ
            · subst hψ; simp only [nfEraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
            · simp only [nfEraseAll_cons_of_ne hψ] at ih ⊢
              exact ⟨nfCastMix (.contrR ψ (Δ := nfEraseAll φ _ + Δ₂)
                (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
          | negL d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨nfCastMix (.negL (nfCastMix (nfMixConsSucHead ih) (h₁ := rfl))) (h₂ := rfl)⟩
          | @andL ψ₁ ψ₂ Γ₀ _ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨nfCastMix (.andL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
              (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | @orL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
            have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
            have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
            rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨nfCastMix (.orL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
              (nfCastMix ih₁ (h₂ := rfl)) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @impL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
            have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
            have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
            rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨nfCastMix (.impL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
              (nfMixConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @iffL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
            have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
            have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
            rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨nfCastMix (.iffL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
              (nfMixTwoConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
          | @allL hclass x t ht hpure ψ Γ₀ _ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨nfCastMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ₀ + nfEraseAll φ Γ₂)
              (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | @exL hclass x a ψ₀ Γ₀ _ hfresh d₁' =>
            rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
              ⟨c, _, _, hfresh', _, hren⟩
            rcases hren d₁' with ⟨d₁c, hht⟩
            have hsub_c := locallyClosedSequent_instL_swap (c := c)
              (allLocallyClosedDeriv_conclusion hd₁n_lc.2)
            rcases ihL d₁c hsub_c.1 hsub_c.2 (Nat.lt_succ_of_le hht) with ⟨ih⟩
            exact ⟨nfCastMix (.exL hclass x c hfresh' (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
          | @quineEqL _ _ hnf hq b t t' ht ht' Γ₀ _ d₁₁ d₁₂ =>
            have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
            have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
            rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
            exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
              (.quineEqL hnf hq b t t' ht ht' (nfMixTwoConsSucHead ih₁)
                (TFODeriv.castAnt (by simp only [Multiset.cons_add]) ih₂))⟩
          | @nfAbsL _ _ hnf habs x t ht ψ hstrat Γ₀ _ d₁' =>
            have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
            rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
            exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
              (.nfAbsL hnf habs x t ht hstrat (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih))⟩
          | threeLL hnf h3 t t' ht ht' hpair d₁₁ d₁₂ d₁₃ =>
            have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
            have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2.1
            have hsub₃ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2.2
            rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
            rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
              (Nat.le_max_right _ _))) with ⟨ih₂⟩
            rcases ihL d₁₃ hsub₃.1 hsub₃.2 (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))) with ⟨ih₃⟩
            exact ⟨.threeLL hnf h3 t t' ht ht' hpair (nfMixConsSucHead ih₁)
              (nfMixConsSucHead ih₂) (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₃)⟩
          | @negR χ _ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.neg χ = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.negR d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.negR d₁') d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @negL _ _ _ d₂' =>
                change d₁'.height + 1 + (d₂'.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2
                have hsub₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2
                rcases ihL d₁' hsub₁.1 hsub₁.2 (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hsub₂.1 hsub₂.2 (.negR d₁') d₂' le_rfl with ⟨ih₂⟩
                simp only [nfEraseAll_cons_self] at ih₁ ih₂
                have hne : χ ≠ .neg χ :=
                  nfNeOfDegreeFormulaLt (by change degreeFormula χ < _ + 1; omega)
                have ih₂' : TFODeriv (GSNFCF memPred hmem)
                    ⟨Γ + nfEraseAll (.neg χ) _, nfEraseAll (.neg χ) (χ ::ₘ Δ₀) + Δ₂⟩ :=
                  nfCastMix ih₂ rfl
                    (by rw [nfEraseAll_cons_of_ne hne, Multiset.cons_add, Multiset.add_cons])
                have hχ_lc : LocallyClosedFormula χ := by
                  have := (locallyClosedMultiset_cons.mp hΔ).1
                  simpa [locallyClosedFormula_def, freeBVarsFormula] using this
                have hΔ₀_lc := (locallyClosedMultiset_cons.mp hΔ).2
                have hΓ₂₀_lc := (locallyClosedMultiset_cons.mp hΓ₂).2
                exact nfClashNegLC hχ_lc hdeg hΓ hΓ₂₀_lc hΔ₀_lc hΔ₂ ih₁ ih₂' ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
              rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.negR (nfCastMix ih (h₂ := rfl))) (h₁ := rfl)⟩
          | @andR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
            · subst hχ
              change max d₁₁.height d₁₂.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.andR d₁₁ d₁₂) d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂'.height)
                  (by omega) hΓ hΔ hG₃ hD₃ (.andR d₁₁ d₁₂) d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @andL _ _ _ _ d₂' =>
                change max d₁₁.height d₁₂.height + 1 + (d₂'.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                have hsub₁₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
                have hsub₁₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
                have hsub₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2
                rcases ihL d₁₁ hsub₁₁.1 hsub₁₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _))
                  with ⟨ih₁⟩
                rcases ihL d₁₂ hsub₁₂.1 hsub₁₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _))
                  with ⟨ih₂⟩
                rcases ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hsub₂.1 hsub₂.2 (.andR d₁₁ d₁₂) d₂' le_rfl with ⟨ih₃⟩
                simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                have h_lc := (locallyClosedMultiset_cons.mp hΔ).1
                rw [locallyClosedFormula_def, freeBVarsFormula, Finset.union_eq_empty] at h_lc
                exact nfClashAndLC h_lc.1 h_lc.2 hdeg hΓ (locallyClosedMultiset_cons.mp hΓ₂).2
                  (locallyClosedMultiset_cons.mp hΔ).2 hΔ₂ ih₁ ih₂ ih₃ ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
              have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
              rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.andR (nfMixConsSucHead ih₁) (nfMixConsSucHead ih₂))
                (h₁ := rfl)⟩
          | @orR χ₁ χ₂ _ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.orR d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.orR d₁') d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @orL _ _ _ _ d₂₁ d₂₂ =>
                change d₁'.height + 1 + (max d₂₁.height d₂₂.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2
                have hsub₂₁ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.1
                have hsub₂₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.2
                rcases ihL d₁' hsub₁.1 hsub₁.2 (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt (d₁'.height + 1 + d₂₁.height) (by omega)
                  hΓ hΔ hsub₂₁.1 hsub₂₁.2 (.orR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                rcases ih_hgt (d₁'.height + 1 + d₂₂.height) (by omega)
                  hΓ hΔ hsub₂₂.1 hsub₂₂.2 (.orR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                have h_lc := (locallyClosedMultiset_cons.mp hΔ).1
                rw [locallyClosedFormula_def, freeBVarsFormula, Finset.union_eq_empty] at h_lc
                exact nfClashOrLC h_lc.1 h_lc.2 hdeg hΓ (locallyClosedMultiset_cons.mp hΓ₂).2
                  (locallyClosedMultiset_cons.mp hΔ).2 hΔ₂ ih₁ ih₂ ih₃ ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
              rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.orR (nfMixTwoConsSucHead ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @impR χ₁ χ₂ _ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.impR d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.impR d₁') d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @impL _ _ _ _ d₂₁ d₂₂ =>
                change d₁'.height + 1 + (max d₂₁.height d₂₂.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2
                have hsub₂₁ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.1
                have hsub₂₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.2
                rcases ihL d₁' hsub₁.1 hsub₁.2 (Nat.lt_succ_self _) with ⟨ih₁⟩
                rcases ih_hgt (d₁'.height + 1 + d₂₁.height) (by omega)
                  hΓ hΔ hsub₂₁.1 hsub₂₁.2 (.impR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                rcases ih_hgt (d₁'.height + 1 + d₂₂.height) (by omega)
                  hΓ hΔ hsub₂₂.1 hsub₂₂.2 (.impR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                have hne₁ : χ₁ ≠ .imp χ₁ χ₂ :=
                  nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
                have ih₂' : TFODeriv (GSNFCF memPred hmem)
                    ⟨Γ + nfEraseAll (.imp χ₁ χ₂) _,
                      nfEraseAll (.imp χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩ :=
                  nfCastMix ih₂ rfl
                    (by rw [nfEraseAll_cons_of_ne hne₁, Multiset.cons_add, Multiset.add_cons])
                have h_lc := (locallyClosedMultiset_cons.mp hΔ).1
                rw [locallyClosedFormula_def, freeBVarsFormula, Finset.union_eq_empty] at h_lc
                exact nfClashImpLC h_lc.1 h_lc.2 hdeg hΓ (locallyClosedMultiset_cons.mp hΓ₂).2
                  (locallyClosedMultiset_cons.mp hΔ).2 hΔ₂ ih₁ ih₂' ih₃ ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
              rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.impR (nfMixConsSucHead
                (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih)))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @iffR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
            by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
            · subst hχ
              change max d₁₁.height d₁₂.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.iffR d₁₁ d₁₂) d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂'.height)
                  (by omega) hΓ hΔ hG₃ hD₃ (.iffR d₁₁ d₁₂) d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @iffL _ _ _ _ d₂₁ d₂₂ =>
                change max d₁₁.height d₁₂.height + 1 +
                  (max d₂₁.height d₂₂.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                have hsub₁₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
                have hsub₁₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
                have hsub₂₁ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.1
                have hsub₂₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.2
                rcases ihL d₁₁ hsub₁₁.1 hsub₁₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _))
                  with ⟨ih₁⟩
                rcases ihL d₁₂ hsub₁₂.1 hsub₁₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _))
                  with ⟨ih₂⟩
                rcases ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂₁.height) (by omega)
                  hΓ hΔ hsub₂₁.1 hsub₂₁.2 (.iffR d₁₁ d₁₂) d₂₁ le_rfl with ⟨ih₃⟩
                rcases ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂₂.height) (by omega)
                  hΓ hΔ hsub₂₂.1 hsub₂₂.2 (.iffR d₁₁ d₁₂) d₂₂ le_rfl with ⟨ih₄⟩
                simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃ ih₄
                have hne₁ : χ₁ ≠ .iff χ₁ χ₂ :=
                  nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
                have hne₂ : χ₂ ≠ .iff χ₁ χ₂ :=
                  nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
                have ih₃' : TFODeriv (GSNFCF memPred hmem)
                    ⟨Γ + nfEraseAll (.iff χ₁ χ₂) _,
                      nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩ :=
                  nfCastMix ih₃ rfl
                    (by rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂,
                          Multiset.cons_add, Multiset.cons_add,
                          Multiset.add_cons, Multiset.add_cons])
                have h_lc := (locallyClosedMultiset_cons.mp hΔ).1
                rw [locallyClosedFormula_def, freeBVarsFormula, Finset.union_eq_empty] at h_lc
                exact nfClashIffLC h_lc.1 h_lc.2 hdeg hΓ (locallyClosedMultiset_cons.mp hΓ₂).2
                  (locallyClosedMultiset_cons.mp hΔ).2 hΔ₂ ih₁ ih₂ ih₃' ih₄ ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.1
              have hsub₂ := allLocallyClosedDeriv_conclusion hd₁n_lc.2.2
              rcases ihL d₁₁ hsub₁.1 hsub₁.2 (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ hsub₂.1 hsub₂.2 (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.iffR (nfMixConsSucHead
                  (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₁))
                (nfMixConsSucHead (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂)))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @allR hclass x a ψ _ Δ₀ hfresh d₁' =>
            by_cases hχ : TFOFormula.all x ψ = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.allR hclass x a hfresh d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.allR hclass x a hfresh d₁') d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @allL _ _ t _ hpure _ Γ₂₀ _ d₂' =>
                change d₁'.height + 1 + (d₂'.height + 1) ≤ hgt at hhgt_n
                change degreeFormula ψ + 1 ≤ deg at hdeg
                simp only [nfEraseAll_cons_self]
                have ht_param : IsParamTerm t := hpure rfl
                cases t with
                | bvar _ | tfo _ _ => exact False.elim ht_param
                | param b =>
                  rcases nfFreshQuantRenameWith hclosed (.all x ψ) Γ₂₀ Δ₂ _ _ {b} hfresh
                    with ⟨c, _, _, hc2, hren, _⟩
                  simp only [Finset.mem_union, not_or] at hc2
                  rcases hren d₁' with ⟨d₁c, hht⟩
                  have hsub_c := locallyClosedSequent_instR_swap (c := c)
                    (allLocallyClosedDeriv_conclusion hd₁n_lc.2)
                  have hsub₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2
                  rcases ihL d₁c hsub_c.1 hsub_c.2 (Nat.lt_succ_of_le hht) with ⟨p₁⟩
                  rcases ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                    hΓ hΔ hsub₂.1 hsub₂.2 (.allR hclass x a hfresh d₁') d₂' le_rfl with ⟨p₂⟩
                  have hne_c : instBVarFormula x (.param c) ψ ≠ .all x ψ :=
                    nfNeOfDegreeFormulaLt
                      (by rw [degreeFormula_instBVar_param]; change _ < _ + 1; omega)
                  have hne_b : instBVarFormula x (.param b) ψ ≠ .all x ψ :=
                    nfNeOfDegreeFormulaLt
                      (by rw [degreeFormula_instBVar_param]; change _ < _ + 1; omega)
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne hne_c] at p₁
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne hne_b] at p₂
                  let G' := Γ + nfEraseAll (.all x ψ) Γ₂₀
                  let D' := nfEraseAll (.all x ψ) Δ₀ + Δ₂
                  have hG' : LocallyClosedMultiset G' :=
                    locallyClosedMultiset_add.mpr ⟨hΓ,
                      locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΓ₂).2⟩
                  have hD' : LocallyClosedMultiset D' :=
                    locallyClosedMultiset_add.mpr
                      ⟨locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΔ).2, hΔ₂⟩
                  have hlc_c : LocallyClosedFormula (instBVarFormula x (.param c) ψ) :=
                    locallyClosedFormula_instBVar_param_of_all (locallyClosedMultiset_cons.mp hΔ).1
                  have hlc_b : LocallyClosedFormula (instBVarFormula x (.param b) ψ) :=
                    locallyClosedFormula_instBVar_param_of_all (locallyClosedMultiset_cons.mp hΔ).1
                  have p₁c : TFODeriv (GSNFCF memPred hmem)
                      ⟨G', instBVarFormula x (.param c) ψ ::ₘ D'⟩ :=
                    nfCastMix p₁ rfl (Multiset.cons_add _ _ _)
                  rcases gsnf_substParam_cutFree_locallyClosed c b
                    ⟨hG', locallyClosedMultiset_cons.mpr ⟨hlc_c, hD'⟩⟩ ⟨p₁c⟩ with ⟨p₁b⟩
                  have p₁b' : TFODeriv (GSNFCF memPred hmem)
                      ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩ :=
                    nfCastSeq p₁b (by
                      simp only [substParamSequent_mk, substParamMultiset_cons,
                        substParamMultiset_not_mem hc2.1.1, substParamMultiset_not_mem hc2.1.2,
                        substParamFormula_instBVar_fresh hc2.2, G', D'])
                  exact nfClashInstLC x b hlc_b (by omega) hG' hD'
                    p₁b' (nfCastMix p₂ (Multiset.add_cons _ _ _) rfl) ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
                ⟨c, _, _, hfresh', hren, _⟩
              rcases hren d₁' with ⟨d₁c, hht⟩
              have hsub_c := locallyClosedSequent_instR_swap (c := c)
                (allLocallyClosedDeriv_conclusion hd₁n_lc.2)
              rcases ihL d₁c hsub_c.1 hsub_c.2 (Nat.lt_succ_of_le hht) with ⟨ih⟩
              exact ⟨nfCastMix (.allR hclass x c hfresh' (nfMixConsSucHead ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @exR hclass x t ht hpure ψ _ Δ₀ d₁' =>
            by_cases hχ : TFOFormula.ex x ψ = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.exR hclass x t ht hpure d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.exR hclass x t ht hpure d₁') d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @exL _ _ a _ Γ₂₀ _ hfresh d₂' =>
                change d₁'.height + 1 + (d₂'.height + 1) ≤ hgt at hhgt_n
                change degreeFormula ψ + 1 ≤ deg at hdeg
                simp only [nfEraseAll_cons_self]
                have ht_param : IsParamTerm t := hpure rfl
                cases t with
                | bvar _ | tfo _ _ => exact False.elim ht_param
                | param b =>
                  rcases nfFreshQuantRenameWith hclosed (.ex x ψ) Γ Δ₀ _ _ {b} hfresh
                    with ⟨c, _, hc1, _, _, hren⟩
                  simp only [Finset.mem_union, not_or] at hc1
                  rcases hren d₂' with ⟨d₂c, hht⟩
                  have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2
                  have hsub₂_c := locallyClosedSequent_instL_swap (c := c)
                    (allLocallyClosedDeriv_conclusion hd₂n_lc.2)
                  rcases ihL d₁' hsub₁.1 hsub₁.2 (Nat.lt_succ_self _) with ⟨p₁⟩
                  rcases ih_hgt (d₁'.height + 1 + d₂c.height) (by omega)
                    hΓ hΔ hsub₂_c.1 hsub₂_c.2
                    (.exR hclass x (.param b) ht hpure d₁') d₂c le_rfl with ⟨p₂⟩
                  have hne_c : instBVarFormula x (.param c) ψ ≠ .ex x ψ :=
                    nfNeOfDegreeFormulaLt
                      (by rw [degreeFormula_instBVar_param]; change _ < _ + 1; omega)
                  have hne_b : instBVarFormula x (.param b) ψ ≠ .ex x ψ :=
                    nfNeOfDegreeFormulaLt
                      (by rw [degreeFormula_instBVar_param]; change _ < _ + 1; omega)
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne hne_b] at p₁
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne hne_c] at p₂
                  let G' := Γ + nfEraseAll (.ex x ψ) Γ₂₀
                  let D' := nfEraseAll (.ex x ψ) Δ₀ + Δ₂
                  have hG' : LocallyClosedMultiset G' :=
                    locallyClosedMultiset_add.mpr ⟨hΓ,
                      locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΓ₂).2⟩
                  have hD' : LocallyClosedMultiset D' :=
                    locallyClosedMultiset_add.mpr
                      ⟨locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΔ).2, hΔ₂⟩
                  have hlc_c : LocallyClosedFormula (instBVarFormula x (.param c) ψ) :=
                    locallyClosedFormula_instBVar_param_of_ex (locallyClosedMultiset_cons.mp hΔ).1
                  have hlc_b : LocallyClosedFormula (instBVarFormula x (.param b) ψ) :=
                    locallyClosedFormula_instBVar_param_of_ex (locallyClosedMultiset_cons.mp hΔ).1
                  have p₂c : TFODeriv (GSNFCF memPred hmem)
                      ⟨instBVarFormula x (.param c) ψ ::ₘ G', D'⟩ :=
                    nfCastMix p₂ (Multiset.add_cons _ _ _) rfl
                  rcases gsnf_substParam_cutFree_locallyClosed c b
                    ⟨locallyClosedMultiset_cons.mpr ⟨hlc_c, hG'⟩, hD'⟩ ⟨p₂c⟩ with ⟨p₂b⟩
                  have p₂b' : TFODeriv (GSNFCF memPred hmem)
                      ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩ :=
                    nfCastSeq p₂b (by
                      simp only [substParamSequent_mk, substParamMultiset_cons,
                        substParamMultiset_not_mem hc1.1.1, substParamMultiset_not_mem hc1.1.2,
                        substParamFormula_instBVar_fresh hc1.2, G', D'])
                  exact nfClashInstLC x b hlc_b (by omega) hG' hD'
                    (nfCastMix p₁ rfl (Multiset.cons_add _ _ _)) p₂b' ih_wd
            · rw [nfEraseAll_cons_of_ne hχ]
              have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
              rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.exR hclass x t ht hpure (nfMixConsSucHead ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @quineEqR _ _ hnf hq a t t' ht ht' _ Δ₀ hfresh d₁₁ d₁₂ =>
            cases hnf
            by_cases hχ : TFOFormula.eq t t' = φ
            · subst hχ
              change max d₁₁.height d₁₂.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂)
                d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂'.height)
                  (by omega) hΓ hΔ hG₃ hD₃ (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂)
                  d₂' le_rfl) ?_
              intro hcl
              cases hcl.witness with
              | @quineEqL _ _ hnf' _ b _ _ _ _ Γ₂₀ _ d₂₁ d₂₂ =>
                cases hnf'
                change max d₁₁.height d₁₂.height + 1 +
                  (max d₂₁.height d₂₂.height + 1) ≤ hgt at hhgt_n
                simp only [nfEraseAll_cons_self]
                rcases nfFreshQuineEqRRename hclosed (.eq t t') Γ₂₀ Δ₂ _ _ {b} hfresh d₁₁ d₁₂
                  with ⟨c, _, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
                simp only [Finset.mem_union, not_or] at hc2
                have hsub₁₁_c := locallyClosedSequent_memAtom_swap (c := c)
                  (allLocallyClosedDeriv_conclusion hd₁n_lc.2.1)
                have hsub₁₂_c := locallyClosedSequent_memAtom_swap (c := c)
                  (allLocallyClosedDeriv_conclusion hd₁n_lc.2.2)
                have hsub₂₁ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.1
                have hsub₂₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2.2
                rcases ihL d₁₁c hsub₁₁_c.1 hsub₁₁_c.2
                  (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨p₁⟩
                rcases ihL d₁₂c hsub₁₂_c.1 hsub₁₂_c.2
                  (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨p₂⟩
                rcases ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂₁.height) (by omega)
                  hΓ hΔ hsub₂₁.1 hsub₂₁.2
                  (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂) d₂₁ le_rfl with ⟨q₁⟩
                rcases ih_hgt (max d₁₁.height d₁₂.height + 1 + d₂₂.height) (by omega)
                  hΓ hΔ hsub₂₂.1 hsub₂₂.2
                  (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂) d₂₂ le_rfl with ⟨q₂⟩
                have hne_mem (p : ℕ) (v : TFOTerm P ar) :
                    memAtom memPred hmem (.param p) v ≠ .eq t t' := by simp [memAtom_def]
                simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hne_mem c t')] at p₁
                simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hne_mem c t)] at p₂
                simp only [← memAtom_def memPred hmem] at q₁ q₂
                simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hne_mem b t),
                  nfEraseAll_cons_of_ne (hne_mem b t')] at q₁ q₂
                let G' := Γ + nfEraseAll (.eq t t') Γ₂₀
                let D' := nfEraseAll (.eq t t') Δ₀ + Δ₂
                have hG' : LocallyClosedMultiset G' :=
                  locallyClosedMultiset_add.mpr ⟨hΓ,
                    locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΓ₂).2⟩
                have hD' : LocallyClosedMultiset D' :=
                  locallyClosedMultiset_add.mpr
                    ⟨locallyClosedMultiset_nfEraseAll (locallyClosedMultiset_cons.mp hΔ).2, hΔ₂⟩
                have hlc_mc (u : TFOTerm P ar) (hu : LocallyClosedTerm u) :
                    LocallyClosedFormula (memAtom memPred hmem (.param c) u) := by
                  rw [locallyClosedFormula_def, freeBVarsFormula_memAtom, hu, Finset.union_empty,
                    freeBVarsTerm]
                have p₁c : TFODeriv (GSNFCF memPred hmem)
                    ⟨memAtom memPred hmem (.param c) t ::ₘ G',
                      memAtom memPred hmem (.param c) t' ::ₘ D'⟩ :=
                  nfCastMix p₁ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                have p₂c : TFODeriv (GSNFCF memPred hmem)
                    ⟨memAtom memPred hmem (.param c) t' ::ₘ G',
                      memAtom memPred hmem (.param c) t ::ₘ D'⟩ :=
                  nfCastMix p₂ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                rcases gsnf_substParam_cutFree_locallyClosed c b
                  ⟨locallyClosedMultiset_cons.mpr ⟨hlc_mc t ht, hG'⟩,
                    locallyClosedMultiset_cons.mpr ⟨hlc_mc t' ht', hD'⟩⟩ ⟨p₁c⟩ with ⟨p₁b⟩
                rcases gsnf_substParam_cutFree_locallyClosed c b
                  ⟨locallyClosedMultiset_cons.mpr ⟨hlc_mc t' ht', hG'⟩,
                    locallyClosedMultiset_cons.mpr ⟨hlc_mc t ht, hD'⟩⟩ ⟨p₂c⟩ with ⟨p₂b⟩
                have hmem_cb (v : TFOTerm P ar) (hv : c ∉ paramsTerm v) :
                    substParamFormula c b (memAtom memPred hmem (.param c) v) =
                      memAtom memPred hmem (.param b) v := by
                  simp [substParamFormula_memAtom, substParamTerm, substParamTerm_not_mem hv]
                have p₁b' : TFODeriv (GSNFCF memPred hmem)
                    ⟨memAtom memPred hmem (.param b) t ::ₘ G',
                      memAtom memPred hmem (.param b) t' ::ₘ D'⟩ :=
                  nfCastSeq p₁b (by
                    simp only [substParamSequent_mk, substParamMultiset_cons,
                      substParamMultiset_not_mem hc2.1.1.1,
                      substParamMultiset_not_mem hc2.1.1.2,
                      hmem_cb t hc2.1.2, hmem_cb t' hc2.2, G', D'])
                have p₂b' : TFODeriv (GSNFCF memPred hmem)
                    ⟨memAtom memPred hmem (.param b) t' ::ₘ G',
                      memAtom memPred hmem (.param b) t ::ₘ D'⟩ :=
                  nfCastSeq p₂b (by
                    simp only [substParamSequent_mk, substParamMultiset_cons,
                      substParamMultiset_not_mem hc2.1.1.1,
                      substParamMultiset_not_mem hc2.1.1.2,
                      hmem_cb t hc2.1.2, hmem_cb t' hc2.2, G', D'])
                have q₁' : TFODeriv (GSNFCF memPred hmem)
                    ⟨G', memAtom memPred hmem (.param b) t ::ₘ
                      memAtom memPred hmem (.param b) t' ::ₘ D'⟩ :=
                  nfCastMix q₁ rfl (by simp only [D', Multiset.add_cons])
                have q₂' : TFODeriv (GSNFCF memPred hmem)
                    ⟨memAtom memPred hmem (.param b) t ::ₘ
                      memAtom memPred hmem (.param b) t' ::ₘ G', D'⟩ :=
                  nfCastMix q₂ (by simp only [G', Multiset.add_cons]) rfl
                let mu' := memAtom memPred hmem (.param b) t'
                have c₁' : TFODeriv (GSNFCF memPred hmem) ⟨G' + G', mu' ::ₘ (D' + D')⟩ :=
                  .contrR mu' (nfCastMix (gsnfCutMemAtomAdmissible ht q₁' p₁b')
                    (by ac_rfl) (by simp only [mu', Multiset.cons_add, Multiset.add_cons]))
                have c₂' : TFODeriv (GSNFCF memPred hmem) ⟨mu' ::ₘ (G' + G'), D' + D'⟩ :=
                  .contrL mu' (nfCastMix (gsnfCutMemAtomAdmissible ht p₂b' q₂')
                    (by simp only [mu', Multiset.cons_add, Multiset.add_cons]) (by ac_rfl))
                exact ⟨nfContractTwoCopies G' D'
                  (nfContractTwoCopies (G' + G') (D' + D')
                    (gsnfCutMemAtomAdmissible ht' c₁' c₂'))⟩
              | @nfTennantL1 _ _ _ htn _ _ _ _ _ _ _ _ _ _ _
              | @nfTennantL2 _ _ _ htn _ _ _ _ _ _ _ _ _ _ _ =>
                exact absurd htn Bool.false_ne_true
            · rw [nfEraseAll_cons_of_ne hχ]
              rcases nfFreshQuineEqRRename (hmem := hmem) hclosed φ Γ₂ Δ₂ _ _
                  ∅ hfresh d₁₁ d₁₂ with ⟨c, _, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
              have hsub₁₁_c := locallyClosedSequent_memAtom_swap (c := c)
                (allLocallyClosedDeriv_conclusion hd₁n_lc.2.1)
              have hsub₁₂_c := locallyClosedSequent_memAtom_swap (c := c)
                (allLocallyClosedDeriv_conclusion hd₁n_lc.2.2)
              rcases ihL d₁₁c hsub₁₁_c.1 hsub₁₁_c.2
                (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
              rcases ihL d₁₂c hsub₁₂_c.1 hsub₁₂_c.2
                (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
              simp only [memAtom_def memPred hmem] at ih₁ ih₂
              exact ⟨nfCastMix (.quineEqR rfl rfl c t t' ht ht' hc2
                (nfMixConsSucHead (nfCastMix ih₁ (Multiset.cons_add _ _ _) rfl))
                (nfMixConsSucHead (nfCastMix ih₂ (Multiset.cons_add _ _ _) rfl)))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | @nfAbsR _ _ hnf habs x t ht ψ hstrat _ Δ₀ d₁' =>
            cases hnf
            by_cases hχ : memAtom memPred hmem t (.tfo x ψ) = φ
            · subst hχ
              change d₁'.height + 1 + d₂n.height ≤ hgt at hhgt_n
              refine nfMixRightReduceLC (.nfAbsR rfl rfl x t ht hstrat d₁') d₂n hd₂n_lc hφΔ
                (fun d₂' hG₃ hD₃ hd₂' ↦ ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hG₃ hD₃ (.nfAbsR rfl rfl x t ht hstrat d₁') d₂' le_rfl) ?_
              intro hcl
              have hcl' : IsLeftPrincipalNF (spec := GSNFCF memPred hmem)
                  (TFOFormula.pred memPred fun i ↦ if i.val = 0 then t else .tfo x ψ) d₂n := by
                rw [← memAtom_def]; exact hcl
              cases hcl'.witness with
              | @nfAbsL _ _ hnf' _ x' t' _ ψ' _ Γ₂₀ _ _ hargs d₂' =>
                cases hnf'
                change d₁'.height + 1 + (d₂'.height + 1) ≤ hgt at hhgt_n
                have hmeq : memAtom memPred hmem t (.tfo x ψ) =
                    memAtom memPred hmem t' (.tfo x' ψ') := by
                  simpa [memAtom_def] using congrArg (TFOFormula.pred memPred) hargs
                obtain ⟨rfl, htfo_eq⟩ := memAtomInjCE hmeq
                obtain ⟨rfl, rfl⟩ := TFOTerm.tfo.inj htfo_eq
                simp only [← memAtom_def memPred hmem, nfEraseAll_cons_self]
                have hsub₁ := allLocallyClosedDeriv_conclusion hd₁n_lc.2
                have hsub₂ := allLocallyClosedDeriv_conclusion hd₂n_lc.2
                rcases ihL d₁' hsub₁.1 hsub₁.2 (Nat.lt_succ_self _) with ⟨p₁⟩
                rcases ih_hgt (d₁'.height + 1 + d₂'.height) (by omega)
                  hΓ hΔ hsub₂.1 hsub₂.2 (.nfAbsR rfl rfl x t ht hstrat d₁') d₂' le_rfl with ⟨p₂⟩
                simp only [← memAtom_def memPred hmem, nfEraseAll_cons_self] at p₁ p₂
                let G' := Γ + nfEraseAll (memAtom memPred hmem t (.tfo x ψ)) Γ₂₀
                let D' := nfEraseAll (memAtom memPred hmem t (.tfo x ψ)) Δ₀ + Δ₂
                by_cases heq : instBVarFormula x t ψ = memAtom memPred hmem t (.tfo x ψ)
                · rw [heq, nfEraseAll_cons_self] at p₁; exact ⟨p₁⟩
                · rw [nfEraseAll_cons_of_ne heq] at p₁ p₂
                  let inst := instBVarFormula x t ψ
                  have p₁' : TFODeriv (GSNFCF memPred hmem) ⟨G', inst ::ₘ D'⟩ :=
                    nfCastMix p₁ rfl (Multiset.cons_add _ _ _)
                  have p₂' : TFODeriv (GSNFCF memPred hmem) ⟨inst ::ₘ G', D'⟩ :=
                    nfCastMix p₂ (Multiset.add_cons _ _ _) rfl
                  have htφ : LocallyClosedTerm (.tfo x ψ) :=
                    locallyClosedTerm_tfo_of_memAtom_r (hmem := hmem)
                      (locallyClosedMultiset_cons.mp hΔ).1
                  exact ⟨nfContractTwoCopies G' D' (gsnfCutMemAtomAdmissible htφ
                    (.nfAbsR rfl rfl x t ht hstrat p₁')
                    (.nfAbsL rfl rfl x t ht hstrat p₂'))⟩
            · have hχ' : TFOFormula.pred memPred
                  (fun i ↦ if i.val = 0 then t else .tfo x ψ) ≠ φ := by
                simpa [memAtom_def] using hχ
              rw [nfEraseAll_cons_of_ne hχ']
              have hsub := allLocallyClosedDeriv_conclusion hd₁n_lc.2
              rcases ihL d₁' hsub.1 hsub.2 (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.nfAbsR rfl rfl x t ht hstrat (nfMixConsSucHead ih))
                (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
          | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
          | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
          | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
          | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
          | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
          | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
          | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
          | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
            change none = some _ at h; cases h
        · rw [nfEraseAll_of_notMem hφΓ₂]
          exact ⟨weakRMultiset (nfEraseAll φ Δ) (weakLMultiset Γ d₂n)⟩
      · rw [nfEraseAll_of_notMem hφΔ]
        exact ⟨TFODeriv.castAnt (add_comm _ _) (TFODeriv.castSuc (add_comm _ _)
          (weakRMultiset Δ₂ (weakLMultiset (nfEraseAll φ Γ₂) d₁n)))⟩

/-- Unconditional cut-free Gentzen mix elimination for `GSNF` on locally closed sequents. -/
theorem gsnf_mix_elim_lc {memPred : P} {hmem : ar memPred = 2}
    (φ : TFOFormula P ar) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (hΓ : LocallyClosedMultiset Γ) (hΔ : LocallyClosedMultiset Δ)
    (hΓ₂ : LocallyClosedMultiset Γ₂) (hΔ₂ : LocallyClosedMultiset Δ₂)
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨Γ₂, Δ₂⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ :=
  gsnf_mix_elim_lc_aux (degreeFormula φ) φ le_rfl (d₁.height + d₂.height)
    hΓ hΔ hΓ₂ hΔ₂ d₁ d₂ le_rfl

private theorem gsnf_cut_elim_allLC {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GSNF memPred hmem) s)
    (hd : AllLocallyClosedDeriv d) :
    CutFreeProves (GSNF memPred hmem) s := by
  classical
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => cases hs
  | @cut _ φ Γ Δ Γ' Δ' d₁ d₂ ih₁ ih₂ =>
    rcases hd.2 with ⟨hd₁, hd₂⟩
    have h₁ := allLocallyClosedDeriv_conclusion hd₁
    have h₂ := allLocallyClosedDeriv_conclusion hd₂
    change LocallyClosedSequent ⟨Γ, φ ::ₘ Δ⟩ at h₁
    change LocallyClosedSequent ⟨φ ::ₘ Γ', Δ'⟩ at h₂
    rcases ih₁ hd₁ with ⟨c₁⟩
    rcases ih₂ hd₂ with ⟨c₂⟩
    rcases gsnf_mix_elim_lc φ (Γ := Γ) (Δ := φ ::ₘ Δ) (Γ₂ := φ ::ₘ Γ') (Δ₂ := Δ')
      h₁.1 h₁.2 h₂.1 h₂.2 c₁ c₂ with ⟨dmix⟩
    rw [nfEraseAll_cons_self, nfEraseAll_cons_self] at dmix
    have hΓ := exists_add_of_le (add_le_add (le_refl Γ) (nfEraseAll_le φ Γ'))
    have hΔ := exists_add_of_le (add_le_add (nfEraseAll_le φ Δ) (le_refl Δ'))
    rw [Classical.choose_spec hΓ, Classical.choose_spec hΔ]
    exact ⟨nfCastMix (weakLMultiset (Classical.choose hΓ)
      (weakRMultiset (Classical.choose hΔ) dmix)) (by ac_rfl) (by ac_rfl)⟩
  | weakL φ _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih hd.2 with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih hd.2 with ⟨c⟩; exact ⟨.allL (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
  | allR _ x a hf _ ih =>
    rcases ih hd.2 with ⟨c⟩; exact ⟨.allR (spec := GSNFCF memPred hmem) rfl x a hf c⟩
  | exL _ x a hf _ ih =>
    rcases ih hd.2 with ⟨c⟩; exact ⟨.exL (spec := GSNFCF memPred hmem) rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih hd.2 with ⟨c⟩; exact ⟨.exR (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
  | quineEqR hnf _ a t t' ht ht' hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩
    exact ⟨.quineEqR (spec := GSNFCF memPred hmem) rfl rfl a t t' ht ht' hf c₁ c₂⟩
  | quineEqL hnf _ b t t' ht ht' _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2 with ⟨c₂⟩
    exact ⟨.quineEqL (spec := GSNFCF memPred hmem) rfl rfl b t t' ht ht' c₁ c₂⟩
  | nfAbsL hnf _ x t ht hs _ ih =>
    cases hnf; rcases ih hd.2 with ⟨c⟩
    exact ⟨.nfAbsL (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
  | nfAbsR hnf _ x t ht hs _ ih =>
    cases hnf; rcases ih hd.2 with ⟨c⟩
    exact ⟨.nfAbsR (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
  | threeLL hnf _ t t' ht ht' hp _ _ _ ih₁ ih₂ ih₃ =>
    cases hnf
    rcases ih₁ hd.2.1 with ⟨c₁⟩; rcases ih₂ hd.2.2.1 with ⟨c₂⟩; rcases ih₃ hd.2.2.2 with ⟨c₃⟩
    exact ⟨.threeLL (spec := GSNFCF memPred hmem) rfl rfl t t' ht ht' hp c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
  | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
  | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

/-- **Unconditional full cut elimination for `GSNF`** (`main.tex`, Section 4.1, line 1022):
every `GSNF` derivation of a locally closed sequent admits a cut-free `GSNF` derivation, with no
`CutFreeSubstParam` assumption. -/
theorem gsnf_cut_elim {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (hs : LocallyClosedSequent s)
    (h : Proves (GSNF memPred hmem) s) :
    CutFreeProves (GSNF memPred hmem) s := by
  rcases h with ⟨d⟩
  rcases gsnf_normalize_lc (hc := true) d hs with ⟨d', _, hlc⟩
  exact gsnf_cut_elim_allLC d' hlc

/-- Non-vacuity example instantiating `gsnf_cut_elim` on a concrete unstratified non-atomic
cut formula `a₀ ∈ a₀ ∨ ¬(a₀ ∈ a₀)` in `GSNF`. -/
example :
    let ar : Unit → ℕ := fun _ ↦ 2
    let r : TFOFormula Unit ar := .pred () fun _ ↦ .param 0
    let φ : TFOFormula Unit ar := .or r (.neg r)
    CutFreeProves (GSNF (ar := ar) () rfl) ⟨0, {φ}⟩ := by
  intro ar r φ
  have hlc : LocallyClosedSequent (⟨0, {φ}⟩ : Sequent Unit ar) := by
    refine ⟨locallyClosedMultiset_zero,
      locallyClosedMultiset_cons.mpr ⟨?_, locallyClosedMultiset_zero⟩⟩
    simp only [locallyClosedFormula_def, φ, r, freeBVarsFormula, freeBVarsTerm,
      Finset.union_self, Finset.eq_empty_iff_forall_notMem, mem_finUnion_iff, Finset.notMem_empty,
      exists_const, not_false_eq_true, implies_true]
  have d₁ : TFODeriv (GSNF (ar := ar) () rfl) ⟨0, {φ}⟩ :=
    .orR (TFODeriv.castSuc (Multiset.cons_swap _ _ _) (.negR (.ax r 0 0)))
  have d₂ : TFODeriv (GSNF (ar := ar) () rfl) ⟨{φ}, {φ}⟩ :=
    .ax φ 0 0
  exact gsnf_cut_elim hlc ⟨.cut (spec := GSNF (ar := ar) () rfl) rfl d₁ d₂⟩

end NFGSNFCutElim
end Papers.arxiv_2412_01414
