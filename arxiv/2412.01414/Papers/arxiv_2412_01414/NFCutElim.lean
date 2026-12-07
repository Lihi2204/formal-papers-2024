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

public import Papers.arxiv_2412_01414.NFCutStratified
import Papers.arxiv_2412_01414.STheory

/-!
# Exact Parameter-Substitution Characterization of NF Cut Elimination

Establishes the exact equivalence between full Gentzen cut elimination and cut-free closure under
parameter substitution (`CutFreeSubstParam`) for `GSNF`, `GTNF`, and `GTNF'` in Section 4
(`main.tex`, lines 1022, 1111, 1181) of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation
of the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `gsnf_mix_elim_of_substParam`, `gsnf_cut_elim_iff_cutFree_substParam`: `GSNF` admits full cut
  elimination if and only if cut-free `GSNF` is closed under `substParamSequent`.
- `gtnf_mix_elim_of_substParam`, `gtnf_cut_elim_iff_cutFree_substParam`: `GTNF` admits full cut
  elimination if and only if cut-free `GTNF` is closed under `substParamSequent`.
- `gtnfPrime_cut_elim_iff_cutFree_substParam`: `GTNF'` admits full cut elimination if and only if
  cut-free `GTNF'` is closed under `substParamSequent`.
- `gtnfPrime_stratOrAtom_cut_elim`: unconditional cut elimination in `GTNF'` for derivations
  whose cuts are stratified locally closed formulas, locally closed equalities, or predicate atoms.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFCutElimMain

variable {P : Type u} {ar : P → ℕ}

private theorem substParamSequent_mk (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamSequent b₁ b₂ ⟨Γ, Δ⟩ =
      ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩ := rfl

private theorem gsnf_mix_elim_aux {memPred : P} {hmem : ar memPred = 2}
    (hsubst : CutFreeSubstParam (GSNF memPred hmem)) :
    ∀ (w deg : ℕ) (φ : TFOFormula P ar),
      openTfoWeightFormula φ ≤ w → degreeFormula φ ≤ deg →
      ∀ (hgt : ℕ) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
        (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, Δ⟩)
        (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨Γ₂, Δ₂⟩),
        d₁.height + d₂.height ≤ hgt →
        CutFreeProves (GSNF memPred hmem)
          ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih_w =>
    intro deg
    induction deg using Nat.strong_induction_on with
    | ind deg ih_deg =>
      intro φ hw hdeg hgt
      induction hgt using Nat.strong_induction_on with
      | ind hgt ih_hgt =>
        intro Γ Δ Γ₂ Δ₂ d₁ d₂ hhgt
        have hclosed := permParamClosed_GSNFCF memPred hmem
        have ih_wd : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
            ∀ {G₁ D₁ G₂ D₂},
              TFODeriv (GSNFCF memPred hmem) ⟨G₁, D₁⟩ →
              TFODeriv (GSNFCF memPred hmem) ⟨G₂, D₂⟩ →
              CutFreeProves (GSNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩ :=
          fun ψ hψw hψd {_ _ _ _} d₁' d₂' ↦
            ih_deg (degreeFormula ψ) hψd ψ hψw le_rfl (d₁'.height + d₂'.height) d₁' d₂' le_rfl
        have ihL : ∀ {Γ₀ Δ₀} (d₁' : TFODeriv (GSNFCF memPred hmem) ⟨Γ₀, Δ₀⟩),
            d₁'.height < d₁.height →
            CutFreeProves (GSNF memPred hmem) ⟨Γ₀ + nfEraseAll φ Γ₂, nfEraseAll φ Δ₀ + Δ₂⟩ :=
          fun d₁' hd₁' ↦ ih_hgt _ (by omega) d₁' d₂ le_rfl
        by_cases hφΔ : φ ∈ Δ
        · by_cases hφΓ₂ : φ ∈ Γ₂
          · cases d₁ with
            | ax ψ Γ₀ Δ₀ =>
              by_cases hψ : ψ = φ
              · subst hψ; rw [nfEraseAll_cons_self]
                exact ⟨nfCastMix (weakLMultiset Γ₀ (weakRMultiset (nfEraseAll ψ Δ₀)
                  (nfContractToSingleLeft hφΓ₂ d₂))) (h₂ := rfl)⟩
              · refine ⟨nfAxOfMem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
                  (Multiset.mem_add.mpr (Or.inl ?_))⟩
                rw [nfEraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
            | extraAx hs => cases hs
            | cut hcut => cases hcut
            | weakL ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.weakL ψ ih) (h₂ := rfl)⟩
            | weakR ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              by_cases hψ : ψ = φ
              · subst hψ; rw [nfEraseAll_cons_self]; exact ⟨ih⟩
              · rw [nfEraseAll_cons_of_ne hψ]; exact ⟨nfCastMix (.weakR ψ ih) (h₁ := rfl)⟩
            | @contrL ψ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.contrL ψ (Γ := Γ₀ + nfEraseAll φ Γ₂) (nfCastMix ih (h₂ := rfl)))
                (h₂ := rfl)⟩
            | contrR ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              by_cases hψ : ψ = φ
              · subst hψ; simp only [nfEraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
              · simp only [nfEraseAll_cons_of_ne hψ] at ih ⊢
                exact ⟨nfCastMix (.contrR ψ (Δ := nfEraseAll φ _ + Δ₂)
                  (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
            | negL d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.negL (nfCastMix (nfMixConsSucHead ih) (h₁ := rfl))) (h₂ := rfl)⟩
            | @andL ψ₁ ψ₂ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.andL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | @orL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.orL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih₁ (h₂ := rfl)) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @impL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.impL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfMixConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @iffL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.iffL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfMixTwoConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @allL hclass x t ht hpure ψ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | exL hclass x a hfresh d₁' =>
              rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
                ⟨c, _, _, hfresh', _, hren⟩
              rcases hren d₁' with ⟨d₁c, hht⟩
              rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
              exact ⟨nfCastMix (.exL hclass x c hfresh' (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | @quineEqL _ _ hnf hq b t t' ht ht' Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
                (.quineEqL hnf hq b t t' ht ht' (nfMixTwoConsSucHead ih₁)
                  (TFODeriv.castAnt (by simp only [Multiset.cons_add]) ih₂))⟩
            | @nfAbsL _ _ hnf habs x t ht ψ hstrat Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
                (.nfAbsL hnf habs x t ht hstrat (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih))⟩
            | threeLL hnf h3 t t' ht ht' hpair d₁₁ d₁₂ d₁₃ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
                (Nat.le_max_right _ _))) with ⟨ih₂⟩
              rcases ihL d₁₃ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
                (Nat.le_max_right _ _))) with ⟨ih₃⟩
              exact ⟨.threeLL hnf h3 t t' ht ht' hpair (nfMixConsSucHead ih₁)
                (nfMixConsSucHead ih₂) (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₃)⟩
            | @negR χ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.neg χ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem) (.negR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.negR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | negL d₂' =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                    (.negR d₁') d₂' le_rfl with ⟨ih₂⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂
                  have hne : χ ≠ .neg χ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ < _ + 1; omega)
                  have ih₂' : TFODeriv (GSNFCF memPred hmem)
                      ⟨Γ + nfEraseAll (.neg χ) _, nfEraseAll (.neg χ) (χ ::ₘ Δ₀) + Δ₂⟩ :=
                    nfCastMix ih₂ rfl
                      (by rw [nfEraseAll_cons_of_ne hne, Multiset.cons_add, Multiset.add_cons])
                  exact nfClashNeg hw hdeg ih₁ ih₂' ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.negR (nfCastMix ih (h₂ := rfl))) (h₁ := rfl)⟩
            | @andR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
              by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem) (.andR d₁₁ d₁₂) d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.andR d₁₁ d₁₂) d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | andL d₂' =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                  rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                    (.andR d₁₁ d₁₂) d₂' le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  exact nfClashAnd hw hdeg ih₁ ih₂ ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                exact ⟨nfCastMix (.andR (nfMixConsSucHead ih₁) (nfMixConsSucHead ih₂))
                  (h₁ := rfl)⟩
            | @orR χ₁ χ₂ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem) (.orR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.orR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | orL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.orR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.orR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  exact nfClashOr hw hdeg ih₁ ih₂ ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.orR (nfMixTwoConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @impR χ₁ χ₂ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem) (.impR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.impR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | impL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.impR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.impR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  have hne₁ : χ₁ ≠ .imp χ₁ χ₂ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
                  have ih₂' : TFODeriv (GSNFCF memPred hmem)
                      ⟨Γ + nfEraseAll (.imp χ₁ χ₂) _,
                        nfEraseAll (.imp χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩ :=
                    nfCastMix ih₂ rfl
                      (by rw [nfEraseAll_cons_of_ne hne₁, Multiset.cons_add, Multiset.add_cons])
                  exact nfClashImp hw hdeg ih₁ ih₂' ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.impR (nfMixConsSucHead
                  (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @iffR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
              by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem) (.iffR d₁₁ d₁₂) d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.iffR d₁₁ d₁₂) d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | iffL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                  rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.iffR d₁₁ d₁₂) d₂₁ le_rfl with ⟨ih₃⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.iffR d₁₁ d₁₂) d₂₂ le_rfl with ⟨ih₄⟩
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
                  exact nfClashIff hw hdeg ih₁ ih₂ ih₃' ih₄ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                exact ⟨nfCastMix (.iffR (nfMixConsSucHead
                    (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₁))
                  (nfMixConsSucHead (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @allR hclass x a ψ _ Δ₀ hfresh d₁' =>
              by_cases hχ : TFOFormula.all x ψ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem)
                  (.allR hclass x a hfresh d₁') d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.allR hclass x a hfresh d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | @allL _ _ t _ hpure _ Γ₂₀ _ d₂' =>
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
                    rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨p₁⟩
                    rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                      (.allR hclass x a hfresh d₁') d₂' le_rfl with ⟨p₂⟩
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
                    have p₁c : TFODeriv (GSNFCF memPred hmem)
                        ⟨G', instBVarFormula x (.param c) ψ ::ₘ D'⟩ :=
                      nfCastMix p₁ rfl (Multiset.cons_add _ _ _)
                    rcases hsubst c b ⟨p₁c⟩ with ⟨p₁b⟩
                    have p₁b' : TFODeriv (GSNFCF memPred hmem)
                        ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩ :=
                      nfCastSeq p₁b (by
                        simp only [substParamSequent_mk, substParamMultiset_cons,
                          substParamMultiset_not_mem hc2.1.1, substParamMultiset_not_mem hc2.1.2,
                          substParamFormula_instBVar_fresh hc2.2, G', D'])
                    exact nfClashInst x b (ψ := ψ) hw
                      (by omega) p₁b' (nfCastMix p₂ (Multiset.add_cons _ _ _) rfl) ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
                  ⟨c, _, _, hfresh', hren, _⟩
                rcases hren d₁' with ⟨d₁c, hht⟩
                rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
                exact ⟨nfCastMix (.allR hclass x c hfresh' (nfMixConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @exR hclass x t ht hpure ψ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.ex x ψ = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem)
                  (.exR hclass x t ht hpure d₁') d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.exR hclass x t ht hpure d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | @exL _ _ a _ Γ₂₀ _ hfresh d₂' =>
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
                    rcases ihL d₁' (Nat.lt_succ_self _) with ⟨p₁⟩
                    rcases ih_hgt _ (Nat.lt_of_lt_of_le
                        (Nat.add_lt_add_left (Nat.lt_succ_of_le hht) _) hhgt)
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
                    have p₂c : TFODeriv (GSNFCF memPred hmem)
                        ⟨instBVarFormula x (.param c) ψ ::ₘ G', D'⟩ :=
                      nfCastMix p₂ (Multiset.add_cons _ _ _) rfl
                    rcases hsubst c b ⟨p₂c⟩ with ⟨p₂b⟩
                    have p₂b' : TFODeriv (GSNFCF memPred hmem)
                        ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩ :=
                      nfCastSeq p₂b (by
                        simp only [substParamSequent_mk, substParamMultiset_cons,
                          substParamMultiset_not_mem hc1.1.1, substParamMultiset_not_mem hc1.1.2,
                          substParamFormula_instBVar_fresh hc1.2, G', D'])
                    exact nfClashInst x b (ψ := ψ) hw
                      (by omega) (nfCastMix p₁ rfl (Multiset.cons_add _ _ _)) p₂b' ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.exR hclass x t ht hpure (nfMixConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @quineEqR _ _ hnf hq a t t' ht ht' _ Δ₀ hfresh d₁₁ d₁₂ =>
              cases hnf
              by_cases hχ : TFOFormula.eq t t' = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem)
                  (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂) d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                    (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂) d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | @quineEqL _ _ hnf' _ b _ _ _ _ Γ₂₀ _ d₂₁ d₂₂ =>
                  cases hnf'
                  simp only [nfEraseAll_cons_self]
                  rcases nfFreshQuineEqRRename hclosed (.eq t t') Γ₂₀ Δ₂ _ _ {b} hfresh d₁₁ d₁₂
                    with ⟨c, _, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
                  simp only [Finset.mem_union, not_or] at hc2
                  rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨p₁⟩
                  rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨p₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.quineEqR rfl rfl a t t' ht ht' hfresh d₁₁ d₁₂) d₂₁ le_rfl with ⟨q₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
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
                  have p₁c : TFODeriv (GSNFCF memPred hmem)
                      ⟨memAtom memPred hmem (.param c) t ::ₘ G',
                        memAtom memPred hmem (.param c) t' ::ₘ D'⟩ :=
                    nfCastMix p₁ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                  have p₂c : TFODeriv (GSNFCF memPred hmem)
                      ⟨memAtom memPred hmem (.param c) t' ::ₘ G',
                        memAtom memPred hmem (.param c) t ::ₘ D'⟩ :=
                    nfCastMix p₂ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                  rcases hsubst c b ⟨p₁c⟩ with ⟨p₁b⟩
                  rcases hsubst c b ⟨p₂c⟩ with ⟨p₂b⟩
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
                rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
                rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
                simp only [memAtom_def memPred hmem] at ih₁ ih₂
                exact ⟨nfCastMix (.quineEqR rfl rfl c t t' ht ht' hc2
                  (nfMixConsSucHead (nfCastMix ih₁ (Multiset.cons_add _ _ _) rfl))
                  (nfMixConsSucHead (nfCastMix ih₂ (Multiset.cons_add _ _ _) rfl)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @nfAbsR _ _ hnf habs x t ht ψ hstrat _ Δ₀ d₁' =>
              cases hnf
              by_cases hχ : memAtom memPred hmem t (.tfo x ψ) = φ
              · subst hχ
                refine nfMixRightReduce (gsnfCF_nfMixClosed memPred hmem)
                  (.nfAbsR rfl rfl x t ht hstrat d₁') d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                    (.nfAbsR rfl rfl x t ht hstrat d₁') d₂' le_rfl) ?_
                intro hcl
                have hcl' : IsLeftPrincipalNF
                    (TFOFormula.pred memPred fun i ↦ if i.val = 0 then t else .tfo x ψ) d₂ := by
                  simpa [memAtom_def] using hcl
                cases hcl'.witness with
                | @nfAbsL _ _ hnf' _ x' t' _ ψ' _ Γ₂₀ _ _ hargs d₂' =>
                  cases hnf'
                  have hmeq : memAtom memPred hmem t (.tfo x ψ) =
                      memAtom memPred hmem t' (.tfo x' ψ') := by
                    simpa [memAtom_def] using congrArg (TFOFormula.pred memPred) hargs
                  obtain ⟨rfl, htfo_eq⟩ := memAtomInjCE hmeq
                  obtain ⟨rfl, rfl⟩ := TFOTerm.tfo.inj htfo_eq
                  simp only [← memAtom_def memPred hmem, nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨p₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                    (.nfAbsR rfl rfl x t ht hstrat d₁') d₂' le_rfl with ⟨p₂⟩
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
                    by_cases hlc : LocallyClosedTerm (.tfo x ψ)
                    · exact ⟨nfContractTwoCopies G' D' (gsnfCutMemAtomAdmissible hlc
                        (.nfAbsR rfl rfl x t ht hstrat p₁')
                        (.nfAbsL rfl rfl x t ht hstrat p₂'))⟩
                    · have hlt : openTfoWeightFormula inst < w :=
                        lt_of_lt_of_le (openTfoWeightFormula_memAtom_tfo_lt ht hlc) hw
                      rcases ih_w (openTfoWeightFormula inst) hlt (degreeFormula inst) inst le_rfl
                        le_rfl (p₁'.height + p₂'.height) p₁' p₂' le_rfl with ⟨dcut⟩
                      rw [nfEraseAll_cons_self, nfEraseAll_cons_self] at dcut
                      have h1 := exists_add_of_le (add_le_add (le_refl G') (nfEraseAll_le inst G'))
                      have h2 := exists_add_of_le (add_le_add (nfEraseAll_le inst D') (le_refl D'))
                      have dc : TFODeriv (GSNFCF memPred hmem) ⟨G' + G', D' + D'⟩ := by
                        rw [Classical.choose_spec h1, Classical.choose_spec h2]
                        exact nfCastMix (weakLMultiset (Classical.choose h1)
                          (weakRMultiset (Classical.choose h2) dcut)) (by ac_rfl) (by ac_rfl)
                      exact ⟨nfContractTwoCopies G' D' dc⟩
              · have hχ' : TFOFormula.pred memPred
                    (fun i ↦ if i.val = 0 then t else .tfo x ψ) ≠ φ := by
                  simpa [memAtom_def] using hχ
                rw [nfEraseAll_cons_of_ne hχ']
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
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
            exact ⟨weakRMultiset (nfEraseAll φ Δ) (weakLMultiset Γ d₂)⟩
        · rw [nfEraseAll_of_notMem hφΔ]
          exact ⟨TFODeriv.castAnt (add_comm _ _) (TFODeriv.castSuc (add_comm _ _)
            (weakRMultiset Δ₂ (weakLMultiset (nfEraseAll φ Γ₂) d₁)))⟩

/-- Cut-free Gentzen mix elimination for `GSNF` assuming cut-free parameter substitution
(`CutFreeSubstParam`). -/
theorem gsnf_mix_elim_of_substParam {memPred : P} {hmem : ar memPred = 2}
    (hsubst : CutFreeSubstParam (GSNF memPred hmem))
    (φ : TFOFormula P ar) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨Γ₂, Δ₂⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ :=
  gsnf_mix_elim_aux hsubst (openTfoWeightFormula φ) (degreeFormula φ) φ le_rfl le_rfl
    (d₁.height + d₂.height) d₁ d₂ le_rfl

/-- **Exact equivalence characterization of full cut elimination for `GSNF`**: `GSNF` admits full
cut elimination if and only if cut-free `GSNF` is closed under parameter substitution
(`CutFreeSubstParam`). -/
theorem gsnf_cut_elim_iff_cutFree_substParam (memPred : P) (hmem : ar memPred = 2) :
    CutFreeSubstParam (GSNF memPred hmem) ↔
      (∀ s, Proves (GSNF memPred hmem) s → CutFreeProves (GSNF memPred hmem) s) := by
  classical
  constructor
  · intro hsubst s ⟨d⟩
    induction d with
    | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
    | extraAx hs => cases hs
    | @cut _ φ Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      rcases gsnf_mix_elim_of_substParam hsubst φ c₁ c₂ with ⟨dmix⟩
      rw [nfEraseAll_cons_self, nfEraseAll_cons_self] at dmix
      have hΓ := exists_add_of_le (add_le_add (le_refl Γ) (nfEraseAll_le φ Γ'))
      have hΔ := exists_add_of_le (add_le_add (nfEraseAll_le φ Δ) (le_refl Δ'))
      rw [Classical.choose_spec hΓ, Classical.choose_spec hΔ]
      exact ⟨nfCastMix (weakLMultiset (Classical.choose hΓ)
        (weakRMultiset (Classical.choose hΔ) dmix)) (by ac_rfl) (by ac_rfl)⟩
    | weakL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakL φ c⟩
    | weakR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakR φ c⟩
    | contrL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrL φ c⟩
    | contrR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrR φ c⟩
    | negL _ ih => rcases ih with ⟨c⟩; exact ⟨.negL c⟩
    | negR _ ih => rcases ih with ⟨c⟩; exact ⟨.negR c⟩
    | andL _ ih => rcases ih with ⟨c⟩; exact ⟨.andL c⟩
    | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.andR c₁ c₂⟩
    | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.orL c₁ c₂⟩
    | orR _ ih => rcases ih with ⟨c⟩; exact ⟨.orR c⟩
    | impL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.impL c₁ c₂⟩
    | impR _ ih => rcases ih with ⟨c⟩; exact ⟨.impR c⟩
    | iffL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.iffL c₁ c₂⟩
    | iffR _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.iffR c₁ c₂⟩
    | allL _ x t ht hp _ ih =>
      rcases ih with ⟨c⟩; exact ⟨.allL (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
    | allR _ x a hf _ ih =>
      rcases ih with ⟨c⟩; exact ⟨.allR (spec := GSNFCF memPred hmem) rfl x a hf c⟩
    | exL _ x a hf _ ih =>
      rcases ih with ⟨c⟩; exact ⟨.exL (spec := GSNFCF memPred hmem) rfl x a hf c⟩
    | exR _ x t ht hp _ ih =>
      rcases ih with ⟨c⟩; exact ⟨.exR (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
    | quineEqR hnf _ a t t' ht ht' hf _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.quineEqR (spec := GSNFCF memPred hmem) rfl rfl a t t' ht ht' hf c₁ c₂⟩
    | quineEqL hnf _ b t t' ht ht' _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.quineEqL (spec := GSNFCF memPred hmem) rfl rfl b t t' ht ht' c₁ c₂⟩
    | nfAbsL hnf _ x t ht hs _ ih =>
      cases hnf; rcases ih with ⟨c⟩
      exact ⟨.nfAbsL (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
    | nfAbsR hnf _ x t ht hs _ ih =>
      cases hnf; rcases ih with ⟨c⟩
      exact ⟨.nfAbsR (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
    | threeLL hnf _ t t' ht ht' hp _ _ _ ih₁ ih₂ ih₃ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; rcases ih₃ with ⟨c₃⟩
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
  · intro hce b₁ b₂ s hs
    exact hce _ (gsnf_substParam_proves (cutFreeToProves hs) b₁ b₂)

private theorem gtnf_mix_elim_aux {memPred : P} {hmem : ar memPred = 2}
    (hsubst : CutFreeSubstParam (GTNF memPred hmem)) :
    ∀ (w deg : ℕ) (φ : TFOFormula P ar),
      openTfoWeightFormula φ ≤ w → degreeFormula φ ≤ deg →
      ∀ (hgt : ℕ) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
        (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, Δ⟩)
        (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ₂, Δ₂⟩),
        d₁.height + d₂.height ≤ hgt →
        CutFreeProves (GTNF memPred hmem)
          ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih_w =>
    intro deg
    induction deg using Nat.strong_induction_on with
    | ind deg ih_deg =>
      intro φ hw hdeg hgt
      induction hgt using Nat.strong_induction_on with
      | ind hgt ih_hgt =>
        intro Γ Δ Γ₂ Δ₂ d₁ d₂ hhgt
        have hclosed := permParamClosed_GTNFCF memPred hmem
        have ih_wd : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
            ∀ {G₁ D₁ G₂ D₂},
              TFODeriv (GTNF memPred hmem).withoutCut ⟨G₁, D₁⟩ →
              TFODeriv (GTNF memPred hmem).withoutCut ⟨G₂, D₂⟩ →
              CutFreeProves (GTNF memPred hmem) ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩ :=
          fun ψ hψw hψd {_ _ _ _} d₁' d₂' ↦
            ih_deg (degreeFormula ψ) hψd ψ hψw le_rfl (d₁'.height + d₂'.height) d₁' d₂' le_rfl
        have ihL : ∀ {Γ₀ Δ₀} (d₁' : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ₀, Δ₀⟩),
            d₁'.height < d₁.height →
            CutFreeProves (GTNF memPred hmem) ⟨Γ₀ + nfEraseAll φ Γ₂, nfEraseAll φ Δ₀ + Δ₂⟩ :=
          fun d₁' hd₁' ↦ ih_hgt _ (by omega) d₁' d₂ le_rfl
        by_cases hφΔ : φ ∈ Δ
        · by_cases hφΓ₂ : φ ∈ Γ₂
          · cases d₁ with
            | ax ψ Γ₀ Δ₀ =>
              by_cases hψ : ψ = φ
              · subst hψ; rw [nfEraseAll_cons_self]
                exact ⟨nfCastMix (weakLMultiset Γ₀ (weakRMultiset (nfEraseAll ψ Δ₀)
                  (nfContractToSingleLeft hφΓ₂ d₂))) (h₂ := rfl)⟩
              · refine ⟨nfAxOfMem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
                  (Multiset.mem_add.mpr (Or.inl ?_))⟩
                rw [nfEraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
            | extraAx hs => cases hs
            | cut hcut => cases hcut
            | weakL ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.weakL ψ ih) (h₂ := rfl)⟩
            | weakR ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              by_cases hψ : ψ = φ
              · subst hψ; rw [nfEraseAll_cons_self]; exact ⟨ih⟩
              · rw [nfEraseAll_cons_of_ne hψ]; exact ⟨nfCastMix (.weakR ψ ih) (h₁ := rfl)⟩
            | @contrL ψ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.contrL ψ (Γ := Γ₀ + nfEraseAll φ Γ₂) (nfCastMix ih (h₂ := rfl)))
                (h₂ := rfl)⟩
            | contrR ψ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              by_cases hψ : ψ = φ
              · subst hψ; simp only [nfEraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
              · simp only [nfEraseAll_cons_of_ne hψ] at ih ⊢
                exact ⟨nfCastMix (.contrR ψ (Δ := nfEraseAll φ _ + Δ₂)
                  (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
            | negL d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.negL (nfCastMix (nfMixConsSucHead ih) (h₁ := rfl))) (h₂ := rfl)⟩
            | @andL ψ₁ ψ₂ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.andL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | @orL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.orL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih₁ (h₂ := rfl)) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @impL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.impL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfMixConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @iffL ψ₁ ψ₂ Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨nfCastMix (.iffL (φ := ψ₁) (ψ := ψ₂) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfMixTwoConsSucHead ih₁) (nfCastMix ih₂ (h₂ := rfl))) (h₂ := rfl)⟩
            | @allL hclass x t ht hpure ψ Γ₀ _ d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨nfCastMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ₀ + nfEraseAll φ Γ₂)
                (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | exL hclass x a hfresh d₁' =>
              rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
                ⟨c, _, _, hfresh', _, hren⟩
              rcases hren d₁' with ⟨d₁c, hht⟩
              rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
              exact ⟨nfCastMix (.exL hclass x c hfresh' (nfCastMix ih (h₂ := rfl))) (h₂ := rfl)⟩
            | ref href t ht d₁' =>
              rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
              exact ⟨.ref href t ht (nfCastMix ih (by simp only [Multiset.cons_add]) rfl)⟩
            | @nfTennantL1 _ _ hnf htn x b t ht ψ htφ hstrat Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
                (.nfTennantL1 hnf htn x b t ht htφ hstrat (nfMixConsSucHead ih₁)
                  (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂))⟩
            | @nfTennantL2 _ _ hnf htn x b t ht ψ htφ hstrat Γ₀ _ d₁₁ d₁₂ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
              exact ⟨TFODeriv.castAnt (Multiset.cons_add _ _ _).symm
                (.nfTennantL2 hnf htn x b t ht htφ hstrat (nfMixConsSucHead ih₁)
                  (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂))⟩
            | @twoLLPrime memPred' hmem' hnf h2 x t t' ht ht' args _ Δ₀ d₁₁ d₁₂ =>
              by_cases hχ : instBVarFormula x t' (.pred memPred' args) = φ
              · have d_orig : TFODeriv (GTNF memPred hmem).withoutCut
                    ⟨Γ, (.pred memPred' fun i ↦ instBVarTerm x t' (args i)) ::ₘ Δ₀⟩ :=
                  nfCastSeq (.twoLLPrime hnf h2 x t t' ht ht' args d₁₁ d₁₂)
                    (by simp only [instBVarFormula])
                have res := gtnfCutPredMix memPred' (fun i ↦ instBVarTerm x t' (args i))
                  d_orig d₂.height d₂ le_rfl
                have hφ_eq : TFOFormula.pred memPred' (fun i ↦ instBVarTerm x t' (args i)) = φ := by
                  simpa only [instBVarFormula] using hχ
                rw [hχ, nfEraseAll_cons_self]
                simpa only [hφ_eq] using res
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                exact ⟨nfCastMix (.twoLLPrime hnf h2 x t t' ht ht' args
                  (nfMixConsSucHead ih₁) (nfMixConsSucHead ih₂))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | threeLLPrime h3 t t' t'' ht ht' ht'' d₁₁ d₁₂ d₁₃ =>
              rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
              rcases ihL d₁₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
                (Nat.le_max_right _ _))) with ⟨ih₂⟩
              rcases ihL d₁₃ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
                (Nat.le_max_right _ _))) with ⟨ih₃⟩
              exact ⟨.threeLLPrime h3 t t' t'' ht ht' ht'' (nfMixConsSucHead ih₁)
                (nfMixConsSucHead ih₂) (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₃)⟩
            | @negR χ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.neg χ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) (.negR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.negR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | negL d₂' =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                    (.negR d₁') d₂' le_rfl with ⟨ih₂⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂
                  have hne : χ ≠ .neg χ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ < _ + 1; omega)
                  have ih₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨Γ + nfEraseAll (.neg χ) _, nfEraseAll (.neg χ) (χ ::ₘ Δ₀) + Δ₂⟩ :=
                    nfCastMix ih₂ rfl
                      (by rw [nfEraseAll_cons_of_ne hne, Multiset.cons_add, Multiset.add_cons])
                  exact nfClashNeg hw hdeg ih₁ ih₂' ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.negR (nfCastMix ih (h₂ := rfl))) (h₁ := rfl)⟩
            | @andR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
              by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) (.andR d₁₁ d₁₂) d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.andR d₁₁ d₁₂) d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | andL d₂' =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                  rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                    (.andR d₁₁ d₁₂) d₂' le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  exact nfClashAnd hw hdeg ih₁ ih₂ ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                exact ⟨nfCastMix (.andR (nfMixConsSucHead ih₁) (nfMixConsSucHead ih₂))
                  (h₁ := rfl)⟩
            | @orR χ₁ χ₂ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) (.orR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.orR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | orL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.orR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.orR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  exact nfClashOr hw hdeg ih₁ ih₂ ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.orR (nfMixTwoConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @impR χ₁ χ₂ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) (.impR d₁') d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.impR d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | impL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.impR d₁') d₂₁ le_rfl with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.impR d₁') d₂₂ le_rfl with ⟨ih₃⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃
                  have hne₁ : χ₁ ≠ .imp χ₁ χ₂ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
                  have ih₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨Γ + nfEraseAll (.imp χ₁ χ₂) _,
                        nfEraseAll (.imp χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩ :=
                    nfCastMix ih₂ rfl
                      (by rw [nfEraseAll_cons_of_ne hne₁, Multiset.cons_add, Multiset.add_cons])
                  exact nfClashImp hw hdeg ih₁ ih₂' ih₃ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.impR (nfMixConsSucHead
                  (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @iffR χ₁ χ₂ _ Δ₀ d₁₁ d₁₂ =>
              by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) (.iffR d₁₁ d₁₂) d₂
                  hφΔ (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.iffR d₁₁ d₁₂) d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | iffL d₂₁ d₂₂ =>
                  simp only [nfEraseAll_cons_self]
                  rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                  rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.iffR d₁₁ d₁₂) d₂₁ le_rfl with ⟨ih₃⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.iffR d₁₁ d₁₂) d₂₂ le_rfl with ⟨ih₄⟩
                  simp only [nfEraseAll_cons_self] at ih₁ ih₂ ih₃ ih₄
                  have hne₁ : χ₁ ≠ .iff χ₁ χ₂ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
                  have hne₂ : χ₂ ≠ .iff χ₁ χ₂ :=
                    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
                  have ih₃' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨Γ + nfEraseAll (.iff χ₁ χ₂) _,
                        nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩ :=
                    nfCastMix ih₃ rfl
                      (by rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂,
                            Multiset.cons_add, Multiset.cons_add,
                            Multiset.add_cons, Multiset.add_cons])
                  exact nfClashIff hw hdeg ih₁ ih₂ ih₃' ih₄ ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
                rcases ihL d₁₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
                exact ⟨nfCastMix (.iffR (nfMixConsSucHead
                    (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₁))
                  (nfMixConsSucHead (TFODeriv.castAnt (Multiset.cons_add _ _ _) ih₂)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @allR hclass x a ψ _ Δ₀ hfresh d₁' =>
              by_cases hχ : TFOFormula.all x ψ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem)
                  (.allR hclass x a hfresh d₁') d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.allR hclass x a hfresh d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | @allL _ _ t _ hpure _ Γ₂₀ _ d₂' =>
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
                    rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨p₁⟩
                    rcases ih_hgt _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhgt)
                      (.allR hclass x a hfresh d₁') d₂' le_rfl with ⟨p₂⟩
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
                    have p₁c : TFODeriv (GTNF memPred hmem).withoutCut
                        ⟨G', instBVarFormula x (.param c) ψ ::ₘ D'⟩ :=
                      nfCastMix p₁ rfl (Multiset.cons_add _ _ _)
                    rcases hsubst c b ⟨p₁c⟩ with ⟨p₁b⟩
                    have p₁b' : TFODeriv (GTNF memPred hmem).withoutCut
                        ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩ :=
                      nfCastSeq p₁b (by
                        simp only [substParamSequent_mk, substParamMultiset_cons,
                          substParamMultiset_not_mem hc2.1.1, substParamMultiset_not_mem hc2.1.2,
                          substParamFormula_instBVar_fresh hc2.2, G', D'])
                    exact nfClashInst x b (ψ := ψ) hw
                      (by omega) p₁b' (nfCastMix p₂ (Multiset.add_cons _ _ _) rfl) ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases nfFreshQuantRenameWith hclosed φ Γ₂ Δ₂ _ _ ∅ hfresh with
                  ⟨c, _, _, hfresh', hren, _⟩
                rcases hren d₁' with ⟨d₁c, hht⟩
                rcases ihL d₁c (Nat.lt_succ_of_le hht) with ⟨ih⟩
                exact ⟨nfCastMix (.allR hclass x c hfresh' (nfMixConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @exR hclass x t ht hpure ψ _ Δ₀ d₁' =>
              by_cases hχ : TFOFormula.ex x ψ = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem)
                  (.exR hclass x t ht hpure d₁') d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega) (.exR hclass x t ht hpure d₁') d₂' le_rfl) ?_
                intro hcl
                cases hcl.witness with
                | @exL _ _ a _ Γ₂₀ _ hfresh d₂' =>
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
                    rcases ihL d₁' (Nat.lt_succ_self _) with ⟨p₁⟩
                    rcases ih_hgt _ (Nat.lt_of_lt_of_le
                        (Nat.add_lt_add_left (Nat.lt_succ_of_le hht) _) hhgt)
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
                    have p₂c : TFODeriv (GTNF memPred hmem).withoutCut
                        ⟨instBVarFormula x (.param c) ψ ::ₘ G', D'⟩ :=
                      nfCastMix p₂ (Multiset.add_cons _ _ _) rfl
                    rcases hsubst c b ⟨p₂c⟩ with ⟨p₂b⟩
                    have p₂b' : TFODeriv (GTNF memPred hmem).withoutCut
                        ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩ :=
                      nfCastSeq p₂b (by
                        simp only [substParamSequent_mk, substParamMultiset_cons,
                          substParamMultiset_not_mem hc1.1.1, substParamMultiset_not_mem hc1.1.2,
                          substParamFormula_instBVar_fresh hc1.2, G', D'])
                    exact nfClashInst x b (ψ := ψ) hw
                      (by omega) (nfCastMix p₁ rfl (Multiset.cons_add _ _ _)) p₂b' ih_wd
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases ihL d₁' (Nat.lt_succ_self _) with ⟨ih⟩
                exact ⟨nfCastMix (.exR hclass x t ht hpure (nfMixConsSucHead ih))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | @nfTennantR _ _ hnf htn x a t ht ψ htφ hstrat _ Δ₀ hfresh d₁₁ d₁₂ =>
              cases hnf
              by_cases hχ : TFOFormula.eq t (.tfo x ψ) = φ
              · subst hχ
                refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem)
                  (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂ hφΔ
                  (fun d₂' hd₂' ↦ ih_hgt _ (by omega)
                    (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂' le_rfl) ?_
                have hmem_ne (b : ℕ) :
                    memAtom memPred hmem (.param b) t ≠ .eq t (.tfo x ψ) := by
                  simp [memAtom_def]
                intro hcl
                cases hcl.witness with
                | @nfTennantL1 _ _ hnf' _ _ b _ _ _ _ _ Γ₂₀ _ d₂₁ d₂₂ =>
                  cases hnf'
                  simp only [nfEraseAll_cons_self]
                  rcases nfFreshTennantRRename hclosed (.eq t (.tfo x ψ)) Γ₂₀ Δ₂ _ _
                      hfresh d₁₁ d₁₂ with ⟨c, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
                  rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨p₁⟩
                  rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨p₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂₁ le_rfl with ⟨q₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂₂ le_rfl with ⟨q₂⟩
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hmem_ne c)] at p₁
                  simp only [nfEraseAll_cons_self] at p₂ q₁
                  rw [← memAtom_def memPred hmem] at q₂
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hmem_ne b)] at q₂
                  let G' := Γ + nfEraseAll (.eq t (.tfo x ψ)) Γ₂₀
                  let D' := nfEraseAll (.eq t (.tfo x ψ)) Δ₀ + Δ₂
                  have p₁' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨instBVarFormula x (.param c) ψ ::ₘ G',
                        memAtom memPred hmem (.param c) t ::ₘ D'⟩ :=
                    nfCastMix p₁ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                  have p₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨memAtom memPred hmem (.param c) t ::ₘ G',
                        instBVarFormula x (.param c) ψ ::ₘ D'⟩ :=
                    nfMixConsSucHead (nfCastMix p₂ (Multiset.cons_add _ _ _) rfl)
                  have pR : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨G', .eq t (.tfo x ψ) ::ₘ D'⟩ :=
                    .nfTennantR rfl rfl x c t ht htφ hstrat hc2 p₁' p₂'
                  have q₁' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩ :=
                    nfCastMix q₁ rfl (Multiset.add_cons _ _ _)
                  have q₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨memAtom memPred hmem (.param b) t ::ₘ G', D'⟩ :=
                    nfCastMix q₂ (Multiset.add_cons _ _ _) rfl
                  have qL : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨.eq t (.tfo x ψ) ::ₘ G', D'⟩ :=
                    .nfTennantL1 rfl rfl x b t ht htφ hstrat q₁' q₂'
                  exact ⟨nfContractTwoCopies G' D' (gtnfCutEqAdmissible ht htφ pR qL)⟩
                | @nfTennantL2 _ _ hnf' _ _ b _ _ _ _ _ Γ₂₀ _ d₂₁ d₂₂ =>
                  cases hnf'
                  simp only [nfEraseAll_cons_self]
                  rcases nfFreshTennantRRename hclosed (.eq t (.tfo x ψ)) Γ₂₀ Δ₂ _ _
                      hfresh d₁₁ d₁₂ with ⟨c, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
                  rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨p₁⟩
                  rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨p₂⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_left _ _)) _) hhgt)
                    (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂₁ le_rfl with ⟨q₁⟩
                  rcases ih_hgt _ (Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_max_right _ _)) _) hhgt)
                    (.nfTennantR rfl rfl x a t ht htφ hstrat hfresh d₁₁ d₁₂) d₂₂ le_rfl with ⟨q₂⟩
                  simp only [nfEraseAll_cons_self, nfEraseAll_cons_of_ne (hmem_ne c)] at p₁
                  simp only [nfEraseAll_cons_self] at p₂ q₁ q₂
                  rw [← memAtom_def memPred hmem] at q₁
                  let G' := Γ + nfEraseAll (.eq t (.tfo x ψ)) Γ₂₀
                  let D' := nfEraseAll (.eq t (.tfo x ψ)) Δ₀ + Δ₂
                  have p₁' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨instBVarFormula x (.param c) ψ ::ₘ G',
                        memAtom memPred hmem (.param c) t ::ₘ D'⟩ :=
                    nfCastMix p₁ (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
                  have p₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨memAtom memPred hmem (.param c) t ::ₘ G',
                        instBVarFormula x (.param c) ψ ::ₘ D'⟩ :=
                    nfMixConsSucHead (nfCastMix p₂ (Multiset.cons_add _ _ _) rfl)
                  have pR : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨G', .eq t (.tfo x ψ) ::ₘ D'⟩ :=
                    .nfTennantR rfl rfl x c t ht htφ hstrat hc2 p₁' p₂'
                  have q₁' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨G', memAtom memPred hmem (.param b) t ::ₘ D'⟩ :=
                    nfCastMix q₁ rfl (Multiset.add_cons _ _ _)
                  have q₂' : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩ :=
                    nfCastMix (nfMixConsAntTail q₂) (Multiset.add_cons _ _ _) rfl
                  have qL : TFODeriv (GTNF memPred hmem).withoutCut
                      ⟨.eq t (.tfo x ψ) ::ₘ G', D'⟩ :=
                    .nfTennantL2 rfl rfl x b t ht htφ hstrat q₁' q₂'
                  exact ⟨nfContractTwoCopies G' D' (gtnfCutEqAdmissible ht htφ pR qL)⟩
                | @quineEqL _ _ _ hq _ _ _ _ _ _ _ _ _ => exact absurd hq Bool.false_ne_true
              · rw [nfEraseAll_cons_of_ne hχ]
                rcases nfFreshTennantRRename (hmem := hmem) hclosed φ Γ₂ Δ₂ _ _
                    hfresh d₁₁ d₁₂ with ⟨c, _, hc2, d₁₁c, d₁₂c, h₁, h₂⟩
                rcases ihL d₁₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
                rcases ihL d₁₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
                simp only [memAtom_def memPred hmem] at ih₁ ih₂
                exact ⟨nfCastMix (.nfTennantR rfl rfl x c t ht htφ hstrat hc2
                  (nfMixConsSucHead (nfCastMix ih₁ (Multiset.cons_add _ _ _) rfl))
                  (nfMixConsSucHead (nfCastMix ih₂ (Multiset.cons_add _ _ _) rfl)))
                  (h₁ := rfl) (h₂ := (Multiset.cons_add _ _ _).symm)⟩
            | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
            | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
            | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
            | twoLLDoublePrime _ h | trRule h | eRule h
            | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
            | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
            | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
            | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
              change none = some _ at h; cases h
          · rw [nfEraseAll_of_notMem hφΓ₂]
            exact ⟨weakRMultiset (nfEraseAll φ Δ) (weakLMultiset Γ d₂)⟩
        · rw [nfEraseAll_of_notMem hφΔ]
          exact ⟨TFODeriv.castAnt (add_comm _ _) (TFODeriv.castSuc (add_comm _ _)
            (weakRMultiset Δ₂ (weakLMultiset (nfEraseAll φ Γ₂) d₁)))⟩

/-- Cut-free Gentzen mix elimination for `GTNF` assuming cut-free parameter substitution
(`CutFreeSubstParam`). -/
theorem gtnf_mix_elim_of_substParam {memPred : P} {hmem : ar memPred = 2}
    (hsubst : CutFreeSubstParam (GTNF memPred hmem))
    (φ : TFOFormula P ar) {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ₂, Δ₂⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ :=
  gtnf_mix_elim_aux hsubst (openTfoWeightFormula φ) (degreeFormula φ) φ le_rfl le_rfl
    (d₁.height + d₂.height) d₁ d₂ le_rfl

/-- **Exact equivalence characterization of full cut elimination for `GTNF`**: `GTNF` admits full
cut elimination if and only if cut-free `GTNF` is closed under parameter substitution
(`CutFreeSubstParam`). -/
theorem gtnf_cut_elim_iff_cutFree_substParam (memPred : P) (hmem : ar memPred = 2) :
    CutFreeSubstParam (GTNF memPred hmem) ↔
      (∀ s, Proves (GTNF memPred hmem) s → CutFreeProves (GTNF memPred hmem) s) := by
  classical
  constructor
  · intro hsubst s ⟨d⟩
    induction d with
    | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
    | extraAx hs => cases hs
    | @cut _ φ Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      rcases gtnf_mix_elim_of_substParam hsubst φ c₁ c₂ with ⟨dmix⟩
      rw [nfEraseAll_cons_self, nfEraseAll_cons_self] at dmix
      have hΓ := exists_add_of_le (add_le_add (le_refl Γ) (nfEraseAll_le φ Γ'))
      have hΔ := exists_add_of_le (add_le_add (nfEraseAll_le φ Δ) (le_refl Δ'))
      rw [Classical.choose_spec hΓ, Classical.choose_spec hΔ]
      exact ⟨nfCastMix (weakLMultiset (Classical.choose hΓ)
        (weakRMultiset (Classical.choose hΔ) dmix)) (by ac_rfl) (by ac_rfl)⟩
    | weakL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakL φ c⟩
    | weakR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakR φ c⟩
    | contrL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrL φ c⟩
    | contrR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrR φ c⟩
    | negL _ ih => rcases ih with ⟨c⟩; exact ⟨.negL c⟩
    | negR _ ih => rcases ih with ⟨c⟩; exact ⟨.negR c⟩
    | andL _ ih => rcases ih with ⟨c⟩; exact ⟨.andL c⟩
    | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.andR c₁ c₂⟩
    | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.orL c₁ c₂⟩
    | orR _ ih => rcases ih with ⟨c⟩; exact ⟨.orR c⟩
    | impL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.impL c₁ c₂⟩
    | impR _ ih => rcases ih with ⟨c⟩; exact ⟨.impR c⟩
    | iffL _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.iffL c₁ c₂⟩
    | iffR _ _ ih₁ ih₂ => rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; exact ⟨.iffR c₁ c₂⟩
    | allL _ x t ht hp _ ih =>
      rcases ih with ⟨c⟩
      exact ⟨.allL (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
    | allR _ x a hf _ ih =>
      rcases ih with ⟨c⟩
      exact ⟨.allR (spec := (GTNF memPred hmem).withoutCut) rfl x a hf c⟩
    | exL _ x a hf _ ih =>
      rcases ih with ⟨c⟩
      exact ⟨.exL (spec := (GTNF memPred hmem).withoutCut) rfl x a hf c⟩
    | exR _ x t ht hp _ ih =>
      rcases ih with ⟨c⟩
      exact ⟨.exR (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
    | ref _ t ht _ ih =>
      rcases ih with ⟨c⟩
      exact ⟨.ref (spec := (GTNF memPred hmem).withoutCut) rfl t ht c⟩
    | nfTennantR hnf _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.nfTennantR (spec := (GTNF memPred hmem).withoutCut)
        rfl rfl x a t ht htφ hs hf c₁ c₂⟩
    | nfTennantL1 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.nfTennantL1 (spec := (GTNF memPred hmem).withoutCut)
        rfl rfl x b t ht htφ hs c₁ c₂⟩
    | nfTennantL2 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.nfTennantL2 (spec := (GTNF memPred hmem).withoutCut)
        rfl rfl x b t ht htφ hs c₁ c₂⟩
    | twoLLPrime hnf _ x t t' ht ht' args _ _ ih₁ ih₂ =>
      cases hnf; rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩
      exact ⟨.twoLLPrime (spec := (GTNF memPred hmem).withoutCut)
        rfl rfl x t t' ht ht' args c₁ c₂⟩
    | threeLLPrime _ t t' t'' ht ht' ht'' _ _ _ ih₁ ih₂ ih₃ =>
      rcases ih₁ with ⟨c₁⟩; rcases ih₂ with ⟨c₂⟩; rcases ih₃ with ⟨c₃⟩
      exact ⟨.threeLLPrime (spec := (GTNF memPred hmem).withoutCut)
        rfl t t' t'' ht ht' ht'' c₁ c₂ c₃⟩
    | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
    | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
    | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
    | twoLLDoublePrime _ h | trRule h | eRule h
    | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
    | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
    | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
    | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
      change none = some _ at h; cases h
  · intro hce b₁ b₂ s hs
    exact hce _ (gtnf_substParam_proves (cutFreeToProves hs) b₁ b₂)

/-- **Exact equivalence characterization of full cut elimination for `GTNF'` (`GTNFPrime`)**:
`GTNF'` admits full cut elimination if and only if cut-free `GTNF'` is closed under parameter
substitution (`CutFreeSubstParam`). -/
theorem gtnfPrime_cut_elim_iff_cutFree_substParam (memPred : P) (hmem : ar memPred = 2) :
    CutFreeSubstParam (GTNFPrime memPred hmem) ↔
      (∀ s, Proves (GTNFPrime memPred hmem) s → CutFreeProves (GTNFPrime memPred hmem) s) := by
  constructor
  · intro hsubst s hp
    have hsubst' : CutFreeSubstParam (GTNF memPred hmem) := by
      intro b₁ b₂ s' hs'
      have hs'' := (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem s').mpr hs'
      exact (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mp (hsubst b₁ b₂ hs'')
    have hc := (gtnf_cut_elim_iff_cutFree_substParam memPred hmem).mp hsubst' s
      ((gtnf_iff_gtnfPrime (memPred := memPred) (hmem := hmem) s).mpr hp)
    exact (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem s).mpr hc
  · intro hce b₁ b₂ s hs
    exact hce _ (gtnfPrime_substParam_proves (cutFreeToProves hs) b₁ b₂)

/-- Unconditional cut elimination in `GTNF'` (`GTNFPrime`) for every derivation whose cuts are
stratified locally closed formulas, locally closed equalities, or predicate atoms. -/
theorem gtnfPrime_stratOrAtom_cut_elim {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GTNFPrime memPred hmem) s)
    (hd : AllCutsSatisfy (IsGTNFAdmissibleCut memPred hmem) d) :
    CutFreeProves (GTNFPrime memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => cases hs
  | cut _ d₁ d₂ ih₁ ih₂ =>
    rcases hd with ⟨hcut, hd₁, hd₂⟩
    rcases ih₁ hd₁, ih₂ hd₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    rcases hcut with ⟨hstrat, hlc⟩ | ⟨t₁, t₂, ht₁, ht₂, rfl⟩ | ⟨p, args, rfl⟩
    · exact gtnfPrime_cut_stratified_admissible hlc hstrat c₁ c₂
    · exact gtnfPrime_cut_eq_admissible ht₁ ht₂ c₁ c₂
    · exact gtnfPrime_cut_pred_admissible p args c₁ c₂
  | weakL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.allL (spec := (GTNFPrime memPred hmem).withoutCut) rfl x t ht hp c⟩
  | allR _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.allR (spec := (GTNFPrime memPred hmem).withoutCut) rfl x a hf c⟩
  | exL _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.exL (spec := (GTNFPrime memPred hmem).withoutCut) rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.exR (spec := (GTNFPrime memPred hmem).withoutCut) rfl x t ht hp c⟩
  | ref _ t ht _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.ref (spec := (GTNFPrime memPred hmem).withoutCut) rfl t ht c⟩
  | nfTennantR hnf _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantR (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x a t ht htφ hs hf c₁ c₂⟩
  | nfTennantL1 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantL1 (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | nfTennantL2 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantL2 (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | twoLLDoublePrime hnf _ x t t' ht ht' hφ _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.twoLLDoublePrime (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x t t' ht ht' hφ c₁ c₂⟩
  | trRule _ a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.trRule (spec := (GTNFPrime memPred hmem).withoutCut) rfl a b t ht c₁ c₂⟩
  | eRule _ a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.eRule (spec := (GTNFPrime memPred hmem).withoutCut) rfl a b t ht c₁ c₂⟩
  | threeLLPrimeRestricted _ t t' t'' ht ht' ht'' hres _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ hd.1, ih₂ hd.2.1, ih₃ hd.2.2 with ⟨⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩⟩
    exact ⟨.threeLLPrimeRestricted (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl t t' t'' ht ht' ht'' hres c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLPrime _ h | threeLLPrime h =>
    exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

end NFCutElimMain
end Papers.arxiv_2412_01414
