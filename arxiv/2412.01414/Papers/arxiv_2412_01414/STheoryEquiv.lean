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

public import Papers.arxiv_2412_01414.STheory

/-!
# Theorem 2 and Proof-Search Variants for S-Theory (`Section 3.1`)

This module formalizes the remaining results of Section 3.1 of Andrzej Indrzejczak,
*"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming Operators"*
(`arXiv:2412.01414`, `main.tex`, lines 448–484 and 522–553):

1. **Theorem 2** (`main.tex`, lines 448–484): deductive equivalence of the pure parameter-witness
   calculi `GS := GPCI + {(Ext), (AV), (a⇒)}` and `GS' := GPCI + {(ExtAV), (a⇒)}` (with locally
   closed witness terms) with `GCIExtAV` and `GCIExtAVCombined`, respectively (`theorem_2_gs`,
   `theorem_2_gs'`), via derivability of `(a⇒)` in `GCI` (`witnessParam_derivable_in_gci`) and
   derivability of unrestricted `(∀⇒)` and `(⇒∃)` in `GPC + {(a⇒)}`
   (`unrestricted_allL_in_pure_witness`, `unrestricted_exR_in_pure_witness`).
2. **Proof-Search Variants `(1LL)` and `(Ref')`** (`main.tex`, lines 522–553):
   - Deductive equivalence and cut-free admissibility of Negri–von Plato's one-premise Leibniz
     rule `(1LL)` in `GS` and `GS'` (`oneLL_derivable_of_leibniz`, `gs_oneLL_iff_gs`,
     `gs'_oneLL_iff_gs'`, `gs_oneLL_cutFree_iff_gs_cutFree`, `gs'_oneLL_cutFree_iff_gs'_cutFree`).
   - Deductive equivalence of replacing `(Ref)` by the parameter-restricted reflexivity rule
     `(Ref')` in `GS` and `GS'` (`refl_eq_in_gs_refPrime`, `refl_eq_in_gs'_refPrime`,
     `gs_refPrime_iff_gs`, `gs'_refPrime_iff_gs'`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section STheoryEquiv

variable {P : Type u} {ar : P → ℕ}

/-! ### Private Multiset, Substitution, and Freshness Helpers -/

private theorem mset_perm_ab_c {α : Type*} (a b c : α) :
    a ::ₘ ({b, c} : Multiset α) = c ::ₘ ({b, a} : Multiset α) := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private theorem height_castAnt {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (h : Γ₁ = Γ₂) (d : TFODeriv spec ⟨Γ₁, Δ⟩) :
    (TFODeriv.castAnt h d).height = d.height := by
  subst h; rfl

private theorem height_castSuc {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (h : Δ₁ = Δ₂) (d : TFODeriv spec ⟨Γ, Δ₁⟩) :
    (TFODeriv.castSuc h d).height = d.height := by
  subst h; rfl

private noncomputable def ax_of_mem {spec : CalcSpec P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {ψ : TFOFormula P ar} (hΓ : ψ ∈ Γ) (hΔ : ψ ∈ Δ) : TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  exact TFODeriv.castAnt (Multiset.cons_erase hΓ)
    (TFODeriv.castSuc (Multiset.cons_erase hΔ) (.ax ψ (Γ.erase ψ) (Δ.erase ψ)))

private theorem not_mem_params_singleton {a : ℕ} {φ : TFOFormula P ar} (h : a ∉ paramsFormula φ) :
    a ∉ paramsMultiset ({φ} : Multiset (TFOFormula P ar)) := by
  change a ∉ paramsMultiset (φ ::ₘ 0)
  rw [paramsMultiset_cons, paramsMultiset_zero, Finset.union_empty]; exact h

private theorem not_mem_params_pair {a : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (h₁ : a ∉ paramsFormula φ₁) (h₂ : a ∉ paramsFormula φ₂) :
    a ∉ paramsMultiset ({φ₁, φ₂} : Multiset (TFOFormula P ar)) := by
  rw [Multiset.insert_eq_cons, paramsMultiset_cons, Finset.mem_union, not_or]
  exact ⟨h₁, not_mem_params_singleton h₂⟩

private theorem not_mem_params_instBVar {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar} {a : ℕ}
    (hφ : a ∉ paramsFormula φ) (ht : a ∉ paramsTerm t) :
    a ∉ paramsFormula (instBVarFormula x t φ) := by
  intro hmem
  rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset x t φ hmem) with h | h
  · exact hφ h
  · exact ht h

private theorem not_mem_params_eq {t₁ t₂ : TFOTerm P ar} {a : ℕ}
    (h₁ : a ∉ paramsTerm t₁) (h₂ : a ∉ paramsTerm t₂) :
    a ∉ paramsFormula (.eq t₁ t₂) := by
  intro hmem
  rcases Finset.mem_union.mp hmem with h | h
  · exact h₁ h
  · exact h₂ h

private theorem instBVarTerm_bvar_eq (x : ℕ) (t : TFOTerm P ar) :
    instBVarTerm x t (.bvar x) = t :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private theorem instBVarTerm_bvar_ne {x y : ℕ} (hyx : y ≠ x) (t : TFOTerm P ar) :
    instBVarTerm x t (.bvar y) = .bvar y :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)

private theorem instBVarFormula_eq_apply (x : ℕ) (t s₁ s₂ : TFOTerm P ar) :
    instBVarFormula x t (.eq s₁ s₂) = .eq (instBVarTerm x t s₁) (instBVarTerm x t s₂) := rfl

private theorem instBVarFormula_all_eq (x : ℕ) (t : TFOTerm P ar) (ψ : TFOFormula P ar) :
    instBVarFormula x t (.all x ψ) = .all x ψ :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private theorem instBVarFormula_all_ne {x y : ℕ} (hyx : y ≠ x) (t : TFOTerm P ar)
    (ψ : TFOFormula P ar) :
    instBVarFormula x t (.all y ψ) = .all y (instBVarFormula x t ψ) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)

private theorem instBVarFormula_ex_eq (x : ℕ) (t : TFOTerm P ar) (ψ : TFOFormula P ar) :
    instBVarFormula x t (.ex x ψ) = .ex x ψ :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private theorem instBVarFormula_ex_ne {x y : ℕ} (hyx : y ≠ x) (t : TFOTerm P ar)
    (ψ : TFOFormula P ar) :
    instBVarFormula x t (.ex y ψ) = .ex y (instBVarFormula x t ψ) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)

private theorem substParamTerm_param_eq (a c : ℕ) :
    substParamTerm (P := P) (ar := ar) a c (.param a) = .param c :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private theorem substParamTerm_param_ne {a b : ℕ} (hba : b ≠ a) (c : ℕ) :
    substParamTerm (P := P) (ar := ar) a c (.param b) = .param b :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hba h)

private theorem substParamFormula_eq_apply (a c : ℕ) (s₁ s₂ : TFOTerm P ar) :
    substParamFormula a c (.eq s₁ s₂) =
      .eq (substParamTerm a c s₁) (substParamTerm a c s₂) := rfl

private theorem isAtomic_instBVar {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
    (h : IsAtomic φ) : IsAtomic (instBVarFormula x t φ) := by
  cases φ with
  | pred _ _ | eq _ _ => trivial
  | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ => exact False.elim h

/-! ### 1. Theorem 2: Equivalence of `GS` and `GS'` with `GCIExtAV` and `GCIExtAVCombined` -/

private theorem embedNoWitness {spec : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec) {s : Sequent P ar}
    (d : TFODeriv { spec with hasWitnessParam := false } s) :
    Proves spec s := by
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx h => exact ⟨.extraAx (spec := spec) h⟩
  | cut h _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.cut (spec := spec) h d₁ d₂⟩
  | weakL φ _ ih => obtain ⟨d⟩ := ih; exact ⟨.weakL φ d⟩
  | weakR φ _ ih => obtain ⟨d⟩ := ih; exact ⟨.weakR φ d⟩
  | contrL φ _ ih => obtain ⟨d⟩ := ih; exact ⟨.contrL φ d⟩
  | contrR φ _ ih => obtain ⟨d⟩ := ih; exact ⟨.contrR φ d⟩
  | negL _ ih => obtain ⟨d⟩ := ih; exact ⟨.negL d⟩
  | negR _ ih => obtain ⟨d⟩ := ih; exact ⟨.negR d⟩
  | andL _ ih => obtain ⟨d⟩ := ih; exact ⟨.andL d⟩
  | andR _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.andR d₁ d₂⟩
  | orL _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.orL d₁ d₂⟩
  | orR _ ih => obtain ⟨d⟩ := ih; exact ⟨.orR d⟩
  | impL _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.impL d₁ d₂⟩
  | impR _ ih => obtain ⟨d⟩ := ih; exact ⟨.impR d⟩
  | iffL _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.iffL d₁ d₂⟩
  | iffR _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.iffR d₁ d₂⟩
  | allL h x t ht hp _ ih => obtain ⟨d⟩ := ih; exact ⟨.allL (spec := spec) h x t ht hp d⟩
  | allR h x a hf _ ih => obtain ⟨d⟩ := ih; exact ⟨.allR (spec := spec) h x a hf d⟩
  | exL h x a hf _ ih => obtain ⟨d⟩ := ih; exact ⟨.exL (spec := spec) h x a hf d⟩
  | exR h x t ht hp _ ih => obtain ⟨d⟩ := ih; exact ⟨.exR (spec := spec) h x t ht hp d⟩
  | ref h t ht _ ih => obtain ⟨d⟩ := ih; exact ⟨.ref (spec := spec) h t ht d⟩
  | refPrime h b _ ih => obtain ⟨d⟩ := ih; exact ⟨.refPrime (spec := spec) h b d⟩
  | twoLL h x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    exact ⟨.twoLL (spec := spec) h x t₁ t₂ ht₁ ht₂ ha d₁ d₂⟩
  | twoLLRestricted h x t₁ t₂ ht₁ ht₂ hr _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    exact ⟨.twoLLRestricted (spec := spec) h x t₁ t₂ ht₁ ht₂ hr d₁ d₂⟩
  | oneLL h x t₁ t₂ ht₁ ht₂ hc _ ih =>
    obtain ⟨d⟩ := ih; exact ⟨.oneLL (spec := spec) h x t₁ t₂ ht₁ ht₂ hc d⟩
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    exact ⟨.ext (spec := spec) h x a htφ htψ hf d₁ d₂⟩
  | av h x y ht₁ ht₂ ha _ ih =>
    obtain ⟨d⟩ := ih; exact ⟨.av (spec := spec) h x y ht₁ ht₂ ha d⟩
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    exact ⟨.extAV (spec := spec) h x y a b ht₁ ht₂ hab hfa hfb d₁ d₂⟩
  | witnessParam h => cases h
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

/-- Derivability of the parameter witness rule `(a⇒)` in `GCI` (`main.tex`, lines 455–466). -/
theorem witnessParam_derivable_in_gci {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (href : spec.hasRef = true) (hcut : spec.allowCut = true)
    (a x : ℕ) {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
    (d : TFODeriv spec ⟨.eq (.param a) (.tfo x φ) ::ₘ Γ, Δ⟩) :
    Proves spec ⟨Γ, Δ⟩ := by
  let y := freshParam (freeBVarsFormula φ ∪ {x})
  have hlc_tfo : freeBVarsTerm (.tfo x φ) = ∅ := by
    rw [locallyClosedTerm_def] at ht; exact ht
  have hinst (t : TFOTerm P ar) :
      instBVarFormula y t (.eq (.bvar y) (.tfo x φ)) = .eq t (.tfo x φ) := by
    rw [instBVarFormula_eq_apply, instBVarTerm_bvar_eq,
      instBVarTerm_not_mem (by simp [hlc_tfo])]
  have hfresh' : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsFormula (.eq (.bvar y) (.tfo x φ)) := by
    change a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ (∅ ∪ paramsFormula φ); simpa using hfresh
  have d₁ : TFODeriv spec ⟨0, {.ex y (.eq (.bvar y) (.tfo x φ))}⟩ :=
    .exR hfree y (.tfo x φ) ht (by simp [hpure]) (by
      rw [hinst]; exact .ref href (.tfo x φ) ht (.ax _ 0 0))
  have d₂ : TFODeriv spec ⟨.ex y (.eq (.bvar y) (.tfo x φ)) ::ₘ Γ, Δ⟩ :=
    .exL hfree y a hfresh' (by
      rw [hinst]; exact d)
  exact ⟨TFODeriv.castAnt (zero_add _) (TFODeriv.castSuc (zero_add _) (TFODeriv.cut hcut d₁ d₂))⟩

/-- Derivability of unrestricted `(∀⇒)` in `GPC + {(a⇒)}` (`main.tex`, lines 471–484). -/
theorem unrestricted_allL_in_pure_witness {spec : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec := by exact isBasicSTheorySpec_rfl)
    (hfree : spec.freeLogic = false) (href : spec.hasRef = true)
    (h2ll : spec.has2LL = true) (hwit : spec.hasWitnessParam = true)
    (hcut : spec.allowCut = true) (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
    Proves spec ⟨.all x φ ::ₘ Γ, Δ⟩ := by
  cases t with
  | bvar z => rw [locallyClosedTerm_def] at ht; change ({z} : Finset ℕ) = ∅ at ht; simp at ht
  | param a => exact ⟨.allL hfree x (.param a) ht (fun _ ↦ trivial) d⟩
  | tfo y ψ =>
    let S := paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ
    let a := freshParam S; have ha := freshParam_not_mem S
    simp only [S, Finset.mem_union, not_or] at ha
    rcases leibniz_law (spec := { spec with hasWitnessParam := false }) (Or.inl href) h2ll
      x (.param a) (.tfo y ψ) (locallyClosedTerm_param a) ht φ with ⟨dll₀⟩
    rcases embedNoWitness hbase dll₀ with ⟨dll⟩
    let dcut : TFODeriv spec ⟨instBVarFormula x (.param a) φ ::ₘ
        .eq (.param a) (.tfo y ψ) ::ₘ Γ, Δ⟩ :=
      TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (TFODeriv.castSuc (zero_add Δ) (TFODeriv.cut hcut dll d))
    let d₂ : TFODeriv spec ⟨.eq (.param a) (.tfo y ψ) ::ₘ .all x φ ::ₘ Γ, Δ⟩ :=
      TFODeriv.castAnt (Multiset.cons_swap _ _ _)
        (.allL hfree x (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) dcut)
    have hfresh : a ∉ paramsMultiset (.all x φ ::ₘ Γ) ∪ paramsMultiset Δ ∪ paramsFormula ψ := by
      rw [paramsMultiset_cons]; simp only [Finset.mem_union, not_or]
      exact ⟨⟨⟨ha.1.2, ha.1.1.1⟩, ha.1.1.2⟩, ha.2⟩
    exact ⟨.witnessParam hwit a y ht hfresh d₂⟩

/-- Derivability of unrestricted `(⇒∃)` in `GPC + {(a⇒)}` (`main.tex`, lines 471–484). -/
theorem unrestricted_exR_in_pure_witness {spec : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec := by exact isBasicSTheorySpec_rfl)
    (hfree : spec.freeLogic = false) (href : spec.hasRef = true)
    (h2ll : spec.has2LL = true) (hwit : spec.hasWitnessParam = true)
    (hcut : spec.allowCut = true) (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
    Proves spec ⟨Γ, .ex x φ ::ₘ Δ⟩ := by
  cases t with
  | bvar z => rw [locallyClosedTerm_def] at ht; change ({z} : Finset ℕ) = ∅ at ht; simp at ht
  | param a => exact ⟨.exR hfree x (.param a) ht (fun _ ↦ trivial) d⟩
  | tfo y ψ =>
    let S := paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ
    let a := freshParam S; have ha := freshParam_not_mem S
    simp only [S, Finset.mem_union, not_or] at ha
    rcases leibniz_law (spec := { spec with hasWitnessParam := false }) (Or.inl href) h2ll
      x (.tfo y ψ) (.param a) ht (locallyClosedTerm_param a) φ with ⟨dll₀⟩
    rcases proves_symm_eq (spec := { spec with hasWitnessParam := false }) href h2ll
      (.param a) (.tfo y ψ) (locallyClosedTerm_param a) ht with ⟨dsym₀⟩
    rcases embedNoWitness hbase dll₀ with ⟨dll⟩
    rcases embedNoWitness hbase dsym₀ with ⟨dsym⟩
    let dll' := TFODeriv.castAnt (Multiset.pair_comm _ _)
      (TFODeriv.castSuc (zero_add _) (TFODeriv.cut hcut dsym dll))
    let dcut := TFODeriv.castAnt (add_comm _ _)
      (TFODeriv.castSuc (add_comm _ _) (TFODeriv.cut hcut d dll'))
    let d₂ : TFODeriv spec ⟨.eq (.param a) (.tfo y ψ) ::ₘ Γ, .ex x φ ::ₘ Δ⟩ :=
      .exR hfree x (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) dcut
    have hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset (.ex x φ ::ₘ Δ) ∪ paramsFormula ψ := by
      rw [paramsMultiset_cons]; simp only [Finset.mem_union, not_or]
      exact ⟨⟨ha.1.1.1, ⟨ha.1.2, ha.1.1.2⟩⟩, ha.2⟩
    exact ⟨.witnessParam hwit a y ht hfresh d₂⟩

private theorem gci_to_gs_aux {spec₁ spec₂ : CalcSpec P ar}
    {s : Sequent P ar} (d : TFODeriv spec₁ s)
    (hbase₁ : IsBasicSTheorySpec spec₁ := by exact isBasicSTheorySpec_rfl)
    (hex₁ : spec₁.extraAxioms = ∅ := by rfl)
    (hrefP₁ : spec₁.hasRefPrime = false := by rfl)
    (h1ll₁ : spec₁.has1LL = false := by rfl)
    (h2llr₁ : spec₁.has2LLRestricted = false := by rfl)
    (hwit₁ : spec₁.hasWitnessParam = false := by rfl)
    (hbase₂ : IsBasicSTheorySpec spec₂ := by exact isBasicSTheorySpec_rfl)
    (hfree₂ : spec₂.freeLogic = false := by rfl)
    (href₂ : spec₂.hasRef = true := by rfl)
    (h2ll₂ : spec₂.has2LL = true := by rfl)
    (hwit₂ : spec₂.hasWitnessParam = true := by rfl)
    (hcut₂ : spec₂.allowCut = true := by rfl)
    (hext : spec₁.hasExt = true → spec₂.hasExt = true := by intro h; exact h)
    (hav : spec₁.hasAV = true → spec₂.hasAV = true := by intro h; exact h)
    (hextAV : spec₁.hasExtAV = true → spec₂.hasExtAV = true := by intro h; exact h) :
    Proves spec₂ s := by
  rcases hbase₁ with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => rw [hex₁] at hs; exact False.elim hs
  | cut _ _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.cut hcut₂ d₁' d₂'⟩
  | weakL φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.contrR φ d'⟩
  | negL _ ih => obtain ⟨d'⟩ := ih; exact ⟨.negL d'⟩
  | negR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.negR d'⟩
  | andL _ ih => obtain ⟨d'⟩ := ih; exact ⟨.andL d'⟩
  | andR _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.andR d₁' d₂'⟩
  | orL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.orL d₁' d₂'⟩
  | orR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.orR d'⟩
  | impL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.impL d₁' d₂'⟩
  | impR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.impR d'⟩
  | iffL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.iffL d₁' d₂'⟩
  | iffR _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.iffR d₁' d₂'⟩
  | allL _ x t ht _ _ ih =>
    obtain ⟨d'⟩ := ih
    exact unrestricted_allL_in_pure_witness hbase₂ hfree₂ href₂ h2ll₂ hwit₂ hcut₂ x t ht d'
  | allR _ x a hf _ ih => obtain ⟨d'⟩ := ih; exact ⟨.allR hfree₂ x a hf d'⟩
  | exL _ x a hf _ ih => obtain ⟨d'⟩ := ih; exact ⟨.exL hfree₂ x a hf d'⟩
  | exR _ x t ht _ _ ih =>
    obtain ⟨d'⟩ := ih
    exact unrestricted_exR_in_pure_witness hbase₂ hfree₂ href₂ h2ll₂ hwit₂ hcut₂ x t ht d'
  | ref _ t ht _ ih => obtain ⟨d'⟩ := ih; exact ⟨.ref href₂ t ht d'⟩
  | twoLL _ x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.twoLL h2ll₂ x t₁ t₂ ht₁ ht₂ ha d₁' d₂'⟩
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.ext (hext h) x a htφ htψ hf d₁' d₂'⟩
  | av h x y ht₁ ht₂ ha _ ih => obtain ⟨d'⟩ := ih; exact ⟨.av (hav h) x y ht₁ ht₂ ha d'⟩
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.extAV (hextAV h) x y a b ht₁ ht₂ hab hfa hfb d₁' d₂'⟩
  | witnessParam h => simp [hwit₁] at h
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refPrime h => simp [hrefP₁] at h
  | refN h => simp [hrefN] at h
  | twoLLRestricted h => simp [h2llr₁] at h
  | oneLL h => simp [h1ll₁] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

private theorem gs_to_gci_aux {spec₁ spec₂ : CalcSpec P ar}
    {s : Sequent P ar} (d : TFODeriv spec₁ s)
    (hbase : IsBasicSTheorySpec spec₁ := by exact isBasicSTheorySpec_rfl)
    (hex₁ : spec₁.extraAxioms = ∅ := by rfl)
    (hrefP₁ : spec₁.hasRefPrime = false := by rfl)
    (h1ll₁ : spec₁.has1LL = false := by rfl)
    (h2llr₁ : spec₁.has2LLRestricted = false := by rfl)
    (hcut : spec₁.allowCut = true → spec₂.allowCut = true := by intro h; exact h)
    (hcut₂ : spec₂.allowCut = true := by rfl)
    (hfree : spec₂.freeLogic = false := by rfl)
    (hpure : spec₂.pureQuant = false := by rfl)
    (href : spec₂.hasRef = true := by rfl)
    (h2ll : spec₂.has2LL = true := by rfl)
    (hext : spec₁.hasExt = true → spec₂.hasExt = true := by intro h; exact h)
    (hav : spec₁.hasAV = true → spec₂.hasAV = true := by intro h; exact h)
    (hextAV : spec₁.hasExtAV = true → spec₂.hasExtAV = true := by intro h; exact h) :
    Proves spec₂ s := by
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => rw [hex₁] at hs; exact False.elim hs
  | cut hc _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.cut (hcut hc) d₁' d₂'⟩
  | weakL φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.contrR φ d'⟩
  | negL _ ih => obtain ⟨d'⟩ := ih; exact ⟨.negL d'⟩
  | negR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.negR d'⟩
  | andL _ ih => obtain ⟨d'⟩ := ih; exact ⟨.andL d'⟩
  | andR _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.andR d₁' d₂'⟩
  | orL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.orL d₁' d₂'⟩
  | orR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.orR d'⟩
  | impL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.impL d₁' d₂'⟩
  | impR _ ih => obtain ⟨d'⟩ := ih; exact ⟨.impR d'⟩
  | iffL _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.iffL d₁' d₂'⟩
  | iffR _ _ ih₁ ih₂ => obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.iffR d₁' d₂'⟩
  | allL _ x t ht _ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.allL hfree x t ht (by simp [hpure]) d'⟩
  | allR _ x a hf _ ih => obtain ⟨d'⟩ := ih; exact ⟨.allR hfree x a hf d'⟩
  | exL _ x a hf _ ih => obtain ⟨d'⟩ := ih; exact ⟨.exL hfree x a hf d'⟩
  | exR _ x t ht _ _ ih => obtain ⟨d'⟩ := ih; exact ⟨.exR hfree x t ht (by simp [hpure]) d'⟩
  | ref _ t ht _ ih => obtain ⟨d'⟩ := ih; exact ⟨.ref href t ht d'⟩
  | twoLL _ x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂; exact ⟨.twoLL h2ll x t₁ t₂ ht₁ ht₂ ha d₁' d₂'⟩
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.ext (hext h) x a htφ htψ hf d₁' d₂'⟩
  | av h x y ht₁ ht₂ ha _ ih => obtain ⟨d'⟩ := ih; exact ⟨.av (hav h) x y ht₁ ht₂ ha d'⟩
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.extAV (hextAV h) x y a b ht₁ ht₂ hab hfa hfb d₁' d₂'⟩
  | witnessParam _ a x ht hf _ ih =>
    obtain ⟨d'⟩ := ih
    exact witnessParam_derivable_in_gci hfree hpure href hcut₂ a x ht hf d'
  | allLF h | allRF h | exLF h | exRF h => simp [hfree₁] at h
  | strict h => simp [hstr] at h
  | refPrime h => simp [hrefP₁] at h
  | refN h => simp [hrefN] at h
  | twoLLRestricted h => simp [h2llr₁] at h
  | oneLL h => simp [h1ll₁] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hft] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hct] at h
  | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h | threeLL h | nfTennantR h
  | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | twoLLDoublePrime h => simp [hnf] at h
  | threeLLPrime h => simp [h3p] at h
  | trRule h => simp [htr] at h
  | eRule h => simp [he] at h
  | threeLLPrimeRestricted h => simp [h3pr] at h

/-- **Theorem 2** (part 1): `GCI + {(Ext), (AV)}` (`GCIExtAV`) is deductively equivalent to
`GS := GPCI + {(Ext), (AV), (a⇒)}`. -/
theorem theorem_2_gs (s : Sequent P ar) :
    Proves (GCIExtAV (P := P) (ar := ar)) s ↔ Proves (GS (P := P) (ar := ar)) s :=
  ⟨fun ⟨d⟩ ↦
      gci_to_gs_aux (spec₁ := GCIExtAV (P := P) (ar := ar)) (spec₂ := GS (P := P) (ar := ar)) d,
   fun ⟨d⟩ ↦
      gs_to_gci_aux (spec₁ := GS (P := P) (ar := ar)) (spec₂ := GCIExtAV (P := P) (ar := ar)) d⟩

/-- **Theorem 2** (part 2): `GCI + {(ExtAV)}` (`GCIExtAVCombined`) is deductively equivalent to
`GS' := GPCI + {(ExtAV), (a⇒)}`. -/
theorem theorem_2_gs' (s : Sequent P ar) :
    Proves (GCIExtAVCombined (P := P) (ar := ar)) s ↔ Proves (GS' (P := P) (ar := ar)) s :=
  ⟨fun ⟨d⟩ ↦
      gci_to_gs_aux (spec₁ := GCIExtAVCombined (P := P) (ar := ar))
        (spec₂ := GS' (P := P) (ar := ar)) d,
   fun ⟨d⟩ ↦
      gs_to_gci_aux (spec₁ := GS' (P := P) (ar := ar))
        (spec₂ := GCIExtAVCombined (P := P) (ar := ar)) d⟩

/-! ### 2. Proof-Search Refinements: `(1LL)` and Parameter-Restricted `(Ref')` -/

/-- Derivability of Negri–von Plato's one-premise Leibniz rule `(1LL)` via `leibniz_law` and
`(Cut)` (`main.tex`, lines 522–530). -/
theorem oneLL_derivable_of_leibniz {spec : CalcSpec P ar}
    (href : spec.hasRef = true) (h2ll : spec.has2LL = true) (hcut : spec.allowCut = true)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (φ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨instBVarFormula x t₂ φ ::ₘ Γ, Δ⟩) :
    Proves spec ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩ := by
  rcases leibniz_law (Or.inl href) h2ll x t₁ t₂ ht₁ ht₂ φ with ⟨dll⟩
  exact ⟨TFODeriv.castAnt
    (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    (TFODeriv.castSuc (zero_add Δ) (TFODeriv.cut hcut dll d))⟩

private theorem lift_gs_variant {spec₁ spec₂ : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec₁ := by exact isBasicSTheorySpec_rfl)
    (hex : spec₁.extraAxioms = ∅ := by rfl)
    (hcut : spec₁.allowCut = true → spec₂.allowCut = true := by intro h; exact h)
    (hfree : spec₁.freeLogic = spec₂.freeLogic := by rfl)
    (hpure : spec₂.pureQuant = true → spec₁.pureQuant = true := by intro h; exact h)
    (h2ll : spec₁.has2LL = true → spec₂.has2LL = true := by intro h; exact h)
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
      Proves spec₂ ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩ :=
      fun h _ _ _ ht₁ ht₂ _ ha _ _ ih₁ ih₂ ↦ by
        rcases ih₁, ih₂ with ⟨⟨d₁'⟩, ⟨d₂'⟩⟩
        exact ⟨.twoLL (h2ll h) _ _ _ ht₁ ht₂ ha d₁' d₂'⟩)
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

/-- Adding `(1LL)` to `GS` yields a deductively equivalent calculus (`main.tex`, line 522). -/
theorem gs_oneLL_iff_gs (s : Sequent P ar) :
    Proves (GSOneLL (P := P) (ar := ar)) s ↔ Proves (GS (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (spec₁ := GSOneLL (P := P) (ar := ar)) (spec₂ := GS (P := P) (ar := ar))
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ _ {_ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact oneLL_derivable_of_leibniz rfl rfl rfl x t₁ t₂ ht₁ ht₂ φ d'),
   lift_gs_variant (spec₁ := GS (P := P) (ar := ar)) (spec₂ := GSOneLL (P := P) (ar := ar))
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)⟩

/-- Adding `(1LL)` to `GS'` yields a deductively equivalent calculus (`main.tex`, line 522). -/
theorem gs'_oneLL_iff_gs' (s : Sequent P ar) :
    Proves (GS'OneLL (P := P) (ar := ar)) s ↔ Proves (GS' (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (spec₁ := GS'OneLL (P := P) (ar := ar)) (spec₂ := GS' (P := P) (ar := ar))
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ _ {_ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact oneLL_derivable_of_leibniz rfl rfl rfl x t₁ t₂ ht₁ ht₂ φ d'),
   lift_gs_variant (spec₁ := GS' (P := P) (ar := ar)) (spec₂ := GS'OneLL (P := P) (ar := ar))
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)⟩

private theorem extract_target_ant {ψ₂ : TFOFormula P ar}
    {Γ Γ₀ : Multiset (TFOFormula P ar)} {k : ℕ}
    (heq : Multiset.replicate (k + 1) ψ₂ + Γ = ψ₂ ::ₘ Γ₀) :
    Γ₀ = Multiset.replicate k ψ₂ + Γ := by
  have h1 : ψ₂ ::ₘ Γ₀ = ψ₂ ::ₘ (Multiset.replicate k ψ₂ + Γ) := by
    rw [← heq, Multiset.replicate_succ, Multiset.cons_add]
  exact (Multiset.cons_inj_right ψ₂).mp h1

private theorem extract_non_target_ant {ψ₂ P_form : TFOFormula P ar}
    {Γ Γ₀ : Multiset (TFOFormula P ar)} {k : ℕ} (hneq : P_form ≠ ψ₂)
    (heq : Multiset.replicate (k + 1) ψ₂ + Γ = P_form ::ₘ Γ₀) :
    ∃ Γ', Γ = P_form ::ₘ Γ' ∧ Γ₀ = Multiset.replicate (k + 1) ψ₂ + Γ' := by
  classical
  have hmem : P_form ∈ Multiset.replicate (k + 1) ψ₂ + Γ := heq ▸ Multiset.mem_cons_self _ _
  rw [Multiset.mem_add, Multiset.mem_replicate] at hmem
  have hPΓ : P_form ∈ Γ := hmem.resolve_left (fun h ↦ hneq h.2)
  refine ⟨Γ.erase P_form, (Multiset.cons_erase hPΓ).symm, ?_⟩
  have h1 : P_form ::ₘ Γ₀ = P_form ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ.erase P_form) := by
    calc P_form ::ₘ Γ₀ = Multiset.replicate (k + 1) ψ₂ + Γ := heq.symm
      _ = Multiset.replicate (k + 1) ψ₂ + (P_form ::ₘ Γ.erase P_form) := by
        rw [Multiset.cons_erase hPΓ]
      _ = P_form ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ.erase P_form) := Multiset.add_cons _ _ _
  exact (Multiset.cons_inj_right P_form).mp h1

private theorem subst_fresh_cast {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    {Γ₀ Δ₀ : Multiset (TFOFormula P ar)} (Γ₁ Δ₁ : Multiset (TFOFormula P ar))
    (d : TFODeriv spec ⟨Γ₀, Δ₀⟩)
    (a c : ℕ) (hΓ : substParamMultiset a c Γ₀ = Γ₁) (hΔ : substParamMultiset a c Δ₀ = Δ₁) :
    ∃ (dc : TFODeriv spec ⟨Γ₁, Δ₁⟩), dc.height ≤ d.height := by
  rcases exists_substParam_deriv hclosed d.height d le_rfl a c with ⟨dc0, hht⟩
  refine ⟨TFODeriv.castAnt hΓ (TFODeriv.castSuc hΔ dc0), ?_⟩
  simp only [height_castAnt, height_castSuc]
  exact hht

private theorem extAV_rename_fresh {spec : CalcSpec P ar} (hclosed : ParamSubstClosed spec)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (φ ψ₂ : TFOFormula P ar)
    (y z a b : ℕ) (A B : TFOFormula P ar) (Γ Δ₀ : Multiset (TFOFormula P ar)) (k : ℕ)
    (hab : a ≠ b)
    (hfa : a ∉ paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ₀ ∪
      paramsFormula A ∪ paramsFormula B)
    (hfb : b ∉ paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ₀ ∪
      paramsFormula A ∪ paramsFormula B)
    (d₁' : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ
      instBVarFormula y (.param a) A ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ),
      instBVarFormula z (.param b) B ::ₘ Δ₀⟩)
    (d₂' : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ
      instBVarFormula z (.param b) B ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ),
      instBVarFormula y (.param a) A ::ₘ Δ₀⟩) :
    ∃ (ca cb : ℕ)
      (d₁ab : TFODeriv spec ⟨Multiset.replicate (k + 1) ψ₂ +
        (.eq (.param ca) (.param cb) ::ₘ instBVarFormula y (.param ca) A ::ₘ Γ),
        instBVarFormula z (.param cb) B ::ₘ Δ₀⟩)
      (d₂ab : TFODeriv spec ⟨Multiset.replicate (k + 1) ψ₂ +
        (.eq (.param ca) (.param cb) ::ₘ instBVarFormula z (.param cb) B ::ₘ Γ),
        instBVarFormula y (.param ca) A ::ₘ Δ₀⟩),
      d₁ab.height ≤ d₁'.height ∧ d₂ab.height ≤ d₂'.height ∧ ca ≠ cb ∧
      ca ∉ paramsMultiset (.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ) ∪ paramsMultiset Δ₀ ∪
        paramsFormula A ∪ paramsFormula B ∧
      cb ∉ paramsMultiset (.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ) ∪ paramsMultiset Δ₀ ∪
        paramsFormula A ∪ paramsFormula B := by
  simp only [Finset.mem_union, not_or] at hfa hfb
  let S := paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ₀ ∪
    paramsFormula A ∪ paramsFormula B ∪ paramsTerm t₁ ∪ paramsTerm t₂ ∪
    paramsFormula φ ∪ {a, b}
  let ca := freshParam S
  have hca : ca ∉ S := freshParam_not_mem S
  let cb := freshParam (S ∪ {ca})
  have hcb : cb ∉ S ∪ {ca} := freshParam_not_mem (S ∪ {ca})
  simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hca hcb
  have hcab : ca ≠ cb := Ne.symm hcb.2
  have hca_ne_b : ca ≠ b := hca.2.2
  rcases exists_substParam_deriv hclosed d₁'.height d₁' le_rfl a ca with ⟨d₁a0, hht₁a⟩
  rcases exists_substParam_deriv hclosed d₂'.height d₂' le_rfl a ca with ⟨d₂a0, hht₂a⟩
  have ha_B : substParamFormula a ca (instBVarFormula z (.param b) B) =
      instBVarFormula z (.param b) B :=
    substParamFormula_not_mem (not_mem_params_instBVar hfa.2 (by simp [paramsTerm, hab]))
  have h1a_ant : substParamMultiset a ca (.eq (.param a) (.param b) ::ₘ
      instBVarFormula y (.param a) A ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ)) =
      .eq (.param ca) (.param b) ::ₘ
      instBVarFormula y (.param ca) A ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ) := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.1,
      substParamFormula_instBVar_fresh hfa.1.2, substParamFormula_eq_apply,
      substParamTerm_param_eq, substParamTerm_param_ne hab.symm]
  have h1a_suc : substParamMultiset a ca (instBVarFormula z (.param b) B ::ₘ Δ₀) =
      instBVarFormula z (.param b) B ::ₘ Δ₀ := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.2, ha_B]
  have h2a_ant : substParamMultiset a ca (.eq (.param a) (.param b) ::ₘ
      instBVarFormula z (.param b) B ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ)) =
      .eq (.param ca) (.param b) ::ₘ
      instBVarFormula z (.param b) B ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ) := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.1, ha_B,
      substParamFormula_eq_apply, substParamTerm_param_eq,
      substParamTerm_param_ne hab.symm]
  have h2a_suc : substParamMultiset a ca (instBVarFormula y (.param a) A ::ₘ Δ₀) =
      instBVarFormula y (.param ca) A ::ₘ Δ₀ := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfa.1.1.2,
      substParamFormula_instBVar_fresh hfa.1.2]
  let d₁a := TFODeriv.castAnt h1a_ant (TFODeriv.castSuc h1a_suc d₁a0)
  let d₂a := TFODeriv.castAnt h2a_ant (TFODeriv.castSuc h2a_suc d₂a0)
  have hht₁a' : d₁a.height ≤ d₁'.height := by
    simp only [d₁a, height_castAnt, height_castSuc]; exact hht₁a
  have hht₂a' : d₂a.height ≤ d₂'.height := by
    simp only [d₂a, height_castAnt, height_castSuc]; exact hht₂a
  rcases exists_substParam_deriv hclosed d₁a.height d₁a le_rfl b cb with ⟨d₁ab0, hht₁ab⟩
  rcases exists_substParam_deriv hclosed d₂a.height d₂a le_rfl b cb with ⟨d₂ab0, hht₂ab⟩
  have hb_ne_ca : b ∉ paramsTerm (TFOTerm.param (P := P) (ar := ar) ca) := by
    simp only [paramsTerm, Finset.mem_singleton]; exact hca_ne_b.symm
  have hb_A : substParamFormula b cb (instBVarFormula y (.param ca) A) =
      instBVarFormula y (.param ca) A :=
    substParamFormula_not_mem (not_mem_params_instBVar hfb.1.2 hb_ne_ca)
  have h1ab_ant : substParamMultiset b cb (.eq (.param ca) (.param b) ::ₘ
      instBVarFormula y (.param ca) A ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ)) =
      Multiset.replicate (k + 1) ψ₂ +
      (.eq (.param ca) (.param cb) ::ₘ instBVarFormula y (.param ca) A ::ₘ Γ) := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.1, hb_A,
      substParamFormula_eq_apply, substParamTerm_param_eq,
      substParamTerm_param_ne hca_ne_b]
    simp only [← Multiset.singleton_add]; ac_rfl
  have h1ab_suc : substParamMultiset b cb (instBVarFormula z (.param b) B ::ₘ Δ₀) =
      instBVarFormula z (.param cb) B ::ₘ Δ₀ := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.2,
      substParamFormula_instBVar_fresh hfb.2]
  have h2ab_ant : substParamMultiset b cb (.eq (.param ca) (.param b) ::ₘ
      instBVarFormula z (.param b) B ::ₘ (Multiset.replicate (k + 1) ψ₂ + Γ)) =
      Multiset.replicate (k + 1) ψ₂ +
      (.eq (.param ca) (.param cb) ::ₘ instBVarFormula z (.param cb) B ::ₘ Γ) := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.1,
      substParamFormula_instBVar_fresh hfb.2, substParamFormula_eq_apply,
      substParamTerm_param_eq, substParamTerm_param_ne hca_ne_b]
    simp only [← Multiset.singleton_add]; ac_rfl
  have h2ab_suc : substParamMultiset b cb (instBVarFormula y (.param ca) A ::ₘ Δ₀) =
      instBVarFormula y (.param ca) A ::ₘ Δ₀ := by
    simp only [substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.2, hb_A]
  let d₁ab := TFODeriv.castAnt h1ab_ant (TFODeriv.castSuc h1ab_suc d₁ab0)
  let d₂ab := TFODeriv.castAnt h2ab_ant (TFODeriv.castSuc h2ab_suc d₂ab0)
  have hht₁ab' : d₁ab.height ≤ d₁a.height := by
    simp only [d₁ab, height_castAnt, height_castSuc]; exact hht₁ab
  have hht₂ab' : d₂ab.height ≤ d₂a.height := by
    simp only [d₂ab, height_castAnt, height_castSuc]; exact hht₂ab
  refine ⟨ca, cb, d₁ab, d₂ab, le_trans hht₁ab' hht₁a', le_trans hht₂ab' hht₂a', hcab, ?_, ?_⟩
  · simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hca ⊢
    exact ⟨⟨⟨⟨not_mem_params_eq hca.1.1.1.2 hca.1.1.2,
      ⟨not_mem_params_instBVar hca.1.2 hca.1.1.1.2, hca.1.1.1.1.1.1.1.2⟩⟩,
      hca.1.1.1.1.1.1.2⟩, hca.1.1.1.1.1.2⟩, hca.1.1.1.1.2⟩
  · simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hcb ⊢
    exact ⟨⟨⟨⟨not_mem_params_eq hcb.1.1.1.1.2 hcb.1.1.1.2,
      ⟨not_mem_params_instBVar hcb.1.1.2 hcb.1.1.1.1.2, hcb.1.1.1.1.1.1.1.1.2⟩⟩,
      hcb.1.1.1.1.1.1.1.2⟩, hcb.1.1.1.1.1.1.2⟩, hcb.1.1.1.1.1.2⟩

private theorem oneLL_elim_cutFree_aux {spec : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec)
    (hcut : spec.allowCut = false) (hex : spec.extraAxioms = ∅)
    (hrefP : spec.hasRefPrime = false) (h1ll : spec.has1LL = false)
    (h2ll : spec.has2LL = true) (hclosed : ParamSubstClosed spec)
    (h2llr : spec.has2LLRestricted = false)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {φ : TFOFormula P ar} (hatom : IsAtomic φ) :
    ∀ (n k : ℕ) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Multiset.replicate k (instBVarFormula x t₂ φ) + Γ, Δ⟩),
      d.height ≤ n →
      Proves spec ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩ := by
  let ψ₂ := instBVarFormula x t₂ φ
  let ψ₁ := instBVarFormula x t₁ φ
  have hatom₂ : IsAtomic ψ₂ := isAtomic_instBVar hatom
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k Γ Δ d hhgt
    cases k with
    | zero =>
      rw [Multiset.replicate_zero, zero_add] at d
      exact ⟨.weakL (.eq t₁ t₂) (.weakL ψ₁ d)⟩
    | succ k =>
      generalize hs : (⟨Multiset.replicate (k + 1) ψ₂ + Γ, Δ⟩ : Sequent P ar) = s at d
      cases d with
      | ax ψ Γ₀ Δ₀ =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        by_cases hψ : ψ = ψ₂
        · subst hψ
          refine ⟨.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom (.ax (.eq t₁ t₂) (ψ₁ ::ₘ Γ) Δ₀) ?_⟩
          exact TFODeriv.castAnt (Multiset.cons_swap _ _ _)
            (.ax ψ₁ (.eq t₁ t₂ ::ₘ Γ) Δ₀)
        · obtain ⟨Γ', rfl, _⟩ := extract_non_target_ant hψ heqΓ
          exact ⟨ax_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
            (Multiset.mem_cons_self ψ Γ'))) (Multiset.mem_cons_self ψ Δ₀)⟩
      | extraAx h => rw [hex] at h; exact False.elim h
      | cut h _ _ => simp [hcut] at h
      | weakL χ d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        by_cases hχ : χ = ψ₂
        · subst hχ
          have hΓ₀ := extract_target_ant heqΓ
          exact ih d'.height (by omega) k
            (TFODeriv.castAnt (by rw [hΓ₀]) d') (by rw [height_castAnt])
        · obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hχ heqΓ
          rcases ih d'.height (by omega) (k + 1) (Γ := Γ') (Δ := Δ) d' le_rfl with ⟨d''⟩
          exact ⟨TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
            (.weakL χ d'')⟩
      | weakR χ d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        rcases ih d'.height (by omega) (k + 1) (Γ := Γ) d' le_rfl with ⟨d''⟩
        exact ⟨.weakR χ d''⟩
      | contrL χ d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        by_cases hχ : χ = ψ₂
        · subst hχ
          have hΓ₀ := extract_target_ant heqΓ
          let d'' : TFODeriv spec ⟨Multiset.replicate (k + 2) ψ₂ + Γ, Δ⟩ :=
            TFODeriv.castAnt (by
              rw [hΓ₀, Multiset.replicate_succ, Multiset.replicate_succ,
                Multiset.cons_add, Multiset.cons_add]) d'
          exact ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 2) d'' le_rfl
        · obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hχ heqΓ
          let d'' : TFODeriv spec ⟨Multiset.replicate (k + 1) ψ₂ + (χ ::ₘ χ ::ₘ Γ'), Δ⟩ :=
            TFODeriv.castAnt (by rw [Multiset.add_cons, Multiset.add_cons]) d'
          rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
            (Γ := χ ::ₘ χ ::ₘ Γ') (Δ := Δ) d'' le_rfl with ⟨d'''⟩
          have hcast_in : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (χ ::ₘ χ ::ₘ Γ') =
              χ ::ₘ χ ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
            simp only [← Multiset.singleton_add]; ac_rfl
          have hcast_out : χ ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') =
              .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (χ ::ₘ Γ') := by
            simp only [← Multiset.singleton_add]; ac_rfl
          exact ⟨TFODeriv.castAnt hcast_out (.contrL χ (TFODeriv.castAnt hcast_in d'''))⟩
      | contrR χ d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        rcases ih d'.height (by omega) (k + 1) (Γ := Γ) d' le_rfl with ⟨d''⟩
        exact ⟨.contrR χ d''⟩
      | @negL A Γ₀ Δ₀ d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.neg A) ≠ ψ₂ := fun h ↦ by rw [← h] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        rcases ih d'.height (by omega) (k + 1) (Γ := Γ') d' le_rfl with ⟨d''⟩
        exact ⟨TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) (.negL d'')⟩
      | @negR A Γ₀ Δ₀ d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        let d'' :=
          TFODeriv.castAnt (Multiset.add_cons A (Multiset.replicate (k + 1) ψ₂) Γ).symm d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ Γ) (Δ := Δ₀) d'' le_rfl with ⟨d'''⟩
        exact ⟨.negR (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d''')⟩
      | @andL A B Γ₀ Δ₀ d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.and A B) ≠ ψ₂ := fun h ↦ by rw [← h] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        let d'' : TFODeriv spec ⟨Multiset.replicate (k + 1) ψ₂ + (A ::ₘ B ::ₘ Γ'), Δ⟩ :=
          TFODeriv.castAnt (by rw [Multiset.add_cons, Multiset.add_cons]) d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ B ::ₘ Γ') (Δ := Δ) d'' le_rfl with ⟨d'''⟩
        have hcast_in : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (A ::ₘ B ::ₘ Γ') =
            A ::ₘ B ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        have hcast_out : .and A B ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') =
            .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (.and A B ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        exact ⟨TFODeriv.castAnt hcast_out (.andL (TFODeriv.castAnt hcast_in d'''))⟩
      | andR d₁' d₂' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        rcases ih d₁'.height (by omega) (k + 1) (Γ := Γ) d₁' le_rfl with ⟨d₁''⟩
        rcases ih d₂'.height (by omega) (k + 1) (Γ := Γ) d₂' le_rfl with ⟨d₂''⟩
        exact ⟨.andR d₁'' d₂''⟩
      | @orL A B Γ₀ Δ₀ d₁' d₂' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.or A B) ≠ ψ₂ := fun h ↦ by rw [← h] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        let d₁'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d₁'
        let d₂'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d₂'
        rcases ih d₁''.height (by simp only [d₁'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ Γ') (Δ := Δ) d₁'' le_rfl with ⟨d₁'''⟩
        rcases ih d₂''.height (by simp only [d₂'', height_castAnt]; omega) (k + 1)
          (Γ := B ::ₘ Γ') (Δ := Δ) d₂'' le_rfl with ⟨d₂'''⟩
        have hcast_in₁ : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (A ::ₘ Γ') =
            A ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        have hcast_in₂ : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (B ::ₘ Γ') =
            B ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        have hcast_out : .or A B ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') =
            .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (.or A B ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        exact ⟨TFODeriv.castAnt hcast_out
          (.orL (TFODeriv.castAnt hcast_in₁ d₁''') (TFODeriv.castAnt hcast_in₂ d₂'''))⟩
      | orR d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        rcases ih d'.height (by omega) (k + 1) (Γ := Γ) d' le_rfl with ⟨d''⟩
        exact ⟨.orR d''⟩
      | @impL A B Γ₀ Δ₀ d₁' d₂' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.imp A B) ≠ ψ₂ := fun h ↦ by rw [← h] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        let d₂'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d₂'
        rcases ih d₁'.height (by omega) (k + 1) (Γ := Γ') d₁' le_rfl with ⟨d₁'''⟩
        rcases ih d₂''.height (by simp only [d₂'', height_castAnt]; omega) (k + 1)
          (Γ := B ::ₘ Γ') (Δ := Δ) d₂'' le_rfl with ⟨d₂'''⟩
        exact ⟨TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.impL d₁'''
            (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₂'''))⟩
      | @impR A B Γ₀ Δ₀ d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        let d'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ Γ) (Δ := B ::ₘ Δ₀) d'' le_rfl with ⟨d'''⟩
        exact ⟨.impR (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d''')⟩
      | @iffL A B Γ₀ Δ₀ d₁' d₂' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.iff A B) ≠ ψ₂ := fun h ↦ by rw [← h] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        let d₂'' : TFODeriv spec ⟨Multiset.replicate (k + 1) ψ₂ + (A ::ₘ B ::ₘ Γ'), Δ⟩ :=
          TFODeriv.castAnt (by rw [Multiset.add_cons, Multiset.add_cons]) d₂'
        rcases ih d₁'.height (by omega) (k + 1) (Γ := Γ') d₁' le_rfl with ⟨d₁'''⟩
        rcases ih d₂''.height (by simp only [d₂'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ B ::ₘ Γ') (Δ := Δ) d₂'' le_rfl with ⟨d₂'''⟩
        exact ⟨TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.iffL d₁'''
            (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₂'''))⟩
      | @iffR A B Γ₀ Δ₀ d₁' d₂' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        let d₁'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d₁'
        let d₂'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d₂'
        rcases ih d₁''.height (by simp only [d₁'', height_castAnt]; omega) (k + 1)
          (Γ := A ::ₘ Γ) (Δ := B ::ₘ Δ₀) d₁'' le_rfl with ⟨d₁'''⟩
        rcases ih d₂''.height (by simp only [d₂'', height_castAnt]; omega) (k + 1)
          (Γ := B ::ₘ Γ) (Δ := A ::ₘ Δ₀) d₂'' le_rfl with ⟨d₂'''⟩
        exact ⟨.iffR
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₁''')
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₂''')⟩
      | @allL _ y u hu hp A Γ₀ Δ₀ d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.all y A) ≠ ψ₂ := fun h' ↦ by rw [← h'] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        let d'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := instBVarFormula y u A ::ₘ Γ') (Δ := Δ) d'' le_rfl with ⟨d'''⟩
        have hcast_in : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (instBVarFormula y u A ::ₘ Γ') =
            instBVarFormula y u A ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        have hcast_out : .all y A ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') =
            .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (.all y A ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        exact ⟨TFODeriv.castAnt hcast_out
          (.allL (φ := A) ‹_› y u hu hp (TFODeriv.castAnt hcast_in d'''))⟩
      | @allR _ y a A Γ₀ Δ₀ hfresh d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        simp only [Finset.mem_union, not_or] at hfresh
        let S := paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ₀ ∪
          paramsFormula A ∪ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula φ
        let c := freshParam S
        have hc : c ∉ S := freshParam_not_mem S
        simp only [S, Finset.mem_union, not_or] at hc
        rcases subst_fresh_cast hclosed
          (Multiset.replicate (k + 1) ψ₂ + Γ) (instBVarFormula y (.param c) A ::ₘ Δ₀) d' a c
          (by simp only [substParamMultiset_not_mem hfresh.1.1])
          (by simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.2,
            substParamFormula_instBVar_fresh hfresh.2]) with ⟨dc, hht⟩
        rcases ih dc.height (by omega) (k + 1) (Γ := Γ) dc le_rfl with ⟨d''⟩
        have hfr' : c ∉ paramsMultiset (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ) ∪ paramsMultiset Δ₀ ∪
            paramsFormula A := by
          simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
          exact ⟨⟨⟨not_mem_params_eq hc.1.1.2 hc.1.2,
            ⟨not_mem_params_instBVar hc.2 hc.1.1.2, hc.1.1.1.1.1.2⟩⟩,
            hc.1.1.1.1.2⟩, hc.1.1.1.2⟩
        exact ⟨.allR ‹_› y c hfr' d''⟩
      | @exL _ y a A Γ₀ Δ₀ hfresh d' =>
        obtain ⟨heqΓ, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        have hne : (TFOFormula.ex y A) ≠ ψ₂ := fun h' ↦ by rw [← h'] at hatom₂; exact hatom₂
        obtain ⟨Γ', rfl, rfl⟩ := extract_non_target_ant hne heqΓ
        simp only [Finset.mem_union, not_or] at hfresh
        let S := paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ') ∪ paramsMultiset Δ ∪
          paramsFormula A ∪ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula φ
        let c := freshParam S
        have hc : c ∉ S := freshParam_not_mem S
        simp only [S, Finset.mem_union, not_or] at hc
        rcases subst_fresh_cast hclosed
          (Multiset.replicate (k + 1) ψ₂ + (instBVarFormula y (.param c) A ::ₘ Γ')) Δ d' a c
          (by
            simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1,
              substParamFormula_instBVar_fresh hfresh.2]
            simp only [← Multiset.singleton_add]; ac_rfl)
          (by simp only [substParamMultiset_not_mem hfresh.1.2]) with ⟨dc', hht⟩
        rcases ih dc'.height (by omega) (k + 1)
          (Γ := instBVarFormula y (.param c) A ::ₘ Γ') (Δ := Δ) dc' le_rfl with ⟨d''⟩
        have hfr' : c ∉ paramsMultiset (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') ∪
            paramsMultiset Δ ∪ paramsFormula A := by
          simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
          exact ⟨⟨⟨not_mem_params_eq hc.1.1.2 hc.1.2,
            ⟨not_mem_params_instBVar hc.2 hc.1.1.2, hc.1.1.1.1.1.2⟩⟩,
            hc.1.1.1.1.2⟩, hc.1.1.1.2⟩
        have hcast_in : .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (instBVarFormula y (.param c) A ::ₘ Γ') =
            instBVarFormula y (.param c) A ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        have hcast_out : .ex y A ::ₘ (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ') =
            .eq t₁ t₂ ::ₘ ψ₁ ::ₘ (.ex y A ::ₘ Γ') := by
          simp only [← Multiset.singleton_add]; ac_rfl
        exact ⟨TFODeriv.castAnt hcast_out
          (.exL ‹_› y c hfr' (TFODeriv.castAnt hcast_in d''))⟩
      | exR h y u hu hp d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        rcases ih d'.height (by omega) (k + 1) (Γ := Γ) d' le_rfl with ⟨d''⟩
        exact ⟨.exR h y u hu hp d''⟩
      | ref h u hu d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        let d'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := .eq u u ::ₘ Γ) (Δ := Δ) d'' le_rfl with ⟨d'''⟩
        exact ⟨.ref h u hu
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d''')⟩
      | refPrime h _ _ => simp [hrefP] at h
      | twoLL h y u₁ u₂ hu₁ hu₂ hat d₁' d₂' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        rcases ih d₁'.height (by omega) (k + 1) (Γ := Γ) d₁' le_rfl with ⟨d₁''⟩
        rcases ih d₂'.height (by omega) (k + 1) (Γ := Γ) d₂' le_rfl with ⟨d₂''⟩
        exact ⟨.twoLL h y u₁ u₂ hu₁ hu₂ hat d₁'' d₂''⟩
      | twoLLRestricted h _ _ _ _ _ _ _ _ => simp [h2llr] at h
      | oneLL h _ _ _ _ _ _ _ => simp [h1ll] at h
      | @ext _ y a A B htA htB Γ₀ Δ₀ hfresh d₁' d₂' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        simp only [Finset.mem_union, not_or] at hfresh
        let S := paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ₀ ∪
          paramsFormula A ∪ paramsFormula B ∪ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula φ
        let c := freshParam S
        have hc : c ∉ S := freshParam_not_mem S
        simp only [S, Finset.mem_union, not_or] at hc
        rcases subst_fresh_cast hclosed
          (Multiset.replicate (k + 1) ψ₂ + (instBVarFormula y (.param c) A ::ₘ Γ))
          (instBVarFormula y (.param c) B ::ₘ Δ₀) d₁' a c
          (by
            simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1.1,
              substParamFormula_instBVar_fresh hfresh.1.2]
            simp only [← Multiset.singleton_add]; ac_rfl)
          (by simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1.2,
            substParamFormula_instBVar_fresh hfresh.2]) with ⟨d₁c, hht₁⟩
        rcases subst_fresh_cast hclosed
          (Multiset.replicate (k + 1) ψ₂ + (instBVarFormula y (.param c) B ::ₘ Γ))
          (instBVarFormula y (.param c) A ::ₘ Δ₀) d₂' a c
          (by
            simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1.1,
              substParamFormula_instBVar_fresh hfresh.2]
            simp only [← Multiset.singleton_add]; ac_rfl)
          (by simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1.2,
            substParamFormula_instBVar_fresh hfresh.1.2]) with ⟨d₂c, hht₂⟩
        rcases ih d₁c.height (by omega) (k + 1)
          (Γ := instBVarFormula y (.param c) A ::ₘ Γ)
          (Δ := instBVarFormula y (.param c) B ::ₘ Δ₀) d₁c le_rfl with ⟨d₁''⟩
        rcases ih d₂c.height (by omega) (k + 1)
          (Γ := instBVarFormula y (.param c) B ::ₘ Γ)
          (Δ := instBVarFormula y (.param c) A ::ₘ Δ₀) d₂c le_rfl with ⟨d₂''⟩
        have hfr' : c ∉ paramsMultiset (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ) ∪ paramsMultiset Δ₀ ∪
            paramsFormula A ∪ paramsFormula B := by
          simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
          exact ⟨⟨⟨⟨not_mem_params_eq hc.1.1.2 hc.1.2,
            ⟨not_mem_params_instBVar hc.2 hc.1.1.2, hc.1.1.1.1.1.1.2⟩⟩,
            hc.1.1.1.1.1.2⟩, hc.1.1.1.1.2⟩, hc.1.1.1.2⟩
        exact ⟨.ext ‹_› y c htA htB hfr'
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₁'')
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₂'')⟩
      | av h y z ht₁ ht₂ ha d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        let d'' := TFODeriv.castAnt (Multiset.add_cons _ _ _).symm d'
        rcases ih d''.height (by simp only [d'', height_castAnt]; omega) (k + 1)
          (Γ := .eq (.tfo y _) (.tfo z _) ::ₘ Γ) (Δ := Δ) d'' le_rfl with ⟨d'''⟩
        exact ⟨.av h y z ht₁ ht₂ ha
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d''')⟩
      | @extAV _ y z a b A B htA htB Γ₀ Δ₀ hab hfa hfb d₁' d₂' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change max d₁'.height d₂'.height + 1 ≤ n at hhgt
        rcases extAV_rename_fresh hclosed x t₁ t₂ φ ψ₂ y z a b A B Γ Δ₀ k hab hfa hfb d₁' d₂'
          with ⟨ca, cb, d₁ab, d₂ab, hht₁ab, hht₂ab, hcab, hfa', hfb'⟩
        rcases ih d₁ab.height (by omega) (k + 1)
          (Γ := .eq (.param ca) (.param cb) ::ₘ instBVarFormula y (.param ca) A ::ₘ Γ)
          (Δ := instBVarFormula z (.param cb) B ::ₘ Δ₀) d₁ab le_rfl with ⟨d₁''⟩
        rcases ih d₂ab.height (by omega) (k + 1)
          (Γ := .eq (.param ca) (.param cb) ::ₘ instBVarFormula z (.param cb) B ::ₘ Γ)
          (Δ := instBVarFormula y (.param ca) A ::ₘ Δ₀) d₂ab le_rfl with ⟨d₂''⟩
        exact ⟨.extAV ‹_› y z ca cb htA htB hcab hfa' hfb'
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₁'')
          (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) d₂'')⟩
      | @witnessParam _ a y A ht Γ₀ Δ hfresh d' =>
        obtain ⟨rfl, rfl⟩ := Sequent.mk.inj hs
        change d'.height + 1 ≤ n at hhgt
        simp only [Finset.mem_union, not_or] at hfresh
        let S := paramsMultiset (Multiset.replicate (k + 1) ψ₂ + Γ) ∪ paramsMultiset Δ ∪
          paramsFormula A ∪ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula φ
        let c := freshParam S
        have hc : c ∉ S := freshParam_not_mem S
        simp only [S, Finset.mem_union, not_or] at hc
        have ha_tfo : a ∉ paramsTerm (.tfo y A) := hfresh.2
        rcases subst_fresh_cast hclosed
          (Multiset.replicate (k + 1) ψ₂ + (.eq (.param c) (.tfo y A) ::ₘ Γ)) Δ d' a c
          (by
            simp only [substParamMultiset_cons, substParamMultiset_not_mem hfresh.1.1,
              substParamTerm_not_mem ha_tfo, substParamFormula_eq_apply,
              substParamTerm_param_eq]
            simp only [← Multiset.singleton_add]; ac_rfl)
          (by simp only [substParamMultiset_not_mem hfresh.1.2]) with ⟨dc', hht⟩
        rcases ih dc'.height (by omega) (k + 1)
          (Γ := .eq (.param c) (.tfo y A) ::ₘ Γ) (Δ := Δ) dc' le_rfl with ⟨d''⟩
        have hfr' : c ∉ paramsMultiset (.eq t₁ t₂ ::ₘ ψ₁ ::ₘ Γ) ∪ paramsMultiset Δ ∪
            paramsFormula A := by
          simp only [paramsMultiset_cons, paramsMultiset_add, Finset.mem_union, not_or] at hc ⊢
          exact ⟨⟨⟨not_mem_params_eq hc.1.1.2 hc.1.2,
            ⟨not_mem_params_instBVar hc.2 hc.1.1.2, hc.1.1.1.1.1.2⟩⟩,
            hc.1.1.1.1.2⟩, hc.1.1.1.2⟩
        exact ⟨.witnessParam ‹_› c y ht hfr' (TFODeriv.castAnt
          (by simp only [← Multiset.singleton_add]; ac_rfl) d'')⟩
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

private theorem oneLL_elim_cutFree {spec : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec)
    (hcut : spec.allowCut = false) (hex : spec.extraAxioms = ∅)
    (hrefP : spec.hasRefPrime = false) (h1ll : spec.has1LL = false)
    (h2ll : spec.has2LL = true) (hclosed : ParamSubstClosed spec)
    (h2llr : spec.has2LLRestricted = false)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {φ : TFOFormula P ar} (hatom : IsAtomic φ) {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨instBVarFormula x t₂ φ ::ₘ Γ, Δ⟩) :
    Proves spec ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩ :=
  oneLL_elim_cutFree_aux hbase hcut hex hrefP h1ll h2ll hclosed h2llr x t₁ t₂ ht₁ ht₂
    hatom d.height 1
    (TFODeriv.castAnt (by rw [Multiset.replicate_one, Multiset.singleton_add]) d)
    (by rw [height_castAnt])

/-- Cut-free admissibility of `(1LL)` in `GS` (`main.tex`, lines 522–540). -/
theorem gs_oneLL_cutFree_iff_gs_cutFree (s : Sequent P ar) :
    CutFreeProves (GSOneLL (P := P) (ar := ar)) s ↔
      CutFreeProves (GS (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (hcut := by intro h; nomatch h)
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ hc {_ _} ih ↦ by
        rcases ih with ⟨d'⟩
        exact oneLL_elim_cutFree isBasicSTheorySpec_rfl rfl rfl rfl rfl rfl
          gs_cutFree_paramSubstClosed rfl x t₁ t₂ ht₁ ht₂ hc.1 d'),
   lift_gs_variant (hcut := by intro h; nomatch h)
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)⟩

/-- Cut-free admissibility of `(1LL)` in `GS'` (`main.tex`, lines 522–540). -/
theorem gs'_oneLL_cutFree_iff_gs'_cutFree (s : Sequent P ar) :
    CutFreeProves (GS'OneLL (P := P) (ar := ar)) s ↔
      CutFreeProves (GS' (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (hcut := by intro h; nomatch h)
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)
      (h1llC := fun _ x t₁ t₂ ht₁ ht₂ φ hc {_ _} ih ↦ by
        rcases ih with ⟨d'⟩
        exact oneLL_elim_cutFree isBasicSTheorySpec_rfl rfl rfl rfl rfl rfl
          gs'_cutFree_paramSubstClosed rfl x t₁ t₂ ht₁ ht₂ hc.1 d'),
   lift_gs_variant (hcut := by intro h; nomatch h)
      (hrefC := fun _ t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref rfl t ht d'⟩)⟩

private theorem param_eq_symm_of_refPrime {spec : CalcSpec P ar}
    (hrefP : spec.hasRefPrime = true) (h2ll : spec.has2LL = true) (a b : ℕ) :
    Proves spec ⟨{.eq (.param a) (.param b)}, {.eq (.param b) (.param a)}⟩ := by
  have d₀ : TFODeriv spec ⟨{.eq (.param a) (.param b), .eq (.param a) (.param a)},
      {.eq (.param b) (.param a)}⟩ :=
    .twoLL h2ll 0 (.param a) (.param b) (locallyClosedTerm_param a) (locallyClosedTerm_param b)
      (isAtomic_eq (.bvar 0) (.param a))
      (.ax (spec := spec) (TFOFormula.eq (TFOTerm.param a) (TFOTerm.param b))
        {TFOFormula.eq (TFOTerm.param a) (TFOTerm.param a)} 0)
      (TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.ax (spec := spec) (.eq (.param a) (.param a)) {.eq (.param a) (.param b)} 0))
  exact ⟨.refPrime hrefP a (TFODeriv.castAnt (Multiset.pair_comm _ _) d₀)⟩

private theorem leibniz_law_param_of_refPrime {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hrefP : spec.hasRefPrime = true)
    (h2ll : spec.has2LL = true) (hcut : spec.allowCut = true)
    (x a b : ℕ) (φ : TFOFormula P ar) :
    Proves spec ⟨{.eq (.param a) (.param b), instBVarFormula x (.param a) φ},
      {instBVarFormula x (.param b) φ}⟩ ∧
    Proves spec ⟨{.eq (.param a) (.param b), instBVarFormula x (.param b) φ},
      {instBVarFormula x (.param a) φ}⟩ := by
  suffices hgen : ∀ (n : ℕ) (x a b : ℕ) (φ : TFOFormula P ar), degreeFormula φ ≤ n →
      Proves spec ⟨{.eq (.param a) (.param b), instBVarFormula x (.param a) φ},
        {instBVarFormula x (.param b) φ}⟩ by
    refine ⟨hgen (degreeFormula φ) x a b φ le_rfl, ?_⟩
    rcases param_eq_symm_of_refPrime hrefP h2ll a b with ⟨dsym⟩
    rcases hgen (degreeFormula φ) x b a φ le_rfl with ⟨d₂₁⟩
    have c := TFODeriv.cut hcut dsym d₂₁; simp only [zero_add] at c
    exact ⟨c⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x a b φ hdeg
    have atom (hat : IsAtomic φ) :
        Proves spec ⟨{.eq (.param a) (.param b), instBVarFormula x (.param a) φ},
          {instBVarFormula x (.param b) φ}⟩ :=
      ⟨.twoLL h2ll x (.param a) (.param b) (locallyClosedTerm_param a) (locallyClosedTerm_param b)
        hat (.ax _ _ _) (TFODeriv.castAnt (Multiset.pair_comm _ _) (.ax _ _ _))⟩
    cases φ with
    | pred p args => exact atom (isAtomic_pred p args)
    | eq s₁ s₂ => exact atom (isAtomic_eq s₁ s₂)
    | neg ψ =>
      change degreeFormula ψ + 1 ≤ n at hdeg
      rcases param_eq_symm_of_refPrime hrefP h2ll a b with ⟨dsym⟩
      rcases ih (degreeFormula ψ) (by omega) x b a ψ le_rfl with ⟨d₂₁⟩
      have d₂₁' := TFODeriv.cut hcut dsym d₂₁; simp only [zero_add] at d₂₁'
      exact ⟨.negR (TFODeriv.castAnt (mset_perm_ab_c _ _ _)
        (.negL (TFODeriv.castAnt
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]) d₂₁')))⟩
    | and ψ₁ ψ₂ =>
      change max (degreeFormula ψ₁) (degreeFormula ψ₂) + 1 ≤ n at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) x a b ψ₁ le_rfl with ⟨d₁⟩
      rcases ih (degreeFormula ψ₂) (by omega) x a b ψ₂ le_rfl with ⟨d₂⟩
      have d₁' : TFODeriv spec ⟨instBVarFormula x (.param a) ψ₁ ::ₘ
          instBVarFormula x (.param a) ψ₂ ::ₘ {.eq (.param a) (.param b)},
          {instBVarFormula x (.param b) ψ₁}⟩ :=
        TFODeriv.castAnt (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (.weakL (instBVarFormula x (.param a) ψ₂) d₁)
      have d₂' : TFODeriv spec ⟨instBVarFormula x (.param a) ψ₁ ::ₘ
          instBVarFormula x (.param a) ψ₂ ::ₘ {.eq (.param a) (.param b)},
          {instBVarFormula x (.param b) ψ₂}⟩ :=
        TFODeriv.castAnt (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (.weakL (instBVarFormula x (.param a) ψ₁) d₂)
      exact ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) (.andL (.andR d₁' d₂'))⟩
    | or ψ₁ ψ₂ =>
      change max (degreeFormula ψ₁) (degreeFormula ψ₂) + 1 ≤ n at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) x a b ψ₁ le_rfl with ⟨d₁⟩
      rcases ih (degreeFormula ψ₂) (by omega) x a b ψ₂ le_rfl with ⟨d₂⟩
      exact ⟨.orR (TFODeriv.castAnt (Multiset.pair_comm _ _) (.orL
        (TFODeriv.castAnt (Multiset.pair_comm _ _)
          (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d₁)))
        (TFODeriv.castAnt (Multiset.pair_comm _ _) (.weakR _ d₂))))⟩
    | imp ψ₁ ψ₂ =>
      change max (degreeFormula ψ₁) (degreeFormula ψ₂) + 1 ≤ n at hdeg
      rcases param_eq_symm_of_refPrime hrefP h2ll a b with ⟨dsym⟩
      rcases ih (degreeFormula ψ₁) (by omega) x b a ψ₁ le_rfl with ⟨d₂₁_raw⟩
      have d₂₁ := TFODeriv.cut hcut dsym d₂₁_raw; simp only [zero_add] at d₂₁
      rcases ih (degreeFormula ψ₂) (by omega) x a b ψ₂ le_rfl with ⟨d₁₂⟩
      have d₂₁' : TFODeriv spec ⟨{instBVarFormula x (.param b) ψ₁, .eq (.param a) (.param b)},
          {instBVarFormula x (.param a) ψ₁, instBVarFormula x (.param b) ψ₂}⟩ :=
        TFODeriv.castAnt (Multiset.pair_comm _ _)
          (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d₂₁))
      have d₁₂' : TFODeriv spec ⟨instBVarFormula x (.param a) ψ₂ ::ₘ
          {.eq (.param a) (.param b), instBVarFormula x (.param b) ψ₁},
          {instBVarFormula x (.param b) ψ₂}⟩ :=
        TFODeriv.castAnt (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (.weakL (instBVarFormula x (.param b) ψ₁) d₁₂)
      exact ⟨.impR (TFODeriv.castAnt (mset_perm_ab_c _ _ _)
        (.impL (TFODeriv.castAnt (Multiset.pair_comm _ _) d₂₁') d₁₂'))⟩
    | iff ψ₁ ψ₂ =>
      change max (degreeFormula ψ₁) (degreeFormula ψ₂) + 1 ≤ n at hdeg
      rcases param_eq_symm_of_refPrime hrefP h2ll a b with ⟨dsym⟩
      rcases ih (degreeFormula ψ₁) (by omega) x a b ψ₁ le_rfl with ⟨d₁₂a⟩
      rcases ih (degreeFormula ψ₁) (by omega) x b a ψ₁ le_rfl with ⟨d₂₁a_raw⟩
      have d₂₁a := TFODeriv.cut hcut dsym d₂₁a_raw; simp only [zero_add] at d₂₁a
      rcases ih (degreeFormula ψ₂) (by omega) x a b ψ₂ le_rfl with ⟨d₁₂b⟩
      rcases ih (degreeFormula ψ₂) (by omega) x b a ψ₂ le_rfl with ⟨d₂₁b_raw⟩
      have d₂₁b := TFODeriv.cut hcut dsym d₂₁b_raw; simp only [zero_add] at d₂₁b
      have hcastL : ∀ χ₁ χ₂ χ₃ χ₄ : TFOFormula P ar,
          χ₁ ::ₘ χ₂ ::ₘ ({.eq (.param a) (.param b), χ₃} : Multiset (TFOFormula P ar)) =
            χ₁ ::ₘ χ₃ ::ₘ ({.eq (.param a) (.param b), χ₂} : Multiset (TFOFormula P ar)) :=
        fun χ₁ χ₂ χ₃ χ₄ ↦ by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      let d₂₁a' := TFODeriv.castAnt
        (by rw [Multiset.singleton_add])
        (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.weakR (instBVarFormula x (.param b) ψ₂)
            (.weakR (instBVarFormula x (.param a) ψ₂) d₂₁a)))
      let d₁₂b' := TFODeriv.castAnt (hcastL _ _ _ (instBVarFormula x (.param b) ψ₂))
        (.weakL (instBVarFormula x (.param a) ψ₁)
          (.weakL (instBVarFormula x (.param b) ψ₁) d₁₂b))
      let d₂₁b' := TFODeriv.castAnt
        (by rw [Multiset.singleton_add])
        (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.weakR (instBVarFormula x (.param b) ψ₁)
            (.weakR (instBVarFormula x (.param a) ψ₁) d₂₁b)))
      let d₁₂a' := TFODeriv.castAnt (hcastL _ _ _ (instBVarFormula x (.param b) ψ₁))
        (.weakL (instBVarFormula x (.param a) ψ₂)
          (.weakL (instBVarFormula x (.param b) ψ₂) d₁₂a))
      exact ⟨.iffR
        (TFODeriv.castAnt (mset_perm_ab_c _ _ _) (.iffL d₂₁a' d₁₂b'))
        (TFODeriv.castAnt (mset_perm_ab_c _ _ _)
          (.iffL d₂₁b' (TFODeriv.castAnt (Multiset.cons_swap _ _ _) d₁₂a')))⟩
    | all y ψ =>
      by_cases hyx : y = x
      · subst hyx; rw [instBVarFormula_all_eq, instBVarFormula_all_eq]
        exact ⟨.weakL (.eq (.param a) (.param b)) (.ax (spec := spec) (.all y ψ) 0 0)⟩
      · change degreeFormula ψ + 1 ≤ n at hdeg
        let c := freshParam (paramsFormula ψ ∪ {a, b})
        have hc := freshParam_not_mem (paramsFormula ψ ∪ {a, b})
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        rcases ih _ (by rw [degreeFormula_instBVar_param]; omega)
          x a b (instBVarFormula y (.param c) ψ) le_rfl with ⟨d₁₂⟩
        rw [← instBVarFormula_comm hyx (locallyClosedTerm_param c)
              (locallyClosedTerm_param a) ψ,
            ← instBVarFormula_comm hyx (locallyClosedTerm_param c)
              (locallyClosedTerm_param b) ψ] at d₁₂
        have hfr : c ∉ paramsMultiset ({.eq (.param a) (.param b),
            .all y (instBVarFormula x (.param a) ψ)} : Multiset (TFOFormula P ar)) ∪
            paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x (.param b) ψ) := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨not_mem_params_pair
            (not_mem_params_eq (by intro h; exact hc.2.1 (Finset.mem_singleton.mp h))
              (by intro h; exact hc.2.2 (Finset.mem_singleton.mp h)))
            (not_mem_params_instBVar hc.1
              (by intro h; exact hc.2.1 (Finset.mem_singleton.mp h))), by simp⟩,
            not_mem_params_instBVar hc.1
              (by intro h; exact hc.2.2 (Finset.mem_singleton.mp h))⟩
        rw [instBVarFormula_all_ne hyx, instBVarFormula_all_ne hyx]
        exact ⟨.allR hfree y c hfr (TFODeriv.castAnt (Multiset.pair_comm _ _)
          (.allL hfree y (.param c) (locallyClosedTerm_param c)
            (fun _ ↦ trivial) (TFODeriv.castAnt (Multiset.pair_comm _ _) d₁₂)))⟩
    | ex y ψ =>
      by_cases hyx : y = x
      · subst hyx; rw [instBVarFormula_ex_eq, instBVarFormula_ex_eq]
        exact ⟨.weakL (.eq (.param a) (.param b)) (.ax (spec := spec) (.ex y ψ) 0 0)⟩
      · change degreeFormula ψ + 1 ≤ n at hdeg
        let c := freshParam (paramsFormula ψ ∪ {a, b})
        have hc := freshParam_not_mem (paramsFormula ψ ∪ {a, b})
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        rcases ih _ (by rw [degreeFormula_instBVar_param]; omega)
          x a b (instBVarFormula y (.param c) ψ) le_rfl with ⟨d₁₂⟩
        rw [← instBVarFormula_comm hyx (locallyClosedTerm_param c)
              (locallyClosedTerm_param a) ψ,
            ← instBVarFormula_comm hyx (locallyClosedTerm_param c)
              (locallyClosedTerm_param b) ψ] at d₁₂
        have hfr : c ∉ paramsMultiset ({.eq (.param a) (.param b)} :
            Multiset (TFOFormula P ar)) ∪
            paramsMultiset ({.ex y (instBVarFormula x (.param b) ψ)} :
              Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x (.param a) ψ) := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨not_mem_params_singleton
            (not_mem_params_eq (by intro h; exact hc.2.1 (Finset.mem_singleton.mp h))
              (by intro h; exact hc.2.2 (Finset.mem_singleton.mp h))),
            not_mem_params_singleton (not_mem_params_instBVar hc.1
              (by intro h; exact hc.2.2 (Finset.mem_singleton.mp h)))⟩,
            not_mem_params_instBVar hc.1
              (by intro h; exact hc.2.1 (Finset.mem_singleton.mp h))⟩
        rw [instBVarFormula_ex_ne hyx, instBVarFormula_ex_ne hyx]
        exact ⟨TFODeriv.castAnt (Multiset.pair_comm _ _)
          (.exL hfree y c hfr
            (.exR hfree y (.param c) (locallyClosedTerm_param c)
              (fun _ ↦ trivial) (TFODeriv.castAnt (Multiset.pair_comm _ _) d₁₂)))⟩

/-- Reflexivity `⇒ t = t` is provable cut-free in `GSRefPrime` (`main.tex`, line 552). -/
theorem refl_eq_in_gs_refPrime (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    Proves (GSRefPrime (P := P) (ar := ar)) ⟨0, {.eq t t}⟩ := by
  cases t with
  | bvar z => rw [locallyClosedTerm_def] at ht; change ({z} : Finset ℕ) = ∅ at ht; simp at ht
  | param b => exact ⟨.refPrime rfl b (.ax (.eq (.param b) (.param b)) 0 0)⟩
  | tfo x φ =>
    let a := freshParam (paramsFormula φ)
    exact ⟨.ext rfl x a ht ht (by simpa using freshParam_not_mem (paramsFormula φ))
      (.ax _ 0 0) (.ax _ 0 0)⟩

/-- Reflexivity `⇒ t = t` is provable cut-free in `GS'RefPrime` (`main.tex`, line 552). -/
theorem refl_eq_in_gs'_refPrime (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    Proves (GS'RefPrime (P := P) (ar := ar)) ⟨0, {.eq t t}⟩ := by
  cases t with
  | bvar z => rw [locallyClosedTerm_def] at ht; change ({z} : Finset ℕ) = ∅ at ht; simp at ht
  | param b => exact ⟨.refPrime rfl b (.ax (.eq (.param b) (.param b)) 0 0)⟩
  | tfo x φ =>
    let a := freshParam (paramsFormula φ)
    have ha : a ∉ paramsFormula φ := freshParam_not_mem (paramsFormula φ)
    let b := freshParam (paramsFormula φ ∪ {a})
    have hb : b ∉ paramsFormula φ ∪ {a} := freshParam_not_mem (paramsFormula φ ∪ {a})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
    rcases leibniz_law_param_of_refPrime (spec := GS'RefPrime (P := P) (ar := ar))
      rfl rfl rfl rfl x a b φ with ⟨⟨dll₁⟩, ⟨dll₂⟩⟩
    exact ⟨.extAV rfl x x a b ht ht (Ne.symm hb.2) (by simp [ha]) (by simp [hb.1]) dll₁ dll₂⟩

/-- Replacing `(Ref)` by `(Ref')` in `GS` preserves provability (`main.tex`, line 542). -/
theorem gs_refPrime_iff_gs (s : Sequent P ar) :
    Proves (GSRefPrime (P := P) (ar := ar)) s ↔ Proves (GS (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (hrefPC := fun _ b {_ _} ih ↦ by
     rcases ih with ⟨d'⟩; exact ⟨.ref rfl (.param b) (locallyClosedTerm_param b) d'⟩),
   lift_gs_variant (hrefC := fun _ t ht {_ _} ih ↦ by
     rcases ih with ⟨d'⟩; rcases refl_eq_in_gs_refPrime t ht with ⟨dr⟩
     exact ⟨TFODeriv.castAnt (zero_add _)
       (TFODeriv.castSuc (zero_add _) (TFODeriv.cut rfl dr d'))⟩)⟩

/-- Replacing `(Ref)` by `(Ref')` in `GS'` preserves provability (`main.tex`, line 542). -/
theorem gs'_refPrime_iff_gs' (s : Sequent P ar) :
    Proves (GS'RefPrime (P := P) (ar := ar)) s ↔ Proves (GS' (P := P) (ar := ar)) s :=
  ⟨lift_gs_variant (hrefPC := fun _ b {_ _} ih ↦ by
     rcases ih with ⟨d'⟩; exact ⟨.ref rfl (.param b) (locallyClosedTerm_param b) d'⟩),
   lift_gs_variant (hrefC := fun _ t ht {_ _} ih ↦ by
     rcases ih with ⟨d'⟩; rcases refl_eq_in_gs'_refPrime t ht with ⟨dr⟩
     exact ⟨TFODeriv.castAnt (zero_add _)
       (TFODeriv.castSuc (zero_add _) (TFODeriv.cut rfl dr d'))⟩)⟩

end STheoryEquiv

end Papers.arxiv_2412_01414
