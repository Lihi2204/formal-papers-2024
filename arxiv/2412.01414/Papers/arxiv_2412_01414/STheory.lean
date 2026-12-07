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

import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2412_01414.ParamSubst

/-!
# Sequent Calculi, Theorem 1, and Lemma 1 for S-Theory (`Section 3`, `Section 3.1`)

This module formalizes the core S-theory principles, sequent calculi, Theorem 1, and Lemma 1 of
Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming
Operators"* (`arXiv:2412.01414`, `main.tex`, lines 290–553):

1. **Axioms and Principles of S-Theory** (lines 297–314, 375–386):
   extensionality `EXT` (`extFormula`), alphabetic variance `AV` (`avFormula`), and combined
   `EXTAV` (`extAVFormula`, `extAVFormulaDirect`, `extAVFormula_iff_direct`). Definite-description
   axioms (Rosser, Da Costa) and weak Russellian principles (`wEXT`, `wAV`) are formalized in
   `Papers.arxiv_2412_01414.DescriptionTheories`.
2. **Sequent Calculi for S-Theory** (lines 353–489, 522–553):
   `GCIExtAV`, `GCIExtAVCombined`, pure parameter-witness calculi `GS` and `GS'`, and
   proof-search variants `GSOneLL`, `GS'OneLL`, `GSRefPrime`, and `GS'RefPrime`, together
   with `ParamSubstClosed` instances (`gci_extAV_paramSubstClosed`,
   `gci_extAVCombined_paramSubstClosed`, `gs_paramSubstClosed`, `gs'_paramSubstClosed`,
   `gs_cutFree_paramSubstClosed`, `gs'_cutFree_paramSubstClosed`).
3. **Theorem 1** (line 387): equivalence of `GCI + {(Ext), (AV)}` (`GCIExtAV`) and
   `GCI + {(ExtAV)}` (`GCIExtAVCombined`) with their axiomatic formulations
   (`theorem_1_gci_extAV`, `theorem_1_gci_extAVCombined`), as well as deductive equivalence
   between `GCIExtAV` and `GCIExtAVCombined` (`gci_extAV_to_gci_extAVCombined`,
   `gci_extAVCombined_to_gci_extAV`).
4. **Lemma 1** (line 490): full Leibniz's Law (`lemma_1_1_gs`, `lemma_1_1_gs'`) and
   height-preserving parameter substitution (`lemma_1_2_gs`, `lemma_1_2_gs'`) for `GS` and `GS'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section STheory

variable {P : Type u} {ar : P → ℕ}

/-! ### Multiset Helpers, Bound-Variable Lemmas, and Unified Derivation Lifter -/

private def castSucAC {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ, Δ₁⟩)
    (h : Δ₁ = Δ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ, Δ₂⟩ := TFODeriv.castSuc h d

private noncomputable def ax_of_mem {spec : CalcSpec P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {ψ : TFOFormula P ar} (hΓ : ψ ∈ Γ) (hΔ : ψ ∈ Δ) : TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  exact TFODeriv.castAnt (Multiset.cons_erase hΓ)
    (TFODeriv.castSuc (Multiset.cons_erase hΔ) (.ax ψ (Γ.erase ψ) (Δ.erase ψ)))

private theorem mem_mset_1 {α : Type*} (a : α) (s : Multiset α) : a ∈ a ::ₘ s :=
  Multiset.mem_cons_self a s

private theorem mem_mset_single {α : Type*} (a : α) : a ∈ ({a} : Multiset α) :=
  Multiset.mem_singleton_self a

private theorem not_mem_params_singleton {a : ℕ} {φ : TFOFormula P ar} (h : a ∉ paramsFormula φ) :
    a ∉ paramsMultiset ({φ} : Multiset (TFOFormula P ar)) := by
  change a ∉ paramsMultiset (φ ::ₘ 0)
  rw [paramsMultiset_cons, paramsMultiset_zero, Finset.union_empty]; exact h

/-- List-indexed left weakening helper for `weakLMultiset`. -/
def weakLList {spec : CalcSpec P ar} :
    (l : List (TFOFormula P ar)) → {Γ Δ : Multiset (TFOFormula P ar)} →
      TFODeriv spec ⟨Γ, Δ⟩ → TFODeriv spec ⟨(l : Multiset (TFOFormula P ar)) + Γ, Δ⟩
  | [], _, _, d => TFODeriv.castAnt (by simp) d
  | φ :: l, _, _, d =>
    TFODeriv.castAnt (by rw [← Multiset.cons_coe, Multiset.cons_add]) (.weakL φ (weakLList l d))

/-- Left weakening by an entire multiset `M`. -/
noncomputable def weakLMultiset {spec : CalcSpec P ar} (M : Multiset (TFOFormula P ar))
    {Γ Δ : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨M + Γ, Δ⟩ :=
  TFODeriv.castAnt (by rw [Multiset.coe_toList]) (weakLList M.toList d)

/-- List-indexed right weakening helper for `weakRMultiset`. -/
def weakRList {spec : CalcSpec P ar} :
    (l : List (TFOFormula P ar)) → {Γ Δ : Multiset (TFOFormula P ar)} →
      TFODeriv spec ⟨Γ, Δ⟩ → TFODeriv spec ⟨Γ, (l : Multiset (TFOFormula P ar)) + Δ⟩
  | [], _, _, d => TFODeriv.castSuc (by simp) d
  | φ :: l, _, _, d =>
    TFODeriv.castSuc (by rw [← Multiset.cons_coe, Multiset.cons_add]) (.weakR φ (weakRList l d))

/-- Right weakening by an entire multiset `M`. -/
noncomputable def weakRMultiset {spec : CalcSpec P ar} (M : Multiset (TFOFormula P ar))
    {Γ Δ : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨Γ, M + Δ⟩ :=
  TFODeriv.castSuc (by rw [Multiset.coe_toList]) (weakRList M.toList d)

/-- List-indexed left contraction helper for `sContrLMultiset`. -/
def sContrLList {spec : CalcSpec P ar} :
    (l : List (TFOFormula P ar)) → {Γ Δ : Multiset (TFOFormula P ar)} →
      TFODeriv spec ⟨(l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) + Γ, Δ⟩ →
      TFODeriv spec ⟨(l : Multiset (TFOFormula P ar)) + Γ, Δ⟩
  | [], _, _, d => TFODeriv.castAnt (by simp) d
  | φ :: l, Γ, Δ, d =>
    have h1 : ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) +
        ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) + Γ =
        (l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) +
          (φ ::ₘ φ ::ₘ Γ) := by
      rw [← Multiset.cons_coe]; simp only [Multiset.cons_add, Multiset.add_cons]
    have h2 : (l : Multiset (TFOFormula P ar)) + (φ ::ₘ φ ::ₘ Γ) =
        φ ::ₘ φ ::ₘ ((l : Multiset (TFOFormula P ar)) + Γ) := by
      simp only [Multiset.add_cons]
    have h3 : φ ::ₘ ((l : Multiset (TFOFormula P ar)) + Γ) =
        ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) + Γ := by
      rw [← Multiset.cons_coe, Multiset.cons_add]
    TFODeriv.castAnt h3 (.contrL φ
      (TFODeriv.castAnt h2 (sContrLList (Γ := φ ::ₘ φ ::ₘ Γ) (Δ := Δ) l (TFODeriv.castAnt h1 d))))

/-- Left contraction of an arbitrary multiset `M`: `M + M + Γ ⇒ Δ` yields `M + Γ ⇒ Δ`. -/
noncomputable def sContrLMultiset {spec : CalcSpec P ar} (M : Multiset (TFOFormula P ar))
    {Γ Δ : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨M + M + Γ, Δ⟩) :
    TFODeriv spec ⟨M + Γ, Δ⟩ :=
  have h1 : M + M + Γ = (M.toList : Multiset (TFOFormula P ar)) +
      (M.toList : Multiset (TFOFormula P ar)) + Γ := by rw [Multiset.coe_toList]
  TFODeriv.castAnt (by rw [Multiset.coe_toList]) (sContrLList M.toList (TFODeriv.castAnt h1 d))

/-- List-indexed right contraction helper for `sContrRMultiset`. -/
def sContrRList {spec : CalcSpec P ar} :
    (l : List (TFOFormula P ar)) → {Γ Δ : Multiset (TFOFormula P ar)} →
      TFODeriv spec ⟨Γ, (l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) + Δ⟩ →
      TFODeriv spec ⟨Γ, (l : Multiset (TFOFormula P ar)) + Δ⟩
  | [], _, _, d => TFODeriv.castSuc (by simp) d
  | φ :: l, Γ, Δ, d =>
    have h1 : ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) +
        ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) + Δ =
        (l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) +
          (φ ::ₘ φ ::ₘ Δ) := by
      rw [← Multiset.cons_coe]; simp only [Multiset.cons_add, Multiset.add_cons]
    have h2 : (l : Multiset (TFOFormula P ar)) + (φ ::ₘ φ ::ₘ Δ) =
        φ ::ₘ φ ::ₘ ((l : Multiset (TFOFormula P ar)) + Δ) := by
      simp only [Multiset.add_cons]
    have h3 : φ ::ₘ ((l : Multiset (TFOFormula P ar)) + Δ) =
        ((φ :: l : List (TFOFormula P ar)) : Multiset (TFOFormula P ar)) + Δ := by
      rw [← Multiset.cons_coe, Multiset.cons_add]
    TFODeriv.castSuc h3 (.contrR φ
      (TFODeriv.castSuc h2 (sContrRList (Γ := Γ) (Δ := φ ::ₘ φ ::ₘ Δ) l (TFODeriv.castSuc h1 d))))

/-- Right contraction of an arbitrary multiset `M`: `Γ ⇒ M + M + Δ` yields `Γ ⇒ M + Δ`. -/
noncomputable def sContrRMultiset {spec : CalcSpec P ar} (M : Multiset (TFOFormula P ar))
    {Γ Δ : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨Γ, M + M + Δ⟩) :
    TFODeriv spec ⟨Γ, M + Δ⟩ :=
  have h1 : M + M + Δ = (M.toList : Multiset (TFOFormula P ar)) +
      (M.toList : Multiset (TFOFormula P ar)) + Δ := by rw [Multiset.coe_toList]
  TFODeriv.castSuc (by rw [Multiset.coe_toList]) (sContrRList M.toList (TFODeriv.castSuc h1 d))

/-- Side-condition predicate characterizing classical S-theory calculus specifications. -/
@[expose]
def IsBasicSTheorySpec (spec : CalcSpec P ar) : Prop :=
  spec.freeLogic = false ∧ spec.strictPred = false ∧ spec.hasRefN = false ∧
    spec.freeTennantRel = none ∧ spec.classicalTennantRel = none ∧ spec.nfSetData = none ∧
    spec.has3LLPrime = false ∧ spec.hasTr = false ∧ spec.hasE = false ∧
    spec.has3LLPrimeRestricted = false

/-- Definitional constructor for `IsBasicSTheorySpec`. -/
theorem isBasicSTheorySpec_rfl {spec : CalcSpec P ar}
    (h1 : spec.freeLogic = false := by rfl) (h2 : spec.strictPred = false := by rfl)
    (h3 : spec.hasRefN = false := by rfl) (h4 : spec.freeTennantRel = none := by rfl)
    (h5 : spec.classicalTennantRel = none := by rfl) (h6 : spec.nfSetData = none := by rfl)
    (h7 : spec.has3LLPrime = false := by rfl) (h8 : spec.hasTr = false := by rfl)
    (h9 : spec.hasE = false := by rfl) (h10 : spec.has3LLPrimeRestricted = false := by rfl) :
    IsBasicSTheorySpec spec := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Unified derivation lifter across S-theory calculi (including cut-elimination lifting). -/
theorem lift_sTheory_deriv {spec₁ spec₂ : CalcSpec P ar}
    (hbase : IsBasicSTheorySpec spec₁ := by exact isBasicSTheorySpec_rfl)
    (hcut : spec₁.allowCut = true → spec₂.allowCut = true := by intro h; exact h)
    (hfree : spec₁.freeLogic = spec₂.freeLogic := by rfl)
    (hpure : spec₂.pureQuant = true → spec₁.pureQuant = true := by intro h; exact h)
    (href : spec₁.hasRef = true → spec₂.hasRef = true := by intro h; exact h)
    (hrefP : spec₁.hasRefPrime = true → spec₂.hasRefPrime = true := by intro h; exact h)
    (h2ll : spec₁.has2LL = true → spec₂.has2LL = true := by intro h; exact h)
    (h2llr : spec₁.has2LLRestricted = true → ∀ (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ → ∀ {φ : TFOFormula P ar},
      IsTwoLLRestricted x t₁ t₂ φ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, instBVarFormula x t₁ φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩ := by intro h; nomatch h)
    (h1ll : spec₁.has1LL = true → spec₂.has1LL = true := by intro h; exact h)
    (hex : ∀ {s}, s ∈ spec₁.extraAxioms → Proves spec₂ s := by intro _ hs; exact False.elim hs)
    (hcutC : spec₁.allowCut = true → ∀ {φ : TFOFormula P ar}
      {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨Γ, φ ::ₘ Δ⟩ → Proves spec₂ ⟨φ ::ₘ Γ', Δ'⟩ → Proves spec₂ ⟨Γ + Γ', Δ + Δ'⟩ :=
      fun hc {_ _ _ _ _} ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.cut (hcut hc) d₁' d₂'⟩)
    (hallL : spec₁.freeLogic = false → ∀ (x : ℕ) (t : TFOTerm P ar),
      LocallyClosedTerm t → (spec₁.pureQuant = true → IsParamTerm t) →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨.all x φ ::ₘ Γ, Δ⟩ :=
      fun h x t ht hp {_ _ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact ⟨.allL (hfree ▸ h) x t ht (fun h₂ ↦ hp (hpure h₂)) d'⟩)
    (hexR : spec₁.freeLogic = false → ∀ (x : ℕ) (t : TFOTerm P ar),
      LocallyClosedTerm t → (spec₁.pureQuant = true → IsParamTerm t) →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, .ex x φ ::ₘ Δ⟩ :=
      fun h x t ht hp {_ _ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact ⟨.exR (hfree ▸ h) x t ht (fun h₂ ↦ hp (hpure h₂)) d'⟩)
    (hrefC : spec₁.hasRef = true → ∀ (t : TFOTerm P ar), LocallyClosedTerm t →
      ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨.eq t t ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩ :=
      fun h t ht {_ _} ih ↦ by rcases ih with ⟨d'⟩; exact ⟨.ref (href h) t ht d'⟩)
    (h1llC : spec₁.has1LL = true → ∀ (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ → ∀ (φ : TFOFormula P ar),
      IsOneLLAllowed x t₁ t₂ φ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨instBVarFormula x t₂ φ ::ₘ Γ, Δ⟩ →
      Proves spec₂ ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩ :=
      fun h x t₁ t₂ ht₁ ht₂ φ hc {_ _} ih ↦ by
        rcases ih with ⟨d'⟩; exact ⟨.oneLL (h1ll h) x t₁ t₂ ht₁ ht₂ hc d'⟩)
    (hext : spec₁.hasExt = true → ∀ (x a : ℕ) {φ ψ : TFOFormula P ar},
      LocallyClosedTerm (.tfo x φ) → LocallyClosedTerm (.tfo x ψ) →
      ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ →
      Proves spec₂ ⟨instBVarFormula x (.param a) φ ::ₘ Γ,
        instBVarFormula x (.param a) ψ ::ₘ Δ⟩ →
      Proves spec₂ ⟨instBVarFormula x (.param a) ψ ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, .eq (.tfo x φ) (.tfo x ψ) ::ₘ Δ⟩ := by intro h; nomatch h)
    (hav : spec₁.hasAV = true → ∀ (x y : ℕ) {φ₁ φ₂ : TFOFormula P ar},
      LocallyClosedTerm (.tfo x φ₁) → LocallyClosedTerm (.tfo y φ₂) →
      IsAlphaVariant x φ₁ y φ₂ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      Proves spec₂ ⟨.eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩ := by
      intro h; nomatch h)
    (hextAV : spec₁.hasExtAV = true → ∀ (x y a b : ℕ) {φ ψ : TFOFormula P ar},
      LocallyClosedTerm (.tfo x φ) → LocallyClosedTerm (.tfo y ψ) →
      ∀ {Γ Δ : Multiset (TFOFormula P ar)}, a ≠ b →
      a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ →
      b ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ →
      Proves spec₂ ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ,
        instBVarFormula y (.param b) ψ ::ₘ Δ⟩ →
      Proves spec₂ ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula y (.param b) ψ ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, .eq (.tfo x φ) (.tfo y ψ) ::ₘ Δ⟩ := by intro h; nomatch h)
    (hwit : spec₁.hasWitnessParam = true → ∀ (a x : ℕ) {φ : TFOFormula P ar},
      LocallyClosedTerm (.tfo x φ) → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
      a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ →
      Proves spec₂ ⟨.eq (.param a) (.tfo x φ) ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩ := by
      intro h; nomatch h)
    {s : Sequent P ar} (h : Proves spec₁ s) : Proves spec₂ s := by
  rcases hbase with ⟨hfree₁, hstr, hrefN, hft, hct, hnf, h3p, htr, he, h3pr⟩
  rcases h with ⟨d⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => exact hex hs
  | cut hc _ _ ih₁ ih₂ => exact hcutC hc ih₁ ih₂
  | weakL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => rcases ih with ⟨d'⟩; exact ⟨.contrR φ d'⟩
  | negL _ ih | negR _ ih | andL _ ih | orR _ ih | impR _ ih =>
    rcases ih with ⟨d'⟩
    (first | exact ⟨.negL d'⟩ | exact ⟨.negR d'⟩ | exact ⟨.andL d'⟩ |
      exact ⟨.orR d'⟩ | exact ⟨.impR d'⟩)
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂
  | iffL _ _ ih₁ ih₂ | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    (first | exact ⟨.andR d₁' d₂'⟩ | exact ⟨.orL d₁' d₂'⟩ | exact ⟨.impL d₁' d₂'⟩ |
      exact ⟨.iffL d₁' d₂'⟩ | exact ⟨.iffR d₁' d₂'⟩)
  | allL h x t ht hp _ ih => exact hallL h x t ht hp ih
  | allR h x a hf _ ih | exL h x a hf _ ih =>
    rcases ih with ⟨d'⟩
    (first | exact ⟨.allR (hfree ▸ h) x a hf d'⟩ | exact ⟨.exL (hfree ▸ h) x a hf d'⟩)
  | exR h x t ht hp _ ih => exact hexR h x t ht hp ih
  | ref h t ht _ ih => exact hrefC h t ht ih
  | refPrime h b _ ih => rcases ih with ⟨d'⟩; exact ⟨.refPrime (hrefP h) b d'⟩
  | twoLL h x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    exact ⟨.twoLL (h2ll h) x t₁ t₂ ht₁ ht₂ ha d₁' d₂'⟩
  | twoLLRestricted h x t₁ t₂ ht₁ ht₂ hr _ _ ih₁ ih₂ =>
    exact h2llr h x t₁ t₂ ht₁ ht₂ hr ih₁ ih₂
  | oneLL h x t₁ t₂ ht₁ ht₂ hc _ ih => exact h1llC h x t₁ t₂ ht₁ ht₂ _ hc ih
  | ext h x a htφ htψ hf _ _ ih₁ ih₂ => exact hext h x a htφ htψ hf ih₁ ih₂
  | av h x y ht₁ ht₂ ha _ ih => exact hav h x y ht₁ ht₂ ha ih
  | extAV h x y a b ht₁ ht₂ hab hfa hfb _ _ ih₁ ih₂ =>
    exact hextAV h x y a b ht₁ ht₂ hab hfa hfb ih₁ ih₂
  | witnessParam h a x ht hf _ ih => exact hwit h a x ht hf ih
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

/-! ### 1. Axioms and Principles of S-Theory (`EXT`, `AV`, `EXTAV`, `wEXT`, `wAV`, Descriptions) -/

/-- Extensionality axiom schema `EXT` of S-theory:
`∀ x (φ(x) ↔ ψ(x)) → τ x φ(x) = τ x ψ(x)`. -/
@[expose]
def extFormula (x : ℕ) (φ ψ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (.all x (.iff φ ψ)) (.eq (.tfo x φ) (.tfo x ψ))

/-- Definitional expansion of `extFormula`. -/
theorem extFormula_def (x : ℕ) (φ ψ : TFOFormula P ar) :
    extFormula x φ ψ = .imp (.all x (.iff φ ψ)) (.eq (.tfo x φ) (.tfo x ψ)) := rfl

@[simp]
theorem substParamFormula_extFormula (b₁ b₂ x : ℕ) (φ ψ : TFOFormula P ar) :
    substParamFormula b₁ b₂ (extFormula x φ ψ) =
      extFormula x (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ) := rfl

/-- Alphabetic variance axiom schema `AV` of S-theory: `τ x φ₁(x) = τ y φ₂(y)`. -/
@[expose]
def avFormula (x y : ℕ) (φ₁ φ₂ : TFOFormula P ar) : TFOFormula P ar :=
  .eq (.tfo x φ₁) (.tfo y φ₂)

/-- Definitional expansion of `avFormula`. -/
theorem avFormula_def (x y : ℕ) (φ₁ φ₂ : TFOFormula P ar) :
    avFormula x y φ₁ φ₂ = .eq (.tfo x φ₁) (.tfo y φ₂) := rfl

@[simp]
theorem substParamFormula_avFormula (b₁ b₂ x y : ℕ) (φ₁ φ₂ : TFOFormula P ar) :
    substParamFormula b₁ b₂ (avFormula x y φ₁ φ₂) =
      avFormula x y (substParamFormula b₁ b₂ φ₁) (substParamFormula b₁ b₂ φ₂) := rfl

/-- Combined extensionality and alphabetic variance schema `EXTAV` of S-theory using fresh
bound variables `u, v` to avoid variable capture for arbitrary `x, y, φ, ψ`:
`∀ u v (u = v → (φ[x/u] ↔ ψ[y/v])) → τ x φ(x) = τ y ψ(y)`. -/
@[expose]
def extAVFormula (x y : ℕ) (φ ψ : TFOFormula P ar) : TFOFormula P ar :=
  let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
  .imp (.all u (.all v (.imp (.eq (.bvar u) (.bvar v))
      (.iff (instBVarFormula x (.bvar u) φ) (instBVarFormula y (.bvar v) ψ)))))
    (.eq (.tfo x φ) (.tfo y ψ))

/-- Direct `EXTAV` formula `∀ x y (x = y → (φ(x) ↔ ψ(y))) → τ x φ(x) = τ y ψ(y)` when `x` and `y`
are distinct and do not cross-capture free bound variables. -/
@[expose]
def extAVFormulaDirect (x y : ℕ) (φ ψ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (.all x (.all y (.imp (.eq (.bvar x) (.bvar y)) (.iff φ ψ))))
    (.eq (.tfo x φ) (.tfo y ψ))

@[simp]
theorem substParamFormula_extAVFormula (b₁ b₂ x y : ℕ) (φ ψ : TFOFormula P ar) :
    substParamFormula b₁ b₂ (extAVFormula x y φ ψ) =
      extAVFormula x y (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ) := by
  simp only [extAVFormula, allBVarsFormula_substParam, substParamFormula,
    substParamFormula_instBVarFormula, substParamTerm]

private noncomputable def daCosta_iff_subst {spec : CalcSpec P ar} (hfree : spec.freeLogic = false)
    (hpure : spec.pureQuant = false)
    (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (φ ψ : TFOFormula P ar) :
    TFODeriv spec ⟨{.all x (.iff φ ψ), instBVarFormula x t ψ}, {instBVarFormula x t φ}⟩ :=
  .allL hfree x t ht (fun h ↦ by simp [hpure] at h)
    (.iffL (ax_of_mem (ψ := instBVarFormula x t ψ) (by simp) (by simp))
      (ax_of_mem (ψ := instBVarFormula x t φ) (by simp) (by simp)))

private theorem not_mem_params_instBVar {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar} {a : ℕ}
    (hφ : a ∉ paramsFormula φ) (ht : a ∉ paramsTerm t) :
    a ∉ paramsFormula (instBVarFormula x t φ) := by
  intro h; rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset x t φ h) with h1 | h2
  · exact hφ h1
  · exact ht h2

/-! ### 2. Sequent Calculi for S-Theory (`GCIExtAV`, `GCIExtAVCombined`, `GS`, `GS'`, Variants) -/

/-- Gentzen calculus `GCI + {(Ext), (AV)}` for S-theory (`main.tex`, line 355). -/
@[expose]
def GCIExtAV : CalcSpec P ar := { GCI with hasExt := true, hasAV := true }

/-- Gentzen calculus `GCI + {(ExtAV)}` for S-theory (`main.tex`, line 375). -/
@[expose]
def GCIExtAVCombined : CalcSpec P ar := { GCI with hasExtAV := true }

/-- Pure parameter-witness sequent calculus `GS := GPCI + {(Ext), (AV), (a⇒)}` (`main.tex`). -/
@[expose]
def GS : CalcSpec P ar := { GPCI with hasExt := true, hasAV := true, hasWitnessParam := true }

/-- Pure parameter-witness sequent calculus `GS' := GPCI + {(ExtAV), (a⇒)}` (`main.tex`). -/
@[expose]
def GS' : CalcSpec P ar := { GPCI with hasExtAV := true, hasWitnessParam := true }

/-- Proof-search variant of `GS` admitting Negri–von Plato's one-premise rule `(1LL)`. -/
@[expose]
def GSOneLL : CalcSpec P ar := { GS with has1LL := true }

/-- Proof-search variant of `GS'` admitting Negri–von Plato's one-premise rule `(1LL)`. -/
@[expose]
def GS'OneLL : CalcSpec P ar := { GS' with has1LL := true }

/-- Strict proof-search variant of `GS` replacing unrestricted `(2LL)` by `(1LL)` plus
`(2LL)` restricted to the non-`(1LL)` cases (`main.tex`, lines 532–540). -/
@[expose]
def GSOneLLStrict : CalcSpec P ar :=
  { GS with has2LL := false, has2LLRestricted := true, has1LL := true }

/-- Strict proof-search variant of `GS'` replacing unrestricted `(2LL)` by `(1LL)` plus
`(2LL)` restricted to the non-`(1LL)` cases (`main.tex`, lines 532–540). -/
@[expose]
def GS'OneLLStrict : CalcSpec P ar :=
  { GS' with has2LL := false, has2LLRestricted := true, has1LL := true }

/-- Proof-search variant of `GS` replacing `(Ref)` by parameter-restricted `(Ref')`. -/
@[expose]
def GSRefPrime : CalcSpec P ar := { GS with hasRef := false, hasRefPrime := true }

/-- Proof-search variant of `GS'` replacing `(Ref)` by parameter-restricted `(Ref')`. -/
@[expose]
def GS'RefPrime : CalcSpec P ar := { GS' with hasRef := false, hasRefPrime := true }

theorem gci_extAV_paramSubstClosed : ParamSubstClosed (GCIExtAV (P := P) (ar := ar)) :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

theorem gci_extAVCombined_paramSubstClosed :
    ParamSubstClosed (GCIExtAVCombined (P := P) (ar := ar)) :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

theorem gs_paramSubstClosed : ParamSubstClosed (GS (P := P) (ar := ar)) :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

theorem gs'_paramSubstClosed : ParamSubstClosed (GS' (P := P) (ar := ar)) :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

theorem gs_cutFree_paramSubstClosed : ParamSubstClosed (GS (P := P) (ar := ar)).withoutCut :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

theorem gs'_cutFree_paramSubstClosed : ParamSubstClosed (GS' (P := P) (ar := ar)).withoutCut :=
  paramSubstClosed_of_standard rfl rfl rfl rfl

/-- Axiomatic S-theory sequents corresponding to `EXT` and `AV`. -/
@[expose]
def sTheoryAxiomsExtAV : Set (Sequent P ar) :=
  {s | ∃ (x : ℕ) (φ ψ : TFOFormula P ar),
    LocallyClosedTerm (.tfo x φ) ∧ LocallyClosedTerm (.tfo x ψ) ∧
      s = ⟨0, {extFormula x φ ψ}⟩} ∪
  {s | ∃ (x y : ℕ) (φ₁ φ₂ : TFOFormula P ar),
    LocallyClosedTerm (.tfo x φ₁) ∧ LocallyClosedTerm (.tfo y φ₂) ∧
      IsAlphaVariant x φ₁ y φ₂ ∧ s = ⟨0, {avFormula x y φ₁ φ₂}⟩}

/-- Axiomatic S-theory sequents corresponding to `EXTAV`. -/
@[expose]
def sTheoryAxiomsExtAVCombined : Set (Sequent P ar) :=
  {s | ∃ (x y : ℕ) (φ ψ : TFOFormula P ar),
    LocallyClosedTerm (.tfo x φ) ∧ LocallyClosedTerm (.tfo y ψ) ∧
      s = ⟨0, {extAVFormula x y φ ψ}⟩}

/-! ### 3. Theorem 1: Equivalence of `GCI + {(Ext), (AV)}` and `GCI + {(ExtAV)}` with Axioms -/

private def extAVAntecedent (x y : ℕ) (φ ψ : TFOFormula P ar) : TFOFormula P ar :=
  let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
  .all u (.all v (.imp (.eq (.bvar u) (.bvar v))
    (.iff (instBVarFormula x (.bvar u) φ) (instBVarFormula y (.bvar v) ψ))))

private theorem extAVFormula_eq_imp (x y : ℕ) (φ ψ : TFOFormula P ar) :
    extAVFormula x y φ ψ = .imp (extAVAntecedent x y φ ψ) (.eq (.tfo x φ) (.tfo y ψ)) := rfl

private theorem paramsFormula_extAVAntecedent_subset (x y : ℕ) (φ ψ : TFOFormula P ar) :
    paramsFormula (extAVAntecedent x y φ ψ) ⊆ paramsFormula φ ∪ paramsFormula ψ := by
  intro p hp
  change p ∈ (∅ ∪ ∅) ∪ (paramsFormula (instBVarFormula x _ φ) ∪
    paramsFormula (instBVarFormula y _ ψ)) at hp
  simp only [Finset.empty_union, Finset.mem_union] at hp ⊢
  rcases hp with h | h
  · have h' := paramsFormula_instBVarFormula_subset x _ φ h
    change p ∈ paramsFormula φ ∪ ∅ at h'; simp only [Finset.union_empty] at h'; exact Or.inl h'
  · have h' := paramsFormula_instBVarFormula_subset y _ ψ h
    change p ∈ paramsFormula ψ ∪ ∅ at h'; simp only [Finset.union_empty] at h'; exact Or.inr h'

private theorem fresh_extAV_bvars (x y : ℕ) (φ ψ : TFOFormula P ar) :
    let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
    let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
    u ∉ allBVarsFormula φ ∧ u ∉ allBVarsFormula ψ ∧ v ∉ allBVarsFormula φ ∧
      v ∉ allBVarsFormula ψ ∧ v ≠ u := by
  intro u v
  have hu := freshParam_not_mem (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  have hv := freshParam_not_mem (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  rcases hu with ⟨⟨huφ, huψ⟩, _, _⟩; rcases hv with ⟨⟨hvφ, hvψ⟩, _, _, hvu⟩
  exact ⟨huφ, huψ, hvφ, hvψ, hvu⟩

private theorem fresh_extAV_cross_free (x y : ℕ) (φ ψ : TFOFormula P ar) (t : TFOTerm P ar)
    (ht : freeBVarsTerm t = ∅) :
    let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
    let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
    u ∉ freeBVarsFormula (instBVarFormula y (.bvar v) ψ) ∧
      v ∉ freeBVarsFormula (instBVarFormula x t φ) := by
  intro u v
  rcases fresh_extAV_bvars x y φ ψ with ⟨_, huψ, hvφ, _, hvu⟩
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have := freeBVarsFormula_instBVarFormula_subset y (.bvar v) ψ hmem
    change u ∈ (freeBVarsFormula ψ).erase y ∪ {v} at this
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at this
    rcases this with ⟨_, hψ⟩ | huv
    · exact huψ (freeBVarsFormula_subset_allBVarsFormula ψ hψ)
    · exact hvu huv.symm
  · have := freeBVarsFormula_instBVarFormula_subset x t φ hmem
    change v ∈ (freeBVarsFormula φ).erase x ∪ freeBVarsTerm t at this; rw [ht] at this
    simp only [Finset.mem_union, Finset.mem_erase, Finset.notMem_empty, or_false] at this
    exact hvφ (freeBVarsFormula_subset_allBVarsFormula φ this.2)

private theorem extAV_inst_param {spec : CalcSpec P ar} (hfree : spec.freeLogic = false)
    (x y a b : ℕ) (φ ψ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
    (h : Proves spec ⟨.imp (.eq (.param a) (.param b))
      (.iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ)) ::ₘ Γ, Δ⟩) :
    Proves spec ⟨extAVAntecedent x y φ ψ ::ₘ Γ, Δ⟩ := by
  let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
  rcases fresh_extAV_bvars x y φ ψ with ⟨huφ, _, _, hvψ, hvu⟩
  rcases fresh_extAV_cross_free x y φ ψ (.param a) rfl with ⟨hu_ψ', hv_φa⟩
  rcases h with ⟨d⟩
  refine ⟨.allL hfree u (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_⟩
  dsimp only [extAVAntecedent, instBVarFormula, instBVarTerm]
  rw [instBVarFormula_bvar_subst huφ, instBVarFormula_not_mem hu_ψ']
  dsimp only [u, v]; simp only [eq_self, hvu, ↓reduceIte]
  refine .allL hfree v (.param b) (locallyClosedTerm_param b) (fun _ ↦ trivial) ?_
  dsimp only [instBVarFormula, instBVarTerm]
  rw [instBVarFormula_not_mem hv_φa, instBVarFormula_bvar_subst hvψ]
  dsimp only [u, v]; simp only [eq_self, ↓reduceIte]; exact d

private theorem extAV_gen_params {spec : CalcSpec P ar} (hfree : spec.freeLogic = false)
    (x y a b : ℕ) {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (hab : a ≠ b)
    (hfa : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (hfb : b ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (h : Proves spec ⟨.eq (.param a) (.param b) ::ₘ Γ,
      .iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ) ::ₘ Δ⟩) :
    Proves spec ⟨Γ, extAVAntecedent x y φ ψ ::ₘ Δ⟩ := by
  let u := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  let v := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y, u})
  rcases fresh_extAV_bvars x y φ ψ with ⟨huφ, _, _, hvψ, hvu⟩
  rcases fresh_extAV_cross_free x y φ ψ (.param a) rfl with ⟨hu_ψ', hv_φa⟩
  simp only [Finset.mem_union, not_or] at hfa hfb
  have hfb' : b ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula (.imp (.eq (.param a)
      (.bvar v)) (.iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.bvar v) ψ))) := by
    simp only [paramsFormula, paramsTerm, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, not_or]
    exact ⟨⟨hfb.1.1.1, hfb.1.1.2⟩, ⟨⟨hab.symm, id⟩,
      ⟨not_mem_params_instBVar hfb.1.2 (by simp [paramsTerm, hab.symm]),
       not_mem_params_instBVar hfb.2 (by simp [paramsTerm])⟩⟩⟩
  have hfa' : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula (.all v (.imp (.eq
      (.bvar u) (.bvar v)) (.iff (instBVarFormula x (.bvar u) φ)
        (instBVarFormula y (.bvar v) ψ)))) := by
    simp only [paramsFormula, paramsTerm, Finset.mem_union, Finset.notMem_empty, not_or]
    exact ⟨⟨hfa.1.1.1, hfa.1.1.2⟩, ⟨⟨id, id⟩,
      ⟨not_mem_params_instBVar hfa.1.2 (by simp [paramsTerm]),
       not_mem_params_instBVar hfa.2 (by simp [paramsTerm])⟩⟩⟩
  rcases h with ⟨d⟩
  refine ⟨.allR hfree u a hfa' ?_⟩
  dsimp only [extAVAntecedent, instBVarFormula, instBVarTerm]
  rw [instBVarFormula_bvar_subst huφ, instBVarFormula_not_mem hu_ψ']
  dsimp only [u, v]; simp only [eq_self, hvu, ↓reduceIte]
  refine .allR hfree v b hfb' ?_
  dsimp only [instBVarFormula, instBVarTerm]
  rw [instBVarFormula_not_mem hv_φa, instBVarFormula_bvar_subst hvψ]
  dsimp only [u, v]; simp only [eq_self, ↓reduceIte]
  exact .impR d

/-- When `x ≠ y` and neither variable occurs free in the other formula, the capture-avoiding
formula `extAVFormula x y φ ψ` is provably equivalent in `GCI` to `extAVFormulaDirect x y φ ψ`. -/
theorem extAVFormula_iff_direct {x y : ℕ} {φ ψ : TFOFormula P ar}
    (hxy : x ≠ y) (hyφ : y ∉ freeBVarsFormula φ) (hxψ : x ∉ freeBVarsFormula ψ) :
    Proves (GCI (P := P) (ar := ar)) ⟨{extAVFormula x y φ ψ}, {extAVFormulaDirect x y φ ψ}⟩ ∧
      Proves (GCI (P := P) (ar := ar)) ⟨{extAVFormulaDirect x y φ ψ}, {extAVFormula x y φ ψ}⟩ := by
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  have ha := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
  simp only [Finset.mem_union, not_or] at ha
  let b := freshParam (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  have hb_raw := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb_raw
  have hb : (b ∉ paramsFormula φ ∧ b ∉ paramsFormula ψ) ∧ b ≠ a := hb_raw
  have hy_not_φa : y ∉ freeBVarsFormula (instBVarFormula x (.param a) φ) := by
    intro h; have := freeBVarsFormula_instBVarFormula_subset x (.param a) φ h
    change y ∈ (freeBVarsFormula φ).erase x ∪ ∅ at this
    simp only [Finset.mem_union, Finset.mem_erase, Finset.notMem_empty, or_false] at this
    exact hyφ this.2
  let A_xy := TFOFormula.all x (.all y (.imp (.eq (.bvar x) (.bvar y)) (.iff φ ψ)))
  rcases extAV_inst_param (spec := GCI (P := P) (ar := ar)) rfl x y a b φ ψ
    (Γ := {.eq (.param a) (.param b)})
    (Δ := {.iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ)})
    ⟨.impL (ax_of_mem (ψ := .eq (.param a) (.param b)) (by simp) (by simp))
      (ax_of_mem (ψ := .iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ))
        (by simp) (by simp))⟩
    with ⟨d₁⟩
  have hfb₁ : b ∉ paramsMultiset ({extAVAntecedent x y φ ψ} : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.imp (.eq (.param a) (.bvar y))
        (.iff (instBVarFormula x (.param a) φ) ψ)) := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨not_mem_params_singleton (fun h ↦ by
      have hsub := paramsFormula_extAVAntecedent_subset x y φ ψ h
      rw [Finset.mem_union] at hsub; exact hsub.elim hb.1.1 hb.1.2), by simp⟩, ?_⟩
    change b ∉ ({a} ∪ ∅) ∪ (paramsFormula (instBVarFormula x (.param a) φ) ∪ paramsFormula ψ)
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, not_or]
    exact ⟨⟨fun h ↦ hb.2 h, id⟩,
      ⟨not_mem_params_instBVar hb.1.1 (by simp only [paramsTerm, Finset.mem_singleton]; exact hb.2),
       hb.1.2⟩⟩
  have h12 : Proves (GCI (P := P) (ar := ar)) ⟨{extAVAntecedent x y φ ψ}, {A_xy}⟩ := by
    refine ⟨.allR rfl x a (by
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨not_mem_params_singleton (fun h ↦ by
        have hsub := paramsFormula_extAVAntecedent_subset x y φ ψ h
        rw [Finset.mem_union] at hsub; exact hsub.elim ha.1 ha.2), by simp⟩,
        by
          simp only [paramsFormula, paramsTerm, Finset.mem_union, Finset.notMem_empty, not_or]
          exact ⟨⟨id, id⟩, ha⟩⟩) ?_⟩
    dsimp only [A_xy, instBVarFormula, instBVarTerm]
    simp only [hxy.symm, ↓reduceIte, instBVarFormula_not_mem hxψ]
    refine .allR rfl y b hfb₁ ?_
    dsimp only [instBVarFormula, instBVarTerm]
    simp only [↓reduceIte, instBVarFormula_not_mem hy_not_φa]
    exact .impR (TFODeriv.castAnt (Multiset.pair_comm _ _) d₁)
  have d₂ : TFODeriv (GCI (P := P) (ar := ar))
      ⟨{.eq (.param a) (.param b), A_xy},
        {.iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ)}⟩ := by
    rw [Multiset.pair_comm]
    refine .allL rfl x (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
    dsimp only [A_xy, instBVarFormula, instBVarTerm]
    simp only [hxy.symm, ↓reduceIte, instBVarFormula_not_mem hxψ]
    refine .allL rfl y (.param b) (locallyClosedTerm_param b) (fun _ ↦ trivial) ?_
    dsimp only [instBVarFormula, instBVarTerm]
    simp only [↓reduceIte, instBVarFormula_not_mem hy_not_φa]
    exact .impL (ax_of_mem (ψ := .eq (.param a) (.param b)) (by simp) (by simp))
      (ax_of_mem (ψ := .iff (instBVarFormula x (.param a) φ) (instBVarFormula y (.param b) ψ))
        (by simp) (by simp))
  have hfresh₂ (p : ℕ) (hp : p ∉ paramsFormula φ ∧ p ∉ paramsFormula ψ) :
      p ∉ paramsMultiset ({A_xy} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula φ ∪ paramsFormula ψ := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨⟨not_mem_params_singleton (by
      simp only [A_xy, paramsFormula, paramsTerm, Finset.mem_union, Finset.notMem_empty, not_or]
      exact ⟨⟨id, id⟩, hp⟩), by simp⟩, hp.1⟩, hp.2⟩
  rcases h12 with ⟨d12⟩
  rcases extAV_gen_params rfl x y a b (Ne.symm hb.2) (hfresh₂ a ha) (hfresh₂ b hb.1) ⟨d₂⟩ with ⟨d21⟩
  rw [extAVFormula_eq_imp]
  exact ⟨⟨.impR (TFODeriv.castAnt (Multiset.pair_comm _ _)
      (.impL (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d21)) (.ax _ _ _)))⟩,
    ⟨.impR (TFODeriv.castAnt (Multiset.pair_comm _ _)
      (.impL (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d12)) (.ax _ _ _)))⟩⟩

/-- `EXT` is provable in `GCIExtAV` for locally closed `τ`-terms. -/
theorem proves_extFormula_in_gci_extAV (x : ℕ) (φ ψ : TFOFormula P ar)
    (htφ : LocallyClosedTerm (.tfo x φ)) (htψ : LocallyClosedTerm (.tfo x ψ)) :
    Proves (GCIExtAV (P := P) (ar := ar)) ⟨0, {extFormula x φ ψ}⟩ := by
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  have ha := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
  simp only [Finset.mem_union, not_or] at ha
  have hfresh : a ∉ paramsMultiset ({.all x (.iff φ ψ)} : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula φ ∪ paramsFormula ψ := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨⟨not_mem_params_singleton (by
      simp only [paramsFormula, Finset.mem_union, not_or]; exact ha),
      by simp⟩, ha.1⟩, ha.2⟩
  exact ⟨.impR (.ext rfl x a htφ htψ hfresh
    (TFODeriv.castAnt (Multiset.pair_comm _ _)
      (.allL (spec := GCIExtAV (P := P) (ar := ar)) rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ trivial) (φ := .iff φ ψ)
        (.iffL (ax_of_mem (ψ := instBVarFormula x (.param a) φ) (mem_mset_1 _ _) (mem_mset_1 _ _))
          (ax_of_mem (ψ := instBVarFormula x (.param a) ψ)
            (Multiset.mem_cons_of_mem (mem_mset_1 _ _)) (mem_mset_single _)))))
    (TFODeriv.castAnt (Multiset.pair_comm _ _)
      (daCosta_iff_subst rfl rfl x (.param a) (locallyClosedTerm_param a) φ ψ)))⟩

/-- `AV` is provable in `GCIExtAV` for locally closed `τ`-terms. -/
theorem proves_avFormula_in_gci_extAV {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (ht₂ : LocallyClosedTerm (.tfo y φ₂))
    (halpha : IsAlphaVariant x φ₁ y φ₂) :
    Proves (GCIExtAV (P := P) (ar := ar)) ⟨0, {avFormula x y φ₁ φ₂}⟩ :=
  ⟨.av rfl x y ht₁ ht₂ halpha (.ax _ 0 0)⟩

/-- `EXTAV` is provable in `GCIExtAVCombined` for locally closed `τ`-terms. -/
theorem proves_extAVFormula_in_gci_extAVCombined (x y : ℕ) (φ ψ : TFOFormula P ar)
    (ht₁ : LocallyClosedTerm (.tfo x φ)) (ht₂ : LocallyClosedTerm (.tfo y ψ)) :
    Proves (GCIExtAVCombined (P := P) (ar := ar)) ⟨0, {extAVFormula x y φ ψ}⟩ := by
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  have ha := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
  simp only [Finset.mem_union, not_or] at ha
  let b := freshParam (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  have hb := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
  have hfresh (p : ℕ) (hp : p ∉ paramsFormula φ ∧ p ∉ paramsFormula ψ) :
      p ∉ paramsMultiset ({extAVAntecedent x y φ ψ} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula φ ∪ paramsFormula ψ := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨⟨not_mem_params_singleton (fun h ↦ by
      have := paramsFormula_extAVAntecedent_subset x y φ ψ h
      rw [Finset.mem_union] at this; exact this.elim hp.1 hp.2), by simp⟩, hp.1⟩, hp.2⟩
  rcases extAV_inst_param (spec := GCIExtAVCombined (P := P) (ar := ar)) rfl x y a b φ ψ
    (Γ := {.eq (.param a) (.param b), instBVarFormula x (.param a) φ})
    (Δ := {instBVarFormula y (.param b) ψ})
    ⟨.impL (ax_of_mem (ψ := .eq (.param a) (.param b)) (by simp) (by simp))
      (.iffL (ax_of_mem (ψ := instBVarFormula x (.param a) φ) (by simp) (by simp))
        (ax_of_mem (ψ := instBVarFormula y (.param b) ψ) (by simp) (by simp)))⟩ with ⟨d₁⟩
  rcases extAV_inst_param (spec := GCIExtAVCombined (P := P) (ar := ar)) rfl x y a b φ ψ
    (Γ := {.eq (.param a) (.param b), instBVarFormula y (.param b) ψ})
    (Δ := {instBVarFormula x (.param a) φ})
    ⟨.impL (ax_of_mem (ψ := .eq (.param a) (.param b)) (by simp) (by simp))
      (.iffL (ax_of_mem (ψ := instBVarFormula y (.param b) ψ) (by simp) (by simp))
        (ax_of_mem (ψ := instBVarFormula x (.param a) φ) (by simp) (by simp)))⟩ with ⟨d₂⟩
  rw [extAVFormula_eq_imp]
  exact ⟨.impR (.extAV rfl x y a b ht₁ ht₂ (Ne.symm hb.2) (hfresh a ha) (hfresh b hb.1)
    (TFODeriv.castAnt (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) d₁)
    (TFODeriv.castAnt
      (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) d₂))⟩

/-- **Theorem 1** (part 1): `GCI + {(Ext), (AV)}` is deductively equivalent to `GCI` extended
with the axiomatic schemata `EXT` and `AV`. -/
theorem theorem_1_gci_extAV (s : Sequent P ar) :
    Proves (GCIExtAV (P := P) (ar := ar)) s ↔
      Proves (GCI.withAxioms sTheoryAxiomsExtAV) s := by
  constructor
  · refine lift_sTheory_deriv (hext := ?_) (hav := ?_)
    · intro _ x a φ ψ htφ htψ Γ Δ hfresh ih₁ ih₂
      rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
      simp only [Finset.mem_union, not_or] at hfresh
      have hfresh' : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula (.iff φ ψ) := by
        change a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ (paramsFormula φ ∪ paramsFormula ψ)
        simp [hfresh]
      have hall : TFODeriv (GCI.withAxioms sTheoryAxiomsExtAV) ⟨Γ, .all x (.iff φ ψ) ::ₘ Δ⟩ :=
        .allR rfl x a hfresh' (.iffR d₁' d₂')
      have dimp : TFODeriv (GCI.withAxioms sTheoryAxiomsExtAV)
          ⟨{extFormula x φ ψ, .all x (.iff φ ψ)}, {.eq (.tfo x φ) (.tfo x ψ)}⟩ :=
        .impL (ax_of_mem (ψ := .all x (.iff φ ψ)) (by simp) (by simp))
          (ax_of_mem (ψ := .eq (.tfo x φ) (.tfo x ψ)) (by simp) (by simp))
      have dstep := TFODeriv.cut rfl
        (.extraAx (Or.inr (Or.inl ⟨x, φ, ψ, htφ, htψ, rfl⟩) :
          ⟨0, {extFormula x φ ψ}⟩ ∈ (GCI.withAxioms sTheoryAxiomsExtAV).extraAxioms)) dimp
      simp only [zero_add] at dstep
      exact ⟨castSucAC (TFODeriv.castAnt (add_zero _) (TFODeriv.cut rfl hall dstep))⟩
    · intro _ x y φ₁ φ₂ ht₁ ht₂ halpha _ _ ih
      rcases ih with ⟨d'⟩
      have dcut := TFODeriv.cut rfl
        (.extraAx (Or.inr (Or.inr ⟨x, y, φ₁, φ₂, ht₁, ht₂, halpha, rfl⟩) :
          ⟨0, {avFormula x y φ₁ φ₂}⟩ ∈ (GCI.withAxioms sTheoryAxiomsExtAV).extraAxioms)) d'
      simp only [zero_add] at dcut; exact ⟨dcut⟩
  · refine lift_sTheory_deriv (hex := ?_)
    intro s' hs'
    change s' ∈ ∅ ∪ sTheoryAxiomsExtAV at hs'
    simp only [sTheoryAxiomsExtAV, Set.empty_union, Set.mem_union, Set.mem_ofPred_eq] at hs'
    rcases hs' with ⟨x, φ, ψ, htφ, htψ, rfl⟩ | ⟨x, y, φ₁, φ₂, ht₁, ht₂, halpha, rfl⟩
    · exact proves_extFormula_in_gci_extAV x φ ψ htφ htψ
    · exact proves_avFormula_in_gci_extAV ht₁ ht₂ halpha

/-- **Theorem 1** (part 2): `GCI + {(ExtAV)}` is deductively equivalent to `GCI` extended with
the axiomatic schema `EXTAV`. -/
theorem theorem_1_gci_extAVCombined (s : Sequent P ar) :
    Proves (GCIExtAVCombined (P := P) (ar := ar)) s ↔
      Proves (GCI.withAxioms sTheoryAxiomsExtAVCombined) s := by
  constructor
  · refine lift_sTheory_deriv (hextAV := ?_)
    intro _ x y a b φ ψ ht₁ ht₂ Γ Δ hab hfa hfb ih₁ ih₂
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    rcases extAV_gen_params (spec := GCI.withAxioms sTheoryAxiomsExtAVCombined)
      rfl x y a b hab hfa hfb ⟨.iffR (TFODeriv.castAnt (Multiset.cons_swap _ _ _) d₁')
        (TFODeriv.castAnt (Multiset.cons_swap _ _ _) d₂')⟩ with ⟨d_uv⟩
    have dimp : TFODeriv (GCI.withAxioms sTheoryAxiomsExtAVCombined)
        ⟨{extAVFormula x y φ ψ, extAVAntecedent x y φ ψ}, {.eq (.tfo x φ) (.tfo y ψ)}⟩ :=
      .impL (ax_of_mem (ψ := extAVAntecedent x y φ ψ) (mem_mset_single _) (mem_mset_1 _ _))
        (ax_of_mem (ψ := .eq (.tfo x φ) (.tfo y ψ)) (mem_mset_1 _ _) (mem_mset_single _))
    have dstep := TFODeriv.cut rfl (.extraAx (Or.inr ⟨x, y, φ, ψ, ht₁, ht₂, rfl⟩ :
      ⟨0, {extAVFormula x y φ ψ}⟩ ∈ (GCI.withAxioms sTheoryAxiomsExtAVCombined).extraAxioms)) dimp
    simp only [zero_add] at dstep
    exact ⟨castSucAC (TFODeriv.castAnt (add_zero _) (TFODeriv.cut rfl d_uv dstep))⟩
  · refine lift_sTheory_deriv (hex := ?_)
    intro s' hs'
    change s' ∈ ∅ ∪ sTheoryAxiomsExtAVCombined at hs'
    simp only [sTheoryAxiomsExtAVCombined, Set.empty_union, Set.mem_ofPred_eq] at hs'
    rcases hs' with ⟨x, y, φ, ψ, ht₁, ht₂, rfl⟩
    exact proves_extAVFormula_in_gci_extAVCombined x y φ ψ ht₁ ht₂

private theorem locallyClosedTerm_tfo_instBVar_bvar {x z : ℕ} {φ : TFOFormula P ar}
    (hφ : LocallyClosedTerm (.tfo x φ)) :
    LocallyClosedTerm (.tfo z (instBVarFormula x (.bvar z) φ)) := by
  rw [locallyClosedTerm_def, Finset.eq_empty_iff_forall_notMem] at hφ ⊢
  intro w hw; simp only [freeBVarsTerm, Finset.mem_erase] at hw hφ
  have := freeBVarsFormula_instBVarFormula_subset x (.bvar z) φ hw.2
  change w ∈ (freeBVarsFormula φ).erase x ∪ {z} at this
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at this
  rcases this with ⟨hwx, hwφ⟩ | hwz
  · exact hφ w ⟨hwx, hwφ⟩
  · exact hw.1 hwz

/-- Derivation of `(ExtAV)` in `GCI + {(Ext), (AV)}` from locally closed `τ x φ, τ y ψ`. -/
theorem extAV_derivable_in_gci_extAV {x y a b : ℕ} {φ ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hφ : LocallyClosedTerm (.tfo x φ)) (hψ : LocallyClosedTerm (.tfo y ψ))
    (hab : a ≠ b)
    (hfa : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (hfb : b ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (d₁ : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ,
        instBVarFormula y (.param b) ψ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula y (.param b) ψ ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    Proves (GCIExtAV (P := P) (ar := ar)) ⟨Γ, .eq (.tfo x φ) (.tfo y ψ) ::ₘ Δ⟩ := by
  simp only [Finset.mem_union, not_or] at hfa hfb
  rcases exists_substParam_deriv gci_extAV_paramSubstClosed d₁.height d₁ le_rfl b a with ⟨d₁a, _⟩
  rcases exists_substParam_deriv gci_extAV_paramSubstClosed d₂.height d₂ le_rfl b a with ⟨d₂a, _⟩
  have ha_φ : substParamFormula b a (instBVarFormula x (.param a) φ) =
      instBVarFormula x (.param a) φ :=
    substParamFormula_not_mem (not_mem_params_instBVar hfb.1.2 (by simp [paramsTerm, hab.symm]))
  rw [substParamMultiset_cons, substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.1,
    substParamMultiset_cons, substParamMultiset_not_mem hfb.1.1.2,
    substParamFormula_instBVar_fresh hfb.2, ha_φ] at d₁a d₂a
  dsimp only [substParamFormula, substParamTerm] at d₁a d₂a
  simp only [eq_self, hab, ↓reduceIte] at d₁a d₂a
  rcases proves_refl_eq (spec := GCIExtAV (P := P) (ar := ar))
    rfl (.param a) (locallyClosedTerm_param a) with ⟨drefl⟩
  have d₁_cut := TFODeriv.cut rfl drefl d₁a; simp only [zero_add] at d₁_cut
  have d₂_cut := TFODeriv.cut rfl drefl d₂a; simp only [zero_add] at d₂_cut
  let z := freshParam (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  have hz := freshParam_not_mem (allBVarsFormula φ ∪ allBVarsFormula ψ ∪ {x, y})
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨⟨hzφ, hzψ⟩, _, _⟩
  have hfa_z : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsFormula (instBVarFormula x (.bvar z) φ) ∪
      paramsFormula (instBVarFormula y (.bvar z) ψ) := by
    simp only [Finset.mem_union, not_or] at hfa ⊢
    exact ⟨⟨⟨hfa.1.1.1, hfa.1.1.2⟩, not_mem_params_instBVar hfa.1.2 (by simp [paramsTerm])⟩,
      not_mem_params_instBVar hfa.2 (by simp [paramsTerm])⟩
  rw [← instBVarFormula_bvar_subst (t := .param a) hzφ,
    ← instBVarFormula_bvar_subst (t := .param a) hzψ] at d₁_cut d₂_cut
  have hφz := locallyClosedTerm_tfo_instBVar_bvar (z := z) hφ
  have hψz := locallyClosedTerm_tfo_instBVar_bvar (z := z) hψ
  have dext : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨Γ, .eq (.tfo z (instBVarFormula x (.bvar z) φ))
        (.tfo z (instBVarFormula y (.bvar z) ψ)) ::ₘ Δ⟩ :=
    .ext rfl z a hφz hψz hfa_z d₁_cut d₂_cut
  have dav₁ : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨0, {.eq (.tfo x φ) (.tfo z (instBVarFormula x (.bvar z) φ))}⟩ :=
    .av rfl x z hφ hφz (isAlphaVariant_instBVar_fresh hzφ) (.ax _ 0 0)
  have dav₂ : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨0, {.eq (.tfo z (instBVarFormula y (.bvar z) ψ)) (.tfo y ψ)}⟩ :=
    .av rfl z y hψz hψ (isAlphaVariant_symm (isAlphaVariant_instBVar_fresh hzψ)) (.ax _ 0 0)
  rcases proves_trans_eq (spec := GCIExtAV (P := P) (ar := ar)) rfl
    (.tfo x φ) (.tfo z (instBVarFormula x (.bvar z) φ))
    (.tfo z (instBVarFormula y (.bvar z) ψ)) hφz hψz with ⟨dtr₁⟩
  rcases proves_trans_eq (spec := GCIExtAV (P := P) (ar := ar)) rfl
    (.tfo x φ) (.tfo z (instBVarFormula y (.bvar z) ψ)) (.tfo y ψ) hψz hψ with ⟨dtr₂⟩
  have c₁ := TFODeriv.cut rfl dext (TFODeriv.castAnt (Multiset.pair_comm _ _) dtr₁)
  have c₂ := TFODeriv.cut rfl dav₁ (TFODeriv.castAnt (add_comm _ _) c₁)
  have c₃ := TFODeriv.cut rfl dav₂ (TFODeriv.castAnt (Multiset.pair_comm _ _) dtr₂)
  have c₃' : TFODeriv (GCIExtAV (P := P) (ar := ar))
      ⟨.eq (.tfo x φ) (.tfo z (instBVarFormula y (.bvar z) ψ)) ::ₘ 0,
        0 + {.eq (.tfo x φ) (.tfo y ψ)}⟩ := TFODeriv.castAnt (by simp) c₃
  have c₄ := TFODeriv.cut rfl
    (TFODeriv.castSuc (by rw [zero_add, add_comm, Multiset.singleton_add]) c₂) c₃'
  exact ⟨TFODeriv.castAnt (by simp)
    (TFODeriv.castSuc (by rw [zero_add, add_comm, Multiset.singleton_add]) c₄)⟩

private theorem gci_extAVCombined_leibniz_param_pair (x a b : ℕ) (χ : TFOFormula P ar) :
    Proves (GCIExtAVCombined (P := P) (ar := ar))
      ⟨{.eq (.param a) (.param b), instBVarFormula x (.param a) χ},
        {instBVarFormula x (.param b) χ}⟩ ∧
    Proves (GCIExtAVCombined (P := P) (ar := ar))
      ⟨{.eq (.param a) (.param b), instBVarFormula x (.param b) χ},
        {instBVarFormula x (.param a) χ}⟩ := by
  refine ⟨leibniz_law (Or.inl rfl) rfl x (.param a) (.param b)
      (locallyClosedTerm_param a) (locallyClosedTerm_param b) χ, ?_⟩
  rcases leibniz_law (spec := GCIExtAVCombined (P := P) (ar := ar))
    (Or.inl rfl) rfl x (.param b) (.param a)
    (locallyClosedTerm_param b) (locallyClosedTerm_param a) χ with ⟨dll₂⟩
  rcases proves_symm_eq (spec := GCIExtAVCombined (P := P) (ar := ar))
    rfl rfl (.param a) (.param b) (locallyClosedTerm_param a) (locallyClosedTerm_param b)
    with ⟨dsym⟩
  have d := TFODeriv.cut rfl dsym dll₂; simp only [zero_add] at d; exact ⟨d⟩

/-- Every sequent provable in `GCI + {(Ext), (AV)}` is provable in `GCI + {(ExtAV)}`. -/
theorem gci_extAV_to_gci_extAVCombined {s : Sequent P ar}
    (h : Proves (GCIExtAV (P := P) (ar := ar)) s) :
    Proves (GCIExtAVCombined (P := P) (ar := ar)) s := by
  refine lift_sTheory_deriv (hext := ?_) (hav := ?_) (h := h)
  · intro _ x a φ ψ htφ htψ Γ Δ hfresh ih₁ ih₂
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩
    simp only [Finset.mem_union, not_or] at hfresh
    let S := paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ
    let b := freshParam (S ∪ {a})
    have hb := freshParam_not_mem (S ∪ {a})
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hb
    rcases gci_extAVCombined_leibniz_param_pair x a b ψ with ⟨⟨dll₁⟩, ⟨dll₂'⟩⟩
    have c₁ := TFODeriv.cut rfl d₁' (TFODeriv.castAnt (Multiset.pair_comm _ _) dll₁)
    have c₂ := TFODeriv.cut rfl dll₂' d₂'
    have hfa : a ∉ S := by simp only [S, Finset.mem_union, not_or]; exact hfresh
    have hfb : b ∉ S := by simp only [S, Finset.mem_union, not_or]; exact hb.1
    exact ⟨.extAV rfl x x a b htφ htψ (Ne.symm hb.2) hfa hfb
      (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
        (TFODeriv.castSuc (by rw [add_comm, Multiset.singleton_add]) c₁))
      (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
        (TFODeriv.castSuc (by rw [zero_add]) c₂))⟩
  · intro _ x y φ₁ φ₂ ht₁ ht₂ halpha Γ Δ ih
    rcases ih with ⟨d'⟩
    let S := paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ₁ ∪ paramsFormula φ₂
    let a := freshParam S
    have ha := freshParam_not_mem S
    simp only [S, Finset.mem_union, not_or] at ha
    let b := freshParam (S ∪ {a})
    have hb := freshParam_not_mem (S ∪ {a})
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hb
    rcases gci_extAVCombined_leibniz_param_pair x a b φ₁ with ⟨⟨dll₁⟩, ⟨dll₂'⟩⟩
    rw [halpha b hb.1.1.2 hb.1.2] at dll₁ dll₂'
    have hfa : a ∉ S := by simp only [S, Finset.mem_union, not_or]; exact ha
    have hfb : b ∉ S := by simp only [S, Finset.mem_union, not_or]; exact hb.1
    have d_eq : TFODeriv (GCIExtAVCombined (P := P) (ar := ar))
        ⟨Γ, .eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Δ⟩ :=
      .extAV rfl x y a b ht₁ ht₂ (Ne.symm hb.2) hfa hfb
        (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
          (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
            (weakLMultiset Γ (weakRMultiset Δ dll₁))))
        (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
          (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
            (weakLMultiset Γ (weakRMultiset Δ dll₂'))))
    have h_ant : Γ + Γ = Γ + Γ + 0 := (add_zero _).symm
    have h_suc : Δ + Δ = Δ + Δ + 0 := (add_zero _).symm
    exact ⟨TFODeriv.castAnt (add_zero _) (TFODeriv.castSuc (add_zero _)
      (sContrLMultiset Γ (sContrRMultiset Δ
        (TFODeriv.castAnt h_ant (TFODeriv.castSuc h_suc (TFODeriv.cut rfl d_eq d'))))))⟩

/-- Every sequent provable in `GCI + {(ExtAV)}` is provable in `GCI + {(Ext), (AV)}`. -/
theorem gci_extAVCombined_to_gci_extAV {s : Sequent P ar}
    (h : Proves (GCIExtAVCombined (P := P) (ar := ar)) s) :
    Proves (GCIExtAV (P := P) (ar := ar)) s := by
  refine lift_sTheory_deriv (hextAV := ?_) (h := h)
  intro _ x y a b φ ψ ht₁ ht₂ Γ Δ hab hfa hfb ⟨d₁⟩ ⟨d₂⟩
  exact extAV_derivable_in_gci_extAV ht₁ ht₂ hab hfa hfb d₁ d₂

/-! ### 4. Lemma 1: Full Leibniz's Law and Height-Preserving Parameter Substitution -/

/-- **Lemma 1.1** for `GS`: full Leibniz's Law `t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂]` for all `φ`. -/
theorem lemma_1_1_gs (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁)
    (ht₂ : LocallyClosedTerm t₂) (φ : TFOFormula P ar) : Proves (GS (P := P) (ar := ar))
      ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
  leibniz_law (Or.inl rfl) rfl x t₁ t₂ ht₁ ht₂ φ

/-- **Lemma 1.1** for `GS'`: full Leibniz's Law `t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂]` for all `φ`. -/
theorem lemma_1_1_gs' (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁)
    (ht₂ : LocallyClosedTerm t₂) (φ : TFOFormula P ar) : Proves (GS' (P := P) (ar := ar))
      ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
  leibniz_law (Or.inl rfl) rfl x t₁ t₂ ht₁ ht₂ φ

/-- **Lemma 1.2** for `GS`: height-preserving parameter substitution in `GS`. -/
theorem lemma_1_2_gs {k : ℕ} {s : Sequent P ar} (h : ProvesWithin (GS (P := P) (ar := ar)) k s)
    (b₁ b₂ : ℕ) : ProvesWithin (GS (P := P) (ar := ar)) k (substParamSequent b₁ b₂ s) :=
  substParam_provesWithin gs_paramSubstClosed h b₁ b₂

/-- **Lemma 1.2** for `GS'`: height-preserving parameter substitution in `GS'`. -/
theorem lemma_1_2_gs' {k : ℕ} {s : Sequent P ar} (h : ProvesWithin (GS' (P := P) (ar := ar)) k s)
    (b₁ b₂ : ℕ) : ProvesWithin (GS' (P := P) (ar := ar)) k (substParamSequent b₁ b₂ s) :=
  substParam_provesWithin gs'_paramSubstClosed h b₁ b₂

end STheory
end Papers.arxiv_2412_01414
