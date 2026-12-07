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

public import Papers.arxiv_2412_01414.NFStratification

/-!
# NF Sequent Calculus Translations and Parameter Permutations

Provides generic translation, contraction/cut helpers, and height-preserving bijective parameter
permutations (`Equiv.Perm ℕ`) for pure classical NF sequent calculi (`GSNF`, `GTNF`, `GTNF'`,
and their cut-free restrictions), supporting Sections 4.1–4.2 of Andrzej Indrzejczak, *"Towards
Proof-Theoretic Formulation of the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`),
under standard Lean axioms.

## Main declarations

- `PureClassCore`, `PureClassNFTranslation`, `PureClassNFTranslation.proves`: derivation
  translation across sequent calculi sharing the classical core.
- `cutFreeToProves`, `contract_pair_ant`, `contract_pair_suc`, `contract_triple_ant`,
  `contract_triple_suc`, `iffElimLeft`, `iffElimRight`, `cut_binary`: structural cut and
  contraction admissibility helpers.
- `PermParamClosed`, `permParamClosed_of_nf`, `exists_permParam_deriv`,
  `permParam_provesWithin`: height-preserving bijective parameter permutation admissibility.

## Source correspondence

- `main.tex` (`\section{Application to Set-abstracts}`,
  lines 850–1175, `arXiv:2412.01414`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTranslation

variable {P : Type u} {ar : P → ℕ}

/-! ### Classical Sequent Translation and Structural Helpers -/

/-- Pure classical core flags shared by `GPC`, `GPCI`, `GSNF`, `GTNF`, and `GTNF'`. -/
structure PureClassCore (spec : CalcSpec P ar) : Prop where
  freeLogic : spec.freeLogic = false := by rfl
  pureQuant : spec.pureQuant = true := by rfl
  strictPred : spec.strictPred = false := by rfl
  hasRefPrime : spec.hasRefPrime = false := by rfl
  hasRefN : spec.hasRefN = false := by rfl
  has1LL : spec.has1LL = false := by rfl
  has2LLRestricted : spec.has2LLRestricted = false := by rfl
  hasExt : spec.hasExt = false := by rfl
  hasAV : spec.hasAV = false := by rfl
  hasExtAV : spec.hasExtAV = false := by rfl
  hasWitnessParam : spec.hasWitnessParam = false := by rfl
  freeTennant : spec.freeTennantRel = none := by rfl
  classTennant : spec.classicalTennantRel = none := by rfl

/-- Translation of derivations between `CalcSpec`s sharing `PureClassCore`. -/
structure PureClassNFTranslation (spec₁ spec₂ : CalcSpec P ar) : Prop where
  core₁ : PureClassCore spec₁
  core₂ : PureClassCore spec₂
  cut_imp : spec₁.allowCut = true → spec₂.allowCut = true
  hasRef_imp : spec₁.hasRef = true → spec₂.hasRef = true
  has2LL_imp : spec₁.has2LL = true → spec₂.has2LL = true
  onExtraAx : ∀ {s}, s ∈ spec₁.extraAxioms → Proves spec₂ s
  onQuineEqR : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasQuineEq = true → ∀ a t t', LocallyClosedTerm t → LocallyClosedTerm t' →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪ paramsTerm t' →
    Proves spec₂ ⟨memAtom memPred hmem (.param a) t ::ₘ Γ,
      memAtom memPred hmem (.param a) t' ::ₘ Δ⟩ →
    Proves spec₂ ⟨memAtom memPred hmem (.param a) t' ::ₘ Γ,
      memAtom memPred hmem (.param a) t ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩
  onQuineEqL : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasQuineEq = true → ∀ b t t', LocallyClosedTerm t → LocallyClosedTerm t' →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, memAtom memPred hmem (.param b) t ::ₘ
      memAtom memPred hmem (.param b) t' ::ₘ Δ⟩ →
    Proves spec₂ ⟨memAtom memPred hmem (.param b) t ::ₘ
      memAtom memPred hmem (.param b) t' ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨.eq t t' ::ₘ Γ, Δ⟩
  onNFAbsL : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasNFAbs = true → ∀ x t, LocallyClosedTerm t → ∀ {φ}, φ ∈ spec₁.isStratified →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨memAtom memPred hmem t (.tfo x φ) ::ₘ Γ, Δ⟩
  onNFAbsR : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasNFAbs = true → ∀ x t, LocallyClosedTerm t → ∀ {φ}, φ ∈ spec₁.isStratified →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, memAtom memPred hmem t (.tfo x φ) ::ₘ Δ⟩
  onThreeLL : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.has3LL = true → ∀ t t', LocallyClosedTerm t → LocallyClosedTerm t' → ∀ {φ₁ φ₂},
    IsThreeLLPair memPred hmem t t' φ₁ φ₂ → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, φ₁ ::ₘ Δ⟩ → Proves spec₂ ⟨φ₂ ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨Γ, Δ⟩
  onNFTennantR : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasNFTennant = true → ∀ x a t, LocallyClosedTerm t →
    ∀ {φ}, LocallyClosedTerm (.tfo x φ) → φ ∈ spec₁.isStratified →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t →
    Proves spec₂ ⟨instBVarFormula x (.param a) φ ::ₘ Γ,
      memAtom memPred hmem (.param a) t ::ₘ Δ⟩ →
    Proves spec₂ ⟨memAtom memPred hmem (.param a) t ::ₘ Γ,
      instBVarFormula x (.param a) φ ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩
  onNFTennantL1 : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasNFTennant = true → ∀ x b t, LocallyClosedTerm t →
    ∀ {φ}, LocallyClosedTerm (.tfo x φ) → φ ∈ spec₁.isStratified →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩ →
    Proves spec₂ ⟨memAtom memPred hmem (.param b) t ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  onNFTennantL2 : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.hasNFTennant = true → ∀ x b t, LocallyClosedTerm t →
    ∀ {φ}, LocallyClosedTerm (.tfo x φ) → φ ∈ spec₁.isStratified →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, memAtom memPred hmem (.param b) t ::ₘ Δ⟩ →
    Proves spec₂ ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  onTwoLLPrime : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.has2LLPrime = true → ∀ x t t', LocallyClosedTerm t → LocallyClosedTerm t' →
    ∀ args {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, instBVarFormula x t (.pred memPred args) ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, instBVarFormula x t' (.pred memPred args) ::ₘ Δ⟩
  onThreeLLPrime : spec₁.has3LLPrime = true → ∀ t t' t'',
    LocallyClosedTerm t → LocallyClosedTerm t' → LocallyClosedTerm t'' →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, .eq t t'' ::ₘ Δ⟩ →
    Proves spec₂ ⟨.eq t' t'' ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩
  onTwoLLDoublePrime : ∀ {memPred hmem}, spec₁.nfSetData = some ⟨memPred, hmem⟩ →
    spec₁.has2LLDoublePrime = true → ∀ x t t', LocallyClosedTerm t → LocallyClosedTerm t' →
    ∀ {φ}, ((∃ args, φ = .pred memPred args) ∨
      (∃ b c, instBVarFormula x t' φ = .eq (.param b) (.param c))) →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩ →
    Proves spec₂ ⟨Γ, instBVarFormula x t' φ ::ₘ Δ⟩
  onTrRule : spec₁.hasTr = true → ∀ a b t, LocallyClosedTerm t →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq (.param a) t ::ₘ Δ⟩ → Proves spec₂ ⟨.eq t (.param b) ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩
  onERule : spec₁.hasE = true → ∀ a b t, LocallyClosedTerm t →
    ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq (.param a) t ::ₘ Δ⟩ → Proves spec₂ ⟨.eq (.param b) t ::ₘ Γ, Δ⟩ →
    Proves spec₂ ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩
  onThreeLLPrimeRestricted : spec₁.has3LLPrimeRestricted = true → ∀ t t' t'',
    LocallyClosedTerm t → LocallyClosedTerm t' → LocallyClosedTerm t'' →
    AtLeastTwoComplex t t' t'' → ∀ {Γ Δ : Multiset (TFOFormula P ar)},
    Proves spec₂ ⟨Γ, .eq t t' ::ₘ Δ⟩ → Proves spec₂ ⟨Γ, .eq t t'' ::ₘ Δ⟩ →
    Proves spec₂ ⟨.eq t' t'' ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨Γ, Δ⟩

theorem PureClassNFTranslation.proves {spec₁ spec₂ : CalcSpec P ar}
    (tr : PureClassNFTranslation spec₁ spec₂) {s : Sequent P ar} (h : Proves spec₁ s) :
    Proves spec₂ s := by
  rcases h with ⟨d⟩; induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => exact tr.onExtraAx hs
  | cut h _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.cut (tr.cut_imp h) d₁ d₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih with ⟨d⟩; exact ⟨.allL tr.core₂.freeLogic x t ht (fun _ ↦ hp tr.core₁.pureQuant) d⟩
  | allR _ x a hf _ ih => rcases ih with ⟨d⟩; exact ⟨.allR tr.core₂.freeLogic x a hf d⟩
  | exL _ x a hf _ ih => rcases ih with ⟨d⟩; exact ⟨.exL tr.core₂.freeLogic x a hf d⟩
  | exR _ x t ht hp _ ih =>
    rcases ih with ⟨d⟩; exact ⟨.exR tr.core₂.freeLogic x t ht (fun _ ↦ hp tr.core₁.pureQuant) d⟩
  | ref hr t ht _ ih => rcases ih with ⟨d⟩; exact ⟨.ref (tr.hasRef_imp hr) t ht d⟩
  | twoLL h2 x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.twoLL (tr.has2LL_imp h2) x t₁ t₂ ht₁ ht₂ ha d₁ d₂⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h =>
    simp [tr.core₁.freeLogic, tr.core₁.strictPred, tr.core₁.hasRefPrime, tr.core₁.hasRefN,
      tr.core₁.has2LLRestricted, tr.core₁.has1LL, tr.core₁.hasExt, tr.core₁.hasAV,
      tr.core₁.hasExtAV, tr.core₁.hasWitnessParam] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h =>
    rw [tr.core₁.freeTennant] at h; cases h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    rw [tr.core₁.classTennant] at h; cases h
  | quineEqR n q a t t' ht ht' hf _ _ i₁ i₂ => exact tr.onQuineEqR n q a t t' ht ht' hf i₁ i₂
  | quineEqL n q b t t' ht ht' _ _ i₁ i₂ => exact tr.onQuineEqL n q b t t' ht ht' i₁ i₂
  | nfAbsL n a x t ht hs _ ih => exact tr.onNFAbsL n a x t ht hs ih
  | nfAbsR n a x t ht hs _ ih => exact tr.onNFAbsR n a x t ht hs ih
  | threeLL n h3 t t' ht ht' hp _ _ _ i₁ i₂ i₃ => exact tr.onThreeLL n h3 t t' ht ht' hp i₁ i₂ i₃
  | nfTennantR n htn x a t ht htφ hs hf _ _ i₁ i₂ =>
    exact tr.onNFTennantR n htn x a t ht htφ hs hf i₁ i₂
  | nfTennantL1 n htn x b t ht htφ hs _ _ i₁ i₂ =>
    exact tr.onNFTennantL1 n htn x b t ht htφ hs i₁ i₂
  | nfTennantL2 n htn x b t ht htφ hs _ _ i₁ i₂ =>
    exact tr.onNFTennantL2 n htn x b t ht htφ hs i₁ i₂
  | twoLLPrime n h2 x t t' ht ht' a _ _ i₁ i₂ => exact tr.onTwoLLPrime n h2 x t t' ht ht' a i₁ i₂
  | threeLLPrime h3 t t' t'' ht ht' ht'' _ _ _ i₁ i₂ i₃ =>
    exact tr.onThreeLLPrime h3 t t' t'' ht ht' ht'' i₁ i₂ i₃
  | twoLLDoublePrime n h2 x t t' ht ht' hφ _ _ i₁ i₂ =>
    exact tr.onTwoLLDoublePrime n h2 x t t' ht ht' hφ i₁ i₂
  | trRule h a b t ht _ _ i₁ i₂ => exact tr.onTrRule h a b t ht i₁ i₂
  | eRule h a b t ht _ _ i₁ i₂ => exact tr.onERule h a b t ht i₁ i₂
  | threeLLPrimeRestricted h t t' t'' ht ht' ht'' c _ _ _ i₁ i₂ i₃ =>
    exact tr.onThreeLLPrimeRestricted h t t' t'' ht ht' ht'' c i₁ i₂ i₃
  | weakL φ _ ih => rcases ih with ⟨d⟩; exact ⟨.weakL φ d⟩
  | weakR φ _ ih => rcases ih with ⟨d⟩; exact ⟨.weakR φ d⟩
  | contrL φ _ ih => rcases ih with ⟨d⟩; exact ⟨.contrL φ d⟩
  | contrR φ _ ih => rcases ih with ⟨d⟩; exact ⟨.contrR φ d⟩
  | negL _ ih => rcases ih with ⟨d⟩; exact ⟨.negL d⟩
  | negR _ ih => rcases ih with ⟨d⟩; exact ⟨.negR d⟩
  | andL _ ih => rcases ih with ⟨d⟩; exact ⟨.andL d⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.andR d₁ d₂⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.orL d₁ d₂⟩
  | orR _ ih => rcases ih with ⟨d⟩; exact ⟨.orR d⟩
  | impL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.impL d₁ d₂⟩
  | impR _ ih => rcases ih with ⟨d⟩; exact ⟨.impR d⟩
  | iffL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.iffL d₁ d₂⟩
  | iffR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨d₁⟩, ⟨d₂⟩⟩; exact ⟨.iffR d₁ d₂⟩

/-- Embeds a cut-free `TFODeriv spec.withoutCut` derivation into `TFODeriv spec`. -/
def derivOfWithoutCut {spec : CalcSpec P ar} :
    {s : Sequent P ar} → TFODeriv spec.withoutCut s → TFODeriv spec s
  | _, .ax φ Γ Δ => .ax φ Γ Δ
  | _, .extraAx hs => .extraAx hs
  | _, .cut h _ _ => by simp [CalcSpec.withoutCut] at h
  | _, .weakL φ d => .weakL φ (derivOfWithoutCut d)
  | _, .weakR φ d => .weakR φ (derivOfWithoutCut d)
  | _, .contrL φ d => .contrL φ (derivOfWithoutCut d)
  | _, .contrR φ d => .contrR φ (derivOfWithoutCut d)
  | _, .negL d => .negL (derivOfWithoutCut d)
  | _, .negR d => .negR (derivOfWithoutCut d)
  | _, .andL d => .andL (derivOfWithoutCut d)
  | _, .andR d₁ d₂ => .andR (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .orL d₁ d₂ => .orL (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .orR d => .orR (derivOfWithoutCut d)
  | _, .impL d₁ d₂ => .impL (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .impR d => .impR (derivOfWithoutCut d)
  | _, .iffL d₁ d₂ => .iffL (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .iffR d₁ d₂ => .iffR (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .allL hc x t ht hp d => .allL (spec := spec) hc x t ht hp (derivOfWithoutCut d)
  | _, .allR hc x a hf d => .allR (spec := spec) hc x a hf (derivOfWithoutCut d)
  | _, .exL hc x a hf d => .exL (spec := spec) hc x a hf (derivOfWithoutCut d)
  | _, .exR hc x t ht hp d => .exR (spec := spec) hc x t ht hp (derivOfWithoutCut d)
  | _, .allLF hf x t ht hp d => .allLF (spec := spec) hf x t ht hp (derivOfWithoutCut d)
  | _, .allRF hf x a hfr d => .allRF (spec := spec) hf x a hfr (derivOfWithoutCut d)
  | _, .exLF hf x a hfr d => .exLF (spec := spec) hf x a hfr (derivOfWithoutCut d)
  | _, .exRF hf x t ht hp d => .exRF (spec := spec) hf x t ht hp (derivOfWithoutCut d)
  | _, .strict hs t ht ha d => .strict (spec := spec) hs t ht ha (derivOfWithoutCut d)
  | _, .ref hr t ht d => .ref (spec := spec) hr t ht (derivOfWithoutCut d)
  | _, .refPrime hr b d => .refPrime (spec := spec) hr b (derivOfWithoutCut d)
  | _, .refN hr t ht d => .refN (spec := spec) hr t ht (derivOfWithoutCut d)
  | _, .twoLL h2 x t₁ t₂ ht₁ ht₂ ha d₁ d₂ =>
    .twoLL (spec := spec) h2 x t₁ t₂ ht₁ ht₂ ha (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .twoLLRestricted h2 x t₁ t₂ ht₁ ht₂ hr d₁ d₂ =>
    .twoLLRestricted (spec := spec) h2 x t₁ t₂ ht₁ ht₂ hr
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .oneLL h1 x t₁ t₂ ht₁ ht₂ hc d =>
    .oneLL (spec := spec) h1 x t₁ t₂ ht₁ ht₂ hc (derivOfWithoutCut d)
  | _, .ext he x a htφ htψ hf d₁ d₂ =>
    .ext (spec := spec) he x a htφ htψ hf (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .av ha x y ht₁ ht₂ hal d => .av (spec := spec) ha x y ht₁ ht₂ hal (derivOfWithoutCut d)
  | _, .extAV he x y a b ht₁ ht₂ hab hfa hfb d₁ d₂ =>
    .extAV (spec := spec) he x y a b ht₁ ht₂ hab hfa hfb
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .witnessParam hw a x ht hf d =>
    .witnessParam (spec := spec) hw a x ht hf (derivOfWithoutCut d)
  | _, .tennantFreeR hr x a t ht hf d₁ d₂ d₃ =>
    .tennantFreeR (spec := spec) hr x a t ht hf
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)
  | _, .tennantFreeE1 hr x b t ht d₁ d₂ d₃ =>
    .tennantFreeE1 (spec := spec) hr x b t ht
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)
  | _, .tennantFreeE2 hr x t ht d => .tennantFreeE2 (spec := spec) hr x t ht (derivOfWithoutCut d)
  | _, .tennantFreeE3 hr x b t ht d₁ d₂ =>
    .tennantFreeE3 (spec := spec) hr x b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .tennantFreeL1 hr x b t ht d₁ d₂ d₃ =>
    .tennantFreeL1 (spec := spec) hr x b t ht
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)
  | _, .tennantFreeL2 hr x t ht d => .tennantFreeL2 (spec := spec) hr x t ht (derivOfWithoutCut d)
  | _, .tennantFreeL3 hr x b t ht d₁ d₂ =>
    .tennantFreeL3 (spec := spec) hr x b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .tennantClassR hr x a t ht hf d₁ d₂ =>
    .tennantClassR (spec := spec) hr x a t ht hf (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .tennantClassL1 hr x b t ht d₁ d₂ =>
    .tennantClassL1 (spec := spec) hr x b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .tennantClassL2 hr x b t ht d₁ d₂ =>
    .tennantClassL2 (spec := spec) hr x b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .quineEqR hn hq a t t' ht ht' hf d₁ d₂ =>
    .quineEqR (spec := spec) hn hq a t t' ht ht' hf
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .quineEqL hn hq b t t' ht ht' d₁ d₂ =>
    .quineEqL (spec := spec) hn hq b t t' ht ht' (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .nfAbsL hn ha x t ht hs d => .nfAbsL (spec := spec) hn ha x t ht hs (derivOfWithoutCut d)
  | _, .nfAbsR hn ha x t ht hs d => .nfAbsR (spec := spec) hn ha x t ht hs (derivOfWithoutCut d)
  | _, .threeLL hn h3 t t' ht ht' hp d₁ d₂ d₃ =>
    .threeLL (spec := spec) hn h3 t t' ht ht' hp
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)
  | _, .nfTennantR hn htn x a t ht htφ hs hf d₁ d₂ =>
    .nfTennantR (spec := spec) hn htn x a t ht htφ hs hf
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .nfTennantL1 hn htn x b t ht htφ hs d₁ d₂ =>
    .nfTennantL1 (spec := spec) hn htn x b t ht htφ hs (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .nfTennantL2 hn htn x b t ht htφ hs d₁ d₂ =>
    .nfTennantL2 (spec := spec) hn htn x b t ht htφ hs (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .twoLLPrime hn h2 x t t' ht ht' args d₁ d₂ =>
    .twoLLPrime (spec := spec) hn h2 x t t' ht ht' args
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .threeLLPrime h3 t t' t'' ht ht' ht'' d₁ d₂ d₃ =>
    .threeLLPrime (spec := spec) h3 t t' t'' ht ht' ht''
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)
  | _, .twoLLDoublePrime hn h2 x t t' ht ht' hφ d₁ d₂ =>
    .twoLLDoublePrime (spec := spec) hn h2 x t t' ht ht' hφ
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .trRule htr a b t ht d₁ d₂ =>
    .trRule (spec := spec) htr a b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .eRule he a b t ht d₁ d₂ =>
    .eRule (spec := spec) he a b t ht (derivOfWithoutCut d₁) (derivOfWithoutCut d₂)
  | _, .threeLLPrimeRestricted h3 t t' t'' ht ht' ht'' hc d₁ d₂ d₃ =>
    .threeLLPrimeRestricted (spec := spec) h3 t t' t'' ht ht' ht'' hc
      (derivOfWithoutCut d₁) (derivOfWithoutCut d₂) (derivOfWithoutCut d₃)

theorem cutFreeToProves {spec : CalcSpec P ar} {s : Sequent P ar} (h : CutFreeProves spec s) :
    Proves spec s :=
  let ⟨d⟩ := h; ⟨derivOfWithoutCut d⟩

theorem contract_pair_ant {spec : CalcSpec P ar} (Γ Ξ : Multiset (TFOFormula P ar))
    {Θ : Multiset (TFOFormula P ar)}
    (h : Proves spec ⟨Ξ + (Γ + Ξ), Θ⟩) : Proves spec ⟨Γ + Ξ, Θ⟩ := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons ψ l ih =>
    rcases h with ⟨d⟩
    have hseq : (ψ ::ₘ l) + (Γ + (ψ ::ₘ l)) = ψ ::ₘ ψ ::ₘ (l + (Γ + l)) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [hseq] at d
    have hres := ih (ψ ::ₘ Γ) ⟨by
      simpa only [Multiset.cons_add, Multiset.add_cons] using TFODeriv.contrL ψ d⟩
    have hseq₂ : Γ + (ψ ::ₘ l) = (ψ ::ₘ Γ) + l := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rwa [hseq₂]

theorem contract_pair_suc {spec : CalcSpec P ar} (Δ Θ : Multiset (TFOFormula P ar))
    {Ξ : Multiset (TFOFormula P ar)}
    (h : Proves spec ⟨Ξ, Θ + (Δ + Θ)⟩) : Proves spec ⟨Ξ, Δ + Θ⟩ := by
  induction Θ using Multiset.induction_on generalizing Δ with
  | empty => simpa using h
  | cons ψ l ih =>
    rcases h with ⟨d⟩
    have hseq : (ψ ::ₘ l) + (Δ + (ψ ::ₘ l)) = ψ ::ₘ ψ ::ₘ (l + (Δ + l)) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [hseq] at d
    have hres := ih (ψ ::ₘ Δ) ⟨by
      simpa only [Multiset.cons_add, Multiset.add_cons] using TFODeriv.contrR ψ d⟩
    have hseq₂ : Δ + (ψ ::ₘ l) = (ψ ::ₘ Δ) + l := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rwa [hseq₂]

theorem contract_triple_ant {spec : CalcSpec P ar} (Ξ : Multiset (TFOFormula P ar))
    {Θ : Multiset (TFOFormula P ar)}
    (h : Proves spec ⟨Ξ + (Ξ + Ξ), Θ⟩) : Proves spec ⟨Ξ, Θ⟩ := by
  have h1 : Proves spec ⟨Ξ + ((0 + Ξ) + Ξ), Θ⟩ := by simpa only [zero_add] using h
  have h2 : Proves spec ⟨Ξ + (0 + Ξ), Θ⟩ := by
    simpa only [zero_add, add_zero] using contract_pair_ant (0 + Ξ) Ξ h1
  simpa only [zero_add] using contract_pair_ant 0 Ξ h2

theorem contract_triple_suc {spec : CalcSpec P ar} (Θ : Multiset (TFOFormula P ar))
    {Ξ : Multiset (TFOFormula P ar)}
    (h : Proves spec ⟨Ξ, Θ + (Θ + Θ)⟩) : Proves spec ⟨Ξ, Θ⟩ := by
  have h2 : Proves spec ⟨Ξ, Θ + Θ⟩ := contract_pair_suc Θ Θ h
  have h3 : Proves spec ⟨Ξ, 0 + Θ⟩ := contract_pair_suc 0 Θ (by simpa only [zero_add] using h2)
  simpa only [zero_add] using h3

/-- Forward elimination of a proven biconditional `⇒ φ ↔ ψ` to `φ ⇒ ψ`. -/
def iffElimLeft {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    {φ ψ : TFOFormula P ar} (d : TFODeriv spec ⟨0, {.iff φ ψ}⟩) :
    TFODeriv spec ⟨{φ}, {ψ}⟩ := by
  have hax : TFODeriv spec ⟨{.iff φ ψ, φ}, {ψ}⟩ :=
    .iffL (.ax φ 0 (ψ ::ₘ {ψ})) (by rw [Multiset.cons_swap]; exact .ax ψ (φ ::ₘ {φ}) 0)
  simpa using TFODeriv.cut hcut d hax

/-- Backward elimination of a proven biconditional `⇒ φ ↔ ψ` to `ψ ⇒ φ`. -/
def iffElimRight {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    {φ ψ : TFOFormula P ar} (d : TFODeriv spec ⟨0, {.iff φ ψ}⟩) :
    TFODeriv spec ⟨{ψ}, {φ}⟩ := by
  have hax : TFODeriv spec ⟨{.iff φ ψ, ψ}, {φ}⟩ :=
    .iffL (by rw [Multiset.cons_swap]; exact .ax ψ 0 (φ ::ₘ {φ})) (.ax φ (ψ ::ₘ {ψ}) 0)
  simpa using TFODeriv.cut hcut d hax

theorem cut_binary {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    {φ₁ φ₂ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨Γ, φ₁ ::ₘ Δ⟩) (d₂ : TFODeriv spec ⟨Γ, φ₂ ::ₘ Δ⟩)
    (d0 : TFODeriv spec ⟨φ₁ ::ₘ φ₂ ::ₘ 0, ψ ::ₘ 0⟩) : Proves spec ⟨Γ, ψ ::ₘ Δ⟩ := by
  have c1 := TFODeriv.cut hcut d₁ d0
  have c1' : TFODeriv spec ⟨φ₂ ::ₘ Γ, Δ + (ψ ::ₘ 0)⟩ := by
    simpa only [Multiset.cons_add, Multiset.add_cons, add_zero] using c1
  have c2 : TFODeriv spec ⟨Γ + (0 + Γ), (ψ ::ₘ Δ) + (0 + (ψ ::ₘ Δ))⟩ := by
    have c2raw := TFODeriv.weakR ψ (TFODeriv.cut hcut d₂ c1')
    have h1 : Γ + Γ = Γ + (0 + Γ) := by simp only [zero_add]
    have h2 : ψ ::ₘ (Δ + (Δ + (ψ ::ₘ 0))) = (ψ ::ₘ Δ) + (0 + (ψ ::ₘ Δ)) := by
      simp only [Multiset.cons_add, Multiset.add_cons, add_zero, zero_add]
    rwa [h1, h2] at c2raw
  have h3 : Proves spec ⟨0 + Γ, (ψ ::ₘ Δ) + (0 + (ψ ::ₘ Δ))⟩ :=
    contract_pair_ant 0 Γ ⟨c2⟩
  have h4 : Proves spec ⟨0 + Γ, 0 + (ψ ::ₘ Δ)⟩ :=
    contract_pair_suc 0 (ψ ::ₘ Δ) h3
  simpa only [zero_add] using h4

/-! ### Height-Preserving Parameter Permutation on NF Derivations -/

/-- Closure condition ensuring that a classical NF `CalcSpec` is invariant under bijective
parameter permutations `σ : Equiv.Perm ℕ`. -/
structure PermParamClosed (spec : CalcSpec P ar) : Prop where
  core : PureClassCore spec
  extraAxioms_perm :
    ∀ {σ : Equiv.Perm ℕ} {s : Sequent P ar},
      s ∈ spec.extraAxioms → permParamSequent σ s ∈ spec.extraAxioms
  isStratified_perm :
    ∀ {σ : Equiv.Perm ℕ} {φ : TFOFormula P ar},
      φ ∈ spec.isStratified → permParamFormula σ φ ∈ spec.isStratified

/-- Automatic `PermParamClosed` instance for NF calculi without extra axioms whose stratification
predicate is `IsStratified memPred hmem`. -/
theorem permParamClosed_of_nf {spec : CalcSpec P ar} {memPred : P} {hmem : ar memPred = 2}
    (hcore : PureClassCore spec) (hex : spec.extraAxioms = ∅)
    (hstrat : spec.isStratified = Set.ofPred (IsStratified memPred hmem)) :
    PermParamClosed spec where
  core := hcore
  extraAxioms_perm := fun h ↦ by simp [hex] at h
  isStratified_perm := fun {σ _} h ↦ by
    rw [hstrat] at h ⊢; exact isStratified_permParam (hmem := hmem) σ h

private def castSeqNF {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_castSeqNF {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeqNF d h).height = d.height := by
  subst h; rfl

/-- Height-preserving parameter permutation on `TFODeriv` trees for any `PermParamClosed`
calculus (`GSNF`, `GTNF`, `GTNF'`, and their cut-free restrictions). -/
theorem exists_permParam_deriv {spec : CalcSpec P ar} (hclosed : PermParamClosed spec)
    (σ : Equiv.Perm ℕ) {s : Sequent P ar} (d : TFODeriv spec s) :
    ∃ d' : TFODeriv spec (permParamSequent σ s), d'.height = d.height := by
  induction d with
  | ax φ Γ Δ =>
    refine ⟨castSeqNF (.ax (permParamFormula σ φ) (permParamMultiset σ Γ)
      (permParamMultiset σ Δ)) (by simp only [permParamSequent_mk, permParamMultiset_cons]),
      by rw [height_castSeqNF]; rfl⟩
  | extraAx hs =>
    exact ⟨.extraAx (hclosed.extraAxioms_perm hs), rfl⟩
  | cut hcut _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.cut hcut hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_add]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | weakL φ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (permParamSequent_mk σ _ _)
    refine ⟨castSeqNF (.weakL (permParamFormula σ φ) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | weakR φ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (permParamSequent_mk σ _ _)
    refine ⟨castSeqNF (.weakR (permParamFormula σ φ) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | contrL φ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.contrL (permParamFormula σ φ) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | contrR φ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.contrR (permParamFormula σ φ) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | negL _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.negL hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | negR _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.negR hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | andL _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.andL hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.andR hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.orL hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | orR _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.orR hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.impL hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | impR _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.impR hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.iffL hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.iffR hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @allL hclass x t ht hpure φ Γ₀ Δ₀ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    refine ⟨castSeqNF (.allL hclass x (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      (fun hp ↦ (isParamTerm_permParam σ t).mpr (hpure hp)) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | @allR hclass x a φ Γ₀ Δ₀ hfresh _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm]; rfl)
    have hfresh' : σ a ∉ paramsMultiset (permParamMultiset σ Γ₀) ∪
        paramsMultiset (permParamMultiset σ Δ₀) ∪ paramsFormula (permParamFormula σ φ) := by
      simpa only [Finset.mem_union, mem_paramsMultiset_permParam, mem_paramsFormula_permParam,
        Equiv.symm_apply_apply] using hfresh
    refine ⟨castSeqNF (.allR hclass x (σ a) hfresh' hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | @exL hclass x a φ Γ₀ Δ₀ hfresh _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm]; rfl)
    have hfresh' : σ a ∉ paramsMultiset (permParamMultiset σ Γ₀) ∪
        paramsMultiset (permParamMultiset σ Δ₀) ∪ paramsFormula (permParamFormula σ φ) := by
      simpa only [Finset.mem_union, mem_paramsMultiset_permParam, mem_paramsFormula_permParam,
        Equiv.symm_apply_apply] using hfresh
    refine ⟨castSeqNF (.exL hclass x (σ a) hfresh' hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | @exR hclass x t ht hpure φ Γ₀ Δ₀ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    refine ⟨castSeqNF (.exR hclass x (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      (fun hp ↦ (isParamTerm_permParam σ t).mpr (hpure hp)) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h =>
    simp [hclosed.core.freeLogic, hclosed.core.strictPred, hclosed.core.hasRefPrime,
      hclosed.core.hasRefN, hclosed.core.has2LLRestricted, hclosed.core.has1LL,
      hclosed.core.hasExt, hclosed.core.hasAV, hclosed.core.hasExtAV,
      hclosed.core.hasWitnessParam] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h =>
    rw [hclosed.core.freeTennant] at h; cases h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    rw [hclosed.core.classTennant] at h; cases h
  | ref hr t ht _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    refine ⟨castSeqNF (.ref hr (permParamTerm σ t) ((locallyClosedTerm_permParam σ t).mpr ht) hc)
      (permParamSequent_mk σ _ _).symm, ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | twoLL h2 x t₁ t₂ ht₁ ht₂ hatom _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    refine ⟨castSeqNF (.twoLL h2 x (permParamTerm σ t₁) (permParamTerm σ t₂)
      ((locallyClosedTerm_permParam σ t₁).mpr ht₁)
      ((locallyClosedTerm_permParam σ t₂).mpr ht₂)
      ((isAtomic_permParam σ _).mpr hatom) hc₁ hc₂)
      (by
        simp only [permParamSequent_mk, permParamMultiset_cons,
          permParamFormula_instBVarFormula]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @quineEqR memPred hmem hnf hq a t t' ht ht' Γ₀ Δ₀ hfresh _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    have hmem_perm (u v : TFOTerm P ar) :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then u else v) =
          .pred memPred fun i ↦
            if i.val = 0 then permParamTerm σ u else permParamTerm σ v := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm, permParamTerm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm, permParamTerm]; rfl)
    have hfresh' : σ a ∉ paramsMultiset (permParamMultiset σ Γ₀) ∪
        paramsMultiset (permParamMultiset σ Δ₀) ∪
        paramsTerm (permParamTerm σ t) ∪ paramsTerm (permParamTerm σ t') := by
      simpa only [Finset.mem_union, mem_paramsMultiset_permParam, mem_paramsTerm_permParam,
        Equiv.symm_apply_apply] using hfresh
    refine ⟨castSeqNF (.quineEqR hnf hq (σ a) (permParamTerm σ t) (permParamTerm σ t')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht') hfresh' hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @quineEqL memPred hmem hnf hq b t t' ht ht' _ _ _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    have hmem_perm (u v : TFOTerm P ar) :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then u else v) =
          .pred memPred fun i ↦
            if i.val = 0 then permParamTerm σ u else permParamTerm σ v := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm, permParamTerm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm, permParamTerm]; rfl)
    refine ⟨castSeqNF (.quineEqL hnf hq (σ b) (permParamTerm σ t) (permParamTerm σ t')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht') hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @nfAbsL memPred hmem hnf habs x t ht φ hstrat _ _ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    have hmem_abs :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
          .pred memPred fun i ↦
            if i.val = 0 then permParamTerm σ t else .tfo x (permParamFormula σ φ) := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    refine ⟨castSeqNF (.nfAbsL hnf habs x (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      (hclosed.isStratified_perm hstrat) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, hmem_abs]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | @nfAbsR memPred hmem hnf habs x t ht φ hstrat _ _ _ ih =>
    rcases ih with ⟨d', h⟩
    let hc := castSeqNF d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    have hmem_abs :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
          .pred memPred fun i ↦
            if i.val = 0 then permParamTerm σ t else .tfo x (permParamFormula σ φ) := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    refine ⟨castSeqNF (.nfAbsR hnf habs x (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      (hclosed.isStratified_perm hstrat) hc)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, hmem_abs]), ?_⟩
    rw [height_castSeqNF]; change _ + 1 = _ + 1; dsimp only [hc]; rw [height_castSeqNF, h]
  | threeLL hnf h3 t t' ht ht' hpair _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁, ih₂, ih₃ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩, ⟨d₃', h₃⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    let hc₃ := castSeqNF d₃' (by simp only [permParamSequent_mk, permParamMultiset_cons]; rfl)
    refine ⟨castSeqNF (.threeLL hnf h3 (permParamTerm σ t) (permParamTerm σ t')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht')
      (isThreeLLPair_permParam σ hpair) hc₁ hc₂ hc₃)
      (permParamSequent_mk σ _ _).symm, ?_⟩
    rw [height_castSeqNF]; change max _ (max _ _) + 1 = max _ (max _ _) + 1
    dsimp only [hc₁, hc₂, hc₃]
    rw [height_castSeqNF, height_castSeqNF, height_castSeqNF, h₁, h₂, h₃]
  | @nfTennantR memPred hmem hnf htn x a t ht φ htφ hstrat Γ₀ Δ₀ hfresh _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    have hmem_perm :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then .param a else t) =
          .pred memPred fun i ↦
            if i.val = 0 then .param (σ a) else permParamTerm σ t := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm, hmem_perm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm, hmem_perm]; rfl)
    have hfresh' : σ a ∉ paramsMultiset (permParamMultiset σ Γ₀) ∪
        paramsMultiset (permParamMultiset σ Δ₀) ∪
        paramsFormula (permParamFormula σ φ) ∪ paramsTerm (permParamTerm σ t) := by
      simpa only [Finset.mem_union, mem_paramsMultiset_permParam, mem_paramsFormula_permParam,
        mem_paramsTerm_permParam, Equiv.symm_apply_apply] using hfresh
    refine ⟨castSeqNF (.nfTennantR hnf htn x (σ a) (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ (.tfo x φ)).mpr htφ)
      (hclosed.isStratified_perm hstrat) hfresh' hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @nfTennantL1 memPred hmem hnf htn x b t ht φ htφ hstrat _ _ _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    have hmem_perm :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then .param b else t) =
          .pred memPred fun i ↦
            if i.val = 0 then .param (σ b) else permParamTerm σ t := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm]; rfl)
    let hc₂ := castSeqNF d₂'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm]; rfl)
    refine ⟨castSeqNF (.nfTennantL1 hnf htn x (σ b) (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ (.tfo x φ)).mpr htφ)
      (hclosed.isStratified_perm hstrat) hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | @nfTennantL2 memPred hmem hnf htn x b t ht φ htφ hstrat _ _ _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    have hmem_perm :
        permParamFormula σ (.pred memPred fun i ↦ if i.val = 0 then .param b else t) =
          .pred memPred fun i ↦
            if i.val = 0 then .param (σ b) else permParamTerm σ t := by
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, hmem_perm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamTerm]; rfl)
    refine ⟨castSeqNF (.nfTennantL2 hnf htn x (σ b) (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ (.tfo x φ)).mpr htφ)
      (hclosed.isStratified_perm hstrat) hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | twoLLPrime hnf h2 x t t' ht ht' args _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
        permParamFormula]; rfl)
    refine ⟨castSeqNF (.twoLLPrime hnf h2 x (permParamTerm σ t) (permParamTerm σ t')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht')
      (fun i ↦ permParamTerm σ (args i)) hc₁ hc₂)
      (by
        simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamFormula]), ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | threeLLPrime h3 t t' t'' ht ht' ht'' _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁, ih₂, ih₃ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩, ⟨d₃', h₃⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₃ := castSeqNF d₃'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    refine ⟨castSeqNF (.threeLLPrime h3 (permParamTerm σ t) (permParamTerm σ t')
      (permParamTerm σ t'')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht')
      ((locallyClosedTerm_permParam σ t'').mpr ht'') hc₁ hc₂ hc₃)
      (permParamSequent_mk σ _ _).symm, ?_⟩
    rw [height_castSeqNF]; change max _ (max _ _) + 1 = max _ (max _ _) + 1
    dsimp only [hc₁, hc₂, hc₃]
    rw [height_castSeqNF, height_castSeqNF, height_castSeqNF, h₁, h₂, h₃]
  | @twoLLDoublePrime memPred hmem hnf h2 x t t' ht ht' φ hφ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons,
        permParamFormula_instBVarFormula]; rfl)
    have hφ' : (∃ args, permParamFormula σ φ = .pred memPred args) ∨
        (∃ b c, instBVarFormula x (permParamTerm σ t') (permParamFormula σ φ) =
          .eq (.param b) (.param c)) := by
      rcases hφ with ⟨args, rfl⟩ | ⟨b, c, heq⟩
      · exact Or.inl ⟨fun i ↦ permParamTerm σ (args i), rfl⟩
      · exact Or.inr ⟨σ b, σ c, by
          rw [← permParamFormula_instBVarFormula, heq]; rfl⟩
    refine ⟨castSeqNF (.twoLLDoublePrime hnf h2 x (permParamTerm σ t) (permParamTerm σ t')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht') hφ' hc₁ hc₂)
      (by
        simp only [permParamSequent_mk, permParamMultiset_cons,
          permParamFormula_instBVarFormula]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | trRule htr a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]; rfl)
    refine ⟨castSeqNF (.trRule htr (σ a) (σ b) (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht) hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | eRule he a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩⟩
    let hc₁ := castSeqNF d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]; rfl)
    let hc₂ := castSeqNF d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]; rfl)
    refine ⟨castSeqNF (.eRule he (σ a) (σ b) (permParamTerm σ t)
      ((locallyClosedTerm_permParam σ t).mpr ht) hc₁ hc₂)
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula, permParamTerm]),
      ?_⟩
    rw [height_castSeqNF]; change max _ _ + 1 = max _ _ + 1
    dsimp only [hc₁, hc₂]; rw [height_castSeqNF, height_castSeqNF, h₁, h₂]
  | threeLLPrimeRestricted h3 t t' t'' ht ht' ht'' hcomp _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁, ih₂, ih₃ with ⟨⟨d₁', h₁⟩, ⟨d₂', h₂⟩, ⟨d₃', h₃⟩⟩
    let hc₁ := castSeqNF d₁'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₂ := castSeqNF d₂'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    let hc₃ := castSeqNF d₃'
      (by simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula]; rfl)
    refine ⟨castSeqNF (.threeLLPrimeRestricted h3 (permParamTerm σ t) (permParamTerm σ t')
      (permParamTerm σ t'')
      ((locallyClosedTerm_permParam σ t).mpr ht)
      ((locallyClosedTerm_permParam σ t').mpr ht')
      ((locallyClosedTerm_permParam σ t'').mpr ht'')
      (atLeastTwoComplex_permParam σ hcomp) hc₁ hc₂ hc₃)
      (permParamSequent_mk σ _ _).symm, ?_⟩
    rw [height_castSeqNF]; change max _ (max _ _) + 1 = max _ (max _ _) + 1
    dsimp only [hc₁, hc₂, hc₃]
    rw [height_castSeqNF, height_castSeqNF, height_castSeqNF, h₁, h₂, h₃]

/-- Height-preserving parameter permutation admissibility for `ProvesWithin`. -/
theorem permParam_provesWithin {spec : CalcSpec P ar} (hclosed : PermParamClosed spec)
    (σ : Equiv.Perm ℕ) {k : ℕ} {s : Sequent P ar} (h : ProvesWithin spec k s) :
    ProvesWithin spec k (permParamSequent σ s) := by
  rcases h with ⟨d, hd⟩
  rcases exists_permParam_deriv hclosed σ d with ⟨d', hd'⟩
  exact ⟨d', hd' ▸ hd⟩

end NFTranslation

end Papers.arxiv_2412_01414
