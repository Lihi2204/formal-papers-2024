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

public import Papers.arxiv_2412_01414.ParamSubst

/-!
# Tennant's T-Theory of Term-Forming Operators (`GTNFFOLI`, `GTCFOLI`, `LA`, `HA`)

Formalization of Section 3.2 of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of
the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`, lines 554–848):

- Sequent calculi `GTNFFOLI R`, `GTCFOLI R`, and `GTCFOLIPure R`, plus their parameter
  substitution closure (`ParamSubstClosed`).
- Equivalence of Tennant's elimination rules `(⇒τE1–3)` and left rules `(τ⇒1–3)` in
  `GTNFFOLI R` (`freeElim_iff_freeLeft`).
- Lambert's Axiom `LA` (`∀y (y = τx φ(x) ↔ ∀x (φ(x) ↔ x R y))`), cut-free in `GTNFFOLI R` and
  `GTCFOLI R`; Hintikka's Axiom `HA` (`t = τx φ(x) ↔ ∀x (φ(x) ↔ x R t)`), cut-free in
  `GTCFOLI R`; and full provability equivalence of `GTCFOLI R` with `GCI + HA` and `GCI + LA`.
- Cut-free derivability of `EXT` and `AV` in `GTCFOLI R` and (conditional on `E(τx φ(x))`) in
  `GTNFFOLI R`, plus unconditional cut-free derivability of the converse of `EXT` in both
  `GTCFOLI R` and `GTNFFOLI R`.
- Fixed-point collapse `∀x (φ(x) ↔ x R τx φ(x))` in `GTCFOLI R`, yielding classical inconsistency
  (`⟨0, 0⟩`) for `R = (=)` (iota contradiction) and `R = (∈)` (unrestricted comprehension and
  Russell's paradox).

## Main declarations

- `IsTennantRel`, `isTennantRel_eq`, `isTennantRel_pred2`, `GTNFFOLI`, `GTCFOLI`,
  `GTCFOLIPure`, `paramSubstClosed_gt_nffoli`, `paramSubstClosed_gt_cfoli`,
  `paramSubstClosed_gt_cfoli_pure`
- `IsFreeVariantDeriv`, `IsFreeElimDeriv`, `IsFreeLeftDeriv`, `freeL1_of_freeE1`,
  `freeL2_of_freeE2`, `freeL3_of_freeE3`, `freeE1_of_freeL1`, `freeE2_of_freeL2`,
  `freeE3_of_freeL3`, `freeElim_iff_freeLeft`
- `lambertAxiomFormula`, `hintikkaAxiomFormula`, `gt_nffoli_proves_lambert`,
  `gt_cfoli_proves_hintikka_mp`, `gt_cfoli_proves_hintikka_mpr`, `gt_cfoli_proves_hintikka`,
  `gt_cfoli_proves_lambert`, `hintikkaAxioms`, `lambertAxioms`, `gci_ha_tennantClassR`,
  `gci_ha_tennantClassL1`, `gci_ha_tennantClassL2`, `gt_cfoli_iff_gci_hintikka`,
  `gt_cfoli_iff_gci_lambert`
- `gt_cfoli_proves_ext`, `gt_cfoli_proves_av`, `gt_nffoli_proves_ext`, `gt_nffoli_proves_av`,
  `gt_cfoli_proves_ext_converse`, `gt_nffoli_proves_ext_converse`
- `gt_cfoli_proves_fixedPoint`, `iotaRel`, `gt_cfoli_iota_inconsistent`, `memRel`,
  `gt_cfoli_comprehension`, `gt_cfoli_russell_inconsistent`

## Source correspondence

- `main.tex` (`\subsection{The Formalisation of T-theory}`,
  lines 554–848, `arXiv:2412.01414`).

## Formalization Notes

- In `main.tex` lines 583 and 646, the side condition of `(⇒τ)` omits `a ∉ params(t)`; repaired in
  `TFODeriv.tennantFreeR` and `TFODeriv.tennantClassR` (see `README.md#formalization-notes`).
- In `main.tex` line 746, `EXT` and `AV` in `GTNFFOLI` require `E(τx φ(x))`
  (`TTheoryCounterexamples`, `not_gt_nffoli_proves_unconditional_ext`,
  `not_gt_nffoli_proves_unconditional_av`).
-/

public section

namespace Papers.arxiv_2412_01414

universe u

noncomputable section TTheory

variable {P : Type u} {ar : P → ℕ}

/-! ### Private Structural, Multiset, and Calculus Embedding Helpers -/

private def castAntAC {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ⟩)
    (h : Γ₁ = Γ₂ := by
      simp only [Multiset.insert_eq_cons, Multiset.cons_zero, ← Multiset.singleton_add, add_zero]
      ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ⟩ :=
  TFODeriv.castAnt h d

private def castSucAC {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ, Δ₁⟩)
    (h : Δ₁ = Δ₂ := by
      simp only [Multiset.insert_eq_cons, Multiset.cons_zero, ← Multiset.singleton_add, add_zero]
      ac_rfl) :
    TFODeriv spec ⟨Γ, Δ₂⟩ :=
  TFODeriv.castSuc h d

private def axFrom {spec : CalcSpec P ar} (φ : TFOFormula P ar)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hΓ : φ ∈ Γ := by simp) (hΔ : φ ∈ Δ := by simp) :
    TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  have d : TFODeriv spec ⟨φ ::ₘ Γ.erase φ, φ ::ₘ Δ.erase φ⟩ :=
    .ax φ (Γ.erase φ) (Δ.erase φ)
  exact (d.castAnt (Multiset.cons_erase hΓ)).castSuc (Multiset.cons_erase hΔ)

private theorem coe_cons_multiset {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = {a} + (l : Multiset α) := rfl

private def contrLList {spec : CalcSpec P ar} :
    ∀ (l : List (TFOFormula P ar)) {Γ Δ : Multiset (TFOFormula P ar)},
      TFODeriv spec ⟨(l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) + Γ, Δ⟩ →
      TFODeriv spec ⟨(l : Multiset (TFOFormula P ar)) + Γ, Δ⟩
  | [], _, _, d => d
  | φ :: l, Γ, Δ, d =>
    let d' : TFODeriv spec ⟨φ ::ₘ φ ::ₘ ((l : Multiset _) + (l : Multiset _) + Γ), Δ⟩ :=
      castAntAC d (by simp only [coe_cons_multiset, ← Multiset.singleton_add]; ac_rfl)
    castAntAC (contrLList l (Γ := φ ::ₘ Γ) (castAntAC (.contrL φ d')))
      (by simp only [coe_cons_multiset, ← Multiset.singleton_add]; ac_rfl)

private def contrRList {spec : CalcSpec P ar} :
    ∀ (l : List (TFOFormula P ar)) {Γ Δ : Multiset (TFOFormula P ar)},
      TFODeriv spec ⟨Γ, (l : Multiset (TFOFormula P ar)) + (l : Multiset (TFOFormula P ar)) + Δ⟩ →
      TFODeriv spec ⟨Γ, (l : Multiset (TFOFormula P ar)) + Δ⟩
  | [], _, _, d => d
  | φ :: l, Γ, Δ, d =>
    let d' : TFODeriv spec ⟨Γ, φ ::ₘ φ ::ₘ ((l : Multiset _) + (l : Multiset _) + Δ)⟩ :=
      castSucAC d (by simp only [coe_cons_multiset, ← Multiset.singleton_add]; ac_rfl)
    castSucAC (contrRList l (Δ := φ ::ₘ Δ) (castSucAC (.contrR φ d')))
      (by simp only [coe_cons_multiset, ← Multiset.singleton_add]; ac_rfl)

private def contrLMultiset {spec : CalcSpec P ar}
    (Ψ Γ Δ : Multiset (TFOFormula P ar))
    (d : TFODeriv spec ⟨Ψ + Ψ + Γ, Δ⟩) : TFODeriv spec ⟨Ψ + Γ, Δ⟩ :=
  (contrLList Ψ.toList
    (d.castAnt (by rw [Multiset.coe_toList]))).castAnt (by rw [Multiset.coe_toList])

private def contrRMultiset {spec : CalcSpec P ar}
    (Ψ Γ Δ : Multiset (TFOFormula P ar))
    (d : TFODeriv spec ⟨Γ, Ψ + Ψ + Δ⟩) : TFODeriv spec ⟨Γ, Ψ + Δ⟩ :=
  (contrRList Ψ.toList
    (d.castSuc (by rw [Multiset.coe_toList]))).castSuc (by rw [Multiset.coe_toList])

private def cutSameCtx {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩) (d₂ : TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩) :
    TFODeriv spec ⟨Γ, Δ⟩ :=
  let dc : TFODeriv spec ⟨Γ + Γ + 0, Δ + Δ + 0⟩ :=
    ((TFODeriv.cut hcut d₁ d₂).castAnt (add_zero _).symm).castSuc (add_zero _).symm
  let dr : TFODeriv spec ⟨Γ + Γ + 0, Δ⟩ :=
    (contrRMultiset Δ (Γ + Γ + 0) 0 dc).castSuc (add_zero _)
  (contrLMultiset Γ 0 Δ dr).castAnt (add_zero _)

private def cutClosed {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨0, {φ}⟩) (d₂ : TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩) :
    TFODeriv spec ⟨Γ, Δ⟩ := by
  have dc := TFODeriv.cut hcut d₁ d₂
  simpa only [zero_add] using dc

private def allL1 {spec : CalcSpec P ar} (hf : spec.freeLogic = false) (x : ℕ)
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (hp : spec.pureQuant = true → IsParamTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
    TFODeriv spec ⟨.all x φ ::ₘ Γ, Δ⟩ :=
  let d₁ : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ (.all x φ ::ₘ Γ), Δ⟩ :=
    castAntAC (.weakL (.all x φ) d)
  .contrL (.all x φ) (.allL hf x t ht hp (φ := φ) d₁)

private def allLF1 {spec : CalcSpec P ar} (hf : spec.freeLogic = true) (x : ℕ)
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (hp : spec.pureQuant = true → IsParamTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨existsTerm t ::ₘ instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
    TFODeriv spec ⟨existsTerm t ::ₘ .all x φ ::ₘ Γ, Δ⟩ :=
  let d₁ : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ (existsTerm t ::ₘ Γ), Δ⟩ := castAntAC d
  .contrL (existsTerm t) (castAntAC (.allLF hf x t ht hp (φ := φ) d₁))

private theorem locallyClosedTerm_tfo_of_subset {x : ℕ} {φ : TFOFormula P ar}
    (hφ : freeBVarsFormula φ ⊆ {x}) :
    LocallyClosedTerm (.tfo x φ) := by
  rw [locallyClosedTerm_def, freeBVarsTerm, Finset.eq_empty_iff_forall_notMem]
  intro z hz; rw [Finset.mem_erase] at hz; exact hz.1 (Finset.mem_singleton.mp (hφ hz.2))

private theorem freshParam_pair_not_mem (φ ψ : TFOFormula P ar) :
    let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
    a ∉ paramsFormula φ ∧ a ∉ paramsFormula ψ := by
  intro a; have ha : a ∉ paramsFormula φ ∪ paramsFormula ψ := freshParam_not_mem _
  simp only [Finset.mem_union, not_or] at ha; exact ha

private theorem paramsFormula_existsTerm (t : TFOTerm P ar) :
    paramsFormula (existsTerm t) = paramsTerm t := by
  change paramsFormula (.eq (.bvar _) t) = paramsTerm t
  simp only [paramsFormula, paramsTerm, Finset.empty_union]

private theorem notMem_paramsMultiset_iff {a : ℕ} {Γ : Multiset (TFOFormula P ar)} :
    a ∉ paramsMultiset Γ ↔ ∀ φ ∈ Γ, a ∉ paramsFormula φ := by
  simp only [mem_paramsMultiset_iff, not_exists, not_and]

private theorem map_classical_deriv {spec₁ spec₂ : CalcSpec P ar}
    (hpure2 : spec₂.pureQuant = true → False) (hfree2 : spec₂.freeLogic = false)
    (href2 : spec₂.hasRef = true) (h2ll2 : spec₂.has2LL = true)
    (hax : ∀ {s}, s ∈ spec₁.extraAxioms → Proves spec₂ s)
    (hcut : spec₁.allowCut = true → ∀ {φ Γ Δ Γ' Δ'},
      Proves spec₂ ⟨Γ, φ ::ₘ Δ⟩ → Proves spec₂ ⟨φ ::ₘ Γ', Δ'⟩ → Proves spec₂ ⟨Γ + Γ', Δ + Δ'⟩)
    (htenR : ∀ {R x a t φ Γ Δ}, spec₁.classicalTennantRel = some R → LocallyClosedTerm t →
      a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t →
      Proves spec₂ ⟨instBVarFormula x (.param a) φ ::ₘ Γ, R (.param a) t ::ₘ Δ⟩ →
      Proves spec₂ ⟨R (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩)
    (htenL1 : ∀ {R x b t φ Γ Δ}, spec₁.classicalTennantRel = some R → LocallyClosedTerm t →
      Proves spec₂ ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩ →
      Proves spec₂ ⟨R (.param b) t ::ₘ Γ, Δ⟩ → Proves spec₂ ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩)
    (htenL2 : ∀ {R x b t φ Γ Δ}, spec₁.classicalTennantRel = some R → LocallyClosedTerm t →
      Proves spec₂ ⟨Γ, R (.param b) t ::ₘ Δ⟩ →
      Proves spec₂ ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩ →
      Proves spec₂ ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩)
    (hno : spec₁.freeLogic = false ∧ spec₁.strictPred = false ∧ spec₁.hasRefPrime = false ∧
      spec₁.hasRefN = false ∧ spec₁.has1LL = false ∧ spec₁.has2LLRestricted = false ∧
      spec₁.hasExt = false ∧ spec₁.hasAV = false ∧ spec₁.hasExtAV = false ∧
      spec₁.hasWitnessParam = false ∧ spec₁.freeTennantRel = none ∧
      spec₁.hasQuineEq = false ∧ spec₁.hasNFAbs = false ∧ spec₁.has3LL = false ∧
      spec₁.hasNFTennant = false ∧ spec₁.has2LLPrime = false ∧ spec₁.has3LLPrime = false ∧
      spec₁.has2LLDoublePrime = false ∧ spec₁.hasTr = false ∧ spec₁.hasE = false ∧
      spec₁.has3LLPrimeRestricted = false)
    {s : Sequent P ar} (d : TFODeriv spec₁ s) : Proves spec₂ s := by
  rcases hno with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => exact hax hs
  | cut hc _ _ ih₁ ih₂ => exact hcut hc ih₁ ih₂
  | weakL φ _ ih => exact ih.elim fun d ↦ ⟨.weakL φ d⟩
  | weakR φ _ ih => exact ih.elim fun d ↦ ⟨.weakR φ d⟩
  | contrL φ _ ih => exact ih.elim fun d ↦ ⟨.contrL φ d⟩
  | contrR φ _ ih => exact ih.elim fun d ↦ ⟨.contrR φ d⟩
  | negL _ ih => exact ih.elim fun d ↦ ⟨.negL d⟩
  | negR _ ih => exact ih.elim fun d ↦ ⟨.negR d⟩
  | andL _ ih => exact ih.elim fun d ↦ ⟨.andL d⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.orL d₁ d₂⟩
  | orR _ ih => exact ih.elim fun d ↦ ⟨.orR d⟩
  | impL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.impL d₁ d₂⟩
  | impR _ ih => exact ih.elim fun d ↦ ⟨.impR d⟩
  | iffL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.iffL d₁ d₂⟩
  | iffR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.iffR d₁ d₂⟩
  | allL _ x t ht _ _ ih =>
    exact ih.elim fun d ↦ ⟨.allL hfree2 x t ht (fun h ↦ False.elim (hpure2 h)) d⟩
  | allR _ x a hf _ ih => exact ih.elim fun d ↦ ⟨.allR hfree2 x a hf d⟩
  | exL _ x a hf _ ih => exact ih.elim fun d ↦ ⟨.exL hfree2 x a hf d⟩
  | exR _ x t ht _ _ ih =>
    exact ih.elim fun d ↦ ⟨.exR hfree2 x t ht (fun h ↦ False.elim (hpure2 h)) d⟩
  | ref _ t ht _ ih => exact ih.elim fun d ↦ ⟨.ref href2 t ht d⟩
  | twoLL _ x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.twoLL h2ll2 x t₁ t₂ ht₁ ht₂ ha d₁ d₂⟩
  | tennantClassR hr _ _ _ ht hf _ _ ih₁ ih₂ => exact htenR hr ht hf ih₁ ih₂
  | tennantClassL1 hr _ _ _ ht _ _ ih₁ ih₂ => exact htenL1 hr ht ih₁ ih₂
  | tennantClassL2 hr _ _ _ ht _ _ ih₁ ih₂ => exact htenL2 hr ht ih₁ ih₂
  | twoLLRestricted h | oneLL h | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h
  | refN h | ext h | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h | nfTennantR _ h
  | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h | threeLLPrime h | twoLLDoublePrime _ h
  | trRule h | eRule h | threeLLPrimeRestricted h _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21] at h
    cases h

/-! ### Binary Relation Templates and T-Theory Sequent Calculi -/

/-- Substitution-equivariance and parameter-locality condition on a binary relation template
`R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar` used in Tennant's T-theory rules. -/
structure IsTennantRel (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : Prop where
  /-- Bound-variable instantiation distributes over both argument positions of `R`. -/
  instBVar : ∀ (x : ℕ) (u s₁ s₂ : TFOTerm P ar),
    instBVarFormula x u (R s₁ s₂) = R (instBVarTerm x u s₁) (instBVarTerm x u s₂)
  /-- Parameter renaming commutes with `R`. -/
  substParam : ∀ (b₁ b₂ : ℕ) (s₁ s₂ : TFOTerm P ar),
    substParamFormula b₁ b₂ (R s₁ s₂) =
      R (substParamTerm b₁ b₂ s₁) (substParamTerm b₁ b₂ s₂)
  /-- Parameters occurring in `R s₁ s₂` come from `s₁` or `s₂`. -/
  params_subset : ∀ (s₁ s₂ : TFOTerm P ar),
    paramsFormula (R s₁ s₂) ⊆ paramsTerm s₁ ∪ paramsTerm s₂

/-- Primitive identity `s₁ = s₂` is a valid Tennant relation template. -/
theorem isTennantRel_eq :
    IsTennantRel (P := P) (ar := ar) (fun s₁ s₂ ↦ .eq s₁ s₂) where
  instBVar _ _ _ _ := rfl
  substParam _ _ _ _ := rfl
  params_subset _ _ := Finset.Subset.rfl

/-- Any predicate symbol `p` yields a substitution-equivariant Tennant relation template
(giving the binary atom `p(s₁, s₂)` when `ar p = 2`). -/
theorem isTennantRel_pred2 (p : P) :
    IsTennantRel (P := P) (ar := ar)
      (fun s₁ s₂ ↦ .pred p (fun i ↦ if i.val = 0 then s₁ else s₂)) where
  instBVar x u s₁ s₂ := by
    simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> rfl
  substParam b₁ b₂ s₁ s₂ := by
    simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> rfl
  params_subset s₁ s₂ := by
    intro z hz; simp only [paramsFormula, mem_finUnion_iff] at hz
    rcases hz with ⟨i, hi⟩; split_ifs at hi
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ hi

private theorem isTennantRel_instBVar_left
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (u t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    instBVarFormula x u (R (.bvar x) t) = R u t := by
  rw [hR.instBVar]; have hx : x ∉ freeBVarsTerm t := by rw [ht]; simp
  simp [instBVarTerm, instBVarTerm_not_mem (hx := hx)]

private theorem isTennantRel_not_mem_params
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    {a : ℕ} {s₁ s₂ : TFOTerm P ar} (ha₁ : a ∉ paramsTerm s₁) (ha₂ : a ∉ paramsTerm s₂) :
    a ∉ paramsFormula (R s₁ s₂) := by
  intro h; have := hR.params_subset s₁ s₂ h; simp only [Finset.mem_union] at this
  exact this.elim ha₁ ha₂

/-- Negative free T-theory sequent calculus `GTNFFOLI R`, extending `GNFI` with Tennant's
rules `(⇒τ)`, `(⇒τE1)`, `(⇒τE2)`, `(⇒τE3)`, `(τ⇒1)`, `(τ⇒2)`, `(τ⇒3)`. -/
@[expose]
def GTNFFOLI (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : CalcSpec P ar :=
  { GNFI with freeTennantRel := some R }

/-- Classical T-theory sequent calculus `GTCFOLI R`, extending `GCI` with Tennant's rules
`(⇒τ)`, `(τ⇒)_1`, `(τ⇒)_2`. -/
def GTCFOLI (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : CalcSpec P ar :=
  { GCI with classicalTennantRel := some R }

/-- Pure classical T-theory sequent calculus `GTCFOLIPure R`, extending `GPCI` with Tennant's
rules `(⇒τ)`, `(τ⇒)_1`, `(τ⇒)_2`. -/
def GTCFOLIPure (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : CalcSpec P ar :=
  { GPCI with classicalTennantRel := some R }

private theorem proves_of_withoutCut_gt_cfoli
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} {s : Sequent P ar}
    (h : CutFreeProves (GTCFOLI R) s) : Proves (GTCFOLI R) s :=
  let ⟨d⟩ := h
  map_classical_deriv (spec₁ := (GTCFOLI R).withoutCut) (spec₂ := GTCFOLI R)
    (fun h ↦ nomatch h) rfl rfl rfl (fun hs ↦ ⟨.extraAx hs⟩)
    (fun hc ↦ nomatch hc)
    (fun hr ht hf ⟨d₁⟩ ⟨d₂⟩ ↦
      (⟨.tennantClassR (spec := GTCFOLI R) hr _ _ _ ht hf d₁ d₂⟩ : Proves (GTCFOLI R) _))
    (fun hr ht ⟨d₁⟩ ⟨d₂⟩ ↦
      (⟨.tennantClassL1 (spec := GTCFOLI R) hr _ _ _ ht d₁ d₂⟩ : Proves (GTCFOLI R) _))
    (fun hr ht ⟨d₁⟩ ⟨d₂⟩ ↦
      (⟨.tennantClassL2 (spec := GTCFOLI R) hr _ _ _ ht d₁ d₂⟩ : Proves (GTCFOLI R) _))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ d

private theorem proves_of_gci_withAxioms {A : Set (Sequent P ar)} {spec₂ : CalcSpec P ar}
    (hcut : spec₂.allowCut = true) (hpure : spec₂.pureQuant = true → False)
    (hfree : spec₂.freeLogic = false) (href : spec₂.hasRef = true)
    (h2ll : spec₂.has2LL = true)
    (hax : ∀ s ∈ A, Proves spec₂ s) {s : Sequent P ar}
    (d : TFODeriv (GCI.withAxioms A) s) : Proves spec₂ s :=
  map_classical_deriv (spec₁ := GCI.withAxioms A) (spec₂ := spec₂)
    hpure hfree href h2ll
    (fun {s'} hs ↦ hs.elim False.elim (hax s'))
    (fun _ {_ _ _ _ _} ⟨d₁⟩ ⟨d₂⟩ ↦ ⟨.cut hcut d₁ d₂⟩)
    (fun hr ↦ nomatch hr) (fun hr ↦ nomatch hr) (fun hr ↦ nomatch hr)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ d

/-- Parameter-renaming closure of `GTNFFOLI R` whenever `R` is substitution-equivariant. -/
theorem paramSubstClosed_gt_nffoli
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R) :
    ParamSubstClosed (GTNFFOLI R) where
  extraAxioms_closed hs := False.elim hs
  isStratified_closed h := False.elim h
  tennantRel_closed hrel b₁ b₂ s t := by
    rcases hrel with h | h; · cases h; exact hR.substParam b₁ b₂ s t
    · nomatch h

/-- Parameter-renaming closure of `GTCFOLI R` whenever `R` is substitution-equivariant. -/
theorem paramSubstClosed_gt_cfoli
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R) :
    ParamSubstClosed (GTCFOLI R) where
  extraAxioms_closed hs := False.elim hs
  isStratified_closed h := False.elim h
  tennantRel_closed hrel b₁ b₂ s t := by
    rcases hrel with h | h; · nomatch h
    · cases h; exact hR.substParam b₁ b₂ s t

/-- Parameter-renaming closure of `GTCFOLIPure R` whenever `R` is substitution-equivariant. -/
theorem paramSubstClosed_gt_cfoli_pure
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R) :
    ParamSubstClosed (GTCFOLIPure R) where
  extraAxioms_closed hs := False.elim hs
  isStratified_closed h := False.elim h
  tennantRel_closed hrel b₁ b₂ s t := by
    rcases hrel with h | h; · nomatch h
    · cases h; exact hR.substParam b₁ b₂ s t

/-! ### Equivalence of `(⇒τE1–3)` and `(τ⇒1–3)` in `GTNFFOLI R` -/

/-- Parameterized predicate selecting derivations in `GTNFFOLI R` that use at most the
elimination rules `(⇒τE1–3)` (when `allowElim = true`) and/or left rules `(τ⇒1–3)`
(when `allowLeft = true`). -/
def IsFreeVariantDeriv (allowElim allowLeft : Bool)
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {s : Sequent P ar} : TFODeriv (GTNFFOLI R) s → Prop
  | .ax _ _ _ | .extraAx _ => True
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d
  | .negL d | .negR d | .andL d | .orR d | .impR d
  | .allLF _ _ _ _ _ d | .allRF _ _ _ _ d | .exLF _ _ _ _ d | .exRF _ _ _ _ _ d
  | .strict _ _ _ _ d | .refN _ _ _ d => IsFreeVariantDeriv allowElim allowLeft d
  | .cut _ d₁ d₂ | .andR d₁ d₂ | .orL d₁ d₂ | .impL d₁ d₂ | .iffL d₁ d₂ | .iffR d₁ d₂
  | .twoLL _ _ _ _ _ _ _ d₁ d₂ =>
      IsFreeVariantDeriv allowElim allowLeft d₁ ∧ IsFreeVariantDeriv allowElim allowLeft d₂
  | .tennantFreeR _ _ _ _ _ _ d₁ d₂ d₃ =>
      IsFreeVariantDeriv allowElim allowLeft d₁ ∧
        IsFreeVariantDeriv allowElim allowLeft d₂ ∧
        IsFreeVariantDeriv allowElim allowLeft d₃
  | .tennantFreeE1 _ _ _ _ _ d₁ d₂ d₃ =>
      allowElim = true ∧ IsFreeVariantDeriv allowElim allowLeft d₁ ∧
        IsFreeVariantDeriv allowElim allowLeft d₂ ∧
        IsFreeVariantDeriv allowElim allowLeft d₃
  | .tennantFreeE2 _ _ _ _ d =>
      allowElim = true ∧ IsFreeVariantDeriv allowElim allowLeft d
  | .tennantFreeE3 _ _ _ _ _ d₁ d₂ =>
      allowElim = true ∧ IsFreeVariantDeriv allowElim allowLeft d₁ ∧
        IsFreeVariantDeriv allowElim allowLeft d₂
  | .tennantFreeL1 _ _ _ _ _ d₁ d₂ d₃ =>
      allowLeft = true ∧ IsFreeVariantDeriv allowElim allowLeft d₁ ∧
        IsFreeVariantDeriv allowElim allowLeft d₂ ∧
        IsFreeVariantDeriv allowElim allowLeft d₃
  | .tennantFreeL2 _ _ _ _ d =>
      allowLeft = true ∧ IsFreeVariantDeriv allowElim allowLeft d
  | .tennantFreeL3 _ _ _ _ _ d₁ d₂ =>
      allowLeft = true ∧ IsFreeVariantDeriv allowElim allowLeft d₁ ∧
        IsFreeVariantDeriv allowElim allowLeft d₂
  | _ => False

/-- Predicate holding when a derivation in `GTNFFOLI R` uses only Tennant's right-elimination
rules `(⇒τE1)`, `(⇒τE2)`, `(⇒τE3)` (without `(τ⇒1)`, `(τ⇒2)`, `(τ⇒3)`). -/
def IsFreeElimDeriv {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {s : Sequent P ar} (d : TFODeriv (GTNFFOLI R) s) : Prop :=
  IsFreeVariantDeriv true false d

/-- Predicate holding when a derivation in `GTNFFOLI R` uses only Tennant's left introduction
rules `(τ⇒1)`, `(τ⇒2)`, `(τ⇒3)` (without `(⇒τE1)`, `(⇒τE2)`, `(⇒τE3)`). -/
def IsFreeLeftDeriv {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {s : Sequent P ar} (d : TFODeriv (GTNFFOLI R) s) : Prop :=
  IsFreeVariantDeriv false true d

private theorem isFreeVariantDeriv_castAnt {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)} {h : Γ₁ = Γ₂}
    {d : TFODeriv (GTNFFOLI R) ⟨Γ₁, Δ⟩} (hd : IsFreeVariantDeriv e l d) :
    IsFreeVariantDeriv e l (d.castAnt h) := by
  subst h; exact hd

private theorem isFreeVariantDeriv_castSuc {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)} {h : Δ₁ = Δ₂}
    {d : TFODeriv (GTNFFOLI R) ⟨Γ, Δ₁⟩} (hd : IsFreeVariantDeriv e l d) :
    IsFreeVariantDeriv e l (d.castSuc h) := by
  subst h; exact hd

private theorem isFreeVariantDeriv_contrL {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNFFOLI R) ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) (hd : IsFreeVariantDeriv e l d) :
    IsFreeVariantDeriv e l (.contrL φ d) := hd

private theorem isFreeVariantDeriv_contrR {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNFFOLI R) ⟨Γ, φ ::ₘ φ ::ₘ Δ⟩) (hd : IsFreeVariantDeriv e l d) :
    IsFreeVariantDeriv e l (.contrR φ d) := hd

private theorem isFreeVariantDeriv_contrLList {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} :
    ∀ (xs : List (TFOFormula P ar)) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv (GTNFFOLI R)
        ⟨(xs : Multiset (TFOFormula P ar)) + (xs : Multiset (TFOFormula P ar)) + Γ, Δ⟩),
      IsFreeVariantDeriv e l d → IsFreeVariantDeriv e l (contrLList xs d)
  | [], _, _, _, hd => by simp only [contrLList]; exact hd
  | φ :: xs, Γ, Δ, d, hd => by
    simp only [contrLList]
    exact isFreeVariantDeriv_castAnt
      (isFreeVariantDeriv_contrLList xs _
        (isFreeVariantDeriv_castAnt
          (isFreeVariantDeriv_contrL _ (isFreeVariantDeriv_castAnt hd))))

private theorem isFreeVariantDeriv_contrRList {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} :
    ∀ (xs : List (TFOFormula P ar)) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv (GTNFFOLI R)
        ⟨Γ, (xs : Multiset (TFOFormula P ar)) + (xs : Multiset (TFOFormula P ar)) + Δ⟩),
      IsFreeVariantDeriv e l d → IsFreeVariantDeriv e l (contrRList xs d)
  | [], _, _, _, hd => by simp only [contrRList]; exact hd
  | φ :: xs, Γ, Δ, d, hd => by
    simp only [contrRList]
    exact isFreeVariantDeriv_castSuc
      (isFreeVariantDeriv_contrRList xs _
        (isFreeVariantDeriv_castSuc
          (isFreeVariantDeriv_contrR _ (isFreeVariantDeriv_castSuc hd))))

private theorem isFreeVariantDeriv_contrLMultiset {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (Ψ Γ Δ : Multiset (TFOFormula P ar))
    {d : TFODeriv (GTNFFOLI R) ⟨Ψ + Ψ + Γ, Δ⟩}
    (hd : IsFreeVariantDeriv e l d) : IsFreeVariantDeriv e l (contrLMultiset Ψ Γ Δ d) :=
  isFreeVariantDeriv_castAnt
    (isFreeVariantDeriv_contrLList Ψ.toList _ (isFreeVariantDeriv_castAnt hd))

private theorem isFreeVariantDeriv_contrRMultiset {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (Ψ Γ Δ : Multiset (TFOFormula P ar))
    {d : TFODeriv (GTNFFOLI R) ⟨Γ, Ψ + Ψ + Δ⟩}
    (hd : IsFreeVariantDeriv e l d) : IsFreeVariantDeriv e l (contrRMultiset Ψ Γ Δ d) :=
  isFreeVariantDeriv_castSuc
    (isFreeVariantDeriv_contrRList Ψ.toList _ (isFreeVariantDeriv_castSuc hd))

private theorem isFreeVariantDeriv_cutSameCtx {e l : Bool}
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, φ ::ₘ Δ⟩}
    {d₂ : TFODeriv (GTNFFOLI R) ⟨φ ::ₘ Γ, Δ⟩}
    (hd₁ : IsFreeVariantDeriv e l d₁) (hd₂ : IsFreeVariantDeriv e l d₂) :
    IsFreeVariantDeriv e l (cutSameCtx rfl d₁ d₂) := by
  unfold cutSameCtx
  have hcut : IsFreeVariantDeriv e l (TFODeriv.cut rfl d₁ d₂) := ⟨hd₁, hd₂⟩
  exact isFreeVariantDeriv_castAnt
    (isFreeVariantDeriv_contrLMultiset _ _ _
      (isFreeVariantDeriv_castSuc
        (isFreeVariantDeriv_contrRMultiset _ _ _
          (isFreeVariantDeriv_castSuc (isFreeVariantDeriv_castAnt hcut)))))

/-- Deriving Tennant's left rule `(τ⇒1)` in `GTNFFOLI R` from `(⇒τE1)`. -/
theorem freeL1_of_freeE1 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
    (d₃ : TFODeriv (GTNFFOLI R) ⟨R (.param b) t ::ₘ Γ, Δ⟩)
    (hd₁ : IsFreeElimDeriv d₁) (hd₂ : IsFreeElimDeriv d₂) (hd₃ : IsFreeElimDeriv d₃) :
    ∃ d : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeElimDeriv d := by
  let eqTerm := TFOFormula.eq t (.tfo x φ)
  let he1 : TFODeriv (GTNFFOLI R) ⟨eqTerm ::ₘ Γ, R (.param b) t ::ₘ Δ⟩ :=
    .tennantFreeE1 rfl x b t ht (.weakL eqTerm d₁) (.weakL eqTerm d₂) (.ax eqTerm Γ Δ)
  let dw3 : TFODeriv (GTNFFOLI R) ⟨R (.param b) t ::ₘ eqTerm ::ₘ Γ, Δ⟩ :=
    castAntAC (.weakL eqTerm d₃)
  have hhe1 : IsFreeVariantDeriv true false he1 := ⟨rfl, hd₁, hd₂, trivial⟩
  have hdw3 : IsFreeVariantDeriv true false dw3 := isFreeVariantDeriv_castAnt hd₃
  exact ⟨cutSameCtx rfl he1 dw3, isFreeVariantDeriv_cutSameCtx hhe1 hdw3⟩

/-- Deriving Tennant's left rule `(τ⇒2)` in `GTNFFOLI R` from `(⇒τE2)`. -/
theorem freeL2_of_freeE2 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNFFOLI R) ⟨existsTerm t ::ₘ Γ, Δ⟩)
    (hd : IsFreeElimDeriv d) :
    ∃ d' : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeElimDeriv d' := by
  let eqTerm := TFOFormula.eq t (.tfo x φ)
  let he2 : TFODeriv (GTNFFOLI R) ⟨eqTerm ::ₘ Γ, existsTerm t ::ₘ Δ⟩ :=
    .tennantFreeE2 rfl x t ht (.ax eqTerm Γ Δ)
  let dw : TFODeriv (GTNFFOLI R) ⟨existsTerm t ::ₘ eqTerm ::ₘ Γ, Δ⟩ :=
    castAntAC (.weakL eqTerm d)
  have hhe2 : IsFreeVariantDeriv true false he2 := ⟨rfl, trivial⟩
  have hdw : IsFreeVariantDeriv true false dw := isFreeVariantDeriv_castAnt hd
  exact ⟨cutSameCtx rfl he2 dw, isFreeVariantDeriv_cutSameCtx hhe2 hdw⟩

/-- Deriving Tennant's left rule `(τ⇒3)` in `GTNFFOLI R` from `(⇒τE3)`. -/
theorem freeL3_of_freeE3 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFFOLI R) ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩)
    (hd₁ : IsFreeElimDeriv d₁) (hd₂ : IsFreeElimDeriv d₂) :
    ∃ d : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeElimDeriv d := by
  let eqTerm := TFOFormula.eq t (.tfo x φ)
  let he3 : TFODeriv (GTNFFOLI R) ⟨eqTerm ::ₘ Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩ :=
    .tennantFreeE3 rfl x b t ht (.weakL eqTerm d₁) (.ax eqTerm Γ Δ)
  let dw2 : TFODeriv (GTNFFOLI R) ⟨instBVarFormula x (.param b) φ ::ₘ eqTerm ::ₘ Γ, Δ⟩ :=
    castAntAC (.weakL eqTerm d₂)
  have hhe3 : IsFreeVariantDeriv true false he3 := ⟨rfl, hd₁, trivial⟩
  have hdw2 : IsFreeVariantDeriv true false dw2 := isFreeVariantDeriv_castAnt hd₂
  exact ⟨cutSameCtx rfl he3 dw2, isFreeVariantDeriv_cutSameCtx hhe3 hdw2⟩

/-- Deriving Tennant's right-elimination rule `(⇒τE1)` in `GTNFFOLI R` from `(τ⇒1)`. -/
theorem freeE1_of_freeL1 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
    (d₃ : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩)
    (hd₁ : IsFreeLeftDeriv d₁) (hd₂ : IsFreeLeftDeriv d₂) (hd₃ : IsFreeLeftDeriv d₃) :
    ∃ d : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩, IsFreeLeftDeriv d := by
  let rbt := R (.param b) t
  let hl1 : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, rbt ::ₘ Δ⟩ :=
    .tennantFreeL1 rfl x b t ht
      (castSucAC (.weakR rbt d₁)) (castSucAC (.weakR rbt d₂)) (.ax rbt Γ Δ)
  let dw3 : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ rbt ::ₘ Δ⟩ :=
    castSucAC (.weakR rbt d₃)
  have hhl1 : IsFreeVariantDeriv false true hl1 :=
    ⟨rfl, isFreeVariantDeriv_castSuc hd₁, isFreeVariantDeriv_castSuc hd₂, trivial⟩
  have hdw3 : IsFreeVariantDeriv false true dw3 := isFreeVariantDeriv_castSuc hd₃
  exact ⟨cutSameCtx rfl dw3 hl1, isFreeVariantDeriv_cutSameCtx hdw3 hhl1⟩

/-- Deriving Tennant's right-elimination rule `(⇒τE2)` in `GTNFFOLI R` from `(τ⇒2)`. -/
theorem freeE2_of_freeL2 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩)
    (hd : IsFreeLeftDeriv d) :
    ∃ d' : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm t ::ₘ Δ⟩, IsFreeLeftDeriv d' := by
  let hl2 : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, existsTerm t ::ₘ Δ⟩ :=
    .tennantFreeL2 rfl x t ht (.ax (existsTerm t) Γ Δ)
  let dw : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ existsTerm t ::ₘ Δ⟩ :=
    castSucAC (.weakR (existsTerm t) d)
  have hhl2 : IsFreeVariantDeriv false true hl2 := ⟨rfl, trivial⟩
  have hdw : IsFreeVariantDeriv false true dw := isFreeVariantDeriv_castSuc hd
  exact ⟨cutSameCtx rfl dw hl2, isFreeVariantDeriv_cutSameCtx hdw hhl2⟩

/-- Deriving Tennant's right-elimination rule `(⇒τE3)` in `GTNFFOLI R` from `(τ⇒3)`. -/
theorem freeE3_of_freeL3 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩)
    (hd₁ : IsFreeLeftDeriv d₁) (hd₂ : IsFreeLeftDeriv d₂) :
    ∃ d : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩,
      IsFreeLeftDeriv d := by
  let ψb := instBVarFormula x (.param b) φ
  let hl3 : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, ψb ::ₘ Δ⟩ :=
    .tennantFreeL3 rfl x b t ht (castSucAC (.weakR ψb d₁)) (.ax ψb Γ Δ)
  let dw2 : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ ψb ::ₘ Δ⟩ :=
    castSucAC (.weakR ψb d₂)
  have hhl3 : IsFreeVariantDeriv false true hl3 :=
    ⟨rfl, isFreeVariantDeriv_castSuc hd₁, trivial⟩
  have hdw2 : IsFreeVariantDeriv false true dw2 := isFreeVariantDeriv_castSuc hd₂
  exact ⟨cutSameCtx rfl dw2 hl3, isFreeVariantDeriv_cutSameCtx hdw2 hhl3⟩

private theorem free_variant_switch {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (e₁ l₁ e₂ l₂ : Bool)
    (he : e₁ = true → ∀ {x b t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
      (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₃ : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩),
      IsFreeVariantDeriv e₂ l₂ d₁ → IsFreeVariantDeriv e₂ l₂ d₂ → IsFreeVariantDeriv e₂ l₂ d₃ →
      ∃ d : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩, IsFreeVariantDeriv e₂ l₂ d)
    (he2 : e₁ = true → ∀ {x t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩), IsFreeVariantDeriv e₂ l₂ d →
      ∃ d' : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm t ::ₘ Δ⟩, IsFreeVariantDeriv e₂ l₂ d')
    (he3 : e₁ = true → ∀ {x b t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩)
      (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩),
      IsFreeVariantDeriv e₂ l₂ d₁ → IsFreeVariantDeriv e₂ l₂ d₂ →
      ∃ d : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩,
        IsFreeVariantDeriv e₂ l₂ d)
    (hl : l₁ = true → ∀ {x b t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
      (d₂ : TFODeriv (GTNFFOLI R) ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₃ : TFODeriv (GTNFFOLI R) ⟨R (.param b) t ::ₘ Γ, Δ⟩),
      IsFreeVariantDeriv e₂ l₂ d₁ → IsFreeVariantDeriv e₂ l₂ d₂ → IsFreeVariantDeriv e₂ l₂ d₃ →
      ∃ d : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeVariantDeriv e₂ l₂ d)
    (hl2 : l₁ = true → ∀ {x t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv (GTNFFOLI R) ⟨existsTerm t ::ₘ Γ, Δ⟩), IsFreeVariantDeriv e₂ l₂ d →
      ∃ d' : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeVariantDeriv e₂ l₂ d')
    (hl3 : l₁ = true → ∀ {x b t}, LocallyClosedTerm t →
      ∀ {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv (GTNFFOLI R) ⟨Γ, R (.param b) t ::ₘ Δ⟩)
      (d₂ : TFODeriv (GTNFFOLI R) ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩),
      IsFreeVariantDeriv e₂ l₂ d₁ → IsFreeVariantDeriv e₂ l₂ d₂ →
      ∃ d : TFODeriv (GTNFFOLI R) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, IsFreeVariantDeriv e₂ l₂ d)
    {s : Sequent P ar} (d : TFODeriv (GTNFFOLI R) s) (hd : IsFreeVariantDeriv e₁ l₁ d) :
    ∃ d' : TFODeriv (GTNFFOLI R) s, IsFreeVariantDeriv e₂ l₂ d' := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ, trivial⟩
  | extraAx hs => exact ⟨.extraAx hs, trivial⟩
  | cut hc _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.cut hc d₁' d₂', h₁', h₂'⟩
  | weakL φ _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.weakL φ d', h'⟩
  | weakR φ _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.weakR φ d', h'⟩
  | contrL φ _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.contrL φ d', h'⟩
  | contrR φ _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.contrR φ d', h'⟩
  | negL _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.negL d', h'⟩
  | negR _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.negR d', h'⟩
  | andL _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.andL d', h'⟩
  | andR _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.andR d₁' d₂', h₁', h₂'⟩
  | orL _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.orL d₁' d₂', h₁', h₂'⟩
  | orR _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.orR d', h'⟩
  | impL _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.impL d₁' d₂', h₁', h₂'⟩
  | impR _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.impR d', h'⟩
  | iffL _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.iffL d₁' d₂', h₁', h₂'⟩
  | iffR _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2; exact ⟨.iffR d₁' d₂', h₁', h₂'⟩
  | allLF hf x t ht hp _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.allLF hf x t ht hp d', h'⟩
  | allRF hf x a hfr _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.allRF hf x a hfr d', h'⟩
  | exLF hf x a hfr _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.exLF hf x a hfr d', h'⟩
  | exRF hf x t ht hp _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.exRF hf x t ht hp d', h'⟩
  | strict hs t ht ha _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.strict hs t ht ha d', h'⟩
  | refN hr t ht _ ih => rcases ih hd with ⟨d', h'⟩; exact ⟨.refN hr t ht d', h'⟩
  | twoLL h2' x t₁ t₂ ht₁ ht₂ ha _ _ ih₁ ih₂ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2
    exact ⟨.twoLL h2' x t₁ t₂ ht₁ ht₂ ha d₁' d₂', h₁', h₂'⟩
  | tennantFreeR hr x a t ht hfr _ _ _ ih₁ ih₂ ih₃ =>
    let ⟨d₁', h₁'⟩ := ih₁ hd.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2.1; let ⟨d₃', h₃'⟩ := ih₃ hd.2.2
    exact ⟨.tennantFreeR hr x a t ht hfr d₁' d₂' d₃', h₁', h₂', h₃'⟩
  | tennantFreeE1 hrel _ _ _ ht _ _ _ ih₁ ih₂ ih₃ =>
    simp only [GTNFFOLI, Option.some.injEq] at hrel; subst hrel
    let ⟨d₁', h₁'⟩ := ih₁ hd.2.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2.2.1; let ⟨d₃', h₃'⟩ := ih₃ hd.2.2.2
    exact he hd.1 ht d₁' d₂' d₃' h₁' h₂' h₃'
  | tennantFreeE2 _ _ _ ht _ ih => let ⟨d', h'⟩ := ih hd.2; exact he2 hd.1 ht d' h'
  | tennantFreeE3 hrel _ _ _ ht _ _ ih₁ ih₂ =>
    simp only [GTNFFOLI, Option.some.injEq] at hrel; subst hrel
    let ⟨d₁', h₁'⟩ := ih₁ hd.2.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2.2; exact he3 hd.1 ht d₁' d₂' h₁' h₂'
  | tennantFreeL1 hrel _ _ _ ht _ _ _ ih₁ ih₂ ih₃ =>
    simp only [GTNFFOLI, Option.some.injEq] at hrel; subst hrel
    let ⟨d₁', h₁'⟩ := ih₁ hd.2.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2.2.1; let ⟨d₃', h₃'⟩ := ih₃ hd.2.2.2
    exact hl hd.1 ht d₁' d₂' d₃' h₁' h₂' h₃'
  | tennantFreeL2 _ _ _ ht _ ih => let ⟨d', h'⟩ := ih hd.2; exact hl2 hd.1 ht d' h'
  | tennantFreeL3 hrel _ _ _ ht _ _ ih₁ ih₂ =>
    simp only [GTNFFOLI, Option.some.injEq] at hrel; subst hrel
    let ⟨d₁', h₁'⟩ := ih₁ hd.2.1; let ⟨d₂', h₂'⟩ := ih₂ hd.2.2; exact hl3 hd.1 ht d₁' d₂' h₁' h₂'
  | _ => exact False.elim hd

/-- Full calculus equivalence between the right-elimination presentation `(⇒τE1–3)` and the
left-rule presentation `(τ⇒1–3)` of `GTNFFOLI R`. -/
theorem freeElim_iff_freeLeft {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (s : Sequent P ar) :
    (∃ d : TFODeriv (GTNFFOLI R) s, IsFreeElimDeriv d) ↔
      (∃ d : TFODeriv (GTNFFOLI R) s, IsFreeLeftDeriv d) := by
  refine ⟨fun ⟨d, hd⟩ ↦ free_variant_switch true false false true
      (fun _ {x b t} ht {φ Γ Δ} d₁ d₂ d₃ h₁ h₂ h₃ ↦ freeE1_of_freeL1 x b t ht d₁ d₂ d₃ h₁ h₂ h₃)
      (fun _ {x t} ht {φ Γ Δ} d' h' ↦ freeE2_of_freeL2 x t ht d' h')
      (fun _ {x b t} ht {φ Γ Δ} d₁ d₂ h₁ h₂ ↦ freeE3_of_freeL3 x b t ht d₁ d₂ h₁ h₂)
      (by simp) (by simp) (by simp) d hd,
    fun ⟨d, hd⟩ ↦ free_variant_switch false true true false
      (by simp) (by simp) (by simp)
      (fun _ {x b t} ht {φ Γ Δ} d₁ d₂ d₃ h₁ h₂ h₃ ↦ freeL1_of_freeE1 x b t ht d₁ d₂ d₃ h₁ h₂ h₃)
      (fun _ {x t} ht {φ Γ Δ} d' h' ↦ freeL2_of_freeE2 x t ht d' h')
      (fun _ {x b t} ht {φ Γ Δ} d₁ d₂ h₁ h₂ ↦ freeL3_of_freeE3 x b t ht d₁ d₂ h₁ h₂) d hd⟩

/-! ### Lambert's Axiom `LA` and Hintikka's Axiom `HA` -/

/-- Lambert's Axiom `LA`: `∀y (y = τx φ(x) ↔ ∀x (φ(x) ↔ x R y))`, choosing a fresh bound
variable `y` outside `freeBVarsFormula φ ∪ {x}`. -/
def lambertAxiomFormula (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar)
    (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  let y := freshParam (freeBVarsFormula φ ∪ {x})
  .all y (.iff (.eq (.bvar y) (.tfo x φ)) (.all x (.iff φ (R (.bvar x) (.bvar y)))))

/-- Hintikka's Axiom `HA`: `t = τx φ(x) ↔ ∀x (φ(x) ↔ x R t)`. -/
def hintikkaAxiomFormula (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar)
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) : TFOFormula P ar :=
  .iff (.eq t (.tfo x φ)) (.all x (.iff φ (R (.bvar x) t)))

private theorem lambert_inst_eq
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) :
    let y := freshParam (freeBVarsFormula φ ∪ {x})
    instBVarFormula y t
      (.iff (.eq (.bvar y) (.tfo x φ)) (.all x (.iff φ (R (.bvar x) (.bvar y))))) =
    hintikkaAxiomFormula R x φ t := by
  intro y; have hy : y ∉ freeBVarsFormula φ ∪ {x} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
  simp only [hintikkaAxiomFormula, instBVarFormula, instBVarTerm, ↓reduceIte, Ne.symm hy.2,
    instBVarFormula_not_mem (hx := hy.1), hR.instBVar]

private theorem lambert_fresh_param
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) :
    let y := freshParam (freeBVarsFormula φ ∪ {x}); let b := freshParam (paramsFormula φ)
    b ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.iff (.eq (.bvar y) (.tfo x φ))
        (.all x (.iff φ (R (.bvar x) (.bvar y))))) := by
  intro y b; have hb : b ∉ paramsFormula φ := freshParam_not_mem _
  simp only [paramsMultiset_zero, Finset.union_empty, Finset.empty_union, paramsFormula,
    paramsTerm, Finset.mem_union, not_or]
  exact ⟨hb, ⟨hb, isTennantRel_not_mem_params hR (by simp [paramsTerm]) (by simp [paramsTerm])⟩⟩

private theorem hintikka_inst_iff
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x a : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    instBVarFormula x (.param a) (.iff φ (R (.bvar x) t)) =
      .iff (instBVarFormula x (.param a) φ) (R (.param a) t) := by
  simp only [instBVarFormula, isTennantRel_instBVar_left hR x (.param a) t ht]

/-- Cut-free derivability of Lambert's Axiom `LA` in `GTNFFOLI R` (for atomic relation `R`
strict in its left argument). -/
theorem gt_nffoli_proves_lambert
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (hR_strict : ∀ a t, IsAtomicWithArg (.param a) (R (.param a) t))
    (x : ℕ) (φ : TFOFormula P ar) :
    CutFreeProves (GTNFFOLI R) ⟨0, {lambertAxiomFormula R x φ}⟩ := by
  unfold lambertAxiomFormula
  set y := freshParam (freeBVarsFormula φ ∪ {x}); let b := freshParam (paramsFormula φ)
  let a := freshParam (paramsFormula φ ∪ {b})
  have ha : a ∉ paramsFormula φ ∪ {b} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha; rcases ha with ⟨haφ, hab⟩
  refine ⟨.allRF rfl y b (lambert_fresh_param hR x φ) ?_⟩
  rw [lambert_inst_eq hR x φ (.param b)]; refine .iffR ?_ ?_
  · have hfresh_a :
        a ∉ paramsMultiset ({.eq (.param b) (.tfo x φ), existsTerm (.param b)} :
            Multiset (TFOFormula P ar)) ∪
          paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
          paramsFormula (.iff φ (R (.bvar x) (.param b))) := by
      simp only [notMem_paramsMultiset_iff, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
        paramsFormula, Finset.mem_union, not_or]
      refine ⟨⟨?_, trivial⟩, haφ, isTennantRel_not_mem_params hR
        (by simp only [paramsTerm, Finset.notMem_empty, not_false_eq_true])
        (by simp only [paramsTerm, Finset.mem_singleton]; exact hab)⟩
      rintro ψ (rfl | rfl)
      · simp [paramsFormula, paramsTerm, hab, haφ]
      · rw [paramsFormula_existsTerm]; exact Finset.notMem_singleton.mpr hab
    refine .allRF rfl x a hfresh_a ?_
    rw [hintikka_inst_iff hR x a φ (.param b) (locallyClosedTerm_param b)]
    exact .iffR
      (castAntAC (.tennantFreeL1 rfl x a (.param b) (locallyClosedTerm_param b) (R := R) (φ := φ)
        (Γ := existsTerm (.param a) ::ₘ
          {instBVarFormula x (.param a) φ, existsTerm (.param b)})
        (Δ := {R (.param a) (.param b)})
        (axFrom (existsTerm (.param a))) (axFrom (instBVarFormula x (.param a) φ))
        (axFrom (R (.param a) (.param b)))))
      (castAntAC (.tennantFreeL3 rfl x a (.param b) (locallyClosedTerm_param b) (R := R) (φ := φ)
        (Γ := existsTerm (.param a) ::ₘ {R (.param a) (.param b), existsTerm (.param b)})
        (Δ := {instBVarFormula x (.param a) φ})
        (axFrom (R (.param a) (.param b))) (axFrom (instBVarFormula x (.param a) φ))))
  · have hfresh_a :
        a ∉ paramsMultiset ({.all x (.iff φ (R (.bvar x) (.param b))), existsTerm (.param b)} :
            Multiset (TFOFormula P ar)) ∪
          paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
          paramsFormula φ ∪ paramsTerm (P := P) (ar := ar) (.param b) := by
      simp only [notMem_paramsMultiset_iff, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
        Finset.mem_union, not_or]
      refine ⟨⟨⟨?_, trivial⟩, haφ⟩, Finset.notMem_singleton.mpr hab⟩
      rintro ψ (rfl | rfl)
      · simp only [paramsFormula, Finset.mem_union, not_or]
        exact ⟨haφ, isTennantRel_not_mem_params hR (s₁ := .bvar x) (s₂ := .param b)
          (Finset.notMem_empty _) (Finset.notMem_singleton.mpr hab)⟩
      · rw [paramsFormula_existsTerm]; exact Finset.notMem_singleton.mpr hab
    refine .tennantFreeR rfl x a (.param b) (locallyClosedTerm_param b) hfresh_a
      (axFrom (existsTerm (.param b))) ?_ ?_
    · refine castAntAC (.allLF rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a)
        (φ := .iff φ (R (.bvar x) (.param b)))
        (Γ := existsTerm (.param b) ::ₘ {instBVarFormula x (.param a) φ}) ?_)
      rw [hintikka_inst_iff hR x a φ (.param b) (locallyClosedTerm_param b)]
      exact .iffL (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) (.param b)))
    · refine .contrL (R (.param a) (.param b))
        (.strict rfl (.param a) (locallyClosedTerm_param a) (hR_strict a (.param b)) ?_)
      refine castAntAC (.allLF rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a)
        (φ := .iff φ (R (.bvar x) (.param b)))
        (Γ := existsTerm (.param b) ::ₘ {R (.param a) (.param b)}) ?_)
      rw [hintikka_inst_iff hR x a φ (.param b) (locallyClosedTerm_param b)]
      exact .iffL (axFrom (R (.param a) (.param b))) (axFrom (instBVarFormula x (.param a) φ))

/-- Forward direction of Hintikka's Axiom in `GTCFOLI R`:
`t = τx φ(x) ⇒ ∀x (φ(x) ↔ x R t)` is cut-free provable. -/
theorem gt_cfoli_proves_hintikka_mp
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    CutFreeProves (GTCFOLI R)
      ⟨{.eq t (.tfo x φ)}, {.all x (.iff φ (R (.bvar x) t))}⟩ := by
  let a := freshParam (paramsFormula φ ∪ paramsTerm t)
  have ha : a ∉ paramsFormula φ ∪ paramsTerm t := freshParam_not_mem _
  simp only [Finset.mem_union, not_or] at ha; rcases ha with ⟨haφ, hat⟩
  have hfresh :
      a ∉ paramsMultiset ({.eq t (.tfo x φ)} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula (.iff φ (R (.bvar x) t)) := by
    simp only [notMem_paramsMultiset_iff, Multiset.mem_singleton, Multiset.notMem_zero,
      IsEmpty.forall_iff, implies_true, paramsFormula, Finset.mem_union, not_or]
    refine ⟨⟨?_, trivial⟩, haφ, isTennantRel_not_mem_params hR (by simp [paramsTerm]) hat⟩
    rintro ψ rfl; simp [paramsFormula, paramsTerm, hat, haφ]
  refine ⟨.allR rfl x a hfresh ?_⟩
  rw [hintikka_inst_iff hR x a φ t ht]
  exact .iffR
    (castAntAC (.tennantClassL1 rfl x a t ht (R := R) (φ := φ)
      (Γ := {instBVarFormula x (.param a) φ}) (Δ := {R (.param a) t})
      (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) t))))
    (castAntAC (.tennantClassL2 rfl x a t ht (R := R) (φ := φ)
      (Γ := {R (.param a) t}) (Δ := {instBVarFormula x (.param a) φ})
      (axFrom (R (.param a) t)) (axFrom (instBVarFormula x (.param a) φ))))

/-- Converse direction of Hintikka's Axiom in `GTCFOLI R`:
`∀x (φ(x) ↔ x R t) ⇒ t = τx φ(x)` is cut-free provable. -/
theorem gt_cfoli_proves_hintikka_mpr
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    CutFreeProves (GTCFOLI R)
      ⟨{.all x (.iff φ (R (.bvar x) t))}, {.eq t (.tfo x φ)}⟩ := by
  let a := freshParam (paramsFormula φ ∪ paramsTerm t)
  have ha : a ∉ paramsFormula φ ∪ paramsTerm t := freshParam_not_mem _
  simp only [Finset.mem_union, not_or] at ha; rcases ha with ⟨haφ, hat⟩
  have hfresh :
      a ∉ paramsMultiset ({.all x (.iff φ (R (.bvar x) t))} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula φ ∪ paramsTerm t := by
    simp only [notMem_paramsMultiset_iff, Multiset.mem_singleton, Multiset.notMem_zero,
      IsEmpty.forall_iff, implies_true, Finset.mem_union, not_or]
    refine ⟨⟨⟨?_, trivial⟩, haφ⟩, hat⟩
    rintro ψ rfl; simp only [paramsFormula, Finset.mem_union, not_or]
    exact ⟨haφ, isTennantRel_not_mem_params hR (by simp [paramsTerm]) hat⟩
  refine ⟨.tennantClassR rfl x a t ht hfresh ?_ ?_⟩
  · refine castAntAC (allL1 (spec := (GTCFOLI R).withoutCut) rfl x (.param a)
      (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a)
      (φ := .iff φ (R (.bvar x) t)) (Γ := {instBVarFormula x (.param a) φ}) ?_)
    rw [hintikka_inst_iff hR x a φ t ht]
    exact .iffL (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) t))
  · refine castAntAC (allL1 (spec := (GTCFOLI R).withoutCut) rfl x (.param a)
      (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a)
      (φ := .iff φ (R (.bvar x) t)) (Γ := {R (.param a) t}) ?_)
    rw [hintikka_inst_iff hR x a φ t ht]
    exact .iffL (axFrom (R (.param a) t)) (axFrom (instBVarFormula x (.param a) φ))

/-- Cut-free derivability of Hintikka's Axiom `HA` in `GTCFOLI R`. -/
theorem gt_cfoli_proves_hintikka
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    CutFreeProves (GTCFOLI R) ⟨0, {hintikkaAxiomFormula R x φ t}⟩ := by
  rcases gt_cfoli_proves_hintikka_mp hR x φ t ht with ⟨dmp⟩
  rcases gt_cfoli_proves_hintikka_mpr hR x φ t ht with ⟨dmpr⟩; exact ⟨.iffR dmp dmpr⟩

/-- Cut-free derivability of Lambert's Axiom `LA` in `GTCFOLI R`. -/
theorem gt_cfoli_proves_lambert
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) (φ : TFOFormula P ar) :
    CutFreeProves (GTCFOLI R) ⟨0, {lambertAxiomFormula R x φ}⟩ := by
  unfold lambertAxiomFormula
  set y := freshParam (freeBVarsFormula φ ∪ {x})
  let b := freshParam (paramsFormula φ)
  rcases gt_cfoli_proves_hintikka hR x φ (.param b) (locallyClosedTerm_param b) with ⟨dha⟩
  refine ⟨.allR rfl y b (lambert_fresh_param hR x φ) ?_⟩
  rw [lambert_inst_eq hR x φ (.param b)]; exact dha

/-- Set of axiomatic sequents `⇒ HA` for all locally closed terms `t`. -/
def hintikkaAxioms (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : Set (Sequent P ar) :=
  { s | ∃ (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar),
      LocallyClosedTerm t ∧ s = ⟨0, {hintikkaAxiomFormula R x φ t}⟩ }

/-- Set of axiomatic sequents `⇒ LA` for all formulas `φ`. -/
def lambertAxioms (R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) : Set (Sequent P ar) :=
  { s | ∃ (x : ℕ) (φ : TFOFormula P ar), s = ⟨0, {lambertAxiomFormula R x φ}⟩ }

private theorem gci_ha_split
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) (φ : TFOFormula P ar) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    Proves (GCI.withAxioms (hintikkaAxioms R))
        ⟨{.eq t (.tfo x φ)}, {.all x (.iff φ (R (.bvar x) t))}⟩ ∧
      Proves (GCI.withAxioms (hintikkaAxioms R))
        ⟨{.all x (.iff φ (R (.bvar x) t))}, {.eq t (.tfo x φ)}⟩ := by
  let lhs := TFOFormula.eq t (.tfo x φ); let rhs := TFOFormula.all x (.iff φ (R (.bvar x) t))
  have hax : TFODeriv (GCI.withAxioms (hintikkaAxioms R)) ⟨0, {.iff lhs rhs}⟩ :=
    .extraAx (Or.inr ⟨x, φ, t, ht, rfl⟩)
  have d₁ : TFODeriv (GCI.withAxioms (hintikkaAxioms R)) ⟨.iff lhs rhs ::ₘ {lhs}, {rhs}⟩ :=
    .iffL (axFrom lhs) (axFrom rhs)
  have d₂ : TFODeriv (GCI.withAxioms (hintikkaAxioms R)) ⟨.iff lhs rhs ::ₘ {rhs}, {lhs}⟩ :=
    .iffL (axFrom rhs) (axFrom lhs)
  exact ⟨⟨cutClosed rfl hax d₁⟩, ⟨cutClosed rfl hax d₂⟩⟩

/-- Derivability of Tennant's right rule `(⇒τ)` in `GCI + HA`. -/
theorem gci_ha_tennantClassR
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
    (d₁ : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨instBVarFormula x (.param a) φ ::ₘ Γ, R (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨R (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    Proves (GCI.withAxioms (hintikkaAxioms R)) ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩ := by
  simp only [Finset.mem_union, not_or] at hfresh; rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, haφ⟩, hat⟩
  have hfresh' :
      a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula (.iff φ (R (.bvar x) t)) := by
    simp only [Finset.mem_union, not_or, paramsFormula]
    exact ⟨⟨haΓ, haΔ⟩, ⟨haφ, isTennantRel_not_mem_params hR (by simp [paramsTerm]) hat⟩⟩
  have dall : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨Γ, .all x (.iff φ (R (.bvar x) t)) ::ₘ Δ⟩ := by
    refine .allR rfl x a hfresh' ?_
    rw [hintikka_inst_iff hR x a φ t ht]; exact .iffR d₁ d₂
  rcases (gci_ha_split x φ t ht).2 with ⟨dmpr⟩
  have dc := TFODeriv.cut (spec := GCI.withAxioms (hintikkaAxioms R)) rfl dall dmpr
  exact ⟨(dc.castAnt (add_zero Γ)).castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)⟩

/-- Derivability of Tennant's first left rule `(τ⇒)_1` in `GCI + HA`. -/
theorem gci_ha_tennantClassL1
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GCI.withAxioms (hintikkaAxioms R)) ⟨R (.param b) t ::ₘ Γ, Δ⟩) :
    Proves (GCI.withAxioms (hintikkaAxioms R)) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩ := by
  have dall : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨.all x (.iff φ (R (.bvar x) t)) ::ₘ Γ, Δ⟩ := by
    refine .allL rfl x (.param b) (locallyClosedTerm_param b) (fun _ ↦ isParamTerm_param b) ?_
    rw [hintikka_inst_iff hR x b φ t ht]
    exact .iffL (castSucAC (.weakR (R (.param b) t) d₁))
      (.weakL (instBVarFormula x (.param b) φ) d₂)
  rcases (gci_ha_split x φ t ht).1 with ⟨dmp⟩
  have dc := TFODeriv.cut (spec := GCI.withAxioms (hintikkaAxioms R)) rfl dmp dall
  exact ⟨(dc.castAnt (Multiset.singleton_add _ _)).castSuc (zero_add Δ)⟩

/-- Derivability of Tennant's second left rule `(τ⇒)_2` in `GCI + HA`. -/
theorem gci_ha_tennantClassL2
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GCI.withAxioms (hintikkaAxioms R)) ⟨Γ, R (.param b) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩) :
    Proves (GCI.withAxioms (hintikkaAxioms R)) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩ := by
  have dall : TFODeriv (GCI.withAxioms (hintikkaAxioms R))
      ⟨.all x (.iff φ (R (.bvar x) t)) ::ₘ Γ, Δ⟩ := by
    refine .allL rfl x (.param b) (locallyClosedTerm_param b) (fun _ ↦ isParamTerm_param b) ?_
    rw [hintikka_inst_iff hR x b φ t ht]
    exact .iffL (.weakR (instBVarFormula x (.param b) φ) d₁)
      (castAntAC (.weakL (R (.param b) t) d₂))
  rcases (gci_ha_split x φ t ht).1 with ⟨dmp⟩
  have dc := TFODeriv.cut (spec := GCI.withAxioms (hintikkaAxioms R)) rfl dmp dall
  exact ⟨(dc.castAnt (Multiset.singleton_add _ _)).castSuc (zero_add Δ)⟩

/-- Equivalence of `GTCFOLI R` with `GCI` extended by Hintikka's Axiom `HA`. -/
theorem gt_cfoli_iff_gci_hintikka
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (s : Sequent P ar) :
    Proves (GTCFOLI R) s ↔ Proves (GCI.withAxioms (hintikkaAxioms R)) s := by
  constructor
  · rintro ⟨d⟩
    exact map_classical_deriv (spec₁ := GTCFOLI R) (spec₂ := GCI.withAxioms (hintikkaAxioms R))
      (fun h ↦ by cases h) rfl rfl rfl
      (fun hs ↦ Nonempty.intro (.extraAx (Set.mem_union_left _ hs)))
      (fun _ {_ _ _ _ _} ⟨d₁⟩ ⟨d₂⟩ ↦ Nonempty.intro (.cut rfl d₁ d₂))
      (fun hrel ht hf ⟨d₁⟩ ⟨d₂⟩ ↦ by cases hrel; exact gci_ha_tennantClassR hR _ _ _ ht hf d₁ d₂)
      (fun hrel ht ⟨d₁⟩ ⟨d₂⟩ ↦ by cases hrel; exact gci_ha_tennantClassL1 hR _ _ _ ht d₁ d₂)
      (fun hrel ht ⟨d₁⟩ ⟨d₂⟩ ↦ by cases hrel; exact gci_ha_tennantClassL2 hR _ _ _ ht d₁ d₂)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩ d
  · rintro ⟨d⟩
    refine proves_of_gci_withAxioms (spec₂ := GTCFOLI R)
      rfl (fun h ↦ by cases h) rfl rfl rfl ?_ d
    rintro _ ⟨x, φ, t, ht, rfl⟩
    exact proves_of_withoutCut_gt_cfoli (gt_cfoli_proves_hintikka hR x φ t ht)

/-- Equivalence of `GTCFOLI R` with `GCI` extended by Lambert's Axiom `LA`. -/
theorem gt_cfoli_iff_gci_lambert
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (s : Sequent P ar) :
    Proves (GTCFOLI R) s ↔ Proves (GCI.withAxioms (lambertAxioms R)) s := by
  rw [gt_cfoli_iff_gci_hintikka hR]
  constructor
  · rintro ⟨d⟩
    refine proves_of_gci_withAxioms (spec₂ := GCI.withAxioms (lambertAxioms R))
      rfl (fun h ↦ nomatch h) rfl rfl rfl ?_ d
    rintro _ ⟨x, φ, t, ht, rfl⟩
    have hla : TFODeriv (GCI.withAxioms (lambertAxioms R)) ⟨0, {lambertAxiomFormula R x φ}⟩ :=
      .extraAx (Or.inr ⟨x, φ, rfl⟩)
    unfold lambertAxiomFormula at hla
    set y := freshParam (freeBVarsFormula φ ∪ {x})
    have dinst : TFODeriv (GCI.withAxioms (lambertAxioms R))
        ⟨instBVarFormula y t (.iff (.eq (.bvar y) (.tfo x φ))
          (.all x (.iff φ (R (.bvar x) (.bvar y))))) ::ₘ 0,
          {hintikkaAxiomFormula R x φ t}⟩ := by
      rw [lambert_inst_eq hR x φ t]; exact .ax (hintikkaAxiomFormula R x φ t) 0 0
    exact ⟨cutClosed rfl hla (.allL rfl y t ht (fun h ↦ by cases h) dinst)⟩
  · rintro ⟨d⟩
    refine proves_of_gci_withAxioms (spec₂ := GCI.withAxioms (hintikkaAxioms R))
      rfl (fun h ↦ nomatch h) rfl rfl rfl ?_ d
    rintro _ ⟨x, φ, rfl⟩
    unfold lambertAxiomFormula
    set y := freshParam (freeBVarsFormula φ ∪ {x}); let b := freshParam (paramsFormula φ)
    refine ⟨.allR rfl y b (lambert_fresh_param hR x φ) ?_⟩
    rw [lambert_inst_eq hR x φ (.param b)]
    exact .extraAx (Or.inr ⟨x, φ, .param b, locallyClosedTerm_param b, rfl⟩)

/-! ### Derivability of `EXT`, `AV`, and the Converse of `EXT` -/

/-- Cut-free derivability of `EXT` (`∀x (φ(x) ↔ ψ(x)) ⇒ τx φ(x) = τx ψ(x)`) in `GTCFOLI R`. -/
theorem gt_cfoli_proves_ext
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) {φ ψ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {x}) :
    CutFreeProves (GTCFOLI R)
      ⟨{.all x (.iff φ ψ)}, {.eq (.tfo x φ) (.tfo x ψ)}⟩ := by
  have htφ : LocallyClosedTerm (.tfo x φ) := locallyClosedTerm_tfo_of_subset hφ
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  rcases freshParam_pair_not_mem φ ψ with ⟨haφ, haψ⟩
  have hfresh :
      a ∉ paramsMultiset ({.all x (.iff φ ψ)} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula ψ ∪ paramsTerm (.tfo x φ) := by
    simp only [notMem_paramsMultiset_iff, Multiset.mem_singleton, Multiset.notMem_zero,
      IsEmpty.forall_iff, implies_true, Finset.mem_union, not_or, paramsTerm]
    refine ⟨⟨⟨?_, trivial⟩, haψ⟩, haφ⟩
    rintro χ rfl h
    exact freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
      (by simpa only [paramsFormula] using h)
  refine ⟨.tennantClassR rfl x a (.tfo x φ) htφ hfresh ?_ ?_⟩
  · refine castAntAC (allL1 (spec := (GTCFOLI R).withoutCut) rfl x (.param a)
      (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a) (φ := φ.iff ψ)
      (Γ := {instBVarFormula x (.param a) ψ}) ?_)
    simp only [instBVarFormula]
    have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ instBVarFormula x (.param a) φ ::ₘ
          instBVarFormula x (.param a) ψ ::ₘ {instBVarFormula x (.param a) ψ},
          {R (.param a) (.tfo x φ)}⟩ :=
      .tennantClassL1 rfl x a (.tfo x φ) htφ (R := R) (φ := φ)
        (Γ := instBVarFormula x (.param a) φ ::ₘ
          instBVarFormula x (.param a) ψ ::ₘ {instBVarFormula x (.param a) ψ})
        (Δ := {R (.param a) (.tfo x φ)})
        (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) (.tfo x φ)))
    exact .iffL (Γ := {instBVarFormula x (.param a) ψ}) (Δ := {R (.param a) (.tfo x φ)})
      (axFrom (instBVarFormula x (.param a) ψ) (hΓ := by simp) (hΔ := by simp))
      (.ref rfl (.tfo x φ) htφ dref)
  · refine castAntAC
      (allL1 (spec := (GTCFOLI R).withoutCut) rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a)
        (φ := φ.iff ψ) (Γ := {R (.param a) (.tfo x φ)}) ?_)
    simp only [instBVarFormula]
    have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ R (.param a) (.tfo x φ) ::ₘ 0,
          instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
            {instBVarFormula x (.param a) ψ}⟩ :=
      .tennantClassL2 rfl x a (.tfo x φ) htφ (R := R) (φ := φ)
        (Γ := R (.param a) (.tfo x φ) ::ₘ 0)
        (Δ := instBVarFormula x (.param a) φ ::ₘ
          instBVarFormula x (.param a) ψ ::ₘ {instBVarFormula x (.param a) ψ})
        (axFrom (R (.param a) (.tfo x φ))) (axFrom (instBVarFormula x (.param a) φ))
    exact .iffL (Γ := {R (.param a) (.tfo x φ)}) (Δ := {instBVarFormula x (.param a) ψ})
      (.ref rfl (.tfo x φ) htφ dref)
      (axFrom (instBVarFormula x (.param a) ψ) (hΓ := by simp) (hΔ := by simp))

/-- Cut-free derivability of `AV` (`⇒ τx φ₁(x) = τy φ₂(y)`) in `GTCFOLI R` for alphabetic
variants `τx φ₁(x)` and `τy φ₂(y)`. -/
theorem gt_cfoli_proves_av
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (hφ₁ : freeBVarsFormula φ₁ ⊆ {x}) (halpha : IsAlphaVariant x φ₁ y φ₂) :
    CutFreeProves (GTCFOLI R) ⟨0, {.eq (.tfo x φ₁) (.tfo y φ₂)}⟩ := by
  have ht₁ : LocallyClosedTerm (.tfo x φ₁) := locallyClosedTerm_tfo_of_subset hφ₁
  let a := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂)
  rcases freshParam_pair_not_mem φ₁ φ₂ with ⟨ha₁, ha₂⟩
  have hfresh :
      a ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula φ₂ ∪ paramsTerm (.tfo x φ₁) := by
    simp only [paramsMultiset_zero, Finset.union_idempotent, Finset.empty_union, Finset.mem_union,
      not_or, paramsTerm]
    exact ⟨ha₂, ha₁⟩
  refine ⟨.tennantClassR rfl y a (.tfo x φ₁) ht₁ hfresh ?_ ?_⟩
  · rw [← halpha a ha₁ ha₂]
    have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ₁) (.tfo x φ₁) ::ₘ instBVarFormula x (.param a) φ₁ ::ₘ 0,
          R (.param a) (.tfo x φ₁) ::ₘ 0⟩ :=
      .tennantClassL1 rfl x a (.tfo x φ₁) ht₁ (R := R) (φ := φ₁)
        (axFrom (instBVarFormula x (.param a) φ₁)) (axFrom (R (.param a) (.tfo x φ₁)))
    exact .ref rfl (.tfo x φ₁) ht₁ dref
  · rw [← halpha a ha₁ ha₂]
    have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ₁) (.tfo x φ₁) ::ₘ R (.param a) (.tfo x φ₁) ::ₘ 0,
          instBVarFormula x (.param a) φ₁ ::ₘ 0⟩ :=
      .tennantClassL2 rfl x a (.tfo x φ₁) ht₁ (R := R) (φ := φ₁)
        (axFrom (R (.param a) (.tfo x φ₁))) (axFrom (instBVarFormula x (.param a) φ₁))
    exact .ref rfl (.tfo x φ₁) ht₁ dref

/-- Cut-free derivability of `EXT` in `GTNFFOLI R` (conditional on `E(τx φ(x))`, for atomic
relation `R` strict in its left argument). -/
theorem gt_nffoli_proves_ext
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (hR_strict : ∀ a t, IsAtomicWithArg (.param a) (R (.param a) t))
    (x : ℕ) {φ ψ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {x}) :
    CutFreeProves (GTNFFOLI R)
      ⟨{existsTerm (.tfo x φ), .all x (.iff φ ψ)}, {.eq (.tfo x φ) (.tfo x ψ)}⟩ := by
  have htφ : LocallyClosedTerm (.tfo x φ) := locallyClosedTerm_tfo_of_subset hφ
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  rcases freshParam_pair_not_mem φ ψ with ⟨haφ, haψ⟩
  have hfresh :
      a ∉ paramsMultiset ({existsTerm (.tfo x φ), .all x (.iff φ ψ)} :
          Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula ψ ∪ paramsTerm (.tfo x φ) := by
    simp only [notMem_paramsMultiset_iff, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
      Finset.mem_union, not_or, paramsTerm]
    refine ⟨⟨⟨?_, trivial⟩, haψ⟩, haφ⟩
    rintro χ (rfl | rfl) h
    · rw [paramsFormula_existsTerm] at h; exact haφ h
    · exact freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
        (by simpa only [paramsFormula] using h)
  refine ⟨.tennantFreeR rfl x a (.tfo x φ) htφ hfresh (axFrom (existsTerm (.tfo x φ))) ?_ ?_⟩
  · refine castAntAC
      (allLF1 (spec := (GTNFFOLI R).withoutCut) rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a) (φ := φ.iff ψ)
        (Γ := instBVarFormula x (.param a) ψ ::ₘ {existsTerm (.tfo x φ)}) ?_)
    simp only [instBVarFormula]
    refine castAntAC (.iffL
      (φ := instBVarFormula x (.param a) φ) (ψ := instBVarFormula x (.param a) ψ)
      (Γ := existsTerm (.param a) ::ₘ
        instBVarFormula x (.param a) ψ ::ₘ {existsTerm (.tfo x φ)})
      (Δ := {R (.param a) (.tfo x φ)}) ?_ ?_)
    · exact axFrom (instBVarFormula x (.param a) ψ) (hΓ := by simp) (hΔ := by simp)
    · have dref : TFODeriv (GTNFFOLI R).withoutCut
          ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ instBVarFormula x (.param a) φ ::ₘ
            instBVarFormula x (.param a) ψ ::ₘ existsTerm (.param a) ::ₘ
            instBVarFormula x (.param a) ψ ::ₘ {existsTerm (.tfo x φ)},
            {R (.param a) (.tfo x φ)}⟩ :=
        .tennantFreeL1 rfl x a (.tfo x φ) htφ (R := R) (φ := φ)
          (Γ := instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
            existsTerm (.param a) ::ₘ instBVarFormula x (.param a) ψ ::ₘ
            {existsTerm (.tfo x φ)})
          (Δ := {R (.param a) (.tfo x φ)}) (axFrom (existsTerm (.param a)))
          (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) (.tfo x φ)))
      exact castAntAC (.contrL (existsTerm (.tfo x φ))
        (Γ := instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
          existsTerm (.param a) ::ₘ {instBVarFormula x (.param a) ψ})
        (Δ := {R (.param a) (.tfo x φ)}) (castAntAC (.refN rfl (.tfo x φ) htφ dref)))
  · refine .contrL (R (.param a) (.tfo x φ))
      (.strict rfl (.param a) (locallyClosedTerm_param a) (hR_strict a (.tfo x φ)) ?_)
    exact castAntAC
      (allLF1 (spec := (GTNFFOLI R).withoutCut) rfl x (.param a)
        (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a) (φ := φ.iff ψ)
        (Γ := R (.param a) (.tfo x φ) ::ₘ {existsTerm (.tfo x φ)}) (by
          simp only [instBVarFormula]
          refine castAntAC (.iffL
            (φ := instBVarFormula x (.param a) φ) (ψ := instBVarFormula x (.param a) ψ)
            (Γ := existsTerm (.param a) ::ₘ
              R (.param a) (.tfo x φ) ::ₘ {existsTerm (.tfo x φ)})
            (Δ := {instBVarFormula x (.param a) ψ}) ?_ ?_)
          · have dref : TFODeriv (GTNFFOLI R).withoutCut
                ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ existsTerm (.param a) ::ₘ
                  R (.param a) (.tfo x φ) ::ₘ {existsTerm (.tfo x φ)},
                  instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
                    {instBVarFormula x (.param a) ψ}⟩ :=
              .tennantFreeL3 rfl x a (.tfo x φ) htφ (R := R) (φ := φ)
                (Γ := existsTerm (.param a) ::ₘ
                  R (.param a) (.tfo x φ) ::ₘ {existsTerm (.tfo x φ)})
                (Δ := instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
                  {instBVarFormula x (.param a) ψ})
                (axFrom (R (.param a) (.tfo x φ))) (axFrom (instBVarFormula x (.param a) φ))
            have drefN : TFODeriv (GTNFFOLI R).withoutCut
                ⟨existsTerm (.tfo x φ) ::ₘ existsTerm (.param a) ::ₘ
                  R (.param a) (.tfo x φ) ::ₘ {existsTerm (.tfo x φ)},
                  instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
                    {instBVarFormula x (.param a) ψ}⟩ :=
              .refN rfl (.tfo x φ) htφ dref
            exact castAntAC (.contrL (existsTerm (.tfo x φ))
              (Γ := existsTerm (.param a) ::ₘ {R (.param a) (.tfo x φ)})
              (Δ := instBVarFormula x (.param a) φ ::ₘ instBVarFormula x (.param a) ψ ::ₘ
                {instBVarFormula x (.param a) ψ})
              (castAntAC drefN))
          · exact axFrom (instBVarFormula x (.param a) ψ) (hΓ := by simp) (hΔ := by simp)))

/-- Cut-free derivability of `AV` in `GTNFFOLI R` (conditional on `E(τx φ₁(x))`). -/
theorem gt_nffoli_proves_av
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (hφ₁ : freeBVarsFormula φ₁ ⊆ {x}) (halpha : IsAlphaVariant x φ₁ y φ₂) :
    CutFreeProves (GTNFFOLI R)
      ⟨{existsTerm (.tfo x φ₁)}, {.eq (.tfo x φ₁) (.tfo y φ₂)}⟩ := by
  have ht₁ : LocallyClosedTerm (.tfo x φ₁) := locallyClosedTerm_tfo_of_subset hφ₁
  let a := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂)
  rcases freshParam_pair_not_mem φ₁ φ₂ with ⟨ha₁, ha₂⟩
  have hfresh :
      a ∉ paramsMultiset ({existsTerm (.tfo x φ₁)} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula φ₂ ∪ paramsTerm (.tfo x φ₁) := by
    simp only [notMem_paramsMultiset_iff, Multiset.mem_singleton, Multiset.notMem_zero,
      IsEmpty.forall_iff, implies_true, Finset.mem_union, not_or, paramsTerm]
    refine ⟨⟨⟨?_, trivial⟩, ha₂⟩, ha₁⟩
    rintro χ rfl h; rw [paramsFormula_existsTerm] at h; exact ha₁ h
  refine ⟨.tennantFreeR rfl y a (.tfo x φ₁) ht₁ hfresh (axFrom (existsTerm (.tfo x φ₁))) ?_ ?_⟩
  · rw [← halpha a ha₁ ha₂]
    have dref : TFODeriv (GTNFFOLI R).withoutCut
        ⟨.eq (.tfo x φ₁) (.tfo x φ₁) ::ₘ existsTerm (.param a) ::ₘ
          instBVarFormula x (.param a) φ₁ ::ₘ {existsTerm (.tfo x φ₁)},
          R (.param a) (.tfo x φ₁) ::ₘ 0⟩ :=
      .tennantFreeL1 rfl x a (.tfo x φ₁) ht₁ (φ := φ₁) (axFrom (existsTerm (.param a)))
        (axFrom (instBVarFormula x (.param a) φ₁)) (axFrom (R (.param a) (.tfo x φ₁)))
    exact castAntAC (.contrL (existsTerm (.tfo x φ₁))
      (Γ := existsTerm (.param a) ::ₘ {instBVarFormula x (.param a) φ₁})
      (castAntAC (.refN rfl (.tfo x φ₁) ht₁ dref)))
  · rw [← halpha a ha₁ ha₂]
    have dref : TFODeriv (GTNFFOLI R).withoutCut
        ⟨.eq (.tfo x φ₁) (.tfo x φ₁) ::ₘ R (.param a) (.tfo x φ₁) ::ₘ
          {existsTerm (.tfo x φ₁)}, instBVarFormula x (.param a) φ₁ ::ₘ 0⟩ :=
      .tennantFreeL3 rfl x a (.tfo x φ₁) ht₁ (φ := φ₁)
        (axFrom (R (.param a) (.tfo x φ₁))) (axFrom (instBVarFormula x (.param a) φ₁))
    exact castAntAC (.contrL (existsTerm (.tfo x φ₁)) (Γ := {R (.param a) (.tfo x φ₁)})
      (castAntAC (.refN rfl (.tfo x φ₁) ht₁ dref)))

/-- Cut-free derivability of the converse of `EXT`
(`τx φ(x) = τx ψ(x) ⇒ ∀x (φ(x) ↔ ψ(x))`) in `GTCFOLI R`. -/
theorem gt_cfoli_proves_ext_converse
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) {φ ψ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {x}) :
    CutFreeProves (GTCFOLI R)
      ⟨{.eq (.tfo x φ) (.tfo x ψ)}, {.all x (.iff φ ψ)}⟩ := by
  have htφ : LocallyClosedTerm (.tfo x φ) := locallyClosedTerm_tfo_of_subset hφ
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  rcases freshParam_pair_not_mem φ ψ with ⟨haφ, haψ⟩
  have hfresh :
      a ∉ paramsMultiset ({.eq (.tfo x φ) (.tfo x ψ)} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula (.iff φ ψ) := by
    simp only [notMem_paramsMultiset_iff, Multiset.mem_singleton, Multiset.notMem_zero,
      IsEmpty.forall_iff, implies_true, Finset.mem_union, not_or, paramsFormula]
    refine ⟨⟨?_, trivial⟩, haφ, haψ⟩
    rintro χ rfl h
    exact freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
      (by simpa only [paramsFormula, paramsTerm] using h)
  refine ⟨.allR rfl x a hfresh ?_⟩
  simp only [instBVarFormula]; refine .iffR ?_ ?_
  · have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ {instBVarFormula x (.param a) φ},
          R (.param a) (.tfo x φ) ::ₘ instBVarFormula x (.param a) ψ ::ₘ 0⟩ :=
      .tennantClassL1 rfl x a (.tfo x φ) htφ (φ := φ)
        (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) (.tfo x φ)))
    exact castAntAC (.tennantClassL2 rfl x a (.tfo x φ) htφ (φ := ψ)
      (.ref rfl (.tfo x φ) htφ dref) (axFrom (instBVarFormula x (.param a) ψ)))
  · have dref : TFODeriv (GTCFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ R (.param a) (.tfo x φ) ::ₘ
          {instBVarFormula x (.param a) ψ}, instBVarFormula x (.param a) φ ::ₘ 0⟩ :=
      .tennantClassL2 rfl x a (.tfo x φ) htφ (φ := φ)
        (axFrom (R (.param a) (.tfo x φ))) (axFrom (instBVarFormula x (.param a) φ))
    exact castAntAC (.tennantClassL1 rfl x a (.tfo x φ) htφ (φ := ψ)
      (axFrom (instBVarFormula x (.param a) ψ)) (.ref rfl (.tfo x φ) htφ dref))

/-- Cut-free derivability of the converse of `EXT`
(`τx φ(x) = τx ψ(x) ⇒ ∀x (φ(x) ↔ ψ(x))`) in `GTNFFOLI R`. -/
theorem gt_nffoli_proves_ext_converse
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
    (x : ℕ) {φ ψ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {x}) :
    CutFreeProves (GTNFFOLI R)
      ⟨{.eq (.tfo x φ) (.tfo x ψ)}, {.all x (.iff φ ψ)}⟩ := by
  have htφ : LocallyClosedTerm (.tfo x φ) := locallyClosedTerm_tfo_of_subset hφ
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  rcases freshParam_pair_not_mem φ ψ with ⟨haφ, haψ⟩
  have hfresh :
      a ∉ paramsMultiset ({existsTerm (.tfo x φ), .eq (.tfo x φ) (.tfo x ψ)} :
          Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula (.iff φ ψ) := by
    simp only [notMem_paramsMultiset_iff, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
      Finset.mem_union, not_or, paramsFormula]
    refine ⟨⟨?_, trivial⟩, haφ, haψ⟩
    rintro χ (rfl | rfl) h
    · rw [paramsFormula_existsTerm] at h; exact haφ h
    · exact freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
        (by simpa only [paramsFormula, paramsTerm] using h)
  refine ⟨.contrL (.eq (.tfo x φ) (.tfo x ψ))
    (.tennantFreeL2 rfl x (.tfo x φ) htφ (.allRF rfl x a hfresh ?_))⟩
  simp only [instBVarFormula]; refine .iffR ?_ ?_
  · have dref : TFODeriv (GTNFFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ existsTerm (.param a) ::ₘ
          instBVarFormula x (.param a) φ ::ₘ {existsTerm (.tfo x φ)},
          R (.param a) (.tfo x φ) ::ₘ instBVarFormula x (.param a) ψ ::ₘ 0⟩ :=
      .tennantFreeL1 rfl x a (.tfo x φ) htφ (φ := φ) (axFrom (existsTerm (.param a)))
        (axFrom (instBVarFormula x (.param a) φ)) (axFrom (R (.param a) (.tfo x φ)))
    have dref' := castAntAC (.contrL (existsTerm (.tfo x φ))
      (Γ := existsTerm (.param a) ::ₘ {instBVarFormula x (.param a) φ})
      (castAntAC (.refN rfl (.tfo x φ) htφ dref)))
    exact castAntAC (.tennantFreeL3 rfl x a (.tfo x φ) htφ (φ := ψ)
      dref' (axFrom (instBVarFormula x (.param a) ψ)))
  · have dref : TFODeriv (GTNFFOLI R).withoutCut
        ⟨.eq (.tfo x φ) (.tfo x φ) ::ₘ R (.param a) (.tfo x φ) ::ₘ
          instBVarFormula x (.param a) ψ ::ₘ {existsTerm (.tfo x φ)},
          instBVarFormula x (.param a) φ ::ₘ 0⟩ :=
      .tennantFreeL3 rfl x a (.tfo x φ) htφ (φ := φ)
        (axFrom (R (.param a) (.tfo x φ))) (axFrom (instBVarFormula x (.param a) φ))
    have dref' := castAntAC (.contrL (existsTerm (.tfo x φ))
      (Γ := R (.param a) (.tfo x φ) ::ₘ {instBVarFormula x (.param a) ψ})
      (castAntAC (.refN rfl (.tfo x φ) htφ dref)))
    exact castAntAC (.tennantFreeL1 rfl x a (.tfo x φ) htφ (R := R) (φ := ψ)
      (Γ := existsTerm (.param a) ::ₘ instBVarFormula x (.param a) ψ ::ₘ
        {existsTerm (.tfo x φ)})
      (Δ := {instBVarFormula x (.param a) φ})
      (axFrom (existsTerm (.param a))) (axFrom (instBVarFormula x (.param a) ψ))
      (castAntAC (.weakL (existsTerm (.param a)) dref')))

/-! ### Fixed-Point Collapse and Classical Inconsistencies (`R = (=)` and `R = (∈)`) -/

/-- Fixed-point collapse in `GTCFOLI R`: instantiating Hintikka's Axiom `HA` at `t = τx φ(x)`
and applying `(Ref)` proves `∀x (φ(x) ↔ x R τx φ(x))`. -/
theorem gt_cfoli_proves_fixedPoint
    {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar} (hR : IsTennantRel R)
    (x : ℕ) {φ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {x}) :
    Proves (GTCFOLI R) ⟨0, {.all x (.iff φ (R (.bvar x) (.tfo x φ)))}⟩ := by
  have ht : LocallyClosedTerm (.tfo x φ) := locallyClosedTerm_tfo_of_subset hφ
  rcases proves_refl_eq (spec := GTCFOLI R) rfl (t := .tfo x φ) ht with ⟨drefl⟩
  rcases proves_of_withoutCut_gt_cfoli (gt_cfoli_proves_hintikka_mp hR x φ (.tfo x φ) ht)
    with ⟨dmp'⟩
  exact Nonempty.intro (cutClosed rfl drefl (dmp'.castAnt rfl))

/-- Iota relation `R(s, t) := (s = t)`. -/
def iotaRel : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar := fun s t ↦ .eq s t

/-- **Iota contradiction (`R = (=)`)**: in `GTCFOLI iotaRel`, for any predicate symbol `pA`,
instantiating `φ(x) = A(x) ∧ ¬A(x)` yields the empty sequent `⟨0, 0⟩`. -/
theorem gt_cfoli_iota_inconsistent (pA : P) :
    Proves (GTCFOLI (P := P) (ar := ar) iotaRel) ⟨0, 0⟩ := by
  let atomA (t : TFOTerm P ar) : TFOFormula P ar := .pred pA (fun _ ↦ t)
  let φ : TFOFormula P ar := .and (atomA (.bvar 0)) (.neg (atomA (.bvar 0)))
  let iotaTerm : TFOTerm P ar := .tfo 0 φ; let eqId : TFOFormula P ar := .eq iotaTerm iotaTerm
  let contra : TFOFormula P ar := .and (atomA iotaTerm) (.neg (atomA iotaTerm))
  have hφ : freeBVarsFormula φ ⊆ {0} := fun z hz ↦ by
    simp only [φ, atomA, freeBVarsFormula, mem_finUnion_iff, freeBVarsTerm,
      Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Finset.mem_singleton.mpr h
  have ht : LocallyClosedTerm iotaTerm := locallyClosedTerm_tfo_of_subset hφ
  rcases gt_cfoli_proves_fixedPoint isTennantRel_eq 0 hφ with ⟨dfp⟩
  have hinst :
      instBVarFormula 0 iotaTerm (.iff φ (iotaRel (.bvar 0) iotaTerm)) = .iff contra eqId := by
    simp only [φ, contra, atomA, iotaRel, eqId, instBVarFormula, instBVarTerm, ↓reduceIte,
      instBVarTerm_not_mem (hx := by rw [ht]; simp)]
  have d_all_l : TFODeriv (GTCFOLI iotaRel)
      ⟨{.all 0 (.iff φ (iotaRel (.bvar 0) iotaTerm))}, {.iff contra eqId}⟩ := by
    refine .allL rfl 0 iotaTerm ht (fun h ↦ by cases h) ?_; rw [hinst]; exact .ax _ 0 0
  rcases proves_refl_eq (spec := GTCFOLI iotaRel) rfl iotaTerm ht with ⟨drefl⟩
  have d_iff_l : TFODeriv (GTCFOLI iotaRel) ⟨{.iff contra eqId, eqId}, {contra}⟩ :=
    .iffL (.weakR contra (.ax eqId 0 {contra})) (castAntAC (.weakL eqId (.ax contra {eqId} 0)))
  have d_contra := cutClosed rfl drefl (cutClosed rfl (cutClosed rfl dfp d_all_l) d_iff_l)
  exact ⟨cutClosed rfl d_contra (.andL (castAntAC (.negL (.ax (atomA iotaTerm) 0 0))))⟩

/-- **Pure-equality iota contradiction (`R = (=)`)**: even over an empty predicate signature,
instantiating `φ(x) := ¬(x = x)` in `GTCFOLI iotaRel` yields the empty sequent `⟨0, 0⟩`. -/
theorem gt_cfoli_iota_inconsistent_pure :
    Proves (GTCFOLI (P := P) (ar := ar) iotaRel) ⟨0, 0⟩ := by
  let φ : TFOFormula P ar := .neg (.eq (.bvar 0) (.bvar 0))
  let iotaTerm : TFOTerm P ar := .tfo 0 φ; let eqId : TFOFormula P ar := .eq iotaTerm iotaTerm
  have hφ : freeBVarsFormula φ ⊆ {0} := fun _ hz ↦ by
    simpa only [φ, freeBVarsFormula, freeBVarsTerm, Finset.union_idempotent] using hz
  have ht : LocallyClosedTerm iotaTerm := locallyClosedTerm_tfo_of_subset hφ
  rcases gt_cfoli_proves_fixedPoint isTennantRel_eq 0 hφ with ⟨dfp⟩
  have hinst :
      instBVarFormula 0 iotaTerm (.iff φ (iotaRel (.bvar 0) iotaTerm)) =
        .iff (.neg eqId) eqId := by
    simp only [φ, iotaRel, eqId, instBVarFormula, instBVarTerm, ↓reduceIte,
      instBVarTerm_not_mem (hx := by rw [ht]; simp)]
  have d_all_l : TFODeriv (GTCFOLI iotaRel)
      ⟨{.all 0 (.iff φ (iotaRel (.bvar 0) iotaTerm))}, {.iff (.neg eqId) eqId}⟩ := by
    refine .allL rfl 0 iotaTerm ht (fun h ↦ by cases h) ?_; rw [hinst]; exact .ax _ 0 0
  exact ⟨cutClosed rfl (cutClosed rfl dfp d_all_l)
    (.iffL (.negR (.ax eqId 0 0)) (.negL (.ax eqId 0 0)))⟩

/-- Set-membership relation `R(s, t) := s ∈ t` for a binary predicate `memPred`. -/
def memRel (memPred : P) : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar :=
  fun s t ↦ .pred memPred (fun i ↦ if i.val = 0 then s else t)

/-- **Unrestricted comprehension (`R = (∈)`)**: in `GTCFOLI (memRel memPred)` for a binary
membership predicate `ar memPred = 2`, every formula `φ(y)` with `freeBVarsFormula φ ⊆ {y}`
satisfies `∀y (y ∈ {y | φ(y)} ↔ φ(y))`. -/
theorem gt_cfoli_comprehension (memPred : P) (_hmem : ar memPred = 2) (y : ℕ)
    {φ : TFOFormula P ar} (hφ : freeBVarsFormula φ ⊆ {y}) :
    Proves (GTCFOLI (memRel memPred))
      ⟨0, {.all y (.iff φ (memRel memPred (.bvar y) (.tfo y φ)))}⟩ :=
  gt_cfoli_proves_fixedPoint (isTennantRel_pred2 memPred) y hφ

/-- **Russell's paradox (`R = (∈)`)**: in `GTCFOLI (memRel memPred)` for a binary membership
predicate `ar memPred = 2`, instantiating unrestricted comprehension at `φ(y) = ¬(y ∈ y)`
yields the empty sequent `⟨0, 0⟩`. -/
theorem gt_cfoli_russell_inconsistent (memPred : P) (hmem : ar memPred = 2) :
    Proves (GTCFOLI (P := P) (ar := ar) (memRel memPred)) ⟨0, 0⟩ := by
  let φ : TFOFormula P ar := .neg (memRel memPred (.bvar 0) (.bvar 0))
  let russellSet : TFOTerm P ar := .tfo 0 φ
  let rInR : TFOFormula P ar := memRel memPred russellSet russellSet
  have hφ : freeBVarsFormula φ ⊆ {0} := fun _ hz ↦ by
    simp only [φ, memRel, freeBVarsFormula, mem_finUnion_iff] at hz
    rcases hz with ⟨_, hi⟩; split_ifs at hi <;> exact hi
  have ht : LocallyClosedTerm russellSet := locallyClosedTerm_tfo_of_subset hφ
  rcases gt_cfoli_comprehension memPred hmem 0 hφ with ⟨dcomp⟩
  have hinst :
      instBVarFormula 0 russellSet (.iff φ (memRel memPred (.bvar 0) russellSet)) =
      .iff (.neg rInR) rInR := by
    have h1 : instBVarFormula 0 russellSet φ = .neg rInR := by
      simp only [φ, memRel, instBVarFormula, rInR]; congr 2; funext i; split_ifs <;>
        simp [instBVarTerm]
    have h2 : instBVarFormula 0 russellSet (memRel memPred (.bvar 0) russellSet) = rInR := by
      simp only [memRel, instBVarFormula, rInR]; congr 1; funext i; split_ifs <;>
        simp [instBVarTerm, instBVarTerm_not_mem (hx := by rw [ht]; simp)]
    simp only [instBVarFormula, h1, h2]
  have d_all_l : TFODeriv (GTCFOLI (memRel memPred))
      ⟨{.all 0 (.iff φ (memRel memPred (.bvar 0) russellSet))}, {.iff (.neg rInR) rInR}⟩ := by
    refine .allL rfl 0 russellSet ht (fun h ↦ by cases h) ?_; rw [hinst]; exact .ax _ 0 0
  exact ⟨cutClosed rfl (cutClosed rfl dcomp d_all_l)
    (.iffL (.negR (.ax rInR 0 0)) (.negL (.ax rInR 0 0)))⟩

end TTheory
end Papers.arxiv_2412_01414
