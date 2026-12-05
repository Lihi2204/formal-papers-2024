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

import Papers.arxiv_2412_01414.STheory
public import Papers.arxiv_2412_01414.NFCalculi

/-!
# Gentzen Sequent Calculi `GTNF` and `GTNF'` for Quine's New Foundations (T-Approach)

Formalizes the T-approach portion of Section 4 (*Application to Set-abstracts*, lines 1024–1175)
of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of Term-Forming
Operators"* (`arXiv:2412.01414`), under standard Lean axioms. Counterexamples for `(E)`-only `GTNF'`
and side-condition sharpness witnesses for `(⇒:)` live in `NFTCounterexamples`.

## Main declarations

- `GTNF`, `GTNFPrime`, `GTNFPrimeE`: T-approach sequent calculi with Tennant-style abstraction
  rules, restricted Leibniz laws `(2LL')`/`(2LL'')`, and transitivity-style rules `(3LL')`, `(E)`,
  `(Tr)`.
- `gtnf_extAx_cutFree`, `gtnf_abs_cutFree`, `gtnf_ext_cutFree`, `gtnf_av_admissible`: cut-free
  derivability of `ExtAx`, `ABS`, `(Ext)`, and admissibility of `(AV)` in `GTNF`.
- `nfTennantAxioms`, `gtnf_derives_nfTennantAxioms`, `gtnf_sub_gpci_nfTennantAxioms`,
  `IsTopLevelBVar`, `ValidNFTwoLL`, `gtnf_sub_gpci_nfTennantAxioms_valid`,
  `gpc_nfTennantAxioms_sub_gtnf`, `gpci_nfTennantAxioms_sub_gtnf`, `gtnf_adequacy_iff`:
  adequacy of `GTNF` relative to `GPCI` / `GPC` extended with `ExtAx` and `ABS` (`Theorem 5`).
- `gtnfPrime_threeLLPrime_cutFree`, `gtnf_twoLLDoublePrime_cutFree`, `gtnf_iff_gtnfPrime`:
  deductive equivalence of `GTNF` and `GTNF'`.

## Formalization Notes

- See `README.md#formalization-notes` (§§1, 3, 4) for the `(⇒:)` term-freshness repair,
  Case 3 in `(E)`-only `GTNF'`, and the exact `ValidNFTwoLL` / `nfTennantAxioms` scope of
  Theorem 5 (`gtnf_adequacy_iff`, separations in `NFTSeparations` and `NFTIdentitySeparation`).
-/

@[expose] public section

namespace Papers.arxiv_2412_01414

universe u

section NFTCalculi

variable {P : Type u} {ar : P → ℕ}

/-! ### T-Approach to NF: `GTNF` and `GTNF'` (`main.tex` lines 1024–1175) -/

/-- Gentzen sequent calculus `GTNF` for Quine's NF (`main.tex`, line 1105): `GPC` augmented with
`(:⇒)_1`, `(:⇒)_2`, `(⇒:)`, `(2LL')`, `(3LL')`, and `(Ref)`. -/
def GTNF (memPred : P) (hmem : ar memPred = 2) : CalcSpec P ar :=
  { GPC with
    nfSetData := some ⟨memPred, hmem⟩, isStratified := IsStratified memPred hmem,
    hasNFTennant := true, has2LLPrime := true, has3LLPrime := true, hasRef := true }

/-- Simplified sequent calculus `GTNF'` (`main.tex`, line 1175): replaces `(2LL')` and
unrestricted `(3LL')` in `GTNF` with `(2LL'')`, `(E)`, `(Tr)`, and complex-restricted `(3LL')`. -/
def GTNFPrime (memPred : P) (hmem : ar memPred = 2) : CalcSpec P ar :=
  { GPC with
    nfSetData := some ⟨memPred, hmem⟩, isStratified := IsStratified memPred hmem,
    hasNFTennant := true, has2LLDoublePrime := true, hasE := true, hasTr := true,
    has3LLPrimeRestricted := true, hasRef := true }

/-- Variant of `GTNF'` using only `(E)` alongside `(2LL'')` and complex-restricted `(3LL')`
(`main.tex`, line 1156). -/
def GTNFPrimeE (memPred : P) (hmem : ar memPred = 2) : CalcSpec P ar :=
  { GPC with
    nfSetData := some ⟨memPred, hmem⟩, isStratified := IsStratified memPred hmem,
    hasNFTennant := true, has2LLDoublePrime := true, hasE := true,
    has3LLPrimeRestricted := true, hasRef := true }

/-- `GTNF` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GTNF (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GTNF memPred hmem) :=
  permParamClosed_of_nf {} rfl rfl

/-- Cut-free `GTNF` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GTNFCF (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GTNF memPred hmem).withoutCut :=
  permParamClosed_of_nf {} rfl rfl

/-- `GTNFPrime` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GTNFPrime (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GTNFPrime memPred hmem) :=
  permParamClosed_of_nf {} rfl rfl

/-- Cut-free `GTNFPrime` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GTNFPrimeCF (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GTNFPrime memPred hmem).withoutCut :=
  permParamClosed_of_nf {} rfl rfl

/-- `GTNFPrimeE` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GTNFPrimeE (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GTNFPrimeE memPred hmem) :=
  permParamClosed_of_nf {} rfl rfl

/-- Height-preserving bijective parameter permutation admissibility for `GTNF`. -/
theorem gtnf_permParam_provesWithin (memPred : P) (hmem : ar memPred = 2)
    (σ : Equiv.Perm ℕ) {k : ℕ} {s : Sequent P ar}
    (h : ProvesWithin (GTNF memPred hmem) k s) :
    ProvesWithin (GTNF memPred hmem) k (permParamSequent σ s) :=
  permParam_provesWithin (permParamClosed_GTNF memPred hmem) σ h

/-- Height-preserving bijective parameter permutation admissibility for `GTNFPrime`. -/
theorem gtnfPrime_permParam_provesWithin (memPred : P) (hmem : ar memPred = 2)
    (σ : Equiv.Perm ℕ) {k : ℕ} {s : Sequent P ar}
    (h : ProvesWithin (GTNFPrime memPred hmem) k s) :
    ProvesWithin (GTNFPrime memPred hmem) k (permParamSequent σ s) :=
  permParam_provesWithin (permParamClosed_GTNFPrime memPred hmem) σ h

/-- Cut-free reflexivity `⇒ t = t` in `GTNF`. -/
def gtnf_refl_eq_cutFree {memPred : P} {hmem : ar memPred = 2}
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq t t ::ₘ Δ⟩ :=
  .ref rfl t ht (.ax (.eq t t) Γ Δ)

/-- Cut-free symmetry `t = t' ⇒ t' = t` in `GTNF` via `(Ref)` and `(3LL')`. -/
def gtnf_symm_eq_cutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨{.eq t t'}, {.eq t' t}⟩ :=
  .threeLLPrime rfl t t' t ht ht' ht (.ax _ 0 _)
    (gtnf_refl_eq_cutFree t ht {.eq t t'} {.eq t' t}) (.ax _ _ 0)

/-- Cut-free symmetry in arbitrary sequent context in `GTNF`. -/
def gtnf_symm_context {memPred : P} {hmem : ar memPred = 2}
    (u v : TFOTerm P ar) (hu : LocallyClosedTerm u) (hv : LocallyClosedTerm v)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq u v ::ₘ Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq v u ::ₘ Δ⟩ :=
  .threeLLPrime rfl u v u hu hv hu (by rw [Multiset.cons_swap]; exact .weakR _ d)
    (gtnf_refl_eq_cutFree u hu _ _) (.ax _ _ _)

/-- Cut-free transitivity `t = t', t' = t'' ⇒ t = t''` in `GTNF` via `(3LL')`. -/
def gtnf_trans_eq_cutFree {memPred : P} {hmem : ar memPred = 2} (t t' t'' : TFOTerm P ar)
    (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'') :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨{.eq t t', .eq t' t''}, {.eq t t''}⟩ := by
  have p₁ : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨{.eq t t', .eq t' t''}, .eq t' t ::ₘ {.eq t t''}⟩ := by
    rw [Multiset.pair_comm, ← Multiset.insert_eq_cons, Multiset.pair_comm (TFOFormula.eq t' t)]
    exact .weakL (.eq t' t'') (.weakR (.eq t t'')
      (gtnf_symm_eq_cutFree (memPred := memPred) (hmem := hmem) t t' ht ht'))
  exact .threeLLPrime rfl t' t t'' ht' ht ht'' p₁
    (by rw [Multiset.pair_comm]; exact .ax _ _ _) (.ax _ _ 0)

/-- Cut-free left comprehension introduction for parameter `a` in `GTNF`. -/
def gtnf_absL_param {memPred : P} {hmem : ar memPred = 2}
    (x a : ℕ) {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNF memPred hmem).withoutCut ⟨instBVarFormula x (.param a) φ ::ₘ Γ, Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut
      ⟨memAtom memPred hmem (.param a) (.tfo x φ) ::ₘ Γ, Δ⟩ :=
  .ref rfl (.tfo x φ) ht (.nfTennantL2 rfl rfl x a (.tfo x φ) ht ht hstrat (.ax _ _ _)
    (by rw [Multiset.cons_swap]; exact .weakL _ d))

/-- Cut-free right comprehension introduction for parameter `a` in `GTNF`. -/
def gtnf_absR_param {memPred : P} {hmem : ar memPred = 2}
    (x a : ℕ) {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) {Γ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut
      ⟨Γ, memAtom memPred hmem (.param a) (.tfo x φ) ::ₘ Δ⟩ :=
  .ref rfl (.tfo x φ) ht (.nfTennantL1 rfl rfl x a (.tfo x φ) ht ht hstrat
    (by rw [Multiset.cons_swap]; exact .weakR _ d) (.ax _ _ _))

/-- **Theorem 5** (`main.tex`, lines 1058–1081): cut-free derivability of `ExtAx` in `GTNF`. -/
def gtnf_extAx_cutFree (memPred : P) (hmem : ar memPred = 2) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨0, {extAxFormula memPred hmem}⟩ := by
  let φ : TFOFormula P ar := memAtom memPred hmem (.bvar 0) (.param 1)
  have hstrat : IsStratified memPred hmem φ := isStratified_mem_bvar_param memPred hmem 0 1
  have htφ : LocallyClosedTerm (.tfo 0 φ) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, φ]
  let hall : TFOFormula P ar := .all 2 (.iff (memAtom memPred hmem (.bvar 2) (.param 0))
    (memAtom memPred hmem (.bvar 2) (.param 1)))
  rcases quineEq_elim_mem_cutFree (spec := (GTNF memPred hmem).withoutCut)
    (hmem := hmem) rfl 2 2 (.param 0) (.param 1) (by simp [freeBVarsTerm]) (Γ := 0) (Δ := 0)
    with ⟨he1, he2⟩
  have d₁ : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨hall ::ₘ 0, .eq (.param 0) (.tfo 0 φ) ::ₘ 0⟩ := by
    refine .nfTennantR rfl rfl 0 2 (.param 0) (locallyClosedTerm_param 0) htφ hstrat ?_ ?_ ?_
    · dsimp only [hall]; simp [φ, paramsFormula, paramsTerm]
    · simp only [φ, instBVarFormula_memAtom, instBVarTerm, ↓reduceIte, hall]; exact he2
    · simp only [φ, instBVarFormula_memAtom, instBVarTerm, ↓reduceIte, hall]; exact he1
  have d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨0, .eq (.param 1) (.tfo 0 φ) ::ₘ 0⟩ := by
    refine .nfTennantR rfl rfl 0 2 (.param 1) (locallyClosedTerm_param 1) htφ hstrat
      (by simp [φ, paramsTerm]) ?_ ?_ <;>
      · simp only [φ, instBVarFormula_memAtom, instBVarTerm, ↓reduceIte]; exact .ax _ 0 0
  have d₁₂ : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨hall ::ₘ 0, .eq (.param 0) (.param 1) ::ₘ 0⟩ :=
    .threeLLPrime rfl (.tfo 0 φ) (.param 0) (.param 1) htφ
      (locallyClosedTerm_param 0) (locallyClosedTerm_param 1)
      (gtnf_symm_context _ _ (locallyClosedTerm_param 0) htφ
        (by rw [Multiset.cons_swap]; exact .weakR _ d₁))
      (gtnf_symm_context _ _ (locallyClosedTerm_param 1) htφ
        (.weakL hall (by rw [Multiset.cons_swap]; exact .weakR _ d₂))) (.ax _ _ 0)
  rw [extAxFormula_def]
  refine .allR rfl 0 0 (by simp [paramsFormula, paramsTerm])
    (.allR rfl 1 1 (by simp [instBVarFormula, instBVarTerm, paramsFormula, paramsTerm]) ?_)
  simp only [instBVarFormula, instBVarTerm, instBVarFormula_memAtom, ↓reduceIte, Nat.reduceEqDiff]
  exact .impR d₁₂

/-- **Theorem 5** (`main.tex`, line 1057): cut-free derivability of `ABS` (`absFormula`) in
`GTNF` for stratified `φ`. -/
def gtnf_abs_cutFree {memPred : P} {hmem : ar memPred = 2} (y : ℕ) {φ : TFOFormula P ar}
    (ht : LocallyClosedTerm (.tfo y φ)) (hstrat : IsStratified memPred hmem φ) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨0, {absFormula memPred hmem y φ}⟩ := by
  let x := freshParam (nfAllBVarsFormula φ ∪ {y}); let a := freshParam (paramsFormula φ)
  refine .allR rfl x a (absFormula_param_fresh memPred hmem x y φ) ?_
  rw [instBVarFormula_abs_fresh memPred hmem (x := x) (y := y) (a := a) (φ := φ)
    (freshParam_not_mem _)]
  exact .iffR (gtnf_absL_param y a ht hstrat (.ax _ _ 0))
    (gtnf_absR_param y a ht hstrat (.ax _ 0 _))

/-- **Theorem 5** (`main.tex`, line 1057): cut-free derivability of `(Ext)` in `GTNF` for
stratified formulas `φ, ψ`. -/
def gtnf_ext_cutFree {memPred : P} {hmem : ar memPred = 2} {x a : ℕ} {φ ψ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (htψ : LocallyClosedTerm (.tfo x ψ))
    (hstratφ : IsStratified memPred hmem φ) (hstratψ : IsStratified memPred hmem ψ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨instBVarFormula x (.param a) φ ::ₘ Γ, instBVarFormula x (.param a) ψ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨instBVarFormula x (.param a) ψ ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.tfo x φ) (.tfo x ψ) ::ₘ Δ⟩ :=
  .nfTennantR rfl rfl x a (.tfo x φ) htφ htψ hstratψ
    (by simpa [paramsTerm, Finset.union_comm, Finset.union_left_comm] using hfresh)
    (gtnf_absR_param x a htφ hstratφ d₂) (gtnf_absL_param x a htφ hstratφ d₁)

/-- **Theorem 5** (`main.tex`, line 1057): cut-free derivability of `{x : φ₁} = {y : φ₂}` in
`GTNF` for alpha-variant stratified formulas `φ₁, φ₂`. -/
def gtnf_av_eq_cutFree {memPred : P} {hmem : ar memPred = 2} {x y : ℕ}
    {φ₁ φ₂ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (hstrat₁ : IsStratified memPred hmem φ₁)
    (hstrat₂ : IsStratified memPred hmem φ₂) (halpha : IsAlphaVariant x φ₁ y φ₂)
    (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Δ⟩ := by
  let a := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ₁ ∪ paramsFormula φ₂)
  have ha : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ₁ ∪ paramsFormula φ₂ :=
    freshParam_not_mem _
  have ha' := ha; simp only [Finset.mem_union, not_or] at ha'
  have heq := halpha a ha'.1.2 ha'.2
  have ht₂ : LocallyClosedTerm (.tfo y φ₂) := locallyClosedTerm_tfo_of_isAlphaVariant ht₁ halpha
  have haxR : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨instBVarFormula y (.param a) φ₂ ::ₘ Γ, instBVarFormula x (.param a) φ₁ ::ₘ Δ⟩ := by
    rw [heq]; exact .ax _ Γ Δ
  have haxL : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨instBVarFormula x (.param a) φ₁ ::ₘ Γ, instBVarFormula y (.param a) φ₂ ::ₘ Δ⟩ := by
    rw [heq]; exact .ax _ Γ Δ
  exact .nfTennantR rfl rfl y a (.tfo x φ₁) ht₁ ht₂ hstrat₂
    (by simpa [paramsTerm, Finset.union_comm, Finset.union_left_comm] using ha)
    (gtnf_absR_param x a ht₁ hstrat₁ haxR) (gtnf_absL_param x a ht₁ hstrat₁ haxL)

/-- **Theorem 5** (`main.tex`, line 1057): admissibility of `(AV)` in `GTNF`. -/
theorem gtnf_av_admissible {memPred : P} {hmem : ar memPred = 2} {x y : ℕ}
    {φ₁ φ₂ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (hstrat₁ : IsStratified memPred hmem φ₁)
    (hstrat₂ : IsStratified memPred hmem φ₂) (halpha : IsAlphaVariant x φ₁ y φ₂)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (h : Proves (GTNF memPred hmem) ⟨.eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Γ, Δ⟩) :
    Proves (GTNF memPred hmem) ⟨Γ, Δ⟩ := by
  rcases h with ⟨d⟩
  rcases cutFreeToProves ⟨gtnf_av_eq_cutFree ht₁ hstrat₁ hstrat₂ halpha 0 0⟩ with ⟨deq⟩
  exact ⟨by simpa using TFODeriv.cut (spec := GTNF memPred hmem) rfl deq d⟩

/-- Cut-free derivability of `ExtAx` instantiated on `t₁` and `{x : φ}` in `GTNF`. -/
def gtnf_extAxInstance_tfo_cutFree {memPred : P} {hmem : ar memPred = 2}
    (t₁ : TFOTerm P ar) (x : ℕ) {φ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) :
    TFODeriv (GTNF memPred hmem).withoutCut
      ⟨0, {extAxInstanceFormula memPred hmem t₁ (.tfo x φ)}⟩ := by
  let z := freshParam (freeBVarsTerm t₁ ∪ freeBVarsTerm (.tfo x φ))
  let a := freshParam (paramsTerm t₁ ∪ paramsFormula φ)
  have ha : a ∉ paramsTerm t₁ ∪ paramsFormula φ := freshParam_not_mem _
  have ha' := ha; simp only [Finset.mem_union, not_or] at ha'
  rcases quineEq_elim_mem_cutFree (spec := (GTNF memPred hmem).withoutCut)
    (hmem := hmem) rfl z a t₁ (.tfo x φ) (freshParam_not_mem _) (Γ := 0) (Δ := 0) with ⟨he1, he2⟩
  let hall := TFOFormula.all z (.iff (memAtom memPred hmem (.bvar z) t₁)
    (memAtom memPred hmem (.bvar z) (.tfo x φ)))
  have p1 : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨instBVarFormula x (.param a) φ ::ₘ hall ::ₘ 0,
        memAtom memPred hmem (.param a) t₁ ::ₘ 0⟩ := by
    refine .ref rfl (.tfo x φ) ht₂ (.nfTennantL1 rfl rfl x a (.tfo x φ) ht₂ ht₂ hstrat
      (.ax _ _ _) ?_)
    rw [Multiset.cons_swap]; exact .weakL (instBVarFormula x (.param a) φ) he2
  have p2 : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨memAtom memPred hmem (.param a) t₁ ::ₘ hall ::ₘ 0,
        instBVarFormula x (.param a) φ ::ₘ 0⟩ := by
    refine .ref rfl (.tfo x φ) ht₂
      (.nfTennantL2 rfl rfl x a (.tfo x φ) ht₂ ht₂ hstrat ?_ (.ax _ _ 0))
    have hw := TFODeriv.weakR (instBVarFormula x (.param a) φ) he1
    rw [Multiset.cons_swap (instBVarFormula x (.param a) φ)] at hw
    exact hw
  exact .impR (.nfTennantR rfl rfl x a t₁ ht₁ ht₂ hstrat
    (by simp [paramsFormula, paramsTerm, ha'.1, ha'.2]) p1 p2)

/-- Axiomatic NF principles for the T-approach (`ExtAx` and stratified `ABS`, `main.tex`,
lines 858, 895, 1057). -/
inductive nfTennantAxioms (memPred : P) (hmem : ar memPred = 2) : Sequent P ar → Prop
  | extAx : nfTennantAxioms memPred hmem ⟨0, {extAxFormula memPred hmem}⟩
  | extAxTfo (t₁ : TFOTerm P ar) (x : ℕ) (φ : TFOFormula P ar)
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm (.tfo x φ))
      (hstrat : IsStratified memPred hmem φ) :
      nfTennantAxioms memPred hmem ⟨0, {extAxInstanceFormula memPred hmem t₁ (.tfo x φ)}⟩
  | absClosed (y : ℕ) (φ : TFOFormula P ar) (ht : LocallyClosedTerm (.tfo y φ))
      (hstrat : IsStratified memPred hmem φ) :
      nfTennantAxioms memPred hmem ⟨0, {absFormula memPred hmem y φ}⟩

/-- Every axiom of `nfTennantAxioms` is cut-free derivable in `GTNF`. -/
theorem gtnf_derives_nfTennantAxioms {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (hs : nfTennantAxioms memPred hmem s) :
    CutFreeProves (GTNF memPred hmem) s := by
  cases hs with
  | extAx => exact ⟨gtnf_extAx_cutFree memPred hmem⟩
  | extAxTfo t₁ x φ ht₁ ht₂ hstrat => exact ⟨gtnf_extAxInstance_tfo_cutFree t₁ x ht₁ ht₂ hstrat⟩
  | absClosed y φ ht hstrat => exact ⟨gtnf_abs_cutFree y ht hstrat⟩

/-- Biconditional parameter-membership elimination derived from `ABS` in
`GPCI + nfTennantAxioms`. -/
def gpci_nfTennantAxioms_abs_param {memPred : P} {hmem : ar memPred = 2}
    (x b : ℕ) {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) :
    TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨{memAtom memPred hmem (.param b) (.tfo x φ)}, {instBVarFormula x (.param b) φ}⟩ ×
    TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨{instBVarFormula x (.param b) φ}, {memAtom memPred hmem (.param b) (.tfo x φ)}⟩ :=
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let z := freshParam (nfAllBVarsFormula φ ∪ {x})
  let memB := memAtom memPred hmem (.param b) (.tfo x φ)
  let instB := instBVarFormula x (.param b) φ
  let ψb := TFOFormula.iff memB instB
  let hinst := instBVarFormula_abs_fresh memPred hmem (x := z) (y := x) (a := b) (φ := φ)
    (freshParam_not_mem _)
  let h1 : TFODeriv T ⟨instBVarFormula z (.param b)
      (.iff (memAtom memPred hmem (.bvar z) (.tfo x φ))
        (instBVarFormula x (.bvar z) φ)) ::ₘ 0, {ψb}⟩ :=
    TFODeriv.castAnt (congrArg (· ::ₘ 0) hinst).symm (.ax ψb 0 0)
  let hall : TFODeriv T ⟨0, {ψb}⟩ :=
    TFODeriv.castAnt (zero_add 0) (TFODeriv.castSuc (zero_add {ψb})
      (TFODeriv.cut (spec := T) rfl (.extraAx (Or.inr (.absClosed x φ ht hstrat)))
        (.allL (spec := T) rfl z (.param b) (locallyClosedTerm_param b) (fun _ ↦ trivial) h1)))
  let haxL : TFODeriv T ⟨{.iff memB instB, memB}, {instB}⟩ :=
    .iffL (.ax memB 0 (instB ::ₘ {instB}))
      (TFODeriv.castAnt (Multiset.cons_swap instB memB {memB}) (.ax instB (memB ::ₘ {memB}) 0))
  let haxR : TFODeriv T ⟨{.iff memB instB, instB}, {memB}⟩ :=
    .iffL (TFODeriv.castSuc (Multiset.cons_swap instB memB {memB}) (.ax instB 0 (memB ::ₘ {memB})))
      (.ax memB (instB ::ₘ {instB}) 0)
  ⟨TFODeriv.castAnt (zero_add {memB}) (TFODeriv.castSuc (zero_add {instB})
      (TFODeriv.cut (spec := T) rfl hall haxL)),
   TFODeriv.castAnt (zero_add {instB}) (TFODeriv.castSuc (zero_add {memB})
      (TFODeriv.cut (spec := T) rfl hall haxR))⟩

/-- **Theorem 5** (`main.tex`, line 1107): derivability of `(⇒:)` in `GPCI` extended with
`nfTennantAxioms`. -/
def gpci_nfTennantAxioms_derives_nfTennantR {memPred : P} {hmem : ar memPred = 2}
    (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨instBVarFormula x (.param a) φ ::ₘ Γ, memAtom memPred hmem (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨memAtom memPred hmem (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩ := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let habs1 := (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem)
    x a htφ hstrat).1
  let habs2 := (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem)
    x a htφ hstrat).2
  let h1 : TFODeriv T ⟨memAtom memPred hmem (.param a) (.tfo x φ) ::ₘ Γ,
      memAtom memPred hmem (.param a) t ::ₘ Δ⟩ :=
    TFODeriv.castAnt (by simp only [Multiset.singleton_add])
      (TFODeriv.castSuc (zero_add _) (TFODeriv.cut (spec := T) rfl habs1 d₁))
  let h2 : TFODeriv T ⟨memAtom memPred hmem (.param a) t ::ₘ Γ,
      memAtom memPred hmem (.param a) (.tfo x φ) ::ₘ Δ⟩ :=
    TFODeriv.castAnt (add_zero _)
      (TFODeriv.castSuc (by simp [add_comm Δ, Multiset.singleton_add])
        (TFODeriv.cut (spec := T) rfl d₂ habs2))
  let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm (.tfo x φ))
  have hfresh_q : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsFormula (.iff (memAtom memPred hmem (.bvar z) t)
        (memAtom memPred hmem (.bvar z) (.tfo x φ))) := by
    simp only [paramsFormula, paramsFormula_memAtom, paramsTerm, Finset.empty_union,
      Finset.mem_union, not_or] at hfresh ⊢
    rcases hfresh with ⟨⟨⟨hΓ, hΔ⟩, hφ⟩, ht'⟩; exact ⟨⟨hΓ, hΔ⟩, ⟨ht', hφ⟩⟩
  have hinst := instBVarFormula_quine_fresh memPred hmem (z := z) (a := a) (t₁ := t)
    (t₂ := .tfo x φ) (freshParam_not_mem _)
  let hall : TFODeriv T ⟨Γ, (.all z (.iff (memAtom memPred hmem (.bvar z) t)
      (memAtom memPred hmem (.bvar z) (.tfo x φ)))) ::ₘ Δ⟩ :=
    .allR rfl z a hfresh_q (TFODeriv.castSuc (by rw [hinst]) (.iffR h2 h1))
  let hall' : TFODeriv T ⟨Γ, (.all z (.iff (memAtom memPred hmem (.bvar z) t)
      (memAtom memPred hmem (.bvar z) (.tfo x φ)))) ::ₘ .eq t (.tfo x φ) ::ₘ Δ⟩ :=
    TFODeriv.castSuc (Multiset.cons_swap _ _ Δ) (TFODeriv.weakR (.eq t (.tfo x φ)) hall)
  let hax : TFODeriv T ⟨0, {extAxInstanceFormula memPred hmem t (.tfo x φ)}⟩ :=
    .extraAx (Or.inr (.extAxTfo t x φ ht htφ hstrat))
  exact TFODeriv.castAnt (zero_add Γ) (TFODeriv.castSuc (zero_add _)
    (TFODeriv.cut (spec := T) rfl hax
      (TFODeriv.castAnt (congrArg (· ::ₘ Γ) (extAxInstanceFormula_def memPred hmem t
        (.tfo x φ)).symm) (.impL hall' (.ax (.eq t (.tfo x φ)) Γ Δ)))))

private theorem gpci_nfTennant_cut_steps {memPred : P} {hmem : ar memPred = 2}
    {E M B : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, M ::ₘ Δ⟩)
    (hstep : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨M ::ₘ E ::ₘ 0, B ::ₘ 0⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨B ::ₘ Γ, Δ⟩) :
    Proves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨E ::ₘ Γ, Δ⟩ := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  have h1 : TFODeriv T ⟨Γ + {E}, B ::ₘ Δ⟩ := by
    simpa [add_comm Δ, Multiset.singleton_add] using TFODeriv.cut (spec := T) rfl d₁ hstep
  have h2 : Proves T ⟨{E} + Γ, 0 + Δ⟩ :=
    contract_pair_suc 0 Δ (contract_pair_ant {E} Γ
      ⟨by simpa [add_comm, add_left_comm, add_assoc] using TFODeriv.cut (spec := T) rfl h1 d₂⟩)
  simpa only [Multiset.singleton_add, zero_add] using h2

/-- **Theorem 5** (`main.tex`, line 1107): derivability of `(:⇒)_1` in `GPCI` extended with
`nfTennantAxioms`. -/
theorem gpci_nfTennantAxioms_derives_nfTennantL1 {memPred : P} {hmem : ar memPred = 2}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨memAtom memPred hmem (.param b) t ::ₘ Γ, Δ⟩) :
    Proves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩ := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  rcases gpci_nfTennantAxioms_abs_param x b htφ hstrat with ⟨_, habs2⟩
  rcases leibniz_law_both (spec := T) (Or.inl rfl) rfl 0 t (.tfo x φ) ht htφ
    (memAtom memPred hmem (.param b) (.bvar 0)) with ⟨_, ⟨hll2⟩⟩
  simp only [instBVarFormula_memAtom, instBVarTerm, ↓reduceIte] at hll2
  rw [Multiset.pair_comm] at hll2
  have h1 : TFODeriv T ⟨Γ, memAtom memPred hmem (.param b) (.tfo x φ) ::ₘ Δ⟩ := by
    simpa [add_comm Δ, Multiset.singleton_add] using TFODeriv.cut (spec := T) rfl d₁ habs2
  exact gpci_nfTennant_cut_steps h1 hll2 d₂

/-- **Theorem 5** (`main.tex`, line 1107): derivability of `(:⇒)_2` in `GPCI` extended with
`nfTennantAxioms`. -/
theorem gpci_nfTennantAxioms_derives_nfTennantL2 {memPred : P} {hmem : ar memPred = 2}
    (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, memAtom memPred hmem (.param b) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩) :
    Proves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩ := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  rcases gpci_nfTennantAxioms_abs_param x b htφ hstrat with ⟨habs1, _⟩
  rcases leibniz_law_both (spec := T) (Or.inl rfl) rfl 0 t (.tfo x φ) ht htφ
    (memAtom memPred hmem (.param b) (.bvar 0)) with ⟨⟨hll1⟩, _⟩
  simp only [instBVarFormula_memAtom, instBVarTerm, ↓reduceIte] at hll1
  rw [Multiset.pair_comm] at hll1
  have h2 : TFODeriv T ⟨memAtom memPred hmem (.param b) (.tfo x φ) ::ₘ Γ, Δ⟩ := by
    simpa only [Multiset.singleton_add, zero_add] using TFODeriv.cut (spec := T) rfl habs1 d₂
  exact gpci_nfTennant_cut_steps d₁ hll1 h2

/-- **Theorem 5** (`main.tex`, line 1107): derivability of `(2LL')` in `GPCI` extended with
`nfTennantAxioms`. -/
def gpci_nfTennantAxioms_derives_twoLLPrime {memPred : P} {hmem : ar memPred = 2}
    (x : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (args : Fin (ar memPred) → TFOTerm P ar) {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, .eq t t' ::ₘ Δ⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, instBVarFormula x t (.pred memPred args) ::ₘ Δ⟩) :
    TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, instBVarFormula x t' (.pred memPred args) ::ₘ Δ⟩ :=
  .twoLL rfl x t t' ht ht' (isAtomic_pred _ _) d₁ d₂

/-- **Theorem 5** (`main.tex`, line 1107): derivability of `(3LL')` in `GPCI` extended with
`nfTennantAxioms`. -/
theorem gpci_nfTennantAxioms_derives_threeLLPrime {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (ht'' : LocallyClosedTerm t'') {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, .eq t t' ::ₘ Δ⟩)
    (d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, .eq t t'' ::ₘ Δ⟩)
    (d₃ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨.eq t' t'' ::ₘ Γ, Δ⟩) :
    Proves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, Δ⟩ := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  rcases proves_symm_eq (spec := T) rfl rfl t t' ht ht' with ⟨dsym⟩
  rcases proves_trans_eq (spec := T) rfl t' t t'' ht ht'' with ⟨dtr⟩
  have h1 : TFODeriv T ⟨Γ, .eq t' t ::ₘ Δ⟩ := by
    simpa [add_comm Δ, Multiset.singleton_add] using TFODeriv.cut (spec := T) rfl d₁ dsym
  have h2 : TFODeriv T ⟨.eq t t'' ::ₘ Γ, .eq t' t'' ::ₘ Δ⟩ := by
    simpa [add_comm Γ, add_comm Δ, Multiset.singleton_add] using
      TFODeriv.cut (spec := T) rfl h1 dtr
  have h3 : TFODeriv T ⟨Γ + Γ, .eq t' t'' ::ₘ (Δ + Δ)⟩ := by
    simpa [Multiset.add_cons, add_comm Δ, add_left_comm] using TFODeriv.cut (spec := T) rfl d₂ h2
  exact contract_triple_suc Δ (contract_triple_ant Γ
    ⟨by simpa [add_assoc] using TFODeriv.cut (spec := T) rfl h3 d₃⟩)

/-- **Theorem 5** (`main.tex`, line 1107): every sequent provable in `GTNF` is provable in
`GPCI` extended with `nfTennantAxioms`. -/
theorem gtnf_sub_gpci_nfTennantAxioms {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (h : Proves (GTNF memPred hmem) s) :
    Proves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) s :=
  PureClassNFTranslation.proves
    (spec₁ := GTNF memPred hmem)
    (spec₂ := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
    { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
      hasRef_imp := (fun _ ↦ rfl), has2LL_imp := (fun h ↦ by cases h),
      onExtraAx := (fun h ↦ False.elim h),
      onQuineEqR := (fun _ h ↦ by cases h), onQuineEqL := (fun _ h ↦ by cases h),
      onNFAbsL := (fun _ h ↦ by cases h), onNFAbsR := (fun _ h ↦ by cases h),
      onThreeLL := (fun _ h ↦ by cases h),
      onNFTennantR := fun hn _ x a t ht _ htφ hs _ _ hf ⟨d₁⟩ ⟨d₂⟩ ↦ by
        cases hn
        exact ⟨gpci_nfTennantAxioms_derives_nfTennantR x a t ht htφ hs hf d₁ d₂⟩,
      onNFTennantL1 := fun hn _ x b t ht _ htφ hs _ _ ⟨d₁⟩ ⟨d₂⟩ ↦ by
        cases hn
        exact gpci_nfTennantAxioms_derives_nfTennantL1 x b t ht htφ hs d₁ d₂,
      onNFTennantL2 := fun hn _ x b t ht _ htφ hs _ _ ⟨d₁⟩ ⟨d₂⟩ ↦ by
        cases hn
        exact gpci_nfTennantAxioms_derives_nfTennantL2 x b t ht htφ hs d₁ d₂,
      onTwoLLPrime := fun hn _ x t t' ht ht' args _ _ ⟨d₁⟩ ⟨d₂⟩ ↦ by
        cases hn
        exact ⟨gpci_nfTennantAxioms_derives_twoLLPrime x t t' ht ht' args d₁ d₂⟩,
      onThreeLLPrime := fun _ t t' t'' ht ht' ht'' _ _ ⟨d₁⟩ ⟨d₂⟩ ⟨d₃⟩ ↦
        gpci_nfTennantAxioms_derives_threeLLPrime t t' t'' ht ht' ht'' d₁ d₂ d₃,
      onTwoLLDoublePrime := (fun _ h ↦ by cases h), onTrRule := (fun h ↦ by cases h),
      onERule := (fun h ↦ by cases h), onThreeLLPrimeRestricted := (fun h ↦ by cases h) } h

/-- Side condition for equality instances of `(2LL)` derivable via `(Ref) + (3LL')`: each
argument is either the substituted bound variable `bvar x` or locally closed. -/
def IsTopLevelBVar (x : ℕ) (s : TFOTerm P ar) : Prop :=
  s = .bvar x ∨ LocallyClosedTerm s

/-- Predicate holding on a `TFODeriv` when every `(2LL)` step on an identity atom replaces only
top-level bound variables (`IsTopLevelBVar`), matching `(Ref) + (3LL')`. -/
def ValidNFTwoLL {spec : CalcSpec P ar} : {s : Sequent P ar} → TFODeriv spec s → Prop
  | _, .cut _ d₁ d₂ | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂
  | _, .iffL d₁ d₂ | _, .iffR d₁ d₂ => ValidNFTwoLL d₁ ∧ ValidNFTwoLL d₂
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allL _ _ _ _ _ d | _, .allR _ _ _ _ d | _, .exL _ _ _ _ d
  | _, .exR _ _ _ _ _ d | _, .ref _ _ _ d => ValidNFTwoLL d
  | _, @TFODeriv.twoLL _ _ _ _ x _ _ _ _ φ _ _ _ d₁ d₂ =>
      (match φ with
      | .eq s₁ s₂ => IsTopLevelBVar x s₁ ∧ IsTopLevelBVar x s₂
      | _ => True) ∧ ValidNFTwoLL d₁ ∧ ValidNFTwoLL d₂
  | _, _ => True

private theorem validNFTwoLL_castAnt {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (h : Γ₁ = Γ₂) {d : TFODeriv spec ⟨Γ₁, Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.castAnt h d) := by
  subst h; exact hd

private theorem validNFTwoLL_castSuc {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (h : Δ₁ = Δ₂) {d : TFODeriv spec ⟨Γ, Δ₁⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.castSuc h d) := by
  subst h; exact hd

private theorem validNFTwoLL_cut {spec : CalcSpec P ar} {hcut : spec.allowCut = true}
    {φ : TFOFormula P ar} {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩} {d₂ : TFODeriv spec ⟨φ ::ₘ Γ', Δ'⟩}
    (hd₁ : ValidNFTwoLL d₁) (hd₂ : ValidNFTwoLL d₂) :
    ValidNFTwoLL (TFODeriv.cut hcut d₁ d₂) := ⟨hd₁, hd₂⟩

private theorem validNFTwoLL_weakL {spec : CalcSpec P ar} (φ : TFOFormula P ar)
    {Γ Δ : Multiset (TFOFormula P ar)} {d : TFODeriv spec ⟨Γ, Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.weakL φ d) := hd

private theorem validNFTwoLL_weakR {spec : CalcSpec P ar} (φ : TFOFormula P ar)
    {Γ Δ : Multiset (TFOFormula P ar)} {d : TFODeriv spec ⟨Γ, Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.weakR φ d) := hd

private theorem validNFTwoLL_impL {spec : CalcSpec P ar} {φ ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} {d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩}
    {d₂ : TFODeriv spec ⟨ψ ::ₘ Γ, Δ⟩} (hd₁ : ValidNFTwoLL d₁) (hd₂ : ValidNFTwoLL d₂) :
    ValidNFTwoLL (TFODeriv.impL d₁ d₂) := ⟨hd₁, hd₂⟩

private theorem validNFTwoLL_iffR {spec : CalcSpec P ar} {φ ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} {d₁ : TFODeriv spec ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩}
    {d₂ : TFODeriv spec ⟨ψ ::ₘ Γ, φ ::ₘ Δ⟩} (hd₁ : ValidNFTwoLL d₁) (hd₂ : ValidNFTwoLL d₂) :
    ValidNFTwoLL (TFODeriv.iffR d₁ d₂) := ⟨hd₁, hd₂⟩

private theorem validNFTwoLL_allL {spec : CalcSpec P ar} {hclass : spec.freeLogic = false}
    {x : ℕ} {t : TFOTerm P ar} {ht : LocallyClosedTerm t}
    {hp : spec.pureQuant = true → IsParamTerm t} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} {d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩}
    (hd : ValidNFTwoLL d) : ValidNFTwoLL (TFODeriv.allL hclass x t ht hp d) := hd

private theorem validNFTwoLL_allR {spec : CalcSpec P ar} {hclass : spec.freeLogic = false}
    {x a : ℕ} {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {hf : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ}
    {d : TFODeriv spec ⟨Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.allR hclass x a hf d) := hd

private theorem validNFTwoLL_ref {spec : CalcSpec P ar} {href : spec.hasRef = true}
    {t : TFOTerm P ar} {ht : LocallyClosedTerm t} {Γ Δ : Multiset (TFOFormula P ar)}
    {d : TFODeriv spec ⟨.eq t t ::ₘ Γ, Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.ref href t ht d) := hd

private theorem validNFTwoLL_ax {spec : CalcSpec P ar} (φ : TFOFormula P ar)
    (Γ Δ : Multiset (TFOFormula P ar)) :
    ValidNFTwoLL (TFODeriv.ax (spec := spec) φ Γ Δ) := trivial

private theorem validNFTwoLL_extraAx {spec : CalcSpec P ar} {s : Sequent P ar}
    (hs : s ∈ spec.extraAxioms) :
    ValidNFTwoLL (TFODeriv.extraAx (spec := spec) hs) := trivial

private theorem validNFTwoLL_iffL {spec : CalcSpec P ar} {φ ψ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} {d₁ : TFODeriv spec ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩}
    {d₂ : TFODeriv spec ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩} (hd₁ : ValidNFTwoLL d₁) (hd₂ : ValidNFTwoLL d₂) :
    ValidNFTwoLL (TFODeriv.iffL d₁ d₂) := ⟨hd₁, hd₂⟩

private theorem validNFTwoLL_abs_param {memPred : P} {hmem : ar memPred = 2}
    (x b : ℕ) {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) :
    ValidNFTwoLL (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem)
        x b ht hstrat).1 ∧
      ValidNFTwoLL (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem)
        x b ht hstrat).2 := by
  unfold gpci_nfTennantAxioms_abs_param
  dsimp only
  constructor <;>
    exact validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut
      (validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut
        (validNFTwoLL_extraAx _)
        (validNFTwoLL_allL (validNFTwoLL_castAnt _ (validNFTwoLL_ax _ _ _))))))
      (by first
        | exact validNFTwoLL_iffL (validNFTwoLL_ax _ _ _)
            (validNFTwoLL_castAnt _ (validNFTwoLL_ax _ _ _))
        | exact validNFTwoLL_iffL (validNFTwoLL_castSuc _ (validNFTwoLL_ax _ _ _))
            (validNFTwoLL_ax _ _ _))))

private theorem contract_pair_ant_valid {spec : CalcSpec P ar}
    (Γ Ξ : Multiset (TFOFormula P ar)) {Θ : Multiset (TFOFormula P ar)}
    (h : ∃ d : TFODeriv spec ⟨Ξ + (Γ + Ξ), Θ⟩, ValidNFTwoLL d) :
    ∃ d : TFODeriv spec ⟨Γ + Ξ, Θ⟩, ValidNFTwoLL d := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty =>
    rcases h with ⟨d, hd⟩; exact ⟨TFODeriv.castAnt (by simp) d, validNFTwoLL_castAnt _ hd⟩
  | cons ψ l ih =>
    rcases h with ⟨d, hd⟩
    have hseq : (ψ ::ₘ l) + (Γ + (ψ ::ₘ l)) = ψ ::ₘ ψ ::ₘ (l + (Γ + l)) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    have hcontr : ValidNFTwoLL (TFODeriv.contrL ψ (TFODeriv.castAnt hseq d)) :=
      validNFTwoLL_castAnt hseq hd
    rcases ih (ψ ::ₘ Γ) ⟨TFODeriv.castAnt (by simp only [Multiset.cons_add, Multiset.add_cons])
        (TFODeriv.contrL ψ (TFODeriv.castAnt hseq d)),
        validNFTwoLL_castAnt _ hcontr⟩ with ⟨d', hd'⟩
    have hseq₂ : (ψ ::ₘ Γ) + l = Γ + (ψ ::ₘ l) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    exact ⟨TFODeriv.castAnt hseq₂ d', validNFTwoLL_castAnt hseq₂ hd'⟩

private theorem contract_pair_suc_valid {spec : CalcSpec P ar}
    (Δ Θ : Multiset (TFOFormula P ar)) {Ξ : Multiset (TFOFormula P ar)}
    (h : ∃ d : TFODeriv spec ⟨Ξ, Θ + (Δ + Θ)⟩, ValidNFTwoLL d) :
    ∃ d : TFODeriv spec ⟨Ξ, Δ + Θ⟩, ValidNFTwoLL d := by
  induction Θ using Multiset.induction_on generalizing Δ with
  | empty =>
    rcases h with ⟨d, hd⟩; exact ⟨TFODeriv.castSuc (by simp) d, validNFTwoLL_castSuc _ hd⟩
  | cons ψ l ih =>
    rcases h with ⟨d, hd⟩
    have hseq : (ψ ::ₘ l) + (Δ + (ψ ::ₘ l)) = ψ ::ₘ ψ ::ₘ (l + (Δ + l)) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    have hcontr : ValidNFTwoLL (TFODeriv.contrR ψ (TFODeriv.castSuc hseq d)) :=
      validNFTwoLL_castSuc hseq hd
    rcases ih (ψ ::ₘ Δ) ⟨TFODeriv.castSuc (by simp only [Multiset.cons_add, Multiset.add_cons])
        (TFODeriv.contrR ψ (TFODeriv.castSuc hseq d)),
        validNFTwoLL_castSuc _ hcontr⟩ with ⟨d', hd'⟩
    have hseq₂ : (ψ ::ₘ Δ) + l = Δ + (ψ ::ₘ l) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    exact ⟨TFODeriv.castSuc hseq₂ d', validNFTwoLL_castSuc hseq₂ hd'⟩

private theorem contract_triple_ant_valid {spec : CalcSpec P ar}
    (Ξ : Multiset (TFOFormula P ar)) {Θ : Multiset (TFOFormula P ar)}
    (h : ∃ d : TFODeriv spec ⟨Ξ + (Ξ + Ξ), Θ⟩, ValidNFTwoLL d) :
    ∃ d : TFODeriv spec ⟨Ξ, Θ⟩, ValidNFTwoLL d := by
  rcases h with ⟨d, hd⟩
  have h1 : ∃ d' : TFODeriv spec ⟨Ξ + ((0 + Ξ) + Ξ), Θ⟩, ValidNFTwoLL d' :=
    ⟨TFODeriv.castAnt (by simp only [zero_add]) d, validNFTwoLL_castAnt _ hd⟩
  rcases contract_pair_ant_valid (0 + Ξ) Ξ h1 with ⟨d₂, hd₂⟩
  have h2 : ∃ d' : TFODeriv spec ⟨Ξ + (0 + Ξ), Θ⟩, ValidNFTwoLL d' :=
    ⟨TFODeriv.castAnt (by simp only [zero_add]) d₂, validNFTwoLL_castAnt _ hd₂⟩
  rcases contract_pair_ant_valid 0 Ξ h2 with ⟨d₃, hd₃⟩
  exact ⟨TFODeriv.castAnt (zero_add Ξ) d₃, validNFTwoLL_castAnt _ hd₃⟩

private theorem contract_triple_suc_valid {spec : CalcSpec P ar}
    (Θ : Multiset (TFOFormula P ar)) {Ξ : Multiset (TFOFormula P ar)}
    (h : ∃ d : TFODeriv spec ⟨Ξ, Θ + (Θ + Θ)⟩, ValidNFTwoLL d) :
    ∃ d : TFODeriv spec ⟨Ξ, Θ⟩, ValidNFTwoLL d := by
  rcases contract_pair_suc_valid Θ Θ h with ⟨d₂, hd₂⟩
  have h2 : ∃ d' : TFODeriv spec ⟨Ξ, Θ + (0 + Θ)⟩, ValidNFTwoLL d' :=
    ⟨TFODeriv.castSuc (by simp only [zero_add]) d₂, validNFTwoLL_castSuc _ hd₂⟩
  rcases contract_pair_suc_valid 0 Θ h2 with ⟨d₃, hd₃⟩
  exact ⟨TFODeriv.castSuc (zero_add Θ) d₃, validNFTwoLL_castSuc _ hd₃⟩

private theorem gpci_nfTennant_cut_steps_valid {memPred : P} {hmem : ar memPred = 2}
    {E M B : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, M ::ₘ Δ⟩}
    (hd₁ : ValidNFTwoLL d₁)
    {hstep : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨M ::ₘ E ::ₘ 0, B ::ₘ 0⟩}
    (hhstep : ValidNFTwoLL hstep)
    {d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨B ::ₘ Γ, Δ⟩}
    (hd₂ : ValidNFTwoLL d₂) :
    ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨E ::ₘ Γ, Δ⟩,
      ValidNFTwoLL d := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let c1 : TFODeriv T ⟨Γ + (E ::ₘ 0), Δ + (B ::ₘ 0)⟩ := TFODeriv.cut (spec := T) rfl d₁ hstep
  have h1eqA : Γ + (E ::ₘ 0) = Γ + {E} := rfl
  have h1eqS : Δ + (B ::ₘ 0) = B ::ₘ Δ := by simp [add_comm Δ]
  let d1' := TFODeriv.castSuc h1eqS (TFODeriv.castAnt h1eqA c1)
  have hd1' : ValidNFTwoLL d1' :=
    validNFTwoLL_castSuc _ (validNFTwoLL_castAnt _ (validNFTwoLL_cut hd₁ hhstep))
  let c2 : TFODeriv T ⟨(Γ + {E}) + Γ, Δ + Δ⟩ := TFODeriv.cut (spec := T) rfl d1' d₂
  have h2eqA : (Γ + {E}) + Γ = Γ + ({E} + Γ) := by ac_rfl
  have h2eqS : Δ + Δ = Δ + (0 + Δ) := by simp only [zero_add]
  have hstep2 : ∃ d : TFODeriv T ⟨{E} + Γ, 0 + Δ⟩, ValidNFTwoLL d :=
    contract_pair_suc_valid 0 Δ (contract_pair_ant_valid {E} Γ
      ⟨TFODeriv.castSuc h2eqS (TFODeriv.castAnt h2eqA c2),
        validNFTwoLL_castSuc _ (validNFTwoLL_castAnt _ (validNFTwoLL_cut hd1' hd₂))⟩)
  rcases hstep2 with ⟨dres, hdres⟩
  exact ⟨TFODeriv.castSuc (zero_add Δ) (TFODeriv.castAnt (Multiset.singleton_add E Γ) dres),
    validNFTwoLL_castSuc _ (validNFTwoLL_castAnt _ hdres)⟩

private theorem gpci_symm_eq_valid {spec : CalcSpec P ar}
    (href : spec.hasRef = true) (h2ll : spec.has2LL = true)
    (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) :
    ∃ d : TFODeriv spec ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩, ValidNFTwoLL d := by
  have hx : (0 : ℕ) ∉ freeBVarsTerm t₁ := by rw [ht₁]; simp
  have h1 : instBVarFormula 0 t₁ (.eq (.bvar 0) t₁) = .eq t₁ t₁ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hx]
  have h2 : instBVarFormula 0 t₂ (.eq (.bvar 0) t₁) = .eq t₂ t₁ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hx]
  let d₂ : TFODeriv spec ⟨{.eq t₁ t₂}, instBVarFormula 0 t₁ (.eq (.bvar 0) t₁) ::ₘ 0⟩ :=
    TFODeriv.castSuc (by rw [h1])
      (.weakL (.eq t₁ t₂) (.ref href t₁ ht₁ (.ax (.eq t₁ t₁) 0 0)))
  let d₃ := TFODeriv.twoLL h2ll 0 t₁ t₂ ht₁ ht₂ (isAtomic_eq _ _) (.ax (.eq t₁ t₂) 0 0) d₂
  have hd₂ : ValidNFTwoLL d₂ :=
    validNFTwoLL_castSuc _ (validNFTwoLL_weakL _ (validNFTwoLL_ref trivial))
  have hd₃ : ValidNFTwoLL d₃ := by
    dsimp only [ValidNFTwoLL, d₃]
    exact ⟨⟨Or.inl rfl, Or.inr ht₁⟩, trivial, hd₂⟩
  exact ⟨TFODeriv.castSuc (by rw [h2]; rfl) d₃, validNFTwoLL_castSuc _ hd₃⟩

private theorem gpci_trans_eq_valid {spec : CalcSpec P ar} (h2ll : spec.has2LL = true)
    (t₁ t₂ t₃ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁)
    (ht₂ : LocallyClosedTerm t₂) (ht₃ : LocallyClosedTerm t₃) :
    ∃ d : TFODeriv spec ⟨{.eq t₁ t₂, .eq t₂ t₃}, {.eq t₁ t₃}⟩, ValidNFTwoLL d := by
  have hx : (0 : ℕ) ∉ freeBVarsTerm t₁ := by rw [ht₁]; simp
  have h1 : instBVarFormula 0 t₂ (.eq t₁ (.bvar 0)) = .eq t₁ t₂ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hx]
  have h2 : instBVarFormula 0 t₃ (.eq t₁ (.bvar 0)) = .eq t₁ t₃ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hx]
  let d₁ : TFODeriv spec ⟨{.eq t₁ t₂, .eq t₂ t₃}, .eq t₂ t₃ ::ₘ 0⟩ :=
    TFODeriv.castAnt (Multiset.pair_comm _ _) (.ax (.eq t₂ t₃) {.eq t₁ t₂} 0)
  let d₂ : TFODeriv spec
      ⟨{.eq t₁ t₂, .eq t₂ t₃}, instBVarFormula 0 t₂ (.eq t₁ (.bvar 0)) ::ₘ 0⟩ :=
    TFODeriv.castSuc (by rw [h1]) (.ax (.eq t₁ t₂) {.eq t₂ t₃} 0)
  let d₃ := TFODeriv.twoLL h2ll 0 t₂ t₃ ht₂ ht₃ (isAtomic_eq _ _) d₁ d₂
  have hd₃ : ValidNFTwoLL d₃ := by
    dsimp only [ValidNFTwoLL, d₃]
    exact ⟨⟨Or.inr ht₁, Or.inl rfl⟩,
      validNFTwoLL_castAnt _ trivial, validNFTwoLL_castSuc _ trivial⟩
  exact ⟨TFODeriv.castSuc (by rw [h2]; rfl) d₃, validNFTwoLL_castSuc _ hd₃⟩

private theorem gpci_mem_leibniz_valid {memPred : P} {hmem : ar memPred = 2}
    (b : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) :
    (∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
        ⟨{.eq t₁ t₂, memAtom memPred hmem (.param b) t₁}, {memAtom memPred hmem (.param b) t₂}⟩,
        ValidNFTwoLL d) ∧
      (∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
        ⟨{.eq t₁ t₂, memAtom memPred hmem (.param b) t₂}, {memAtom memPred hmem (.param b) t₁}⟩,
        ValidNFTwoLL d) := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let φ : TFOFormula P ar := memAtom memPred hmem (.param b) (.bvar 0)
  have hfwd : instBVarFormula 0 t₁ φ = memAtom memPred hmem (.param b) t₁ := by
    simp [φ, instBVarFormula_memAtom, instBVarTerm]
  have hbwd : instBVarFormula 0 t₂ φ = memAtom memPred hmem (.param b) t₂ := by
    simp [φ, instBVarFormula_memAtom, instBVarTerm]
  let dfwd_raw : TFODeriv T
      ⟨{.eq t₁ t₂, memAtom memPred hmem (.param b) t₁}, instBVarFormula 0 t₂ φ ::ₘ 0⟩ :=
    .twoLL (φ := φ) rfl 0 t₁ t₂ ht₁ ht₂ (isAtomic_pred _ _) (.ax (.eq t₁ t₂) _ 0)
      (TFODeriv.castSuc (by rw [hfwd]) (TFODeriv.castAnt (Multiset.pair_comm _ _)
        (.ax (memAtom memPred hmem (.param b) t₁) _ 0)))
  have hdfwd : ValidNFTwoLL dfwd_raw := by
    dsimp only [ValidNFTwoLL, dfwd_raw]
    exact ⟨trivial, trivial, validNFTwoLL_castSuc _ (validNFTwoLL_castAnt _ trivial)⟩
  rcases gpci_symm_eq_valid (spec := T) rfl rfl t₁ t₂ ht₁ ht₂ with ⟨dsym, hdsym⟩
  let dbwd_raw : TFODeriv T
      ⟨{.eq t₁ t₂, memAtom memPred hmem (.param b) t₂}, instBVarFormula 0 t₁ φ ::ₘ 0⟩ :=
    .twoLL (φ := φ) rfl 0 t₂ t₁ ht₂ ht₁ (isAtomic_pred _ _)
      (TFODeriv.castAnt (Multiset.pair_comm _ _)
        (.weakL (memAtom memPred hmem (.param b) t₂) dsym))
      (TFODeriv.castSuc (by rw [hbwd]) (TFODeriv.castAnt (Multiset.pair_comm _ _)
        (.ax (memAtom memPred hmem (.param b) t₂) _ 0)))
  have hdbwd : ValidNFTwoLL dbwd_raw := by
    dsimp only [ValidNFTwoLL, dbwd_raw]
    exact ⟨trivial, validNFTwoLL_castAnt _ hdsym,
      validNFTwoLL_castSuc _ (validNFTwoLL_castAnt _ trivial)⟩
  exact ⟨⟨TFODeriv.castSuc (by rw [hbwd]; rfl) dfwd_raw, validNFTwoLL_castSuc _ hdfwd⟩,
    ⟨TFODeriv.castSuc (by rw [hfwd]; rfl) dbwd_raw, validNFTwoLL_castSuc _ hdbwd⟩⟩

private theorem gpci_nfTennantAxioms_derives_nfTennantL1_valid {memPred : P}
    {hmem : ar memPred = 2} (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩}
    (hd₁ : ValidNFTwoLL d₁)
    {d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨memAtom memPred hmem (.param b) t ::ₘ Γ, Δ⟩}
    (hd₂ : ValidNFTwoLL d₂) :
    ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, ValidNFTwoLL d := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let habs2 := (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem) x b htφ hstrat).2
  have hhabs2 : ValidNFTwoLL habs2 := (validNFTwoLL_abs_param x b htφ hstrat).2
  rcases gpci_mem_leibniz_valid b t (.tfo x φ) ht htφ with ⟨_, ⟨hll2, hhll2⟩⟩
  let h1raw := TFODeriv.cut (spec := T) rfl d₁ habs2
  let h1 : TFODeriv T ⟨Γ, memAtom memPred hmem (.param b) (.tfo x φ) ::ₘ Δ⟩ :=
    TFODeriv.castAnt (add_zero Γ)
      (TFODeriv.castSuc (by simp [add_comm Δ, Multiset.singleton_add]) h1raw)
  have hh1 : ValidNFTwoLL h1 :=
    validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hd₁ hhabs2))
  exact gpci_nfTennant_cut_steps_valid hh1 (validNFTwoLL_castAnt (Multiset.pair_comm _ _) hhll2)
    hd₂

private theorem gpci_nfTennantAxioms_derives_nfTennantL2_valid {memPred : P}
    {hmem : ar memPred = 2} (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨Γ, memAtom memPred hmem (.param b) t ::ₘ Δ⟩}
    (hd₁ : ValidNFTwoLL d₁)
    {d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩}
    (hd₂ : ValidNFTwoLL d₂) :
    ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩, ValidNFTwoLL d := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  let habs1 := (gpci_nfTennantAxioms_abs_param (memPred := memPred) (hmem := hmem) x b htφ hstrat).1
  have hhabs1 : ValidNFTwoLL habs1 := (validNFTwoLL_abs_param x b htφ hstrat).1
  rcases gpci_mem_leibniz_valid b t (.tfo x φ) ht htφ with ⟨⟨hll1, hhll1⟩, _⟩
  let h2raw := TFODeriv.cut (spec := T) rfl habs1 d₂
  let h2 : TFODeriv T ⟨memAtom memPred hmem (.param b) (.tfo x φ) ::ₘ Γ, Δ⟩ :=
    TFODeriv.castAnt (by simp only [Multiset.singleton_add]) (TFODeriv.castSuc (zero_add Δ) h2raw)
  have hh2 : ValidNFTwoLL h2 :=
    validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hhabs1 hd₂))
  exact gpci_nfTennant_cut_steps_valid hd₁ (validNFTwoLL_castAnt (Multiset.pair_comm _ _) hhll1)
    hh2

private theorem gpci_nfTennantAxioms_derives_threeLLPrime_valid {memPred : P}
    {hmem : ar memPred = 2} (t t' t'' : TFOTerm P ar)
    (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'')
    {Γ Δ : Multiset (TFOFormula P ar)}
    {d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, .eq t t' ::ₘ Δ⟩}
    (hd₁ : ValidNFTwoLL d₁)
    {d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, .eq t t'' ::ₘ Δ⟩}
    (hd₂ : ValidNFTwoLL d₂)
    {d₃ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨.eq t' t'' ::ₘ Γ, Δ⟩}
    (hd₃ : ValidNFTwoLL d₃) :
    ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) ⟨Γ, Δ⟩,
      ValidNFTwoLL d := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  rcases gpci_symm_eq_valid (spec := T) rfl rfl t t' ht ht' with ⟨dsym, hdsym⟩
  rcases gpci_trans_eq_valid (spec := T) rfl t' t t'' ht' ht ht'' with ⟨dtr, hdtr⟩
  let h1 : TFODeriv T ⟨Γ, .eq t' t ::ₘ Δ⟩ :=
    TFODeriv.castAnt (add_zero Γ)
      (TFODeriv.castSuc (by simp [add_comm Δ, Multiset.singleton_add])
        (TFODeriv.cut (spec := T) rfl d₁ dsym))
  have hh1 : ValidNFTwoLL h1 :=
    validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hd₁ hdsym))
  let h2 : TFODeriv T ⟨.eq t t'' ::ₘ Γ, .eq t' t'' ::ₘ Δ⟩ :=
    TFODeriv.castAnt (by simp [add_comm Γ, Multiset.singleton_add])
      (TFODeriv.castSuc (by simp [add_comm Δ, Multiset.singleton_add])
        (TFODeriv.cut (spec := T) rfl h1 dtr))
  have hh2 : ValidNFTwoLL h2 :=
    validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hh1 hdtr))
  let h3 : TFODeriv T ⟨Γ + Γ, .eq t' t'' ::ₘ (Δ + Δ)⟩ :=
    TFODeriv.castSuc (by simp [add_comm Δ]) (TFODeriv.cut (spec := T) rfl d₂ h2)
  have hh3 : ValidNFTwoLL h3 := validNFTwoLL_castSuc _ (validNFTwoLL_cut hd₂ hh2)
  let h4 := TFODeriv.cut (spec := T) rfl h3 d₃
  exact contract_triple_suc_valid Δ (contract_triple_ant_valid Γ
    ⟨TFODeriv.castAnt (by simp [add_assoc]) (TFODeriv.castSuc (by simp [add_assoc]) h4),
      validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hh3 hd₃))⟩)

private theorem validNFTwoLL_derives_nfTennantR {memPred : P} {hmem : ar memPred = 2}
    (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
    {d₁ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨instBVarFormula x (.param a) φ ::ₘ Γ, memAtom memPred hmem (.param a) t ::ₘ Δ⟩}
    (hd₁ : ValidNFTwoLL d₁)
    {d₂ : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      ⟨memAtom memPred hmem (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩}
    (hd₂ : ValidNFTwoLL d₂) :
    ValidNFTwoLL (gpci_nfTennantAxioms_derives_nfTennantR x a t ht htφ hstrat hfresh d₁ d₂) := by
  have habs := validNFTwoLL_abs_param (memPred := memPred) (hmem := hmem) x a htφ hstrat
  unfold gpci_nfTennantAxioms_derives_nfTennantR
  dsimp only
  exact validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut trivial
    (validNFTwoLL_castAnt _ (validNFTwoLL_impL (validNFTwoLL_castSuc _ (validNFTwoLL_weakR _
      (validNFTwoLL_allR (validNFTwoLL_castSuc _ (validNFTwoLL_iffR
        (validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut hd₂ habs.2)))
        (validNFTwoLL_castAnt _ (validNFTwoLL_castSuc _ (validNFTwoLL_cut habs.1 hd₁))))))))
      trivial))))

/-- **Theorem 5** (`main.tex`, line 1107): every `GTNF`-provable sequent admits a `ValidNFTwoLL`
derivation in `GPCI` extended with `nfTennantAxioms`. -/
theorem gtnf_sub_gpci_nfTennantAxioms_valid {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (h : Proves (GTNF memPred hmem) s) :
    ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) s, ValidNFTwoLL d := by
  let T := GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}
  rcases h with ⟨d⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ, trivial⟩
  | extraAx hs => cases hs
  | cut _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩
    exact ⟨.cut (spec := T) rfl d₁' d₂', validNFTwoLL_cut hd₁' hd₂'⟩
  | weakL φ _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.weakL φ d', hd'⟩
  | weakR φ _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.weakR φ d', hd'⟩
  | contrL φ _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.contrL φ d', hd'⟩
  | contrR φ _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.contrR φ d', hd'⟩
  | negL _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.negL d', hd'⟩
  | negR _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.negR d', hd'⟩
  | andL _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.andL d', hd'⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; exact ⟨.andR d₁' d₂', hd₁', hd₂'⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; exact ⟨.orL d₁' d₂', hd₁', hd₂'⟩
  | orR _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.orR d', hd'⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; exact ⟨.impL d₁' d₂', hd₁', hd₂'⟩
  | impR _ ih => rcases ih with ⟨d', hd'⟩; exact ⟨.impR d', hd'⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; exact ⟨.iffL d₁' d₂', hd₁', hd₂'⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; exact ⟨.iffR d₁' d₂', hd₁', hd₂'⟩
  | allL _ x t ht hp _ ih =>
    rcases ih with ⟨d', hd'⟩
    exact ⟨.allL (spec := T) rfl x t ht (fun _ ↦ hp rfl) d', hd'⟩
  | allR _ x a hf _ ih =>
    rcases ih with ⟨d', hd'⟩; exact ⟨.allR (spec := T) rfl x a hf d', hd'⟩
  | exL _ x a hf _ ih =>
    rcases ih with ⟨d', hd'⟩; exact ⟨.exL (spec := T) rfl x a hf d', hd'⟩
  | exR _ x t ht hp _ ih =>
    rcases ih with ⟨d', hd'⟩
    exact ⟨.exR (spec := T) rfl x t ht (fun _ ↦ hp rfl) d', hd'⟩
  | ref _ t ht _ ih =>
    rcases ih with ⟨d', hd'⟩; exact ⟨.ref (spec := T) rfl t ht d', hd'⟩
  | nfTennantR hn _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
    cases hn
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩
    exact ⟨gpci_nfTennantAxioms_derives_nfTennantR x a t ht htφ hs hf d₁' d₂',
      validNFTwoLL_derives_nfTennantR x a t ht htφ hs hf hd₁' hd₂'⟩
  | nfTennantL1 hn _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hn
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩
    exact gpci_nfTennantAxioms_derives_nfTennantL1_valid x b t ht htφ hs hd₁' hd₂'
  | nfTennantL2 hn _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hn
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩
    exact gpci_nfTennantAxioms_derives_nfTennantL2_valid x b t ht htφ hs hd₁' hd₂'
  | twoLLPrime hn _ x t t' ht ht' args _ _ ih₁ ih₂ =>
    cases hn
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩
    exact ⟨gpci_nfTennantAxioms_derives_twoLLPrime x t t' ht ht' args d₁' d₂',
      by dsimp only [gpci_nfTennantAxioms_derives_twoLLPrime, ValidNFTwoLL]
         exact ⟨trivial, hd₁', hd₂'⟩⟩
  | threeLLPrime _ t t' t'' ht ht' ht'' _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨d₁', hd₁'⟩; rcases ih₂ with ⟨d₂', hd₂'⟩; rcases ih₃ with ⟨d₃', hd₃'⟩
    exact gpci_nfTennantAxioms_derives_threeLLPrime_valid t t' t'' ht ht' ht'' hd₁' hd₂' hd₃'
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLL h
  | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLDoublePrime _ h => cases h

/-- Every sequent provable in `GPC` extended with `nfTennantAxioms` is provable in `GTNF`. -/
theorem gpc_nfTennantAxioms_sub_gtnf {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar}
    (h : Proves (GPC.withAxioms {s | nfTennantAxioms memPred hmem s}) s) :
    Proves (GTNF memPred hmem) s :=
  PureClassNFTranslation.proves
    (spec₁ := GPC.withAxioms {s | nfTennantAxioms memPred hmem s})
    (spec₂ := GTNF memPred hmem)
    { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
      hasRef_imp := (fun _ ↦ rfl), has2LL_imp := (fun h ↦ by cases h),
      onExtraAx := (fun hs ↦ by
        rcases hs with h | hax
        · cases h
        · exact cutFreeToProves (gtnf_derives_nfTennantAxioms hax)),
      onQuineEqR := (fun _ h ↦ by cases h), onQuineEqL := (fun _ h ↦ by cases h),
      onNFAbsL := (fun _ h ↦ by cases h), onNFAbsR := (fun _ h ↦ by cases h),
      onThreeLL := (fun _ h ↦ by cases h), onNFTennantR := (fun _ h ↦ by cases h),
      onNFTennantL1 := (fun _ h ↦ by cases h), onNFTennantL2 := (fun _ h ↦ by cases h),
      onTwoLLPrime := (fun _ h ↦ by cases h), onThreeLLPrime := (fun h ↦ by cases h),
      onTwoLLDoublePrime := (fun _ h ↦ by cases h), onTrRule := (fun h ↦ by cases h),
      onERule := (fun h ↦ by cases h), onThreeLLPrimeRestricted := (fun h ↦ by cases h) } h

private theorem gtnf_twoLL_topLevel_eq_cutFree {memPred : P} {hmem : ar memPred = 2}
    {x : ℕ} {t₁ t₂ s₁ s₂ : TFOTerm P ar}
    (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (hs₁ : IsTopLevelBVar x s₁) (hs₂ : IsTopLevelBVar x s₂) :
    CutFreeProves (GTNF memPred hmem)
      ⟨{.eq t₁ t₂, instBVarFormula x t₁ (.eq s₁ s₂)},
        {instBVarFormula x t₂ (.eq s₁ s₂)}⟩ := by
  rcases hs₁ with rfl | hls₁ <;> rcases hs₂ with rfl | hls₂
  · simp only [instBVarFormula, instBVarTerm, ↓reduceIte]
    exact ⟨gtnf_refl_eq_cutFree t₂ ht₂ _ 0⟩
  · have hns₂ : x ∉ freeBVarsTerm s₂ := by rw [hls₂]; simp
    simp only [instBVarFormula, instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hns₂]
    exact ⟨.threeLLPrime rfl t₁ t₂ s₂ ht₁ ht₂ hls₂ (.ax _ _ _)
      (by rw [Multiset.pair_comm]; exact .ax _ _ _) (.ax _ _ 0)⟩
  · have hns₁ : x ∉ freeBVarsTerm s₁ := by rw [hls₁]; simp
    simp only [instBVarFormula, instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hns₁]
    refine ⟨.threeLLPrime rfl t₁ t₂ s₁ ht₁ ht₂ hls₁ (.ax _ _ _)
      (gtnf_symm_context s₁ t₁ hls₁ ht₁ (by rw [Multiset.pair_comm]; exact .ax _ _ _)) ?_⟩
    exact TFODeriv.castAnt
      (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      (.weakL (.eq t₁ t₂) (.weakL (.eq s₁ t₁) (gtnf_symm_eq_cutFree t₂ s₁ ht₂ hls₁)))
  · have hns₁ : x ∉ freeBVarsTerm s₁ := by rw [hls₁]; simp
    have hns₂ : x ∉ freeBVarsTerm s₂ := by rw [hls₂]; simp
    simp only [instBVarFormula, instBVarTerm_not_mem hns₁, instBVarTerm_not_mem hns₂]
    exact ⟨by rw [Multiset.pair_comm]; exact .ax _ _ 0⟩

/-- **Theorem 5** (`main.tex`, line 1107): every `ValidNFTwoLL` derivation in `GPCI` extended with
`nfTennantAxioms` (over a single-predicate NF signature `[Subsingleton P]`) embeds into `GTNF`. -/
theorem gpci_nfTennantAxioms_sub_gtnf [Subsingleton P] {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar}
    (h : ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) s, ValidNFTwoLL d) :
    Proves (GTNF memPred hmem) s := by
  let G := GTNF memPred hmem
  rcases h with ⟨d, hd⟩
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs =>
    rcases hs with h | hax
    · cases h
    · exact cutFreeToProves (gtnf_derives_nfTennantAxioms hax)
  | cut _ _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.cut (spec := G) rfl d₁' d₂'⟩
  | weakL φ _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.weakL φ d'⟩
  | weakR φ _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.weakR φ d'⟩
  | contrL φ _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.contrL φ d'⟩
  | contrR φ _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.contrR φ d'⟩
  | negL _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.negL d'⟩
  | negR _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.negR d'⟩
  | andL _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.andL d'⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.andR d₁' d₂'⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.orL d₁' d₂'⟩
  | orR _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.orR d'⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.impL d₁' d₂'⟩
  | impR _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.impR d'⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.iffL d₁' d₂'⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.iffR d₁' d₂'⟩
  | allL _ x t ht hp _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.allL (spec := G) rfl x t ht (fun _ ↦ hp rfl) d'⟩
  | allR _ x a hf _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.allR (spec := G) rfl x a hf d'⟩
  | exL _ x a hf _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.exL (spec := G) rfl x a hf d'⟩
  | exR _ x t ht hp _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.exR (spec := G) rfl x t ht (fun _ ↦ hp rfl) d'⟩
  | ref _ t ht _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.ref (spec := G) rfl t ht d'⟩
  | @twoLL _ x t₁ t₂ ht₁ ht₂ φ hatom _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ hd.2.1 with ⟨d₁'⟩; rcases ih₂ hd.2.2 with ⟨d₂'⟩
    cases φ with
    | pred p args =>
      have hp : p = memPred := Subsingleton.elim p memPred; subst hp
      exact ⟨.twoLLPrime rfl rfl x t₁ t₂ ht₁ ht₂ args d₁' d₂'⟩
    | eq s₁ s₂ =>
      rcases cutFreeToProves (gtnf_twoLL_topLevel_eq_cutFree ht₁ ht₂ hd.1.1 hd.1.2) with ⟨d0⟩
      exact cut_binary rfl d₁' d₂' d0
    | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ =>
      exact False.elim hatom
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | oneLL h | ext h
  | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h
  | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h | tennantClassR h
  | tennantClassL1 h | tennantClassL2 h | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h
  | threeLL h | nfTennantR h | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | threeLLPrime h
  | twoLLDoublePrime h | trRule h | eRule h | threeLLPrimeRestricted h => cases h

/-- **Theorem 5** (`main.tex`, line 1107): adequacy of `GTNF` relative to `GPCI` extended with
`nfTennantAxioms` (`ExtAx`, `extAxTfo`, and stratified `ABS`) over a single-predicate NF signature
(`[Subsingleton P]`) for derivations satisfying `ValidNFTwoLL` (see `README.md#formalization-notes`
§4 and separations
in `NFTSeparations` and `NFTIdentitySeparation`). -/
theorem gtnf_adequacy_iff [Subsingleton P] {memPred : P} {hmem : ar memPred = 2}
    (s : Sequent P ar) :
    Proves (GTNF memPred hmem) s ↔
      ∃ d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) s, ValidNFTwoLL d :=
  ⟨gtnf_sub_gpci_nfTennantAxioms_valid, gpci_nfTennantAxioms_sub_gtnf⟩

/-! ### Equivalence of `GTNF` and `GTNF'` (`main.tex` lines 1112–1175) -/

/-- Right-sided parameter equality replacement `Γ ⇒ Δ, t = b` and `Γ ⇒ Δ, t = c` to
`Γ ⇒ Δ, b = c` via `(2LL'')`. -/
def twoLLDoublePrime_eq_param {spec : CalcSpec P ar} {memPred : P} {hmem : ar memPred = 2}
    (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (h2 : spec.has2LLDoublePrime = true)
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (b c : ℕ) {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨Γ, .eq t (.param b) ::ₘ Δ⟩)
    (d₂ : TFODeriv spec ⟨Γ, .eq t (.param c) ::ₘ Δ⟩) :
    TFODeriv spec ⟨Γ, .eq (.param b) (.param c) ::ₘ Δ⟩ := by
  have h1 : instBVarFormula (P := P) (ar := ar) 0 t (.eq (.bvar 0) (.param c)) =
      .eq t (.param c) := by
    simp [instBVarFormula, instBVarTerm]
  have h2eq : instBVarFormula (P := P) (ar := ar) 0 (.param b) (.eq (.bvar 0) (.param c)) =
      .eq (.param b) (.param c) := by simp [instBVarFormula, instBVarTerm]
  rw [← h2eq]; exact .twoLLDoublePrime hnf h2 0 t (.param b) ht (locallyClosedTerm_param b)
    (Or.inr ⟨b, c, h2eq⟩) d₁ (by rw [h1]; exact d₂)

/-- Case 1 (`main.tex`, line 1117): cut-free `a = b, a = c ⇒ b = c` in `GTNF'` (`GTNFPrimeE`). -/
def gtnfPrimeE_case1_cutFree {memPred : P} {hmem : ar memPred = 2} (a b c : ℕ) :
    TFODeriv (GTNFPrimeE memPred hmem).withoutCut
      ⟨{.eq (.param a) (.param b), .eq (.param a) (.param c)}, {.eq (.param b) (.param c)}⟩ :=
  twoLLDoublePrime_eq_param rfl rfl (.param a) (locallyClosedTerm_param a) b c
    (.ax _ _ 0) (by rw [Multiset.pair_comm]; exact .ax _ _ 0)

/-- Case 2 (`main.tex`, line 1118): cut-free `t = b, t = c ⇒ b = c` in `GTNF'` (`GTNFPrimeE`). -/
def gtnfPrimeE_case2_cutFree {memPred : P} {hmem : ar memPred = 2}
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (b c : ℕ) :
    TFODeriv (GTNFPrimeE memPred hmem).withoutCut
      ⟨{.eq t (.param b), .eq t (.param c)}, {.eq (.param b) (.param c)}⟩ :=
  twoLLDoublePrime_eq_param rfl rfl t ht b c
    (.ax _ _ 0) (by rw [Multiset.pair_comm]; exact .ax _ _ 0)

/-- Case 3 (`main.tex`, line 1119): cut-free `a = t, a = b ⇒ t = b` in `GTNF'` via `(Tr)`. -/
def gtnfPrime_case3_cutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    TFODeriv (GTNFPrime memPred hmem).withoutCut
      ⟨{.eq (.param a) t, .eq (.param a) (.param b)}, {.eq t (.param b)}⟩ := by
  rw [Multiset.pair_comm]; exact .trRule rfl a b t ht (.ax _ 0 _) (.ax _ _ 0)

/-- Case 4 (`main.tex`, line 1120): cut-free `a = b, a = t ⇒ b = t` in `GTNF'` via `(E)`. -/
def gtnfPrimeE_case4_cutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    TFODeriv (GTNFPrimeE memPred hmem).withoutCut
      ⟨{.eq (.param a) (.param b), .eq (.param a) t}, {.eq (.param b) t}⟩ :=
  .eRule rfl a b t ht (.ax _ 0 _) (.ax _ _ 0)

/-- Cut-free admissibility of `(3LL')` in `GTNF'` (`main.tex`, lines 1112–1175). -/
def gtnfPrime_threeLLPrime_cutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar)
    (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'')
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, .eq t t' ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, .eq t t'' ::ₘ Δ⟩)
    (d₃ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨.eq t' t'' ::ₘ Γ, Δ⟩) :
    TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, Δ⟩ := by
  cases t <;> cases t' <;> cases t''
  all_goals try first
    | exact absurd ht (not_locallyClosedTerm_bvar _)
    | exact absurd ht' (not_locallyClosedTerm_bvar _)
    | exact absurd ht'' (not_locallyClosedTerm_bvar _)
  case param.param.param a b c =>
    exact .ref rfl (.param b) (locallyClosedTerm_param b)
      (.eRule rfl b b (.param c) (locallyClosedTerm_param c)
        (twoLLDoublePrime_eq_param rfl rfl (.param a) (locallyClosedTerm_param a) b c d₁ d₂) d₃)
  case param.param.tfo a b _ _ =>
    exact .ref rfl (.param a) (locallyClosedTerm_param a)
      (.eRule rfl a a (.param b) (locallyClosedTerm_param b) d₁
        (.eRule rfl a b _ ht'' d₂ d₃))
  case param.tfo.param a _ _ b =>
    exact .ref rfl (.param a) (locallyClosedTerm_param a)
      (.eRule rfl a a (.param b) (locallyClosedTerm_param b) d₂
        (.trRule rfl a b _ ht' d₁ d₃))
  case param.tfo.tfo a _ _ _ _ =>
    exact .threeLLPrimeRestricted rfl (.param a) _ _ (locallyClosedTerm_param a) ht' ht''
      (Or.inr (Or.inr ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩)) d₁ d₂ d₃
  case tfo.param.param _ _ b c =>
    exact .ref rfl (.param b) (locallyClosedTerm_param b)
      (.eRule rfl b b (.param c) (locallyClosedTerm_param c)
        (twoLLDoublePrime_eq_param rfl rfl _ ht b c d₁ d₂) d₃)
  case tfo.param.tfo _ _ b _ _ =>
    exact .threeLLPrimeRestricted rfl _ (.param b) _ ht (locallyClosedTerm_param b) ht''
      (Or.inr (Or.inl ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩)) d₁ d₂ d₃
  case tfo.tfo.param | tfo.tfo.tfo =>
    exact .threeLLPrimeRestricted rfl _ _ _ ht ht' ht''
      (Or.inl ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩) d₁ d₂ d₃

private theorem instBVarTerm_eq_param_cases {x b : ℕ} {t t' s : TFOTerm P ar}
    (hs : instBVarTerm x t' s = .param b) :
    (t' = .param b ∧ instBVarTerm x t s = t) ∨ instBVarTerm x t s = .param b := by
  cases s with
  | bvar _ => simp only [instBVarTerm] at hs ⊢; split_ifs at hs ⊢; exact Or.inl ⟨hs, rfl⟩
  | param _ => simp only [instBVarTerm] at hs ⊢; exact Or.inr hs
  | tfo _ _ => simp only [instBVarTerm] at hs; split_ifs at hs

/-- Cut-free admissibility of `(2LL'')` in `GTNF`. -/
theorem gtnf_twoLLDoublePrime_cutFree {memPred : P} {hmem : ar memPred = 2}
    (x : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    {φ : TFOFormula P ar}
    (hφ : (∃ args, φ = .pred memPred args) ∨
      (∃ b c, instBVarFormula x t' φ = .eq (.param b) (.param c)))
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq t t' ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨Γ, instBVarFormula x t' φ ::ₘ Δ⟩ := by
  rcases hφ with ⟨args, rfl⟩ | ⟨b, c, heq⟩
  · exact ⟨.twoLLPrime rfl rfl x t t' ht ht' args d₁ d₂⟩
  · rw [heq]; cases φ with
    | pred _ _ | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ => simp [instBVarFormula] at heq
    | all _ _ | ex _ _ => simp only [instBVarFormula] at heq; split_ifs at heq
    | eq s₁ s₂ =>
      simp only [instBVarFormula, TFOFormula.eq.injEq] at heq d₂
      have hb := locallyClosedTerm_param (P := P) (ar := ar) b
      have hc := locallyClosedTerm_param (P := P) (ar := ar) c
      let ebc : TFOFormula P ar := .eq (.param b) (.param c)
      let wkR {ψ : TFOFormula P ar}
          (d : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, ψ ::ₘ Δ⟩) :
          TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, ψ ::ₘ ebc ::ₘ Δ⟩ := by
        rw [Multiset.cons_swap]; exact .weakR ebc d
      rcases instBVarTerm_eq_param_cases (t := t) heq.1 with ⟨rfl, h1⟩ | h1 <;>
        rcases instBVarTerm_eq_param_cases (t := t) heq.2 with ⟨ht'c, h2⟩ | h2 <;>
        rw [h1, h2] at d₂
      · exact ⟨.threeLLPrime rfl t (.param b) (.param c) ht hb hc
          (wkR d₁) (wkR (ht'c ▸ d₁)) (.ax ebc Γ Δ)⟩
      · exact ⟨.threeLLPrime rfl t (.param b) (.param c) ht hb hc (wkR d₁) (wkR d₂) (.ax ebc Γ Δ)⟩
      · rw [ht'c] at d₁; exact ⟨.threeLLPrime rfl t (.param b) (.param c) ht hb hc
          (gtnf_symm_context (.param b) t hb ht (wkR d₂)) (wkR d₁) (.ax ebc Γ Δ)⟩
      · exact ⟨d₂⟩

/-- **Theorem 5** (`main.tex`, lines 1112–1175): `GTNF` and `GTNF'` are deductively equivalent. -/
theorem gtnf_iff_gtnfPrime {memPred : P} {hmem : ar memPred = 2} (s : Sequent P ar) :
    Proves (GTNF memPred hmem) s ↔ Proves (GTNFPrime memPred hmem) s := by
  constructor
  · refine PureClassNFTranslation.proves
      (spec₁ := GTNF memPred hmem) (spec₂ := GTNFPrime memPred hmem)
      { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
        hasRef_imp := fun _ ↦ rfl, has2LL_imp := (fun h ↦ by cases h),
        onExtraAx := (fun h ↦ False.elim h),
        onQuineEqR := (fun _ h ↦ by cases h), onQuineEqL := (fun _ h ↦ by cases h),
        onNFAbsL := (fun _ h ↦ by cases h), onNFAbsR := (fun _ h ↦ by cases h),
        onThreeLL := (fun _ h ↦ by cases h),
        onNFTennantR := fun hn _ x a t ht _ htφ hs Γ Δ hf ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          exact ⟨.nfTennantR (spec := GTNFPrime memPred hmem) rfl rfl x a t ht htφ hs hf d₁ d₂⟩,
        onNFTennantL1 := fun hn _ x b t ht _ htφ hs Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          exact ⟨.nfTennantL1 (spec := GTNFPrime memPred hmem) rfl rfl x b t ht htφ hs d₁ d₂⟩,
        onNFTennantL2 := fun hn _ x b t ht _ htφ hs Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          exact ⟨.nfTennantL2 (spec := GTNFPrime memPred hmem) rfl rfl x b t ht htφ hs d₁ d₂⟩,
        onTwoLLPrime := fun hn _ x t t' ht ht' args Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          exact ⟨.twoLLDoublePrime (spec := GTNFPrime memPred hmem)
            rfl rfl x t t' ht ht' (Or.inl ⟨args, rfl⟩) d₁ d₂⟩,
        onThreeLLPrime := fun _ t t' t'' ht ht' ht'' Γ Δ ⟨d₁⟩ ⟨d₂⟩ ⟨d₃⟩ ↦ by
          have p1 : TFODeriv (GTNFPrime memPred hmem).withoutCut
              ⟨{.eq t t', .eq t t''}, .eq t t' ::ₘ {.eq t' t''}⟩ :=
            .ax (.eq t t') {.eq t t''} {.eq t' t''}
          have p2 : TFODeriv (GTNFPrime memPred hmem).withoutCut
              ⟨{.eq t t', .eq t t''}, .eq t t'' ::ₘ {.eq t' t''}⟩ := by
            rw [Multiset.pair_comm]; exact .ax (.eq t t'') {.eq t t'} {.eq t' t''}
          have p3 : TFODeriv (GTNFPrime memPred hmem).withoutCut
              ⟨.eq t' t'' ::ₘ {.eq t t', .eq t t''}, {.eq t' t''}⟩ :=
            .ax (.eq t' t'') {.eq t t', .eq t t''} 0
          rcases cutFreeToProves ⟨gtnfPrime_threeLLPrime_cutFree t t' t'' ht ht' ht'' p1 p2 p3⟩
            with ⟨d0⟩
          have c1 : TFODeriv (GTNFPrime memPred hmem)
              ⟨.eq t t'' ::ₘ Γ, .eq t' t'' ::ₘ Δ⟩ := by
            simpa only [add_comm Γ, Multiset.singleton_add, add_comm Δ] using
              TFODeriv.cut (spec := GTNFPrime memPred hmem) rfl d₁ d0
          have c2 : TFODeriv (GTNFPrime memPred hmem)
              ⟨Γ + Γ, .eq t' t'' ::ₘ (Δ + Δ)⟩ := by
            simpa only [add_comm Δ, Multiset.add_cons, Multiset.cons_add] using
              TFODeriv.cut (spec := GTNFPrime memPred hmem) rfl d₂ c1
          exact contract_triple_suc Δ (contract_triple_ant Γ
            ⟨by simpa only [add_assoc] using
              TFODeriv.cut (spec := GTNFPrime memPred hmem) rfl c2 d₃⟩),
        onTwoLLDoublePrime := (fun _ h ↦ by cases h),
        onTrRule := (fun h ↦ by cases h), onERule := (fun h ↦ by cases h),
        onThreeLLPrimeRestricted := (fun h ↦ by cases h) }
  · refine PureClassNFTranslation.proves
      (spec₁ := GTNFPrime memPred hmem) (spec₂ := GTNF memPred hmem)
      { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
        hasRef_imp := fun _ ↦ rfl, has2LL_imp := (fun h ↦ by cases h),
        onExtraAx := (fun h ↦ False.elim h),
        onQuineEqR := (fun _ h ↦ by cases h), onQuineEqL := (fun _ h ↦ by cases h),
        onNFAbsL := (fun _ h ↦ by cases h), onNFAbsR := (fun _ h ↦ by cases h),
        onThreeLL := (fun _ h ↦ by cases h),
        onNFTennantR := fun hn _ x a t ht _ htφ hs Γ Δ hf ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          exact ⟨.nfTennantR (spec := GTNF memPred hmem) rfl rfl x a t ht htφ hs hf d₁ d₂⟩,
        onNFTennantL1 := fun hn _ x b t ht _ htφ hs Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn; exact ⟨.nfTennantL1 (spec := GTNF memPred hmem) rfl rfl x b t ht htφ hs d₁ d₂⟩,
        onNFTennantL2 := fun hn _ x b t ht _ htφ hs Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn; exact ⟨.nfTennantL2 (spec := GTNF memPred hmem) rfl rfl x b t ht htφ hs d₁ d₂⟩,
        onTwoLLPrime := (fun _ h ↦ by cases h), onThreeLLPrime := (fun h ↦ by cases h),
        onTwoLLDoublePrime := fun hn _ x t t' ht ht' _ hφ Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          cases hn
          rcases cutFreeToProves (gtnf_twoLLDoublePrime_cutFree x t t' ht ht' hφ
            (.ax _ _ _) (.weakL _ (.ax _ 0 _))) with ⟨d0⟩
          exact cut_binary rfl d₁ d₂ d0,
        onTrRule := fun _ a b t ht Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          rcases cutFreeToProves ⟨gtnf_symm_eq_cutFree (memPred := memPred) (hmem := hmem)
            (.param a) (.param b) (locallyClosedTerm_param a) (locallyClosedTerm_param b)⟩
            with ⟨dsym⟩
          rcases cutFreeToProves ⟨gtnf_trans_eq_cutFree (memPred := memPred) (hmem := hmem)
            (.param b) (.param a) t (locallyClosedTerm_param b) (locallyClosedTerm_param a) ht⟩
            with ⟨dtr⟩
          rcases cutFreeToProves ⟨gtnf_symm_eq_cutFree (memPred := memPred) (hmem := hmem)
            (.param b) t (locallyClosedTerm_param b) ht⟩ with ⟨dsym2⟩
          have h12 : TFODeriv (GTNF memPred hmem)
              ⟨.eq (.param a) t ::ₘ {.eq (.param a) (.param b)}, {.eq (.param b) t}⟩ := by
            simpa only [add_comm, Multiset.singleton_add, zero_add] using
              TFODeriv.cut (spec := GTNF memPred hmem) rfl dsym dtr
          have hrule_raw := TFODeriv.cut (spec := GTNF memPred hmem) rfl h12 dsym2
          simp only [zero_add] at hrule_raw
          have hrule : TFODeriv (GTNF memPred hmem)
              ⟨.eq (.param a) t ::ₘ {.eq (.param a) (.param b)}, {.eq t (.param b)}⟩ := hrule_raw
          have c1 : TFODeriv (GTNF memPred hmem)
              ⟨.eq (.param a) (.param b) ::ₘ Γ, .eq t (.param b) ::ₘ Δ⟩ := by
            simpa only [add_zero, add_comm Γ, Multiset.cons_add, add_comm Δ,
              ← Multiset.singleton_add] using
              TFODeriv.cut (spec := GTNF memPred hmem) rfl d₁ hrule
          have c2 : TFODeriv (GTNF memPred hmem)
              ⟨{.eq (.param a) (.param b)} + (Γ + Γ), Δ + Δ⟩ := by
            simpa only [Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add,
              add_assoc] using TFODeriv.cut (spec := GTNF memPred hmem) rfl c1 d₂
          have c3 : Proves (GTNF memPred hmem)
              ⟨{.eq (.param a) (.param b)} + Γ, Δ + (0 + Δ)⟩ :=
            contract_pair_ant {.eq (.param a) (.param b)} Γ
              ⟨by simpa only [zero_add, add_comm Γ, add_left_comm] using c2⟩
          simpa only [Multiset.singleton_add, zero_add] using contract_pair_suc 0 Δ c3,
        onERule := fun _ a b t ht Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ by
          rcases cutFreeToProves ⟨gtnf_symm_eq_cutFree (memPred := memPred) (hmem := hmem)
            (.param a) (.param b) (locallyClosedTerm_param a) (locallyClosedTerm_param b)⟩
            with ⟨dsym⟩
          rcases cutFreeToProves ⟨gtnf_trans_eq_cutFree (memPred := memPred) (hmem := hmem)
            (.param b) (.param a) t (locallyClosedTerm_param b) (locallyClosedTerm_param a) ht⟩
            with ⟨dtr⟩
          have hrule : TFODeriv (GTNF memPred hmem)
              ⟨.eq (.param a) t ::ₘ {.eq (.param a) (.param b)}, {.eq (.param b) t}⟩ := by
            simpa only [add_comm, Multiset.singleton_add, zero_add] using
              TFODeriv.cut (spec := GTNF memPred hmem) rfl dsym dtr
          have c1 : TFODeriv (GTNF memPred hmem)
              ⟨.eq (.param a) (.param b) ::ₘ Γ, .eq (.param b) t ::ₘ Δ⟩ := by
            simpa only [add_zero, add_comm Γ, Multiset.cons_add, add_comm Δ,
              ← Multiset.singleton_add] using
              TFODeriv.cut (spec := GTNF memPred hmem) rfl d₁ hrule
          have c2 : TFODeriv (GTNF memPred hmem)
              ⟨{.eq (.param a) (.param b)} + (Γ + Γ), Δ + Δ⟩ := by
            simpa only [Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add,
              add_assoc] using TFODeriv.cut (spec := GTNF memPred hmem) rfl c1 d₂
          have c3 : Proves (GTNF memPred hmem)
              ⟨{.eq (.param a) (.param b)} + Γ, Δ + (0 + Δ)⟩ :=
            contract_pair_ant {.eq (.param a) (.param b)} Γ
              ⟨by simpa only [zero_add, add_comm Γ, add_left_comm] using c2⟩
          simpa only [Multiset.singleton_add, zero_add] using contract_pair_suc 0 Δ c3,
        onThreeLLPrimeRestricted := fun _ t t' t'' ht ht' ht'' _ Γ Δ ⟨d₁⟩ ⟨d₂⟩ ⟨d₃⟩ ↦
          ⟨.threeLLPrime rfl t t' t'' ht ht' ht'' d₁ d₂ d₃⟩ }

end NFTCalculi

end Papers.arxiv_2412_01414
