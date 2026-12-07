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

public import Papers.arxiv_2412_01414.NFTranslation

/-!
# Gentzen Sequent Calculus `GSNF` for Quine's New Foundations (S-Approach)

Formalizes the S-approach portion of Section 4 (*Application to Set-abstracts*, lines 850–1023)
of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of
Term-Forming Operators"* (`arXiv:2412.01414`), under standard Lean axioms.

## Main declarations

- `GSNF`, `GSNFCF`, `permParamClosed_GSNF`, `permParamClosed_GSNFCF`: S-approach calculus `GSNF`
  over `{∈, =}`, its cut-free fragment, and parameter-permutation closure.
- `gsnfExtCutFree`, `gsnfAvEqCutFree`, `gsnf_av_admissible`: **Lemma 2** (`Ext` cut-free
  derivability and `AV` admissibility in `GSNF`).
- `gsnfReflEqCutFree`, `gsnf_proves_exists_eq_cutFree`, `gsnf_witnessParam_admissible`,
  `gsnfSymmEqCutFree`, `gsnfTransEqRevCutFree`, `gsnfExtAxPrimeLeftCutFree`,
  `gsnfExtAxPrimeRightCutFree`, `gsnfExtAxPrimeCutFree`, `gsnfQuineEqBicondCutFree`,
  `gsnfAbsCutFree`, `gsnfAbsInstanceCutFree`, `nfQuineAxioms`, `gsnf_derives_nfQuineAxioms`,
  `gsnf_adequacy_iff`: **Theorem 4** adequacy of `GSNF` relative to `GPC + nfQuineAxioms`.
- `gsnf_substParam_proves`, `twoLLNfAbsLCutObstruction`, `gsnf_principal_cut_quineEq`,
  `gsnfPrincipalCutNfAbs`: parameter substitution admissibility, `(2LL)`-vs-`(Abs⇒)`
  obstruction, and principal cut reductions in `GSNF`.

## Source correspondence

- `main.tex` (`\section{Application to Set-abstracts}` and
  `\subsection{The S-approach to NF}`, lines 850–1023, `arXiv:2412.01414`).

## Formalization Notes

- See `README.md#formalization-notes` (§4) for the exact pure-quantifier/schematic-axiom
  scope of Theorem 4 (`gsnf_adequacy_iff`, separations in `NFQuineSeparations`).
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFCalculi

variable {P : Type u} {ar : P → ℕ}

private def castSeqNF {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_castSeqNF {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeqNF d h).height = d.height := by
  subst h; rfl

private theorem substParamSequent_mk (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamSequent b₁ b₂ ⟨Γ, Δ⟩ =
      ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩ := rfl

/-! ### S-Approach to NF: `GSNF` (`main.tex` lines 904–1023) -/

/-- Gentzen sequent calculus `GSNF` for Quine's NF (`main.tex`, line 1016): `GPC` augmented with
`(=⇒)`, `(⇒=)`, `(Abs⇒)`, `(⇒Abs)`, and `(3LL)`. -/
@[expose]
def GSNF (memPred : P) (hmem : ar memPred = 2) : CalcSpec P ar :=
  { GPC with
    nfSetData := some ⟨memPred, hmem⟩, isStratified := Set.ofPred (IsStratified memPred hmem),
    hasQuineEq := true, hasNFAbs := true, has3LL := true }

/-- Cut-free restriction of `GSNF`. -/
abbrev GSNFCF (memPred : P) (hmem : ar memPred = 2) := (GSNF memPred hmem).withoutCut

/-- `GSNF` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GSNF (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GSNF memPred hmem) :=
  permParamClosed_of_nf {} rfl rfl

/-- `GSNFCF` is closed under bijective parameter permutations (`PermParamClosed`). -/
theorem permParamClosed_GSNFCF (memPred : P) (hmem : ar memPred = 2) :
    PermParamClosed (GSNFCF memPred hmem) :=
  permParamClosed_of_nf {} rfl rfl

/-- **Lemma 2** (`main.tex`, line 948): cut-free derivability of `(Ext)` in `GSNF` for
stratified formulas `φ, ψ`. -/
def gsnfExtCutFree {memPred : P} {hmem : ar memPred = 2} {x a : ℕ} {φ ψ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (htψ : LocallyClosedTerm (.tfo x ψ))
    (hstratφ : IsStratified memPred hmem φ) (hstratψ : IsStratified memPred hmem ψ)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
    (d₁ : TFODeriv (GSNFCF memPred hmem)
      ⟨instBVarFormula x (.param a) φ ::ₘ Γ, instBVarFormula x (.param a) ψ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem)
      ⟨instBVarFormula x (.param a) ψ ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ, .eq (.tfo x φ) (.tfo x ψ) ::ₘ Δ⟩ :=
  let ha := locallyClosedTerm_param (P := P) (ar := ar) a
  .quineEqR rfl rfl a (.tfo x φ) (.tfo x ψ) htφ htψ hfresh
    (.nfAbsL rfl rfl x (.param a) ha hstratφ (.nfAbsR rfl rfl x (.param a) ha hstratψ d₁))
    (.nfAbsL rfl rfl x (.param a) ha hstratψ (.nfAbsR rfl rfl x (.param a) ha hstratφ d₂))

/-- **Lemma 2** (`main.tex`, line 970): cut-free derivability of `{x : φ₁} = {y : φ₂}` in `GSNF`
for alpha-variant stratified formulas `φ₁, φ₂`. -/
def gsnfAvEqCutFree {memPred : P} {hmem : ar memPred = 2} {x y : ℕ}
    {φ₁ φ₂ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (ht₂ : LocallyClosedTerm (.tfo y φ₂))
    (hstrat₁ : IsStratified memPred hmem φ₁) (hstrat₂ : IsStratified memPred hmem φ₂)
    (halpha : IsAlphaVariant x φ₁ y φ₂) (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ, .eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Δ⟩ := by
  let S := paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ₁ ∪ paramsFormula φ₂
  let a := freshParam S; have ha : a ∉ S := freshParam_not_mem S
  have ha' := ha; simp only [S, Finset.mem_union, not_or] at ha'
  have heq := halpha a ha'.1.2 ha'.2; have hpa := locallyClosedTerm_param (P := P) (ar := ar) a
  refine .quineEqR rfl rfl a (.tfo x φ₁) (.tfo y φ₂) ht₁ ht₂ ha ?_ ?_
  · refine .nfAbsL rfl rfl x (.param a) hpa hstrat₁ (.nfAbsR rfl rfl y (.param a) hpa hstrat₂ ?_)
    rw [← heq]; exact .ax _ Γ Δ
  · refine .nfAbsL rfl rfl y (.param a) hpa hstrat₂ (.nfAbsR rfl rfl x (.param a) hpa hstrat₁ ?_)
    rw [heq]; exact .ax _ Γ Δ

/-- **Lemma 2** (`main.tex`, line 970): admissibility of `(AV)` in `GSNF`. -/
theorem gsnf_av_admissible {memPred : P} {hmem : ar memPred = 2} {x y : ℕ}
    {φ₁ φ₂ : TFOFormula P ar}
    (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (ht₂ : LocallyClosedTerm (.tfo y φ₂))
    (hstrat₁ : IsStratified memPred hmem φ₁) (hstrat₂ : IsStratified memPred hmem φ₂)
    (halpha : IsAlphaVariant x φ₁ y φ₂) {Γ Δ : Multiset (TFOFormula P ar)}
    (h : Proves (GSNF memPred hmem) ⟨.eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Γ, Δ⟩) :
    Proves (GSNF memPred hmem) ⟨Γ, Δ⟩ := by
  rcases h with ⟨d⟩
  rcases cutFreeToProves ⟨gsnfAvEqCutFree ht₁ ht₂ hstrat₁ hstrat₂ halpha 0 0⟩ with ⟨deq⟩
  exact ⟨by simpa using TFODeriv.cut (spec := GSNF memPred hmem) rfl deq d⟩

/-- **Theorem 4** (`main.tex`, line 1018): cut-free derivability of reflexivity `⇒ t = t` in
`GSNF`. -/
def gsnfReflEqCutFree {memPred : P} {hmem : ar memPred = 2}
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ, .eq t t ::ₘ Δ⟩ :=
  let a := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪ paramsTerm t)
  .quineEqR rfl rfl a t t ht ht (freshParam_not_mem _)
    (.ax (memAtom memPred hmem (.param a) t) Γ Δ)
    (.ax (memAtom memPred hmem (.param a) t) Γ Δ)

/-- In `GSNF`, `⇒ ∃ z (z = t)` is cut-free derivable for every locally closed term `t` and every
bound variable `z` (in contrast to `GTNF`, where `pureQuantWitnessSeq` is unprovable). -/
theorem gsnf_proves_exists_eq_cutFree {memPred : P} {hmem : ar memPred = 2}
    (z : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    CutFreeProves (GSNF memPred hmem) ⟨0, {.ex z (.eq (.bvar z) t)}⟩ := by
  let y := z + 1
  have hyz : y ≠ z := Nat.succ_ne_self z
  have hzy : z ≠ y := hyz.symm
  let V : TFOTerm P ar := .tfo y (.eq (.bvar y) (.bvar y))
  let T : TFOTerm P ar := .tfo y (.ex z (.eq (.bvar z) (.bvar y)))
  have hV_lc : LocallyClosedTerm V := by
    rw [locallyClosedTerm_def]; simp [V, freeBVarsTerm, freeBVarsFormula]
  have hT_lc : LocallyClosedTerm T := by
    rw [locallyClosedTerm_def]
    ext w
    simp [T, freeBVarsTerm, freeBVarsFormula]
    omega
  have hV_strat : IsStratified memPred hmem (.eq (.bvar y) (.bvar y)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, by simp, by simp⟩
  have hT_strat : IsStratified memPred hmem (.ex z (.eq (.bvar z) (.bvar y))) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, by simp, by simp⟩
  let a := freshParam (paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
    paramsMultiset ({.ex z (.eq (.bvar z) t)} : Multiset (TFOFormula P ar)) ∪
    paramsTerm V ∪ paramsTerm T)
  have dVT : TFODeriv (GSNFCF memPred hmem) ⟨0, .eq V T ::ₘ {.ex z (.eq (.bvar z) t)}⟩ := by
    refine .quineEqR rfl rfl a V T hV_lc hT_lc (freshParam_not_mem _) ?_ ?_
    · refine .nfAbsR rfl rfl y (.param a) (locallyClosedTerm_param a) hT_strat ?_
      have hinst : instBVarFormula (P := P) (ar := ar) y (.param a)
          (.ex z (.eq (.bvar z) (.bvar y))) = .ex z (.eq (.bvar z) (.param a)) := by
        simp [instBVarFormula, instBVarTerm, hzy]
      rw [hinst]
      refine .exR rfl z (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
      have hinst2 : instBVarFormula (P := P) (ar := ar) z (.param a)
          (.eq (.bvar z) (.param a)) = .eq (.param a) (.param a) := by
        simp [instBVarFormula, instBVarTerm]
      rw [hinst2]
      exact gsnfReflEqCutFree (.param a) (locallyClosedTerm_param a) _ _
    · refine .nfAbsR rfl rfl y (.param a) (locallyClosedTerm_param a) hV_strat ?_
      have hinst : instBVarFormula (P := P) (ar := ar) y (.param a)
          (.eq (.bvar y) (.bvar y)) = .eq (.param a) (.param a) := by
        simp [instBVarFormula, instBVarTerm]
      rw [hinst]
      exact gsnfReflEqCutFree (.param a) (locallyClosedTerm_param a) _ _
  have dtV : TFODeriv (GSNFCF memPred hmem)
      ⟨0, memAtom memPred hmem t V ::ₘ {.ex z (.eq (.bvar z) t)}⟩ := by
    simp only [memAtom_def]
    refine .nfAbsR rfl rfl y t ht hV_strat ?_
    have hinst : instBVarFormula (P := P) (ar := ar) y t (.eq (.bvar y) (.bvar y)) = .eq t t := by
      simp [instBVarFormula, instBVarTerm]
    rw [hinst]
    exact gsnfReflEqCutFree t ht _ _
  have dtT : TFODeriv (GSNFCF memPred hmem)
      ⟨memAtom memPred hmem t T ::ₘ 0, {.ex z (.eq (.bvar z) t)}⟩ := by
    simp only [memAtom_def]
    refine .nfAbsL rfl rfl y t ht hT_strat ?_
    have hinst : instBVarFormula (P := P) (ar := ar) y t
        (.ex z (.eq (.bvar z) (.bvar y))) = .ex z (.eq (.bvar z) t) := by
      simp [instBVarFormula, instBVarTerm, hzy]
    rw [hinst]
    exact .ax _ 0 0
  exact ⟨.threeLL rfl rfl V T hV_lc hT_lc ⟨t, Or.inl ⟨rfl, rfl⟩⟩ dVT dtV dtT⟩

/-- Admissibility of the S-theory parameter witness rule `(a⇒)` in `GSNF` for every locally closed
term `t`. -/
theorem gsnf_witnessParam_admissible {memPred : P} {hmem : ar memPred = 2}
    (a z : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t)
    (h : Proves (GSNF memPred hmem) ⟨.eq (.param a) t ::ₘ Γ, Δ⟩) :
    Proves (GSNF memPred hmem) ⟨Γ, Δ⟩ := by
  rcases h with ⟨d⟩
  rcases cutFreeToProves (gsnf_proves_exists_eq_cutFree z t ht) with ⟨dex⟩
  have hfresh' : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsFormula (.eq (.bvar z) t) := by
    simpa [paramsFormula, paramsTerm] using hfresh
  have hinstt : instBVarTerm z (.param a) t = t :=
    instBVarTerm_not_mem (by rw [ht]; exact Finset.notMem_empty z)
  have hexL : TFODeriv (GSNF memPred hmem) ⟨.ex z (.eq (.bvar z) t) ::ₘ Γ, Δ⟩ :=
    .exL rfl z a hfresh' (by simpa [instBVarFormula, instBVarTerm, hinstt] using d)
  exact ⟨by simpa using TFODeriv.cut (spec := GSNF memPred hmem) rfl dex hexL⟩

@[simp]
theorem paramsMultiset_singleton (φ : TFOFormula P ar) :
    paramsMultiset ({φ} : Multiset (TFOFormula P ar)) = paramsFormula φ := by
  rw [← Multiset.cons_zero, paramsMultiset_cons, paramsMultiset_zero, Finset.union_empty]

/-- **Theorem 4** (`main.tex`, line 984): cut-free derivability of symmetry `t = t' ⇒ t' = t`
in `GSNF`. -/
def gsnfSymmEqCutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
    TFODeriv (GSNFCF memPred hmem) ⟨{.eq t t'}, {.eq t' t}⟩ := by
  let a := freshParam (paramsMultiset ({.eq t t'} : Multiset (TFOFormula P ar)) ∪
    paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsTerm t' ∪ paramsTerm t)
  let pt : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else t
  let pt' : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else t'
  refine .quineEqR rfl rfl a t' t ht' ht (freshParam_not_mem _) ?_ ?_
  · change TFODeriv (GSNFCF memPred hmem) ⟨pt' ::ₘ .eq t t' ::ₘ 0, pt ::ₘ 0⟩
    rw [Multiset.cons_swap pt' (.eq t t')]; refine .quineEqL rfl rfl a t t' ht ht' ?_ ?_
    · dsimp only [pt, pt']; rw [Multiset.cons_swap]; exact .ax _ 0 (_ ::ₘ _ ::ₘ 0)
    · dsimp only [pt, pt']; exact .ax _ (_ ::ₘ _ ::ₘ 0) 0
  · change TFODeriv (GSNFCF memPred hmem) ⟨pt ::ₘ .eq t t' ::ₘ 0, pt' ::ₘ 0⟩
    rw [Multiset.cons_swap pt (.eq t t')]; refine .quineEqL rfl rfl a t t' ht ht' ?_ ?_
    · dsimp only [pt, pt']; exact .ax _ 0 (_ ::ₘ _ ::ₘ 0)
    · dsimp only [pt, pt']; rw [Multiset.cons_swap]; exact .ax _ (_ ::ₘ _ ::ₘ 0) 0

/-- Branch derivation `a ∈ u, u = v, w = v ⇒ a ∈ w` in `GSNFCF` used for symmetry-transitivity. -/
def gsnfTransBranch {memPred : P} {hmem : ar memPred = 2}
    (a : ℕ) (u v w : TFOTerm P ar)
    (hu : LocallyClosedTerm u) (hv : LocallyClosedTerm v) (hw : LocallyClosedTerm w) :
    TFODeriv (GSNFCF memPred hmem)
      ⟨memAtom memPred hmem (.param a) u ::ₘ .eq u v ::ₘ .eq w v ::ₘ 0,
        memAtom memPred hmem (.param a) w ::ₘ 0⟩ := by
  simp only [memAtom_def]
  let pu : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else u
  let pv : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else v
  let pw : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else w
  change TFODeriv (GSNFCF memPred hmem) ⟨pu ::ₘ .eq u v ::ₘ .eq w v ::ₘ 0, pw ::ₘ 0⟩
  rw [Multiset.cons_swap]; refine .quineEqL rfl rfl a u v hu hv ?_ ?_
  · exact .ax _ _ _
  · have hswap : pu ::ₘ pv ::ₘ pu ::ₘ .eq w v ::ₘ 0 = .eq w v ::ₘ pu ::ₘ pv ::ₘ pu ::ₘ 0 := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [hswap]; refine .quineEqL rfl rfl a w v hw hv ?_ (.ax _ _ 0)
    rw [Multiset.cons_swap pw pv, Multiset.cons_swap pu pv]
    exact .ax pv _ _

/-- **Theorem 4** (`main.tex`, line 979, case 1): cut-free derivability of
`t = t', t'' = t' ⇒ t = t''` in `GSNF`. -/
def gsnfTransEqRevCutFree {memPred : P} {hmem : ar memPred = 2} (t t' t'' : TFOTerm P ar)
    (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'') :
    TFODeriv (GSNFCF memPred hmem) ⟨{.eq t t', .eq t'' t'}, {.eq t t''}⟩ := by
  let a := freshParam (paramsMultiset ({.eq t t', .eq t'' t'} : Multiset (TFOFormula P ar)) ∪
    paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsTerm t ∪ paramsTerm t'')
  refine .quineEqR rfl rfl a t t'' ht ht'' (freshParam_not_mem _)
    (gsnfTransBranch a t t' t'' ht ht' ht'') ?_
  change TFODeriv (GSNFCF memPred hmem)
    ⟨(TFOFormula.pred memPred fun i ↦ if i.val = 0 then .param a else t'') ::ₘ
      .eq t t' ::ₘ .eq t'' t' ::ₘ 0,
      (TFOFormula.pred memPred fun i ↦ if i.val = 0 then .param a else t) ::ₘ 0⟩
  have hswap : (TFOFormula.pred memPred fun i ↦ if i.val = 0 then .param a else t'') ::ₘ
      .eq t t' ::ₘ .eq t'' t' ::ₘ 0 =
      (TFOFormula.pred memPred fun i ↦ if i.val = 0 then .param a else t'') ::ₘ
      .eq t'' t' ::ₘ .eq t t' ::ₘ 0 := by
    simp only [← Multiset.singleton_add]; ac_rfl
  rw [hswap]; exact gsnfTransBranch a t'' t' t ht'' ht' ht

/-- **Theorem 4** (`main.tex`, line 980, case 2): cut-free derivability of
`t = t', t'' ∈ t ⇒ t'' ∈ t'` in `GSNF` via `(3LL)`. -/
def gsnfExtAxPrimeLeftCutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
    TFODeriv (GSNFCF memPred hmem)
      ⟨{.eq t t', memAtom memPred hmem t'' t}, {memAtom memPred hmem t'' t'}⟩ :=
  .threeLL rfl rfl t t' ht ht' ⟨t'', Or.inl ⟨rfl, rfl⟩⟩ (.ax _ _ _)
    (by rw [Multiset.pair_comm]; exact .ax _ _ _) (.ax _ _ 0)

/-- **Theorem 4** (`main.tex`, line 981, case 3): cut-free derivability of
`t = t', t ∈ t'' ⇒ t' ∈ t''` in `GSNF` via `(3LL)`. -/
def gsnfExtAxPrimeRightCutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
    TFODeriv (GSNFCF memPred hmem)
      ⟨{.eq t t', memAtom memPred hmem t t''}, {memAtom memPred hmem t' t''}⟩ :=
  .threeLL rfl rfl t t' ht ht' ⟨t'', Or.inr ⟨rfl, rfl⟩⟩ (.ax _ _ _)
    (by rw [Multiset.pair_comm]; exact .ax _ _ _) (.ax _ _ 0)

/-- **Theorem 4** (`main.tex`, line 887): cut-free derivability of `ExtAx'` in `GSNF`. -/
def gsnfExtAxPrimeCutFree (memPred : P) (hmem : ar memPred = 2) :
    TFODeriv (GSNFCF memPred hmem) ⟨0, {extAxPrimeFormula memPred hmem}⟩ := by
  rw [extAxPrimeFormula_def]
  refine .allR rfl 0 0 (by simp [paramsFormula, paramsTerm])
    (.allR rfl 1 1 (by simp [instBVarFormula, instBVarTerm, paramsFormula, paramsTerm])
      (.allR rfl 2 2 (by simp [instBVarFormula, instBVarTerm, paramsFormula, paramsTerm]) ?_))
  simp only [instBVarFormula, instBVarTerm, instBVarFormula_memAtom, ↓reduceIte]
  refine .impR (.impR ?_); rw [Multiset.cons_swap]
  exact gsnfExtAxPrimeRightCutFree (.param 0) (.param 1) (.param 2)
    (locallyClosedTerm_param 0) (locallyClosedTerm_param 1)

/-- Cut-free elimination of Quinean extensional equality `∀ z (z ∈ t₁ ↔ z ∈ t₂)` into bidirectional
membership implications `a ∈ t₁ ⇒ a ∈ t₂` and `a ∈ t₂ ⇒ a ∈ t₁`. -/
def quineEqElimMemCutFree {spec : CalcSpec P ar} {memPred : P} {hmem : ar memPred = 2}
    (hfree : spec.freeLogic = false) (z a : ℕ) (t₁ t₂ : TFOTerm P ar)
    (hz : z ∉ freeBVarsTerm t₁ ∪ freeBVarsTerm t₂) {Γ Δ : Multiset (TFOFormula P ar)} :
    TFODeriv spec ⟨memAtom memPred hmem (.param a) t₁ ::ₘ
      .all z (.iff (memAtom memPred hmem (.bvar z) t₁)
        (memAtom memPred hmem (.bvar z) t₂)) ::ₘ Γ,
      memAtom memPred hmem (.param a) t₂ ::ₘ Δ⟩ ×
    TFODeriv spec ⟨memAtom memPred hmem (.param a) t₂ ::ₘ
      .all z (.iff (memAtom memPred hmem (.bvar z) t₁)
        (memAtom memPred hmem (.bvar z) t₂)) ::ₘ Γ,
      memAtom memPred hmem (.param a) t₁ ::ₘ Δ⟩ := by
  have hinst := instBVarFormula_quine_fresh memPred hmem (z := z) (a := a)
    (t₁ := t₁) (t₂ := t₂) hz
  refine ⟨?_, ?_⟩
  · rw [Multiset.cons_swap]
    refine .allL hfree z (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
    rw [hinst]; refine .iffL ?_ ?_
    · exact .ax _ _ _
    · rw [Multiset.cons_swap]; exact .ax _ _ _
  · rw [Multiset.cons_swap]
    refine .allL hfree z (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
    rw [hinst]; refine .iffL ?_ ?_
    · rw [Multiset.cons_swap]; exact .ax _ _ _
    · exact .ax _ _ _

/-- **Theorem 4** (`main.tex`, line 946): cut-free derivability of `t = t' ↔ t =^Q t'` in
`GSNF`. -/
def gsnfQuineEqBicondCutFree {memPred : P} {hmem : ar memPred = 2}
    (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
    TFODeriv (GSNFCF memPred hmem) ⟨0, {quineEqBicondFormula memPred hmem t t'}⟩ := by
  let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
  let a := freshParam (paramsTerm t ∪ paramsTerm t')
  have ha : a ∉ paramsTerm t ∪ paramsTerm t' := freshParam_not_mem _
  have ha' := ha; simp only [Finset.mem_union, not_or] at ha'
  have hinst := instBVarFormula_quine_fresh memPred hmem (z := z) (a := a) (t₁ := t) (t₂ := t')
    (freshParam_not_mem _)
  rcases quineEqElimMemCutFree (spec := GSNFCF memPred hmem)
    (hmem := hmem) rfl z a t t' (freshParam_not_mem _) (Γ := 0) (Δ := 0) with ⟨he1, he2⟩
  let pt : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else t
  let pt' : TFOFormula P ar := .pred memPred fun i ↦ if i.val = 0 then .param a else t'
  refine .iffR ?_ ?_
  · refine .allR rfl z a (by
        simp [paramsFormula, paramsTerm, ha'.1, ha'.2]) ?_
    rw [hinst]; refine .iffR ?_ ?_
    · change TFODeriv (GSNFCF memPred hmem) ⟨pt ::ₘ .eq t t' ::ₘ 0, pt' ::ₘ 0⟩
      rw [Multiset.cons_swap pt (.eq t t')]; refine .quineEqL rfl rfl a t t' ht ht' ?_ ?_
      · dsimp only [pt, pt']; exact .ax _ 0 (_ ::ₘ _ ::ₘ 0)
      · dsimp only [pt, pt']; rw [Multiset.cons_swap]; exact .ax _ (_ ::ₘ _ ::ₘ 0) 0
    · change TFODeriv (GSNFCF memPred hmem) ⟨pt' ::ₘ .eq t t' ::ₘ 0, pt ::ₘ 0⟩
      rw [Multiset.cons_swap pt' (.eq t t')]; refine .quineEqL rfl rfl a t t' ht ht' ?_ ?_
      · dsimp only [pt, pt']; rw [Multiset.cons_swap]; exact .ax _ 0 (_ ::ₘ _ ::ₘ 0)
      · dsimp only [pt, pt']; exact .ax _ (_ ::ₘ _ ::ₘ 0) 0
  · refine .quineEqR rfl rfl a t t' ht ht' (by
        simp [quineEqFormula_def, paramsFormula, paramsTerm, ha'.1, ha'.2])
      he1 he2

/-- **Theorem 4** (`main.tex`, line 946): cut-free derivability of `ABS` (`absFormula`) in
`GSNF` for stratified `φ`. -/
def gsnfAbsCutFree {memPred : P} {hmem : ar memPred = 2}
    (y : ℕ) {φ : TFOFormula P ar} (hstrat : IsStratified memPred hmem φ) :
    TFODeriv (GSNFCF memPred hmem) ⟨0, {absFormula memPred hmem y φ}⟩ := by
  let x := freshParam (nfAllBVarsFormula φ ∪ {y}); let a := freshParam (paramsFormula φ)
  refine .allR rfl x a (absFormula_param_fresh memPred hmem x y φ) ?_
  rw [instBVarFormula_abs_fresh memPred hmem (x := x) (y := y) (a := a) (φ := φ)
    (freshParam_not_mem _)]
  exact .iffR (.nfAbsL rfl rfl y (.param a) (locallyClosedTerm_param a) hstrat (.ax _ 0 0))
    (.nfAbsR rfl rfl y (.param a) (locallyClosedTerm_param a) hstrat (.ax _ 0 0))

/-- **Theorem 4** (`main.tex`, line 946): cut-free derivability of `t ∈ {y : φ} ↔ φ[y/t]` in
`GSNF` for stratified `φ`. -/
def gsnfAbsInstanceCutFree {memPred : P} {hmem : ar memPred = 2}
    (y : ℕ) (t : TFOTerm P ar) {φ : TFOFormula P ar}
    (ht : LocallyClosedTerm t) (hstrat : IsStratified memPred hmem φ) :
    TFODeriv (GSNFCF memPred hmem) ⟨0, {absInstanceFormula memPred hmem y t φ}⟩ :=
  .iffR (.nfAbsL rfl rfl y t ht hstrat (.ax _ 0 0)) (.nfAbsR rfl rfl y t ht hstrat (.ax _ 0 0))

/-- Quinean axiomatic set theory `NF` over `GPC` (`=^Q`, `ExtAx'`, and stratified `ABS`,
`main.tex`, lines 879–896). -/
inductive nfQuineAxioms (memPred : P) (hmem : ar memPred = 2) : Sequent P ar → Prop
  | quineEq (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
      nfQuineAxioms memPred hmem ⟨0, {quineEqBicondFormula memPred hmem t t'}⟩
  | extAxPrimeLeft (t t' t'' : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
      nfQuineAxioms memPred hmem ⟨0, {extAxPrimeLeftInstance memPred hmem t t' t''}⟩
  | extAxPrimeRight (t t' t'' : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
      nfQuineAxioms memPred hmem ⟨0, {extAxPrimeRightInstance memPred hmem t t' t''}⟩
  | extAxPrime : nfQuineAxioms memPred hmem ⟨0, {extAxPrimeFormula memPred hmem}⟩
  | absInst (y : ℕ) (t : TFOTerm P ar) (φ : TFOFormula P ar)
      (ht : LocallyClosedTerm t) (hstrat : IsStratified memPred hmem φ) :
      nfQuineAxioms memPred hmem ⟨0, {absInstanceFormula memPred hmem y t φ}⟩
  | absClosed (y : ℕ) (φ : TFOFormula P ar) (hstrat : IsStratified memPred hmem φ) :
      nfQuineAxioms memPred hmem ⟨0, {absFormula memPred hmem y φ}⟩

/-- Every axiom of `nfQuineAxioms` is cut-free derivable in `GSNF`. -/
theorem gsnf_derives_nfQuineAxioms {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (hs : nfQuineAxioms memPred hmem s) :
    CutFreeProves (GSNF memPred hmem) s := by
  cases hs with
  | quineEq t t' ht ht' => exact ⟨gsnfQuineEqBicondCutFree t t' ht ht'⟩
  | extAxPrimeLeft t t' t'' ht ht' =>
    exact ⟨.impR (.impR (by
      rw [Multiset.cons_swap]; exact gsnfExtAxPrimeLeftCutFree t t' t'' ht ht'))⟩
  | extAxPrimeRight t t' t'' ht ht' =>
    exact ⟨.impR (.impR (by
      rw [Multiset.cons_swap]; exact gsnfExtAxPrimeRightCutFree t t' t'' ht ht'))⟩
  | extAxPrime => exact ⟨gsnfExtAxPrimeCutFree memPred hmem⟩
  | absInst y t φ ht hstrat => exact ⟨gsnfAbsInstanceCutFree y t ht hstrat⟩
  | absClosed y φ hstrat => exact ⟨gsnfAbsCutFree y hstrat⟩

/-- **Theorem 4** (`main.tex`, line 1018): `GSNF` is deductively equivalent to `GPC` extended
with `nfQuineAxioms` (`=^Q`, `ExtAx'`, and stratified `ABS`; see
`README.md#formalization-notes` §4 and separations in `NFQuineSeparations`). -/
theorem gsnf_adequacy_iff {memPred : P} {hmem : ar memPred = 2} (s : Sequent P ar) :
    Proves (GSNF memPred hmem) s ↔
      Proves (GPC.withAxioms {s | nfQuineAxioms memPred hmem s}) s := by
  let T : CalcSpec P ar := GPC.withAxioms {s | nfQuineAxioms memPred hmem s}
  constructor
  · have htr : PureClassNFTranslation (GSNF memPred hmem) T := by
      refine
        { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
          hasRef_imp := (fun h ↦ by cases h), has2LL_imp := (fun h ↦ by cases h),
          onExtraAx := (fun h ↦ False.elim h),
          onQuineEqR := fun hnf _ a t t' ht ht' Γ Δ hf ⟨d₁⟩ ⟨d₂⟩ ↦ ?_,
          onQuineEqL := fun hnf _ b t t' ht ht' Γ Δ ⟨d₁⟩ ⟨d₂⟩ ↦ ?_,
          onNFAbsL := fun hnf _ x t ht φ hs Γ Δ ⟨d⟩ ↦ by
            cases hnf; exact ⟨by simpa using (TFODeriv.cut rfl
              (iffElimLeft (spec := T) rfl (.extraAx (Or.inr (.absInst x t φ ht hs)))) d)⟩,
          onNFAbsR := fun hnf _ x t ht φ hs Γ Δ ⟨d⟩ ↦ by
            cases hnf
            have hcut := TFODeriv.cut (spec := T) rfl d
              (iffElimRight (spec := T) rfl (.extraAx (Or.inr (.absInst x t φ ht hs))))
            exact ⟨by simpa only [add_zero, ← Multiset.singleton_add, add_comm] using hcut⟩,
          onThreeLL := fun hnf _ t t' ht ht' φ₁ φ₂ hpair Γ Δ ⟨d₁⟩ ⟨d₂⟩ ⟨d₃⟩ ↦ ?_,
          onNFTennantR := (fun _ h ↦ by cases h), onNFTennantL1 := (fun _ h ↦ by cases h),
          onNFTennantL2 := (fun _ h ↦ by cases h), onTwoLLPrime := (fun _ h ↦ by cases h),
          onThreeLLPrime := (fun h ↦ by cases h), onTwoLLDoublePrime := (fun _ h ↦ by cases h),
          onTrRule := (fun h ↦ by cases h), onERule := (fun h ↦ by cases h),
          onThreeLLPrimeRestricted := (fun h ↦ by cases h) }
      · cases hnf; let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
        have hq : TFODeriv T ⟨Γ, quineEqFormula memPred hmem t t' ::ₘ Δ⟩ := by
          refine .allR rfl z a (by
            simp only [paramsFormula, paramsFormula_memAtom, paramsTerm,
              Finset.mem_union, not_or] at hf ⊢
            exact ⟨⟨hf.1.1.1, hf.1.1.2⟩, ⟨by simp, hf.1.2⟩, by simp, hf.2⟩) ?_
          rw [instBVarFormula_quine_fresh memPred hmem (z := z) (a := a) (t₁ := t) (t₂ := t')
            (freshParam_not_mem _)]; exact .iffR d₁ d₂
        have hcut := TFODeriv.cut (spec := T) rfl hq
          (iffElimRight (spec := T) rfl (.extraAx (Or.inr (.quineEq t t' ht ht'))))
        exact ⟨by simpa only [add_zero, ← Multiset.singleton_add, add_comm] using hcut⟩
      · cases hnf; let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
        have hbody : TFODeriv T ⟨quineEqFormula memPred hmem t t' ::ₘ Γ, Δ⟩ := by
          refine .allL rfl z (.param b) (locallyClosedTerm_param b) (fun _ ↦ trivial) ?_
          rw [instBVarFormula_quine_fresh memPred hmem (z := z) (a := b) (t₁ := t) (t₂ := t')
            (freshParam_not_mem _)]; exact .iffL d₁ d₂
        exact ⟨by simpa using (TFODeriv.cut rfl
          (iffElimLeft (spec := T) rfl (.extraAx (Or.inr (.quineEq t t' ht ht')))) hbody)⟩
      · cases hnf
        rcases hpair with ⟨t'', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have himpl : TFODeriv T
              ⟨{.eq t t', memAtom memPred hmem t'' t}, {memAtom memPred hmem t'' t'}⟩ := by
            simpa only [zero_add, ← Multiset.insert_eq_cons] using TFODeriv.cut (spec := T) rfl
              (.extraAx (Or.inr (.extAxPrimeLeft t t' t'' ht ht')))
              (.impL (.ax (.eq t t') {memAtom memPred hmem t'' t}
                  {memAtom memPred hmem t'' t'})
                (.impL (by
                  rw [← Multiset.cons_zero, Multiset.cons_swap]
                  exact .ax (memAtom memPred hmem t'' t) {.eq t t'}
                    {memAtom memPred hmem t'' t'})
                  (.ax (memAtom memPred hmem t'' t')
                    {.eq t t', memAtom memPred hmem t'' t} 0)))
          have c1' : TFODeriv T ⟨memAtom memPred hmem t'' t ::ₘ Γ,
              memAtom memPred hmem t'' t' ::ₘ Δ⟩ := by
            simpa only [Multiset.cons_add, add_zero, ← Multiset.singleton_add, add_comm] using
              TFODeriv.cut rfl d₁ himpl
          have h12 : TFODeriv T ⟨Γ + Γ, memAtom memPred hmem t'' t' ::ₘ (Δ + Δ)⟩ := by
            simpa only [Multiset.add_cons, ← Multiset.cons_add] using TFODeriv.cut rfl d₂ c1'
          exact contract_triple_suc Δ (contract_triple_ant Γ
            ⟨by simpa [add_assoc] using TFODeriv.cut rfl h12 d₃⟩)
        · have himpl : TFODeriv T
              ⟨{.eq t t', memAtom memPred hmem t t''}, {memAtom memPred hmem t' t''}⟩ := by
            simpa only [zero_add, ← Multiset.insert_eq_cons] using TFODeriv.cut (spec := T) rfl
              (.extraAx (Or.inr (.extAxPrimeRight t t' t'' ht ht')))
              (.impL (.ax (.eq t t') {memAtom memPred hmem t t''}
                  {memAtom memPred hmem t' t''})
                (.impL (by
                  rw [← Multiset.cons_zero, Multiset.cons_swap]
                  exact .ax (memAtom memPred hmem t t'') {.eq t t'}
                    {memAtom memPred hmem t' t''})
                  (.ax (memAtom memPred hmem t' t'')
                    {.eq t t', memAtom memPred hmem t t''} 0)))
          have c1' : TFODeriv T ⟨memAtom memPred hmem t t'' ::ₘ Γ,
              memAtom memPred hmem t' t'' ::ₘ Δ⟩ := by
            simpa only [Multiset.cons_add, add_zero, ← Multiset.singleton_add, add_comm] using
              TFODeriv.cut rfl d₁ himpl
          have h12 : TFODeriv T ⟨Γ + Γ, memAtom memPred hmem t' t'' ::ₘ (Δ + Δ)⟩ := by
            simpa only [Multiset.add_cons, ← Multiset.cons_add] using TFODeriv.cut rfl d₂ c1'
          exact contract_triple_suc Δ (contract_triple_ant Γ
            ⟨by simpa [add_assoc] using TFODeriv.cut rfl h12 d₃⟩)
    exact htr.proves
  · refine PureClassNFTranslation.proves
      (spec₁ := GPC.withAxioms {s | nfQuineAxioms memPred hmem s})
      (spec₂ := GSNF memPred hmem)
      { core₁ := {}, core₂ := {}, cut_imp := (fun h ↦ h),
        hasRef_imp := (fun h ↦ by cases h), has2LL_imp := (fun h ↦ by cases h),
        onExtraAx := (fun hs ↦ by
          rcases hs with h | hax
          · cases h
          · exact cutFreeToProves (gsnf_derives_nfQuineAxioms hax)),
        onQuineEqR := (fun _ h ↦ by cases h), onQuineEqL := (fun _ h ↦ by cases h),
        onNFAbsL := (fun _ h ↦ by cases h), onNFAbsR := (fun _ h ↦ by cases h),
        onThreeLL := (fun _ h ↦ by cases h), onNFTennantR := (fun _ h ↦ by cases h),
        onNFTennantL1 := (fun _ h ↦ by cases h), onNFTennantL2 := (fun _ h ↦ by cases h),
        onTwoLLPrime := (fun _ h ↦ by cases h), onThreeLLPrime := (fun h ↦ by cases h),
        onTwoLLDoublePrime := (fun _ h ↦ by cases h), onTrRule := (fun h ↦ by cases h),
        onERule := (fun h ↦ by cases h), onThreeLLPrimeRestricted := (fun h ↦ by cases h) }

/-! ### Parameter Substitution in `GSNF` -/

mutual
  private def paramToBVarTerm (b₁ z : ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => .bvar x
    | .param a => if a = b₁ then .bvar z else .param a
    | .tfo x φ => .tfo x (paramToBVarFormula b₁ z φ)

  private def paramToBVarFormula (b₁ z : ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ paramToBVarTerm b₁ z (args i)
    | .eq t₁ t₂ => .eq (paramToBVarTerm b₁ z t₁) (paramToBVarTerm b₁ z t₂)
    | .neg φ => .neg (paramToBVarFormula b₁ z φ)
    | .and φ ψ => .and (paramToBVarFormula b₁ z φ) (paramToBVarFormula b₁ z ψ)
    | .or φ ψ => .or (paramToBVarFormula b₁ z φ) (paramToBVarFormula b₁ z ψ)
    | .imp φ ψ => .imp (paramToBVarFormula b₁ z φ) (paramToBVarFormula b₁ z ψ)
    | .iff φ ψ => .iff (paramToBVarFormula b₁ z φ) (paramToBVarFormula b₁ z ψ)
    | .all x φ => .all x (paramToBVarFormula b₁ z φ)
    | .ex x φ => .ex x (paramToBVarFormula b₁ z φ)
end

mutual
  private theorem paramsTerm_paramToBVarTerm_subset (b₁ z : ℕ) (t : TFOTerm P ar) :
      paramsTerm (paramToBVarTerm b₁ z t) ⊆ paramsTerm t := by
    cases t with
    | bvar _ => exact Finset.Subset.refl _
    | param a =>
      by_cases h : a = b₁
      · simp [paramToBVarTerm, h, paramsTerm]
      · simp [paramToBVarTerm, h, paramsTerm]
    | tfo x φ => exact paramsFormula_paramToBVarFormula_subset b₁ z φ

  private theorem paramsFormula_paramToBVarFormula_subset (b₁ z : ℕ) (φ : TFOFormula P ar) :
      paramsFormula (paramToBVarFormula b₁ z φ) ⊆ paramsFormula φ := by
    cases φ with
    | pred _ args =>
      intro a ha
      simp only [paramToBVarFormula, paramsFormula, mem_finUnion_iff] at ha ⊢
      rcases ha with ⟨i, hi⟩
      exact ⟨i, paramsTerm_paramToBVarTerm_subset b₁ z (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union (paramsTerm_paramToBVarTerm_subset b₁ z t₁)
        (paramsTerm_paramToBVarTerm_subset b₁ z t₂)
    | neg ψ => exact paramsFormula_paramToBVarFormula_subset b₁ z ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact Finset.union_subset_union (paramsFormula_paramToBVarFormula_subset b₁ z ψ₁)
        (paramsFormula_paramToBVarFormula_subset b₁ z ψ₂)
    | all _ ψ | ex _ ψ => exact paramsFormula_paramToBVarFormula_subset b₁ z ψ
end

mutual
  private theorem instBVarTerm_z_paramToBVarTerm {b₁ z c : ℕ} (s : TFOTerm P ar)
      (hz : z ∉ nfAllBVarsTerm s) :
      instBVarTerm z (.param c) (paramToBVarTerm b₁ z s) = substParamTerm b₁ c s := by
    cases s with
    | bvar y =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hz
      simp [paramToBVarTerm, instBVarTerm, substParamTerm, Ne.symm hz]
    | param a =>
      by_cases h : a = b₁ <;> simp [paramToBVarTerm, instBVarTerm, substParamTerm, h]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarTerm, instBVarTerm, substParamTerm, Ne.symm hz.1, ↓reduceIte,
        TFOTerm.tfo.injEq, true_and]
      exact instBVarFormula_z_paramToBVarFormula ψ hz.2

  private theorem instBVarFormula_z_paramToBVarFormula {b₁ z c : ℕ} (φ : TFOFormula P ar)
      (hz : z ∉ nfAllBVarsFormula φ) :
      instBVarFormula z (.param c) (paramToBVarFormula b₁ z φ) = substParamFormula b₁ c φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hz
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, TFOFormula.pred.injEq,
        heq_eq_eq, true_and]
      funext i; exact instBVarTerm_z_paramToBVarTerm (args i) (hz i)
    | eq t₁ t₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarTerm_z_paramToBVarTerm t₁ hz.1, instBVarTerm_z_paramToBVarTerm t₂ hz.2]
    | neg ψ =>
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, TFOFormula.neg.injEq]
      exact instBVarFormula_z_paramToBVarFormula ψ hz
    | and ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_paramToBVarFormula ψ₁ hz.1,
        instBVarFormula_z_paramToBVarFormula ψ₂ hz.2]
    | or ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_paramToBVarFormula ψ₁ hz.1,
        instBVarFormula_z_paramToBVarFormula ψ₂ hz.2]
    | imp ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_paramToBVarFormula ψ₁ hz.1,
        instBVarFormula_z_paramToBVarFormula ψ₂ hz.2]
    | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_paramToBVarFormula ψ₁ hz.1,
        instBVarFormula_z_paramToBVarFormula ψ₂ hz.2]
    | all w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, Ne.symm hz.1, ↓reduceIte,
        TFOFormula.all.injEq, true_and]
      exact instBVarFormula_z_paramToBVarFormula ψ hz.2
    | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, Ne.symm hz.1, ↓reduceIte,
        TFOFormula.ex.injEq, true_and]
      exact instBVarFormula_z_paramToBVarFormula ψ hz.2
end

mutual
  private theorem instBVarTerm_z_instBVar_x_paramToBVarTerm {b₁ z c x : ℕ}
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (hzx : z ≠ x) (s : TFOTerm P ar)
      (hz : z ∉ nfAllBVarsTerm s) :
      instBVarTerm z (.param c) (instBVarTerm x t (paramToBVarTerm b₁ z s)) =
        instBVarTerm x t (substParamTerm b₁ c s) := by
    cases s with
    | bvar y =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hz
      by_cases hyx : y = x
      · subst hyx
        have hzt : z ∉ freeBVarsTerm t := by rw [ht]; exact Finset.notMem_empty z
        simp [paramToBVarTerm, instBVarTerm, substParamTerm, instBVarTerm_not_mem hzt]
      · simp [paramToBVarTerm, instBVarTerm, substParamTerm, hyx, Ne.symm hz]
    | param a =>
      by_cases hab : a = b₁ <;> simp [paramToBVarTerm, instBVarTerm, substParamTerm, hab, hzx]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarTerm, substParamTerm]
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarTerm, ↓reduceIte, Ne.symm hz.1, TFOTerm.tfo.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormula ψ hz.2
      · simp only [instBVarTerm, hwx, ↓reduceIte, Ne.symm hz.1, TFOTerm.tfo.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ hz.2

  private theorem instBVarFormula_z_instBVar_x_paramToBVarFormula {b₁ z c x : ℕ}
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (hzx : z ≠ x) (φ : TFOFormula P ar)
      (hz : z ∉ nfAllBVarsFormula φ) :
      instBVarFormula z (.param c) (instBVarFormula x t (paramToBVarFormula b₁ z φ)) =
        instBVarFormula x t (substParamFormula b₁ c φ) := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hz
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, TFOFormula.pred.injEq,
        heq_eq_eq, true_and]
      funext i; exact instBVarTerm_z_instBVar_x_paramToBVarTerm ht hzx (args i) (hz i)
    | eq t₁ t₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarTerm_z_instBVar_x_paramToBVarTerm ht hzx t₁ hz.1,
        instBVarTerm_z_instBVar_x_paramToBVarTerm ht hzx t₂ hz.2]
    | neg ψ =>
      simp only [paramToBVarFormula, instBVarFormula, substParamFormula, TFOFormula.neg.injEq]
      exact instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ hz
    | and ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₁ hz.1,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₂ hz.2]
    | or ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₁ hz.1,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₂ hz.2]
    | imp ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₁ hz.1,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₂ hz.2]
    | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormula, instBVarFormula, substParamFormula,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₁ hz.1,
        instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ₂ hz.2]
    | all w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarFormula, substParamFormula]
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, Ne.symm hz.1, TFOFormula.all.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormula ψ hz.2
      · simp only [instBVarFormula, hwx, ↓reduceIte, Ne.symm hz.1, TFOFormula.all.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ hz.2
    | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarFormula, substParamFormula]
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, Ne.symm hz.1, TFOFormula.ex.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormula ψ hz.2
      · simp only [instBVarFormula, hwx, ↓reduceIte, Ne.symm hz.1, TFOFormula.ex.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormula ht hzx ψ hz.2
end

private def gsnf_absInstance_subst_deriv {memPred : P} {hmem : ar memPred = 2}
    (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) {φ : TFOFormula P ar}
    (hstrat : IsStratified memPred hmem φ) (b₁ b₂ : ℕ) :
    TFODeriv (GSNF memPred hmem)
      ⟨0, {(absInstanceFormula memPred hmem x (substParamTerm b₁ b₂ t)
        (substParamFormula b₁ b₂ φ))}⟩ := by
  let t' := substParamTerm b₁ b₂ t
  have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
  let z := freshParam (nfAllBVarsFormula φ ∪ {x})
  have hz_mem : z ∉ nfAllBVarsFormula φ ∪ {x} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz_mem
  rcases hz_mem with ⟨hz, hzx⟩
  let ψ := paramToBVarFormula b₁ z φ
  let c := freshParam (paramsFormula φ ∪ paramsTerm t')
  have hc_mem : c ∉ paramsFormula φ ∪ paramsTerm t' := freshParam_not_mem _
  simp only [Finset.mem_union, not_or] at hc_mem
  rcases hc_mem with ⟨hcφ, hct'⟩
  let F := absInstanceFormula memPred hmem x t' ψ
  have hinst_eq (p : ℕ) :
      instBVarFormula z (.param p) F = absInstanceFormula memPred hmem x t'
        (substParamFormula b₁ p φ) := by
    have hzt' : z ∉ freeBVarsTerm t' := by rw [ht']; exact Finset.notMem_empty z
    simp only [F, ψ, absInstanceFormula_def, instBVarFormula, instBVarFormula_memAtom,
      instBVarTerm_not_mem hzt', instBVarTerm, Ne.symm hzx, ↓reduceIte,
      instBVarFormula_z_paramToBVarFormula φ hz,
      instBVarFormula_z_instBVar_x_paramToBVarFormula ht' hzx φ hz]
  have hstrat_c : IsStratified memPred hmem (substParamFormula b₁ c φ) :=
    isStratified_substParam_fresh b₁ c hcφ hstrat
  have d_c : TFODeriv (GSNF memPred hmem) ⟨0, {instBVarFormula z (.param c) F}⟩ := by
    rw [hinst_eq c]
    exact derivOfWithoutCut (gsnfAbsInstanceCutFree x t' ht' hstrat_c)
  have hcF : c ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula F := by
    simp only [F, absInstanceFormula_def, paramsMultiset_zero, Finset.empty_union, paramsFormula,
      paramsFormula_memAtom, paramsTerm, Finset.mem_union, not_or]
    refine ⟨⟨hct', fun h ↦ hcφ (paramsFormula_paramToBVarFormula_subset b₁ z φ h)⟩, fun h ↦ ?_⟩
    have hsub := paramsFormula_instBVarFormula_subset x t' ψ h
    rcases Finset.mem_union.mp hsub with hψ_mem | ht_mem
    · exact hcφ (paramsFormula_paramToBVarFormula_subset b₁ z φ hψ_mem)
    · exact hct' ht_mem
  have d_all : TFODeriv (GSNF memPred hmem) ⟨0, {.all z F}⟩ :=
    .allR rfl z c hcF d_c
  have d_elim : TFODeriv (GSNF memPred hmem) ⟨{.all z F}, {instBVarFormula z (.param b₂) F}⟩ :=
    .allL rfl z (.param b₂) (locallyClosedTerm_param b₂) (fun _ ↦ trivial) (.ax _ 0 0)
  have d_res : TFODeriv (GSNF memPred hmem) ⟨0, {instBVarFormula z (.param b₂) F}⟩ := by
    simpa only [zero_add] using TFODeriv.cut (spec := GSNF memPred hmem) rfl d_all d_elim
  rwa [hinst_eq b₂] at d_res

private theorem gsnf_substParam_proves_aux {memPred : P} {hmem : ar memPred = 2} :
    ∀ (k : ℕ) {s : Sequent P ar} (d : TFODeriv (GSNF memPred hmem) s),
      d.height ≤ k → ∀ (b₁ b₂ : ℕ),
        Proves (GSNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s d hk b₁ b₂
    cases d with
    | ax φ Γ₀ Δ₀ =>
      exact ⟨castSeqNF (.ax (substParamFormula b₁ b₂ φ) (substParamMultiset b₁ b₂ Γ₀)
        (substParamMultiset b₁ b₂ Δ₀))
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | extraAx hs => cases hs
    | cut hcut d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.cut hcut hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_add])⟩
    | weakL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      exact ⟨castSeqNF (.weakL (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | weakR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      exact ⟨castSeqNF (.weakR (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | contrL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.contrL (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | contrR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.contrR (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | negL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.negL hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | negR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.negR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | andL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.andL hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | andR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.andR hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | orL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.orL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | orR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.orR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | impL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.impL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | impR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.impR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | iffL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.iffL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | iffR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqNF d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqNF d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqNF (.iffR hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @allL hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeqNF (.allL hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @allR hclass x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      let hd₁c := castSeqNF d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ]; rfl)
      rcases ih (k - 1) (by omega) hd₁c
          (by simp only [hd₁c, height_castSeqNF, hd₁c_h]; omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁'' := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula, substParamTerm, ite_eq_right hcb₁]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeqNF (.allR hclass x c hfresh' hd₁'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @exL hclass x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      let hd₁c := castSeqNF d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ]; rfl)
      rcases ih (k - 1) (by omega) hd₁c
          (by simp only [hd₁c, height_castSeqNF, hd₁c_h]; omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁'' := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula, substParamTerm, ite_eq_right hcb₁]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      exact ⟨castSeqNF (.exL hclass x c hfresh' hd₁'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @exR hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeqNF (.exR hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @quineEqR memPred' hmem' hnf hq a t t' ht ht' Γ₀ Δ₀ hfresh d₁ d₂ =>
      cases hnf
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, hat⟩, hat'⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsTerm t ∪
        paramsTerm t' ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsTerm t ∪
          paramsTerm t' ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hct⟩, hct'⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      rcases exists_permParam_deriv (permParamClosed_GSNF memPred hmem)
        (Equiv.swap a c) d₂ with ⟨d₂c, hd₂c_h⟩
      have hmem_ac (u : TFOTerm P ar) (hau : a ∉ paramsTerm u) (hcu : c ∉ paramsTerm u) :
          permParamFormula (Equiv.swap a c)
              (.pred memPred fun i ↦ if i.val = 0 then .param a else u) =
            .pred memPred fun i ↦ if i.val = 0 then .param c else u := by
        simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [permParamTerm, permParamTerm_swap_not_mem hau hcu]
      let hd₁c := castSeqNF d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          hmem_ac t hat hct, hmem_ac t' hat' hct']; rfl)
      let hd₂c := castSeqNF d₂c (by
        simp only [permParamSequent_mk, permParamMultiset_cons,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          hmem_ac t' hat' hct', hmem_ac t hat hct]; rfl)
      rcases ih (k - 1) (by omega) hd₁c
          (by simp only [hd₁c, height_castSeqNF, hd₁c_h]; omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) hd₂c
          (by simp only [hd₂c, height_castSeqNF, hd₂c_h]; omega) b₁ b₂ with ⟨d₂'⟩
      have hmem_cb (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then .param c else u) =
            .pred memPred fun i ↦
              if i.val = 0 then .param c else substParamTerm b₁ b₂ u := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm, hcb₁]
      let hd₁'' := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_cb t, hmem_cb t']; rfl)
      let hd₂'' := castSeqNF d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_cb t', hmem_cb t]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsTerm (substParamTerm b₁ b₂ t) ∪ paramsTerm (substParamTerm b₁ b₂ t') := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct' hcb₂⟩
      exact ⟨castSeqNF (.quineEqR rfl hq c (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hfresh' hd₁'' hd₂'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @quineEqL memPred' hmem' hnf hq b t t' ht ht' Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let b' := if b = b₁ then b₂ else b
      have hmem_b (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred' fun i ↦ if i.val = 0 then .param b else u) =
            .pred memPred' fun i ↦
              if i.val = 0 then .param b' else substParamTerm b₁ b₂ u := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp only [substParamTerm, b', apply_ite TFOTerm.param]
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      let hd₂c := castSeqNF d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      exact ⟨castSeqNF (.quineEqL hnf hq b' (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @nfAbsL memPred' hmem' hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      cases hnf
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      have d_abs := iffElimLeft (spec := GSNF memPred hmem) rfl
        (gsnf_absInstance_subst_deriv x t ht hstrat b₁ b₂)
      have hmem_abs :
          substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
            memAtom memPred hmem (substParamTerm b₁ b₂ t) (.tfo x (substParamFormula b₁ b₂ φ)) := by
        simp only [memAtom_def, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm]
      exact ⟨by
        simpa only [substParamSequent_mk, substParamMultiset_cons, hmem_abs, Multiset.singleton_add,
          zero_add] using TFODeriv.cut (spec := GSNF memPred hmem) rfl d_abs hd₁c⟩
    | @nfAbsR memPred' hmem' hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      cases hnf
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      have d_abs := iffElimRight (spec := GSNF memPred hmem) rfl
        (gsnf_absInstance_subst_deriv x t ht hstrat b₁ b₂)
      have hmem_abs :
          substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
            memAtom memPred hmem (substParamTerm b₁ b₂ t) (.tfo x (substParamFormula b₁ b₂ φ)) := by
        simp only [memAtom_def, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [substParamTerm]
      exact ⟨by
        simpa only [substParamSequent_mk, substParamMultiset_cons, hmem_abs, add_zero,
          add_comm (substParamMultiset b₁ b₂ Δ₀), Multiset.singleton_add] using
          TFODeriv.cut (spec := GSNF memPred hmem) rfl hd₁c d_abs⟩
    | @threeLL memPred' hmem' hnf h3 t t' ht ht' φ₁ φ₂ hpair Γ₀ Δ₀ d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃'⟩
      let hd₁c := castSeqNF d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeqNF d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₃c := castSeqNF d₃' (by
        simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨.threeLL hnf h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        (isThreeLLPair_substParam b₁ b₂ hpair) hd₁c hd₂c hd₃c⟩
    | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
    | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
    | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
    | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
    | threeLLPrimeRestricted h =>
      exact absurd h Bool.false_ne_true
    | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
    | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h =>
      rw [(permParamClosed_GSNF memPred hmem).core.freeTennant] at h; cases h
    | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
      rw [(permParamClosed_GSNF memPred hmem).core.classTennant] at h; cases h

/-- Parameter substitution admissibility for `GSNF` (`Proves (GSNF memPred hmem) s` implies
`Proves (GSNF memPred hmem) (substParamSequent b₁ b₂ s)`), handling comprehension rules via
fresh bound-variable abstraction when `b₁` and `b₂` interact inside a stratified formula. -/
theorem gsnf_substParam_proves {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (h : Proves (GSNF memPred hmem) s) (b₁ b₂ : ℕ) :
    Proves (GSNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  rcases h with ⟨d⟩
  exact gsnf_substParam_proves_aux d.height d le_rfl b₁ b₂

/-! ### Cut-Reduction Obstruction and Principal Cut Reductions in `GSNF` -/

/-- Explicit derivation tree of the `(2LL)` vs `(Abs⇒)` cut-reduction obstruction (`main.tex`,
lines 988–1000). -/
def twoLLNfAbsLCutObstruction {memPred : P} {hmem : ar memPred = 2}
    (x y : ℕ) {φ : TFOFormula P ar} (hy : y ∉ freeBVarsTerm (.tfo x φ))
    (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (hstrat : IsStratified memPred hmem φ) {Γ Δ Ξ Θ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv { GSNF memPred hmem with has2LL := true } ⟨Γ, .eq t t' ::ₘ Δ⟩)
    (d₂ : TFODeriv { GSNF memPred hmem with has2LL := true }
      ⟨Γ, memAtom memPred hmem t (.tfo x φ) ::ₘ Δ⟩)
    (d₃ : TFODeriv { GSNF memPred hmem with has2LL := true } ⟨instBVarFormula x t' φ ::ₘ Ξ, Θ⟩) :
    TFODeriv { GSNF memPred hmem with has2LL := true } ⟨Γ + Ξ, Δ + Θ⟩ := by
  have h1 : instBVarFormula y t (memAtom memPred hmem (.bvar y) (.tfo x φ)) =
      memAtom memPred hmem t (.tfo x φ) := by
    rw [instBVarFormula_memAtom, instBVarTerm_not_mem hy]; simp [instBVarTerm]
  have h2 : instBVarFormula y t' (memAtom memPred hmem (.bvar y) (.tfo x φ)) =
      memAtom memPred hmem t' (.tfo x φ) := by
    rw [instBVarFormula_memAtom, instBVarTerm_not_mem hy]; simp [instBVarTerm]
  have d12 := TFODeriv.twoLL (φ := memAtom memPred hmem (.bvar y) (.tfo x φ))
    rfl y t t' ht ht' (isAtomic_pred _ _) d₁ (by rw [h1]; exact d₂)
  rw [h2] at d12
  exact .cut rfl d12 (.nfAbsL rfl rfl x t' ht' hstrat d₃)

/-- Principal cut reduction for `(⇒=)` (`quineEqR`) vs `(=⇒)` (`quineEqL`) in `GSNF`. -/
theorem gsnf_principal_cut_quineEq {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t t' : TFOTerm P ar) {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪ paramsTerm t')
    (d₁ : TFODeriv (GSNF memPred hmem)
      ⟨memAtom memPred hmem (.param a) t ::ₘ Γ, memAtom memPred hmem (.param a) t' ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNF memPred hmem)
      ⟨memAtom memPred hmem (.param a) t' ::ₘ Γ, memAtom memPred hmem (.param a) t ::ₘ Δ⟩)
    (e₁ : TFODeriv (GSNF memPred hmem)
      ⟨Γ', memAtom memPred hmem (.param b) t ::ₘ memAtom memPred hmem (.param b) t' ::ₘ Δ'⟩)
    (e₂ : TFODeriv (GSNF memPred hmem)
      ⟨memAtom memPred hmem (.param b) t ::ₘ memAtom memPred hmem (.param b) t' ::ₘ Γ', Δ'⟩) :
    Proves (GSNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  simp only [Finset.mem_union, not_or] at hfresh
  rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, hat⟩, hat'⟩
  rcases gsnf_substParam_proves ⟨d₁⟩ a b with ⟨d₁b⟩
  rcases gsnf_substParam_proves ⟨d₂⟩ a b with ⟨d₂b⟩
  simp only [substParamSequent_mk, substParamMultiset_cons, substParamMultiset_not_mem haΓ,
    substParamMultiset_not_mem haΔ, substParamFormula_memAtom, substParamTerm, ↓reduceIte,
    substParamTerm_not_mem hat, substParamTerm_not_mem hat'] at d₁b d₂b
  let φt' := memAtom memPred hmem (.param b) t'
  have c₁ := by simpa [φt', Multiset.cons_add, Multiset.add_cons] using TFODeriv.cut rfl e₁ d₁b
  have c₃ := by simpa [φt', Multiset.cons_add, Multiset.add_cons] using TFODeriv.cut rfl d₂b e₂
  have c₄ := by simpa [add_comm, add_left_comm, add_assoc] using
    TFODeriv.cut (spec := GSNF memPred hmem) rfl (.contrR φt' c₁) (.contrL φt' c₃)
  rw [show Γ + (Γ + (Γ' + Γ')) = Γ + ((Γ' + Γ') + Γ) by ac_rfl] at c₄
  have c₅ := contract_pair_ant (Γ' + Γ') Γ ⟨c₄⟩
  rw [show (Γ' + Γ') + Γ = Γ' + (Γ + Γ') by ac_rfl,
    show Δ + (Δ + (Δ' + Δ')) = (Δ + Δ') + (Δ + Δ') by ac_rfl] at c₅
  have c₆ : Proves (GSNF memPred hmem) ⟨Γ + Γ', (Δ + Δ') + (0 + (Δ + Δ'))⟩ := by
    simpa only [zero_add] using contract_pair_ant Γ Γ' c₅
  simpa only [zero_add] using contract_pair_suc 0 (Δ + Δ') c₆

/-- Principal cut reduction for `(⇒Abs)` (`nfAbsR`) vs `(Abs⇒)` (`nfAbsL`) in `GSNF` (`main.tex`,
line 943). -/
def gsnfPrincipalCutNfAbs {memPred : P} {hmem : ar memPred = 2}
    (x : ℕ) (t : TFOTerm P ar) {φ : TFOFormula P ar} {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNF memPred hmem) ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNF memPred hmem) ⟨instBVarFormula x t φ ::ₘ Γ', Δ'⟩) :
    TFODeriv (GSNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  .cut rfl d₁ d₂

end NFCalculi

end Papers.arxiv_2412_01414
