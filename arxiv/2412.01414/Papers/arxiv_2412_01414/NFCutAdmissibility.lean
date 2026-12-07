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
public import Papers.arxiv_2412_01414.NFTCalculi

/-!
# Cut Admissibility and Parameter Substitution in NF Sequent Calculi

Supports the analysis of the cut-elimination remarks in Section 4 (`main.tex`, lines 1022, 1111,
1181) of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of
Term-Forming Operators"* (`arXiv:2412.01414`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Failure of `ParamSubstClosed` (`not_paramSubstClosed_*`)**:
   Because Quine stratification `IsStratified` tracks free parameter levels, merging distinct
   parameters `[0/1]` can map `0 ∈ 1` (stratified) to `1 ∈ 1` (unstratified). Consequently
   `ParamSubstClosed` fails for `GSNF`, `GSNFCF`, `GTNF`, and `(GTNF ...).withoutCut`.
2. **Unconditional Cut-Free Admissibility in `GSNF`, `GTNF`, and `GTNF'`**:
   - `gsnf_cut_memAtom_admissible`: all `∈`-atom cuts `u ∈ v` (`LocallyClosedTerm v`) are cut-free
     admissible in `GSNF` via `(3LL)` and `(⇒=)` reflexivity.
   - `gsnf_cut_stratified_admissible`: all stratified locally closed cuts are cut-free admissible
     in `GSNF` via `(⇒Abs)`, `(Abs⇒)`, and `gsnf_cut_memAtom_admissible`.
   - `gsnf_witnessParam_cutFree`: parameter witness rule `(a⇒)` is cut-free admissible in `GSNF`.
   - `gtnf_cut_eq_admissible`: all locally closed identity cuts `t₁ = t₂` are cut-free admissible
     in `GTNF` via `(3LL')` and `(Ref)`.
   - `gtnf_cut_stratified_admissible`: all stratified locally closed cuts are cut-free admissible
     in `GTNF` via `(⇒:)`, `(:⇒)_2`, and `gtnf_cut_eq_admissible`.
   - `gtnf_eRule_cutFree`, `gtnf_trRule_cutFree`, `gtnfPrime_cutFree_iff_gtnf_cutFree`,
     `gtnfPrime_cut_eq_admissible`, `gtnfPrime_cut_stratified_admissible`.
3. **Parameter Substitution with Cut (`gtnf_substParam_proves`, `gtnfPrime_substParam_proves`)**:
   Extends `gsnf_substParam_proves` to `GTNF` and `GTNF'` by abstracting the substituted
   parameter to a bound variable before applying `(⇒∀)`, `(∀⇒)`, and `(Cut)`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFCutAdmissibility

variable {P : Type u} {ar : P → ℕ}

private def castSeqCA {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_castSeqCA {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeqCA d h).height = d.height := by
  subst h; rfl

private theorem substParamSequent_mk (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamSequent b₁ b₂ ⟨Γ, Δ⟩ =
      ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩ := rfl

private def castMixCA {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ₁⟩)
    (h₁ : Γ₁ = Γ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    (h₂ : Δ₁ = Δ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ₂⟩ :=
  TFODeriv.castAnt h₁ (TFODeriv.castSuc h₂ d)

private theorem locallyClosedFormula_of_not_mem_ca {φ : TFOFormula P ar}
    (h : LocallyClosedFormula φ) (x : ℕ) : x ∉ freeBVarsFormula φ := by
  rw [h]; exact Finset.notMem_empty x

mutual
  private theorem isStratifiedTermAt_congr_bvarLvl_ca {memPred : P} {hmem : ar memPred = 2}
      (b₁ b₂ p : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ)
      (h : ∀ y ∈ freeBVarsTerm t, b₁ y = b₂ y) :
      IsStratifiedTermAt memPred hmem b₁ p t lvl →
        IsStratifiedTermAt memPred hmem b₂ p t lvl := by
    cases t with
    | bvar y => intro ht; simpa [IsStratifiedTermAt, ← h y (by simp [freeBVarsTerm])] using ht
    | param a => exact id
    | tfo z ψ =>
      intro ht
      refine isStratifiedAt_congr_bvarLvl_ca (Function.update b₁ z (lvl - 1))
        (Function.update b₂ z (lvl - 1)) p ψ (fun y hy ↦ ?_) ht
      by_cases hyz : y = z
      · subst hyz; simp
      · simp only [Function.update, hyz]
        exact h y (by simp [freeBVarsTerm, hy, hyz])

  private theorem isStratifiedAt_congr_bvarLvl_ca {memPred : P} {hmem : ar memPred = 2}
      (b₁ b₂ p : ℕ → ℤ) (φ : TFOFormula P ar)
      (h : ∀ y ∈ freeBVarsFormula φ, b₁ y = b₂ y) :
      IsStratifiedAt memPred hmem b₁ p φ →
        IsStratifiedAt memPred hmem b₂ p φ := by
    cases φ with
    | pred q args =>
      rintro ⟨hq, l, h0, h1⟩
      refine ⟨hq, l, isStratifiedTermAt_congr_bvarLvl_ca b₁ b₂ p _ l (fun y hy ↦ h y ?_) h0,
        isStratifiedTermAt_congr_bvarLvl_ca b₁ b₂ p _ (l + 1) (fun y hy ↦ h y ?_) h1⟩ <;>
        exact mem_finUnion_iff.mpr ⟨_, hy⟩
    | eq t₁ t₂ =>
      rintro ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_congr_bvarLvl_ca b₁ b₂ p t₁ l
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedTermAt_congr_bvarLvl_ca b₁ b₂ p t₂ l
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | neg ψ =>
      exact isStratifiedAt_congr_bvarLvl_ca b₁ b₂ p ψ
        (fun y hy ↦ h y (by simpa [freeBVarsFormula]))
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      rintro ⟨h1, h2⟩
      exact ⟨
        isStratifiedAt_congr_bvarLvl_ca b₁ b₂ p ψ₁
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedAt_congr_bvarLvl_ca b₁ b₂ p ψ₂
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | all z ψ | ex z ψ =>
      rintro ⟨l, hl⟩
      refine ⟨l, isStratifiedAt_congr_bvarLvl_ca (Function.update b₁ z l)
        (Function.update b₂ z l) p ψ (fun y hy ↦ ?_) hl⟩
      by_cases hyz : y = z
      · subst hyz; simp
      · simp only [Function.update, hyz]
        exact h y (by simp [freeBVarsFormula, hy, hyz])
end

/-! ### Part 1: Failure of `ParamSubstClosed` for `GSNF` and `GTNF` -/

private theorem not_paramSubstClosed_of_mem {spec : CalcSpec P ar} (memPred : P)
    (hmem : ar memPred = 2) (hs : spec.isStratified = Set.ofPred (IsStratified memPred hmem)) :
    ¬ ParamSubstClosed spec := by
  intro hclosed
  have h01 : memAtom memPred hmem (.param 0) (.param 1) ∈ spec.isStratified := by
    rw [hs]; exact isStratified_param_mem_param memPred hmem (by decide)
  have hsub := hclosed.isStratified_closed (b₁ := 0) (b₂ := 1) h01
  rw [substParamFormula_memAtom] at hsub
  simp only [substParamTerm, ↓reduceIte] at hsub
  rw [hs] at hsub
  exact not_isStratified_param_mem_self memPred hmem 1 hsub

/-- `GSNF` fails `ParamSubstClosed` because parameter merging can break Quine stratification
(sending `0 ∈ 1` to `1 ∈ 1`). -/
theorem not_paramSubstClosed_GSNF (memPred : P) (hmem : ar memPred = 2) :
    ¬ ParamSubstClosed (GSNF memPred hmem) :=
  not_paramSubstClosed_of_mem memPred hmem rfl

/-- Cut-free `GSNF` also fails `ParamSubstClosed`. -/
theorem not_paramSubstClosed_GSNFCF (memPred : P) (hmem : ar memPred = 2) :
    ¬ ParamSubstClosed (GSNFCF memPred hmem) :=
  not_paramSubstClosed_of_mem memPred hmem rfl

/-- `GTNF` fails `ParamSubstClosed` because parameter merging can break Quine stratification. -/
theorem not_paramSubstClosed_GTNF (memPred : P) (hmem : ar memPred = 2) :
    ¬ ParamSubstClosed (GTNF memPred hmem) :=
  not_paramSubstClosed_of_mem memPred hmem rfl

/-- Cut-free `GTNF` also fails `ParamSubstClosed`. -/
theorem not_paramSubstClosed_GTNFCF (memPred : P) (hmem : ar memPred = 2) :
    ¬ ParamSubstClosed (GTNF memPred hmem).withoutCut :=
  not_paramSubstClosed_of_mem memPred hmem rfl

/-! ### Part 2: Unconditional Cut-Free Admissibility in `GSNF`, `GTNF`, and `GTNF'` -/

/-- Unconditional cut-free admissibility of membership-atom cuts `u ∈ v` in `GSNF` whenever
`LocallyClosedTerm v`, proved in one step via `(3LL)` and `(⇒=)` reflexivity. -/
noncomputable def gsnfCutMemAtomAdmissible {memPred : P} {hmem : ar memPred = 2}
    {u v : TFOTerm P ar} (hv : LocallyClosedTerm v)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, memAtom memPred hmem u v ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨memAtom memPred hmem u v ::ₘ Γ', Δ'⟩) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  .threeLL rfl rfl v v hv hv ⟨u, Or.inl ⟨rfl, rfl⟩⟩
    (gsnfReflEqCutFree v hv (Γ + Γ') (Δ + Δ'))
    (castMixCA (weakLMultiset Γ' (weakRMultiset Δ' d₁))
      (by ac_rfl) (by simp only [← Multiset.singleton_add]; ac_rfl))
    (castMixCA (weakLMultiset Γ (weakRMultiset Δ d₂))
      (by simp only [← Multiset.singleton_add]; ac_rfl) (by ac_rfl))

/-- Unconditional cut-free admissibility of membership-atom cuts `u ∈ v` in `GSNF`. -/
theorem gsnf_cut_memAtom_admissible {memPred : P} {hmem : ar memPred = 2}
    {u v : TFOTerm P ar} (hv : LocallyClosedTerm v)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, memAtom memPred hmem u v ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨memAtom memPred hmem u v ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  ⟨gsnfCutMemAtomAdmissible hv d₁ d₂⟩

/-- Unconditional cut-free admissibility in `GSNF` for every stratified locally closed formula
`φ`, proved via `(⇒Abs)`, `(Abs⇒)`, and `gsnfCutMemAtomAdmissible`. -/
noncomputable def gsnfCutStratifiedAdmissible {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} (hφ : LocallyClosedFormula φ)
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨φ ::ₘ Γ', Δ'⟩) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  have hlc_tfo : LocallyClosedTerm (.tfo 0 φ) := by
    rw [locallyClosedTerm_def, freeBVarsTerm, hφ]; simp
  have hinst : instBVarFormula 0 (.param 0) φ = φ :=
    instBVarFormula_not_mem (locallyClosedFormula_of_not_mem_ca hφ 0)
  have d₁' : TFODeriv (GSNFCF memPred hmem)
      ⟨Γ, memAtom memPred hmem (.param 0) (.tfo 0 φ) ::ₘ Δ⟩ :=
    .nfAbsR rfl rfl 0 (.param 0) (locallyClosedTerm_param 0) hstrat (by rw [hinst]; exact d₁)
  have d₂' : TFODeriv (GSNFCF memPred hmem)
      ⟨memAtom memPred hmem (.param 0) (.tfo 0 φ) ::ₘ Γ', Δ'⟩ :=
    .nfAbsL rfl rfl 0 (.param 0) (locallyClosedTerm_param 0) hstrat (by rw [hinst]; exact d₂)
  exact gsnfCutMemAtomAdmissible hlc_tfo d₁' d₂'

/-- Unconditional cut-free admissibility in `GSNF` for every stratified locally closed formula
`φ`. -/
theorem gsnf_cut_stratified_admissible {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} (hφ : LocallyClosedFormula φ)
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GSNFCF memPred hmem) ⟨Γ, φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GSNFCF memPred hmem) ⟨φ ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  ⟨gsnfCutStratifiedAdmissible hφ hstrat d₁ d₂⟩

/-- Cut-free admissibility of the S-theory parameter witness rule `(a⇒)` in `GSNF` for every
locally closed term `t` (strengthening `gsnf_witnessParam_admissible` to `CutFreeProves`). -/
theorem gsnf_witnessParam_cutFree {memPred : P} {hmem : ar memPred = 2}
    (a z : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t)
    (h : CutFreeProves (GSNF memPred hmem) ⟨.eq (.param a) t ::ₘ Γ, Δ⟩) :
    CutFreeProves (GSNF memPred hmem) ⟨Γ, Δ⟩ := by
  rcases h with ⟨d⟩
  let y := z + 1
  have hzy : z ≠ y := (Nat.succ_ne_self z).symm
  let V : TFOTerm P ar := .tfo y (.eq (.bvar y) (.bvar y))
  let T : TFOTerm P ar := .tfo y (.ex z (.eq (.bvar z) (.bvar y)))
  have hV_lc : LocallyClosedTerm V := by
    rw [locallyClosedTerm_def]; simp [V, freeBVarsTerm, freeBVarsFormula]
  have hT_lc : LocallyClosedTerm T := by
    rw [locallyClosedTerm_def]; ext w; simp [T, freeBVarsTerm, freeBVarsFormula]; omega
  have hV_strat : IsStratified memPred hmem (.eq (.bvar y) (.bvar y)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, by simp, by simp⟩
  have hT_strat : IsStratified memPred hmem (.ex z (.eq (.bvar z) (.bvar y))) :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, by simp, by simp⟩
  let c := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm V ∪ paramsTerm T)
  have dVT : TFODeriv (GSNFCF memPred hmem) ⟨Γ, .eq V T ::ₘ Δ⟩ := by
    refine .quineEqR rfl rfl c V T hV_lc hT_lc (freshParam_not_mem _) ?_ ?_
    · refine .nfAbsR rfl rfl y (.param c) (locallyClosedTerm_param c) hT_strat ?_
      have hi1 : instBVarFormula (P := P) (ar := ar) y (.param c)
          (.ex z (.eq (.bvar z) (.bvar y))) = .ex z (.eq (.bvar z) (.param c)) := by
        simp [instBVarFormula, instBVarTerm, hzy]
      rw [hi1]
      refine .exR rfl z (.param c) (locallyClosedTerm_param c) (fun _ ↦ trivial) ?_
      have hi2 : instBVarFormula (P := P) (ar := ar) z (.param c)
          (.eq (.bvar z) (.param c)) = .eq (.param c) (.param c) := by
        simp [instBVarFormula, instBVarTerm]
      rw [hi2]
      exact gsnfReflEqCutFree (.param c) (locallyClosedTerm_param c) _ _
    · refine .nfAbsR rfl rfl y (.param c) (locallyClosedTerm_param c) hV_strat ?_
      have hi1 : instBVarFormula (P := P) (ar := ar) y (.param c)
          (.eq (.bvar y) (.bvar y)) = .eq (.param c) (.param c) := by
        simp [instBVarFormula, instBVarTerm]
      rw [hi1]
      exact gsnfReflEqCutFree (.param c) (locallyClosedTerm_param c) _ _
  have dtV : TFODeriv (GSNFCF memPred hmem) ⟨Γ, memAtom memPred hmem t V ::ₘ Δ⟩ := by
    simp only [memAtom_def]
    refine .nfAbsR rfl rfl y t ht hV_strat ?_
    have hi : instBVarFormula (P := P) (ar := ar) y t (.eq (.bvar y) (.bvar y)) = .eq t t := by
      simp [instBVarFormula, instBVarTerm]
    rw [hi]
    exact gsnfReflEqCutFree t ht _ _
  have hfresh' : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula (.eq (.bvar z) t) := by
    simpa [paramsFormula, paramsTerm] using hfresh
  have hinstt : instBVarTerm z (.param a) t = t :=
    instBVarTerm_not_mem (by rw [ht]; exact Finset.notMem_empty z)
  have hexL : TFODeriv (GSNFCF memPred hmem) ⟨.ex z (.eq (.bvar z) t) ::ₘ Γ, Δ⟩ :=
    .exL rfl z a hfresh' (by simpa [instBVarFormula, instBVarTerm, hinstt] using d)
  have dtT : TFODeriv (GSNFCF memPred hmem) ⟨memAtom memPred hmem t T ::ₘ Γ, Δ⟩ := by
    simp only [memAtom_def]
    refine .nfAbsL rfl rfl y t ht hT_strat ?_
    have hi : instBVarFormula (P := P) (ar := ar) y t
        (.ex z (.eq (.bvar z) (.bvar y))) = .ex z (.eq (.bvar z) t) := by
      simp [instBVarFormula, instBVarTerm, hzy]
    rw [hi]
    exact hexL
  exact ⟨.threeLL rfl rfl V T hV_lc hT_lc ⟨t, Or.inl ⟨rfl, rfl⟩⟩ dVT dtV dtT⟩

/-- Unconditional cut-free admissibility of locally closed identity cuts `t₁ = t₂` in `GTNF`
via `(3LL')` and `(Ref)`. -/
noncomputable def gtnfCutEqAdmissible {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq t₁ t₂ ::ₘ Γ', Δ'⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ + Γ', Δ + Δ'⟩ :=
  .threeLLPrime rfl t₁ t₁ t₂ ht₁ ht₁ ht₂
    (gtnfReflEqCutFree t₁ ht₁ (Γ + Γ') (Δ + Δ'))
    (castMixCA (weakLMultiset Γ' (weakRMultiset Δ' d₁))
      (by ac_rfl) (by simp only [← Multiset.singleton_add]; ac_rfl))
    (castMixCA (weakLMultiset Γ (weakRMultiset Δ d₂))
      (by simp only [← Multiset.singleton_add]; ac_rfl) (by ac_rfl))

/-- Unconditional cut-free admissibility of locally closed identity cuts `t₁ = t₂` in `GTNF`. -/
theorem gtnf_cut_eq_admissible {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq t₁ t₂ ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  ⟨gtnfCutEqAdmissible ht₁ ht₂ d₁ d₂⟩

/-- Unconditional cut-free admissibility in `GTNF` for every stratified locally closed formula
`φ`, proved via `(⇒:)`, `(:⇒)_2`, and `gtnfCutEqAdmissible`. -/
noncomputable def gtnfCutStratifiedAdmissible {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} (hφ : LocallyClosedFormula φ)
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨φ ::ₘ Γ', Δ'⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ + Γ', Δ + Δ'⟩ := by
  let V : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.bvar 0))
  let x := freshParam (nfAllBVarsFormula φ)
  let ψ : TFOFormula P ar := .and (memAtom memPred hmem (.bvar x) V) φ
  let u : TFOTerm P ar := .tfo x ψ
  have htV : LocallyClosedTerm V := by
    rw [locallyClosedTerm_def]; simp [V, freeBVarsTerm, freeBVarsFormula]
  have htu : LocallyClosedTerm u := by
    rw [locallyClosedTerm_def, freeBVarsTerm]
    ext w
    simp only [Finset.mem_erase, Finset.mem_union, Finset.notMem_empty, iff_false, not_and,
      not_or, ψ, freeBVarsFormula]
    intro hwx
    constructor
    · intro hw1
      rw [freeBVarsFormula_memAtom, freeBVarsTerm, Finset.mem_union,
        Finset.mem_singleton] at hw1
      exact hw1.elim hwx fun hwV ↦ by rw [htV] at hwV; exact Finset.notMem_empty w hwV
    · exact locallyClosedFormula_of_not_mem_ca hφ w
  have hstrat_ψ : IsStratified memPred hmem ψ := by
    rcases hstrat with ⟨bvarLvl, paramLvl, hb⟩
    refine ⟨Function.update bvarLvl x 0, paramLvl, ?_, ?_⟩
    · refine (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr
        ⟨0, by simp [Function.update], ⟨0, by simp [Function.update]⟩⟩
    · refine isStratifiedAt_congr_bvarLvl_ca bvarLvl (Function.update bvarLvl x 0) paramLvl φ
        (fun w hw ↦ ?_) hb
      have hwx : w ≠ x := fun heq ↦ by
        subst heq; exact locallyClosedFormula_of_not_mem_ca hφ _ hw
      simp [Function.update, hwx]
  have hxV : x ∉ freeBVarsTerm V := by rw [htV]; exact Finset.notMem_empty x
  have hinst_mem (b : ℕ) :
      instBVarFormula x (.param b) ψ = .and (memAtom memPred hmem (.param b) V) φ := by
    simp only [ψ, instBVarFormula, instBVarFormula_memAtom, instBVarTerm, ↓reduceIte,
      instBVarTerm_not_mem hxV, instBVarFormula_not_mem (locallyClosedFormula_of_not_mem_ca hφ x)]
  let a := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula ψ ∪ paramsTerm V)
  have ha : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula ψ ∪ paramsTerm V :=
    freshParam_not_mem _
  have p₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq V u ::ₘ Δ⟩ := by
    refine .nfTennantR rfl rfl x a V htV htu hstrat_ψ ha ?_ ?_
    · rw [hinst_mem a]
      exact .andL (.ax (memAtom memPred hmem (.param a) V) (φ ::ₘ Γ) Δ)
    · rw [hinst_mem a]
      exact .andR (.ax (memAtom memPred hmem (.param a) V) Γ Δ)
        (.weakL (memAtom memPred hmem (.param a) V) d₁)
  have h0V : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨Γ', memAtom memPred hmem (.param 0) V ::ₘ Δ'⟩ := by
    refine gtnfAbsRParam 0 0 htV (isStratified_eq_bvar_self memPred hmem 0) ?_
    simpa [instBVarFormula, instBVarTerm] using
      gtnfReflEqCutFree (memPred := memPred) (hmem := hmem) (.param 0)
        (locallyClosedTerm_param 0) Γ' Δ'
  have p₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq V u ::ₘ Γ', Δ'⟩ := by
    refine .nfTennantL2 rfl rfl x 0 V htV htu hstrat_ψ h0V ?_
    rw [hinst_mem 0]
    exact .andL (.weakL (memAtom memPred hmem (.param 0) V) d₂)
  exact gtnfCutEqAdmissible htV htu p₁ p₂

/-- Unconditional cut-free admissibility in `GTNF` for every stratified locally closed formula
`φ`. -/
theorem gtnf_cut_stratified_admissible {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} (hφ : LocallyClosedFormula φ)
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨φ ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ :=
  ⟨gtnfCutStratifiedAdmissible hφ hstrat d₁ d₂⟩

/-- Cut-free admissibility of rule `(E)` in `GTNF`. -/
noncomputable def gtnfERuleCutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq (.param b) t ::ₘ Γ, Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
  have hd₂' : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨.eq (.param b) t ::ₘ .eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
    castMixCA (.weakL (.eq (.param a) (.param b)) d₂)
      (by simp only [← Multiset.singleton_add]; ac_rfl) rfl
  have hbt : TFODeriv (GTNF memPred hmem).withoutCut
      ⟨.eq t (.param b) ::ₘ .eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
    castMixCA (gtnfCutEqAdmissible (locallyClosedTerm_param b) ht
      (gtnfSymmEqCutFree t (.param b) ht (locallyClosedTerm_param b)) hd₂')
      (by simp only [Multiset.singleton_add]) (by simp only [zero_add])
  .threeLLPrime rfl (.param a) t (.param b)
    (locallyClosedTerm_param a) ht (locallyClosedTerm_param b)
    (.weakL (.eq (.param a) (.param b)) d₁) (.ax (.eq (.param a) (.param b)) Γ Δ) hbt

/-- Cut-free admissibility of rule `(E)` in `GTNF` as a `CutFreeProves` theorem. -/
theorem gtnf_eRule_cutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq (.param b) t ::ₘ Γ, Δ⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
  ⟨gtnfERuleCutFree a b t ht d₁ d₂⟩

/-- Cut-free admissibility of rule `(Tr)` in `GTNF`. -/
noncomputable def gtnfTrRuleCutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq t (.param b) ::ₘ Γ, Δ⟩) :
    TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
  .threeLLPrime rfl (.param a) t (.param b)
    (locallyClosedTerm_param a) ht (locallyClosedTerm_param b)
    (.weakL (.eq (.param a) (.param b)) d₁) (.ax (.eq (.param a) (.param b)) Γ Δ)
    (castMixCA (.weakL (.eq (.param a) (.param b)) d₂)
      (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)

/-- Cut-free admissibility of rule `(Tr)` in `GTNF` as a `CutFreeProves` theorem. -/
theorem gtnf_trRule_cutFree {memPred : P} {hmem : ar memPred = 2}
    (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.eq t (.param b) ::ₘ Γ, Δ⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩ :=
  ⟨gtnfTrRuleCutFree a b t ht d₁ d₂⟩

private theorem gtnfPrime_cutFree_to_gtnf_cutFree_thm {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GTNFPrime memPred hmem).withoutCut s) :
    CutFreeProves (GTNF memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx h => cases h
  | cut h _ _ => change false = true at h; cases h
  | weakL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih with ⟨c⟩
    exact ⟨TFODeriv.allL (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
  | allR _ x a hf _ ih => rcases ih with ⟨c⟩; exact ⟨.allR rfl x a hf c⟩
  | exL _ x a hf _ ih => rcases ih with ⟨c⟩; exact ⟨.exL rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih with ⟨c⟩
    exact ⟨TFODeriv.exR (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
  | ref _ t ht _ ih => rcases ih with ⟨c⟩; exact ⟨.ref rfl t ht c⟩
  | nfTennantR hnf _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantR (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x a t ht htφ hs hf c₁ c₂⟩
  | nfTennantL1 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantL1 (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | nfTennantL2 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantL2 (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | twoLLDoublePrime hnf _ x t t' ht ht' hφ _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact gtnf_twoLLDoublePrime_cutFree x t t' ht ht' hφ c₁ c₂
  | trRule _ a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨gtnfTrRuleCutFree a b t ht c₁ c₂⟩
  | eRule _ a b t ht _ _ ih₁ ih₂ =>
    rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨gtnfERuleCutFree a b t ht c₁ c₂⟩
  | threeLLPrimeRestricted _ t t' t'' ht ht' ht'' _ _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁, ih₂, ih₃ with ⟨⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩⟩
    exact ⟨.threeLLPrime rfl t t' t'' ht ht' ht'' c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLPrime _ h | threeLLPrime h => exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

private theorem gtnf_cutFree_to_gtnfPrime_cutFree_thm {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem).withoutCut s) :
    CutFreeProves (GTNFPrime memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx h => cases h
  | cut h _ _ => change false = true at h; cases h
  | weakL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ => rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih with ⟨c⟩
    exact ⟨TFODeriv.allL (spec := (GTNFPrime memPred hmem).withoutCut) rfl x t ht hp c⟩
  | allR _ x a hf _ ih => rcases ih with ⟨c⟩; exact ⟨.allR rfl x a hf c⟩
  | exL _ x a hf _ ih => rcases ih with ⟨c⟩; exact ⟨.exL rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih with ⟨c⟩
    exact ⟨TFODeriv.exR (spec := (GTNFPrime memPred hmem).withoutCut) rfl x t ht hp c⟩
  | ref _ t ht _ ih => rcases ih with ⟨c⟩; exact ⟨.ref rfl t ht c⟩
  | nfTennantR hnf _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantR (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x a t ht htφ hs hf c₁ c₂⟩
  | nfTennantL1 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantL1 (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | nfTennantL2 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨TFODeriv.nfTennantL2 (spec := (GTNFPrime memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | twoLLPrime hnf _ x t t' ht ht' args _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁, ih₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.twoLLDoublePrime rfl rfl x t t' ht ht' (Or.inl ⟨args, rfl⟩) c₁ c₂⟩
  | threeLLPrime _ t t' t'' ht ht' ht'' _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁, ih₂, ih₃ with ⟨⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩⟩
    exact ⟨gtnfPrimeThreeLLPrimeCutFree t t' t'' ht ht' ht'' c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLDoublePrime _ h | trRule h | eRule h | threeLLPrimeRestricted h =>
    exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

/-- Cut-free deductive equivalence between `GTNF'` (`GTNFPrime`) and `GTNF`. -/
theorem gtnfPrime_cutFree_iff_gtnf_cutFree (memPred : P) (hmem : ar memPred = 2)
    (s : Sequent P ar) :
    CutFreeProves (GTNFPrime memPred hmem) s ↔ CutFreeProves (GTNF memPred hmem) s :=
  ⟨fun ⟨d⟩ ↦ gtnfPrime_cutFree_to_gtnf_cutFree_thm d,
   fun ⟨d⟩ ↦ gtnf_cutFree_to_gtnfPrime_cutFree_thm d⟩

/-- Cut-free admissibility of identity cuts in `GTNF'`. -/
theorem gtnfPrime_cut_eq_admissible {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨.eq t₁ t₂ ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNFPrime memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  rcases gtnfPrime_cutFree_to_gtnf_cutFree_thm d₁ with ⟨c₁⟩
  rcases gtnfPrime_cutFree_to_gtnf_cutFree_thm d₂ with ⟨c₂⟩
  exact (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mpr
    ⟨gtnfCutEqAdmissible ht₁ ht₂ c₁ c₂⟩

/-- Cut-free admissibility of stratified locally closed cuts in `GTNF'`. -/
theorem gtnfPrime_cut_stratified_admissible {memPred : P} {hmem : ar memPred = 2}
    {φ : TFOFormula P ar} (hφ : LocallyClosedFormula φ)
    (hstrat : IsStratified memPred hmem φ)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, φ ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨φ ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNFPrime memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  rcases gtnfPrime_cutFree_to_gtnf_cutFree_thm d₁ with ⟨c₁⟩
  rcases gtnfPrime_cutFree_to_gtnf_cutFree_thm d₂ with ⟨c₂⟩
  exact (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mpr
    ⟨gtnfCutStratifiedAdmissible hφ hstrat c₁ c₂⟩

/-! ### Part 3: Parameter Substitution Admissibility for `GTNF` and `GTNF'` (with Cut) -/

mutual
  private def paramToBVarTermCE (b₁ z : ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => .bvar x
    | .param a => if a = b₁ then .bvar z else .param a
    | .tfo x φ => .tfo x (paramToBVarFormulaCE b₁ z φ)

  private def paramToBVarFormulaCE (b₁ z : ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ paramToBVarTermCE b₁ z (args i)
    | .eq t₁ t₂ => .eq (paramToBVarTermCE b₁ z t₁) (paramToBVarTermCE b₁ z t₂)
    | .neg φ => .neg (paramToBVarFormulaCE b₁ z φ)
    | .and φ ψ => .and (paramToBVarFormulaCE b₁ z φ) (paramToBVarFormulaCE b₁ z ψ)
    | .or φ ψ => .or (paramToBVarFormulaCE b₁ z φ) (paramToBVarFormulaCE b₁ z ψ)
    | .imp φ ψ => .imp (paramToBVarFormulaCE b₁ z φ) (paramToBVarFormulaCE b₁ z ψ)
    | .iff φ ψ => .iff (paramToBVarFormulaCE b₁ z φ) (paramToBVarFormulaCE b₁ z ψ)
    | .all x φ => .all x (paramToBVarFormulaCE b₁ z φ)
    | .ex x φ => .ex x (paramToBVarFormulaCE b₁ z φ)
end

mutual
  private theorem paramsTerm_paramToBVarTermCE_subset (b₁ z : ℕ) (t : TFOTerm P ar) :
      paramsTerm (paramToBVarTermCE b₁ z t) ⊆ paramsTerm t := by
    cases t with
    | bvar _ => exact Finset.Subset.refl _
    | param a => by_cases h : a = b₁ <;> simp [paramToBVarTermCE, h, paramsTerm]
    | tfo x φ => exact paramsFormula_paramToBVarFormulaCE_subset b₁ z φ

  private theorem paramsFormula_paramToBVarFormulaCE_subset (b₁ z : ℕ) (φ : TFOFormula P ar) :
      paramsFormula (paramToBVarFormulaCE b₁ z φ) ⊆ paramsFormula φ := by
    cases φ with
    | pred _ args =>
      intro a ha; simp only [paramToBVarFormulaCE, paramsFormula, mem_finUnion_iff] at ha ⊢
      rcases ha with ⟨i, hi⟩; exact ⟨i, paramsTerm_paramToBVarTermCE_subset b₁ z (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union (paramsTerm_paramToBVarTermCE_subset b₁ z t₁)
        (paramsTerm_paramToBVarTermCE_subset b₁ z t₂)
    | neg ψ => exact paramsFormula_paramToBVarFormulaCE_subset b₁ z ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact Finset.union_subset_union (paramsFormula_paramToBVarFormulaCE_subset b₁ z ψ₁)
        (paramsFormula_paramToBVarFormulaCE_subset b₁ z ψ₂)
    | all _ ψ | ex _ ψ => exact paramsFormula_paramToBVarFormulaCE_subset b₁ z ψ
end

mutual
  private theorem instBVarTerm_z_paramToBVarTermCE {b₁ z c : ℕ} (s : TFOTerm P ar)
      (hz : z ∉ nfAllBVarsTerm s) :
      instBVarTerm z (.param c) (paramToBVarTermCE b₁ z s) = substParamTerm b₁ c s := by
    cases s with
    | bvar y =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hz
      simp [paramToBVarTermCE, instBVarTerm, substParamTerm, Ne.symm hz]
    | param a => by_cases h : a = b₁ <;> simp [paramToBVarTermCE, instBVarTerm, substParamTerm, h]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hz
      simp only [paramToBVarTermCE, instBVarTerm, substParamTerm, Ne.symm hz.1, ↓reduceIte,
        TFOTerm.tfo.injEq, true_and]
      exact instBVarFormula_z_paramToBVarFormulaCE ψ hz.2

  private theorem instBVarFormula_z_paramToBVarFormulaCE {b₁ z c : ℕ} (φ : TFOFormula P ar)
      (hz : z ∉ nfAllBVarsFormula φ) :
      instBVarFormula z (.param c) (paramToBVarFormulaCE b₁ z φ) = substParamFormula b₁ c φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hz
      simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, TFOFormula.pred.injEq,
        heq_eq_eq, true_and]
      funext i; exact instBVarTerm_z_paramToBVarTermCE (args i) (hz i)
    | eq t₁ t₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormulaCE, instBVarFormula, substParamFormula,
        instBVarTerm_z_paramToBVarTermCE t₁ hz.1, instBVarTerm_z_paramToBVarTermCE t₂ hz.2]
    | neg ψ =>
      simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, TFOFormula.neg.injEq]
      exact instBVarFormula_z_paramToBVarFormulaCE ψ hz
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormulaCE, instBVarFormula, substParamFormula,
        instBVarFormula_z_paramToBVarFormulaCE ψ₁ hz.1,
        instBVarFormula_z_paramToBVarFormulaCE ψ₂ hz.2]
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      simp [paramToBVarFormulaCE, instBVarFormula, substParamFormula, Ne.symm hz.1,
        instBVarFormula_z_paramToBVarFormulaCE ψ hz.2]
end

mutual
  private theorem instBVarTerm_z_instBVar_x_paramToBVarTermCE {b₁ z c x b' : ℕ}
      (hzx : z ≠ x) (s : TFOTerm P ar) (hz : z ∉ nfAllBVarsTerm s) :
      instBVarTerm z (.param c) (instBVarTerm x (.param b') (paramToBVarTermCE b₁ z s)) =
        instBVarTerm x (.param b') (substParamTerm b₁ c s) := by
    cases s with
    | bvar y =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hz
      by_cases hyx : y = x
      · subst hyx; simp [paramToBVarTermCE, instBVarTerm, substParamTerm]
      · simp [paramToBVarTermCE, instBVarTerm, substParamTerm, hyx, Ne.symm hz]
    | param a =>
      by_cases h : a = b₁ <;> simp [paramToBVarTermCE, instBVarTerm, substParamTerm, h, hzx]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hz
      by_cases hwx : w = x
      · subst hwx
        simp only [paramToBVarTermCE, instBVarTerm, substParamTerm, ↓reduceIte,
          Ne.symm hz.1, TFOTerm.tfo.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormulaCE ψ hz.2
      · simp only [paramToBVarTermCE, instBVarTerm, substParamTerm, hwx, ↓reduceIte,
          Ne.symm hz.1, TFOTerm.tfo.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ hz.2

  private theorem instBVarFormula_z_instBVar_x_paramToBVarFormulaCE {b₁ z c x b' : ℕ}
      (hzx : z ≠ x) (φ : TFOFormula P ar) (hz : z ∉ nfAllBVarsFormula φ) :
      instBVarFormula z (.param c)
          (instBVarFormula x (.param b') (paramToBVarFormulaCE b₁ z φ)) =
        instBVarFormula x (.param b') (substParamFormula b₁ c φ) := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hz
      simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, TFOFormula.pred.injEq,
        heq_eq_eq, true_and]
      funext i; exact instBVarTerm_z_instBVar_x_paramToBVarTermCE hzx (args i) (hz i)
    | eq t₁ t₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormulaCE, instBVarFormula, substParamFormula,
        instBVarTerm_z_instBVar_x_paramToBVarTermCE hzx t₁ hz.1,
        instBVarTerm_z_instBVar_x_paramToBVarTermCE hzx t₂ hz.2]
    | neg ψ =>
      simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, TFOFormula.neg.injEq]
      exact instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ hz
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hz
      simp [paramToBVarFormulaCE, instBVarFormula, substParamFormula,
        instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ₁ hz.1,
        instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ₂ hz.2]
    | all w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      by_cases hwx : w = x
      · subst hwx
        simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, ↓reduceIte,
          Ne.symm hz.1, TFOFormula.all.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormulaCE ψ hz.2
      · simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, hwx, ↓reduceIte,
          Ne.symm hz.1, TFOFormula.all.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ hz.2
    | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hz
      by_cases hwx : w = x
      · subst hwx
        simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, ↓reduceIte,
          Ne.symm hz.1, TFOFormula.ex.injEq, true_and]
        exact instBVarFormula_z_paramToBVarFormulaCE ψ hz.2
      · simp only [paramToBVarFormulaCE, instBVarFormula, substParamFormula, hwx, ↓reduceIte,
          Ne.symm hz.1, TFOFormula.ex.injEq, true_and]
        exact instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx ψ hz.2
end

private def gtnf_abs_iff_subst_deriv {memPred : P} {hmem : ar memPred = 2}
    (x b' : ℕ) {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) (b₁ b₂ : ℕ) :
    TFODeriv (GTNF memPred hmem)
      ⟨0, TFOFormula.iff (memAtom memPred hmem (.param b') (.tfo x (substParamFormula b₁ b₂ φ)))
        (instBVarFormula x (.param b') (substParamFormula b₁ b₂ φ)) ::ₘ 0⟩ := by
  let z := freshParam (nfAllBVarsFormula φ ∪ {x})
  have hz_mem : z ∉ nfAllBVarsFormula φ ∪ {x} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz_mem
  rcases hz_mem with ⟨hz, hzx⟩
  let ψ := paramToBVarFormulaCE b₁ z φ
  let F : TFOFormula P ar :=
    .iff (memAtom memPred hmem (.param b') (.tfo x ψ)) (instBVarFormula x (.param b') ψ)
  let c := freshParam (paramsFormula φ ∪ {b'})
  have hc_mem : c ∉ paramsFormula φ ∪ {b'} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hc_mem
  rcases hc_mem with ⟨hcφ, hcb'⟩
  have hinst_eq (p : ℕ) :
      instBVarFormula z (.param p) F =
        .iff (memAtom memPred hmem (.param b') (.tfo x (substParamFormula b₁ p φ)))
          (instBVarFormula x (.param b') (substParamFormula b₁ p φ)) := by
    simp only [F, ψ, instBVarFormula, instBVarFormula_memAtom, instBVarTerm, Ne.symm hzx,
      ↓reduceIte, instBVarFormula_z_paramToBVarFormulaCE φ hz,
      instBVarFormula_z_instBVar_x_paramToBVarFormulaCE hzx φ hz]
  have hcF : c ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula F := by
    simp only [F, ψ, paramsMultiset_zero, Finset.empty_union, paramsFormula, paramsFormula_memAtom,
      paramsTerm, Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨⟨hcb', fun h ↦ hcφ (paramsFormula_paramToBVarFormulaCE_subset b₁ z φ h)⟩, fun h ↦ ?_⟩
    rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset x (.param b') _ h) with
      h1 | h2
    · exact hcφ (paramsFormula_paramToBVarFormulaCE_subset b₁ z φ h1)
    · simp only [paramsTerm, Finset.mem_singleton] at h2; exact hcb' h2
  have htφ_c : LocallyClosedTerm (.tfo x (substParamFormula b₁ c φ)) :=
    (locallyClosedTerm_substParam b₁ c (.tfo x φ)).mpr htφ
  have hstrat_c : IsStratified memPred hmem (substParamFormula b₁ c φ) :=
    isStratified_substParam_fresh b₁ c hcφ hstrat
  have dc : TFODeriv (GTNF memPred hmem) ⟨0, {instBVarFormula z (.param c) F}⟩ := by
    rw [hinst_eq c]
    exact derivOfWithoutCut (.iffR
      (gtnfAbsLParam x b' htφ_c hstrat_c (.ax _ _ 0))
      (gtnfAbsRParam x b' htφ_c hstrat_c (.ax _ 0 _)))
  have d_all : TFODeriv (GTNF memPred hmem) ⟨0, {.all z F}⟩ := .allR rfl z c hcF dc
  have d_elim : TFODeriv (GTNF memPred hmem) ⟨{.all z F}, {instBVarFormula z (.param b₂) F}⟩ :=
    .allL rfl z (.param b₂) (locallyClosedTerm_param b₂) (fun _ ↦ trivial) (.ax _ 0 0)
  have d_res : TFODeriv (GTNF memPred hmem) ⟨0, {instBVarFormula z (.param b₂) F}⟩ := by
    simpa only [zero_add] using TFODeriv.cut (spec := GTNF memPred hmem) rfl d_all d_elim
  rwa [hinst_eq b₂] at d_res

private def gtnf_ext_impl_subst_deriv {memPred : P} {hmem : ar memPred = 2}
    (t' : TFOTerm P ar) (ht' : LocallyClosedTerm t')
    (x w : ℕ) {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ))
    (hstrat : IsStratified memPred hmem φ) (b₁ b₂ : ℕ) :
    TFODeriv (GTNF memPred hmem)
      ⟨0, TFOFormula.imp (.all w (.iff (memAtom memPred hmem (.bvar w) t')
        (memAtom memPred hmem (.bvar w) (.tfo x (substParamFormula b₁ b₂ φ)))))
        (.eq t' (.tfo x (substParamFormula b₁ b₂ φ))) ::ₘ 0⟩ := by
  let z := freshParam (nfAllBVarsFormula φ ∪ {x, w})
  have hz_mem : z ∉ nfAllBVarsFormula φ ∪ {x, w} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
  rcases hz_mem with ⟨hz, hzx, hzw⟩
  let ψ := paramToBVarFormulaCE b₁ z φ
  let F : TFOFormula P ar :=
    .imp (.all w (.iff (memAtom memPred hmem (.bvar w) t')
      (memAtom memPred hmem (.bvar w) (.tfo x ψ))))
      (.eq t' (.tfo x ψ))
  let c := freshParam (paramsFormula φ ∪ paramsTerm t')
  have hc_mem : c ∉ paramsFormula φ ∪ paramsTerm t' := freshParam_not_mem _
  simp only [Finset.mem_union, not_or] at hc_mem
  rcases hc_mem with ⟨hcφ, hct'⟩
  have hzt' : z ∉ freeBVarsTerm t' := by rw [ht']; exact Finset.notMem_empty z
  have hinst_eq (p : ℕ) :
      instBVarFormula z (.param p) F =
        .imp (.all w (.iff (memAtom memPred hmem (.bvar w) t')
          (memAtom memPred hmem (.bvar w) (.tfo x (substParamFormula b₁ p φ)))))
          (.eq t' (.tfo x (substParamFormula b₁ p φ))) := by
    simp only [F, ψ, instBVarFormula, instBVarFormula_memAtom, instBVarTerm, Ne.symm hzx,
      Ne.symm hzw, ↓reduceIte, instBVarTerm_not_mem hzt',
      instBVarFormula_z_paramToBVarFormulaCE φ hz]
  have hcF : c ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula F := by
    simp only [F, ψ, paramsMultiset_zero, Finset.empty_union, paramsFormula, paramsFormula_memAtom,
      paramsTerm, Finset.mem_union, not_or]
    exact ⟨⟨hct', fun h ↦ hcφ (paramsFormula_paramToBVarFormulaCE_subset b₁ z φ h)⟩, hct',
      fun h ↦ hcφ (paramsFormula_paramToBVarFormulaCE_subset b₁ z φ h)⟩
  have htφ_c : LocallyClosedTerm (.tfo x (substParamFormula b₁ c φ)) :=
    (locallyClosedTerm_substParam b₁ c (.tfo x φ)).mpr htφ
  have hstrat_c : IsStratified memPred hmem (substParamFormula b₁ c φ) :=
    isStratified_substParam_fresh b₁ c hcφ hstrat
  have dc : TFODeriv (GTNF memPred hmem) ⟨0, {instBVarFormula z (.param c) F}⟩ := by
    rw [hinst_eq c]
    let φc := substParamFormula b₁ c φ
    let a := freshParam (paramsTerm t' ∪ paramsFormula φc)
    have ha : a ∉ paramsTerm t' ∪ paramsFormula φc := freshParam_not_mem _
    simp only [Finset.mem_union, not_or] at ha
    have hwt' : w ∉ freeBVarsTerm t' := by rw [ht']; exact Finset.notMem_empty w
    have hwφc : w ∉ freeBVarsTerm (.tfo x φc) := by
      rw [htφ_c]; exact Finset.notMem_empty w
    let hall : TFOFormula P ar :=
      .all w (.iff (memAtom memPred hmem (.bvar w) t')
        (memAtom memPred hmem (.bvar w) (.tfo x φc)))
    have hinst_w :
        instBVarFormula w (.param a) (.iff (memAtom memPred hmem (.bvar w) t')
          (memAtom memPred hmem (.bvar w) (.tfo x φc))) =
          .iff (memAtom memPred hmem (.param a) t')
            (memAtom memPred hmem (.param a) (.tfo x φc)) := by
      rw [instBVarFormula, instBVarFormula_memAtom, instBVarFormula_memAtom, instBVarTerm]
      simp only [↓reduceIte, instBVarTerm_not_mem hwt', instBVarTerm_not_mem hwφc]
    have he1 : TFODeriv (GTNF memPred hmem).withoutCut
        ⟨memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ hall ::ₘ 0,
          memAtom memPred hmem (.param a) t' ::ₘ 0⟩ := by
      rw [Multiset.cons_swap]
      refine .allL rfl w (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
      rw [hinst_w]
      exact .iffL
        (castMixCA (.ax (memAtom memPred hmem (.param a) (.tfo x φc)) 0
          (memAtom memPred hmem (.param a) t' ::ₘ memAtom memPred hmem (.param a) t' ::ₘ 0))
          rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
        (.ax (memAtom memPred hmem (.param a) t')
          (memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ
            memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ 0) 0)
    have he2 : TFODeriv (GTNF memPred hmem).withoutCut
        ⟨memAtom memPred hmem (.param a) t' ::ₘ hall ::ₘ 0,
          memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ 0⟩ := by
      rw [Multiset.cons_swap]
      refine .allL rfl w (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) ?_
      rw [hinst_w]
      exact .iffL
        (.ax (memAtom memPred hmem (.param a) t') 0
          (memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ
            memAtom memPred hmem (.param a) (.tfo x φc) ::ₘ 0))
        (castMixCA (.ax (memAtom memPred hmem (.param a) (.tfo x φc))
          (memAtom memPred hmem (.param a) t' ::ₘ memAtom memPred hmem (.param a) t' ::ₘ 0) 0)
          (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)
    have p1 : TFODeriv (GTNF memPred hmem).withoutCut
        ⟨instBVarFormula x (.param a) φc ::ₘ hall ::ₘ 0,
          memAtom memPred hmem (.param a) t' ::ₘ 0⟩ :=
      .ref rfl (.tfo x φc) htφ_c (.nfTennantL1 rfl rfl x a (.tfo x φc) htφ_c htφ_c hstrat_c
        (.ax _ _ _) (by
          rw [← memAtom_def memPred hmem]
          exact castMixCA (.weakL (instBVarFormula x (.param a) φc) he1)
            (by simp only [← Multiset.singleton_add]; ac_rfl) rfl))
    have p2 : TFODeriv (GTNF memPred hmem).withoutCut
        ⟨memAtom memPred hmem (.param a) t' ::ₘ hall ::ₘ 0,
          instBVarFormula x (.param a) φc ::ₘ 0⟩ :=
      .ref rfl (.tfo x φc) htφ_c (.nfTennantL2 rfl rfl x a (.tfo x φc) htφ_c htφ_c hstrat_c
        (by
          rw [← memAtom_def memPred hmem]
          exact castMixCA (.weakR (instBVarFormula x (.param a) φc) he2)
            rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
        (.ax _ _ 0))
    exact derivOfWithoutCut (.impR (.nfTennantR rfl rfl x a t' ht' htφ_c hstrat_c
      (by simp [paramsFormula, paramsFormula_memAtom, paramsTerm, ha.1,
        show a ∉ paramsFormula (substParamFormula b₁ c φ) from ha.2]) p1 p2))
  have d_all : TFODeriv (GTNF memPred hmem) ⟨0, {.all z F}⟩ := .allR rfl z c hcF dc
  have d_elim : TFODeriv (GTNF memPred hmem) ⟨{.all z F}, {instBVarFormula z (.param b₂) F}⟩ :=
    .allL rfl z (.param b₂) (locallyClosedTerm_param b₂) (fun _ ↦ trivial) (.ax _ 0 0)
  have d_res : TFODeriv (GTNF memPred hmem) ⟨0, {instBVarFormula z (.param b₂) F}⟩ := by
    simpa only [zero_add] using TFODeriv.cut (spec := GTNF memPred hmem) rfl d_all d_elim
  rwa [hinst_eq b₂] at d_res

private theorem gtnf_substParam_proves_aux {memPred : P} {hmem : ar memPred = 2} :
    ∀ (k : ℕ) {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem) s),
      d.height ≤ k → ∀ (b₁ b₂ : ℕ),
        Proves (GTNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s d hk b₁ b₂
    cases d with
    | ax ψ Γ₀ Δ₀ =>
      exact ⟨castSeqCA (.ax (substParamFormula b₁ b₂ ψ) (substParamMultiset b₁ b₂ Γ₀)
        (substParamMultiset b₁ b₂ Δ₀)) (by simp [substParamSequent_mk])⟩
    | extraAx hs => cases hs
    | @cut _ φ Γ₁ Δ₁ Γ₂ Δ₂ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₁,
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₁⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ₂,
            substParamMultiset b₁ b₂ Δ₂⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.cut rfl hd₁' hd₂') (by simp [substParamSequent_mk])⟩
    | @weakL φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.weakL (substParamFormula b₁ b₂ φ) hd₁') (by simp [substParamSequent_mk])⟩
    | @weakR φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.weakR (substParamFormula b₁ b₂ φ) hd₁') (by simp [substParamSequent_mk])⟩
    | @contrL φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamFormula b₁ b₂ φ ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.contrL (substParamFormula b₁ b₂ φ) hd₁') (by simp [substParamSequent_mk])⟩
    | @contrR φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, substParamFormula b₁ b₂ φ ::ₘ
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.contrR (substParamFormula b₁ b₂ φ) hd₁') (by simp [substParamSequent_mk])⟩
    | @negL φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.negL hd₁') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @negR φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.negR hd₁') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @andL φ ψ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamFormula b₁ b₂ ψ ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.andL hd₁') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @andR φ ψ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.andR hd₁' hd₂') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @orL φ ψ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.orL hd₁' hd₂') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @orR φ ψ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, substParamFormula b₁ b₂ φ ::ₘ
            substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.orR hd₁') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @impL φ ψ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.impL hd₁' hd₂') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @impR φ ψ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.impR hd₁') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @iffL φ ψ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, substParamFormula b₁ b₂ φ ::ₘ
            substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamFormula b₁ b₂ ψ ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.iffL hd₁' hd₂') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @iffR φ ψ Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamFormula b₁ b₂ ψ ::ₘ substParamMultiset b₁ b₂ Γ₀,
            substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk])
      exact ⟨castSeqCA (.iffR hd₁' hd₂') (by simp [substParamSequent_mk, substParamFormula])⟩
    | @allL _ x t ht hp φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨instBVarFormula x (substParamTerm b₁ b₂ t) (substParamFormula b₁ b₂ φ) ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk, substParamFormula_instBVarFormula])
      exact ⟨castSeqCA (.allL rfl x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun h ↦ by simp [hp h]) hd₁')
        (by simp [substParamSequent_mk, substParamFormula])⟩
    | @allR _ x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      let S := paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂}
      let c := freshParam S
      have hc : c ∉ S := freshParam_not_mem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      let σ := Equiv.swap a c
      simp only [Finset.mem_union, not_or] at hfresh
      have hΓ : permParamMultiset σ Γ₀ = Γ₀ := permParamMultiset_swap_not_mem hfresh.1.1 hcΓ
      have hΔ : permParamMultiset σ Δ₀ = Δ₀ := permParamMultiset_swap_not_mem hfresh.1.2 hcΔ
      have hφ : permParamFormula σ φ = φ := permParamFormula_swap_not_mem hfresh.2 hcφ
      have hinst : permParamFormula σ (instBVarFormula x (.param a) φ) =
          instBVarFormula x (.param c) φ := by
        rw [permParamFormula_instBVarFormula, hφ]; simp [σ, permParamTerm]
      rcases exists_permParam_deriv (permParamClosed_GTNF memPred hmem) σ d₁ with ⟨d₁σ, hht⟩
      let d₁c : TFODeriv (GTNF memPred hmem) ⟨Γ₀, instBVarFormula x (.param c) φ ::ₘ Δ₀⟩ :=
        castSeqCA d₁σ (by simp [permParamSequent_mk, hΓ, hΔ, hinst])
      rcases ih (k - 1) (by omega) d₁c (by rw [height_castSeqCA, hht]; omega) b₁ b₂ with ⟨d₁'⟩
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, instBVarFormula x (.param c)
            (substParamFormula b₁ b₂ φ) ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by
          simp [substParamSequent_mk, substParamFormula_instBVarFormula, substParamTerm, hcb₁])
      exact ⟨castSeqCA (.allR rfl x c hfresh' hd₁')
        (by simp [substParamSequent_mk, substParamFormula])⟩
    | @exL _ x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      let S := paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂}
      let c := freshParam S
      have hc : c ∉ S := freshParam_not_mem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      let σ := Equiv.swap a c
      simp only [Finset.mem_union, not_or] at hfresh
      have hΓ : permParamMultiset σ Γ₀ = Γ₀ := permParamMultiset_swap_not_mem hfresh.1.1 hcΓ
      have hΔ : permParamMultiset σ Δ₀ = Δ₀ := permParamMultiset_swap_not_mem hfresh.1.2 hcΔ
      have hφ : permParamFormula σ φ = φ := permParamFormula_swap_not_mem hfresh.2 hcφ
      have hinst : permParamFormula σ (instBVarFormula x (.param a) φ) =
          instBVarFormula x (.param c) φ := by
        rw [permParamFormula_instBVarFormula, hφ]; simp [σ, permParamTerm]
      rcases exists_permParam_deriv (permParamClosed_GTNF memPred hmem) σ d₁ with ⟨d₁σ, hht⟩
      let d₁c : TFODeriv (GTNF memPred hmem) ⟨instBVarFormula x (.param c) φ ::ₘ Γ₀, Δ₀⟩ :=
        castSeqCA d₁σ (by simp [permParamSequent_mk, hΓ, hΔ, hinst])
      rcases ih (k - 1) (by omega) d₁c (by rw [height_castSeqCA, hht]; omega) b₁ b₂ with ⟨d₁'⟩
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨instBVarFormula x (.param c) (substParamFormula b₁ b₂ φ) ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by
          simp [substParamSequent_mk, substParamFormula_instBVarFormula, substParamTerm, hcb₁])
      exact ⟨castSeqCA (.exL rfl x c hfresh' hd₁')
        (by simp [substParamSequent_mk, substParamFormula])⟩
    | @exR _ x t ht hp φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, instBVarFormula x (substParamTerm b₁ b₂ t)
            (substParamFormula b₁ b₂ φ) ::ₘ substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk, substParamFormula_instBVarFormula])
      exact ⟨castSeqCA (.exR rfl x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun h ↦ by simp [hp h]) hd₁')
        (by simp [substParamSequent_mk, substParamFormula])⟩
    | @ref _ t ht Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨.eq (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t) ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk, substParamFormula])
      exact ⟨castSeqCA (.ref rfl (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht) hd₁')
        (by simp [substParamSequent_mk])⟩
    | @twoLLPrime memPred' hmem' hnf h2 x t t' ht ht' args Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, .eq (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t') ::ₘ
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk, substParamFormula])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, instBVarFormula x (substParamTerm b₁ b₂ t)
            (.pred memPred' fun i ↦ substParamTerm b₁ b₂ (args i)) ::ₘ
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by
          simp [substParamSequent_mk, substParamFormula_instBVarFormula, substParamFormula])
      exact ⟨castSeqCA (.twoLLPrime hnf h2 x (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        (fun i ↦ substParamTerm b₁ b₂ (args i)) hd₁' hd₂')
        (by simp [substParamSequent_mk, substParamFormula_instBVarFormula, substParamFormula])⟩
    | @threeLLPrime h3 t t' t'' ht ht' ht'' Γ₀ Δ₀ d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) b₁ b₂ with ⟨d₃'⟩
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, .eq (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t') ::ₘ
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₁' (by simp [substParamSequent_mk, substParamFormula])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨substParamMultiset b₁ b₂ Γ₀, .eq (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t'') ::ₘ
            substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₂' (by simp [substParamSequent_mk, substParamFormula])
      have hd₃' : TFODeriv (GTNF memPred hmem)
          ⟨.eq (substParamTerm b₁ b₂ t') (substParamTerm b₁ b₂ t'') ::ₘ
            substParamMultiset b₁ b₂ Γ₀, substParamMultiset b₁ b₂ Δ₀⟩ :=
        castSeqCA d₃' (by simp [substParamSequent_mk, substParamFormula])
      exact ⟨castSeqCA (.threeLLPrime h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        (substParamTerm b₁ b₂ t'')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        ((locallyClosedTerm_substParam b₁ b₂ t'').mpr ht'') hd₁' hd₂' hd₃')
        (by simp [substParamSequent_mk])⟩
    | @nfTennantR memPred' hmem' hnf htn x a t ht φ htφ hstrat Γ₀ Δ₀ hfresh d₁ d₂ =>
      cases hnf
      change max d₁.height d₂.height + 1 ≤ k at hk
      let S := paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ paramsTerm t ∪ {b₁, b₂}
      let c := freshParam S
      have hc : c ∉ S := freshParam_not_mem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hct⟩, hcb₁, hcb₂⟩
      let σ := Equiv.swap a c
      simp only [Finset.mem_union, not_or] at hfresh
      have hΓ : permParamMultiset σ Γ₀ = Γ₀ := permParamMultiset_swap_not_mem hfresh.1.1.1 hcΓ
      have hΔ : permParamMultiset σ Δ₀ = Δ₀ := permParamMultiset_swap_not_mem hfresh.1.1.2 hcΔ
      have hφ : permParamFormula σ φ = φ := permParamFormula_swap_not_mem hfresh.1.2 hcφ
      have ht_sw : permParamTerm σ t = t := permParamTerm_swap_not_mem hfresh.2 hct
      have hinst : permParamFormula σ (instBVarFormula x (.param a) φ) =
          instBVarFormula x (.param c) φ := by
        rw [permParamFormula_instBVarFormula, hφ]; simp [σ, permParamTerm]
      have hmem_sw : permParamFormula σ (memAtom memPred hmem (.param a) t) =
          memAtom memPred hmem (.param c) t := by
        simp only [memAtom_def, permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp [σ, permParamTerm, ht_sw]
      rw [memAtom_def] at hmem_sw
      rcases exists_permParam_deriv (permParamClosed_GTNF memPred hmem) σ d₁ with ⟨d₁σ, h₁⟩
      rcases exists_permParam_deriv (permParamClosed_GTNF memPred hmem) σ d₂ with ⟨d₂σ, h₂⟩
      have hseq₁ : permParamSequent σ
          ⟨instBVarFormula x (.param a) φ ::ₘ Γ₀,
            .pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Δ₀⟩ =
          ⟨instBVarFormula x (.param c) φ ::ₘ Γ₀, memAtom memPred hmem (.param c) t ::ₘ Δ₀⟩ := by
        simp [permParamSequent_mk, hΓ, hΔ, hinst, memAtom_def, hmem_sw]
      have hseq₂ : permParamSequent σ
          ⟨.pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Γ₀,
            instBVarFormula x (.param a) φ ::ₘ Δ₀⟩ =
          ⟨memAtom memPred hmem (.param c) t ::ₘ Γ₀, instBVarFormula x (.param c) φ ::ₘ Δ₀⟩ := by
        simp [permParamSequent_mk, hΓ, hΔ, hinst, memAtom_def, hmem_sw]
      rcases ih (k - 1) (by omega) (castSeqCA d₁σ hseq₁)
        (by rw [height_castSeqCA, h₁]; omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) (castSeqCA d₂σ hseq₂)
        (by rw [height_castSeqCA, h₂]; omega) b₁ b₂ with ⟨d₂'⟩
      let t' := substParamTerm b₁ b₂ t
      let φ' := substParamFormula b₁ b₂ φ
      let Γ' := substParamMultiset b₁ b₂ Γ₀
      let Δ' := substParamMultiset b₁ b₂ Δ₀
      have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
      have htφ' : LocallyClosedTerm (.tfo x φ') := (locallyClosedTerm_substParam b₁ b₂ _).mpr htφ
      have hc_eq (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (memAtom memPred hmem (.param c) u) =
            memAtom memPred hmem (.param c) (substParamTerm b₁ b₂ u) := by
        simp [substParamFormula_memAtom, substParamTerm, hcb₁]
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨instBVarFormula x (.param c) φ' ::ₘ Γ', memAtom memPred hmem (.param c) t' ::ₘ Δ'⟩ :=
        castSeqCA d₁' (by
          simp only [substParamSequent_mk, substParamMultiset_cons,
            substParamFormula_instBVarFormula,
            hc_eq, t', φ', Γ', Δ']
          simp [substParamTerm, hcb₁])
      have hd₂' : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param c) t' ::ₘ Γ', instBVarFormula x (.param c) φ' ::ₘ Δ'⟩ :=
        castSeqCA d₂' (by
          simp only [substParamSequent_mk, substParamMultiset_cons,
            substParamFormula_instBVarFormula,
            hc_eq, t', φ', Γ', Δ']
          simp [substParamTerm, hcb₁])
      have d_abs := gtnf_abs_iff_subst_deriv (memPred := memPred) (hmem := hmem)
        x c htφ hstrat b₁ b₂
      have d_lr_iff : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param c) (.tfo x φ') ::ₘ 0,
            instBVarFormula x (.param c) φ' ::ₘ 0⟩ :=
        castMixCA (iffElimLeft (spec := GTNF memPred hmem) rfl d_abs)
          (by simp [φ']) (by simp [φ'])
      have p_lr : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param c) (.tfo x φ') ::ₘ Γ',
            memAtom memPred hmem (.param c) t' ::ₘ Δ'⟩ :=
        castMixCA (.cut rfl d_lr_iff hd₁') (by simp) (by simp)
      have d_rl_iff : TFODeriv (GTNF memPred hmem)
          ⟨instBVarFormula x (.param c) φ' ::ₘ 0,
            memAtom memPred hmem (.param c) (.tfo x φ') ::ₘ 0⟩ :=
        castMixCA (iffElimRight (spec := GTNF memPred hmem) rfl d_abs)
          (by simp [φ']) (by simp [φ'])
      have p_rl : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param c) t' ::ₘ Γ',
            memAtom memPred hmem (.param c) (.tfo x φ') ::ₘ Δ'⟩ :=
        castMixCA (.cut rfl hd₂' d_rl_iff)
          (by simp) (by simp only [Multiset.cons_add, zero_add, add_comm Δ'])
      let w := freshParam (nfAllBVarsFormula φ ∪ {x})
      have hw_mem : w ∉ nfAllBVarsFormula φ ∪ {x} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw_mem
      rcases hw_mem with ⟨hwφ, hwx⟩
      have hwt' : w ∉ freeBVarsTerm t' := by rw [ht']; exact Finset.notMem_empty w
      have hwφ' : w ∉ freeBVarsTerm (.tfo x φ') := by rw [htφ']; exact Finset.notMem_empty w
      have hc_fresh : c ∉ paramsMultiset Γ' ∪ paramsMultiset Δ' ∪
          paramsFormula (.iff (memAtom memPred hmem (.bvar w) t')
            (memAtom memPred hmem (.bvar w) (.tfo x φ'))) := by
        simp only [paramsFormula, paramsFormula_memAtom, paramsTerm, Finset.empty_union,
          Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          ⟨not_mem_paramsTerm_substParamTerm hct hcb₂,
            not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩⟩
      have hinst_w :
          instBVarFormula w (.param c) (.iff (memAtom memPred hmem (.bvar w) t')
            (memAtom memPred hmem (.bvar w) (.tfo x φ'))) =
            .iff (memAtom memPred hmem (.param c) t')
              (memAtom memPred hmem (.param c) (.tfo x φ')) := by
        rw [instBVarFormula, instBVarFormula_memAtom, instBVarFormula_memAtom, instBVarTerm]
        simp only [↓reduceIte, instBVarTerm_not_mem hwt', instBVarTerm_not_mem hwφ']
      have d_all : TFODeriv (GTNF memPred hmem)
          ⟨Γ', .all w (.iff (memAtom memPred hmem (.bvar w) t')
            (memAtom memPred hmem (.bvar w) (.tfo x φ'))) ::ₘ Δ'⟩ :=
        .allR rfl w c hc_fresh (by rw [hinst_w]; exact .iffR p_rl p_lr)
      have d_imp := gtnf_ext_impl_subst_deriv (memPred := memPred) (hmem := hmem)
        t' ht' x w htφ hstrat b₁ b₂
      let hall_w : TFOFormula P ar := .all w (.iff (memAtom memPred hmem (.bvar w) t')
        (memAtom memPred hmem (.bvar w) (.tfo x φ')))
      let eq_w : TFOFormula P ar := .eq t' (.tfo x φ')
      have d_imp' : TFODeriv (GTNF memPred hmem) ⟨0, .imp hall_w eq_w ::ₘ 0⟩ :=
        castSeqCA d_imp (by simp [hall_w, eq_w, φ'])
      have d_elim : TFODeriv (GTNF memPred hmem) ⟨hall_w ::ₘ 0, eq_w ::ₘ 0⟩ :=
        castMixCA (TFODeriv.cut (spec := GTNF memPred hmem) rfl d_imp'
          (TFODeriv.impL (TFODeriv.ax hall_w 0 (eq_w ::ₘ 0))
            (TFODeriv.ax eq_w (hall_w ::ₘ 0) 0)))
          (by simp) (by simp)
      have d_res : TFODeriv (GTNF memPred hmem) ⟨Γ', eq_w ::ₘ Δ'⟩ :=
        castMixCA (TFODeriv.cut (spec := GTNF memPred hmem) rfl d_all d_elim)
          (by simp) (by simp [add_comm Δ'])
      exact ⟨castMixCA d_res (by simp [Γ'])
        (by simp [substParamFormula, substParamTerm, eq_w, t', φ', Δ'])⟩
    | @nfTennantL1 memPred' hmem' hnf htn x b t ht φ htφ hstrat Γ₀ Δ₀ d₁ d₂ =>
      cases hnf
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let t' := substParamTerm b₁ b₂ t
      let φ' := substParamFormula b₁ b₂ φ
      let b' := if b = b₁ then b₂ else b
      let Γ' := substParamMultiset b₁ b₂ Γ₀
      let Δ' := substParamMultiset b₁ b₂ Δ₀
      have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
      have htφ' : LocallyClosedTerm (.tfo x φ') := (locallyClosedTerm_substParam b₁ b₂ _).mpr htφ
      have hb_term : substParamTerm (P := P) (ar := ar) b₁ b₂ (.param b) = .param b' := by
        simp only [substParamTerm, b']; split_ifs <;> rfl
      have hb_eq : substParamFormula b₁ b₂ (memAtom memPred hmem (.param b) t) =
          memAtom memPred hmem (.param b') t' := by
        rw [substParamFormula_memAtom, hb_term]
      rw [memAtom_def] at hb_eq
      have hd₁' : TFODeriv (GTNF memPred hmem) ⟨Γ', instBVarFormula x (.param b') φ' ::ₘ Δ'⟩ :=
        castSeqCA d₁' (by
          simp only [substParamSequent_mk, substParamMultiset_cons,
            substParamFormula_instBVarFormula,
            hb_term, Γ', Δ', φ'])
      have hd₂' : TFODeriv (GTNF memPred hmem) ⟨memAtom memPred hmem (.param b') t' ::ₘ Γ', Δ'⟩ :=
        castSeqCA d₂' (by simp only [substParamSequent_mk, substParamMultiset_cons, hb_eq, Γ', Δ'])
      have d_abs : TFODeriv (GTNF memPred hmem)
          ⟨instBVarFormula x (.param b') φ' ::ₘ 0,
            memAtom memPred hmem (.param b') (.tfo x φ') ::ₘ 0⟩ :=
        castMixCA (iffElimRight (spec := GTNF memPred hmem) rfl
          (gtnf_abs_iff_subst_deriv (memPred := memPred) (hmem := hmem) x b' htφ hstrat b₁ b₂))
          (by simp [φ']) (by simp [φ'])
      have hmid : TFODeriv (GTNF memPred hmem)
          ⟨Γ', memAtom memPred hmem (.param b') (.tfo x φ') ::ₘ Δ'⟩ :=
        castMixCA (.cut rfl hd₁' d_abs)
          (by simp) (by simp [add_comm Δ', Multiset.singleton_add])
      have h2ll : TFODeriv (GTNF memPred hmem)
          ⟨.eq t' (.tfo x φ') ::ₘ Γ', memAtom memPred hmem (.param b') t' ::ₘ Δ'⟩ := by
        have hz2 : instBVarFormula 0 t' (memAtom memPred hmem (.param b') (.bvar 0)) =
            memAtom memPred hmem (.param b') t' := by
          simp [instBVarFormula_memAtom, instBVarTerm]
        have hz3 : instBVarFormula 0 (.tfo x φ') (memAtom memPred hmem (.param b') (.bvar 0)) =
            memAtom memPred hmem (.param b') (.tfo x φ') := by
          simp [instBVarFormula_memAtom, instBVarTerm]
        have hsymm := derivOfWithoutCut
          (gtnfSymmEqCutFree (memPred := memPred) (hmem := hmem) t' (.tfo x φ') ht' htφ')
        have hsymm' : TFODeriv (GTNF memPred hmem)
            ⟨.eq t' (.tfo x φ') ::ₘ Γ', .eq (.tfo x φ') t' ::ₘ Δ'⟩ :=
          castMixCA (weakRMultiset Δ' (weakLMultiset Γ' hsymm))
            (by simp only [← Multiset.singleton_add]; ac_rfl)
            (by simp only [← Multiset.singleton_add]; ac_rfl)
        have h2 := TFODeriv.twoLLPrime (spec := GTNF memPred hmem) rfl rfl 0 (.tfo x φ') t'
          htφ' ht' (fun i ↦ if i.val = 0 then .param b' else .bvar 0)
          hsymm'
          (by rw [← memAtom_def memPred hmem, hz3]; exact .weakL (.eq t' (.tfo x φ')) hmid)
        exact castMixCA (by rw [← memAtom_def memPred hmem, hz2] at h2; exact h2)
          (by simp) (by simp)
      have hf := TFODeriv.cut (spec := GTNF memPred hmem) rfl h2ll hd₂'
      exact ⟨castMixCA (sContrLMultiset (Γ := {.eq t' (.tfo x φ')}) Γ' (TFODeriv.castAnt
        (by simp [← Multiset.singleton_add]; ac_rfl)
        (sContrRMultiset (Δ := 0) Δ' (TFODeriv.castSuc (by simp) hf))))
        (by simp [substParamFormula, substParamTerm, t', φ', Γ', ← Multiset.singleton_add]; ac_rfl)
        (by simp [Δ'])⟩
    | @nfTennantL2 memPred' hmem' hnf htn x b t ht φ htφ hstrat Γ₀ Δ₀ d₁ d₂ =>
      cases hnf
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) b₁ b₂ with ⟨d₂'⟩
      let t' := substParamTerm b₁ b₂ t
      let φ' := substParamFormula b₁ b₂ φ
      let b' := if b = b₁ then b₂ else b
      let Γ' := substParamMultiset b₁ b₂ Γ₀
      let Δ' := substParamMultiset b₁ b₂ Δ₀
      have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
      have htφ' : LocallyClosedTerm (.tfo x φ') := (locallyClosedTerm_substParam b₁ b₂ _).mpr htφ
      have hb_term : substParamTerm (P := P) (ar := ar) b₁ b₂ (.param b) = .param b' := by
        simp only [substParamTerm, b']; split_ifs <;> rfl
      have hb_eq : substParamFormula b₁ b₂ (memAtom memPred hmem (.param b) t) =
          memAtom memPred hmem (.param b') t' := by
        rw [substParamFormula_memAtom, hb_term]
      rw [memAtom_def] at hb_eq
      have hd₁' : TFODeriv (GTNF memPred hmem)
          ⟨Γ', memAtom memPred hmem (.param b') t' ::ₘ Δ'⟩ :=
        castSeqCA d₁' (by simp only [substParamSequent_mk, substParamMultiset_cons, hb_eq, Γ', Δ'])
      have hd₂' : TFODeriv (GTNF memPred hmem) ⟨instBVarFormula x (.param b') φ' ::ₘ Γ', Δ'⟩ :=
        castSeqCA d₂' (by
          simp only [substParamSequent_mk, substParamMultiset_cons,
            substParamFormula_instBVarFormula,
            hb_term, Γ', Δ', φ'])
      have h2ll : TFODeriv (GTNF memPred hmem)
          ⟨.eq t' (.tfo x φ') ::ₘ Γ', memAtom memPred hmem (.param b') (.tfo x φ') ::ₘ Δ'⟩ := by
        have hz2 : instBVarFormula 0 t' (memAtom memPred hmem (.param b') (.bvar 0)) =
            memAtom memPred hmem (.param b') t' := by
          simp [instBVarFormula_memAtom, instBVarTerm]
        have hz3 : instBVarFormula 0 (.tfo x φ') (memAtom memPred hmem (.param b') (.bvar 0)) =
            memAtom memPred hmem (.param b') (.tfo x φ') := by
          simp [instBVarFormula_memAtom, instBVarTerm]
        have h2 := TFODeriv.twoLLPrime (spec := GTNF memPred hmem) rfl rfl 0 t' (.tfo x φ')
          ht' htφ' (fun i ↦ if i.val = 0 then .param b' else .bvar 0)
          (.ax (.eq t' (.tfo x φ')) Γ' Δ')
          (by rw [← memAtom_def memPred hmem, hz2]; exact .weakL (.eq t' (.tfo x φ')) hd₁')
        exact castMixCA (by rw [← memAtom_def memPred hmem, hz3] at h2; exact h2)
          (by simp) (by simp)
      have d_abs : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param b') (.tfo x φ') ::ₘ 0,
            instBVarFormula x (.param b') φ' ::ₘ 0⟩ :=
        castMixCA (iffElimLeft (spec := GTNF memPred hmem) rfl
          (gtnf_abs_iff_subst_deriv (memPred := memPred) (hmem := hmem) x b' htφ hstrat b₁ b₂))
          (by simp [φ']) (by simp [φ'])
      have hmid : TFODeriv (GTNF memPred hmem)
          ⟨memAtom memPred hmem (.param b') (.tfo x φ') ::ₘ Γ', Δ'⟩ :=
        castMixCA (.cut rfl d_abs hd₂') (by simp) (by simp)
      have hf := TFODeriv.cut (spec := GTNF memPred hmem) rfl h2ll hmid
      exact ⟨castMixCA (sContrLMultiset (Γ := {.eq t' (.tfo x φ')}) Γ' (TFODeriv.castAnt
        (by simp [← Multiset.singleton_add]; ac_rfl)
        (sContrRMultiset (Δ := 0) Δ' (TFODeriv.castSuc (by simp) hf))))
        (by simp [substParamFormula, substParamTerm, t', φ', Γ', ← Multiset.singleton_add]; ac_rfl)
        (by simp [Δ'])⟩
    | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
    | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
    | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
    | twoLLDoublePrime _ h | trRule h | eRule h | threeLLPrimeRestricted h =>
      exact absurd h Bool.false_ne_true
    | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
    | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h =>
      rw [(permParamClosed_GTNF memPred hmem).core.freeTennant] at h; cases h
    | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
      rw [(permParamClosed_GTNF memPred hmem).core.classTennant] at h; cases h

/-- Parameter substitution admissibility for `GTNF` (with `(Cut)`): `Proves (GTNF memPred hmem) s`
implies `Proves (GTNF memPred hmem) (substParamSequent b₁ b₂ s)`. -/
theorem gtnf_substParam_proves {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (h : Proves (GTNF memPred hmem) s) (b₁ b₂ : ℕ) :
    Proves (GTNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  rcases h with ⟨d⟩
  exact gtnf_substParam_proves_aux d.height d le_rfl b₁ b₂

/-- Parameter substitution admissibility for `GTNF'` (with `(Cut)`). -/
theorem gtnfPrime_substParam_proves {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (h : Proves (GTNFPrime memPred hmem) s) (b₁ b₂ : ℕ) :
    Proves (GTNFPrime memPred hmem) (substParamSequent b₁ b₂ s) :=
  (gtnf_iff_gtnfPrime (memPred := memPred) (hmem := hmem) _).mp
    (gtnf_substParam_proves
      ((gtnf_iff_gtnfPrime (memPred := memPred) (hmem := hmem) s).mpr h) b₁ b₂)

end NFCutAdmissibility

end Papers.arxiv_2412_01414
