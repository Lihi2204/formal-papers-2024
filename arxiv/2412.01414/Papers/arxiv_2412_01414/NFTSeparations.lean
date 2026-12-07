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

public import Papers.arxiv_2412_01414.NFTCalculi

/-!
# Theorem 5 Separations for `GTNF`, `GPCI`, and `GCI`

Formalizes the first two structural separation results around **Theorem 5**
(`main.tex`, lines 1057–1109, `arXiv:2412.01414`) under standard
Lean axioms without assuming `[Subsingleton P]`:

1. **Necessity of `extAxTfo` for `GPCI + {ExtAx, ABS}` vs `GTNF`**: a 3-element `Fin 3` Henkin
   countermodel (`s1EvalFormula`) validates `GPCI` plus closed `ExtAx` and stratified `ABS` while
   falsifying `extAxInstanceFormula memPred hmem (.param 0) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))`,
   which is cut-free provable in `GTNF`.
2. **Pure-quantifier gap between `GTNF`/`GTNFPrime` and `GCI + {ExtAx, ABS}`/`GCI + nfTennant`**:
   a 2-element `Bool` countermodel (`s2EvalFormula`) validates `GTNF` (and hence `GTNFPrime`)
   while falsifying `pureQuantWitnessSeq := ∃ x (x = {y : y = y})`, which is cut-free provable
   in `GCI` (and its axiomatic extensions).

## Main declarations

- `nfExtAxAbsAxioms`: axiomatic NF theory extending `GPCI`/`GCI` with closed `ExtAx` and `ABS`.
- `gtnf_proves_extAxInstance_univ`, `not_gpci_nfExtAxAbs_proves_extAxInstance_univ`:
  separation showing `extAxTfo` is independent of `GPCI + {ExtAx, ABS}` yet cut-free in `GTNF`.
- `pureQuantWitnessSeq`, `pureQuantWitnessSeq_def`, `gci_proves_pureQuantWitness`,
  `gci_nfExtAxAbs_proves_pureQuantWitness`, `gci_nfTennant_proves_pureQuantWitness`,
  `gsnf_proves_pureQuantWitness`, `not_gtnf_proves_pureQuantWitness`,
  `not_gtnfPrime_proves_pureQuantWitness`:
  separation showing pure quantification keeps `∃ x (x = V)` unprovable in `GTNF` and `GTNF'`
  (in contrast to `GCI` and `GSNF`).
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTSeparations

variable {P : Type u} {ar : P → ℕ}

/-! ### 1. Necessity of `extAxTfo` (`GPCI + {ExtAx, ABS}` vs `GTNF`) -/

/-- Closed NF axiom set `{ExtAx, ABS}` without term-instantiated `extAxTfo`. -/
inductive nfExtAxAbsAxioms (memPred : P) (hmem : ar memPred = 2) : Sequent P ar → Prop
  /-- Closed extensionality axiom `ExtAx`. -/
  | extAx : nfExtAxAbsAxioms memPred hmem ⟨0, {extAxFormula memPred hmem}⟩
  /-- Closed comprehension axiom `ABS` for locally closed `tfo` and stratified `φ`. -/
  | absClosed (y : ℕ) (φ : TFOFormula P ar) (ht : LocallyClosedTerm (.tfo y φ))
      (hstrat : IsStratified memPred hmem φ) :
      nfExtAxAbsAxioms memPred hmem ⟨0, {absFormula memPred hmem y φ}⟩

/-- Cut-free derivability in `GTNF` of the `extAxTfo` instance separating `GPCI + {ExtAx, ABS}`
from `GTNF`. -/
theorem gtnf_proves_extAxInstance_univ (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GTNF memPred hmem)
      ⟨0, {extAxInstanceFormula memPred hmem (.param 0) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  have ht₀ : LocallyClosedTerm (P := P) (ar := ar) (.tfo 0 (.eq (.bvar 0) (.bvar 0))) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula]
  exact ⟨gtnfExtAxInstanceTfoCutFree (.param 0) 0 (locallyClosedTerm_param 0) ht₀
    (isStratified_eq_bvar_self memPred hmem 0)⟩

mutual
  private noncomputable def s1EvalTerm (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) : TFOTerm P ar → Fin 3
    | .bvar x => benv x
    | .param _ => 0
    | .tfo x φ => if s1EvalFormula memPred hmem (Function.update benv x 0) φ then 2 else 1

  private noncomputable def s1EvalFormula (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) : TFOFormula P ar → Bool
    | .pred p args =>
      @dite _ (p = memPred) (Classical.propDecidable _)
        (fun hp ↦ s1EvalTerm memPred hmem benv
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)) != 1)
        (fun _ ↦ false)
    | .eq t₁ t₂ => s1EvalTerm memPred hmem benv t₁ == s1EvalTerm memPred hmem benv t₂
    | .neg φ => !s1EvalFormula memPred hmem benv φ
    | .and φ ψ => s1EvalFormula memPred hmem benv φ && s1EvalFormula memPred hmem benv ψ
    | .or φ ψ => s1EvalFormula memPred hmem benv φ || s1EvalFormula memPred hmem benv ψ
    | .imp φ ψ => !s1EvalFormula memPred hmem benv φ || s1EvalFormula memPred hmem benv ψ
    | .iff φ ψ => s1EvalFormula memPred hmem benv φ == s1EvalFormula memPred hmem benv ψ
    | .all x φ | .ex x φ => s1EvalFormula memPred hmem (Function.update benv x 0) φ
end

private theorem s1EvalFormula_memAtom (memPred : P) (hmem : ar memPred = 2)
    (benv : ℕ → Fin 3) (t₁ t₂ : TFOTerm P ar) :
    s1EvalFormula memPred hmem benv (memAtom memPred hmem t₁ t₂) =
      (s1EvalTerm memPred hmem benv t₂ != 1) := by
  rw [memAtom_def]
  simp only [s1EvalFormula, ↓reduceDIte]
  rfl

mutual
  private theorem s1EvalTerm_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Fin 3} (t : TFOTerm P ar)
      (h : ∀ x ∈ freeBVarsTerm t, benv₁ x = benv₂ x) :
      s1EvalTerm memPred hmem benv₁ t = s1EvalTerm memPred hmem benv₂ t := by
    cases t with
    | bvar x => exact h x (Finset.mem_singleton_self x)
    | param _ => rfl
    | tfo x φ =>
      have hφ : s1EvalFormula memPred hmem (Function.update benv₁ x 0) φ =
          s1EvalFormula memPred hmem (Function.update benv₂ x 0) φ :=
        s1EvalFormula_congr memPred hmem φ fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
      simp only [s1EvalTerm, hφ]

  private theorem s1EvalFormula_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Fin 3} (φ : TFOFormula P ar)
      (h : ∀ x ∈ freeBVarsFormula φ, benv₁ x = benv₂ x) :
      s1EvalFormula memPred hmem benv₁ φ = s1EvalFormula memPred hmem benv₂ φ := by
    cases φ with
    | pred p args =>
      simp only [s1EvalFormula]
      split_ifs with hp
      · rw [s1EvalTerm_congr memPred hmem _ fun z hz ↦
          h z (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hz⟩)]
      · rfl
    | eq t₁ t₂ =>
      simp only [s1EvalFormula]
      rw [s1EvalTerm_congr memPred hmem t₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        s1EvalTerm_congr memPred hmem t₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | neg ψ =>
      simp only [s1EvalFormula, s1EvalFormula_congr memPred hmem ψ h]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [s1EvalFormula,
        s1EvalFormula_congr memPred hmem ψ₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        s1EvalFormula_congr memPred hmem ψ₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | all x ψ | ex x ψ =>
      simp only [s1EvalFormula]
      exact s1EvalFormula_congr memPred hmem ψ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
end

mutual
  private theorem s1EvalTerm_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (s : TFOTerm P ar) :
      s1EvalTerm memPred hmem benv (instBVarTerm x t s) =
        s1EvalTerm memPred hmem (Function.update benv x (s1EvalTerm memPred hmem benv t)) s := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx; simp [instBVarTerm, s1EvalTerm]
      · simp [instBVarTerm, hzx, s1EvalTerm]
    | param _ => rfl
    | tfo w χ =>
      simp only [instBVarTerm]
      by_cases hwx : w = x
      · subst hwx; simp [s1EvalTerm, Function.update_idem]
      · simp only [hwx, ↓reduceIte, s1EvalTerm]
        have ht' : s1EvalTerm memPred hmem (Function.update benv w 0) t =
            s1EvalTerm memPred hmem benv t :=
          s1EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [s1EvalFormula_instBVar_lc memPred hmem _ x ht χ, ht',
          Function.update_comm (Ne.symm hwx)]

  private theorem s1EvalFormula_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (φ : TFOFormula P ar) :
      s1EvalFormula memPred hmem benv (instBVarFormula x t φ) =
        s1EvalFormula memPred hmem
          (Function.update benv x (s1EvalTerm memPred hmem benv t)) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, s1EvalFormula]
      split_ifs with hp
      · rw [s1EvalTerm_instBVar_lc memPred hmem benv x ht]
      · rfl
    | eq s₁ s₂ =>
      simp only [instBVarFormula, s1EvalFormula,
        s1EvalTerm_instBVar_lc memPred hmem benv x ht]
    | neg ψ =>
      simp only [instBVarFormula, s1EvalFormula,
        s1EvalFormula_instBVar_lc memPred hmem benv x ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, s1EvalFormula,
        s1EvalFormula_instBVar_lc memPred hmem benv x ht ψ₁,
        s1EvalFormula_instBVar_lc memPred hmem benv x ht ψ₂]
    | all w ψ | ex w ψ =>
      simp only [instBVarFormula]
      by_cases hwx : w = x
      · subst hwx; simp [s1EvalFormula, Function.update_idem]
      · simp only [hwx, ↓reduceIte, s1EvalFormula]
        have ht' : s1EvalTerm memPred hmem (Function.update benv w 0) t =
            s1EvalTerm memPred hmem benv t :=
          s1EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [s1EvalFormula_instBVar_lc memPred hmem _ x ht ψ, ht',
          Function.update_comm (Ne.symm hwx)]
end

mutual
  private theorem s1EvalTerm_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) {y x' : ℕ} (s : TFOTerm P ar) (hx : x' ∉ nfAllBVarsTerm s) :
      s1EvalTerm memPred hmem benv (instBVarTerm y (.bvar x') s) =
        s1EvalTerm memPred hmem (Function.update benv y (benv x')) s := by
    cases s with
    | bvar z =>
      by_cases hzy : z = y
      · subst hzy; simp [instBVarTerm, s1EvalTerm]
      · simp [instBVarTerm, hzy, s1EvalTerm]
    | param _ => rfl
    | tfo w χ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hx
      simp only [instBVarTerm]
      by_cases hwy : w = y
      · subst hwy; simp [s1EvalTerm, Function.update_idem]
      · simp only [hwy, ↓reduceIte, s1EvalTerm]
        have hfx := s1EvalFormula_instBVar_fresh_bvar memPred hmem (Function.update benv w 0)
          (y := y) χ hx.2
        have hwx' : x' ≠ w := hx.1
        rw [hfx, Function.update_of_ne hwx', Function.update_comm (Ne.symm hwy)]

  private theorem s1EvalFormula_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) {y x' : ℕ} (φ : TFOFormula P ar) (hx : x' ∉ nfAllBVarsFormula φ) :
      s1EvalFormula memPred hmem benv (instBVarFormula y (.bvar x') φ) =
        s1EvalFormula memPred hmem (Function.update benv y (benv x')) φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hx
      simp only [instBVarFormula, s1EvalFormula]
      split_ifs with hp
      · rw [s1EvalTerm_instBVar_fresh_bvar memPred hmem benv _ (hx _)]
      · rfl
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, s1EvalFormula,
        s1EvalTerm_instBVar_fresh_bvar memPred hmem benv s₁ hx.1,
        s1EvalTerm_instBVar_fresh_bvar memPred hmem benv s₂ hx.2]
    | neg ψ =>
      exact congrArg (!·) (s1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ hx)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, s1EvalFormula,
        s1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ₁ hx.1,
        s1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ₂ hx.2]
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hx
      simp only [instBVarFormula]
      by_cases hwy : w = y
      · subst hwy; simp [s1EvalFormula, Function.update_idem]
      · simp only [hwy, ↓reduceIte, s1EvalFormula]
        have hfx := s1EvalFormula_instBVar_fresh_bvar memPred hmem (Function.update benv w 0)
          (y := y) ψ hx.2
        have hwx' : x' ≠ w := hx.1
        rw [hfx, Function.update_of_ne hwx', Function.update_comm (Ne.symm hwy)]
end

private theorem s1EvalFormula_nfExtAxAbsAxioms (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar} (hs : nfExtAxAbsAxioms memPred hmem s) (benv : ℕ → Fin 3) :
    ∃ ψ ∈ s.suc, s1EvalFormula memPred hmem benv ψ = true := by
  cases hs with
  | extAx =>
    refine ⟨extAxFormula memPred hmem, Multiset.mem_singleton_self _, ?_⟩
    rw [extAxFormula_def]
    simp [s1EvalFormula, s1EvalTerm]
  | absClosed y φ _ _ =>
    refine ⟨absFormula memPred hmem y φ, Multiset.mem_singleton_self _, ?_⟩
    set x := freshParam (nfAllBVarsFormula φ ∪ {y})
    change s1EvalFormula memPred hmem benv
      (.all x (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ))
        (instBVarFormula y (.bvar x) φ))) = true
    have hx : x ∉ nfAllBVarsFormula φ :=
      fun h ↦ freshParam_not_mem (nfAllBVarsFormula φ ∪ {y}) (Finset.mem_union_left _ h)
    simp only [s1EvalFormula]
    rw [s1EvalFormula_memAtom,
      s1EvalFormula_instBVar_fresh_bvar memPred hmem _ φ hx]
    simp only [Function.update_self, s1EvalTerm]
    by_cases h : s1EvalFormula memPred hmem
        (Function.update (Function.update benv x 0) y 0) φ = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h; simp [h]

private theorem s1Eval_sound (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar}
    (d : TFODeriv (GPCI.withAxioms {s | nfExtAxAbsAxioms memPred hmem s}) s) :
    ∀ benv : ℕ → Fin 3, (∀ ψ ∈ s.ant, s1EvalFormula memPred hmem benv ψ = true) →
      ∃ ψ ∈ s.suc, s1EvalFormula memPred hmem benv ψ = true := by
  induction d with
  | ax φ _ _ => exact fun _ hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs =>
    rcases hs with h | hax
    · cases h
    · exact fun benv _ ↦ s1EvalFormula_nfExtAxAbsAxioms memPred hmem hax benv
  | cut _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ benv (fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | hΓ'
        · exact hv
        · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΓ'))) with ⟨χ, hχ, hχv⟩
      exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχ), hχv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih => exact fun benv hΓ ↦ ih benv fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
  | weakR _ _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    exact fun benv hΓ ↦ ih benv fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h'
  | contrR _ _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro benv hΓ
    have hneg := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s1EvalFormula, Bool.not_eq_true'] at hneg
    rcases ih benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · exact absurd hv (by simp [hneg])
    · exact ⟨ψ, hΔ, hv⟩
  | @negR φ _ _ _ ih =>
    intro benv hΓ
    by_cases hφ : s1EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · simp only [Bool.not_eq_true] at hφ
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, hφ]⟩
  | andL _ ih =>
    intro benv hΓ
    have hand := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s1EvalFormula, Bool.and_eq_true] at hand
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact hand.1
    · rcases Multiset.mem_cons.mp h' with rfl | h''
      · exact hand.2
      · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
  | andR _ _ ih₁ ih₂ =>
    intro benv hΓ
    rcases ih₁ benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases ih₂ benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hor := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s1EvalFormula, Bool.or_eq_true] at hor
    rcases hor with h₁ | h₂
    · exact ih₁ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | orR _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have himp := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s1EvalFormula, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with h₁ | h₂
    · rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · exact ⟨ψ, h', hv⟩
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @impR φ _ _ _ _ ih =>
    intro benv hΓ
    by_cases h₁ : s1EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, h₁]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hiff := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s1EvalFormula, beq_iff_eq] at hiff
    by_cases h₁ : s1EvalFormula memPred hmem benv φ = true
    · have h₂ : s1EvalFormula memPred hmem benv _ = true := hiff ▸ h₁
      exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact h₂
          · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · simp only [Bool.not_eq_true] at h₁
      have h₂ : s1EvalFormula memPred hmem benv _ = false := hiff ▸ h₁
      rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact absurd hv (by simp [h₂])
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    by_cases h₁ : s1EvalFormula memPred hmem benv φ = true
    · rcases ih₁ benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, h₁, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases h₂ : s1EvalFormula memPred hmem benv ψ₀ = true
      · rcases ih₂ benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, h₂, hv]⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · simp only [Bool.not_eq_true] at h₁ h₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [s1EvalFormula, h₁, h₂]⟩
  | @allL _ x t ht hp φ _ _ _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      refine ih benv fun ψ hψ ↦ ?_
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s1EvalFormula_instBVar_lc memPred hmem benv x ht]
        exact hall
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | allR _ x a _ _ ih =>
    intro benv hΓ
    rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [s1EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | @exL _ x a φ _ _ _ _ ih =>
    intro benv hΓ
    have hex := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [s1EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)]
      exact hex
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | exR _ x t ht hp _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s1EvalFormula_instBVar_lc memPred hmem benv x ht] at hv
        exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro benv hΓ
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · simp [s1EvalFormula]
    · exact hΓ ψ h'
  | twoLL _ x t₁ t₂ ht₁ ht₂ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    rcases ih₁ benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ
    · rcases ih₂ benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ'
      · simp only [s1EvalFormula, beq_iff_eq] at hv₁
        rw [s1EvalFormula_instBVar_lc memPred hmem benv x ht₁, hv₁,
          ← s1EvalFormula_instBVar_lc memPred hmem benv x ht₂] at hv₂
        exact ⟨_, Multiset.mem_cons_self _ _, hv₂⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hΔ', hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hΔ, hv₁⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLLRestricted h
  | oneLL h | ext h
  | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h
  | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h | tennantClassR h
  | tennantClassL1 h | tennantClassL2 h | quineEqR h | quineEqL h | nfAbsL h | nfAbsR h
  | threeLL h | nfTennantR h | nfTennantL1 h | nfTennantL2 h | twoLLPrime h | threeLLPrime h
  | twoLLDoublePrime h | trRule h | eRule h | threeLLPrimeRestricted h => cases h

/-- Separation 1 (**Theorem 5**): `extAxTfo` is not derivable in `GPCI + {ExtAx, ABS}` even
though it is cut-free derivable in `GTNF`. -/
theorem not_gpci_nfExtAxAbs_proves_extAxInstance_univ (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GPCI.withAxioms {s | nfExtAxAbsAxioms memPred hmem s})
      ⟨0,
        {extAxInstanceFormula memPred hmem (.param 0) (.tfo 0 (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  rintro ⟨d⟩
  rcases s1Eval_sound memPred hmem d (fun _ ↦ 0) (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
    with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ] at hv
  rw [extAxInstanceFormula_def] at hv
  simp only [s1EvalFormula] at hv
  rw [s1EvalFormula_memAtom, s1EvalFormula_memAtom] at hv
  simp [s1EvalTerm, s1EvalFormula] at hv

/-! ### 2. Pure-Quantifier Gap (`GTNF` / `GTNF'` vs `GCI + {ExtAx, ABS}` / `GCI + nfTennant`) -/

/-- Witness sequent `⇒ ∃ x (x = {y : y = y})` separating classical calculi `GCI + ...` from pure
quantifier calculi `GTNF` and `GTNF'`. -/
@[expose] def pureQuantWitnessSeq : Sequent P ar :=
  ⟨0, {.ex 1 (.eq (.bvar 1) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩

/-- Definitional expansion of `pureQuantWitnessSeq`. -/
theorem pureQuantWitnessSeq_def :
    (pureQuantWitnessSeq : Sequent P ar) =
      ⟨0, {.ex 1 (.eq (.bvar 1) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩ := rfl

private theorem gci_extra_proves_pureQuantWitness (ax : Set (Sequent P ar)) :
    CutFreeProves ({ GCI with extraAxioms := ax } : CalcSpec P ar)
      (pureQuantWitnessSeq : Sequent P ar) := by
  let V : TFOTerm P ar := .tfo 0 (.eq (.bvar 0) (.bvar 0))
  have hV : LocallyClosedTerm V := by
    rw [locallyClosedTerm_def]; simp [V, freeBVarsTerm, freeBVarsFormula]
  have h1 : (1 : ℕ) ∉ freeBVarsTerm V := by rw [hV]; simp
  have heq : instBVarFormula 1 V (.eq (.bvar 1) V) = .eq V V := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem h1]
  refine ⟨.exR rfl 1 V hV (fun h ↦ by cases h) (TFODeriv.castSuc (by rw [heq])
    (.ref rfl V hV (.ax (.eq V V) 0 0)))⟩

/-- Cut-free derivability of `pureQuantWitnessSeq` in `GCI`. -/
theorem gci_proves_pureQuantWitness :
    CutFreeProves (GCI (P := P) (ar := ar)) pureQuantWitnessSeq :=
  gci_extra_proves_pureQuantWitness ∅

/-- Cut-free derivability of `pureQuantWitnessSeq` in `GCI + {ExtAx, ABS}`. -/
theorem gci_nfExtAxAbs_proves_pureQuantWitness (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GCI.withAxioms {s | nfExtAxAbsAxioms memPred hmem s})
      pureQuantWitnessSeq :=
  gci_extra_proves_pureQuantWitness _

/-- Cut-free derivability of `pureQuantWitnessSeq` in `GCI + nfTennantAxioms`. -/
theorem gci_nfTennant_proves_pureQuantWitness (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      pureQuantWitnessSeq :=
  gci_extra_proves_pureQuantWitness _

/-- Cut-free derivability of `pureQuantWitnessSeq` in `GSNF` (in contrast to `GTNF`/`GTNF'`). -/
theorem gsnf_proves_pureQuantWitness (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GSNF memPred hmem) pureQuantWitnessSeq := by
  have hlc : LocallyClosedTerm (.tfo 0 (.eq (.bvar 0) (.bvar 0)) : TFOTerm P ar) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula]
  exact gsnf_proves_exists_eq_cutFree 1 (.tfo 0 (.eq (.bvar 0) (.bvar 0))) hlc

mutual
  private noncomputable def s2EvalTerm (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Bool) : TFOTerm P ar → Bool
    | .bvar x => benv x
    | .param _ => false
    | .tfo x φ => s2EvalFormula memPred hmem (Function.update benv x false) φ

  private noncomputable def s2EvalFormula (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Bool) : TFOFormula P ar → Bool
    | .pred p args =>
      @dite _ (p = memPred) (Classical.propDecidable _)
        (fun hp ↦ s2EvalTerm memPred hmem benv
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)))
        (fun _ ↦ false)
    | .eq t₁ t₂ => s2EvalTerm memPred hmem benv t₁ == s2EvalTerm memPred hmem benv t₂
    | .neg φ => !s2EvalFormula memPred hmem benv φ
    | .and φ ψ => s2EvalFormula memPred hmem benv φ && s2EvalFormula memPred hmem benv ψ
    | .or φ ψ => s2EvalFormula memPred hmem benv φ || s2EvalFormula memPred hmem benv ψ
    | .imp φ ψ => !s2EvalFormula memPred hmem benv φ || s2EvalFormula memPred hmem benv ψ
    | .iff φ ψ => s2EvalFormula memPred hmem benv φ == s2EvalFormula memPred hmem benv ψ
    | .all x φ | .ex x φ => s2EvalFormula memPred hmem (Function.update benv x false) φ
end

private theorem s2EvalFormula_memAtom (memPred : P) (hmem : ar memPred = 2)
    (benv : ℕ → Bool) (t₁ t₂ : TFOTerm P ar) :
    s2EvalFormula memPred hmem benv (memAtom memPred hmem t₁ t₂) =
      s2EvalTerm memPred hmem benv t₂ := by
  rw [memAtom_def]
  simp only [s2EvalFormula, ↓reduceDIte]
  rfl

mutual
  private theorem s2EvalTerm_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Bool} (t : TFOTerm P ar)
      (h : ∀ x ∈ freeBVarsTerm t, benv₁ x = benv₂ x) :
      s2EvalTerm memPred hmem benv₁ t = s2EvalTerm memPred hmem benv₂ t := by
    cases t with
    | bvar x => exact h x (Finset.mem_singleton_self x)
    | param _ => rfl
    | tfo x φ =>
      exact s2EvalFormula_congr memPred hmem φ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]

  private theorem s2EvalFormula_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Bool} (φ : TFOFormula P ar)
      (h : ∀ x ∈ freeBVarsFormula φ, benv₁ x = benv₂ x) :
      s2EvalFormula memPred hmem benv₁ φ = s2EvalFormula memPred hmem benv₂ φ := by
    cases φ with
    | pred p args =>
      simp only [s2EvalFormula]
      split_ifs with hp
      · exact s2EvalTerm_congr memPred hmem _ fun z hz ↦
          h z (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hz⟩)
      · rfl
    | eq t₁ t₂ =>
      simp only [s2EvalFormula]
      rw [s2EvalTerm_congr memPred hmem t₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        s2EvalTerm_congr memPred hmem t₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | neg ψ =>
      simp only [s2EvalFormula, s2EvalFormula_congr memPred hmem ψ h]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [s2EvalFormula,
        s2EvalFormula_congr memPred hmem ψ₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        s2EvalFormula_congr memPred hmem ψ₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | all x ψ | ex x ψ =>
      simp only [s2EvalFormula]
      exact s2EvalFormula_congr memPred hmem ψ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
end

mutual
  private theorem s2EvalTerm_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Bool) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (s : TFOTerm P ar) :
      s2EvalTerm memPred hmem benv (instBVarTerm x t s) =
        s2EvalTerm memPred hmem (Function.update benv x (s2EvalTerm memPred hmem benv t)) s := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx; simp [instBVarTerm, s2EvalTerm]
      · simp [instBVarTerm, hzx, s2EvalTerm]
    | param _ => rfl
    | tfo w χ =>
      simp only [instBVarTerm]
      by_cases hwx : w = x
      · subst hwx; simp [s2EvalTerm, Function.update_idem]
      · simp only [hwx, ↓reduceIte, s2EvalTerm]
        have ht' : s2EvalTerm memPred hmem (Function.update benv w false) t =
            s2EvalTerm memPred hmem benv t :=
          s2EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [s2EvalFormula_instBVar_lc memPred hmem _ x ht χ, ht',
          Function.update_comm (Ne.symm hwx)]

  private theorem s2EvalFormula_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Bool) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (φ : TFOFormula P ar) :
      s2EvalFormula memPred hmem benv (instBVarFormula x t φ) =
        s2EvalFormula memPred hmem
          (Function.update benv x (s2EvalTerm memPred hmem benv t)) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, s2EvalFormula]
      split_ifs with hp
      · exact s2EvalTerm_instBVar_lc memPred hmem benv x ht _
      · rfl
    | eq s₁ s₂ =>
      simp only [instBVarFormula, s2EvalFormula,
        s2EvalTerm_instBVar_lc memPred hmem benv x ht]
    | neg ψ =>
      simp only [instBVarFormula, s2EvalFormula,
        s2EvalFormula_instBVar_lc memPred hmem benv x ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, s2EvalFormula,
        s2EvalFormula_instBVar_lc memPred hmem benv x ht ψ₁,
        s2EvalFormula_instBVar_lc memPred hmem benv x ht ψ₂]
    | all w ψ | ex w ψ =>
      simp only [instBVarFormula]
      by_cases hwx : w = x
      · subst hwx; simp [s2EvalFormula, Function.update_idem]
      · simp only [hwx, ↓reduceIte, s2EvalFormula]
        have ht' : s2EvalTerm memPred hmem (Function.update benv w false) t =
            s2EvalTerm memPred hmem benv t :=
          s2EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [s2EvalFormula_instBVar_lc memPred hmem _ x ht ψ, ht',
          Function.update_comm (Ne.symm hwx)]
end

private theorem s2Eval_sound (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem) s) :
    ∀ benv : ℕ → Bool, (∀ ψ ∈ s.ant, s2EvalFormula memPred hmem benv ψ = true) →
      ∃ ψ ∈ s.suc, s2EvalFormula memPred hmem benv ψ = true := by
  induction d with
  | ax φ _ _ => exact fun _ hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs => cases hs
  | cut _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ benv (fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | hΓ'
        · exact hv
        · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΓ'))) with ⟨χ, hχ, hχv⟩
      exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχ), hχv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih => exact fun benv hΓ ↦ ih benv fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
  | weakR _ _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    exact fun benv hΓ ↦ ih benv fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h'
  | contrR _ _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro benv hΓ
    have hneg := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, Bool.not_eq_true'] at hneg
    rcases ih benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · exact absurd hv (by simp [hneg])
    · exact ⟨ψ, hΔ, hv⟩
  | @negR φ _ _ _ ih =>
    intro benv hΓ
    by_cases hφ : s2EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · simp only [Bool.not_eq_true] at hφ
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, hφ]⟩
  | andL _ ih =>
    intro benv hΓ
    have hand := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, Bool.and_eq_true] at hand
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact hand.1
    · rcases Multiset.mem_cons.mp h' with rfl | h''
      · exact hand.2
      · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
  | andR _ _ ih₁ ih₂ =>
    intro benv hΓ
    rcases ih₁ benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases ih₂ benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hor := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, Bool.or_eq_true] at hor
    rcases hor with h₁ | h₂
    · exact ih₁ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | orR _ ih =>
    intro benv hΓ; rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have himp := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with h₁ | h₂
    · rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · exact ⟨ψ, h', hv⟩
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @impR φ _ _ _ _ ih =>
    intro benv hΓ
    by_cases h₁ : s2EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, h₁]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hiff := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, beq_iff_eq] at hiff
    by_cases h₁ : s2EvalFormula memPred hmem benv φ = true
    · have h₂ : s2EvalFormula memPred hmem benv _ = true := hiff ▸ h₁
      exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact h₂
          · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · simp only [Bool.not_eq_true] at h₁
      have h₂ : s2EvalFormula memPred hmem benv _ = false := hiff ▸ h₁
      rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact absurd hv (by simp [h₂])
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    by_cases h₁ : s2EvalFormula memPred hmem benv φ = true
    · rcases ih₁ benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, h₁, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases h₂ : s2EvalFormula memPred hmem benv ψ₀ = true
      · rcases ih₂ benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, h₂, hv]⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · simp only [Bool.not_eq_true] at h₁ h₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, h₁, h₂]⟩
  | @allL _ x t ht hp φ _ _ _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      refine ih benv fun ψ hψ ↦ ?_
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s2EvalFormula_instBVar_lc memPred hmem benv x ht]
        exact hall
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | allR _ x a _ _ ih =>
    intro benv hΓ
    rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [s2EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | @exL _ x a φ _ _ _ _ ih =>
    intro benv hΓ
    have hex := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [s2EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)]
      exact hex
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | exR _ x t ht hp _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s2EvalFormula_instBVar_lc memPred hmem benv x ht] at hv
        exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro benv hΓ
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · simp [s2EvalFormula]
    · exact hΓ ψ h'
  | @nfTennantR _ _ hn _ x a t _ φ _ _ _ _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro benv hΓ
    by_cases heq : s2EvalTerm memPred hmem benv t = s2EvalTerm memPred hmem benv (.tfo x φ)
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [s2EvalFormula, heq]⟩
    · have hinst : s2EvalFormula memPred hmem benv (instBVarFormula x (.param a) φ) =
          s2EvalTerm memPred hmem benv (.tfo x φ) := by
        rw [s2EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)]
        rfl
      have hmemP : s2EvalFormula memPred hmem benv
          (.pred memPred fun i ↦ if i.val = 0 then .param a else t) =
          s2EvalTerm memPred hmem benv t := by
        rw [← memAtom_def]; exact s2EvalFormula_memAtom memPred hmem benv (.param a) t
      cases hval : s2EvalTerm memPred hmem benv (.tfo x φ) with
      | true =>
        have htval : s2EvalTerm memPred hmem benv t = false := by
          cases htv : s2EvalTerm memPred hmem benv t <;> simp_all
        rcases ih₁ benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · rw [hinst, hval]
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | hΔ
        · rw [hmemP, htval] at hv; cases hv
        · exact ⟨ψ, Multiset.mem_cons_of_mem hΔ, hv⟩
      | false =>
        have htval : s2EvalTerm memPred hmem benv t = true := by
          cases htv : s2EvalTerm memPred hmem benv t <;> simp_all
        rcases ih₂ benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · rw [hmemP, htval]
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | hΔ
        · rw [hinst, hval] at hv; cases hv
        · exact ⟨ψ, Multiset.mem_cons_of_mem hΔ, hv⟩
  | @nfTennantL1 _ _ hn _ x b t _ φ _ _ _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro benv hΓ
    have heq := hΓ (.eq t (.tfo x φ)) (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, beq_iff_eq] at heq
    have hinst : s2EvalFormula memPred hmem benv (instBVarFormula x (.param b) φ) =
        s2EvalTerm memPred hmem benv (.tfo x φ) := by
      rw [s2EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param b)]
      rfl
    have hmemP : s2EvalFormula memPred hmem benv
        (.pred memPred fun i ↦ if i.val = 0 then .param b else t) =
        s2EvalTerm memPred hmem benv t := by
      rw [← memAtom_def]; exact s2EvalFormula_memAtom memPred hmem benv (.param b) t
    by_cases htval : s2EvalTerm memPred hmem benv t = true
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · rw [hmemP, htval]
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · simp only [Bool.not_eq_true] at htval
      rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · rw [hinst, ← heq, htval] at hv; cases hv
      · exact ⟨ψ, hΔ, hv⟩
  | @nfTennantL2 _ _ hn _ x b t _ φ _ _ _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro benv hΓ
    have heq := hΓ (.eq t (.tfo x φ)) (Multiset.mem_cons_self _ _)
    simp only [s2EvalFormula, beq_iff_eq] at heq
    have hinst : s2EvalFormula memPred hmem benv (instBVarFormula x (.param b) φ) =
        s2EvalTerm memPred hmem benv (.tfo x φ) := by
      rw [s2EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param b)]
      rfl
    have hmemP : s2EvalFormula memPred hmem benv
        (.pred memPred fun i ↦ if i.val = 0 then .param b else t) =
        s2EvalTerm memPred hmem benv t := by
      rw [← memAtom_def]; exact s2EvalFormula_memAtom memPred hmem benv (.param b) t
    by_cases htval : s2EvalTerm memPred hmem benv t = true
    · exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · rw [hinst, ← heq, htval]
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · simp only [Bool.not_eq_true] at htval
      rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · rw [hmemP, htval] at hv; cases hv
      · exact ⟨ψ, hΔ, hv⟩
  | twoLLPrime hn _ x t t' ht ht' args _ _ ih₁ ih₂ =>
    cases hn
    intro benv hΓ
    rcases ih₁ benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ
    · rcases ih₂ benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ'
      · simp only [s2EvalFormula, beq_iff_eq] at hv₁
        rw [s2EvalFormula_instBVar_lc memPred hmem benv x ht, hv₁,
          ← s2EvalFormula_instBVar_lc memPred hmem benv x ht'] at hv₂
        exact ⟨_, Multiset.mem_cons_self _ _, hv₂⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hΔ', hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hΔ, hv₁⟩
  | threeLLPrime _ t t' t'' _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro benv hΓ
    rcases ih₁ benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ₁
    · rcases ih₂ benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ₂
      · simp only [s2EvalFormula, beq_iff_eq] at hv₁ hv₂
        exact ih₃ benv fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · simp [s2EvalFormula, ← hv₁, hv₂]
          · exact hΓ ψ h'
      · exact ⟨ψ₂, hΔ₂, hv₂⟩
    · exact ⟨ψ₁, hΔ₁, hv₁⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h
  | ext h | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLDoublePrime _ h => cases h

/-- Separation 2 (**Theorem 5**): `pureQuantWitnessSeq` is unprovable in `GTNF`, despite being
cut-free provable in `GCI`, `GCI + {ExtAx, ABS}`, and `GCI + nfTennantAxioms`. -/
theorem not_gtnf_proves_pureQuantWitness (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GTNF memPred hmem) pureQuantWitnessSeq := by
  rintro ⟨d⟩
  rcases s2Eval_sound memPred hmem d (fun _ ↦ false)
    (fun _ h ↦ False.elim (Multiset.notMem_zero _ h)) with ⟨ψ, hψ, hv⟩
  rw [pureQuantWitnessSeq_def] at hψ
  rw [Multiset.mem_singleton.mp hψ] at hv
  simp [s2EvalFormula, s2EvalTerm] at hv

/-- Separation 2 (**Theorem 5**): `pureQuantWitnessSeq` is also unprovable in `GTNF'`. -/
theorem not_gtnfPrime_proves_pureQuantWitness (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GTNFPrime memPred hmem) pureQuantWitnessSeq :=
  fun h ↦ not_gtnf_proves_pureQuantWitness memPred hmem
    ((gtnf_iff_gtnfPrime pureQuantWitnessSeq).mpr h)

end NFTSeparations

end Papers.arxiv_2412_01414
