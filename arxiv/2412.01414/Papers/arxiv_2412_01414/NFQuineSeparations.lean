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

public import Papers.arxiv_2412_01414.NFCalculi

/-!
# Theorem 4 Separations for `GSNF` and `GPC + {=^Q, ExtAx', ABS}`

Formalizes the structural separation results around **Theorem 4**
(`main.tex`, lines 1018–1020, `arXiv:2412.01414`) under standard Lean axioms:

- **Necessity of schematic axioms in `nfQuineAxioms` over pure-quantifier `GPC`**: a 3-element
  `Fin 3` Henkin countermodel (`q1EvalFormula`) validates `GPC` augmented with object-language
  `=^Q` (`quineEq`), closed `ExtAx'`, and closed stratified `ABS` (`nfQuineClosedAxioms`) while
  simultaneously falsifying `absInst`, `extAxPrimeLeft`, and `extAxPrimeRight` instances that are
  cut-free provable in `GSNF`.

## Main declarations

- `nfQuineClosedAxioms`: `=^Q`, closed `ExtAx'`, and closed stratified `ABS` over `GPC` (without
  `absInst`, `extAxPrimeLeft`, or `extAxPrimeRight`).
- `gsnf_proves_absInst_univ`, `not_gpc_nfQuineClosed_proves_absInst_univ`:
  separation showing `absInst` is independent of `GPC + {=^Q, ExtAx', ABS}` yet cut-free in `GSNF`.
- `gsnf_proves_extAxPrimeLeft_witness`, `not_gpc_nfQuineClosed_proves_extAxPrimeLeft`:
  separation showing `extAxPrimeLeft` is independent of `GPC + {=^Q, ExtAx', ABS}` yet cut-free in
  `GSNF`.
- `gsnf_proves_extAxPrimeRight_witness`, `not_gpc_nfQuineClosed_proves_extAxPrimeRight`:
  separation showing `extAxPrimeRight` is independent of `GPC + {=^Q, ExtAx', ABS}` yet cut-free
  in `GSNF`.
- `ValidGSNFThreeLL`, `gsnf_valid_sub_gc_nfQuineClosed`, `NotFreeInTfoTerm`, `NotFreeInTfo`,
  `gsnf_leibniz_notFreeInTfo`, `ValidGCForGSNF`, `gc_nfQuineClosed_valid_sub_gsnf`:
  bridge between `GSNF` and full-quantifier `GC + {=^Q, ExtAx', ABS}` (`nfQuineClosedAxioms`)
  without schematic `absInst`/`extAxPrimeLeft`/`extAxPrimeRight`, exact over NF's `[Subsingleton P]`
  signature on derivations whose non-parameter `(∀⇒)`/`(⇒∃)` witnesses satisfy `NotFreeInTfo`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFQuineSeparations

variable {P : Type u} {ar : P → ℕ}

/-- Quinean NF axioms without the schematic term-instantiated axioms `absInst`,
`extAxPrimeLeft`, and `extAxPrimeRight`: object-language `=^Q` (`quineEq`), closed `ExtAx'`,
and closed stratified `ABS`. -/
inductive nfQuineClosedAxioms (memPred : P) (hmem : ar memPred = 2) : Sequent P ar → Prop
  /-- Object-language Quinean identity schema `t = t' ↔ ∀ z (z ∈ t ↔ z ∈ t')`. -/
  | quineEq (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') :
      nfQuineClosedAxioms memPred hmem ⟨0, {quineEqBicondFormula memPred hmem t t'}⟩
  /-- Closed Quinean extensionality axiom `ExtAx'`. -/
  | extAxPrime : nfQuineClosedAxioms memPred hmem ⟨0, {extAxPrimeFormula memPred hmem}⟩
  /-- Closed stratified comprehension axiom `ABS`. -/
  | absClosed (y : ℕ) (φ : TFOFormula P ar) (hstrat : IsStratified memPred hmem φ) :
      nfQuineClosedAxioms memPred hmem ⟨0, {absFormula memPred hmem y φ}⟩

/-- Cut-free derivability in `GSNF` of the `absInst` witness `{x : x = x} ∈ {x : x = x} ↔
({x : x = x} = {x : x = x})`. -/
theorem gsnf_proves_absInst_univ (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GSNF memPred hmem)
      ⟨0, {(absInstanceFormula memPred hmem 0 (.tfo 0 (.eq (.bvar 0) (.bvar 0)))
        (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  have ht₀ : LocallyClosedTerm (.tfo 0 (.eq (.bvar 0) (.bvar 0) : TFOFormula P ar)) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula]
  exact ⟨gsnfAbsInstanceCutFree 0 _ ht₀ (isStratified_eq_bvar_self memPred hmem 0)⟩

/-- Cut-free derivability in `GSNF` of the `extAxPrimeLeft` separation witness. -/
theorem gsnf_proves_extAxPrimeLeft_witness (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GSNF memPred hmem)
      ⟨0, {(extAxPrimeLeftInstance memPred hmem (.param 0)
        (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩ := by
  have ht₁ : LocallyClosedTerm (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)) : TFOFormula P ar)) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula]
  exact ⟨.impR (.impR (by
    rw [Multiset.cons_swap]
    exact gsnfExtAxPrimeLeftCutFree (.param 0) _ _ (locallyClosedTerm_param 0) ht₁))⟩

/-- Cut-free derivability in `GSNF` of the `extAxPrimeRight` separation witness. -/
theorem gsnf_proves_extAxPrimeRight_witness (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GSNF memPred hmem)
      ⟨0, {(extAxPrimeRightInstance memPred hmem (.param 0)
        (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩ := by
  have ht₁ : LocallyClosedTerm (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)) : TFOFormula P ar)) := by
    rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula]
  exact ⟨.impR (.impR (by
    rw [Multiset.cons_swap]
    exact gsnfExtAxPrimeRightCutFree (.param 0) _ _ (locallyClosedTerm_param 0) ht₁))⟩

mutual
  private noncomputable def q1EvalTerm (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) : TFOTerm P ar → Fin 3
    | .bvar x => benv x
    | .param _ => 0
    | .tfo x φ => if q1EvalFormula memPred hmem (Function.update benv x 0) φ then 2 else 1

  private noncomputable def q1EvalFormula (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) : TFOFormula P ar → Bool
    | .pred p args =>
      @dite _ (p = memPred) (Classical.propDecidable _)
        (fun hp ↦
          let u := q1EvalTerm memPred hmem benv
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0))
          let v := q1EvalTerm memPred hmem benv
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1))
          (u == 0 && v == 2) || (u == 2 && v == 0))
        (fun _ ↦ false)
    | .eq t₁ t₂ => (q1EvalTerm memPred hmem benv t₁ == 2) ==
        (q1EvalTerm memPred hmem benv t₂ == 2)
    | .neg φ => !q1EvalFormula memPred hmem benv φ
    | .and φ ψ => q1EvalFormula memPred hmem benv φ && q1EvalFormula memPred hmem benv ψ
    | .or φ ψ => q1EvalFormula memPred hmem benv φ || q1EvalFormula memPred hmem benv ψ
    | .imp φ ψ => !q1EvalFormula memPred hmem benv φ || q1EvalFormula memPred hmem benv ψ
    | .iff φ ψ => q1EvalFormula memPred hmem benv φ == q1EvalFormula memPred hmem benv ψ
    | .all x φ | .ex x φ => q1EvalFormula memPred hmem (Function.update benv x 0) φ
end

private theorem q1EvalFormula_memAtom (memPred : P) (hmem : ar memPred = 2)
    (benv : ℕ → Fin 3) (t₁ t₂ : TFOTerm P ar) :
    q1EvalFormula memPred hmem benv (memAtom memPred hmem t₁ t₂) =
      ((q1EvalTerm memPred hmem benv t₁ == 0 && q1EvalTerm memPred hmem benv t₂ == 2) ||
       (q1EvalTerm memPred hmem benv t₁ == 2 && q1EvalTerm memPred hmem benv t₂ == 0)) := by
  rw [memAtom_def]
  simp only [q1EvalFormula, ↓reduceDIte]
  rfl

mutual
  private theorem q1EvalTerm_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Fin 3} (t : TFOTerm P ar)
      (h : ∀ x ∈ freeBVarsTerm t, benv₁ x = benv₂ x) :
      q1EvalTerm memPred hmem benv₁ t = q1EvalTerm memPred hmem benv₂ t := by
    cases t with
    | bvar x => exact h x (Finset.mem_singleton_self x)
    | param _ => rfl
    | tfo x φ =>
      have hφ : q1EvalFormula memPred hmem (Function.update benv₁ x 0) φ =
          q1EvalFormula memPred hmem (Function.update benv₂ x 0) φ :=
        q1EvalFormula_congr memPred hmem φ fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
      simp only [q1EvalTerm, hφ]

  private theorem q1EvalFormula_congr (memPred : P) (hmem : ar memPred = 2)
      {benv₁ benv₂ : ℕ → Fin 3} (φ : TFOFormula P ar)
      (h : ∀ x ∈ freeBVarsFormula φ, benv₁ x = benv₂ x) :
      q1EvalFormula memPred hmem benv₁ φ = q1EvalFormula memPred hmem benv₂ φ := by
    cases φ with
    | pred p args =>
      simp only [q1EvalFormula]
      split_ifs with hp
      · have hu := q1EvalTerm_congr memPred hmem
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)) fun z hz ↦
          h z (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hz⟩)
        have hv := q1EvalTerm_congr memPred hmem
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)) fun z hz ↦
          h z (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hz⟩)
        simp only [hu, hv]
      · rfl
    | eq t₁ t₂ =>
      simp only [q1EvalFormula]
      rw [q1EvalTerm_congr memPred hmem t₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        q1EvalTerm_congr memPred hmem t₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | neg ψ =>
      simp only [q1EvalFormula, q1EvalFormula_congr memPred hmem ψ h]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [q1EvalFormula,
        q1EvalFormula_congr memPred hmem ψ₁ fun z hz ↦ h z (Finset.mem_union_left _ hz),
        q1EvalFormula_congr memPred hmem ψ₂ fun z hz ↦ h z (Finset.mem_union_right _ hz)]
    | all x ψ | ex x ψ =>
      simp only [q1EvalFormula]
      exact q1EvalFormula_congr memPred hmem ψ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
end

mutual
  private theorem q1EvalTerm_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (s : TFOTerm P ar) :
      q1EvalTerm memPred hmem benv (instBVarTerm x t s) =
        q1EvalTerm memPred hmem (Function.update benv x (q1EvalTerm memPred hmem benv t)) s := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx; simp [instBVarTerm, q1EvalTerm]
      · simp [instBVarTerm, hzx, q1EvalTerm]
    | param _ => rfl
    | tfo w χ =>
      simp only [instBVarTerm]
      by_cases hwx : w = x
      · subst hwx; simp [q1EvalTerm, Function.update_idem]
      · simp only [hwx, ↓reduceIte, q1EvalTerm]
        have ht' : q1EvalTerm memPred hmem (Function.update benv w 0) t =
            q1EvalTerm memPred hmem benv t :=
          q1EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [q1EvalFormula_instBVar_lc memPred hmem _ x ht χ, ht',
          Function.update_comm (Ne.symm hwx)]

  private theorem q1EvalFormula_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (φ : TFOFormula P ar) :
      q1EvalFormula memPred hmem benv (instBVarFormula x t φ) =
        q1EvalFormula memPred hmem
          (Function.update benv x (q1EvalTerm memPred hmem benv t)) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, q1EvalFormula]
      split_ifs with hp
      · simp only [q1EvalTerm_instBVar_lc memPred hmem benv x ht]
      · rfl
    | eq s₁ s₂ =>
      simp only [instBVarFormula, q1EvalFormula,
        q1EvalTerm_instBVar_lc memPred hmem benv x ht]
    | neg ψ =>
      simp only [instBVarFormula, q1EvalFormula,
        q1EvalFormula_instBVar_lc memPred hmem benv x ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, q1EvalFormula,
        q1EvalFormula_instBVar_lc memPred hmem benv x ht ψ₁,
        q1EvalFormula_instBVar_lc memPred hmem benv x ht ψ₂]
    | all w ψ | ex w ψ =>
      simp only [instBVarFormula]
      by_cases hwx : w = x
      · subst hwx; simp [q1EvalFormula, Function.update_idem]
      · simp only [hwx, ↓reduceIte, q1EvalFormula]
        have ht' : q1EvalTerm memPred hmem (Function.update benv w 0) t =
            q1EvalTerm memPred hmem benv t :=
          q1EvalTerm_congr memPred hmem t fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        rw [q1EvalFormula_instBVar_lc memPred hmem _ x ht ψ, ht',
          Function.update_comm (Ne.symm hwx)]
end

mutual
  private theorem q1EvalTerm_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) {y x' : ℕ} (s : TFOTerm P ar) (hx : x' ∉ nfAllBVarsTerm s) :
      q1EvalTerm memPred hmem benv (instBVarTerm y (.bvar x') s) =
        q1EvalTerm memPred hmem (Function.update benv y (benv x')) s := by
    cases s with
    | bvar z =>
      by_cases hzy : z = y
      · subst hzy; simp [instBVarTerm, q1EvalTerm]
      · simp [instBVarTerm, hzy, q1EvalTerm]
    | param _ => rfl
    | tfo w χ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hx
      simp only [instBVarTerm]
      by_cases hwy : w = y
      · subst hwy; simp [q1EvalTerm, Function.update_idem]
      · simp only [hwy, ↓reduceIte, q1EvalTerm]
        have hfx := q1EvalFormula_instBVar_fresh_bvar memPred hmem (Function.update benv w 0)
          (y := y) χ hx.2
        have hwx' : x' ≠ w := hx.1
        rw [hfx, Function.update_of_ne hwx', Function.update_comm (Ne.symm hwy)]

  private theorem q1EvalFormula_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (benv : ℕ → Fin 3) {y x' : ℕ} (φ : TFOFormula P ar) (hx : x' ∉ nfAllBVarsFormula φ) :
      q1EvalFormula memPred hmem benv (instBVarFormula y (.bvar x') φ) =
        q1EvalFormula memPred hmem (Function.update benv y (benv x')) φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hx
      simp only [instBVarFormula, q1EvalFormula]
      split_ifs with hp
      · simp only [q1EvalTerm_instBVar_fresh_bvar memPred hmem benv _ (hx _)]
      · rfl
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, q1EvalFormula,
        q1EvalTerm_instBVar_fresh_bvar memPred hmem benv s₁ hx.1,
        q1EvalTerm_instBVar_fresh_bvar memPred hmem benv s₂ hx.2]
    | neg ψ =>
      exact congrArg (!·) (q1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ hx)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, q1EvalFormula,
        q1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ₁ hx.1,
        q1EvalFormula_instBVar_fresh_bvar memPred hmem benv ψ₂ hx.2]
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hx
      simp only [instBVarFormula]
      by_cases hwy : w = y
      · subst hwy; simp [q1EvalFormula, Function.update_idem]
      · simp only [hwy, ↓reduceIte, q1EvalFormula]
        have hfx := q1EvalFormula_instBVar_fresh_bvar memPred hmem (Function.update benv w 0)
          (y := y) ψ hx.2
        have hwx' : x' ≠ w := hx.1
        rw [hfx, Function.update_of_ne hwx', Function.update_comm (Ne.symm hwy)]
end

private theorem q1EvalFormula_nfQuineClosedAxioms (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar} (hs : nfQuineClosedAxioms memPred hmem s) (benv : ℕ → Fin 3) :
    ∃ ψ ∈ s.suc, q1EvalFormula memPred hmem benv ψ = true := by
  cases hs with
  | quineEq t₁ t₂ _ _ =>
    refine ⟨quineEqBicondFormula memPred hmem t₁ t₂, Multiset.mem_singleton_self _, ?_⟩
    set z := freshParam (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂)
    have hz₁ : z ∉ freeBVarsTerm t₁ :=
      fun h ↦ freshParam_not_mem (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂) (Finset.mem_union_left _ h)
    have hz₂ : z ∉ freeBVarsTerm t₂ :=
      fun h ↦ freshParam_not_mem (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂) (Finset.mem_union_right _ h)
    change q1EvalFormula memPred hmem benv
      (.iff (.eq t₁ t₂) (quineEqFormula memPred hmem t₁ t₂)) = true
    rw [quineEqFormula_def]
    simp only [q1EvalFormula]
    rw [q1EvalFormula_memAtom, q1EvalFormula_memAtom]
    have ht₁ : q1EvalTerm memPred hmem (Function.update benv z 0) t₁ =
        q1EvalTerm memPred hmem benv t₁ :=
      q1EvalTerm_congr memPred hmem t₁ fun w hw ↦
        Function.update_of_ne (by rintro rfl; exact hz₁ hw) _ _
    have ht₂ : q1EvalTerm memPred hmem (Function.update benv z 0) t₂ =
        q1EvalTerm memPred hmem benv t₂ :=
      q1EvalTerm_congr memPred hmem t₂ fun w hw ↦
        Function.update_of_ne (by rintro rfl; exact hz₂ hw) _ _
    simp only [q1EvalTerm, Function.update_self]
    rw [show freshParam (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂) = z from rfl, ht₁, ht₂]
    simp
  | extAxPrime =>
    refine ⟨extAxPrimeFormula memPred hmem, Multiset.mem_singleton_self _, ?_⟩
    rw [extAxPrimeFormula_def]
    simp only [q1EvalFormula]
    rw [q1EvalFormula_memAtom, q1EvalFormula_memAtom]
    simp [q1EvalTerm]
  | absClosed y φ _ =>
    refine ⟨absFormula memPred hmem y φ, Multiset.mem_singleton_self _, ?_⟩
    set x := freshParam (nfAllBVarsFormula φ ∪ {y})
    change q1EvalFormula memPred hmem benv
      (.all x (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ))
        (instBVarFormula y (.bvar x) φ))) = true
    have hx : x ∉ nfAllBVarsFormula φ :=
      fun h ↦ freshParam_not_mem (nfAllBVarsFormula φ ∪ {y}) (Finset.mem_union_left _ h)
    simp only [q1EvalFormula]
    rw [q1EvalFormula_memAtom, q1EvalFormula_instBVar_fresh_bvar memPred hmem _ φ hx]
    simp only [Function.update_self, q1EvalTerm]
    cases q1EvalFormula memPred hmem (Function.update (Function.update benv x 0) y 0) φ <;> simp

private theorem q1Eval_sound (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar}
    (d : TFODeriv (GPC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}) s) :
    ∀ benv : ℕ → Fin 3, (∀ ψ ∈ s.ant, q1EvalFormula memPred hmem benv ψ = true) →
      ∃ ψ ∈ s.suc, q1EvalFormula memPred hmem benv ψ = true := by
  induction d with
  | ax φ _ _ => exact fun _ hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs =>
    rcases hs with h | hax
    · cases h
    · exact fun benv _ ↦ q1EvalFormula_nfQuineClosedAxioms memPred hmem hax benv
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
    simp only [q1EvalFormula, Bool.not_eq_true'] at hneg
    rcases ih benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · exact absurd hv (by simp [hneg])
    · exact ⟨ψ, hΔ, hv⟩
  | @negR φ _ _ _ ih =>
    intro benv hΓ
    by_cases hφ : q1EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · simp only [Bool.not_eq_true] at hφ
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, hφ]⟩
  | andL _ ih =>
    intro benv hΓ
    have hand := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [q1EvalFormula, Bool.and_eq_true] at hand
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
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hor := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [q1EvalFormula, Bool.or_eq_true] at hor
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
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro benv hΓ
    have himp := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [q1EvalFormula, Bool.or_eq_true, Bool.not_eq_true'] at himp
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
    by_cases h₁ : q1EvalFormula memPred hmem benv φ = true
    · rcases ih benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, h₁]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    have hiff := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [q1EvalFormula, beq_iff_eq] at hiff
    by_cases h₁ : q1EvalFormula memPred hmem benv φ = true
    · have h₂ : q1EvalFormula memPred hmem benv _ = true := hiff ▸ h₁
      exact ih₂ benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact h₂
          · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · simp only [Bool.not_eq_true] at h₁
      have h₂ : q1EvalFormula memPred hmem benv _ = false := hiff ▸ h₁
      rcases ih₁ benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact absurd hv (by simp [h₂])
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro benv hΓ
    by_cases h₁ : q1EvalFormula memPred hmem benv φ = true
    · rcases ih₁ benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, h₁, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases h₂ : q1EvalFormula memPred hmem benv ψ₀ = true
      · rcases ih₂ benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, h₂, hv]⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · simp only [Bool.not_eq_true] at h₁ h₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [q1EvalFormula, h₁, h₂]⟩
  | @allL _ x t ht hp φ _ _ _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      refine ih benv fun ψ hψ ↦ ?_
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [q1EvalFormula_instBVar_lc memPred hmem benv x ht]
        exact hall
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | allR _ x a _ _ ih =>
    intro benv hΓ
    rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [q1EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | @exL _ x a φ _ _ _ _ ih =>
    intro benv hΓ
    have hex := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    refine ih benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [q1EvalFormula_instBVar_lc memPred hmem benv x (locallyClosedTerm_param a)]
      exact hex
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | exR _ x t ht hp _ ih =>
    intro benv hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      rcases ih benv hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [q1EvalFormula_instBVar_lc memPred hmem benv x ht] at hv
        exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h
  | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | quineEqR _ h | quineEqL _ h
  | nfAbsL _ h | nfAbsR _ h | threeLL _ h | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h
  | twoLLPrime _ h | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h

/-- Separation 1 (**Theorem 4**): `absInst` is not derivable in `GPC + {=^Q, ExtAx', ABS}`,
even though it is cut-free derivable in `GSNF`. -/
theorem not_gpc_nfQuineClosed_proves_absInst_univ (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GPC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {(absInstanceFormula memPred hmem 0 (.tfo 0 (.eq (.bvar 0) (.bvar 0)))
        (.eq (.bvar 0) (.bvar 0)))}⟩ := by
  rintro ⟨d⟩
  rcases q1Eval_sound memPred hmem d (fun _ ↦ 0) (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
    with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ, absInstanceFormula_def] at hv
  simp only [q1EvalFormula] at hv
  rw [q1EvalFormula_memAtom] at hv
  simp [instBVarFormula, instBVarTerm, q1EvalTerm, q1EvalFormula] at hv

/-- Separation 2 (**Theorem 4**): `extAxPrimeLeft` is not derivable in `GPC + {=^Q, ExtAx', ABS}`,
even though it is cut-free derivable in `GSNF`. -/
theorem not_gpc_nfQuineClosed_proves_extAxPrimeLeft (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GPC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {(extAxPrimeLeftInstance memPred hmem (.param 0)
        (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩ := by
  rintro ⟨d⟩
  rcases q1Eval_sound memPred hmem d (fun _ ↦ 0) (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
    with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ] at hv
  change q1EvalFormula memPred hmem (fun _ ↦ 0)
    (.imp (.eq (.param 0) (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))))
      (.imp (memAtom memPred hmem (.tfo 0 (.eq (.bvar 0) (.bvar 0))) (.param 0))
        (memAtom memPred hmem (.tfo 0 (.eq (.bvar 0) (.bvar 0)))
          (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0))))))) = true at hv
  simp only [q1EvalFormula] at hv
  rw [q1EvalFormula_memAtom, q1EvalFormula_memAtom] at hv
  simp [q1EvalTerm, q1EvalFormula] at hv

/-- Separation 3 (**Theorem 4**): `extAxPrimeRight` is not derivable in
`GPC + {=^Q, ExtAx', ABS}`, even though it is cut-free derivable in `GSNF`. -/
theorem not_gpc_nfQuineClosed_proves_extAxPrimeRight (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GPC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {(extAxPrimeRightInstance memPred hmem (.param 0)
        (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))}⟩ := by
  rintro ⟨d⟩
  rcases q1Eval_sound memPred hmem d (fun _ ↦ 0) (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
    with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ] at hv
  change q1EvalFormula memPred hmem (fun _ ↦ 0)
    (.imp (.eq (.param 0) (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0)))))
      (.imp (memAtom memPred hmem (.param 0) (.tfo 0 (.eq (.bvar 0) (.bvar 0))))
        (memAtom memPred hmem (.tfo 0 (.neg (.eq (.bvar 0) (.bvar 0))))
          (.tfo 0 (.eq (.bvar 0) (.bvar 0)))))) = true at hv
  simp only [q1EvalFormula] at hv
  rw [q1EvalFormula_memAtom, q1EvalFormula_memAtom] at hv
  simp [q1EvalTerm, q1EvalFormula] at hv

/-! ### Full-Quantifier `GC + {=^Q, ExtAx', ABS}` vs `GSNF` -/

/-- Side condition on `GSNF` derivations requiring every `(3LL)` witness `t''` to be locally
closed (the standard Gentzen discipline where bound variables do not appear free in sequents). -/
@[expose]
def ValidGSNFThreeLL {memPred : P} {hmem : ar memPred = 2} :
    {s : Sequent P ar} → TFODeriv (GSNF memPred hmem) s → Prop
  | _, .cut _ d₁ d₂ | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂
  | _, .iffL d₁ d₂ | _, .iffR d₁ d₂ | _, .quineEqR _ _ _ _ _ _ _ _ d₁ d₂
  | _, .quineEqL _ _ _ _ _ _ _ d₁ d₂ =>
      ValidGSNFThreeLL d₁ ∧ ValidGSNFThreeLL d₂
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allL _ _ _ _ _ d | _, .allR _ _ _ _ d | _, .exL _ _ _ _ d | _, .exR _ _ _ _ _ d
  | _, .nfAbsL _ _ _ _ _ _ d | _, .nfAbsR _ _ _ _ _ _ d => ValidGSNFThreeLL d
  | _, .threeLL _ _ t t' _ _ (φ₁ := φ₁) (φ₂ := φ₂) _ d₁ d₂ d₃ =>
      (∃ t'' : TFOTerm P ar, LocallyClosedTerm t'' ∧
        ((φ₁ = memAtom memPred hmem t'' t ∧ φ₂ = memAtom memPred hmem t'' t') ∨
         (φ₁ = memAtom memPred hmem t t'' ∧ φ₂ = memAtom memPred hmem t' t''))) ∧
        ValidGSNFThreeLL d₁ ∧ ValidGSNFThreeLL d₂ ∧ ValidGSNFThreeLL d₃
  | _, .ax _ _ _ | _, .extraAx _ => True
  | _, _ => False

mutual
  private theorem nf_freeBVarsTerm_subset_nfAllBVarsTerm (t : TFOTerm P ar) :
      freeBVarsTerm t ⊆ nfAllBVarsTerm t := by
    cases t with
    | bvar _ | param _ => exact Finset.Subset.refl _
    | tfo x φ =>
      intro z hz
      simp only [freeBVarsTerm, Finset.mem_erase] at hz
      exact Finset.mem_insert_of_mem (nf_freeBVarsFormula_subset_nfAllBVarsFormula φ hz.2)

  private theorem nf_freeBVarsFormula_subset_nfAllBVarsFormula (φ : TFOFormula P ar) :
      freeBVarsFormula φ ⊆ nfAllBVarsFormula φ := by
    cases φ with
    | pred _ args =>
      intro z hz
      simp only [freeBVarsFormula, nfAllBVarsFormula, mem_finUnion_iff] at hz ⊢
      rcases hz with ⟨i, hi⟩
      exact ⟨i, nf_freeBVarsTerm_subset_nfAllBVarsTerm (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union (nf_freeBVarsTerm_subset_nfAllBVarsTerm t₁)
        (nf_freeBVarsTerm_subset_nfAllBVarsTerm t₂)
    | neg φ => exact nf_freeBVarsFormula_subset_nfAllBVarsFormula φ
    | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ =>
      exact Finset.union_subset_union (nf_freeBVarsFormula_subset_nfAllBVarsFormula φ)
        (nf_freeBVarsFormula_subset_nfAllBVarsFormula ψ)
    | all x φ | ex x φ =>
      intro z hz
      simp only [freeBVarsFormula, Finset.mem_erase] at hz
      exact Finset.mem_insert_of_mem (nf_freeBVarsFormula_subset_nfAllBVarsFormula φ hz.2)
end

private theorem instBVarFormula_absFormula_body {memPred : P} {hmem : ar memPred = 2}
    (y : ℕ) (t : TFOTerm P ar) (φ : TFOFormula P ar) :
    let x := freshParam (nfAllBVarsFormula φ ∪ {y})
    instBVarFormula x t
      (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ)) (instBVarFormula y (.bvar x) φ)) =
      absInstanceFormula memPred hmem y t φ := by
  intro x
  have hx : x ∉ nfAllBVarsFormula φ ∪ {y} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
  have hfree : x ∉ freeBVarsFormula φ :=
    fun hmemf ↦ hx.1 (nf_freeBVarsFormula_subset_nfAllBVarsFormula φ hmemf)
  rw [instBVarFormula, instBVarFormula_memAtom,
    instBVarFormula_instBVar_fresh_bvar t φ hx.1, absInstanceFormula_def]
  simp only [memAtom_def, instBVarTerm, ↓reduceIte, Ne.symm hx.2,
    instBVarFormula_not_mem hfree]

private theorem instBVarFormula_quineEq_body {memPred : P} {hmem : ar memPred = 2}
    {z : ℕ} (t t' t'' : TFOTerm P ar) (hz : z ∉ freeBVarsTerm t ∪ freeBVarsTerm t') :
    instBVarFormula z t''
      (.iff (memAtom memPred hmem (.bvar z) t) (memAtom memPred hmem (.bvar z) t')) =
      .iff (memAtom memPred hmem t'' t) (memAtom memPred hmem t'' t') := by
  simp only [Finset.mem_union, not_or] at hz
  rw [instBVarFormula, instBVarFormula_memAtom, instBVarFormula_memAtom]
  simp [instBVarTerm, instBVarTerm_not_mem hz.1, instBVarTerm_not_mem hz.2]

private theorem gc_nfQuineClosed_proves_absInst {memPred : P} {hmem : ar memPred = 2}
    (y : ℕ) (t : TFOTerm P ar) (φ : TFOFormula P ar) (ht : LocallyClosedTerm t)
    (hstrat : IsStratified memPred hmem φ) :
    Proves (GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {absInstanceFormula memPred hmem y t φ}⟩ := by
  let T := GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}
  let x := freshParam (nfAllBVarsFormula φ ∪ {y})
  have hax : TFODeriv T ⟨0, {absFormula memPred hmem y φ}⟩ :=
    .extraAx (Or.inr (.absClosed y φ hstrat))
  have hallL : TFODeriv T ⟨{absFormula memPred hmem y φ},
      {absInstanceFormula memPred hmem y t φ}⟩ := by
    refine .allL (spec := T) rfl x t ht (fun h ↦ by cases h) ?_
    rw [instBVarFormula_absFormula_body y t φ]
    exact .ax _ 0 0
  exact ⟨by simpa using TFODeriv.cut (spec := T) rfl hax hallL⟩

private theorem gc_nfQuineClosed_proves_extAxPrimeLeft {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (ht'' : LocallyClosedTerm t'') :
    Proves (GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {extAxPrimeLeftInstance memPred hmem t t' t''}⟩ := by
  let T := GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}
  let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
  have hq : TFODeriv T ⟨{.eq t t'}, {quineEqFormula memPred hmem t t'}⟩ :=
    iffElimLeft (spec := T) rfl (.extraAx (Or.inr (.quineEq t t' ht ht')))
  have hallL : TFODeriv T ⟨{quineEqFormula memPred hmem t t', memAtom memPred hmem t'' t},
      {memAtom memPred hmem t'' t'}⟩ := by
    rw [quineEqFormula_def]
    refine .allL (spec := T) rfl z t'' ht'' (fun h ↦ by cases h) ?_
    rw [instBVarFormula_quineEq_body t t' t'' (freshParam_not_mem _)]
    exact .iffL (.ax _ _ _) (by rw [Multiset.cons_swap]; exact .ax _ _ _)
  have hcut := TFODeriv.cut (spec := T) rfl hq hallL
  refine ⟨.impR (.impR ?_)⟩
  rw [Multiset.cons_swap]
  simpa using hcut

private theorem gc_nfQuineClosed_proves_extAxPrimeRight {memPred : P} {hmem : ar memPred = 2}
    (t t' t'' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (ht'' : LocallyClosedTerm t'') :
    Proves (GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s})
      ⟨0, {extAxPrimeRightInstance memPred hmem t t' t''}⟩ := by
  let T := GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}
  have hax : TFODeriv T ⟨0, {extAxPrimeFormula memPred hmem}⟩ :=
    .extraAx (Or.inr .extAxPrime)
  have ht_1 : 1 ∉ freeBVarsTerm t := by rw [ht]; simp
  have ht_2 : 2 ∉ freeBVarsTerm t := by rw [ht]; simp
  have ht'_2 : 2 ∉ freeBVarsTerm t' := by rw [ht']; simp
  have hall1 : TFODeriv T ⟨{extAxPrimeFormula memPred hmem},
      {extAxPrimeRightInstance memPred hmem t t' t''}⟩ := by
    rw [extAxPrimeFormula_def]
    refine .allL (spec := T) rfl 0 t ht (fun h ↦ by cases h) ?_
    refine .allL (spec := T) rfl 1 t' ht' (fun h ↦ by cases h) ?_
    refine .allL (spec := T) rfl 2 t'' ht'' (fun h ↦ by cases h) ?_
    simp only [instBVarFormula, instBVarFormula_memAtom, instBVarTerm, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, instBVarTerm_not_mem ht_1,
      instBVarTerm_not_mem ht_2, instBVarTerm_not_mem ht'_2]
    exact .ax _ 0 0
  exact ⟨by simpa using TFODeriv.cut (spec := T) rfl hax hall1⟩

/-- Every `GSNF` derivation satisfying `ValidGSNFThreeLL` embeds into full-quantifier
`GC + {=^Q, ExtAx', ABS}` (`nfQuineClosedAxioms`) without schematic `absInst`,
`extAxPrimeLeft`, or `extAxPrimeRight`. -/
theorem gsnf_valid_sub_gc_nfQuineClosed {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} {d : TFODeriv (GSNF memPred hmem) s}
    (hd : ValidGSNFThreeLL d) :
    Proves (GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}) s := by
  let T := GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx h => exact False.elim h
  | cut _ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩
    exact ⟨.cut rfl d₁' d₂'⟩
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
  | allL _ x t ht _ _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.allL rfl x t ht (fun h ↦ by cases h) d'⟩
  | allR _ x a hf _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.allR rfl x a hf d'⟩
  | exL _ x a hf _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.exL rfl x a hf d'⟩
  | exR _ x t ht _ _ ih =>
    rcases ih hd with ⟨d'⟩
    exact ⟨.exR rfl x t ht (fun h ↦ by cases h) d'⟩
  | quineEqR hnf _ a t t' ht ht' hf _ _ ih₁ ih₂ =>
    rename_i Γ Δ _ _
    cases hnf
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩
    let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
    have hq : TFODeriv T ⟨Γ, quineEqFormula memPred hmem t t' ::ₘ Δ⟩ := by
      refine .allR rfl z a (by
        simp only [paramsFormula, paramsFormula_memAtom, paramsTerm,
          Finset.mem_union, not_or] at hf ⊢
        exact ⟨⟨hf.1.1.1, hf.1.1.2⟩, ⟨Finset.notMem_empty _, hf.1.2⟩,
          Finset.notMem_empty _, hf.2⟩) ?_
      rw [instBVarFormula_quine_fresh memPred hmem (z := z) (a := a) (t₁ := t) (t₂ := t')
        (freshParam_not_mem _)]
      exact .iffR d₁' d₂'
    have hcut := TFODeriv.cut (spec := T) rfl hq
      (iffElimRight (spec := T) rfl (.extraAx (Or.inr (.quineEq t t' ht ht'))))
    exact ⟨by simpa only [add_zero, ← Multiset.singleton_add, add_comm] using hcut⟩
  | quineEqL hnf _ b t t' ht ht' _ _ ih₁ ih₂ =>
    rename_i Γ Δ _ _
    cases hnf
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩
    let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
    have hbody : TFODeriv T ⟨quineEqFormula memPred hmem t t' ::ₘ Γ, Δ⟩ := by
      refine .allL rfl z (.param b) (locallyClosedTerm_param b) (fun h ↦ by cases h) ?_
      rw [instBVarFormula_quine_fresh memPred hmem (z := z) (a := b) (t₁ := t) (t₂ := t')
        (freshParam_not_mem _)]
      exact .iffL d₁' d₂'
    have hcut := TFODeriv.cut (spec := T) rfl
      (iffElimLeft (spec := T) rfl (.extraAx (Or.inr (.quineEq t t' ht ht')))) hbody
    exact ⟨by simpa using hcut⟩
  | nfAbsL hnf _ x t ht hstrat _ ih =>
    cases hnf
    rcases ih hd with ⟨d'⟩
    rcases gc_nfQuineClosed_proves_absInst x t _ ht hstrat with ⟨dabs⟩
    exact ⟨by simpa [memAtom_def] using
      TFODeriv.cut (spec := T) rfl (iffElimLeft (spec := T) rfl dabs) d'⟩
  | nfAbsR hnf _ x t ht hstrat _ ih =>
    cases hnf
    rcases ih hd with ⟨d'⟩
    rcases gc_nfQuineClosed_proves_absInst x t _ ht hstrat with ⟨dabs⟩
    have hcut := TFODeriv.cut (spec := T) rfl d' (iffElimRight (spec := T) rfl dabs)
    rw [add_zero, add_comm _ {memAtom memPred hmem t (.tfo x _)},
      Multiset.singleton_add, memAtom_def] at hcut
    exact ⟨hcut⟩
  | threeLL hnf _ t t' ht ht' _ _ _ _ ih₁ ih₂ ih₃ =>
    rename_i hpair_mem h3_unused Γ Δ d₁ d₂ d₃
    cases hnf
    rcases hd with ⟨⟨t'', ht'', hpair⟩, hd₁, hd₂, hd₃⟩
    rcases ih₁ hd₁ with ⟨d₁'⟩; rcases ih₂ hd₂ with ⟨d₂'⟩; rcases ih₃ hd₃ with ⟨d₃'⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases gc_nfQuineClosed_proves_extAxPrimeLeft t t' t'' ht ht' ht'' with ⟨himpl0⟩
      have himpl : TFODeriv T
          ⟨{.eq t t', memAtom memPred hmem t'' t}, {memAtom memPred hmem t'' t'}⟩ := by
        simpa using TFODeriv.cut (spec := T) rfl
          himpl0 (.impL (.ax _ _ _) (.impL
            (by rw [← Multiset.cons_zero, Multiset.cons_swap]; exact .ax _ _ _) (.ax _ _ 0)))
      have c1' : TFODeriv T
          ⟨memAtom memPred hmem t'' t ::ₘ Γ, memAtom memPred hmem t'' t' ::ₘ Δ⟩ := by
        simpa only [add_comm Γ _, add_comm Δ _, Multiset.singleton_add] using
          TFODeriv.cut rfl d₁' himpl
      have h12 : TFODeriv T ⟨Γ + Γ, memAtom memPred hmem t'' t' ::ₘ (Δ + Δ)⟩ := by
        simpa only [Multiset.add_cons] using TFODeriv.cut rfl d₂' c1'
      exact contract_triple_suc Δ (contract_triple_ant Γ
        ⟨by simpa [add_assoc] using TFODeriv.cut rfl h12 d₃'⟩)
    · rcases gc_nfQuineClosed_proves_extAxPrimeRight t t' t'' ht ht' ht'' with ⟨himpl0⟩
      have himpl : TFODeriv T
          ⟨{.eq t t', memAtom memPred hmem t t''}, {memAtom memPred hmem t' t''}⟩ := by
        simpa using TFODeriv.cut (spec := T) rfl
          himpl0 (.impL (.ax _ _ _) (.impL
            (by rw [← Multiset.cons_zero, Multiset.cons_swap]; exact .ax _ _ _) (.ax _ _ 0)))
      have c1' : TFODeriv T
          ⟨memAtom memPred hmem t t'' ::ₘ Γ, memAtom memPred hmem t' t'' ::ₘ Δ⟩ := by
        simpa only [add_comm Γ _, add_comm Δ _, Multiset.singleton_add] using
          TFODeriv.cut rfl d₁' himpl
      have h12 : TFODeriv T ⟨Γ + Γ, memAtom memPred hmem t' t'' ::ₘ (Δ + Δ)⟩ := by
        simpa only [Multiset.add_cons] using TFODeriv.cut rfl d₂' c1'
      exact contract_triple_suc Δ (contract_triple_ant Γ
        ⟨by simpa [add_assoc] using TFODeriv.cut rfl h12 d₃'⟩)
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h
  | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | nfTennantR _ h | nfTennantL1 _ h
  | nfTennantL2 _ h | twoLLPrime _ h | threeLLPrime h | twoLLDoublePrime _ h | trRule h
  | eRule h | threeLLPrimeRestricted h => cases h

mutual
  /-- Predicate holding when `x` does not occur free inside any `.tfo` subterm of `s`. -/
  @[expose]
  def NotFreeInTfoTerm (x : ℕ) : TFOTerm P ar → Prop
    | .bvar _ => True
    | .param _ => True
    | .tfo y φ => x ∉ freeBVarsTerm (.tfo y φ)

  /-- Predicate holding when `x` does not occur free inside any `.tfo` subterm of `φ`. -/
  @[expose]
  def NotFreeInTfo (x : ℕ) : TFOFormula P ar → Prop
    | .pred _ args => ∀ i, NotFreeInTfoTerm x (args i)
    | .eq t₁ t₂ => NotFreeInTfoTerm x t₁ ∧ NotFreeInTfoTerm x t₂
    | .neg φ => NotFreeInTfo x φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => NotFreeInTfo x φ ∧ NotFreeInTfo x ψ
    | .all y φ | .ex y φ => y = x ∨ NotFreeInTfo x φ
end

private theorem notFreeInTfoTerm_iff {x : ℕ} {s : TFOTerm P ar} :
    NotFreeInTfoTerm x s ↔ s = .bvar x ∨ x ∉ freeBVarsTerm s := by
  cases s with
  | bvar z =>
    by_cases h : z = x
    · subst h; simp [NotFreeInTfoTerm]
    · simp [NotFreeInTfoTerm, freeBVarsTerm, Ne.symm h]
  | param _ => simp [NotFreeInTfoTerm, freeBVarsTerm]
  | tfo y φ => simp [NotFreeInTfoTerm]

private theorem notFreeInTfoTerm_instBVar_param {x y a : ℕ} (s : TFOTerm P ar)
    (hs : NotFreeInTfoTerm x s) :
    NotFreeInTfoTerm x (instBVarTerm y (.param a) s) := by
  rw [notFreeInTfoTerm_iff] at hs ⊢
  rcases hs with rfl | hnx
  · by_cases hy : y = x
    · subst hy; right; simp [instBVarTerm, freeBVarsTerm]
    · left; simp [instBVarTerm, Ne.symm hy]
  · right
    intro hmem
    have hsub := freeBVarsTerm_instBVarTerm_subset y (.param a) s hmem
    simp only [freeBVarsTerm, Finset.union_empty, Finset.mem_erase] at hsub
    exact hnx hsub.2

private theorem notFreeInTfo_instBVar_param {x y a : ℕ} (φ : TFOFormula P ar)
    (hφ : NotFreeInTfo x φ) :
    NotFreeInTfo x (instBVarFormula y (.param a) φ) := by
  cases φ with
  | pred _ args =>
    intro i; exact notFreeInTfoTerm_instBVar_param (args i) (hφ i)
  | eq s₁ s₂ =>
    exact ⟨notFreeInTfoTerm_instBVar_param s₁ hφ.1, notFreeInTfoTerm_instBVar_param s₂ hφ.2⟩
  | neg ψ => exact notFreeInTfo_instBVar_param ψ hφ
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
    exact ⟨notFreeInTfo_instBVar_param ψ₁ hφ.1, notFreeInTfo_instBVar_param ψ₂ hφ.2⟩
  | all w ψ | ex w ψ =>
    simp only [instBVarFormula]
    split_ifs with hw
    · exact hφ
    · rcases hφ with rfl | hψ
      · exact Or.inl rfl
      · exact Or.inr (notFreeInTfo_instBVar_param ψ hψ)

private theorem gsnf_eq_left_subst {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ s : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (hs : LocallyClosedTerm s) :
    Proves (GSNF memPred hmem) ⟨{.eq t₁ t₂, .eq t₁ s}, {.eq t₂ s}⟩ := by
  have dsym1 : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩ :=
    derivOfWithoutCut (gsnfSymmEqCutFree t₁ t₂ ht₁ ht₂)
  have dsym2 : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ s}, {.eq s t₁}⟩ :=
    derivOfWithoutCut (gsnfSymmEqCutFree t₁ s ht₁ hs)
  have dtr : TFODeriv (GSNF memPred hmem) ⟨{.eq t₂ t₁, .eq s t₁}, {.eq t₂ s}⟩ :=
    derivOfWithoutCut (gsnfTransEqRevCutFree t₂ t₁ s ht₂ ht₁ hs)
  have c1 : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ t₂, .eq s t₁}, {.eq t₂ s}⟩ := by
    simpa using TFODeriv.cut rfl dsym1 dtr
  have c2 : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ s, .eq t₁ t₂}, {.eq t₂ s}⟩ := by
    simpa only [Multiset.singleton_add, zero_add, Multiset.insert_eq_cons] using
      TFODeriv.cut rfl dsym2 (TFODeriv.castAnt (Multiset.pair_comm _ _) c1)
  exact ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) c2⟩

private theorem gsnf_eq_right_subst {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ s : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (hs : LocallyClosedTerm s) :
    Proves (GSNF memPred hmem) ⟨{.eq t₁ t₂, .eq s t₁}, {.eq s t₂}⟩ := by
  have dsym : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩ :=
    derivOfWithoutCut (gsnfSymmEqCutFree t₁ t₂ ht₁ ht₂)
  have dtr : TFODeriv (GSNF memPred hmem) ⟨{.eq s t₁, .eq t₂ t₁}, {.eq s t₂}⟩ :=
    derivOfWithoutCut (gsnfTransEqRevCutFree s t₁ t₂ hs ht₁ ht₂)
  have c1 : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ t₂, .eq s t₁}, {.eq s t₂}⟩ := by
    simpa using TFODeriv.cut rfl dsym (TFODeriv.castAnt (Multiset.pair_comm _ _) dtr)
  exact ⟨c1⟩

mutual
  private theorem erase_subset_freeBVarsTerm_instBVarTerm (x : ℕ) (t s : TFOTerm P ar) :
      (freeBVarsTerm s).erase x ⊆ freeBVarsTerm (instBVarTerm x t s) := by
    cases s with
    | bvar z =>
      intro w hw
      simp only [freeBVarsTerm, Finset.mem_erase, Finset.mem_singleton] at hw
      rcases hw with ⟨hwx, rfl⟩
      simp [instBVarTerm, hwx, freeBVarsTerm]
    | param _ => simp [freeBVarsTerm]
    | tfo y ψ =>
      intro w hw
      simp only [freeBVarsTerm, Finset.mem_erase] at hw
      by_cases hyx : y = x
      · simp [instBVarTerm, hyx, freeBVarsTerm, hw.1, hw.2]
      · simp only [instBVarTerm, hyx, ↓reduceIte, freeBVarsTerm, Finset.mem_erase]
        exact ⟨hw.2.1, erase_subset_freeBVarsFormula_instBVarFormula x t ψ
          (Finset.mem_erase.mpr ⟨hw.1, hw.2.2⟩)⟩

  private theorem erase_subset_freeBVarsFormula_instBVarFormula (x : ℕ) (t : TFOTerm P ar)
      (φ : TFOFormula P ar) :
      (freeBVarsFormula φ).erase x ⊆ freeBVarsFormula (instBVarFormula x t φ) := by
    cases φ with
    | pred _ args =>
      intro w hw
      simp only [Finset.mem_erase, freeBVarsFormula, mem_finUnion_iff] at hw
      rw [instBVarFormula, freeBVarsFormula, mem_finUnion_iff]
      rcases hw with ⟨hwx, i, hi⟩
      exact ⟨i, erase_subset_freeBVarsTerm_instBVarTerm x t (args i)
        (Finset.mem_erase.mpr ⟨hwx, hi⟩)⟩
    | eq s₁ s₂ =>
      intro w hw
      simp only [Finset.mem_erase, freeBVarsFormula, Finset.mem_union] at hw
      rw [instBVarFormula, freeBVarsFormula, Finset.mem_union]
      rcases hw with ⟨hwx, h1 | h2⟩
      · exact Or.inl (erase_subset_freeBVarsTerm_instBVarTerm x t s₁
          (Finset.mem_erase.mpr ⟨hwx, h1⟩))
      · exact Or.inr (erase_subset_freeBVarsTerm_instBVarTerm x t s₂
          (Finset.mem_erase.mpr ⟨hwx, h2⟩))
    | neg ψ =>
      exact erase_subset_freeBVarsFormula_instBVarFormula x t ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      intro w hw
      simp only [Finset.mem_erase, freeBVarsFormula, Finset.mem_union] at hw
      rw [instBVarFormula, freeBVarsFormula, Finset.mem_union]
      rcases hw with ⟨hwx, h1 | h2⟩
      · exact Or.inl (erase_subset_freeBVarsFormula_instBVarFormula x t ψ₁
          (Finset.mem_erase.mpr ⟨hwx, h1⟩))
      · exact Or.inr (erase_subset_freeBVarsFormula_instBVarFormula x t ψ₂
          (Finset.mem_erase.mpr ⟨hwx, h2⟩))
    | all y ψ | ex y ψ =>
      intro w hw
      simp only [freeBVarsFormula, Finset.mem_erase] at hw
      by_cases hyx : y = x
      · simp [instBVarFormula, hyx, freeBVarsFormula, hw.1, hw.2]
      · simp only [instBVarFormula, hyx, ↓reduceIte, freeBVarsFormula, Finset.mem_erase]
        exact ⟨hw.2.1, erase_subset_freeBVarsFormula_instBVarFormula x t ψ
          (Finset.mem_erase.mpr ⟨hw.1, hw.2.2⟩)⟩
end

private theorem locallyClosedFormula_instBVar_swap {x : ℕ} {t₁ t₂ : TFOTerm P ar}
    (ht₂ : LocallyClosedTerm t₂) {φ : TFOFormula P ar}
    (h : LocallyClosedFormula (instBVarFormula x t₁ φ)) :
    LocallyClosedFormula (instBVarFormula x t₂ φ) := by
  rw [locallyClosedFormula_def] at h ⊢
  refine Finset.subset_empty.mp fun w hw ↦ ?_
  have h1 := freeBVarsFormula_instBVarFormula_subset x t₂ φ hw
  rw [ht₂, Finset.union_empty] at h1
  have h2 := erase_subset_freeBVarsFormula_instBVarFormula x t₁ φ h1
  rwa [h] at h2

private theorem gsnf_leibniz_swap {memPred : P} {hmem : ar memPred = 2}
    {t₁ t₂ : TFOTerm P ar} (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    {φ₁ φ₂ : TFOFormula P ar}
    (h : Proves (GSNF memPred hmem) ⟨{.eq t₂ t₁, φ₂}, {φ₁}⟩) :
    Proves (GSNF memPred hmem) ⟨{.eq t₁ t₂, φ₂}, {φ₁}⟩ := by
  rcases h with ⟨d⟩
  have dsym : TFODeriv (GSNF memPred hmem) ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩ :=
    derivOfWithoutCut (gsnfSymmEqCutFree t₁ t₂ ht₁ ht₂)
  exact ⟨by simpa only [Multiset.singleton_add, zero_add, Multiset.insert_eq_cons] using
    TFODeriv.cut rfl dsym d⟩

private theorem gsnf_leibniz_notFreeInTfo_aux [Subsingleton P]
    {memPred : P} {hmem : ar memPred = 2} :
    ∀ (n : ℕ) (x : ℕ) (t₁ t₂ : TFOTerm P ar),
      LocallyClosedTerm t₁ → LocallyClosedTerm t₂ →
      ∀ (φ : TFOFormula P ar), degreeFormula φ ≤ n →
        LocallyClosedFormula (instBVarFormula x t₁ φ) →
        NotFreeInTfo x φ →
        Proves (GSNF memPred hmem)
          ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ := by
  intro n
  induction n with
  | zero =>
    intro x t₁ t₂ ht₁ ht₂ φ hdeg hlc hnf
    cases φ with
    | pred p args =>
      obtain rfl : p = memPred := Subsingleton.elim p memPred
      have h0 : args (Fin.cast hmem.symm 0) = .bvar x ∨
          x ∉ freeBVarsTerm (args (Fin.cast hmem.symm 0)) :=
        notFreeInTfoTerm_iff.mp (hnf (Fin.cast hmem.symm 0))
      have h1 : args (Fin.cast hmem.symm 1) = .bvar x ∨
          x ∉ freeBVarsTerm (args (Fin.cast hmem.symm 1)) :=
        notFreeInTfoTerm_iff.mp (hnf (Fin.cast hmem.symm 1))
      have hargs : ∀ (t : TFOTerm P ar),
          TFOFormula.pred p (fun i ↦ instBVarTerm x t (args i)) =
            memAtom p hmem
              (instBVarTerm x t (args (Fin.cast hmem.symm 0)))
              (instBVarTerm x t (args (Fin.cast hmem.symm 1))) := by
        intro t
        simp only [memAtom_def, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i
        by_cases hi0 : i.val = 0
        · have hi : i = Fin.cast hmem.symm 0 := Fin.ext (by simp [hi0])
          subst hi; simp
        · have hi1 : i.val = 1 := by have := i.isLt; omega
          have hi : i = Fin.cast hmem.symm 1 := Fin.ext (by simp [hi1])
          subst hi; simp
      simp only [instBVarFormula, hargs]
      rcases h0 with heq0 | hne0 <;> rcases h1 with heq1 | hne1
      · rw [heq0, heq1]
        simp only [instBVarTerm, ↓reduceIte]
        have d1 : TFODeriv (GSNF p hmem)
            ⟨{.eq t₁ t₂, memAtom p hmem t₁ t₁}, {memAtom p hmem t₂ t₁}⟩ :=
          derivOfWithoutCut (gsnfExtAxPrimeRightCutFree t₁ t₂ t₁ ht₁ ht₂)
        have d2 : TFODeriv (GSNF p hmem)
            ⟨{.eq t₁ t₂, memAtom p hmem t₂ t₁}, {memAtom p hmem t₂ t₂}⟩ :=
          derivOfWithoutCut (gsnfExtAxPrimeLeftCutFree t₁ t₂ t₂ ht₁ ht₂)
        have dc : TFODeriv (GSNF p hmem)
            ⟨.eq t₁ t₂ ::ₘ {.eq t₁ t₂, memAtom p hmem t₁ t₁},
              {memAtom p hmem t₂ t₂}⟩ := by
          simpa only [zero_add] using TFODeriv.castAnt
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (TFODeriv.cut rfl d1 (TFODeriv.castAnt (Multiset.pair_comm _ _) d2))
        exact ⟨.contrL (.eq t₁ t₂) dc⟩
      · rw [heq0]
        simp only [instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hne1]
        exact ⟨derivOfWithoutCut (gsnfExtAxPrimeRightCutFree t₁ t₂ _ ht₁ ht₂)⟩
      · rw [heq1]
        simp only [instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hne0]
        exact ⟨derivOfWithoutCut (gsnfExtAxPrimeLeftCutFree t₁ t₂ _ ht₁ ht₂)⟩
      · simp only [instBVarTerm_not_mem hne0, instBVarTerm_not_mem hne1]
        exact ⟨.weakL (.eq t₁ t₂) (.ax _ 0 0)⟩
    | eq s₁ s₂ =>
      have h0 : s₁ = .bvar x ∨ x ∉ freeBVarsTerm s₁ := notFreeInTfoTerm_iff.mp hnf.1
      have h1 : s₂ = .bvar x ∨ x ∉ freeBVarsTerm s₂ := notFreeInTfoTerm_iff.mp hnf.2
      simp only [locallyClosedFormula_def, instBVarFormula, freeBVarsFormula,
        Finset.union_eq_empty] at hlc
      simp only [instBVarFormula]
      rcases h0 with rfl | hne0 <;> rcases h1 with rfl | hne1
      · simp only [instBVarTerm, ↓reduceIte]
        exact ⟨.weakL (.eq t₁ t₂) (.weakL (.eq t₁ t₁)
          (derivOfWithoutCut (gsnfReflEqCutFree t₂ ht₂ 0 0)))⟩
      · simp only [instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hne1]
        have hs₂ : LocallyClosedTerm s₂ := by
          rw [locallyClosedTerm_def]
          simpa [instBVarTerm_not_mem hne1] using hlc.2
        exact gsnf_eq_left_subst ht₁ ht₂ hs₂
      · simp only [instBVarTerm, ↓reduceIte, instBVarTerm_not_mem hne0]
        have hs₁ : LocallyClosedTerm s₁ := by
          rw [locallyClosedTerm_def]
          simpa [instBVarTerm_not_mem hne0] using hlc.1
        exact gsnf_eq_right_subst ht₁ ht₂ hs₁
      · simp only [instBVarTerm_not_mem hne0, instBVarTerm_not_mem hne1]
        exact ⟨.weakL (.eq t₁ t₂) (.ax _ 0 0)⟩
    | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ =>
      simp at hdeg
  | succ m ih =>
    intro x t₁ t₂ ht₁ ht₂ φ hdeg hlc hnf
    have hlc_inst : ∀ (ψ : TFOFormula P ar),
        freeBVarsFormula (instBVarFormula x t₁ ψ) ⊆
          freeBVarsFormula (instBVarFormula x t₁ φ) →
        LocallyClosedFormula (instBVarFormula x t₁ ψ) := by
      intro ψ hsub
      rw [locallyClosedFormula_def] at hlc ⊢
      exact Finset.subset_empty.mp (hlc ▸ hsub)
    cases φ with
    | pred _ _ | eq _ _ => exact ih x t₁ t₂ ht₁ ht₂ _ (by simp) hlc hnf
    | neg ψ =>
      have hdegψ : degreeFormula ψ ≤ m := by simp at hdeg; omega
      have hlcψ : LocallyClosedFormula (instBVarFormula x t₁ ψ) :=
        hlc_inst ψ (by simp [instBVarFormula, freeBVarsFormula])
      rcases gsnf_leibniz_swap ht₁ ht₂ (ih x t₂ t₁ ht₂ ht₁ ψ hdegψ
        (locallyClosedFormula_instBVar_swap ht₂ hlcψ) hnf) with ⟨drev⟩
      simp only [instBVarFormula]
      exact ⟨.negR (TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.negL drev))⟩
    | and ψ₁ ψ₂ =>
      have hd1 : degreeFormula ψ₁ ≤ m := by simp at hdeg; omega
      have hd2 : degreeFormula ψ₂ ≤ m := by simp at hdeg; omega
      have hlc1 : LocallyClosedFormula (instBVarFormula x t₁ ψ₁) :=
        hlc_inst ψ₁ (by simp [instBVarFormula, freeBVarsFormula])
      have hlc2 : LocallyClosedFormula (instBVarFormula x t₁ ψ₂) :=
        hlc_inst ψ₂ (by simp [instBVarFormula, freeBVarsFormula])
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₁ hd1 hlc1 hnf.1 with ⟨d1⟩
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₂ hd2 hlc2 hnf.2 with ⟨d2⟩
      simp only [instBVarFormula]
      refine ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) (.andR (.andL ?_) (.andL ?_))⟩
      · exact TFODeriv.castAnt
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (.weakL (instBVarFormula x t₁ ψ₂) d1)
      · exact TFODeriv.castAnt
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (.weakL (instBVarFormula x t₁ ψ₁) d2)
    | or ψ₁ ψ₂ =>
      have hd1 : degreeFormula ψ₁ ≤ m := by simp at hdeg; omega
      have hd2 : degreeFormula ψ₂ ≤ m := by simp at hdeg; omega
      have hlc1 : LocallyClosedFormula (instBVarFormula x t₁ ψ₁) :=
        hlc_inst ψ₁ (by simp [instBVarFormula, freeBVarsFormula])
      have hlc2 : LocallyClosedFormula (instBVarFormula x t₁ ψ₂) :=
        hlc_inst ψ₂ (by simp [instBVarFormula, freeBVarsFormula])
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₁ hd1 hlc1 hnf.1 with ⟨d1⟩
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₂ hd2 hlc2 hnf.2 with ⟨d2⟩
      simp only [instBVarFormula]
      refine ⟨.orR (TFODeriv.castAnt (Multiset.pair_comm _ _) (.orL ?_ ?_))⟩
      · exact TFODeriv.castAnt (Multiset.pair_comm _ _)
          (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d1))
      · exact TFODeriv.castAnt (Multiset.pair_comm _ _) (.weakR _ d2)
    | imp ψ₁ ψ₂ =>
      have hd1 : degreeFormula ψ₁ ≤ m := by simp at hdeg; omega
      have hd2 : degreeFormula ψ₂ ≤ m := by simp at hdeg; omega
      have hlc1 : LocallyClosedFormula (instBVarFormula x t₁ ψ₁) :=
        hlc_inst ψ₁ (by simp [instBVarFormula, freeBVarsFormula])
      have hlc2 : LocallyClosedFormula (instBVarFormula x t₁ ψ₂) :=
        hlc_inst ψ₂ (by simp [instBVarFormula, freeBVarsFormula])
      rcases gsnf_leibniz_swap ht₁ ht₂ (ih x t₂ t₁ ht₂ ht₁ ψ₁ hd1
        (locallyClosedFormula_instBVar_swap ht₂ hlc1) hnf.1) with ⟨d1⟩
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₂ hd2 hlc2 hnf.2 with ⟨d2⟩
      simp only [instBVarFormula]
      refine ⟨.impR (TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.impL (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ d1))
          (TFODeriv.castAnt
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (.weakL (instBVarFormula x t₂ ψ₁) d2))))⟩
    | iff ψ₁ ψ₂ =>
      have hd1 : degreeFormula ψ₁ ≤ m := by simp at hdeg; omega
      have hd2 : degreeFormula ψ₂ ≤ m := by simp at hdeg; omega
      have hlc1 : LocallyClosedFormula (instBVarFormula x t₁ ψ₁) :=
        hlc_inst ψ₁ (by simp [instBVarFormula, freeBVarsFormula])
      have hlc2 : LocallyClosedFormula (instBVarFormula x t₁ ψ₂) :=
        hlc_inst ψ₂ (by simp [instBVarFormula, freeBVarsFormula])
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₁ hd1 hlc1 hnf.1 with ⟨d1_fwd⟩
      rcases gsnf_leibniz_swap ht₁ ht₂ (ih x t₂ t₁ ht₂ ht₁ ψ₁ hd1
        (locallyClosedFormula_instBVar_swap ht₂ hlc1) hnf.1) with ⟨d1_rev⟩
      rcases ih x t₁ t₂ ht₁ ht₂ ψ₂ hd2 hlc2 hnf.2 with ⟨d2_fwd⟩
      rcases gsnf_leibniz_swap ht₁ ht₂ (ih x t₂ t₁ ht₂ ht₁ ψ₂ hd2
        (locallyClosedFormula_instBVar_swap ht₂ hlc2) hnf.2) with ⟨d2_rev⟩
      simp only [instBVarFormula]
      refine ⟨.iffR (TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.iffL (TFODeriv.castSuc
          (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.weakR (instBVarFormula x t₁ ψ₂) (.weakR (instBVarFormula x t₂ ψ₂) d1_rev)))
          (TFODeriv.castAnt
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (.weakL (instBVarFormula x t₁ ψ₁) (.weakL (instBVarFormula x t₂ ψ₁) d2_fwd)))))
        (TFODeriv.castAnt
        (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.iffL (TFODeriv.castSuc
          (by simp only [← Multiset.singleton_add]; ac_rfl)
          (.weakR (instBVarFormula x t₁ ψ₁) (.weakR (instBVarFormula x t₂ ψ₁) d2_rev)))
          (TFODeriv.castAnt
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (.weakL (instBVarFormula x t₁ ψ₂) (.weakL (instBVarFormula x t₂ ψ₂) d1_fwd)))))⟩
    | all y ψ =>
      by_cases hyx : y = x
      · subst hyx; simp only [instBVarFormula, ↓reduceIte]
        exact ⟨.weakL (.eq t₁ t₂) (.ax _ 0 0)⟩
      · have hnfψ : NotFreeInTfo x ψ := hnf.resolve_left hyx
        have hdegψ : degreeFormula ψ ≤ m := by simp at hdeg; omega
        let a := freshParam (paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ)
        have ha : a ∉ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ := freshParam_not_mem _
        have ha_inst : a ∉ paramsMultiset ({.eq t₁ t₂, .all y (instBVarFormula x t₁ ψ)} :
            Multiset (TFOFormula P ar)) ∪ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₂ ψ) := by
          simp only [Finset.mem_union, not_or] at ha
          simp only [Multiset.insert_eq_cons, paramsMultiset_cons, paramsMultiset_singleton,
            paramsMultiset_zero, paramsFormula, Finset.mem_union, not_or]
          refine ⟨⟨⟨⟨ha.1.1, ha.1.2⟩, ?_⟩, Finset.notMem_empty _⟩, ?_⟩
          · intro hm
            have := paramsFormula_instBVarFormula_subset x t₁ ψ hm
            rw [Finset.mem_union] at this; exact this.elim ha.2 ha.1.1
          · intro hm
            have := paramsFormula_instBVarFormula_subset x t₂ ψ hm
            rw [Finset.mem_union] at this; exact this.elim ha.2 ha.1.2
        have hlc_instψ : LocallyClosedFormula
            (instBVarFormula x t₁ (instBVarFormula y (.param a) ψ)) := by
          rw [instBVarFormula_comm (Ne.symm hyx) ht₁ (locallyClosedTerm_param a)]
          rw [locallyClosedFormula_def, freeBVarsFormula_instBVar_param]
          rw [locallyClosedFormula_def] at hlc
          simp only [instBVarFormula, hyx, ↓reduceIte, freeBVarsFormula] at hlc
          exact hlc
        rcases ih x t₁ t₂ ht₁ ht₂ (instBVarFormula y (.param a) ψ)
          (by simpa [degreeFormula_instBVar_param] using hdegψ)
          hlc_instψ (notFreeInTfo_instBVar_param ψ hnfψ) with ⟨dψ⟩
        rw [instBVarFormula_comm (Ne.symm hyx) ht₁ (locallyClosedTerm_param a),
          instBVarFormula_comm (Ne.symm hyx) ht₂ (locallyClosedTerm_param a)] at dψ
        simp only [instBVarFormula, hyx, ↓reduceIte]
        refine ⟨.allR rfl y a ha_inst (TFODeriv.castAnt (Multiset.pair_comm _ _)
          (.allL rfl y (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial)
            (TFODeriv.castAnt (Multiset.pair_comm _ _) dψ)))⟩
    | ex y ψ =>
      by_cases hyx : y = x
      · subst hyx; simp only [instBVarFormula, ↓reduceIte]
        exact ⟨.weakL (.eq t₁ t₂) (.ax _ 0 0)⟩
      · have hnfψ : NotFreeInTfo x ψ := hnf.resolve_left hyx
        have hdegψ : degreeFormula ψ ≤ m := by simp at hdeg; omega
        let a := freshParam (paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ)
        have ha : a ∉ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ := freshParam_not_mem _
        have ha_inst : a ∉ paramsMultiset ({.eq t₁ t₂} : Multiset (TFOFormula P ar)) ∪
            paramsMultiset ({.ex y (instBVarFormula x t₂ ψ)} : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₁ ψ) := by
          simp only [Finset.mem_union, not_or] at ha
          simp only [paramsMultiset_singleton, paramsFormula, Finset.mem_union, not_or]
          refine ⟨⟨⟨ha.1.1, ha.1.2⟩, ?_⟩, ?_⟩
          · intro hm
            have := paramsFormula_instBVarFormula_subset x t₂ ψ hm
            rw [Finset.mem_union] at this; exact this.elim ha.2 ha.1.2
          · intro hm
            have := paramsFormula_instBVarFormula_subset x t₁ ψ hm
            rw [Finset.mem_union] at this; exact this.elim ha.2 ha.1.1
        have hlc_instψ : LocallyClosedFormula
            (instBVarFormula x t₁ (instBVarFormula y (.param a) ψ)) := by
          rw [instBVarFormula_comm (Ne.symm hyx) ht₁ (locallyClosedTerm_param a)]
          rw [locallyClosedFormula_def, freeBVarsFormula_instBVar_param]
          rw [locallyClosedFormula_def] at hlc
          simp only [instBVarFormula, hyx, ↓reduceIte, freeBVarsFormula] at hlc
          exact hlc
        rcases ih x t₁ t₂ ht₁ ht₂ (instBVarFormula y (.param a) ψ)
          (by simpa [degreeFormula_instBVar_param] using hdegψ)
          hlc_instψ (notFreeInTfo_instBVar_param ψ hnfψ) with ⟨dψ⟩
        rw [instBVarFormula_comm (Ne.symm hyx) ht₁ (locallyClosedTerm_param a),
          instBVarFormula_comm (Ne.symm hyx) ht₂ (locallyClosedTerm_param a)] at dψ
        simp only [instBVarFormula, hyx, ↓reduceIte]
        refine ⟨TFODeriv.castAnt (Multiset.pair_comm _ _)
          (.exL rfl y a ha_inst (TFODeriv.castAnt (Multiset.pair_comm _ _)
            (.exR rfl y (.param a) (locallyClosedTerm_param a) (fun _ ↦ trivial) dψ)))⟩

/-- Leibniz's Law in `GSNF` over `[Subsingleton P]` for any formula `φ` in which `x` does not
occur free inside a `.tfo` subterm. -/
theorem gsnf_leibniz_notFreeInTfo [Subsingleton P] {memPred : P} {hmem : ar memPred = 2}
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (φ : TFOFormula P ar) (hlc : LocallyClosedFormula (instBVarFormula x t₁ φ))
    (hnf : NotFreeInTfo x φ) :
    Proves (GSNF memPred hmem) ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
  gsnf_leibniz_notFreeInTfo_aux (degreeFormula φ) x t₁ t₂ ht₁ ht₂ φ le_rfl hlc hnf

/-- Side condition on `GC + nfQuineClosedAxioms` derivations requiring non-parameter `(∀⇒)` and
`(⇒∃)` quantifier witnesses to instantiate formulas where the quantified variable is not free
inside `.tfo` subterms (`NotFreeInTfo`) and the resulting instance is locally closed. -/
@[expose]
def ValidGCForGSNF {spec : CalcSpec P ar} : {s : Sequent P ar} → TFODeriv spec s → Prop
  | _, .cut _ d₁ d₂ | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂
  | _, .iffL d₁ d₂ | _, .iffR d₁ d₂ => ValidGCForGSNF d₁ ∧ ValidGCForGSNF d₂
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allR _ _ _ _ d | _, .exL _ _ _ _ d => ValidGCForGSNF d
  | _, .allL _ x t _ _ (φ := φ) d | _, .exR _ x t _ _ (φ := φ) d =>
      (IsParamTerm t ∨ (NotFreeInTfo x φ ∧ LocallyClosedFormula (instBVarFormula x t φ))) ∧
        ValidGCForGSNF d
  | _, .ax _ _ _ | _, .extraAx _ => True
  | _, _ => False

/-- Every `ValidGCForGSNF` derivation in full-quantifier `GC + {=^Q, ExtAx', ABS}`
(`nfQuineClosedAxioms`) over NF's single-predicate signature `[Subsingleton P]` is provable in
`GSNF`. -/
theorem gc_nfQuineClosed_valid_sub_gsnf [Subsingleton P] {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} {d : TFODeriv (GC.withAxioms {s | nfQuineClosedAxioms memPred hmem s}) s}
    (hd : ValidGCForGSNF d) :
    Proves (GSNF memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs =>
    rcases hs with h | hax
    · cases h
    · cases hax with
      | quineEq t t' ht ht' =>
        exact cutFreeToProves (gsnf_derives_nfQuineAxioms (.quineEq t t' ht ht'))
      | extAxPrime =>
        exact cutFreeToProves (gsnf_derives_nfQuineAxioms .extAxPrime)
      | absClosed y φ hstrat =>
        exact cutFreeToProves (gsnf_derives_nfQuineAxioms (.absClosed y φ hstrat))
  | cut _ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ hd.1 with ⟨d₁'⟩; rcases ih₂ hd.2 with ⟨d₂'⟩; exact ⟨.cut rfl d₁' d₂'⟩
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
  | allR _ x a hf _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.allR rfl x a hf d'⟩
  | exL _ x a hf _ ih => rcases ih hd with ⟨d'⟩; exact ⟨.exL rfl x a hf d'⟩
  | allL _ x t ht _ d ih =>
    rename_i φ Γ Δ
    rcases hd with ⟨hside, hd'⟩
    rcases ih hd' with ⟨d'⟩
    rcases hside with hp | ⟨hnf, hlc⟩
    · exact ⟨.allL rfl x t ht (fun _ ↦ hp) d'⟩
    · let a := freshParam (paramsMultiset (.all x φ ::ₘ Γ) ∪ paramsMultiset Δ ∪ paramsTerm t)
      have ha : a ∉ paramsMultiset (.all x φ ::ₘ Γ) ∪ paramsMultiset Δ ∪ paramsTerm t :=
        freshParam_not_mem _
      have hlc_a : LocallyClosedFormula (instBVarFormula x (.param a) φ) :=
        locallyClosedFormula_instBVar_swap (locallyClosedTerm_param a) hlc
      rcases gsnf_leibniz_notFreeInTfo (memPred := memPred) (hmem := hmem)
        x (.param a) t (locallyClosedTerm_param a) ht φ hlc_a hnf with ⟨dll⟩
      have dcut : TFODeriv (GSNF memPred hmem)
          ⟨.eq (.param a) t ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ, Δ⟩ := by
        simpa only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
          zero_add] using TFODeriv.cut rfl dll d'
      have dall : TFODeriv (GSNF memPred hmem) ⟨.eq (.param a) t ::ₘ .all x φ ::ₘ Γ, Δ⟩ :=
        TFODeriv.castAnt (Multiset.cons_swap _ _ _)
          (.allL rfl x (.param a) (locallyClosedTerm_param a)
            (fun _ ↦ isParamTerm_param a) (TFODeriv.castAnt (Multiset.cons_swap _ _ _) dcut))
      exact gsnf_witnessParam_admissible a 0 t ht ha ⟨dall⟩
  | exR _ x t ht _ d ih =>
    rename_i φ Γ Δ
    rcases hd with ⟨hside, hd'⟩
    rcases ih hd' with ⟨d'⟩
    rcases hside with hp | ⟨hnf, hlc⟩
    · exact ⟨.exR rfl x t ht (fun _ ↦ hp) d'⟩
    · let a := freshParam (paramsMultiset Γ ∪ paramsMultiset (.ex x φ ::ₘ Δ) ∪ paramsTerm t)
      have ha : a ∉ paramsMultiset Γ ∪ paramsMultiset (.ex x φ ::ₘ Δ) ∪ paramsTerm t :=
        freshParam_not_mem _
      rcases gsnf_leibniz_notFreeInTfo (memPred := memPred) (hmem := hmem)
        x t (.param a) ht (locallyClosedTerm_param a) φ hlc hnf with ⟨dll⟩
      have dcut : TFODeriv (GSNF memPred hmem)
          ⟨.eq t (.param a) ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩ := by
        simpa only [add_comm Γ _, add_comm Δ _, Multiset.singleton_add] using
          TFODeriv.cut rfl d' (TFODeriv.castAnt (Multiset.pair_comm _ _) dll)
      have dsym : TFODeriv (GSNF memPred hmem) ⟨{.eq (.param a) t}, {.eq t (.param a)}⟩ :=
        derivOfWithoutCut (gsnfSymmEqCutFree (.param a) t (locallyClosedTerm_param a) ht)
      have dcut2 : TFODeriv (GSNF memPred hmem)
          ⟨.eq (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩ := by
        simpa using TFODeriv.cut rfl dsym dcut
      have dex : TFODeriv (GSNF memPred hmem) ⟨.eq (.param a) t ::ₘ Γ, .ex x φ ::ₘ Δ⟩ :=
        .exR rfl x (.param a) (locallyClosedTerm_param a) (fun _ ↦ isParamTerm_param a) dcut2
      exact gsnf_witnessParam_admissible a 0 t ht ha ⟨dex⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h
  | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | quineEqR _ h | quineEqL _ h
  | nfAbsL _ h | nfAbsR _ h | threeLL _ h | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h
  | twoLLPrime _ h | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h

end NFQuineSeparations

end Papers.arxiv_2412_01414
