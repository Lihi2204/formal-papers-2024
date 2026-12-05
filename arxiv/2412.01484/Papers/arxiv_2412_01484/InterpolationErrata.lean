module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.Semantics
public import Papers.arxiv_2412_01484.Substitution

/-!
# Countermodels for the $\downarrow_{\bm{x}}(\dots)[\bm{j}_2/\bm{x}]$ Interpolation Rules

Two-world countermodels refuting the four interpolation clauses using
$\downarrow_{\bm{x}}(\dots)[\bm{j}_2/\bm{x}]$ in `\label{thm::Interpolation}` (Section 5 of
Indrzejczak and Zawidzki, `arXiv:2412.01484v1`): $(\texttt{L}{\imath^t_2}')$,
$(\texttt{R}{\imath^t_2}')$, $(\texttt{L}\neg{@\imath}^t)$, and $(\texttt{R}\neg{@\imath}^t)$.

## Main declarations

- `Papers.arxiv_2412_01484.P0`, `Papers.arxiv_2412_01484.Q0`: $0$-ary predicates.
- `Papers.arxiv_2412_01484.not_valid_lIota2_claimedInterp`: refutes $(\texttt{L}{\imath^t_2}')$.
- `Papers.arxiv_2412_01484.not_valid_rIota2_claimedInterp`: refutes $(\texttt{R}{\imath^t_2}')$.
- `Papers.arxiv_2412_01484.not_valid_lNegAtIota_claimedInterp`:
  refutes $(\texttt{L}\neg{@\imath}^t)$.
- `Papers.arxiv_2412_01484.not_valid_rNegAtIota_claimedInterp`:
  refutes $(\texttt{R}\neg{@\imath}^t)$.

## Source correspondence & errata

- `main.tex` lines 862, 865, 874, 876, and 918–929.
- Replacing the fresh nominal $\bm{j}_2$ with $\bm{x}$ bound by $\downarrow_{\bm{x}}$ binds
  $\bm{x}$ to the evaluation world instead of $\mathcal{I}(\bm{j}_2)$, breaking all four
  claimed interpolant entailments even when all side conditions, premises, and the root hold.
-/

public section

namespace Papers.arxiv_2412_01484

universe u₁ u₂

/-- Nullary predicate `P₀` (`pred 0`) in `(fun _ ↦ ℕ, ℕ, ℕ)`. -/
def P0 : Form (fun _ ↦ ℕ) ℕ ℕ := .pred (n := 0) (0 : ℕ) Fin.elim0

/-- Nullary predicate `Q₀` (`pred 1`) in `(fun _ ↦ ℕ, ℕ, ℕ)`. -/
def Q0 : Form (fun _ ↦ ℕ) ℕ ℕ := .pred (n := 0) (1 : ℕ) Fin.elim0

private lemma P0_def : P0 = .pred (n := 0) (0 : ℕ) Fin.elim0 := rfl
private lemma Q0_def : Q0 = .pred (n := 0) (1 : ℕ) Fin.elim0 := rfl

private lemma substNom_or {Pred : ℕ → Type _} {Cons : Type _} {Nom : Type _} [DecidableEq Nom]
    (j : Nom) (ξ : TenseAtom Nom) (φ ψ : Form Pred Cons Nom) :
    (Form.or φ ψ).substNom j ξ = Form.or (φ.substNom j ξ) (ψ.substNom j ξ) := by
  rw [Form.or_def, Form.or_def]; simp

private lemma sat_P0_iff (M : TenseModel.{0, 0, 0, u₁, u₂} (fun _ ↦ ℕ) ℕ ℕ)
    (t : M.frame.Time) (v : Assignment M.frame) :
    Sat M t v P0 ↔ Fin.elim0 ∈ M.interpPred (0 : ℕ) t := by
  rw [P0_def, sat_pred]
  have h : (fun i : Fin 0 ↦ evalObjAtom M v (Fin.elim0 i)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [h]

private lemma not_valid_of_counterModel (φ : Form (fun _ ↦ ℕ) ℕ ℕ)
    (hcounter : ∀ (M : TenseModel.{0, 0, 0, 0, 0} (fun _ ↦ ℕ) ℕ ℕ)
      (v : Assignment M.frame) (t₀ t₁ : M.frame.Time),
      M.interpNom 0 = t₀ → M.interpNom 1 = t₁ → t₀ ≠ t₁ →
      (∀ t v', Sat M t v' P0 ↔ t = t₁) → (∀ t v', Sat M t v' Q0 ↔ t = t₁) →
      ¬ Sat M t₀ v φ) :
    ¬ Valid.{0,0,0,0,0} φ := by
  let F : TenseFrame.{0, 0} :=
    { Time := Bool, prec := ∅, Obj := PUnit, nonemptyTime := ⟨false⟩,
      nonemptyObj := ⟨PUnit.unit⟩ }
  let M : TenseModel.{0, 0, 0, 0, 0} (fun _ ↦ ℕ) ℕ ℕ :=
    { frame := F, interpNom := fun j ↦ decide (j ≠ 0), interpCons := fun _ ↦ PUnit.unit,
      interpPred := fun {_} _ t ↦ if t = true then Set.univ else ∅ }
  let v : Assignment M.frame :=
    { tvarVal := fun _ ↦ false, fvarVal := fun _ ↦ PUnit.unit, bvarVal := fun _ ↦ PUnit.unit }
  intro hval; rw [valid_iff] at hval
  refine hcounter M v false true rfl rfl (by decide) ?_ ?_ (hval M v false)
  · intro t v'; rw [P0_def, sat_pred]; cases t <;> simp [M]
  · intro t v'; rw [Q0_def, sat_pred]; cases t <;> simp [M]

/-! ### 1. Countermodel for `(L ι₂ᵗ')` (`main.tex` L862) -/

section LIota2

/-- Left context `Γ = ⊤` for `(L ι₂ᵗ')`. -/
def lIota2Gamma : Form (fun _ ↦ ℕ) ℕ ℕ := .top
/-- Right context `Δ = @₁ P₀ ∧ ¬(@₀ 1)` for `(L ι₂ᵗ')`. -/
def lIota2Delta : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .and (.atNom 1 P0) (.neg (.atNom 0 (.tenseAtom (.nom 1))))
/-- Body `φ = P₀` of `ι y P₀` for `(L ι₂ᵗ')`. -/
def lIota2Phi : Form (fun _ ↦ ℕ) ℕ ℕ := P0
/-- First premise interpolant `χ₁ = ¬(@₁ P₀)` for `(L ι₂ᵗ')`. -/
def lIota2Chi1 : Form (fun _ ↦ ℕ) ℕ ℕ := .neg (.atNom 1 P0)
/-- Second premise interpolant `χ₂ = @₀ 1` for `(L ι₂ᵗ')`. -/
def lIota2Chi2 : Form (fun _ ↦ ℕ) ℕ ℕ := .atNom 0 (.tenseAtom (.nom 1))
/-- Claimed conclusion interpolant `↓₀ ((χ₁ ∨ χ₂)[1/tvar 0])` of `(L ι₂ᵗ')`. -/
def lIota2ClaimedInterp : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .down 0 ((Form.or lIota2Chi1 lIota2Chi2).substNom 1 (.tvar 0))

private lemma lIota2Gamma_def : lIota2Gamma = .top := rfl
private lemma lIota2Delta_def :
    lIota2Delta = .and (.atNom 1 P0) (.neg (.atNom 0 (.tenseAtom (.nom 1)))) := rfl
private lemma lIota2Phi_def : lIota2Phi = P0 := rfl
private lemma lIota2Chi1_def : lIota2Chi1 = .neg (.atNom 1 P0) := rfl
private lemma lIota2Chi2_def : lIota2Chi2 = .atNom 0 (.tenseAtom (.nom 1)) := rfl
private lemma lIota2ClaimedInterp_def :
    lIota2ClaimedInterp = .down 0 ((Form.or lIota2Chi1 lIota2Chi2).substNom 1 (.tvar 0)) := rfl

/-- `lIota2Gamma` is a sentence. -/
theorem lIota2_gamma_isSentence : lIota2Gamma.IsSentence := by
  rw [lIota2Gamma_def, Form.isSentence_iff]; simp
/-- `lIota2Delta` is a sentence. -/
theorem lIota2_delta_isSentence : lIota2Delta.IsSentence := by
  rw [lIota2Delta_def, P0_def, Form.isSentence_iff]; simp
/-- `lIota2Chi1` is a sentence. -/
theorem lIota2_chi1_isSentence : lIota2Chi1.IsSentence := by
  rw [lIota2Chi1_def, P0_def, Form.isSentence_iff]; simp
/-- `lIota2Chi2` is a sentence. -/
theorem lIota2_chi2_isSentence : lIota2Chi2.IsSentence := by
  rw [lIota2Chi2_def, Form.isSentence_iff]; simp
/-- `lIota2Phi` and `lIota2ClaimedInterp` are sentences. -/
theorem lIota2_phi_and_claimedInterp_isSentence :
    lIota2Phi.IsSentence ∧ lIota2ClaimedInterp.IsSentence := by
  rw [lIota2Phi_def, lIota2ClaimedInterp_def, substNom_or, lIota2Chi1_def, lIota2Chi2_def,
    P0_def, Form.isSentence_iff, Form.isSentence_iff]; simp

/-- Nominal freshness side condition for `(L ι₂ᵗ')`. -/
theorem lIota2_sideCondition :
    (1 : ℕ) ∉ lIota2Gamma.noms ∧ (1 : ℕ) ∉ lIota2Phi.noms ∧ (1 : ℕ) ∈ lIota2Delta.noms := by
  rw [lIota2Gamma_def, lIota2Phi_def, lIota2Delta_def, P0_def]; simp

/-- First premise validity of `(L ι₂ᵗ')`: `Γ ∧ ¬(@₁ (φ[1/1])) → χ₁`. -/
theorem lIota2_hyp1 :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lIota2Gamma (.neg (.atNom 1 (lIota2Phi.substTVar 1 (.nom 1)))))
        lIota2Chi1) := by
  rw [valid_iff]; intro M v t; rw [lIota2Gamma_def, lIota2Phi_def, lIota2Chi1_def, P0_def]
  simp only [Form.substTVar_pred, sat_imp, sat_and, sat_top, sat_neg, sat_atAtom,
    evalTenseAtom_nom]; tauto
/-- Second premise validity of `(L ι₂ᵗ')`: `χ₁ → ¬Δ`. -/
theorem lIota2_hyp2 : Valid.{0,0,0,u₁,u₂} (lIota2Chi1.imp (.neg lIota2Delta)) := by
  rw [valid_iff]; intro M v t; rw [lIota2Chi1_def, lIota2Delta_def]
  simp only [sat_imp, sat_neg, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Third premise validity of `(L ι₂ᵗ')`: `Γ ∧ @₀ 1 → χ₂`. -/
theorem lIota2_hyp3 :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lIota2Gamma (.atNom 0 (.tenseAtom (.nom 1)))) lIota2Chi2) := by
  rw [valid_iff]; intro M v t; rw [lIota2Gamma_def, lIota2Chi2_def]
  simp only [sat_imp, sat_and, sat_top, sat_atAtom, sat_tenseAtom, evalTenseAtom_nom]; tauto
/-- Fourth premise validity of `(L ι₂ᵗ')`: `χ₂ → ¬Δ`. -/
theorem lIota2_hyp4 : Valid.{0,0,0,u₁,u₂} (lIota2Chi2.imp (.neg lIota2Delta)) := by
  rw [valid_iff]; intro M v t; rw [lIota2Chi2_def, lIota2Delta_def]
  simp only [sat_imp, sat_neg, sat_and, sat_atAtom, sat_tenseAtom, evalTenseAtom_nom]; tauto

/-- The root sequent `Γ ∧ @₀ (ι 1 φ) → ¬Δ` is universally valid. -/
theorem lIota2_root_valid :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lIota2Gamma (.atNom 0 (.tenseIota 1 lIota2Phi)))
        (.neg lIota2Delta)) := by
  rw [valid_iff]; intro M v t; rw [lIota2Gamma_def, lIota2Phi_def, lIota2Delta_def]
  simp only [sat_imp, sat_and, sat_top, sat_neg, sat_atAtom, sat_tenseIota, sat_tenseAtom,
    evalTenseAtom_nom, sat_P0_iff]
  rintro ⟨_, ⟨_, huniq⟩⟩ ⟨h1, hne⟩; exact hne (huniq (M.interpNom 1) h1).symm

/-- Refutation of `(L ι₂ᵗ')`: `↓₀ ((χ₁ ∨ χ₂)[1/tvar 0]) → ¬Δ` fails at `t = false`. -/
theorem not_valid_lIota2_claimedInterp :
    ¬ Valid.{0,0,0,0,0} (lIota2ClaimedInterp.imp (.neg lIota2Delta)) := by
  refine not_valid_of_counterModel _ fun M v t₀ t₁ h0 h1 hne hP _ hf ↦ ?_
  rw [lIota2ClaimedInterp_def, substNom_or, lIota2Chi1_def, lIota2Chi2_def,
    lIota2Delta_def] at hf
  simp only [Form.substNom_neg, Form.substNom_atAtom, Form.substNom_tenseAtom,
    TenseAtom.substNom_nom_self, TenseAtom.substNom_nom_of_ne (by decide : (0 : ℕ) ≠ 1),
    sat_imp, sat_down, sat_or, sat_neg, sat_and, sat_atAtom, sat_tenseAtom,
    evalTenseAtom_tvar, evalTenseAtom_nom, Assignment.updateTVar_tvarVal_self, h0, h1] at hf
  rw [P0_def, Form.substNom_pred, ← P0_def] at hf
  simp only [hP] at hf; exact hf (Or.inl hne) ⟨trivial, hne⟩

end LIota2

/-! ### 2. Countermodel for `(R ι₂ᵗ')` (`main.tex` L865 & L923–929) -/

section RIota2

/-- Left context `Γ = @₁ P₀ ∧ ¬(@₀ 1)` for `(R ι₂ᵗ')`. -/
def rIota2Gamma : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .and (.atNom 1 P0) (.neg (.atNom 0 (.tenseAtom (.nom 1))))
/-- Right context `Δ = ⊤` for `(R ι₂ᵗ')`. -/
def rIota2Delta : Form (fun _ ↦ ℕ) ℕ ℕ := .top
/-- Body `φ = P₀` of `ι y P₀` for `(R ι₂ᵗ')`. -/
def rIota2Phi : Form (fun _ ↦ ℕ) ℕ ℕ := P0
/-- First premise interpolant `χ₁ = @₁ P₀` for `(R ι₂ᵗ')`. -/
def rIota2Chi1 : Form (fun _ ↦ ℕ) ℕ ℕ := .atNom 1 P0
/-- Second premise interpolant `χ₂ = ¬(@₀ 1)` for `(R ι₂ᵗ')`. -/
def rIota2Chi2 : Form (fun _ ↦ ℕ) ℕ ℕ := .neg (.atNom 0 (.tenseAtom (.nom 1)))
/-- Claimed conclusion interpolant `↓₀ ((χ₁ ∧ χ₂)[1/tvar 0])` of `(R ι₂ᵗ')`. -/
def rIota2ClaimedInterp : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .down 0 ((Form.and rIota2Chi1 rIota2Chi2).substNom 1 (.tvar 0))

private lemma rIota2Gamma_def :
    rIota2Gamma = .and (.atNom 1 P0) (.neg (.atNom 0 (.tenseAtom (.nom 1)))) := rfl
private lemma rIota2Delta_def : rIota2Delta = .top := rfl
private lemma rIota2Phi_def : rIota2Phi = P0 := rfl
private lemma rIota2Chi1_def : rIota2Chi1 = .atNom 1 P0 := rfl
private lemma rIota2Chi2_def : rIota2Chi2 = .neg (.atNom 0 (.tenseAtom (.nom 1))) := rfl
private lemma rIota2ClaimedInterp_def :
    rIota2ClaimedInterp =
      .down 0 ((Form.and rIota2Chi1 rIota2Chi2).substNom 1 (.tvar 0)) := rfl

/-- `rIota2Gamma` is a sentence. -/
theorem rIota2_gamma_isSentence : rIota2Gamma.IsSentence := by
  rw [rIota2Gamma_def, P0_def, Form.isSentence_iff]; simp
/-- `rIota2Delta` is a sentence. -/
theorem rIota2_delta_isSentence : rIota2Delta.IsSentence := by
  rw [rIota2Delta_def, Form.isSentence_iff]; simp
/-- `rIota2Chi1` is a sentence. -/
theorem rIota2_chi1_isSentence : rIota2Chi1.IsSentence := by
  rw [rIota2Chi1_def, P0_def, Form.isSentence_iff]; simp
/-- `rIota2Chi2` is a sentence. -/
theorem rIota2_chi2_isSentence : rIota2Chi2.IsSentence := by
  rw [rIota2Chi2_def, Form.isSentence_iff]; simp
/-- `rIota2Phi` and `rIota2ClaimedInterp` are sentences. -/
theorem rIota2_phi_and_claimedInterp_isSentence :
    rIota2Phi.IsSentence ∧ rIota2ClaimedInterp.IsSentence := by
  rw [rIota2Phi_def, rIota2ClaimedInterp_def, rIota2Chi1_def, rIota2Chi2_def, P0_def,
    Form.isSentence_iff, Form.isSentence_iff]; simp

/-- Nominal freshness side condition for `(R ι₂ᵗ')`. -/
theorem rIota2_sideCondition :
    (1 : ℕ) ∉ rIota2Delta.noms ∧ (1 : ℕ) ∉ rIota2Phi.noms ∧ (1 : ℕ) ∈ rIota2Gamma.noms := by
  rw [rIota2Delta_def, rIota2Phi_def, rIota2Gamma_def, P0_def]; simp

/-- First premise validity `(1'')` of `(R ι₂ᵗ')`: `Γ → χ₁`. -/
theorem rIota2_hyp1 : Valid.{0,0,0,u₁,u₂} (rIota2Gamma.imp rIota2Chi1) := by
  rw [valid_iff]; intro M v t; rw [rIota2Gamma_def, rIota2Chi1_def]
  simp only [sat_imp, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Second premise validity `(2'')` of `(R ι₂ᵗ')`: `χ₁ → ¬Δ ∨ @₁ (φ[1/1])`. -/
theorem rIota2_hyp2 :
    Valid.{0,0,0,u₁,u₂}
      (rIota2Chi1.imp
        (.or (.neg rIota2Delta) (.atNom 1 (rIota2Phi.substTVar 1 (.nom 1))))) := by
  rw [valid_iff]; intro M v t; rw [rIota2Chi1_def, rIota2Delta_def, rIota2Phi_def, P0_def]
  simp only [Form.substTVar_pred, sat_imp, sat_or, sat_neg, sat_top, sat_atAtom,
    evalTenseAtom_nom]; tauto
/-- Third premise validity `(3'')` of `(R ι₂ᵗ')`: `Γ → χ₂`. -/
theorem rIota2_hyp3 : Valid.{0,0,0,u₁,u₂} (rIota2Gamma.imp rIota2Chi2) := by
  rw [valid_iff]; intro M v t; rw [rIota2Gamma_def, rIota2Chi2_def]
  simp only [sat_imp, sat_and, sat_neg, sat_atAtom, sat_tenseAtom, evalTenseAtom_nom]; tauto
/-- Fourth premise validity `(4'')` of `(R ι₂ᵗ')`: `χ₂ → ¬Δ ∨ ¬(@₀ 1)`. -/
theorem rIota2_hyp4 :
    Valid.{0,0,0,u₁,u₂}
      (rIota2Chi2.imp (.or (.neg rIota2Delta) (.neg (.atNom 0 (.tenseAtom (.nom 1)))))) := by
  rw [valid_iff]; intro M v t; rw [rIota2Chi2_def, rIota2Delta_def]
  simp only [sat_imp, sat_or, sat_neg, sat_top, sat_atAtom, sat_tenseAtom,
    evalTenseAtom_nom]; tauto

/-- The root sequent `Γ → ¬Δ ∨ ¬(@₀ (ι 1 φ))` is universally valid. -/
theorem rIota2_root_valid :
    Valid.{0,0,0,u₁,u₂}
      (rIota2Gamma.imp
        (.or (.neg rIota2Delta) (.neg (.atNom 0 (.tenseIota 1 rIota2Phi))))) := by
  rw [valid_iff]; intro M v t; rw [rIota2Gamma_def, rIota2Delta_def, rIota2Phi_def]
  simp only [sat_imp, sat_or, sat_and, sat_neg, sat_top, sat_atAtom, sat_tenseIota,
    sat_tenseAtom, evalTenseAtom_nom, sat_P0_iff]
  rintro ⟨h1, hne⟩; exact Or.inr fun ⟨_, huniq⟩ ↦ hne (huniq (M.interpNom 1) h1).symm

/-- Refutation of `(R ι₂ᵗ')`: `Γ → ↓₀ ((χ₁ ∧ χ₂)[1/tvar 0])` fails at `t = false`. -/
theorem not_valid_rIota2_claimedInterp :
    ¬ Valid.{0,0,0,0,0} (rIota2Gamma.imp rIota2ClaimedInterp) := by
  refine not_valid_of_counterModel _ fun M v t₀ t₁ h0 h1 hne hP _ hf ↦ ?_
  rw [rIota2Gamma_def, rIota2ClaimedInterp_def, rIota2Chi1_def, rIota2Chi2_def] at hf
  simp only [Form.substNom_and, Form.substNom_neg, Form.substNom_atAtom,
    Form.substNom_tenseAtom, TenseAtom.substNom_nom_self,
    TenseAtom.substNom_nom_of_ne (by decide : (0 : ℕ) ≠ 1),
    sat_imp, sat_down, sat_and, sat_neg, sat_atAtom, sat_tenseAtom,
    evalTenseAtom_tvar, evalTenseAtom_nom, Assignment.updateTVar_tvarVal_self, h0, h1] at hf
  rw [P0_def, Form.substNom_pred, ← P0_def] at hf
  simp only [hP] at hf; exact hne (hf ⟨trivial, hne⟩).1

end RIota2

/-! ### 3. Countermodel for `(L ¬@ιᵗ)` (`main.tex` L874) -/

section LNegAtIota

/-- Left context `Γ = ⊤` for `(L ¬@ιᵗ)`. -/
def lNegAtIotaGamma : Form (fun _ ↦ ℕ) ℕ ℕ := .top
/-- Right context `Δ = @₁ (ι 1 P₀) ∧ @₁ Q₀` for `(L ¬@ιᵗ)`. -/
def lNegAtIotaDelta : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .and (.atNom 1 (.tenseIota 1 P0)) (.atNom 1 Q0)
/-- First premise interpolant `χ₁ = ¬(@₁ (ι 1 P₀))` for `(L ¬@ιᵗ)`. -/
def lNegAtIotaChi1 : Form (fun _ ↦ ℕ) ℕ ℕ := .neg (.atNom 1 (.tenseIota 1 P0))
/-- Second premise interpolant `χ₂ = ¬(@₁ Q₀)` for `(L ¬@ιᵗ)`. -/
def lNegAtIotaChi2 : Form (fun _ ↦ ℕ) ℕ ℕ := .neg (.atNom 1 Q0)
/-- Claimed conclusion interpolant `↓₀ ((χ₁ ∨ χ₂)[1/tvar 0])` of `(L ¬@ιᵗ)`. -/
def lNegAtIotaClaimedInterp : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .down 0 ((Form.or lNegAtIotaChi1 lNegAtIotaChi2).substNom 1 (.tvar 0))

private lemma lNegAtIotaGamma_def : lNegAtIotaGamma = .top := rfl
private lemma lNegAtIotaDelta_def :
    lNegAtIotaDelta = .and (.atNom 1 (.tenseIota 1 P0)) (.atNom 1 Q0) := rfl
private lemma lNegAtIotaChi1_def : lNegAtIotaChi1 = .neg (.atNom 1 (.tenseIota 1 P0)) := rfl
private lemma lNegAtIotaChi2_def : lNegAtIotaChi2 = .neg (.atNom 1 Q0) := rfl
private lemma lNegAtIotaClaimedInterp_def :
    lNegAtIotaClaimedInterp =
      .down 0 ((Form.or lNegAtIotaChi1 lNegAtIotaChi2).substNom 1 (.tvar 0)) := rfl

/-- `lNegAtIotaGamma` is a sentence. -/
theorem lNegAtIota_gamma_isSentence : lNegAtIotaGamma.IsSentence := by
  rw [lNegAtIotaGamma_def, Form.isSentence_iff]; simp
/-- `lNegAtIotaDelta` is a sentence. -/
theorem lNegAtIota_delta_isSentence : lNegAtIotaDelta.IsSentence := by
  rw [lNegAtIotaDelta_def, P0_def, Q0_def, Form.isSentence_iff]; simp
/-- `lNegAtIotaChi1` is a sentence. -/
theorem lNegAtIota_chi1_isSentence : lNegAtIotaChi1.IsSentence := by
  rw [lNegAtIotaChi1_def, P0_def, Form.isSentence_iff]; simp
/-- `lNegAtIotaChi2` is a sentence. -/
theorem lNegAtIota_chi2_isSentence : lNegAtIotaChi2.IsSentence := by
  rw [lNegAtIotaChi2_def, Q0_def, Form.isSentence_iff]; simp
/-- `lNegAtIotaClaimedInterp` is a sentence. -/
theorem lNegAtIota_claimedInterp_isSentence : lNegAtIotaClaimedInterp.IsSentence := by
  rw [lNegAtIotaClaimedInterp_def, substNom_or, lNegAtIotaChi1_def, lNegAtIotaChi2_def,
    P0_def, Q0_def, Form.isSentence_iff]; simp

/-- Nominal freshness side condition for `(L ¬@ιᵗ)`. -/
theorem lNegAtIota_sideCondition :
    (1 : ℕ) ∉ lNegAtIotaGamma.noms ∧ (1 : ℕ) ∉ P0.noms ∧
      (1 : ℕ) ∉ Q0.noms ∧ (1 : ℕ) ∈ lNegAtIotaDelta.noms := by
  rw [lNegAtIotaGamma_def, lNegAtIotaDelta_def, P0_def, Q0_def]; simp

/-- First premise validity of `(L ¬@ιᵗ)`: `Γ ∧ ¬(@₁ (ι 1 P₀)) → χ₁`. -/
theorem lNegAtIota_hyp1 :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lNegAtIotaGamma (.neg (.atNom 1 (.tenseIota 1 P0))))
        lNegAtIotaChi1) := by
  rw [valid_iff]; intro M v t; rw [lNegAtIotaGamma_def, lNegAtIotaChi1_def]
  simp only [sat_imp, sat_and, sat_top, sat_neg, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Second premise validity of `(L ¬@ιᵗ)`: `χ₁ → ¬Δ`. -/
theorem lNegAtIota_hyp2 :
    Valid.{0,0,0,u₁,u₂} (lNegAtIotaChi1.imp (.neg lNegAtIotaDelta)) := by
  rw [valid_iff]; intro M v t; rw [lNegAtIotaChi1_def, lNegAtIotaDelta_def]
  simp only [sat_imp, sat_neg, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Third premise validity of `(L ¬@ιᵗ)`: `Γ ∧ ¬(@₁ Q₀) → χ₂`. -/
theorem lNegAtIota_hyp3 :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lNegAtIotaGamma (.neg (.atNom 1 Q0))) lNegAtIotaChi2) := by
  rw [valid_iff]; intro M v t; rw [lNegAtIotaGamma_def, lNegAtIotaChi2_def]
  simp only [sat_imp, sat_and, sat_top, sat_neg, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Fourth premise validity of `(L ¬@ιᵗ)`: `χ₂ → ¬Δ`. -/
theorem lNegAtIota_hyp4 :
    Valid.{0,0,0,u₁,u₂} (lNegAtIotaChi2.imp (.neg lNegAtIotaDelta)) := by
  rw [valid_iff]; intro M v t; rw [lNegAtIotaChi2_def, lNegAtIotaDelta_def]
  simp only [sat_imp, sat_neg, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto

/-- The root sequent `Γ ∧ ¬(@₀ @_{ι 1 P₀} Q₀) → ¬Δ` is universally valid. -/
theorem lNegAtIota_root_valid :
    Valid.{0,0,0,u₁,u₂}
      (Form.imp (.and lNegAtIotaGamma (.neg (.atNom 0 (.atIota 1 P0 Q0))))
        (.neg lNegAtIotaDelta)) := by
  rw [valid_iff]; intro M v t; rw [lNegAtIotaGamma_def, lNegAtIotaDelta_def]
  simp only [sat_imp, sat_and, sat_top, sat_neg, sat_atAtom, sat_atIota, evalTenseAtom_nom]
  rintro ⟨_, hnot⟩ ⟨h1, h2⟩; exact hnot ⟨M.interpNom 1, h1, h2⟩

/-- Refutation of `(L ¬@ιᵗ)`: `↓₀ ((χ₁ ∨ χ₂)[1/tvar 0]) → ¬Δ` fails at `t = false`. -/
theorem not_valid_lNegAtIota_claimedInterp :
    ¬ Valid.{0,0,0,0,0} (lNegAtIotaClaimedInterp.imp (.neg lNegAtIotaDelta)) := by
  refine not_valid_of_counterModel _ fun M v t₀ t₁ _ h1 hne hP hQ hf ↦ ?_
  rw [lNegAtIotaClaimedInterp_def, substNom_or, lNegAtIotaChi1_def, lNegAtIotaChi2_def,
    lNegAtIotaDelta_def] at hf
  simp only [Form.substNom_neg, Form.substNom_atAtom, TenseAtom.substNom_nom_self,
    sat_imp, sat_down, sat_or, sat_neg, sat_and, sat_atAtom, evalTenseAtom_tvar,
    evalTenseAtom_nom, Assignment.updateTVar_tvarVal_self, h1] at hf
  rw [P0_def, Q0_def, Form.substNom_tenseIota, Form.substNom_pred, Form.substNom_pred,
    ← P0_def, ← Q0_def] at hf
  simp only [sat_tenseIota, hP, hQ] at hf
  exact hf (Or.inl fun h ↦ hne h.1) ⟨⟨trivial, fun _ hs ↦ hs⟩, trivial⟩

end LNegAtIota

/-! ### 4. Countermodel for `(R ¬@ιᵗ)` (`main.tex` L876) -/

section RNegAtIota

/-- Left context `Γ = @₁ (ι 1 P₀) ∧ @₁ Q₀` for `(R ¬@ιᵗ)`. -/
def rNegAtIotaGamma : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .and (.atNom 1 (.tenseIota 1 P0)) (.atNom 1 Q0)
/-- Right context `Δ = ⊤` for `(R ¬@ιᵗ)`. -/
def rNegAtIotaDelta : Form (fun _ ↦ ℕ) ℕ ℕ := .top
/-- First premise interpolant `χ₁ = @₁ (ι 1 P₀)` for `(R ¬@ιᵗ)`. -/
def rNegAtIotaChi1 : Form (fun _ ↦ ℕ) ℕ ℕ := .atNom 1 (.tenseIota 1 P0)
/-- Second premise interpolant `χ₂ = @₁ Q₀` for `(R ¬@ιᵗ)`. -/
def rNegAtIotaChi2 : Form (fun _ ↦ ℕ) ℕ ℕ := .atNom 1 Q0
/-- Claimed conclusion interpolant `↓₀ ((χ₁ ∧ χ₂)[1/tvar 0])` of `(R ¬@ιᵗ)`. -/
def rNegAtIotaClaimedInterp : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .down 0 ((Form.and rNegAtIotaChi1 rNegAtIotaChi2).substNom 1 (.tvar 0))

private lemma rNegAtIotaGamma_def :
    rNegAtIotaGamma = .and (.atNom 1 (.tenseIota 1 P0)) (.atNom 1 Q0) := rfl
private lemma rNegAtIotaDelta_def : rNegAtIotaDelta = .top := rfl
private lemma rNegAtIotaChi1_def : rNegAtIotaChi1 = .atNom 1 (.tenseIota 1 P0) := rfl
private lemma rNegAtIotaChi2_def : rNegAtIotaChi2 = .atNom 1 Q0 := rfl
private lemma rNegAtIotaClaimedInterp_def :
    rNegAtIotaClaimedInterp =
      .down 0 ((Form.and rNegAtIotaChi1 rNegAtIotaChi2).substNom 1 (.tvar 0)) := rfl

/-- `rNegAtIotaGamma` is a sentence. -/
theorem rNegAtIota_gamma_isSentence : rNegAtIotaGamma.IsSentence := by
  rw [rNegAtIotaGamma_def, P0_def, Q0_def, Form.isSentence_iff]; simp
/-- `rNegAtIotaDelta` is a sentence. -/
theorem rNegAtIota_delta_isSentence : rNegAtIotaDelta.IsSentence := by
  rw [rNegAtIotaDelta_def, Form.isSentence_iff]; simp
/-- `rNegAtIotaChi1` is a sentence. -/
theorem rNegAtIota_chi1_isSentence : rNegAtIotaChi1.IsSentence := by
  rw [rNegAtIotaChi1_def, P0_def, Form.isSentence_iff]; simp
/-- `rNegAtIotaChi2` is a sentence. -/
theorem rNegAtIota_chi2_isSentence : rNegAtIotaChi2.IsSentence := by
  rw [rNegAtIotaChi2_def, Q0_def, Form.isSentence_iff]; simp
/-- `rNegAtIotaClaimedInterp` is a sentence. -/
theorem rNegAtIota_claimedInterp_isSentence : rNegAtIotaClaimedInterp.IsSentence := by
  rw [rNegAtIotaClaimedInterp_def, rNegAtIotaChi1_def, rNegAtIotaChi2_def,
    P0_def, Q0_def, Form.isSentence_iff]; simp

/-- Nominal freshness side condition for `(R ¬@ιᵗ)`. -/
theorem rNegAtIota_sideCondition :
    (1 : ℕ) ∉ rNegAtIotaDelta.noms ∧ (1 : ℕ) ∉ P0.noms ∧
      (1 : ℕ) ∉ Q0.noms ∧ (1 : ℕ) ∈ rNegAtIotaGamma.noms := by
  rw [rNegAtIotaDelta_def, rNegAtIotaGamma_def, P0_def, Q0_def]; simp

/-- First premise validity of `(R ¬@ιᵗ)`: `Γ → χ₁`. -/
theorem rNegAtIota_hyp1 : Valid.{0,0,0,u₁,u₂} (rNegAtIotaGamma.imp rNegAtIotaChi1) := by
  rw [valid_iff]; intro M v t; rw [rNegAtIotaGamma_def, rNegAtIotaChi1_def]
  simp only [sat_imp, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Second premise validity of `(R ¬@ιᵗ)`: `χ₁ → ¬Δ ∨ @₁ (ι 1 P₀)`. -/
theorem rNegAtIota_hyp2 :
    Valid.{0,0,0,u₁,u₂}
      (rNegAtIotaChi1.imp (.or (.neg rNegAtIotaDelta) (.atNom 1 (.tenseIota 1 P0)))) := by
  rw [valid_iff]; intro M v t; rw [rNegAtIotaChi1_def, rNegAtIotaDelta_def]
  simp only [sat_imp, sat_or, sat_neg, sat_top, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Third premise validity of `(R ¬@ιᵗ)`: `Γ → χ₂`. -/
theorem rNegAtIota_hyp3 : Valid.{0,0,0,u₁,u₂} (rNegAtIotaGamma.imp rNegAtIotaChi2) := by
  rw [valid_iff]; intro M v t; rw [rNegAtIotaGamma_def, rNegAtIotaChi2_def]
  simp only [sat_imp, sat_and, sat_atAtom, evalTenseAtom_nom]; tauto
/-- Fourth premise validity of `(R ¬@ιᵗ)`: `χ₂ → ¬Δ ∨ @₁ Q₀`. -/
theorem rNegAtIota_hyp4 :
    Valid.{0,0,0,u₁,u₂} (rNegAtIotaChi2.imp (.or (.neg rNegAtIotaDelta) (.atNom 1 Q0))) := by
  rw [valid_iff]; intro M v t; rw [rNegAtIotaChi2_def, rNegAtIotaDelta_def]
  simp only [sat_imp, sat_or, sat_neg, sat_top, sat_atAtom, evalTenseAtom_nom]; tauto

/-- The root sequent `Γ → ¬Δ ∨ @₀ @_{ι 1 P₀} Q₀` is universally valid. -/
theorem rNegAtIota_root_valid :
    Valid.{0,0,0,u₁,u₂}
      (rNegAtIotaGamma.imp (.or (.neg rNegAtIotaDelta) (.atNom 0 (.atIota 1 P0 Q0)))) := by
  rw [valid_iff]; intro M v t; rw [rNegAtIotaGamma_def, rNegAtIotaDelta_def]
  simp only [sat_imp, sat_or, sat_and, sat_neg, sat_top, sat_atAtom, sat_atIota,
    evalTenseAtom_nom]
  rintro ⟨h1, h2⟩; exact Or.inr ⟨M.interpNom 1, h1, h2⟩

/-- Refutation of `(R ¬@ιᵗ)`: `Γ → ↓₀ ((χ₁ ∧ χ₂)[1/tvar 0])` fails at `t = false`. -/
theorem not_valid_rNegAtIota_claimedInterp :
    ¬ Valid.{0,0,0,0,0} (rNegAtIotaGamma.imp rNegAtIotaClaimedInterp) := by
  refine not_valid_of_counterModel _ fun M v t₀ t₁ _ h1 hne hP hQ hf ↦ ?_
  rw [rNegAtIotaGamma_def, rNegAtIotaClaimedInterp_def, rNegAtIotaChi1_def,
    rNegAtIotaChi2_def] at hf
  simp only [Form.substNom_and, Form.substNom_atAtom, TenseAtom.substNom_nom_self,
    sat_imp, sat_down, sat_and, sat_atAtom, evalTenseAtom_tvar, evalTenseAtom_nom,
    Assignment.updateTVar_tvarVal_self, h1] at hf
  rw [P0_def, Q0_def, Form.substNom_tenseIota, Form.substNom_pred, Form.substNom_pred,
    ← P0_def, ← Q0_def] at hf
  simp only [sat_tenseIota, hP, hQ] at hf
  exact hne (hf ⟨⟨trivial, fun _ hs ↦ hs⟩, trivial⟩).1.1

end RNegAtIota

end Papers.arxiv_2412_01484
