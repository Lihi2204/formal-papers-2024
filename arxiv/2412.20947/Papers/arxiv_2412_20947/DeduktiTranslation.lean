module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "ProofCloud: A Proof Retrieval
   Engine for Verified Proofs in Higher Order Logic", arXiv:2412.20947,
   https://arxiv.org/abs/2412.20947. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2412_20947.DeduktiCalculus
public import Papers.arxiv_2412_20947.HOLSyntax
public import Papers.arxiv_2412_20947.HolideSignatures
public import Papers.arxiv_2412_20947.OpenTheoryKernel

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union

/-!
# Holide 2 Proof Translation: Soundness and Bijectivity

Formalizes the Section 4.2 (`main.tex:1294-1314`) Holide 2 translation from OpenTheory v6 types,
terms, and proofs into Dedukti ($\lambda\Pi$-calculus Modulo) in `arXiv:2412.20947` (*ProofCloud:
A Proof Retrieval Engine for Verified Proofs in Higher Order Logic* by Shuai Wang).

## Main definitions

- `Papers.arxiv_2412_20947.holFVarEnv`: Dedukti free-variable environment translating HOL type
  variables, HOL term context `ctx`, and HOL proof hypotheses `Γ`.
- `Papers.arxiv_2412_20947.translateTm`: Holide translation of HOL terms into Dedukti terms.
- `Papers.arxiv_2412_20947.CoreProofV6`, `Papers.arxiv_2412_20947.translateCoreProof`:
  equational/propositional core OpenTheory v6 proof trees and their Holide 2 Dedukti translation
  (`main.tex:1301-1305`, repairing the `proveHyp` binder to `proof |φ|`).
- `Papers.arxiv_2412_20947.HolideProofRule`, `Papers.arxiv_2412_20947.holideRuleEncode`:
  abstract Holide 2 proof-rule AST and encoding onto its Dedukti syntactic image.

## Main results

- `Papers.arxiv_2412_20947.translateTy_wellTyped` and
  `Papers.arxiv_2412_20947.translateTy_injective`: type preservation and injectivity of HOL type
  translation.
- `Papers.arxiv_2412_20947.translateTm_wellTyped` and
  `Papers.arxiv_2412_20947.translateTm_injective`: type preservation and injectivity of HOL term
  translation on well-typed binder-free terms.
- `Papers.arxiv_2412_20947.translateCoreProof_wellTyped`: soundness (type preservation in
  Dedukti) of the Holide 2 proof translation across `refl`, `assume`, `eqMp`, `appThm`, `sym`,
  `trans`, and `proveHyp`.
- `Papers.arxiv_2412_20947.holideRuleEncode_bijective`: bijectivity of the Holide 2 rule
  encoding onto its syntactic image (`main.tex:1297`).
-/

public section

namespace Papers.arxiv_2412_20947

/-- Free-variable Dedukti environment translating HOL type variables, HOL term context `ctx`, and
HOL proof hypotheses `Γ`. -/
@[expose] def holFVarEnv (ctx : TyCtx) (Γ : Finset Tm) (trTm : Tm → DkTerm) : DkFVarEnv
  | .tyVar _ => some (.const .dkType)
  | .tmVar x => (ctx x).map fun A => dkTermApp (translateTy A)
  | .hypVar φ => if φ ∈ Γ then some (dkProofApp (trTm φ)) else none
  | .aux _ => none

private def eqArgTy? : Ty → Option Ty
  | .app .arrow [A, .app .arrow [_, .app .bool []]] => some A
  | _ => none

private def choiceArgTy? : Ty → Option Ty
  | .app .arrow [.app .arrow [A, .app .bool []], _] => some A
  | _ => none

/-- Holide translation of HOL terms `|M|` into Dedukti terms. -/
def translateTm : Tm → DkTerm
  | .var x => .fvar (.tmVar x)
  | .const .eq A =>
    match eqArgTy? A with
    | some B => .app (.const .dkEq) (translateTy B)
    | none => .const (.dkCustomConst "=" A)
  | .const .choice A =>
    match choiceArgTy? A with
    | some B => .app (.const .dkChoice) (translateTy B)
    | none => .const (.dkCustomConst "@" A)
  | .const (.custom name) A => .const (.dkCustomConst name A)
  | .abs x A body => .lam (dkTermApp (translateTy A)) ((translateTm body).closeVar 0 (.tmVar x))
  | .app f a => .app (translateTm f) (translateTm a)

/-- Evaluation of `translateTm` on a variable. -/
theorem translateTm_var (x : VarId) : translateTm (.var x) = .fvar (.tmVar x) := by
  rw [translateTm]

/-- Evaluation of `translateTm` on an application. -/
theorem translateTm_app (f a : Tm) :
    translateTm (.app f a) = .app (translateTm f) (translateTm a) := by
  rw [translateTm]

/-- Evaluation of `translateTm` on polymorphic equality `Tm.eqTm A s t`. -/
theorem translateTm_eqTm (A : Ty) (s t : Tm) :
    translateTm (Tm.eqTm A s t) = dkEqApp (translateTy A) (translateTm s) (translateTm t) := by
  simp [translateTm, eqArgTy?]

private theorem dkHasType_weaken_ctx_empty {dkSig : DkSig} {fenv : DkFVarEnv} {M T A : DkTerm}
    (h : DkHasType dkSig fenv [] M T) : DkHasType dkSig fenv [A] M T := by
  have gen : ∀ {Γ₁ Γ₂ : DkCtx} {E U : DkTerm}, DkHasType dkSig fenv Γ₁ E U →
      (∀ (k : Nat) (X : DkTerm), Γ₁[k]? = some X → Γ₂[k]? = some X) →
      DkHasType dkSig fenv Γ₂ E U := by
    intro Γ₁ Γ₂ E U hE
    induction hE generalizing Γ₂ with
    | sort => intro _; exact .sort
    | bvar hg => intro hsub; exact .bvar (hsub _ _ hg)
    | fvar hf hcl => intro _; exact .fvar hf hcl
    | const hc hcl => intro _; exact .const hc hcl
    | pi _ _ hs iha ihb =>
      intro hsub
      refine .pi (iha hsub) (ihb ?_) hs
      intro k X hk
      cases k with
      | zero => exact hk
      | succ k' => exact hsub k' X hk
    | lam _ _ iha ihm =>
      intro hsub
      refine .lam (iha hsub) (ihm ?_)
      intro k X hk
      cases k with
      | zero => exact hk
      | succ k' => exact hsub k' X hk
    | app _ _ ihm ihn => intro hsub; exact .app (ihm hsub) (ihn hsub)
    | conv _ _ hs hc ihm ihb => intro hsub; exact .conv (ihm hsub) (ihb hsub) hs hc
  exact gen h (fun _ _ hk => by simp at hk)

private theorem apply_tyOp_args {extV6 : Bool} {ctx : TyCtx} {Γ : Finset Tm} {f : DkTerm}
    {ls : List Ty}
    (hf : DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) [] f
      (dkCustomTyOpTy ls.length))
    (hls : ∀ B ∈ ls, DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
      (translateTy B) (.const .dkType)) :
    DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
      (dkApps f (ls.map translateTy)) (.const .dkType) := by
  induction ls generalizing f with
  | nil => exact hf
  | cons a as ih =>
    simp only [List.map_cons, dkApps_cons]
    have hstep : DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
        (.app f (translateTy a)) (dkCustomTyOpTy as.length) := by
      have happ := DkHasType.app hf (hls a (by simp))
      have hsub : (dkCustomTyOpTy as.length).substBVar 0 (translateTy a) =
          dkCustomTyOpTy as.length :=
        DkTerm.substBVar_eq_of_closedAt (dkCustomTyOpTy_closedAt as.length)
      rwa [hsub] at happ
    exact ih hstep (fun B hB => hls B (by simp [hB]))

/-- Type preservation of `translateTy`: every arity-well-formed HOL type translates to a Dedukti
term of type `type`. -/
theorem translateTy_wellTyped (extV6 : Bool) (ctx : TyCtx) (Γ : Finset Tm) {A : Ty}
    (hA : A.WellFormed) :
    DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
      (translateTy A) (.const .dkType) := by
  refine Ty.ind (P := fun T => T.WellFormed →
    DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
      (translateTy T) (.const .dkType)) ?_ ?_ A hA
  · intro α _
    rw [translateTy_var]
    exact .fvar rfl rfl
  · intro op args ih hwf
    rw [Ty.wellFormed_app_iff] at hwf
    cases op with
    | bool =>
      cases args with
      | nil =>
        rw [translateTy_bool]
        exact .const (c := .dkBool) rfl rfl
      | cons _ _ => simp at hwf
    | arrow =>
      cases args with
      | nil => simp at hwf
      | cons a rest =>
        cases rest with
        | nil => simp at hwf
        | cons b rest' =>
          cases rest' with
          | nil =>
            rw [translateTy_arrow]
            exact dkHasType_arr_app (ih a (by simp) (hwf.2 a (by simp)))
              (ih b (by simp) (hwf.2 b (by simp)))
          | cons _ _ => simp at hwf
    | custom name arity =>
      rw [translateTy_custom]
      have hconst : DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
          (.const (.dkCustomTyOp name arity)) (dkCustomTyOpTy args.length) := by
        rw [hwf.1]
        exact .const rfl (dkCustomTyOpTy_closedAt arity)
      exact apply_tyOp_args hconst (fun B hB => ih B hB (hwf.2 B hB))

private theorem translateTy_app_head {op : TyOp} {args : List Ty} (hlen : args.length = op.arity) :
    ∃ c ls, translateTy (.app op args) = dkApps (.const c) ls ∧
      (match op with
       | .bool => c = .dkBool ∧ ls = []
       | .arrow => c = .dkArr ∧ ls = args.map translateTy
       | .custom n k => c = .dkCustomTyOp n k ∧ ls = args.map translateTy) := by
  cases op with
  | bool =>
    cases args with
    | nil => exact ⟨.dkBool, [], by rw [translateTy_bool]; rfl, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | arrow =>
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
        cases rest' with
        | nil => exact ⟨.dkArr, [translateTy a, translateTy b],
            by rw [translateTy_arrow]; rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
  | custom n k =>
    exact ⟨.dkCustomTyOp n k, args.map translateTy, by rw [translateTy_custom], rfl, rfl⟩

/-- **Injectivity of the Holide Type Translation**: `translateTy` is injective on well-formed
HOL types (`main.tex:1297`). -/
theorem translateTy_injective {A B : Ty} (hA : A.WellFormed) (hB : B.WellFormed)
    (heq : translateTy A = translateTy B) : A = B := by
  refine Ty.ind (P := fun X => X.WellFormed → ∀ Y, Y.WellFormed →
    translateTy X = translateTy Y → X = Y) ?_ ?_ A hA B hB heq
  · intro α _ Y hY heq
    cases Y with
    | var β =>
      simp only [translateTy_var, DkTerm.fvar.injEq, DkVar.tyVar.injEq] at heq
      rw [heq]
    | app op args =>
      rw [Ty.wellFormed_app_iff] at hY
      rcases translateTy_app_head hY.1 with ⟨c, ls, htr, _⟩
      rw [translateTy_var, htr] at heq
      cases ls with
      | nil => simp at heq
      | cons _ _ => exact (dkApps_ne_fvar (by simp) heq.symm).elim
  · intro op₁ args₁ ih h1 Y h2 heq
    rw [Ty.wellFormed_app_iff] at h1
    cases Y with
    | var β =>
      rcases translateTy_app_head h1.1 with ⟨c, ls, htr, _⟩
      rw [htr, translateTy_var] at heq
      cases ls with
      | nil => simp at heq
      | cons _ _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | app op₂ args₂ =>
      rw [Ty.wellFormed_app_iff] at h2
      rcases translateTy_app_head h1.1 with ⟨c₁, ls₁, htr1, hspec1⟩
      rcases translateTy_app_head h2.1 with ⟨c₂, ls₂, htr2, hspec2⟩
      rw [htr1, htr2] at heq
      rcases dkApps_const_inj heq with ⟨hc, hls⟩
      subst hc
      have hmap : ∀ (l₁ l₂ : List Ty),
          (∀ A ∈ l₁, A.WellFormed → ∀ B, B.WellFormed → translateTy A = translateTy B → A = B) →
          (∀ A ∈ l₁, A.WellFormed) → (∀ B ∈ l₂, B.WellFormed) →
          l₁.map translateTy = l₂.map translateTy → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ _ hm
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hm
        | cons a as ihl =>
          intro l₂ hrec hw1 hw2 hm
          cases l₂ with
          | nil => simp at hm
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at hm
            have hab := hrec a (by simp) (hw1 a (by simp)) b (hw2 b (by simp)) hm.1
            have ht := ihl bs (fun x hx => hrec x (by simp [hx]))
              (fun x hx => hw1 x (by simp [hx])) (fun x hx => hw2 x (by simp [hx])) hm.2
            rw [hab, ht]
      cases op₁ <;> cases op₂
      · cases args₁ with
        | nil =>
          cases args₂ with
          | nil => rfl
          | cons _ _ => simp at h2
        | cons _ _ => simp at h1
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨_, rfl⟩; rcases hspec2 with ⟨_, rfl⟩
        rw [hmap args₁ args₂ ih h1.2 h2.2 hls]
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨rfl, _⟩; rcases hspec2 with ⟨hc', _⟩; cases hc'
      · rcases hspec1 with ⟨rfl, rfl⟩; rcases hspec2 with ⟨hc', rfl⟩
        injection hc' with hn hk
        subst hn; subst hk
        rw [hmap args₁ args₂ ih h1.2 h2.2 hls]

/-- Predicate identifying binder-free HOL terms (variables, constants, and applications). -/
@[expose] def Tm.isFirstOrder : Tm → Bool
  | .var _ => true
  | .const _ _ => true
  | .abs _ _ _ => false
  | .app f a => f.isFirstOrder && a.isFirstOrder

/-- Every binder-free HOL term translates to a closed Dedukti term (no loose de Bruijn indices). -/
theorem translateTm_closedAt_of_firstOrder {t : Tm} (h : t.isFirstOrder = true) :
    (translateTm t).closedAt 0 = true := by
  induction t with
  | var _ => simp [translateTm]
  | const c A =>
    cases c with
    | eq => cases heq : eqArgTy? A <;> simp [translateTm, heq, translateTy_closedAt]
    | choice => cases hch : choiceArgTy? A <;> simp [translateTm, hch, translateTy_closedAt]
    | custom _ => simp [translateTm]
  | abs _ _ _ => simp [Tm.isFirstOrder] at h
  | app f a ihf iha =>
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at h
    simp [translateTm, ihf h.1, iha h.2]

/-- Type preservation of `translateTm` on well-typed binder-free HOL terms. -/
theorem translateTm_wellTyped (extV6 : Bool) {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm}
    {t : Tm} {A : Ty} (ht : HasType sig ctx t A) (hfo : t.isFirstOrder = true) :
    DkHasType (holideSig extV6) (holFVarEnv ctx Γ translateTm) []
      (translateTm t) (dkTermApp (translateTy A)) := by
  induction ht with
  | @var ctx' x B hx _ =>
    rw [translateTm_var]
    exact .fvar (by simp [holFVarEnv, hx]) (by simp [translateTy_closedAt])
  | @const ctx' c B hc =>
    cases c with
    | eq =>
      rcases hc with ⟨C, hCwf, rfl⟩
      simp only [translateTm, eqArgTy?]
      have hC := translateTy_wellTyped extV6 ctx' Γ hCwf
      simpa [translateTy_arrow, translateTy_bool] using dkHasType_eq_curried hC
    | choice =>
      rcases hc with ⟨C, hCwf, rfl⟩
      simp only [translateTm, choiceArgTy?]
      have hC := translateTy_wellTyped extV6 ctx' Γ hCwf
      simpa [translateTy_arrow, translateTy_bool] using
        dkHasType_choice_curried hC (translateTy_closedAt C)
    | custom name =>
      simp only [translateTm]
      exact .const rfl (by simp [translateTy_closedAt])
  | abs _ _ => simp [Tm.isFirstOrder] at hfo
  | @app ctx' f a B C hf ha ihf iha =>
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo
    rw [translateTm_app]
    have hft := ihf hfo.1
    have hat := iha hfo.2
    rw [translateTy_arrow] at hft
    have hBwf := ha.wellFormed
    have hCwf : C.WellFormed := (Ty.wellFormed_arrow_iff.mp hf.wellFormed).2
    have hpi_ty : DkHasType (holideSig extV6) (holFVarEnv ctx' Γ translateTm) []
        (.pi (dkTermApp (translateTy B)) (dkTermApp (translateTy C))) .sortType :=
      .pi (dkHasType_term_app (translateTy_wellTyped extV6 ctx' Γ hBwf))
        (dkHasType_term_app (dkHasType_weaken_ctx_empty (translateTy_wellTyped extV6 ctx' Γ hCwf)))
        (Or.inl rfl)
    have hcl : (translateTy C).shift 1 0 = translateTy C :=
      DkTerm.shift_eq_of_closedAt (translateTy_closedAt C) (Nat.zero_le 0)
    have hconv : DkConv (dkTermApp (dkArrApp (translateTy B) (translateTy C)))
        (.pi (dkTermApp (translateTy B)) (dkTermApp (translateTy C))) := by
      have hstep := DkParRed.termArr (DkParRed.refl (translateTy B)) (DkParRed.refl (translateTy C))
      rw [hcl] at hstep
      exact .rel _ _ hstep
    have hft' := DkHasType.conv hft hpi_ty (Or.inl rfl) hconv
    have happ := DkHasType.app hft' hat
    have hsub : (dkTermApp (translateTy C)).substBVar 0 (translateTm a) =
        dkTermApp (translateTy C) :=
      DkTerm.substBVar_eq_of_closedAt (by simp [translateTy_closedAt])
    rwa [hsub] at happ

private theorem translateTm_ne_const_eq (t : Tm) : translateTm t ≠ .const .dkEq := by
  cases t with
  | var _ => simp [translateTm]
  | const c A =>
    cases c with
    | eq => cases h : eqArgTy? A <;> simp [translateTm, h]
    | choice => cases h : choiceArgTy? A <;> simp [translateTm, h]
    | custom _ => simp [translateTm]
  | abs _ _ _ => simp [translateTm]
  | app _ _ => simp [translateTm]

private theorem translateTm_ne_const_choice (t : Tm) : translateTm t ≠ .const .dkChoice := by
  cases t with
  | var _ => simp [translateTm]
  | const c A =>
    cases c with
    | eq => cases h : eqArgTy? A <;> simp [translateTm, h]
    | choice => cases h : choiceArgTy? A <;> simp [translateTm, h]
    | custom _ => simp [translateTm]
  | abs _ _ _ => simp [translateTm]
  | app _ _ => simp [translateTm]

/-- **Injectivity of the Holide Term Translation**: `translateTm` is injective on well-typed
binder-free HOL terms. -/
theorem translateTm_injective {sig : Signature} {ctx : TyCtx} {t₁ t₂ : Tm} {A₁ A₂ : Ty}
    (ht₁ : HasType sig ctx t₁ A₁) (ht₂ : HasType sig ctx t₂ A₂)
    (hfo₁ : t₁.isFirstOrder = true) (hfo₂ : t₂.isFirstOrder = true)
    (heq : translateTm t₁ = translateTm t₂) : t₁ = t₂ := by
  induction ht₁ generalizing t₂ A₂ with
  | @var _ x B _ _ =>
    cases ht₂ with
    | var _ _ =>
      simp only [translateTm_var, DkTerm.fvar.injEq, DkVar.tmVar.injEq] at heq
      rw [heq]
    | @const _ c₂ _ hc₂ =>
      cases c₂ with
      | eq => rcases hc₂ with ⟨_, _, rfl⟩; simp [translateTm, eqArgTy?] at heq
      | choice => rcases hc₂ with ⟨_, _, rfl⟩; simp [translateTm, choiceArgTy?] at heq
      | custom _ => simp [translateTm] at heq
    | abs _ _ => simp [Tm.isFirstOrder] at hfo₂
    | app _ _ => simp [translateTm] at heq
  | @const _ c₁ B₁ hc₁ =>
    cases ht₂ with
    | var _ _ =>
      cases c₁ with
      | eq => rcases hc₁ with ⟨_, _, rfl⟩; simp [translateTm, eqArgTy?] at heq
      | choice => rcases hc₁ with ⟨_, _, rfl⟩; simp [translateTm, choiceArgTy?] at heq
      | custom _ => simp [translateTm] at heq
    | @const _ c₂ B₂ hc₂ =>
      cases c₁ <;> cases c₂
      · rcases hc₁ with ⟨C₁, hC₁, rfl⟩
        rcases hc₂ with ⟨C₂, hC₂, rfl⟩
        simp only [translateTm, eqArgTy?, DkTerm.app.injEq, true_and] at heq
        rw [translateTy_injective hC₁ hC₂ heq]
      · rcases hc₁ with ⟨_, _, rfl⟩; rcases hc₂ with ⟨_, _, rfl⟩
        simp [translateTm, eqArgTy?, choiceArgTy?] at heq
      · rcases hc₁ with ⟨_, _, rfl⟩; simp [translateTm, eqArgTy?] at heq
      · rcases hc₁ with ⟨_, _, rfl⟩; rcases hc₂ with ⟨_, _, rfl⟩
        simp [translateTm, eqArgTy?, choiceArgTy?] at heq
      · rcases hc₁ with ⟨C₁, hC₁, rfl⟩
        rcases hc₂ with ⟨C₂, hC₂, rfl⟩
        simp only [translateTm, choiceArgTy?, DkTerm.app.injEq, true_and] at heq
        rw [translateTy_injective hC₁ hC₂ heq]
      · rcases hc₁ with ⟨_, _, rfl⟩; simp [translateTm, choiceArgTy?] at heq
      · rcases hc₂ with ⟨_, _, rfl⟩; simp [translateTm, eqArgTy?] at heq
      · rcases hc₂ with ⟨_, _, rfl⟩; simp [translateTm, choiceArgTy?] at heq
      · simp only [translateTm, DkTerm.const.injEq, DkConst.dkCustomConst.injEq] at heq
        rw [heq.1, heq.2]
    | abs _ _ => simp [Tm.isFirstOrder] at hfo₂
    | @app _ f₂ a₂ _ _ _ _ =>
      cases c₁ with
      | eq =>
        rcases hc₁ with ⟨_, _, rfl⟩
        simp only [translateTm, eqArgTy?, DkTerm.app.injEq] at heq
        exact (translateTm_ne_const_eq f₂ heq.1.symm).elim
      | choice =>
        rcases hc₁ with ⟨_, _, rfl⟩
        simp only [translateTm, choiceArgTy?, DkTerm.app.injEq] at heq
        exact (translateTm_ne_const_choice f₂ heq.1.symm).elim
      | custom _ => simp [translateTm] at heq
  | abs _ _ => simp [Tm.isFirstOrder] at hfo₁
  | @app _ f₁ a₁ _ _ hf₁ ha₁ ihf iha =>
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₁
    cases ht₂ with
    | var _ _ => simp [translateTm] at heq
    | @const _ c₂ B₂ hc₂ =>
      cases c₂ with
      | eq =>
        rcases hc₂ with ⟨_, _, rfl⟩
        simp only [translateTm, eqArgTy?, DkTerm.app.injEq] at heq
        exact (translateTm_ne_const_eq f₁ heq.1).elim
      | choice =>
        rcases hc₂ with ⟨_, _, rfl⟩
        simp only [translateTm, choiceArgTy?, DkTerm.app.injEq] at heq
        exact (translateTm_ne_const_choice f₁ heq.1).elim
      | custom _ => simp [translateTm] at heq
    | abs _ _ => simp [Tm.isFirstOrder] at hfo₂
    | @app _ f₂ a₂ _ _ hf₂ ha₂ =>
      simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₂
      simp only [translateTm_app, DkTerm.app.injEq] at heq
      rw [ihf hf₂ hfo₁.1 hfo₂.1 heq.1, iha ha₂ hfo₁.2 hfo₂.2 heq.2]

/-- Equational/propositional core fragment of OpenTheory v6 proof trees directly translated by the
Holide 1 + Holide 2 clauses in Section 4.2 (`main.tex:1297-1314`). -/
inductive CoreProofV6 (sig : Signature) (ctx : TyCtx) : Finset Tm → Tm → Type where
  /-- `refl t` (OpenTheory v5). -/
  | refl {t : Tm} {A : Ty} : HasType sig ctx t A → CoreProofV6 sig ctx ∅ (Tm.eqTm A t t)
  /-- `assume φ` (OpenTheory v5). -/
  | assume {φ : Tm} : HasType sig ctx φ Ty.bool → CoreProofV6 sig ctx {φ} φ
  /-- `eqMp` (OpenTheory v5). -/
  | eqMp {Γ Δ : Finset Tm} {φ ψ : Tm} :
      CoreProofV6 sig ctx Δ φ → CoreProofV6 sig ctx Γ (Tm.eqTm Ty.bool φ ψ) →
      CoreProofV6 sig ctx (Γ ∪ Δ) ψ
  /-- `appThm` (OpenTheory v5). -/
  | appThm {Γ Δ : Finset Tm} {A B : Ty} {f g x y : Tm} :
      CoreProofV6 sig ctx Γ (Tm.eqTm (Ty.arrow A B) f g) →
      CoreProofV6 sig ctx Δ (Tm.eqTm A x y) →
      CoreProofV6 sig ctx (Γ ∪ Δ) (Tm.eqTm B (.app f x) (.app g y))
  /-- `sym` (OpenTheory v6 / Holide 2, `main.tex:1302`). -/
  | sym {Γ : Finset Tm} {A : Ty} {φ ψ : Tm} :
      CoreProofV6 sig ctx Γ (Tm.eqTm A φ ψ) → CoreProofV6 sig ctx Γ (Tm.eqTm A ψ φ)
  /-- `trans` (OpenTheory v6 / Holide 2, `main.tex:1303`). -/
  | trans {Γ Δ : Finset Tm} {A : Ty} {s t u : Tm} :
      CoreProofV6 sig ctx Γ (Tm.eqTm A s t) → CoreProofV6 sig ctx Δ (Tm.eqTm A t u) →
      CoreProofV6 sig ctx (Γ ∪ Δ) (Tm.eqTm A s u)
  /-- `proveHyp` (OpenTheory v6 / Holide 2, `main.tex:1304`). -/
  | proveHyp {Γ Δ : Finset Tm} {φ ψ : Tm} :
      CoreProofV6 sig ctx Γ φ → CoreProofV6 sig ctx Δ ψ →
      CoreProofV6 sig ctx (Γ ∪ (Δ.erase φ)) ψ

/-- Every `CoreProofV6` embeds directly into the full `ProofV6` kernel. -/
def CoreProofV6.toProofV6 {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    CoreProofV6 sig ctx Γ φ → ProofV6 sig ctx Γ φ
  | .refl ht => .refl ht
  | .assume hφ => .assume hφ
  | .eqMp d₁ d₂ => .eqMp d₁.toProofV6 d₂.toProofV6
  | .appThm d₁ d₂ => .appThm d₁.toProofV6 d₂.toProofV6
  | .sym d => .sym d.toProofV6
  | .trans d₁ d₂ => .trans d₁.toProofV6 d₂.toProofV6
  | .proveHyp d₁ d₂ => .proveHyp d₁.toProofV6 d₂.toProofV6

/-- Holide 2 proof translation mapping `CoreProofV6` derivations to Dedukti proof terms,
implementing the exact Section 4.2 clauses (`main.tex:1301-1305`) for `sym`, `trans`, and
`proveHyp` (with the `proveHyp` binder repaired from `proof |ψ|` to `proof |φ|`). -/
def translateCoreProof {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    CoreProofV6 sig ctx Γ φ → DkTerm
  | @CoreProofV6.refl _ _ t A _ => dkApps (.const .dkRefl) [translateTy A, translateTm t]
  | @CoreProofV6.assume _ _ ψ _ => .fvar (.hypVar ψ)
  | @CoreProofV6.eqMp _ _ _ _ p q d₁ d₂ =>
    dkApps (.const .dkEqMp) [translateTm p, translateTm q, translateCoreProof d₁,
      translateCoreProof d₂]
  | @CoreProofV6.appThm _ _ _ _ A B f g x y d₁ d₂ =>
    dkApps (.const .dkAppThm) [translateTy A, translateTy B, translateTm f, translateTm g,
      translateTm x, translateTm y, translateCoreProof d₁, translateCoreProof d₂]
  | @CoreProofV6.sym _ _ _ A p q d =>
    dkApps (.const .dkSym) [translateTy A, translateTm p, translateTm q, translateCoreProof d]
  | @CoreProofV6.trans _ _ _ _ A s t u d₁ d₂ =>
    dkApps (.const .dkTrans) [translateTy A, translateTm s, translateTm t, translateTm u,
      translateCoreProof d₁, translateCoreProof d₂]
  | @CoreProofV6.proveHyp _ _ _ _ p q d₁ d₂ =>
    dkApps (.const .dkProveHyp)
      [translateTm p, translateTm q, translateCoreProof d₁,
       .lam (dkProofApp (translateTm p)) ((translateCoreProof d₂).closeVar 0 (.hypVar p))]

/-- Predicate checking that every HOL term appearing in a `CoreProofV6` derivation is binder-free
(first-order). -/
@[expose] def CoreProofV6.isFirstOrder {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    CoreProofV6 sig ctx Γ φ → Bool
  | @CoreProofV6.refl _ _ t _ _ => t.isFirstOrder
  | @CoreProofV6.assume _ _ ψ _ => ψ.isFirstOrder
  | .eqMp d₁ d₂ => d₁.isFirstOrder && d₂.isFirstOrder
  | .appThm d₁ d₂ => d₁.isFirstOrder && d₂.isFirstOrder
  | .sym d => d.isFirstOrder
  | .trans d₁ d₂ => d₁.isFirstOrder && d₂.isFirstOrder
  | .proveHyp d₁ d₂ => d₁.isFirstOrder && d₂.isFirstOrder

private theorem CoreProofV6.concl_isFirstOrder {sig : Signature} {ctx : TyCtx}
    {Γ : Finset Tm} {φ : Tm} (d : CoreProofV6 sig ctx Γ φ) (h : d.isFirstOrder = true) :
    φ.isFirstOrder = true := by
  induction d with
  | refl _ =>
    simp only [CoreProofV6.isFirstOrder] at h
    simp [Tm.isFirstOrder, h]
  | assume _ => exact h
  | eqMp _ _ _ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at h
    have heq := ih₂ h.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at heq
    exact heq.2
  | appThm _ _ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at h
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨trivial, h1.1.2, h2.1.2⟩, h1.2, h2.2⟩
  | sym _ ih =>
    have h1 := ih h
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨trivial, h1.2⟩, h1.1.2⟩
  | trans _ _ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at h
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨trivial, h1.1.2⟩, h2.2⟩
  | proveHyp _ _ _ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at h
    exact ih₂ h.2

private theorem translateTm_hasFVar_hypVar (φ t : Tm) :
    (translateTm t).hasFVar (.hypVar φ) = false := by
  induction t with
  | var _ => simp [translateTm]
  | const c A =>
    cases c with
    | eq => cases h : eqArgTy? A <;> simp [translateTm, h, translateTy_hasFVar_hypVar]
    | choice => cases h : choiceArgTy? A <;> simp [translateTm, h, translateTy_hasFVar_hypVar]
    | custom _ => simp [translateTm]
  | abs x A body ih =>
    simp only [translateTm, DkTerm.hasFVar_lam, DkTerm.hasFVar_app, DkTerm.hasFVar_const,
      Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨translateTy_hasFVar_hypVar φ A,
      DkTerm.closeVar_hasFVar_of_ne (fun h => by cases h) ih 0⟩
  | app f a ihf iha => simp [translateTm, ihf, iha]

private theorem holFVarEnv_hasFVar_hypVar (ctx : TyCtx) (Γ : Finset Tm) (φ : Tm)
    (y : DkVar) (B : DkTerm) (h : holFVarEnv ctx Γ translateTm y = some B) :
    B.hasFVar (.hypVar φ) = false := by
  cases y with
  | tyVar _ =>
    simp only [holFVarEnv, Option.some.injEq] at h
    subst h; rfl
  | tmVar x =>
    simp only [holFVarEnv, Option.map_eq_some_iff] at h
    rcases h with ⟨A, _, rfl⟩
    simp [translateTy_hasFVar_hypVar]
  | hypVar ψ =>
    simp only [holFVarEnv] at h
    by_cases hmem : ψ ∈ Γ
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [translateTm_hasFVar_hypVar]
    · simp [hmem] at h
  | aux _ => simp [holFVarEnv] at h

private theorem holFVarEnv_mono {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm} (hsub : Γ₁ ⊆ Γ₂) :
    ∀ x A, holFVarEnv ctx Γ₁ translateTm x = some A →
      holFVarEnv ctx Γ₂ translateTm x = some A := by
  intro x A hx
  cases x with
  | tyVar _ => exact hx
  | tmVar _ => exact hx
  | aux _ => exact hx
  | hypVar ψ =>
    simp only [holFVarEnv] at hx ⊢
    by_cases hmem : ψ ∈ Γ₁
    · simp only [hmem, ↓reduceIte] at hx
      simp [hsub hmem, hx]
    · simp [hmem] at hx

/-- **Type Preservation (Soundness) of the Holide 2 Proof Translation**: every binder-free
OpenTheory v6 proof derivation `d : CoreProofV6 sig ctx Γ φ` translates under `translateCoreProof`
to a well-typed Dedukti proof term of type `proof |φ|` in `holideSig true` (`main.tex:1297-1314`).
-/
theorem translateCoreProof_wellTyped {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : CoreProofV6 sig ctx Γ φ) (hfo : d.isFirstOrder = true) :
    DkHasType (holideSig true) (holFVarEnv ctx Γ translateTm) []
      (translateCoreProof d) (dkProofApp (translateTm φ)) := by
  induction d with
  | @refl t A ht =>
    rw [translateCoreProof, translateTm_eqTm]
    exact dkHasType_refl_app (translateTy_wellTyped true ctx ∅ ht.wellFormed)
      (translateTm_wellTyped true ht hfo)
  | @assume ψ hψ =>
    rw [translateCoreProof]
    exact .fvar (by simp [holFVarEnv])
      (by simp [translateTm_closedAt_of_firstOrder hfo])
  | @eqMp Γ Δ p q d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    rw [translateCoreProof]
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₂
    have hd₁' := dkHasType_weaken_fenv (ih₁ hfo.1)
      (holFVarEnv_mono (Finset.subset_union_right (s₁ := Γ)))
    have hd₂' := dkHasType_weaken_fenv (ih₂ hfo.2)
      (holFVarEnv_mono (Finset.subset_union_left (s₂ := Δ)))
    rw [translateTm_eqTm, translateTy_bool] at hd₂'
    have hp_dk := translateTm_wellTyped true (Γ := Γ ∪ Δ) hwt₂.2.2.1 hfo₂.1.2
    have hq_dk := translateTm_wellTyped true (Γ := Γ ∪ Δ) hwt₂.2.2.2 hfo₂.2
    rw [translateTy_bool] at hp_dk hq_dk
    exact dkHasType_eqMp_app hp_dk hq_dk hd₁' hd₂'
  | @appThm Γ Δ A B f g x y d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    rw [translateCoreProof, translateTm_eqTm, translateTm_app, translateTm_app]
    have hwt₁ := HasType.eqTm_inv_wf d₁.toProofV6.wellTyped.2
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₁ := d₁.concl_isFirstOrder hfo.1
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₁ hfo₂
    have hBwf : B.WellFormed := (Ty.wellFormed_arrow_iff.mp hwt₁.2.1).2
    have hd₁' := dkHasType_weaken_fenv (ih₁ hfo.1)
      (holFVarEnv_mono (Finset.subset_union_left (s₂ := Δ)))
    have hd₂' := dkHasType_weaken_fenv (ih₂ hfo.2)
      (holFVarEnv_mono (Finset.subset_union_right (s₁ := Γ)))
    rw [translateTm_eqTm, translateTy_arrow] at hd₁'
    rw [translateTm_eqTm] at hd₂'
    have hf := translateTm_wellTyped true (Γ := Γ ∪ Δ) hwt₁.2.2.1 hfo₁.1.2
    have hg := translateTm_wellTyped true (Γ := Γ ∪ Δ) hwt₁.2.2.2 hfo₁.2
    rw [translateTy_arrow] at hf hg
    exact dkHasType_appThm_app
      (translateTy_wellTyped true ctx (Γ ∪ Δ) hwt₂.2.1)
      (translateTy_wellTyped true ctx (Γ ∪ Δ) hBwf)
      hf hg
      (translateTm_wellTyped true hwt₂.2.2.1 hfo₂.1.2)
      (translateTm_wellTyped true hwt₂.2.2.2 hfo₂.2)
      hd₁' hd₂'
  | @sym Γ A p q d ih =>
    rw [translateCoreProof, translateTm_eqTm]
    have hwt := HasType.eqTm_inv_wf d.toProofV6.wellTyped.2
    have hfoD := d.concl_isFirstOrder hfo
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfoD
    have hd := ih hfo
    rw [translateTm_eqTm] at hd
    exact dkHasType_sym_app
      (translateTy_wellTyped true ctx Γ hwt.2.1)
      (translateTm_wellTyped true hwt.2.2.1 hfoD.1.2)
      (translateTm_wellTyped true hwt.2.2.2 hfoD.2)
      hd
  | @trans Γ Δ A s t u d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    rw [translateCoreProof, translateTm_eqTm]
    have hwt₁ := HasType.eqTm_inv_wf d₁.toProofV6.wellTyped.2
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₁ := d₁.concl_isFirstOrder hfo.1
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₁ hfo₂
    have hd₁' := dkHasType_weaken_fenv (ih₁ hfo.1)
      (holFVarEnv_mono (Finset.subset_union_left (s₂ := Δ)))
    have hd₂' := dkHasType_weaken_fenv (ih₂ hfo.2)
      (holFVarEnv_mono (Finset.subset_union_right (s₁ := Γ)))
    rw [translateTm_eqTm] at hd₁' hd₂'
    exact dkHasType_trans_app
      (translateTy_wellTyped true ctx (Γ ∪ Δ) hwt₁.2.1)
      (translateTm_wellTyped true hwt₁.2.2.1 hfo₁.1.2)
      (translateTm_wellTyped true hwt₁.2.2.2 hfo₁.2)
      (translateTm_wellTyped true hwt₂.2.2.2 hfo₂.2)
      hd₁' hd₂'
  | @proveHyp Γ Δ p q d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    rw [translateCoreProof]
    have hp_wt := d₁.toProofV6.wellTyped.2
    have hq_wt := d₂.toProofV6.wellTyped.2
    have hp_fo := d₁.concl_isFirstOrder hfo.1
    have hq_fo := d₂.concl_isFirstOrder hfo.2
    have hp_cl : (dkProofApp (translateTm p)).closedAt 0 = true := by
      simp [translateTm_closedAt_of_firstOrder hp_fo]
    have hq_sh : (translateTm q).shift 1 0 = translateTm q :=
      DkTerm.shift_eq_of_closedAt (translateTm_closedAt_of_firstOrder hq_fo) (Nat.zero_le 0)
    have hd₂_ins := dkHasType_weaken_fenv (ih₂ hfo.2)
      (holFVarEnv_mono (Finset.subset_insert p Δ))
    have hagree : ∀ y B, y ≠ .hypVar p →
        holFVarEnv ctx (insert p Δ) translateTm y = some B →
        holFVarEnv ctx (Γ ∪ Δ.erase p) translateTm y = some B := by
      intro y B hne hy
      cases y with
      | tyVar _ => exact hy
      | tmVar _ => exact hy
      | aux _ => exact hy
      | hypVar ψ =>
        have hψp : ψ ≠ p := fun h => hne (by rw [h])
        simp only [holFVarEnv] at hy ⊢
        by_cases hmem : ψ ∈ insert p Δ
        · simp only [hmem, ↓reduceIte] at hy
          have hmemΔ : ψ ∈ Δ := (Finset.mem_insert.mp hmem).resolve_left hψp
          have hmem' : ψ ∈ Γ ∪ Δ.erase p :=
            Finset.mem_union_right Γ (Finset.mem_erase.mpr ⟨hψp, hmemΔ⟩)
          simp [hmem', hy]
        · simp [hmem] at hy
    have hd₂_closed := dkHasType_closeVar hp_cl hagree
      (holFVarEnv_hasFVar_hypVar ctx (insert p Δ) p)
      (holideSig_hasFVar_hypVar true p)
      (by simp [holFVarEnv]) hd₂_ins
    have hTclosed : (dkProofApp (translateTm q)).closeVar 0 (.hypVar p) =
        dkProofApp (translateTm q) :=
      DkTerm.closeVar_eq_self_of_hasFVar_false (by simp [translateTm_hasFVar_hypVar]) 0
    simp only [closeCtx_nil, List.nil_append, List.length_nil] at hd₂_closed
    rw [hTclosed] at hd₂_closed
    have hp_dk := translateTm_wellTyped true (Γ := Γ ∪ Δ.erase p) hp_wt hp_fo
    have hq_dk := translateTm_wellTyped true (Γ := Γ ∪ Δ.erase p) hq_wt hq_fo
    rw [translateTy_bool] at hp_dk hq_dk
    have hlam : DkHasType (holideSig true) (holFVarEnv ctx (Γ ∪ Δ.erase p) translateTm) []
        (.lam (dkProofApp (translateTm p)) ((translateCoreProof d₂).closeVar 0 (.hypVar p)))
        (.pi (dkProofApp (translateTm p)) (dkProofApp ((translateTm q).shift 1 0))) := by
      rw [hq_sh]
      exact .lam (dkHasType_proof_app hp_dk) hd₂_closed
    have hd₁' := dkHasType_weaken_fenv (ih₁ hfo.1)
      (holFVarEnv_mono (Finset.subset_union_left (s₂ := Δ.erase p)))
    exact dkHasType_proveHyp_app hp_dk hq_dk hd₁' hlam

/-! ### Abstract Holide 2 proof-rule AST and bijectivity onto its syntactic image -/

/-- Abstract syntactic proof-rule AST capturing the Holide 1 + Holide 2 head combinators from
Section 4.2 (`main.tex:1297-1305`). -/
inductive HolideProofRule : Type where
  /-- `refl` rule node. -/
  | refl (A : Ty) (t : Tm)
  /-- `assume` rule node. -/
  | assume (φ : Tm)
  /-- `eqMp` rule node. -/
  | eqMp (φ ψ : Tm) (d₁ d₂ : HolideProofRule)
  /-- `appThm` rule node. -/
  | appThm (A B : Ty) (f g x y : Tm) (d₁ d₂ : HolideProofRule)
  /-- `sym` rule node (Holide 2 extension, `main.tex:1302`). -/
  | sym (A : Ty) (φ ψ : Tm) (d : HolideProofRule)
  /-- `trans` rule node (Holide 2 extension, `main.tex:1303`). -/
  | trans (A : Ty) (s t u : Tm) (d₁ d₂ : HolideProofRule)
  /-- `proveHyp` rule node (Holide 2 extension, `main.tex:1304`). -/
  | proveHyp (φ ψ : Tm) (d₁ d₂ : HolideProofRule)
  deriving DecidableEq

/-- Forgetful projection extracting the abstract `HolideProofRule` tree of a `CoreProofV6`. -/
def CoreProofV6.toRule {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    CoreProofV6 sig ctx Γ φ → HolideProofRule
  | @CoreProofV6.refl _ _ t A _ => .refl A t
  | @CoreProofV6.assume _ _ ψ _ => .assume ψ
  | @CoreProofV6.eqMp _ _ _ _ p q d₁ d₂ => .eqMp p q d₁.toRule d₂.toRule
  | @CoreProofV6.appThm _ _ _ _ A B f g x y d₁ d₂ => .appThm A B f g x y d₁.toRule d₂.toRule
  | @CoreProofV6.sym _ _ _ A p q d => .sym A p q d.toRule
  | @CoreProofV6.trans _ _ _ _ A s t u d₁ d₂ => .trans A s t u d₁.toRule d₂.toRule
  | @CoreProofV6.proveHyp _ _ _ _ p q d₁ d₂ => .proveHyp p q d₁.toRule d₂.toRule

/-- Translate an abstract `HolideProofRule` tree to its Dedukti proof term. -/
def HolideProofRule.translate : HolideProofRule → DkTerm
  | .refl A t => dkApps (.const .dkRefl) [translateTy A, translateTm t]
  | .assume φ => .fvar (.hypVar φ)
  | .eqMp φ ψ d₁ d₂ =>
    dkApps (.const .dkEqMp) [translateTm φ, translateTm ψ, d₁.translate, d₂.translate]
  | .appThm A B f g x y d₁ d₂ =>
    dkApps (.const .dkAppThm) [translateTy A, translateTy B, translateTm f, translateTm g,
      translateTm x, translateTm y, d₁.translate, d₂.translate]
  | .sym A φ ψ d =>
    dkApps (.const .dkSym) [translateTy A, translateTm φ, translateTm ψ, d.translate]
  | .trans A s t u d₁ d₂ =>
    dkApps (.const .dkTrans) [translateTy A, translateTm s, translateTm t, translateTm u,
      d₁.translate, d₂.translate]
  | .proveHyp φ ψ d₁ d₂ =>
    dkApps (.const .dkProveHyp)
      [translateTm φ, translateTm ψ, d₁.translate,
       .lam (dkProofApp (translateTm φ)) (d₂.translate.closeVar 0 (.hypVar φ))]

/-- `translateCoreProof` factors identically through `HolideProofRule.translate`. -/
theorem translateCoreProof_eq_toRule {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : CoreProofV6 sig ctx Γ φ) : translateCoreProof d = d.toRule.translate := by
  induction d with
  | refl _ => rfl
  | assume _ => rfl
  | eqMp _ _ ih₁ ih₂ =>
    simp [translateCoreProof, CoreProofV6.toRule, HolideProofRule.translate, ih₁, ih₂]
  | appThm _ _ ih₁ ih₂ =>
    simp [translateCoreProof, CoreProofV6.toRule, HolideProofRule.translate, ih₁, ih₂]
  | sym _ ih => simp [translateCoreProof, CoreProofV6.toRule, HolideProofRule.translate, ih]
  | trans _ _ ih₁ ih₂ =>
    simp [translateCoreProof, CoreProofV6.toRule, HolideProofRule.translate, ih₁, ih₂]
  | proveHyp _ _ ih₁ ih₂ =>
    simp [translateCoreProof, CoreProofV6.toRule, HolideProofRule.translate, ih₁, ih₂]

/-- Well-formedness predicate for binder-free `HolideProofRule` trees relative to `(sig, ctx)`. -/
def HolideProofRule.WellFormed (sig : Signature) (ctx : TyCtx) : HolideProofRule → Prop
  | .refl A t => A.WellFormed ∧ (∃ T, HasType sig ctx t T) ∧ t.isFirstOrder = true
  | .assume φ => (∃ T, HasType sig ctx φ T) ∧ φ.isFirstOrder = true
  | .eqMp φ ψ d₁ d₂ =>
    (∃ T, HasType sig ctx φ T) ∧ (∃ T, HasType sig ctx ψ T) ∧
      φ.isFirstOrder = true ∧ ψ.isFirstOrder = true ∧
      d₁.WellFormed sig ctx ∧ d₂.WellFormed sig ctx
  | .appThm A B f g x y d₁ d₂ =>
    A.WellFormed ∧ B.WellFormed ∧
      (∃ T, HasType sig ctx f T) ∧ (∃ T, HasType sig ctx g T) ∧
      (∃ T, HasType sig ctx x T) ∧ (∃ T, HasType sig ctx y T) ∧
      f.isFirstOrder = true ∧ g.isFirstOrder = true ∧
      x.isFirstOrder = true ∧ y.isFirstOrder = true ∧
      d₁.WellFormed sig ctx ∧ d₂.WellFormed sig ctx
  | .sym A φ ψ d =>
    A.WellFormed ∧ (∃ T, HasType sig ctx φ T) ∧ (∃ T, HasType sig ctx ψ T) ∧
      φ.isFirstOrder = true ∧ ψ.isFirstOrder = true ∧ d.WellFormed sig ctx
  | .trans A s t u d₁ d₂ =>
    A.WellFormed ∧
      (∃ T, HasType sig ctx s T) ∧ (∃ T, HasType sig ctx t T) ∧ (∃ T, HasType sig ctx u T) ∧
      s.isFirstOrder = true ∧ t.isFirstOrder = true ∧ u.isFirstOrder = true ∧
      d₁.WellFormed sig ctx ∧ d₂.WellFormed sig ctx
  | .proveHyp φ ψ d₁ d₂ =>
    (∃ T, HasType sig ctx φ T) ∧ (∃ T, HasType sig ctx ψ T) ∧
      φ.isFirstOrder = true ∧ ψ.isFirstOrder = true ∧
      d₁.WellFormed sig ctx ∧ d₂.WellFormed sig ctx

/-- Every first-order `CoreProofV6` derivation projects to a well-formed `HolideProofRule`. -/
theorem CoreProofV6.toRule_wellFormed {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : CoreProofV6 sig ctx Γ φ) (hfo : d.isFirstOrder = true) :
    d.toRule.WellFormed sig ctx := by
  induction d with
  | refl ht => exact ⟨ht.wellFormed, ⟨_, ht⟩, hfo⟩
  | assume hψ => exact ⟨⟨_, hψ⟩, hfo⟩
  | eqMp d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₂
    exact ⟨⟨_, hwt₂.2.2.1⟩, ⟨_, hwt₂.2.2.2⟩, hfo₂.1.2, hfo₂.2, ih₁ hfo.1, ih₂ hfo.2⟩
  | @appThm _ _ _ B _ _ _ _ d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    have hwt₁ := HasType.eqTm_inv_wf d₁.toProofV6.wellTyped.2
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₁ := d₁.concl_isFirstOrder hfo.1
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₁ hfo₂
    have hBwf : B.WellFormed := (Ty.wellFormed_arrow_iff.mp hwt₁.2.1).2
    exact ⟨hwt₂.2.1, hBwf, ⟨_, hwt₁.2.2.1⟩, ⟨_, hwt₁.2.2.2⟩, ⟨_, hwt₂.2.2.1⟩, ⟨_, hwt₂.2.2.2⟩,
      hfo₁.1.2, hfo₁.2, hfo₂.1.2, hfo₂.2, ih₁ hfo.1, ih₂ hfo.2⟩
  | sym d ih =>
    have hwt := HasType.eqTm_inv_wf d.toProofV6.wellTyped.2
    have hfoD := d.concl_isFirstOrder hfo
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfoD
    exact ⟨hwt.2.1, ⟨_, hwt.2.2.1⟩, ⟨_, hwt.2.2.2⟩, hfoD.1.2, hfoD.2, ih hfo⟩
  | trans d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    have hwt₁ := HasType.eqTm_inv_wf d₁.toProofV6.wellTyped.2
    have hwt₂ := HasType.eqTm_inv_wf d₂.toProofV6.wellTyped.2
    have hfo₁ := d₁.concl_isFirstOrder hfo.1
    have hfo₂ := d₂.concl_isFirstOrder hfo.2
    simp only [Tm.isFirstOrder, Bool.and_eq_true] at hfo₁ hfo₂
    exact ⟨hwt₁.2.1, ⟨_, hwt₁.2.2.1⟩, ⟨_, hwt₁.2.2.2⟩, ⟨_, hwt₂.2.2.2⟩,
      hfo₁.1.2, hfo₁.2, hfo₂.2, ih₁ hfo.1, ih₂ hfo.2⟩
  | proveHyp d₁ d₂ ih₁ ih₂ =>
    simp only [CoreProofV6.isFirstOrder, Bool.and_eq_true] at hfo
    exact ⟨⟨_, d₁.toProofV6.wellTyped.2⟩, ⟨_, d₂.toProofV6.wellTyped.2⟩,
      d₁.concl_isFirstOrder hfo.1, d₂.concl_isFirstOrder hfo.2, ih₁ hfo.1, ih₂ hfo.2⟩

private theorem HolideProofRule.translate_closedAt {sig : Signature} {ctx : TyCtx}
    {d : HolideProofRule} (h : d.WellFormed sig ctx) : d.translate.closedAt 0 = true := by
  induction d with
  | refl A t =>
    simp [HolideProofRule.translate, translateTy_closedAt,
      translateTm_closedAt_of_firstOrder h.2.2]
  | assume φ => simp [HolideProofRule.translate]
  | eqMp φ ψ d₁ d₂ ih₁ ih₂ =>
    rcases h with ⟨_, _, hφ, hψ, h1, h2⟩
    simp [HolideProofRule.translate,
      translateTm_closedAt_of_firstOrder hφ, translateTm_closedAt_of_firstOrder hψ,
      ih₁ h1, ih₂ h2]
  | appThm A B f g x y d₁ d₂ ih₁ ih₂ =>
    rcases h with ⟨_, _, _, _, _, _, hf, hg, hx, hy, h1, h2⟩
    simp [HolideProofRule.translate, translateTy_closedAt,
      translateTm_closedAt_of_firstOrder hf, translateTm_closedAt_of_firstOrder hg,
      translateTm_closedAt_of_firstOrder hx, translateTm_closedAt_of_firstOrder hy,
      ih₁ h1, ih₂ h2]
  | sym A φ ψ d ih =>
    rcases h with ⟨_, _, _, hφ, hψ, hd⟩
    simp [HolideProofRule.translate, translateTy_closedAt,
      translateTm_closedAt_of_firstOrder hφ, translateTm_closedAt_of_firstOrder hψ, ih hd]
  | trans A s t u d₁ d₂ ih₁ ih₂ =>
    rcases h with ⟨_, _, _, _, hs, ht, hu, h1, h2⟩
    simp [HolideProofRule.translate, translateTy_closedAt,
      translateTm_closedAt_of_firstOrder hs, translateTm_closedAt_of_firstOrder ht,
      translateTm_closedAt_of_firstOrder hu, ih₁ h1, ih₂ h2]
  | proveHyp φ ψ d₁ d₂ ih₁ ih₂ =>
    rcases h with ⟨_, _, hφ, hψ, h1, h2⟩
    simp [HolideProofRule.translate,
      translateTm_closedAt_of_firstOrder hφ, translateTm_closedAt_of_firstOrder hψ,
      ih₁ h1, DkTerm.closedAt_closeVar (ih₂ h2) (.hypVar φ)]

/-- **Injectivity of the Holide 2 Proof-Rule Translation**: `HolideProofRule.translate` is injective
on well-formed binder-free rule trees (`main.tex:1297`). -/
theorem HolideProofRule.translate_injective {sig : Signature} {ctx : TyCtx}
    {d₁ d₂ : HolideProofRule} (h₁ : d₁.WellFormed sig ctx) (h₂ : d₂.WellFormed sig ctx)
    (heq : d₁.translate = d₂.translate) : d₁ = d₂ := by
  induction d₁ generalizing d₂ with
  | refl A₁ t₁ =>
    rcases h₁ with ⟨hA₁, ⟨_, ht₁⟩, hfo₁⟩
    cases d₂ with
    | refl A₂ t₂ =>
      rcases h₂ with ⟨hA₂, ⟨_, ht₂⟩, hfo₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, and_true] at hls
      rw [translateTy_injective hA₁ hA₂ hls.1, translateTm_injective ht₁ ht₂ hfo₁ hfo₂ hls.2]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)
  | assume φ₁ =>
    cases d₂ with
    | assume φ₂ =>
      simp only [HolideProofRule.translate, DkTerm.fvar.injEq, DkVar.hypVar.injEq] at heq
      rw [heq]
    | _ => exact (dkApps_ne_fvar (by simp) heq.symm).elim
  | eqMp φ₁ ψ₁ a₁ b₁ iha ihb =>
    rcases h₁ with ⟨⟨_, hφ₁⟩, ⟨_, hψ₁⟩, hfoφ₁, hfoψ₁, ha₁, hb₁⟩
    cases d₂ with
    | eqMp φ₂ ψ₂ a₂ b₂ =>
      rcases h₂ with ⟨⟨_, hφ₂⟩, ⟨_, hψ₂⟩, hfoφ₂, hfoψ₂, ha₂, hb₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, and_true] at hls
      rw [translateTm_injective hφ₁ hφ₂ hfoφ₁ hfoφ₂ hls.1,
        translateTm_injective hψ₁ hψ₂ hfoψ₁ hfoψ₂ hls.2.1,
        iha ha₁ ha₂ hls.2.2.1, ihb hb₁ hb₂ hls.2.2.2]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)
  | appThm A₁ B₁ f₁ g₁ x₁ y₁ a₁ b₁ iha ihb =>
    rcases h₁ with ⟨hA₁, hB₁, ⟨_, hf₁⟩, ⟨_, hg₁⟩, ⟨_, hx₁⟩, ⟨_, hy₁⟩,
      hfof₁, hfog₁, hfox₁, hfoy₁, ha₁, hb₁⟩
    cases d₂ with
    | appThm A₂ B₂ f₂ g₂ x₂ y₂ a₂ b₂ =>
      rcases h₂ with ⟨hA₂, hB₂, ⟨_, hf₂⟩, ⟨_, hg₂⟩, ⟨_, hx₂⟩, ⟨_, hy₂⟩,
        hfof₂, hfog₂, hfox₂, hfoy₂, ha₂, hb₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, and_true] at hls
      rw [translateTy_injective hA₁ hA₂ hls.1, translateTy_injective hB₁ hB₂ hls.2.1,
        translateTm_injective hf₁ hf₂ hfof₁ hfof₂ hls.2.2.1,
        translateTm_injective hg₁ hg₂ hfog₁ hfog₂ hls.2.2.2.1,
        translateTm_injective hx₁ hx₂ hfox₁ hfox₂ hls.2.2.2.2.1,
        translateTm_injective hy₁ hy₂ hfoy₁ hfoy₂ hls.2.2.2.2.2.1,
        iha ha₁ ha₂ hls.2.2.2.2.2.2.1, ihb hb₁ hb₂ hls.2.2.2.2.2.2.2]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)
  | sym A₁ φ₁ ψ₁ a₁ iha =>
    rcases h₁ with ⟨hA₁, ⟨_, hφ₁⟩, ⟨_, hψ₁⟩, hfoφ₁, hfoψ₁, ha₁⟩
    cases d₂ with
    | sym A₂ φ₂ ψ₂ a₂ =>
      rcases h₂ with ⟨hA₂, ⟨_, hφ₂⟩, ⟨_, hψ₂⟩, hfoφ₂, hfoψ₂, ha₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, and_true] at hls
      rw [translateTy_injective hA₁ hA₂ hls.1,
        translateTm_injective hφ₁ hφ₂ hfoφ₁ hfoφ₂ hls.2.1,
        translateTm_injective hψ₁ hψ₂ hfoψ₁ hfoψ₂ hls.2.2.1,
        iha ha₁ ha₂ hls.2.2.2]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)
  | trans A₁ s₁ t₁ u₁ a₁ b₁ iha ihb =>
    rcases h₁ with ⟨hA₁, ⟨_, hs₁⟩, ⟨_, ht₁⟩, ⟨_, hu₁⟩, hfos₁, hfot₁, hfou₁, ha₁, hb₁⟩
    cases d₂ with
    | trans A₂ s₂ t₂ u₂ a₂ b₂ =>
      rcases h₂ with ⟨hA₂, ⟨_, hs₂⟩, ⟨_, ht₂⟩, ⟨_, hu₂⟩, hfos₂, hfot₂, hfou₂, ha₂, hb₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, and_true] at hls
      rw [translateTy_injective hA₁ hA₂ hls.1,
        translateTm_injective hs₁ hs₂ hfos₁ hfos₂ hls.2.1,
        translateTm_injective ht₁ ht₂ hfot₁ hfot₂ hls.2.2.1,
        translateTm_injective hu₁ hu₂ hfou₁ hfou₂ hls.2.2.2.1,
        iha ha₁ ha₂ hls.2.2.2.2.1, ihb hb₁ hb₂ hls.2.2.2.2.2]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)
  | proveHyp φ₁ ψ₁ a₁ b₁ iha ihb =>
    rcases h₁ with ⟨⟨_, hφ₁⟩, ⟨_, hψ₁⟩, hfoφ₁, hfoψ₁, ha₁, hb₁⟩
    cases d₂ with
    | proveHyp φ₂ ψ₂ a₂ b₂ =>
      rcases h₂ with ⟨⟨_, hφ₂⟩, ⟨_, hψ₂⟩, hfoφ₂, hfoψ₂, ha₂, hb₂⟩
      have hls := (dkApps_const_inj heq).2
      simp only [List.cons.injEq, DkTerm.lam.injEq, and_true] at hls
      have hφeq := translateTm_injective hφ₁ hφ₂ hfoφ₁ hfoφ₂ hls.1
      subst hφeq
      have hψeq := translateTm_injective hψ₁ hψ₂ hfoψ₁ hfoψ₂ hls.2.1
      have haeq := iha ha₁ ha₂ hls.2.2.1
      have hbtr := DkTerm.closeVar_injective_of_closedAt
        (HolideProofRule.translate_closedAt hb₁) (HolideProofRule.translate_closedAt hb₂)
        hls.2.2.2.2
      rw [hψeq, haeq, ihb hb₁ hb₂ hbtr]
    | assume _ => exact (dkApps_ne_fvar (by simp) heq).elim
    | _ => exact (by cases (dkApps_const_inj heq).1)

/-- Syntactic image of well-formed binder-free Holide 2 proof rules inside Dedukti terms. -/
@[expose] def HolideProofImage (sig : Signature) (ctx : TyCtx) : Set DkTerm :=
  { t | ∃ d : HolideProofRule, d.WellFormed sig ctx ∧ d.translate = t }

/-- Encoding map from well-formed binder-free `HolideProofRule` trees onto `HolideProofImage`. -/
def holideRuleEncode (sig : Signature) (ctx : TyCtx)
    (d : { r : HolideProofRule // r.WellFormed sig ctx }) : HolideProofImage sig ctx :=
  ⟨d.1.translate, d.1, d.2, rfl⟩

/-- **Bijectivity of the Holide 2 Proof-Rule Translation**: `holideRuleEncode` is a bijection
between well-formed binder-free OpenTheory v6 proof-rule trees and their syntactic Dedukti image
(`main.tex:1297`). -/
theorem holideRuleEncode_bijective (sig : Signature) (ctx : TyCtx) :
    Function.Bijective (holideRuleEncode sig ctx) := by
  constructor
  · rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ heq
    have htr : d₁.translate = d₂.translate := congrArg Subtype.val heq
    exact Subtype.ext (HolideProofRule.translate_injective h₁ h₂ htr)
  · rintro ⟨t, d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩

end Papers.arxiv_2412_20947
