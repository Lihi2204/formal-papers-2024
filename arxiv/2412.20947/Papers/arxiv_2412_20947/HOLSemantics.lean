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

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2412_20947.HOLSyntax
public import Papers.arxiv_2412_20947.OpenTheoryKernel

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Set-Theoretic Semantics, Soundness, and Consistency of OpenTheory v5 and v6

Provides standard set-theoretic (Henkin/full) HOL semantics for the polymorphic Higher Order Logic
and OpenTheory version 5 / version 6 kernels from Sections 1, 2, and 4.1 (`main.tex:1124-1175,
1257-1291`) of `arXiv:2412.20947` (*ProofCloud: A Proof Retrieval Engine for Verified Proofs in
Higher Order Logic* by Shuai Wang).

## Main definitions

- `Papers.arxiv_2412_20947.NonemptyType`: nonempty semantic domain for a HOL type.
- `Papers.arxiv_2412_20947.HOLModel`: parametric standard model of a HOL `Signature`
  interpreting `bool` as `Bool`, `arrow` as Lean function space, `eq` as semantic equality,
  `choice` as Hilbert choice, and validating registered constant and type-operator definitions.
- `Papers.arxiv_2412_20947.evalTy`, `Papers.arxiv_2412_20947.evalTm`: semantic evaluation
  of HOL types and well-typed HOL terms.
- `Papers.arxiv_2412_20947.standardModel`: unconditional concrete model of `Signature.base`.
- `Papers.arxiv_2412_20947.falseTerm`: Church's closed falsity formula `(λ x. x) = (λ x. x = x)`.

## Main results

- `Papers.arxiv_2412_20947.soundness_v5` and `Papers.arxiv_2412_20947.soundness_v6`:
  every OpenTheory v5 or v6 derivation is semantically valid in every `HOLModel`.
- `Papers.arxiv_2412_20947.consistency_v5` and `Papers.arxiv_2412_20947.consistency_v6`:
  neither OpenTheory v5 nor OpenTheory v6 proves Church's falsity `falseTerm` in `Signature.base`.
-/

public section

namespace Papers.arxiv_2412_20947

/-- A nonempty Lean type serving as the semantic domain of a HOL type. -/
structure NonemptyType : Type 1 where
  /-- Underlying carrier type. -/
  carrier : Type
  /-- Distinguished inhabitant witnessing non-emptiness. -/
  default : carrier

/-- Assignment mapping each polymorphic HOL type variable to a nonempty semantic domain. -/
abbrev TyVal : Type 1 := TyVar → NonemptyType

/-- Interpretation of custom HOL type operators. -/
abbrev TyOpInterp : Type 1 := String → Nat → List NonemptyType → NonemptyType

mutual
  /-- Evaluate a HOL type `A` into a nonempty Lean type given custom operator semantics
  `interpTyOp` and type-variable assignment `τ`. -/
  @[expose] def evalTy (interpTyOp : TyOpInterp) (τ : TyVal) : Ty → NonemptyType
    | .var α => τ α
    | .app .bool [] => ⟨Bool, false⟩
    | .app .arrow [A, B] =>
      let dA := evalTy interpTyOp τ A
      let dB := evalTy interpTyOp τ B
      ⟨dA.carrier → dB.carrier, fun _ => dB.default⟩
    | .app (.custom name arity) args => interpTyOp name arity (evalTyList interpTyOp τ args)
    | .app _ _ => ⟨Unit, ()⟩

  /-- List helper for `evalTy`. -/
  @[expose] def evalTyList (interpTyOp : TyOpInterp) (τ : TyVal) : List Ty → List NonemptyType
    | [] => []
    | a :: as => evalTy interpTyOp τ a :: evalTyList interpTyOp τ as
end

theorem evalTyList_eq_map (interpTyOp : TyOpInterp) (τ : TyVal) (args : List Ty) :
    evalTyList interpTyOp τ args = args.map (evalTy interpTyOp τ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [evalTyList, ih]

theorem evalTy_bool (interpTyOp : TyOpInterp) (τ : TyVal) :
    evalTy interpTyOp τ Ty.bool = ⟨Bool, false⟩ := rfl

theorem evalTy_arrow (interpTyOp : TyOpInterp) (τ : TyVal) (A B : Ty) :
    evalTy interpTyOp τ (Ty.arrow A B) =
      ⟨(evalTy interpTyOp τ A).carrier → (evalTy interpTyOp τ B).carrier,
        fun _ => (evalTy interpTyOp τ B).default⟩ := rfl

/-- Push a type substitution `θ` into a type-variable assignment `τ`. -/
@[expose] def TyVal.subst (interpTyOp : TyOpInterp) (τ : TyVal) (θ : List (TyVar × Ty)) : TyVal :=
  fun α => evalTy interpTyOp τ ((Ty.var α).subst θ)

/-- Evaluating a substituted HOL type `A[θ]` equals evaluating `A` under the pushed assignment. -/
theorem evalTy_subst (interpTyOp : TyOpInterp) (τ : TyVal) (θ : List (TyVar × Ty)) (A : Ty) :
    evalTy interpTyOp τ (A.subst θ) = evalTy interpTyOp (TyVal.subst interpTyOp τ θ) A := by
  refine Ty.ind (P := fun T =>
    evalTy interpTyOp τ (T.subst θ) = evalTy interpTyOp (TyVal.subst interpTyOp τ θ) T) ?_ ?_ A
  · intro α
    rfl
  · intro op args ih
    rw [Ty.subst_app]
    cases op with
    | bool =>
      cases args with
      | nil => rfl
      | cons _ _ => rfl
    | arrow =>
      cases args with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          cases rest' with
          | nil =>
            have ha := ih a (by simp)
            have hb := ih b (by simp)
            simp only [List.map_cons, List.map_nil, evalTy]
            rw [ha, hb]
          | cons _ _ => rfl
    | custom name arity =>
      simp only [evalTy, evalTyList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left (fun x hx => ih x hx)

/-- Valuation assigning a semantic element of `(evalTy interpTyOp τ A).carrier` to every
variable/type pair `(x, A)`. -/
abbrev ValEnv (interpTyOp : TyOpInterp) (τ : TyVal) : Type :=
  ∀ (_ : VarId) (A : Ty), (evalTy interpTyOp τ A).carrier

/-- Default valuation assigning each variable the distinguished inhabitant of its type. -/
@[expose] def ValEnv.default (interpTyOp : TyOpInterp) (τ : TyVal) : ValEnv interpTyOp τ :=
  fun _ A => (evalTy interpTyOp τ A).default

/-- Update a term valuation at variable `x` and type `A` with value `v`. -/
@[expose] def ValEnv.update {interpTyOp : TyOpInterp} {τ : TyVal}
    (env : ValEnv interpTyOp τ) (x : VarId) (A : Ty) (v : (evalTy interpTyOp τ A).carrier) :
    ValEnv interpTyOp τ :=
  fun y B => if h : y = x ∧ B = A then h.2 ▸ v else env y B

theorem ValEnv.update_self {interpTyOp : TyOpInterp} {τ : TyVal}
    (env : ValEnv interpTyOp τ) (x : VarId) (A : Ty) (v : (evalTy interpTyOp τ A).carrier) :
    ValEnv.update env x A v x A = v := by
  simp [ValEnv.update]

theorem ValEnv.update_ne {interpTyOp : TyOpInterp} {τ : TyVal}
    (env : ValEnv interpTyOp τ) {x y : VarId} (A B : Ty) (v : (evalTy interpTyOp τ A).carrier)
    (h : y ≠ x) : ValEnv.update env x A v y B = env y B := by
  simp [ValEnv.update, h]

/-- Semantic interpretation of built-in equality `(= : A → A → bool)` using classical decidability.
-/
noncomputable def semEq {interpTyOp : TyOpInterp} {τ : TyVal} (A : Ty) :
    (evalTy interpTyOp τ (Ty.eqTy A)).carrier := by
  classical
  exact fun x y => decide (x = y)

/-- Semantic interpretation of built-in Hilbert choice `(@ : (A → bool) → A)`. -/
noncomputable def semChoice {interpTyOp : TyOpInterp} {τ : TyVal} (A : Ty) :
    (evalTy interpTyOp τ (Ty.choiceTy A)).carrier := by
  classical
  exact fun p => if h : ∃ x, p x = true then Classical.choose h else (evalTy interpTyOp τ A).default

/-- Core semantic evaluation of a HOL term given custom constant semantics. -/
noncomputable def evalTmCore (sig : Signature) (interpTyOp : TyOpInterp)
    (interpConst : ∀ (τ : TyVal), ConstName → (A : Ty) → (evalTy interpTyOp τ A).carrier)
    (τ : TyVal) (ctx : TyCtx) (env : ValEnv interpTyOp τ) :
    (t : Tm) → (A : Ty) → (evalTy interpTyOp τ A).carrier
  | .var x, A => env x A
  | .const c B, A =>
    if h : B = A then h ▸ interpConst τ c B else (evalTy interpTyOp τ A).default
  | .abs x B body, A =>
    match A with
    | .app .arrow [B', C] =>
      if h : B = B' then
        fun v =>
          evalTmCore sig interpTyOp interpConst τ (TyCtx.extend ctx x B)
            (ValEnv.update env x B (h ▸ v)) body C
      else (evalTy interpTyOp τ (.app .arrow [B', C])).default
    | other => (evalTy interpTyOp τ other).default
  | .app f a, A => by
    classical
    exact if h : ∃ B, HasType sig ctx a B then
      let B := Classical.choose h
      (evalTmCore sig interpTyOp interpConst τ ctx env f (Ty.arrow B A))
        (evalTmCore sig interpTyOp interpConst τ ctx env a B)
    else (evalTy interpTyOp τ A).default

/-- A standard parametric HOL model of a `Signature` validating polymorphic equality, constant
definitions (`defineConst`), and nonempty type-operator definitions (`defineTypeOp`). -/
structure HOLModel (sig : Signature) : Type 1 where
  /-- Interpretation of custom type operators. -/
  interpTyOp : TyOpInterp
  /-- Interpretation of term constants at every type instance. -/
  interpConst : ∀ (τ : TyVal), ConstName → (A : Ty) → (evalTy interpTyOp τ A).carrier
  /-- Built-in polymorphic equality `=` denotes classical boolean equality. -/
  interpConst_eq : ∀ (τ : TyVal) (A : Ty),
    interpConst τ .eq (Ty.eqTy A) = semEq A
  /-- Parametricity of constant semantics under type substitution on valid constant instances. -/
  interpConst_subst : ∀ (τ : TyVal) (θ : List (TyVar × Ty)) (c : ConstName) (A : Ty),
    sig.HasConstType c A →
    HEq (interpConst τ c (A.subst θ)) (interpConst (TyVal.subst interpTyOp τ θ) c A)
  /-- Soundness of registered constant definitions `c = rhs`. -/
  constDef_sound : ∀ (d : ConstDef), d ∈ sig.constDefs →
    HasType sig TyCtx.empty d.rhs d.ty →
    ∀ (τ : TyVal),
      interpConst τ (.custom d.name) d.ty =
        evalTmCore sig interpTyOp interpConst τ TyCtx.empty (ValEnv.default interpTyOp τ) d.rhs d.ty
  /-- Soundness of registered type-operator definitions (`abs (rep a) = a` and
  `(rep (abs r) = r) = φ r`) whenever `φ` is semantically nonempty. -/
  typeOpDef_sound : ∀ (d : TypeOpDef), d ∈ sig.typeOpDefs →
    HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool) →
    ∀ (τ : TyVal),
      (∃ v : (evalTy interpTyOp τ d.repTy).carrier,
        evalTmCore sig interpTyOp interpConst τ TyCtx.empty (ValEnv.default interpTyOp τ)
          d.pred (Ty.arrow d.repTy Ty.bool) v = true) →
      (∀ a : (evalTy interpTyOp τ d.newTy).carrier,
        interpConst τ (.custom d.absName) d.absTy (interpConst τ (.custom d.repName) d.repTyFn a) =
          a) ∧
      (∀ r : (evalTy interpTyOp τ d.repTy).carrier,
        (interpConst τ (.custom d.repName) d.repTyFn
          (interpConst τ (.custom d.absName) d.absTy r) = r) ↔
        evalTmCore sig interpTyOp interpConst τ TyCtx.empty (ValEnv.default interpTyOp τ)
          d.pred (Ty.arrow d.repTy Ty.bool) r = true)

/-- Evaluate a HOL term inside a `HOLModel`. -/
noncomputable def evalTm {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) (t : Tm) (A : Ty) : (evalTy M.interpTyOp τ A).carrier :=
  evalTmCore sig M.interpTyOp M.interpConst τ ctx env t A

theorem evalTm_var {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) (x : VarId) (A : Ty) :
    evalTm M τ ctx env (.var x) A = env x A := by
  rw [evalTm, evalTmCore]

theorem evalTm_const {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) (c : ConstName) (A : Ty) :
    evalTm M τ ctx env (.const c A) A = M.interpConst τ c A := by
  simp [evalTm, evalTmCore]

theorem evalTm_abs {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) (x : VarId) (B C : Ty) (body : Tm) :
    evalTm M τ ctx env (.abs x B body) (Ty.arrow B C) =
      fun v => evalTm M τ (TyCtx.extend ctx x B) (ValEnv.update env x B v) body C := by
  simp only [evalTm, evalTmCore, ↓reduceDIte]
  rfl

theorem evalTm_app {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) {f a : Tm} {B C : Ty} (ha : HasType sig ctx a B) :
    evalTm M τ ctx env (.app f a) C =
      (evalTm M τ ctx env f (Ty.arrow B C)) (evalTm M τ ctx env a B) := by
  classical
  have hex : ∃ B', HasType sig ctx a B' := ⟨B, ha⟩
  have hB : Classical.choose hex = B := HasType.unique (Classical.choose_spec hex) ha
  simp only [evalTm, evalTmCore, hex, ↓reduceDIte]
  cases hB
  rfl

theorem evalTm_eqTm {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) {A : Ty} {s t : Tm}
    (hs : HasType sig ctx s A) (ht : HasType sig ctx t A) :
    evalTm M τ ctx env (Tm.eqTm A s t) Ty.bool =
      @decide (evalTm M τ ctx env s A = evalTm M τ ctx env t A) (Classical.propDecidable _) := by
  rw [evalTm_app M τ ctx env ht, evalTm_app M τ ctx env hs, evalTm_const, M.interpConst_eq]
  rfl

theorem evalTm_eqTm_eq_true_iff {sig : Signature} (M : HOLModel sig) (τ : TyVal) (ctx : TyCtx)
    (env : ValEnv M.interpTyOp τ) {A : Ty} {s t : Tm}
    (hs : HasType sig ctx s A) (ht : HasType sig ctx t A) :
    evalTm M τ ctx env (Tm.eqTm A s t) Ty.bool = true ↔
      evalTm M τ ctx env s A = evalTm M τ ctx env t A := by
  classical
  rw [evalTm_eqTm M τ ctx env hs ht]
  exact decide_eq_true_iff

/-- Evaluation depends only on context and valuation bindings of free variables. -/
theorem evalTm_congr {sig : Signature} (M : HOLModel sig) (τ : TyVal)
    {ctx₁ ctx₂ : TyCtx} {env₁ env₂ : ValEnv M.interpTyOp τ} {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A)
    (hctx : ∀ x ∈ t.fv, ctx₁ x = ctx₂ x)
    (henv : ∀ x ∈ t.fv, ∀ B, ctx₁ x = some B → env₁ x B = env₂ x B) :
    evalTm M τ ctx₁ env₁ t A = evalTm M τ ctx₂ env₂ t A := by
  induction ht generalizing ctx₂ env₁ env₂ with
  | @var _ x B hx _ =>
    exact henv x (by simp) B hx
  | const _ =>
    simp [evalTm_const]
  | @abs _ x B C body _ _ ih =>
    rw [evalTm_abs, evalTm_abs]
    funext v
    refine ih ?_ ?_
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [TyCtx.extend_apply, hyx, ↓reduceIte]
        exact hctx y (by simp [hyx, hy])
    · intro y hy D hD
      by_cases hyx : y = x
      · subst hyx
        simp only [TyCtx.extend_self, Option.some.injEq] at hD
        subst hD
        simp [ValEnv.update_self]
      · simp only [TyCtx.extend_ne _ _ hyx] at hD
        simp only [ValEnv.update_ne _ _ _ _ hyx]
        exact henv y (by simp [hyx, hy]) D hD
  | @app ctx' f a B C hf ha ihf iha =>
    have ha₂ : HasType sig ctx₂ a B :=
      ha.congr_ctx (fun x hx => hctx x (by simp [hx]))
    rw [evalTm_app M τ ctx' env₁ ha, evalTm_app M τ ctx₂ env₂ ha₂]
    rw [ihf (fun x hx => hctx x (by simp [hx])) (fun x hx => henv x (by simp [hx])),
      iha (fun x hx => hctx x (by simp [hx])) (fun x hx => henv x (by simp [hx]))]

private theorem evalTm_renameVar {sig : Signature} (M : HOLModel sig) (τ : TyVal)
    {ctx₁ ctx₂ : TyCtx} {env₁ env₂ : ValEnv M.interpTyOp τ} {x y : VarId} {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A) (hy : y ∉ t.allVars)
    (hctx : ∀ z ∈ t.fv, ctx₁ z = ctx₂ (if z = x then y else z))
    (henv : ∀ z ∈ t.fv, ∀ B, ctx₁ z = some B → env₁ z B = env₂ (if z = x then y else z) B) :
    evalTm M τ ctx₁ env₁ t A = evalTm M τ ctx₂ env₂ (t.renameVar x y) A := by
  induction ht generalizing ctx₂ env₁ env₂ with
  | @var _ z B hz _ =>
    have hze := henv z (by simp) B hz
    rw [Tm.renameVar_var]
    by_cases hzx : z = x
    · subst hzx
      simpa [evalTm_var] using hze
    · simp only [beq_iff_eq, hzx, ↓reduceIte, evalTm_var]
      simpa [hzx] using hze
  | const _ => simp [evalTm_const]
  | @abs _ z B C body _ hbody ih =>
    simp only [Tm.allVars_abs, Finset.mem_insert, not_or] at hy
    rw [Tm.renameVar_abs]
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte, evalTm_abs]
      funext v
      refine evalTm_congr M τ hbody ?_ ?_
      · intro w hw
        by_cases hwz : w = z
        · subst hwz; simp
        · simp only [TyCtx.extend_apply, hwz, ↓reduceIte]
          simpa [hwz] using hctx w (by simp [hwz, hw])
      · intro w hw D hD
        by_cases hwz : w = z
        · subst hwz
          simp only [TyCtx.extend_self, Option.some.injEq] at hD
          subst hD
          simp [ValEnv.update_self]
        · simp only [TyCtx.extend_ne _ _ hwz] at hD
          simp only [ValEnv.update_ne _ _ _ _ hwz]
          simpa [hwz] using henv w (by simp [hwz, hw]) D hD
    · simp only [beq_iff_eq, hzx, ↓reduceIte, evalTm_abs]
      funext v
      refine ih hy.2 ?_ ?_
      · intro w hw
        by_cases hwz : w = z
        · subst hwz
          simp [hzx]
        · simp only [TyCtx.extend_ne _ _ hwz]
          have hwc := hctx w (by simp [hwz, hw])
          by_cases hwx : w = x
          · subst hwx
            simpa [TyCtx.extend_apply, hy.1] using hwc
          · simpa [TyCtx.extend_apply, hwx, hwz] using hwc
      · intro w hw D hD
        by_cases hwz : w = z
        · subst hwz
          simp only [TyCtx.extend_self, Option.some.injEq] at hD
          subst hD
          simp [ValEnv.update_self, hzx]
        · simp only [TyCtx.extend_ne _ _ hwz] at hD
          have hwe := henv w (by simp [hwz, hw]) D hD
          by_cases hwx : w = x
          · subst hwx
            simpa [ValEnv.update_ne _ _ _ _ hy.1, ValEnv.update_ne _ _ _ _ hwz] using hwe
          · simpa [ValEnv.update_ne _ _ _ _ hwz, hwx] using hwe
  | @app ctx' f a B C hf ha ihf iha =>
    simp only [Tm.allVars_app, Finset.mem_union, not_or] at hy
    have ha' : HasType sig ctx₂ (a.renameVar x y) B :=
      ha.renameVar hy.2 (fun z hz => hctx z (by simp [hz]))
    rw [Tm.renameVar_app, evalTm_app M τ ctx' env₁ ha, evalTm_app M τ ctx₂ env₂ ha']
    rw [ihf hy.1 (fun z hz => hctx z (by simp [hz])) (fun z hz => henv z (by simp [hz])),
      iha hy.2 (fun z hz => hctx z (by simp [hz])) (fun z hz => henv z (by simp [hz]))]

/-- Semantic substitution lemma for type substitution `t.substTy θ`. -/
theorem evalTm_substTy {sig : Signature} (M : HOLModel sig) (τ : TyVal)
    {θ : List (TyVar × Ty)} (hθ : TySubstWF θ)
    {ctx₁ : TyCtx} {env₁ : ValEnv M.interpTyOp (TyVal.subst M.interpTyOp τ θ)}
    {env₂ : ValEnv M.interpTyOp τ} {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A)
    (henv : ∀ x ∈ t.fv, ∀ B, ctx₁ x = some B →
      HEq (env₂ x (B.subst θ)) (env₁ x B)) :
    HEq (evalTm M τ (TyCtx.subst θ ctx₁) env₂ (t.substTy θ) (A.subst θ))
        (evalTm M (TyVal.subst M.interpTyOp τ θ) ctx₁ env₁ t A) := by
  induction ht generalizing env₁ env₂ with
  | @var _ x B hx _ =>
    simpa [Tm.substTy_var, evalTm_var] using henv x (by simp) B hx
  | @const _ c B hc =>
    simp only [Tm.substTy_const, evalTm_const]
    exact M.interpConst_subst τ θ c B hc
  | @abs _ x B C body _ hbody ih =>
    rw [Tm.substTy_abs, Ty.subst_arrow, evalTm_abs, evalTm_abs]
    have hBty : (evalTy M.interpTyOp τ (B.subst θ)).carrier =
        (evalTy M.interpTyOp (TyVal.subst M.interpTyOp τ θ) B).carrier :=
      congrArg NonemptyType.carrier (evalTy_subst M.interpTyOp τ θ B)
    refine Function.hfunext hBty fun v₂ v₁ hv => ?_
    rw [← TyCtx.subst_extend]
    refine ih ?_
    intro y hy D hD
    by_cases hyx : y = x
    · subst hyx
      simp only [TyCtx.extend_self, Option.some.injEq] at hD
      subst hD
      simpa [ValEnv.update_self] using hv
    · simp only [TyCtx.extend_ne _ _ hyx] at hD
      simp only [ValEnv.update_ne _ _ _ _ hyx]
      exact henv y (by simp [hyx, hy]) D hD
  | @app ctx' f a B C hf ha ihf iha =>
    have ha' : HasType sig (TyCtx.subst θ ctx') (a.substTy θ) (B.subst θ) := ha.substTy hθ
    rw [Tm.substTy_app, evalTm_app M τ (TyCtx.subst θ ctx') env₂ ha',
      evalTm_app M (TyVal.subst M.interpTyOp τ θ) ctx' env₁ ha]
    have hf_heq := ihf (fun x hx => henv x (by simp [hx]))
    rw [Ty.subst_arrow] at hf_heq
    have ha_heq := iha (fun x hx => henv x (by simp [hx]))
    have hBty : (evalTy M.interpTyOp τ (B.subst θ)).carrier =
        (evalTy M.interpTyOp (TyVal.subst M.interpTyOp τ θ) B).carrier :=
      congrArg NonemptyType.carrier (evalTy_subst M.interpTyOp τ θ B)
    have hCty : (evalTy M.interpTyOp τ (C.subst θ)).carrier =
        (evalTy M.interpTyOp (TyVal.subst M.interpTyOp τ θ) C).carrier :=
      congrArg NonemptyType.carrier (evalTy_subst M.interpTyOp τ θ C)
    exact congr_heq_app hBty hCty hf_heq ha_heq
where
  congr_heq_app {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
      {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {x₁ : α₁} {x₂ : α₂}
      (hf : HEq f₁ f₂) (hx : HEq x₁ x₂) : HEq (f₁ x₁) (f₂ x₂) := by
    subst hα; subst hβ
    cases eq_of_heq hf
    cases eq_of_heq hx
    rfl

private theorem lookup_mem_of_some_sem {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      have hk : k = hd.1 := beq_iff_eq.mp heq
      have hv : hd.2 = v := Option.some.inj h
      subst hk; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd (ih h)

private theorem lookup_filter_ne_sem (ρ : List (VarId × Tm)) (x y : VarId) (h : y ≠ x) :
    (ρ.filter (fun p => p.1 != x)).lookup y = ρ.lookup y := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      have hne : (y == k) = false := beq_false_of_ne h
      simp [List.lookup, hne, ih]
    · have hbne : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [List.filter_cons, hbne, ↓reduceIte, List.lookup]
      by_cases hyk : y = k
      · subst hyk; simp
      · have hne : (y == k) = false := beq_false_of_ne hyk
        simp [hne, ih]

private theorem lookup_filter_eq_sem (ρ : List (VarId × Tm)) (x : VarId) :
    (ρ.filter (fun p => p.1 != x)).lookup x = none := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      simp [ih]
    · have hbne : (k != x) = true := bne_iff_ne.mpr hkx
      have hne : (x == k) = false := beq_false_of_ne (Ne.symm hkx)
      simp [hbne, List.lookup, hne, ih]

/-- Semantic substitution lemma for capture-avoiding simultaneous term substitution `t.substTm ρ`.
-/
theorem evalTm_substTm {sig : Signature} (M : HOLModel sig) (τ : TyVal)
    {ctx₁ ctx₂ : TyCtx} {env₁ env₂ : ValEnv M.interpTyOp τ} {ρ : List (VarId × Tm)}
    {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A)
    (hρ : ∀ x ∈ t.fv, ∀ B, ctx₁ x = some B → B.WellFormed →
      HasType sig ctx₂ ((ρ.lookup x).getD (.var x)) B)
    (henv : ∀ x ∈ t.fv, ∀ B, ctx₁ x = some B →
      evalTm M τ ctx₂ env₂ ((ρ.lookup x).getD (.var x)) B = env₁ x B) :
    evalTm M τ ctx₂ env₂ (t.substTm ρ) A = evalTm M τ ctx₁ env₁ t A := by
  generalize hn : t.size = n
  induction n using Nat.strongRecOn generalizing t ctx₁ ctx₂ env₁ env₂ ρ A with
  | ind n ih =>
    cases ht with
    | @var _ x _ hx _ =>
      rw [Tm.substTm_var, evalTm_var]
      exact henv x (by simp) A hx
    | const _ =>
      rw [Tm.substTm_const]
      simp [evalTm_const]
    | @app _ f a B C hf ha =>
      rw [Tm.substTm_app]
      have hfsize : f.size < n := by rw [← hn]; simp; omega
      have hasize : a.size < n := by rw [← hn]; simp; omega
      have ha' : HasType sig ctx₂ (a.substTm ρ) B :=
        ha.substTm (fun x hx => hρ x (by simp [hx]))
      rw [evalTm_app M τ ctx₂ env₂ ha', evalTm_app M τ ctx₁ env₁ ha]
      rw [ih f.size hfsize hf (fun x hx => hρ x (by simp [hx]))
          (fun x hx => henv x (by simp [hx])) rfl,
        ih a.size hasize ha (fun x hx => hρ x (by simp [hx]))
          (fun x hx => henv x (by simp [hx])) rfl]
    | @abs _ x B C body hB hbody =>
      rw [Tm.substTm_abs]
      dsimp only
      set ρ' := ρ.filter (fun p => p.1 != x)
      have hbsize : body.size < n := by rw [← hn]; simp
      split
      · set x' := 1 + max body.maxVar (tmMapMaxVar ρ')
        have hx'body : x' ∉ body.allVars := Tm.not_mem_allVars_of_gt_maxVar (by omega)
        have hx'gt : tmMapMaxVar ρ' < x' := by omega
        have hbody' : HasType sig (TyCtx.extend ctx₁ x' B) (body.renameVar x x') C := by
          refine hbody.renameVar hx'body ?_
          intro z hz
          by_cases hzx : z = x
          · subst hzx; simp
          · have hzx' : z ≠ x' := fun heq => hx'body (heq ▸ Tm.fv_subset_allVars body hz)
            simp [TyCtx.extend_apply, hzx, hzx']
        rw [evalTm_abs, evalTm_abs]
        funext v
        have hstep1 := ih (body.renameVar x x').size (by rw [Tm.size_renameVar]; exact hbsize)
          (ctx₁ := TyCtx.extend ctx₁ x' B) (ctx₂ := TyCtx.extend ctx₂ x' B)
          (env₁ := ValEnv.update env₁ x' B v) (env₂ := ValEnv.update env₂ x' B v)
          (ρ := ρ') hbody' ?_ ?_ rfl
        · rw [hstep1]
          symm
          refine evalTm_renameVar M τ hbody hx'body ?_ ?_
          · intro z hz
            by_cases hzx : z = x
            · subst hzx; simp
            · have hzx' : z ≠ x' := fun heq => hx'body (heq ▸ Tm.fv_subset_allVars body hz)
              simp [TyCtx.extend_apply, hzx, hzx']
          · intro z hz D hD
            by_cases hzx : z = x
            · subst hzx
              simp only [TyCtx.extend_self, Option.some.injEq] at hD
              subst hD
              simp [ValEnv.update_self]
            · have hzx' : z ≠ x' := fun heq => hx'body (heq ▸ Tm.fv_subset_allVars body hz)
              simp [ValEnv.update_ne _ _ _ _ hzx, ValEnv.update_ne _ _ _ _ hzx', hzx]
        · intro z hz D hD hDwf
          by_cases hzx' : z = x'
          · rw [hzx'] at hD ⊢
            simp only [TyCtx.extend_self, Option.some.injEq] at hD
            subst hD
            have hnone : ρ'.lookup x' = none := by
              cases hlook : ρ'.lookup x' with
              | none => rfl
              | some u =>
                have hkle := key_le_tmMapMaxVar_of_mem (lookup_mem_of_some_sem hlook)
                exact absurd hx'gt (Nat.not_lt_of_ge hkle)
            rw [hnone]
            exact .var (TyCtx.extend_self ctx₂ x' B) hB
          · simp only [TyCtx.extend_ne _ _ hzx'] at hD
            rcases Tm.mem_fv_renameVar hz with ⟨heq, _⟩ | ⟨hzx, hzb⟩
            · exact absurd heq hzx'
            have hlook := lookup_filter_ne_sem ρ x z hzx
            rw [hlook]
            have hbase := hρ z (by simp [hzx, hzb]) D hD hDwf
            refine hbase.congr_ctx ?_
            intro w hw
            have hwx' : w ≠ x' := by
              intro heq; rw [heq] at hw
              cases hlu : ρ.lookup z with
              | none =>
                simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
                exact hzx' hw.symm
              | some u =>
                simp only [hlu, Option.getD_some] at hw
                have hmem : (z, u) ∈ ρ' := by
                  rw [← hlook] at hlu
                  exact lookup_mem_of_some_sem hlu
                have hle := le_tmMapMaxVar_of_mem hmem
                have hwle := Tm.le_maxVar_of_mem_allVars (Tm.fv_subset_allVars u hw)
                exact absurd hx'gt (Nat.not_lt_of_ge (le_trans hwle hle))
            simp [TyCtx.extend_apply, hwx']
        · intro z hz D hD
          by_cases hzx' : z = x'
          · rw [hzx'] at hD ⊢
            simp only [TyCtx.extend_self, Option.some.injEq] at hD
            subst hD
            have hnone : ρ'.lookup x' = none := by
              cases hlook : ρ'.lookup x' with
              | none => rfl
              | some u =>
                have hkle := key_le_tmMapMaxVar_of_mem (lookup_mem_of_some_sem hlook)
                exact absurd hx'gt (Nat.not_lt_of_ge hkle)
            rw [hnone]
            simp [evalTm_var, ValEnv.update_self]
          · simp only [TyCtx.extend_ne _ _ hzx'] at hD
            rcases Tm.mem_fv_renameVar hz with ⟨heq, _⟩ | ⟨hzx, hzb⟩
            · exact absurd heq hzx'
            have hlook := lookup_filter_ne_sem ρ x z hzx
            rw [hlook]
            have hDwf : D.WellFormed :=
              hasType_fv_wellFormed hbody hzb (by simpa [TyCtx.extend_apply, hzx] using hD)
            have hbase := hρ z (by simp [hzx, hzb]) D hD hDwf
            have hfresh : ∀ w ∈ ((ρ.lookup z).getD (.var z)).fv, w ≠ x' := by
              intro w hw heq
              rw [heq] at hw
              cases hlu : ρ.lookup z with
              | none =>
                simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
                exact hzx' hw.symm
              | some u =>
                simp only [hlu, Option.getD_some] at hw
                have hmem : (z, u) ∈ ρ' := by
                  rw [← hlook] at hlu
                  exact lookup_mem_of_some_sem hlu
                have hle := le_tmMapMaxVar_of_mem hmem
                have hwle := Tm.le_maxVar_of_mem_allVars (Tm.fv_subset_allVars u hw)
                exact absurd hx'gt (Nat.not_lt_of_ge (le_trans hwle hle))
            have heq_eval :
                evalTm M τ (TyCtx.extend ctx₂ x' B) (ValEnv.update env₂ x' B v)
                  ((ρ.lookup z).getD (.var z)) D =
                evalTm M τ ctx₂ env₂ ((ρ.lookup z).getD (.var z)) D := by
              symm
              refine evalTm_congr M τ hbase ?_ ?_
              · intro w hw
                simp [TyCtx.extend_apply, hfresh w hw]
              · intro w hw E _
                simp [ValEnv.update_ne _ _ _ _ (hfresh w hw)]
            rw [heq_eval, ValEnv.update_ne _ _ _ _ hzx']
            exact henv z (by simp [hzx, hzb]) D hD
      · rename_i hnocap
        rw [evalTm_abs, evalTm_abs]
        funext v
        refine ih body.size hbsize hbody ?_ ?_ rfl
        · intro z hz D hD hDwf
          by_cases hzx : z = x
          · subst hzx
            simp only [TyCtx.extend_self, Option.some.injEq] at hD
            subst hD
            rw [lookup_filter_eq_sem]
            exact .var (TyCtx.extend_self ctx₂ z B) hB
          · simp only [TyCtx.extend_ne _ _ hzx] at hD
            have hlook := lookup_filter_ne_sem ρ x z hzx
            rw [hlook]
            have hbase := hρ z (by simp [hzx, hz]) D hD hDwf
            refine hbase.congr_ctx ?_
            intro w hw
            have hwx : w ≠ x := by
              intro heq; rw [heq] at hw
              cases hlu : ρ.lookup z with
              | none =>
                simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
                exact hzx hw.symm
              | some u =>
                simp only [hlu, Option.getD_some] at hw
                have hmem : (z, u) ∈ ρ' := by
                  rw [← hlook] at hlu
                  exact lookup_mem_of_some_sem hlu
                have hcap := capturedBy_eq_true_of_mem hmem (Finset.mem_erase.mpr ⟨hzx, hz⟩) hw
                exact hnocap hcap
            simp [TyCtx.extend_apply, hwx]
        · intro z hz D hD
          by_cases hzx : z = x
          · subst hzx
            simp only [TyCtx.extend_self, Option.some.injEq] at hD
            subst hD
            rw [lookup_filter_eq_sem]
            simp [evalTm_var, ValEnv.update_self]
          · simp only [TyCtx.extend_ne _ _ hzx] at hD
            have hlook := lookup_filter_ne_sem ρ x z hzx
            rw [hlook]
            have hDwf : D.WellFormed :=
              hasType_fv_wellFormed hbody hz (by simpa [TyCtx.extend_apply, hzx] using hD)
            have hbase := hρ z (by simp [hzx, hz]) D hD hDwf
            have hfresh : ∀ w ∈ ((ρ.lookup z).getD (.var z)).fv, w ≠ x := by
              intro w hw heq
              rw [heq] at hw
              cases hlu : ρ.lookup z with
              | none =>
                simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
                exact hzx hw.symm
              | some u =>
                simp only [hlu, Option.getD_some] at hw
                have hmem : (z, u) ∈ ρ' := by
                  rw [← hlook] at hlu
                  exact lookup_mem_of_some_sem hlu
                have hcap := capturedBy_eq_true_of_mem hmem (Finset.mem_erase.mpr ⟨hzx, hz⟩) hw
                exact hnocap hcap
            have heq_eval :
                evalTm M τ (TyCtx.extend ctx₂ x B) (ValEnv.update env₂ x B v)
                  ((ρ.lookup z).getD (.var z)) D =
                evalTm M τ ctx₂ env₂ ((ρ.lookup z).getD (.var z)) D := by
              symm
              refine evalTm_congr M τ hbase ?_ ?_
              · intro w hw
                simp [TyCtx.extend_apply, hfresh w hw]
              · intro w hw E _
                simp [ValEnv.update_ne _ _ _ _ (hfresh w hw)]
            rw [heq_eval, ValEnv.update_ne _ _ _ _ hzx]
            exact henv z (by simp [hzx, hz]) D hD
where
  hasType_fv_wellFormed {ctx : TyCtx} {t : Tm} {A : Ty} (ht : HasType sig ctx t A)
      {z : VarId} (hz : z ∈ t.fv) {D : Ty} (hD : ctx z = some D) : D.WellFormed := by
    induction ht with
    | var hx hAwf =>
      simp only [Tm.fv_var, Finset.mem_singleton] at hz
      subst hz
      have := Option.some.inj (hx.symm.trans hD)
      subst this
      exact hAwf
    | const _ => simp at hz
    | @abs _ x B _ body _ _ ih =>
      simp only [Tm.fv_abs, Finset.mem_erase] at hz
      exact ih hz.2 (by simpa [TyCtx.extend_apply, hz.1] using hD)
    | app _ _ ihf iha =>
      simp only [Tm.fv_app, Finset.mem_union] at hz
      rcases hz with h | h
      · exact ihf h hD
      · exact iha h hD

/-- Semantic substitution lemma for single-variable substitution `t[u/v]` (used for `betaConv`). -/
theorem evalTm_substSingle {sig : Signature} (M : HOLModel sig) (τ : TyVal)
    {ctx : TyCtx} {env : ValEnv M.interpTyOp τ} {v : VarId} {A B : Ty} {u t : Tm}
    (ht : HasType sig (TyCtx.extend ctx v A) t B) (hu : HasType sig ctx u A) :
    evalTm M τ ctx env (t.substSingle v u) B =
      evalTm M τ (TyCtx.extend ctx v A) (ValEnv.update env v A (evalTm M τ ctx env u A)) t B := by
  refine evalTm_substTm M τ ht ?_ ?_
  · intro x _ C hx hCwf
    by_cases hxv : x = v
    · subst hxv
      simp only [TyCtx.extend_self, Option.some.injEq] at hx
      subst hx
      simpa [List.lookup] using hu
    · simp only [TyCtx.extend_ne _ _ hxv] at hx
      have hne : (x == v) = false := beq_false_of_ne hxv
      simp only [List.lookup, hne, Option.getD_none]
      exact .var hx hCwf
  · intro x _ C hx
    by_cases hxv : x = v
    · subst hxv
      simp only [TyCtx.extend_self, Option.some.injEq] at hx
      subst hx
      simp [List.lookup, ValEnv.update_self]
    · simp only [TyCtx.extend_ne _ _ hxv] at hx
      have hne : (x == v) = false := beq_false_of_ne hxv
      simp [List.lookup, hne, evalTm_var, ValEnv.update_ne _ _ _ _ hxv]

/-- **Semantic Soundness of OpenTheory v5**: every sequent derivable in the OpenTheory version 5
logic kernel (Table 1, `main.tex:1159-1172`) is true in every standard `HOLModel`. -/
theorem soundness_v5 {sig : Signature} (M : HOLModel sig) {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV5 sig ctx Γ φ) :
    ∀ (τ : TyVal) (env : ValEnv M.interpTyOp τ),
      (∀ γ ∈ Γ, evalTm M τ ctx env γ Ty.bool = true) →
      evalTm M τ ctx env φ Ty.bool = true := by
  induction d with
  | @refl ctx' _ _ ht =>
    intro τ env _
    exact (evalTm_eqTm_eq_true_iff M τ ctx' env ht ht).mpr rfl
  | assume _ =>
    intro τ env hΓ
    exact hΓ _ (Finset.mem_singleton_self _)
  | @eqMp ctx Γ Δ φ ψ d₁ d₂ ih₁ ih₂ =>
    intro τ env hU
    have hφ : evalTm M τ ctx env φ Ty.bool = true :=
      ih₁ τ env (fun γ hγ => hU γ (Finset.mem_union_right _ hγ))
    have hEq : evalTm M τ ctx env (Tm.eqTm Ty.bool φ ψ) Ty.bool = true :=
      ih₂ τ env (fun γ hγ => hU γ (Finset.mem_union_left _ hγ))
    rcases d₂.wellTyped.2.eqTm_inv with ⟨_, hφt, hψt⟩
    have hval := (evalTm_eqTm_eq_true_iff M τ ctx env hφt hψt).mp hEq
    exact hval ▸ hφ
  | @absThm ctx Γ v A B t u hA hfv d ih =>
    intro τ env hΓ
    rcases d.wellTyped.2.eqTm_inv with ⟨_, ht, hu⟩
    rw [evalTm_eqTm_eq_true_iff M τ ctx env (.abs hA ht) (.abs hA hu), evalTm_abs, evalTm_abs]
    funext val
    have hΓ' : ∀ γ ∈ Γ, evalTm M τ (TyCtx.extend ctx v A) (ValEnv.update env v A val) γ Ty.bool =
        true := by
      intro γ hγ
      have hγt : HasType sig (TyCtx.extend ctx v A) γ Ty.bool := d.wellTyped.1 γ hγ
      have heq := evalTm_congr M τ hγt (ctx₂ := ctx) (env₁ := ValEnv.update env v A val)
        (env₂ := env)
        (fun x hx => TyCtx.extend_ne ctx A (fun heq => hfv γ hγ (heq ▸ hx)))
        (fun x hx _ _ => ValEnv.update_ne env A _ val (fun heq => hfv γ hγ (heq ▸ hx)))
      rw [heq]
      exact hΓ γ hγ
    exact (evalTm_eqTm_eq_true_iff M τ (TyCtx.extend ctx v A) (ValEnv.update env v A val) ht hu).mp
      (ih τ (ValEnv.update env v A val) hΓ')
  | @appThm ctx Γ Δ A B f g x y d₁ d₂ ih₁ ih₂ =>
    intro τ env hU
    rcases d₁.wellTyped.2.eqTm_inv with ⟨_, hf, hg⟩
    rcases d₂.wellTyped.2.eqTm_inv with ⟨_, hx, hy⟩
    have hfg := (evalTm_eqTm_eq_true_iff M τ ctx env hf hg).mp
      (ih₁ τ env (fun γ hγ => hU γ (Finset.mem_union_left _ hγ)))
    have hxy := (evalTm_eqTm_eq_true_iff M τ ctx env hx hy).mp
      (ih₂ τ env (fun γ hγ => hU γ (Finset.mem_union_right _ hγ)))
    rw [evalTm_eqTm_eq_true_iff M τ ctx env (.app hf hx) (.app hg hy),
      evalTm_app M τ ctx env hx, evalTm_app M τ ctx env hy, hfg, hxy]
  | @deductAntisym ctx Γ Δ φ ψ d₁ d₂ ih₁ ih₂ =>
    intro τ env hU
    have hφt := d₁.wellTyped.2
    have hψt := d₂.wellTyped.2
    rw [evalTm_eqTm_eq_true_iff M τ ctx env hφt hψt]
    cases hφ : evalTm M τ ctx env φ Ty.bool with
    | true =>
      symm
      refine ih₂ τ env fun δ hδ => ?_
      by_cases hδφ : δ = φ
      · subst hδφ; exact hφ
      · exact hU δ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hδφ, hδ⟩))
    | false =>
      cases hψ : evalTm M τ ctx env ψ Ty.bool with
      | false => rfl
      | true =>
        have hcontra : evalTm M τ ctx env φ Ty.bool = true := by
          refine ih₁ τ env fun γ hγ => ?_
          by_cases hγψ : γ = ψ
          · subst hγψ; exact hψ
          · exact hU γ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hγψ, hγ⟩))
        rw [hφ] at hcontra
        exact hcontra
  | @subst ctx₁ ctx₂ Γ φ σ hσ d ih =>
    intro τ env₂ hΓσ
    let τ' := TyVal.subst M.interpTyOp τ σ.tyMap
    let env₁ : ValEnv M.interpTyOp τ' := fun x B =>
      cast (congrArg NonemptyType.carrier (evalTy_subst M.interpTyOp τ σ.tyMap B))
        (evalTm M τ ctx₂ env₂ ((σ.tmMap.lookup x).getD (.var x)) (B.subst σ.tyMap))
    have henv_mid : ∀ (t : Tm) (A : Ty), HasType sig ctx₁ t A →
        HEq (evalTm M τ ctx₂ env₂ (t.subst σ) (A.subst σ.tyMap))
            (evalTm M τ' ctx₁ env₁ t A) := by
      intro t A ht
      let envMid : ValEnv M.interpTyOp τ := fun x B =>
        evalTm M τ ctx₂ env₂ ((σ.tmMap.lookup x).getD (.var x)) B
      have h1 : evalTm M τ ctx₂ env₂ ((t.substTy σ.tyMap).substTm σ.tmMap) (A.subst σ.tyMap) =
          evalTm M τ (TyCtx.subst σ.tyMap ctx₁) envMid (t.substTy σ.tyMap) (A.subst σ.tyMap) :=
        evalTm_substTm M τ (ht.substTy hσ.1) (fun x _ B hx hB => hσ.2 x B hx hB)
          (fun _ _ _ _ => rfl)
      rw [Tm.subst_eq, h1]
      refine evalTm_substTy M τ hσ.1 ht ?_
      intro x _ B _
      dsimp only [envMid, env₁]
      symm
      exact cast_heq _ _
    have hΓ₁ : ∀ γ ∈ Γ, evalTm M τ' ctx₁ env₁ γ Ty.bool = true := by
      intro γ hγ
      have hγ_heq := henv_mid γ Ty.bool (d.wellTyped.1 γ hγ)
      rw [Ty.subst_bool] at hγ_heq
      have hγ_eq : evalTm M τ ctx₂ env₂ (γ.subst σ) Ty.bool = evalTm M τ' ctx₁ env₁ γ Ty.bool :=
        eq_of_heq hγ_heq
      rw [← hγ_eq]
      exact hΓσ (γ.subst σ) (Finset.mem_image_of_mem _ hγ)
    have hφ_heq := henv_mid φ Ty.bool d.wellTyped.2
    rw [Ty.subst_bool] at hφ_heq
    have hφ_eq : evalTm M τ ctx₂ env₂ (φ.subst σ) Ty.bool = evalTm M τ' ctx₁ env₁ φ Ty.bool :=
      eq_of_heq hφ_heq
    rw [hφ_eq]
    exact ih τ' env₁ hΓ₁
  | @betaConv ctx v A B t u hA ht hu =>
    intro τ env _
    rw [evalTm_eqTm_eq_true_iff M τ ctx env (.app (.abs hA ht) hu) (ht.substSingle hu),
      evalTm_app M τ ctx env hu, evalTm_abs, evalTm_substSingle M τ ht hu]
  | @defineConst ctx d hd hT hrhs =>
    intro τ env _
    have hc : HasType sig ctx (.const (.custom d.name) d.ty) d.ty :=
      .const (Signature.hasConstType_constDef hd hT)
    have hrhs' : HasType sig ctx d.rhs d.ty :=
      hrhs.weakenCtx (fun _ _ h => by simp at h)
    rw [evalTm_eqTm_eq_true_iff M τ ctx env hc hrhs', evalTm_const, M.constDef_sound d hd hrhs τ]
    exact evalTm_congr M τ hrhs (fun _ hx => by
      exfalso
      exact closed_fv_empty hrhs hx) (fun _ hx => by
      exfalso
      exact closed_fv_empty hrhs hx)
  | @defineTypeOpAbsRep ctx ctxw d a t hd hR hpred ha _ dw ihw =>
    intro τ env _
    have hvar : HasType sig ctx (.var a) d.newTy := .var ha d.newTy_wellFormed
    have habs : HasType sig ctx (.const (.custom d.absName) d.absTy) d.absTy :=
      .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig ctx (.const (.custom d.repName) d.repTyFn) d.repTyFn :=
      .const (Signature.hasConstType_rep hd hR)
    have hw_eval := ihw τ (ValEnv.default M.interpTyOp τ) (fun _ h => by simp at h)
    have ht_ty : HasType sig ctxw t d.repTy := by
      cases dw.wellTyped.2 with
      | app hf ha' =>
        have hpredw : HasType sig ctxw d.pred (Ty.arrow d.repTy Ty.bool) :=
          hpred.weakenCtx (fun _ _ h => by simp at h)
        have heq := hf.unique hpredw
        injection heq with _ hargs
        injection hargs with harg _
        subst harg
        exact ha'
    rw [evalTm_app M τ ctxw (ValEnv.default M.interpTyOp τ) ht_ty] at hw_eval
    have hpred_eq : evalTm M τ ctxw (ValEnv.default M.interpTyOp τ) d.pred
        (Ty.arrow d.repTy Ty.bool) =
        evalTmCore sig M.interpTyOp M.interpConst τ TyCtx.empty (ValEnv.default M.interpTyOp τ)
          d.pred (Ty.arrow d.repTy Ty.bool) :=
      (evalTm_congr M τ hpred (fun _ hx => (closed_fv_empty hpred hx).elim)
        (fun _ hx => (closed_fv_empty hpred hx).elim)).symm
    rw [hpred_eq] at hw_eval
    have hsound := (M.typeOpDef_sound d hd hpred τ ⟨_, hw_eval⟩).1
    rw [evalTm_eqTm_eq_true_iff M τ ctx env (HasType.app habs (HasType.app hrep hvar)) hvar,
      evalTm_app M τ ctx env (HasType.app hrep hvar), evalTm_app M τ ctx env hvar,
      evalTm_const, evalTm_const]
    exact hsound (evalTm M τ ctx env (.var a) d.newTy)
  | @defineTypeOpRepAbs ctx ctxw d r t hd hR hpred hr _ dw ihw =>
    intro τ env _
    have hvar : HasType sig ctx (.var r) d.repTy := .var hr hR
    have habs : HasType sig ctx (.const (.custom d.absName) d.absTy) d.absTy :=
      .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig ctx (.const (.custom d.repName) d.repTyFn) d.repTyFn :=
      .const (Signature.hasConstType_rep hd hR)
    have hpredc : HasType sig ctx d.pred (Ty.arrow d.repTy Ty.bool) :=
      hpred.weakenCtx (fun _ _ h => by simp at h)
    have hw_eval := ihw τ (ValEnv.default M.interpTyOp τ) (fun _ h => by simp at h)
    have ht_ty : HasType sig ctxw t d.repTy := by
      cases dw.wellTyped.2 with
      | app hf ha' =>
        have hpredw : HasType sig ctxw d.pred (Ty.arrow d.repTy Ty.bool) :=
          hpred.weakenCtx (fun _ _ h => by simp at h)
        have heq := hf.unique hpredw
        injection heq with _ hargs
        injection hargs with harg _
        subst harg
        exact ha'
    rw [evalTm_app M τ ctxw (ValEnv.default M.interpTyOp τ) ht_ty] at hw_eval
    have hpred_eq : evalTm M τ ctxw (ValEnv.default M.interpTyOp τ) d.pred
        (Ty.arrow d.repTy Ty.bool) =
        evalTmCore sig M.interpTyOp M.interpConst τ TyCtx.empty (ValEnv.default M.interpTyOp τ)
          d.pred (Ty.arrow d.repTy Ty.bool) :=
      (evalTm_congr M τ hpred (fun _ hx => (closed_fv_empty hpred hx).elim)
        (fun _ hx => (closed_fv_empty hpred hx).elim)).symm
    rw [hpred_eq] at hw_eval
    have hsound := (M.typeOpDef_sound d hd hpred τ ⟨_, hw_eval⟩).2
    have hpred_ctx : evalTm M τ ctx env d.pred (Ty.arrow d.repTy Ty.bool) =
        evalTmCore sig M.interpTyOp M.interpConst τ TyCtx.empty (ValEnv.default M.interpTyOp τ)
          d.pred (Ty.arrow d.repTy Ty.bool) :=
      (evalTm_congr M τ hpred (fun _ hx => (closed_fv_empty hpred hx).elim)
        (fun _ hx => (closed_fv_empty hpred hx).elim)).symm
    have hLHS := (HasType.app hrep (HasType.app habs hvar)).eqTm hvar
    have hRHS := HasType.app hpredc hvar
    rw [evalTm_eqTm_eq_true_iff M τ ctx env hLHS hRHS,
      evalTm_eqTm M τ ctx env (HasType.app hrep (HasType.app habs hvar)) hvar,
      evalTm_app M τ ctx env (HasType.app habs hvar), evalTm_app M τ ctx env hvar,
      evalTm_const, evalTm_const, evalTm_app M τ ctx env hvar, hpred_ctx]
    have hiff := hsound (evalTm M τ ctx env (.var r) d.repTy)
    classical
    cases hval : evalTmCore sig M.interpTyOp M.interpConst τ TyCtx.empty
        (ValEnv.default M.interpTyOp τ) d.pred (Ty.arrow d.repTy Ty.bool)
        (evalTm M τ ctx env (.var r) d.repTy) with
    | true =>
      exact decide_eq_true (hiff.mpr hval)
    | false =>
      exact decide_eq_false (fun h => by rw [hiff.mp h] at hval; cases hval)
where
  closed_fv_empty {t : Tm} {A : Ty} (ht : HasType sig TyCtx.empty t A) {x : VarId}
      (hx : x ∈ t.fv) : False := by
    have hdom := fv_in_dom ht hx
    simp at hdom
  fv_in_dom {ctx : TyCtx} {t : Tm} {A : Ty} (ht : HasType sig ctx t A) {x : VarId}
      (hx : x ∈ t.fv) : ctx x ≠ none := by
    induction ht with
    | var h _ =>
      simp only [Tm.fv_var, Finset.mem_singleton] at hx
      subst hx
      simp [h]
    | const _ => simp at hx
    | @abs _ v _ _ body _ _ ih =>
      simp only [Tm.fv_abs, Finset.mem_erase] at hx
      have hne := ih hx.2
      simpa [TyCtx.extend_apply, hx.1] using hne
    | app _ _ ihf iha =>
      simp only [Tm.fv_app, Finset.mem_union] at hx
      rcases hx with h | h
      · exact ihf h
      · exact iha h

/-- **Semantic Soundness of OpenTheory v6**: every sequent derivable in the OpenTheory version 6
logic kernel (Table 2, `main.tex:1280-1291`) is true in every standard `HOLModel`. -/
theorem soundness_v6 {sig : Signature} (M : HOLModel sig) {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV6 sig ctx Γ φ) :
    ∀ (τ : TyVal) (env : ValEnv M.interpTyOp τ),
      (∀ γ ∈ Γ, evalTm M τ ctx env γ Ty.bool = true) →
      evalTm M τ ctx env φ Ty.bool = true :=
  soundness_v5 M d.toV5

private theorem semEq_heq_aux {T₁ T₂ : NonemptyType} (h : T₁ = T₂) :
    HEq (fun x y : T₁.carrier => @decide (x = y) (Classical.propDecidable _))
        (fun x y : T₂.carrier => @decide (x = y) (Classical.propDecidable _)) := by
  subst h; rfl

private theorem semEq_heq (interpTyOp : TyOpInterp) (τ : TyVal) (θ : List (TyVar × Ty)) (B : Ty) :
    HEq (semEq (interpTyOp := interpTyOp) (τ := τ) (B.subst θ))
        (semEq (interpTyOp := interpTyOp) (τ := TyVal.subst interpTyOp τ θ) B) :=
  semEq_heq_aux (evalTy_subst interpTyOp τ θ B)

private theorem semChoice_heq_aux {T₁ T₂ : NonemptyType} (h : T₁ = T₂) :
    HEq (fun p : T₁.carrier → Bool =>
          @dite _ (∃ x, p x = true) (Classical.propDecidable _)
            (fun hx => Classical.choose hx) (fun _ => T₁.default))
        (fun p : T₂.carrier → Bool =>
          @dite _ (∃ x, p x = true) (Classical.propDecidable _)
            (fun hx => Classical.choose hx) (fun _ => T₂.default)) := by
  subst h; rfl

private theorem semChoice_heq (interpTyOp : TyOpInterp) (τ : TyVal) (θ : List (TyVar × Ty))
    (B : Ty) :
    HEq (semChoice (interpTyOp := interpTyOp) (τ := τ) (B.subst θ))
        (semChoice (interpTyOp := interpTyOp) (τ := TyVal.subst interpTyOp τ θ) B) :=
  semChoice_heq_aux (evalTy_subst interpTyOp τ θ B)

/-- Unconditional concrete standard `HOLModel` for `Signature.base`, interpreting custom type
operators as `Unit`, `eq` as classical boolean equality, and `choice` via `Classical.choose`. -/
noncomputable def standardModel : HOLModel Signature.base where
  interpTyOp := fun _ _ _ => ⟨Unit, ()⟩
  interpConst := fun τ c A =>
    match c, A with
    | .eq, .app .arrow [B, .app .arrow [B', .app .bool []]] =>
      if h : B = B' then h ▸ semEq B
      else (evalTy (fun _ _ _ => ⟨Unit, ()⟩) τ (.app .arrow [B, .app .arrow [B', Ty.bool]])).default
    | .choice, .app .arrow [.app .arrow [B, .app .bool []], B'] =>
      if h : B = B' then h ▸ semChoice B
      else (evalTy (fun _ _ _ => ⟨Unit, ()⟩) τ (.app .arrow [.app .arrow [B, Ty.bool], B'])).default
    | _, A => (evalTy (fun _ _ _ => ⟨Unit, ()⟩) τ A).default
  interpConst_eq := fun _ _ => by simp
  interpConst_subst := fun τ θ c A hc => by
    cases c with
    | eq =>
      rcases hc with ⟨B, _, rfl⟩
      rw [Ty.subst_eqTy]
      simpa using semEq_heq (fun _ _ _ => ⟨Unit, ()⟩) τ θ B
    | choice =>
      rcases hc with ⟨B, _, rfl⟩
      rw [Ty.subst_choiceTy]
      simpa using semChoice_heq (fun _ _ _ => ⟨Unit, ()⟩) τ θ B
    | custom _ =>
      rcases hc with ⟨_, h⟩
      simp at h
  constDef_sound := fun _ h => by simp at h
  typeOpDef_sound := fun _ h => by simp at h

/-- Church's closed falsity formula `(λ x : bool. x) = (λ x : bool. x = x)` in polymorphic HOL. -/
abbrev falseTerm : Tm :=
  Tm.eqTm (Ty.arrow Ty.bool Ty.bool)
    (.abs 0 Ty.bool (.var 0))
    (.abs 0 Ty.bool (Tm.eqTm Ty.bool (.var 0) (.var 0)))

/-- Church's `falseTerm` is a well-typed closed boolean formula in `Signature.base`. -/
theorem falseTerm_hasType : HasType Signature.base TyCtx.empty falseTerm Ty.bool := by
  have hvar : HasType Signature.base (TyCtx.extend TyCtx.empty 0 Ty.bool) (.var 0) Ty.bool :=
    .var (TyCtx.extend_self _ _ _) Ty.wellFormed_bool
  exact (HasType.abs Ty.wellFormed_bool hvar).eqTm
    (HasType.abs Ty.wellFormed_bool (hvar.eqTm hvar))

/-- In `standardModel`, Church's `falseTerm` evaluates to `false`. -/
theorem evalTm_falseTerm (τ : TyVal) (env : ValEnv standardModel.interpTyOp τ) :
    evalTm standardModel τ TyCtx.empty env falseTerm Ty.bool = false := by
  classical
  have hvar : HasType Signature.base (TyCtx.extend TyCtx.empty 0 Ty.bool) (.var 0) Ty.bool :=
    .var (TyCtx.extend_self _ _ _) Ty.wellFormed_bool
  have hlhs := HasType.abs Ty.wellFormed_bool hvar
  have hrhs := HasType.abs Ty.wellFormed_bool (hvar.eqTm hvar)
  rw [evalTm_eqTm standardModel τ TyCtx.empty env hlhs hrhs]
  refine decide_eq_false fun hfun => ?_
  rw [evalTm_abs, evalTm_abs] at hfun
  let b : (evalTy standardModel.interpTyOp τ Ty.bool).carrier := false
  have hfalse := congrFun hfun b
  rw [evalTm_var, ValEnv.update_self, evalTm_eqTm standardModel τ _ _ hvar hvar] at hfalse
  simp [b] at hfalse

/-- **Consistency of OpenTheory v5**: Church's falsity `falseTerm` has no closed derivation in the
OpenTheory version 5 kernel over `Signature.base`. -/
theorem consistency_v5 : IsEmpty (ProofV5 Signature.base TyCtx.empty ∅ falseTerm) := by
  refine ⟨fun d => ?_⟩
  let τ : TyVal := fun _ => ⟨Unit, ()⟩
  have htrue := soundness_v5 standardModel d τ (ValEnv.default _ τ) (fun _ h => by simp at h)
  rw [evalTm_falseTerm] at htrue
  exact Bool.false_ne_true htrue

/-- **Consistency of OpenTheory v6**: Church's falsity `falseTerm` has no closed derivation in the
OpenTheory version 6 kernel over `Signature.base`. -/
theorem consistency_v6 : IsEmpty (ProofV6 Signature.base TyCtx.empty ∅ falseTerm) :=
  ⟨fun d => consistency_v5.false d.toV5⟩

/-- Non-derivability of `falseTerm` stated via `Cslib.Logic.InferenceSystem.DerivableIn`. -/
theorem not_derivableV6_falseTerm :
    ¬ Cslib.Logic.InferenceSystem.DerivableIn (OpenTheoryV6System Signature.base)
        (Sequent.mk TyCtx.empty ∅ falseTerm) := fun h => h.elim fun d => consistency_v6.false d

end Papers.arxiv_2412_20947
