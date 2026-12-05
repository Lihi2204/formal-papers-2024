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

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union

/-!
# OpenTheory Version 5 and Version 6 Logic Kernels

Formalizes the OpenTheory version 5 primitive inference kernel (Section 2, Table 1,
`main.tex:1159-1172`) and the OpenTheory version 6 updated kernel (Section 4.1, Table 2,
`main.tex:1257-1291`) from `arXiv:2412.20947` (*ProofCloud: A Proof Retrieval Engine for Verified
Proofs in Higher Order Logic* by Shuai Wang), registering both as `Cslib.Logic.InferenceSystem`
instances.

## Main definitions

- `Papers.arxiv_2412_20947.Sequent`: HOL sequent `ctx ; Γ ⊢ φ`.
- `Papers.arxiv_2412_20947.ProofV5`: OpenTheory version 5 proof trees (Table 1: `refl`, `assume`,
  `eqMp`, `absThm`, `appThm`, `deductAntisym`, `subst`, `betaConv`, `defineConst`,
  `defineTypeOp`).
- `Papers.arxiv_2412_20947.ProofV6`: OpenTheory version 6 proof trees (Table 1 + Table 2:
  adding `proveHyp`, `trans`, `sym`, and the closed-lambda `defineTypeOp` rule).
- `Papers.arxiv_2412_20947.OpenTheoryV5System`,
  `Papers.arxiv_2412_20947.OpenTheoryV6System`: `Cslib.Logic.InferenceSystem` instances.

## Main results

- `Papers.arxiv_2412_20947.ProofV5.wellTyped` and
  `Papers.arxiv_2412_20947.ProofV6.wellTyped`: every derivable sequent is well-typed.
- `Papers.arxiv_2412_20947.ProofV5.deriveSym`, `Papers.arxiv_2412_20947.ProofV5.deriveTrans`,
  and `Papers.arxiv_2412_20947.ProofV5.deriveProveHyp`: constructive derivations of the three
  new OpenTheory v6 rules inside OpenTheory v5.
- `Papers.arxiv_2412_20947.derivableV6_iff_derivableV5`: exact deductive equivalence
  (conservativity) between OpenTheory v5 and OpenTheory v6.
- `Papers.arxiv_2412_20947.proofSize_sym_v6_lt_v5`,
  `Papers.arxiv_2412_20947.proofSize_trans_v6_lt_v5`, and
  `Papers.arxiv_2412_20947.proofSize_proveHyp_v6_lt_v5`: strict proof-tree compactness gains
  of the native OpenTheory v6 rules over their v5 macro expansions (`main.tex:1259`).
- `Papers.arxiv_2412_20947.ProofV5.usesChoice_toV6_eq_false` and
  `Papers.arxiv_2412_20947.ProofV6.usesChoice_toV5_eq_false`: v5/v6 translation preserves
  constructivity (absence of Hilbert choice).
-/

public section

namespace Papers.arxiv_2412_20947

/-- A HOL sequent `ctx ; hyps ⊢ concl` consisting of a variable typing context, a finite set of
boolean hypotheses `Γ`, and a boolean conclusion `φ`. -/
@[ext] structure Sequent : Type where
  /-- Typing context for free term variables occurring in the sequent. -/
  ctx : TyCtx
  /-- Finite hypothesis set `Γ`. -/
  hyps : Finset Tm
  /-- Conclusion formula `φ`. -/
  concl : Tm

/-- Well-typedness of a HOL sequent: every hypothesis and the conclusion have type `bool`. -/
@[expose] def Sequent.WellTyped (sig : Signature) (seq : Sequent) : Prop :=
  (∀ γ ∈ seq.hyps, HasType sig seq.ctx γ Ty.bool) ∧ HasType sig seq.ctx seq.concl Ty.bool

/-- Well-formedness of a typing context: every assigned type is arity-well-formed. -/
@[expose] def TyCtx.WellFormed (ctx : TyCtx) : Prop :=
  ∀ x A, ctx x = some A → A.WellFormed

/-- The empty typing context is well-formed. -/
theorem TyCtx.wellFormed_empty : TyCtx.WellFormed TyCtx.empty :=
  fun _ _ h => by simp at h

/-- Constant typing witness for `abs` of a registered `TypeOpDef`. -/
theorem Signature.hasConstType_abs {sig : Signature} {d : TypeOpDef}
    (hd : d ∈ sig.typeOpDefs) (hR : d.repTy.WellFormed) :
    sig.HasConstType (.custom d.absName) d.absTy := by
  refine ⟨d.absTy_wellFormed hR,
    Or.inr (Or.inr ⟨d, hd, Or.inl ⟨rfl, [], ?_, (Ty.subst_nil _).symm⟩⟩)⟩
  intro _ h
  cases h

/-- Constant typing witness for `rep` of a registered `TypeOpDef`. -/
theorem Signature.hasConstType_rep {sig : Signature} {d : TypeOpDef}
    (hd : d ∈ sig.typeOpDefs) (hR : d.repTy.WellFormed) :
    sig.HasConstType (.custom d.repName) d.repTyFn := by
  refine ⟨d.repTyFn_wellFormed hR,
    Or.inr (Or.inr ⟨d, hd, Or.inr ⟨rfl, [], ?_, (Ty.subst_nil _).symm⟩⟩)⟩
  intro _ h
  cases h

/-- Constant typing witness for a registered `ConstDef`. -/
theorem Signature.hasConstType_constDef {sig : Signature} {d : ConstDef}
    (hd : d ∈ sig.constDefs) (hT : d.ty.WellFormed) :
    sig.HasConstType (.custom d.name) d.ty := by
  refine ⟨hT, Or.inr (Or.inl ⟨d, hd, rfl, [], ?_, (Ty.subst_nil _).symm⟩)⟩
  intro _ h
  cases h

/-- Term `abs (rep a) = a` for a `TypeOpDef` (`main.tex:796, 836`). -/
abbrev TypeOpDef.absRepEq (d : TypeOpDef) (a : VarId) : Tm :=
  Tm.eqTm d.newTy
    (.app (.const (.custom d.absName) d.absTy)
      (.app (.const (.custom d.repName) d.repTyFn) (.var a)))
    (.var a)

/-- OpenTheory v5 representation axiom `(rep (abs r) = r) = φ r` (`main.tex:796`). -/
abbrev TypeOpDef.repAbsEqV5 (d : TypeOpDef) (r : VarId) : Tm :=
  Tm.eqTm Ty.bool
    (Tm.eqTm d.repTy
      (.app (.const (.custom d.repName) d.repTyFn)
        (.app (.const (.custom d.absName) d.absTy) (.var r)))
      (.var r))
    (.app d.pred (.var r))

/-- OpenTheory v6 representation axiom `(λ r. φ r) = (λ r. rep (abs r) = r)`
(`main.tex:836`). -/
abbrev TypeOpDef.repAbsEqV6 (d : TypeOpDef) (r : VarId) : Tm :=
  Tm.eqTm (Ty.arrow d.repTy Ty.bool)
    (.abs r d.repTy (.app d.pred (.var r)))
    (.abs r d.repTy
      (Tm.eqTm d.repTy
        (.app (.const (.custom d.repName) d.repTyFn)
          (.app (.const (.custom d.absName) d.absTy) (.var r)))
        (.var r)))

/-- Proof trees of the OpenTheory version 5 Logic Kernel (Section 2, Table 1,
`main.tex:1159-1172`). -/
inductive ProofV5 (sig : Signature) : TyCtx → Finset Tm → Tm → Type where
  /-- `refl t`: `⊢ t = t` (`main.tex:730`). -/
  | refl {ctx : TyCtx} {t : Tm} {A : Ty} :
      HasType sig ctx t A → ProofV5 sig ctx ∅ (Tm.eqTm A t t)
  /-- `assume φ`: `{φ} ⊢ φ` (`main.tex:736`). -/
  | assume {ctx : TyCtx} {φ : Tm} :
      HasType sig ctx φ Ty.bool → ProofV5 sig ctx {φ} φ
  /-- `eqMp`: from `Δ ⊢ φ` and `Γ ⊢ φ = ψ`, derive `Γ ∪ Δ ⊢ ψ` (`main.tex:743`). -/
  | eqMp {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm} :
      ProofV5 sig ctx Δ φ → ProofV5 sig ctx Γ (Tm.eqTm Ty.bool φ ψ) →
      ProofV5 sig ctx (Γ ∪ Δ) ψ
  /-- `absThm v`: from `Γ ⊢ t = u` with `v ∉ FV(Γ)`, derive `Γ ⊢ (λ v. t) = (λ v. u)`
  (`main.tex:752`). -/
  | absThm {ctx : TyCtx} {Γ : Finset Tm} {v : VarId} {A B : Ty} {t u : Tm} :
      A.WellFormed → (∀ γ ∈ Γ, v ∉ γ.fv) →
      ProofV5 sig (TyCtx.extend ctx v A) Γ (Tm.eqTm B t u) →
      ProofV5 sig ctx Γ (Tm.eqTm (Ty.arrow A B) (.abs v A t) (.abs v A u))
  /-- `appThm`: from `Γ ⊢ f = g` and `Δ ⊢ x = y`, derive `Γ ∪ Δ ⊢ f x = g y`
  (`main.tex:759`). -/
  | appThm {ctx : TyCtx} {Γ Δ : Finset Tm} {A B : Ty} {f g x y : Tm} :
      ProofV5 sig ctx Γ (Tm.eqTm (Ty.arrow A B) f g) →
      ProofV5 sig ctx Δ (Tm.eqTm A x y) →
      ProofV5 sig ctx (Γ ∪ Δ) (Tm.eqTm B (.app f x) (.app g y))
  /-- `deductAntisym`: from `Γ ⊢ φ` and `Δ ⊢ ψ`, derive `(Γ \ {ψ}) ∪ (Δ \ {φ}) ⊢ φ = ψ`
  (`main.tex:768`). -/
  | deductAntisym {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm} :
      ProofV5 sig ctx Γ φ → ProofV5 sig ctx Δ ψ →
      ProofV5 sig ctx ((Γ.erase ψ) ∪ (Δ.erase φ)) (Tm.eqTm Ty.bool φ ψ)
  /-- `subst σ`: from `Γ ⊢ φ`, derive `Γ[σ] ⊢ φ[σ]` (`main.tex:778`). -/
  | subst {ctx₁ ctx₂ : TyCtx} {Γ : Finset Tm} {φ : Tm} (σ : Subst) :
      σ.WellTyped sig ctx₁ ctx₂ → ProofV5 sig ctx₁ Γ φ →
      ProofV5 sig ctx₂ (Γ.image (Tm.subst σ)) (φ.subst σ)
  /-- `betaConv`: `⊢ (λ v. t) u = t[u/v]` (`main.tex:785`). -/
  | betaConv {ctx : TyCtx} {v : VarId} {A B : Ty} {t u : Tm} :
      A.WellFormed → HasType sig (TyCtx.extend ctx v A) t B → HasType sig ctx u A →
      ProofV5 sig ctx ∅ (Tm.eqTm B (.app (.abs v A t) u) (t.substSingle v u))
  /-- `defineConst c t`: `⊢ c = t` for a registered constant definition (`main.tex:801`). -/
  | defineConst {ctx : TyCtx} (d : ConstDef) :
      d ∈ sig.constDefs → d.ty.WellFormed → HasType sig TyCtx.empty d.rhs d.ty →
      ProofV5 sig ctx ∅ (Tm.eqTm d.ty (.const (.custom d.name) d.ty) d.rhs)
  /-- First conclusion of `defineTypeOp`: from a non-emptiness witness `⊢ φ t`, derive
  `⊢ abs (rep a) = a` (`main.tex:793`). -/
  | defineTypeOpAbsRep {ctx ctxw : TyCtx} (d : TypeOpDef) (a : VarId) {t : Tm} :
      d ∈ sig.typeOpDefs → d.repTy.WellFormed →
      HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool) →
      ctx a = some d.newTy → TyCtx.WellFormed ctxw →
      ProofV5 sig ctxw ∅ (.app d.pred t) →
      ProofV5 sig ctx ∅ (d.absRepEq a)
  /-- Second conclusion of `defineTypeOp` (v5): from a non-emptiness witness `⊢ φ t`, derive
  `⊢ (rep (abs r) = r) = φ r` (`main.tex:793`). -/
  | defineTypeOpRepAbs {ctx ctxw : TyCtx} (d : TypeOpDef) (r : VarId) {t : Tm} :
      d ∈ sig.typeOpDefs → d.repTy.WellFormed →
      HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool) →
      ctx r = some d.repTy → TyCtx.WellFormed ctxw →
      ProofV5 sig ctxw ∅ (.app d.pred t) →
      ProofV5 sig ctx ∅ (d.repAbsEqV5 r)

/-- Proof trees of the OpenTheory version 6 Logic Kernel (Section 4.1, Table 2,
`main.tex:1257-1291`), extending OpenTheory v5 with `proveHyp`, `trans`, `sym`, and the updated
closed-lambda `defineTypeOp` rule. -/
inductive ProofV6 (sig : Signature) : TyCtx → Finset Tm → Tm → Type where
  /-- `refl t`: `⊢ t = t`. -/
  | refl {ctx : TyCtx} {t : Tm} {A : Ty} :
      HasType sig ctx t A → ProofV6 sig ctx ∅ (Tm.eqTm A t t)
  /-- `assume φ`: `{φ} ⊢ φ`. -/
  | assume {ctx : TyCtx} {φ : Tm} :
      HasType sig ctx φ Ty.bool → ProofV6 sig ctx {φ} φ
  /-- `eqMp`: from `Δ ⊢ φ` and `Γ ⊢ φ = ψ`, derive `Γ ∪ Δ ⊢ ψ`. -/
  | eqMp {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm} :
      ProofV6 sig ctx Δ φ → ProofV6 sig ctx Γ (Tm.eqTm Ty.bool φ ψ) →
      ProofV6 sig ctx (Γ ∪ Δ) ψ
  /-- `absThm v`: from `Γ ⊢ t = u` with `v ∉ FV(Γ)`, derive `Γ ⊢ (λ v. t) = (λ v. u)`. -/
  | absThm {ctx : TyCtx} {Γ : Finset Tm} {v : VarId} {A B : Ty} {t u : Tm} :
      A.WellFormed → (∀ γ ∈ Γ, v ∉ γ.fv) →
      ProofV6 sig (TyCtx.extend ctx v A) Γ (Tm.eqTm B t u) →
      ProofV6 sig ctx Γ (Tm.eqTm (Ty.arrow A B) (.abs v A t) (.abs v A u))
  /-- `appThm`: from `Γ ⊢ f = g` and `Δ ⊢ x = y`, derive `Γ ∪ Δ ⊢ f x = g y`. -/
  | appThm {ctx : TyCtx} {Γ Δ : Finset Tm} {A B : Ty} {f g x y : Tm} :
      ProofV6 sig ctx Γ (Tm.eqTm (Ty.arrow A B) f g) →
      ProofV6 sig ctx Δ (Tm.eqTm A x y) →
      ProofV6 sig ctx (Γ ∪ Δ) (Tm.eqTm B (.app f x) (.app g y))
  /-- `deductAntisym`: from `Γ ⊢ φ` and `Δ ⊢ ψ`, derive `(Γ \ {ψ}) ∪ (Δ \ {φ}) ⊢ φ = ψ`. -/
  | deductAntisym {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm} :
      ProofV6 sig ctx Γ φ → ProofV6 sig ctx Δ ψ →
      ProofV6 sig ctx ((Γ.erase ψ) ∪ (Δ.erase φ)) (Tm.eqTm Ty.bool φ ψ)
  /-- `subst σ`: from `Γ ⊢ φ`, derive `Γ[σ] ⊢ φ[σ]`. -/
  | subst {ctx₁ ctx₂ : TyCtx} {Γ : Finset Tm} {φ : Tm} (σ : Subst) :
      σ.WellTyped sig ctx₁ ctx₂ → ProofV6 sig ctx₁ Γ φ →
      ProofV6 sig ctx₂ (Γ.image (Tm.subst σ)) (φ.subst σ)
  /-- `betaConv`: `⊢ (λ v. t) u = t[u/v]`. -/
  | betaConv {ctx : TyCtx} {v : VarId} {A B : Ty} {t u : Tm} :
      A.WellFormed → HasType sig (TyCtx.extend ctx v A) t B → HasType sig ctx u A →
      ProofV6 sig ctx ∅ (Tm.eqTm B (.app (.abs v A t) u) (t.substSingle v u))
  /-- `defineConst c t`: `⊢ c = t`. -/
  | defineConst {ctx : TyCtx} (d : ConstDef) :
      d ∈ sig.constDefs → d.ty.WellFormed → HasType sig TyCtx.empty d.rhs d.ty →
      ProofV6 sig ctx ∅ (Tm.eqTm d.ty (.const (.custom d.name) d.ty) d.rhs)
  /-- First conclusion of `defineTypeOp`: from `⊢ φ t`, derive `⊢ abs (rep a) = a`
  (`main.tex:836`). -/
  | defineTypeOpAbsRep {ctx ctxw : TyCtx} (d : TypeOpDef) (a : VarId) {t : Tm} :
      d ∈ sig.typeOpDefs → d.repTy.WellFormed →
      HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool) →
      ctx a = some d.newTy → TyCtx.WellFormed ctxw →
      ProofV6 sig ctxw ∅ (.app d.pred t) →
      ProofV6 sig ctx ∅ (d.absRepEq a)
  /-- Second conclusion of `defineTypeOp` (v6): from `⊢ φ t`, derive
  `⊢ (λ r. φ r) = (λ r. rep (abs r) = r)` (`main.tex:836`). -/
  | defineTypeOpRepAbsV6 {ctx ctxw : TyCtx} (d : TypeOpDef) (r : VarId) {t : Tm} :
      d ∈ sig.typeOpDefs → d.repTy.WellFormed →
      HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool) →
      TyCtx.WellFormed ctxw →
      ProofV6 sig ctxw ∅ (.app d.pred t) →
      ProofV6 sig ctx ∅ (d.repAbsEqV6 r)
  /-- New v6 rule `proveHyp`: from `Γ ⊢ φ` and `Δ ⊢ ψ`, derive `Γ ∪ (Δ \ {φ}) ⊢ ψ`
  (`main.tex:810`). -/
  | proveHyp {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm} :
      ProofV6 sig ctx Γ φ → ProofV6 sig ctx Δ ψ →
      ProofV6 sig ctx (Γ ∪ (Δ.erase φ)) ψ
  /-- New v6 rule `trans`: from `Γ ⊢ s = t` and `Δ ⊢ t = u`, derive `Γ ∪ Δ ⊢ s = u`
  (`main.tex:819`). -/
  | trans {ctx : TyCtx} {Γ Δ : Finset Tm} {A : Ty} {s t u : Tm} :
      ProofV6 sig ctx Γ (Tm.eqTm A s t) → ProofV6 sig ctx Δ (Tm.eqTm A t u) →
      ProofV6 sig ctx (Γ ∪ Δ) (Tm.eqTm A s u)
  /-- New v6 rule `sym`: from `Γ ⊢ φ = ψ`, derive `Γ ⊢ ψ = φ` (`main.tex:825`). -/
  | sym {ctx : TyCtx} {Γ : Finset Tm} {A : Ty} {φ ψ : Tm} :
      ProofV6 sig ctx Γ (Tm.eqTm A φ ψ) → ProofV6 sig ctx Γ (Tm.eqTm A ψ φ)

/-- Tag type indexing OpenTheory v5 as a `Cslib.Logic.InferenceSystem` over a HOL `Signature`. -/
inductive OpenTheoryV5System (sig : Signature) : Type where
  /-- Canonical marker for the OpenTheory v5 system. -/
  | mk

/-- Tag type indexing OpenTheory v6 as a `Cslib.Logic.InferenceSystem` over a HOL `Signature`. -/
inductive OpenTheoryV6System (sig : Signature) : Type where
  /-- Canonical marker for the OpenTheory v6 system. -/
  | mk

instance instInferenceSystemV5 (sig : Signature) :
    Cslib.Logic.InferenceSystem (OpenTheoryV5System sig) Sequent where
  derivation seq := ProofV5 sig seq.ctx seq.hyps seq.concl

instance instInferenceSystemV6 (sig : Signature) :
    Cslib.Logic.InferenceSystem (OpenTheoryV6System sig) Sequent where
  derivation seq := ProofV6 sig seq.ctx seq.hyps seq.concl

/-- Rule-count size of an OpenTheory v5 proof tree. -/
@[expose] def ProofV5.size {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV5 sig ctx Γ φ → Nat
  | .refl _ => 1
  | .assume _ => 1
  | .eqMp d₁ d₂ => 1 + d₁.size + d₂.size
  | .absThm _ _ d => 1 + d.size
  | .appThm d₁ d₂ => 1 + d₁.size + d₂.size
  | .deductAntisym d₁ d₂ => 1 + d₁.size + d₂.size
  | .subst _ _ d => 1 + d.size
  | .betaConv _ _ _ => 1
  | .defineConst _ _ _ _ => 1
  | .defineTypeOpAbsRep _ _ _ _ _ _ _ d => 1 + d.size
  | .defineTypeOpRepAbs _ _ _ _ _ _ _ d => 1 + d.size

/-- Rule-count size of an OpenTheory v6 proof tree. -/
@[expose] def ProofV6.size {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV6 sig ctx Γ φ → Nat
  | .refl _ => 1
  | .assume _ => 1
  | .eqMp d₁ d₂ => 1 + d₁.size + d₂.size
  | .absThm _ _ d => 1 + d.size
  | .appThm d₁ d₂ => 1 + d₁.size + d₂.size
  | .deductAntisym d₁ d₂ => 1 + d₁.size + d₂.size
  | .subst _ _ d => 1 + d.size
  | .betaConv _ _ _ => 1
  | .defineConst _ _ _ _ => 1
  | .defineTypeOpAbsRep _ _ _ _ _ _ _ d => 1 + d.size
  | .defineTypeOpRepAbsV6 _ _ _ _ _ _ d => 1 + d.size
  | .proveHyp d₁ d₂ => 1 + d₁.size + d₂.size
  | .trans d₁ d₂ => 1 + d₁.size + d₂.size
  | .sym d => 1 + d.size

/-- Whether an OpenTheory v5 proof tree uses the Hilbert choice constant anywhere in its terms
(§3, `main.tex:1182`). -/
def ProofV5.usesChoice {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV5 sig ctx Γ φ → Bool
  | @ProofV5.refl _ _ t _ _ => t.usesChoice
  | @ProofV5.assume _ _ ψ _ => ψ.usesChoice
  | .eqMp d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .absThm _ _ d => d.usesChoice
  | .appThm d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .deductAntisym d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .subst σ _ d => d.usesChoice || σ.tmMap.any (fun p => p.2.usesChoice)
  | @ProofV5.betaConv _ _ _ _ _ t u _ _ _ => t.usesChoice || u.usesChoice
  | .defineConst d _ _ _ => d.rhs.usesChoice
  | .defineTypeOpAbsRep d _ _ _ _ _ _ dw => d.pred.usesChoice || dw.usesChoice
  | .defineTypeOpRepAbs d _ _ _ _ _ _ dw => d.pred.usesChoice || dw.usesChoice

/-- Whether an OpenTheory v6 proof tree uses the Hilbert choice constant anywhere in its terms
(§3, `main.tex:1182`). -/
def ProofV6.usesChoice {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV6 sig ctx Γ φ → Bool
  | @ProofV6.refl _ _ t _ _ => t.usesChoice
  | @ProofV6.assume _ _ ψ _ => ψ.usesChoice
  | .eqMp d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .absThm _ _ d => d.usesChoice
  | .appThm d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .deductAntisym d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .subst σ _ d => d.usesChoice || σ.tmMap.any (fun p => p.2.usesChoice)
  | @ProofV6.betaConv _ _ _ _ _ t u _ _ _ => t.usesChoice || u.usesChoice
  | .defineConst d _ _ _ => d.rhs.usesChoice
  | .defineTypeOpAbsRep d _ _ _ _ _ _ dw => d.pred.usesChoice || dw.usesChoice
  | .defineTypeOpRepAbsV6 d _ _ _ _ _ dw => d.pred.usesChoice || dw.usesChoice
  | .proveHyp d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .trans d₁ d₂ => d₁.usesChoice || d₂.usesChoice
  | .sym d => d.usesChoice

/-- `ProofV6.usesChoice` on a reflexivity derivation equals `t.usesChoice`. -/
@[simp] theorem ProofV6.usesChoice_refl {sig : Signature} {ctx : TyCtx} {t : Tm} {A : Ty}
    (ht : HasType sig ctx t A) : (ProofV6.refl ht).usesChoice = t.usesChoice := by
  rw [ProofV6.usesChoice]

/-- If an OpenTheory v5 proof tree does not use Hilbert choice, neither does its conclusion. -/
theorem ProofV5.concl_usesChoice_eq_false {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV5 sig ctx Γ φ) (h : d.usesChoice = false) : φ.usesChoice = false := by
  induction d with
  | refl _ =>
    simp only [ProofV5.usesChoice] at h
    simp [h]
  | assume _ => exact h
  | eqMp _ _ _ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    have hEq := ih₂ h.2
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hEq
    exact hEq.2
  | absThm _ _ _ ih =>
    simp only [ProofV5.usesChoice] at h
    have hEq := ih h
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hEq
    simp [hEq.1, hEq.2]
  | appThm _ _ ih₁ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at h1 h2
    simp [h1.1, h1.2, h2.1, h2.2]
  | deductAntisym _ _ ih₁ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | subst σ _ _ ih =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff, List.any_eq_false] at h
    have hφ := ih h.1
    refine Tm.usesChoice_substTm_eq_false (by simpa using hφ) ?_
    intro p hp
    have hfalse := h.2 p hp
    cases huc : p.2.usesChoice
    · rfl
    · exact absurd huc hfalse
  | @betaConv _ v _ _ t u _ _ _ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    have hsub : (t.substSingle v u).usesChoice = false := by
      refine Tm.usesChoice_substTm_eq_false h.1 ?_
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact h.2
    simp [h.1, h.2, hsub]
  | defineConst _ _ _ _ =>
    simp only [ProofV5.usesChoice] at h
    simp [h]
  | defineTypeOpAbsRep _ _ _ _ _ _ _ _ _ =>
    simp [TypeOpDef.absRepEq]
  | defineTypeOpRepAbs _ _ _ _ _ _ _ _ _ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [TypeOpDef.repAbsEqV5, h.1]

/-- If an OpenTheory v6 proof tree does not use Hilbert choice, neither does its conclusion. -/
theorem ProofV6.concl_usesChoice_eq_false {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV6 sig ctx Γ φ) (h : d.usesChoice = false) : φ.usesChoice = false := by
  induction d with
  | refl _ =>
    simp only [ProofV6.usesChoice] at h
    simp [h]
  | assume _ => exact h
  | eqMp _ _ _ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    have hEq := ih₂ h.2
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hEq
    exact hEq.2
  | absThm _ _ _ ih =>
    simp only [ProofV6.usesChoice] at h
    have hEq := ih h
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hEq
    simp [hEq.1, hEq.2]
  | appThm _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at h1 h2
    simp [h1.1, h1.2, h2.1, h2.2]
  | deductAntisym _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | subst σ _ _ ih =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff, List.any_eq_false] at h
    have hφ := ih h.1
    refine Tm.usesChoice_substTm_eq_false (by simpa using hφ) ?_
    intro p hp
    have hfalse := h.2 p hp
    cases huc : p.2.usesChoice
    · rfl
    · exact absurd huc hfalse
  | @betaConv _ v _ _ t u _ _ _ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    have hsub : (t.substSingle v u).usesChoice = false := by
      refine Tm.usesChoice_substTm_eq_false h.1 ?_
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact h.2
    simp [h.1, h.2, hsub]
  | defineConst _ _ _ _ =>
    simp only [ProofV6.usesChoice] at h
    simp [h]
  | defineTypeOpAbsRep _ _ _ _ _ _ _ _ _ =>
    simp [TypeOpDef.absRepEq]
  | defineTypeOpRepAbsV6 _ _ _ _ _ _ _ _ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [TypeOpDef.repAbsEqV6, h.1]
  | proveHyp _ _ _ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    exact ih₂ h.2
  | trans _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at h1 h2
    simp [h1.1, h2.2]
  | sym _ ih =>
    simp only [ProofV6.usesChoice] at h
    have hEq := ih h
    simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hEq
    simp [hEq.1, hEq.2]

/-- Every OpenTheory v5 proof tree derives a well-typed HOL sequent. -/
theorem ProofV5.wellTyped {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV5 sig ctx Γ φ) : Sequent.WellTyped sig ⟨ctx, Γ, φ⟩ := by
  induction d with
  | refl ht =>
    exact ⟨fun _ h => by simp at h, ht.eqTm ht⟩
  | assume hφ =>
    refine ⟨fun γ hγ => ?_, hφ⟩
    rw [Finset.mem_singleton.mp hγ]
    exact hφ
  | eqMp _ _ ih₁ ih₂ =>
    rcases ih₂.2.eqTm_inv with ⟨_, _, hψ⟩
    refine ⟨fun γ hγ => ?_, hψ⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₂.1 γ h
    · exact ih₁.1 γ h
  | @absThm ctx Γ v A B t u hA hfv _ ih =>
    rcases ih.2.eqTm_inv with ⟨_, ht, hu⟩
    refine ⟨fun γ hγ => ?_, (HasType.abs hA ht).eqTm (HasType.abs hA hu)⟩
    refine (ih.1 γ hγ).congr_ctx ?_
    intro x hx
    have hxv : x ≠ v := fun heq => hfv γ hγ (heq ▸ hx)
    exact TyCtx.extend_ne ctx A hxv
  | appThm _ _ ih₁ ih₂ =>
    rcases ih₁.2.eqTm_inv with ⟨_, hf, hg⟩
    rcases ih₂.2.eqTm_inv with ⟨_, hx, hy⟩
    refine ⟨fun γ hγ => ?_, (HasType.app hf hx).eqTm (HasType.app hg hy)⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ h
    · exact ih₂.1 γ h
  | deductAntisym _ _ ih₁ ih₂ =>
    refine ⟨fun γ hγ => ?_, ih₁.2.eqTm ih₂.2⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ (Finset.mem_of_mem_erase h)
    · exact ih₂.1 γ (Finset.mem_of_mem_erase h)
  | subst σ hσ _ ih =>
    refine ⟨fun γ hγ => ?_, ?_⟩
    · rcases Finset.mem_image.mp hγ with ⟨δ, hδ, rfl⟩
      simpa using (ih.1 δ hδ).subst hσ
    · simpa using ih.2.subst hσ
  | betaConv hA ht hu =>
    exact ⟨fun _ h => by simp at h, (HasType.app (HasType.abs hA ht) hu).eqTm (ht.substSingle hu)⟩
  | @defineConst ctx d hd hT hrhs =>
    have hc : HasType sig ctx (.const (.custom d.name) d.ty) d.ty :=
      .const (Signature.hasConstType_constDef hd hT)
    have hrhs' : HasType sig ctx d.rhs d.ty :=
      hrhs.weakenCtx (fun _ _ h => by simp at h)
    exact ⟨fun _ h => by simp at h, hc.eqTm hrhs'⟩
  | @defineTypeOpAbsRep ctx _ d a _ hd hR _ ha _ _ _ =>
    have hvar : HasType sig ctx (.var a) d.newTy := .var ha d.newTy_wellFormed
    have habs : HasType sig ctx (.const (.custom d.absName) d.absTy) d.absTy :=
      .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig ctx (.const (.custom d.repName) d.repTyFn) d.repTyFn :=
      .const (Signature.hasConstType_rep hd hR)
    exact ⟨fun _ h => by simp at h, (HasType.app habs (HasType.app hrep hvar)).eqTm hvar⟩
  | @defineTypeOpRepAbs ctx _ d r _ hd hR hpred hr _ _ _ =>
    have hvar : HasType sig ctx (.var r) d.repTy := .var hr hR
    have habs : HasType sig ctx (.const (.custom d.absName) d.absTy) d.absTy :=
      .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig ctx (.const (.custom d.repName) d.repTyFn) d.repTyFn :=
      .const (Signature.hasConstType_rep hd hR)
    have hpred' : HasType sig ctx d.pred (Ty.arrow d.repTy Ty.bool) :=
      hpred.weakenCtx (fun _ _ h => by simp at h)
    exact ⟨fun _ h => by simp at h,
      ((HasType.app hrep (HasType.app habs hvar)).eqTm hvar).eqTm (HasType.app hpred' hvar)⟩

/-- Every OpenTheory v6 proof tree derives a well-typed HOL sequent. -/
theorem ProofV6.wellTyped {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV6 sig ctx Γ φ) : Sequent.WellTyped sig ⟨ctx, Γ, φ⟩ := by
  induction d with
  | refl ht => exact ⟨fun _ h => by simp at h, ht.eqTm ht⟩
  | assume hφ =>
    refine ⟨fun γ hγ => ?_, hφ⟩
    rw [Finset.mem_singleton.mp hγ]
    exact hφ
  | eqMp _ _ ih₁ ih₂ =>
    rcases ih₂.2.eqTm_inv with ⟨_, _, hψ⟩
    refine ⟨fun γ hγ => ?_, hψ⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₂.1 γ h
    · exact ih₁.1 γ h
  | @absThm ctx Γ v A B t u hA hfv _ ih =>
    rcases ih.2.eqTm_inv with ⟨_, ht, hu⟩
    refine ⟨fun γ hγ => ?_, (HasType.abs hA ht).eqTm (HasType.abs hA hu)⟩
    refine (ih.1 γ hγ).congr_ctx ?_
    intro x hx
    have hxv : x ≠ v := fun heq => hfv γ hγ (heq ▸ hx)
    exact TyCtx.extend_ne ctx A hxv
  | appThm _ _ ih₁ ih₂ =>
    rcases ih₁.2.eqTm_inv with ⟨_, hf, hg⟩
    rcases ih₂.2.eqTm_inv with ⟨_, hx, hy⟩
    refine ⟨fun γ hγ => ?_, (HasType.app hf hx).eqTm (HasType.app hg hy)⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ h
    · exact ih₂.1 γ h
  | deductAntisym _ _ ih₁ ih₂ =>
    refine ⟨fun γ hγ => ?_, ih₁.2.eqTm ih₂.2⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ (Finset.mem_of_mem_erase h)
    · exact ih₂.1 γ (Finset.mem_of_mem_erase h)
  | subst σ hσ _ ih =>
    refine ⟨fun γ hγ => ?_, ?_⟩
    · rcases Finset.mem_image.mp hγ with ⟨δ, hδ, rfl⟩
      simpa using (ih.1 δ hδ).subst hσ
    · simpa using ih.2.subst hσ
  | betaConv hA ht hu =>
    exact ⟨fun _ h => by simp at h, (HasType.app (HasType.abs hA ht) hu).eqTm (ht.substSingle hu)⟩
  | @defineConst ctx d hd hT hrhs =>
    have hc : HasType sig ctx (.const (.custom d.name) d.ty) d.ty :=
      .const (Signature.hasConstType_constDef hd hT)
    have hrhs' : HasType sig ctx d.rhs d.ty :=
      hrhs.weakenCtx (fun _ _ h => by simp at h)
    exact ⟨fun _ h => by simp at h, hc.eqTm hrhs'⟩
  | @defineTypeOpAbsRep ctx _ d a _ hd hR _ ha _ _ _ =>
    have hvar : HasType sig ctx (.var a) d.newTy := .var ha d.newTy_wellFormed
    have habs : HasType sig ctx (.const (.custom d.absName) d.absTy) d.absTy :=
      .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig ctx (.const (.custom d.repName) d.repTyFn) d.repTyFn :=
      .const (Signature.hasConstType_rep hd hR)
    exact ⟨fun _ h => by simp at h, (HasType.app habs (HasType.app hrep hvar)).eqTm hvar⟩
  | @defineTypeOpRepAbsV6 ctx _ d r _ hd hR hpred _ _ _ =>
    have hvar : HasType sig (TyCtx.extend ctx r d.repTy) (.var r) d.repTy :=
      .var (TyCtx.extend_self ctx r d.repTy) hR
    have habs : HasType sig (TyCtx.extend ctx r d.repTy) (.const (.custom d.absName) d.absTy)
        d.absTy := .const (Signature.hasConstType_abs hd hR)
    have hrep : HasType sig (TyCtx.extend ctx r d.repTy) (.const (.custom d.repName) d.repTyFn)
        d.repTyFn := .const (Signature.hasConstType_rep hd hR)
    have hpred' : HasType sig (TyCtx.extend ctx r d.repTy) d.pred (Ty.arrow d.repTy Ty.bool) :=
      hpred.weakenCtx (fun _ _ h => by simp at h)
    exact ⟨fun _ h => by simp at h,
      (HasType.abs hR (HasType.app hpred' hvar)).eqTm
        (HasType.abs hR ((HasType.app hrep (HasType.app habs hvar)).eqTm hvar))⟩
  | proveHyp _ _ ih₁ ih₂ =>
    refine ⟨fun γ hγ => ?_, ih₂.2⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ h
    · exact ih₂.1 γ (Finset.mem_of_mem_erase h)
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁.2.eqTm_inv with ⟨_, hs, _⟩
    rcases ih₂.2.eqTm_inv with ⟨_, _, hu⟩
    refine ⟨fun γ hγ => ?_, hs.eqTm hu⟩
    rcases Finset.mem_union.mp hγ with h | h
    · exact ih₁.1 γ h
    · exact ih₂.1 γ h
  | sym _ ih =>
    rcases ih.2.eqTm_inv with ⟨_, hφ, hψ⟩
    exact ⟨ih.1, hψ.eqTm hφ⟩

/-- Cast the hypothesis set of a `ProofV5` along a propositional set equality. -/
@[expose] def ProofV5.castHyps {sig : Signature} {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm} {φ : Tm}
    (h : Γ₁ = Γ₂) (d : ProofV5 sig ctx Γ₁ φ) : ProofV5 sig ctx Γ₂ φ :=
  h ▸ d

/-- Cast the conclusion of a `ProofV5` along a propositional term equality. -/
@[expose] def ProofV5.castConcl {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ₁ φ₂ : Tm}
    (h : φ₁ = φ₂) (d : ProofV5 sig ctx Γ φ₁) : ProofV5 sig ctx Γ φ₂ :=
  h ▸ d

/-- Cast the hypothesis set of a `ProofV6` along a propositional set equality. -/
@[expose] def ProofV6.castHyps {sig : Signature} {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm} {φ : Tm}
    (h : Γ₁ = Γ₂) (d : ProofV6 sig ctx Γ₁ φ) : ProofV6 sig ctx Γ₂ φ :=
  h ▸ d

/-- Cast the conclusion of a `ProofV6` along a propositional term equality. -/
@[expose] def ProofV6.castConcl {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ₁ φ₂ : Tm}
    (h : φ₁ = φ₂) (d : ProofV6 sig ctx Γ φ₁) : ProofV6 sig ctx Γ φ₂ :=
  h ▸ d

@[simp] theorem ProofV5.size_castHyps {sig : Signature} {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm} {φ : Tm}
    (h : Γ₁ = Γ₂) (d : ProofV5 sig ctx Γ₁ φ) : (d.castHyps h).size = d.size := by
  subst h; rfl

@[simp] theorem ProofV5.size_castConcl {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ₁ φ₂ : Tm}
    (h : φ₁ = φ₂) (d : ProofV5 sig ctx Γ φ₁) : (d.castConcl h).size = d.size := by
  subst h; rfl

@[simp] theorem ProofV5.usesChoice_castHyps {sig : Signature} {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm}
    {φ : Tm} (h : Γ₁ = Γ₂) (d : ProofV5 sig ctx Γ₁ φ) :
    (d.castHyps h).usesChoice = d.usesChoice := by
  subst h; rfl

@[simp] theorem ProofV5.usesChoice_castConcl {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm}
    {φ₁ φ₂ : Tm} (h : φ₁ = φ₂) (d : ProofV5 sig ctx Γ φ₁) :
    (d.castConcl h).usesChoice = d.usesChoice := by
  subst h; rfl

@[simp] theorem ProofV6.usesChoice_castHyps {sig : Signature} {ctx : TyCtx} {Γ₁ Γ₂ : Finset Tm}
    {φ : Tm} (h : Γ₁ = Γ₂) (d : ProofV6 sig ctx Γ₁ φ) :
    (d.castHyps h).usesChoice = d.usesChoice := by
  subst h; rfl

@[simp] theorem ProofV6.usesChoice_castConcl {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm}
    {φ₁ φ₂ : Tm} (h : φ₁ = φ₂) (d : ProofV6 sig ctx Γ φ₁) :
    (d.castConcl h).usesChoice = d.usesChoice := by
  subst h; rfl

/-- Constructive derivation of the OpenTheory v6 rule `sym` (`main.tex:825`) inside OpenTheory
v5 using `refl`, `appThm`, and `eqMp`. -/
def ProofV5.deriveSym {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {A : Ty} {φ ψ : Tm}
    (d : ProofV5 sig ctx Γ (Tm.eqTm A φ ψ)) : ProofV5 sig ctx Γ (Tm.eqTm A ψ φ) :=
  let hφ : HasType sig ctx φ A := d.wellTyped.2.eqTm_inv.2.1
  let hEq : HasType sig ctx (.const .eq (Ty.eqTy A)) (Ty.eqTy A) :=
    .const ⟨A, hφ.wellFormed, rfl⟩
  let d1 := ProofV5.appThm (.refl hEq) d
  let d2 := ProofV5.appThm d1 (.refl hφ)
  let d3 := ProofV5.eqMp (.refl hφ) d2
  d3.castHyps (by simp)

/-- Constructive derivation of the OpenTheory v6 rule `trans` (`main.tex:819`) inside OpenTheory
v5 using `refl`, `appThm`, and `eqMp`. -/
def ProofV5.deriveTrans {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {A : Ty} {s t u : Tm}
    (d₁ : ProofV5 sig ctx Γ (Tm.eqTm A s t))
    (d₂ : ProofV5 sig ctx Δ (Tm.eqTm A t u)) : ProofV5 sig ctx (Γ ∪ Δ) (Tm.eqTm A s u) :=
  let hs : HasType sig ctx s A := d₁.wellTyped.2.eqTm_inv.2.1
  let hEqS : HasType sig ctx (.app (.const .eq (Ty.eqTy A)) s) (Ty.arrow A Ty.bool) :=
    .app (.const ⟨A, hs.wellFormed, rfl⟩) hs
  let dApp := ProofV5.appThm (.refl hEqS) d₂
  let dRes := ProofV5.eqMp d₁ dApp
  dRes.castHyps (by simp [Finset.union_comm])

/-- Constructive derivation of the OpenTheory v6 rule `proveHyp` (`main.tex:810`) inside
OpenTheory v5 using `deductAntisym` and `eqMp`. -/
def ProofV5.deriveProveHyp {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm}
    (d₁ : ProofV5 sig ctx Γ φ) (d₂ : ProofV5 sig ctx Δ ψ) :
    ProofV5 sig ctx (Γ ∪ (Δ.erase φ)) ψ :=
  let dEq := ProofV5.deductAntisym d₁ d₂
  let dRes := ProofV5.eqMp d₁ dEq
  dRes.castHyps (by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    tauto)

/-- Exact size of the OpenTheory v5 macro expansion of `sym`. -/
theorem proofSize_deriveSym_v5 {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {A : Ty} {φ ψ : Tm}
    (d : ProofV5 sig ctx Γ (Tm.eqTm A φ ψ)) :
    (ProofV5.deriveSym d).size = d.size + 6 := by
  dsimp only [ProofV5.deriveSym]
  rw [ProofV5.size_castHyps]
  simp only [ProofV5.size]
  omega

/-- Exact size of the OpenTheory v5 macro expansion of `trans`. -/
theorem proofSize_deriveTrans_v5 {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {A : Ty}
    {s t u : Tm} (d₁ : ProofV5 sig ctx Γ (Tm.eqTm A s t))
    (d₂ : ProofV5 sig ctx Δ (Tm.eqTm A t u)) :
    (ProofV5.deriveTrans d₁ d₂).size = d₁.size + d₂.size + 3 := by
  dsimp only [ProofV5.deriveTrans]
  rw [ProofV5.size_castHyps]
  simp only [ProofV5.size]
  omega

/-- Exact size of the OpenTheory v5 macro expansion of `proveHyp`. -/
theorem proofSize_deriveProveHyp_v5 {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm}
    (d₁ : ProofV5 sig ctx Γ φ) (d₂ : ProofV5 sig ctx Δ ψ) :
    (ProofV5.deriveProveHyp d₁ d₂).size = 2 * d₁.size + d₂.size + 2 := by
  dsimp only [ProofV5.deriveProveHyp]
  rw [ProofV5.size_castHyps]
  simp only [ProofV5.size]
  omega

/-- Native OpenTheory v6 `sym` has strictly smaller proof-tree size than its v5 macro expansion
(`main.tex:1259`). -/
theorem proofSize_sym_v6_lt_v5 {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {A : Ty} {φ ψ : Tm}
    (d₅ : ProofV5 sig ctx Γ (Tm.eqTm A φ ψ)) (d₆ : ProofV6 sig ctx Γ (Tm.eqTm A φ ψ))
    (hsize : d₆.size = d₅.size) :
    (ProofV6.sym d₆).size < (ProofV5.deriveSym d₅).size := by
  rw [ProofV6.size, proofSize_deriveSym_v5, hsize]
  omega

/-- Native OpenTheory v6 `trans` has strictly smaller proof-tree size than its v5 macro expansion
(`main.tex:1259`). -/
theorem proofSize_trans_v6_lt_v5 {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {A : Ty}
    {s t u : Tm}
    (d₁ : ProofV5 sig ctx Γ (Tm.eqTm A s t)) (d₂ : ProofV5 sig ctx Δ (Tm.eqTm A t u))
    (e₁ : ProofV6 sig ctx Γ (Tm.eqTm A s t)) (e₂ : ProofV6 sig ctx Δ (Tm.eqTm A t u))
    (h₁ : e₁.size = d₁.size) (h₂ : e₂.size = d₂.size) :
    (ProofV6.trans e₁ e₂).size < (ProofV5.deriveTrans d₁ d₂).size := by
  rw [ProofV6.size, proofSize_deriveTrans_v5, h₁, h₂]
  omega

/-- Native OpenTheory v6 `proveHyp` has strictly smaller proof-tree size than its v5 macro
expansion (`main.tex:1259`). -/
theorem proofSize_proveHyp_v6_lt_v5 {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {φ ψ : Tm}
    (d₁ : ProofV5 sig ctx Γ φ) (d₂ : ProofV5 sig ctx Δ ψ)
    (e₁ : ProofV6 sig ctx Γ φ) (e₂ : ProofV6 sig ctx Δ ψ)
    (h₁ : e₁.size = d₁.size) (h₂ : e₂.size = d₂.size) :
    (ProofV6.proveHyp e₁ e₂).size < (ProofV5.deriveProveHyp d₁ d₂).size := by
  rw [ProofV6.size, proofSize_deriveProveHyp_v5, h₁, h₂]
  have hpos : 0 < d₁.size := by cases d₁ <;> simp [ProofV5.size] <;> omega
  omega

/-- Constructive derivation of the updated v6 `defineTypeOp` second equation inside OpenTheory v5
(`main.tex:836`). -/
def ProofV5.deriveDefineTypeOpRepAbsV6 {sig : Signature} {ctx ctxw : TyCtx}
    (d : TypeOpDef) (r : VarId) {t : Tm}
    (hd : d ∈ sig.typeOpDefs) (hR : d.repTy.WellFormed)
    (hpred : HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool))
    (hctxw : TyCtx.WellFormed ctxw)
    (dw : ProofV5 sig ctxw ∅ (.app d.pred t)) :
    ProofV5 sig ctx ∅ (d.repAbsEqV6 r) :=
  let dV5 : ProofV5 sig (TyCtx.extend ctx r d.repTy) ∅ (d.repAbsEqV5 r) :=
    ProofV5.defineTypeOpRepAbs d r hd hR hpred (TyCtx.extend_self ctx r d.repTy) hctxw dw
  let dSym := ProofV5.deriveSym dV5
  ProofV5.absThm hR (fun _ h => by simp at h) dSym

/-- Constructive derivation of the OpenTheory v5 `defineTypeOp` second equation inside OpenTheory
v6 (`main.tex:796`). -/
def ProofV6.deriveDefineTypeOpRepAbsV5 {sig : Signature} {ctx ctxw : TyCtx}
    (d : TypeOpDef) (r : VarId) {t : Tm}
    (hd : d ∈ sig.typeOpDefs) (hR : d.repTy.WellFormed)
    (hpred : HasType sig TyCtx.empty d.pred (Ty.arrow d.repTy Ty.bool))
    (hr : ctx r = some d.repTy) (hctxw : TyCtx.WellFormed ctxw)
    (dw : ProofV6 sig ctxw ∅ (.app d.pred t)) :
    ProofV6 sig ctx ∅ (d.repAbsEqV5 r) :=
  let dV6 := ProofV6.defineTypeOpRepAbsV6 d r hd hR hpred hctxw dw
  let hvar : HasType sig ctx (.var r) d.repTy := .var hr hR
  let hvarExt : HasType sig (TyCtx.extend ctx r d.repTy) (.var r) d.repTy :=
    .var (TyCtx.extend_self ctx r d.repTy) hR
  let habsExt : HasType sig (TyCtx.extend ctx r d.repTy) (.const (.custom d.absName) d.absTy)
      d.absTy := .const (Signature.hasConstType_abs hd hR)
  let hrepExt : HasType sig (TyCtx.extend ctx r d.repTy) (.const (.custom d.repName) d.repTyFn)
      d.repTyFn := .const (Signature.hasConstType_rep hd hR)
  let hpredExt : HasType sig (TyCtx.extend ctx r d.repTy) d.pred (Ty.arrow d.repTy Ty.bool) :=
    hpred.weakenCtx (fun _ _ h => by simp at h)
  let dApp := ProofV6.appThm dV6 (.refl hvar)
  let dBetaL : ProofV6 sig ctx ∅
      (Tm.eqTm Ty.bool (.app (.abs r d.repTy (.app d.pred (.var r))) (.var r))
        (.app d.pred (.var r))) :=
    (ProofV6.betaConv hR (.app hpredExt hvarExt) hvar).castConcl
      (by rw [Tm.substSingle_var_self_id])
  let rhsBody := Tm.eqTm d.repTy
    (.app (.const (.custom d.repName) d.repTyFn)
      (.app (.const (.custom d.absName) d.absTy) (.var r)))
    (.var r)
  let dBetaR : ProofV6 sig ctx ∅
      (Tm.eqTm Ty.bool (.app (.abs r d.repTy rhsBody) (.var r)) rhsBody) :=
    let hBody := (HasType.app hrepExt (HasType.app habsExt hvarExt)).eqTm hvarExt
    (ProofV6.betaConv hR hBody hvar).castConcl (by rw [Tm.substSingle_var_self_id])
  let dStep1 := ProofV6.trans (.sym dBetaR) (.sym dApp)
  let dStep2 := ProofV6.trans dStep1 dBetaL
  dStep2.castHyps (by simp)

/-- Constructive compiler translating any OpenTheory v5 proof tree into an OpenTheory v6 proof
tree of the exact same sequent. -/
def ProofV5.toV6 {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV5 sig ctx Γ φ → ProofV6 sig ctx Γ φ
  | .refl ht => .refl ht
  | .assume hφ => .assume hφ
  | .eqMp d₁ d₂ => .eqMp d₁.toV6 d₂.toV6
  | .absThm hA hfv d => .absThm hA hfv d.toV6
  | .appThm d₁ d₂ => .appThm d₁.toV6 d₂.toV6
  | .deductAntisym d₁ d₂ => .deductAntisym d₁.toV6 d₂.toV6
  | .subst σ hσ d => .subst σ hσ d.toV6
  | .betaConv hA ht hu => .betaConv hA ht hu
  | .defineConst d hd hT hrhs => .defineConst d hd hT hrhs
  | .defineTypeOpAbsRep d a hd hR hpred ha hctxw dw =>
    .defineTypeOpAbsRep d a hd hR hpred ha hctxw dw.toV6
  | .defineTypeOpRepAbs d r hd hR hpred hr hctxw dw =>
    ProofV6.deriveDefineTypeOpRepAbsV5 d r hd hR hpred hr hctxw dw.toV6

/-- Constructive compiler translating any OpenTheory v6 proof tree into an OpenTheory v5 proof
tree of the exact same sequent. -/
def ProofV6.toV5 {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm} :
    ProofV6 sig ctx Γ φ → ProofV5 sig ctx Γ φ
  | .refl ht => .refl ht
  | .assume hφ => .assume hφ
  | .eqMp d₁ d₂ => .eqMp d₁.toV5 d₂.toV5
  | .absThm hA hfv d => .absThm hA hfv d.toV5
  | .appThm d₁ d₂ => .appThm d₁.toV5 d₂.toV5
  | .deductAntisym d₁ d₂ => .deductAntisym d₁.toV5 d₂.toV5
  | .subst σ hσ d => .subst σ hσ d.toV5
  | .betaConv hA ht hu => .betaConv hA ht hu
  | .defineConst d hd hT hrhs => .defineConst d hd hT hrhs
  | .defineTypeOpAbsRep d a hd hR hpred ha hctxw dw =>
    .defineTypeOpAbsRep d a hd hR hpred ha hctxw dw.toV5
  | .defineTypeOpRepAbsV6 d r hd hR hpred hctxw dw =>
    ProofV5.deriveDefineTypeOpRepAbsV6 d r hd hR hpred hctxw dw.toV5
  | .proveHyp d₁ d₂ => ProofV5.deriveProveHyp d₁.toV5 d₂.toV5
  | .trans d₁ d₂ => ProofV5.deriveTrans d₁.toV5 d₂.toV5
  | .sym d => ProofV5.deriveSym d.toV5

/-- **Conservativity / Deductive Equivalence of OpenTheory v6 over OpenTheory v5**:
a HOL sequent is derivable in OpenTheory version 6 (Table 2, `main.tex:1280-1291`) if and only if
it is derivable in OpenTheory version 5 (Table 1, `main.tex:1159-1172`). -/
theorem derivableV6_iff_derivableV5 (sig : Signature) (seq : Sequent) :
    Cslib.Logic.InferenceSystem.DerivableIn (OpenTheoryV6System sig) seq ↔
    Cslib.Logic.InferenceSystem.DerivableIn (OpenTheoryV5System sig) seq :=
  ⟨fun ⟨d⟩ => ⟨d.toV5⟩, fun ⟨d⟩ => ⟨d.toV6⟩⟩

private theorem usesChoice_deriveSym {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {A : Ty}
    {φ ψ : Tm} (d : ProofV5 sig ctx Γ (Tm.eqTm A φ ψ)) (h : d.usesChoice = false) :
    (ProofV5.deriveSym d).usesChoice = false := by
  have hconcl := d.concl_usesChoice_eq_false h
  simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hconcl
  dsimp only [ProofV5.deriveSym]
  rw [ProofV5.usesChoice_castHyps]
  simp [ProofV5.usesChoice, h, hconcl.1]

private theorem usesChoice_deriveTrans {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm} {A : Ty}
    {s t u : Tm} (d₁ : ProofV5 sig ctx Γ (Tm.eqTm A s t))
    (d₂ : ProofV5 sig ctx Δ (Tm.eqTm A t u))
    (h₁ : d₁.usesChoice = false) (h₂ : d₂.usesChoice = false) :
    (ProofV5.deriveTrans d₁ d₂).usesChoice = false := by
  have hconcl := d₁.concl_usesChoice_eq_false h₁
  simp only [Tm.usesChoice_eqTm, Bool.or_eq_false_iff] at hconcl
  dsimp only [ProofV5.deriveTrans]
  rw [ProofV5.usesChoice_castHyps]
  simp [ProofV5.usesChoice, h₁, h₂, hconcl.1]

private theorem usesChoice_deriveProveHyp {sig : Signature} {ctx : TyCtx} {Γ Δ : Finset Tm}
    {φ ψ : Tm} (d₁ : ProofV5 sig ctx Γ φ) (d₂ : ProofV5 sig ctx Δ ψ)
    (h₁ : d₁.usesChoice = false) (h₂ : d₂.usesChoice = false) :
    (ProofV5.deriveProveHyp d₁ d₂).usesChoice = false := by
  dsimp only [ProofV5.deriveProveHyp]
  rw [ProofV5.usesChoice_castHyps]
  simp [ProofV5.usesChoice, h₁, h₂]

/-- Translating a constructive (choice-free) OpenTheory v5 proof to v6 preserves constructivity. -/
theorem ProofV5.usesChoice_toV6_eq_false {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV5 sig ctx Γ φ) (h : d.usesChoice = false) : d.toV6.usesChoice = false := by
  induction d with
  | refl _ => exact h
  | assume _ => exact h
  | eqMp _ _ ih₁ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV5.toV6, ProofV6.usesChoice, ih₁ h.1, ih₂ h.2]
  | absThm _ _ _ ih => exact ih h
  | appThm _ _ ih₁ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV5.toV6, ProofV6.usesChoice, ih₁ h.1, ih₂ h.2]
  | deductAntisym _ _ ih₁ ih₂ =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV5.toV6, ProofV6.usesChoice, ih₁ h.1, ih₂ h.2]
  | subst _ _ _ ih =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV5.toV6, ProofV6.usesChoice, ih h.1, h.2]
  | betaConv _ _ _ => exact h
  | defineConst _ _ _ _ => exact h
  | defineTypeOpAbsRep _ _ _ _ _ _ _ _ ih =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV5.toV6, ProofV6.usesChoice, h.1, ih h.2]
  | defineTypeOpRepAbs _ _ _ _ _ _ _ _ ih =>
    simp only [ProofV5.usesChoice, Bool.or_eq_false_iff] at h
    dsimp only [ProofV5.toV6, ProofV6.deriveDefineTypeOpRepAbsV5]
    rw [ProofV6.usesChoice_castHyps]
    simp only [ProofV6.usesChoice, ProofV6.usesChoice_castConcl, Tm.usesChoice_var,
      Tm.usesChoice_app, Tm.usesChoice_const_eq, Tm.usesChoice_const_custom, h.1, ih h.2,
      Bool.or_self]

/-- Translating a constructive (choice-free) OpenTheory v6 proof to v5 preserves constructivity. -/
theorem ProofV6.usesChoice_toV5_eq_false {sig : Signature} {ctx : TyCtx} {Γ : Finset Tm} {φ : Tm}
    (d : ProofV6 sig ctx Γ φ) (h : d.usesChoice = false) : d.toV5.usesChoice = false := by
  induction d with
  | refl _ => exact h
  | assume _ => exact h
  | eqMp _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV6.toV5, ProofV5.usesChoice, ih₁ h.1, ih₂ h.2]
  | absThm _ _ _ ih => exact ih h
  | appThm _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV6.toV5, ProofV5.usesChoice, ih₁ h.1, ih₂ h.2]
  | deductAntisym _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV6.toV5, ProofV5.usesChoice, ih₁ h.1, ih₂ h.2]
  | subst _ _ _ ih =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV6.toV5, ProofV5.usesChoice, ih h.1, h.2]
  | betaConv _ _ _ => exact h
  | defineConst _ _ _ _ => exact h
  | defineTypeOpAbsRep _ _ _ _ _ _ _ _ ih =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    simp [ProofV6.toV5, ProofV5.usesChoice, h.1, ih h.2]
  | defineTypeOpRepAbsV6 _ _ _ _ _ _ _ ih =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    dsimp only [ProofV6.toV5, ProofV5.deriveDefineTypeOpRepAbsV6, ProofV5.usesChoice]
    exact usesChoice_deriveSym _ (by simp [ProofV5.usesChoice, h.1, ih h.2])
  | proveHyp _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    exact usesChoice_deriveProveHyp _ _ (ih₁ h.1) (ih₂ h.2)
  | trans _ _ ih₁ ih₂ =>
    simp only [ProofV6.usesChoice, Bool.or_eq_false_iff] at h
    exact usesChoice_deriveTrans _ _ (ih₁ h.1) (ih₂ h.2)
  | sym _ ih =>
    exact usesChoice_deriveSym _ (ih h)

end Papers.arxiv_2412_20947
