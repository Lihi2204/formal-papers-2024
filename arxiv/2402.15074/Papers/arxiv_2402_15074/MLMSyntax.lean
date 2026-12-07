module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v5),
   https://arxiv.org/abs/2402.15074v5, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

/-!
# Formal Syntax and Capture-Avoiding Substitution of `MLM`

This module formalizes the raw syntax, free variables, capture-avoiding substitution, typing
contexts, syntactic abbreviations, and $\alpha$-equivalence of Setzer's intensional Martin-Löf type
theory with one Mahlo universe $\mathbf{MLM}$ from Yuta Takahashi, *Interpretation of Inaccessible
Sets in Martin-Löf Type Theory with One Mahlo Universe* (`arXiv:2402.15074v5`). All definitions and
theorems in this module hold under standard Lean axioms.

1. **Pre-terms and pre-types**: `PreTerm` (all 35 raw term constructors) and `PreType` (all 10 raw
   type constructors).
2. **Variables, capture-avoiding substitution, contexts, and abbreviations**: `freeVarsTerm`,
   `freeVarsType`, `freshVar`, `renameTerm`, `renameType`, `substTerm`, `substType`, `substType3`,
   `MLMCtx`, `ctxVars`, `substCtx`, `arrowTy`, `prodTy`, `famMTy`, `firstOrderOpTy`,
   `decodeSubTy`, `proj1Term`, and `proj2Term`.
3. **Locally nameless normal forms, $\alpha$-equivalence, and substitution laws**: `AlphaEqTerm`,
   `AlphaEqType`, identity/disjointness/composition laws of capture-avoiding substitution, and
   binder renaming lemmas.

## Main declarations
* `Papers.arxiv_2402_15074.PreTerm`, `Papers.arxiv_2402_15074.PreType`
* `Papers.arxiv_2402_15074.freeVarsTerm`, `Papers.arxiv_2402_15074.freeVarsType`
* `Papers.arxiv_2402_15074.substTerm`, `Papers.arxiv_2402_15074.substType`
* `Papers.arxiv_2402_15074.MLMCtx`, `Papers.arxiv_2402_15074.ctxVars`,
  `Papers.arxiv_2402_15074.substCtx`
* `Papers.arxiv_2402_15074.AlphaEqTerm`, `Papers.arxiv_2402_15074.AlphaEqType`
* `Papers.arxiv_2402_15074.alphaEqType_substType_comp`,
  `Papers.arxiv_2402_15074.alphaEqType_sigma_rename`

## Source correspondence
* `mahlo_czf_final.tex` (`arXiv:2402.15074v5`):
  - Section 2.1 (`\label{sec:mlm}`, lines 252–268, 389–397): `PreTerm`,
    `PreType`, `freeVarsTerm`, `freeVarsType`, `substTerm`, `substType`, `MLMCtx`, `ctxVars`,
    `substCtx`, `AlphaEqTerm`, `AlphaEqType`, `arrowTy`, `prodTy`, `famMTy`, `firstOrderOpTy`,
    `decodeSubTy`, `proj1Term`, `proj2Term`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

/-! ### 1. Pre-Terms and Pre-Types -/

/-- Raw pre-terms of $\mathbf{MLM}$, using `ℕ` for syntactic variable names. -/
inductive PreTerm where
  | var (x : ℕ) | zero | finLit (m n : ℕ) | lam (x : ℕ) (a : PreTerm) | app (a b : PreTerm)
  | pair (a b : PreTerm) | elimSigma (a b : PreTerm) | inl (a : PreTerm) | inr (a : PreTerm)
  | elimSum (d c₁ c₂ : PreTerm) | succ (a : PreTerm) | elimNat (a b c : PreTerm)
  | elimFin (n : ℕ) (a : PreTerm) (bs : Fin n → PreTerm)
  | sup (a b : PreTerm) | elimW (a b : PreTerm) | refl (a : PreTerm) | elimId (d c : PreTerm)
  | natCodeM | finCodeM (n : ℕ) | piCodeM (a b : PreTerm) | sigmaCodeM (a b : PreTerm)
  | sumCodeM (a b : PreTerm) | wCodeM (a b : PreTerm) | idCodeM (a b c : PreTerm)
  | uCodeM (f : PreTerm) | decodeSubM (f a : PreTerm)
  | res0 (f a b : PreTerm) | res1 (f a b c : PreTerm)
  | natCodeSub (f : PreTerm) | finCodeSub (f : PreTerm) (n : ℕ) | piCodeSub (f a b : PreTerm)
  | sigmaCodeSub (f a b : PreTerm) | sumCodeSub (f a b : PreTerm) | wCodeSub (f a b : PreTerm)
  | idCodeSub (f a b c : PreTerm)

/-- Raw pre-types of $\mathbf{MLM}$. -/
inductive PreType where
  | natTy | finTy (n : ℕ) | mahloTy | subUTy (f : PreTerm)
  | piTy (x : ℕ) (A B : PreType) | sigmaTy (x : ℕ) (A B : PreType) | sumTy (A B : PreType)
  | wTy (x : ℕ) (A B : PreType) | idTy (A : PreType) (a b : PreTerm) | decodeMTy (a : PreTerm)

/-! ### 2. Variables, Capture-Avoiding Substitution, Contexts, and Abbreviations -/

/-- Set $\mathrm{FV}(e)$ of free syntactic variables of a pre-term `e`. -/
def freeVarsTerm : PreTerm → Finset ℕ
  | .var x => {x}
  | .zero | .finLit _ _ | .natCodeM | .finCodeM _ => ∅
  | .lam x a => (freeVarsTerm a).erase x
  | .inl a | .inr a | .succ a | .refl a | .uCodeM a | .natCodeSub a | .finCodeSub a _ =>
      freeVarsTerm a
  | .app a b | .pair a b | .elimSigma a b | .sup a b | .elimW a b | .elimId a b
  | .piCodeM a b | .sigmaCodeM a b | .sumCodeM a b | .wCodeM a b | .decodeSubM a b =>
      freeVarsTerm a ∪ freeVarsTerm b
  | .elimSum a b c | .elimNat a b c | .idCodeM a b c | .res0 a b c
  | .piCodeSub a b c | .sigmaCodeSub a b c | .sumCodeSub a b c | .wCodeSub a b c =>
      freeVarsTerm a ∪ freeVarsTerm b ∪ freeVarsTerm c
  | .res1 f a b c | .idCodeSub f a b c =>
      freeVarsTerm f ∪ freeVarsTerm a ∪ freeVarsTerm b ∪ freeVarsTerm c
  | .elimFin _ a bs => freeVarsTerm a ∪ Finset.univ.biUnion fun i ↦ freeVarsTerm (bs i)

/-- Free variables of a variable term `PreTerm.var x`. -/
@[simp] theorem freeVarsTerm_var (x : ℕ) : freeVarsTerm (.var x) = {x} := by rfl

/-- Free variables of a $\lambda$-abstraction `PreTerm.lam x a`. -/
@[simp] theorem freeVarsTerm_lam (x : ℕ) (a : PreTerm) :
    freeVarsTerm (.lam x a) = (freeVarsTerm a).erase x := by rfl

/-- Set $\mathrm{FV}(A)$ of free syntactic variables of a pre-type `A`. -/
def freeVarsType : PreType → Finset ℕ
  | .natTy | .finTy _ | .mahloTy => ∅
  | .subUTy f | .decodeMTy f => freeVarsTerm f
  | .piTy x A B | .sigmaTy x A B | .wTy x A B => freeVarsType A ∪ (freeVarsType B).erase x
  | .sumTy A B => freeVarsType A ∪ freeVarsType B
  | .idTy A a b => freeVarsType A ∪ freeVarsTerm a ∪ freeVarsTerm b

/-- Free variables of `PreType.natTy`. -/
@[simp] theorem freeVarsType_natTy : freeVarsType .natTy = ∅ := by rfl

/-- Free variables of `PreType.finTy n`. -/
@[simp] theorem freeVarsType_finTy (n : ℕ) : freeVarsType (.finTy n) = ∅ := by rfl

/-- Free variables of `PreType.mahloTy`. -/
@[simp] theorem freeVarsType_mahloTy : freeVarsType .mahloTy = ∅ := by rfl

/-- Free variables of `PreType.subUTy f`. -/
@[simp] theorem freeVarsType_subUTy (f : PreTerm) :
    freeVarsType (.subUTy f) = freeVarsTerm f := by rfl

/-- Free variables of `PreType.decodeMTy a`. -/
@[simp] theorem freeVarsType_decodeMTy (a : PreTerm) :
    freeVarsType (.decodeMTy a) = freeVarsTerm a := by rfl

/-- Free variables of `PreType.piTy x A B`. -/
@[simp] theorem freeVarsType_piTy (x : ℕ) (A B : PreType) :
    freeVarsType (.piTy x A B) = freeVarsType A ∪ (freeVarsType B).erase x := by rfl

/-- Free variables of `PreType.sigmaTy x A B`. -/
@[simp] theorem freeVarsType_sigmaTy (x : ℕ) (A B : PreType) :
    freeVarsType (.sigmaTy x A B) = freeVarsType A ∪ (freeVarsType B).erase x := by rfl

/-- Free variables of `PreType.sumTy A B`. -/
@[simp] theorem freeVarsType_sumTy (A B : PreType) :
    freeVarsType (.sumTy A B) = freeVarsType A ∪ freeVarsType B := by rfl

/-- Free variables of `PreType.wTy x A B`. -/
@[simp] theorem freeVarsType_wTy (x : ℕ) (A B : PreType) :
    freeVarsType (.wTy x A B) = freeVarsType A ∪ (freeVarsType B).erase x := by rfl

/-- Free variables of `PreType.idTy A a b`. -/
@[simp] theorem freeVarsType_idTy (A : PreType) (a b : PreTerm) :
    freeVarsType (.idTy A a b) = freeVarsType A ∪ freeVarsTerm a ∪ freeVarsTerm b := by rfl

/-- Canonical fresh syntactic variable strictly greater than every element of `S`. -/
def freshVar (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.max' h + 1 else 0

/-- `freshVar S` never belongs to `S`. -/
theorem freshVar_notMem (S : Finset ℕ) : freshVar S ∉ S := by
  intro hm; have hne : S.Nonempty := ⟨_, hm⟩
  have hle : freshVar S ≤ S.max' hne := Finset.le_max' S _ hm
  simp only [freshVar, hne, ↓reduceDIte] at hle; omega

private def psubstTerm (ρ : ℕ → PreTerm) (dom : Finset ℕ) : PreTerm → PreTerm
  | .var z => if z ∈ dom then ρ z else .var z
  | .zero => .zero | .finLit m n => .finLit m n
  | .natCodeM => .natCodeM | .finCodeM n => .finCodeM n
  | .lam y a =>
      let dom' := (dom ∩ freeVarsTerm a).erase y
      let fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
      if y ∈ fvImg then
        let y' := freshVar (insert y (freeVarsTerm a ∪ fvImg))
        .lam y' (psubstTerm (Function.update ρ y (.var y')) (insert y dom') a)
      else .lam y (psubstTerm ρ dom' a)
  | .app a b => .app (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .pair a b => .pair (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .elimSigma a b => .elimSigma (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .inl a => .inl (psubstTerm ρ dom a) | .inr a => .inr (psubstTerm ρ dom a)
  | .elimSum a b c => .elimSum (psubstTerm ρ dom a) (psubstTerm ρ dom b) (psubstTerm ρ dom c)
  | .succ a => .succ (psubstTerm ρ dom a) | .refl a => .refl (psubstTerm ρ dom a)
  | .elimNat a b c => .elimNat (psubstTerm ρ dom a) (psubstTerm ρ dom b) (psubstTerm ρ dom c)
  | .elimFin n a bs => .elimFin n (psubstTerm ρ dom a) (fun i ↦ psubstTerm ρ dom (bs i))
  | .sup a b => .sup (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .elimW a b => .elimW (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .elimId a b => .elimId (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .piCodeM a b => .piCodeM (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .sigmaCodeM a b => .sigmaCodeM (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .sumCodeM a b => .sumCodeM (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .wCodeM a b => .wCodeM (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .idCodeM a b c => .idCodeM (psubstTerm ρ dom a) (psubstTerm ρ dom b) (psubstTerm ρ dom c)
  | .uCodeM f => .uCodeM (psubstTerm ρ dom f) | .natCodeSub f => .natCodeSub (psubstTerm ρ dom f)
  | .decodeSubM f a => .decodeSubM (psubstTerm ρ dom f) (psubstTerm ρ dom a)
  | .res0 f a b => .res0 (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .res1 f a b c =>
      .res1 (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b) (psubstTerm ρ dom c)
  | .finCodeSub f n => .finCodeSub (psubstTerm ρ dom f) n
  | .piCodeSub f a b => .piCodeSub (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .sigmaCodeSub f a b =>
      .sigmaCodeSub (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .sumCodeSub f a b => .sumCodeSub (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .wCodeSub f a b => .wCodeSub (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .idCodeSub f a b c =>
      .idCodeSub (psubstTerm ρ dom f) (psubstTerm ρ dom a) (psubstTerm ρ dom b) (psubstTerm ρ dom c)

private def psubstType (ρ : ℕ → PreTerm) (dom : Finset ℕ) : PreType → PreType
  | .natTy => .natTy | .finTy n => .finTy n | .mahloTy => .mahloTy
  | .subUTy f => .subUTy (psubstTerm ρ dom f)
  | .piTy y D E =>
      let dom' := (dom ∩ freeVarsType E).erase y
      let fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
      if y ∈ fvImg then
        let y' := freshVar (insert y (freeVarsType E ∪ fvImg))
        .piTy y' (psubstType ρ dom D) (psubstType (Function.update ρ y (.var y')) (insert y dom') E)
      else .piTy y (psubstType ρ dom D) (psubstType ρ dom' E)
  | .sigmaTy y D E =>
      let dom' := (dom ∩ freeVarsType E).erase y
      let fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
      if y ∈ fvImg then
        let y' := freshVar (insert y (freeVarsType E ∪ fvImg))
        .sigmaTy y' (psubstType ρ dom D)
          (psubstType (Function.update ρ y (.var y')) (insert y dom') E)
      else .sigmaTy y (psubstType ρ dom D) (psubstType ρ dom' E)
  | .sumTy D E => .sumTy (psubstType ρ dom D) (psubstType ρ dom E)
  | .wTy y D E =>
      let dom' := (dom ∩ freeVarsType E).erase y
      let fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
      if y ∈ fvImg then
        let y' := freshVar (insert y (freeVarsType E ∪ fvImg))
        .wTy y' (psubstType ρ dom D) (psubstType (Function.update ρ y (.var y')) (insert y dom') E)
      else .wTy y (psubstType ρ dom D) (psubstType ρ dom' E)
  | .idTy D a b => .idTy (psubstType ρ dom D) (psubstTerm ρ dom a) (psubstTerm ρ dom b)
  | .decodeMTy a => .decodeMTy (psubstTerm ρ dom a)

/-- Capture-avoiding variable renaming of free occurrences of `x` to `y` in a pre-term. -/
def renameTerm (x y : ℕ) (e : PreTerm) : PreTerm := psubstTerm (fun _ ↦ .var y) {x} e

/-- Capture-avoiding variable renaming of free occurrences of `x` to `y` in a pre-type. -/
def renameType (x y : ℕ) (A : PreType) : PreType := psubstType (fun _ ↦ .var y) {x} A

/-- Capture-avoiding single-variable substitution $e[s / x]$ on pre-terms. -/
def substTerm (e : PreTerm) (x : ℕ) (s : PreTerm) : PreTerm := psubstTerm (fun _ ↦ s) {x} e

/-- Capture-avoiding single-variable substitution $A[s / x]$ on pre-types. -/
def substType (A : PreType) (x : ℕ) (s : PreTerm) : PreType := psubstType (fun _ ↦ s) {x} A

/-- Substituting `s` for `x` in `PreTerm.var x` yields `s`. -/
@[simp] theorem substTerm_var_eq (x : ℕ) (s : PreTerm) : substTerm (.var x) x s = s := by
  simp [substTerm, psubstTerm]

/-- Consecutive 3-variable substitution $C[e_1 / x, e_2 / y, e_3 / z]$ for $\mathrm{Id}$-rules. -/
@[expose] def substType3 (C : PreType) (x : ℕ) (e₁ : PreTerm) (y : ℕ) (e₂ : PreTerm)
    (z : ℕ) (e₃ : PreTerm) : PreType :=
  substType (substType (substType C x e₁) y e₂) z e₃

/-- Ordered typing contexts $\Gamma = (x_1 : A_1, \ldots, x_k : A_k)$ in $\mathbf{MLM}$. -/
abbrev MLMCtx := List (ℕ × PreType)

/-- Declared variable set $\mathrm{Var}(\Gamma)$ of a typing context $\Gamma$. -/
def ctxVars (Γ : MLMCtx) : Finset ℕ := Γ.foldr (fun p acc ↦ insert p.1 acc) ∅

/-- Telescope substitution $\Delta[a / x]$ on a context suffix $\Delta$. -/
def substCtx (Δ : MLMCtx) (x : ℕ) (a : PreTerm) : MLMCtx :=
  Δ.map fun p ↦ (p.1, substType p.2 x a)

/-- The empty context has no declared variables. -/
@[simp] theorem ctxVars_nil : ctxVars [] = ∅ := by rfl

/-- Declared variables of an extended context `p :: Γ`. -/
@[simp] theorem ctxVars_cons (p : ℕ × PreType) (Γ : MLMCtx) :
    ctxVars (p :: Γ) = insert p.1 (ctxVars Γ) := by rfl

/-- Declared variables of a concatenated context `Γ ++ Δ`. -/
@[simp] theorem ctxVars_append (Γ Δ : MLMCtx) : ctxVars (Γ ++ Δ) = ctxVars Γ ∪ ctxVars Δ := by
  induction Γ with
  | nil => simp
  | cons p Γ ih => simp [ih, Finset.insert_union]

/-- Telescope substitution on the empty context suffix is empty. -/
@[simp] theorem substCtx_nil (x : ℕ) (a : PreTerm) : substCtx [] x a = [] := by rfl

/-- Telescope substitution on a `cons` context suffix. -/
@[simp] theorem substCtx_cons (p : ℕ × PreType) (Δ : MLMCtx) (x : ℕ) (a : PreTerm) :
    substCtx (p :: Δ) x a = (p.1, substType p.2 x a) :: substCtx Δ x a := by rfl

/-- Telescope substitution distributes over context concatenation. -/
@[simp] theorem substCtx_append (Γ Δ : MLMCtx) (x : ℕ) (a : PreTerm) :
    substCtx (Γ ++ Δ) x a = substCtx Γ x a ++ substCtx Δ x a := by
  simp [substCtx]

/-- Telescope substitution preserves the set of declared context variables. -/
@[simp] theorem ctxVars_substCtx (Δ : MLMCtx) (x : ℕ) (a : PreTerm) :
    ctxVars (substCtx Δ x a) = ctxVars Δ := by
  induction Δ with
  | nil => rfl
  | cons p Δ ih => simp [ih]

/-- Non-dependent function type $A \to B := \Pi_{(x : A)} B$ with fresh
$x \notin \mathrm{FV}(A, B)$. -/
@[expose] def arrowTy (A B : PreType) : PreType :=
  .piTy (freshVar (freeVarsType A ∪ freeVarsType B)) A B

/-- Non-dependent product type $A \times B := \Sigma_{(x : A)} B$ with fresh
$x \notin \mathrm{FV}(A, B)$. -/
@[expose] def prodTy (A B : PreType) : PreType :=
  .sigmaTy (freshVar (freeVarsType A ∪ freeVarsType B)) A B

/-- Type $\mathrm{Fam}(\mathbb{M}) :=
\Sigma_{(x : \mathbb{M})} (\mathrm{T}_{\mathbb{M}}(x) \to \mathbb{M})$. -/
@[expose] def famMTy : PreType :=
  .sigmaTy 0 .mahloTy (arrowTy (.decodeMTy (.var 0)) .mahloTy)

/-- Type $\mathrm{Fam}(\mathbb{M}) \to \mathrm{Fam}(\mathbb{M})$ of first-order universe
operators. -/
@[expose] def firstOrderOpTy : PreType := arrowTy famMTy famMTy

/-- Decoded subuniverse type
$\mathrm{T}_f(a) := \mathrm{T}_{\mathbb{M}}(\widehat{\mathrm{T}}_f(a))$. -/
@[expose] def decodeSubTy (f a : PreTerm) : PreType := .decodeMTy (.decodeSubM f a)

/-- Derived first projection
$\mathsf{p}_1(c) := \mathsf{E}_{\Sigma}(c, \lambda x. \lambda y. x)$. -/
@[expose] def proj1Term (c : PreTerm) : PreTerm := .elimSigma c (.lam 0 (.lam 1 (.var 0)))

/-- Derived second projection
$\mathsf{p}_2(c) := \mathsf{E}_{\Sigma}(c, \lambda x. \lambda y. y)$. -/
@[expose] def proj2Term (c : PreTerm) : PreTerm := .elimSigma c (.lam 0 (.lam 1 (.var 1)))

/-- Free variables of a first-projection term `proj1Term c`. -/
@[simp] theorem freeVarsTerm_proj1Term (c : PreTerm) :
    freeVarsTerm (proj1Term c) = freeVarsTerm c := by
  simp [proj1Term, freeVarsTerm]

/-- Free variables of a second-projection term `proj2Term c`. -/
@[simp] theorem freeVarsTerm_proj2Term (c : PreTerm) :
    freeVarsTerm (proj2Term c) = freeVarsTerm c := by
  simp [proj2Term, freeVarsTerm]

/-! ### 3. $\alpha$-Equivalence and Substitution Laws -/

private def stepVal : ℕ ⊕ PreTerm → ℕ ⊕ PreTerm
  | .inl k => .inl (k + 1) | .inr tm => .inr tm

private def pushLN (ξ : ℕ → ℕ ⊕ PreTerm) (y : ℕ) : ℕ → ℕ ⊕ PreTerm :=
  Function.update (fun v ↦ stepVal (ξ v)) y (.inl 0)

private def evalLN (ξ : ℕ → ℕ ⊕ PreTerm) : PreTerm → PreTerm
  | .var x => match ξ x with | .inl k => .var (2 * k + 1) | .inr tm => tm
  | .zero => .zero | .finLit m n => .finLit m n
  | .natCodeM => .natCodeM | .finCodeM n => .finCodeM n
  | .lam x a => .lam 1 (evalLN (pushLN ξ x) a)
  | .app a b => .app (evalLN ξ a) (evalLN ξ b) | .pair a b => .pair (evalLN ξ a) (evalLN ξ b)
  | .elimSigma a b => .elimSigma (evalLN ξ a) (evalLN ξ b)
  | .inl a => .inl (evalLN ξ a) | .inr a => .inr (evalLN ξ a)
  | .elimSum a b c => .elimSum (evalLN ξ a) (evalLN ξ b) (evalLN ξ c)
  | .succ a => .succ (evalLN ξ a) | .refl a => .refl (evalLN ξ a)
  | .elimNat a b c => .elimNat (evalLN ξ a) (evalLN ξ b) (evalLN ξ c)
  | .elimFin n a bs => .elimFin n (evalLN ξ a) (fun i ↦ evalLN ξ (bs i))
  | .sup a b => .sup (evalLN ξ a) (evalLN ξ b) | .elimW a b => .elimW (evalLN ξ a) (evalLN ξ b)
  | .elimId a b => .elimId (evalLN ξ a) (evalLN ξ b)
  | .piCodeM a b => .piCodeM (evalLN ξ a) (evalLN ξ b)
  | .sigmaCodeM a b => .sigmaCodeM (evalLN ξ a) (evalLN ξ b)
  | .sumCodeM a b => .sumCodeM (evalLN ξ a) (evalLN ξ b)
  | .wCodeM a b => .wCodeM (evalLN ξ a) (evalLN ξ b)
  | .idCodeM a b c => .idCodeM (evalLN ξ a) (evalLN ξ b) (evalLN ξ c)
  | .uCodeM f => .uCodeM (evalLN ξ f) | .natCodeSub f => .natCodeSub (evalLN ξ f)
  | .decodeSubM f a => .decodeSubM (evalLN ξ f) (evalLN ξ a)
  | .res0 f a b => .res0 (evalLN ξ f) (evalLN ξ a) (evalLN ξ b)
  | .res1 f a b c => .res1 (evalLN ξ f) (evalLN ξ a) (evalLN ξ b) (evalLN ξ c)
  | .finCodeSub f n => .finCodeSub (evalLN ξ f) n
  | .piCodeSub f a b => .piCodeSub (evalLN ξ f) (evalLN ξ a) (evalLN ξ b)
  | .sigmaCodeSub f a b => .sigmaCodeSub (evalLN ξ f) (evalLN ξ a) (evalLN ξ b)
  | .sumCodeSub f a b => .sumCodeSub (evalLN ξ f) (evalLN ξ a) (evalLN ξ b)
  | .wCodeSub f a b => .wCodeSub (evalLN ξ f) (evalLN ξ a) (evalLN ξ b)
  | .idCodeSub f a b c => .idCodeSub (evalLN ξ f) (evalLN ξ a) (evalLN ξ b) (evalLN ξ c)

private def evalLNType (ξ : ℕ → ℕ ⊕ PreTerm) : PreType → PreType
  | .natTy => .natTy | .finTy n => .finTy n | .mahloTy => .mahloTy
  | .subUTy f => .subUTy (evalLN ξ f) | .decodeMTy a => .decodeMTy (evalLN ξ a)
  | .piTy x A B => .piTy 1 (evalLNType ξ A) (evalLNType (pushLN ξ x) B)
  | .sigmaTy x A B => .sigmaTy 1 (evalLNType ξ A) (evalLNType (pushLN ξ x) B)
  | .sumTy A B => .sumTy (evalLNType ξ A) (evalLNType ξ B)
  | .wTy x A B => .wTy 1 (evalLNType ξ A) (evalLNType (pushLN ξ x) B)
  | .idTy A a b => .idTy (evalLNType ξ A) (evalLN ξ a) (evalLN ξ b)

private def baseLN : ℕ → ℕ ⊕ PreTerm := fun v ↦ .inr (.var (2 * v))

/-- Syntactic $\alpha$-equivalence of pre-terms via canonical locally nameless normal forms. -/
def AlphaEqTerm (a b : PreTerm) : Prop := evalLN baseLN a = evalLN baseLN b

/-- Syntactic $\alpha$-equivalence of pre-types via canonical locally nameless normal forms. -/
def AlphaEqType (A B : PreType) : Prop := evalLNType baseLN A = evalLNType baseLN B

/-- Reflexivity of syntactic $\alpha$-equivalence on pre-terms. -/
theorem AlphaEqTerm.refl (a : PreTerm) : AlphaEqTerm a a := by rfl

/-- Symmetry of syntactic $\alpha$-equivalence on pre-terms. -/
theorem AlphaEqTerm.symm {a b : PreTerm} (h : AlphaEqTerm a b) : AlphaEqTerm b a := by
  exact Eq.symm h

/-- Transitivity of syntactic $\alpha$-equivalence on pre-terms. -/
theorem AlphaEqTerm.trans {a b c : PreTerm} (h₁ : AlphaEqTerm a b) (h₂ : AlphaEqTerm b c) :
    AlphaEqTerm a c := by
  exact Eq.trans h₁ h₂

/-- Reflexivity of syntactic $\alpha$-equivalence on pre-types. -/
theorem AlphaEqType.refl (A : PreType) : AlphaEqType A A := by rfl

/-- Symmetry of syntactic $\alpha$-equivalence on pre-types. -/
theorem AlphaEqType.symm {A B : PreType} (h : AlphaEqType A B) : AlphaEqType B A := by
  exact Eq.symm h

/-- Transitivity of syntactic $\alpha$-equivalence on pre-types. -/
theorem AlphaEqType.trans {A B C : PreType} (h₁ : AlphaEqType A B) (h₂ : AlphaEqType B C) :
    AlphaEqType A C := by
  exact Eq.trans h₁ h₂

/-- Any two identity abstractions $\lambda x. x$ and $\lambda y. y$ are $\alpha$-equivalent. -/
theorem alphaEqTerm_lam_id (x y : ℕ) : AlphaEqTerm (.lam x (.var x)) (.lam y (.var y)) := by
  simp [AlphaEqTerm, evalLN, pushLN]

/-- Any distinct-binder first-projection kernel $\lambda x'. \lambda y'. x'$ is $\alpha$-equivalent
to $\lambda 0. \lambda 1. 0$. -/
theorem alphaEqTerm_proj1_lam {x' y' : ℕ} (hxy : x' ≠ y') :
    AlphaEqTerm (.lam x' (.lam y' (.var x'))) (.lam 0 (.lam 1 (.var 0))) := by
  simp [AlphaEqTerm, evalLN, pushLN, hxy, stepVal]

/-- Any second-projection kernel $\lambda x'. \lambda y'. y'$ is $\alpha$-equivalent to
$\lambda 0. \lambda 1. 1$. -/
theorem alphaEqTerm_proj2_lam (x' y' : ℕ) :
    AlphaEqTerm (.lam x' (.lam y' (.var y'))) (.lam 0 (.lam 1 (.var 1))) := by
  simp [AlphaEqTerm, evalLN, pushLN]

private lemma disj_sub {dom s t : Finset ℕ} (h : dom ∩ t = ∅) (hst : s ⊆ t) : dom ∩ s = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ Finset.eq_empty_iff_forall_notMem.mp h v
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hst (Finset.mem_inter.mp hv).2⟩)

private lemma psubstTerm_disjoint {e : PreTerm} {ρ : ℕ → PreTerm} {dom : Finset ℕ}
    (h : dom ∩ freeVarsTerm e = ∅) : psubstTerm ρ dom e = e := by
  induction e generalizing ρ dom with
  | var z =>
      have hz : z ∉ dom := fun hm ↦
        Finset.eq_empty_iff_forall_notMem.mp h z (by simp [freeVarsTerm, hm])
      simp [psubstTerm, hz]
  | zero | finLit _ _ | natCodeM | finCodeM _ => rfl
  | lam y a iha =>
      have h' : (dom ∩ freeVarsTerm a).erase y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun v hv ↦ Finset.eq_empty_iff_forall_notMem.mp h v (by
          rcases Finset.mem_erase.mp hv with ⟨hvy, hvd⟩
          rcases Finset.mem_inter.mp hvd with ⟨hd, ha⟩
          exact Finset.mem_inter.mpr ⟨hd, Finset.mem_erase.mpr ⟨hvy, ha⟩⟩)
      simp only [psubstTerm]; rw [h']; simp [iha (Finset.empty_inter _)]
  | elimFin n a bs iha ihbs =>
      simp only [psubstTerm, iha (disj_sub h Finset.subset_union_left)]
      congr 1; funext i
      exact ihbs i (disj_sub h fun v hv ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  | inl a iha | inr a iha | succ a iha | refl a iha | uCodeM a iha | natCodeSub a iha
  | finCodeSub a _ iha =>
      simp only [psubstTerm]; congr 1; exact iha h
  | app a b iha ihb | pair a b iha ihb | elimSigma a b iha ihb | sup a b iha ihb
  | elimW a b iha ihb | elimId a b iha ihb | piCodeM a b iha ihb | sigmaCodeM a b iha ihb
  | sumCodeM a b iha ihb | wCodeM a b iha ihb | decodeSubM a b iha ihb =>
      simp only [psubstTerm]
      rw [iha (disj_sub h Finset.subset_union_left), ihb (disj_sub h Finset.subset_union_right)]
  | elimSum a b c iha ihb ihc | elimNat a b c iha ihb ihc | idCodeM a b c iha ihb ihc
  | res0 a b c iha ihb ihc | piCodeSub a b c iha ihb ihc | sigmaCodeSub a b c iha ihb ihc
  | sumCodeSub a b c iha ihb ihc | wCodeSub a b c iha ihb ihc =>
      have hab : dom ∩ (freeVarsTerm a ∪ freeVarsTerm b) = ∅ :=
        disj_sub h Finset.subset_union_left
      simp only [psubstTerm]
      rw [iha (disj_sub hab Finset.subset_union_left),
        ihb (disj_sub hab Finset.subset_union_right), ihc (disj_sub h Finset.subset_union_right)]
  | res1 f a b c ihf iha ihb ihc | idCodeSub f a b c ihf iha ihb ihc =>
      have hfab : dom ∩ (freeVarsTerm f ∪ freeVarsTerm a ∪ freeVarsTerm b) = ∅ :=
        disj_sub h Finset.subset_union_left
      have hfa : dom ∩ (freeVarsTerm f ∪ freeVarsTerm a) = ∅ :=
        disj_sub hfab Finset.subset_union_left
      simp only [psubstTerm]
      rw [ihf (disj_sub hfa Finset.subset_union_left),
        iha (disj_sub hfa Finset.subset_union_right),
        ihb (disj_sub hfab Finset.subset_union_right),
        ihc (disj_sub h Finset.subset_union_right)]

private lemma psubstType_disjoint {A : PreType} {ρ : ℕ → PreTerm} {dom : Finset ℕ}
    (h : dom ∩ freeVarsType A = ∅) : psubstType ρ dom A = A := by
  induction A generalizing ρ dom with
  | natTy | finTy _ | mahloTy => rfl
  | subUTy f | decodeMTy f => exact congrArg _ (psubstTerm_disjoint h)
  | sumTy D E ihD ihE =>
      exact congrArg₂ PreType.sumTy (ihD (disj_sub h Finset.subset_union_left))
        (ihE (disj_sub h Finset.subset_union_right))
  | idTy D a b ihD =>
      have hDa : dom ∩ (freeVarsType D ∪ freeVarsTerm a) = ∅ :=
        disj_sub h Finset.subset_union_left
      simp only [psubstType]
      rw [ihD (disj_sub hDa Finset.subset_union_left),
        psubstTerm_disjoint (disj_sub hDa Finset.subset_union_right),
        psubstTerm_disjoint (disj_sub h Finset.subset_union_right)]
  | piTy y D E ihD ihE | sigmaTy y D E ihD ihE | wTy y D E ihD ihE =>
      have hD : dom ∩ freeVarsType D = ∅ := disj_sub h Finset.subset_union_left
      have hE : (dom ∩ freeVarsType E).erase y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun v hv ↦ Finset.eq_empty_iff_forall_notMem.mp h v (by
          rcases Finset.mem_erase.mp hv with ⟨hvy, hvd⟩
          rcases Finset.mem_inter.mp hvd with ⟨hd, hEv⟩
          exact Finset.mem_inter.mpr
            ⟨hd, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvy, hEv⟩)⟩)
      simp only [psubstType]; rw [hE]; simp [ihD hD, ihE (Finset.empty_inter _)]

/-- Substituting for a variable not free in `e` leaves `e` unchanged. -/
theorem substTerm_of_notMem_freeVars {e : PreTerm} {x : ℕ} (h : x ∉ freeVarsTerm e)
    (s : PreTerm) : substTerm e x s = e :=
  psubstTerm_disjoint (Finset.eq_empty_iff_forall_notMem.mpr fun _ hv ↦
    h (Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1 ▸ (Finset.mem_inter.mp hv).2))

/-- Substituting for a variable not free in `A` leaves `A` unchanged. -/
theorem substType_of_notMem_freeVars {A : PreType} {x : ℕ} (h : x ∉ freeVarsType A)
    (s : PreTerm) : substType A x s = A :=
  psubstType_disjoint (Finset.eq_empty_iff_forall_notMem.mpr fun _ hv ↦
    h (Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1 ▸ (Finset.mem_inter.mp hv).2))

private lemma psubstTerm_id {e : PreTerm} {ρ : ℕ → PreTerm} {dom : Finset ℕ}
    (h : ∀ z ∈ dom, ρ z = .var z) : psubstTerm ρ dom e = e := by
  induction e generalizing dom with
  | var z => by_cases hz : z ∈ dom <;> simp [psubstTerm, hz, h]
  | zero | finLit _ _ | natCodeM | finCodeM _ => rfl
  | lam y a iha =>
      have hy : y ∉ ((dom ∩ freeVarsTerm a).erase y).biUnion fun z ↦ freeVarsTerm (ρ z) := by
        intro hm
        rcases Finset.mem_biUnion.mp hm with ⟨z, hz, hyz⟩
        rcases Finset.mem_erase.mp hz with ⟨hzy, hzd⟩
        rw [h z (Finset.mem_inter.mp hzd).1] at hyz
        exact hzy (Finset.mem_singleton.mp hyz).symm
      simp only [psubstTerm]
      rw [ite_eq_right_iff.mpr fun hif ↦ absurd hif hy]; congr 1
      exact iha fun z hz ↦ h z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1
  | elimFin n a bs iha ihbs =>
      simp only [psubstTerm, iha h]; congr 1; funext i; exact ihbs i h
  | inl a iha | inr a iha | succ a iha | refl a iha | uCodeM a iha | natCodeSub a iha
  | finCodeSub a _ iha =>
      simp only [psubstTerm]; congr 1; exact iha h
  | app a b iha ihb | pair a b iha ihb | elimSigma a b iha ihb | sup a b iha ihb
  | elimW a b iha ihb | elimId a b iha ihb | piCodeM a b iha ihb | sigmaCodeM a b iha ihb
  | sumCodeM a b iha ihb | wCodeM a b iha ihb | decodeSubM a b iha ihb =>
      simp only [psubstTerm, iha h, ihb h]
  | elimSum a b c iha ihb ihc | elimNat a b c iha ihb ihc | idCodeM a b c iha ihb ihc
  | res0 a b c iha ihb ihc | piCodeSub a b c iha ihb ihc | sigmaCodeSub a b c iha ihb ihc
  | sumCodeSub a b c iha ihb ihc | wCodeSub a b c iha ihb ihc =>
      simp only [psubstTerm, iha h, ihb h, ihc h]
  | res1 f a b c ihf iha ihb ihc | idCodeSub f a b c ihf iha ihb ihc =>
      simp only [psubstTerm, ihf h, iha h, ihb h, ihc h]

private lemma psubstType_id {A : PreType} {ρ : ℕ → PreTerm} {dom : Finset ℕ}
    (h : ∀ z ∈ dom, ρ z = .var z) : psubstType ρ dom A = A := by
  induction A generalizing dom with
  | natTy | finTy _ | mahloTy => rfl
  | subUTy f | decodeMTy f => exact congrArg _ (psubstTerm_id h)
  | sumTy D E ihD ihE => exact congrArg₂ PreType.sumTy (ihD h) (ihE h)
  | idTy D a b ihD => simp only [psubstType, ihD h, psubstTerm_id h]
  | piTy y D E ihD ihE | sigmaTy y D E ihD ihE | wTy y D E ihD ihE =>
      have hy : y ∉ ((dom ∩ freeVarsType E).erase y).biUnion fun z ↦ freeVarsTerm (ρ z) := by
        intro hm
        rcases Finset.mem_biUnion.mp hm with ⟨z, hz, hyz⟩
        rcases Finset.mem_erase.mp hz with ⟨hzy, hzd⟩
        rw [h z (Finset.mem_inter.mp hzd).1] at hyz
        exact hzy (Finset.mem_singleton.mp hyz).symm
      simp only [psubstType]
      rw [ite_eq_right_iff.mpr fun hif ↦ absurd hif hy, ihD h,
        ihE fun z hz ↦ h z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1]

/-- Substituting `PreTerm.var x` for `x` in `e` is the identity. -/
@[simp] theorem substTerm_var_self (e : PreTerm) (x : ℕ) : substTerm e x (.var x) = e :=
  psubstTerm_id fun z hz ↦ by simp [Finset.mem_singleton.mp hz]

/-- Substituting `PreTerm.var x` for `x` in `A` is the identity. -/
@[simp] theorem substType_var_self (A : PreType) (x : ℕ) : substType A x (.var x) = A :=
  psubstType_id fun z hz ↦ by simp [Finset.mem_singleton.mp hz]

private lemma notMem_freeVarsTerm_psubstTerm {v : ℕ} {e : PreTerm} {ρ : ℕ → PreTerm}
    {dom : Finset ℕ} (hv₁ : v ∈ dom ∨ v ∉ freeVarsTerm e)
    (hv₂ : ∀ z ∈ dom ∩ freeVarsTerm e, v ∉ freeVarsTerm (ρ z)) :
    v ∉ freeVarsTerm (psubstTerm ρ dom e) := by
  induction e generalizing ρ dom with
  | var z =>
      by_cases hzd : z ∈ dom
      · simpa [psubstTerm, hzd] using hv₂ z (by simp [freeVarsTerm, hzd])
      · simp only [psubstTerm, hzd, ↓reduceIte, freeVarsTerm, Finset.mem_singleton]
        rintro rfl; exact hv₁.elim hzd fun hm ↦ hm (by simp [freeVarsTerm])
  | zero | finLit _ _ | natCodeM | finCodeM _ => simp [psubstTerm, freeVarsTerm]
  | lam y a iha =>
      simp only [psubstTerm]; split_ifs with hy <;>
        simp only [freeVarsTerm, Finset.mem_erase, not_and]
      · intro hvy'; apply iha
        · by_cases hvy : v = y
          · exact Or.inl (by simp [hvy])
          · exact hv₁.elim (fun hvd ↦ by
              by_cases hva : v ∈ freeVarsTerm a
              · exact Or.inl (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hvy, Finset.mem_inter.mpr ⟨hvd, hva⟩⟩))
              · exact Or.inr hva) fun hnv ↦ Or.inr fun hva ↦
                hnv (Finset.mem_erase.mpr ⟨hvy, hva⟩)
        · intro z hz
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzd'
          · simp only [Function.update_self, freeVarsTerm, Finset.mem_singleton]; exact hvy'
          · rcases Finset.mem_erase.mp hzd' with ⟨hzy, hzda⟩
            simpa [Function.update_of_ne hzy] using hv₂ z (Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hzda).1,
                Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩⟩)
      · intro hvy; apply iha
        · exact hv₁.elim (fun hvd ↦ by
            by_cases hva : v ∈ freeVarsTerm a
            · exact Or.inl (Finset.mem_erase.mpr ⟨hvy, Finset.mem_inter.mpr ⟨hvd, hva⟩⟩)
            · exact Or.inr hva) fun hnv ↦ Or.inr fun hva ↦
              hnv (Finset.mem_erase.mpr ⟨hvy, hva⟩)
        · intro z hz
          rcases Finset.mem_erase.mp (Finset.mem_inter.mp hz).1 with ⟨hzy, hzda⟩
          exact hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hzda).1,
              Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩⟩)
  | elimFin n a bs iha ihbs =>
      simp only [psubstTerm, freeVarsTerm, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, not_or, not_exists]
      exact ⟨iha (hv₁.imp_right fun h ha ↦ h (Finset.mem_union_left _ ha))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hz).2⟩)), fun i ↦
        ihbs i (hv₁.imp_right fun h hb ↦ h (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩)))
          fun z hz ↦ hv₂ z (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hz).2⟩)⟩)⟩
  | inl a iha | inr a iha | succ a iha | refl a iha | uCodeM a iha | natCodeSub a iha
  | finCodeSub a _ iha =>
      exact iha hv₁ hv₂
  | app a b iha ihb | pair a b iha ihb | elimSigma a b iha ihb | sup a b iha ihb
  | elimW a b iha ihb | elimId a b iha ihb | piCodeM a b iha ihb | sigmaCodeM a b iha ihb
  | sumCodeM a b iha ihb | wCodeM a b iha ihb | decodeSubM a b iha ihb =>
      simp only [psubstTerm, freeVarsTerm, Finset.mem_union, not_or]
      exact ⟨iha (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_left _ hm))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_left _ (Finset.mem_inter.mp hz).2⟩)),
        ihb (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_right _ hm))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩))⟩
  | elimSum a b c iha ihb ihc | elimNat a b c iha ihb ihc | idCodeM a b c iha ihb ihc
  | res0 a b c iha ihb ihc | piCodeSub a b c iha ihb ihc | sigmaCodeSub a b c iha ihb ihc
  | sumCodeSub a b c iha ihb ihc | wCodeSub a b c iha ihb ihc =>
      simp only [psubstTerm, freeVarsTerm, Finset.mem_union, not_or]
      exact ⟨⟨iha (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2)⟩)),
        ihb (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz).2)⟩))⟩,
        ihc (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_right _ hm))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩))⟩
  | res1 f a b c ihf iha ihb ihc | idCodeSub f a b c ihf iha ihb ihc =>
      simp only [psubstTerm, freeVarsTerm, Finset.mem_union, not_or]
      exact ⟨⟨⟨ihf (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2))⟩)),
        iha (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mp hz).2))⟩))⟩,
        ihb (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz).2)⟩))⟩,
        ihc (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_right _ hm))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩))⟩

private lemma notMem_freeVarsType_psubstType {v : ℕ} {A : PreType} {ρ : ℕ → PreTerm}
    {dom : Finset ℕ} (hv₁ : v ∈ dom ∨ v ∉ freeVarsType A)
    (hv₂ : ∀ z ∈ dom ∩ freeVarsType A, v ∉ freeVarsTerm (ρ z)) :
    v ∉ freeVarsType (psubstType ρ dom A) := by
  induction A generalizing ρ dom with
  | natTy | finTy _ | mahloTy => simp [psubstType]
  | subUTy f | decodeMTy f => exact notMem_freeVarsTerm_psubstTerm hv₁ hv₂
  | sumTy D E ihD ihE =>
      simp only [psubstType, freeVarsType, Finset.mem_union, not_or]
      exact ⟨ihD (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_left _ hm))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_left _ (Finset.mem_inter.mp hz).2⟩)),
        ihE (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_right _ hm))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩))⟩
  | idTy D a b ihD =>
      simp only [psubstType, freeVarsType, Finset.mem_union, not_or]
      exact ⟨⟨ihD (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2)⟩)),
        notMem_freeVarsTerm_psubstTerm (hv₁.imp_right fun h hm ↦
          h (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz).2)⟩))⟩,
        notMem_freeVarsTerm_psubstTerm (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_right _ hm))
          (fun z hz ↦ hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩))⟩
  | piTy y D E ihD ihE | sigmaTy y D E ihD ihE | wTy y D E ihD ihE =>
      have hD := ihD (hv₁.imp_right fun h hm ↦ h (Finset.mem_union_left _ hm))
        fun z hz ↦ hv₂ z (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hz).2⟩)
      simp only [psubstType]; split_ifs with hy <;>
        simp only [freeVarsType, Finset.mem_union, Finset.mem_erase, not_or, not_and] <;>
        refine ⟨hD, fun hvy' ↦ ihE ?_ ?_⟩
      · by_cases hvy : v = y
        · exact Or.inl (by simp [hvy])
        · exact hv₁.elim (fun hvd ↦ by
            by_cases hvE : v ∈ freeVarsType E
            · exact Or.inl (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hvy, Finset.mem_inter.mpr ⟨hvd, hvE⟩⟩))
            · exact Or.inr hvE) fun hnv ↦ Or.inr fun hvE ↦
              hnv (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvy, hvE⟩))
      · intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzd'
        · simp only [Function.update_self, freeVarsTerm, Finset.mem_singleton]; exact hvy'
        · rcases Finset.mem_erase.mp hzd' with ⟨hzy, hzdE⟩
          simpa [Function.update_of_ne hzy] using hv₂ z (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hzdE).1,
              Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩)⟩)
      · exact hv₁.elim (fun hvd ↦ by
          by_cases hvE : v ∈ freeVarsType E
          · exact Or.inl (Finset.mem_erase.mpr ⟨hvy', Finset.mem_inter.mpr ⟨hvd, hvE⟩⟩)
          · exact Or.inr hvE) fun hnv ↦ Or.inr fun hvE ↦
            hnv (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvy', hvE⟩))
      · intro z hz
        rcases Finset.mem_erase.mp (Finset.mem_inter.mp hz).1 with ⟨hzy, hzdE⟩
        exact hv₂ z (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hzdE).1,
            Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩)⟩)

/-- If `x` is not free in `s`, then `x` is not free in `substType A x s`. -/
theorem notMem_freeVarsType_substType_self {A : PreType} {x : ℕ} {s : PreTerm}
    (hxs : x ∉ freeVarsTerm s) : x ∉ freeVarsType (substType A x s) :=
  notMem_freeVarsType_psubstType (Or.inl (Finset.mem_singleton_self x)) fun _ _ ↦ hxs

private lemma evalLN_congr (e : PreTerm) :
    ∀ (ξ₁ ξ₂ : ℕ → ℕ ⊕ PreTerm),
      (∀ v ∈ freeVarsTerm e, ξ₁ v = ξ₂ v) → evalLN ξ₁ e = evalLN ξ₂ e := by
  induction e with
  | var x => intro ξ₁ ξ₂ h; simp [evalLN, h x (Finset.mem_singleton_self x)]
  | zero | finLit _ _ | natCodeM | finCodeM _ => intros; rfl
  | lam x a iha =>
      intro ξ₁ ξ₂ h; simp only [evalLN]; congr 1; apply iha; intro v hv
      by_cases hvx : v = x
      · subst hvx; simp [pushLN]
      · simp [pushLN, hvx, h v (Finset.mem_erase.mpr ⟨hvx, hv⟩)]
  | elimFin n a bs iha ihbs =>
      intro ξ₁ ξ₂ h; simp only [evalLN, iha ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ hv)]
      congr 1; funext i; exact ihbs i ξ₁ ξ₂ fun v hv ↦
        h v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  | inl a iha | inr a iha | succ a iha | refl a iha | uCodeM a iha | natCodeSub a iha
  | finCodeSub a _ iha =>
      intro ξ₁ ξ₂ h; simp only [evalLN]; congr 1; exact iha ξ₁ ξ₂ h
  | app a b iha ihb | pair a b iha ihb | elimSigma a b iha ihb | sup a b iha ihb
  | elimW a b iha ihb | elimId a b iha ihb | piCodeM a b iha ihb | sigmaCodeM a b iha ihb
  | sumCodeM a b iha ihb | wCodeM a b iha ihb | decodeSubM a b iha ihb =>
      intro ξ₁ ξ₂ h; simp only [evalLN]
      rw [iha ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ hv),
        ihb ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]
  | elimSum a b c iha ihb ihc | elimNat a b c iha ihb ihc | idCodeM a b c iha ihb ihc
  | res0 a b c iha ihb ihc | piCodeSub a b c iha ihb ihc | sigmaCodeSub a b c iha ihb ihc
  | sumCodeSub a b c iha ihb ihc | wCodeSub a b c iha ihb ihc =>
      intro ξ₁ ξ₂ h; simp only [evalLN]
      rw [iha ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_left _ hv)),
        ihb ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_right _ hv)),
        ihc ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]
  | res1 f a b c ihf iha ihb ihc | idCodeSub f a b c ihf iha ihb ihc =>
      intro ξ₁ ξ₂ h; simp only [evalLN]
      rw [ihf ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hv))),
        iha ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hv))),
        ihb ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_right _ hv)),
        ihc ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]

private lemma evalLNType_congr (A : PreType) :
    ∀ (ξ₁ ξ₂ : ℕ → ℕ ⊕ PreTerm),
      (∀ v ∈ freeVarsType A, ξ₁ v = ξ₂ v) → evalLNType ξ₁ A = evalLNType ξ₂ A := by
  induction A with
  | natTy | finTy _ | mahloTy => intros; rfl
  | subUTy f | decodeMTy f => intro ξ₁ ξ₂ h; exact congrArg _ (evalLN_congr f ξ₁ ξ₂ h)
  | sumTy D E ihD ihE =>
      intro ξ₁ ξ₂ h; exact congrArg₂ PreType.sumTy
        (ihD ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ hv))
        (ihE ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | idTy D a b ihD =>
      intro ξ₁ ξ₂ h; simp only [evalLNType]
      rw [ihD ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_left _ hv)),
        evalLN_congr a ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ (Finset.mem_union_right _ hv)),
        evalLN_congr b ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]
  | piTy x D E ihD ihE | sigmaTy x D E ihD ihE | wTy x D E ihD ihE =>
      intro ξ₁ ξ₂ h; simp only [evalLNType, ihD ξ₁ ξ₂ fun v hv ↦ h v (Finset.mem_union_left _ hv)]
      congr 1; apply ihE; intro v hv
      by_cases hvx : v = x
      · subst hvx; simp [pushLN]
      · simp [pushLN, hvx, h v (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvx, hv⟩))]

private def evalSubstVal (ξ : ℕ → ℕ ⊕ PreTerm) : PreTerm → ℕ ⊕ PreTerm
  | .var w => ξ w | t => .inr (evalLN ξ t)

private def substEnv (ξ : ℕ → ℕ ⊕ PreTerm) (ρ : ℕ → PreTerm) (dom : Finset ℕ) (v : ℕ) :
    ℕ ⊕ PreTerm :=
  if v ∈ dom then evalSubstVal ξ (ρ v) else ξ v

private def SubstInv (ξ : ℕ → ℕ ⊕ PreTerm) (ρ : ℕ → PreTerm) (dom : Finset ℕ) : Prop :=
  ∀ z ∈ dom, ∀ u ∈ freeVarsTerm (ρ z), (∃ k, ξ u = .inl k) → ρ z = .var u

private lemma stepVal_evalSubstVal {ξ : ℕ → ℕ ⊕ PreTerm} {t : PreTerm} {y : ℕ}
    (hy : y ∉ freeVarsTerm t) (hinv : ∀ u ∈ freeVarsTerm t, (∃ k, ξ u = .inl k) → t = .var u) :
    stepVal (evalSubstVal ξ t) = evalSubstVal (pushLN ξ y) t := by
  cases t with
  | var w => simp [evalSubstVal, pushLN, show w ≠ y from fun h ↦ hy (by simp [h])]
  | _ =>
      refine congrArg Sum.inr (evalLN_congr _ _ _ fun u hu ↦ ?_)
      simp only [pushLN, Function.update_of_ne (show u ≠ y from fun h ↦ hy (h ▸ hu))]
      cases hξ : ξ u with
      | inl k => cases hinv u hu ⟨k, hξ⟩
      | inr _ => rfl

private lemma binder_evalLN_ren {ξ : ℕ → ℕ ⊕ PreTerm} {ρ : ℕ → PreTerm} {dom fv : Finset ℕ}
    {y : ℕ} (hinv : SubstInv ξ ρ dom) :
    let dom' := (dom ∩ fv).erase y
    let fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
    let y' := freshVar (insert y (fv ∪ fvImg))
    SubstInv (pushLN ξ y') (Function.update ρ y (.var y')) (insert y dom') ∧
      ∀ v ∈ fv, substEnv (pushLN ξ y') (Function.update ρ y (.var y')) (insert y dom') v =
        pushLN (substEnv ξ ρ dom) y v := by
  dsimp only
  set dom' := (dom ∩ fv).erase y
  set fvImg := dom'.biUnion fun z ↦ freeVarsTerm (ρ z)
  set y' := freshVar (insert y (fv ∪ fvImg))
  have hy'_not : y' ∉ insert y (fv ∪ fvImg) := freshVar_notMem _
  have hy'fv : y' ∉ fv := fun hm ↦ hy'_not (by simp [hm])
  have hy'img : y' ∉ fvImg := fun hm ↦ hy'_not (by simp [hm])
  refine ⟨fun z hz u hu ⟨k, hk⟩ ↦ ?_, fun v hv ↦ ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hzd
    · simp only [Function.update_self, freeVarsTerm, Finset.mem_singleton] at hu ⊢
      exact congrArg PreTerm.var hu.symm
    · rcases Finset.mem_erase.mp hzd with ⟨hzy, hzdf⟩
      simp only [Function.update_of_ne hzy] at hu ⊢
      have huy' : u ≠ y' := fun h ↦ hy'img (Finset.mem_biUnion.mpr ⟨z, hzd, h ▸ hu⟩)
      simp only [pushLN, Function.update_of_ne huy'] at hk
      cases hξ : ξ u with
      | inl m => exact hinv z (Finset.mem_inter.mp hzdf).1 u hu ⟨m, hξ⟩
      | inr _ => simp [hξ, stepVal] at hk
  · by_cases hvy : v = y
    · subst hvy; simp [substEnv, evalSubstVal, pushLN]
    · have hvy' : v ≠ y' := fun h ↦ hy'fv (h ▸ hv)
      by_cases hvd : v ∈ dom
      · have hvd' : v ∈ dom' := Finset.mem_erase.mpr ⟨hvy, Finset.mem_inter.mpr ⟨hvd, hv⟩⟩
        have hy'_ρ : y' ∉ freeVarsTerm (ρ v) := fun hm ↦
          hy'img (Finset.mem_biUnion.mpr ⟨v, hvd', hm⟩)
        have h1 : substEnv (pushLN ξ y') (Function.update ρ y (.var y')) (insert y dom') v =
            evalSubstVal (pushLN ξ y') (ρ v) := by
          simp [substEnv, hvy, hvd']
        have h2 : pushLN (substEnv ξ ρ dom) y v = stepVal (evalSubstVal ξ (ρ v)) := by
          simp [pushLN, hvy, substEnv, hvd]
        rw [h1, h2]
        exact (stepVal_evalSubstVal hy'_ρ (hinv v hvd)).symm
      · have hvd' : v ∉ dom' := fun hm ↦
          hvd (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).1
        simp [substEnv, hvy, hvd', pushLN, hvy', hvd]

private lemma binder_evalLN_keep {ξ : ℕ → ℕ ⊕ PreTerm} {ρ : ℕ → PreTerm} {dom fv : Finset ℕ}
    {y : ℕ} (hinv : SubstInv ξ ρ dom)
    (hy : y ∉ ((dom ∩ fv).erase y).biUnion fun z ↦ freeVarsTerm (ρ z)) :
    let dom' := (dom ∩ fv).erase y
    SubstInv (pushLN ξ y) ρ dom' ∧
      ∀ v ∈ fv, substEnv (pushLN ξ y) ρ dom' v = pushLN (substEnv ξ ρ dom) y v := by
  dsimp only; set dom' := (dom ∩ fv).erase y
  refine ⟨fun z hzd u hu ⟨k, hk⟩ ↦ ?_, fun v hv ↦ ?_⟩
  · have huy : u ≠ y := fun h ↦ hy (Finset.mem_biUnion.mpr ⟨z, hzd, h ▸ hu⟩)
    simp only [pushLN, Function.update_of_ne huy] at hk
    cases hξ : ξ u with
    | inl m => exact hinv z (Finset.mem_inter.mp (Finset.mem_of_mem_erase hzd)).1 u hu ⟨m, hξ⟩
    | inr _ => simp [hξ, stepVal] at hk
  · by_cases hvy : v = y
    · subst hvy; simp [substEnv, dom', pushLN]
    · by_cases hvd : v ∈ dom
      · have hvd' : v ∈ dom' := Finset.mem_erase.mpr ⟨hvy, Finset.mem_inter.mpr ⟨hvd, hv⟩⟩
        have hy_ρ : y ∉ freeVarsTerm (ρ v) := fun hm ↦ hy (Finset.mem_biUnion.mpr ⟨v, hvd', hm⟩)
        have h1 : substEnv (pushLN ξ y) ρ dom' v = evalSubstVal (pushLN ξ y) (ρ v) := by
          simp [substEnv, hvd']
        have h2 : pushLN (substEnv ξ ρ dom) y v = stepVal (evalSubstVal ξ (ρ v)) := by
          simp [pushLN, hvy, substEnv, hvd]
        rw [h1, h2]
        exact (stepVal_evalSubstVal hy_ρ (hinv v hvd)).symm
      · have hvd' : v ∉ dom' := fun hm ↦
          hvd (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).1
        simp [substEnv, hvd', pushLN, hvy, hvd]

private lemma evalLN_psubstTerm (e : PreTerm) :
    ∀ (ξ : ℕ → ℕ ⊕ PreTerm) (ρ : ℕ → PreTerm) (dom : Finset ℕ),
      SubstInv ξ ρ dom → evalLN ξ (psubstTerm ρ dom e) = evalLN (substEnv ξ ρ dom) e := by
  induction e with
  | var z =>
      intro ξ ρ dom _; by_cases hz : z ∈ dom
      · simp only [psubstTerm, hz, ↓reduceIte, evalLN, substEnv]; cases ρ z <;> rfl
      · simp [psubstTerm, hz, evalLN, substEnv]
  | zero | finLit _ _ | natCodeM | finCodeM _ => intros; rfl
  | lam y a iha =>
      intro ξ ρ dom hinv; simp only [psubstTerm]; split_ifs with hy
      · obtain ⟨hinv', hcongr⟩ := binder_evalLN_ren (fv := freeVarsTerm a) (y := y) hinv
        simp only [evalLN, iha _ _ _ hinv']; exact congrArg _ (evalLN_congr a _ _ hcongr)
      · obtain ⟨hinv', hcongr⟩ := binder_evalLN_keep hinv hy
        simp only [evalLN, iha _ _ _ hinv']; exact congrArg _ (evalLN_congr a _ _ hcongr)
  | elimFin n a bs iha ihbs =>
      intro ξ ρ dom hinv; simp only [psubstTerm, evalLN, iha ξ ρ dom hinv]
      congr 1; funext i; exact ihbs i ξ ρ dom hinv
  | inl a iha | inr a iha | succ a iha | refl a iha | uCodeM a iha | natCodeSub a iha
  | finCodeSub a _ iha =>
      intro ξ ρ dom hinv; simp only [psubstTerm, evalLN, iha ξ ρ dom hinv]
  | app a b iha ihb | pair a b iha ihb | elimSigma a b iha ihb | sup a b iha ihb
  | elimW a b iha ihb | elimId a b iha ihb | piCodeM a b iha ihb | sigmaCodeM a b iha ihb
  | sumCodeM a b iha ihb | wCodeM a b iha ihb | decodeSubM a b iha ihb =>
      intro ξ ρ dom hinv; simp only [psubstTerm, evalLN, iha ξ ρ dom hinv, ihb ξ ρ dom hinv]
  | elimSum a b c iha ihb ihc | elimNat a b c iha ihb ihc | idCodeM a b c iha ihb ihc
  | res0 a b c iha ihb ihc | piCodeSub a b c iha ihb ihc | sigmaCodeSub a b c iha ihb ihc
  | sumCodeSub a b c iha ihb ihc | wCodeSub a b c iha ihb ihc =>
      intro ξ ρ dom hinv
      simp only [psubstTerm, evalLN, iha ξ ρ dom hinv, ihb ξ ρ dom hinv, ihc ξ ρ dom hinv]
  | res1 f a b c ihf iha ihb ihc | idCodeSub f a b c ihf iha ihb ihc =>
      intro ξ ρ dom hinv
      simp only [psubstTerm, evalLN, ihf ξ ρ dom hinv, iha ξ ρ dom hinv, ihb ξ ρ dom hinv,
        ihc ξ ρ dom hinv]

private lemma evalLNType_psubstType (A : PreType) :
    ∀ (ξ : ℕ → ℕ ⊕ PreTerm) (ρ : ℕ → PreTerm) (dom : Finset ℕ),
      SubstInv ξ ρ dom → evalLNType ξ (psubstType ρ dom A) = evalLNType (substEnv ξ ρ dom) A := by
  induction A with
  | natTy | finTy _ | mahloTy => intros; rfl
  | subUTy f | decodeMTy f =>
      intro ξ ρ dom hinv; exact congrArg _ (evalLN_psubstTerm f ξ ρ dom hinv)
  | sumTy D E ihD ihE =>
      intro ξ ρ dom hinv
      exact congrArg₂ PreType.sumTy (ihD ξ ρ dom hinv) (ihE ξ ρ dom hinv)
  | idTy D a b ihD =>
      intro ξ ρ dom hinv
      simp only [psubstType, evalLNType, ihD ξ ρ dom hinv, evalLN_psubstTerm a ξ ρ dom hinv,
        evalLN_psubstTerm b ξ ρ dom hinv]
  | piTy y D E ihD ihE | sigmaTy y D E ihD ihE | wTy y D E ihD ihE =>
      intro ξ ρ dom hinv; simp only [psubstType]; split_ifs with hy
      · obtain ⟨hinv', hcongr⟩ := binder_evalLN_ren (fv := freeVarsType E) (y := y) hinv
        simp only [evalLNType, ihD _ _ _ hinv, ihE _ _ _ hinv']
        exact congrArg _ (evalLNType_congr E _ _ hcongr)
      · obtain ⟨hinv', hcongr⟩ := binder_evalLN_keep hinv hy
        simp only [evalLNType, ihD _ _ _ hinv, ihE _ _ _ hinv']
        exact congrArg _ (evalLNType_congr E _ _ hcongr)

private lemma substInv_closed (ξ : ℕ → ℕ ⊕ PreTerm) (hclosed : ∀ u k, ξ u ≠ .inl k)
    (s : PreTerm) (x : ℕ) : SubstInv ξ (fun _ ↦ s) {x} :=
  fun _ _ u _ ⟨k, hk⟩ ↦ absurd hk (hclosed u k)

private lemma evalSubstVal_eq_inr {ξ : ℕ → ℕ ⊕ PreTerm} (hclosed : ∀ u k, ξ u ≠ .inl k)
    (s : PreTerm) : evalSubstVal ξ s = .inr (evalLN ξ s) := by
  cases s with
  | var w =>
      cases hξ : ξ w with
      | inl k => exact absurd hξ (hclosed w k)
      | inr _ => simp [evalSubstVal, evalLN, hξ]
  | _ => rfl

/-- Composition law up to $\alpha$-equivalence for capture-avoiding type substitution:
if $z = x$ or $z \notin \mathrm{FV}(B)$, then $(B[u / x])[t / z]$ is $\alpha$-equivalent to
$B[(u[t / z]) / x]$. -/
theorem alphaEqType_substType_comp (B : PreType) (x z : ℕ) (u t : PreTerm)
    (hz : z = x ∨ z ∉ freeVarsType B) :
    AlphaEqType (substType (substType B x u) z t) (substType B x (substTerm u z t)) := by
  have hcl₀ : ∀ w k, baseLN w ≠ .inl k := fun _ _ ↦ by simp [baseLN]
  have hcl₁ : ∀ w k, substEnv baseLN (fun _ ↦ t) {z} w ≠ .inl k := fun w k ↦ by
    by_cases hwz : w = z <;> simp [substEnv, hwz, evalSubstVal_eq_inr hcl₀, baseLN]
  simp only [AlphaEqType, substType, substTerm,
    evalLNType_psubstType _ baseLN _ _ (substInv_closed _ hcl₀ t z),
    evalLNType_psubstType B _ _ _ (substInv_closed _ hcl₁ u x),
    evalLNType_psubstType B baseLN _ _ (substInv_closed _ hcl₀ _ x)]
  apply evalLNType_congr; intro v hv
  by_cases hvx : v = x
  · subst hvx; simp [substEnv, evalSubstVal_eq_inr hcl₁, evalSubstVal_eq_inr hcl₀,
      evalLN_psubstTerm u baseLN _ _ (substInv_closed _ hcl₀ t z)]
  · have hvz : v ≠ z := hz.elim (fun h hvz ↦ hvx (hvz.trans h)) fun hn hvz ↦ hn (hvz ▸ hv)
    simp [substEnv, hvx, hvz]

/-- Bound-variable renaming up to $\alpha$-equivalence for $\Sigma$-types: if $x' \notin
\mathrm{FV}(B)$, then $\Sigma_{(x : A)} B$ is $\alpha$-equivalent to
$\Sigma_{(x' : A)} B[x' / x]$. -/
theorem alphaEqType_sigma_rename {x x' : ℕ} (A B : PreType) (hx' : x' ∉ freeVarsType B) :
    AlphaEqType (.sigmaTy x A B) (.sigmaTy x' A (substType B x (.var x'))) := by
  have hinv : SubstInv (pushLN baseLN x') (fun _ ↦ .var x') {x} := fun _ _ u hu _ ↦ by
    simp only [freeVarsTerm, Finset.mem_singleton] at hu; exact congrArg PreTerm.var hu.symm
  simp only [AlphaEqType, evalLNType, substType, evalLNType_psubstType B _ _ _ hinv]
  congr 1; apply evalLNType_congr; intro v hv
  by_cases hvx : v = x
  · subst hvx; simp [pushLN, substEnv, evalSubstVal]
  · simp [pushLN, substEnv, hvx, show v ≠ x' from fun h ↦ hx' (h ▸ hv)]

/-- Capture-free substitution under `PreType.piTy` when the binder `y` is distinct from `x` and
fresh for `s`. -/
theorem substType_pi_simple {y x : ℕ} (D E : PreType) (s : PreTerm) (hyx : y ≠ x)
    (hys : y ∉ freeVarsTerm s) :
    substType (.piTy y D E) x s = .piTy y (substType D x s) (substType E x s) := by
  simp only [substType, psubstType]
  have hy_img : y ∉ (({x} ∩ freeVarsType E).erase y).biUnion fun _ ↦ freeVarsTerm s := by
    simp only [Finset.mem_biUnion, not_exists, not_and]; intro _ _; exact hys
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_img]; congr 1
  by_cases hxE : x ∈ freeVarsType E
  · have hset : (({x} ∩ freeVarsType E).erase y) = {x} := by
      ext v; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun hvx ↦ ⟨hvx ▸ hyx.symm, hvx, hvx ▸ hxE⟩⟩
    rw [hset]
  · have hset₁ : (({x} ∩ freeVarsType E).erase y) = ∅ := by
      ext v; simp +contextual [hxE]
    have hset₂ : ({x} : Finset ℕ) ∩ freeVarsType E = ∅ := by
      ext v; simp +contextual [hxE]
    change psubstType (fun _ ↦ s) (({x} ∩ freeVarsType E).erase y) E =
      psubstType (fun _ ↦ s) {x} E
    rw [hset₁, psubstType_disjoint (Finset.empty_inter _), psubstType_disjoint hset₂]

/-- Capture-free substitution under `PreTerm.lam` when the binder `y` is distinct from `x` and
fresh for `s`. -/
theorem substTerm_lam_simple {y x : ℕ} (a s : PreTerm) (hyx : y ≠ x)
    (hys : y ∉ freeVarsTerm s) : substTerm (.lam y a) x s = .lam y (substTerm a x s) := by
  simp only [substTerm, psubstTerm]
  have hy_img : y ∉ (({x} ∩ freeVarsTerm a).erase y).biUnion fun _ ↦ freeVarsTerm s := by
    simp only [Finset.mem_biUnion, not_exists, not_and]; intro _ _; exact hys
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_img]; congr 1
  by_cases hxa : x ∈ freeVarsTerm a
  · have hset : (({x} ∩ freeVarsTerm a).erase y) = {x} := by
      ext v; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun hvx ↦ ⟨hvx ▸ hyx.symm, hvx, hvx ▸ hxa⟩⟩
    rw [hset]
  · have hset₁ : (({x} ∩ freeVarsTerm a).erase y) = ∅ := by
      ext v; simp +contextual [hxa]
    have hset₂ : ({x} : Finset ℕ) ∩ freeVarsTerm a = ∅ := by
      ext v; simp +contextual [hxa]
    change psubstTerm (fun _ ↦ s) (({x} ∩ freeVarsTerm a).erase y) a =
      psubstTerm (fun _ ↦ s) {x} a
    rw [hset₁, psubstTerm_disjoint (Finset.empty_inter _), psubstTerm_disjoint hset₂]

/-- Substituting `t` for `z` in `proj1Term (.var z)` yields `proj1Term t`. -/
theorem substTerm_proj1_var (z : ℕ) (t : PreTerm) :
    substTerm (proj1Term (.var z)) z t = proj1Term t := by
  have hnot : z ∉ freeVarsTerm (.lam 0 (.lam 1 (.var 0))) := by simp [freeVarsTerm]
  change PreTerm.elimSigma (substTerm (.var z) z t)
    (substTerm (.lam 0 (.lam 1 (.var 0))) z t) = _
  rw [substTerm_of_notMem_freeVars hnot, substTerm_var_eq]
  rfl

end Papers.arxiv_2402_15074

end
