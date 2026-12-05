module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Nat.Notation

/-!
# Appendix: Displayed Type Theory Calculus for Permutahedral Coherences

Formalizes the simplified Displayed Type Theory (dTT) calculus and simplex-extraction algorithm
from the Appendix of Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`), faithfully
translating the syntax, de Bruijn renaming and substitution, big-step normalisation, evens
projection, display, partial-substitution décalage, evaluation, symbol-batch generation, and
iterative `Xn` extraction, together with their syntactic metatheory.

## Main declarations

* `DttExpr`: abstract syntax of dTT meta-abstractions and terms, with de Bruijn levels for
  `xVar`/`muVar`/`alphaVar` and separate de Bruijn indices for `gammaVar`/`iVar`.
* `weakenRen`, `rename`, `weakenSub`, `weakenSubI`, `subst`, `shift`: standard de Bruijn
  renaming, substitution, and β-shifting operations.
* `IsNormal`, `NormRel`, `normFuel`: normal forms, fuel-independent big-step normalisation
  relation, and sound fueled normaliser.
* `evens`, `display`, `decalage`, `eval`: unary-parametricity operations on meta-abstractions
  and partial substitutions.
* `updateAlpha`, `extractAlpha`, `initSX`, `initSMu`, `itrFuel`, `xnFuel`, `ItrRel`, `XnRel`:
  symbol-batch generation and fueled / fuel-independent `n`-simplex extraction for `Perm X μ`.
* `IsClosedMeta`, `NoFreeVars`, `IsClosedTerm`: closedness predicates and commutation of `eval`
  on closed environments with `rename` and `subst`.

## Source correspondence

* Appendix, Implementation (`main.tex`, lines 996–1211): `DttExpr`, `weakenRen`, `rename`,
  `weakenSub`, `weakenSubI`, `subst`, `shift`, `NormRel`, `normFuel`, `evens`, `display`,
  `decalage`, `eval`, `updateAlpha`, `extractAlpha`, `initSX`, `initSMu`, `itrFuel`, `xnFuel`,
  `ItrRel`, `XnRel`, and closed-environment evaluation invariance.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public section

/-! ### Abstract syntax -/

/-- Abstract syntax of simplified Displayed Type Theory expressions. Meta-variables
`xVar`, `muVar`, and `alphaVar` use de Bruijn levels; regular context variables `gammaVar`
and interval variables `iVar` use separate de Bruijn indices. -/
inductive DttExpr : Type where
  | sym (name : String)
  | xVar (level : ℕ)
  | muVar (level : ℕ)
  | alphaVar (level : ℕ)
  | gammaVar (index : ℕ)
  | iVar (index : ℕ)
  | lam (body : DttExpr)
  | line (body : DttExpr)
  | app (fn arg : DttExpr)
  | iApp (fn arg : DttExpr)
  | path (space lhs rhs : DttExpr)
  | pathP (line lhs rhs : DttExpr)
  | comp (p1 p2 : DttExpr)
  deriving DecidableEq, Repr

/-! ### Renaming and substitution -/

/-- Weakens a de Bruijn index renaming when moving under a binder: maps `0` to `0` and
`n + 1` to `ρ n + 1`. -/
@[expose] def weakenRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Applies regular-variable renaming `ρC` and interval-variable renaming `ρI` across a
dTT expression, weakening under `lam` and `line` binders respectively. -/
@[expose] def rename (e : DttExpr) (ρC ρI : ℕ → ℕ) : DttExpr :=
  match e with
  | .sym s => .sym s
  | .xVar n => .xVar n
  | .muVar n => .muVar n
  | .alphaVar n => .alphaVar n
  | .gammaVar n => .gammaVar (ρC n)
  | .iVar n => .iVar (ρI n)
  | .lam t => .lam (rename t (weakenRen ρC) ρI)
  | .line t => .line (rename t ρC (weakenRen ρI))
  | .app t s => .app (rename t ρC ρI) (rename s ρC ρI)
  | .iApp t i => .iApp (rename t ρC ρI) (rename i ρC ρI)
  | .path X e1 e2 => .path (rename X ρC ρI) (rename e1 ρC ρI) (rename e2 ρC ρI)
  | .pathP X e1 e2 => .pathP (rename X ρC ρI) (rename e1 ρC ρI) (rename e2 ρC ρI)
  | .comp p1 p2 => .comp (rename p1 ρC ρI) (rename p2 ρC ρI)

/-- Weakens a regular-variable substitution when moving under a `lam` binder. -/
@[expose] def weakenSub (ρ : ℕ → DttExpr) : ℕ → DttExpr
  | 0 => .gammaVar 0
  | n + 1 => rename (ρ n) (· + 1) id

/-- Weakens a regular-variable substitution when moving under a `line` binder by shifting
interval indices in each image term. -/
@[expose] def weakenSubI (ρ : ℕ → DttExpr) : ℕ → DttExpr :=
  fun n => rename (ρ n) id (· + 1)

/-- Simultaneous substitution of regular context variables `gammaVar` in a dTT expression. -/
@[expose] def subst (e : DttExpr) (ρ : ℕ → DttExpr) : DttExpr :=
  match e with
  | .sym s => .sym s
  | .xVar n => .xVar n
  | .muVar n => .muVar n
  | .alphaVar n => .alphaVar n
  | .gammaVar n => ρ n
  | .iVar n => .iVar n
  | .lam t => .lam (subst t (weakenSub ρ))
  | .line t => .line (subst t (weakenSubI ρ))
  | .app t s => .app (subst t ρ) (subst s ρ)
  | .iApp t i => .iApp (subst t ρ) (subst i ρ)
  | .path X e1 e2 => .path (subst X ρ) (subst e1 ρ) (subst e2 ρ)
  | .pathP X e1 e2 => .pathP (subst X ρ) (subst e1 ρ) (subst e2 ρ)
  | .comp p1 p2 => .comp (subst p1 ρ) (subst p2 ρ)

/-- Single-variable β-substitution mapping `gammaVar 0` to `t` and shifting `gammaVar (n + 1)`
down to `gammaVar n`. -/
@[expose] def shiftSub (t : DttExpr) : ℕ → DttExpr
  | 0 => t
  | n + 1 => .gammaVar n

/-- Substitutes `t` for `gammaVar 0` in `e` and shifts remaining `gammaVar` indices down by `1`. -/
@[expose] def shift (e t : DttExpr) : DttExpr :=
  subst e (shiftSub t)

/-! ### Normalisation -/

/-- A dTT expression is in normal form if it contains no β-redex `app (lam _) _`. -/
def IsNormal : DttExpr → Prop
  | .sym _ | .xVar _ | .muVar _ | .alphaVar _ | .gammaVar _ | .iVar _ => True
  | .lam t => IsNormal t
  | .line t => IsNormal t
  | .app t s => IsNormal t ∧ IsNormal s ∧ ∀ g, t ≠ .lam g
  | .iApp t i => IsNormal t ∧ IsNormal i
  | .path X e1 e2 => IsNormal X ∧ IsNormal e1 ∧ IsNormal e2
  | .pathP X e1 e2 => IsNormal X ∧ IsNormal e1 ∧ IsNormal e2
  | .comp p1 p2 => IsNormal p1 ∧ IsNormal p2

/-- Fuel-independent big-step call-by-value β-normalisation relation matching the dTT
normaliser. -/
inductive NormRel : DttExpr → DttExpr → Prop where
  | sym (s : String) : NormRel (.sym s) (.sym s)
  | xVar (n : ℕ) : NormRel (.xVar n) (.xVar n)
  | muVar (n : ℕ) : NormRel (.muVar n) (.muVar n)
  | alphaVar (n : ℕ) : NormRel (.alphaVar n) (.alphaVar n)
  | gammaVar (n : ℕ) : NormRel (.gammaVar n) (.gammaVar n)
  | iVar (n : ℕ) : NormRel (.iVar n) (.iVar n)
  | lam {t tp : DttExpr} : NormRel t tp → NormRel (.lam t) (.lam tp)
  | line {t tp : DttExpr} : NormRel t tp → NormRel (.line t) (.line tp)
  | app_beta {t s g sp v : DttExpr} :
      NormRel t (.lam g) → NormRel s sp → NormRel (shift g sp) v → NormRel (.app t s) v
  | app_ne {t s tp sp : DttExpr} :
      NormRel t tp → NormRel s sp → (∀ g, tp ≠ .lam g) → NormRel (.app t s) (.app tp sp)
  | iApp {t i tp ip : DttExpr} :
      NormRel t tp → NormRel i ip → NormRel (.iApp t i) (.iApp tp ip)
  | path {X e1 e2 Xp e1p e2p : DttExpr} :
      NormRel X Xp → NormRel e1 e1p → NormRel e2 e2p →
      NormRel (.path X e1 e2) (.path Xp e1p e2p)
  | pathP {X e1 e2 Xp e1p e2p : DttExpr} :
      NormRel X Xp → NormRel e1 e1p → NormRel e2 e2p →
      NormRel (.pathP X e1 e2) (.pathP Xp e1p e2p)
  | comp {p1 p2 p1p p2p : DttExpr} :
      NormRel p1 p1p → NormRel p2 p2p → NormRel (.comp p1 p2) (.comp p1p p2p)

/-- Dispatches a normalised application `(tp, sp)` to either β-contraction via `recNorm` or
a neutral application node. -/
@[expose] def normApp (recNorm : DttExpr → Option DttExpr) : DttExpr → DttExpr → Option DttExpr
  | .lam g, sp => recNorm (shift g sp)
  | tp, sp => some (.app tp sp)

/-- One structural normalisation pass delegating newly created β-redexes to `recNorm`. -/
@[expose] def normStep (recNorm : DttExpr → Option DttExpr) : DttExpr → Option DttExpr
  | .sym s => some (.sym s)
  | .xVar n => some (.xVar n)
  | .muVar n => some (.muVar n)
  | .alphaVar n => some (.alphaVar n)
  | .gammaVar n => some (.gammaVar n)
  | .iVar n => some (.iVar n)
  | .lam t => (normStep recNorm t).map .lam
  | .line t => (normStep recNorm t).map .line
  | .app t s =>
      match normStep recNorm t, normStep recNorm s with
      | some tp, some sp => normApp recNorm tp sp
      | _, _ => none
  | .iApp t i =>
      match normStep recNorm t, normStep recNorm i with
      | some tp, some ip => some (.iApp tp ip)
      | _, _ => none
  | .path X e1 e2 =>
      match normStep recNorm X, normStep recNorm e1, normStep recNorm e2 with
      | some Xp, some e1p, some e2p => some (.path Xp e1p e2p)
      | _, _, _ => none
  | .pathP X e1 e2 =>
      match normStep recNorm X, normStep recNorm e1, normStep recNorm e2 with
      | some Xp, some e1p, some e2p => some (.pathP Xp e1p e2p)
      | _, _, _ => none
  | .comp p1 p2 =>
      match normStep recNorm p1, normStep recNorm p2 with
      | some p1p, some p2p => some (.comp p1p p2p)
      | _, _ => none

/-- Total fueled normaliser allowing nested β-reduction chains up to depth `fuel`. -/
@[expose] def normFuel : ℕ → DttExpr → Option DttExpr
  | 0, e => normStep (fun _ => none) e
  | fuel + 1, e => normStep (normFuel fuel) e

/-! ### Display, evens projection, décalage, and evaluation -/

/-- Evens projection renaming on a meta-abstraction: doubles meta-variable levels (`2 * n`)
and transforms regular context indices via `ρ`, weakening under `lam` binders. -/
@[expose] def evens (e : DttExpr) (ρ : ℕ → ℕ) : DttExpr :=
  match e with
  | .sym s => .sym s
  | .xVar n => .xVar (2 * n)
  | .muVar n => .muVar (2 * n)
  | .alphaVar n => .alphaVar (2 * n)
  | .gammaVar n => .gammaVar (ρ n)
  | .iVar n => .iVar n
  | .lam t => .lam (evens t (weakenRen ρ))
  | .line t => .line (evens t ρ)
  | .app t s => .app (evens t ρ) (evens s ρ)
  | .iApp t i => .iApp (evens t ρ) (evens i ρ)
  | .path X e1 e2 => .path (evens X ρ) (evens e1 ρ) (evens e2 ρ)
  | .pathP X e1 e2 => .pathP (evens X ρ) (evens e1 ρ) (evens e2 ρ)
  | .comp p1 p2 => .comp (evens p1 ρ) (evens p2 ρ)

/-- Unary parametricity (`display`) operation on meta-abstractions. On `pathP` whose line is
not syntactically a `line` abstraction, the line is η-expanded over the interval variable. -/
@[expose] def display : DttExpr → DttExpr
  | .sym s => .sym s
  | .xVar n => .xVar (2 * n + 1)
  | .muVar n => .muVar (2 * n + 1)
  | .alphaVar n => .alphaVar (2 * n + 1)
  | .gammaVar n => .gammaVar (2 * n)
  | .iVar n => .iVar n
  | .lam t => .lam (.lam (display t))
  | .line t => .line (display t)
  | .app t s =>
      .app (.app (display t) (evens s (fun n => 2 * n + 1))) (display s)
  | .iApp t i => .iApp (display t) i
  | .path X e1 e2 =>
      .lam (.pathP
        (.line (.app (rename (display X) (· + 1) (· + 1)) (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id))
  | .pathP (.line X) e1 e2 =>
      .lam (.pathP
        (.line (.app (rename (display X) (· + 1) id) (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id))
  | .pathP f e1 e2 =>
      .lam (.pathP
        (.line (.app
          (.iApp (rename (display f) (· + 1) (· + 1)) (.iVar 0))
          (.iApp (.gammaVar 0) (.iVar 0))))
        (rename (display e1) (· + 1) id)
        (rename (display e2) (· + 1) id))
  | .comp p1 p2 => .comp (display p1) (display p2)

/-- Décalage of a meta-abstracted partial substitution, interleaving each term's evens
projection with its display and doubling the length of the list. -/
@[expose] def decalage : List DttExpr → List DttExpr
  | [] => []
  | t :: σ => evens t (fun n => 2 * n + 1) :: display t :: decalage σ

/-- Instantiates meta-variables `xVar`, `muVar`, and `alphaVar` from the corresponding
environments using total `List.getD` lookup. -/
@[expose] def eval (e : DttExpr) (xEnv muEnv alphaEnv : List DttExpr) : DttExpr :=
  match e with
  | .sym s => .sym s
  | .xVar n => xEnv.getD n (.xVar n)
  | .muVar n => muEnv.getD n (.muVar n)
  | .alphaVar n => alphaEnv.getD n (.alphaVar n)
  | .gammaVar n => .gammaVar n
  | .iVar n => .iVar n
  | .lam t => .lam (eval t xEnv muEnv alphaEnv)
  | .line t => .line (eval t xEnv muEnv alphaEnv)
  | .app t s => .app (eval t xEnv muEnv alphaEnv) (eval s xEnv muEnv alphaEnv)
  | .iApp t i => .iApp (eval t xEnv muEnv alphaEnv) (eval i xEnv muEnv alphaEnv)
  | .path X e1 e2 =>
      .path (eval X xEnv muEnv alphaEnv) (eval e1 xEnv muEnv alphaEnv)
        (eval e2 xEnv muEnv alphaEnv)
  | .pathP X e1 e2 =>
      .pathP (eval X xEnv muEnv alphaEnv) (eval e1 xEnv muEnv alphaEnv)
        (eval e2 xEnv muEnv alphaEnv)
  | .comp p1 p2 => .comp (eval p1 xEnv muEnv alphaEnv) (eval p2 xEnv muEnv alphaEnv)

/-! ### Symbol-batch generation and iterative `Xn` extraction -/

/-- Updates the reversed-character generator list with the letter `Char.ofNat (65 + a)` and
its prefix extensions over all existing entries. -/
@[expose] def updateAlpha (a : ℕ) (alphaGen : List (List Char)) : List (List Char) :=
  let c := Char.ofNat (65 + a)
  alphaGen ++ [[c]] ++ alphaGen.map (c :: ·)

/-- Extracts the `a`-th batch of simplex variable symbols (`A`, then `B, AB`, then
`C, AC, BC, ABC`, etc.) as `DttExpr.sym` terms. -/
@[expose] def extractAlpha (a : ℕ) (alphaGen : List (List Char)) : List DttExpr :=
  let c := Char.ofNat (65 + a)
  (([c] :: alphaGen.map (c :: ·)).map fun l => .sym (String.ofList l.reverse))

/-- Initial partial substitution component for `X` in `Perm X μ`:
`[λ B. Path X (μ A B) (μ B A)]`. -/
@[expose] def initSX : List DttExpr :=
  [.lam (.path (.xVar 0)
    (.app (.app (.muVar 0) (.alphaVar 0)) (.gammaVar 0))
    (.app (.app (.muVar 0) (.gammaVar 0)) (.alphaVar 0)))]

/-- Initial partial substitution component for `μ` in `Perm X μ`:
`[λ B AB C AC. (λ i. μ (AB i) C) · (λ i. μ B (AC i))]`. -/
@[expose] def initSMu : List DttExpr :=
  [.lam (.lam (.lam (.lam
    (.comp
      (.line (.app (.app (.muVar 0) (.iApp (.gammaVar 2) (.iVar 0))) (.gammaVar 1)))
      (.line (.app (.app (.muVar 0) (.gammaVar 3)) (.iApp (.gammaVar 0) (.iVar 0))))))))]

/-- Normalises every expression in a list using `normFuel fuel`. -/
@[expose] def mapNormFuel (fuel : ℕ) : List DttExpr → Option (List DttExpr)
  | [] => some []
  | e :: es =>
      match normFuel fuel e, mapNormFuel fuel es with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-- Fueled iterative simplex-type extraction loop matching the Appendix `itr` procedure. -/
@[expose] def itrFuel (fuel : ℕ) :
    ℕ → ℕ → List DttExpr → List DttExpr → List DttExpr → List DttExpr →
    List (List Char) → Option DttExpr
  | 0, a, _, _, xEnv, _, alphaGen =>
      normFuel fuel
        (List.foldl DttExpr.app (xEnv.getLastD (.sym "X")) (extractAlpha a alphaGen).dropLast)
  | n + 1, a, sx, smu, xEnv, muEnv, alphaGen =>
      let alphaBatch := extractAlpha a alphaGen
      match mapNormFuel fuel (sx.map (fun x => eval x xEnv muEnv alphaBatch)),
            mapNormFuel fuel (smu.map (fun m => eval m xEnv muEnv alphaBatch)) with
      | some xNew, some muNew =>
          itrFuel fuel n (a + 1) (decalage sx) (decalage smu)
            (xEnv ++ xNew) (muEnv ++ muNew) (updateAlpha a alphaGen)
      | _, _ => none

/-- Fueled extraction of the `n`-simplex type `(Perm X μ)_n`. -/
@[expose] def xnFuel (fuel n : ℕ) : Option DttExpr :=
  itrFuel fuel n 0 initSX initSMu [.sym "X"] [.sym "μ"] []

/-- Fuel-independent relational specification of the iterative simplex-type extraction loop
backed by `NormRel`. -/
inductive ItrRel :
    ℕ → ℕ → List DttExpr → List DttExpr → List DttExpr → List DttExpr →
    List (List Char) → DttExpr → Prop where
  | zero {a : ℕ} {sx smu xEnv muEnv : List DttExpr} {alphaGen : List (List Char)} {v : DttExpr} :
      NormRel
        (List.foldl DttExpr.app (xEnv.getLastD (.sym "X")) (extractAlpha a alphaGen).dropLast)
        v →
      ItrRel 0 a sx smu xEnv muEnv alphaGen v
  | succ {n a : ℕ} {sx smu xEnv muEnv xNew muNew : List DttExpr}
      {alphaGen : List (List Char)} {v : DttExpr} :
      List.Forall₂ NormRel
        (sx.map (fun x => eval x xEnv muEnv (extractAlpha a alphaGen))) xNew →
      List.Forall₂ NormRel
        (smu.map (fun m => eval m xEnv muEnv (extractAlpha a alphaGen))) muNew →
      ItrRel n (a + 1) (decalage sx) (decalage smu)
        (xEnv ++ xNew) (muEnv ++ muNew) (updateAlpha a alphaGen) v →
      ItrRel (n + 1) a sx smu xEnv muEnv alphaGen v

/-- Fuel-independent relational specification of the `n`-simplex type `(Perm X μ)_n`. -/
def XnRel (n : ℕ) (v : DttExpr) : Prop :=
  ItrRel n 0 initSX initSMu [.sym "X"] [.sym "μ"] [] v

/-! ### Closedness predicates -/

/-- `e` contains no meta-variables (`xVar`, `muVar`, `alphaVar`). -/
def IsClosedMeta : DttExpr → Prop
  | .sym _ | .gammaVar _ | .iVar _ => True
  | .xVar _ | .muVar _ | .alphaVar _ => False
  | .lam t | .line t => IsClosedMeta t
  | .app t s | .iApp t s | .comp t s => IsClosedMeta t ∧ IsClosedMeta s
  | .path X e1 e2 | .pathP X e1 e2 => IsClosedMeta X ∧ IsClosedMeta e1 ∧ IsClosedMeta e2

/-- Every regular variable index in `e` is `< cDepth` and every interval variable index
in `e` is `< iDepth`. -/
def NoFreeVars : DttExpr → ℕ → ℕ → Prop
  | .sym _, _, _ | .xVar _, _, _ | .muVar _, _, _ | .alphaVar _, _, _ => True
  | .gammaVar n, c, _ => n < c
  | .iVar n, _, i => n < i
  | .lam t, c, i => NoFreeVars t (c + 1) i
  | .line t, c, i => NoFreeVars t c (i + 1)
  | .app t s, c, i | .iApp t s, c, i | .comp t s, c, i =>
      NoFreeVars t c i ∧ NoFreeVars s c i
  | .path X e1 e2, c, i | .pathP X e1 e2, c, i =>
      NoFreeVars X c i ∧ NoFreeVars e1 c i ∧ NoFreeVars e2 c i

/-- `e` has no free regular (`gammaVar`) or interval (`iVar`) variables. -/
def IsClosedTerm (e : DttExpr) : Prop :=
  NoFreeVars e 0 0

/-! ### Basic equational API lemmas -/

@[simp] theorem weakenRen_zero (ρ : ℕ → ℕ) : weakenRen ρ 0 = 0 := rfl
@[simp] theorem weakenRen_succ (ρ : ℕ → ℕ) (n : ℕ) : weakenRen ρ (n + 1) = ρ n + 1 := rfl

@[simp] theorem weakenSub_zero (ρ : ℕ → DttExpr) : weakenSub ρ 0 = .gammaVar 0 := rfl
@[simp] theorem weakenSub_succ (ρ : ℕ → DttExpr) (n : ℕ) :
    weakenSub ρ (n + 1) = rename (ρ n) (· + 1) id := rfl

@[simp] theorem weakenSubI_apply (ρ : ℕ → DttExpr) (n : ℕ) :
    weakenSubI ρ n = rename (ρ n) id (· + 1) := rfl

@[simp] theorem shiftSub_zero (t : DttExpr) : shiftSub t 0 = t := rfl
@[simp] theorem shiftSub_succ (t : DttExpr) (n : ℕ) : shiftSub t (n + 1) = .gammaVar n := rfl

theorem xnRel_iff (n : ℕ) (v : DttExpr) :
    XnRel n v ↔ ItrRel n 0 initSX initSMu [.sym "X"] [.sym "μ"] [] v :=
  Iff.rfl

theorem isClosedTerm_iff (e : DttExpr) : IsClosedTerm e ↔ NoFreeVars e 0 0 :=
  Iff.rfl

/-! ### Syntactic metatheorems: renaming and substitution -/

/-- Weakening the identity renaming yields the identity renaming. -/
@[simp] theorem weakenRen_id : weakenRen id = id := by
  funext n
  cases n <;> rfl

/-- Weakening commutes with composition of renamings. -/
theorem weakenRen_comp (σ ρ : ℕ → ℕ) : weakenRen (σ ∘ ρ) = weakenRen σ ∘ weakenRen ρ := by
  funext n
  cases n <;> rfl

/-- Renaming by identity functions leaves every dTT expression unchanged. -/
@[simp] theorem rename_id (e : DttExpr) : rename e id id = e := by
  induction e <;> simp [rename, *]

/-- Sequential renamings compose functorially. -/
theorem rename_comp (e : DttExpr) (ρC ρI σC σI : ℕ → ℕ) :
    rename (rename e ρC ρI) σC σI = rename e (σC ∘ ρC) (σI ∘ ρI) := by
  induction e generalizing ρC ρI σC σI <;> simp [rename, weakenRen_comp, *]

/-- Weakening the identity substitution `DttExpr.gammaVar` under `lam` preserves it. -/
@[simp] theorem weakenSub_gammaVar : weakenSub DttExpr.gammaVar = DttExpr.gammaVar := by
  funext n; cases n <;> rfl

/-- Weakening the identity substitution `DttExpr.gammaVar` under `line` preserves it. -/
@[simp] theorem weakenSubI_gammaVar : weakenSubI DttExpr.gammaVar = DttExpr.gammaVar := by
  funext n; rfl

/-- Substituting `DttExpr.gammaVar` leaves every dTT expression unchanged. -/
@[simp] theorem subst_gammaVar (e : DttExpr) : subst e DttExpr.gammaVar = e := by
  induction e <;> simp [subst, *]

/-! ### Normalisation soundness, determinism, and normal-form theorems -/

private theorem normApp_sound {recNorm : DttExpr → Option DttExpr}
    (hrec : ∀ e v, recNorm e = some v → NormRel e v)
    {t s tp sp v : DttExpr}
    (ht : NormRel t tp) (hs : NormRel s sp) (happ : normApp recNorm tp sp = some v) :
    NormRel (.app t s) v := by
  cases tp with
  | lam g => exact NormRel.app_beta ht hs (hrec _ _ happ)
  | sym _ | xVar _ | muVar _ | alphaVar _ | gammaVar _ | iVar _
  | line _ | app _ _ | iApp _ _ | path _ _ _ | pathP _ _ _ | comp _ _ =>
      simp only [normApp, Option.some.injEq] at happ
      subst happ
      exact NormRel.app_ne ht hs (fun g h => by cases h)

private theorem normStep_sound {recNorm : DttExpr → Option DttExpr}
    (hrec : ∀ e v, recNorm e = some v → NormRel e v) :
    ∀ {e v : DttExpr}, normStep recNorm e = some v → NormRel e v
  | .sym s, _, h => by cases h; exact .sym s
  | .xVar n, _, h => by cases h; exact .xVar n
  | .muVar n, _, h => by cases h; exact .muVar n
  | .alphaVar n, _, h => by cases h; exact .alphaVar n
  | .gammaVar n, _, h => by cases h; exact .gammaVar n
  | .iVar n, _, h => by cases h; exact .iVar n
  | .lam t, _, h => by
      simp only [normStep, Option.map_eq_some_iff] at h
      rcases h with ⟨tp, htp, rfl⟩
      exact .lam (normStep_sound hrec htp)
  | .line t, _, h => by
      simp only [normStep, Option.map_eq_some_iff] at h
      rcases h with ⟨tp, htp, rfl⟩
      exact .line (normStep_sound hrec htp)
  | .app t s, _, h => by
      simp only [normStep] at h
      split at h <;> rename_i ht hs
      · exact normApp_sound hrec (normStep_sound hrec ht) (normStep_sound hrec hs) h
      · cases h
  | .iApp t i, _, h => by
      simp only [normStep] at h
      split at h <;> rename_i ht hi
      · cases h; exact .iApp (normStep_sound hrec ht) (normStep_sound hrec hi)
      · cases h
  | .path X e1 e2, _, h => by
      simp only [normStep] at h
      split at h <;> rename_i hX h1 h2
      · cases h
        exact .path (normStep_sound hrec hX) (normStep_sound hrec h1) (normStep_sound hrec h2)
      · cases h
  | .pathP X e1 e2, _, h => by
      simp only [normStep] at h
      split at h <;> rename_i hX h1 h2
      · cases h
        exact .pathP (normStep_sound hrec hX) (normStep_sound hrec h1) (normStep_sound hrec h2)
      · cases h
  | .comp p1 p2, _, h => by
      simp only [normStep] at h
      split at h <;> rename_i h1 h2
      · cases h; exact .comp (normStep_sound hrec h1) (normStep_sound hrec h2)
      · cases h

/-- Soundness of the fueled normaliser with respect to `NormRel`. -/
theorem normFuel_sound : ∀ {fuel : ℕ} {e v : DttExpr}, normFuel fuel e = some v → NormRel e v
  | 0, _, _, h => normStep_sound (fun _ _ h0 => by cases h0) h
  | _ + 1, _, _, h => normStep_sound (fun _ _ hrec => normFuel_sound hrec) h

/-- Big-step normalisation is deterministic. -/
theorem NormRel.deterministic {e v₁ v₂ : DttExpr} (h₁ : NormRel e v₁) (h₂ : NormRel e v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | sym _ | xVar _ | muVar _ | alphaVar _ | gammaVar _ | iVar _ =>
      cases h₂; rfl
  | lam _ ih =>
      cases h₂ with | lam h₂ => exact congrArg DttExpr.lam (ih h₂)
  | line _ ih =>
      cases h₂ with | line h₂ => exact congrArg DttExpr.line (ih h₂)
  | app_beta _ _ _ iht ihs ihv =>
      cases h₂ with
      | app_beta ht₂ hs₂ hv₂ =>
          have hlam := iht ht₂
          injection hlam with hg
          have hsp := ihs hs₂
          subst hg; subst hsp
          exact ihv hv₂
      | app_ne ht₂ _ hne => exact absurd (iht ht₂).symm (hne _)
  | app_ne _ _ hne iht ihs =>
      cases h₂ with
      | app_beta ht₂ _ _ => exact absurd (iht ht₂) (hne _)
      | app_ne ht₂ hs₂ _ => exact congrArg₂ DttExpr.app (iht ht₂) (ihs hs₂)
  | iApp _ _ iht ihi =>
      cases h₂ with | iApp ht₂ hi₂ => exact congrArg₂ DttExpr.iApp (iht ht₂) (ihi hi₂)
  | path _ _ _ ihX ih1 ih2 =>
      cases h₂ with | path hX₂ h1₂ h2₂ => rw [ihX hX₂, ih1 h1₂, ih2 h2₂]
  | pathP _ _ _ ihX ih1 ih2 =>
      cases h₂ with | pathP hX₂ h1₂ h2₂ => rw [ihX hX₂, ih1 h1₂, ih2 h2₂]
  | comp _ _ ih1 ih2 =>
      cases h₂ with | comp h1₂ h2₂ => exact congrArg₂ DttExpr.comp (ih1 h1₂) (ih2 h2₂)

/-- Every output of `NormRel` is a normal form. -/
theorem NormRel.isNormal {e v : DttExpr} (h : NormRel e v) : IsNormal v := by
  induction h with
  | sym _ | xVar _ | muVar _ | alphaVar _ | gammaVar _ | iVar _ => trivial
  | lam _ ih | line _ ih => exact ih
  | app_beta _ _ _ _ _ ihv => exact ihv
  | app_ne _ _ hne iht ihs => exact ⟨iht, ihs, hne⟩
  | iApp _ _ iht ihi => exact ⟨iht, ihi⟩
  | path _ _ _ ihX ih1 ih2 => exact ⟨ihX, ih1, ih2⟩
  | pathP _ _ _ ihX ih1 ih2 => exact ⟨ihX, ih1, ih2⟩
  | comp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

/-- Every normal form normalises to itself. -/
theorem NormRel.of_isNormal : ∀ {v : DttExpr}, IsNormal v → NormRel v v
  | .sym s, _ => .sym s
  | .xVar n, _ => .xVar n
  | .muVar n, _ => .muVar n
  | .alphaVar n, _ => .alphaVar n
  | .gammaVar n, _ => .gammaVar n
  | .iVar n, _ => .iVar n
  | .lam _, h => .lam (NormRel.of_isNormal h)
  | .line _, h => .line (NormRel.of_isNormal h)
  | .app _ _, ⟨ht, hs, hne⟩ =>
      .app_ne (NormRel.of_isNormal ht) (NormRel.of_isNormal hs) hne
  | .iApp _ _, ⟨ht, hi⟩ => .iApp (NormRel.of_isNormal ht) (NormRel.of_isNormal hi)
  | .path _ _ _, ⟨hX, h1, h2⟩ =>
      .path (NormRel.of_isNormal hX) (NormRel.of_isNormal h1) (NormRel.of_isNormal h2)
  | .pathP _ _ _, ⟨hX, h1, h2⟩ =>
      .pathP (NormRel.of_isNormal hX) (NormRel.of_isNormal h1) (NormRel.of_isNormal h2)
  | .comp _ _, ⟨h1, h2⟩ => .comp (NormRel.of_isNormal h1) (NormRel.of_isNormal h2)

/-! ### Length laws for décalage and symbol-batch generation -/

/-- Décalage doubles the length of a partial substitution list. -/
@[simp] theorem length_decalage (σ : List DttExpr) : (decalage σ).length = 2 * σ.length := by
  induction σ with
  | nil => rfl
  | cons _ _ ih =>
      simp only [decalage, List.length_cons, ih]
      omega

/-- Updating the symbol generator doubles its length and adds one new singleton letter. -/
@[simp] theorem length_updateAlpha (a : ℕ) (g : List (List Char)) :
    (updateAlpha a g).length = 2 * g.length + 1 := by
  simp only [updateAlpha, List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- Extracting the `a`-th symbol batch produces `g.length + 1` symbols. -/
@[simp] theorem length_extractAlpha (a : ℕ) (g : List (List Char)) :
    (extractAlpha a g).length = g.length + 1 := by
  simp only [extractAlpha, List.length_map, List.length_cons]

/-! ### Soundness, determinism, and normality of `ItrRel` and `XnRel` -/

private theorem mapNormFuel_sound {fuel : ℕ} :
    ∀ {es vs : List DttExpr}, mapNormFuel fuel es = some vs → List.Forall₂ NormRel es vs
  | [], vs, h => by
      simp only [mapNormFuel, Option.some.injEq] at h
      subst h
      exact .nil
  | e :: es, vs, h => by
      simp only [mapNormFuel] at h
      cases he : normFuel fuel e with
      | none => simp [he] at h
      | some v =>
          cases hes : mapNormFuel fuel es with
          | none => simp [he, hes] at h
          | some ws =>
              simp only [he, hes, Option.some.injEq] at h
              subst h
              exact .cons (normFuel_sound he) (mapNormFuel_sound hes)

private theorem forall₂_normRel_deterministic {es vs₁ vs₂ : List DttExpr}
    (h₁ : List.Forall₂ NormRel es vs₁) (h₂ : List.Forall₂ NormRel es vs₂) : vs₁ = vs₂ := by
  induction h₁ generalizing vs₂ with
  | nil => cases h₂; rfl
  | cons he _ ih =>
      cases h₂ with
      | cons he₂ h₂ => exact congrArg₂ List.cons (he.deterministic he₂) (ih h₂)

/-- Soundness of `itrFuel` with respect to the fuel-independent relation `ItrRel`. -/
theorem itrFuel_sound {fuel : ℕ} :
    ∀ {n a : ℕ} {sx smu xEnv muEnv : List DttExpr} {alphaGen : List (List Char)} {v : DttExpr},
      itrFuel fuel n a sx smu xEnv muEnv alphaGen = some v →
      ItrRel n a sx smu xEnv muEnv alphaGen v
  | 0, _, _, _, _, _, _, _, h => ItrRel.zero (normFuel_sound h)
  | n + 1, a, sx, smu, xEnv, muEnv, alphaGen, v, h => by
      simp only [itrFuel] at h
      cases hx : mapNormFuel fuel (sx.map (fun x => eval x xEnv muEnv (extractAlpha a alphaGen)))
        with
      | none => simp [hx] at h
      | some xNew =>
          cases hmu :
              mapNormFuel fuel (smu.map (fun m => eval m xEnv muEnv (extractAlpha a alphaGen)))
            with
          | none => simp [hx, hmu] at h
          | some muNew =>
              simp only [hx, hmu] at h
              exact ItrRel.succ (mapNormFuel_sound hx) (mapNormFuel_sound hmu) (itrFuel_sound h)

/-- Soundness of `xnFuel` with respect to `XnRel`. -/
theorem xnFuel_sound {fuel n : ℕ} {v : DttExpr} (h : xnFuel fuel n = some v) : XnRel n v :=
  itrFuel_sound h

/-- The iterative extraction relation `ItrRel` is deterministic. -/
theorem ItrRel.deterministic {n a : ℕ} {sx smu xEnv muEnv : List DttExpr}
    {alphaGen : List (List Char)} {v₁ v₂ : DttExpr}
    (h₁ : ItrRel n a sx smu xEnv muEnv alphaGen v₁)
    (h₂ : ItrRel n a sx smu xEnv muEnv alphaGen v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | zero hn₁ => cases h₂ with | zero hn₂ => exact hn₁.deterministic hn₂
  | succ hx₁ hmu₁ _ ih =>
      cases h₂ with
      | succ hx₂ hmu₂ hitr₂ =>
          have hxeq := forall₂_normRel_deterministic hx₁ hx₂
          have hmueq := forall₂_normRel_deterministic hmu₁ hmu₂
          subst hxeq; subst hmueq
          exact ih hitr₂

/-- The `n`-simplex extraction relation `XnRel` is deterministic. -/
theorem XnRel.deterministic {n : ℕ} {v₁ v₂ : DttExpr}
    (h₁ : XnRel n v₁) (h₂ : XnRel n v₂) : v₁ = v₂ :=
  ItrRel.deterministic h₁ h₂

/-- Every output of `ItrRel` is in normal form. -/
theorem ItrRel.isNormal {n a : ℕ} {sx smu xEnv muEnv : List DttExpr}
    {alphaGen : List (List Char)} {v : DttExpr}
    (h : ItrRel n a sx smu xEnv muEnv alphaGen v) : IsNormal v := by
  induction h with
  | zero hn => exact hn.isNormal
  | succ _ _ _ ih => exact ih

/-- Every output of `XnRel` is in normal form. -/
theorem XnRel.isNormal {n : ℕ} {v : DttExpr} (h : XnRel n v) : IsNormal v :=
  ItrRel.isNormal h

/-! ### Closed-environment evaluation invariance -/

private theorem getD_mem_of_lt {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α), n < l.length → l.getD n d ∈ l
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by simp [List.getD]
  | _ :: tl, n + 1, d, h => by
      simp only [List.getD, List.getElem?_cons_succ]
      exact List.mem_cons_of_mem _ (getD_mem_of_lt tl n d (Nat.lt_of_succ_lt_succ h))

private theorem getD_eq_default_of_le {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α), l.length ≤ n → l.getD n d = d
  | [], _, _, _ => by simp [List.getD]
  | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: tl, n + 1, d, h => by
      simp only [List.getD, List.getElem?_cons_succ]
      exact getD_eq_default_of_le tl n d (Nat.le_of_succ_le_succ h)

/-- A renaming acting as the identity on all indices below `(c, i)` fixes every expression
satisfying `NoFreeVars e c i`. -/
theorem rename_eq_of_noFreeVars {e : DttExpr} {c i : ℕ} {ρC ρI : ℕ → ℕ}
    (h : NoFreeVars e c i) (hC : ∀ k < c, ρC k = k) (hI : ∀ k < i, ρI k = k) :
    rename e ρC ρI = e := by
  induction e generalizing c i ρC ρI with
  | sym _ | xVar _ | muVar _ | alphaVar _ => rfl
  | gammaVar n => exact congrArg DttExpr.gammaVar (hC n h)
  | iVar n => exact congrArg DttExpr.iVar (hI n h)
  | lam t ih =>
      refine congrArg DttExpr.lam (ih h ?_ hI)
      intro k hk
      cases k with
      | zero => rfl
      | succ k => simp only [weakenRen_succ, hC k (Nat.lt_of_succ_lt_succ hk)]
  | line t ih =>
      refine congrArg DttExpr.line (ih h hC ?_)
      intro k hk
      cases k with
      | zero => rfl
      | succ k => simp only [weakenRen_succ, hI k (Nat.lt_of_succ_lt_succ hk)]
  | app _ _ iht ihs => exact congrArg₂ DttExpr.app (iht h.1 hC hI) (ihs h.2 hC hI)
  | iApp _ _ iht ihj => exact congrArg₂ DttExpr.iApp (iht h.1 hC hI) (ihj h.2 hC hI)
  | path _ _ _ ihX ih1 ih2 =>
      simp only [rename, ihX h.1 hC hI, ih1 h.2.1 hC hI, ih2 h.2.2 hC hI]
  | pathP _ _ _ ihX ih1 ih2 =>
      simp only [rename, ihX h.1 hC hI, ih1 h.2.1 hC hI, ih2 h.2.2 hC hI]
  | comp _ _ ih1 ih2 => exact congrArg₂ DttExpr.comp (ih1 h.1 hC hI) (ih2 h.2 hC hI)

/-- A substitution acting as `DttExpr.gammaVar` on all indices below `c` fixes every expression
satisfying `NoFreeVars e c i`. -/
theorem subst_eq_of_noFreeVars {e : DttExpr} {c i : ℕ} {ρ : ℕ → DttExpr}
    (h : NoFreeVars e c i) (hρ : ∀ k < c, ρ k = .gammaVar k) :
    subst e ρ = e := by
  induction e generalizing c i ρ with
  | sym _ | xVar _ | muVar _ | alphaVar _ | iVar _ => rfl
  | gammaVar n => exact hρ n h
  | lam t ih =>
      refine congrArg DttExpr.lam (ih h ?_)
      intro k hk
      cases k with
      | zero => rfl
      | succ k => simp only [weakenSub_succ, hρ k (Nat.lt_of_succ_lt_succ hk), rename]
  | line t ih =>
      refine congrArg DttExpr.line (ih h ?_)
      intro k hk
      simp only [weakenSubI_apply, hρ k hk, rename, id]
  | app _ _ iht ihs => exact congrArg₂ DttExpr.app (iht h.1 hρ) (ihs h.2 hρ)
  | iApp _ _ iht ihj => exact congrArg₂ DttExpr.iApp (iht h.1 hρ) (ihj h.2 hρ)
  | path _ _ _ ihX ih1 ih2 =>
      simp only [subst, ihX h.1 hρ, ih1 h.2.1 hρ, ih2 h.2.2 hρ]
  | pathP _ _ _ ihX ih1 ih2 =>
      simp only [subst, ihX h.1 hρ, ih1 h.2.1 hρ, ih2 h.2.2 hρ]
  | comp _ _ ih1 ih2 => exact congrArg₂ DttExpr.comp (ih1 h.1 hρ) (ih2 h.2 hρ)

/-- Every closed term is invariant under arbitrary renamings. -/
theorem rename_eq_of_isClosedTerm {e : DttExpr} (h : IsClosedTerm e) (ρC ρI : ℕ → ℕ) :
    rename e ρC ρI = e :=
  rename_eq_of_noFreeVars h (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

/-- Every closed term is invariant under arbitrary regular-variable substitutions. -/
theorem subst_eq_of_isClosedTerm {e : DttExpr} (h : IsClosedTerm e) (ρ : ℕ → DttExpr) :
    subst e ρ = e :=
  subst_eq_of_noFreeVars h (fun _ hk => absurd hk (Nat.not_lt_zero _))

/-- Evaluating a meta-expression in closed environments commutes with renaming, justifying
evaluating under `lam` and `line` binders without weakening the environments. -/
theorem rename_eval_of_closed (e : DttExpr) {xEnv muEnv alphaEnv : List DttExpr}
    (hx : ∀ t ∈ xEnv, IsClosedTerm t)
    (hmu : ∀ t ∈ muEnv, IsClosedTerm t)
    (halpha : ∀ t ∈ alphaEnv, IsClosedTerm t)
    (ρC ρI : ℕ → ℕ) :
    rename (eval e xEnv muEnv alphaEnv) ρC ρI = eval (rename e ρC ρI) xEnv muEnv alphaEnv := by
  induction e generalizing ρC ρI with
  | sym _ | gammaVar _ | iVar _ => rfl
  | xVar n =>
      simp only [eval, rename]
      by_cases h : n < xEnv.length
      · exact rename_eq_of_isClosedTerm (hx _ (getD_mem_of_lt xEnv n _ h)) ρC ρI
      · rw [getD_eq_default_of_le xEnv n _ (Nat.le_of_not_lt h)]; rfl
  | muVar n =>
      simp only [eval, rename]
      by_cases h : n < muEnv.length
      · exact rename_eq_of_isClosedTerm (hmu _ (getD_mem_of_lt muEnv n _ h)) ρC ρI
      · rw [getD_eq_default_of_le muEnv n _ (Nat.le_of_not_lt h)]; rfl
  | alphaVar n =>
      simp only [eval, rename]
      by_cases h : n < alphaEnv.length
      · exact rename_eq_of_isClosedTerm (halpha _ (getD_mem_of_lt alphaEnv n _ h)) ρC ρI
      · rw [getD_eq_default_of_le alphaEnv n _ (Nat.le_of_not_lt h)]; rfl
  | lam _ ih => exact congrArg DttExpr.lam (ih (weakenRen ρC) ρI)
  | line _ ih => exact congrArg DttExpr.line (ih ρC (weakenRen ρI))
  | app _ _ iht ihs => exact congrArg₂ DttExpr.app (iht ρC ρI) (ihs ρC ρI)
  | iApp _ _ iht ihi => exact congrArg₂ DttExpr.iApp (iht ρC ρI) (ihi ρC ρI)
  | path _ _ _ ihX ih1 ih2 =>
      simp only [eval, rename, ihX ρC ρI, ih1 ρC ρI, ih2 ρC ρI]
  | pathP _ _ _ ihX ih1 ih2 =>
      simp only [eval, rename, ihX ρC ρI, ih1 ρC ρI, ih2 ρC ρI]
  | comp _ _ ih1 ih2 => exact congrArg₂ DttExpr.comp (ih1 ρC ρI) (ih2 ρC ρI)

/-- Meta-closed expressions are invariant under `eval`. -/
theorem eval_eq_of_isClosedMeta {e : DttExpr} (h : IsClosedMeta e)
    (xEnv muEnv alphaEnv : List DttExpr) :
    eval e xEnv muEnv alphaEnv = e := by
  induction e with
  | sym _ | gammaVar _ | iVar _ => rfl
  | xVar _ | muVar _ | alphaVar _ => exact False.elim h
  | lam _ ih => exact congrArg DttExpr.lam (ih h)
  | line _ ih => exact congrArg DttExpr.line (ih h)
  | app _ _ iht ihs => exact congrArg₂ DttExpr.app (iht h.1) (ihs h.2)
  | iApp _ _ iht ihi => exact congrArg₂ DttExpr.iApp (iht h.1) (ihi h.2)
  | path _ _ _ ihX ih1 ih2 => simp only [eval, ihX h.1, ih1 h.2.1, ih2 h.2.2]
  | pathP _ _ _ ihX ih1 ih2 => simp only [eval, ihX h.1, ih1 h.2.1, ih2 h.2.2]
  | comp _ _ ih1 ih2 => exact congrArg₂ DttExpr.comp (ih1 h.1) (ih2 h.2)

/-- Evaluating a meta-expression in closed environments commutes with regular-variable
substitution (evaluating each substituted image term in the same environments). -/
theorem subst_eval_of_closed (e : DttExpr) {xEnv muEnv alphaEnv : List DttExpr}
    (hx : ∀ t ∈ xEnv, IsClosedTerm t)
    (hmu : ∀ t ∈ muEnv, IsClosedTerm t)
    (halpha : ∀ t ∈ alphaEnv, IsClosedTerm t)
    (ρ : ℕ → DttExpr) :
    subst (eval e xEnv muEnv alphaEnv) (fun n => eval (ρ n) xEnv muEnv alphaEnv) =
      eval (subst e ρ) xEnv muEnv alphaEnv := by
  induction e generalizing ρ with
  | sym _ | gammaVar _ | iVar _ => rfl
  | xVar n =>
      simp only [eval, subst]
      by_cases h : n < xEnv.length
      · exact subst_eq_of_isClosedTerm (hx _ (getD_mem_of_lt xEnv n _ h)) _
      · rw [getD_eq_default_of_le xEnv n _ (Nat.le_of_not_lt h)]; rfl
  | muVar n =>
      simp only [eval, subst]
      by_cases h : n < muEnv.length
      · exact subst_eq_of_isClosedTerm (hmu _ (getD_mem_of_lt muEnv n _ h)) _
      · rw [getD_eq_default_of_le muEnv n _ (Nat.le_of_not_lt h)]; rfl
  | alphaVar n =>
      simp only [eval, subst]
      by_cases h : n < alphaEnv.length
      · exact subst_eq_of_isClosedTerm (halpha _ (getD_mem_of_lt alphaEnv n _ h)) _
      · rw [getD_eq_default_of_le alphaEnv n _ (Nat.le_of_not_lt h)]; rfl
  | lam t ih =>
      have hweak : weakenSub (fun n => eval (ρ n) xEnv muEnv alphaEnv) =
          fun n => eval (weakenSub ρ n) xEnv muEnv alphaEnv := by
        funext n
        cases n with
        | zero => rfl
        | succ n =>
            simp only [weakenSub_succ]
            exact rename_eval_of_closed (ρ n) hx hmu halpha (· + 1) id
      simp only [eval, subst, hweak, ih (weakenSub ρ)]
  | line t ih =>
      have hweak : weakenSubI (fun n => eval (ρ n) xEnv muEnv alphaEnv) =
          fun n => eval (weakenSubI ρ n) xEnv muEnv alphaEnv := by
        funext n
        simp only [weakenSubI_apply]
        exact rename_eval_of_closed (ρ n) hx hmu halpha id (· + 1)
      simp only [eval, subst, hweak, ih (weakenSubI ρ)]
  | app _ _ iht ihs => exact congrArg₂ DttExpr.app (iht ρ) (ihs ρ)
  | iApp _ _ iht ihi => exact congrArg₂ DttExpr.iApp (iht ρ) (ihi ρ)
  | path _ _ _ ihX ih1 ih2 => simp only [eval, subst, ihX ρ, ih1 ρ, ih2 ρ]
  | pathP _ _ _ ihX ih1 ih2 => simp only [eval, subst, ihX ρ, ih1 ρ, ih2 ρ]
  | comp _ _ ih1 ih2 => exact congrArg₂ DttExpr.comp (ih1 ρ) (ih2 ρ)

/-- For meta-closed substitutions, evaluating in closed environments commutes directly with
`subst`. -/
theorem subst_eval_of_closed_meta (e : DttExpr) {xEnv muEnv alphaEnv : List DttExpr}
    (hx : ∀ t ∈ xEnv, IsClosedTerm t)
    (hmu : ∀ t ∈ muEnv, IsClosedTerm t)
    (halpha : ∀ t ∈ alphaEnv, IsClosedTerm t)
    {ρ : ℕ → DttExpr} (hρ : ∀ n, IsClosedMeta (ρ n)) :
    subst (eval e xEnv muEnv alphaEnv) ρ = eval (subst e ρ) xEnv muEnv alphaEnv := by
  have heq : (fun n => eval (ρ n) xEnv muEnv alphaEnv) = ρ := by
    funext n
    exact eval_eq_of_isClosedMeta (hρ n) xEnv muEnv alphaEnv
  have h := subst_eval_of_closed e hx hmu halpha ρ
  rwa [heq] at h

/-- Evaluating in closed environments commutes with single-variable β-shifting `shift`. -/
theorem shift_eval_of_closed (e t : DttExpr) {xEnv muEnv alphaEnv : List DttExpr}
    (hx : ∀ u ∈ xEnv, IsClosedTerm u)
    (hmu : ∀ u ∈ muEnv, IsClosedTerm u)
    (halpha : ∀ u ∈ alphaEnv, IsClosedTerm u) :
    shift (eval e xEnv muEnv alphaEnv) (eval t xEnv muEnv alphaEnv) =
      eval (shift e t) xEnv muEnv alphaEnv := by
  have hsub : shiftSub (eval t xEnv muEnv alphaEnv) =
      fun n => eval (shiftSub t n) xEnv muEnv alphaEnv := by
    funext n
    cases n <;> rfl
  simp only [shift, hsub]
  exact subst_eval_of_closed e hx hmu halpha (shiftSub t)

/-- Every symbol generated by `extractAlpha` is both meta-closed and term-closed. -/
theorem mem_extractAlpha_closed (a : ℕ) (g : List (List Char)) {t : DttExpr}
    (ht : t ∈ extractAlpha a g) : IsClosedMeta t ∧ IsClosedTerm t := by
  simp only [extractAlpha, List.mem_map] at ht
  rcases ht with ⟨_, _, rfl⟩
  exact ⟨trivial, trivial⟩

/-- Every initial term in `initSX` has no free regular or interval variables. -/
theorem isClosedTerm_initSX : ∀ t ∈ initSX, IsClosedTerm t := by
  intro t ht
  simp only [initSX, List.mem_singleton] at ht
  subst ht
  simp [IsClosedTerm, NoFreeVars]

/-- Every initial term in `initSMu` has no free regular or interval variables. -/
theorem isClosedTerm_initSMu : ∀ t ∈ initSMu, IsClosedTerm t := by
  intro t ht
  simp only [initSMu, List.mem_singleton] at ht
  subst ht
  simp [IsClosedTerm, NoFreeVars]

end

end Papers.arxiv_2407_10891
