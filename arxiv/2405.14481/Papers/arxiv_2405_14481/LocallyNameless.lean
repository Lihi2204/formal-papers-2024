module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Pezlar, "A logic of judgmental
   existence and its relation to proof irrelevance", arXiv:2405.14481 (v1),
   https://arxiv.org/abs/2405.14481v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14481.Reduction

import Mathlib.Tactic.Tauto

/-!
# Locally-Nameless Representation and Syntactic $\alpha$-Equivalence

Formalization of the locally-nameless representation (`LNExpr`), erasure from named proof
expressions (`Expr.toLN`), and syntactic $\alpha$-equivalence (`Expr.AlphaEquiv`) supporting the
substitution and normalization proofs in Ivo Pezlar, *A logic of judgmental existence and its
relation to proof irrelevance* (`arXiv:2405.14481v1`), verified under standard Lean axioms.

## Main declarations

- `LNExpr`, `LNExpr.closeFVar`, `LNExpr.openBVar`, `LNExpr.substFVar`, `LNExpr.psubstFVar`,
  `LNExpr.fvars`, `LNExpr.LCAt`: locally-nameless proof expressions, variable closing/opening,
  free-variable substitution, and local-closure predicates.
- `Expr.toLN`, `Expr.AlphaEquiv`: canonical erasure from named `Expr` to `LNExpr` and syntactic
  $\alpha$-equivalence with reflexivity, symmetry, transitivity, congruence laws, and invariance of
  `size`, `IsTerm`, `IsSubstitutable`, `IsNeutral`, and `IsCanonical`.
- `Expr.AlphaEquiv.toLN_eq_box_iff`, `Expr.AlphaEquiv.toLN_eq_boxJ_iff`: canonical box inversion
  lemmas modulo $\alpha$-equivalence.

## Source correspondence

- `main.tex`, Section 3.1 and Section 3.2.1 (lines 911–921,
  1126–1140): `LNExpr`, `Expr.toLN`, `Expr.AlphaEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

/-! ### Locally-Nameless Expressions and Variable Operations -/

/-- Locally-nameless representation of proof expressions characterizing $\alpha$-equivalence
canonically via syntactic equality. -/
inductive LNExpr : Type
  /-- Bound de Bruijn index `i`. -/
  | bvar (i : Nat) : LNExpr
  /-- Free variable `x`. -/
  | fvar (x : Nat) : LNExpr
  /-- Abstraction ($\lambda$ when `irr = false`, $\lambda_{\mathrm{j}}$ when `irr = true`). -/
  | lam (irr : Bool) (body : LNExpr) : LNExpr
  /-- Application ($\mathsf{ap}$ when `irr = false`, $\mathsf{ap}_{\mathrm{j}}$ when
  `irr = true`). -/
  | ap (irr : Bool) (e₁ e₂ : LNExpr) : LNExpr
  /-- Modality witness ($\langle \cdot \rangle$ when `irr = false`,
  $\langle \cdot \rangle_{\mathrm{j}}$ when `irr = true`). -/
  | box (irr : Bool) (e : LNExpr) : LNExpr
  /-- Modality elimination ($\mathsf{let}$ when `irr = false`, $\mathsf{let}_{\mathrm{j}}$ when
  `irr = true`). -/
  | letBox (irr : Bool) (e₁ body : LNExpr) : LNExpr
  deriving DecidableEq

namespace LNExpr

/-- Default locally-nameless expression `.fvar 0`. -/
instance instInhabited : Inhabited LNExpr := ⟨.fvar 0⟩

/-- Close free variable `x` into de Bruijn index `k` inside a locally-nameless expression. -/
def closeFVar (k x : Nat) : LNExpr → LNExpr
  | .bvar i => .bvar i
  | .fvar y => if y = x then .bvar k else .fvar y
  | .lam irr b => .lam irr (b.closeFVar (k + 1) x)
  | .ap irr a b => .ap irr (a.closeFVar k x) (b.closeFVar k x)
  | .box irr e => .box irr (e.closeFVar k x)
  | .letBox irr a b => .letBox irr (a.closeFVar k x) (b.closeFVar (k + 1) x)

/-- Single capture-free substitution of `U` for free variable `x` in a locally-nameless
expression. -/
def substFVar (M U : LNExpr) (x : Nat) : LNExpr :=
  match M with
  | .bvar i => .bvar i
  | .fvar y => if y = x then U else .fvar y
  | .lam irr b => .lam irr (b.substFVar U x)
  | .ap irr a b => .ap irr (a.substFVar U x) (b.substFVar U x)
  | .box irr e => .box irr (e.substFVar U x)
  | .letBox irr a b => .letBox irr (a.substFVar U x) (b.substFVar U x)

/-- Parallel substitution of free variables by `ρ : Nat → LNExpr` in a locally-nameless
expression. -/
def psubstFVar (ρ : Nat → LNExpr) : LNExpr → LNExpr
  | .bvar i => .bvar i
  | .fvar x => ρ x
  | .lam irr b => .lam irr (b.psubstFVar ρ)
  | .ap irr a b => .ap irr (a.psubstFVar ρ) (b.psubstFVar ρ)
  | .box irr e => .box irr (e.psubstFVar ρ)
  | .letBox irr a b => .letBox irr (a.psubstFVar ρ) (b.psubstFVar ρ)

/-- Syntactic node count of a locally-nameless expression. -/
def size : LNExpr → Nat
  | .bvar _ | .fvar _ => 1
  | .lam _ b | .box _ b => b.size + 1
  | .ap _ a b | .letBox _ a b => a.size + b.size + 1

/-- Boolean recognizer for locally-nameless proof terms. -/
def isTermBool : LNExpr → Bool
  | .bvar _ | .fvar _ | .box false _ => true
  | .lam false b => b.isTermBool
  | .ap false a b => a.isTermBool && b.isTermBool
  | _ => false

/-- Substitutability predicate on locally-nameless expressions. -/
def IsSubstitutable : LNExpr → Prop
  | .bvar _ | .fvar _ | .box _ _ => True
  | .lam false b => b.isTermBool = true
  | .ap false a b => a.isTermBool = true ∧ b.isTermBool = true
  | .letBox _ _ b => b.IsSubstitutable
  | .lam true _ | .ap true _ _ => False

/-- Neutrality predicate on locally-nameless expressions. -/
def IsNeutral : LNExpr → Prop
  | .bvar _ | .fvar _ | .ap _ _ _ | .letBox _ _ _ => True
  | .lam _ _ | .box _ _ => False

/-- Local-closure predicate at binder depth `k`: every `.bvar i` satisfies `i < k`. -/
def LCAt : Nat → LNExpr → Prop
  | k, .bvar i => i < k
  | _, .fvar _ => True
  | k, .lam _ b => b.LCAt (k + 1)
  | k, .box _ e => e.LCAt k
  | k, .ap _ a b => a.LCAt k ∧ b.LCAt k
  | k, .letBox _ a b => a.LCAt k ∧ b.LCAt (k + 1)

/-- List of free variable indices occurring in a locally-nameless expression. -/
def fvars : LNExpr → List Nat
  | .bvar _ => []
  | .fvar x => [x]
  | .lam _ b | .box _ b => b.fvars
  | .ap _ a b | .letBox _ a b => a.fvars ++ b.fvars

/-- Open bound de Bruijn index `k` with `U` inside a locally-nameless expression. -/
def openBVar (M U : LNExpr) (k : Nat) : LNExpr :=
  match M with
  | .bvar i => if i = k then U else .bvar i
  | .fvar y => .fvar y
  | .lam irr b => .lam irr (b.openBVar U (k + 1))
  | .ap irr a b => .ap irr (a.openBVar U k) (b.openBVar U k)
  | .box irr e => .box irr (e.openBVar U k)
  | .letBox irr a b => .letBox irr (a.openBVar U k) (b.openBVar U (k + 1))

/-- `closeFVar` leaves bound indices unchanged. -/
@[simp] theorem closeFVar_bvar (k x i : Nat) : (bvar i).closeFVar k x = bvar i := by rfl
/-- `closeFVar` turns free variable `x` into `bvar k`. -/
@[simp] theorem closeFVar_fvar (k x y : Nat) :
    (fvar y).closeFVar k x = if y = x then bvar k else fvar y := by rfl
/-- `closeFVar` increments depth under `.lam`. -/
@[simp] theorem closeFVar_lam (k x : Nat) (irr : Bool) (b : LNExpr) :
    (lam irr b).closeFVar k x = lam irr (b.closeFVar (k + 1) x) := by rfl
/-- `closeFVar` distributes over `.ap`. -/
@[simp] theorem closeFVar_ap (k x : Nat) (irr : Bool) (a b : LNExpr) :
    (ap irr a b).closeFVar k x = ap irr (a.closeFVar k x) (b.closeFVar k x) := by rfl
/-- `closeFVar` commutes with `.box`. -/
@[simp] theorem closeFVar_box (k x : Nat) (irr : Bool) (e : LNExpr) :
    (box irr e).closeFVar k x = box irr (e.closeFVar k x) := by rfl
/-- `closeFVar` increments depth in the body of `.letBox`. -/
@[simp] theorem closeFVar_letBox (k x : Nat) (irr : Bool) (a b : LNExpr) :
    (letBox irr a b).closeFVar k x = letBox irr (a.closeFVar k x) (b.closeFVar (k + 1) x) := by rfl

/-- `substFVar` leaves bound indices unchanged. -/
@[simp] theorem substFVar_bvar (U : LNExpr) (x i : Nat) : (bvar i).substFVar U x = bvar i := by rfl
/-- `substFVar` replaces free variable `x` by `U`. -/
@[simp] theorem substFVar_fvar (U : LNExpr) (x y : Nat) :
    (fvar y).substFVar U x = if y = x then U else fvar y := by rfl
/-- `substFVar` commutes with `.lam`. -/
@[simp] theorem substFVar_lam (irr : Bool) (b U : LNExpr) (x : Nat) :
    (lam irr b).substFVar U x = lam irr (b.substFVar U x) := by rfl
/-- `substFVar` distributes over `.ap`. -/
@[simp] theorem substFVar_ap (irr : Bool) (a b U : LNExpr) (x : Nat) :
    (ap irr a b).substFVar U x = ap irr (a.substFVar U x) (b.substFVar U x) := by rfl
/-- `substFVar` commutes with `.box`. -/
@[simp] theorem substFVar_box (irr : Bool) (e U : LNExpr) (x : Nat) :
    (box irr e).substFVar U x = box irr (e.substFVar U x) := by rfl
/-- `substFVar` distributes over `.letBox`. -/
@[simp] theorem substFVar_letBox (irr : Bool) (a b U : LNExpr) (x : Nat) :
    (letBox irr a b).substFVar U x = letBox irr (a.substFVar U x) (b.substFVar U x) := by rfl

/-- `psubstFVar` leaves bound indices unchanged. -/
@[simp] theorem psubstFVar_bvar (ρ : Nat → LNExpr) (i : Nat) :
    (bvar i).psubstFVar ρ = bvar i := by rfl
/-- `psubstFVar` applies `ρ` to free variables. -/
@[simp] theorem psubstFVar_fvar (ρ : Nat → LNExpr) (x : Nat) :
    (fvar x).psubstFVar ρ = ρ x := by rfl
/-- `psubstFVar` commutes with `.lam`. -/
@[simp] theorem psubstFVar_lam (ρ : Nat → LNExpr) (irr : Bool) (b : LNExpr) :
    (lam irr b).psubstFVar ρ = lam irr (b.psubstFVar ρ) := by rfl
/-- `psubstFVar` distributes over `.ap`. -/
@[simp] theorem psubstFVar_ap (ρ : Nat → LNExpr) (irr : Bool) (a b : LNExpr) :
    (ap irr a b).psubstFVar ρ = ap irr (a.psubstFVar ρ) (b.psubstFVar ρ) := by rfl
/-- `psubstFVar` commutes with `.box`. -/
@[simp] theorem psubstFVar_box (ρ : Nat → LNExpr) (irr : Bool) (e : LNExpr) :
    (box irr e).psubstFVar ρ = box irr (e.psubstFVar ρ) := by rfl
/-- `psubstFVar` distributes over `.letBox`. -/
@[simp] theorem psubstFVar_letBox (ρ : Nat → LNExpr) (irr : Bool) (a b : LNExpr) :
    (letBox irr a b).psubstFVar ρ = letBox irr (a.psubstFVar ρ) (b.psubstFVar ρ) := by rfl

/-- `fvars` of `.bvar` is empty. -/
@[simp] theorem fvars_bvar (i : Nat) : (bvar i).fvars = [] := by rfl
/-- `fvars` of `.fvar x` is `[x]`. -/
@[simp] theorem fvars_fvar (x : Nat) : (fvar x).fvars = [x] := by rfl
/-- `fvars` of `.lam` equals `fvars` of its body. -/
@[simp] theorem fvars_lam (irr : Bool) (b : LNExpr) : (lam irr b).fvars = b.fvars := by rfl
/-- `fvars` of `.ap` appends the free variables of its arguments. -/
@[simp] theorem fvars_ap (irr : Bool) (a b : LNExpr) :
    (ap irr a b).fvars = a.fvars ++ b.fvars := by rfl
/-- `fvars` of `.box` equals `fvars` of its body. -/
@[simp] theorem fvars_box (irr : Bool) (e : LNExpr) : (box irr e).fvars = e.fvars := by rfl
/-- `fvars` of `.letBox` appends the free variables of its arguments. -/
@[simp] theorem fvars_letBox (irr : Bool) (a b : LNExpr) :
    (letBox irr a b).fvars = a.fvars ++ b.fvars := by rfl

/-- `openBVar` opens matching bound index `k` to `U`. -/
@[simp] theorem openBVar_bvar (U : LNExpr) (k i : Nat) :
    (bvar i).openBVar U k = if i = k then U else bvar i := by rfl
/-- `openBVar` leaves free variables unchanged. -/
@[simp] theorem openBVar_fvar (U : LNExpr) (k y : Nat) :
    (fvar y).openBVar U k = fvar y := by rfl
/-- `openBVar` increments depth under `.lam`. -/
@[simp] theorem openBVar_lam (irr : Bool) (b U : LNExpr) (k : Nat) :
    (lam irr b).openBVar U k = lam irr (b.openBVar U (k + 1)) := by rfl
/-- `openBVar` distributes over `.ap`. -/
@[simp] theorem openBVar_ap (irr : Bool) (a b U : LNExpr) (k : Nat) :
    (ap irr a b).openBVar U k = ap irr (a.openBVar U k) (b.openBVar U k) := by rfl
/-- `openBVar` commutes with `.box`. -/
@[simp] theorem openBVar_box (irr : Bool) (e U : LNExpr) (k : Nat) :
    (box irr e).openBVar U k = box irr (e.openBVar U k) := by rfl
/-- `openBVar` increments depth in the body of `.letBox`. -/
@[simp] theorem openBVar_letBox (irr : Bool) (a b U : LNExpr) (k : Nat) :
    (letBox irr a b).openBVar U k = letBox irr (a.openBVar U k) (b.openBVar U (k + 1)) := by rfl

/-- Closing a free variable preserves `LNExpr.size`. -/
theorem size_closeFVar (k x : Nat) (M : LNExpr) : (M.closeFVar k x).size = M.size := by
  induction M generalizing k with
  | fvar y => by_cases h : y = x <;> simp [size, h]
  | lam _ _ ih | box _ _ ih => simp [size, ih]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => simp [size, ih₁, ih₂]
  | _ => rfl

/-- Closing a free variable preserves `LNExpr.isTermBool`. -/
theorem isTermBool_closeFVar (k x : Nat) (M : LNExpr) :
    (M.closeFVar k x).isTermBool = M.isTermBool := by
  induction M generalizing k with
  | fvar y => by_cases h : y = x <;> simp [isTermBool, h]
  | lam irr _ ih => cases irr <;> simp [isTermBool, ih]
  | ap irr _ _ ih₁ ih₂ => cases irr <;> simp [isTermBool, ih₁, ih₂]
  | box irr _ => cases irr <;> rfl
  | _ => rfl

/-- Closing a free variable preserves `LNExpr.IsSubstitutable`. -/
theorem isSubstitutable_closeFVar (k x : Nat) (M : LNExpr) :
    (M.closeFVar k x).IsSubstitutable ↔ M.IsSubstitutable := by
  induction M generalizing k with
  | fvar y => by_cases h : y = x <;> simp [IsSubstitutable, h]
  | lam irr _ => cases irr <;> simp [IsSubstitutable, isTermBool_closeFVar]
  | ap irr _ _ => cases irr <;> simp [IsSubstitutable, isTermBool_closeFVar]
  | letBox _ _ _ _ ih => exact ih (k + 1)
  | _ => simp [IsSubstitutable]

/-- Free-variable characterization of `LNExpr.closeFVar`. -/
theorem mem_fvars_closeFVar {M : LNExpr} {k y x : Nat} :
    x ∈ (M.closeFVar k y).fvars ↔ x ∈ M.fvars ∧ x ≠ y := by
  induction M generalizing k with
  | bvar _ => simp
  | fvar z =>
      by_cases hy : z = y
      · subst hy; simp
      · simp only [closeFVar_fvar, fvars_fvar, List.mem_singleton, hy, ↓reduceIte]
        exact ⟨fun h ↦ ⟨h, h ▸ hy⟩, fun h ↦ h.1⟩
  | lam _ _ ih | box _ _ ih => exact ih
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [closeFVar_ap, closeFVar_letBox, fvars_ap, fvars_letBox,
        List.mem_append, ih₁, ih₂]; tauto

/-- Closing a free variable raises the local-closure bound by one. -/
theorem lcAt_closeFVar {M : LNExpr} {k : Nat} (h : M.LCAt k) (x : Nat) :
    (M.closeFVar k x).LCAt (k + 1) := by
  induction M generalizing k with
  | bvar i => exact Nat.lt_succ_of_lt h
  | fvar y => by_cases hy : y = x <;> simp [LCAt, hy]
  | lam _ _ ih | box _ _ ih => exact ih h
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Monotonicity of `LNExpr.LCAt` in the depth index. -/
theorem lcAt_mono {M : LNExpr} {k m : Nat} (h : M.LCAt k) (hkm : k ≤ m) : M.LCAt m := by
  induction M generalizing k m with
  | bvar i => exact Nat.lt_of_lt_of_le h hkm
  | fvar _ => trivial
  | lam _ _ ih | box _ _ ih => exact ih h (by omega)
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hkm, ih₂ h.2 (by omega)⟩

/-- Opening a bound index `k` strictly above `LCAt k` has no effect. -/
theorem openBVar_of_lcAt {M U : LNExpr} {k : Nat} (h : M.LCAt k) :
    M.openBVar U k = M := by
  induction M generalizing k with
  | bvar i => simp [Nat.ne_of_lt h]
  | fvar _ => rfl
  | lam _ _ ih | box _ _ ih => simp [ih h]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]

/-- Closing a variable absent from `M.fvars` leaves `M` unchanged. -/
theorem closeFVar_of_not_mem {M : LNExpr} {x : Nat} (hx : x ∉ M.fvars) (k : Nat) :
    M.closeFVar k x = M := by
  induction M generalizing k with
  | bvar _ => rfl
  | fvar y => simp only [fvars_fvar, List.mem_singleton] at hx; simp [Ne.symm hx]
  | lam _ _ ih | box _ _ ih => simp [ih hx]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [fvars_ap, fvars_letBox, List.mem_append, not_or] at hx
      simp [ih₁ hx.1, ih₂ hx.2]

/-- Substituting for a variable absent from `M.fvars` leaves `M` unchanged. -/
theorem substFVar_of_not_mem {M U : LNExpr} {x : Nat} (hx : x ∉ M.fvars) :
    M.substFVar U x = M := by
  induction M with
  | bvar _ => rfl
  | fvar y => simp only [fvars_fvar, List.mem_singleton] at hx; simp [Ne.symm hx]
  | lam _ _ ih | box _ _ ih => simp [ih hx]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [fvars_ap, fvars_letBox, List.mem_append, not_or] at hx
      simp [ih₁ hx.1, ih₂ hx.2]

/-- Opening after closing a locally closed term equals free-variable substitution. -/
theorem openBVar_closeFVar {M U : LNExpr} {k x : Nat} (hM : M.LCAt k) :
    (M.closeFVar k x).openBVar U k = M.substFVar U x := by
  induction M generalizing k with
  | bvar i => simp [Nat.ne_of_lt hM]
  | fvar y => by_cases h : y = x <;> simp [h]
  | lam _ _ ih | box _ _ ih => simp [ih hM]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => simp [ih₁ hM.1, ih₂ hM.2]

/-- Renaming a free variable `y` to a fresh variable `z` and closing `z` equals closing `y`. -/
theorem closeFVar_substFVar_self {M : LNExpr} {y z : Nat} (hz : z ∉ M.fvars) (k : Nat) :
    (M.substFVar (.fvar z) y).closeFVar k z = M.closeFVar k y := by
  induction M generalizing k with
  | bvar _ => rfl
  | fvar w =>
      simp only [fvars_fvar, List.mem_singleton] at hz
      by_cases h : w = y <;> simp [h, Ne.symm hz]
  | lam _ _ ih | box _ _ ih => simp [ih hz]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [fvars_ap, fvars_letBox, List.mem_append, not_or] at hz
      simp [ih₁ hz.1, ih₂ hz.2]

/-- Free-variable substitution commutes with closing a variable `y ≠ x` fresh for `U`. -/
theorem substFVar_closeFVar {M U : LNExpr} {k x y : Nat} (hyx : y ≠ x) (hyU : y ∉ U.fvars) :
    (M.substFVar U x).closeFVar k y = (M.closeFVar k y).substFVar U x := by
  induction M generalizing k with
  | bvar _ => rfl
  | fvar w =>
      by_cases hwx : w = x
      · subst hwx; simp [hyx.symm, closeFVar_of_not_mem hyU]
      · by_cases hwy : w = y
        · subst hwy; simp [hyx]
        · simp [hwx, hwy]
  | lam _ _ ih | box _ _ ih => simp [ih]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Non-capture commutation lemma for `LNExpr.substFVar` when `z ∉ M.fvars`. -/
theorem substFVar_comm {M S T : LNExpr} {x z : Nat} (hzM : z ∉ M.fvars) :
    (M.substFVar S x).substFVar T z = M.substFVar (S.substFVar T z) x := by
  induction M with
  | bvar _ => rfl
  | fvar w =>
      simp only [fvars_fvar, List.mem_singleton] at hzM
      by_cases hwx : w = x <;> simp [hwx, Ne.symm hzM]
  | lam _ _ ih | box _ _ ih => simp [ih hzM]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [fvars_ap, fvars_letBox, List.mem_append, not_or] at hzM
      simp [ih₁ hzM.1, ih₂ hzM.2]

/-- Free variables occurring after `LNExpr.substFVar`. -/
theorem mem_fvars_substFVar {M U : LNExpr} {x v : Nat}
    (hv : v ∈ (M.substFVar U x).fvars) : (v ∈ M.fvars ∧ v ≠ x) ∨ v ∈ U.fvars := by
  induction M with
  | bvar _ => simp at hv
  | fvar y =>
      by_cases h : y = x
      · subst h; simp only [substFVar_fvar, ↓reduceIte] at hv; exact Or.inr hv
      · simp only [substFVar_fvar, h, ↓reduceIte, fvars_fvar, List.mem_singleton] at hv
        subst hv; exact Or.inl ⟨by simp, h⟩
  | lam _ _ ih | box _ _ ih => exact ih hv
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [substFVar_ap, substFVar_letBox, fvars_ap, fvars_letBox, List.mem_append] at hv ⊢
      rcases hv with h₁ | h₂
      · exact (ih₁ h₁).imp_left fun h ↦ ⟨Or.inl h.1, h.2⟩
      · exact (ih₂ h₂).imp_left fun h ↦ ⟨Or.inr h.1, h.2⟩

/-- Closing a renamed binder after parallel substitution agrees with closing before parallel
substitution under freshness. -/
theorem psubstFVar_closeFVar {M : LNExpr} {ρ : Nat → LNExpr} {y u k : Nat}
    (hfresh : ∀ x ∈ M.fvars, x ≠ y → u ∉ (ρ x).fvars) :
    (M.psubstFVar (fun x ↦ if x = y then .fvar u else ρ x)).closeFVar k u =
      (M.closeFVar k y).psubstFVar ρ := by
  induction M generalizing k with
  | bvar _ => rfl
  | fvar x =>
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, closeFVar_of_not_mem (hfresh x (by simp) hxy)]
  | lam _ _ ih | box _ _ ih => simp [ih hfresh]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp [ih₁ fun x hx ↦ hfresh x (List.mem_append_left _ hx),
        ih₂ fun x hx ↦ hfresh x (List.mem_append_right _ hx)]

/-- Parallel substitution after renaming free variable `y` to a fresh `z`. -/
theorem psubstFVar_substFVar_fvar {M : LNExpr} {ρ : Nat → LNExpr} {y z : Nat}
    (hz : z ∉ M.fvars) (hρz : ρ z = .fvar z) :
    (M.substFVar (.fvar z) y).psubstFVar (fun x ↦ if x = y then .fvar y else ρ x) =
      M.psubstFVar (fun x ↦ if x = y then .fvar z else ρ x) := by
  induction M with
  | bvar _ => rfl
  | fvar x =>
      simp only [fvars_fvar, List.mem_singleton] at hz
      by_cases hxy : x = y
      · subst hxy; simp [hz, hρz]
      · simp [hxy]
  | lam _ _ ih | box _ _ ih => simp [ih hz]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
      simp only [fvars_ap, fvars_letBox, List.mem_append, not_or] at hz
      simp [ih₁ hz.1, ih₂ hz.2]

/-- Opening a closed and parallel-substituted locally-nameless term. -/
theorem openBVar_psubstFVar_closeFVar {M U : LNExpr} {ρ : Nat → LNExpr} {y k : Nat}
    (hM : M.LCAt k) (hρ : ∀ x, (ρ x).LCAt 0) :
    ((M.closeFVar k y).psubstFVar ρ).openBVar U k =
      M.psubstFVar (fun x ↦ if x = y then U else ρ x) := by
  induction M generalizing k with
  | bvar i => simp [Nat.ne_of_lt hM]
  | fvar x =>
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, openBVar_of_lcAt (lcAt_mono (hρ x) (Nat.zero_le k))]
  | lam _ _ ih | box _ _ ih => simp [ih hM]
  | ap _ _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ => simp [ih₁ hM.1, ih₂ hM.2]

end LNExpr

/-! ### Erasure to `LNExpr` and Syntactic $\alpha$-Equivalence -/

/-- Erasure of a named expression `e : Expr` into canonical locally-nameless form `LNExpr`. -/
def Expr.toLN : Expr → LNExpr
  | .var x => .fvar x
  | .lam x t => .lam false (t.toLN.closeFVar 0 x)
  | .ap e₁ e₂ => .ap false e₁.toLN e₂.toLN
  | .box e => .box false e.toLN
  | .letBox x t e => .letBox false t.toLN (e.toLN.closeFVar 0 x)
  | .lamJ x e => .lam true (e.toLN.closeFVar 0 x)
  | .apJ e₁ e₂ => .ap true e₁.toLN e₂.toLN
  | .boxJ e => .box true e.toLN
  | .letBoxJ x e₁ e₂ => .letBox true e₁.toLN (e₂.toLN.closeFVar 0 x)

namespace Expr

/-- Definitional unfolding of `Expr.toLN`. -/
theorem toLN_def (e : Expr) :
    e.toLN = match e with
      | .var x => .fvar x
      | .lam x t => .lam false (t.toLN.closeFVar 0 x)
      | .ap e₁ e₂ => .ap false e₁.toLN e₂.toLN
      | .box e => .box false e.toLN
      | .letBox x t e => .letBox false t.toLN (e.toLN.closeFVar 0 x)
      | .lamJ x e => .lam true (e.toLN.closeFVar 0 x)
      | .apJ e₁ e₂ => .ap true e₁.toLN e₂.toLN
      | .boxJ e => .box true e.toLN
      | .letBoxJ x e₁ e₂ => .letBox true e₁.toLN (e₂.toLN.closeFVar 0 x) := by
  cases e <;> rfl

/-- `toLN` on `.var x`. -/
@[simp] theorem toLN_var (x : Nat) : (var x).toLN = .fvar x := by rfl
/-- `toLN` on `.lam x t`. -/
@[simp] theorem toLN_lam (x : Nat) (t : Expr) :
    (lam x t).toLN = .lam false (t.toLN.closeFVar 0 x) := by rfl
/-- `toLN` on `.ap e₁ e₂`. -/
@[simp] theorem toLN_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).toLN = .ap false e₁.toLN e₂.toLN := by rfl
/-- `toLN` on `.box e`. -/
@[simp] theorem toLN_box (e : Expr) : (box e).toLN = .box false e.toLN := by rfl
/-- `toLN` on `.letBox x t e`. -/
@[simp] theorem toLN_letBox (x : Nat) (t e : Expr) :
    (letBox x t e).toLN = .letBox false t.toLN (e.toLN.closeFVar 0 x) := by rfl
/-- `toLN` on `.lamJ x e`. -/
@[simp] theorem toLN_lamJ (x : Nat) (e : Expr) :
    (lamJ x e).toLN = .lam true (e.toLN.closeFVar 0 x) := by rfl
/-- `toLN` on `.apJ e₁ e₂`. -/
@[simp] theorem toLN_apJ (e₁ e₂ : Expr) :
    (apJ e₁ e₂).toLN = .ap true e₁.toLN e₂.toLN := by rfl
/-- `toLN` on `.boxJ e`. -/
@[simp] theorem toLN_boxJ (e : Expr) : (boxJ e).toLN = .box true e.toLN := by rfl
/-- `toLN` on `.letBoxJ x e₁ e₂`. -/
@[simp] theorem toLN_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).toLN = .letBox true e₁.toLN (e₂.toLN.closeFVar 0 x) := by rfl

/-- Syntactic $\alpha$-equivalence on named proof expressions, defined as equality of their
canonical locally-nameless erasures. -/
def AlphaEquiv (e₁ e₂ : Expr) : Prop := e₁.toLN = e₂.toLN

/-- Definitional unfolding of `Expr.AlphaEquiv`. -/
theorem alphaEquiv_def (e₁ e₂ : Expr) : e₁.AlphaEquiv e₂ = (e₁.toLN = e₂.toLN) := by rfl

/-- Equivalence characterization of `Expr.AlphaEquiv`. -/
@[simp] theorem alphaEquiv_iff {e₁ e₂ : Expr} : e₁.AlphaEquiv e₂ ↔ e₁.toLN = e₂.toLN := by rfl

namespace AlphaEquiv

/-- Reflexivity of `Expr.AlphaEquiv`. -/
theorem refl (e : Expr) : e.AlphaEquiv e := by rw [alphaEquiv_iff]
/-- Symmetry of `Expr.AlphaEquiv`. -/
theorem symm {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) : e₂.AlphaEquiv e₁ := by
  rw [alphaEquiv_iff] at h ⊢; exact h.symm
/-- Transitivity of `Expr.AlphaEquiv`. -/
theorem trans {e₁ e₂ e₃ : Expr} (h₁ : e₁.AlphaEquiv e₂) (h₂ : e₂.AlphaEquiv e₃) :
    e₁.AlphaEquiv e₃ := by
  rw [alphaEquiv_iff] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- `AlphaEquiv` is congruent under `.ap`. -/
theorem ap {a₁ a₂ b₁ b₂ : Expr} (ha : a₁.AlphaEquiv a₂) (hb : b₁.AlphaEquiv b₂) :
    (Expr.ap a₁ b₁).AlphaEquiv (.ap a₂ b₂) := by
  rw [alphaEquiv_iff] at ha hb ⊢; simp [ha, hb]
/-- `AlphaEquiv` is congruent under `.apJ`. -/
theorem apJ {a₁ a₂ b₁ b₂ : Expr} (ha : a₁.AlphaEquiv a₂) (hb : b₁.AlphaEquiv b₂) :
    (Expr.apJ a₁ b₁).AlphaEquiv (.apJ a₂ b₂) := by
  rw [alphaEquiv_iff] at ha hb ⊢; simp [ha, hb]
/-- `AlphaEquiv` is congruent under `.box`. -/
theorem box {a₁ a₂ : Expr} (ha : a₁.AlphaEquiv a₂) : (Expr.box a₁).AlphaEquiv (.box a₂) := by
  rw [alphaEquiv_iff] at ha ⊢; simp [ha]
/-- `AlphaEquiv` is congruent under `.boxJ`. -/
theorem boxJ {a₁ a₂ : Expr} (ha : a₁.AlphaEquiv a₂) :
    (Expr.boxJ a₁).AlphaEquiv (.boxJ a₂) := by
  rw [alphaEquiv_iff] at ha ⊢; simp [ha]

end AlphaEquiv

/-- Erasure `Expr.toLN` preserves syntactic size. -/
theorem size_toLN (e : Expr) : e.toLN.size = e.size := by
  induction e <;> simp [LNExpr.size, LNExpr.size_closeFVar, *]

/-- Every erased expression `e.toLN` is locally closed at depth `0`. -/
theorem lcAt_toLN (e : Expr) : e.toLN.LCAt 0 := by
  induction e with
  | var _ => trivial
  | lam x _ ih | lamJ x _ ih => exact LNExpr.lcAt_closeFVar ih x
  | box _ ih | boxJ _ ih => exact ih
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | letBox x _ _ ih₁ ih₂ | letBoxJ x _ _ ih₁ ih₂ => exact ⟨ih₁, LNExpr.lcAt_closeFVar ih₂ x⟩

/-- Free variables of `e.toLN` coincide with `e.freeVars`. -/
theorem mem_fvars_toLN {e : Expr} {x : Nat} : x ∈ e.toLN.fvars ↔ x ∈ e.freeVars := by
  induction e with
  | var _ => simp
  | lam y _ ih | lamJ y _ ih =>
      simp [LNExpr.mem_fvars_closeFVar, ih, bne_iff_ne]
  | box _ ih | boxJ _ ih => simpa using ih
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | letBox y _ _ ih₁ ih₂ | letBoxJ y _ _ ih₁ ih₂ =>
      simp [LNExpr.mem_fvars_closeFVar, ih₁, ih₂, bne_iff_ne]

private theorem isTermBool_toLN (e : Expr) : e.toLN.isTermBool = e.isTermBool := by
  induction e <;> simp [LNExpr.isTermBool, LNExpr.isTermBool_closeFVar, *]

private theorem isSubstitutable_toLN (e : Expr) : e.toLN.IsSubstitutable ↔ e.IsSubstitutable := by
  induction e with
  | lam _ _ _ => simp [LNExpr.IsSubstitutable, LNExpr.isTermBool_closeFVar, isTermBool_toLN]
  | ap _ _ _ _ => simp [LNExpr.IsSubstitutable, isTermBool_toLN]
  | letBox _ _ _ _ ih₂ | letBoxJ _ _ _ _ ih₂ =>
      simp [LNExpr.IsSubstitutable, LNExpr.isSubstitutable_closeFVar, ih₂]
  | _ => simp [LNExpr.IsSubstitutable]

private theorem isNeutral_toLN (e : Expr) : e.toLN.IsNeutral ↔ e.IsNeutral := by
  cases e <;> simp [LNExpr.IsNeutral]

/-- $\alpha$-equivalent expressions have equal syntactic size. -/
theorem AlphaEquiv.size_eq {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) : e₁.size = e₂.size := by
  rw [alphaEquiv_iff] at h; rw [← size_toLN e₁, ← size_toLN e₂, h]

/-- `Expr.IsTerm` is invariant under $\alpha$-equivalence. -/
theorem AlphaEquiv.isTerm_iff {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) :
    e₁.IsTerm ↔ e₂.IsTerm := by
  rw [alphaEquiv_iff] at h
  rw [← isTermBool_eq_true_iff, ← isTermBool_eq_true_iff, ← isTermBool_toLN, ← isTermBool_toLN, h]

/-- `Expr.IsSubstitutable` is invariant under $\alpha$-equivalence. -/
theorem AlphaEquiv.isSubstitutable_iff {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) :
    e₁.IsSubstitutable ↔ e₂.IsSubstitutable := by
  rw [alphaEquiv_iff] at h; rw [← isSubstitutable_toLN, ← isSubstitutable_toLN, h]

/-- `Expr.IsNeutral` is invariant under $\alpha$-equivalence. -/
theorem AlphaEquiv.isNeutral_iff {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) :
    e₁.IsNeutral ↔ e₂.IsNeutral := by
  rw [alphaEquiv_iff] at h; rw [← isNeutral_toLN, ← isNeutral_toLN, h]

/-- `Expr.IsCanonical` is invariant under $\alpha$-equivalence. -/
theorem AlphaEquiv.isCanonical_iff {e₁ e₂ : Expr} (h : e₁.AlphaEquiv e₂) :
    e₁.IsCanonical ↔ e₂.IsCanonical := by
  simp only [isCanonical_iff_not_isNeutral, h.isNeutral_iff]

/-- Box inversion modulo $\alpha$-equivalence: `d.AlphaEquiv (.box e₀)` iff `d = .box d₀` for
some `d₀` with `d₀.AlphaEquiv e₀`. -/
theorem AlphaEquiv.toLN_eq_box_iff {d e₀ : Expr} :
    d.AlphaEquiv (.box e₀) ↔ ∃ d₀, d = .box d₀ ∧ d₀.AlphaEquiv e₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases d with
    | box d₀ =>
        rw [alphaEquiv_iff, toLN_box, toLN_box, LNExpr.box.injEq] at h
        exact ⟨d₀, rfl, h.2⟩
    | var _ | lam _ _ | ap _ _ | letBox _ _ _ | lamJ _ _ | apJ _ _ | boxJ _
    | letBoxJ _ _ _ => simp at h
  · rintro ⟨d₀, rfl, h₀⟩; exact AlphaEquiv.box h₀

/-- Proof-irrelevant box inversion modulo $\alpha$-equivalence: `d.AlphaEquiv (.boxJ e₀)` iff
`d = .boxJ d₀` for some `d₀` with `d₀.AlphaEquiv e₀`. -/
theorem AlphaEquiv.toLN_eq_boxJ_iff {d e₀ : Expr} :
    d.AlphaEquiv (.boxJ e₀) ↔ ∃ d₀, d = .boxJ d₀ ∧ d₀.AlphaEquiv e₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases d with
    | boxJ d₀ =>
        rw [alphaEquiv_iff, toLN_boxJ, toLN_boxJ, LNExpr.box.injEq] at h
        exact ⟨d₀, rfl, h.2⟩
    | var _ | lam _ _ | ap _ _ | box _ | letBox _ _ _ | lamJ _ _ | apJ _ _
    | letBoxJ _ _ _ => simp at h
  · rintro ⟨d₀, rfl, h₀⟩; exact AlphaEquiv.boxJ h₀

end Expr

end Papers.arxiv_2405_14481
