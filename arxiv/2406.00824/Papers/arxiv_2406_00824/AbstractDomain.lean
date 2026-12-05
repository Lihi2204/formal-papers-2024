module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Szekeres, Kristóf Marussy, István
   Majzik, "A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial
   Evaluation", arXiv:2406.00824, https://arxiv.org/abs/2406.00824. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00824.SymbolicMDP
public import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.GaloisConnection.Basic

/-!
# Abstract Domains for Lazy Abstraction

This module formalizes Galois-connection-based abstract domains (`main.tex:165-184`),
the abstract post operator `eval(a, ŝ)`, three-valued abstract Boolean evaluation
`eval(b, ŝ)`, the `block` specification, Boolean representability, and the two concrete
abstract domains from Table 1 (`main.tex:185-205`): the explicit value domain (`EXPL`)
and the predicate domain (`PRED`).

## Main definitions

* `Papers.arxiv_2406_00824.ThreeVal`: three-valued truth type `{True, False, Unknown}`.
* `Papers.arxiv_2406_00824.AbstractDomain`: Galois connection `(α, γ)` between `Set S`
  and a bounded poset `Abs` with `γ ⊥ = ∅` (and `γ ⊤ = Set.univ` derived).
* `Papers.arxiv_2406_00824.AbstractDomain.evalAssignAbs` and
  `AbstractDomain.evalBExprAbs`: abstract post and abstract guard evaluation.
* `Papers.arxiv_2406_00824.AbstractDomain.IsBlock`: contract of the `block` refinement
  operator (`main.tex:177`).
* `Papers.arxiv_2406_00824.ExplAbs` and `explDomain`: explicit value domain `EXPL`.
* `Papers.arxiv_2406_00824.predDomain`: semantic predicate domain `PRED`.
-/

namespace Papers.arxiv_2406_00824

public section

/-- Three-valued truth domain `{True, False, Unknown}` used for abstract evaluation of
Boolean expressions (`main.tex:175`). -/
inductive ThreeVal : Type
  /-- Expression evaluates to `true` on every concrete state in the abstract state. -/
  | trueVal
  /-- Expression evaluates to `false` on every concrete state in the abstract state. -/
  | falseVal
  /-- Expression evaluates to `true` on some concrete states and `false` on others. -/
  | unknown
  deriving DecidableEq, Repr

namespace ThreeVal

/-- Embed `Bool` into `ThreeVal`. -/
def ofBool : Bool → ThreeVal
  | true => trueVal
  | false => falseVal

@[simp]
theorem ofBool_true : ofBool true = trueVal := by rfl

@[simp]
theorem ofBool_false : ofBool false = falseVal := by rfl

theorem ofBool_injective : Function.Injective ofBool := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp_all [ofBool]

end ThreeVal

/-- An abstract domain `D = (Ŝ, ⪯, α, γ)` over concrete state space `S` (`main.tex:167-170`),
consisting of a bounded partial order `Abs`, an abstraction map `α : Set S → Abs`, and a
concretization map `γ : Abs → Set S` forming a Galois connection with `γ ⊥ = ∅`. -/
structure AbstractDomain (S Abs : Type*) [PartialOrder Abs] [BoundedOrder Abs] where
  /-- Abstraction function `α : 2^S → Ŝ`. -/
  alpha : Set S → Abs
  /-- Concretization function `γ : Ŝ → 2^S`. -/
  gamma : Abs → Set S
  /-- Galois connection `∀ A â, α(A) ≤ â ↔ A ⊆ γ(â)`. -/
  gc : GaloisConnection alpha gamma
  /-- The bottom abstract state concretizes to the empty set `γ(⊥) = ∅`. -/
  gamma_bot : gamma ⊥ = ∅

namespace AbstractDomain

variable {S Abs : Type*} [PartialOrder Abs] [BoundedOrder Abs]

theorem alpha_le_iff (D : AbstractDomain S Abs) (A : Set S) (a : Abs) :
    D.alpha A ≤ a ↔ A ⊆ D.gamma a :=
  D.gc A a

theorem gamma_mono (D : AbstractDomain S Abs) : Monotone D.gamma :=
  D.gc.monotone_u

theorem alpha_mono (D : AbstractDomain S Abs) : Monotone D.alpha :=
  D.gc.monotone_l

theorem subset_gamma_alpha (D : AbstractDomain S Abs) (A : Set S) :
    A ⊆ D.gamma (D.alpha A) :=
  D.gc.le_u_l A

@[simp]
theorem gamma_top (D : AbstractDomain S Abs) : D.gamma ⊤ = Set.univ :=
  D.gc.u_top

@[simp]
theorem alpha_empty (D : AbstractDomain S Abs) : D.alpha ∅ = ⊥ :=
  D.gc.l_bot

theorem mem_gamma_of_le {D : AbstractDomain S Abs} {a b : Abs} {s : S}
    (hab : a ≤ b) (hs : s ∈ D.gamma a) : s ∈ D.gamma b :=
  D.gamma_mono hab hs

section SymbolicOps

variable {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}
variable (D : AbstractDomain (SymbolicMDP.Val V R) Abs)
variable (M : SymbolicMDP V R BExpr Expr Cmd)

/-- Abstract post operator `eval(a, ŝ) = α({ eval(a, s) | s ∈ γ(ŝ) })` (`main.tex:175`). -/
def evalAssignAbs (a : SymbolicMDP.Assignment V Expr) (sHat : Abs) : Abs :=
  D.alpha (M.evalAssign a '' D.gamma sHat)

theorem evalAssignAbs_le_iff {a : SymbolicMDP.Assignment V Expr} {sHat sHat' : Abs} :
    D.evalAssignAbs M a sHat ≤ sHat' ↔
      ∀ s ∈ D.gamma sHat, M.evalAssign a s ∈ D.gamma sHat' := by
  rw [evalAssignAbs, D.alpha_le_iff, Set.image_subset_iff]
  rfl

theorem mem_gamma_evalAssignAbs {a : SymbolicMDP.Assignment V Expr} {sHat : Abs}
    {s : SymbolicMDP.Val V R} (hs : s ∈ D.gamma sHat) :
    M.evalAssign a s ∈ D.gamma (D.evalAssignAbs M a sHat) :=
  D.subset_gamma_alpha _ ⟨s, hs, rfl⟩

/-- Abstract Boolean evaluation `eval(b, ŝ) ∈ {True, False, Unknown}` (`main.tex:175`). -/
noncomputable def evalBExprAbs (b : BExpr) (sHat : Abs) : ThreeVal := by
  classical
  exact if ∀ s ∈ D.gamma sHat, M.evalBExpr b s = true then ThreeVal.trueVal
  else if ∀ s ∈ D.gamma sHat, M.evalBExpr b s = false then ThreeVal.falseVal
  else ThreeVal.unknown

theorem evalBExprAbs_eq_ofBool_iff {b : BExpr} {sHat : Abs} {s : SymbolicMDP.Val V R}
    (hs : s ∈ D.gamma sHat) :
    D.evalBExprAbs M b sHat = ThreeVal.ofBool (M.evalBExpr b s) ↔
      ∀ s' ∈ D.gamma sHat, M.evalBExpr b s' = M.evalBExpr b s := by
  classical
  unfold evalBExprAbs
  cases hval : M.evalBExpr b s with
  | true =>
    simp only [ThreeVal.ofBool_true]
    constructor
    · intro h
      split_ifs at h with htrue
      exact htrue
    · intro hall
      split_ifs
      rfl
  | false =>
    simp only [ThreeVal.ofBool_false]
    have hnotTrue : ¬ ∀ s' ∈ D.gamma sHat, M.evalBExpr b s' = true := by
      intro htrue
      have := htrue s hs
      rw [hval] at this
      cases this
    constructor
    · intro h
      split_ifs at h with hfalse
      exact hfalse
    · intro hall
      split_ifs
      rfl

theorem evalBExprAbs_eq_falseVal_iff {b : BExpr} {sHat : Abs}
    (hne : (D.gamma sHat).Nonempty) :
    D.evalBExprAbs M b sHat = ThreeVal.falseVal ↔
      ∀ s' ∈ D.gamma sHat, M.evalBExpr b s' = false := by
  classical
  unfold evalBExprAbs
  constructor
  · intro h
    split_ifs at h with htrue hfalse
    exact hfalse
  · intro hfalse
    have hnotTrue : ¬ ∀ s' ∈ D.gamma sHat, M.evalBExpr b s' = true := by
      intro htrue
      rcases hne with ⟨s, hs⟩
      have h1 := htrue s hs
      have h2 := hfalse s hs
      rw [h1] at h2
      cases h2
    split_ifs
    rfl

/-- Specification of the `block(ŝ, b, s)` refinement operation (`main.tex:177`):
`ŝ' ≤ ŝ`, `s ∈ γ(ŝ')`, and `eval(b, ŝ') = False`. -/
def IsBlock (sHat : Abs) (b : BExpr) (s : SymbolicMDP.Val V R) (sHat' : Abs) : Prop :=
  sHat' ≤ sHat ∧ s ∈ D.gamma sHat' ∧ D.evalBExprAbs M b sHat' = ThreeVal.falseVal

/-- Boolean representability of an abstract domain (`main.tex:179`): every abstract state
`ŝ` corresponds to a Boolean expression `b_ŝ ∈ ℬ_𝒱` with `eval(b_ŝ, s) = True ↔ s ∈ γ(ŝ)`. -/
def IsBoolRepresentable : Prop :=
  ∀ sHat : Abs, ∃ b : BExpr, ∀ s : SymbolicMDP.Val V R,
    M.evalBExpr b s = true ↔ s ∈ D.gamma sHat

end SymbolicOps

end AbstractDomain

/-- Abstract state carrier for the explicit value domain `EXPL` (`main.tex:181`, Table 1):
either a partial valuation `v ↦ Option (R v)` or the contradiction element `⊥_expl`. -/
inductive ExplAbs (V : Type*) (R : V → Type*) : Type _
  /-- Contradiction bottom element `⊥_expl`. -/
  | bot
  /-- Partial valuation tracking values for variables in its support (`f v = some r`). -/
  | pval (f : ∀ v : V, Option (R v))

namespace ExplAbs

variable {V : Type*} {R : V → Type*}

/-- Ordering on `ExplAbs` (Table 1, `main.tex:193`): `pval₁ ≤ pval₂` iff `pval₁` extends
`pval₂` on every variable in `Supp(pval₂)`, with `bot` least. -/
def le : ExplAbs V R → ExplAbs V R → Prop
  | bot, _ => True
  | pval _, bot => False
  | pval f, pval g => ∀ v r, g v = some r → f v = some r

instance instPartialOrder : PartialOrder (ExplAbs V R) where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [le] at hxy hyz ⊢
    · intro v r hr
      exact hxy v r (hyz v r hr)
  le_antisymm x y hxy hyx := by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | pval g => exact False.elim hyx
    | pval f =>
      cases y with
      | bot => exact False.elim hxy
      | pval g =>
        congr 1
        funext v
        cases hfv : f v with
        | none =>
          cases hgv : g v with
          | none => rfl
          | some r =>
            have := hxy v r hgv
            rw [hfv] at this
            cases this
        | some r =>
          exact (hyx v r hfv).symm

instance instBoundedOrder : BoundedOrder (ExplAbs V R) where
  top := pval fun _ => none
  le_top x := by cases x <;> simp [LE.le, le]
  bot := bot
  bot_le x := by cases x <;> simp [LE.le, le]

/-- Embed a concrete valuation `val` as the singleton partial valuation tracking all variables. -/
def ofVal (val : SymbolicMDP.Val V R) : ExplAbs V R :=
  pval fun v => some (val v)

/-- Concretization `γ` for the explicit value domain (Table 1, `main.tex:195`). -/
def gamma : ExplAbs V R → Set (SymbolicMDP.Val V R)
  | bot => ∅
  | pval f => { val | ∀ v r, f v = some r → val v = r }

/-- Abstraction `α` for the explicit value domain (Table 1, `main.tex:194`). -/
noncomputable def alpha (A : Set (SymbolicMDP.Val V R)) : ExplAbs V R := by
  classical
  exact if hA : A.Nonempty then
    pval fun v =>
      if ∀ val ∈ A, val v = hA.choose v then some (hA.choose v) else none
  else bot

theorem galoisConnection : GaloisConnection (alpha (V := V) (R := R)) gamma := by
  classical
  intro A a
  unfold alpha
  by_cases hA : A.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hA)]
    cases a with
    | bot =>
      simp only [gamma, Set.subset_empty_iff]
      constructor
      · intro h; exact False.elim h
      · intro h; exact False.elim (hA.ne_empty h)
    | pval g =>
      constructor
      · intro h val hval v r hgv
        have hfv := h v r hgv
        dsimp only at hfv
        split_ifs at hfv with hall
        cases hfv
        exact hall val hval
      · intro h v r hgv
        have hchoose : hA.choose v = r := h hA.choose_spec v r hgv
        have hall : ∀ val ∈ A, val v = hA.choose v := by
          intro val hval
          rw [h hval v r hgv, hchoose]
        dsimp only
        split_ifs with hall'
        · exact congrArg some hchoose
        · exact False.elim (hall' hall)
  · rw [dite_eq_right_of_eq_false (eq_false hA)]
    have hempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst hempty
    constructor
    · intro _; exact Set.empty_subset _
    · intro _; trivial

end ExplAbs

/-- The explicit value abstract domain `D_expl` (Table 1, `main.tex:181-205`). -/
noncomputable def explDomain (V : Type*) (R : V → Type*) :
    AbstractDomain (SymbolicMDP.Val V R) (ExplAbs V R) where
  alpha := ExplAbs.alpha
  gamma := ExplAbs.gamma
  gc := ExplAbs.galoisConnection
  gamma_bot := rfl

theorem explDomain_gamma_pval {V : Type*} {R : V → Type*} (f : ∀ v : V, Option (R v))
    (val : SymbolicMDP.Val V R) :
    val ∈ (explDomain V R).gamma (ExplAbs.pval f) ↔ ∀ v r, f v = some r → val v = r :=
  Iff.rfl

theorem explDomain_le_pval_iff {V : Type*} {R : V → Type*} (f g : ∀ v : V, Option (R v)) :
    ExplAbs.pval f ≤ ExplAbs.pval g ↔ ∀ v r, g v = some r → f v = some r :=
  Iff.rfl

theorem explDomain_isBlock_ofVal {V : Type*} {R : V → Type*} {BExpr : Type*}
    {Expr : V → Type*} {Cmd : Type*} (M : SymbolicMDP V R BExpr Expr Cmd)
    {sHat : ExplAbs V R} {b : BExpr} {s : SymbolicMDP.Val V R}
    (hs : s ∈ (explDomain V R).gamma sHat) (hb : M.evalBExpr b s = false) :
    (explDomain V R).IsBlock M sHat b s (ExplAbs.ofVal s) := by
  have hs_self : s ∈ (explDomain V R).gamma (ExplAbs.ofVal s) := by
    intro v r hr
    cases hr
    rfl
  refine ⟨?_, hs_self, ?_⟩
  · cases sHat with
    | bot => exact False.elim hs
    | pval f =>
      intro v r hfr
      exact congrArg some (hs v r hfr)
  · rw [(explDomain V R).evalBExprAbs_eq_falseVal_iff M ⟨s, hs_self⟩]
    intro s' hs'
    have heq : s' = s := by
      funext v
      exact hs' v (s v) rfl
    rw [heq, hb]

/-- The semantic predicate abstract domain `D_pred` (`Set (Val V R)`, Table 1,
`main.tex:181-205`). -/
def predDomain (V : Type*) (R : V → Type*) :
    AbstractDomain (SymbolicMDP.Val V R) (Set (SymbolicMDP.Val V R)) where
  alpha := id
  gamma := id
  gc := GaloisConnection.id
  gamma_bot := rfl

@[simp]
theorem predDomain_alpha (V : Type*) (R : V → Type*) (A : Set (SymbolicMDP.Val V R)) :
    (predDomain V R).alpha A = A := by
  rfl

@[simp]
theorem predDomain_gamma (V : Type*) (R : V → Type*) (A : Set (SymbolicMDP.Val V R)) :
    (predDomain V R).gamma A = A := by
  rfl

theorem predDomain_isBlock {V : Type*} {R : V → Type*} {BExpr : Type*}
    {Expr : V → Type*} {Cmd : Type*} (M : SymbolicMDP V R BExpr Expr Cmd)
    {sHat : Set (SymbolicMDP.Val V R)} {b : BExpr} {s : SymbolicMDP.Val V R}
    (hs : s ∈ (predDomain V R).gamma sHat) (hb : M.evalBExpr b s = false) :
    (predDomain V R).IsBlock M sHat b s (sHat \ { val | M.evalBExpr b val = true }) := by
  have hs_diff : s ∈ (predDomain V R).gamma (sHat \ { val | M.evalBExpr b val = true }) :=
    ⟨hs, by simp [hb]⟩
  refine ⟨Set.sdiff_subset, hs_diff, ?_⟩
  rw [(predDomain V R).evalBExprAbs_eq_falseVal_iff M ⟨s, hs_diff⟩]
  intro s' hs'
  have hnot : M.evalBExpr b s' ≠ true := hs'.2
  exact Bool.eq_false_iff.mpr hnot

end

end Papers.arxiv_2406_00824
