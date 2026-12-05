module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Barbarossa, "An excursion into
   Dialectica and Differentiation", arXiv:2410.22494, https://arxiv.org/abs/2410.22494. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Simply Typed λ-Calculus (`STLC`) and Pédrot's $\mathcal{P}_{\mathrm{dial}}$ (`PCalc`)

This module formalizes the source and target syntactic calculi from Section 2.1 (Figure `fig:Pdial`)
and Section 4.2 of Barbarossa (`arXiv:2410.22494`), together with their syntactic categories and a
Multiset denotational soundness model:

* **Simply typed $\lambda$-calculus (`STLC`)**: De Bruijn syntax (`Var`, `SType`, `STerm`),
  renaming and simultaneous substitution, $\beta\eta$-equivalence (`SEqv`), and syntactic category
  `STLCCat`.
* **Pédrot's target calculus $\mathcal{P}_{\mathrm{dial}}$ (`PCalc`)**: types (`PType`) with
  arrows, binary products, and the commutative-monoid-enriched monad `PType.mon`, terms (`PTerm`),
  equational theory (`PEqv`: $\beta\eta$, monad laws, commutative monoid laws, and compatibility of
  `bind` with `zero`/`add`), syntactic category `PCat`, and explicit binary products
  `PCat.instHasBinaryProducts`.
* **Multiset denotational soundness (`PEqv.sound`)**: interpreting `PType.mon A` as `Multiset`
  validates all `PEqv` equations and witnesses non-degeneracy of `PCat` (`PCat.zero_ne_ret`).
-/

public section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ### 1. De Bruijn variables and Simply Typed λ-Calculus (`STLC`) -/

section STLC

/-- De Bruijn membership index witnessing that type `A` occurs in context `Γ`. -/
inductive Var {α : Type u} : List α → α → Type u where
  | here {A : α} {Γ : List α} : Var (A :: Γ) A
  | there {A B : α} {Γ : List α} : Var Γ A → Var (B :: Γ) A

/-- Underlying natural-number De Bruijn index of a variable. -/
@[expose]
def Var.toNat {α : Type u} : ∀ {Γ : List α} {A : α}, Var Γ A → ℕ
  | _, _, .here => 0
  | _, _, .there x => x.toNat + 1

@[simp] theorem Var.toNat_here {α : Type u} {Γ : List α} {A : α} :
    (Var.here (Γ := Γ) (A := A)).toNat = 0 := rfl

@[simp] theorem Var.toNat_there {α : Type u} {Γ : List α} {A B : α} (x : Var Γ A) :
    (Var.there (B := B) x).toNat = x.toNat + 1 := rfl

/-- Functorial action of a type map `f : α → β` on De Bruijn variables. -/
@[expose]
def Var.map {α : Type u} {β : Type v} (f : α → β) :
    ∀ {Γ : List α} {A : α}, Var Γ A → Var (Γ.map f) (f A)
  | _, _, .here => .here
  | _, _, .there x => .there (x.map f)

/-- Two variables in the same context either coincide (forcing equal types) or have distinct
De Bruijn indices. -/
theorem Var.eq_or_toNat_ne {α : Type u} :
    ∀ {Γ : List α} {A B : α} (x : Var Γ B) (y : Var Γ A),
      (∃ h : B = A, h ▸ x = y) ∨ x.toNat ≠ y.toNat
  | _ :: _, _, _, .here, .here => Or.inl ⟨rfl, rfl⟩
  | _ :: _, _, _, .here, .there _ => Or.inr (by simp)
  | _ :: _, _, _, .there _, .here => Or.inr (by simp)
  | _ :: _, _, _, .there x, .there y =>
      match Var.eq_or_toNat_ne x y with
      | Or.inl ⟨h, hxy⟩ => Or.inl ⟨h, by subst h; cases hxy; rfl⟩
      | Or.inr h => Or.inr (by simpa using h)

/-- A context renaming from `Γ` to `Δ`. -/
abbrev Ren {α : Type u} (Γ Δ : List α) := ∀ {A : α}, Var Γ A → Var Δ A

/-- Lift a renaming under a binder. -/
@[expose]
def liftRen {α : Type u} {Γ Δ : List α} {A : α} (ρ : Ren Γ Δ) : Ren (A :: Γ) (A :: Δ)
  | _, .here => .here
  | _, .there x => .there (ρ x)

/-- Injectivity of a renaming on De Bruijn indices. -/
@[expose]
def Ren.Injective {α : Type u} {Γ Δ : List α} (ρ : Ren Γ Δ) : Prop :=
  ∀ {A B : α} (x : Var Γ A) (y : Var Γ B), (ρ x).toNat = (ρ y).toNat → x.toNat = y.toNat

theorem Ren.Injective.there {α : Type u} {Γ : List α} {A : α} :
    Ren.Injective (fun {B} (x : Var Γ B) => Var.there (B := A) x) := by
  intro B C x y h
  simpa using h

theorem Ren.Injective.lift {α : Type u} {Γ Δ : List α} {A : α} {ρ : Ren Γ Δ}
    (hρ : Ren.Injective ρ) : Ren.Injective (liftRen (A := A) ρ) := by
  intro B C x y h
  cases x with
  | here =>
    cases y with
    | here => rfl
    | there y => simp [liftRen] at h
  | there x =>
    cases y with
    | here => simp [liftRen] at h
    | there y =>
      simp only [liftRen, Var.toNat_there, Nat.add_right_cancel_iff] at h
      simp [hρ x y h]

/-- Transport a family defined on `Var Γ` to `Var (Γ.map f)`. -/
@[expose]
def liftMapVar {α : Type u} {β : Type v} {f : α → β} {P : β → Type w} :
    ∀ {Γ : List α}, (∀ {A}, Var Γ A → P (f A)) → ∀ {B}, Var (Γ.map f) B → P B
  | _ :: _, g, _, .here => g .here
  | _ :: _, g, _, .there v => liftMapVar (fun x => g (.there x)) v

@[simp]
theorem liftMapVar_map {α : Type u} {β : Type v} {f : α → β} {P : β → Type w}
    {Γ : List α} (g : ∀ {A}, Var Γ A → P (f A)) {A : α} (x : Var Γ A) :
    liftMapVar g (x.map f) = g x := by
  induction x with
  | here => rfl
  | there x ih => exact ih (fun y => g (.there y))

theorem liftMapVar_comp {α : Type u} {β : Type v} {f : α → β} {P Q : β → Type w}
    (h : ∀ {B}, P B → Q B) {Γ : List α} (g : ∀ {A}, Var Γ A → P (f A))
    {B : β} (v : Var (Γ.map f) B) :
    liftMapVar (fun x => h (g x)) v = h (liftMapVar g v) := by
  induction Γ with
  | nil => cases v
  | cons A Γ ih =>
    cases v with
    | here => rfl
    | there v => exact ih (fun x => g (.there x)) v

theorem liftMapVar_ext {α : Type u} {β : Type v} {f : α → β} {P : β → Type w}
    {Γ : List α} {g₁ g₂ : ∀ {A}, Var Γ A → P (f A)}
    (h : ∀ {A} (x : Var Γ A), g₁ x = g₂ x) {B : β} (v : Var (Γ.map f) B) :
    liftMapVar g₁ v = liftMapVar g₂ v := by
  induction Γ with
  | nil => cases v
  | cons A Γ ih =>
    cases v with
    | here => exact h .here
    | there v => exact ih (fun x => h (.there x)) v

theorem liftMapVar_var_map {α : Type u} {β : Type v} (f : α → β)
    {Γ : List α} {B : β} (v : Var (Γ.map f) B) :
    liftMapVar (P := Var (Γ.map f)) (fun x => x.map f) v = v := by
  induction Γ with
  | nil => cases v
  | cons A Γ ih =>
    cases v with
    | here => rfl
    | there v =>
      have h := liftMapVar_comp (f := f) (P := Var (Γ.map f)) (Q := Var (f A :: Γ.map f))
        (fun y => Var.there y) (fun x => x.map f) v
      exact h.trans (congrArg Var.there (ih v))

/-- Map a renaming `ρ : Ren Γ Δ` along a type map `f : α → β`. -/
@[expose]
def mapRen {α : Type u} {β : Type v} (f : α → β) {Γ Δ : List α} (ρ : Ren Γ Δ) :
    Ren (Γ.map f) (Δ.map f) :=
  liftMapVar (P := Var (Δ.map f)) (fun x => (ρ x).map f)

@[simp]
theorem mapRen_map {α : Type u} {β : Type v} (f : α → β) {Γ Δ : List α}
    (ρ : Ren Γ Δ) {A : α} (x : Var Γ A) :
    mapRen f ρ (x.map f) = (ρ x).map f :=
  liftMapVar_map _ x

theorem mapRen_there {α : Type u} {β : Type v} (f : α → β) {Γ : List α} {A : α} :
    (mapRen f (fun {B} (x : Var Γ B) => Var.there (B := A) x) :
        Ren (Γ.map f) (f A :: Γ.map f)) =
      fun {_} v => .there v := by
  funext B v
  have h := liftMapVar_comp (f := f) (P := Var (Γ.map f)) (Q := Var (f A :: Γ.map f))
    (fun y => Var.there y) (fun x => x.map f) v
  exact h.trans (congrArg Var.there (liftMapVar_var_map f v))

theorem mapRen_lift {α : Type u} {β : Type v} (f : α → β) {Γ Δ : List α} {A : α}
    (ρ : Ren Γ Δ) :
    (mapRen f (liftRen (A := A) ρ) : Ren (f A :: Γ.map f) (f A :: Δ.map f)) =
      fun {_} => liftRen (A := f A) (mapRen f ρ) := by
  funext B v
  cases v with
  | here => rfl
  | there v =>
    have h := liftMapVar_comp (f := f) (P := Var (Δ.map f)) (Q := Var (f A :: Δ.map f))
      (fun y => Var.there y) (fun x => (ρ x).map f) v
    exact h

/-- Simple types over ground types `G`. -/
inductive SType (G : Type u) : Type u where
  | base (α : G) : SType G
  | arr (E F : SType G) : SType G

/-- Simply typed $\lambda$-terms in context `Γ` of type `A`. -/
inductive STerm {G : Type u} : List (SType G) → SType G → Type u where
  | var {Γ A} (v : Var Γ A) : STerm Γ A
  | lam {Γ A B} (M : STerm (A :: Γ) B) : STerm Γ (.arr A B)
  | app {Γ A B} (M : STerm Γ (.arr A B)) (N : STerm Γ A) : STerm Γ B

/-- Rename free variables in a simply typed $\lambda$-term. -/
@[expose]
def STerm.ren {G : Type u} {Γ Δ : List (SType G)} (ρ : Ren Γ Δ) :
    ∀ {A}, STerm Γ A → STerm Δ A
  | _, .var x => .var (ρ x)
  | _, .lam M => .lam (M.ren (liftRen ρ))
  | _, .app M N => .app (M.ren ρ) (N.ren ρ)

theorem STerm.ren_ext {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    {ρ₁ ρ₂ : Ren Γ Δ} (h : ∀ {B} (x : Var Γ B), ρ₁ x = ρ₂ x) (M : STerm Γ A) :
    M.ren ρ₁ = M.ren ρ₂ := by
  have heq : @ρ₁ = @ρ₂ := by funext B x; exact h x
  subst heq
  rfl

theorem STerm.ren_id {G : Type u} {Γ : List (SType G)} {A : SType G} (M : STerm Γ A) :
    M.ren (fun x => x) = M := by
  induction M with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.ren]
    congr 1
    exact (STerm.ren_ext (ρ₂ := fun x => x) (fun x => by cases x <;> rfl) M).trans ih
  | app _ _ ihM ihN => simp [STerm.ren, ihM, ihN]

theorem STerm.ren_comp {G : Type u} {Γ Δ Ξ : List (SType G)} {A : SType G}
    (ρ₁ : Ren Γ Δ) (ρ₂ : Ren Δ Ξ) (M : STerm Γ A) :
    (M.ren ρ₁).ren ρ₂ = M.ren (fun x => ρ₂ (ρ₁ x)) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.ren]
    congr 1
    exact (ih (liftRen ρ₁) (liftRen ρ₂)).trans
      (STerm.ren_ext (fun x => by cases x <;> rfl) M)
  | app _ _ ihM ihN => simp [STerm.ren, ihM, ihN]

/-- Simultaneous substitution on `STerm`. -/
abbrev SSubst {G : Type u} (Γ Δ : List (SType G)) := ∀ {A}, Var Γ A → STerm Δ A

/-- Lift a simultaneous `STerm` substitution under a binder. -/
@[expose]
def liftSSubst {G : Type u} {Γ Δ : List (SType G)} {A : SType G} (σ : SSubst Γ Δ) :
    SSubst (A :: Γ) (A :: Δ)
  | _, .here => .var .here
  | _, .there x => (σ x).ren .there

/-- Apply a simultaneous substitution to a simply typed $\lambda$-term. -/
@[expose]
def STerm.subst {G : Type u} {Γ Δ : List (SType G)} (σ : SSubst Γ Δ) :
    ∀ {A}, STerm Γ A → STerm Δ A
  | _, .var x => σ x
  | _, .lam M => .lam (M.subst (liftSSubst σ))
  | _, .app M N => .app (M.subst σ) (N.subst σ)

theorem STerm.subst_ext {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    {σ₁ σ₂ : SSubst Γ Δ} (h : ∀ {B} (x : Var Γ B), σ₁ x = σ₂ x) (M : STerm Γ A) :
    M.subst σ₁ = M.subst σ₂ := by
  have heq : @σ₁ = @σ₂ := by funext B x; exact h x
  subst heq
  rfl

/-- Substitution replacing index `0` with `N` and shifting remaining variables down. -/
@[expose]
def subst0SSubst {G : Type u} {Γ : List (SType G)} {A : SType G} (N : STerm Γ A) :
    SSubst (A :: Γ) Γ
  | _, .here => N
  | _, .there x => .var x

/-- Single substitution $M[N/x]$ on `STerm`. -/
@[expose]
def STerm.subst0 {G : Type u} {Γ : List (SType G)} {A B : SType G}
    (M : STerm (A :: Γ) B) (N : STerm Γ A) : STerm Γ B :=
  M.subst (subst0SSubst N)

/-- Substitution from a singleton context `[A]` into `Γ`. -/
@[expose]
def singleSSubst {G : Type u} {Γ : List (SType G)} {A : SType G} (N : STerm Γ A) :
    SSubst [A] Γ
  | _, .here => N

/-- Composition substitution of a single-variable term `M : STerm [A] B` with `N : STerm Γ A`. -/
@[expose]
def STerm.subst1 {G : Type u} {Γ : List (SType G)} {A B : SType G}
    (M : STerm [A] B) (N : STerm Γ A) : STerm Γ B :=
  M.subst (singleSSubst N)

theorem STerm.subst_id {G : Type u} {Γ : List (SType G)} {A : SType G} (M : STerm Γ A) :
    M.subst (fun x => .var x) = M := by
  induction M with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.subst]
    congr 1
    exact (STerm.subst_ext (σ₂ := fun x => .var x) (fun x => by cases x <;> rfl) M).trans ih
  | app _ _ ihM ihN => simp [STerm.subst, ihM, ihN]

theorem STerm.subst_ren {G : Type u} {Γ Δ Ξ : List (SType G)} {A : SType G}
    (ρ : Ren Γ Δ) (σ : SSubst Δ Ξ) (M : STerm Γ A) :
    (M.ren ρ).subst σ = M.subst (fun x => σ (ρ x)) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.ren, STerm.subst]
    congr 1
    exact (ih (liftRen ρ) (liftSSubst σ)).trans
      (STerm.subst_ext (fun x => by cases x <;> rfl) M)
  | app _ _ ihM ihN => simp [STerm.ren, STerm.subst, ihM, ihN]

theorem STerm.ren_subst {G : Type u} {Γ Δ Ξ : List (SType G)} {A : SType G}
    (σ : SSubst Γ Δ) (ρ : Ren Δ Ξ) (M : STerm Γ A) :
    (M.subst σ).ren ρ = M.subst (fun x => (σ x).ren ρ) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.ren, STerm.subst]
    congr 1
    refine (ih (liftSSubst σ) (liftRen ρ)).trans (STerm.subst_ext (fun x => ?_) M)
    cases x with
    | here => rfl
    | there x => simp [liftSSubst, STerm.ren_comp, liftRen]
  | app _ _ ihM ihN => simp [STerm.ren, STerm.subst, ihM, ihN]

theorem STerm.subst_comp {G : Type u} {Γ Δ Ξ : List (SType G)} {A : SType G}
    (σ₁ : SSubst Γ Δ) (σ₂ : SSubst Δ Ξ) (M : STerm Γ A) :
    (M.subst σ₁).subst σ₂ = M.subst (fun x => (σ₁ x).subst σ₂) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [STerm.subst]
    congr 1
    refine (ih (liftSSubst σ₁) (liftSSubst σ₂)).trans (STerm.subst_ext (fun x => ?_) M)
    cases x with
    | here => rfl
    | there x => simp only [liftSSubst, STerm.subst_ren, STerm.ren_subst]
  | app _ _ ihM ihN => simp [STerm.subst, ihM, ihN]

theorem STerm.subst0_ren {G : Type u} {Γ Δ : List (SType G)} {A B : SType G}
    (ρ : Ren Γ Δ) (M : STerm (A :: Γ) B) (N : STerm Γ A) :
    (M.subst0 N).ren ρ = (M.ren (liftRen ρ)).subst0 (N.ren ρ) := by
  simp only [STerm.subst0, STerm.ren_subst, STerm.subst_ren]
  exact STerm.subst_ext (fun x => by cases x <;> rfl) M

theorem STerm.subst0_subst {G : Type u} {Γ Δ : List (SType G)} {A B : SType G}
    (σ : SSubst Γ Δ) (M : STerm (A :: Γ) B) (N : STerm Γ A) :
    (M.subst0 N).subst σ = (M.subst (liftSSubst σ)).subst0 (N.subst σ) := by
  simp only [STerm.subst0, STerm.subst_comp]
  apply STerm.subst_ext
  intro C x
  cases x with
  | here => rfl
  | there x =>
    simp only [subst0SSubst, liftSSubst, STerm.subst_ren]
    exact (STerm.subst_id _).symm

theorem STerm.subst1_subst {G : Type u} {Γ Δ : List (SType G)} {A B : SType G}
    (σ : SSubst Γ Δ) (M : STerm [A] B) (N : STerm Γ A) :
    (M.subst1 N).subst σ = M.subst1 (N.subst σ) := by
  simp only [STerm.subst1, STerm.subst_comp]
  exact STerm.subst_ext (fun x => by cases x with | here => rfl | there x => cases x) M

theorem STerm.subst1_var_here {G : Type u} {A B : SType G} (M : STerm [A] B) :
    M.subst1 (.var .here) = M :=
  (STerm.subst_ext (σ₂ := fun x => .var x)
    (fun x => by cases x with | here => rfl | there x => cases x) M).trans (STerm.subst_id M)

/-- $\beta\eta$-equational equivalence on simply typed $\lambda$-terms. -/
inductive SEqv {G : Type u} : ∀ {Γ : List (SType G)} {A : SType G},
    STerm Γ A → STerm Γ A → Prop where
  | refl {Γ A} (M : STerm Γ A) : SEqv M M
  | symm {Γ A} {M N : STerm Γ A} : SEqv M N → SEqv N M
  | trans {Γ A} {M N K : STerm Γ A} : SEqv M N → SEqv N K → SEqv M K
  | lam_cong {Γ A B} {M N : STerm (A :: Γ) B} : SEqv M N → SEqv (.lam M) (.lam N)
  | app_cong {Γ A B} {M₁ M₂ : STerm Γ (.arr A B)} {N₁ N₂ : STerm Γ A} :
      SEqv M₁ M₂ → SEqv N₁ N₂ → SEqv (.app M₁ N₁) (.app M₂ N₂)
  | beta {Γ A B} (M : STerm (A :: Γ) B) (N : STerm Γ A) :
      SEqv (.app (.lam M) N) (M.subst0 N)
  | eta {Γ A B} (M : STerm Γ (.arr A B)) :
      SEqv (.lam (.app (M.ren .there) (.var .here))) M

theorem SEqv.ren {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    (ρ : Ren Γ Δ) {M N : STerm Γ A} (h : SEqv M N) : SEqv (M.ren ρ) (N.ren ρ) := by
  induction h generalizing Δ with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ρ) (ih₂ ρ)
  | lam_cong _ ih => exact .lam_cong (ih (liftRen ρ))
  | app_cong _ _ ihM ihN => exact .app_cong (ihM ρ) (ihN ρ)
  | beta M N =>
    rw [STerm.subst0_ren]
    exact .beta _ _
  | @eta Γ' A' B' M =>
    have hcomp :
        (M.ren (Var.there (B := A'))).ren (liftRen (A := A') ρ) =
          (M.ren ρ).ren (Var.there (B := A')) := by
      simp [STerm.ren_comp, liftRen]
    simpa [STerm.ren, liftRen, hcomp] using SEqv.eta (M.ren ρ)

theorem SEqv.subst_left {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    (σ : SSubst Γ Δ) {M N : STerm Γ A} (h : SEqv M N) : SEqv (M.subst σ) (N.subst σ) := by
  induction h generalizing Δ with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | lam_cong _ ih => exact .lam_cong (ih (liftSSubst σ))
  | app_cong _ _ ihM ihN => exact .app_cong (ihM σ) (ihN σ)
  | beta M N =>
    rw [STerm.subst0_subst]
    exact .beta _ _
  | @eta Γ' A' B' M =>
    have hwk :
        (M.ren (Var.there (B := A'))).subst (liftSSubst (A := A') σ) =
          (M.subst σ).ren (Var.there (B := A')) := by
      rw [STerm.subst_ren, STerm.ren_subst]
      rfl
    simpa [STerm.subst, liftSSubst, hwk] using SEqv.eta (M.subst σ)

theorem SEqv.subst_right {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    {σ τ : SSubst Γ Δ} (h : ∀ {B} (x : Var Γ B), SEqv (σ x) (τ x)) (M : STerm Γ A) :
    SEqv (M.subst σ) (M.subst τ) := by
  induction M generalizing Δ with
  | var x => exact h x
  | lam M ih =>
    refine .lam_cong (ih (fun x => ?_))
    cases x with
    | here => exact .refl _
    | there x => exact (h x).ren .there
  | app M N ihM ihN => exact .app_cong (ihM h) (ihN h)

/-- Full substitution congruence for `SEqv`. -/
theorem SEqv.subst {G : Type u} {Γ Δ : List (SType G)} {A : SType G}
    {M N : STerm Γ A} {σ τ : SSubst Γ Δ}
    (hMN : SEqv M N) (hστ : ∀ {B} (x : Var Γ B), SEqv (σ x) (τ x)) :
    SEqv (M.subst σ) (N.subst τ) :=
  .trans (hMN.subst_left σ) (SEqv.subst_right hστ N)

/-- The syntactic category $\mathrm{ST}\lambda\mathrm{C}_{\mathrm{cat}}$ of the simply typed
$\lambda$-calculus (Section 4.2): objects are simple types and morphisms $A \to B$ are
$\beta\eta$-equivalence classes of terms $z : A \vdash M : B$. -/
abbrev STLCCat (G : Type u) : Type u := SType G

/-- Quotient composition of morphisms in `STLCCat G`. -/
@[expose]
def STLCCat.comp {G : Type u} {A B C : STLCCat G}
    (f : Quot (@SEqv G [A] B)) (g : Quot (@SEqv G [B] C)) : Quot (@SEqv G [A] C) :=
  Quot.lift₂ (fun M N => Quot.mk _ (N.subst1 M))
    (fun M _ _ hN => Quot.sound (hN.subst_left (singleSSubst M)))
    (fun _ _ N hM => Quot.sound (SEqv.subst_right (fun x => by
      cases x with | here => exact hM | there x => cases x) N))
    f g

/-- Category structure on `STLCCat G` (Section 4.2). -/
instance STLCCat.instCategory (G : Type u) : Category.{u} (STLCCat G) where
  Hom A B := Quot (@SEqv G [A] B)
  id _ := Quot.mk _ (.var .here)
  comp := STLCCat.comp
  id_comp f :=
    Quot.inductionOn f fun M => congrArg (Quot.mk _) (STerm.subst1_var_here M)
  comp_id f :=
    Quot.inductionOn f fun _ => rfl
  assoc f g h :=
    Quot.inductionOn f fun M =>
    Quot.inductionOn g fun N =>
    Quot.inductionOn h fun P =>
      congrArg (Quot.mk _) (STerm.subst1_subst (singleSSubst M) P N).symm

@[simp]
theorem STLCCat.id_def {G : Type u} (A : STLCCat G) :
    (𝟙 A : A ⟶ A) = Quot.mk _ (.var .here) := rfl

@[simp]
theorem STLCCat.comp_mk {G : Type u} {A B C : STLCCat G}
    (M : STerm [A] B) (N : STerm [B] C) :
    ((Quot.mk _ M : A ⟶ B) ≫ (Quot.mk _ N : B ⟶ C) : A ⟶ C) =
      (Quot.mk (@SEqv G [A] C) (N.subst1 M) : A ⟶ C) := rfl

end STLC

/-! ### 2. Pédrot's Target Calculus $\mathcal{P}_{\mathrm{dial}}$ (`PCalc`) and `PCat` -/

section PCalc

/-- Types of Pédrot's target calculus $\mathcal{P}_{\mathrm{dial}}$ (Section 2.1): ground types,
arrows, binary products, and the commutative-monoid-enriched monad $\mathcal{M}[\_]$. -/
inductive PType (G_P : Type u) : Type u where
  | base (α : G_P) : PType G_P
  | arr (A B : PType G_P) : PType G_P
  | prod (A B : PType G_P) : PType G_P
  | mon (A : PType G_P) : PType G_P

/-- Terms of $\mathcal{P}_{\mathrm{dial}}$ (Section 2.1, Kerjean–Pédrot Def. 4.1). -/
inductive PTerm {G_P : Type u} : List (PType G_P) → PType G_P → Type u where
  | var {Γ A} (v : Var Γ A) : PTerm Γ A
  | lam {Γ A B} (M : PTerm (A :: Γ) B) : PTerm Γ (.arr A B)
  | app {Γ A B} (M : PTerm Γ (.arr A B)) (N : PTerm Γ A) : PTerm Γ B
  | pair {Γ A B} (M : PTerm Γ A) (N : PTerm Γ B) : PTerm Γ (.prod A B)
  | fst {Γ A B} (M : PTerm Γ (.prod A B)) : PTerm Γ A
  | snd {Γ A B} (M : PTerm Γ (.prod A B)) : PTerm Γ B
  | ret {Γ A} (M : PTerm Γ A) : PTerm Γ (.mon A)
  | bind {Γ A B} (M : PTerm Γ (.mon A)) (N : PTerm Γ (.arr A (.mon B))) : PTerm Γ (.mon B)
  | zero {Γ A} : PTerm Γ (.mon A)
  | add {Γ A} (M N : PTerm Γ (.mon A)) : PTerm Γ (.mon A)

/-- Rename free variables in a `PTerm`. -/
@[expose]
def PTerm.ren {G_P : Type u} {Γ Δ : List (PType G_P)} (ρ : Ren Γ Δ) :
    ∀ {A}, PTerm Γ A → PTerm Δ A
  | _, .var x => .var (ρ x)
  | _, .lam M => .lam (M.ren (liftRen ρ))
  | _, .app M N => .app (M.ren ρ) (N.ren ρ)
  | _, .pair M N => .pair (M.ren ρ) (N.ren ρ)
  | _, .fst M => .fst (M.ren ρ)
  | _, .snd M => .snd (M.ren ρ)
  | _, .ret M => .ret (M.ren ρ)
  | _, .bind M N => .bind (M.ren ρ) (N.ren ρ)
  | _, .zero => .zero
  | _, .add M N => .add (M.ren ρ) (N.ren ρ)

/-- Single-step context weakening for `PTerm`. -/
@[expose]
def PTerm.wk {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P} (M : PTerm Γ A) :
    PTerm (B :: Γ) A :=
  M.ren .there

theorem PTerm.wk_def {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P} (M : PTerm Γ A) :
    M.wk (B := B) = M.ren .there := rfl

theorem PTerm.ren_ext {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    {ρ₁ ρ₂ : Ren Γ Δ} (h : ∀ {B} (x : Var Γ B), ρ₁ x = ρ₂ x) (M : PTerm Γ A) :
    M.ren ρ₁ = M.ren ρ₂ := by
  have heq : @ρ₁ = @ρ₂ := by funext B x; exact h x
  subst heq
  rfl

theorem PTerm.ren_id {G_P : Type u} {Γ : List (PType G_P)} {A : PType G_P} (M : PTerm Γ A) :
    M.ren (fun x => x) = M := by
  induction M with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.ren]
    congr 1
    exact (PTerm.ren_ext (ρ₂ := fun x => x) (fun x => by cases x <;> rfl) M).trans ih
  | app _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, ih]
  | snd _ ih => simp [PTerm.ren, ih]
  | ret _ ih => simp [PTerm.ren, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]

theorem PTerm.ren_comp {G_P : Type u} {Γ Δ Ξ : List (PType G_P)} {A : PType G_P}
    (ρ₁ : Ren Γ Δ) (ρ₂ : Ren Δ Ξ) (M : PTerm Γ A) :
    (M.ren ρ₁).ren ρ₂ = M.ren (fun x => ρ₂ (ρ₁ x)) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.ren]
    congr 1
    exact (ih (liftRen ρ₁) (liftRen ρ₂)).trans
      (PTerm.ren_ext (fun x => by cases x <;> rfl) M)
  | app _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, ih]
  | snd _ ih => simp [PTerm.ren, ih]
  | ret _ ih => simp [PTerm.ren, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, ihM, ihN]

theorem PTerm.wk_ren {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (ρ : Ren Γ Δ) (M : PTerm Γ A) :
    (M.wk (B := B)).ren (liftRen ρ) = (M.ren ρ).wk := by
  simp [PTerm.wk, PTerm.ren_comp, liftRen]

/-- Simultaneous substitution on `PTerm`. -/
abbrev PSubst {G_P : Type u} (Γ Δ : List (PType G_P)) := ∀ {A}, Var Γ A → PTerm Δ A

/-- Lift a simultaneous `PTerm` substitution under a binder. -/
@[expose]
def liftPSubst {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P} (σ : PSubst Γ Δ) :
    PSubst (A :: Γ) (A :: Δ)
  | _, .here => .var .here
  | _, .there x => (σ x).wk

/-- Apply a simultaneous substitution to a `PTerm`. -/
@[expose]
def PTerm.subst {G_P : Type u} {Γ Δ : List (PType G_P)} (σ : PSubst Γ Δ) :
    ∀ {A}, PTerm Γ A → PTerm Δ A
  | _, .var x => σ x
  | _, .lam M => .lam (M.subst (liftPSubst σ))
  | _, .app M N => .app (M.subst σ) (N.subst σ)
  | _, .pair M N => .pair (M.subst σ) (N.subst σ)
  | _, .fst M => .fst (M.subst σ)
  | _, .snd M => .snd (M.subst σ)
  | _, .ret M => .ret (M.subst σ)
  | _, .bind M N => .bind (M.subst σ) (N.subst σ)
  | _, .zero => .zero
  | _, .add M N => .add (M.subst σ) (N.subst σ)

theorem PTerm.subst_ext {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    {σ₁ σ₂ : PSubst Γ Δ} (h : ∀ {B} (x : Var Γ B), σ₁ x = σ₂ x) (M : PTerm Γ A) :
    M.subst σ₁ = M.subst σ₂ := by
  have heq : @σ₁ = @σ₂ := by funext B x; exact h x
  subst heq
  rfl

/-- Substitution replacing index `0` with `N` and shifting remaining variables down. -/
@[expose]
def subst0PSubst {G_P : Type u} {Γ : List (PType G_P)} {A : PType G_P} (N : PTerm Γ A) :
    PSubst (A :: Γ) Γ
  | _, .here => N
  | _, .there x => .var x

/-- Single substitution $M[N/x]$ on `PTerm`. -/
@[expose]
def PTerm.subst0 {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    (M : PTerm (A :: Γ) B) (N : PTerm Γ A) : PTerm Γ B :=
  M.subst (subst0PSubst N)

theorem PTerm.subst0_def {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    (M : PTerm (A :: Γ) B) (N : PTerm Γ A) :
    M.subst0 N = M.subst (subst0PSubst N) := rfl

/-- Substitution from a singleton context `[A]` into `Γ`. -/
@[expose]
def singlePSubst {G_P : Type u} {Γ : List (PType G_P)} {A : PType G_P} (N : PTerm Γ A) :
    PSubst [A] Γ
  | _, .here => N

/-- Composition substitution of a single-variable `PTerm` `M : PTerm [A] B` with `N : PTerm Γ A`. -/
@[expose]
def PTerm.subst1 {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    (M : PTerm [A] B) (N : PTerm Γ A) : PTerm Γ B :=
  M.subst (singlePSubst N)

theorem PTerm.subst_id {G_P : Type u} {Γ : List (PType G_P)} {A : PType G_P} (M : PTerm Γ A) :
    M.subst (fun x => .var x) = M := by
  induction M with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.subst]
    congr 1
    exact (PTerm.subst_ext (σ₂ := fun x => .var x) (fun x => by cases x <;> rfl) M).trans ih
  | app _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | fst _ ih => simp [PTerm.subst, ih]
  | snd _ ih => simp [PTerm.subst, ih]
  | ret _ ih => simp [PTerm.subst, ih]
  | bind _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]

theorem PTerm.ren_eq_subst {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    (ρ : Ren Γ Δ) (M : PTerm Γ A) :
    M.ren ρ = M.subst (fun x => .var (ρ x)) := by
  induction M generalizing Δ with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.ren, PTerm.subst]
    congr 1
    exact (ih (liftRen ρ)).trans (PTerm.subst_ext (fun x => by cases x <;> rfl) M)
  | app _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | snd _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | ret _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]

theorem PTerm.subst_ren {G_P : Type u} {Γ Δ Ξ : List (PType G_P)} {A : PType G_P}
    (ρ : Ren Γ Δ) (σ : PSubst Δ Ξ) (M : PTerm Γ A) :
    (M.ren ρ).subst σ = M.subst (fun x => σ (ρ x)) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.ren, PTerm.subst]
    congr 1
    exact (ih (liftRen ρ) (liftPSubst σ)).trans
      (PTerm.subst_ext (fun x => by cases x <;> rfl) M)
  | app _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | snd _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | ret _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]

theorem PTerm.ren_subst {G_P : Type u} {Γ Δ Ξ : List (PType G_P)} {A : PType G_P}
    (σ : PSubst Γ Δ) (ρ : Ren Δ Ξ) (M : PTerm Γ A) :
    (M.subst σ).ren ρ = M.subst (fun x => (σ x).ren ρ) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.ren, PTerm.subst]
    congr 1
    refine (ih (liftPSubst σ) (liftRen ρ)).trans (PTerm.subst_ext (fun x => ?_) M)
    cases x with
    | here => rfl
    | there x => simp [liftPSubst, PTerm.wk, PTerm.ren_comp, liftRen]
  | app _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | snd _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | ret _ ih => simp [PTerm.ren, PTerm.subst, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, PTerm.subst, ihM, ihN]

theorem PTerm.subst_comp {G_P : Type u} {Γ Δ Ξ : List (PType G_P)} {A : PType G_P}
    (σ₁ : PSubst Γ Δ) (σ₂ : PSubst Δ Ξ) (M : PTerm Γ A) :
    (M.subst σ₁).subst σ₂ = M.subst (fun x => (σ₁ x).subst σ₂) := by
  induction M generalizing Δ Ξ with
  | var _ => rfl
  | lam M ih =>
    simp only [PTerm.subst]
    congr 1
    refine (ih (liftPSubst σ₁) (liftPSubst σ₂)).trans (PTerm.subst_ext (fun x => ?_) M)
    cases x with
    | here => rfl
    | there x => simp only [liftPSubst, PTerm.wk, PTerm.subst_ren, PTerm.ren_subst]
  | app _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | fst _ ih => simp [PTerm.subst, ih]
  | snd _ ih => simp [PTerm.subst, ih]
  | ret _ ih => simp [PTerm.subst, ih]
  | bind _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.subst, ihM, ihN]

theorem PTerm.wk_subst {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (σ : PSubst Γ Δ) (M : PTerm Γ A) :
    (M.wk (B := B)).subst (liftPSubst σ) = (M.subst σ).wk := by
  rw [PTerm.wk, PTerm.subst_ren, PTerm.wk, PTerm.ren_subst]
  rfl

theorem PTerm.wk_subst0 {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    (M : PTerm Γ A) (N : PTerm Γ B) :
    M.wk.subst0 N = M := by
  rw [PTerm.subst0, PTerm.wk, PTerm.subst_ren]
  exact PTerm.subst_id M

theorem PTerm.subst0_ren {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (ρ : Ren Γ Δ) (M : PTerm (A :: Γ) B) (N : PTerm Γ A) :
    (M.subst0 N).ren ρ = (M.ren (liftRen ρ)).subst0 (N.ren ρ) := by
  simp only [PTerm.subst0, PTerm.ren_subst, PTerm.subst_ren]
  exact PTerm.subst_ext (fun x => by cases x <;> rfl) M

theorem PTerm.subst0_subst {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (σ : PSubst Γ Δ) (M : PTerm (A :: Γ) B) (N : PTerm Γ A) :
    (M.subst0 N).subst σ = (M.subst (liftPSubst σ)).subst0 (N.subst σ) := by
  simp only [PTerm.subst0, PTerm.subst_comp]
  apply PTerm.subst_ext
  intro C x
  cases x with
  | here => rfl
  | there x =>
    simp only [subst0PSubst, liftPSubst, PTerm.wk, PTerm.subst_ren]
    exact (PTerm.subst_id _).symm

theorem PTerm.subst1_ren {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (ρ : Ren Γ Δ) (M : PTerm [A] B) (N : PTerm Γ A) :
    (M.subst1 N).ren ρ = M.subst1 (N.ren ρ) := by
  simp only [PTerm.subst1, PTerm.ren_subst]
  exact PTerm.subst_ext (fun x => by cases x with | here => rfl | there x => cases x) M

theorem PTerm.subst1_subst {G_P : Type u} {Γ Δ : List (PType G_P)} {A B : PType G_P}
    (σ : PSubst Γ Δ) (M : PTerm [A] B) (N : PTerm Γ A) :
    (M.subst1 N).subst σ = M.subst1 (N.subst σ) := by
  simp only [PTerm.subst1, PTerm.subst_comp]
  exact PTerm.subst_ext (fun x => by cases x with | here => rfl | there x => cases x) M

theorem PTerm.subst1_var_here {G_P : Type u} {A B : PType G_P} (M : PTerm [A] B) :
    M.subst1 (.var .here) = M :=
  (PTerm.subst_ext (σ₂ := fun x => .var x)
    (fun x => by cases x with | here => rfl | there x => cases x) M).trans (PTerm.subst_id M)

theorem PTerm.subst1_var_there_here {G_P : Type u} {A B C : PType G_P} (M : PTerm [A] B) :
    M.subst1 (.var (.there .here) : PTerm [C, A] A) = M.wk := by
  rw [PTerm.subst1, PTerm.wk, PTerm.ren_eq_subst]
  exact PTerm.subst_ext (fun x => by cases x with | here => rfl | there x => cases x) M

/-- Equational theory of $\mathcal{P}_{\mathrm{dial}}$ (Section 2.1, Kerjean–Pédrot Def. 4.1):
$\beta\eta$ for arrows and pairs, monad laws for `ret`/`bind`, commutative monoid laws for
`zero`/`add`, and compatibility of `bind` with `zero` and `add`. -/
inductive PEqv {G_P : Type u} : ∀ {Γ : List (PType G_P)} {A : PType G_P},
    PTerm Γ A → PTerm Γ A → Prop where
  | refl {Γ A} (M : PTerm Γ A) : PEqv M M
  | symm {Γ A} {M N : PTerm Γ A} : PEqv M N → PEqv N M
  | trans {Γ A} {M N K : PTerm Γ A} : PEqv M N → PEqv N K → PEqv M K
  | lam_cong {Γ A B} {M N : PTerm (A :: Γ) B} : PEqv M N → PEqv (.lam M) (.lam N)
  | app_cong {Γ A B} {M₁ M₂ : PTerm Γ (.arr A B)} {N₁ N₂ : PTerm Γ A} :
      PEqv M₁ M₂ → PEqv N₁ N₂ → PEqv (.app M₁ N₁) (.app M₂ N₂)
  | pair_cong {Γ A B} {M₁ M₂ : PTerm Γ A} {N₁ N₂ : PTerm Γ B} :
      PEqv M₁ M₂ → PEqv N₁ N₂ → PEqv (.pair M₁ N₁) (.pair M₂ N₂)
  | fst_cong {Γ A B} {M N : PTerm Γ (.prod A B)} : PEqv M N → PEqv (.fst M) (.fst N)
  | snd_cong {Γ A B} {M N : PTerm Γ (.prod A B)} : PEqv M N → PEqv (.snd M) (.snd N)
  | ret_cong {Γ A} {M N : PTerm Γ A} : PEqv M N → PEqv (.ret M) (.ret N)
  | bind_cong {Γ A B} {M₁ M₂ : PTerm Γ (.mon A)} {N₁ N₂ : PTerm Γ (.arr A (.mon B))} :
      PEqv M₁ M₂ → PEqv N₁ N₂ → PEqv (.bind M₁ N₁) (.bind M₂ N₂)
  | add_cong {Γ A} {M₁ M₂ N₁ N₂ : PTerm Γ (.mon A)} :
      PEqv M₁ M₂ → PEqv N₁ N₂ → PEqv (.add M₁ N₁) (.add M₂ N₂)
  | app_lam {Γ A B} (M : PTerm (A :: Γ) B) (N : PTerm Γ A) :
      PEqv (.app (.lam M) N) (M.subst0 N)
  | lam_eta {Γ A B} (M : PTerm Γ (.arr A B)) :
      PEqv (.lam (.app M.wk (.var .here))) M
  | fst_pair {Γ A B} (M : PTerm Γ A) (N : PTerm Γ B) :
      PEqv (.fst (.pair M N)) M
  | snd_pair {Γ A B} (M : PTerm Γ A) (N : PTerm Γ B) :
      PEqv (.snd (.pair M N)) N
  | pair_eta {Γ A B} (M : PTerm Γ (.prod A B)) :
      PEqv (.pair (.fst M) (.snd M)) M
  | bind_ret {Γ A B} (M : PTerm Γ A) (N : PTerm Γ (.arr A (.mon B))) :
      PEqv (.bind (.ret M) N) (.app N M)
  | bind_eta {Γ A} (M : PTerm Γ (.mon A)) :
      PEqv (.bind M (.lam (.ret (.var .here)))) M
  | bind_assoc {Γ A B C} (M : PTerm Γ (.mon A))
      (N : PTerm Γ (.arr A (.mon B))) (K : PTerm Γ (.arr B (.mon C))) :
      PEqv (.bind (.bind M N) K) (.bind M (.lam (.bind (.app N.wk (.var .here)) K.wk)))
  | add_assoc {Γ A} (M N K : PTerm Γ (.mon A)) :
      PEqv (.add (.add M N) K) (.add M (.add N K))
  | add_comm {Γ A} (M N : PTerm Γ (.mon A)) :
      PEqv (.add M N) (.add N M)
  | zero_add {Γ A} (M : PTerm Γ (.mon A)) :
      PEqv (.add .zero M) M
  | add_zero {Γ A} (M : PTerm Γ (.mon A)) :
      PEqv (.add M .zero) M
  | bind_zero_left {Γ A B} (N : PTerm Γ (.arr A (.mon B))) :
      PEqv (.bind .zero N) .zero
  | bind_add_left {Γ A B} (M₁ M₂ : PTerm Γ (.mon A)) (N : PTerm Γ (.arr A (.mon B))) :
      PEqv (.bind (.add M₁ M₂) N) (.add (.bind M₁ N) (.bind M₂ N))
  | bind_zero_right {Γ A B} (M : PTerm Γ (.mon A)) :
      PEqv (.bind M (.lam (.zero : PTerm (A :: Γ) (.mon B)))) .zero
  | bind_add_right {Γ A B} (M : PTerm Γ (.mon A)) (N₁ N₂ : PTerm (A :: Γ) (.mon B)) :
      PEqv (.bind M (.lam (.add N₁ N₂))) (.add (.bind M (.lam N₁)) (.bind M (.lam N₂)))

/-- Pointwise right-additivity of `bind` for function terms `N₁, N₂ : A → M[B]`. -/
theorem PEqv.bind_add_right_app {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    (M : PTerm Γ (.mon A)) (N₁ N₂ : PTerm Γ (.arr A (.mon B))) :
    PEqv (.bind M (.lam (.add (.app N₁.wk (.var .here)) (.app N₂.wk (.var .here)))))
      (.add (.bind M N₁) (.bind M N₂)) :=
  .trans (.bind_add_right M _ _) (.add_cong (.bind_cong (.refl M) (.lam_eta N₁))
    (.bind_cong (.refl M) (.lam_eta N₂)))

theorem PEqv.ren {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    (ρ : Ren Γ Δ) {M N : PTerm Γ A} (h : PEqv M N) : PEqv (M.ren ρ) (N.ren ρ) := by
  induction h generalizing Δ with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ρ) (ih₂ ρ)
  | lam_cong _ ih => exact .lam_cong (ih (liftRen ρ))
  | app_cong _ _ ihM ihN => exact .app_cong (ihM ρ) (ihN ρ)
  | pair_cong _ _ ihM ihN => exact .pair_cong (ihM ρ) (ihN ρ)
  | fst_cong _ ih => exact .fst_cong (ih ρ)
  | snd_cong _ ih => exact .snd_cong (ih ρ)
  | ret_cong _ ih => exact .ret_cong (ih ρ)
  | bind_cong _ _ ihM ihN => exact .bind_cong (ihM ρ) (ihN ρ)
  | add_cong _ _ ihM ihN => exact .add_cong (ihM ρ) (ihN ρ)
  | app_lam M N =>
    rw [PTerm.subst0_ren]
    exact .app_lam _ _
  | lam_eta M =>
    simpa [PTerm.ren, liftRen, PTerm.wk_ren] using PEqv.lam_eta (M.ren ρ)
  | fst_pair _ _ => exact .fst_pair _ _
  | snd_pair _ _ => exact .snd_pair _ _
  | pair_eta _ => exact .pair_eta _
  | bind_ret _ _ => exact .bind_ret _ _
  | bind_eta _ => exact .bind_eta _
  | bind_assoc M N K =>
    simpa [PTerm.ren, liftRen, PTerm.wk_ren] using PEqv.bind_assoc (M.ren ρ) (N.ren ρ) (K.ren ρ)
  | add_assoc _ _ _ => exact .add_assoc _ _ _
  | add_comm _ _ => exact .add_comm _ _
  | zero_add _ => exact .zero_add _
  | add_zero _ => exact .add_zero _
  | bind_zero_left _ => exact .bind_zero_left _
  | bind_add_left _ _ _ => exact .bind_add_left _ _ _
  | bind_zero_right _ => exact .bind_zero_right _
  | bind_add_right _ _ _ => exact .bind_add_right _ _ _

theorem PEqv.wk {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    {M N : PTerm Γ A} (h : PEqv M N) : PEqv (M.wk (B := B)) (N.wk (B := B)) :=
  h.ren .there

theorem PEqv.subst_left {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    (σ : PSubst Γ Δ) {M N : PTerm Γ A} (h : PEqv M N) : PEqv (M.subst σ) (N.subst σ) := by
  induction h generalizing Δ with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | lam_cong _ ih => exact .lam_cong (ih (liftPSubst σ))
  | app_cong _ _ ihM ihN => exact .app_cong (ihM σ) (ihN σ)
  | pair_cong _ _ ihM ihN => exact .pair_cong (ihM σ) (ihN σ)
  | fst_cong _ ih => exact .fst_cong (ih σ)
  | snd_cong _ ih => exact .snd_cong (ih σ)
  | ret_cong _ ih => exact .ret_cong (ih σ)
  | bind_cong _ _ ihM ihN => exact .bind_cong (ihM σ) (ihN σ)
  | add_cong _ _ ihM ihN => exact .add_cong (ihM σ) (ihN σ)
  | app_lam M N =>
    rw [PTerm.subst0_subst]
    exact .app_lam _ _
  | lam_eta M =>
    simpa [PTerm.subst, liftPSubst, PTerm.wk_subst] using PEqv.lam_eta (M.subst σ)
  | fst_pair _ _ => exact .fst_pair _ _
  | snd_pair _ _ => exact .snd_pair _ _
  | pair_eta _ => exact .pair_eta _
  | bind_ret _ _ => exact .bind_ret _ _
  | bind_eta _ => exact .bind_eta _
  | bind_assoc M N K =>
    simpa [PTerm.subst, liftPSubst, PTerm.wk_subst] using
      PEqv.bind_assoc (M.subst σ) (N.subst σ) (K.subst σ)
  | add_assoc _ _ _ => exact .add_assoc _ _ _
  | add_comm _ _ => exact .add_comm _ _
  | zero_add _ => exact .zero_add _
  | add_zero _ => exact .add_zero _
  | bind_zero_left _ => exact .bind_zero_left _
  | bind_add_left _ _ _ => exact .bind_add_left _ _ _
  | bind_zero_right _ => exact .bind_zero_right _
  | bind_add_right _ _ _ => exact .bind_add_right _ _ _

theorem PEqv.subst_right {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    {σ τ : PSubst Γ Δ} (h : ∀ {B} (x : Var Γ B), PEqv (σ x) (τ x)) (M : PTerm Γ A) :
    PEqv (M.subst σ) (M.subst τ) := by
  induction M generalizing Δ with
  | var x => exact h x
  | lam M ih =>
    refine .lam_cong (ih (fun x => ?_))
    cases x with
    | here => exact .refl _
    | there x => exact (h x).wk
  | app _ _ ihM ihN => exact .app_cong (ihM h) (ihN h)
  | pair _ _ ihM ihN => exact .pair_cong (ihM h) (ihN h)
  | fst _ ih => exact .fst_cong (ih h)
  | snd _ ih => exact .snd_cong (ih h)
  | ret _ ih => exact .ret_cong (ih h)
  | bind _ _ ihM ihN => exact .bind_cong (ihM h) (ihN h)
  | zero => exact .refl _
  | add _ _ ihM ihN => exact .add_cong (ihM h) (ihN h)

/-- Full substitution congruence for `PEqv`. -/
theorem PEqv.subst {G_P : Type u} {Γ Δ : List (PType G_P)} {A : PType G_P}
    {M N : PTerm Γ A} {σ τ : PSubst Γ Δ}
    (hMN : PEqv M N) (hστ : ∀ {B} (x : Var Γ B), PEqv (σ x) (τ x)) :
    PEqv (M.subst σ) (N.subst τ) :=
  .trans (hMN.subst_left σ) (PEqv.subst_right hστ N)

theorem PEqv.subst0 {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    {M₁ M₂ : PTerm (A :: Γ) B} {N₁ N₂ : PTerm Γ A}
    (hM : PEqv M₁ M₂) (hN : PEqv N₁ N₂) : PEqv (M₁.subst0 N₁) (M₂.subst0 N₂) :=
  hM.subst (fun x => by cases x with | here => exact hN | there _ => exact .refl _)

theorem PEqv.subst1 {G_P : Type u} {Γ : List (PType G_P)} {A B : PType G_P}
    {M₁ M₂ : PTerm [A] B} {N₁ N₂ : PTerm Γ A}
    (hM : PEqv M₁ M₂) (hN : PEqv N₁ N₂) : PEqv (M₁.subst1 N₁) (M₂.subst1 N₂) :=
  hM.subst (fun x => by cases x with | here => exact hN | there x => cases x)

/-- The syntactic category $\mathcal{P}_{\mathrm{dial,cat}}$ (Section 4.2): objects are
$\mathcal{P}_{\mathrm{dial}}$-types and morphisms $A \to B$ are equational classes of terms
$z : A \vdash M : B$. -/
abbrev PCat (G_P : Type u) : Type u := PType G_P

/-- Quotient composition of morphisms in `PCat G_P`. -/
@[expose]
def PCat.comp {G_P : Type u} {A B C : PCat G_P}
    (f : Quot (@PEqv G_P [A] B)) (g : Quot (@PEqv G_P [B] C)) : Quot (@PEqv G_P [A] C) :=
  Quot.lift₂ (fun M N => Quot.mk _ (N.subst1 M))
    (fun M _ _ hN => Quot.sound (hN.subst_left (singlePSubst M)))
    (fun _ _ N hM => Quot.sound (PEqv.subst_right (fun x => by
      cases x with | here => exact hM | there x => cases x) N))
    f g

/-- Category structure on `PCat G_P` (Section 4.2). -/
instance PCat.instCategory (G_P : Type u) : Category.{u} (PCat G_P) where
  Hom A B := Quot (@PEqv G_P [A] B)
  id _ := Quot.mk _ (.var .here)
  comp := PCat.comp
  id_comp f :=
    Quot.inductionOn f fun M => congrArg (Quot.mk _) (PTerm.subst1_var_here M)
  comp_id f :=
    Quot.inductionOn f fun _ => rfl
  assoc f g h :=
    Quot.inductionOn f fun M =>
    Quot.inductionOn g fun N =>
    Quot.inductionOn h fun P =>
      congrArg (Quot.mk _) (PTerm.subst1_subst (singlePSubst M) P N).symm

@[simp]
theorem PCat.id_def {G_P : Type u} (A : PCat G_P) :
    (𝟙 A : A ⟶ A) = Quot.mk _ (.var .here) := rfl

@[simp]
theorem PCat.comp_mk {G_P : Type u} {A B C : PCat G_P}
    (M : PTerm [A] B) (N : PTerm [B] C) :
    ((Quot.mk _ M : A ⟶ B) ≫ (Quot.mk _ N : B ⟶ C) : A ⟶ C) =
      (Quot.mk (@PEqv G_P [A] C) (N.subst1 M) : A ⟶ C) := rfl

/-- First syntactic product projection in `PCat G_P`. -/
@[expose]
def PCat.fst {G_P : Type u} (A B : PCat G_P) : (PType.prod A B : PCat G_P) ⟶ A :=
  Quot.mk _ (.fst (.var .here))

/-- Second syntactic product projection in `PCat G_P`. -/
@[expose]
def PCat.snd {G_P : Type u} (A B : PCat G_P) : (PType.prod A B : PCat G_P) ⟶ B :=
  Quot.mk _ (.snd (.var .here))

/-- Syntactic pairing of two morphisms in `PCat G_P`. -/
@[expose]
def PCat.pair {G_P : Type u} {X A B : PCat G_P} (f : X ⟶ A) (g : X ⟶ B) :
    X ⟶ PType.prod A B :=
  Quot.lift₂ (fun M N => Quot.mk _ (.pair M N))
    (fun M _ _ hN => Quot.sound (.pair_cong (.refl M) hN))
    (fun _ _ N hM => Quot.sound (.pair_cong hM (.refl N)))
    f g

@[simp]
theorem PCat.pair_mk {G_P : Type u} {X A B : PCat G_P} (M : PTerm [X] A) (N : PTerm [X] B) :
    PCat.pair (Quot.mk _ M : X ⟶ A) (Quot.mk _ N : X ⟶ B) = Quot.mk _ (.pair M N) := rfl

@[simp]
theorem PCat.pair_fst {G_P : Type u} {X A B : PCat G_P} (f : X ⟶ A) (g : X ⟶ B) :
    PCat.pair f g ≫ PCat.fst A B = f :=
  Quot.inductionOn f fun M => Quot.inductionOn g fun N => Quot.sound (.fst_pair M N)

@[simp]
theorem PCat.pair_snd {G_P : Type u} {X A B : PCat G_P} (f : X ⟶ A) (g : X ⟶ B) :
    PCat.pair f g ≫ PCat.snd A B = g :=
  Quot.inductionOn f fun M => Quot.inductionOn g fun N => Quot.sound (.snd_pair M N)

theorem PCat.pair_eta {G_P : Type u} {X A B : PCat G_P} (h : X ⟶ PType.prod A B) :
    PCat.pair (h ≫ PCat.fst A B) (h ≫ PCat.snd A B) = h :=
  Quot.inductionOn h fun M => Quot.sound (.pair_eta M)

theorem PCat.comp_pair {G_P : Type u} {W X A B : PCat G_P}
    (h : W ⟶ X) (f : X ⟶ A) (g : X ⟶ B) :
    h ≫ PCat.pair f g = PCat.pair (h ≫ f) (h ≫ g) :=
  Quot.inductionOn h fun _ => Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

/-- Explicit binary-product cone on `PType.prod A B` in `PCat G_P`. -/
@[expose]
def PCat.binaryFan {G_P : Type u} (A B : PCat G_P) : BinaryFan A B :=
  BinaryFan.mk (PCat.fst A B) (PCat.snd A B)

/-- `PType.prod A B` with projections `PCat.fst` and `PCat.snd` is a categorical binary product
in `PCat G_P`. -/
@[expose]
def PCat.isLimitBinaryFan {G_P : Type u} (A B : PCat G_P) : IsLimit (PCat.binaryFan A B) :=
  BinaryFan.IsLimit.mk (PCat.binaryFan A B)
    (fun f g => PCat.pair f g)
    (fun f g => PCat.pair_fst f g)
    (fun f g => PCat.pair_snd f g)
    (fun _ _ m hm₁ hm₂ => by
      dsimp only [PCat.binaryFan, BinaryFan.mk, BinaryFan.fst, BinaryFan.snd] at hm₁ hm₂ ⊢
      rw [← PCat.pair_eta m, hm₁, hm₂])

/-- Binary products in `PCat G_P`, realized explicitly via `PType.prod`. -/
instance PCat.instHasBinaryProducts (G_P : Type u) : HasBinaryProducts (PCat G_P) :=
  @hasBinaryProducts_of_hasLimit_pair (PCat G_P) _ fun {A B} =>
    HasLimit.mk ⟨PCat.binaryFan A B, PCat.isLimitBinaryFan A B⟩

/-- Canonical isomorphism between the chosen limit `A ⨯ B` and the syntactic product
`PType.prod A B` in `PCat G_P`. -/
@[expose]
noncomputable def PCat.prodIso {G_P : Type u} (A B : PCat G_P) :
    (A ⨯ B) ≅ PType.prod A B :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (PCat.isLimitBinaryFan A B)

@[reassoc (attr := simp)]
theorem PCat.prodIso_hom_fst {G_P : Type u} (A B : PCat G_P) :
    (PCat.prodIso A B).hom ≫ PCat.fst A B = prod.fst := by
  simpa [PCat.prodIso, PCat.binaryFan] using
    (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Limits.pair A B))
      (PCat.isLimitBinaryFan A B) ⟨WalkingPair.left⟩)

@[reassoc (attr := simp)]
theorem PCat.prodIso_hom_snd {G_P : Type u} (A B : PCat G_P) :
    (PCat.prodIso A B).hom ≫ PCat.snd A B = prod.snd := by
  simpa [PCat.prodIso, PCat.binaryFan] using
    (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Limits.pair A B))
      (PCat.isLimitBinaryFan A B) ⟨WalkingPair.right⟩)

@[reassoc (attr := simp)]
theorem PCat.prodIso_inv_fst {G_P : Type u} (A B : PCat G_P) :
    (PCat.prodIso A B).inv ≫ prod.fst = PCat.fst A B := by
  rw [Iso.inv_comp_eq, PCat.prodIso_hom_fst]

@[reassoc (attr := simp)]
theorem PCat.prodIso_inv_snd {G_P : Type u} (A B : PCat G_P) :
    (PCat.prodIso A B).inv ≫ prod.snd = PCat.snd A B := by
  rw [Iso.inv_comp_eq, PCat.prodIso_hom_snd]

theorem PCat.pair_comp_prodIso_inv {G_P : Type u} {X A B : PCat G_P} (f : X ⟶ A) (g : X ⟶ B) :
    PCat.pair f g ≫ (PCat.prodIso A B).inv = prod.lift f g := by
  apply prod.hom_ext <;> simp

theorem PCat.lift_comp_prodIso_hom {G_P : Type u} {X A B : PCat G_P} (f : X ⟶ A) (g : X ⟶ B) :
    prod.lift f g ≫ (PCat.prodIso A B).hom = PCat.pair f g := by
  rw [← PCat.pair_comp_prodIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem PCat.prodMap_comp_prodIso_hom {G_P : Type u} {A B C D : PCat G_P}
    (f : A ⟶ B) (g : C ⟶ D) :
    prod.map f g ≫ (PCat.prodIso B D).hom =
      (PCat.prodIso A C).hom ≫ PCat.pair (PCat.fst A C ≫ f) (PCat.snd A C ≫ g) := by
  rw [← PCat.pair_eta (prod.map f g ≫ (PCat.prodIso B D).hom),
    Category.assoc, Category.assoc, PCat.prodIso_hom_fst, PCat.prodIso_hom_snd,
    prod.map_fst, prod.map_snd, PCat.comp_pair, PCat.prodIso_hom_fst_assoc,
    PCat.prodIso_hom_snd_assoc]

end PCalc

/-! ### 3. Multiset Denotational Soundness and Non-Vacuity -/

section NonVacuity

/-- Set/Multiset denotation of $\mathcal{P}_{\mathrm{dial}}$ types given ground-type
interpretations `I : G_P → Type u`. -/
abbrev PType.eval {G_P : Type u} (I : G_P → Type u) : PType G_P → Type u
  | .base α => I α
  | .arr A B => A.eval I → B.eval I
  | .prod A B => A.eval I × B.eval I
  | .mon A => Multiset (A.eval I)

/-- Valuation of a `PTerm` typing context in the Multiset model. -/
abbrev PEnv {G_P : Type u} (I : G_P → Type u) (Γ : List (PType G_P)) :=
  ∀ {A : PType G_P}, Var Γ A → A.eval I

/-- Extend a valuation with a head value. -/
@[expose]
def PEnv.cons {G_P : Type u} {I : G_P → Type u} {Γ : List (PType G_P)} {A : PType G_P}
    (a : A.eval I) (env : PEnv I Γ) : PEnv I (A :: Γ)
  | _, .here => a
  | _, .there x => env x

/-- Denotational interpretation of `PTerm` in the Multiset model (`ret a ↦ {a}`,
`bind s f ↦ (s.map f).sum`, `zero ↦ 0`, `add s t ↦ s + t`). -/
@[expose]
def PTerm.eval {G_P : Type u} (I : G_P → Type u) :
    ∀ {Γ : List (PType G_P)} {A : PType G_P}, PTerm Γ A → PEnv I Γ → A.eval I
  | _, _, .var x, env => env x
  | _, _, .lam M, env => fun a => M.eval I (env.cons a)
  | _, _, .app M N, env => (M.eval I env) (N.eval I env)
  | _, _, .pair M N, env => (M.eval I env, N.eval I env)
  | _, _, .fst M, env => (M.eval I env).1
  | _, _, .snd M, env => (M.eval I env).2
  | _, _, .ret M, env => ({M.eval I env} : Multiset _)
  | _, _, .bind M N, env => ((M.eval I env).map (N.eval I env)).sum
  | _, _, .zero, _ => (0 : Multiset _)
  | _, _, .add M N, env => (M.eval I env) + (N.eval I env)

theorem PTerm.eval_ren {G_P : Type u} (I : G_P → Type u)
    {Γ Δ : List (PType G_P)} {A : PType G_P} (ρ : Ren Γ Δ) (M : PTerm Γ A) (env : PEnv I Δ) :
    (M.ren ρ).eval I env = M.eval I (fun x => env (ρ x)) := by
  induction M generalizing Δ with
  | var _ => rfl
  | lam M ih =>
    funext a
    simp only [PTerm.ren, PTerm.eval]
    rw [ih]
    congr 1
    funext B x
    cases x <;> rfl
  | app _ _ ihM ihN => simp [PTerm.ren, PTerm.eval, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.ren, PTerm.eval, ihM, ihN]
  | fst _ ih => simp [PTerm.ren, PTerm.eval, ih]
  | snd _ ih => simp [PTerm.ren, PTerm.eval, ih]
  | ret _ ih => simp [PTerm.ren, PTerm.eval, ih]
  | bind _ _ ihM ihN => simp [PTerm.ren, PTerm.eval, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.ren, PTerm.eval, ihM, ihN]

theorem PTerm.eval_subst {G_P : Type u} (I : G_P → Type u)
    {Γ Δ : List (PType G_P)} {A : PType G_P} (σ : PSubst Γ Δ) (M : PTerm Γ A) (env : PEnv I Δ) :
    (M.subst σ).eval I env = M.eval I (fun x => (σ x).eval I env) := by
  induction M generalizing Δ with
  | var _ => rfl
  | lam M ih =>
    funext a
    simp only [PTerm.subst, PTerm.eval]
    rw [ih]
    congr 1
    funext B x
    cases x with
    | here => rfl
    | there x => simp [liftPSubst, PTerm.wk, PTerm.eval_ren, PEnv.cons]
  | app _ _ ihM ihN => simp [PTerm.subst, PTerm.eval, ihM, ihN]
  | pair _ _ ihM ihN => simp [PTerm.subst, PTerm.eval, ihM, ihN]
  | fst _ ih => simp [PTerm.subst, PTerm.eval, ih]
  | snd _ ih => simp [PTerm.subst, PTerm.eval, ih]
  | ret _ ih => simp [PTerm.subst, PTerm.eval, ih]
  | bind _ _ ihM ihN => simp [PTerm.subst, PTerm.eval, ihM, ihN]
  | zero => rfl
  | add _ _ ihM ihN => simp [PTerm.subst, PTerm.eval, ihM, ihN]

/-- Soundness of `PEqv` with respect to the Multiset denotational model. -/
theorem PEqv.sound {G_P : Type u} (I : G_P → Type u)
    {Γ : List (PType G_P)} {A : PType G_P} {M N : PTerm Γ A} (h : PEqv M N) (env : PEnv I Γ) :
    M.eval I env = N.eval I env := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih env).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ env).trans (ih₂ env)
  | lam_cong _ ih => funext a; exact ih (env.cons a)
  | app_cong _ _ ihM ihN => simp [PTerm.eval, ihM env, ihN env]
  | pair_cong _ _ ihM ihN => simp [PTerm.eval, ihM env, ihN env]
  | fst_cong _ ih => simp [PTerm.eval, ih env]
  | snd_cong _ ih => simp [PTerm.eval, ih env]
  | ret_cong _ ih => simp [PTerm.eval, ih env]
  | bind_cong _ _ ihM ihN => simp [PTerm.eval, ihM env, ihN env]
  | add_cong _ _ ihM ihN => simp [PTerm.eval, ihM env, ihN env]
  | app_lam M N =>
    simp only [PTerm.eval, PTerm.subst0, PTerm.eval_subst]
    congr 1
    funext B x
    cases x <;> rfl
  | lam_eta M =>
    funext a
    simp [PTerm.eval, PTerm.wk, PTerm.eval_ren, PEnv.cons]
  | fst_pair _ _ => rfl
  | snd_pair _ _ => rfl
  | pair_eta _ => rfl
  | bind_ret _ _ => simp [PTerm.eval]
  | bind_eta M =>
    simp only [PTerm.eval, PEnv.cons]
    induction (M.eval I env) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  | bind_assoc M N K =>
    simp only [PTerm.eval, PTerm.wk, PTerm.eval_ren, PEnv.cons]
    induction (M.eval I env) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, Multiset.map_add, Multiset.sum_add]
  | add_assoc _ _ _ => exact _root_.add_assoc _ _ _
  | add_comm _ _ => exact _root_.add_comm _ _
  | zero_add _ => exact _root_.zero_add _
  | add_zero _ => exact _root_.add_zero _
  | bind_zero_left _ => simp [PTerm.eval]
  | bind_add_left _ _ _ => simp [PTerm.eval, Multiset.map_add, Multiset.sum_add]
  | bind_zero_right M =>
    simp only [PTerm.eval]
    induction (M.eval I env) using Multiset.induction_on with
    | empty => simp
    | cons a s _ => simp
  | bind_add_right M N₁ N₂ =>
    simp only [PTerm.eval]
    induction (M.eval I env) using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      exact add_add_add_comm _ _ _ _

/-- Non-degeneracy of `PCat G_P`: for any ground type `α : G_P`, the zero morphism and the
singleton-return morphism `base α ⟶ mon (base α)` are distinct in `PCat G_P`. -/
theorem PCat.zero_ne_ret {G_P : Type u} (α : G_P) :
    (Quot.mk _ (.zero : PTerm [.base α] (.mon (.base α))) :
      (PType.base α : PCat G_P) ⟶ (.mon (.base α) : PCat G_P)) ≠
    Quot.mk _ (.ret (.var .here)) := by
  intro h
  let eval0 : ((PType.base α : PCat G_P) ⟶ (.mon (.base α) : PCat G_P)) → Multiset PUnit :=
    Quot.lift (fun M => M.eval (fun _ => PUnit) (fun x => by
      cases x with | here => exact PUnit.unit | there x => cases x))
      (fun _ _ hEq => hEq.sound (fun _ => PUnit) _)
  have hval := congrArg eval0 h
  simp [eval0, PTerm.eval] at hval

end NonVacuity

end Papers.arxiv_2410_22494
