module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Syntax.Base
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Nat.Notation

/-!
# $\alpha$-Quotiented Type-Free $\lambda$-Terms (`LTerm`)

This module defines $\mathrm{LTerm}$ as `RawLTerm` modulo cofinite $\alpha$-equivalence
`LAlphaEq`, together with constructors `var`, `lam`, `app`, permutations `perm`, swaps
`swapVar`, finite free-variable sets `freeVars`, $\alpha$-renaming `lam_alpha`, injectivity
lemmas, and fresh-binder structural induction `recOn_fresh`.

## Main declarations

- `Papers.arxiv_2405_00440.LTerm`: pure untyped $\lambda$-terms modulo $\alpha$-equivalence.
- `Papers.arxiv_2405_00440.LTerm.var`, `Papers.arxiv_2405_00440.LTerm.lam`,
  `Papers.arxiv_2405_00440.LTerm.app`: quotient constructors.
- `Papers.arxiv_2405_00440.LTerm.freeVars`, `Papers.arxiv_2405_00440.LTerm.isClosed`,
  `Papers.arxiv_2405_00440.LTerm.perm`, `Papers.arxiv_2405_00440.LTerm.swapVar`: free
  variables and permutations.
- `Papers.arxiv_2405_00440.LTerm.lam_alpha`, `Papers.arxiv_2405_00440.LTerm.recOn`,
  `Papers.arxiv_2405_00440.LTerm.recOn_fresh`: $\alpha$-renaming and induction principles.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figure `fig:syntax`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- Pure type-free $\lambda$-terms ($\mathrm{LTerm}$), quotiented by $\alpha$-equivalence. -/
abbrev LTerm : Type := Quotient LAlphaEq.setoid

/-- Decidable equality on `LTerm`. -/
@[expose, instance_reducible]
noncomputable def LTerm.instDecidableEq : DecidableEq LTerm := Classical.decEq _

attribute [scoped instance] LTerm.instDecidableEq

/-- `Inhabited` instance for `LTerm`. -/
@[expose, instance_reducible]
def LTerm.instInhabited : Inhabited LTerm := ⟨Quotient.mk LAlphaEq.setoid (.var 0)⟩

attribute [scoped instance] LTerm.instInhabited

namespace LTerm

/-- Pure $\lambda$-variable $\dot{x}$. -/
def var (x : ℕ) : LTerm := Quotient.mk LAlphaEq.setoid (.var x)

/-- Pure $\lambda$-abstraction $\lambda \dot{x}.\,\dot{M}$. -/
def lam (x : ℕ) : LTerm → LTerm :=
  Quotient.map (RawLTerm.lam x) fun _ _ h ↦
    .lam [] fun _ _ ↦ LAlphaEq.swapVar_congr x _ h

/-- Pure application $\dot{M}\,\dot{N}$. -/
def app : LTerm → LTerm → LTerm :=
  Quotient.map₂ RawLTerm.app fun _ _ hM _ _ hN ↦ .app hM hN

/-- Apply a permutation of $\mathbb{N}$ to an `LTerm`. -/
def perm (π : Equiv.Perm ℕ) : LTerm → LTerm :=
  Quotient.map (RawLTerm.perm π) fun _ _ h ↦ LAlphaEq.perm π h

/-- Swap two variables in an `LTerm`. -/
def swapVar (x y : ℕ) (M : LTerm) : LTerm := M.perm (Equiv.swap x y)

/-- Free variable indices of an `LTerm`. -/
noncomputable def freeVars : LTerm → Finset ℕ :=
  Quotient.lift (fun M ↦ by classical exact M.freeVars.toFinset) fun M₁ M₂ h ↦ by
    classical
    ext u
    simp only [List.mem_toFinset]
    exact LAlphaEq.mem_freeVars_iff h u

/-- An `LTerm` is closed iff it has no free variables. -/
def isClosed (M : LTerm) : Prop := M.freeVars = ∅

lemma var_mk (x : ℕ) : var x = Quotient.mk LAlphaEq.setoid (.var x) := by rfl

lemma lam_mk (x : ℕ) (M : RawLTerm) :
    lam x (Quotient.mk LAlphaEq.setoid M) = Quotient.mk LAlphaEq.setoid (.lam x M) := by rfl

lemma app_mk (M N : RawLTerm) :
    app (Quotient.mk LAlphaEq.setoid M) (Quotient.mk LAlphaEq.setoid N) =
      Quotient.mk LAlphaEq.setoid (.app M N) := by rfl

lemma perm_mk (π : Equiv.Perm ℕ) (M : RawLTerm) :
    perm π (Quotient.mk LAlphaEq.setoid M) = Quotient.mk LAlphaEq.setoid (M.perm π) := by rfl

lemma swapVar_mk (x y : ℕ) (M : RawLTerm) :
    swapVar x y (Quotient.mk LAlphaEq.setoid M) =
      Quotient.mk LAlphaEq.setoid (RawLTerm.swapVar x y M) := by rfl

lemma swapVar_def (x y : ℕ) (M : LTerm) :
    swapVar x y M = M.perm (Equiv.swap x y) := by rfl

lemma mem_freeVars_mk (r : RawLTerm) (u : ℕ) :
    u ∈ freeVars (Quotient.mk LAlphaEq.setoid r) ↔ u ∈ r.freeVars := by
  classical
  dsimp only [freeVars]
  rw [Quotient.lift_mk, List.mem_toFinset]

lemma isClosed_def (M : LTerm) : M.isClosed = (M.freeVars = ∅) := by rfl

@[simp]
lemma isClosed_iff {M : LTerm} : M.isClosed ↔ M.freeVars = ∅ := Iff.rfl

@[simp]
lemma perm_one (M : LTerm) : M.perm 1 = M := by
  induction M using Quotient.inductionOn with
  | h r => rw [perm_mk, RawLTerm.perm_one]

lemma perm_mul (π₁ π₂ : Equiv.Perm ℕ) (M : LTerm) :
    M.perm (π₁ * π₂) = (M.perm π₂).perm π₁ := by
  induction M using Quotient.inductionOn with
  | h r => rw [perm_mk, perm_mk, perm_mk, RawLTerm.perm_mul]

@[simp]
lemma perm_var (π : Equiv.Perm ℕ) (x : ℕ) : (var x).perm π = var (π x) := by rfl

@[simp]
lemma perm_lam (π : Equiv.Perm ℕ) (x : ℕ) (M : LTerm) :
    (lam x M).perm π = lam (π x) (M.perm π) := by
  induction M using Quotient.inductionOn with
  | h r => rw [lam_mk, perm_mk, RawLTerm.perm_lam, perm_mk, lam_mk]

@[simp]
lemma perm_app (π : Equiv.Perm ℕ) (M N : LTerm) :
    (app M N).perm π = app (M.perm π) (N.perm π) := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    rw [app_mk, perm_mk, RawLTerm.perm_app, perm_mk, perm_mk, app_mk]

@[simp]
lemma swapVar_self (x : ℕ) (M : LTerm) : swapVar x x M = M := by
  rw [swapVar, Equiv.swap_self]
  change M.perm 1 = M
  exact perm_one M

@[simp]
lemma swapVar_involutive (x y : ℕ) (M : LTerm) : swapVar x y (swapVar x y M) = M := by
  simp only [swapVar, ← perm_mul, Equiv.swap_mul_self]
  exact perm_one M

@[simp]
lemma swapVar_var (x y z : ℕ) : swapVar x y (var z) = var (Equiv.swap x y z) := by rfl

@[simp]
lemma swapVar_lam (x y z : ℕ) (M : LTerm) :
    swapVar x y (lam z M) = lam (Equiv.swap x y z) (swapVar x y M) :=
  perm_lam _ z M

@[simp]
lemma swapVar_app (x y : ℕ) (M N : LTerm) :
    swapVar x y (app M N) = app (swapVar x y M) (swapVar x y N) :=
  perm_app _ M N

@[simp]
lemma freeVars_var (x : ℕ) : (var x).freeVars = {x} := by
  classical
  rw [var, freeVars, Quotient.lift_mk]
  simp

@[simp]
lemma freeVars_lam (x : ℕ) (M : LTerm) : (lam x M).freeVars = M.freeVars.erase x := by
  induction M using Quotient.inductionOn with
  | h r =>
    classical
    ext u
    rw [lam_mk, freeVars, Quotient.lift_mk, Quotient.lift_mk]
    simp [Finset.mem_erase, and_comm]

@[simp]
lemma freeVars_app (M N : LTerm) : (app M N).freeVars = M.freeVars ∪ N.freeVars := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    classical
    ext u
    rw [app_mk, freeVars, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    simp

@[simp]
lemma mem_freeVars_perm_iff (π : Equiv.Perm ℕ) (M : LTerm) (u : ℕ) :
    u ∈ (M.perm π).freeVars ↔ π⁻¹ u ∈ M.freeVars := by
  induction M using Quotient.inductionOn with
  | h r =>
    classical
    rw [perm_mk, freeVars, Quotient.lift_mk, Quotient.lift_mk]
    simp

@[simp]
lemma mem_freeVars_swapVar_iff (x y : ℕ) (M : LTerm) (u : ℕ) :
    u ∈ (swapVar x y M).freeVars ↔ Equiv.swap x y u ∈ M.freeVars := by
  simp [swapVar]

lemma var_inj {x y : ℕ} : var x = var y ↔ x = y := by
  constructor
  · intro h
    rw [var_mk, var_mk] at h
    have he := Quotient.exact h
    change LAlphaEq (.var x) (.var y) at he
    cases he; rfl
  · intro h; rw [h]

lemma app_inj {M₁ M₂ N₁ N₂ : LTerm} :
    app M₁ N₁ = app M₂ N₂ ↔ M₁ = M₂ ∧ N₁ = N₂ := by
  constructor
  · intro h
    induction M₁ using Quotient.inductionOn with | h rM₁ =>
    induction M₂ using Quotient.inductionOn with | h rM₂ =>
    induction N₁ using Quotient.inductionOn with | h rN₁ =>
    induction N₂ using Quotient.inductionOn with | h rN₂ =>
      rw [app_mk, app_mk] at h
      have he := Quotient.exact h
      change LAlphaEq (.app rM₁ rN₁) (.app rM₂ rN₂) at he
      cases he with
      | app hM hN => exact ⟨Quotient.sound hM, Quotient.sound hN⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- $\alpha$-renaming of an `LTerm` abstraction binder. -/
theorem lam_alpha (x z : ℕ) (M : LTerm) (hz : z = x ∨ z ∉ M.freeVars) :
    lam x M = lam z (swapVar x z M) := by
  induction M using Quotient.inductionOn with
  | h r =>
    rw [lam_mk, swapVar_mk, lam_mk]
    apply Quotient.sound
    apply LAlphaEq.lam_swap
    rcases hz with rfl | hnfv
    · exact Or.inl rfl
    · refine Or.inr fun hm ↦ hnfv ?_
      classical
      rw [freeVars, Quotient.lift_mk]
      simpa using hm

lemma lam_inj_same {x : ℕ} {M₁ M₂ : LTerm} : lam x M₁ = lam x M₂ ↔ M₁ = M₂ := by
  constructor
  · intro h
    induction M₁ using Quotient.inductionOn with | h r₁ =>
    induction M₂ using Quotient.inductionOn with | h r₂ =>
      rw [lam_mk, lam_mk] at h
      have he := Quotient.exact h
      change LAlphaEq (.lam x r₁) (.lam x r₂) at he
      cases he with
      | lam L hB =>
        obtain ⟨z, hz⟩ := exists_fresh_nat L
        have h1 := LAlphaEq.swapVar_congr x z (hB z hz)
        simp only [RawLTerm.swapVar_involutive] at h1
        exact Quotient.sound h1
  · intro h; rw [h]

lemma lam_inj_of_fresh {x₁ x₂ z : ℕ} {M₁ M₂ : LTerm}
    (h : lam x₁ M₁ = lam x₂ M₂)
    (hz₁ : z = x₁ ∨ z ∉ M₁.freeVars) (hz₂ : z = x₂ ∨ z ∉ M₂.freeVars) :
    swapVar x₁ z M₁ = swapVar x₂ z M₂ := by
  rw [lam_alpha x₁ z M₁ hz₁, lam_alpha x₂ z M₂ hz₂] at h
  exact lam_inj_same.mp h

lemma var_ne_lam (x y : ℕ) (M : LTerm) : var x ≠ lam y M := by
  induction M using Quotient.inductionOn with
  | h r =>
    intro h
    rw [var_mk, lam_mk] at h
    have he := Quotient.exact h
    change LAlphaEq (.var x) (.lam y r) at he
    cases he

lemma var_ne_app (x : ℕ) (M N : LTerm) : var x ≠ app M N := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    intro h
    rw [var_mk, app_mk] at h
    have he := Quotient.exact h
    change LAlphaEq (.var x) (.app rM rN) at he
    cases he

lemma lam_ne_app (x : ℕ) (M N₁ N₂ : LTerm) : lam x M ≠ app N₁ N₂ := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N₁ using Quotient.inductionOn with | h rN₁ =>
  induction N₂ using Quotient.inductionOn with | h rN₂ =>
    intro h
    rw [lam_mk, app_mk] at h
    have he := Quotient.exact h
    change LAlphaEq (.lam x rM) (.app rN₁ rN₂) at he
    cases he

/-- Standard structural induction on `LTerm`. -/
@[elab_as_elim]
theorem recOn {motive : LTerm → Prop}
    (hvar : ∀ x, motive (var x))
    (hlam : ∀ x M, motive M → motive (lam x M))
    (happ : ∀ M N, motive M → motive N → motive (app M N))
    (t : LTerm) : motive t := by
  induction t using Quotient.inductionOn with
  | h r =>
    induction r with
    | var x => exact hvar x
    | lam x M ih => exact hlam x _ ih
    | app M N ihM ihN => exact happ _ _ ihM ihN

/-- Fresh-binder structural induction on `LTerm` avoiding any finite set `L : Finset ℕ`. -/
@[elab_as_elim]
theorem recOn_fresh (L : Finset ℕ) {motive : LTerm → Prop}
    (hvar : ∀ x, motive (var x))
    (hlam : ∀ x M, x ∉ L → motive M → motive (lam x M))
    (happ : ∀ M N, motive M → motive N → motive (app M N))
    (t : LTerm) : motive t := by
  have aux : ∀ n (r : RawLTerm), r.size ≤ n → motive (Quotient.mk LAlphaEq.setoid r) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r hsz
      cases r with
      | var x => exact hvar x
      | app M N =>
        simp only [RawLTerm.size_app] at hsz
        exact happ _ _ (ih M.size (by omega) M (Nat.le_refl _))
          (ih N.size (by omega) N (Nat.le_refl _))
      | lam x M =>
        simp only [RawLTerm.size_lam] at hsz
        classical
        obtain ⟨l, hl⟩ := Quot.exists_rep (L ∪ M.freeVars.toFinset).val
        let z := freshNat l
        have hz_not : z ∉ L ∪ M.freeVars.toFinset := by
          intro hmem
          have hm : z ∈ (L ∪ M.freeVars.toFinset).val := hmem
          rw [← hl] at hm
          exact freshNat_not_mem l hm
        have hzL : z ∉ L := fun hm ↦ hz_not (Finset.mem_union_left _ hm)
        have hzM : z ∉ M.freeVars := fun hm ↦
          hz_not (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
        have hswap : LAlphaEq (.lam x M) (.lam z (RawLTerm.swapVar x z M)) :=
          LAlphaEq.lam_swap x z M (Or.inr hzM)
        rw [Quotient.sound hswap, ← lam_mk]
        exact hlam z _ hzL (ih (RawLTerm.swapVar x z M).size (by simp; omega) _ (Nat.le_refl _))
  induction t using Quotient.inductionOn with
  | h r => exact aux r.size r (Nat.le_refl _)

end LTerm

end

end Papers.arxiv_2405_00440
