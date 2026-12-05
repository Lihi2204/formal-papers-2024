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

import Mathlib.Data.Nat.Notation

/-!
# Raw $\mathsf{f}$-Cube Terms and Cofinite $\alpha$-Equivalence (`RawTerm`, `AlphaEq`)

This module defines raw named $\mathsf{f}$-cube terms `RawTerm` (with finite-list restrictions),
degree $\sharp$, free-variable lists, sort-preserving permutations `RawTerm.perm`, variable swaps
`RawTerm.swapVar`, and cofinite $\alpha$-equivalence `AlphaEq` comparing restriction lists as
finite sets up to $\alpha$-equivalence (`AlphaEqSub`), together with `Equivalence` and
permutation-equivariance theorems.

## Main declarations

- `Papers.arxiv_2405_00440.RawTerm`, `Papers.arxiv_2405_00440.RawTerm.size`,
  `Papers.arxiv_2405_00440.RawTerm.sharp`, `Papers.arxiv_2405_00440.RawTerm.freeVars`,
  `Papers.arxiv_2405_00440.RawTerm.perm`, `Papers.arxiv_2405_00440.RawTerm.swapVar`: raw
  $\mathsf{f}$-cube terms and basic operations.
- `Papers.arxiv_2405_00440.AlphaEq`, `Papers.arxiv_2405_00440.AlphaEqSub`,
  `Papers.arxiv_2405_00440.AlphaEq.equivalence`, `Papers.arxiv_2405_00440.AlphaEq.setoid`:
  cofinite $\alpha$-equivalence with set-equivalent restrictions.
- `Papers.arxiv_2405_00440.AlphaEq.sharp_eq`,
  `Papers.arxiv_2405_00440.AlphaEq.mem_freeVars_iff`,
  `Papers.arxiv_2405_00440.AlphaEq.perm_of_eqOn_freeVars`,
  `Papers.arxiv_2405_00440.AlphaEq.bind_swap`: degree preservation, free-variable invariance,
  and binder renaming.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figures `fig:syntax` and `fig:syntaxintertype`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- Raw named $\mathsf{f}$-cube terms ($\mathrm{Term}$ before $\alpha$-quotienting),
with restrictions represented as finite lists of raw terms. -/
inductive RawTerm : Type
  /-- Sort constant $*$ or $\square$. -/
  | sort : CubeSort → RawTerm
  /-- Variable $x^\varsigma$. -/
  | var : Var → RawTerm
  /-- Binding term $\pi (x\,\rho : A).\, B$. -/
  | bind : Binder → Var → List RawTerm → RawTerm → RawTerm → RawTerm
  /-- Application $A\,B$. -/
  | app : RawTerm → RawTerm → RawTerm
  deriving Repr, Inhabited

namespace RawTerm

mutual
  /-- Structural size of a raw $\mathsf{f}$-cube term, strictly positive on every term. -/
  @[expose] def size : RawTerm → ℕ
    | .sort _ => 1
    | .var _ => 1
    | .bind _ _ ρ A B => 1 + sizeList ρ + A.size + B.size
    | .app A B => 1 + A.size + B.size

  /-- Total structural size of a list of raw $\mathsf{f}$-cube terms. -/
  @[expose] def sizeList : List RawTerm → ℕ
    | [] => 0
    | a :: as => a.size + sizeList as
end

/-- `@[simp]` size of `sort`. -/
@[simp]
lemma size_sort (s : CubeSort) : (sort s).size = 1 := rfl

/-- `@[simp]` size of `var`. -/
@[simp]
lemma size_var (v : Var) : (var v).size = 1 := rfl

/-- `@[simp]` size of `bind`. -/
@[simp]
lemma size_bind (b : Binder) (x : Var) (ρ : List RawTerm) (A B : RawTerm) :
    (bind b x ρ A B).size = 1 + sizeList ρ + A.size + B.size := rfl

/-- `@[simp]` size of `app`. -/
@[simp]
lemma size_app (A B : RawTerm) : (app A B).size = 1 + A.size + B.size := rfl

/-- `@[simp]` size of empty list. -/
@[simp]
lemma sizeList_nil : sizeList [] = 0 := rfl

/-- `@[simp]` size of list cons. -/
@[simp]
lemma sizeList_cons (a : RawTerm) (as : List RawTerm) :
    sizeList (a :: as) = a.size + sizeList as := rfl

/-- Every raw term has strictly positive size. -/
lemma size_pos (t : RawTerm) : 0 < t.size := by
  cases t <;> simp <;> omega

/-- Every member of a restriction list has size at most `sizeList ρ`. -/
lemma size_le_sizeList_of_mem {a : RawTerm} {ρ : List RawTerm} (ha : a ∈ ρ) :
    a.size ≤ sizeList ρ := by
  induction ρ with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · simp
    · have := ih hmem; simp; omega

/-- Every member of `ρ` has size strictly smaller than `bind b x ρ A B`. -/
lemma size_lt_bind_of_mem {b : Binder} {x : Var} {ρ : List RawTerm} {A B a : RawTerm}
    (ha : a ∈ ρ) : a.size < (bind b x ρ A B).size := by
  have := size_le_sizeList_of_mem ha
  simp; omega

/-- Strong structural induction on `RawTerm` via `size`. -/
@[elab_as_elim]
lemma recOn_strong {motive : RawTerm → Prop}
    (hsort : ∀ s, motive (.sort s))
    (hvar : ∀ v, motive (.var v))
    (hbind : ∀ b x ρ A B, (∀ a ∈ ρ, motive a) → motive A → motive B → motive (.bind b x ρ A B))
    (happ : ∀ A B, motive A → motive B → motive (.app A B))
    (t : RawTerm) : motive t := by
  have aux : ∀ n (e : RawTerm), e.size ≤ n → motive e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro e hsz
      cases e with
      | sort s => exact hsort s
      | var v => exact hvar v
      | bind b x ρ A B =>
        simp only [size_bind] at hsz
        refine hbind b x ρ A B (fun a ha ↦ ?_) (ih _ (by omega) A (Nat.le_refl _))
          (ih _ (by omega) B (Nat.le_refl _))
        have hlt : a.size < n := lt_of_le_of_lt (size_le_sizeList_of_mem ha) (by omega)
        exact ih _ hlt a (Nat.le_refl _)
      | app A B =>
        simp only [size_app] at hsz
        exact happ A B (ih _ (by omega) A (Nat.le_refl _)) (ih _ (by omega) B (Nat.le_refl _))
  exact aux t.size t (Nat.le_refl _)

/-- Degree $\sharp(B) \in \{0, 1, 2, 3\}$ of a raw term. -/
@[expose] def sharp : RawTerm → ℕ
  | .sort s => s.sharp
  | .var v => v.sort.sharp - 2
  | .bind _ _ _ _ B => B.sharp
  | .app A _ => A.sharp

/-- `@[simp]` degree of `sort`. -/
@[simp]
lemma sharp_sort (s : CubeSort) : (sort s).sharp = s.sharp := rfl

/-- `@[simp]` degree of `var`. -/
@[simp]
lemma sharp_var (v : Var) : (var v).sharp = v.sort.sharp - 2 := rfl

/-- `@[simp]` degree of `bind`. -/
@[simp]
lemma sharp_bind (b : Binder) (x : Var) (ρ : List RawTerm) (A B : RawTerm) :
    (bind b x ρ A B).sharp = B.sharp := rfl

/-- `@[simp]` degree of `app`. -/
@[simp]
lemma sharp_app (A B : RawTerm) : (app A B).sharp = A.sharp := rfl

/-- List of free variables of a raw $\mathsf{f}$-cube term. -/
@[expose] def freeVars : RawTerm → List Var
  | .sort _ => []
  | .var v => [v]
  | .bind _ x ρ A B => (ρ.map freeVars).flatten ++ A.freeVars ++ B.freeVars.filter (· != x)
  | .app A B => A.freeVars ++ B.freeVars

/-- `@[simp]` free variables of `sort`. -/
@[simp]
lemma freeVars_sort (s : CubeSort) : (sort s).freeVars = [] := by rw [freeVars]

/-- `@[simp]` free variables of `var`. -/
@[simp]
lemma freeVars_var (v : Var) : (var v).freeVars = [v] := by rw [freeVars]

/-- `@[simp]` free variables of `bind`. -/
@[simp]
lemma freeVars_bind (b : Binder) (x : Var) (ρ : List RawTerm) (A B : RawTerm) :
    (bind b x ρ A B).freeVars =
      (ρ.map freeVars).flatten ++ A.freeVars ++ B.freeVars.filter (· != x) := by
  rw [freeVars]

/-- `@[simp]` free variables of `app`. -/
@[simp]
lemma freeVars_app (A B : RawTerm) :
    (app A B).freeVars = A.freeVars ++ B.freeVars := by rw [freeVars]

/-- Membership characterization for `freeVars` of `bind`. -/
lemma mem_freeVars_bind_iff {b : Binder} {x u : Var} {ρ : List RawTerm} {A B : RawTerm} :
    u ∈ (bind b x ρ A B).freeVars ↔
      (∃ a ∈ ρ, u ∈ a.freeVars) ∨ u ∈ A.freeVars ∨ (u ∈ B.freeVars ∧ u ≠ x) := by
  simp only [freeVars_bind, List.mem_append, List.mem_flatten, List.mem_map, List.mem_filter,
    bne_iff_ne, ne_eq, or_assoc]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, hua⟩ | huA | hB)
    · exact Or.inl ⟨a, ha, hua⟩
    · exact Or.inr (Or.inl huA)
    · exact Or.inr (Or.inr hB)
  · rintro (⟨a, ha, hua⟩ | huA | hB)
    · exact Or.inl ⟨a.freeVars, ⟨a, ha, rfl⟩, hua⟩
    · exact Or.inr (Or.inl huA)
    · exact Or.inr (Or.inr hB)

/-- Apply a sort-preserving variable permutation `π` to a raw $\mathsf{f}$-cube term. -/
@[expose] def perm (π : VarPerm) : RawTerm → RawTerm
  | .sort s => .sort s
  | .var v => .var (π.apply v)
  | .bind b x ρ A B =>
    .bind b (π.apply x) (ρ.attach.map fun ⟨a, _⟩ ↦ a.perm π) (A.perm π) (B.perm π)
  | .app A B => .app (A.perm π) (B.perm π)
termination_by t => t.size
decreasing_by
  all_goals first
    | exact size_lt_bind_of_mem ‹_›
    | (simp only [size_bind, size_app]; omega)

/-- `@[simp]` permutation of `sort`. -/
@[simp]
lemma perm_sort (π : VarPerm) (s : CubeSort) : (sort s).perm π = sort s := by rw [perm]

/-- `@[simp]` permutation of `var`. -/
@[simp]
lemma perm_var (π : VarPerm) (v : Var) : (var v).perm π = var (π.apply v) := by rw [perm]

/-- `@[simp]` permutation of `bind`. -/
@[simp]
lemma perm_bind (π : VarPerm) (b : Binder) (x : Var) (ρ : List RawTerm) (A B : RawTerm) :
    (bind b x ρ A B).perm π =
      bind b (π.apply x) (ρ.map (perm π)) (A.perm π) (B.perm π) := by
  rw [perm]
  congr 1
  induction ρ with
  | nil => rfl
  | cons a as _ => simp [List.attach]

/-- `@[simp]` permutation of `app`. -/
@[simp]
lemma perm_app (π : VarPerm) (A B : RawTerm) :
    (app A B).perm π = app (A.perm π) (B.perm π) := by rw [perm]

/-- Permutation by `VarPerm.refl` is the identity. -/
@[simp]
lemma perm_refl (t : RawTerm) : t.perm VarPerm.refl = t := by
  induction t using recOn_strong with
  | hsort _ => simp
  | hvar _ => simp
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [perm_bind, VarPerm.apply_refl, ihA, ihB]
    congr 1
    rw [List.map_congr_left ihρ]
    simp
  | happ _ _ ihA ihB => simp [ihA, ihB]

/-- Composition of permutations on `RawTerm`. -/
lemma perm_comp (π₁ π₂ : VarPerm) (t : RawTerm) :
    t.perm (π₁.comp π₂) = (t.perm π₂).perm π₁ := by
  induction t using recOn_strong with
  | hsort _ => simp
  | hvar _ => simp
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [perm_bind, VarPerm.apply_comp, ihA, ihB, List.map_map]
    congr 1
    exact List.map_congr_left fun a ha ↦ ihρ a ha
  | happ _ _ ihA ihB => simp [ihA, ihB]

/-- Permutation preserves `sharp`. -/
@[simp]
lemma sharp_perm (π : VarPerm) (t : RawTerm) : (t.perm π).sharp = t.sharp := by
  induction t using recOn_strong with
  | hsort _ => simp
  | hvar _ => simp
  | hbind _ _ _ _ _ _ _ ihB => simpa using ihB
  | happ _ _ ihA _ => simpa using ihA

/-- Permutation preserves `size`. -/
@[simp]
lemma size_perm (π : VarPerm) (t : RawTerm) : (t.perm π).size = t.size := by
  induction t using recOn_strong with
  | hsort _ => simp
  | hvar _ => simp
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [perm_bind, size_bind, ihA, ihB]
    have hs : sizeList (ρ.map (perm π)) = sizeList ρ := by
      induction ρ with
      | nil => rfl
      | cons a as ihas =>
        simp only [List.map_cons, sizeList_cons]
        rw [ihρ a List.mem_cons_self, ihas fun c hc ↦ ihρ c (List.mem_cons_of_mem _ hc)]
    rw [hs]
  | happ _ _ ihA ihB => simp [ihA, ihB]

/-- Free-variable membership under `VarPerm`. -/
@[simp]
lemma mem_freeVars_perm_iff (π : VarPerm) (t : RawTerm) (u : Var) :
    u ∈ (t.perm π).freeVars ↔ π.symm.apply u ∈ t.freeVars := by
  induction t using recOn_strong generalizing u with
  | hsort _ => simp
  | hvar v =>
    simp only [perm_var, freeVars_var, List.mem_singleton]
    exact eq_comm.trans ((π.apply_eq_iff_eq_symm_apply v u).trans eq_comm)
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [perm_bind, mem_freeVars_bind_iff, List.mem_map]
    constructor
    · rintro (⟨_, ⟨a, ha, rfl⟩, hua⟩ | huA | ⟨huB, hux⟩)
      · exact Or.inl ⟨a, ha, (ihρ a ha u).mp hua⟩
      · exact Or.inr (Or.inl ((ihA u).mp huA))
      · exact Or.inr (Or.inr ⟨(ihB u).mp huB, fun h ↦ hux (by rw [← h, VarPerm.apply_apply_symm])⟩)
    · rintro (⟨a, ha, hua⟩ | huA | ⟨huB, hux⟩)
      · exact Or.inl ⟨a.perm π, ⟨a, ha, rfl⟩, (ihρ a ha u).mpr hua⟩
      · exact Or.inr (Or.inl ((ihA u).mpr huA))
      · exact Or.inr (Or.inr ⟨(ihB u).mpr huB, fun h ↦ hux (by rw [h, VarPerm.apply_symm_apply])⟩)
  | happ A B ihA ihB =>
    simp [ihA u, ihB u]

/-- Swap two variables of the same sort in a `RawTerm`. -/
@[expose] def swapVar (x y : Var) (t : RawTerm) : RawTerm :=
  t.perm (VarPerm.swap x y)

/-- Definitional unfolding of `RawTerm.swapVar`. -/
lemma swapVar_def (x y : Var) (t : RawTerm) : swapVar x y t = t.perm (VarPerm.swap x y) := rfl

/-- `@[simp]` swapping a variable with itself is the identity. -/
@[simp]
lemma swapVar_self (x : Var) (t : RawTerm) : swapVar x x t = t := by
  simp only [swapVar, VarPerm.swap_self, perm_refl]

/-- `@[simp]` degree of `swapVar`. -/
@[simp]
lemma sharp_swapVar (x y : Var) (t : RawTerm) : (swapVar x y t).sharp = t.sharp :=
  sharp_perm _ t

/-- `@[simp]` size of `swapVar`. -/
@[simp]
lemma size_swapVar (x y : Var) (t : RawTerm) : (swapVar x y t).size = t.size :=
  size_perm _ t

/-- `@[simp]` free variables under `swapVar`. -/
@[simp]
lemma mem_freeVars_swapVar_iff (x y : Var) (t : RawTerm) (u : Var) :
    u ∈ (swapVar x y t).freeVars ↔ (VarPerm.swap x y).apply u ∈ t.freeVars := by
  simp only [swapVar, mem_freeVars_perm_iff, VarPerm.swap_symm]

/-- `@[simp]` swapping in `sort`. -/
@[simp]
lemma swapVar_sort (x y : Var) (s : CubeSort) :
    swapVar x y (.sort s) = .sort s :=
  perm_sort _ s

/-- `@[simp]` swapping in `var`. -/
@[simp]
lemma swapVar_var (x y v : Var) :
    swapVar x y (.var v) = .var ((VarPerm.swap x y).apply v) :=
  perm_var _ v

/-- `@[simp]` swapping in `bind`. -/
@[simp]
lemma swapVar_bind (x y : Var) (b : Binder) (z : Var) (ρ : List RawTerm) (A B : RawTerm) :
    swapVar x y (.bind b z ρ A B) =
      .bind b ((VarPerm.swap x y).apply z) (ρ.map (swapVar x y))
        (swapVar x y A) (swapVar x y B) :=
  perm_bind _ b z ρ A B

/-- `@[simp]` swapping in `app`. -/
@[simp]
lemma swapVar_app (x y : Var) (A B : RawTerm) :
    swapVar x y (.app A B) = .app (swapVar x y A) (swapVar x y B) :=
  perm_app _ A B

/-- `@[simp]` swapping is involutive on `RawTerm`. -/
@[simp]
lemma swapVar_involutive (x y : Var) (t : RawTerm) :
    swapVar x y (swapVar x y t) = t := by
  simp only [swapVar, ← perm_comp, VarPerm.swap_comp_self, perm_refl]

end RawTerm

mutual
  /-- Cofinite $\alpha$-equivalence on `RawTerm`, comparing finite-list restrictions as sets up
  to $\alpha$-equivalence. -/
  inductive AlphaEq : RawTerm → RawTerm → Prop
    /-- Same sort constant. -/
    | sort (s : CubeSort) : AlphaEq (.sort s) (.sort s)
    /-- Same free variable. -/
    | var (v : Var) : AlphaEq (.var v) (.var v)
    /-- Congruent application. -/
    | app {M₁ M₂ N₁ N₂ : RawTerm} :
        AlphaEq M₁ M₂ → AlphaEq N₁ N₂ → AlphaEq (.app M₁ N₁) (.app M₂ N₂)
    /-- Cofinitely $\alpha$-equivalent binding with set-equivalent restrictions. -/
    | bind {b : Binder} {x₁ x₂ : Var} {ρ₁ ρ₂ : List RawTerm} {A₁ A₂ B₁ B₂ : RawTerm}
        (L : List ℕ) :
        x₁.sort = x₂.sort →
        AlphaEqSub ρ₁ ρ₂ →
        AlphaEqSub ρ₂ ρ₁ →
        AlphaEq A₁ A₂ →
        (∀ z ∉ L, AlphaEq (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁)
          (RawTerm.swapVar x₂ (Var.mk x₂.sort z) B₂)) →
        AlphaEq (.bind b x₁ ρ₁ A₁ B₁) (.bind b x₂ ρ₂ A₂ B₂)

  /-- Mutual helper: every element of `ρ₁` is `AlphaEq` to some element of `ρ₂`. -/
  inductive AlphaEqSub : List RawTerm → List RawTerm → Prop
    /-- Empty list is contained in any list. -/
    | nil (ρ₂ : List RawTerm) : AlphaEqSub [] ρ₂
    /-- Cons step picking a witness `b ∈ ρ₂`. -/
    | cons {a : RawTerm} {as ρ₂ : List RawTerm} {b : RawTerm} :
        b ∈ ρ₂ → AlphaEq a b → AlphaEqSub as ρ₂ → AlphaEqSub (a :: as) ρ₂
end

/-- Equivalence between `AlphaEqSub ρ₁ ρ₂` and `∀ a ∈ ρ₁, ∃ b ∈ ρ₂, AlphaEq a b`. -/
lemma alphaEqSub_iff {ρ₁ ρ₂ : List RawTerm} :
    AlphaEqSub ρ₁ ρ₂ ↔ ∀ a ∈ ρ₁, ∃ b ∈ ρ₂, AlphaEq a b := by
  induction ρ₁ with
  | nil => exact ⟨(fun _ _ hx ↦ by cases hx), fun _ ↦ AlphaEqSub.nil _⟩
  | cons a as ih =>
    constructor
    · intro h x hx
      cases h with
      | cons hb hab hrest =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨_, hb, hab⟩
        · exact ih.mp hrest x hmem
    · intro h
      rcases h a List.mem_cons_self with ⟨b, hb, hab⟩
      exact AlphaEqSub.cons hb hab (ih.mpr fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

namespace AlphaEq

private lemma perm_swap_comm (π : VarPerm) (x : Var) (z : ℕ) (B : RawTerm) :
    RawTerm.swapVar (π.apply x) (Var.mk (π.apply x).sort z) (B.perm π) =
      (RawTerm.swapVar x (Var.mk x.sort ((π.symm.apply (Var.mk x.sort z)).idx)) B).perm π := by
  simp only [RawTerm.swapVar, ← RawTerm.perm_comp]
  congr 1
  exact VarPerm.comp_swap_fresh π x z

private theorem perm_aux (n : ℕ) :
    ∀ M N : RawTerm, M.size + N.size ≤ n → AlphaEq M N →
      ∀ π : VarPerm, AlphaEq (M.perm π) (N.perm π) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h π
    cases h with
    | sort s => simp only [RawTerm.perm_sort]; exact .sort s
    | var v => simp only [RawTerm.perm_var]; exact .var (π.apply v)
    | @app M₁ M₂ N₁ N₂ hM hN =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.perm_app]
      exact .app (ih (M₁.size + M₂.size) (by omega) M₁ M₂ (Nat.le_refl _) hM π)
        (ih (N₁.size + N₂.size) (by omega) N₁ N₂ (Nat.le_refl _) hN π)
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      simp only [RawTerm.perm_bind]
      let L' : List ℕ := L.map fun k ↦ (π.apply (Var.mk x₁.sort k)).idx
      refine .bind L' (by simpa using hs) (alphaEqSub_iff.mpr ?_) (alphaEqSub_iff.mpr ?_)
        (ih (A₁.size + A₂.size) (by omega) A₁ A₂ (Nat.le_refl _) hA π) ?_
      · intro a' ha'
        rw [List.mem_map] at ha'
        rcases ha' with ⟨a, ha, rfl⟩
        rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨b', hb', hab⟩
        have hlt : a.size + b'.size < n := by
          have ha' := RawTerm.size_le_sizeList_of_mem ha
          have hb'' := RawTerm.size_le_sizeList_of_mem hb'
          omega
        exact ⟨b'.perm π, List.mem_map.mpr ⟨b', hb', rfl⟩,
          ih _ hlt a b' (Nat.le_refl _) hab π⟩
      · intro b'' hb''
        rw [List.mem_map] at hb''
        rcases hb'' with ⟨b', hb', rfl⟩
        rcases alphaEqSub_iff.mp hρ₂ b' hb' with ⟨a, ha, hab⟩
        have hlt : b'.size + a.size < n := by
          have ha' := RawTerm.size_le_sizeList_of_mem ha
          have hb'' := RawTerm.size_le_sizeList_of_mem hb'
          omega
        exact ⟨a.perm π, List.mem_map.mpr ⟨a, ha, rfl⟩,
          ih _ hlt b' a (Nat.le_refl _) hab π⟩
      · intro z hz
        let z' : ℕ := (π.symm.apply (Var.mk x₁.sort z)).idx
        have hz' : z' ∉ L := by
          intro hmem
          apply hz
          refine List.mem_map.mpr ⟨z', hmem, ?_⟩
          have hmk : Var.mk x₁.sort z' = π.symm.apply (Var.mk x₁.sort z) := by
            rw [← Var.mk_sort_idx (π.symm.apply (Var.mk x₁.sort z))]
            simp [z']
          rw [hmk, VarPerm.apply_apply_symm, Var.idx_mk]
        have hstep := ih ((RawTerm.swapVar x₁ (Var.mk x₁.sort z') B₁).size +
            (RawTerm.swapVar x₂ (Var.mk x₂.sort z') B₂).size)
          (by simp; omega) _ _ (Nat.le_refl _) (hB z' hz') π
        rw [perm_swap_comm π x₁ z B₁]
        have heq : RawTerm.swapVar (π.apply x₂) (Var.mk (π.apply x₂).sort z) (B₂.perm π) =
            (RawTerm.swapVar x₂ (Var.mk x₂.sort z') B₂).perm π := by
          have := perm_swap_comm π x₂ z B₂
          simpa [z', hs] using this
        rw [heq]
        exact hstep

/-- `AlphaEq` is preserved by any sort-preserving variable permutation. -/
theorem perm {M N : RawTerm} (π : VarPerm) (h : AlphaEq M N) :
    AlphaEq (M.perm π) (N.perm π) :=
  perm_aux (M.size + N.size) M N (Nat.le_refl _) h π

/-- `AlphaEq` is preserved by `RawTerm.swapVar`. -/
theorem swapVar_congr {M N : RawTerm} (x y : Var) (h : AlphaEq M N) :
    AlphaEq (RawTerm.swapVar x y M) (RawTerm.swapVar x y N) :=
  perm (VarPerm.swap x y) h

/-- `AlphaEq` is reflexive. -/
@[refl]
theorem refl (M : RawTerm) : AlphaEq M M := by
  induction M using RawTerm.recOn_strong with
  | hsort s => exact .sort s
  | hvar v => exact .var v
  | happ _ _ ihA ihB => exact .app ihA ihB
  | hbind b x ρ A B ihρ ihA ihB =>
    refine .bind [] rfl (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, ihρ a ha⟩)
      (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, ihρ a ha⟩) ihA
      fun z _ ↦ swapVar_congr x (Var.mk x.sort z) ihB

private theorem symm_aux (n : ℕ) :
    ∀ M N : RawTerm, M.size ≤ n → AlphaEq M N → AlphaEq N M := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | sort s => exact .sort s
    | var v => exact .var v
    | @app M₁ M₂ N₁ N₂ hM hN =>
      simp only [RawTerm.size_app] at hsz
      exact .app (ih M₁.size (by omega) M₁ M₂ (Nat.le_refl _) hM)
        (ih N₁.size (by omega) N₁ N₂ (Nat.le_refl _) hN)
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      exact .bind L hs.symm hρ₂ hρ₁
        (ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA) fun z hz ↦
          ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
            (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)

/-- `AlphaEq` is symmetric. -/
@[symm]
theorem symm {M N : RawTerm} (h : AlphaEq M N) : AlphaEq N M :=
  symm_aux M.size M N (Nat.le_refl _) h

private theorem trans_aux (n : ℕ) :
    ∀ M₁ M₂ M₃ : RawTerm, M₁.size + M₂.size + M₃.size ≤ n →
      AlphaEq M₁ M₂ → AlphaEq M₂ M₃ → AlphaEq M₁ M₃ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ M₃ hsz h₁ h₂
    cases h₁ with
    | sort s => cases h₂; exact .sort s
    | var v => cases h₂; exact .var v
    | @app A₁ A₂ B₁ B₂ hM₁ hN₁ =>
      cases h₂ with
      | @app _ A₃ _ B₃ hM₂ hN₂ =>
        simp only [RawTerm.size_app] at hsz
        exact .app (ih (A₁.size + A₂.size + A₃.size) (by omega) A₁ A₂ A₃ (Nat.le_refl _) hM₁ hM₂)
          (ih (B₁.size + B₂.size + B₃.size) (by omega) B₁ B₂ B₃ (Nat.le_refl _) hN₁ hN₂)
    | @bind b₁ x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L₁ hs₁ hρ₁f hρ₁b hA₁ hB₁ =>
      cases h₂ with
      | @bind _ _ x₃ _ ρ₃ _ A₃ _ B₃ L₂ hs₂ hρ₂f hρ₂b hA₂ hB₂ =>
        simp only [RawTerm.size_bind] at hsz
        refine .bind (L₁ ++ L₂) (hs₁.trans hs₂) (alphaEqSub_iff.mpr ?_) (alphaEqSub_iff.mpr ?_)
          (ih (A₁.size + A₂.size + A₃.size) (by omega) A₁ A₂ A₃ (Nat.le_refl _) hA₁ hA₂)
          fun z hz ↦ ?_
        · intro a ha
          rcases alphaEqSub_iff.mp hρ₁f a ha with ⟨b', hb', hab⟩
          rcases alphaEqSub_iff.mp hρ₂f b' hb' with ⟨c, hc, hbc⟩
          have hlt : a.size + b'.size + c.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            have hc' := RawTerm.size_le_sizeList_of_mem hc
            omega
          exact ⟨c, hc, ih _ hlt a b' c (Nat.le_refl _) hab hbc⟩
        · intro c hc
          rcases alphaEqSub_iff.mp hρ₂b c hc with ⟨b', hb', hcb⟩
          rcases alphaEqSub_iff.mp hρ₁b b' hb' with ⟨a, ha, hba⟩
          have hlt : c.size + b'.size + a.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            have hc' := RawTerm.size_le_sizeList_of_mem hc
            omega
          exact ⟨a, ha, ih _ hlt c b' a (Nat.le_refl _) hcb hba⟩
        · have hz₁ : z ∉ L₁ := fun hm ↦ hz (List.mem_append_left L₂ hm)
          have hz₂ : z ∉ L₂ := fun hm ↦ hz (List.mem_append_right L₁ hm)
          exact ih ((RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size +
              (RawTerm.swapVar x₂ (Var.mk x₂.sort z) B₂).size +
              (RawTerm.swapVar x₃ (Var.mk x₃.sort z) B₃).size)
            (by simp; omega) _ _ _ (Nat.le_refl _) (hB₁ z hz₁) (hB₂ z hz₂)

/-- `AlphaEq` is transitive. -/
@[trans]
theorem trans {M₁ M₂ M₃ : RawTerm} (h₁ : AlphaEq M₁ M₂) (h₂ : AlphaEq M₂ M₃) :
    AlphaEq M₁ M₃ :=
  trans_aux (M₁.size + M₂.size + M₃.size) M₁ M₂ M₃ (Nat.le_refl _) h₁ h₂

/-- `AlphaEq` is an equivalence relation on `RawTerm`. -/
theorem equivalence : Equivalence AlphaEq :=
  ⟨refl, symm, trans⟩

/-- `Setoid` instance on `RawTerm` given by `AlphaEq`. -/
@[expose] def setoid : Setoid RawTerm :=
  ⟨AlphaEq, equivalence⟩

/-- `AlphaEq` preserves degree $\sharp$. -/
theorem sharp_eq {M N : RawTerm} (h : AlphaEq M N) : M.sharp = N.sharp := by
  have aux : ∀ n (M N : RawTerm), M.size ≤ n → AlphaEq M N → M.sharp = N.sharp := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M N hsz h
      cases h with
      | sort _ | var _ => rfl
      | @app M₁ M₂ N₁ N₂ hM _ =>
        simp only [RawTerm.size_app] at hsz
        exact ih M₁.size (by omega) M₁ M₂ (Nat.le_refl _) hM
      | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L _ _ _ _ hB =>
        simp only [RawTerm.size_bind] at hsz
        obtain ⟨z, hz⟩ := exists_fresh_nat L
        have hs := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
          (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
        simpa using hs
  exact aux M.size M N (Nat.le_refl _) h

private lemma swapVar_apply_same_eq_fresh (x : Var) (w : ℕ) :
    (VarPerm.swap x (Var.mk x.sort w)).apply x = Var.mk x.sort w :=
  VarPerm.swap_apply_left (Var.sort_mk x.sort w).symm

private lemma swapVar_apply_same_ne {x u : Var} {w : ℕ}
    (hux : u ≠ x) (huw : u.idx ≠ w) :
    (VarPerm.swap x (Var.mk x.sort w)).apply u = u := by
  refine VarPerm.swap_apply_of_ne hux fun h ↦ huw ?_
  simpa using congrArg Var.idx h

private lemma swapVar_apply_diff_sort {x u : Var} (w : ℕ) (hus : u.sort ≠ x.sort) :
    (VarPerm.swap x (Var.mk x.sort w)).apply u = u :=
  VarPerm.swap_apply_ne_sort hus

private theorem freeVar_iff_binder {x₁ x₂ : Var} {B₁ B₂ : RawTerm} {L : List ℕ}
    (hs : x₁.sort = x₂.sort)
    (ihB : ∀ z ∉ L, ∀ u,
      u ∈ (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).freeVars ↔
      u ∈ (RawTerm.swapVar x₂ (Var.mk x₂.sort z) B₂).freeVars)
    (u : Var) :
    (u ∈ B₁.freeVars ∧ u ≠ x₁) ↔ (u ∈ B₂.freeVars ∧ u ≠ x₂) := by
  let avoided := u.idx :: x₁.idx :: x₂.idx ::
    ((B₁.freeVars.map Var.idx) ++ (B₂.freeVars.map Var.idx) ++ L)
  obtain ⟨w, hw⟩ := exists_fresh_nat avoided
  have hwu : u.idx ≠ w := fun h ↦ hw (by simp [avoided, h])
  have hwB₁ : Var.mk x₁.sort w ∉ B₁.freeVars := by
    intro hmem; apply hw
    have : w ∈ B₁.freeVars.map Var.idx := List.mem_map.mpr ⟨_, hmem, by simp⟩
    simp [avoided, this]
  have hwB₂ : Var.mk x₁.sort w ∉ B₂.freeVars := by
    intro hmem; apply hw
    have : w ∈ B₂.freeVars.map Var.idx := List.mem_map.mpr ⟨_, hmem, by simp⟩
    simp [avoided, this]
  have hwL : w ∉ L := fun h ↦ hw (by simp [avoided, h])
  have hsw := ihB w hwL u
  simp only [RawTerm.mem_freeVars_swapVar_iff] at hsw
  by_cases hus : u.sort = x₁.sort
  · by_cases hux₁ : u = x₁ <;> by_cases hux₂ : u = x₂
    · subst hux₁; subst hux₂; simp
    · subst hux₁
      simp only [ne_eq, not_true_eq_false, and_false, hux₂, not_false_eq_true, and_true,
        false_iff]
      intro hB₂
      rw [swapVar_apply_same_eq_fresh u w,
        swapVar_apply_same_ne hux₂ hwu] at hsw
      exact hwB₁ (hsw.mpr hB₂)
    · subst hux₂
      simp only [ne_eq, hux₁, not_false_eq_true, and_true, not_true_eq_false, and_false,
        iff_false]
      intro hB₁
      rw [swapVar_apply_same_ne hux₁ hwu,
        swapVar_apply_same_eq_fresh u w] at hsw
      exact hwB₂ (hs ▸ hsw.mp hB₁)
    · rw [swapVar_apply_same_ne hux₁ hwu, swapVar_apply_same_ne hux₂ hwu] at hsw
      simp [hux₁, hux₂, hsw]
  · have hux₁ : u ≠ x₁ := fun h ↦ hus (by rw [h])
    have hux₂ : u ≠ x₂ := fun h ↦ hus (by rw [h, hs])
    rw [swapVar_apply_diff_sort w hus, swapVar_apply_diff_sort w (hs ▸ hus)] at hsw
    simp [hux₁, hux₂, hsw]

private theorem mem_freeVars_iff_aux (n : ℕ) :
    ∀ M N : RawTerm, M.size + N.size ≤ n → AlphaEq M N →
      ∀ u : Var, u ∈ M.freeVars ↔ u ∈ N.freeVars := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h u
    cases h with
    | sort _ | var _ => exact Iff.rfl
    | @app M₁ M₂ N₁ N₂ hM hN =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.freeVars_app, List.mem_append,
        ih (M₁.size + M₂.size) (by omega) M₁ M₂ (Nat.le_refl _) hM u,
        ih (N₁.size + N₂.size) (by omega) N₁ N₂ (Nat.le_refl _) hN u]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      simp only [RawTerm.mem_freeVars_bind_iff]
      have hρ_iff : (∃ a ∈ ρ₁, u ∈ a.freeVars) ↔ (∃ b' ∈ ρ₂, u ∈ b'.freeVars) := by
        constructor
        · rintro ⟨a, ha, hua⟩
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨b', hb', hab⟩
          have hlt : a.size + b'.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            omega
          exact ⟨b', hb', (ih _ hlt a b' (Nat.le_refl _) hab u).mp hua⟩
        · rintro ⟨b', hb', hub⟩
          rcases alphaEqSub_iff.mp hρ₂ b' hb' with ⟨a, ha, hab⟩
          have hlt : b'.size + a.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            omega
          exact ⟨a, ha, (ih _ hlt b' a (Nat.le_refl _) hab u).mp hub⟩
      have hA_iff := ih (A₁.size + A₂.size) (by omega) A₁ A₂ (Nat.le_refl _) hA u
      have hB_iff := freeVar_iff_binder (L := L) hs (fun z hz v ↦
        ih ((RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size +
            (RawTerm.swapVar x₂ (Var.mk x₂.sort z) B₂).size)
          (by simp; omega) _ _ (Nat.le_refl _) (hB z hz) v) u
      rw [hρ_iff, hA_iff, hB_iff]

/-- `AlphaEq` preserves free-variable membership. -/
theorem mem_freeVars_iff {M N : RawTerm} (h : AlphaEq M N) (u : Var) :
    u ∈ M.freeVars ↔ u ∈ N.freeVars :=
  mem_freeVars_iff_aux (M.size + N.size) M N (Nat.le_refl _) h u

/-- Permutations agreeing on free variables of `t` yield `AlphaEq`-equivalent results. -/
theorem perm_of_eqOn_freeVars {t : RawTerm} {π₁ π₂ : VarPerm}
    (h : ∀ v ∈ t.freeVars, π₁.apply v = π₂.apply v) :
    AlphaEq (t.perm π₁) (t.perm π₂) := by
  induction t using RawTerm.recOn_strong generalizing π₁ π₂ with
  | hsort s => simp only [RawTerm.perm_sort]; exact .sort s
  | hvar v =>
    simp only [RawTerm.perm_var]
    rw [h v (by simp)]
  | happ A B ihA ihB =>
    simp only [RawTerm.perm_app]
    exact .app (ihA fun v hv ↦ h v (by simp [hv])) (ihB fun v hv ↦ h v (by simp [hv]))
  | @hbind b y ρ A B ihρ ihA ihB =>
    simp only [RawTerm.perm_bind]
    let L : List ℕ :=
      (B.freeVars.map fun v ↦ (π₁.apply v).idx) ++
      (B.freeVars.map fun v ↦ (π₂.apply v).idx) ++
      [(π₁.apply y).idx, (π₂.apply y).idx]
    refine .bind L (by simp) (alphaEqSub_iff.mpr ?_) (alphaEqSub_iff.mpr ?_)
      (ihA fun v hv ↦ h v (by simp [hv])) fun z hz ↦ ?_
    · intro a' ha'
      rw [List.mem_map] at ha'
      rcases ha' with ⟨a, ha, rfl⟩
      refine ⟨a.perm π₂, List.mem_map.mpr ⟨a, ha, rfl⟩, ihρ a ha fun v hv ↦ h v ?_⟩
      exact RawTerm.mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, hv⟩)
    · intro a' ha'
      rw [List.mem_map] at ha'
      rcases ha' with ⟨a, ha, rfl⟩
      refine ⟨a.perm π₁, List.mem_map.mpr ⟨a, ha, rfl⟩, ihρ a ha fun v hv ↦ (h v ?_).symm⟩
      exact RawTerm.mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, hv⟩)
    · simp only [RawTerm.swapVar, ← RawTerm.perm_comp]
      refine ihB fun u hu ↦ ?_
      simp only [VarPerm.apply_comp]
      by_cases huy : u = y
      · subst huy
        rw [swapVar_apply_same_eq_fresh, swapVar_apply_same_eq_fresh,
          VarPerm.sort_apply, VarPerm.sort_apply]
      · have hu_fv : u ∈ (RawTerm.bind b y ρ A B).freeVars :=
          RawTerm.mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨hu, huy⟩))
        have hpeq := h u hu_fv
        by_cases hus : u.sort = y.sort
        · have h1 : π₁.apply u ≠ π₁.apply y := by simp [huy]
          have h2 : π₂.apply u ≠ π₂.apply y := by simp [huy]
          have hz1 : (π₁.apply u).idx ≠ z := by
            intro hi
            apply hz
            simp only [L, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl ⟨u, hu, hi⟩)
          have hz2 : (π₂.apply u).idx ≠ z := by
            intro hi
            apply hz
            simp only [L, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨u, hu, hi⟩)
          rw [swapVar_apply_same_ne h1 hz1, swapVar_apply_same_ne h2 hz2, hpeq]
        · have hs1 : (π₁.apply u).sort ≠ (π₁.apply y).sort := by simp [hus]
          have hs2 : (π₂.apply u).sort ≠ (π₂.apply y).sort := by simp [hus]
          rw [swapVar_apply_diff_sort z hs1, swapVar_apply_diff_sort z hs2, hpeq]

/-- $\alpha$-renaming of a `RawTerm` binder to a fresh (or equal) variable of the same sort. -/
theorem bind_swap (b : Binder) (x z : Var) (hs : z.sort = x.sort)
    (ρ : List RawTerm) (A B : RawTerm) (hz : z = x ∨ z ∉ B.freeVars) :
    AlphaEq (.bind b x ρ A B) (.bind b z ρ A (RawTerm.swapVar x z B)) := by
  by_cases hzx : z = x
  · subst hzx; simp only [RawTerm.swapVar_self]; exact refl _
  · have hnfv : z ∉ B.freeVars := hz.resolve_left hzx
    let L := x.idx :: z.idx :: B.freeVars.map Var.idx
    refine .bind L hs.symm (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, refl a⟩)
      (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, refl a⟩) (refl A) fun w hw ↦ ?_
    have hwB : Var.mk x.sort w ∉ B.freeVars := by
      intro hm; apply hw
      simp only [L, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨Var.mk x.sort w, hm, Var.idx_mk _ _⟩)
    simp only [RawTerm.swapVar, ← RawTerm.perm_comp]
    refine perm_of_eqOn_freeVars (t := B) (π₁ := VarPerm.swap x (Var.mk x.sort w))
      (π₂ := (VarPerm.swap z (Var.mk z.sort w)).comp (VarPerm.swap x z)) fun u hu ↦ ?_
    simp only [VarPerm.apply_comp]
    by_cases hus : u.sort = x.sort
    · have huz : u ≠ z := fun heq ↦ hnfv (heq ▸ hu)
      have huw : u.idx ≠ w := fun hi ↦ hwB (by
        have heq : u = Var.mk x.sort w :=
          Var.eq_of_sort_eq_of_idx_eq (hus.trans (Var.sort_mk x.sort w).symm) (by simpa using hi)
        exact heq ▸ hu)
      by_cases hux : u = x
      · subst hux
        rw [swapVar_apply_same_eq_fresh u w]
        rw [VarPerm.swap_apply_left hs.symm, swapVar_apply_same_eq_fresh z w, hs]
      · rw [swapVar_apply_same_ne hux huw,
          VarPerm.swap_apply_of_ne hux huz, swapVar_apply_same_ne huz huw]
    · have husz : u.sort ≠ z.sort := hs.symm ▸ hus
      rw [swapVar_apply_diff_sort w hus, VarPerm.swap_apply_ne_sort hus,
        swapVar_apply_diff_sort w husz]

end AlphaEq

end

end Papers.arxiv_2405_00440
