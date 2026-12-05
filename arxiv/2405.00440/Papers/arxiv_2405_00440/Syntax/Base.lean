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

public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Nat.Notation

/-!
# Core Sorts, Variables, Rule Sets, and Pure $\lambda$-Terms (`RawLTerm`)

This module defines the fundamental syntactic building blocks for the $\lambda$-cube and
$\mathsf{f}$-cube (`CubeSort`, `Var`, `Binder`, `Rule`, `RuleSet`, `VarPerm`, `freshNat`)
together with raw pure untyped $\lambda$-terms `RawLTerm` and cofinite $\alpha$-equivalence
`LAlphaEq`.

## Main declarations

- `Papers.arxiv_2405_00440.CubeSort`, `Papers.arxiv_2405_00440.Var`,
  `Papers.arxiv_2405_00440.Binder`, `Papers.arxiv_2405_00440.Rule`,
  `Papers.arxiv_2405_00440.RuleSet`: sorts ($*, \square$), two-sorted variable names,
  $\lambda/\Pi$ binders, and rule sets containing $(*, *)$.
- `Papers.arxiv_2405_00440.VarPerm`, `Papers.arxiv_2405_00440.freshNat`: sort-preserving
  variable permutations and canonical fresh-index generation.
- `Papers.arxiv_2405_00440.RawLTerm`, `Papers.arxiv_2405_00440.LAlphaEq`,
  `Papers.arxiv_2405_00440.LAlphaEq.equivalence`: raw pure $\lambda$-terms and cofinite
  $\alpha$-equivalence.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figures `fig:syntax` and `fig:syntaxintertype`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- The two sorts of the $\lambda$-cube and $\mathsf{f}$-cube: $*$ (types) and $\square$
(kinds). -/
inductive CubeSort : Type
  /-- The sort $*$ of types. -/
  | star : CubeSort
  /-- The sort $\square$ of kinds. -/
  | box : CubeSort
  deriving Repr, Inhabited, DecidableEq

namespace CubeSort

/-- Degree $\sharp(\varsigma)$ of a sort: $\sharp(*) = 2$ and $\sharp(\square) = 3$. -/
@[expose] def sharp : CubeSort → ℕ
  | .star => 2
  | .box => 3

/-- `@[simp]` evaluation of `CubeSort.sharp` at `*`. -/
@[simp]
lemma sharp_star : CubeSort.star.sharp = 2 := rfl

/-- `@[simp]` evaluation of `CubeSort.sharp` at `□`. -/
@[simp]
lemma sharp_box : CubeSort.box.sharp = 3 := rfl

end CubeSort

/-- `CubeSort` is nontrivial since $*$ and $\square$ are distinct. -/
theorem CubeSort.instNontrivial : Nontrivial CubeSort :=
  ⟨⟨.star, .box, fun h ↦ by cases h⟩⟩

attribute [scoped instance] CubeSort.instNontrivial

/-- Two disjoint name classes of variables: $\mathrm{Variable}^*$ (`Var.star`) and
$\mathrm{Variable}^\square$ (`Var.box`), each indexed by $\mathbb{N}$. -/
inductive Var : Type
  /-- Term-level variable $x^* \in \mathrm{Variable}^* = \mathrm{LVariable}$. -/
  | star : ℕ → Var
  /-- Type/constructor-level variable $x^\square \in \mathrm{Variable}^\square$. -/
  | box : ℕ → Var
  deriving Repr, Inhabited, DecidableEq

namespace Var

/-- The sort superscript $\varsigma$ of a variable $x^\varsigma$. -/
@[expose] def sort : Var → CubeSort
  | .star _ => .star
  | .box _ => .box

/-- `@[simp]` evaluation of `Var.sort` on `.star`. -/
@[simp]
lemma sort_star (n : ℕ) : (Var.star n).sort = .star := rfl

/-- `@[simp]` evaluation of `Var.sort` on `.box`. -/
@[simp]
lemma sort_box (n : ℕ) : (Var.box n).sort = .box := rfl

/-- Numeric identifier of a variable within its sort class. -/
@[expose] def idx : Var → ℕ
  | .star n => n
  | .box n => n

/-- `@[simp]` evaluation of `Var.idx` on `.star`. -/
@[simp]
lemma idx_star (n : ℕ) : (Var.star n).idx = n := rfl

/-- `@[simp]` evaluation of `Var.idx` on `.box`. -/
@[simp]
lemma idx_box (n : ℕ) : (Var.box n).idx = n := rfl

/-- Construct a variable from a sort $\varsigma$ and numeric identifier $n$. -/
@[expose] def mk (s : CubeSort) (n : ℕ) : Var :=
  match s with
  | .star => .star n
  | .box => .box n

/-- `@[simp]` evaluation of `Var.mk` at `*`. -/
@[simp]
lemma mk_star (n : ℕ) : Var.mk .star n = .star n := rfl

/-- `@[simp]` evaluation of `Var.mk` at `□`. -/
@[simp]
lemma mk_box (n : ℕ) : Var.mk .box n = .box n := rfl

/-- `@[simp]` sort of `Var.mk s n`. -/
@[simp]
lemma sort_mk (s : CubeSort) (n : ℕ) : (Var.mk s n).sort = s := by
  cases s <;> rfl

/-- `@[simp]` index of `Var.mk s n`. -/
@[simp]
lemma idx_mk (s : CubeSort) (n : ℕ) : (Var.mk s n).idx = n := by
  cases s <;> rfl

/-- Reassembling a variable from its sort and index yields the original variable. -/
@[simp]
lemma mk_sort_idx (v : Var) : Var.mk v.sort v.idx = v := by
  cases v <;> rfl

/-- Injectivity of `Var.mk s` in the numeric index. -/
lemma mk_injective (s : CubeSort) : Function.Injective (Var.mk s) := by
  intro a b h
  have := congrArg idx h
  simpa using this

/-- `@[simp]` iff form of `Var.mk s a = Var.mk s b`. -/
@[simp]
lemma mk_inj {s : CubeSort} {a b : ℕ} : Var.mk s a = Var.mk s b ↔ a = b :=
  (mk_injective s).eq_iff

/-- Two variables with identical sort and index are equal. -/
lemma eq_of_sort_eq_of_idx_eq {u v : Var} (hs : u.sort = v.sort) (hi : u.idx = v.idx) :
    u = v := by
  rw [← mk_sort_idx u, ← mk_sort_idx v, hs, hi]

end Var

/-- `Var` is nontrivial. -/
theorem Var.instNontrivial : Nontrivial Var :=
  ⟨⟨.star 0, .box 0, fun h ↦ by cases h⟩⟩

attribute [scoped instance] Var.instNontrivial

/-- The binders $\pi \in \{\lambda, \Pi\}$ of the $\lambda$- and $\mathsf{f}$-cubes. -/
inductive Binder : Type
  /-- Abstraction binder $\lambda$. -/
  | lam : Binder
  /-- Dependent product binder $\Pi$. -/
  | pi : Binder
  deriving Repr, Inhabited, DecidableEq

/-- A PTS rule is a pair of sorts $(\varsigma, \varsigma')$. -/
abbrev Rule : Type := CubeSort × CubeSort

/-- A rule set $\mathbfit{R} \subseteq \mathrm{Sort} \times \mathrm{Sort}$ satisfying $(*, *) \in
\mathbfit{R}$. -/
@[ext]
structure RuleSet : Type where
  /-- Underlying set of sort pairs $(\varsigma, \varsigma')$. -/
  rules : Set Rule
  /-- Every cube rule set includes $(*, *)$. -/
  star_mem : (CubeSort.star, CubeSort.star) ∈ rules

/-- Membership instance for `Rule` in `RuleSet`. -/
scoped instance instMembershipRuleRuleSet : Membership Rule RuleSet :=
  ⟨fun R r ↦ r ∈ R.rules⟩

/-- Definitional unfolding of membership in a `RuleSet`. -/
lemma mem_ruleSet_def (R : RuleSet) (r : Rule) : (r ∈ R) = (r ∈ R.rules) := rfl

/-- Equivalence form of membership in a `RuleSet`. -/
@[simp]
lemma mem_ruleSet_iff {R : RuleSet} {r : Rule} : r ∈ R ↔ r ∈ R.rules := Iff.rfl

/-- Every `RuleSet` contains $(*, *)$. -/
lemma star_star_mem (R : RuleSet) : (CubeSort.star, CubeSort.star) ∈ R := R.star_mem

/-! ### Sort-Preserving Variable Permutations -/

/-- A sort-preserving permutation of `Var`, represented as independent permutations of
$\mathrm{Variable}^*$ and $\mathrm{Variable}^\square$ indices. -/
@[ext]
structure VarPerm : Type where
  /-- Permutation on $\mathrm{Variable}^*$ indices. -/
  starPerm : Equiv.Perm ℕ
  /-- Permutation on $\mathrm{Variable}^\square$ indices. -/
  boxPerm : Equiv.Perm ℕ

namespace VarPerm

/-- Identity sort-preserving variable permutation. -/
@[expose] def refl : VarPerm := ⟨1, 1⟩

/-- Inversion of a sort-preserving variable permutation. -/
@[expose] def symm (π : VarPerm) : VarPerm := ⟨π.starPerm⁻¹, π.boxPerm⁻¹⟩

/-- Composition of sort-preserving variable permutations. -/
@[expose] def comp (π₁ π₂ : VarPerm) : VarPerm :=
  ⟨π₁.starPerm * π₂.starPerm, π₁.boxPerm * π₂.boxPerm⟩

/-- Action of a sort-preserving permutation on a variable. -/
@[expose] def apply (π : VarPerm) : Var → Var
  | .star n => .star (π.starPerm n)
  | .box n => .box (π.boxPerm n)

/-- `@[simp]` evaluation of `VarPerm.apply` on `.star`. -/
@[simp]
lemma apply_star (π : VarPerm) (n : ℕ) : π.apply (.star n) = .star (π.starPerm n) := rfl

/-- `@[simp]` evaluation of `VarPerm.apply` on `.box`. -/
@[simp]
lemma apply_box (π : VarPerm) (n : ℕ) : π.apply (.box n) = .box (π.boxPerm n) := rfl

/-- Applying `VarPerm.refl` does nothing. -/
@[simp]
lemma apply_refl (v : Var) : VarPerm.refl.apply v = v := by
  cases v <;> rfl

/-- Applying `comp π₁ π₂` equals composing applications. -/
@[simp]
lemma apply_comp (π₁ π₂ : VarPerm) (v : Var) :
    (π₁.comp π₂).apply v = π₁.apply (π₂.apply v) := by
  cases v <;> simp [comp, Equiv.Perm.mul_apply]

/-- Applying `symm π` cancels `apply π`. -/
@[simp]
lemma apply_symm_apply (π : VarPerm) (v : Var) : π.symm.apply (π.apply v) = v := by
  cases v <;> simp [symm]

/-- Applying `π` cancels `symm π`. -/
@[simp]
lemma apply_apply_symm (π : VarPerm) (v : Var) : π.apply (π.symm.apply v) = v := by
  cases v <;> simp [symm]

/-- Injectivity of `π.apply`. -/
lemma apply_injective (π : VarPerm) : Function.Injective π.apply := by
  intro a b h
  have := congrArg π.symm.apply h
  simpa using this

/-- `@[simp]` iff form of `π.apply a = π.apply b`. -/
@[simp]
lemma apply_inj (π : VarPerm) {a b : Var} : π.apply a = π.apply b ↔ a = b :=
  π.apply_injective.eq_iff

/-- Sort is preserved by `VarPerm.apply`. -/
@[simp]
lemma sort_apply (π : VarPerm) (v : Var) : (π.apply v).sort = v.sort := by
  cases v <;> rfl

/-- Equivalence characterization `π.apply a = b ↔ a = π.symm.apply b`. -/
lemma apply_eq_iff_eq_symm_apply (π : VarPerm) (a b : Var) :
    π.apply a = b ↔ a = π.symm.apply b :=
  ⟨fun h ↦ by rw [← h, apply_symm_apply], fun h ↦ by rw [h, apply_apply_symm]⟩

/-- Swapping two indices of the same sort `s`. -/
@[expose] def swapAt (s : CubeSort) (a b : ℕ) : VarPerm :=
  match s with
  | .star => ⟨Equiv.swap a b, 1⟩
  | .box => ⟨1, Equiv.swap a b⟩

/-- Swapping two variables (acting as identity if their sorts differ). -/
@[expose] def swap (x y : Var) : VarPerm :=
  if x.sort = y.sort then swapAt x.sort x.idx y.idx else refl

/-- Applying `swapAt s a b` at `Var.mk s a` gives `Var.mk s b`. -/
@[simp]
lemma swapAt_apply_left (s : CubeSort) (a b : ℕ) :
    (swapAt s a b).apply (Var.mk s a) = Var.mk s b := by
  cases s <;> simp [swapAt]

/-- Applying `swapAt s a b` at `Var.mk s b` gives `Var.mk s a`. -/
@[simp]
lemma swapAt_apply_right (s : CubeSort) (a b : ℕ) :
    (swapAt s a b).apply (Var.mk s b) = Var.mk s a := by
  cases s <;> simp [swapAt, Equiv.swap_apply_right]

/-- `swapAt s a b` fixes variables of the opposite sort. -/
lemma swapAt_apply_ne_sort {s : CubeSort} (a b : ℕ) {v : Var} (hv : v.sort ≠ s) :
    (swapAt s a b).apply v = v := by
  cases s <;> cases v <;> simp [swapAt] at hv ⊢

/-- `swapAt s a b` fixes `Var.mk s c` when `c ≠ a` and `c ≠ b`. -/
lemma swapAt_apply_of_ne (s : CubeSort) {a b c : ℕ} (hca : c ≠ a) (hcb : c ≠ b) :
    (swapAt s a b).apply (Var.mk s c) = Var.mk s c := by
  cases s <;> simp [swapAt, Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- `swapAt s a a` is `refl`. -/
@[simp]
lemma swapAt_self (s : CubeSort) (a : ℕ) : swapAt s a a = refl := by
  cases s <;> ext <;> simp [swapAt, refl]

/-- `swapAt s a b` is involutive. -/
@[simp]
lemma swapAt_comp_self (s : CubeSort) (a b : ℕ) :
    (swapAt s a b).comp (swapAt s a b) = refl := by
  cases s <;> ext u <;> simp [swapAt, comp, refl]

/-- Conjugating `swapAt` by a `VarPerm`. -/
lemma comp_swapAt (π : VarPerm) (s : CubeSort) (a b : ℕ) :
    (swapAt s (π.apply (Var.mk s a)).idx (π.apply (Var.mk s b)).idx).comp π =
      π.comp (swapAt s a b) := by
  cases s <;> ext u <;>
    simp [swapAt, comp, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
    split_ifs <;> simp_all

/-- `@[simp]` `swap x x` is `refl`. -/
@[simp]
lemma swap_self (x : Var) : swap x x = refl := by
  simp [swap]

/-- `@[simp]` `swap x y` is self-inverse. -/
@[simp]
lemma swap_symm (x y : Var) : (swap x y).symm = swap x y := by
  cases hx : x.sort <;> cases hy : y.sort <;>
    simp_all [swap, swapAt, symm, refl]

/-- `@[simp]` composing `swap x y` with itself yields `refl`. -/
@[simp]
lemma swap_comp_self (x y : Var) : (swap x y).comp (swap x y) = refl := by
  by_cases h : x.sort = y.sort
  · simp [swap, h]
  · simp [swap, h, comp, refl]

/-- `@[simp]` `swap x y` sends `x` to `y` when their sorts agree. -/
@[simp]
lemma swap_apply_left {x y : Var} (h : x.sort = y.sort) :
    (swap x y).apply x = y := by
  cases x <;> cases y <;> simp_all [swap, swapAt]

/-- `@[simp]` `swap x y` sends `y` to `x` when their sorts agree. -/
@[simp]
lemma swap_apply_right {x y : Var} (h : x.sort = y.sort) :
    (swap x y).apply y = x := by
  cases x <;> cases y <;> simp_all [swap, swapAt, Equiv.swap_apply_right]

/-- `swap x y` fixes variables distinct from both `x` and `y`. -/
lemma swap_apply_of_ne {x y u : Var} (hux : u ≠ x) (huy : u ≠ y) :
    (swap x y).apply u = u := by
  cases x <;> cases y <;> cases u <;>
    simp_all [swap, swapAt, refl, Equiv.swap_apply_of_ne_of_ne]

/-- `swap x y` fixes variables of a sort different from `x.sort`. -/
lemma swap_apply_ne_sort {x y u : Var} (hu : u.sort ≠ x.sort) :
    (swap x y).apply u = u := by
  cases x <;> cases y <;> cases u <;> simp_all [swap, swapAt, refl]

/-- `swap x y` is `refl` when sorts differ. -/
lemma swap_of_ne_sort {x y : Var} (h : x.sort ≠ y.sort) : swap x y = refl := by
  simp [swap, h]

/-- Conjugating a fresh-index `swap` by a `VarPerm`. -/
lemma comp_swap_fresh (π : VarPerm) (x : Var) (z : ℕ) :
    (swap (π.apply x) (Var.mk (π.apply x).sort z)).comp π =
      π.comp (swap x (Var.mk x.sort (π.symm.apply (Var.mk x.sort z)).idx)) := by
  ext u
  · cases x <;> simp [swap, swapAt, comp, symm, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    · split_ifs <;> simp_all [Equiv.eq_symm_apply]
  · cases x <;> simp [swap, swapAt, comp, symm, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    · split_ifs <;> simp_all [Equiv.eq_symm_apply]

end VarPerm

private lemma foldr_max_le (L : List ℕ) : ∀ x ∈ L, x ≤ L.foldr max 0 := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hmem) (Nat.le_max_right _ _)

/-- Canonical fresh natural number strictly exceeding every element of `L`. -/
@[expose] def freshNat (L : List ℕ) : ℕ := L.foldr max 0 + 1

/-- `freshNat L` does not belong to `L`. -/
lemma freshNat_not_mem (L : List ℕ) : freshNat L ∉ L := by
  intro hmem
  have := foldr_max_le L _ hmem
  simp only [freshNat] at this ⊢
  omega

/-- Existence of a natural number avoiding a finite list `L`. -/
lemma exists_fresh_nat (L : List ℕ) : ∃ z : ℕ, z ∉ L :=
  ⟨freshNat L, freshNat_not_mem L⟩

/-! ### Raw Untyped $\lambda$-Terms (`RawLTerm`) and $\alpha$-Equivalence (`LAlphaEq`) -/

/-- Raw named pure untyped $\lambda$-terms ($\mathrm{LTerm}$ before $\alpha$-quotienting),
with variables indexed by $\mathbb{N}$ representing $\mathrm{Variable}^*$. -/
inductive RawLTerm : Type
  /-- Pure $\lambda$-term variable $\dot{x}$. -/
  | var : ℕ → RawLTerm
  /-- Pure $\lambda$-abstraction $\lambda \dot{x}.\, \dot{M}$. -/
  | lam : ℕ → RawLTerm → RawLTerm
  /-- Pure application $\dot{M}\,\dot{N}$. -/
  | app : RawLTerm → RawLTerm → RawLTerm
  deriving Repr, Inhabited, DecidableEq

namespace RawLTerm

/-- Structural size of a raw pure $\lambda$-term, strictly positive on every term. -/
@[expose] def size : RawLTerm → ℕ
  | .var _ => 1
  | .lam _ M => 1 + M.size
  | .app M N => 1 + M.size + N.size

/-- `@[simp]` size of `var`. -/
@[simp]
lemma size_var (x : ℕ) : (var x).size = 1 := rfl

/-- `@[simp]` size of `lam`. -/
@[simp]
lemma size_lam (x : ℕ) (M : RawLTerm) : (lam x M).size = 1 + M.size := rfl

/-- `@[simp]` size of `app`. -/
@[simp]
lemma size_app (M N : RawLTerm) : (app M N).size = 1 + M.size + N.size := rfl

/-- List of free variable indices in a raw pure $\lambda$-term. -/
@[expose] def freeVars : RawLTerm → List ℕ
  | .var x => [x]
  | .lam x M => M.freeVars.filter (· != x)
  | .app M N => M.freeVars ++ N.freeVars

/-- `@[simp]` free variables of `var`. -/
@[simp]
lemma freeVars_var (x : ℕ) : (var x).freeVars = [x] := rfl

/-- `@[simp]` free variables of `lam`. -/
@[simp]
lemma freeVars_lam (x : ℕ) (M : RawLTerm) :
    (lam x M).freeVars = M.freeVars.filter (· != x) := rfl

/-- `@[simp]` free variables of `app`. -/
@[simp]
lemma freeVars_app (M N : RawLTerm) :
    (app M N).freeVars = M.freeVars ++ N.freeVars := rfl

/-- Permute free and bound variables of a raw pure $\lambda$-term. -/
@[expose] def perm (π : Equiv.Perm ℕ) : RawLTerm → RawLTerm
  | .var x => .var (π x)
  | .lam x M => .lam (π x) (M.perm π)
  | .app M N => .app (M.perm π) (N.perm π)

/-- `@[simp]` permutation of `var`. -/
@[simp]
lemma perm_var (π : Equiv.Perm ℕ) (x : ℕ) : (var x).perm π = var (π x) := rfl

/-- `@[simp]` permutation of `lam`. -/
@[simp]
lemma perm_lam (π : Equiv.Perm ℕ) (x : ℕ) (M : RawLTerm) :
    (lam x M).perm π = lam (π x) (M.perm π) := rfl

/-- `@[simp]` permutation of `app`. -/
@[simp]
lemma perm_app (π : Equiv.Perm ℕ) (M N : RawLTerm) :
    (app M N).perm π = app (M.perm π) (N.perm π) := rfl

/-- Permutation by `1` is the identity. -/
@[simp]
lemma perm_one (M : RawLTerm) : M.perm 1 = M := by
  induction M with
  | var _ => rfl
  | lam x M ih => simp [ih]
  | app M N ihM ihN => simp [ihM, ihN]

/-- Composition of permutations. -/
lemma perm_mul (π₁ π₂ : Equiv.Perm ℕ) (M : RawLTerm) :
    M.perm (π₁ * π₂) = (M.perm π₂).perm π₁ := by
  induction M with
  | var _ => simp [Equiv.Perm.mul_apply]
  | lam x M ih => simp [Equiv.Perm.mul_apply, ih]
  | app M N ihM ihN => simp [ihM, ihN]

/-- Permutation preserves structural size. -/
@[simp]
lemma size_perm (π : Equiv.Perm ℕ) (M : RawLTerm) : (M.perm π).size = M.size := by
  induction M with
  | var _ => rfl
  | lam _ _ ih => simp [ih]
  | app _ _ ihM ihN => simp [ihM, ihN]

/-- Membership in `freeVars` under permutation. -/
@[simp]
lemma mem_freeVars_perm_iff (π : Equiv.Perm ℕ) (M : RawLTerm) (z : ℕ) :
    z ∈ (M.perm π).freeVars ↔ π⁻¹ z ∈ M.freeVars := by
  induction M with
  | var x =>
    simp only [perm_var, freeVars_var, List.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ by rw [← h]; simp⟩
  | lam x M ih =>
    simp only [perm_lam, freeVars_lam, List.mem_filter, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro ⟨hz, hne⟩
      exact ⟨hz, fun h ↦ hne (by rw [← h]; simp)⟩
    · rintro ⟨hz, hne⟩
      exact ⟨hz, fun h ↦ hne (by rw [h]; simp)⟩
  | app M N ihM ihN =>
    simp [ihM, ihN]

/-- Swap two variables `x` and `y` in a `RawLTerm`. -/
@[expose] def swapVar (x y : ℕ) (M : RawLTerm) : RawLTerm :=
  M.perm (Equiv.swap x y)

/-- Definitional unfolding of `RawLTerm.swapVar`. -/
lemma swapVar_def (x y : ℕ) (M : RawLTerm) : swapVar x y M = M.perm (Equiv.swap x y) := rfl

/-- `@[simp]` swapping a variable with itself is the identity. -/
@[simp]
lemma swapVar_self (x : ℕ) (M : RawLTerm) : swapVar x x M = M := by
  simp only [swapVar, Equiv.swap_self]
  exact perm_one M

/-- `@[simp]` size of `swapVar`. -/
@[simp]
lemma size_swapVar (x y : ℕ) (M : RawLTerm) : (swapVar x y M).size = M.size :=
  size_perm _ M

/-- `@[simp]` free variables under `swapVar`. -/
@[simp]
lemma mem_freeVars_swapVar_iff (x y : ℕ) (M : RawLTerm) (z : ℕ) :
    z ∈ (swapVar x y M).freeVars ↔ Equiv.swap x y z ∈ M.freeVars := by
  simp [swapVar]

/-- `@[simp]` swapping in a variable. -/
@[simp]
lemma swapVar_var (x y z : ℕ) :
    swapVar x y (.var z) = .var (Equiv.swap x y z) := rfl

/-- `@[simp]` swapping in a lambda abstraction. -/
@[simp]
lemma swapVar_lam (x y z : ℕ) (M : RawLTerm) :
    swapVar x y (.lam z M) = .lam (Equiv.swap x y z) (swapVar x y M) := rfl

/-- `@[simp]` swapping in an application. -/
@[simp]
lemma swapVar_app (x y : ℕ) (M N : RawLTerm) :
    swapVar x y (.app M N) = .app (swapVar x y M) (swapVar x y N) := rfl

/-- `@[simp]` swapping is involutive on `RawLTerm`. -/
@[simp]
lemma swapVar_involutive (x y : ℕ) (M : RawLTerm) :
    swapVar x y (swapVar x y M) = M := by
  simp only [swapVar, ← perm_mul, Equiv.swap_mul_self]
  exact perm_one M

/-- Conjugating `swapVar` by an arbitrary permutation. -/
lemma perm_swapVar (π : Equiv.Perm ℕ) (x y : ℕ) (M : RawLTerm) :
    (swapVar x y M).perm π = swapVar (π x) (π y) (M.perm π) := by
  simp only [swapVar, ← perm_mul]
  congr 1
  ext z
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

end RawLTerm

/-- Cofinite $\alpha$-equivalence on raw pure $\lambda$-terms (`RawLTerm`). -/
inductive LAlphaEq : RawLTerm → RawLTerm → Prop
  /-- Same free variable. -/
  | var (x : ℕ) : LAlphaEq (.var x) (.var x)
  /-- Congruent application. -/
  | app {M₁ M₂ N₁ N₂ : RawLTerm} :
      LAlphaEq M₁ M₂ → LAlphaEq N₁ N₂ → LAlphaEq (.app M₁ N₁) (.app M₂ N₂)
  /-- Cofinitely $\alpha$-equivalent abstractions. -/
  | lam {x₁ x₂ : ℕ} {M₁ M₂ : RawLTerm} (L : List ℕ) :
      (∀ z ∉ L, LAlphaEq (RawLTerm.swapVar x₁ z M₁) (RawLTerm.swapVar x₂ z M₂)) →
      LAlphaEq (.lam x₁ M₁) (.lam x₂ M₂)

namespace LAlphaEq

/-- `LAlphaEq` is equivariant under permutations of $\mathbb{N}$. -/
theorem perm {M₁ M₂ : RawLTerm} (π : Equiv.Perm ℕ) (h : LAlphaEq M₁ M₂) :
    LAlphaEq (M₁.perm π) (M₂.perm π) := by
  induction h with
  | var x => exact .var (π x)
  | app _ _ ihM ihN => exact .app ihM ihN
  | @lam x₁ x₂ M₁ M₂ L _ ih =>
    refine .lam (L.map π) fun z hz ↦ ?_
    have hz' : π⁻¹ z ∉ L :=
      fun hm ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hm, Equiv.apply_symm_apply π z⟩)
    have hstep := ih (π⁻¹ z) hz'
    have hcomm (x : ℕ) (M : RawLTerm) :
        RawLTerm.swapVar (π x) z (M.perm π) = (RawLTerm.swapVar x (π⁻¹ z) M).perm π := by
      simp only [RawLTerm.swapVar, ← RawLTerm.perm_mul]
      congr 1
      ext u
      simp only [Equiv.Perm.mul_apply]
      by_cases hux : u = x
      · subst hux; simp
      · by_cases huz : u = π⁻¹ z
        · subst huz; simp
        · have h1 : π u ≠ π x := π.injective.ne hux
          have h2 : π u ≠ z := fun h ↦ huz (by rw [← h]; simp)
          rw [Equiv.swap_apply_of_ne_of_ne hux huz, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hcomm x₁ M₁, hcomm x₂ M₂]
    exact hstep

/-- `LAlphaEq` is preserved by `RawLTerm.swapVar`. -/
theorem swapVar_congr {M₁ M₂ : RawLTerm} (x y : ℕ) (h : LAlphaEq M₁ M₂) :
    LAlphaEq (RawLTerm.swapVar x y M₁) (RawLTerm.swapVar x y M₂) :=
  perm (Equiv.swap x y) h

/-- `LAlphaEq` is reflexive. -/
@[refl]
theorem refl (M : RawLTerm) : LAlphaEq M M := by
  have aux : ∀ n (M : RawLTerm), M.size ≤ n → LAlphaEq M M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M hsz
      cases M with
      | var x => exact .var x
      | app M₁ M₂ =>
        simp only [RawLTerm.size_app] at hsz
        exact .app (ih _ (by omega) M₁ (Nat.le_refl _)) (ih _ (by omega) M₂ (Nat.le_refl _))
      | lam x M₁ =>
        simp only [RawLTerm.size_lam] at hsz
        exact .lam [] fun z _ ↦ ih _ (by simp; omega) _ (Nat.le_refl _)
  exact aux M.size M (Nat.le_refl _)

/-- `LAlphaEq` is symmetric. -/
@[symm]
theorem symm {M₁ M₂ : RawLTerm} (h : LAlphaEq M₁ M₂) : LAlphaEq M₂ M₁ := by
  induction h with
  | var x => exact .var x
  | app _ _ ihM ihN => exact .app ihM ihN
  | lam L _ ih => exact .lam L fun z hz ↦ ih z hz

private theorem trans_aux (n : ℕ) :
    ∀ M₁ M₂ M₃ : RawLTerm, M₁.size ≤ n →
      LAlphaEq M₁ M₂ → LAlphaEq M₂ M₃ → LAlphaEq M₁ M₃ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ M₃ hsz h₁ h₂
    cases h₁ with
    | var x => cases h₂; exact .var x
    | app hM₁ hN₁ =>
      cases h₂ with
      | app hM₂ hN₂ =>
        simp only [RawLTerm.size_app] at hsz
        exact .app (ih _ (by omega) _ _ _ (Nat.le_refl _) hM₁ hM₂)
          (ih _ (by omega) _ _ _ (Nat.le_refl _) hN₁ hN₂)
    | lam L₁ hB₁ =>
      cases h₂ with
      | lam L₂ hB₂ =>
        simp only [RawLTerm.size_lam] at hsz
        refine .lam (L₁ ++ L₂) fun z hz ↦ ?_
        have hz₁ : z ∉ L₁ := fun hm ↦ hz (List.mem_append_left L₂ hm)
        have hz₂ : z ∉ L₂ := fun hm ↦ hz (List.mem_append_right L₁ hm)
        exact ih _ (by simp; omega) _ _ _ (Nat.le_refl _) (hB₁ z hz₁) (hB₂ z hz₂)

/-- `LAlphaEq` is transitive. -/
@[trans]
theorem trans {M₁ M₂ M₃ : RawLTerm} (h₁ : LAlphaEq M₁ M₂) (h₂ : LAlphaEq M₂ M₃) :
    LAlphaEq M₁ M₃ :=
  trans_aux M₁.size M₁ M₂ M₃ (Nat.le_refl _) h₁ h₂

/-- `LAlphaEq` is an equivalence relation on `RawLTerm`. -/
theorem equivalence : Equivalence LAlphaEq :=
  ⟨refl, symm, trans⟩

/-- `Setoid` instance on `RawLTerm` given by `LAlphaEq`. -/
@[expose] def setoid : Setoid RawLTerm :=
  ⟨LAlphaEq, equivalence⟩

/-- `LAlphaEq` preserves free-variable membership. -/
theorem mem_freeVars_iff {M₁ M₂ : RawLTerm} (h : LAlphaEq M₁ M₂) (u : ℕ) :
    u ∈ M₁.freeVars ↔ u ∈ M₂.freeVars := by
  induction h generalizing u with
  | var _ => rfl
  | app _ _ ihM ihN => simp [ihM u, ihN u]
  | @lam x₁ x₂ M₁ M₂ L _ ih =>
    obtain ⟨w, hw⟩ := exists_fresh_nat (u :: x₁ :: x₂ :: (M₁.freeVars ++ M₂.freeVars ++ L))
    have hwu : w ≠ u := fun h ↦ hw (by simp [h])
    have hwx₁ : w ≠ x₁ := fun h ↦ hw (by simp [h])
    have hwx₂ : w ≠ x₂ := fun h ↦ hw (by simp [h])
    have hw₁ : w ∉ M₁.freeVars := fun h ↦ hw (by simp [h])
    have hw₂ : w ∉ M₂.freeVars := fun h ↦ hw (by simp [h])
    have hwL : w ∉ L := fun h ↦ hw (by simp [h])
    have hsw := ih w hwL u
    simp only [RawLTerm.mem_freeVars_swapVar_iff] at hsw
    simp only [RawLTerm.freeVars_lam, List.mem_filter, bne_iff_ne, ne_eq]
    by_cases hux₁ : u = x₁ <;> by_cases hux₂ : u = x₂
    · subst hux₁; subst hux₂; simp
    · subst hux₁
      simp only [not_true_eq_false, and_false, hux₂, not_false_eq_true, and_true]
      constructor
      · intro hf; cases hf
      · intro hM₂
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hux₂ hwx₁.symm] at hsw
        exact absurd (hsw.mpr hM₂) hw₁
    · subst hux₂
      simp only [hux₁, not_false_eq_true, and_true, not_true_eq_false, and_false]
      constructor
      · intro hM₁
        rw [Equiv.swap_apply_of_ne_of_ne hux₁ hwx₂.symm, Equiv.swap_apply_left] at hsw
        exact absurd (hsw.mp hM₁) hw₂
      · intro hf; cases hf
    · rw [Equiv.swap_apply_of_ne_of_ne hux₁ hwu.symm,
        Equiv.swap_apply_of_ne_of_ne hux₂ hwu.symm] at hsw
      simp [hux₁, hux₂, hsw]

/-- Permutations agreeing on free variables yield `LAlphaEq`-equivalent `RawLTerm`s. -/
theorem perm_of_eqOn_freeVars {M : RawLTerm} {π₁ π₂ : Equiv.Perm ℕ}
    (h : ∀ x ∈ M.freeVars, π₁ x = π₂ x) : LAlphaEq (M.perm π₁) (M.perm π₂) := by
  induction M generalizing π₁ π₂ with
  | var x =>
    simp only [RawLTerm.perm_var]
    rw [h x (by simp)]
  | app M N ihM ihN =>
    simp only [RawLTerm.perm_app]
    exact .app (ihM fun x hx ↦ h x (by simp [hx])) (ihN fun x hx ↦ h x (by simp [hx]))
  | lam y M ih =>
    simp only [RawLTerm.perm_lam]
    refine .lam (M.freeVars.map π₁ ++ M.freeVars.map π₂ ++ [π₁ y, π₂ y]) fun z hz ↦ ?_
    simp only [RawLTerm.swapVar, ← RawLTerm.perm_mul]
    refine ih fun u hu ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases huy : u = y
    · subst huy; simp
    · have hu_fv : u ∈ (RawLTerm.lam y M).freeVars := by simp [hu, huy]
      have hpeq := h u hu_fv
      have h1 : π₁ u ≠ π₁ y := π₁.injective.ne huy
      have h2 : π₂ u ≠ π₂ y := π₂.injective.ne huy
      have h21 : π₂ u ≠ π₁ y := hpeq ▸ h1
      have hz2 : π₂ u ≠ z := fun heq ↦ hz (by simp [← heq, hu])
      simp [h2, h21, hz2, hpeq]

/-- $\alpha$-renaming of a `RawLTerm` abstraction binder to a fresh (or equal) variable. -/
theorem lam_swap (x z : ℕ) (M : RawLTerm) (hz : z = x ∨ z ∉ M.freeVars) :
    LAlphaEq (.lam x M) (.lam z (RawLTerm.swapVar x z M)) := by
  by_cases hzx : z = x
  · subst hzx; simp [LAlphaEq.refl]
  · have hnfv : z ∉ M.freeVars := hz.resolve_left hzx
    refine .lam (x :: z :: M.freeVars) fun w hw ↦ ?_
    have hwx : w ≠ x := fun h ↦ hw (by simp [h])
    have hwM : w ∉ M.freeVars := fun h ↦ hw (by simp [h])
    simp only [RawLTerm.swapVar, ← RawLTerm.perm_mul]
    refine perm_of_eqOn_freeVars (M := M) (π₁ := Equiv.swap x w)
      (π₂ := Equiv.swap z w * Equiv.swap x z) fun u hu ↦ ?_
    have huz : u ≠ z := fun h ↦ hnfv (h ▸ hu)
    have huw : u ≠ w := fun h ↦ hwM (h ▸ hu)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases hux : u = x
    · subst hux; simp
    · simp [hux, huz, huw]

end LAlphaEq

end

end Papers.arxiv_2405_00440
