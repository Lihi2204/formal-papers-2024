module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13033.Relations

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Level-Transition Matrix Products and $1$-Tree Completeness

Section 6 (*Matrix products*) and the $1$-tree primitivity criterion (Section 4, Example 4.6) from
*Arrival of information at a target set in a network* (`arXiv:2406.13033`, `Arrival2025_03_14.tex`):

* Explicit finiteness and exact cardinality $|\Lambda_n| = |D|^{k^n}$ for level-$n$ configurations
  `treeLevel k n → D`.
* The $0$-$1$ level-transition matrix `levelTransition A k n` from $\Lambda_n$ to $\Lambda_{n+1}$
  and the recursive product `levelProd A k n` ($\prod_{m=0}^{n-1} A_m$).
* Path-counting theorem `levelProd_apply_eq_card` showing `(levelProd A k n) rootCfg leafCfg`
  equals the number of valid labelings of $\Delta_n$ matching `rootCfg` at $L_0$ and `leafCfg` at
  $L_n$, yielding `levelProd_pos_iff_mem_finiteFollowerSet`,
  `isFair_of_levelProd_same_support` / `isFair_iff_levelProd_same_support_of_essential` ("rows
  identical mod 0"), and `isComplete_iff_forall_levelProd_pos` /
  `isComplete_iff_forall_levelProd_pos_of_essential` ("every row positive").
* $1$-tree completeness criteria (`isComplete_one_of_natPow_pos`, `isComplete_one_of_pow_pos`,
  `isComplete_one_iff_natPow_pos_of_essential`).

## Main declarations

* `Papers.arxiv_2406_13033.treeLevelEquiv`, `Papers.arxiv_2406_13033.instFintypeTreeLevel`,
  `Papers.arxiv_2406_13033.card_treeLevel`, `Papers.arxiv_2406_13033.card_treeLevel_fun`.
* `Papers.arxiv_2406_13033.levelTransition`, `Papers.arxiv_2406_13033.levelProd`,
  `Papers.arxiv_2406_13033.treeBallEquiv`, `Papers.arxiv_2406_13033.instFintypeTreeBall`,
  `Papers.arxiv_2406_13033.treeBallValidSet`,
  `Papers.arxiv_2406_13033.levelProd_apply_eq_card`.
* `Papers.arxiv_2406_13033.levelProd_pos_iff_mem_finiteFollowerSet`,
  `Papers.arxiv_2406_13033.finiteFollowerSet_eq_iff_levelProd_pos`,
  `Papers.arxiv_2406_13033.isFair_iff_levelProd_same_support_of_essential`,
  `Papers.arxiv_2406_13033.isFair_of_levelProd_same_support`,
  `Papers.arxiv_2406_13033.isComplete_iff_forall_levelProd_pos_of_essential`,
  `Papers.arxiv_2406_13033.isComplete_iff_forall_levelProd_pos`.
* `Papers.arxiv_2406_13033.isComplete_one_of_natPow_pos_of_essential`,
  `Papers.arxiv_2406_13033.isComplete_one_of_natPow_pos`,
  `Papers.arxiv_2406_13033.isComplete_one_of_pow_pos`,
  `Papers.arxiv_2406_13033.isComplete_one_iff_natPow_pos_of_essential`.
* `Papers.arxiv_2406_13033.erratum_matrix_products_essential_counterexample`.

## Source correspondence

* `Arrival2025_03_14.tex`:
  - Section 6 (Matrix products):
    `card_treeLevel_fun`, `levelTransition`, `levelProd`, `levelProd_apply_eq_card`,
    `levelProd_pos_iff_mem_finiteFollowerSet`, `isFair_of_levelProd_same_support`,
    `isFair_iff_levelProd_same_support_of_essential`,
    `isComplete_iff_forall_levelProd_pos_of_essential`, `isComplete_iff_forall_levelProd_pos`,
    `erratum_matrix_products_essential_counterexample`.
  - Section 4 (Example 4.6, "$A \in P(1, 7)$, since $A^7 > 0$"):
    `isComplete_one_of_natPow_pos`, `isComplete_one_of_pow_pos`,
    `isComplete_one_iff_natPow_pos_of_essential`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Finiteness and cardinality of tree levels and balls -/

section TreeFintype

/-- Equivalence between level-$n$ vertices `treeLevel k n` and `n`-tuples `Fin n → Fin k`. -/
def treeLevelEquiv (k n : ℕ) : treeLevel k n ≃ (Fin n → Fin k) where
  toFun x i := x.1[i.1]'(by rw [mem_treeLevel_iff.mp x.2]; exact i.2)
  invFun v := ⟨List.ofFn v, mem_treeLevel_iff.mpr List.length_ofFn⟩
  left_inv x := Subtype.ext (by
    apply List.ext_getElem (by simp [mem_treeLevel_iff.mp x.2])
    intro i _ _
    simp)
  right_inv v := funext fun i ↦ by simp

@[simp]
theorem treeLevelEquiv_apply {k n : ℕ} (x : treeLevel k n) (i : Fin n) :
    treeLevelEquiv k n x i = x.1[i.1]'(by rw [mem_treeLevel_iff.mp x.2]; exact i.2) := rfl

@[simp]
theorem treeLevelEquiv_symm_apply {k n : ℕ} (v : Fin n → Fin k) :
    ((treeLevelEquiv k n).symm v).1 = List.ofFn v := rfl

/-- Explicit `Fintype` instance for level-$n$ vertices `treeLevel k n` via `treeLevelEquiv`. -/
instance instFintypeTreeLevel (k n : ℕ) : Fintype (treeLevel k n) :=
  Fintype.ofEquiv (Fin n → Fin k) (treeLevelEquiv k n).symm

/-- Number of vertices on level $L_n$ of the $k$-tree is $k^n$. -/
theorem card_treeLevel (k n : ℕ) : Fintype.card (treeLevel k n) = k ^ n := by
  rw [Fintype.card_congr (treeLevelEquiv k n), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Line 1021: $|\Lambda_n| = |D|^{k^n}$ (in particular $|D|^{2^n}$ for $k = 2$). -/
theorem card_treeLevel_fun (D : Type*) [Fintype D] (k n : ℕ) :
    Fintype.card (treeLevel k n → D) = Fintype.card D ^ (k ^ n) := by
  rw [Fintype.card_fun, card_treeLevel]

/-- Equivalence between `treeBall k n` ($\Delta_n$) and the disjoint union of levels $L_0, \dots,
L_n$. -/
def treeBallEquiv (k n : ℕ) : treeBall k n ≃ Σ m : Fin (n + 1), treeLevel k m.1 where
  toFun x :=
    ⟨⟨x.1.length, Nat.lt_succ_of_le (mem_treeBall_iff.mp x.2)⟩, ⟨x.1, mem_treeLevel_iff.mpr rfl⟩⟩
  invFun p :=
    ⟨p.2.1,
      mem_treeBall_iff.mpr (Nat.le_of_lt_succ (by rw [mem_treeLevel_iff.mp p.2.2]; exact p.1.2))⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨m, hm⟩, ⟨x, hx⟩⟩
    have hxm : x.length = m := mem_treeLevel_iff.mp hx
    subst hxm
    rfl

/-- Forward evaluation of `treeBallEquiv`. -/
@[simp]
theorem treeBallEquiv_apply {k n : ℕ} (x : treeBall k n) :
    treeBallEquiv k n x =
      ⟨⟨x.1.length, Nat.lt_succ_of_le (mem_treeBall_iff.mp x.2)⟩,
        ⟨x.1, mem_treeLevel_iff.mpr rfl⟩⟩ := rfl

/-- Inverse evaluation of `treeBallEquiv`. -/
@[simp]
theorem treeBallEquiv_symm_apply {k n : ℕ} (p : Σ m : Fin (n + 1), treeLevel k m.1) :
    ((treeBallEquiv k n).symm p).1 = p.2.1 := rfl

/-- Explicit `Fintype` instance for finite $k$-tree balls `treeBall k n` via `treeBallEquiv`. -/
instance instFintypeTreeBall (k n : ℕ) : Fintype (treeBall k n) :=
  Fintype.ofEquiv (Σ m : Fin (n + 1), treeLevel k m.1) (treeBallEquiv k n).symm

/-- Appending a direction `g : Fin k` moves a vertex from `treeLevel k n` to
`treeLevel k (n + 1)`. -/
theorem append_singleton_mem_treeLevel {k n : ℕ} {x : List (Fin k)} (hx : x ∈ treeLevel k n)
    (g : Fin k) : x ++ [g] ∈ treeLevel k (n + 1) :=
  mem_treeLevel_iff.mpr (by simp [mem_treeLevel_iff.mp hx])

/-- Appending a direction `g : Fin k` to an interior vertex keeps it inside `treeBall k n`. -/
theorem append_singleton_mem_treeBall {k n : ℕ} {x : List (Fin k)} (hx : x.length < n)
    (g : Fin k) : x ++ [g] ∈ treeBall k n :=
  mem_treeBall_iff.mpr (by simp; omega)

/-- Any vertex on `treeLevel k m` with `m ≤ n` belongs to `treeBall k n`. -/
theorem mem_treeBall_of_mem_treeLevel {k m n : ℕ} (hmn : m ≤ n) {x : List (Fin k)}
    (hx : x ∈ treeLevel k m) : x ∈ treeBall k n :=
  mem_treeBall_iff.mpr (by rw [mem_treeLevel_iff.mp hx]; exact hmn)

private theorem mem_treeBall_succ_of_le {k n : ℕ} {x : List (Fin k)} (hx : x ∈ treeBall k n) :
    x ∈ treeBall k (n + 1) :=
  mem_treeBall_iff.mpr (Nat.le_succ_of_le (mem_treeBall_iff.mp hx))

private theorem mem_treeBall_succ_of_level {k n : ℕ} {x : List (Fin k)} (hx : x ∈ treeLevel k n) :
    x ∈ treeBall k (n + 1) :=
  mem_treeBall_iff.mpr (Nat.le_succ_of_le (Nat.le_of_eq (mem_treeLevel_iff.mp hx)))

private theorem mem_treeLevel_succ_of_not_le {k n : ℕ} {x : List (Fin k)}
    (hx : x ∈ treeBall k (n + 1)) (hnot : ¬ x.length ≤ n) : x ∈ treeLevel k (n + 1) :=
  mem_treeLevel_iff.mpr (Nat.le_antisymm (mem_treeBall_iff.mp hx) (Nat.lt_of_not_ge hnot))

private theorem eq_replicate_zero_of_mem_treeLevel_one {n : ℕ} {x : List (Fin 1)}
    (hx : x ∈ treeLevel 1 n) : x = List.replicate n 0 := by
  have hxlen : x.length = n := mem_treeLevel_iff.mp hx
  apply List.ext_getElem (by simp [hxlen])
  intro i _ _
  exact Subsingleton.elim _ _

end TreeFintype

/-! ### Part 2: Level-transition matrices $A_n$ and product path counts -/

section MatrixProducts

/-- Line 1022: the $|\Lambda_n| \times |\Lambda_{n+1}|$ `{0, 1}` transition matrix
`levelTransition A k n` from level-$n$ configurations to level-$(n+1)$ configurations. -/
noncomputable def levelTransition {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) :
    Matrix (treeLevel k n → D) (treeLevel k (n + 1) → D) ℕ :=
  Matrix.of fun xi eta ↦ by
    classical
    exact if ∀ (x : treeLevel k n) (g : Fin k),
      0 < A (xi x) (eta ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩) then 1 else 0

/-- Definitional expansion of `levelTransition`. -/
theorem levelTransition_def {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) :
    levelTransition A k n =
      Matrix.of fun xi eta ↦ by
        classical
        exact if ∀ (x : treeLevel k n) (g : Fin k),
          0 < A (xi x) (eta ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩) then 1 else 0 := rfl

/-- Entrywise evaluation of `levelTransition A k n`. -/
@[grind =]
theorem levelTransition_apply {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (xi : treeLevel k n → D) (eta : treeLevel k (n + 1) → D) :
    levelTransition A k n xi eta = by
      classical
      exact if ∀ (x : treeLevel k n) (g : Fin k),
        0 < A (xi x) (eta ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩) then 1 else 0 := rfl

/-- `levelTransition A k n` has entries in `{0, 1}`. -/
theorem isZeroOne_levelTransition {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) :
    (levelTransition A k n).IsZeroOne := fun xi eta ↦ by
  classical
  rw [levelTransition_apply]
  split_ifs <;> simp

/-- Characterization of positive entries of `levelTransition A k n`. -/
@[simp]
theorem levelTransition_pos_iff {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {xi : treeLevel k n → D} {eta : treeLevel k (n + 1) → D} :
    0 < levelTransition A k n xi eta ↔
      ∀ (x : treeLevel k n) (g : Fin k),
        0 < A (xi x) (eta ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩) := by
  classical
  rw [levelTransition_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.zero_lt_one⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h' ↦ absurd h' h⟩

/-- Characterization of `1` entries of `levelTransition A k n`. -/
theorem levelTransition_eq_one_iff {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {xi : treeLevel k n → D} {eta : treeLevel k (n + 1) → D} :
    levelTransition A k n xi eta = 1 ↔
      ∀ (x : treeLevel k n) (g : Fin k),
        0 < A (xi x) (eta ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩) := by
  classical
  rw [levelTransition_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 id, fun h' ↦ absurd h' h⟩

/-- Replacing `A` by `supportMatrix A` preserves `levelTransition`. -/
@[simp]
theorem levelTransition_supportMatrix {D R : Type*} [Zero R] [LT R] (A : Matrix D D R)
    (k n : ℕ) : levelTransition (supportMatrix A) k n = levelTransition A k n := by
  ext xi eta
  classical
  simp only [levelTransition_apply, supportMatrix_pos_iff]

/-- The matrix product $\prod_{m=0}^{n-1} A_m$ counting valid extensions from root configurations
$\Lambda_0$ (`treeLevel k 0 → D`) to level-$n$ configurations $\Lambda_n$ (`treeLevel k n → D`). -/
noncomputable def levelProd {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R)
    (k : ℕ) : (n : ℕ) → Matrix (treeLevel k 0 → D) (treeLevel k n → D) ℕ
  | 0 => by classical exact 1
  | n + 1 => levelProd A k n * levelTransition A k n

/-- `levelProd A k 0` is the identity matrix on root configurations. -/
theorem levelProd_zero {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R) (k : ℕ) :
    levelProd A k 0 = by classical exact 1 := rfl

/-- Entrywise evaluation of `levelProd A k 0`. -/
theorem levelProd_zero_apply {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R) (k : ℕ)
    (rootCfg leafCfg : treeLevel k 0 → D) :
    levelProd A k 0 rootCfg leafCfg = by classical exact if rootCfg = leafCfg then 1 else 0 := by
  classical
  rw [levelProd_zero, Matrix.one_apply]

/-- Successor recurrence `levelProd A k (n + 1) = levelProd A k n * levelTransition A k n`. -/
theorem levelProd_succ {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R) (k n : ℕ) :
    levelProd A k (n + 1) = levelProd A k n * levelTransition A k n := rfl

/-- Entrywise multiplication recurrence for `levelProd A k (n + 1)`. -/
theorem levelProd_succ_apply {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R)
    (k n : ℕ) (rootCfg : treeLevel k 0 → D) (leafCfg : treeLevel k (n + 1) → D) :
    levelProd A k (n + 1) rootCfg leafCfg =
      ∑ midCfg : treeLevel k n → D,
        levelProd A k n rootCfg midCfg * levelTransition A k n midCfg leafCfg := by
  rw [levelProd_succ, Matrix.mul_apply]

/-- Replacing `A` by `supportMatrix A` preserves `levelProd`. -/
@[simp]
theorem levelProd_supportMatrix {D R : Type*} [Zero R] [LT R] [Fintype D] (A : Matrix D D R)
    (k n : ℕ) : levelProd (supportMatrix A) k n = levelProd A k n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [levelProd_succ, levelProd_succ, ih, levelTransition_supportMatrix]

/-- Set of valid finite-tree labelings `lam : treeBall k n → D` of $\Delta_n$ matching `rootCfg`
on $L_0$ and `leafCfg` on $L_n$. -/
def treeBallValidSet {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (rootCfg : treeLevel k 0 → D) (leafCfg : treeLevel k n → D) : Set (treeBall k n → D) :=
  {lam |
    (∀ (x : treeBall k n) (hx : x.1.length < n) (g : Fin k),
      0 < A (lam x) (lam ⟨x.1 ++ [g], append_singleton_mem_treeBall hx g⟩)) ∧
    (∀ x : treeLevel k 0,
      lam ⟨x.1, mem_treeBall_of_mem_treeLevel (Nat.zero_le n) x.2⟩ = rootCfg x) ∧
    (∀ x : treeLevel k n,
      lam ⟨x.1, mem_treeBall_of_mem_treeLevel le_rfl x.2⟩ = leafCfg x)}

/-- Definitional expansion of `treeBallValidSet`. -/
theorem treeBallValidSet_def {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (rootCfg : treeLevel k 0 → D) (leafCfg : treeLevel k n → D) :
    treeBallValidSet A k n rootCfg leafCfg =
      {lam |
        (∀ (x : treeBall k n) (hx : x.1.length < n) (g : Fin k),
          0 < A (lam x) (lam ⟨x.1 ++ [g], append_singleton_mem_treeBall hx g⟩)) ∧
        (∀ x : treeLevel k 0,
          lam ⟨x.1, mem_treeBall_of_mem_treeLevel (Nat.zero_le n) x.2⟩ = rootCfg x) ∧
        (∀ x : treeLevel k n,
          lam ⟨x.1, mem_treeBall_of_mem_treeLevel le_rfl x.2⟩ = leafCfg x)} :=
  rfl

/-- Membership characterization for `treeBallValidSet A k n rootCfg leafCfg`. -/
@[simp, grind =]
theorem mem_treeBallValidSet_iff {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {rootCfg : treeLevel k 0 → D} {leafCfg : treeLevel k n → D} {lam : treeBall k n → D} :
    lam ∈ treeBallValidSet A k n rootCfg leafCfg ↔
      (∀ (x : treeBall k n) (hx : x.1.length < n) (g : Fin k),
        0 < A (lam x) (lam ⟨x.1 ++ [g], append_singleton_mem_treeBall hx g⟩)) ∧
      (∀ x : treeLevel k 0,
        lam ⟨x.1, mem_treeBall_of_mem_treeLevel (Nat.zero_le n) x.2⟩ = rootCfg x) ∧
      (∀ x : treeLevel k n,
        lam ⟨x.1, mem_treeBall_of_mem_treeLevel le_rfl x.2⟩ = leafCfg x) :=
  Iff.rfl

private def treeBallValidZeroEquiv {D R : Type*} [Zero R] [LT R] (A : Matrix D D R) (k : ℕ)
    {rootCfg leafCfg : treeLevel k 0 → D} (heq : rootCfg = leafCfg) :
    treeBallValidSet A k 0 rootCfg leafCfg ≃ Unit where
  toFun _ := ()
  invFun _ :=
    ⟨fun x ↦ rootCfg ⟨x.1, mem_treeLevel_iff.mpr (Nat.le_zero.mp (mem_treeBall_iff.mp x.2))⟩,
      fun _ hx ↦ absurd hx (Nat.not_lt_zero _),
      fun _ ↦ rfl,
      fun _ ↦ by rw [← heq]⟩
  left_inv lam := Subtype.ext (funext fun x ↦ by
    have hx : x.1 ∈ treeLevel k 0 :=
      mem_treeLevel_iff.mpr (Nat.le_zero.mp (mem_treeBall_iff.mp x.2))
    exact (lam.2.2.1 ⟨x.1, hx⟩).symm)
  right_inv _ := rfl

private theorem isEmpty_treeBallValid_zero_of_ne {D R : Type*} [Zero R] [LT R] (A : Matrix D D R)
    (k : ℕ) {rootCfg leafCfg : treeLevel k 0 → D} (hne : rootCfg ≠ leafCfg) :
    IsEmpty (treeBallValidSet A k 0 rootCfg leafCfg) := by
  refine ⟨fun lam ↦ hne (funext fun x ↦ ?_)⟩
  exact (lam.2.2.1 x).symm.trans (lam.2.2.2 x)

private theorem heq_treeBallValidSet {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {rootCfg : treeLevel k 0 → D} {m₁ m₂ : treeLevel k n → D} (hm : m₁ = m₂)
    {l₁ : treeBallValidSet A k n rootCfg m₁} {l₂ : treeBallValidSet A k n rootCfg m₂}
    (hl : l₁.1 = l₂.1) : l₁ ≍ l₂ := by
  subst hm
  exact heq_of_eq (Subtype.ext hl)

private theorem heq_pair_plift {α : Type*} {P : α → Type*} {Q : α → Prop}
    {a b : α} (hm : a = b) {pa : P a} {pb : P b} (hp : pa ≍ pb)
    (qa : Q a) (qb : Q b) : ((pa, PLift.up qa) : P a × PLift (Q a)) ≍ (pb, PLift.up qb) := by
  subst hm
  cases eq_of_heq hp
  rfl

private noncomputable def treeBallValidSuccEquiv {D R : Type*} [Zero R] [LT R] (A : Matrix D D R)
    (k n : ℕ) (rootCfg : treeLevel k 0 → D) (leafCfg : treeLevel k (n + 1) → D) :
    treeBallValidSet A k (n + 1) rootCfg leafCfg ≃
      Σ midCfg : treeLevel k n → D,
        treeBallValidSet A k n rootCfg midCfg ×
          PLift (levelTransition A k n midCfg leafCfg = 1) := by
  classical
  refine
    { toFun := fun lam ↦
        let midCfg : treeLevel k n → D := fun x ↦ lam.1 ⟨x.1, mem_treeBall_succ_of_level x.2⟩
        let lam₀ : treeBall k n → D := fun x ↦ lam.1 ⟨x.1, mem_treeBall_succ_of_le x.2⟩
        ⟨midCfg,
          ⟨lam₀,
            fun x hx g ↦ lam.2.1 ⟨x.1, mem_treeBall_succ_of_le x.2⟩ (Nat.lt_succ_of_lt hx) g,
            fun x ↦ lam.2.2.1 x,
            fun _ ↦ rfl⟩,
          PLift.up (levelTransition_eq_one_iff.mpr fun x g ↦ by
            have hstep := lam.2.1 ⟨x.1, mem_treeBall_succ_of_level x.2⟩
              (Nat.lt_succ_of_le (Nat.le_of_eq (mem_treeLevel_iff.mp x.2))) g
            have hleaf := lam.2.2.2 ⟨x.1 ++ [g], append_singleton_mem_treeLevel x.2 g⟩
            simpa [midCfg] using hleaf ▸ hstep)⟩
      invFun := fun ⟨midCfg, lam₀, htrans⟩ ↦
        ⟨fun x ↦ if hx : x.1.length ≤ n then lam₀.1 ⟨x.1, mem_treeBall_iff.mpr hx⟩
            else leafCfg ⟨x.1, mem_treeLevel_succ_of_not_le x.2 hx⟩,
          fun x hx g ↦ ?_,
          fun x ↦ ?_,
          fun x ↦ ?_⟩
      left_inv := fun lam ↦ ?_
      right_inv := fun ⟨midCfg, lam₀, ⟨htrans⟩⟩ ↦ ?_ }
  · dsimp only
    by_cases hxn : x.1.length < n
    · have hle : x.1.length ≤ n := hxn.le
      have hxg : (x.1 ++ [g]).length ≤ n := by simpa using hxn
      rw [dite_eq_left hle, dite_eq_left hxg]
      exact lam₀.2.1 ⟨x.1, mem_treeBall_iff.mpr hle⟩ hxn g
    · have hxeq : x.1.length = n := by
        have := mem_treeBall_iff.mp x.2
        omega
      have hle : x.1.length ≤ n := hxeq.le
      have hxgn : ¬ (x.1 ++ [g]).length ≤ n := by simp [hxeq]
      rw [dite_eq_left hle, dite_eq_right hxgn]
      have hxmid :
          lam₀.1 ⟨x.1, mem_treeBall_iff.mpr hle⟩ = midCfg ⟨x.1, mem_treeLevel_iff.mpr hxeq⟩ :=
        lam₀.2.2.2 ⟨x.1, mem_treeLevel_iff.mpr hxeq⟩
      rw [hxmid]
      exact (levelTransition_eq_one_iff.mp htrans.down) ⟨x.1, mem_treeLevel_iff.mpr hxeq⟩ g
  · dsimp only
    have hx0 : x.1.length ≤ n := by rw [mem_treeLevel_iff.mp x.2]; exact Nat.zero_le n
    rw [dite_eq_left hx0]
    exact lam₀.2.2.1 x
  · dsimp only
    have hnot : ¬ x.1.length ≤ n := by simp [mem_treeLevel_iff.mp x.2]
    rw [dite_eq_right hnot]
  · ext x
    dsimp only
    split_ifs with hx
    · rfl
    · exact (lam.2.2.2 ⟨x.1, mem_treeLevel_succ_of_not_le x.2 hx⟩).symm
  · have hmid : (fun x : treeLevel k n ↦
        if hx : x.1.length ≤ n then lam₀.1 ⟨x.1, mem_treeBall_iff.mpr hx⟩
        else leafCfg ⟨x.1, mem_treeLevel_succ_of_not_le (mem_treeBall_succ_of_level x.2) hx⟩) =
        midCfg := by
      ext x
      have hxle : x.1.length ≤ n := Nat.le_of_eq (mem_treeLevel_iff.mp x.2)
      rw [dite_eq_left hxle]
      exact lam₀.2.2.2 x
    refine Sigma.ext hmid ?_
    refine heq_pair_plift (P := fun m ↦ treeBallValidSet A k n rootCfg m)
      (Q := fun m ↦ levelTransition A k n m leafCfg = 1)
      hmid (heq_treeBallValidSet hmid ?_) _ htrans
    ext x
    exact dite_eq_left (mem_treeBall_iff.mp x.2)

/-- **Section 6 (Matrix products, line 1053)**: `(levelProd A k n) rootCfg leafCfg` equals the exact
number of valid labelings of $\Delta_n$ whose restriction to $L_0$ is `rootCfg` and whose
restriction to $L_n$ is `leafCfg`. -/
theorem levelProd_apply_eq_card {D R : Type*} [Fintype D] [Zero R] [LT R]
    (A : Matrix D D R) (k n : ℕ) (rootCfg : treeLevel k 0 → D) (leafCfg : treeLevel k n → D) :
    levelProd A k n rootCfg leafCfg = Nat.card (treeBallValidSet A k n rootCfg leafCfg) := by
  classical
  induction n with
  | zero =>
    rw [levelProd_zero_apply]
    by_cases heq : rootCfg = leafCfg
    · rw [ite_eq_left heq, Nat.card_congr (treeBallValidZeroEquiv A k heq),
        Nat.card_unique (α := Unit)]
    · have hempty : IsEmpty (treeBallValidSet A k 0 rootCfg leafCfg) :=
        isEmpty_treeBallValid_zero_of_ne A k heq
      have hzero : Nat.card (treeBallValidSet A k 0 rootCfg leafCfg) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl hempty)
      rw [ite_eq_right heq, hzero]
  | succ n ih =>
    rw [levelProd_succ_apply, Nat.card_congr (treeBallValidSuccEquiv A k n rootCfg leafCfg),
      Nat.card_sigma (α := treeLevel k n → D)]
    refine Finset.sum_congr rfl fun midCfg _ ↦ ?_
    rw [ih midCfg, Nat.card_prod]
    rcases isZeroOne_levelTransition A k n midCfg leafCfg with h0 | h1
    · have hempty : IsEmpty (PLift (levelTransition A k n midCfg leafCfg = 1)) :=
        ⟨fun ⟨p⟩ ↦ absurd (h0.symm.trans p) Nat.zero_ne_one⟩
      have hzero : Nat.card (PLift (levelTransition A k n midCfg leafCfg = 1)) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl hempty)
      rw [hzero, h0, mul_zero]
    · let e : PLift (levelTransition A k n midCfg leafCfg = 1) ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨h1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard : Nat.card (PLift (levelTransition A k n midCfg leafCfg = 1)) = 1 :=
        (Nat.card_congr e).trans (Nat.card_unique (α := Unit))
      rw [hcard, h1, mul_one]

/-- Membership in `finiteFollowerSet A k n i` is equivalent to nonemptiness of `treeBallValidSet A k
n (fun _ ↦ i) leafCfg`. -/
theorem mem_finiteFollowerSet_iff_nonempty_treeBallValidSet {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} {i : D} {leafCfg : treeLevel k n → D} :
    leafCfg ∈ finiteFollowerSet A k n i ↔
      (treeBallValidSet A k n (fun _ ↦ i) leafCfg).Nonempty := by
  refine ⟨fun ⟨lam, hlam, hroot, heq⟩ ↦ ?_, fun ⟨lam, hvalid, hroot, hleaf⟩ ↦ ?_⟩
  · refine ⟨fun x ↦ lam x.1, fun x hx g ↦ hlam x.1 hx g, fun x ↦ ?_, fun x ↦ congrFun heq x⟩
    have hxnil : x.1 = [] := List.eq_nil_of_length_eq_zero (mem_treeLevel_iff.mp x.2)
    simpa [hxnil] using hroot
  · classical
    refine ⟨fun x ↦ if hx : x ∈ treeBall k n then lam ⟨x, hx⟩ else i, fun x hx g ↦ ?_, ?_, ?_⟩
    · dsimp only
      have hxg : x ++ [g] ∈ treeBall k n := append_singleton_mem_treeBall hx g
      rw [dite_eq_left (mem_treeBall_iff.mpr hx.le), dite_eq_left hxg]
      exact hvalid ⟨x, mem_treeBall_iff.mpr hx.le⟩ hx g
    · dsimp only
      have h0 : ([] : List (Fin k)) ∈ treeBall k n := mem_treeBall_iff.mpr (Nat.zero_le n)
      rw [dite_eq_left h0]
      exact hroot ⟨[], mem_treeLevel_iff.mpr rfl⟩
    · ext x
      dsimp only
      have hx : x.1 ∈ treeBall k n := treeLevel_subset_treeBall k n x.2
      rw [dite_eq_left hx]
      exact hleaf x

/-- `0 < levelProd A k n (fun _ ↦ i) leafCfg` iff `leafCfg ∈ finiteFollowerSet A k n i`. -/
theorem levelProd_pos_iff_mem_finiteFollowerSet {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} {i : D} {leafCfg : treeLevel k n → D} :
    0 < levelProd A k n (fun _ ↦ i) leafCfg ↔ leafCfg ∈ finiteFollowerSet A k n i := by
  rw [levelProd_apply_eq_card, Nat.card_pos_iff,
    mem_finiteFollowerSet_iff_nonempty_treeBallValidSet]
  exact ⟨fun ⟨⟨lam, hlam⟩, _⟩ ↦ ⟨lam, hlam⟩, fun ⟨lam, hlam⟩ ↦ ⟨⟨⟨lam, hlam⟩⟩, Subtype.finite⟩⟩

/-- Two symbols `i, j` have equal finite follower sets on $L_n$ iff rows `fun _ ↦ i` and
`fun _ ↦ j` of `levelProd A k n` have positive entries in the exact same columns. -/
theorem finiteFollowerSet_eq_iff_levelProd_pos {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} {i j : D} :
    finiteFollowerSet A k n i = finiteFollowerSet A k n j ↔
      ∀ leafCfg : treeLevel k n → D,
        (0 < levelProd A k n (fun _ ↦ i) leafCfg ↔
          0 < levelProd A k n (fun _ ↦ j) leafCfg) := by
  rw [Set.ext_iff]
  simp only [levelProd_pos_iff_mem_finiteFollowerSet]

/-- **Section 6 (Matrix products, line 1054, repaired)**: under row-essentiality, $A \in P(k, n)$
if and only if all rows of `levelProd A k n` are identical mod $0$ (positive in the exact same
columns). -/
theorem isFair_iff_levelProd_same_support_of_essential {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} (hrow : ∀ a : D, ∃ b : D, 0 < A a b) (k n : ℕ) :
    IsFair A k n ↔
      ∀ i j : D, ∀ leafCfg : treeLevel k n → D,
        (0 < levelProd A k n (fun _ ↦ i) leafCfg ↔
          0 < levelProd A k n (fun _ ↦ j) leafCfg) := by
  rw [isFair_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← finiteFollowerSet_eq_arrivalSet_of_essential hrow k n i,
    ← finiteFollowerSet_eq_arrivalSet_of_essential hrow k n j,
    finiteFollowerSet_eq_iff_levelProd_pos]

/-- **Section 6 (Matrix products, line 1054)**: unconditionally (without row-essentiality), if all
rows of `levelProd A k n` are identical mod $0$ (positive in the exact same columns), then
$A \in P(k, n)$. -/
theorem isFair_of_levelProd_same_support {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ}
    (hsame : ∀ i j : D, ∀ leafCfg : treeLevel k n → D,
      (0 < levelProd A k n (fun _ ↦ i) leafCfg ↔
        0 < levelProd A k n (fun _ ↦ j) leafCfg)) :
    IsFair A k n := by
  by_cases hn0 : n = 0
  · subst hn0
    intro i j
    have hij : i = j := by
      have hpos : 0 < levelProd A k 0 (fun _ ↦ j) (fun _ ↦ i) := by
        rw [← hsame i j (fun _ ↦ i), levelProd_zero_apply]
        simp
      rw [levelProd_zero_apply] at hpos
      by_contra hne
      have hfne : (fun _ : treeLevel k 0 ↦ j) ≠ (fun _ ↦ i) := fun h ↦
        hne (congrFun h ⟨[], mem_treeLevel_iff.mpr rfl⟩).symm
      simp [hfne] at hpos
    rw [hij]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hk0 : k = 0
    · subst hk0
      intro i j
      have huniv : ∀ a : D, arrivalSet A [] (treeLevel 0 n) a = Set.univ := fun a ↦
        Set.eq_univ_iff_forall.mpr fun xi ↦
          ⟨fun _ ↦ a, mem_treeShift_iff.mpr fun _ g ↦ Fin.elim0 g, rfl,
            funext fun ⟨x, hx⟩ ↦ by
              cases x with
              | nil => exact absurd (mem_treeLevel_iff.mp hx).symm hn0
              | cons g _ => exact Fin.elim0 g⟩
      rw [huniv i, huniv j]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hex : ∃ (i₀ : D) (leafCfg₀ : treeLevel k n → D),
          0 < levelProd A k n (fun _ ↦ i₀) leafCfg₀
      · obtain ⟨i₀, leafCfg₀, hpos0⟩ := hex
        have hrow : ∀ a : D, ∃ b : D, 0 < A a b := fun a ↦ by
          have hpos : 0 < levelProd A k n (fun _ ↦ a) leafCfg₀ :=
            (hsame i₀ a leafCfg₀).mp hpos0
          obtain ⟨lam, hvalid, hroot, _⟩ :=
            mem_finiteFollowerSet_iff_nonempty_treeBallValidSet.mp
              (levelProd_pos_iff_mem_finiteFollowerSet.mp hpos)
          let g0 : Fin k := ⟨0, hk1⟩
          have hstep := hvalid ⟨[], mem_treeBall_iff.mpr (Nat.zero_le n)⟩ hn1 g0
          rw [hroot ⟨[], mem_treeLevel_iff.mpr rfl⟩] at hstep
          exact ⟨lam ⟨[g0], append_singleton_mem_treeBall (x := []) hn1 g0⟩, hstep⟩
        exact (isFair_iff_levelProd_same_support_of_essential hrow k n).mpr hsame
      · push Not at hex
        intro i j
        have hempty : ∀ a : D, arrivalSet A [] (treeLevel k n) a = ∅ := fun a ↦
          Set.eq_empty_of_forall_notMem fun xi hxi ↦ by
            have h0 := hex a xi
            have hpos := levelProd_pos_iff_mem_finiteFollowerSet.mpr
              (arrivalSet_subset_finiteFollowerSet A k n a hxi)
            exact absurd hpos (Nat.not_lt.mpr h0)
        rw [hempty i, hempty j]

/-- **Section 6 (Matrix products, line 1055, repaired)**: under row-essentiality, $A \in P^*(k, n)$
if and only if every entry of `levelProd A k n` is positive. -/
theorem isComplete_iff_forall_levelProd_pos_of_essential {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} (hrow : ∀ a : D, ∃ b : D, 0 < A a b) (k n : ℕ) :
    IsComplete A k n ↔
      ∀ (i : D) (leafCfg : treeLevel k n → D), 0 < levelProd A k n (fun _ ↦ i) leafCfg := by
  rw [isComplete_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← finiteFollowerSet_eq_arrivalSet_of_essential hrow k n i, Set.eq_univ_iff_forall]
  simp only [levelProd_pos_iff_mem_finiteFollowerSet]

/-- **Section 6 (Matrix products, line 1055)**: for `1 ≤ k` and `1 ≤ n`, $A \in P^*(k, n)$ if
and only if every entry of `levelProd A k n` is positive (row-essentiality holds automatically on
both sides when `1 ≤ k` and `1 ≤ n`). -/
theorem isComplete_iff_forall_levelProd_pos {D R : Type*} [Fintype D] [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsComplete A k n ↔
      ∀ (i : D) (leafCfg : treeLevel k n → D), 0 < levelProd A k n (fun _ ↦ i) leafCfg := by
  refine ⟨fun hcomp i leafCfg ↦ ?_, fun hpos i ↦ ?_⟩
  · have hmem : leafCfg ∈ arrivalSet A [] (treeLevel k n) i := by rw [hcomp i]; trivial
    exact levelProd_pos_iff_mem_finiteFollowerSet.mpr
      (arrivalSet_subset_finiteFollowerSet A k n i hmem)
  · have hrow : ∀ a : D, ∃ b : D, 0 < A a b := fun a ↦ by
      obtain ⟨lam, hvalid, hroot, _⟩ :=
        mem_finiteFollowerSet_iff_nonempty_treeBallValidSet.mp
          (levelProd_pos_iff_mem_finiteFollowerSet.mp (hpos a (fun _ ↦ a)))
      let g0 : Fin k := ⟨0, hk⟩
      have hroot' := hroot ⟨[], mem_treeLevel_iff.mpr rfl⟩
      have hstep := hvalid ⟨[], mem_treeBall_iff.mpr (Nat.zero_le n)⟩ hn g0
      rw [hroot'] at hstep
      exact ⟨lam ⟨[g0], append_singleton_mem_treeBall (x := []) hn g0⟩, hstep⟩
    exact (isComplete_iff_forall_levelProd_pos_of_essential hrow k n).mpr hpos i

/-- **Erratum 5 (row-essentiality aspect of line 1054)**:
`SymbolicDynamics.FullShift.sinkMarkovMatrix` is vacuously in `P(2, 1)`
(`treeShift 2 sinkMarkovMatrix = ∅`), yet rows `false` and `true` of
`levelProd sinkMarkovMatrix 2 1` do not have identical supports (`0 < levelProd ... false
(fun _ ↦ true)` while `levelProd ... true (fun _ ↦ true) = 0`). -/
theorem erratum_matrix_products_essential_counterexample :
    SymbolicDynamics.FullShift.sinkMarkovMatrix.IsZeroOne ∧
    IsFair SymbolicDynamics.FullShift.sinkMarkovMatrix 2 1 ∧
    0 < levelProd SymbolicDynamics.FullShift.sinkMarkovMatrix 2 1
      (fun _ ↦ false) (fun _ ↦ true) ∧
    levelProd SymbolicDynamics.FullShift.sinkMarkovMatrix 2 1
      (fun _ ↦ true) (fun _ ↦ true) = 0 := by
  refine ⟨SymbolicDynamics.FullShift.isZeroOne_sinkMarkovMatrix, fun i j ↦ ?_, ?_, ?_⟩
  · have h0 : ∀ a : Bool, arrivalSet SymbolicDynamics.FullShift.sinkMarkovMatrix []
        (treeLevel 2 1) a = ∅ := fun a ↦ Set.eq_empty_of_forall_notMem fun xi ⟨lam, hlam, _⟩ ↦ by
      rw [mem_treeShift_iff] at hlam
      have h0 := hlam [] 0
      have h1 := hlam [0] 0
      cases hl0 : lam [0] <;> simp [hl0] at h0 h1
    rw [h0 i, h0 j]
  · rw [levelProd_pos_iff_mem_finiteFollowerSet, mem_finiteFollowerSet_iff]
    refine ⟨fun x ↦ if x = [] then false else true, fun x hx _ ↦ ?_, rfl, ?_⟩
    · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hx)
      simp
    · ext ⟨x, hx⟩
      have hxne : x ≠ [] := fun h0 ↦ by simp [h0] at hx
      simp [hxne]
  · refine Nat.eq_zero_of_not_pos fun hpos ↦ ?_
    rw [levelProd_pos_iff_mem_finiteFollowerSet, mem_finiteFollowerSet_iff] at hpos
    obtain ⟨lam, hlam, hroot, _⟩ := hpos
    have h0 := hlam [] Nat.zero_lt_one 0
    rw [hroot] at h0
    simp at h0

end MatrixProducts

/-! ### Part 3: Completeness of the $1$-tree shift from matrix powers -/

section OneTreePowers

private theorem exists_walk_of_natPow_pos {D : Type*} [Fintype D] {A : Matrix D D ℕ} :
    ∀ {n : ℕ} {i j : D}, 0 < (A.natPow n) i j →
      ∃ p : ℕ → D, p 0 = i ∧ p n = j ∧ ∀ m < n, 0 < A (p m) (p (m + 1))
  | 0, i, j, hpos => by
    classical
    have hij : i = j := by by_contra hne; simp [hne] at hpos
    exact ⟨fun _ ↦ i, rfl, hij, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | n + 1, i, j, hpos => by
    rw [Matrix.natPow_succ', Matrix.mul_apply] at hpos
    obtain ⟨c, _, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hc : 0 < A i c * (A.natPow n) c j := Nat.pos_of_ne_zero hcne
    obtain ⟨q, hq0, hqn, hq⟩ := exists_walk_of_natPow_pos (Nat.pos_of_mul_pos_left hc)
    refine ⟨fun m ↦ match m with | 0 => i | r + 1 => q r, rfl, hqn, fun m hm ↦ ?_⟩
    cases m with
    | zero => simpa [hq0] using Nat.pos_of_mul_pos_right hc
    | succ r => exact hq r (Nat.succ_lt_succ_iff.mp hm)

private theorem natPow_pos_of_walk {D : Type*} [Fintype D] {A : Matrix D D ℕ} {p : ℕ → D} :
    ∀ {n : ℕ}, (∀ m < n, 0 < A (p m) (p (m + 1))) → 0 < (A.natPow n) (p 0) (p n)
  | 0, _ => by classical simp
  | n + 1, hp => by
    have ih := natPow_pos_of_walk (A := A) (p := p) (n := n) fun m hm ↦ hp m (Nat.lt_succ_of_lt hm)
    rw [Matrix.natPow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (Nat.mul_pos ih (hp n (Nat.lt_succ_self n)))
      (Finset.single_le_sum (f := fun c ↦ (A.natPow n) (p 0) c * A c (p (n + 1)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (p n)))

/-- On a row-essential `ℕ`-matrix `A`, if `0 < (A.natPow n) i j` for all `i, j`, then
`IsComplete A 1 n` ($A \in P^*(1, n)$). -/
theorem isComplete_one_of_natPow_pos_of_essential {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    (hrow : ∀ a : D, ∃ b : D, 0 < A a b) {n : ℕ} (hpow : ∀ i j : D, 0 < (A.natPow n) i j) :
    IsComplete A 1 n := by
  intro i
  ext xi
  simp only [mem_arrivalSet_iff, mem_univ, iff_true]
  let tip : treeLevel 1 n := ⟨List.replicate n 0, by simp⟩
  obtain ⟨c, hc0, hcn, hstep⟩ := exists_walk_of_natPow_pos (hpow i (xi tip))
  obtain ⟨lam, hlam, hroot, htip⟩ := exists_treeShift_of_path (k := 1) le_rfl hrow c hstep
  refine ⟨lam, hlam, hroot.trans hc0, ?_⟩
  ext ⟨x, hx⟩
  obtain rfl : x = List.replicate n 0 := eq_replicate_zero_of_mem_treeLevel_one hx
  exact htip.trans hcn

/-- **Section 4 (`\label{ex:ex3}`, line 670)**: for `1 ≤ n`, if `(A.natPow n) i j > 0` for all
`i, j : D`, then `IsComplete A 1 n` (and hence `IsFair A 1 n`), since row-essentiality follows
automatically from positive entries of `A.natPow n` when `1 ≤ n`. -/
theorem isComplete_one_of_natPow_pos {D : Type*} [Fintype D] {A : Matrix D D ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hpow : ∀ i j : D, 0 < (A.natPow n) i j) : IsComplete A 1 n := by
  have hrow : ∀ a : D, ∃ b : D, 0 < A a b := fun a ↦ by
    obtain ⟨p, hp0, _, hstep⟩ := exists_walk_of_natPow_pos (hpow a a)
    exact ⟨p 1, hp0 ▸ hstep 0 hn⟩
  exact isComplete_one_of_natPow_pos_of_essential hrow hpow

/-- Ring-power version of `isComplete_one_of_natPow_pos`. -/
theorem isComplete_one_of_pow_pos {D : Type*} [Fintype D] [DecidableEq D] {A : Matrix D D ℕ}
    {n : ℕ} (hn : 1 ≤ n) (hpow : ∀ i j : D, 0 < (A ^ n) i j) : IsComplete A 1 n :=
  isComplete_one_of_natPow_pos hn fun i j ↦ by simpa [Matrix.natPow_eq_pow] using hpow i j

/-- Characterization of $A \in P^*(1, n)$ under row-essentiality: `IsComplete A 1 n` iff
`∀ i j, 0 < (A.natPow n) i j`. -/
theorem isComplete_one_iff_natPow_pos_of_essential {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    (hrow : ∀ a : D, ∃ b : D, 0 < A a b) (n : ℕ) :
    IsComplete A 1 n ↔ ∀ i j : D, 0 < (A.natPow n) i j := by
  refine ⟨fun hcomp i j ↦ ?_, isComplete_one_of_natPow_pos_of_essential hrow⟩
  let xi : treeLevel 1 n → D := fun _ ↦ j
  have hmem : xi ∈ arrivalSet A [] (treeLevel 1 n) i := by rw [hcomp i]; trivial
  obtain ⟨lam, hlam, hroot, heq⟩ := hmem
  rw [mem_treeShift_iff] at hlam
  let p : ℕ → D := fun m ↦ lam (List.replicate m (0 : Fin 1))
  have hp0 : p 0 = i := by simpa [p] using hroot
  have hpn : p n = j := by
    have hmem_tip : List.replicate n (0 : Fin 1) ∈ treeLevel 1 n := by simp
    exact congrFun heq ⟨List.replicate n 0, hmem_tip⟩
  rw [← hp0, ← hpn]
  exact natPow_pos_of_walk fun m _ ↦ by
    simpa [p, List.replicate_succ'] using hlam (List.replicate m (0 : Fin 1)) 0

end OneTreePowers

end Papers.«arxiv_2406_13033»
