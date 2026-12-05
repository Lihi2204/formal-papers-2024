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

public import Papers.arxiv_2406_13033.Basic

/-!
# Symbol Replacement Relations on Finite Regular Trees

Section 3 results from *Arrival of information at a target set in a network* (`arXiv:2406.13033`,
`Arrival2025_03_14.tex`): valid labelings on finite trees $\Delta_n$, the replacement relation
$i \Rightarrow_n j$ and $i \Rightarrow j$ (Definition 3.1), the $n$-follower sets
$\mathcal{F}_n(a)$ (Definition 3.2), monotonicity in height (Proposition 3.3), row-move criteria
(Proposition 3.4, Remark 3.5, Proposition 3.6, Remark 3.7, Proposition 3.8, and Remark 3.9), plus
sharpness counterexamples and repairs under row-essentiality and source/target disjointness.

## Main declarations

* `Papers.arxiv_2406_13033.IsAllowedSubtree`, `Papers.arxiv_2406_13033.CanReplaceAt`,
  `Papers.arxiv_2406_13033.CanReplace`, `Papers.arxiv_2406_13033.finiteFollowerSet`.
* `Papers.arxiv_2406_13033.canReplaceAt_iff_finiteFollowerSet_subset`,
  `Papers.arxiv_2406_13033.finiteFollowerSet_eq_arrivalSet_of_essential`,
  `Papers.arxiv_2406_13033.erratum_eq246_sinkMarkovMatrix_counterexample`,
  `Papers.arxiv_2406_13033.canReplaceAt_iff_arrivalSet_subset_of_essential`.
* `Papers.arxiv_2406_13033.canReplaceAt_le` (Proposition 3.3),
  `Papers.arxiv_2406_13033.canReplaceAt_zero`,
  `Papers.arxiv_2406_13033.canReplaceAt_one_of_support_le`,
  `Papers.arxiv_2406_13033.canReplaceAt_one_of_row_le`,
  `Papers.arxiv_2406_13033.canReplace_trans`.
* `Papers.arxiv_2406_13033.canReplaceAt_succ_of_forall_pos`,
  `Papers.arxiv_2406_13033.singleMoveVec`, `Papers.arxiv_2406_13033.singleMoveRow`,
  `Papers.arxiv_2406_13033.foldSingleMoves`,
  `Papers.arxiv_2406_13033.canReplaceAt_succ_of_singleMoveRow` (Proposition 3.4 and Remark 3.5).
* `Papers.arxiv_2406_13033.multiMoveRow`,
  `Papers.arxiv_2406_13033.foldSingleMoves_perm_of_disjoint`,
  `Papers.arxiv_2406_13033.foldSingleMoves_eq_multiMoveRow_of_perm`,
  `Papers.arxiv_2406_13033.erratumSeveralMatrix`,
  `Papers.arxiv_2406_13033.erratum_prop_several_overlap_counterexample`,
  `Papers.arxiv_2406_13033.erratum_prop_several_sequential_order_counterexample`,
  `Papers.arxiv_2406_13033.canReplaceAt_succ_of_multiMoveRow` (repaired Proposition 3.6),
  `Papers.arxiv_2406_13033.finiteFollowerSet_succ_subset_of_multiFollower` (Proposition 3.8),
  `Papers.arxiv_2406_13033.canReplaceAt_succ_of_multiFollower`,
  `Papers.arxiv_2406_13033.canReplaceAt_succ_of_row_le`.

## Source correspondence

* `Arrival2025_03_14.tex`, Section 3:
  - Definition 3.1: `IsAllowedSubtree`, `CanReplaceAt`, `CanReplace`.
  - Remark after Definition 3.1 & Definition 3.2: `finiteFollowerSet`,
    `canReplaceAt_iff_finiteFollowerSet_subset`, `erratum_eq246_sinkMarkovMatrix_counterexample`,
    `canReplaceAt_iff_arrivalSet_subset_of_essential`.
  - Proposition 3.3: `canReplaceAt_le`.
  - $A_i \le A_j \implies i \Rightarrow_1 j$: `canReplaceAt_one_of_support_le`,
    `canReplaceAt_one_of_row_le`.
  - Proposition 3.4 & Remark 3.5: `singleMoveRow`, `canReplaceAt_succ_of_singleMoveRow`.
  - Proposition 3.6 & Remark 3.7: `multiMoveRow`, `singleMoveVec`, `foldSingleMoves`,
    `foldSingleMoves_perm_of_disjoint`, `foldSingleMoves_eq_multiMoveRow_of_perm`,
    `foldSingleMoves_ofFn_perm_eq_multiMoveRow`, `erratum_prop_several_overlap_counterexample`,
    `erratum_prop_several_sequential_order_counterexample`, `canReplaceAt_succ_of_multiMoveRow`.
  - Proposition 3.8 & Remark 3.9: `finiteFollowerSet_succ_subset_of_multiFollower`,
    `canReplaceAt_succ_of_multiFollower`, `canReplaceAt_succ_of_row_le`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Finite-tree validity, replacement relations, and follower sets -/

section SubtreeRelations

variable {D R : Type*}

/-- Validity of a labeling `lam : List (Fin k) → D` on the finite $k$-tree $\Delta_n$: every
edge `(x, x ++ [g])` with `x.length < n` satisfies `0 < A (lam x) (lam (x ++ [g]))`. -/
def IsAllowedSubtree [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (lam : List (Fin k) → D) : Prop :=
  ∀ x : List (Fin k), x.length < n → ∀ g : Fin k, 0 < A (lam x) (lam (x ++ [g]))

/-- Definitional expansion of `IsAllowedSubtree`. -/
theorem isAllowedSubtree_def [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (lam : List (Fin k) → D) :
    IsAllowedSubtree A k n lam =
      ∀ x : List (Fin k), x.length < n → ∀ g : Fin k, 0 < A (lam x) (lam (x ++ [g])) :=
  rfl

/-- Characterization of `IsAllowedSubtree A k n lam`. -/
@[simp, grind =]
theorem isAllowedSubtree_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam : List (Fin k) → D} :
    IsAllowedSubtree A k n lam ↔
      ∀ x : List (Fin k), x.length < n → ∀ g : Fin k, 0 < A (lam x) (lam (x ++ [g])) :=
  Iff.rfl

/-- `IsAllowedSubtree` on `treeBall k n` depends only on labels inside `treeBall k n`. -/
theorem isAllowedSubtree_congr [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam₁ lam₂ : List (Fin k) → D} (h : ∀ x : List (Fin k), x.length ≤ n → lam₁ x = lam₂ x) :
    IsAllowedSubtree A k n lam₁ ↔ IsAllowedSubtree A k n lam₂ := by
  refine forall₂_congr fun x hx ↦ forall_congr' fun g ↦ ?_
  have hx1 : (x ++ [g]).length ≤ n := by simp; omega
  rw [h x hx.le, h (x ++ [g]) hx1]

/-- Any infinite labeling in `treeShift k A` restricts to a valid labeling of $\Delta_n$. -/
theorem isAllowedSubtree_of_mem_treeShift [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} (n : ℕ)
    {lam : List (Fin k) → D} (hlam : lam ∈ treeShift k A) : IsAllowedSubtree A k n lam := by
  rw [mem_treeShift_iff] at hlam
  exact fun x _ g ↦ hlam x g

/-- Replacing `A` by `supportMatrix A` preserves `IsAllowedSubtree`. -/
theorem isAllowedSubtree_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam : List (Fin k) → D} :
    IsAllowedSubtree (supportMatrix A) k n lam ↔ IsAllowedSubtree A k n lam := by
  simp [isAllowedSubtree_iff]

/-- Every labeling valid on $\Delta_n$ is valid on $\Delta_m$ for `m ≤ n`. -/
theorem isAllowedSubtree_mono [Zero R] [LT R] {A : Matrix D D R} {k m n : ℕ} (hmn : m ≤ n)
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k n lam) : IsAllowedSubtree A k m lam :=
  fun x hx g ↦ hlam x (lt_of_lt_of_le hx hmn) g

/-- Subtree restriction (`fun y ↦ lam (g :: y)`) of a valid labeling on $\Delta_{n + 1}$ is valid
on $\Delta_n$. -/
theorem isAllowedSubtree_cons [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {lam : List (Fin k) → D} (hlam : IsAllowedSubtree A k (n + 1) lam) (g : Fin k) :
    IsAllowedSubtree A k n (fun y ↦ lam (g :: y)) := fun y hy g' ↦ by
  simpa [List.cons_append] using hlam (g :: y) (by simpa using hy) g'

/-- **Definition (`\label{def:relation}`, finite-height)**: $i \Rightarrow_n j$ means that every
valid labeling of $\Delta_n$ with root `i` has a valid labeling of $\Delta_n$ with root `j`
agreeing with it on level $L_n$. -/
def CanReplaceAt [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (i j : D) : Prop :=
  ∀ lam : List (Fin k) → D, IsAllowedSubtree A k n lam → lam [] = i →
    ∃ lam' : List (Fin k) → D, IsAllowedSubtree A k n lam' ∧ lam' [] = j ∧
      ∀ x ∈ treeLevel k n, lam' x = lam x

/-- Definitional expansion of `CanReplaceAt`. -/
theorem canReplaceAt_def [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (i j : D) :
    CanReplaceAt A k n i j =
      ∀ lam : List (Fin k) → D, IsAllowedSubtree A k n lam → lam [] = i →
        ∃ lam' : List (Fin k) → D, IsAllowedSubtree A k n lam' ∧ lam' [] = j ∧
          ∀ x ∈ treeLevel k n, lam' x = lam x :=
  rfl

/-- Characterization of `CanReplaceAt A k n i j`. -/
@[grind =]
theorem canReplaceAt_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} {i j : D} :
    CanReplaceAt A k n i j ↔
      ∀ lam : List (Fin k) → D, IsAllowedSubtree A k n lam → lam [] = i →
        ∃ lam' : List (Fin k) → D, IsAllowedSubtree A k n lam' ∧ lam' [] = j ∧
          ∀ x ∈ treeLevel k n, lam' x = lam x :=
  Iff.rfl

@[simp]
theorem canReplaceAt_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} {i j : D} :
    CanReplaceAt (supportMatrix A) k n i j ↔ CanReplaceAt A k n i j := by
  simp [canReplaceAt_iff]

/-- **Definition (`\label{def:relation}`, eventual)**: $i \Rightarrow j$ holds when
$i \Rightarrow_n j$ for some height $n$. -/
def CanReplace [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) (i j : D) : Prop :=
  ∃ n : ℕ, CanReplaceAt A k n i j

/-- Definitional expansion of `CanReplace`. -/
theorem canReplace_def [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) (i j : D) :
    CanReplace A k i j = ∃ n : ℕ, CanReplaceAt A k n i j := rfl

/-- Characterization of `CanReplace A k i j`. -/
@[simp, grind =]
theorem canReplace_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} {i j : D} :
    CanReplace A k i j ↔ ∃ n : ℕ, CanReplaceAt A k n i j := Iff.rfl

theorem canReplace_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} {i j : D} :
    CanReplace (supportMatrix A) k i j ↔ CanReplace A k i j := by
  simp [canReplace_iff]

/-- **Definition (`\label{def:follower}`)**: the $n$-follower set $\mathcal{F}_n(a)$ of
configurations on level $L_n$ realized by allowed labelings of $\Delta_n^a$. -/
def finiteFollowerSet [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (a : D) :
    Set (treeLevel k n → D) :=
  {xi | ∃ lam : List (Fin k) → D, IsAllowedSubtree A k n lam ∧ lam [] = a ∧
    (fun x : treeLevel k n ↦ lam x.1) = xi}

/-- Definitional expansion of `finiteFollowerSet`. -/
theorem finiteFollowerSet_def [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (a : D) :
    finiteFollowerSet A k n a =
      {xi | ∃ lam : List (Fin k) → D, IsAllowedSubtree A k n lam ∧ lam [] = a ∧
        (fun x : treeLevel k n ↦ lam x.1) = xi} := rfl

/-- Membership characterization for `finiteFollowerSet A k n a`. -/
@[simp, grind =]
theorem mem_finiteFollowerSet_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} {a : D}
    {xi : treeLevel k n → D} :
    xi ∈ finiteFollowerSet A k n a ↔
      ∃ lam : List (Fin k) → D, IsAllowedSubtree A k n lam ∧ lam [] = a ∧
        (fun x : treeLevel k n ↦ lam x.1) = xi := Iff.rfl

@[simp]
theorem finiteFollowerSet_supportMatrix [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (a : D) :
    finiteFollowerSet (supportMatrix A) k n a = finiteFollowerSet A k n a := by
  ext xi
  simp

/-- Equation (258–260): $a \Rightarrow_n b$ if and only if
$\mathcal{F}_n(a) \subseteq \mathcal{F}_n(b)$. -/
theorem canReplaceAt_iff_finiteFollowerSet_subset [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    {a b : D} :
    CanReplaceAt A k n a b ↔ finiteFollowerSet A k n a ⊆ finiteFollowerSet A k n b := by
  refine ⟨fun hab xi hxi ↦ ?_, fun hsub lam hlam hroot ↦ ?_⟩
  · obtain ⟨lam, hlam, hroot, rfl⟩ := hxi
    obtain ⟨lam', hlam', hroot', hagree⟩ := hab lam hlam hroot
    refine ⟨lam', hlam', hroot', funext fun ⟨x, hx⟩ ↦ hagree x hx⟩
  · have hmem : (fun x : treeLevel k n ↦ lam x.1) ∈ finiteFollowerSet A k n a :=
      ⟨lam, hlam, hroot, rfl⟩
    obtain ⟨lam', hlam', hroot', heq⟩ := hsub hmem
    exact ⟨lam', hlam', hroot', fun x hx ↦ congrFun heq ⟨x, hx⟩⟩

/-- At height `0`, $i \Rightarrow_0 j$ holds if and only if $i = j$. -/
@[simp]
theorem canReplaceAt_zero [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} {i j : D} :
    CanReplaceAt A k 0 i j ↔ i = j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨lam', _, hroot', hagree⟩ :=
      h (fun _ ↦ i) (fun _ hx ↦ absurd hx (Nat.not_lt_zero _)) rfl
    exact (hagree [] (mem_treeLevel_iff.mpr rfl)).symm.trans hroot'
  · rintro rfl lam hlam hroot
    exact ⟨lam, hlam, hroot, fun _ _ ↦ rfl⟩

/-- Reflexivity of `CanReplaceAt`. -/
theorem canReplaceAt_refl [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) (i : D) :
    CanReplaceAt A k n i i := fun lam hlam hroot ↦ ⟨lam, hlam, hroot, fun _ _ ↦ rfl⟩

/-- Transitivity of `CanReplaceAt`. -/
theorem canReplaceAt_trans [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} {i j l : D}
    (hij : CanReplaceAt A k n i j) (hjl : CanReplaceAt A k n j l) :
    CanReplaceAt A k n i l :=
  canReplaceAt_iff_finiteFollowerSet_subset.mpr
    ((canReplaceAt_iff_finiteFollowerSet_subset.mp hij).trans
      (canReplaceAt_iff_finiteFollowerSet_subset.mp hjl))

/-- Every valid infinite tree labeling restricts into `finiteFollowerSet`. -/
theorem arrivalSet_subset_finiteFollowerSet [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ)
    (a : D) :
    arrivalSet A [] (treeLevel k n) a ⊆ finiteFollowerSet A k n a := by
  rintro xi ⟨lam, hlam, hroot, rfl⟩
  exact ⟨lam, isAllowedSubtree_of_mem_treeShift n hlam, hroot, rfl⟩

/-- Under row-essentiality (`∀ u, ∃ v, 0 < A u v`), `finiteFollowerSet A k n a` coincides with
the infinite-tree `arrivalSet A [] (treeLevel k n) a`. -/
theorem finiteFollowerSet_eq_arrivalSet_of_essential [Zero R] [LT R] {A : Matrix D D R}
    (hrow : ∀ u : D, ∃ v : D, 0 < A u v) (k n : ℕ) (a : D) :
    finiteFollowerSet A k n a = arrivalSet A [] (treeLevel k n) a := by
  refine Subset.antisymm (fun xi hxi ↦ ?_) (arrivalSet_subset_finiteFollowerSet A k n a)
  obtain ⟨lam₀, hlam₀, hroot₀, rfl⟩ := hxi
  obtain ⟨lam, hlam, hagree⟩ := exists_treeShift_agree_on_treeBall hrow lam₀ hlam₀
  refine ⟨lam, hlam, (hagree [] (Nat.zero_le n)).trans hroot₀, ?_⟩
  ext ⟨x, hx⟩
  exact hagree x (Nat.le_of_eq (mem_treeLevel_iff.mp hx))

/-- **Repaired Equation (246)**: when `A` is row-essential, `i ⇒_n j` holds on finite trees
$\Delta_n$ if and only if $\mathcal{A}(i, \epsilon, L_n) \subseteq \mathcal{A}(j, \epsilon, L_n)$.
-/
theorem canReplaceAt_iff_arrivalSet_subset_of_essential [Zero R] [LT R] {A : Matrix D D R}
    (hrow : ∀ u : D, ∃ v : D, 0 < A u v) {k n : ℕ} {i j : D} :
    CanReplaceAt A k n i j ↔
      arrivalSet A [] (treeLevel k n) i ⊆ arrivalSet A [] (treeLevel k n) j := by
  rw [canReplaceAt_iff_finiteFollowerSet_subset,
    finiteFollowerSet_eq_arrivalSet_of_essential hrow k n i,
    finiteFollowerSet_eq_arrivalSet_of_essential hrow k n j]

/-- Under row-essentiality, `A ∈ P(k, n)` if and only if `∀ i j, CanReplaceAt A k n i j`. -/
theorem isFair_iff_forall_canReplaceAt_of_essential [Zero R] [LT R] {A : Matrix D D R}
    (hrow : ∀ u : D, ∃ v : D, 0 < A u v) {k n : ℕ} :
    IsFair A k n ↔ ∀ i j : D, CanReplaceAt A k n i j := by
  rw [isFair_iff]
  refine ⟨fun hfair i j ↦ ?_, fun hcan i j ↦ ?_⟩
  · exact (canReplaceAt_iff_arrivalSet_subset_of_essential hrow).mpr (hfair i j).subset
  · exact Subset.antisymm
      ((canReplaceAt_iff_arrivalSet_subset_of_essential hrow).mp (hcan i j))
      ((canReplaceAt_iff_arrivalSet_subset_of_essential hrow).mp (hcan j i))

/-- **Erratum 2 counterexample (Section 3, line 246)**: without row-essentiality, infinite-tree
inclusion $\mathcal{A}(i, \epsilon, L_n) \subseteq \mathcal{A}(j, \epsilon, L_n)$ can hold
vacuously (`treeShift 2 sinkMarkovMatrix = ∅`) while finite-tree replacement `false ⇒_1 true`
fails (`¬ CanReplaceAt sinkMarkovMatrix 2 1 false true`). -/
theorem erratum_eq246_sinkMarkovMatrix_counterexample :
    SymbolicDynamics.FullShift.sinkMarkovMatrix.IsZeroOne ∧
    arrivalSet SymbolicDynamics.FullShift.sinkMarkovMatrix [] (treeLevel 2 1) false ⊆
      arrivalSet SymbolicDynamics.FullShift.sinkMarkovMatrix [] (treeLevel 2 1) true ∧
    ¬ CanReplaceAt SymbolicDynamics.FullShift.sinkMarkovMatrix 2 1 false true := by
  refine ⟨SymbolicDynamics.FullShift.isZeroOne_sinkMarkovMatrix, ?_, ?_⟩
  · intro xi ⟨lam, hlam, _, _⟩
    exfalso
    rw [mem_treeShift_iff] at hlam
    have h0 := hlam [] 0
    have h1 := hlam [0] 0
    cases hlam0 : lam [0]
    · simp [hlam0] at h0
    · simp [hlam0] at h1
  · intro hrep
    obtain ⟨lam', hlam', hroot', _⟩ :=
      hrep (fun x ↦ if x = [] then false else true)
        (fun x hx g ↦ by
          have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hx)
          subst hx0
          simp)
        rfl
    have hpos := hlam' [] (Nat.zero_lt_one) 0
    rw [hroot'] at hpos
    simp at hpos

/-- **Proposition (`\label{prop:stay}`)**: if $i \Rightarrow_N j$, then $i \Rightarrow_n j$ for
all $n \ge N$. -/
theorem canReplaceAt_le [Zero R] [LT R] {A : Matrix D D R} {k N n : ℕ} (hle : N ≤ n) {i j : D}
    (hN : CanReplaceAt A k N i j) : CanReplaceAt A k n i j := by
  classical
  intro lam hlam hroot
  obtain ⟨lam₀, hlam₀, hroot₀, hagree₀⟩ := hN lam (isAllowedSubtree_mono hle hlam) hroot
  let lam' : List (Fin k) → D := fun x ↦ if x.length ≤ N then lam₀ x else lam x
  refine ⟨lam', fun x hx g ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · dsimp only [lam']
    by_cases hxlt : x.length < N
    · have hxg : (x ++ [g]).length ≤ N := by simp; omega
      rw [ite_eq_left hxlt.le, ite_eq_left hxg]
      exact hlam₀ x hxlt g
    · by_cases hxeq : x.length = N
      · have hxg : ¬ (x ++ [g]).length ≤ N := by simp [hxeq]
        rw [ite_eq_left hxeq.le, ite_eq_right hxg, hagree₀ x (mem_treeLevel_iff.mpr hxeq)]
        exact hlam x hx g
      · have hxgt : ¬ x.length ≤ N := by omega
        have hxg : ¬ (x ++ [g]).length ≤ N := by simp; omega
        rw [ite_eq_right hxgt, ite_eq_right hxg]
        exact hlam x hx g
  · simp [lam', hroot₀]
  · rw [mem_treeLevel_iff] at hx
    dsimp only [lam']
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left hx.le]
      exact hagree₀ x hx

/-- `CanReplace A k` is reflexive. -/
theorem canReplace_refl [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) (i : D) :
    CanReplace A k i i := ⟨0, canReplaceAt_refl A k 0 i⟩

/-- `CanReplace A k` is transitive (combining heights via `\label{prop:stay}`). -/
theorem canReplace_trans [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} {i j l : D}
    (hij : CanReplace A k i j) (hjl : CanReplace A k j l) : CanReplace A k i l := by
  obtain ⟨n₁, hn₁⟩ := hij
  obtain ⟨n₂, hn₂⟩ := hjl
  exact ⟨max n₁ n₂,
    canReplaceAt_trans (canReplaceAt_le (le_max_left n₁ n₂) hn₁)
      (canReplaceAt_le (le_max_right n₁ n₂) hn₂)⟩

/-- Basic height-$1$ criterion over any ordered ring/monoid carrier: if every allowed follower of
`i` is an allowed follower of `j`, then $i \Rightarrow_1 j$. -/
theorem canReplaceAt_one_of_support_le [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} {i j : D}
    (hle : ∀ c : D, 0 < A i c → 0 < A j c) : CanReplaceAt A k 1 i j := by
  classical
  intro lam hlam hroot
  refine ⟨fun x ↦ if x = [] then j else lam x, fun x hx g ↦ ?_, rfl, fun x hx ↦ ?_⟩
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hx)
    subst hx0
    have hpos := hlam [] Nat.zero_lt_one g
    rw [hroot] at hpos
    simp only [↓reduceIte, List.nil_append, List.cons_ne_self]
    exact hle (lam [g]) hpos
  · have hxne : x ≠ [] := fun h0 ↦ by simp [h0] at hx
    simp [hxne]

/-- Line 270: for any `ℕ`-matrix `A`, $A_i \le A_j$ entrywise implies $i \Rightarrow_1 j$. -/
theorem canReplaceAt_one_of_row_le {D : Type*} {A : Matrix D D ℕ} {k : ℕ} {i j : D}
    (hle : ∀ c : D, A i c ≤ A j c) : CanReplaceAt A k 1 i j :=
  canReplaceAt_one_of_support_le fun c hc ↦ lt_of_lt_of_le hc (hle c)

end SubtreeRelations

/-! ### Part 2: Single and multiple row-move criteria -/

section RowMoveCriteria

/-- Modified row $A_i^* = s_{a, b} A_i$ obtained by moving entry $a$ to position $b$. -/
noncomputable def singleMoveRow {D : Type*} (A : Matrix D D ℕ) (i a b c : D) : ℕ := by
  classical exact if c = a then 0 else if c = b then 1 else A i c

/-- Definitional expansion of `singleMoveRow`. -/
theorem singleMoveRow_def {D : Type*} (A : Matrix D D ℕ) (i a b c : D) :
    singleMoveRow A i a b c = by classical exact if c = a then 0 else if c = b then 1 else A i c :=
  rfl

/-- Evaluation of `singleMoveRow` at the removed symbol `a`. -/
@[simp, grind =]
theorem singleMoveRow_apply_left {D : Type*} (A : Matrix D D ℕ) (i a b : D) :
    singleMoveRow A i a b a = 0 := by
  classical simp [singleMoveRow_def]

/-- Evaluation of `singleMoveRow` at the target symbol `b` when `a ≠ b`. -/
@[simp, grind =]
theorem singleMoveRow_apply_right {D : Type*} (A : Matrix D D ℕ) (i : D) {a b : D}
    (hne : a ≠ b) : singleMoveRow A i a b b = 1 := by
  classical simp [singleMoveRow_def, hne.symm]

/-- Evaluation of `singleMoveRow` off `{a, b}`. -/
@[simp, grind =]
theorem singleMoveRow_apply_of_ne {D : Type*} (A : Matrix D D ℕ) (i : D) {a b c : D}
    (hca : c ≠ a) (hcb : c ≠ b) : singleMoveRow A i a b c = A i c := by
  classical simp [singleMoveRow_def, hca, hcb]

/-- Single elementary move on a row vector `v : D → ℕ`, clearing `a` to `0` and placing `1` at `b`
(matching `singleMoveRow A i a b` when `v = A i`). -/
noncomputable def singleMoveVec {D : Type*} (v : D → ℕ) (a b c : D) : ℕ := by
  classical exact if c = a then 0 else if c = b then 1 else v c

/-- Definitional expansion of `singleMoveVec`. -/
theorem singleMoveVec_def {D : Type*} (v : D → ℕ) (a b c : D) :
    singleMoveVec v a b c = by classical exact if c = a then 0 else if c = b then 1 else v c :=
  rfl

/-- Evaluation of `singleMoveVec` at the removed symbol `a`. -/
@[simp, grind =]
theorem singleMoveVec_apply_left {D : Type*} (v : D → ℕ) (a b : D) :
    singleMoveVec v a b a = 0 := by
  classical simp [singleMoveVec_def]

/-- Evaluation of `singleMoveVec` at the target symbol `b` when `a ≠ b`. -/
@[simp, grind =]
theorem singleMoveVec_apply_right {D : Type*} (v : D → ℕ) {a b : D} (hne : a ≠ b) :
    singleMoveVec v a b b = 1 := by
  classical simp [singleMoveVec_def, hne.symm]

/-- Evaluation of `singleMoveVec` off `{a, b}`. -/
@[simp, grind =]
theorem singleMoveVec_apply_of_ne {D : Type*} (v : D → ℕ) {a b c : D}
    (hca : c ≠ a) (hcb : c ≠ b) : singleMoveVec v a b c = v c := by
  classical simp [singleMoveVec_def, hca, hcb]

/-- `singleMoveRow A i a b` coincides with `singleMoveVec (A i) a b`. -/
theorem singleMoveRow_eq_singleMoveVec {D : Type*} (A : Matrix D D ℕ) (i a b : D) :
    singleMoveRow A i a b = singleMoveVec (A i) a b := rfl

private noncomputable def spliceRoot {D : Type*} {k : ℕ} (j : D)
    (sub : Fin k → List (Fin k) → D) : List (Fin k) → D
  | [] => j
  | g :: y => sub g y

private theorem isAllowedSubtree_spliceRoot {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {j : D} {sub : Fin k → List (Fin k) → D}
    (hhead : ∀ g : Fin k, 0 < A j (sub g []))
    (hsub : ∀ g : Fin k, IsAllowedSubtree A k n (sub g)) :
    IsAllowedSubtree A k (n + 1) (spliceRoot j sub) := fun x hx g' ↦ by
  cases x with
  | nil => exact hhead g'
  | cons g₀ y => exact hsub g₀ y (by simpa using hx) g'

/-- Lifting criterion on $\Delta_{n+1}$: if every allowed follower `c` of `i` can be replaced at
height `n` by some allowed follower `b` of `j`, then `i ⇒_{n+1} j`. -/
theorem canReplaceAt_succ_of_forall_pos {D R : Type*} [Zero R] [LT R] {A : Matrix D D R}
    {k n : ℕ} {i j : D}
    (hstep : ∀ c : D, 0 < A i c → ∃ b : D, 0 < A j b ∧ CanReplaceAt A k n c b) :
    CanReplaceAt A k (n + 1) i j := by
  intro lam hlam hroot
  have hchild : ∀ g : Fin k,
      ∃ lam_g : List (Fin k) → D, IsAllowedSubtree A k n lam_g ∧ 0 < A j (lam_g []) ∧
        ∀ y ∈ treeLevel k n, lam_g y = lam (g :: y) := by
    intro g
    have hpos : 0 < A i (lam [g]) := hroot ▸ hlam [] (Nat.zero_lt_succ n) g
    obtain ⟨b, hjb, hcb⟩ := hstep (lam [g]) hpos
    obtain ⟨lam_g, hlam_g, hroot_g, hagree_g⟩ :=
      hcb (fun y ↦ lam (g :: y)) (isAllowedSubtree_cons hlam g) rfl
    exact ⟨lam_g, hlam_g, hroot_g ▸ hjb, hagree_g⟩
  choose sub hsub_val hsub_head hsub_agree using hchild
  refine ⟨spliceRoot j sub, isAllowedSubtree_spliceRoot hsub_head hsub_val, rfl, fun x hx ↦ ?_⟩
  rw [mem_treeLevel_iff] at hx
  cases x with
  | nil => simp at hx
  | cons g y => exact hsub_agree g y (mem_treeLevel_iff.mpr (by simpa using hx))

/-- **Proposition (`\label{prop:one}`) & Remark (`\label{rem:neq0}`)**: if `a ≠ b`, `a ⇒_n b`,
and $s_{ab} A_i \le A_j$, then $i \Rightarrow_{n+1} j$ (strengthening `\label{prop:one}` by
dropping both $A_j(a) = 0$ as in `\label{rem:neq0}` and $A_i(a) = 1$). -/
theorem canReplaceAt_succ_of_singleMoveRow {D : Type*} {A : Matrix D D ℕ} {k n : ℕ}
    {i j a b : D} (hne : a ≠ b) (hab : CanReplaceAt A k n a b)
    (hle : ∀ c : D, singleMoveRow A i a b c ≤ A j c) :
    CanReplaceAt A k (n + 1) i j := by
  classical
  refine canReplaceAt_succ_of_forall_pos fun c hc ↦ ?_
  by_cases hca : c = a
  · subst hca
    have h1 := hle b
    rw [singleMoveRow_apply_right A i hne] at h1
    exact ⟨b, lt_of_lt_of_le Nat.zero_lt_one h1, hab⟩
  · refine ⟨c, ?_, canReplaceAt_refl A k n c⟩
    by_cases hcb : c = b
    · subst hcb
      have h1 := hle c
      rw [singleMoveRow_apply_right A i hne] at h1
      exact lt_of_lt_of_le Nat.zero_lt_one h1
    · have h1 := hle c
      rw [singleMoveRow_apply_of_ne A i hca hcb] at h1
      exact lt_of_lt_of_le hc h1

/-- Piecewise modified row $\hat A_i$ of `\label{prop:several}` (lines 315–321), moving
$a_0, \dots, a_{r-1}$ to $b_0, \dots, b_{r-1}$. -/
noncomputable def multiMoveRow {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    (a b : Fin r → D) (c : D) : ℕ := by
  classical exact if ∃ m : Fin r, c = a m then 0 else if ∃ m : Fin r, c = b m then 1 else A i c

/-- Definitional expansion of `multiMoveRow`. -/
theorem multiMoveRow_def {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    (a b : Fin r → D) (c : D) :
    multiMoveRow A i a b c = by
      classical
      exact if ∃ m : Fin r, c = a m then 0 else if ∃ m : Fin r, c = b m then 1 else A i c :=
  rfl

/-- Evaluation of `multiMoveRow` at any removed symbol `a m`. -/
theorem multiMoveRow_apply_left {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    (a b : Fin r → D) (m : Fin r) :
    multiMoveRow A i a b (a m) = 0 := by
  classical
  rw [multiMoveRow_def, ite_eq_left ⟨m, rfl⟩]

/-- Evaluation of `multiMoveRow` at any target `b m` when `{a_m}` and `{b_m}` are disjoint. -/
theorem multiMoveRow_apply_right_of_disjoint {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    {a b : Fin r → D} (hdisj : ∀ m₁ m₂ : Fin r, a m₁ ≠ b m₂) (m : Fin r) :
    multiMoveRow A i a b (b m) = 1 := by
  classical
  have hnot : ¬ ∃ m₁ : Fin r, b m = a m₁ := fun ⟨m₁, hm₁⟩ ↦ hdisj m₁ m hm₁.symm
  rw [multiMoveRow_def, ite_eq_right hnot, ite_eq_left ⟨m, rfl⟩]

/-- Evaluation of `multiMoveRow` off `{a_m}` and `{b_m}`. -/
theorem multiMoveRow_apply_of_ne {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    {a b : Fin r → D} {c : D} (hca : ∀ m : Fin r, c ≠ a m) (hcb : ∀ m : Fin r, c ≠ b m) :
    multiMoveRow A i a b c = A i c := by
  classical
  have h1 : ¬ ∃ m : Fin r, c = a m := fun ⟨m, hm⟩ ↦ hca m hm
  have h2 : ¬ ∃ m : Fin r, c = b m := fun ⟨m, hm⟩ ↦ hcb m hm
  rw [multiMoveRow_def, ite_eq_right h1, ite_eq_right h2]

/-- The $3 \times 3$ matrix `[[1, 1, 0], [1, 1, 0], [0, 0, 1]]` refuting unguarded
`\label{prop:several}` when $\{a_m\} \cap \{b_m\} \neq \emptyset$. -/
def erratumSeveralMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun u v ↦
    if u.1 < 2 ∧ v.1 < 2 then 1 else if u.1 = 2 ∧ v.1 = 2 then 1 else 0

/-- Definitional expansion of `erratumSeveralMatrix`. -/
theorem erratumSeveralMatrix_def :
    erratumSeveralMatrix = Matrix.of fun u v : Fin 3 ↦
      if u.1 < 2 ∧ v.1 < 2 then 1 else if u.1 = 2 ∧ v.1 = 2 then 1 else 0 := rfl

/-- Entrywise evaluation of `erratumSeveralMatrix`. -/
@[simp, grind =]
theorem erratumSeveralMatrix_apply (u v : Fin 3) :
    erratumSeveralMatrix u v =
      if u.1 < 2 ∧ v.1 < 2 then 1 else if u.1 = 2 ∧ v.1 = 2 then 1 else 0 := rfl

/-- `erratumSeveralMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_erratumSeveralMatrix : erratumSeveralMatrix.IsZeroOne := fun u v ↦ by
  fin_cases u <;> fin_cases v <;> simp

/-- **Erratum 3 counterexample (`\label{prop:several}`, lines 311–324)**: when `{a_m}` and `{b_m}`
overlap (`a = ![0, 1]`, `b = ![1, 0]` on `erratumSeveralMatrix`), every original hypothesis of
`\label{prop:several}` holds and $\hat A_0 = [0, 0, 0] \le [0, 0, 1] = A_2$, yet
`¬ CanReplaceAt erratumSeveralMatrix 2 2 0 2`. -/
theorem erratum_prop_several_overlap_counterexample :
    let a : Fin 2 → Fin 3 := ![0, 1]
    let b : Fin 2 → Fin 3 := ![1, 0]
    erratumSeveralMatrix.IsZeroOne ∧
    (∀ m : Fin 2, a m ≠ b m) ∧
    (∀ m : Fin 2, CanReplaceAt erratumSeveralMatrix 2 1 (a m) (b m)) ∧
    (∀ m : Fin 2, erratumSeveralMatrix 0 (a m) = 1) ∧
    (∀ c : Fin 3, (∀ m : Fin 2, c ≠ a m) →
      erratumSeveralMatrix 0 c ≤ erratumSeveralMatrix 2 c) ∧
    (∀ c : Fin 3, multiMoveRow erratumSeveralMatrix 0 a b c ≤ erratumSeveralMatrix 2 c) ∧
    ¬ CanReplaceAt erratumSeveralMatrix 2 2 0 2 := by
  dsimp only
  let a : Fin 2 → Fin 3 := ![0, 1]
  let b : Fin 2 → Fin 3 := ![1, 0]
  refine ⟨isZeroOne_erratumSeveralMatrix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; fin_cases m <;> decide
  · intro m
    refine canReplaceAt_one_of_row_le fun c ↦ ?_
    fin_cases m <;> fin_cases c <;> simp
  · intro m; fin_cases m <;> simp
  · intro c hc
    have hc0 := hc 0
    have hc1 := hc 1
    fin_cases c <;> simp at hc0 hc1; simp
  · intro c
    fin_cases c
    · change multiMoveRow erratumSeveralMatrix 0 a b (a 0) ≤ erratumSeveralMatrix 2 0
      rw [multiMoveRow_apply_left]
      exact Nat.zero_le _
    · change multiMoveRow erratumSeveralMatrix 0 a b (a 1) ≤ erratumSeveralMatrix 2 1
      rw [multiMoveRow_apply_left]
      exact Nat.zero_le _
    · have hca : ∀ m : Fin 2, (2 : Fin 3) ≠ a m := fun m hm ↦ by fin_cases m <;> simp [a] at hm
      have hcb : ∀ m : Fin 2, (2 : Fin 3) ≠ b m := fun m hm ↦ by fin_cases m <;> simp [b] at hm
      change multiMoveRow erratumSeveralMatrix 0 a b 2 ≤ erratumSeveralMatrix 2 2
      rw [multiMoveRow_apply_of_ne erratumSeveralMatrix 0 hca hcb]
      simp
  · intro hrep
    obtain ⟨lam', hlam', hroot', hagree⟩ :=
      hrep (fun _ ↦ (0 : Fin 3)) (fun _ _ _ ↦ by simp) rfl
    have h2 : lam' [0, 0] = 0 := hagree [0, 0] (by simp)
    have h01 : 0 < erratumSeveralMatrix (lam' []) (lam' [0]) := hlam' [] (by decide) 0
    have h12 : 0 < erratumSeveralMatrix (lam' [0]) (lam' [0, 0]) := hlam' [0] (by decide) 0
    rw [hroot'] at h01
    rw [h2] at h12
    generalize hr : lam' [0] = c at h01 h12
    fin_cases c <;> simp at h01 h12

/-- **Repaired Proposition (`\label{prop:several}`)**: adding disjointness
`∀ m₁ m₂, a m₁ ≠ b m₂` (preventing clause `c = a_m` in `multiMoveRow` from overwriting targets
`b_m` to `0`), if `a_m ⇒_n b_m` for all `m` and `multiMoveRow A i a b ≤ A j`, then
`i ⇒_{n+1} j`. -/
theorem canReplaceAt_succ_of_multiMoveRow {D : Type*} {A : Matrix D D ℕ} {k n r : ℕ}
    {i j : D} {a b : Fin r → D} (hrep : ∀ m : Fin r, CanReplaceAt A k n (a m) (b m))
    (hdisj : ∀ m₁ m₂ : Fin r, a m₁ ≠ b m₂) (hle : ∀ c : D, multiMoveRow A i a b c ≤ A j c) :
    CanReplaceAt A k (n + 1) i j := by
  classical
  refine canReplaceAt_succ_of_forall_pos fun c hc ↦ ?_
  by_cases hca : ∃ m : Fin r, c = a m
  · obtain ⟨m, rfl⟩ := hca
    have h1 := hle (b m)
    rw [multiMoveRow_apply_right_of_disjoint A i hdisj m] at h1
    exact ⟨b m, lt_of_lt_of_le Nat.zero_lt_one h1, hrep m⟩
  · refine ⟨c, ?_, canReplaceAt_refl A k n c⟩
    have hca' : ∀ m : Fin r, c ≠ a m := fun m hm ↦ hca ⟨m, hm⟩
    by_cases hcb : ∃ m : Fin r, c = b m
    · obtain ⟨m, rfl⟩ := hcb
      have h1 := hle (b m)
      rw [multiMoveRow_apply_right_of_disjoint A i hdisj m] at h1
      exact lt_of_lt_of_le Nat.zero_lt_one h1
    · have hcb' : ∀ m : Fin r, c ≠ b m := fun m hm ↦ hcb ⟨m, hm⟩
      have h1 := hle c
      rw [multiMoveRow_apply_of_ne A i hca' hcb'] at h1
      exact lt_of_lt_of_le hc h1

/-- Sequential application of elementary moves `(a, b)` in a list `moves : List (D × D)` to a
row vector `v : D → ℕ`. -/
noncomputable def foldSingleMoves {D : Type*} (v : D → ℕ) (moves : List (D × D)) : D → ℕ :=
  moves.foldl (fun w p ↦ singleMoveVec w p.1 p.2) v

/-- Definitional expansion of `foldSingleMoves`. -/
theorem foldSingleMoves_def {D : Type*} (v : D → ℕ) (moves : List (D × D)) :
    foldSingleMoves v moves = moves.foldl (fun w p ↦ singleMoveVec w p.1 p.2) v := rfl

/-- Applying the empty move list leaves `v` unchanged. -/
@[simp, grind =]
theorem foldSingleMoves_nil {D : Type*} (v : D → ℕ) :
    foldSingleMoves v [] = v := rfl

/-- Applying `p :: moves` first performs the single move `p` and then folds `moves`. -/
@[simp, grind =]
theorem foldSingleMoves_cons {D : Type*} (v : D → ℕ) (p : D × D) (moves : List (D × D)) :
    foldSingleMoves v (p :: moves) = foldSingleMoves (singleMoveVec v p.1 p.2) moves := rfl

/-- Applying a single-element move list `[(a, b)]` to row `A i` matches `singleMoveRow A i a b`. -/
theorem foldSingleMoves_singleton {D : Type*} (A : Matrix D D ℕ) (i a b : D) :
    foldSingleMoves (A i) [(a, b)] = singleMoveRow A i a b := rfl

/-- Under source/target disjointness `∀ p ∈ moves, ∀ q ∈ moves, p.1 ≠ q.2`, applying the moves in
`moves` sequentially computes the piecewise vector independent of move order. -/
theorem foldSingleMoves_apply_of_disjoint {D : Type*} (v : D → ℕ) {moves : List (D × D)}
    (hdisj : ∀ p ∈ moves, ∀ q ∈ moves, p.1 ≠ q.2) (c : D) :
    foldSingleMoves v moves c = by
      classical
      exact if ∃ p ∈ moves, c = p.1 then 0 else if ∃ p ∈ moves, c = p.2 then 1 else v c := by
  classical
  induction moves generalizing v with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hdisj_tl : ∀ p ∈ tl, ∀ q ∈ tl, p.1 ≠ q.2 :=
      fun p hp q hq ↦ hdisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    rw [foldSingleMoves_cons, ih (singleMoveVec v a b) hdisj_tl]
    by_cases hc_tl1 : ∃ p ∈ tl, c = p.1
    · have hc_hd1 : ∃ p ∈ (a, b) :: tl, c = p.1 :=
        let ⟨p, hp, hcp⟩ := hc_tl1; ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
      simp only [hc_tl1, hc_hd1, ↓reduceIte]
    · by_cases hca : c = a
      · have hnot2 : ¬ ∃ p ∈ tl, c = p.2 := fun ⟨p, hp, hcp⟩ ↦
          hdisj (a, b) List.mem_cons_self p (List.mem_cons_of_mem _ hp) (hca.symm.trans hcp)
        have hc_hd1 : ∃ p ∈ (a, b) :: tl, c = p.1 := ⟨(a, b), List.mem_cons_self, hca⟩
        simp only [hc_tl1, hnot2, hc_hd1, ↓reduceIte]
        rw [hca, singleMoveVec_apply_left]
      · have hc_hd1 : ¬ ∃ p ∈ (a, b) :: tl, c = p.1 := by
          rintro ⟨p, hp, hcp⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hca hcp
          · exact hc_tl1 ⟨p, hp, hcp⟩
        by_cases hc_tl2 : ∃ p ∈ tl, c = p.2
        · have hc_hd2 : ∃ p ∈ (a, b) :: tl, c = p.2 :=
            let ⟨p, hp, hcp⟩ := hc_tl2; ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
          simp only [hc_tl1, hc_tl2, hc_hd1, hc_hd2, ↓reduceIte]
        · by_cases hcb : c = b
          · have hne : a ≠ b :=
              hdisj (a, b) List.mem_cons_self (a, b) List.mem_cons_self
            have hc_hd2 : ∃ p ∈ (a, b) :: tl, c = p.2 := ⟨(a, b), List.mem_cons_self, hcb⟩
            simp only [hc_tl1, hc_tl2, hc_hd1, hc_hd2, ↓reduceIte]
            rw [hcb, singleMoveVec_apply_right v hne]
          · have hc_hd2 : ¬ ∃ p ∈ (a, b) :: tl, c = p.2 := by
              rintro ⟨p, hp, hcp⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hcb hcp
              · exact hc_tl2 ⟨p, hp, hcp⟩
            simp only [hc_tl1, hc_tl2, hc_hd1, hc_hd2, ↓reduceIte]
            rw [singleMoveVec_apply_of_ne v hca hcb]

/-- **Remark (lines 336–340, repaired under disjointness)**: any two orderings (`List.Perm`)
of a disjoint move list produce the exact same row vector from `v`. -/
theorem foldSingleMoves_perm_of_disjoint {D : Type*} (v : D → ℕ)
    {moves₁ moves₂ : List (D × D)} (hperm : moves₁.Perm moves₂)
    (hdisj : ∀ p ∈ moves₁, ∀ q ∈ moves₁, p.1 ≠ q.2) :
    foldSingleMoves v moves₁ = foldSingleMoves v moves₂ := by
  ext c
  have hdisj₂ : ∀ p ∈ moves₂, ∀ q ∈ moves₂, p.1 ≠ q.2 := fun p hp q hq ↦
    hdisj p (hperm.mem_iff.mpr hp) q (hperm.mem_iff.mpr hq)
  rw [foldSingleMoves_apply_of_disjoint v hdisj c, foldSingleMoves_apply_of_disjoint v hdisj₂ c]
  classical
  simp only [hperm.mem_iff]

/-- **Remark (lines 336–340, repaired)**: starting from `A i` and sequentially applying `(a m, b m)`
in any list permutation `moves` yields `multiMoveRow A i a b` when `{a_m}` and `{b_m}` are
disjoint. -/
theorem foldSingleMoves_eq_multiMoveRow_of_perm {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    {a b : Fin r → D} (hdisj : ∀ m₁ m₂ : Fin r, a m₁ ≠ b m₂) {moves : List (D × D)}
    (hperm : moves.Perm (List.ofFn fun m ↦ (a m, b m))) :
    foldSingleMoves (A i) moves = multiMoveRow A i a b := by
  ext c
  have hdisj_list : ∀ p ∈ moves, ∀ q ∈ moves, p.1 ≠ q.2 := by
    intro p hp q hq
    have hp' : p ∈ List.ofFn fun m ↦ (a m, b m) := hperm.mem_iff.mp hp
    have hq' : q ∈ List.ofFn fun m ↦ (a m, b m) := hperm.mem_iff.mp hq
    rw [List.mem_ofFn] at hp' hq'
    obtain ⟨m₁, rfl⟩ := hp'
    obtain ⟨m₂, rfl⟩ := hq'
    exact hdisj m₁ m₂
  rw [foldSingleMoves_apply_of_disjoint (A i) hdisj_list c, multiMoveRow_def]
  classical
  have h1 : (∃ p ∈ moves, c = p.1) ↔ ∃ m : Fin r, c = a m := by
    simp only [hperm.mem_iff, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨m, rfl⟩, hc⟩ ↦ ⟨m, hc⟩, fun ⟨m, hc⟩ ↦ ⟨(a m, b m), ⟨m, rfl⟩, hc⟩⟩
  have h2 : (∃ p ∈ moves, c = p.2) ↔ ∃ m : Fin r, c = b m := by
    simp only [hperm.mem_iff, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨m, rfl⟩, hc⟩ ↦ ⟨m, hc⟩, fun ⟨m, hc⟩ ↦ ⟨(a m, b m), ⟨m, rfl⟩, hc⟩⟩
  simp only [h1, h2]

/-- **Remark (lines 336–340, repaired via `Equiv.Perm`)**: applying `(a (σ m), b (σ m))` in any
permutation `σ : Equiv.Perm (Fin r)` to row `A i` gives `multiMoveRow A i a b` under disjointness.
-/
theorem foldSingleMoves_ofFn_perm_eq_multiMoveRow {D : Type*} {r : ℕ} (A : Matrix D D ℕ) (i : D)
    {a b : Fin r → D} (hdisj : ∀ m₁ m₂ : Fin r, a m₁ ≠ b m₂) (σ : Equiv.Perm (Fin r)) :
    foldSingleMoves (A i) (List.ofFn fun m ↦ (a (σ m), b (σ m))) = multiMoveRow A i a b := by
  ext c
  have hdisj_list :
      ∀ p ∈ List.ofFn (fun m ↦ (a (σ m), b (σ m))),
        ∀ q ∈ List.ofFn (fun m ↦ (a (σ m), b (σ m))), p.1 ≠ q.2 := by
    intro p hp q hq
    rw [List.mem_ofFn] at hp hq
    obtain ⟨m₁, rfl⟩ := hp
    obtain ⟨m₂, rfl⟩ := hq
    exact hdisj (σ m₁) (σ m₂)
  rw [foldSingleMoves_apply_of_disjoint (A i) hdisj_list c, multiMoveRow_def]
  classical
  have h1 :
      (∃ p ∈ List.ofFn (fun m ↦ (a (σ m), b (σ m))), c = p.1) ↔ ∃ m : Fin r, c = a m := by
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hc⟩
      exact ⟨σ m, hc⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(a m, b m), ⟨σ.symm m, by simp⟩, rfl⟩
  have h2 :
      (∃ p ∈ List.ofFn (fun m ↦ (a (σ m), b (σ m))), c = p.2) ↔ ∃ m : Fin r, c = b m := by
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hc⟩
      exact ⟨σ m, hc⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(a m, b m), ⟨σ.symm m, by simp⟩, rfl⟩
  simp only [h1, h2]

/-- **Erratum 3 counterexample to sequential move-order Remark (lines 336–340)**: when `{a_m}` and
`{b_m}` overlap (`a = ![0, 1]`, `b = ![1, 0]` on `erratumSeveralMatrix`), the orderings
`[(0, 1), (1, 0)]` and `[(1, 0), (0, 1)]` yield `[1, 0, 0]` and `[0, 1, 0]` respectively, so the
result depends on order and neither equals `multiMoveRow erratumSeveralMatrix 0 a b` (`[0, 0, 0]`).
-/
theorem erratum_prop_several_sequential_order_counterexample :
    let a : Fin 2 → Fin 3 := ![0, 1]
    let b : Fin 2 → Fin 3 := ![1, 0]
    let v₁ := foldSingleMoves (erratumSeveralMatrix 0) [(0, 1), (1, 0)]
    let v₂ := foldSingleMoves (erratumSeveralMatrix 0) [(1, 0), (0, 1)]
    v₁ 0 = 1 ∧ v₁ 1 = 0 ∧ v₁ 2 = 0 ∧
    v₂ 0 = 0 ∧ v₂ 1 = 1 ∧ v₂ 2 = 0 ∧
    v₁ ≠ v₂ ∧
    v₁ ≠ multiMoveRow erratumSeveralMatrix 0 a b ∧
    v₂ ≠ multiMoveRow erratumSeveralMatrix 0 a b := by
  dsimp only
  have hv10 : foldSingleMoves (erratumSeveralMatrix 0) [(0, 1), (1, 0)] 0 = 1 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil,
      singleMoveVec_apply_right _ (by decide)]
  have hv11 : foldSingleMoves (erratumSeveralMatrix 0) [(0, 1), (1, 0)] 1 = 0 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil, singleMoveVec_apply_left]
  have hv12 : foldSingleMoves (erratumSeveralMatrix 0) [(0, 1), (1, 0)] 2 = 0 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil,
      singleMoveVec_apply_of_ne _ (by decide) (by decide),
      singleMoveVec_apply_of_ne _ (by decide) (by decide)]
    simp
  have hv20 : foldSingleMoves (erratumSeveralMatrix 0) [(1, 0), (0, 1)] 0 = 0 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil, singleMoveVec_apply_left]
  have hv21 : foldSingleMoves (erratumSeveralMatrix 0) [(1, 0), (0, 1)] 1 = 1 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil,
      singleMoveVec_apply_right _ (by decide)]
  have hv22 : foldSingleMoves (erratumSeveralMatrix 0) [(1, 0), (0, 1)] 2 = 0 := by
    rw [foldSingleMoves_cons, foldSingleMoves_cons, foldSingleMoves_nil,
      singleMoveVec_apply_of_ne _ (by decide) (by decide),
      singleMoveVec_apply_of_ne _ (by decide) (by decide)]
    simp
  have hm0 : multiMoveRow erratumSeveralMatrix 0 ![0, 1] ![1, 0] 0 = 0 :=
    multiMoveRow_apply_left erratumSeveralMatrix 0 ![0, 1] ![1, 0] 0
  have hm1 : multiMoveRow erratumSeveralMatrix 0 ![0, 1] ![1, 0] 1 = 0 :=
    multiMoveRow_apply_left erratumSeveralMatrix 0 ![0, 1] ![1, 0] 1
  refine ⟨hv10, hv11, hv12, hv20, hv21, hv22, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    omega
  · intro h
    have h0 := congr_fun h 0
    rw [hv10, hm0] at h0
    exact Nat.one_ne_zero h0
  · intro h
    have h1 := congr_fun h 1
    rw [hv21, hm1] at h1
    exact Nat.one_ne_zero h1

/-- **Proposition (`\label{prop:severalgen}`, `CanReplaceAt` form)**: if for each `m : Fin r` we
have `a m ⇒_n b m` and `A j (b m) = 1`, and `A i c ≤ A j c` for all `c ∉ {a_m}`, then
`i ⇒_{n+1} j` (requiring neither `a_m ≠ b_m` nor disjointness of `{a_m}` and `{b_m}`). -/
theorem canReplaceAt_succ_of_multiFollower {D : Type*} {A : Matrix D D ℕ} {k n r : ℕ}
    {i j : D} {a b : Fin r → D} (hrep : ∀ m : Fin r, CanReplaceAt A k n (a m) (b m))
    (hrest : ∀ c : D, (∀ m : Fin r, c ≠ a m) → A i c ≤ A j c)
    (hAj : ∀ m : Fin r, A j (b m) = 1) :
    CanReplaceAt A k (n + 1) i j := by
  classical
  refine canReplaceAt_succ_of_forall_pos fun c hc ↦ ?_
  by_cases hca : ∃ m : Fin r, c = a m
  · obtain ⟨m, rfl⟩ := hca
    exact ⟨b m, by rw [hAj m]; exact Nat.zero_lt_one, hrep m⟩
  · have hca' : ∀ m : Fin r, c ≠ a m := fun m hm ↦ hca ⟨m, hm⟩
    exact ⟨c, lt_of_lt_of_le hc (hrest c hca'), canReplaceAt_refl A k n c⟩

/-- **Proposition (`\label{prop:severalgen}`, follower-set inclusion form)**: exact formulation
with $\mathcal{F}_n(a_m) \subseteq \mathcal{F}_n(b_m)$ yielding
$\mathcal{F}_{n+1}(i) \subseteq \mathcal{F}_{n+1}(j)$. -/
theorem finiteFollowerSet_succ_subset_of_multiFollower {D : Type*} {A : Matrix D D ℕ}
    {k n r : ℕ} {i j : D} {a b : Fin r → D}
    (hrep : ∀ m : Fin r, finiteFollowerSet A k n (a m) ⊆ finiteFollowerSet A k n (b m))
    (hrest : ∀ c : D, (∀ m : Fin r, c ≠ a m) → A i c ≤ A j c)
    (hAj : ∀ m : Fin r, A j (b m) = 1) :
    finiteFollowerSet A k (n + 1) i ⊆ finiteFollowerSet A k (n + 1) j :=
  canReplaceAt_iff_finiteFollowerSet_subset.mp
    (canReplaceAt_succ_of_multiFollower
      (fun m ↦ canReplaceAt_iff_finiteFollowerSet_subset.mpr (hrep m)) hrest hAj)

/-- **Zero-moves Remark (lines 373–375)**: taking `r = 0` (`Fin 0` empty) in
`canReplaceAt_succ_of_multiFollower`, `A_i ≤ A_j` directly yields `i ⇒_{n+1} j` (and hence
`i ⇒ j`). -/
theorem canReplaceAt_succ_of_row_le {D : Type*} {A : Matrix D D ℕ} {k n : ℕ} {i j : D}
    (hle : ∀ c : D, A i c ≤ A j c) : CanReplaceAt A k (n + 1) i j :=
  canReplaceAt_succ_of_multiFollower (r := 0) (a := Fin.elim0) (b := Fin.elim0)
    (fun m ↦ m.elim0) (fun c _ ↦ hle c) (fun m ↦ m.elim0)

end RowMoveCriteria

end Papers.«arxiv_2406_13033»
