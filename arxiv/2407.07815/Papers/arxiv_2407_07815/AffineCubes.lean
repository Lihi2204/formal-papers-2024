module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Discrete Hypercubes, Affine Group Homomorphisms, and Algebraic Cubes

This module formalizes the foundational combinatorics and non-commutative group algebra from
Sections 2, 3, and the first part of Section 4 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2407_07815.Cube`, `cubeZero`, `cubeOne`, `cubeSupport`, `cubeHeight`,
  `CornerDomain`, `CubeAtMost`: discrete hypercubes $\{0,1\}^n$, their support $\mathrm{sp}(v)$,
  height $h(v) = \sum_i v_i$, punctured corner domain $\{0,1\}^n_*$, and bounded-height slices
  $\{0,1\}^n_m$.
* `Papers.arxiv_2407_07815.orderedProd`, `groupConj`, `groupConjHom`: ordered left-to-right
  products $g_1 g_2 \cdots g_n$ and right-acting conjugation $g^h = h^{-1} g h$, together with the
  commutation identity $g_1 \cdots g_n h = h g_1^h \cdots g_n^h$.
* `Papers.arxiv_2407_07815.fundamentalCube`, `fundamentalCubeSet`, `injective_fundamentalCube`,
  `fundamentalCubeEquiv`: the fundamental cube $\tau_k : \{0,1\}^k \to F_k$ and its bijection onto
  $F_k^\square \subseteq F_k$.
* `Papers.arxiv_2407_07815.IsAffineGroupHom`, `affineGroupHoms`, `IsAddAffineGroupHom`,
  `addAffineGroupHoms`: multiplicative and additive affine homomorphisms between groups, their
  one-sided normal forms, quadruple characterization, unique extension from the pointed generator
  set $F_k^*$, and lifting across quotient groups.
* `Papers.arxiv_2407_07815.simpleCubeEval`, `IsSimpleCube`, `generalCubeEval`, `IsGeneralCube`,
  `isSimpleCube_iff_comp_fundamentalCube`, `exists_simpleCubeEval_eq_generalCubeEval`,
  `isSimpleCube_iff_isGeneralCube`: simple and general $k$-dimensional cubes in arbitrary groups,
  their characterization via affine morphisms from $F_k$, and their equivalence for positive
  dimension.

## Source correspondence

* Section 2, ordered products and conjugation identities (lines 232–237): `orderedProd`,
  `groupConj`, `orderedProd_mul_eq_mul_orderedProd_groupConj`.
* Section 2, Equation `\label{tauk}` (lines 238–243): `fundamentalCube`, `fundamentalCubeSet`,
  `injective_fundamentalCube`, `fundamentalCubeEquiv`.
* Section 3, Definition 3.1 and one-sided remarks (lines 247–251): `IsAffineGroupHom`,
  `affineGroupHoms`, `isAffineGroupHom_iff_left`, `isAffineGroupHom_iff_right`.
* Section 3, Lemma 3.2 (`\label{charaff}`, line 252): `isAffineGroupHom_iff_quadruple`.
* Section 3, Lemma 3.3 (`\label{affchar}`, line 262): `freeGenPointed`,
  `exists_isAffineGroupHom_extend`, `eq_of_isAffineGroupHom_eq_on_freeGenPointed`,
  `freeGenPointedEquivAffine`.
* Section 3, Lemma 3.4 (`\label{lift}`, line 276): `exists_isAffineGroupHom_lift_quotient`.
* Section 4, Equation `\label{simplecubes}` and Lemma 4.1 (`\label{simpaffdef}`, lines 289–299):
  `simpleCubeEval`, `IsSimpleCube`, `isSimpleCube_iff_comp_fundamentalCube`.
* Section 4, Lemma 4.2 (`\label{homeqlem}`, line 306) and Corollary 4.3 (`\label{simpisgeneral}`,
  line 313): `generalCubeEval`, `IsGeneralCube`, `exists_simpleCubeEval_eq_generalCubeEval`,
  `isSimpleCube_iff_isGeneralCube`, `setOf_isSimpleCube_eq_setOf_isGeneralCube`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2407_07815

/-! ### Section 2: Discrete hypercubes, support, height, and domains -/

/-- The discrete $n$-dimensional hypercube $\{0,1\}^n$, modeled as `Fin n → Fin 2`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Fin 2

/-- The all-zero vertex $0^n$ of the discrete hypercube $\{0,1\}^n$. -/
def cubeZero (n : ℕ) : Cube n := fun _ ↦ 0

theorem cubeZero_def (n : ℕ) : cubeZero n = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem cubeZero_apply (n : ℕ) (i : Fin n) : cubeZero n i = 0 := rfl

/-- The all-one vertex $1^n$ of the discrete hypercube $\{0,1\}^n$. -/
def cubeOne (n : ℕ) : Cube n := fun _ ↦ 1

theorem cubeOne_def (n : ℕ) : cubeOne n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem cubeOne_apply (n : ℕ) (i : Fin n) : cubeOne n i = 1 := rfl

/-- For positive dimension $n$, the vertices $0^n$ and $1^n$ are distinct. -/
theorem cubeZero_ne_cubeOne {n : ℕ} (hn : 0 < n) : cubeZero n ≠ cubeOne n := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- The punctured hypercube (corner domain) $\{0,1\}^n_* = \{0,1\}^n \setminus \{1^n\}$. -/
abbrev CornerDomain (n : ℕ) : Type := {v : Cube n // v ≠ cubeOne n}

/-- The support $\mathrm{sp}(v) = \{i \in \{0,\dots,n-1\} \mid v_i = 1\}$ of a cube vertex $v$. -/
def cubeSupport {n : ℕ} (v : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ v i = 1)

theorem cubeSupport_def {n : ℕ} (v : Cube n) :
    cubeSupport v = Finset.univ.filter (fun i ↦ v i = 1) := rfl

@[simp, grind =]
theorem mem_cubeSupport {n : ℕ} {v : Cube n} {i : Fin n} :
    i ∈ cubeSupport v ↔ v i = 1 := by
  simp [cubeSupport]

/-- A coordinate `i` lies outside the support of `v` if and only if `v i = 0`. -/
theorem notMem_cubeSupport {n : ℕ} {v : Cube n} {i : Fin n} :
    i ∉ cubeSupport v ↔ v i = 0 := by
  rw [mem_cubeSupport]
  rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with h | h <;> rw [h] <;> decide

@[simp, grind =]
theorem cubeSupport_cubeZero (n : ℕ) : cubeSupport (cubeZero n) = ∅ := by
  ext i
  simp

@[simp, grind =]
theorem cubeSupport_cubeOne (n : ℕ) : cubeSupport (cubeOne n) = Finset.univ := by
  ext i
  simp

/-- Two cube vertices are equal if and only if they have the same support. -/
theorem cubeSupport_inj {n : ℕ} {v w : Cube n} :
    cubeSupport v = cubeSupport w ↔ v = w := by
  constructor
  · intro h
    funext i
    have hmem : i ∈ cubeSupport v ↔ i ∈ cubeSupport w := by rw [h]
    rw [mem_cubeSupport, mem_cubeSupport] at hmem
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv | hv <;>
      rcases Fin.exists_fin_two.mp ⟨w i, rfl⟩ with hw | hw
    · rw [hv, hw]
    · exfalso
      rw [hv, hw] at hmem
      exact absurd (hmem.mpr rfl) (by decide)
    · exfalso
      rw [hv, hw] at hmem
      exact absurd (hmem.mp rfl) (by decide)
    · rw [hv, hw]
  · rintro rfl
    rfl

/-- The height $h(v) = \sum_{i=0}^{n-1} v_i$ of a vertex $v \in \{0,1\}^n$. -/
def cubeHeight {n : ℕ} (v : Cube n) : ℕ :=
  ∑ i : Fin n, (v i : ℕ)

theorem cubeHeight_def {n : ℕ} (v : Cube n) :
    cubeHeight v = ∑ i : Fin n, (v i : ℕ) := rfl

private lemma finTwo_val_eq_ite (x : Fin 2) : (x : ℕ) = if x = 1 then 1 else 0 := by
  fin_cases x <;> rfl

/-- The height $h(v)$ equals the cardinality of the support $\mathrm{sp}(v)$. -/
theorem cubeHeight_eq_card_cubeSupport {n : ℕ} (v : Cube n) :
    cubeHeight v = #(cubeSupport v) := by
  rw [cubeHeight_def, cubeSupport_def, Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _ ↦ finTwo_val_eq_ite (v i))

@[simp, grind =]
theorem cubeHeight_cubeZero (n : ℕ) : cubeHeight (cubeZero n) = 0 := by
  simp [cubeHeight_def]

@[simp, grind =]
theorem cubeHeight_cubeOne (n : ℕ) : cubeHeight (cubeOne n) = n := by
  simp [cubeHeight_def]

/-- Every vertex $v \in \{0,1\}^n$ has height at most $n$. -/
theorem cubeHeight_le {n : ℕ} (v : Cube n) : cubeHeight v ≤ n := by
  rw [cubeHeight_eq_card_cubeSupport]
  simpa using Finset.card_le_univ (cubeSupport v)

@[simp, grind =]
theorem cubeHeight_eq_zero {n : ℕ} {v : Cube n} :
    cubeHeight v = 0 ↔ v = cubeZero n := by
  rw [cubeHeight_eq_card_cubeSupport, Finset.card_eq_zero, ← cubeSupport_cubeZero n,
    cubeSupport_inj]

/-- A vertex $v \in \{0,1\}^n$ equals $0^n$ if and only if its height is $0$. -/
theorem eq_cubeZero_iff_cubeHeight_eq_zero {n : ℕ} {v : Cube n} :
    v = cubeZero n ↔ cubeHeight v = 0 :=
  cubeHeight_eq_zero.symm

/-- A vertex $v \in \{0,1\}^n$ equals $1^n$ if and only if its height is $n$. -/
theorem eq_cubeOne_iff_cubeHeight_eq {n : ℕ} {v : Cube n} :
    v = cubeOne n ↔ cubeHeight v = n := by
  constructor
  · rintro rfl
    exact cubeHeight_cubeOne n
  · intro h
    rw [cubeHeight_eq_card_cubeSupport] at h
    have huniv : cubeSupport v = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
    rwa [← cubeSupport_cubeOne n, cubeSupport_inj] at huniv

/-- A vertex $v \in \{0,1\}^n$ differs from $1^n$ if and only if $h(v) < n$. -/
theorem ne_cubeOne_iff_cubeHeight_lt {n : ℕ} {v : Cube n} :
    v ≠ cubeOne n ↔ cubeHeight v < n := by
  rw [ne_eq, eq_cubeOne_iff_cubeHeight_eq]
  have hle := cubeHeight_le v
  omega

/-- A vertex $v \in \{0,1\}^n$ differs from $1^n$ if and only if it has a zero coordinate. -/
theorem ne_cubeOne_iff_exists_eq_zero {n : ℕ} {v : Cube n} :
    v ≠ cubeOne n ↔ ∃ i : Fin n, v i = 0 := by
  constructor
  · intro hv
    by_contra! hall
    apply hv
    funext i
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with h0 | h1
    · exact absurd h0 (hall i)
    · exact h1
  · rintro ⟨i, hi⟩ h
    have hi1 : v i = 1 := by simp [h]
    rw [hi] at hi1
    exact absurd hi1 (by decide)

@[simp, grind =]
theorem cubeHeight_snoc {n : ℕ} (v : Cube n) (x : Fin 2) :
    cubeHeight (Fin.snoc v x : Cube (n + 1)) = cubeHeight v + (x : ℕ) := by
  rw [cubeHeight_def, Fin.sum_univ_castSucc, cubeHeight_def]
  simp

@[simp, grind =]
theorem cubeHeight_cons {n : ℕ} (x : Fin 2) (v : Cube n) :
    cubeHeight (Fin.cons x v : Cube (n + 1)) = (x : ℕ) + cubeHeight v := by
  rw [cubeHeight_def, Fin.sum_univ_succ, cubeHeight_def]
  simp

@[simp, grind =]
theorem cubeHeight_insertNth {n : ℕ} (i : Fin (n + 1)) (x : Fin 2) (v : Cube n) :
    cubeHeight (i.insertNth x v : Cube (n + 1)) = (x : ℕ) + cubeHeight v := by
  rw [cubeHeight_def, Fin.sum_univ_succAbove _ i, cubeHeight_def]
  simp

@[simp, grind =]
theorem cubeHeight_single {n : ℕ} (i : Fin n) :
    cubeHeight (Pi.single i (1 : Fin 2)) = 1 := by
  rw [cubeHeight_def, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- The bounded-height slice $\{0,1\}^n_m = \{v \in \{0,1\}^n \mid h(v) \le m\}$. -/
abbrev CubeAtMost (n m : ℕ) : Type := {v : Cube n // cubeHeight v ≤ m}

/-! ### Section 2: Ordered left-to-right group products and conjugation -/

/-- The ordered left-to-right product $\prod_{i=1}^n g_i = g_1 g_2 \cdots g_n$ in a monoid. -/
def orderedProd {n : ℕ} {G : Type*} [Monoid G] (g : Fin n → G) : G :=
  (List.ofFn g).prod

theorem orderedProd_def {n : ℕ} {G : Type*} [Monoid G] (g : Fin n → G) :
    orderedProd g = (List.ofFn g).prod := rfl

@[simp, grind =]
theorem orderedProd_zero {G : Type*} [Monoid G] (g : Fin 0 → G) :
    orderedProd g = 1 := by
  simp [orderedProd_def]

@[simp, grind =]
theorem orderedProd_one {G : Type*} [Monoid G] (g : Fin 1 → G) :
    orderedProd g = g 0 := by
  simp [orderedProd_def]

/-- Splitting off the first factor of an ordered product over `Fin (n + 1)`. -/
theorem orderedProd_succ {n : ℕ} {G : Type*} [Monoid G] (g : Fin (n + 1) → G) :
    orderedProd g = g 0 * orderedProd (fun i : Fin n ↦ g i.succ) := by
  simp [orderedProd_def, List.ofFn_succ]

/-- Splitting off the last factor of an ordered product over `Fin (n + 1)`. -/
theorem orderedProd_castSucc {n : ℕ} {G : Type*} [Monoid G] (g : Fin (n + 1) → G) :
    orderedProd g = orderedProd (fun i : Fin n ↦ g i.castSucc) * g (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderedProd_succ, ih (fun i ↦ g i.succ), orderedProd_succ]
    simp [mul_assoc]

/-- Explicit expansion of an ordered product of length `2`. -/
theorem orderedProd_two {G : Type*} [Monoid G] (g : Fin 2 → G) :
    orderedProd g = g 0 * g 1 := by
  rw [orderedProd_succ, orderedProd_one]
  rfl

@[simp, grind =]
theorem orderedProd_cons {n : ℕ} {G : Type*} [Monoid G] (x : G) (g : Fin n → G) :
    orderedProd (Fin.cons x g : Fin (n + 1) → G) = x * orderedProd g := by
  rw [orderedProd_succ]
  simp

@[simp, grind =]
theorem orderedProd_snoc {n : ℕ} {G : Type*} [Monoid G] (g : Fin n → G) (x : G) :
    orderedProd (Fin.snoc g x : Fin (n + 1) → G) = orderedProd g * x := by
  rw [orderedProd_castSucc]
  simp

@[simp, grind =]
theorem orderedProd_const_one {n : ℕ} {G : Type*} [Monoid G] :
    orderedProd (fun _ : Fin n ↦ (1 : G)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [orderedProd_succ, one_mul, ih]

/-- An ordered product whose factors are all `1` evaluates to `1`. -/
theorem orderedProd_eq_one {n : ℕ} {G : Type*} [Monoid G] {g : Fin n → G}
    (h : ∀ i, g i = 1) : orderedProd g = 1 := by
  have hg : g = fun _ ↦ 1 := funext h
  rw [hg, orderedProd_const_one]

/-- If at most one factor in an ordered product differs from `1`, the product equals that factor. -/
theorem orderedProd_ite_eq {n : ℕ} {G : Type*} [Monoid G] (i : Fin n) (x : G) :
    orderedProd (fun j : Fin n ↦ if j = i then x else 1) = x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [orderedProd_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [↓reduceIte]
      have htail : (fun j : Fin n ↦ if j.succ = (0 : Fin (n + 1)) then x else 1) = fun _ ↦ 1 := by
        funext j
        simp [Fin.succ_ne_zero]
      rw [htail, orderedProd_const_one, mul_one]
    · have h0 : ((0 : Fin (n + 1)) = i'.succ) = False :=
        eq_false (Fin.succ_ne_zero i').symm
      simp only [h0, ↓reduceIte, one_mul, Fin.succ_inj]
      exact ih i'

/-- Splitting an ordered product over `Fin (m + n)` into its prefix and suffix blocks. -/
theorem orderedProd_add {m n : ℕ} {G : Type*} [Monoid G] (g : Fin (m + n) → G) :
    orderedProd g =
      orderedProd (fun i : Fin m ↦ g (Fin.castAdd n i)) *
        orderedProd (fun j : Fin n ↦ g (Fin.natAdd m j)) := by
  induction n with
  | zero =>
    simp only [orderedProd_zero, mul_one]
    congr 1
  | succ n ih =>
    have hhead := orderedProd_castSucc (n := m + n) g
    rw [hhead, ih (fun i : Fin (m + n) ↦ g i.castSucc),
      orderedProd_castSucc (fun j : Fin (n + 1) ↦ g (Fin.natAdd m j)), mul_assoc]
    congr 1

/-- A monoid homomorphism preserves ordered left-to-right products. -/
@[simp, grind =]
theorem map_orderedProd {n : ℕ} {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    (f : G₁ →* G₂) (g : Fin n → G₁) :
    f (orderedProd g) = orderedProd (fun i ↦ f (g i)) := by
  rw [orderedProd_def, orderedProd_def, map_list_prod, List.map_ofFn]
  rfl

/-- In a commutative monoid, `orderedProd` coincides with `Finset.prod` over `Fin n`. -/
theorem orderedProd_eq_prod {n : ℕ} {G : Type*} [CommMonoid G] (g : Fin n → G) :
    orderedProd g = ∏ i : Fin n, g i :=
  Fin.prod_ofFn g

/-- Right-acting group conjugation $g^h := h^{-1} g h$. -/
def groupConj {G : Type*} [Group G] (g h : G) : G :=
  h⁻¹ * g * h

theorem groupConj_def {G : Type*} [Group G] (g h : G) :
    groupConj g h = h⁻¹ * g * h := rfl

@[simp, grind =]
theorem groupConj_one_left {G : Type*} [Group G] (h : G) :
    groupConj (1 : G) h = 1 := by
  simp [groupConj_def]

@[simp, grind =]
theorem groupConj_one_right {G : Type*} [Group G] (g : G) :
    groupConj g (1 : G) = g := by
  simp [groupConj_def]

/-- Right-action associativity of conjugation: $g^{h_1 h_2} = (g^{h_1})^{h_2}$. -/
theorem groupConj_mul_right {G : Type*} [Group G] (g h₁ h₂ : G) :
    groupConj g (h₁ * h₂) = groupConj (groupConj g h₁) h₂ := by
  simp [groupConj_def, mul_assoc]

@[simp, grind =]
theorem groupConj_mul {G : Type*} [Group G] (g₁ g₂ h : G) :
    groupConj (g₁ * g₂) h = groupConj g₁ h * groupConj g₂ h := by
  simp only [groupConj_def]
  group

/-- Conjugation $g \mapsto g^h = h^{-1} g h$ as a bundled group homomorphism. -/
def groupConjHom {G : Type*} [Group G] (h : G) : G →* G where
  toFun g := groupConj g h
  map_one' := groupConj_one_left h
  map_mul' g₁ g₂ := groupConj_mul g₁ g₂ h

@[simp, grind =]
theorem groupConjHom_apply {G : Type*} [Group G] (h g : G) :
    groupConjHom h g = groupConj g h := rfl

@[simp, grind =]
theorem groupConj_inv {G : Type*} [Group G] (g h : G) :
    groupConj g⁻¹ h = (groupConj g h)⁻¹ :=
  map_inv (groupConjHom h) g

@[simp, grind =]
theorem groupConj_npow {G : Type*} [Group G] (g h : G) (n : ℕ) :
    groupConj (g ^ n) h = (groupConj g h) ^ n :=
  map_pow (groupConjHom h) g n

@[simp, grind =]
theorem groupConj_zpow {G : Type*} [Group G] (g h : G) (n : ℤ) :
    groupConj (g ^ n) h = (groupConj g h) ^ n :=
  map_zpow (groupConjHom h) g n

/-- Conjugation distributes over ordered left-to-right products. -/
theorem groupConj_orderedProd {n : ℕ} {G : Type*} [Group G] (g : Fin n → G) (h : G) :
    groupConj (orderedProd g) h = orderedProd (fun i ↦ groupConj (g i) h) :=
  map_orderedProd (groupConjHom h) g

/-- Moving an element $h$ past an ordered product conjugates every factor:
$g_1 g_2 \cdots g_n h = h g_1^h g_2^h \cdots g_n^h$. -/
theorem orderedProd_mul_eq_mul_orderedProd_groupConj {n : ℕ} {G : Type*} [Group G]
    (g : Fin n → G) (h : G) :
    orderedProd g * h = h * orderedProd (fun i ↦ groupConj (g i) h) := by
  rw [← groupConj_orderedProd, groupConj_def]
  group

/-! ### Section 2: The fundamental cube in the free group -/

/-- The fundamental $k$-dimensional cube $\tau_k : \{0,1\}^k \to F_k$, mapping
$v \mapsto \prod_{i=1}^k g_i^{v_i}$ in the free group on `Fin k`. -/
def fundamentalCube (k : ℕ) : Cube k → FreeGroup (Fin k) :=
  fun v ↦ orderedProd (fun i ↦ (FreeGroup.of i) ^ (v i : ℕ))

theorem fundamentalCube_def (k : ℕ) (v : Cube k) :
    fundamentalCube k v = orderedProd (fun i ↦ (FreeGroup.of i) ^ (v i : ℕ)) := rfl

@[simp, grind =]
theorem fundamentalCube_cubeZero (k : ℕ) :
    fundamentalCube k (cubeZero k) = 1 := by
  simp [fundamentalCube_def]

@[simp, grind =]
theorem fundamentalCube_single {k : ℕ} (i : Fin k) :
    fundamentalCube k (Pi.single i 1) = FreeGroup.of i := by
  rw [fundamentalCube_def]
  let e : Cube k := Pi.single i 1
  have h : (fun j : Fin k ↦ (FreeGroup.of j) ^ (e j : ℕ)) =
      fun j : Fin k ↦ if j = i then FreeGroup.of i else 1 := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [e]
    · simp [e, hji]
  rw [h, orderedProd_ite_eq]

/-- The image $F_k^\square \subseteq F_k$ of the fundamental cube $\tau_k$. -/
def fundamentalCubeSet (k : ℕ) : Set (FreeGroup (Fin k)) :=
  Set.range (fundamentalCube k)

theorem fundamentalCubeSet_def (k : ℕ) :
    fundamentalCubeSet k = Set.range (fundamentalCube k) := rfl

@[simp, grind =]
theorem mem_fundamentalCubeSet {k : ℕ} {x : FreeGroup (Fin k)} :
    x ∈ fundamentalCubeSet k ↔ ∃ v : Cube k, fundamentalCube k v = x := Iff.rfl

/-- Every vertex evaluation of `fundamentalCube k` belongs to `fundamentalCubeSet k`. -/
theorem fundamentalCube_mem_fundamentalCubeSet (k : ℕ) (v : Cube k) :
    fundamentalCube k v ∈ fundamentalCubeSet k := ⟨v, rfl⟩

/-- The fundamental cube map $\tau_k : \{0,1\}^k \to F_k$ is injective. -/
theorem injective_fundamentalCube (k : ℕ) : Function.Injective (fundamentalCube k) := by
  intro v w hvw
  funext j
  let φ : FreeGroup (Fin k) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0))
  have eval_φ : ∀ u : Cube k, (φ (fundamentalCube k u)).toAdd = (u j : ℕ) := by
    intro u
    rw [fundamentalCube_def, map_orderedProd]
    have hterm : (fun i : Fin k ↦ φ ((FreeGroup.of i) ^ (u i : ℕ))) =
        fun i : Fin k ↦ if i = j then Multiplicative.ofAdd ((u j : ℕ) : ℤ) else 1 := by
      funext i
      rw [map_pow]
      simp only [φ, FreeGroup.lift_apply_of]
      by_cases hij : i = j
      · subst hij
        simp [← ofAdd_nsmul]
      · simp [hij]
    rw [hterm, orderedProd_ite_eq, toAdd_ofAdd]
  have hcoord : ((v j : ℕ) : ℤ) = ((w j : ℕ) : ℤ) := by
    rw [← eval_φ v, ← eval_φ w, hvw]
  exact Fin.ext (Int.ofNat.inj hcoord)

/-- The bijection $\tau_k : \{0,1\}^k \simeq F_k^\square$ between the discrete hypercube and its
image in the free group $F_k$. -/
noncomputable def fundamentalCubeEquiv (k : ℕ) : Cube k ≃ fundamentalCubeSet k :=
  Equiv.ofInjective (fundamentalCube k) (injective_fundamentalCube k)

@[simp, grind =]
theorem coe_fundamentalCubeEquiv (k : ℕ) (v : Cube k) :
    (fundamentalCubeEquiv k v : FreeGroup (Fin k)) = fundamentalCube k v := rfl

@[simp, grind =]
theorem fundamentalCubeEquiv_symm_apply (k : ℕ) (v : Cube k) :
    (fundamentalCubeEquiv k).symm ⟨fundamentalCube k v, ⟨v, rfl⟩⟩ = v :=
  (fundamentalCubeEquiv k).symm_apply_apply v

/-! ### Section 3: Affine homomorphisms between groups -/

/-- A map $f : G_1 \to G_2$ between groups is an affine morphism if $f(x) = a_1 m(x) a_2$ for some
elements $a_1, a_2 \in G_2$ and group homomorphism $m : G_1 \to* G_2$. -/
def IsAffineGroupHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ → G₂) : Prop :=
  ∃ (a₁ a₂ : G₂) (m : G₁ →* G₂), ∀ x, f x = a₁ * m x * a₂

theorem isAffineGroupHom_def {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ → G₂) :
    IsAffineGroupHom f ↔ ∃ (a₁ a₂ : G₂) (m : G₁ →* G₂), ∀ x, f x = a₁ * m x * a₂ := Iff.rfl

/-- The set $\mathrm{Aff}(G_1, G_2)$ of all affine morphisms from $G_1$ to $G_2$. -/
def affineGroupHoms (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Set (G₁ → G₂) :=
  {f | IsAffineGroupHom f}

theorem affineGroupHoms_def (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    affineGroupHoms G₁ G₂ = {f | IsAffineGroupHom f} := rfl

@[simp, grind =]
theorem mem_affineGroupHoms {G₁ G₂ : Type*} [Group G₁] [Group G₂] {f : G₁ → G₂} :
    f ∈ affineGroupHoms G₁ G₂ ↔ IsAffineGroupHom f := Iff.rfl

/-- Left normal form of an affine group morphism: $f \in \mathrm{Aff}(G_1, G_2)$ if and only if
$f(x) = a m(x)$ for some $a \in G_2$ and group homomorphism $m : G_1 \to* G_2$. -/
theorem isAffineGroupHom_iff_left {G₁ G₂ : Type*} [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsAffineGroupHom f ↔ ∃ (a : G₂) (m : G₁ →* G₂), ∀ x, f x = a * m x := by
  constructor
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨a₁ * a₂, (groupConjHom a₂).comp m, fun x ↦ ?_⟩
    rw [hf x, MonoidHom.comp_apply, groupConjHom_apply, groupConj_def]
    group
  · rintro ⟨a, m, hf⟩
    refine ⟨a, 1, m, fun x ↦ ?_⟩
    rw [hf x, mul_one]

/-- Right normal form of an affine group morphism: $f \in \mathrm{Aff}(G_1, G_2)$ if and only if
$f(x) = m(x) a$ for some $a \in G_2$ and group homomorphism $m : G_1 \to* G_2$. -/
theorem isAffineGroupHom_iff_right {G₁ G₂ : Type*} [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsAffineGroupHom f ↔ ∃ (a : G₂) (m : G₁ →* G₂), ∀ x, f x = m x * a := by
  constructor
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨a₁ * a₂, (groupConjHom a₁⁻¹).comp m, fun x ↦ ?_⟩
    rw [hf x, MonoidHom.comp_apply, groupConjHom_apply, groupConj_def]
    group
  · rintro ⟨a, m, hf⟩
    refine ⟨1, a, m, fun x ↦ ?_⟩
    rw [hf x, one_mul]

/-- Every group homomorphism is an affine group morphism. -/
theorem MonoidHom.isAffineGroupHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] (m : G₁ →* G₂) :
    IsAffineGroupHom (m : G₁ → G₂) :=
  isAffineGroupHom_iff_left.mpr ⟨1, m, fun x ↦ (one_mul (m x)).symm⟩

/-- The identity map on any group is an affine group morphism. -/
@[simp]
theorem isAffineGroupHom_id (G : Type*) [Group G] :
    IsAffineGroupHom (id : G → G) :=
  MonoidHom.isAffineGroupHom (MonoidHom.id G)

/-- Every constant map between groups is an affine group morphism. -/
@[simp]
theorem isAffineGroupHom_const {G₁ G₂ : Type*} [Group G₁] [Group G₂] (c : G₂) :
    IsAffineGroupHom (fun _ : G₁ ↦ c) :=
  isAffineGroupHom_iff_left.mpr ⟨c, 1, fun _ ↦ (mul_one c).symm⟩

/-- Affine group morphisms are closed under composition. -/
theorem IsAffineGroupHom.comp {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {f : G₂ → G₃} {g : G₁ → G₂} (hf : IsAffineGroupHom f) (hg : IsAffineGroupHom g) :
    IsAffineGroupHom (f ∘ g) := by
  obtain ⟨a, mf, hfa⟩ := isAffineGroupHom_iff_left.mp hf
  obtain ⟨b, mg, hgb⟩ := isAffineGroupHom_iff_left.mp hg
  refine isAffineGroupHom_iff_left.mpr ⟨a * mf b, mf.comp mg, fun x ↦ ?_⟩
  simp [hfa, hgb, mul_assoc]

/-- Additive counterpart: a map $f : A_1 \to A_2$ between additive groups is an affine morphism if
$f(x) = a_1 + m(x) + a_2$ for some $a_1, a_2 \in A_2$ and additive homomorphism
$m : A_1 \to+ A_2$. -/
def IsAddAffineGroupHom {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂] (f : A₁ → A₂) : Prop :=
  ∃ (a₁ a₂ : A₂) (m : A₁ →+ A₂), ∀ x, f x = a₁ + m x + a₂

theorem isAddAffineGroupHom_def {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂] (f : A₁ → A₂) :
    IsAddAffineGroupHom f ↔ ∃ (a₁ a₂ : A₂) (m : A₁ →+ A₂), ∀ x, f x = a₁ + m x + a₂ := Iff.rfl

/-- The set of all additive affine morphisms from $A_1$ to $A_2$. -/
def addAffineGroupHoms (A₁ A₂ : Type*) [AddGroup A₁] [AddGroup A₂] : Set (A₁ → A₂) :=
  {f | IsAddAffineGroupHom f}

theorem addAffineGroupHoms_def (A₁ A₂ : Type*) [AddGroup A₁] [AddGroup A₂] :
    addAffineGroupHoms A₁ A₂ = {f | IsAddAffineGroupHom f} := rfl

@[simp, grind =]
theorem mem_addAffineGroupHoms {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂] {f : A₁ → A₂} :
    f ∈ addAffineGroupHoms A₁ A₂ ↔ IsAddAffineGroupHom f := Iff.rfl

/-- Bridge between additive affine morphisms on `A₁ → A₂` and multiplicative affine morphisms on
`Multiplicative A₁ → Multiplicative A₂`. -/
theorem isAddAffineGroupHom_iff_multiplicative {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂]
    {f : A₁ → A₂} :
    IsAddAffineGroupHom f ↔
      IsAffineGroupHom (fun x : Multiplicative A₁ ↦ Multiplicative.ofAdd (f x.toAdd)) := by
  constructor
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨Multiplicative.ofAdd a₁, Multiplicative.ofAdd a₂, m.toMultiplicative, fun x ↦ ?_⟩
    change Multiplicative.ofAdd (f x.toAdd) =
      Multiplicative.ofAdd (a₁ + m x.toAdd + a₂)
    rw [hf]
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨a₁.toAdd, a₂.toAdd, AddMonoidHom.toMultiplicative.symm m, fun x ↦ ?_⟩
    exact congrArg Multiplicative.toAdd (hf (Multiplicative.ofAdd x))

/-- Equivalently, `Multiplicative.ofAdd ∘ f ∘ Multiplicative.toAdd` is a multiplicative affine
group morphism if and only if `f` is an additive affine group morphism. -/
theorem isAffineGroupHom_multiplicative_iff {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂]
    {f : A₁ → A₂} :
    IsAffineGroupHom (Multiplicative.ofAdd ∘ f ∘ Multiplicative.toAdd :
        Multiplicative A₁ → Multiplicative A₂) ↔
      IsAddAffineGroupHom f :=
  isAddAffineGroupHom_iff_multiplicative.symm

/-- Bridge from multiplicative affine morphisms on `G₁ → G₂` to additive affine morphisms on
`Additive G₁ → Additive G₂`. -/
theorem isAffineGroupHom_iff_additive {G₁ G₂ : Type*} [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsAffineGroupHom f ↔
      IsAddAffineGroupHom (fun x : Additive G₁ ↦ Additive.ofMul (f x.toMul)) := by
  constructor
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨Additive.ofMul a₁, Additive.ofMul a₂, m.toAdditive, fun x ↦ ?_⟩
    change Additive.ofMul (f x.toMul) = Additive.ofMul (a₁ * m x.toMul * a₂)
    rw [hf]
  · rintro ⟨a₁, a₂, m, hf⟩
    refine ⟨a₁.toMul, a₂.toMul, MonoidHom.toAdditive.symm m, fun x ↦ ?_⟩
    exact congrArg Additive.toMul (hf (Additive.ofMul x))

/-- Left normal form of an additive affine morphism: $f(x) = b + m(x)$. -/
theorem isAddAffineGroupHom_iff_left {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂] {f : A₁ → A₂} :
    IsAddAffineGroupHom f ↔ ∃ (b : A₂) (m : A₁ →+ A₂), ∀ x, f x = b + m x := by
  rw [isAddAffineGroupHom_iff_multiplicative, isAffineGroupHom_iff_left]
  constructor
  · rintro ⟨a, m, hf⟩
    refine ⟨a.toAdd, AddMonoidHom.toMultiplicative.symm m, fun x ↦ ?_⟩
    exact congrArg Multiplicative.toAdd (hf (Multiplicative.ofAdd x))
  · rintro ⟨b, m, hf⟩
    refine ⟨Multiplicative.ofAdd b, m.toMultiplicative, fun x ↦ ?_⟩
    change Multiplicative.ofAdd (f x.toAdd) = Multiplicative.ofAdd (b + m x.toAdd)
    rw [hf]

/-- Right normal form of an additive affine morphism: $f(x) = m(x) + b$ for an additive
homomorphism $m : A_1 \to+ A_2$ and translation $b \in A_2$. -/
theorem isAddAffineGroupHom_iff_exists_addMonoidHom_add {A₁ A₂ : Type*}
    [AddGroup A₁] [AddGroup A₂] {f : A₁ → A₂} :
    IsAddAffineGroupHom f ↔ ∃ (m : A₁ →+ A₂) (b : A₂), ∀ x, f x = m x + b := by
  rw [isAddAffineGroupHom_iff_multiplicative, isAffineGroupHom_iff_right]
  constructor
  · rintro ⟨a, m, hf⟩
    refine ⟨AddMonoidHom.toMultiplicative.symm m, a.toAdd, fun x ↦ ?_⟩
    exact congrArg Multiplicative.toAdd (hf (Multiplicative.ofAdd x))
  · rintro ⟨m, b, hf⟩
    refine ⟨Multiplicative.ofAdd b, m.toMultiplicative, fun x ↦ ?_⟩
    change Multiplicative.ofAdd (f x.toAdd) = Multiplicative.ofAdd (m x.toAdd + b)
    rw [hf]

/-- Every additive group homomorphism is an additive affine morphism. -/
theorem AddMonoidHom.isAddAffineGroupHom {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂]
    (m : A₁ →+ A₂) : IsAddAffineGroupHom (m : A₁ → A₂) :=
  isAddAffineGroupHom_iff_exists_addMonoidHom_add.mpr ⟨m, 0, fun x ↦ (add_zero (m x)).symm⟩

/-- The identity map on any additive group is an additive affine morphism. -/
@[simp]
theorem isAddAffineGroupHom_id (A : Type*) [AddGroup A] :
    IsAddAffineGroupHom (id : A → A) :=
  AddMonoidHom.isAddAffineGroupHom (AddMonoidHom.id A)

/-- Every constant map between additive groups is an additive affine morphism. -/
@[simp]
theorem isAddAffineGroupHom_const {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂] (c : A₂) :
    IsAddAffineGroupHom (fun _ : A₁ ↦ c) :=
  isAddAffineGroupHom_iff_exists_addMonoidHom_add.mpr ⟨0, c, fun _ ↦ (zero_add c).symm⟩

/-- Additive affine morphisms are closed under composition. -/
theorem IsAddAffineGroupHom.comp {A₁ A₂ A₃ : Type*} [AddGroup A₁] [AddGroup A₂] [AddGroup A₃]
    {f : A₂ → A₃} {g : A₁ → A₂} (hf : IsAddAffineGroupHom f) (hg : IsAddAffineGroupHom g) :
    IsAddAffineGroupHom (f ∘ g) := by
  rw [isAddAffineGroupHom_iff_multiplicative] at hf hg ⊢
  exact hf.comp hg

/-- Quadruple characterization of affine group morphisms: $f : G_1 \to G_2$ is an affine morphism
if and only if $a b^{-1} c d^{-1} = 1$ implies $f(a) f(b)^{-1} f(c) f(d)^{-1} = 1$ for all
$a, b, c, d \in G_1$. -/
theorem isAffineGroupHom_iff_quadruple {G₁ G₂ : Type*} [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsAffineGroupHom f ↔
      ∀ a b c d : G₁, a * b⁻¹ * c * d⁻¹ = 1 → f a * (f b)⁻¹ * f c * (f d)⁻¹ = 1 := by
  constructor
  · intro hf a b c d habcd
    obtain ⟨u, m, hfm⟩ := isAffineGroupHom_iff_left.mp hf
    have hm1 : m a * (m b)⁻¹ * m c * (m d)⁻¹ = 1 := by
      calc
        m a * (m b)⁻¹ * m c * (m d)⁻¹ = m (a * b⁻¹ * c * d⁻¹) := by
          simp [mul_assoc]
        _ = m 1 := by rw [habcd]
        _ = 1 := map_one m
    calc
      f a * (f b)⁻¹ * f c * (f d)⁻¹
        = (u * m a) * (u * m b)⁻¹ * (u * m c) * (u * m d)⁻¹ := by simp [hfm]
      _ = u * (m a * (m b)⁻¹ * m c * (m d)⁻¹) * u⁻¹ := by group
      _ = u * 1 * u⁻¹ := by rw [hm1]
      _ = 1 := by group
  · intro hquad
    let g : G₁ → G₂ := fun x ↦ f x * (f 1)⁻¹
    have hg_mul : ∀ a b : G₁, g (a * b) = g a * g b := by
      intro a b
      have hrel : (1 : G₁) * a⁻¹ * (a * b) * b⁻¹ = 1 := by group
      have hfrel := hquad 1 a (a * b) b hrel
      have hgres : (g a)⁻¹ * g (a * b) * (g b)⁻¹ = 1 := by
        calc
          (g a)⁻¹ * g (a * b) * (g b)⁻¹
            = (f a * (f 1)⁻¹)⁻¹ * (f (a * b) * (f 1)⁻¹) * (f b * (f 1)⁻¹)⁻¹ := rfl
          _ = f 1 * (f a)⁻¹ * f (a * b) * (f b)⁻¹ := by group
          _ = 1 := hfrel
      calc
        g (a * b) = g a * ((g a)⁻¹ * g (a * b) * (g b)⁻¹) * g b := by group
        _ = g a * 1 * g b := by rw [hgres]
        _ = g a * g b := by group
    refine isAffineGroupHom_iff_right.mpr ⟨f 1, MonoidHom.mk' g hg_mul, fun x ↦ ?_⟩
    change f x = f x * (f 1)⁻¹ * f 1
    group

/-- Additive quadruple characterization: $f : A_1 \to A_2$ is an additive affine morphism if and
only if $a - b + c - d = 0$ implies $f(a) - f(b) + f(c) - f(d) = 0$. -/
theorem isAddAffineGroupHom_iff_quadruple {A₁ A₂ : Type*} [AddGroup A₁] [AddGroup A₂]
    {f : A₁ → A₂} :
    IsAddAffineGroupHom f ↔
      ∀ a b c d : A₁, a - b + c - d = 0 → f a - f b + f c - f d = 0 := by
  rw [isAddAffineGroupHom_iff_multiplicative, isAffineGroupHom_iff_quadruple]
  constructor
  · intro h a b c d habcd
    have hmul :
        Multiplicative.ofAdd a * (Multiplicative.ofAdd b)⁻¹ *
          Multiplicative.ofAdd c * (Multiplicative.ofAdd d)⁻¹ = 1 := by
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add,
        ← sub_eq_add_neg, habcd, ofAdd_zero]
    have hres := congrArg Multiplicative.toAdd (h _ _ _ _ hmul)
    simpa [sub_eq_add_neg] using hres
  · intro h a b c d habcd
    have hadd : a.toAdd - b.toAdd + c.toAdd - d.toAdd = 0 := by
      have ht := congrArg Multiplicative.toAdd habcd
      simpa [sub_eq_add_neg] using ht
    have hf := h _ _ _ _ hadd
    rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add,
      ← sub_eq_add_neg, hf, ofAdd_zero]

/-! ### Section 3: Pointed generators of the free group, unique extension, and quotient lifting -/

/-- The pointed generator subset $F_k^* = \{1, g_1, \dots, g_k\}$ inside `FreeGroup (Fin k)`. -/
def freeGenPointed (k : ℕ) : Set (FreeGroup (Fin k)) :=
  insert 1 (Set.range (FreeGroup.of : Fin k → FreeGroup (Fin k)))

theorem freeGenPointed_def (k : ℕ) :
    freeGenPointed k = insert 1 (Set.range (FreeGroup.of : Fin k → FreeGroup (Fin k))) := rfl

/-- Membership in $F_k^*$: an element belongs to $F_k^*$ iff it is `1` or a generator $g_i$. -/
theorem mem_freeGenPointed {k : ℕ} {x : FreeGroup (Fin k)} :
    x ∈ freeGenPointed k ↔ x = 1 ∨ ∃ i : Fin k, FreeGroup.of i = x :=
  Set.mem_insert_iff

@[simp]
theorem one_mem_freeGenPointed (k : ℕ) :
    (1 : FreeGroup (Fin k)) ∈ freeGenPointed k :=
  Set.mem_insert 1 _

@[simp]
theorem of_mem_freeGenPointed {k : ℕ} (i : Fin k) :
    FreeGroup.of i ∈ freeGenPointed k :=
  Set.mem_insert_of_mem 1 ⟨i, rfl⟩

private lemma freeGroup_of_ne_one {α : Type*} (x : α) : (FreeGroup.of x : FreeGroup α) ≠ 1 := by
  intro h
  let φ : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  have hφ := congrArg (Multiplicative.toAdd ∘ φ) h
  simp [φ] at hφ

/-- The basepoint element `1` in $F_k^*$. -/
def freeGenPointedOne (k : ℕ) : freeGenPointed k :=
  ⟨1, one_mem_freeGenPointed k⟩

/-- The $i$-th generator $g_i$ as an element of $F_k^*$. -/
def freeGenPointedOf {k : ℕ} (i : Fin k) : freeGenPointed k :=
  ⟨FreeGroup.of i, of_mem_freeGenPointed i⟩

/-- Distinct indices yield distinct generator elements in $F_k^*$. -/
theorem freeGenPointedOf_injective (k : ℕ) :
    Function.Injective (@freeGenPointedOf k) := by
  intro i j hij
  exact FreeGroup.of_injective (congrArg Subtype.val hij)

@[simp]
theorem freeGenPointedOf_ne_one {k : ℕ} (i : Fin k) :
    freeGenPointedOf i ≠ freeGenPointedOne k := by
  intro h
  exact freeGroup_of_ne_one i (congrArg Subtype.val h)

/-- Canonical affine extension of a map $f : F_k^* \to G$ to the entire free group $F_k$, defined
by $w \mapsto f(1) \cdot h(w)$ where $h(g_i) = f(1)^{-1} f(g_i)$. -/
def extendFreeGenPointed {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) : FreeGroup (Fin k) → G :=
  fun w ↦
    f (freeGenPointedOne k) *
      FreeGroup.lift (fun i ↦ (f (freeGenPointedOne k))⁻¹ * f (freeGenPointedOf i)) w

theorem extendFreeGenPointed_def {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) (w : FreeGroup (Fin k)) :
    extendFreeGenPointed f w =
      f (freeGenPointedOne k) *
        FreeGroup.lift (fun i ↦ (f (freeGenPointedOne k))⁻¹ * f (freeGenPointedOf i)) w := rfl

/-- The canonical extension `extendFreeGenPointed f` is an affine group morphism. -/
theorem isAffineGroupHom_extendFreeGenPointed {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) :
    IsAffineGroupHom (extendFreeGenPointed f) :=
  isAffineGroupHom_iff_left.mpr ⟨f (freeGenPointedOne k),
    FreeGroup.lift (fun i ↦ (f (freeGenPointedOne k))⁻¹ * f (freeGenPointedOf i)),
    fun _ ↦ rfl⟩

@[simp, grind =]
theorem extendFreeGenPointed_apply_one {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) :
    extendFreeGenPointed f 1 = f (freeGenPointedOne k) := by
  simp [extendFreeGenPointed_def]

@[simp, grind =]
theorem extendFreeGenPointed_apply_of {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) (i : Fin k) :
    extendFreeGenPointed f (FreeGroup.of i) = f (freeGenPointedOf i) := by
  simp [extendFreeGenPointed_def]

@[simp, grind =]
theorem extendFreeGenPointed_apply_coe {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) (x : freeGenPointed k) :
    extendFreeGenPointed f x = f x := by
  rcases x with ⟨w, hw⟩
  rcases mem_freeGenPointed.mp hw with rfl | ⟨i, rfl⟩
  · exact extendFreeGenPointed_apply_one f
  · exact extendFreeGenPointed_apply_of f i

/-- Every function $f : F_k^* \to G$ extends to an affine group morphism $F : F_k \to G$. -/
theorem exists_isAffineGroupHom_extend {k : ℕ} {G : Type*} [Group G]
    (f : freeGenPointed k → G) :
    ∃ F : FreeGroup (Fin k) → G, IsAffineGroupHom F ∧ ∀ x : freeGenPointed k, F x = f x :=
  ⟨extendFreeGenPointed f, isAffineGroupHom_extendFreeGenPointed f,
    extendFreeGenPointed_apply_coe f⟩

/-- Two affine group morphisms $f_1, f_2 \in \mathrm{Aff}(F_k, G)$ that agree on $F_k^*$ are
equal everywhere on $F_k$. -/
theorem eq_of_isAffineGroupHom_eq_on_freeGenPointed {k : ℕ} {G : Type*} [Group G]
    {f₁ f₂ : FreeGroup (Fin k) → G} (hf₁ : IsAffineGroupHom f₁) (hf₂ : IsAffineGroupHom f₂)
    (h : ∀ x : freeGenPointed k, f₁ x = f₂ x) :
    f₁ = f₂ := by
  obtain ⟨a₁, m₁, hm₁⟩ := isAffineGroupHom_iff_left.mp hf₁
  obtain ⟨a₂, m₂, hm₂⟩ := isAffineGroupHom_iff_left.mp hf₂
  have ha : a₁ = a₂ := by
    have h1 := h (freeGenPointedOne k)
    simpa [freeGenPointedOne, hm₁, hm₂] using h1
  subst ha
  have hm : m₁ = m₂ := by
    ext i
    have hi := h (freeGenPointedOf i)
    simp only [freeGenPointedOf, hm₁, hm₂] at hi
    exact mul_left_cancel hi
  subst hm
  funext w
  rw [hm₁, hm₂]

/-- Natural bijection between functions $F_k^* \to G$ on the pointed generator set and affine group
morphisms $\mathrm{Aff}(F_k, G)$. -/
def freeGenPointedEquivAffine (k : ℕ) (G : Type*) [Group G] :
    (freeGenPointed k → G) ≃ affineGroupHoms (FreeGroup (Fin k)) G where
  toFun f := ⟨extendFreeGenPointed f, isAffineGroupHom_extendFreeGenPointed f⟩
  invFun F x := F.1 x
  left_inv f := by
    funext x
    exact extendFreeGenPointed_apply_coe f x
  right_inv F := by
    apply Subtype.ext
    exact eq_of_isAffineGroupHom_eq_on_freeGenPointed
      (isAffineGroupHom_extendFreeGenPointed fun x : freeGenPointed k ↦ F.1 x) F.2
      (extendFreeGenPointed_apply_coe fun x : freeGenPointed k ↦ F.1 x)

@[simp, grind =]
theorem coe_freeGenPointedEquivAffine (k : ℕ) {G : Type*} [Group G]
    (f : freeGenPointed k → G) :
    (freeGenPointedEquivAffine k G f : FreeGroup (Fin k) → G) = extendFreeGenPointed f := rfl

@[simp, grind =]
theorem freeGenPointedEquivAffine_symm_apply (k : ℕ) {G : Type*} [Group G]
    (F : affineGroupHoms (FreeGroup (Fin k)) G) (x : freeGenPointed k) :
    (freeGenPointedEquivAffine k G).symm F x = (F : FreeGroup (Fin k) → G) x := rfl

/-- Every affine morphism $f \in \mathrm{Aff}(F_k, G / N)$ into a quotient group lifts to an
affine morphism $f' \in \mathrm{Aff}(F_k, G)$ satisfying $\pi \circ f' = f$. -/
theorem exists_isAffineGroupHom_lift_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {k : ℕ} {f : FreeGroup (Fin k) → G ⧸ N}
    (hf : IsAffineGroupHom f) :
    ∃ f' : FreeGroup (Fin k) → G,
      IsAffineGroupHom f' ∧ (QuotientGroup.mk : G → G ⧸ N) ∘ f' = f := by
  classical
  have hsurj : ∀ x : freeGenPointed k, ∃ g : G, (QuotientGroup.mk g : G ⧸ N) = f x :=
    fun x ↦ QuotientGroup.mk_surjective (f x)
  choose g hg using hsurj
  refine ⟨extendFreeGenPointed g, isAffineGroupHom_extendFreeGenPointed g, ?_⟩
  have hcomp : IsAffineGroupHom ((QuotientGroup.mk : G → G ⧸ N) ∘ extendFreeGenPointed g) := by
    have hmk : IsAffineGroupHom (QuotientGroup.mk : G → G ⧸ N) :=
      MonoidHom.isAffineGroupHom (QuotientGroup.mk' N)
    exact hmk.comp (isAffineGroupHom_extendFreeGenPointed g)
  refine eq_of_isAffineGroupHom_eq_on_freeGenPointed hcomp hf (fun x ↦ ?_)
  simp [hg]

/-! ### Section 4: Simple cubes and general cubes in non-commutative groups -/

/-- Evaluation of the simple $k$-dimensional cube determined by base element $a_0 \in G$ and steps
$a_1, \dots, a_k \in G$: $c(v) = a_0 \prod_{i=1}^k a_i^{v_i}$. -/
def simpleCubeEval {k : ℕ} {G : Type*} [Group G]
    (a₀ : G) (a : Fin k → G) (v : Cube k) : G :=
  a₀ * orderedProd (fun i ↦ (a i) ^ (v i : ℕ))

theorem simpleCubeEval_def {k : ℕ} {G : Type*} [Group G]
    (a₀ : G) (a : Fin k → G) (v : Cube k) :
    simpleCubeEval a₀ a v = a₀ * orderedProd (fun i ↦ (a i) ^ (v i : ℕ)) := rfl

@[simp, grind =]
theorem simpleCubeEval_zero {G : Type*} [Group G] (a₀ : G) (a : Fin 0 → G) (v : Cube 0) :
    simpleCubeEval a₀ a v = a₀ := by
  simp [simpleCubeEval_def]

@[simp, grind =]
theorem simpleCubeEval_cubeZero {k : ℕ} {G : Type*} [Group G] (a₀ : G) (a : Fin k → G) :
    simpleCubeEval a₀ a (cubeZero k) = a₀ := by
  simp [simpleCubeEval_def]

@[simp, grind =]
theorem simpleCubeEval_single {k : ℕ} {G : Type*} [Group G]
    (a₀ : G) (a : Fin k → G) (i : Fin k) :
    simpleCubeEval a₀ a (Pi.single i 1) = a₀ * a i := by
  rw [simpleCubeEval_def]
  congr 1
  let e : Cube k := Pi.single i 1
  have h : (fun j : Fin k ↦ (a j) ^ (e j : ℕ)) =
      fun j : Fin k ↦ if j = i then a i else 1 := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [e]
    · simp [e, hji]
  rw [h, orderedProd_ite_eq]

/-- Evaluating a simple cube obtained by appending an extra step `x` and coordinate `b`. -/
theorem simpleCubeEval_snoc {k : ℕ} {G : Type*} [Group G]
    (a₀ : G) (a : Fin k → G) (x : G) (v : Cube k) (b : Fin 2) :
    simpleCubeEval a₀ (Fin.snoc a x : Fin (k + 1) → G) (Fin.snoc v b : Cube (k + 1)) =
      simpleCubeEval a₀ a v * x ^ (b : ℕ) := by
  rw [simpleCubeEval_def, orderedProd_castSucc, simpleCubeEval_def, mul_assoc]
  simp

/-- A map $c : \{0,1\}^k \to G$ is a simple cube if $c(v) = a_0 \prod_{i=1}^k a_i^{v_i}$ for some
$a_0, a_1, \dots, a_k \in G$. -/
def IsSimpleCube {G : Type*} [Group G] (k : ℕ) (c : Cube k → G) : Prop :=
  ∃ (a₀ : G) (a : Fin k → G), c = simpleCubeEval a₀ a

theorem isSimpleCube_def {G : Type*} [Group G] (k : ℕ) (c : Cube k → G) :
    IsSimpleCube k c ↔ ∃ (a₀ : G) (a : Fin k → G), c = simpleCubeEval a₀ a := Iff.rfl

@[simp]
theorem isSimpleCube_simpleCubeEval {G : Type*} [Group G] {k : ℕ}
    (a₀ : G) (a : Fin k → G) :
    IsSimpleCube k (simpleCubeEval a₀ a) := ⟨a₀, a, rfl⟩

/-- Every $0$-dimensional map $c : \{0,1\}^0 \to G$ is a simple cube. -/
@[simp]
theorem isSimpleCube_zero {G : Type*} [Group G] (c : Cube 0 → G) :
    IsSimpleCube 0 c := by
  refine ⟨c (cubeZero 0), Fin.elim0, ?_⟩
  funext v
  have hv : v = cubeZero 0 := Subsingleton.elim _ _
  subst hv
  simp

/-- Simple cubes are the images of the fundamental cube $\tau_k$ in $F_k$ under affine group
morphisms $f \in \mathrm{Aff}(F_k, G)$. -/
theorem isSimpleCube_iff_comp_fundamentalCube {G : Type*} [Group G] {k : ℕ}
    {c : Cube k → G} :
    IsSimpleCube k c ↔
      ∃ f : FreeGroup (Fin k) → G, IsAffineGroupHom f ∧ c = f ∘ fundamentalCube k := by
  constructor
  · rintro ⟨a₀, a, rfl⟩
    let m : FreeGroup (Fin k) →* G := FreeGroup.lift a
    refine ⟨fun w ↦ a₀ * m w, isAffineGroupHom_iff_left.mpr ⟨a₀, m, fun _ ↦ rfl⟩, ?_⟩
    funext v
    simp [simpleCubeEval_def, fundamentalCube_def, m]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨a₀, m, hfm⟩ := isAffineGroupHom_iff_left.mp hf
    refine ⟨a₀, fun i ↦ m (FreeGroup.of i), ?_⟩
    funext v
    simp [hfm, fundamentalCube_def, simpleCubeEval_def]

/-- Evaluation of a general $k$-dimensional cube determined by a family $a_{i,j} \in G$
($i \in \{0,\dots,k-1\}$, $j \in \{0,1\}$): $c(v) = \prod_{i=1}^k a_{i, v_i}$. -/
def generalCubeEval {k : ℕ} {G : Type*} [Group G]
    (a : Fin k → Fin 2 → G) (v : Cube k) : G :=
  orderedProd (fun i ↦ a i (v i))

theorem generalCubeEval_def {k : ℕ} {G : Type*} [Group G]
    (a : Fin k → Fin 2 → G) (v : Cube k) :
    generalCubeEval a v = orderedProd (fun i ↦ a i (v i)) := rfl

@[simp, grind =]
theorem generalCubeEval_zero {G : Type*} [Group G]
    (a : Fin 0 → Fin 2 → G) (v : Cube 0) :
    generalCubeEval a v = 1 := by
  simp [generalCubeEval_def]

/-- Splitting off the first coordinate of `generalCubeEval`. -/
theorem generalCubeEval_succ {k : ℕ} {G : Type*} [Group G]
    (a : Fin (k + 1) → Fin 2 → G) (v : Cube (k + 1)) :
    generalCubeEval a v =
      a 0 (v 0) * generalCubeEval (fun i : Fin k ↦ a i.succ) (fun i : Fin k ↦ v i.succ) :=
  orderedProd_succ (fun i ↦ a i (v i))

/-- Splitting off the last coordinate of `generalCubeEval`. -/
theorem generalCubeEval_castSucc {k : ℕ} {G : Type*} [Group G]
    (a : Fin (k + 1) → Fin 2 → G) (v : Cube (k + 1)) :
    generalCubeEval a v =
      generalCubeEval (fun i : Fin k ↦ a i.castSucc) (fun i : Fin k ↦ v i.castSucc) *
        a (Fin.last k) (v (Fin.last k)) :=
  orderedProd_castSucc (fun i ↦ a i (v i))

/-- A map $c : \{0,1\}^k \to G$ is a general cube if $c(v) = \prod_{i=1}^k a_{i, v_i}$ for some
system of elements $a_{i,j} \in G$. -/
def IsGeneralCube {G : Type*} [Group G] (k : ℕ) (c : Cube k → G) : Prop :=
  ∃ a : Fin k → Fin 2 → G, c = generalCubeEval a

theorem isGeneralCube_def {G : Type*} [Group G] (k : ℕ) (c : Cube k → G) :
    IsGeneralCube k c ↔ ∃ a : Fin k → Fin 2 → G, c = generalCubeEval a := Iff.rfl

@[simp]
theorem isGeneralCube_generalCubeEval {G : Type*} [Group G] {k : ℕ}
    (a : Fin k → Fin 2 → G) :
    IsGeneralCube k (generalCubeEval a) := ⟨a, rfl⟩

/-- Every general cube $v \mapsto \prod_{i=1}^n a_{i, v_i}$ can be represented as a simple cube
$v \mapsto c \prod_{i=1}^n h_i^{v_i}$ for suitable $c, h_1, \dots, h_n \in G$. -/
theorem exists_simpleCubeEval_eq_generalCubeEval {G : Type*} [Group G]
    (n : ℕ) (a : Fin n → Fin 2 → G) :
    ∃ (c : G) (h : Fin n → G), ∀ v : Cube n, generalCubeEval a v = simpleCubeEval c h v := by
  induction n with
  | zero =>
    refine ⟨1, Fin.elim0, fun v ↦ ?_⟩
    simp
  | succ n ih =>
    obtain ⟨c', h', ih'⟩ := ih (fun i : Fin n ↦ a i.castSucc)
    let b₀ : G := a (Fin.last n) 0
    let b₁ : G := a (Fin.last n) 1
    refine ⟨c' * b₀,
      Fin.snoc (fun i : Fin n ↦ groupConj (h' i) b₀) (b₀⁻¹ * b₁),
      fun v ↦ ?_⟩
    have hlast : a (Fin.last n) (v (Fin.last n)) = b₀ * (b₀⁻¹ * b₁) ^ (v (Fin.last n) : ℕ) := by
      rcases Fin.exists_fin_two.mp ⟨v (Fin.last n), rfl⟩ with hv | hv <;> rw [hv]
      · simp [b₀]
      · simp [b₀, b₁]
    rw [generalCubeEval_castSucc, ih' (fun i : Fin n ↦ v i.castSucc), hlast,
      simpleCubeEval_def, simpleCubeEval_def, orderedProd_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hcomm :
        orderedProd (fun i : Fin n ↦ (h' i) ^ (v i.castSucc : ℕ)) * b₀ =
          b₀ * orderedProd (fun i : Fin n ↦ (groupConj (h' i) b₀) ^ (v i.castSucc : ℕ)) := by
      rw [orderedProd_mul_eq_mul_orderedProd_groupConj]
      congr 1
      congr 1
      funext i
      exact groupConj_npow (h' i) b₀ (v i.castSucc : ℕ)
    calc
      (c' * orderedProd (fun i : Fin n ↦ (h' i) ^ (v i.castSucc : ℕ))) *
          (b₀ * (b₀⁻¹ * b₁) ^ (v (Fin.last n) : ℕ))
        = c' * (orderedProd (fun i : Fin n ↦ (h' i) ^ (v i.castSucc : ℕ)) * b₀) *
            (b₀⁻¹ * b₁) ^ (v (Fin.last n) : ℕ) := by group
      _ = (c' * b₀) *
            (orderedProd (fun i : Fin n ↦ (groupConj (h' i) b₀) ^ (v i.castSucc : ℕ)) *
              (b₀⁻¹ * b₁) ^ (v (Fin.last n) : ℕ)) := by
            rw [hcomm]
            group

/-- Every general cube of dimension $k$ is a simple cube. -/
theorem IsGeneralCube.isSimpleCube {G : Type*} [Group G] {k : ℕ} {c : Cube k → G}
    (hc : IsGeneralCube k c) : IsSimpleCube k c := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨a₀, h, heq⟩ := exists_simpleCubeEval_eq_generalCubeEval k a
  exact ⟨a₀, h, funext heq⟩

/-- For positive dimension $k \ge 1$, every simple cube can be written as a general cube by
absorbing the leading factor $a_0$ into the first coordinate. -/
theorem exists_generalCubeEval_eq_simpleCubeEval {G : Type*} [Group G] {k : ℕ} (hk : 0 < k)
    (a₀ : G) (a : Fin k → G) :
    ∃ b : Fin k → Fin 2 → G, ∀ v : Cube k, simpleCubeEval a₀ a v = generalCubeEval b v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨Fin.cons (fun j : Fin 2 ↦ a₀ * (a 0) ^ (j : ℕ))
      (fun (i : Fin m) (j : Fin 2) ↦ (a i.succ) ^ (j : ℕ)),
    fun v ↦ ?_⟩
  rw [generalCubeEval_succ, simpleCubeEval_def, orderedProd_succ]
  simp [generalCubeEval_def, mul_assoc]

/-- For positive dimension $k \ge 1$, every simple cube of dimension $k$ is a general cube. -/
theorem IsSimpleCube.isGeneralCube {G : Type*} [Group G] {k : ℕ} (hk : 0 < k) {c : Cube k → G}
    (hc : IsSimpleCube k c) : IsGeneralCube k c := by
  obtain ⟨a₀, a, rfl⟩ := hc
  obtain ⟨b, hb⟩ := exists_generalCubeEval_eq_simpleCubeEval hk a₀ a
  exact ⟨b, funext hb⟩

/-- For every group $G$ and positive dimension $k \ge 1$, simple cubes and general cubes coincide.
(When $k = 0$, the empty product in `generalCubeEval` evaluates identically to `1`, whereas
`simpleCubeEval` ranges over all constant maps into $G$.) -/
theorem isSimpleCube_iff_isGeneralCube {G : Type*} [Group G] {k : ℕ} (hk : 0 < k)
    (c : Cube k → G) :
    IsSimpleCube k c ↔ IsGeneralCube k c :=
  ⟨fun hc ↦ hc.isGeneralCube hk, fun hc ↦ hc.isSimpleCube⟩

/-- Set equality between simple cubes and general cubes of positive dimension $k \ge 1$. -/
theorem setOf_isSimpleCube_eq_setOf_isGeneralCube {G : Type*} [Group G] {k : ℕ} (hk : 0 < k) :
    {c : Cube k → G | IsSimpleCube k c} = {c : Cube k → G | IsGeneralCube k c} := by
  ext c
  exact isSimpleCube_iff_isGeneralCube hk c

end Papers.arxiv_2407_07815
