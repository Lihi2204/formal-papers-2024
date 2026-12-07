module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, "Connections between Bressan's
   Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization",
   arXiv:2403.02433, https://arxiv.org/abs/2403.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Parent-Tree Combinatorics and Catalan Enumeration

This module formalizes the combinatorial formulation of rooted parent trees and Catalan
enumeration from Section 5 of Bohan Zhou, *Connections between Bressan's Mixing Conjecture, the
Branched Optimal Transport and Combinatorial Optimization* (`arXiv:2403.02433v1`).

## Main declarations

* `Papers.arxiv_2403_02433.IsParentFunction`: rooted parent functions `P : Fin N → Fin N` with
  `i < P i` for `i.val + 1 < N` and `P i = i` at the root `i.val + 1 = N`.
* `Papers.arxiv_2403_02433.IsAdmissibleParent`: non-crossing parent functions satisfying
  `i < j → j < P i → P j ≤ P i`.
* `Papers.arxiv_2403_02433.admissibleParentSet`: the finite set of admissible parent functions
  on `Fin N`.
* `Papers.arxiv_2403_02433.generationDepth`: the recursive generation depth of a vertex in a
  parent tree.
* `Papers.arxiv_2403_02433.exampleN4Parent`: concrete non-admissible parent function on `Fin 4`.
* `Papers.arxiv_2403_02433.subParent`,
  `Papers.arxiv_2403_02433.consecutive_children_subparent`: restriction of an admissible parent
  function to the interval `{i + 1, ..., j}` between consecutive children `i` and `j` of a
  common parent.
* `Papers.arxiv_2403_02433.generationDepth_injective`: injectivity of the generation depth map on
  admissible parent functions.
* `Papers.arxiv_2403_02433.IsExtendedParent`, `Papers.arxiv_2403_02433.extendedParentEquiv`,
  `Papers.arxiv_2403_02433.extendedParentSet_card_eq`: bijection and cardinality invariance when
  replacing the root image `N` by an arbitrary `K ≥ N`.
* `Papers.arxiv_2403_02433.admissibleParentSet_card_succ`,
  `Papers.arxiv_2403_02433.admissibleParentSet_card_eq_catalan`,
  `Papers.arxiv_2403_02433.admissibleParentSet_card_eq_choose`: Catalan recurrence and closed
  forms for the number of admissible parent functions.

## Source correspondence

* Parent function and generation depth (`Combinatorics.tex`, Eq. (5.1)):
  `IsParentFunction`, `generationDepth`.
* Four-vertex non-admissible parent tree (`Combinatorics.tex`, Example 5.1):
  `exampleN4Parent`, `exampleN4_isParentFunction`, `exampleN4_not_admissible`.
* Non-crossing admissibility condition (`Combinatorics.tex`, Eq. (5.3)):
  `IsAdmissibleParent`, `admissibleParentSet`.
* Consecutive-children subtree (`Combinatorics.tex`, Lemma 5.2):
  `subParent`, `consecutive_children_subparent`.
* Uniqueness from generation depth (`Combinatorics.tex`, Lemma 5.3):
  `generationDepth_injective`.
* Root-value invariance (`Combinatorics.tex`, Lemma 5.4):
  `IsExtendedParent`, `extendedParentEquiv`, `extendedParentSet_card_eq`.
* Catalan enumeration (`Combinatorics.tex`, Theorem 5.1, Eq. (5.6)):
  `admissibleParentSet_card_succ`, `admissibleParentSet_card_eq_catalan`,
  `admissibleParentSet_card_eq_choose`.
-/

public section

namespace Papers.arxiv_2403_02433

/-! ### Parent Functions and Non-Crossing Admissibility -/

/-- A function `P : Fin N → Fin N` is a parent function on `{0, ..., N - 1}` when every non-root
vertex `i` (`i.val + 1 < N`) points strictly upward (`i < P i`), and the root vertex
(`i.val + 1 = N`) is a fixed point (`P i = i`). -/
def IsParentFunction {N : ℕ} (P : Fin N → Fin N) : Prop :=
  (∀ i : Fin N, i.val + 1 < N → i < P i) ∧
    (∀ i : Fin N, i.val + 1 = N → P i = i)

@[simp]
theorem isParentFunction_iff {N : ℕ} (P : Fin N → Fin N) :
    IsParentFunction P ↔
      (∀ i : Fin N, i.val + 1 < N → i < P i) ∧
        (∀ i : Fin N, i.val + 1 = N → P i = i) :=
  Iff.rfl

theorem IsParentFunction.lt_of_lt {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    {i : Fin N} (hi : i.val + 1 < N) : i < P i :=
  hP.1 i hi

theorem IsParentFunction.root_eq {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    {i : Fin N} (hi : i.val + 1 = N) : P i = i :=
  hP.2 i hi

theorem IsParentFunction.le {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (i : Fin N) : i ≤ P i := by
  by_cases hi : i.val + 1 < N
  · exact (hP.lt_of_lt hi).le
  · exact (hP.root_eq (by omega)).ge

theorem IsParentFunction.eq_self_iff {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (i : Fin N) : P i = i ↔ i.val + 1 = N := by
  refine ⟨fun hpi ↦ ?_, hP.root_eq⟩
  by_contra hne
  have hlt : i < P i := hP.lt_of_lt (by omega)
  rw [hpi] at hlt
  exact lt_irrefl i hlt

instance {N : ℕ} : DecidablePred (@IsParentFunction N) := fun P ↦
  inferInstanceAs (Decidable
    ((∀ i : Fin N, i.val + 1 < N → i < P i) ∧ (∀ i : Fin N, i.val + 1 = N → P i = i)))

/-- A parent function `P : Fin N → Fin N` is admissible (non-crossing) if it satisfies
`IsParentFunction P` and the nesting condition `i < j → j < P i → P j ≤ P i` for all
`i, j : Fin N`. -/
def IsAdmissibleParent {N : ℕ} (P : Fin N → Fin N) : Prop :=
  IsParentFunction P ∧ ∀ i j : Fin N, i < j → j < P i → P j ≤ P i

@[simp]
theorem isAdmissibleParent_iff {N : ℕ} (P : Fin N → Fin N) :
    IsAdmissibleParent P ↔
      IsParentFunction P ∧ ∀ i j : Fin N, i < j → j < P i → P j ≤ P i :=
  Iff.rfl

theorem IsAdmissibleParent.toIsParentFunction {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) : IsParentFunction P :=
  hP.1

theorem IsAdmissibleParent.le_of_lt_of_lt {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) {i j : Fin N} (hij : i < j) (hj : j < P i) : P j ≤ P i :=
  hP.2 i j hij hj

instance {N : ℕ} : DecidablePred (@IsAdmissibleParent N) := fun P ↦
  inferInstanceAs (Decidable
    (IsParentFunction P ∧ ∀ i j : Fin N, i < j → j < P i → P j ≤ P i))

/-- The finite set of all admissible (non-crossing) parent functions on `Fin N`. -/
def admissibleParentSet (N : ℕ) : Finset (Fin N → Fin N) :=
  Finset.univ.filter IsAdmissibleParent

@[simp]
theorem mem_admissibleParentSet {N : ℕ} {P : Fin N → Fin N} :
    P ∈ admissibleParentSet N ↔ IsAdmissibleParent P := by
  simp [admissibleParentSet]

/-! ### Generation Depth and the Four-Vertex Counterexample -/

/-- The generation depth of a vertex `i : Fin N` under a parent function `P`, equal to `0` at the
root (`i.val + 1 = N`) and `generationDepth P hP (P i) + 1` for non-root vertices. -/
def generationDepth {N : ℕ} (P : Fin N → Fin N) (hP : IsParentFunction P) (i : Fin N) : ℕ :=
  if hi : i.val + 1 < N then generationDepth P hP (P i) + 1 else 0
termination_by N - 1 - i.val
decreasing_by
  have hlt : i < P i := hP.lt_of_lt hi
  have := (P i).isLt
  omega

theorem generationDepth_succ {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    {i : Fin N} (hi : i.val + 1 < N) :
    generationDepth P hP i = generationDepth P hP (P i) + 1 := by
  rw [generationDepth]
  exact dite_eq_left hi

@[simp]
theorem generationDepth_root {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    {i : Fin N} (hi : i.val + 1 = N) :
    generationDepth P hP i = 0 := by
  rw [generationDepth]
  exact dite_eq_right (by omega)

@[simp]
theorem generationDepth_eq_zero_iff {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (i : Fin N) :
    generationDepth P hP i = 0 ↔ i.val + 1 = N := by
  by_cases hi : i.val + 1 < N
  · rw [generationDepth_succ hP hi]; omega
  · have hroot : i.val + 1 = N := by omega
    simp [hroot]

/-- Concrete parent function on four vertices (`0 ↦ 2`, `1 ↦ 3`, `2 ↦ 3`, `3 ↦ 3` in zero-based
indexing) whose edges `(0, 2)` and `(1, 3)` cross. -/
def exampleN4Parent : Fin 4 → Fin 4 := ![2, 3, 3, 3]

/-- The four-vertex map `exampleN4Parent` is a valid parent function. -/
theorem exampleN4_isParentFunction : IsParentFunction exampleN4Parent := by decide

/-- The four-vertex map `exampleN4Parent` violates the non-crossing admissibility condition at
`i = 0`, `j = 1`. -/
theorem exampleN4_not_admissible : ¬ IsAdmissibleParent exampleN4Parent := by decide

/-! ### Interval Restrictions, Consecutive Children, and Depth Injectivity -/

private def restrictParent {N : ℕ} (P : Fin N → Fin N) (offset M : ℕ) (hM : offset + M ≤ N) :
    Fin M → Fin M :=
  fun x ↦
    if hx : x.val + 1 < M then
      if hle : (P ⟨offset + x.val, by omega⟩).val ≤ offset + (M - 1) then
        ⟨(P ⟨offset + x.val, by omega⟩).val - offset, by omega⟩
      else
        x
    else
      x

private theorem restrictParent_root {N : ℕ} (P : Fin N → Fin N) (offset M : ℕ)
    (hM : offset + M ≤ N) {x : Fin M} (hx : x.val + 1 = M) :
    restrictParent P offset M hM x = x := by
  have hnx : ¬ x.val + 1 < M := by omega
  simp only [restrictParent, hnx, ↓reduceDIte]

private theorem restrictParent_val_of_lt {N : ℕ} {P : Fin N → Fin N} (offset M : ℕ)
    (hM : offset + M ≤ N)
    (hbound : ∀ x : Fin M, x.val + 1 < M → (P ⟨offset + x.val, by omega⟩).val ≤ offset + (M - 1))
    {x : Fin M} (hx : x.val + 1 < M) :
    (restrictParent P offset M hM x).val = (P ⟨offset + x.val, by omega⟩).val - offset := by
  have hb := hbound x hx
  simp only [restrictParent, hx, hb, ↓reduceDIte]

private theorem restrictParent_isAdmissible {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) (offset M : ℕ) (hM : offset + M ≤ N)
    (hbound : ∀ x : Fin M, x.val + 1 < M → (P ⟨offset + x.val, by omega⟩).val ≤ offset + (M - 1)) :
    IsAdmissibleParent (restrictParent P offset M hM) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Fin.lt_def, restrictParent_val_of_lt offset M hM hbound hx]
    have hltN : (offset + x.val) + 1 < N := by omega
    have hltP := hP.toIsParentFunction.lt_of_lt (i := ⟨offset + x.val, by omega⟩) hltN
    simp only [Fin.lt_def] at hltP
    omega
  · intro x hx
    exact restrictParent_root P offset M hM hx
  · intro x y hxy hy
    have hx : x.val + 1 < M := by
      by_contra hnx
      rw [restrictParent_root P offset M hM (by omega)] at hy
      exact lt_irrefl x (lt_trans hxy hy)
    have hy_lt : y.val + 1 < M := by
      have hy_val : y.val < (restrictParent P offset M hM x).val := hy
      have hsub_lt : (restrictParent P offset M hM x).val < M :=
        (restrictParent P offset M hM x).isLt
      omega
    rw [Fin.le_def, restrictParent_val_of_lt offset M hM hbound hx,
      restrictParent_val_of_lt offset M hM hbound hy_lt]
    have hy_val : y.val < (restrictParent P offset M hM x).val := hy
    rw [restrictParent_val_of_lt offset M hM hbound hx] at hy_val
    have hle : (P ⟨offset + y.val, by omega⟩).val ≤ (P ⟨offset + x.val, by omega⟩).val :=
      hP.le_of_lt_of_lt (by simp only [Fin.lt_def]; have : x.val < y.val := hxy; omega)
        (by simp only [Fin.lt_def]; omega)
    omega

/-- The induced parent map on the interval `{i + 1, ..., j}` (parameterized by
`Fin (j.val - i.val)` with root at `j`) obtained by restricting `P` without clamping:
non-root indices `x` with `P (i + 1 + x) ≤ j` map to `P (i + 1 + x) - (i + 1)`, while the root
`j` (and any out-of-interval non-root index outside the consecutive-children hypotheses) maps to
itself. -/
def subParent {N : ℕ} (P : Fin N → Fin N) (i j : Fin N) :
    Fin (j.val - i.val) → Fin (j.val - i.val) :=
  fun x ↦
    if hx : x.val + 1 < j.val - i.val then
      if hle : (P ⟨i.val + 1 + x.val, by omega⟩).val ≤ j.val then
        ⟨(P ⟨i.val + 1 + x.val, by omega⟩).val - (i.val + 1), by omega⟩
      else
        x
    else
      x

theorem subParent_apply {N : ℕ} (P : Fin N → Fin N) (i j : Fin N)
    (x : Fin (j.val - i.val)) :
    subParent P i j x =
      if _hx : x.val + 1 < j.val - i.val then
        if _hle : (P ⟨i.val + 1 + x.val, by omega⟩).val ≤ j.val then
          ⟨(P ⟨i.val + 1 + x.val, by omega⟩).val - (i.val + 1), by omega⟩
        else
          x
      else
        x := by
  simp only [subParent]

private theorem subParent_parent_le_right {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) {i j : Fin N} (hp : P i = P j)
    (hconsec : ∀ k : Fin N, i < k → k < j → P k ≠ P i)
    {k : Fin N} (hik : i < k) (hkj : k < j) : P k ≤ j := by
  have hj_le_Pi : j ≤ P i := hp ▸ hP.toIsParentFunction.le j
  have hPk_le_Pi : P k ≤ P i := hP.le_of_lt_of_lt hik (lt_of_lt_of_le hkj hj_le_Pi)
  by_contra hnot
  have hPk_lt_Pj : P k < P j := hp ▸ lt_of_le_of_ne hPk_le_Pi (hconsec k hik hkj)
  exact not_lt_of_ge (hP.le_of_lt_of_lt hkj (lt_of_not_ge hnot)) hPk_lt_Pj

/-- If `i < j` are consecutive children of the same parent (`P i = P j` and `P k ≠ P i` for all
`i < k < j`) in an admissible parent tree `P`, then `{i + 1, ..., j}` is closed under `P`,
`subParent P i j` agrees with `P` (unclamped) on `{i + 1, ..., j - 1}` and fixes `j`, and
`subParent P i j` is an admissible parent function (Lemma 5.2). -/
theorem consecutive_children_subparent {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) {i j : Fin N} (hij : i < j) (hp : P i = P j)
    (hconsec : ∀ k : Fin N, i < k → k < j → P k ≠ P i) :
    IsAdmissibleParent (subParent P i j) ∧
      (∀ k : Fin N, i < k → k < j → i < P k ∧ P k ≤ j) ∧
      (∀ x : Fin (j.val - i.val), x.val + 1 < j.val - i.val →
        (subParent P i j x).val + (i.val + 1) = (P ⟨i.val + 1 + x.val, by omega⟩).val) ∧
      (∀ x : Fin (j.val - i.val), x.val + 1 = j.val - i.val →
        subParent P i j x = x) := by
  have hij_val : i.val < j.val := hij
  have hsub_eq : subParent P i j = restrictParent P (i.val + 1) (j.val - i.val) (by omega) := by
    ext x
    simp only [subParent, restrictParent]
    split_ifs with hx h1 h2 <;> first | rfl | omega
  have hbound : ∀ x : Fin (j.val - i.val), x.val + 1 < j.val - i.val →
      (P ⟨i.val + 1 + x.val, by omega⟩).val ≤ i.val + 1 + (j.val - i.val - 1) := by
    intro x hx
    have hik : i < ⟨i.val + 1 + x.val, by omega⟩ := by simp only [Fin.lt_def]; omega
    have hkj : (⟨i.val + 1 + x.val, by omega⟩ : Fin N) < j := by simp only [Fin.lt_def]; omega
    have hle : (P ⟨i.val + 1 + x.val, by omega⟩).val ≤ j.val :=
      subParent_parent_le_right hP hp hconsec hik hkj
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsub_eq]
    exact restrictParent_isAdmissible hP (i.val + 1) (j.val - i.val) (by omega) hbound
  · intro k hik hkj
    exact ⟨hik.trans_le (hP.toIsParentFunction.le k),
      subParent_parent_le_right hP hp hconsec hik hkj⟩
  · intro x hx
    have hb : (P ⟨i.val + 1 + x.val, by omega⟩).val ≤ j.val := by
      have := hbound x hx; omega
    have hge : i.val + 1 + x.val ≤ (P ⟨i.val + 1 + x.val, by omega⟩).val :=
      hP.toIsParentFunction.le ⟨i.val + 1 + x.val, by omega⟩
    simp only [subParent, hx, hb, ↓reduceDIte]
    omega
  · intro x hx
    have hnx : ¬ x.val + 1 < j.val - i.val := by omega
    simp only [subParent, hnx, ↓reduceDIte]

private theorem generationDepth_parent_lt_of_between {N : ℕ} {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) {i : Fin N} :
    ∀ (d : ℕ) (k : Fin N),
      generationDepth P hP.toIsParentFunction k = d →
      i < k → k < P i → generationDepth P hP.toIsParentFunction (P i) < d
  | 0, k, hd, _, hk => by
    rw [generationDepth_eq_zero_iff] at hd
    have hle : P i ≤ k := by rw [Fin.le_def]; have := (P i).isLt; omega
    exact absurd hk (not_lt_of_ge hle)
  | d + 1, k, hd, hik, hk => by
    have hk_ne : k.val + 1 ≠ N := fun hroot ↦ by
      rw [generationDepth_root hP.toIsParentFunction hroot] at hd; omega
    have hk_ltN : k.val + 1 < N := by omega
    rw [generationDepth_succ hP.toIsParentFunction hk_ltN] at hd
    have hPk_d : generationDepth P hP.toIsParentFunction (P k) = d := by omega
    rcases eq_or_lt_of_le (hP.le_of_lt_of_lt hik hk) with hPk_eq | hPk_lt
    · rw [← hPk_eq, hPk_d]; omega
    · have hrec := generationDepth_parent_lt_of_between hP d (P k) hPk_d
        (lt_trans hik (hP.toIsParentFunction.lt_of_lt hk_ltN)) hPk_lt
      omega

/-- Two admissible parent functions on `Fin N` with identical generation depth functions must be
equal. -/
theorem generationDepth_injective {N : ℕ} {P₁ P₂ : Fin N → Fin N}
    (h₁ : IsAdmissibleParent P₁) (h₂ : IsAdmissibleParent P₂)
    (hdepth : generationDepth P₁ h₁.toIsParentFunction = generationDepth P₂ h₂.toIsParentFunction) :
    P₁ = P₂ := by
  funext i
  by_cases hi : i.val + 1 < N
  · by_contra hne
    have hd1 := generationDepth_succ h₁.toIsParentFunction hi
    have hd2 := generationDepth_succ h₂.toIsParentFunction hi
    have heq_i := congrFun hdepth i
    rcases lt_trichotomy (P₁ i) (P₂ i) with hlt | heq | hgt
    · have h2 := generationDepth_parent_lt_of_between h₂
        (generationDepth P₂ h₂.toIsParentFunction (P₁ i)) (P₁ i) rfl
        (h₁.toIsParentFunction.lt_of_lt hi) hlt
      have heq_P1 := congrFun hdepth (P₁ i)
      omega
    · exact hne heq
    · have h1 := generationDepth_parent_lt_of_between h₁
        (generationDepth P₁ h₁.toIsParentFunction (P₂ i)) (P₂ i) rfl
        (h₂.toIsParentFunction.lt_of_lt hi) hgt
      have heq_P2 := congrFun hdepth (P₂ i)
      omega
  · have hroot : i.val + 1 = N := by omega
    rw [h₁.toIsParentFunction.root_eq hroot, h₂.toIsParentFunction.root_eq hroot]

/-! ### Root-Value Invariance (`IsExtendedParent`) -/

/-- Extended non-crossing parent functions `Q : Fin N → Fin (K + 1)` (with `N ≤ K`) satisfying
`i < Q i` for all `i`, `(Q i).val < N` for `i.val + 1 < N`, `(Q i).val = K` at `i.val + 1 = N`,
and `i < j → j.val < (Q i).val → Q j ≤ Q i`. -/
def IsExtendedParent {N K : ℕ} (_hNK : N ≤ K) (Q : Fin N → Fin (K + 1)) : Prop :=
  (∀ i : Fin N, i.val < (Q i).val) ∧
    (∀ i : Fin N, i.val + 1 < N → (Q i).val < N) ∧
    (∀ i : Fin N, i.val + 1 = N → (Q i).val = K) ∧
    (∀ i j : Fin N, i < j → j.val < (Q i).val → Q j ≤ Q i)

@[simp]
theorem isExtendedParent_iff {N K : ℕ} (hNK : N ≤ K) (Q : Fin N → Fin (K + 1)) :
    IsExtendedParent hNK Q ↔
      (∀ i : Fin N, i.val < (Q i).val) ∧
        (∀ i : Fin N, i.val + 1 < N → (Q i).val < N) ∧
        (∀ i : Fin N, i.val + 1 = N → (Q i).val = K) ∧
        (∀ i j : Fin N, i < j → j.val < (Q i).val → Q j ≤ Q i) :=
  Iff.rfl

instance {N K : ℕ} (hNK : N ≤ K) : DecidablePred (IsExtendedParent hNK) := fun Q ↦
  inferInstanceAs (Decidable
    ((∀ i : Fin N, i.val < (Q i).val) ∧
      (∀ i : Fin N, i.val + 1 < N → (Q i).val < N) ∧
      (∀ i : Fin N, i.val + 1 = N → (Q i).val = K) ∧
      (∀ i j : Fin N, i < j → j.val < (Q i).val → Q j ≤ Q i)))

private def toExtendedFn {N K : ℕ} (hNK : N ≤ K) (P : Fin N → Fin N) : Fin N → Fin (K + 1) :=
  fun i ↦
    if _hi : i.val + 1 < N then
      ⟨(P i).val, Nat.lt_of_lt_of_le (P i).isLt (Nat.le_succ_of_le hNK)⟩
    else
      ⟨K, Nat.lt_succ_self K⟩

private def ofExtendedFn {N K : ℕ} (Q : Fin N → Fin (K + 1)) : Fin N → Fin N :=
  fun i ↦ if hi : (Q i).val < N then ⟨(Q i).val, hi⟩ else i

private theorem toExtendedFn_isExtended {N K : ℕ} (hNK : N ≤ K) {P : Fin N → Fin N}
    (hP : IsAdmissibleParent P) : IsExtendedParent hNK (toExtendedFn hNK P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val + 1 < N
    · simp only [toExtendedFn, hi, ↓reduceDIte]; exact hP.toIsParentFunction.lt_of_lt hi
    · simp only [toExtendedFn, hi, ↓reduceDIte]; omega
  · intro i hi
    simp only [toExtendedFn, hi, ↓reduceDIte]; exact (P i).isLt
  · intro i hi
    have hni : ¬ i.val + 1 < N := by omega
    simp only [toExtendedFn, hni, ↓reduceDIte]
  · intro i j hij hj
    have hi : i.val + 1 < N := by omega
    simp only [toExtendedFn, hi, ↓reduceDIte] at hj
    have hjN : j.val + 1 < N := by have := (P i).isLt; omega
    simp only [toExtendedFn, hi, hjN, ↓reduceDIte, Fin.le_def]
    exact hP.le_of_lt_of_lt hij hj

private theorem ofExtendedFn_isAdmissible {N K : ℕ} {hNK : N ≤ K}
    {Q : Fin N → Fin (K + 1)} (hQ : IsExtendedParent hNK Q) :
    IsAdmissibleParent (ofExtendedFn Q) := by
  rcases hQ with ⟨ha, hb, hc, hd⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hQi : (Q i).val < N := hb i hi
    simp only [ofExtendedFn, hQi, ↓reduceDIte, Fin.lt_def]; exact ha i
  · intro i hi
    have hQi : (Q i).val = K := hc i hi
    have hnQi : ¬ (Q i).val < N := by omega
    simp only [ofExtendedFn, hnQi, ↓reduceDIte]
  · intro i j hij hj
    have hi : i.val + 1 < N := by omega
    have hQi : (Q i).val < N := hb i hi
    simp only [ofExtendedFn, hQi, ↓reduceDIte, Fin.lt_def] at hj
    have hQj : (Q j).val < N := hb j (by omega)
    simp only [ofExtendedFn, hQi, hQj, ↓reduceDIte, Fin.le_def]
    exact hd i j hij hj

/-- Explicit bijection between `{Q : Fin N → Fin (K + 1) // IsExtendedParent hNK Q}` and
`{P : Fin N → Fin N // IsAdmissibleParent P}` for any `N ≤ K`. -/
def extendedParentEquiv {N K : ℕ} (hNK : N ≤ K) :
    {Q : Fin N → Fin (K + 1) // IsExtendedParent hNK Q} ≃
      {P : Fin N → Fin N // IsAdmissibleParent P} where
  toFun Q := ⟨ofExtendedFn Q.1, ofExtendedFn_isAdmissible Q.2⟩
  invFun P := ⟨toExtendedFn hNK P.1, toExtendedFn_isExtended hNK P.2⟩
  left_inv Q := by
    ext i
    rcases Q.2 with ⟨_, hb, hc, _⟩
    by_cases hi : i.val + 1 < N
    · have hQi : (Q.1 i).val < N := hb i hi
      simp [toExtendedFn, ofExtendedFn, hi, hQi]
    · have hQi : (Q.1 i).val = K := hc i (by omega)
      simp [toExtendedFn, hi, hQi]
  right_inv P := by
    ext i
    by_cases hi : i.val + 1 < N
    · have hPi : (P.1 i).val < N := (P.1 i).isLt
      simp [toExtendedFn, ofExtendedFn, hi, hPi]
    · have hPi : P.1 i = i := P.2.toIsParentFunction.root_eq (by omega)
      have hnKN : ¬ K < N := by omega
      simp [toExtendedFn, ofExtendedFn, hi, hnKN, hPi]

@[simp]
theorem extendedParentEquiv_apply {N K : ℕ} (hNK : N ≤ K)
    (Q : {Q : Fin N → Fin (K + 1) // IsExtendedParent hNK Q}) (i : Fin N) :
    (extendedParentEquiv hNK Q).1 i =
      if hi : (Q.1 i).val < N then ⟨(Q.1 i).val, hi⟩ else i := by
  simp [extendedParentEquiv, ofExtendedFn]

@[simp]
theorem extendedParentEquiv_symm_apply {N K : ℕ} (hNK : N ≤ K)
    (P : {P : Fin N → Fin N // IsAdmissibleParent P}) (i : Fin N) :
    ((extendedParentEquiv hNK).symm P).1 i =
      if _hi : i.val + 1 < N then
        ⟨(P.1 i).val, Nat.lt_of_lt_of_le (P.1 i).isLt (Nat.le_succ_of_le hNK)⟩
      else
        ⟨K, Nat.lt_succ_self K⟩ := by
  simp [extendedParentEquiv, toExtendedFn]

/-- For every `N ≤ K`, the number of extended admissible parent functions `Fin N → Fin (K + 1)`
equals `(admissibleParentSet N).card`. -/
theorem extendedParentSet_card_eq {N K : ℕ} (hNK : N ≤ K) :
    (Finset.univ.filter (IsExtendedParent hNK)).card = (admissibleParentSet N).card := by
  have h1 : (Finset.univ.filter (IsExtendedParent hNK)).card =
      Fintype.card {Q : Fin N → Fin (K + 1) // IsExtendedParent hNK Q} := by
    rw [← Fintype.card_subtype]
  have h2 : (admissibleParentSet N).card =
      Fintype.card {P : Fin N → Fin N // IsAdmissibleParent P} := by
    rw [admissibleParentSet, ← Fintype.card_subtype]
  rw [h1, h2]
  exact Fintype.card_congr (extendedParentEquiv hNK)

/-! ### Catalan Recurrence and Closed-Form Enumeration -/

private def splitIndex {n : ℕ} (P : Fin (n + 2) → Fin (n + 2)) : Fin (n + 1) :=
  ⟨min ((P 0).val - 1) n, by omega⟩

private theorem splitIndex_val {n : ℕ} (P : Fin (n + 2) → Fin (n + 2)) :
    (splitIndex P).val = (P 0).val - 1 := by
  have hlt : (P 0).val < n + 2 := (P 0).isLt
  simp only [splitIndex]; omega

private theorem splitIndex_val_add_one {n : ℕ} {P : Fin (n + 2) → Fin (n + 2)}
    (hP : IsAdmissibleParent P) : (splitIndex P).val + 1 = (P 0).val := by
  have h0 : (0 : Fin (n + 2)).val + 1 < n + 2 := by simp only [Fin.val_zero]; omega
  have hgt : 0 < (P 0).val := hP.toIsParentFunction.lt_of_lt h0
  have hval := splitIndex_val P
  omega

private theorem leftBlock_bound {n : ℕ} {m : ℕ} (hm : m ≤ n)
    {P : Fin (n + 2) → Fin (n + 2)} (hP : IsAdmissibleParent P)
    (hP0 : (P 0).val = m + 1) (a : Fin (m + 1)) (ha : a.val + 1 < m + 1) :
    (P ⟨1 + a.val, by omega⟩).val ≤ 1 + (m + 1 - 1) := by
  have h0_lt : (0 : Fin (n + 2)) < ⟨1 + a.val, by omega⟩ := by
    simp only [Fin.lt_def, Fin.val_zero]; omega
  have ha_lt_P0 : (⟨1 + a.val, by omega⟩ : Fin (n + 2)) < P 0 := by
    simp only [Fin.lt_def, hP0]; omega
  have hle : (P ⟨1 + a.val, by omega⟩).val ≤ (P 0).val := hP.le_of_lt_of_lt h0_lt ha_lt_P0
  omega

private theorem rightBlock_bound {n : ℕ} {m : ℕ} (hm : m ≤ n)
    (P : Fin (n + 2) → Fin (n + 2)) (b : Fin (n + 1 - m))
    (_hb : b.val + 1 < n + 1 - m) :
    (P ⟨m + 1 + b.val, by omega⟩).val ≤ m + 1 + (n + 1 - m - 1) := by
  have hlt : (P ⟨m + 1 + b.val, by omega⟩).val < n + 2 := (P ⟨m + 1 + b.val, by omega⟩).isLt
  omega

private def glueParent {n : ℕ} (j : Fin (n + 1))
    (P_L : Fin (j.val + 1) → Fin (j.val + 1))
    (P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val)) :
    Fin (n + 2) → Fin (n + 2) :=
  fun x ↦
    if hx0 : x.val = 0 then ⟨j.val + 1, by omega⟩
    else if hxj : x.val ≤ j.val then ⟨(P_L ⟨x.val - 1, by omega⟩).val + 1, by omega⟩
    else ⟨(P_R ⟨x.val - (j.val + 1), by omega⟩).val + (j.val + 1), by omega⟩

private theorem glueParent_zero {n : ℕ} (j : Fin (n + 1))
    (P_L : Fin (j.val + 1) → Fin (j.val + 1))
    (P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val))
    {x : Fin (n + 2)} (hx0 : x.val = 0) :
    (glueParent j P_L P_R x).val = j.val + 1 := by
  simp only [glueParent, hx0, ↓reduceDIte]

private theorem glueParent_left {n : ℕ} (j : Fin (n + 1))
    (P_L : Fin (j.val + 1) → Fin (j.val + 1))
    (P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val))
    {x : Fin (n + 2)} (hx0 : x.val ≠ 0) (hxj : x.val ≤ j.val) :
    (glueParent j P_L P_R x).val = (P_L ⟨x.val - 1, by omega⟩).val + 1 := by
  simp only [glueParent, hx0, hxj, ↓reduceDIte]

private theorem glueParent_right {n : ℕ} (j : Fin (n + 1))
    (P_L : Fin (j.val + 1) → Fin (j.val + 1))
    (P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val))
    {x : Fin (n + 2)} (hxj : ¬ x.val ≤ j.val) :
    (glueParent j P_L P_R x).val = (P_R ⟨x.val - (j.val + 1), by omega⟩).val + (j.val + 1) := by
  have hx0 : x.val ≠ 0 := by omega
  simp only [glueParent, hx0, hxj, ↓reduceDIte]

private theorem glueParent_isAdmissible {n : ℕ} (j : Fin (n + 1))
    {P_L : Fin (j.val + 1) → Fin (j.val + 1)} (hL : IsAdmissibleParent P_L)
    {P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val)} (hR : IsAdmissibleParent P_R) :
    IsAdmissibleParent (glueParent j P_L P_R) := by
  have hj : j.val < n + 1 := j.isLt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases hx0 : x.val = 0
    · rw [Fin.lt_def, glueParent_zero j P_L P_R hx0]; omega
    · by_cases hxj : x.val ≤ j.val
      · rw [Fin.lt_def, glueParent_left j P_L P_R hx0 hxj]
        have hlt1 : (x.val - 1) + 1 < j.val + 1 := by omega
        have hltL := hL.toIsParentFunction.lt_of_lt (i := ⟨x.val - 1, by omega⟩) hlt1
        simp only [Fin.lt_def] at hltL; omega
      · rw [Fin.lt_def, glueParent_right j P_L P_R hxj]
        have hlt1 : (x.val - (j.val + 1)) + 1 < n + 1 - j.val := by omega
        have hltR := hR.toIsParentFunction.lt_of_lt
          (i := ⟨x.val - (j.val + 1), by omega⟩) hlt1
        simp only [Fin.lt_def] at hltR; omega
  · intro x hx
    have hxj : ¬ x.val ≤ j.val := by omega
    rw [Fin.ext_iff, glueParent_right j P_L P_R hxj]
    have hroot1 : (x.val - (j.val + 1)) + 1 = n + 1 - j.val := by omega
    rw [hR.toIsParentFunction.root_eq (i := ⟨x.val - (j.val + 1), by omega⟩) hroot1]
    simp only; omega
  · intro x y hxy hy
    have hxy_val : x.val < y.val := hxy
    have hy0 : y.val ≠ 0 := by omega
    by_cases hx0 : x.val = 0
    · have hy_val : y.val < (glueParent j P_L P_R x).val := hy
      rw [glueParent_zero j P_L P_R hx0] at hy_val
      have hyj : y.val ≤ j.val := by omega
      rw [Fin.le_def, glueParent_zero j P_L P_R hx0, glueParent_left j P_L P_R hy0 hyj]
      have hbound : (P_L ⟨y.val - 1, by omega⟩).val < j.val + 1 :=
        (P_L ⟨y.val - 1, by omega⟩).isLt
      omega
    · by_cases hxj : x.val ≤ j.val
      · have hy_val : y.val < (glueParent j P_L P_R x).val := hy
        rw [glueParent_left j P_L P_R hx0 hxj] at hy_val
        have hbound : (P_L ⟨x.val - 1, by omega⟩).val < j.val + 1 :=
          (P_L ⟨x.val - 1, by omega⟩).isLt
        have hyj : y.val ≤ j.val := by omega
        rw [Fin.le_def, glueParent_left j P_L P_R hx0 hxj, glueParent_left j P_L P_R hy0 hyj]
        have hleL : (P_L ⟨y.val - 1, by omega⟩).val ≤ (P_L ⟨x.val - 1, by omega⟩).val :=
          hL.le_of_lt_of_lt (by simp only [Fin.lt_def]; omega)
            (by simp only [Fin.lt_def]; omega)
        omega
      · have hyj : ¬ y.val ≤ j.val := by omega
        have hy_val : y.val < (glueParent j P_L P_R x).val := hy
        rw [glueParent_right j P_L P_R hxj] at hy_val
        rw [Fin.le_def, glueParent_right j P_L P_R hxj, glueParent_right j P_L P_R hyj]
        have hleR : (P_R ⟨y.val - (j.val + 1), by omega⟩).val ≤
            (P_R ⟨x.val - (j.val + 1), by omega⟩).val :=
          hR.le_of_lt_of_lt (by simp only [Fin.lt_def]; omega)
            (by simp only [Fin.lt_def]; omega)
        omega

private def toDecomposeSigma {n : ℕ} (P : Fin (n + 2) → Fin (n + 2))
    (hP : IsAdmissibleParent P) (j : Fin (n + 1)) (hj : (P 0).val = j.val + 1) :
    Σ k : Fin (n + 1),
      {P_L : Fin (k.val + 1) → Fin (k.val + 1) // IsAdmissibleParent P_L} ×
      {P_R : Fin (n + 1 - k.val) → Fin (n + 1 - k.val) // IsAdmissibleParent P_R} :=
  ⟨j,
    ⟨restrictParent P 1 (j.val + 1) (by omega),
      restrictParent_isAdmissible hP 1 (j.val + 1) (by omega)
        (leftBlock_bound (Nat.le_of_lt_succ j.isLt) hP hj)⟩,
    ⟨restrictParent P (j.val + 1) (n + 1 - j.val) (by omega),
      restrictParent_isAdmissible hP (j.val + 1) (n + 1 - j.val) (by omega)
        (rightBlock_bound (Nat.le_of_lt_succ j.isLt) P)⟩⟩

private theorem toDecomposeSigma_congr_index {n : ℕ} (P : Fin (n + 2) → Fin (n + 2))
    (hP : IsAdmissibleParent P) {j₁ j₂ : Fin (n + 1)} (heq : j₁ = j₂)
    (hj₁ : (P 0).val = j₁.val + 1) (hj₂ : (P 0).val = j₂.val + 1) :
    toDecomposeSigma P hP j₁ hj₁ = toDecomposeSigma P hP j₂ hj₂ := by
  subst heq; rfl

private def decomposeParentEquiv (n : ℕ) :
    {P : Fin (n + 2) → Fin (n + 2) // IsAdmissibleParent P} ≃
      Σ j : Fin (n + 1),
        {P_L : Fin (j.val + 1) → Fin (j.val + 1) // IsAdmissibleParent P_L} ×
        {P_R : Fin (n + 1 - j.val) → Fin (n + 1 - j.val) // IsAdmissibleParent P_R} where
  toFun P := toDecomposeSigma P.1 P.2 (splitIndex P.1) (splitIndex_val_add_one P.2).symm
  invFun s := ⟨glueParent s.1 s.2.1.1 s.2.2.1, glueParent_isAdmissible s.1 s.2.1.2 s.2.2.2⟩
  left_inv P := by
    ext x
    dsimp only [toDecomposeSigma]
    let j := splitIndex P.1
    have hj : j.val < n + 1 := j.isLt
    have hj_eq : (P.1 0).val = j.val + 1 := (splitIndex_val_add_one P.2).symm
    by_cases hx0 : x.val = 0
    · have hx_eq : x = 0 := Fin.ext hx0
      rw [glueParent_zero j _ _ hx0, hx_eq, hj_eq]
    · by_cases hxj : x.val ≤ j.val
      · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero hx0
        have ha_lt : (⟨x.val - 1, by omega⟩ : Fin (j.val + 1)).val + 1 < j.val + 1 := by
          simp only; omega
        rw [glueParent_left j _ _ hx0 hxj,
          restrictParent_val_of_lt 1 (j.val + 1) _ (leftBlock_bound (by omega) P.2 hj_eq) ha_lt]
        have hidx : (⟨1 + (x.val - 1), by omega⟩ : Fin (n + 2)) = x := by ext; simp only; omega
        have hleP : x.val ≤ (P.1 x).val := P.2.toIsParentFunction.le x
        rw [hidx]; omega
      · by_cases hx_root : x.val + 1 = n + 2
        · have hb_root : (⟨x.val - (j.val + 1), by omega⟩ : Fin (n + 1 - j.val)).val + 1 =
              n + 1 - j.val := by simp only; omega
          rw [glueParent_right j _ _ hxj, restrictParent_root _ _ _ _ hb_root,
            P.2.toIsParentFunction.root_eq hx_root]
          simp only; omega
        · have hb_lt : (⟨x.val - (j.val + 1), by omega⟩ : Fin (n + 1 - j.val)).val + 1 <
              n + 1 - j.val := by simp only; omega
          rw [glueParent_right j _ _ hxj,
            restrictParent_val_of_lt _ _ _ (rightBlock_bound (by omega) P.1) hb_lt]
          have hidx : (⟨j.val + 1 + (x.val - (j.val + 1)), by omega⟩ : Fin (n + 2)) = x := by
            ext; simp only; omega
          have hleP : x.val ≤ (P.1 x).val := P.2.toIsParentFunction.le x
          rw [hidx]; omega
  right_inv s := by
    rcases s with ⟨j, P_L, P_R⟩
    have hj : j.val < n + 1 := j.isLt
    have hglue := glueParent_isAdmissible j P_L.2 P_R.2
    have h0_eq : (glueParent j P_L.1 P_R.1 0).val = j.val + 1 :=
      glueParent_zero j P_L.1 P_R.1 rfl
    have hj_eq : splitIndex (glueParent j P_L.1 P_R.1) = j := by
      ext; rw [splitIndex_val, h0_eq]; omega
    change toDecomposeSigma (glueParent j P_L.1 P_R.1) hglue
        (splitIndex (glueParent j P_L.1 P_R.1)) (splitIndex_val_add_one hglue).symm =
      ⟨j, (P_L, P_R)⟩
    rw [toDecomposeSigma_congr_index _ hglue hj_eq _ h0_eq]
    refine congrArg (Sigma.mk j) (Prod.ext ?_ ?_)
    · ext a
      dsimp only [toDecomposeSigma]
      by_cases ha : a.val + 1 < j.val + 1
      · have hx0 : 1 + a.val ≠ 0 := by omega
        have hxj : 1 + a.val ≤ j.val := by omega
        rw [restrictParent_val_of_lt 1 (j.val + 1) _ (leftBlock_bound (by omega) hglue h0_eq) ha,
          glueParent_left j P_L.1 P_R.1 hx0 hxj]
        have hidx : (⟨1 + a.val - 1, by omega⟩ : Fin (j.val + 1)) = a := by ext; simp only; omega
        rw [hidx]; omega
      · rw [restrictParent_root _ _ _ _ (by omega), P_L.2.toIsParentFunction.root_eq (by omega)]
    · ext b
      dsimp only [toDecomposeSigma]
      have hb : b.val < n + 1 - j.val := b.isLt
      by_cases hb_lt : b.val + 1 < n + 1 - j.val
      · have hxj : ¬ j.val + 1 + b.val ≤ j.val := by omega
        rw [restrictParent_val_of_lt _ _ _ (rightBlock_bound (by omega) _) hb_lt,
          glueParent_right j P_L.1 P_R.1 hxj]
        have hidx : (⟨j.val + 1 + b.val - (j.val + 1), by omega⟩ : Fin (n + 1 - j.val)) = b := by
          ext; simp only; omega
        rw [hidx]; omega
      · rw [restrictParent_root _ _ _ _ (by omega), P_R.2.toIsParentFunction.root_eq (by omega)]

/-- Catalan-type convolution recurrence for the number of admissible parent functions on
`n + 2` vertices. -/
theorem admissibleParentSet_card_succ (n : ℕ) :
    (admissibleParentSet (n + 2)).card =
      ∑ j : Fin (n + 1),
        (admissibleParentSet (j.val + 1)).card *
          (admissibleParentSet (n + 1 - j.val)).card := by
  have hcard : (admissibleParentSet (n + 2)).card =
      Fintype.card {P : Fin (n + 2) → Fin (n + 2) // IsAdmissibleParent P} := by
    rw [admissibleParentSet, ← Fintype.card_subtype]
  rw [hcard, Fintype.card_congr (decomposeParentEquiv n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_prod, admissibleParentSet, admissibleParentSet,
    ← Fintype.card_subtype, ← Fintype.card_subtype]

private theorem admissibleParentSet_card_succ_eq_catalan :
    ∀ m : ℕ, (admissibleParentSet (m + 1)).card = catalan m := by
  intro m
  induction m using Nat.caseStrongRecOn with
  | zero =>
    have huniv : admissibleParentSet 1 = Finset.univ := by
      ext P
      simp only [mem_admissibleParentSet, Finset.mem_univ, iff_true]
      refine ⟨⟨fun i hi ↦ by omega, fun i _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      intro i j hij _
      exact absurd hij (by simp [Subsingleton.elim i j])
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | ind d hd =>
    rw [admissibleParentSet_card_succ d, catalan_succ d]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    have hd_sub_le : d - j.val ≤ d := Nat.sub_le d j.val
    have hsub : d + 1 - j.val = (d - j.val) + 1 := by omega
    rw [hd j.val hj_le, hsub, hd (d - j.val) hd_sub_le]

/-- For every `N ≥ 1`, the number of admissible parent functions on `N` vertices equals the
`(N - 1)`-st Catalan number `catalan (N - 1)`. -/
theorem admissibleParentSet_card_eq_catalan {N : ℕ} (hN : 0 < N) :
    (admissibleParentSet N).card = catalan (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact admissibleParentSet_card_succ_eq_catalan m

/-- Binomial-coefficient closed form `(2 * N - 2).choose (N - 1) / N` for the number of
admissible parent functions on `N ≥ 1` vertices. -/
theorem admissibleParentSet_card_eq_choose {N : ℕ} (hN : 0 < N) :
    (admissibleParentSet N).card = (2 * N - 2).choose (N - 1) / N := by
  rw [admissibleParentSet_card_eq_catalan hN, catalan_eq_centralBinom_div (N - 1),
    Nat.centralBinom]
  have h1 : 2 * (N - 1) = 2 * N - 2 := by omega
  have h2 : N - 1 + 1 = N := by omega
  rw [h1, h2]

/-- There is `1` admissible parent function on `1` vertex. -/
theorem admissibleParentSet_card_one : (admissibleParentSet 1).card = 1 := by
  rw [admissibleParentSet_card_eq_catalan (by omega)]; simp

/-- There is `1` admissible parent function on `2` vertices. -/
theorem admissibleParentSet_card_two : (admissibleParentSet 2).card = 1 := by
  rw [admissibleParentSet_card_eq_catalan (by omega)]; simp

/-- There are `2` admissible parent functions on `3` vertices. -/
theorem admissibleParentSet_card_three : (admissibleParentSet 3).card = 2 := by
  rw [admissibleParentSet_card_eq_catalan (by omega)]; exact catalan_two

/-- There are `5` admissible parent functions on `4` vertices. -/
theorem admissibleParentSet_card_four : (admissibleParentSet 4).card = 5 := by
  rw [admissibleParentSet_card_eq_catalan (by omega)]; exact catalan_three

end Papers.arxiv_2403_02433

end
