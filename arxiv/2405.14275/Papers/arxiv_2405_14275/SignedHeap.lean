module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "A Language-Theoretic
   Approach to the Heapability of Signed Permutations", arXiv:2405.14275,
   https://arxiv.org/abs/2405.14275v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.HeapTree.SlotWord
public import PaperLib.Combinatorics.SignedPermutation.Basic

/-!
# Signed Permutation Heapability, Signatures, and Optimal Greedy Decomposition

This module formalizes Section 5 (up to Section 5.1) of Gabriel Istrate,
*"A Language-Theoretic Approach to the Heapability of Signed Permutations"*,
`arXiv:2405.14275v1`, on `SignedPerm n`, `List.IsKHeapable`, and `HeapForest` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsSignedPermLeArityHeapable`, `IsSignedPermLeHeapable`, `signedPermArityHeapNumber`,
  `signedPermHeapNumber`, `IsSignedPermExactHeapable`, `IsSignedPermHeapable`,
  `IsPermArityHeapable`, `IsPermHeapable`, `isPermArityHeapable_iff_isLeKHeapable_lt`.
* `allPositiveSignedPerm`, `observation_allPositive_not_equiv`, `permGreedySigning`,
  `signed_vs_ordinary_heapability_thm`, `example4_figure4_greedy`,
  `example4_prose_heapNumber_eq_two`.
* `greedySignedPermForest`, `posSignature`, `negSignature`, `SignatureDominates`,
  `ForestDominates`, `IsKMultiset`, `IsHammersleyMultisetInsertion`,
  `IsGreedyHammersleyMultisetInsertion`, `dom_one_hammersley_insertion`,
  `dom_two_insert_and_delete`, `dom_forest_greedy_step`, `greedySignedPermForest_optimal`.
* `ascSignatureDomination_forest_counterexample`, `ascMultisetDomination_dom2_counterexample`,
  `maxHeapDirection_dom1_counterexample`.

## Source correspondence

* `combheap.tex:508-617`: `IsSignedPermLeHeapable`, `IsSignedPermExactHeapable`,
  `IsSignedPermHeapable`, `observation_allPositive_not_equiv`, `signed_vs_ordinary_heapability_thm`,
  `example4_figure4_greedy`, `example4_figure4_unique_parents`, `example4_prose_heapNumber_eq_two`.
* `combheap.tex:623-750`: `greedySignedPermForest`, `ForestDominates`,
  `dom_one_hammersley_insertion`, `dom_two_insert_and_delete`, `dom_forest_greedy_step`,
  `greedySignedPermForest_optimal`, `signedPermArityHeapNumber_eq_greedy_treeCount`.

## Formalization Notes

1. `combheap.tex:554` vs. `604`: prose `{1, 8, 5}` with `(-, +, -)` requires `2` min-heaps
   (`example4_prose_heapNumber_eq_two`), whereas Figure 4's `{1, 8, 15}` forms `1` min-heap
   (`example4_figure4_greedy`).
2. `combheap.tex:650-658, 682-690, 704-710`: non-decreasing (`· ≤ ·`) prefix domination fails when
   `|s₁| < |s₂|` (`ascMultisetDomination_dom2_counterexample`,
   `ascSignatureDomination_forest_counterexample`); non-increasing (`· ≥ ·`) order
   (`Multiset.DomLe`) restores Lemmas `\label{dom-2}` and `\label{dom}`.
3. `combheap.tex:674-680, 694-699`: deleting smallest `y > x` violates cardinality domination in
   Lemma `\label{dom-1}` (`maxHeapDirection_dom1_counterexample`); min-heap insertion deletes
   `y < x` (greedily the largest `y < x`).
-/

public section

namespace Papers.arxiv_2405_14275

open PaperLib
open PaperLib.HeapForest

/-! ### Signed and unsigned permutation heapability -/

/-- A signed permutation `σ : SignedPerm n` is `(k, m)`-heapable if it admits at most `m`
min-heap-ordered `k`-ary trees with strictly increasing keys and alternating signs. -/
def IsSignedPermLeArityHeapable (k m : ℕ) {n : ℕ} (σ : SignedPerm n) : Prop :=
  HeapForest.IsSignedLeKHeapable k (· < ·) m (fun i ↦ σ.perm i) σ.sign
@[grind =] theorem isSignedPermLeArityHeapable_iff (k m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermLeArityHeapable k m σ ↔
      HeapForest.IsSignedLeKHeapable k (· < ·) m (fun i ↦ σ.perm i) σ.sign := by rfl

/-- Binary-tree (`k = 2`) `≤ m`-heapability of a signed permutation `σ : SignedPerm n`. -/
def IsSignedPermLeHeapable (m : ℕ) {n : ℕ} (σ : SignedPerm n) : Prop :=
  IsSignedPermLeArityHeapable 2 m σ
@[grind =] theorem isSignedPermLeHeapable_iff (m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermLeHeapable m σ ↔ IsSignedPermLeArityHeapable 2 m σ := by rfl

/-- Minimum number of min-heap-ordered `k`-ary trees needed to decompose `σ : SignedPerm n`. -/
noncomputable def signedPermArityHeapNumber (k : ℕ) {n : ℕ} (σ : SignedPerm n) : ℕ :=
  HeapForest.signedHeapNumber k (· < ·) (fun i ↦ σ.perm i) σ.sign
theorem signedPermArityHeapNumber_def (k : ℕ) {n : ℕ} : signedPermArityHeapNumber (n := n) k =
    fun σ ↦ HeapForest.signedHeapNumber k (· < ·) (fun i ↦ σ.perm i) σ.sign := by rfl
@[grind =] theorem signedPermArityHeapNumber_apply (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    signedPermArityHeapNumber k σ =
      HeapForest.signedHeapNumber k (· < ·) (fun i ↦ σ.perm i) σ.sign := by rfl
theorem signedPermArityHeapNumber_spec (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermLeArityHeapable k (signedPermArityHeapNumber k σ) σ := by
  exact HeapForest.signedHeapNumber_spec k (· < ·) (fun i ↦ σ.perm i) σ.sign
@[simp, grind =] theorem signedPermArityHeapNumber_le_iff (k m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    signedPermArityHeapNumber k σ ≤ m ↔ IsSignedPermLeArityHeapable k m σ := by
  exact HeapForest.signedHeapNumber_le_iff k (· < ·) (fun i ↦ σ.perm i) σ.sign
theorem signedPermArityHeapNumber_eq_iff (k m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    signedPermArityHeapNumber k σ = m ↔
      IsSignedPermLeArityHeapable k m σ ∧ ∀ m' < m, ¬ IsSignedPermLeArityHeapable k m' σ := by
  exact HeapForest.signedHeapNumber_eq_iff k (· < ·) (fun i ↦ σ.perm i) σ.sign

/-- Minimum number of min-heap-ordered binary trees needed to decompose `σ : SignedPerm n`. -/
noncomputable def signedPermHeapNumber {n : ℕ} (σ : SignedPerm n) : ℕ :=
  signedPermArityHeapNumber 2 σ
theorem signedPermHeapNumber_def {n : ℕ} :
    signedPermHeapNumber (n := n) = signedPermArityHeapNumber 2 := by rfl
@[grind =] theorem signedPermHeapNumber_apply {n : ℕ} (σ : SignedPerm n) :
    signedPermHeapNumber σ = signedPermArityHeapNumber 2 σ := by rfl

/-- Exact `m`-heapability of `σ : SignedPerm n` (`m` is the least `≤ m`-heapability parameter). -/
def IsSignedPermExactHeapable (m : ℕ) {n : ℕ} (σ : SignedPerm n) : Prop :=
  signedPermHeapNumber σ = m
@[simp, grind =] theorem isSignedPermExactHeapable_iff (m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermExactHeapable m σ ↔ signedPermHeapNumber σ = m := by rfl
theorem isSignedPermExactHeapable_iff_least (m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermExactHeapable m σ ↔
      IsSignedPermLeHeapable m σ ∧ ∀ m' < m, ¬ IsSignedPermLeHeapable m' σ := by
  rw [isSignedPermExactHeapable_iff, signedPermHeapNumber_apply, signedPermArityHeapNumber_eq_iff]
  simp only [isSignedPermLeHeapable_iff]
/-- Single-tree binary heapability (`≤ 1`-heapable) of a signed permutation `σ : SignedPerm n`. -/
def IsSignedPermHeapable {n : ℕ} (σ : SignedPerm n) : Prop := IsSignedPermLeHeapable 1 σ
@[grind =] theorem isSignedPermHeapable_iff {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermHeapable σ ↔ IsSignedPermLeHeapable 1 σ := by rfl
theorem isSignedPermHeapable_iff_exact_one {n : ℕ} (hn : 0 < n) (σ : SignedPerm n) :
    IsSignedPermHeapable σ ↔ IsSignedPermExactHeapable 1 σ := by
  rw [isSignedPermHeapable_iff, isSignedPermLeHeapable_iff, ← signedPermArityHeapNumber_le_iff,
    isSignedPermExactHeapable_iff, signedPermHeapNumber_apply]
  have h1 := HeapForest.one_le_signedHeapNumber 2 (· < ·) (fun i ↦ σ.perm i) σ.sign hn
  rw [← signedPermArityHeapNumber_apply] at h1; omega
/-- Single-tree `k`-ary heapability of an unsigned permutation `π : Equiv.Perm (Fin n)`. -/
def IsPermArityHeapable (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  List.IsKHeapable k (List.ofFn π)
@[grind =] theorem isPermArityHeapable_iff (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPermArityHeapable k π ↔ List.IsKHeapable k (List.ofFn π) := by rfl
/-- Binary-tree (`k = 2`) heapability of an unsigned permutation `π : Equiv.Perm (Fin n)`. -/
def IsPermHeapable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := IsPermArityHeapable 2 π
@[grind =] theorem isPermHeapable_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPermHeapable π ↔ IsPermArityHeapable 2 π := by rfl
/-- Because permutations have distinct entries, `List.IsKHeapable k (List.ofFn π)` is equivalent to
decomposability into at most `1` strict-min-heap `k`-ary tree. -/
theorem isPermArityHeapable_iff_isLeKHeapable_lt (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPermArityHeapable k π ↔ HeapForest.IsLeKHeapable k (· < ·) 1 (fun i ↦ π i) := by
  rw [isPermArityHeapable_iff]
  refine ⟨fun h ↦ ?_, HeapForest.isKHeapable_ofFn_of_isLeKHeapable_lt⟩
  obtain ⟨w, hw, htc⟩ := (HeapForest.isLeKHeapable_one_iff_isKHeapable k (List.ofFn π)).mpr h
  let hlen : (List.ofFn π).length = n := List.length_ofFn
  let w' : HeapForest.HeapForestParentMap k n :=
    { parentOf := fun i ↦ (w.parentOf (i.cast hlen.symm)).map fun (p, c) ↦ (p.cast hlen, c) }
  refine ⟨w', ⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩, ?_⟩
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hpc
    rcases hpc with ⟨p₀, c₀, hpc₀, rfl, rfl⟩
    have hle := hw.parent_rel hpc₀; simp only [Fin.getElem_fin, List.getElem_ofFn] at hle
    have hp_eq : (⟨p₀.val, Nat.lt_of_lt_of_le p₀.isLt hlen.le⟩ : Fin n) = p₀.cast hlen :=
      Fin.ext rfl
    have hi_eq : (⟨(i.cast hlen.symm).val,
        Nat.lt_of_lt_of_le (i.cast hlen.symm).isLt hlen.le⟩ : Fin n) = i := Fin.ext rfl
    rw [hp_eq, hi_eq] at hle; have hlt : p₀.val < i.val := hw.parent_lt hpc₀
    exact ⟨hlt, lt_of_le_of_ne hle fun heq ↦
      absurd (congrArg Fin.val (π.injective heq)) (by dsimp; omega)⟩
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hi hj
    rcases hi with ⟨p₁, _, hi₁, hp₁, rfl⟩; rcases hj with ⟨p₂, _, hj₂, hp₂, rfl⟩
    obtain rfl : p₁ = p₂ := Fin.ext (by
      have h1 := congrArg Fin.val hp₁; have h2 := congrArg Fin.val hp₂; dsimp at h1 h2; omega)
    exact Fin.ext (by simpa using congrArg Fin.val (hw.inj_of_some hi₁ hj₂))
  · exact (Finset.card_le_card_of_injOn (fun i ↦ i.cast hlen.symm)
      (fun i hi ↦ by simpa [HeapForestParentMap.mem_roots, w'] using hi)
      (fun i _ j _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))).trans htc

/-! ### All-positive signing vs. ordinary permutation heapability -/

/-- The signed permutation pairing `π` with constant positive signs (`false` = $+1$). -/
def allPositiveSignedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : SignedPerm n := ⟨π, fun _ ↦ false⟩
theorem allPositiveSignedPerm_def {n : ℕ} :
    allPositiveSignedPerm (n := n) = fun π ↦ ⟨π, fun _ ↦ false⟩ := by rfl
@[simp, grind =] theorem allPositiveSignedPerm_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (allPositiveSignedPerm π).perm = π := by rfl
@[simp, grind =] theorem allPositiveSignedPerm_sign {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (allPositiveSignedPerm π).sign i = false := by rfl

/-- Under constant positive signs, every element starts a new tree, giving `k`-ary heap number
equal to `n`. -/
@[simp, grind =] theorem signedPermArityHeapNumber_allPositive (k : ℕ) {n : ℕ}
    (π : Equiv.Perm (Fin n)) : signedPermArityHeapNumber k (allPositiveSignedPerm π) = n := by
  exact HeapForest.signedHeapNumber_const_signs k (· < ·) (fun i ↦ π i) false
@[simp, grind =] theorem signedPermHeapNumber_allPositive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    signedPermHeapNumber (allPositiveSignedPerm π) = n := by
  exact signedPermArityHeapNumber_allPositive 2 π
theorem isSignedPermExactHeapable_allPositive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSignedPermExactHeapable n (allPositiveSignedPerm π) := by simp
theorem isPermArityHeapable_one_perm {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    IsPermArityHeapable k (1 : Equiv.Perm (Fin n)) := by
  rw [isPermArityHeapable_iff, show List.ofFn (1 : Equiv.Perm (Fin n)) = List.finRange n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
  exact (List.isKHeapable_one_iff_pairwise.mpr
    ((List.pairwise_lt_finRange n).imp le_of_lt)).mono hk
theorem isPermHeapable_one_perm (n : ℕ) : IsPermHeapable (1 : Equiv.Perm (Fin n)) := by
  exact isPermArityHeapable_one_perm (by omega) n
theorem not_isSignedPermHeapable_allPositive {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    ¬ IsSignedPermHeapable (allPositiveSignedPerm π) := by
  rw [isSignedPermHeapable_iff, isSignedPermLeHeapable_iff, isSignedPermLeArityHeapable_iff,
    allPositiveSignedPerm_def, HeapForest.isSignedLeKHeapable_const_signs_iff]; omega

/-- For `n ≥ 2`, `1` is heapable as an unsigned permutation, yet `(1, +1)` is `n`-heapable and not
`1`-heapable. -/
theorem observation_allPositive_not_equiv {n : ℕ} (hn : 2 ≤ n) :
    IsPermHeapable (1 : Equiv.Perm (Fin n)) ∧
      IsSignedPermExactHeapable n (allPositiveSignedPerm (1 : Equiv.Perm (Fin n))) ∧
      ¬ IsSignedPermHeapable (allPositiveSignedPerm (1 : Equiv.Perm (Fin n))) :=
  ⟨isPermHeapable_one_perm n, isSignedPermExactHeapable_allPositive 1,
    not_isSignedPermHeapable_allPositive hn 1⟩

/-! ### Relationship between ordinary and signed permutation heapability -/

/-- If `σ` is `(k, 1)`-heapable as a signed permutation, `σ.perm` is `k`-heapable. -/
theorem isPermArityHeapable_of_isSignedPermLeArityHeapable_one {k n : ℕ} {σ : SignedPerm n}
    (h : IsSignedPermLeArityHeapable k 1 σ) : IsPermArityHeapable k σ.perm := by
  rw [isPermArityHeapable_iff]
  exact HeapForest.isKHeapable_ofFn_of_isLeKHeapable_lt
    (HeapForest.isLeKHeapable_of_isSignedLeKHeapable h)
theorem isPermHeapable_of_isSignedPermHeapable {n : ℕ} {σ : SignedPerm n}
    (h : IsSignedPermHeapable σ) : IsPermHeapable σ.perm := by
  exact isPermArityHeapable_of_isSignedPermLeArityHeapable_one h

/-- Computable greedy sign assignment for `π : Equiv.Perm (Fin n)` obtained by parity two-coloring
its canonical greedy `k`-ary min-heap forest. -/
def permGreedySigning (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n → Bool :=
  HeapForest.greedySigning k true (fun i ↦ π i)
theorem permGreedySigning_def (k : ℕ) {n : ℕ} :
    permGreedySigning (n := n) k = fun π ↦ HeapForest.greedySigning k true (fun i ↦ π i) := by rfl
@[grind =] theorem permGreedySigning_apply (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permGreedySigning k π = HeapForest.greedySigning k true (fun i ↦ π i) := by rfl
@[simp, grind =] theorem permGreedySigning_zero (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (hn : 0 < n) : permGreedySigning k π ⟨0, hn⟩ = false := by
  rw [permGreedySigning_apply, HeapForest.greedySigning_def]
  exact HeapForest.forestTwoColoring_eq_false_of_parentOf_none _
    ((HeapForest.isHeapForestParentMap_greedyHeapParentMap k true (fun i ↦ π i)).zero_parentOf hn)
theorem permGreedySigning_of_parentOf_eq (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    {i p : Fin n} {c : Fin k}
    (h : (HeapForest.greedyHeapParentMap k true (fun j ↦ π j)).parentOf i = some (p, c)) :
    permGreedySigning k π i = !(permGreedySigning k π p) := by
  rw [permGreedySigning_apply, HeapForest.greedySigning_def]
  exact HeapForest.forestTwoColoring_eq_not_of_parentOf_eq _ h
    ((HeapForest.isHeapForestParentMap_greedyHeapParentMap k true (fun j ↦ π j)).parent_lt h)

/-- If `π` is `k`-heapable, `⟨π, permGreedySigning k π⟩` is `(k, 1)`-heapable. -/
theorem isSignedPermLeArityHeapable_permGreedySigning {k n : ℕ} (π : Equiv.Perm (Fin n))
    (h : IsPermArityHeapable k π) :
    IsSignedPermLeArityHeapable k 1 ⟨π, permGreedySigning k π⟩ := by
  exact HeapForest.isSignedLeKHeapable_lt_greedySigning_of_isLeKHeapable k 1
    ((isPermArityHeapable_iff_isLeKHeapable_lt k π).mp h)
theorem isSignedPermHeapable_permGreedySigning {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : IsPermHeapable π) : IsSignedPermHeapable ⟨π, permGreedySigning 2 π⟩ := by
  exact isSignedPermLeArityHeapable_permGreedySigning π h

/-- Connection between ordinary and signed permutation heapability via `permGreedySigning`. -/
theorem signed_vs_ordinary_heapability_thm (n : ℕ) :
    (∀ σ : SignedPerm n, IsSignedPermHeapable σ → IsPermHeapable σ.perm) ∧
      ∀ π : Equiv.Perm (Fin n),
        IsPermHeapable π → IsSignedPermHeapable ⟨π, permGreedySigning 2 π⟩ :=
  ⟨fun _ ↦ isPermHeapable_of_isSignedPermHeapable, isSignedPermHeapable_permGreedySigning⟩

/-! ### Slot-insertion example (`(1, 8, 15)` vs. `(1, 8, 5)`) -/

/-- Node key sequence `(1, 8, 15)` depicted in the three-step binary heap diagram. -/
def exampleNodesSeq : Fin 3 → ℕ := ![1, 8, 15]
theorem exampleNodesSeq_def : exampleNodesSeq = ![1, 8, 15] := by rfl
/-- Node key sequence `(1, 8, 5)` written in the prose before the diagram. -/
def exampleNodesProseSeq : Fin 3 → ℕ := ![1, 8, 5]
theorem exampleNodesProseSeq_def : exampleNodesProseSeq = ![1, 8, 5] := by rfl
/-- Node sign vector `(-, +, -)` (`true` = $-1$, `false` = $+1`) for the three-element example. -/
def exampleNodesSigns : Fin 3 → Bool := ![true, false, true]
theorem exampleNodesSigns_def : exampleNodesSigns = ![true, false, true] := by rfl

/-- On `(1, 8, 15)` with signs `(-, +, -)`, the greedy binary signed heap places `1` at the root,
`8` under `1`, and `15` under `8`, achieving `1` tree. -/
theorem example4_figure4_greedy :
    let w := HeapForest.greedySignedHeapParentMap 2 true exampleNodesSeq exampleNodesSigns
    w.parentOf 0 = none ∧ w.parentOf 1 = some (0, 0) ∧ w.parentOf 2 = some (1, 0) ∧
      w.treeCount = 1 ∧
      HeapForest.signedHeapNumber 2 (· < ·) exampleNodesSeq exampleNodesSigns = 1 := by
  intro w; refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [HeapForest.HeapForestParentMap.treeCount_eq_countP]; decide
  · rw [HeapForest.signedHeapNumber_lt_eq_treeCount_greedy,
      HeapForest.HeapForestParentMap.treeCount_eq_countP]; decide

/-- Any single-tree binary signed min-heap on `(1, 8, 15)` with signs `(-, +, -)` places index `0`
at the root, index `1` under index `0`, and index `2` under index `1`. -/
theorem example4_figure4_unique_parents {w : HeapForest.HeapForestParentMap 2 3}
    (hw : HeapForest.IsSignedHeapForestParentMap 2 (· < ·) exampleNodesSeq exampleNodesSigns w)
    (htc : w.treeCount ≤ 1) : w.parentOf 0 = none ∧ (∃ c₁ : Fin 2, w.parentOf 1 = some (0, c₁)) ∧
      ∃ c₂ : Fin 2, w.parentOf 2 = some (1, c₂) := by
  have h0 : w.parentOf 0 = none := hw.toHeapForest.zero_parentOf (by omega)
  have h0_root : (0 : Fin 3) ∈ w.roots := HeapForestParentMap.mem_roots.mpr h0
  have hpar_some : ∀ i : Fin 3, i ≠ 0 → ∃ pc, w.parentOf i = some pc := fun i hi ↦ by
    cases hp : w.parentOf i with
    | none => rw [HeapForestParentMap.treeCount_eq_card_roots] at htc
              exact absurd (Finset.card_le_one.mp htc i
                (HeapForestParentMap.mem_roots.mpr hp) 0 h0_root) hi
    | some pc => exact ⟨pc, rfl⟩
  obtain ⟨⟨p₁, c₁⟩, hp₁⟩ := hpar_some 1 (by decide)
  obtain ⟨⟨p₂, c₂⟩, hp₂⟩ := hpar_some 2 (by decide)
  have hp₁_lt := hw.toHeapForest.parent_lt hp₁; obtain rfl : p₁ = 0 := Fin.ext (by omega)
  have hp₂_lt := hw.toHeapForest.parent_lt hp₂; have hp₂_sign := hw.sign_eq_not hp₂
  obtain rfl : p₂ = 1 := (by omega : p₂.val = 0 ∨ p₂.val = 1).elim
    (fun h ↦ by obtain rfl : p₂ = 0 := Fin.ext h; simp [exampleNodesSigns] at hp₂_sign)
    (fun h ↦ Fin.ext h)
  exact ⟨h0, ⟨c₁, hp₁⟩, ⟨c₂, hp₂⟩⟩
/-- On `(1, 8, 5)` with signs `(-, +, -)`, the minimum binary signed heap count is `2`. -/
theorem example4_prose_heapNumber_eq_two :
    HeapForest.signedHeapNumber 2 (· < ·) exampleNodesProseSeq exampleNodesSigns = 2 ∧
      ¬ HeapForest.IsSignedLeKHeapable 2 (· < ·) 1 exampleNodesProseSeq exampleNodesSigns := by
  have hnum : HeapForest.signedHeapNumber 2 (· < ·) exampleNodesProseSeq exampleNodesSigns = 2 := by
    rw [HeapForest.signedHeapNumber_lt_eq_treeCount_greedy,
      HeapForest.HeapForestParentMap.treeCount_eq_countP]; decide
  exact ⟨hnum, by rw [← HeapForest.signedHeapNumber_le_iff, hnum]; omega⟩

/-! ### Greedy signed heap decomposition, signatures, and domination -/

/-- Canonical greedy `k`-ary signed heap forest produced by `GREEDY` on `σ : SignedPerm n`. -/
def greedySignedPermForest (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    HeapForest.HeapForestParentMap k n :=
  HeapForest.greedySignedHeapParentMap k true (fun i ↦ σ.perm i) σ.sign
theorem greedySignedPermForest_def (k : ℕ) {n : ℕ} : greedySignedPermForest (n := n) k =
    fun σ ↦ HeapForest.greedySignedHeapParentMap k true (fun i ↦ σ.perm i) σ.sign := by rfl
@[grind =] theorem greedySignedPermForest_apply (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    greedySignedPermForest k σ =
      HeapForest.greedySignedHeapParentMap k true (fun i ↦ σ.perm i) σ.sign := by rfl

/-- Positive-polarity free-slot signature at prefix step `m` (`τ p = true`), sorted `· ≥ ·`. -/
def posSignature {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) : List α :=
  (HeapForest.signedSlotMultiset X τ w m true).sort (· ≥ ·)
theorem posSignature_def {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) :
    posSignature X τ w m = (HeapForest.signedSlotMultiset X τ w m true).sort (· ≥ ·) := by rfl

/-- Negative-polarity free-slot signature at prefix step `m` (`τ p = false`), sorted `· ≥ ·`. -/
def negSignature {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) : List α :=
  (HeapForest.signedSlotMultiset X τ w m false).sort (· ≥ ·)
theorem negSignature_def {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) :
    negSignature X τ w m = (HeapForest.signedSlotMultiset X τ w m false).sort (· ≥ ·) := by rfl

/-- Componentwise prefix domination between signature vectors `s₁` and `s₂`. -/
def SignatureDominates {α : Type*} [LE α] (s₁ s₂ : List α) : Prop :=
  s₁.length ≤ s₂.length ∧ ∀ (i : ℕ) (h₁ : i < s₁.length) (h₂ : i < s₂.length), s₁[i] ≤ s₂[i]
@[grind =] theorem signatureDominates_iff {α : Type*} [LE α] (s₁ s₂ : List α) :
    SignatureDominates s₁ s₂ ↔ s₁.length ≤ s₂.length ∧
      ∀ (i : ℕ) (h₁ : i < s₁.length) (h₂ : i < s₂.length), s₁[i] ≤ s₂[i] := by rfl
theorem signatureDominates_sort_ge_iff_domLe {α : Type*} [LinearOrder α] (A₁ A₂ : Multiset α) :
    SignatureDominates (A₁.sort (· ≥ ·)) (A₂.sort (· ≥ ·)) ↔ Multiset.DomLe A₁ A₂ := by
  exact (Multiset.domLe_iff_sort_ge A₁ A₂).symm

/-- Signed heap-forest domination at prefix step `m` on both polarity signatures. -/
def ForestDominates {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w₁ w₂ : HeapForest.HeapForestParentMap k n) (m : ℕ) : Prop :=
  SignatureDominates (posSignature X τ w₁ m) (posSignature X τ w₂ m) ∧
    SignatureDominates (negSignature X τ w₁ m) (negSignature X τ w₂ m)
@[grind =] theorem forestDominates_iff {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w₁ w₂ : HeapForest.HeapForestParentMap k n) (m : ℕ) :
    ForestDominates X τ w₁ w₂ m ↔ SignatureDominates (posSignature X τ w₁ m) (posSignature X τ w₂ m)
      ∧ SignatureDominates (negSignature X τ w₁ m) (negSignature X τ w₂ m) := by rfl
theorem forestDominates_iff_domLe {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w₁ w₂ : HeapForest.HeapForestParentMap k n) (m : ℕ) :
    ForestDominates X τ w₁ w₂ m ↔ ∀ b : Bool, Multiset.DomLe
      (HeapForest.signedSlotMultiset X τ w₁ m b) (HeapForest.signedSlotMultiset X τ w₂ m b) := by
  rw [forestDominates_iff, posSignature_def, posSignature_def, negSignature_def, negSignature_def,
    signatureDominates_sort_ge_iff_domLe, signatureDominates_sort_ge_iff_domLe]
  exact ⟨fun ⟨ht, hf⟩ b ↦ by cases b <;> assumption, fun h ↦ ⟨h true, h false⟩⟩
@[simp] theorem forestDominates_zero {α : Type*} [LinearOrder α] {k n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w₁ w₂ : HeapForest.HeapForestParentMap k n) :
    ForestDominates X τ w₁ w₂ 0 := by
  rw [forestDominates_iff_domLe]; intro b; simp only [signedSlotMultiset_zero]
  exact ⟨le_rfl, fun _ ↦ le_rfl⟩

/-- A multiset `A` is a `k`-multiset if every element has multiplicity at most `k`. -/
def IsKMultiset {α : Type*} [DecidableEq α] (k : ℕ) (A : Multiset α) : Prop := ∀ x, A.count x ≤ k
@[simp, grind =] theorem isKMultiset_iff {α : Type*} [DecidableEq α] (k : ℕ) (A : Multiset α) :
    IsKMultiset k A ↔ ∀ x : α, A.count x ≤ k := by rfl

/-- Min-heap Hammersley multiset insertion of `x` with multiplicity `k` into `A`. -/
def IsHammersleyMultisetInsertion {α : Type*} [LinearOrder α] (k : ℕ) (x : α)
    (A A' : Multiset α) : Prop := A' = A + k • {x} ∨ ∃ y ∈ A, y < x ∧ A' = A.erase y + k • {x}
@[grind =] theorem isHammersleyMultisetInsertion_iff {α : Type*} [LinearOrder α] (k : ℕ) (x : α)
    (A A' : Multiset α) : IsHammersleyMultisetInsertion k x A A' ↔
      A' = A + k • {x} ∨ ∃ y ∈ A, y < x ∧ A' = A.erase y + k • {x} := by rfl

/-- Greedy min-heap Hammersley multiset insertion of `x` with multiplicity `k` into `A`. -/
def IsGreedyHammersleyMultisetInsertion {α : Type*} [LinearOrder α] (k : ℕ) (x : α)
    (A A' : Multiset α) : Prop := A' = A.eraseMaxLt x + k • {x}
@[simp, grind =] theorem isGreedyHammersleyMultisetInsertion_iff {α : Type*} [LinearOrder α]
    (k : ℕ) (x : α) (A A' : Multiset α) :
    IsGreedyHammersleyMultisetInsertion k x A A' ↔ A' = A.eraseMaxLt x + k • {x} := by rfl
theorem IsGreedyHammersleyMultisetInsertion.toHammersley {α : Type*} [LinearOrder α] {k : ℕ}
    {x : α} {A A' : Multiset α} (h : IsGreedyHammersleyMultisetInsertion k x A A') :
    IsHammersleyMultisetInsertion k x A A' := by
  rw [isGreedyHammersleyMultisetInsertion_iff] at h; rw [isHammersleyMultisetInsertion_iff, h]
  rcases Multiset.exists_eraseMaxLt A x with ⟨heq, _⟩ | ⟨y, hy, hyx, _, heq⟩
  · exact Or.inl (by rw [heq])
  · exact Or.inr ⟨y, hy, hyx, by rw [heq]⟩

/-- Greedy Hammersley insertion into `A₁` and any valid Hammersley insertion into `A₂` preserve
`Multiset.DomLe`. -/
theorem dom_one_hammersley_insertion {α : Type*} [LinearOrder α] {k : ℕ} {x : α}
    {A₁ A₂ A₁' A₂' : Multiset α} (hdom : Multiset.DomLe A₁ A₂)
    (h₁ : IsGreedyHammersleyMultisetInsertion k x A₁ A₁')
    (h₂ : IsHammersleyMultisetInsertion k x A₂ A₂') : Multiset.DomLe A₁' A₂' := by
  rw [isGreedyHammersleyMultisetInsertion_iff] at h₁; rw [h₁]
  exact hdom.greedyHammersleyStep x k h₂

private theorem filter_ne_eq_sub_nsmul {α : Type*} [DecidableEq α] {A : Multiset α} {x : α}
    {m : ℕ} (hm : A.count x = m) : A.filter (· ≠ x) = A - m • {x} := by
  ext y; rw [Multiset.count_filter, Multiset.count_sub, Multiset.count_nsmul,
    Multiset.count_singleton]; by_cases hyx : y = x <;> simp [hyx, hm]
private theorem nsmul_singleton_le_of_count_eq {α : Type*} [DecidableEq α] {A : Multiset α}
    {x : α} {m : ℕ} (hm : A.count x = m) : m • ({x} : Multiset α) ≤ A := by
  rw [Multiset.le_iff_count]; intro y; rw [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hyx : y = x <;> simp [hyx, hm]

/-- Inserting `x` with multiplicity `k` into dominated multisets preserves `Multiset.DomLe`, and
deleting all occurrences of `x` from dominated multisets in which `x` has equal multiplicity `m`
preserves `Multiset.DomLe`. -/
theorem dom_two_insert_and_delete {α : Type*} [LinearOrder α] (k m : ℕ) (x : α)
    {A₁ A₂ : Multiset α} (hdom : Multiset.DomLe A₁ A₂) :
    Multiset.DomLe (A₁ + k • {x}) (A₂ + k • {x}) ∧
      (A₁.count x = m → A₂.count x = m →
        Multiset.DomLe (A₁.filter (· ≠ x)) (A₂.filter (· ≠ x))) := by
  refine ⟨hdom.add_nsmul x k, fun hm₁ hm₂ ↦ ?_⟩
  rw [filter_ne_eq_sub_nsmul hm₁, filter_ne_eq_sub_nsmul hm₂]
  exact hdom.sub_nsmul x m (nsmul_singleton_le_of_count_eq hm₁)
    (nsmul_singleton_le_of_count_eq hm₂)

/-- Predicate stating that `w` performs a greedy compatible-slot choice at vertex `⟨m, hm⟩`. -/
def IsGreedySignedStep {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) (hm : m < n) : Prop :=
  let i : Fin n := ⟨m, hm⟩
  (w.parentOf i = none ∧ ∀ pc ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), ¬ X pc.1 < X i) ∨
    ∃ pc₁ ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), w.parentOf i = some pc₁ ∧ X pc₁.1 < X i ∧
      ∀ pc ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), X pc.1 < X i → X pc.1 ≤ X pc₁.1
theorem isGreedySignedStep_iff {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForest.HeapForestParentMap k n) (m : ℕ) (hm : m < n) :
    IsGreedySignedStep X τ w m hm ↔ let i : Fin n := ⟨m, hm⟩
      (w.parentOf i = none ∧ ∀ pc ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), ¬ X pc.1 < X i) ∨
        ∃ pc₁ ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), w.parentOf i = some pc₁ ∧
          X pc₁.1 < X i ∧
          ∀ pc ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), X pc.1 < X i → X pc.1 ≤ X pc₁.1 := by
  rfl

private theorem map_finset_union_disjoint {α β : Type*} [DecidableEq α] {s t : Finset α}
    (hdisj : Disjoint s t) (f : α → β) : (s ∪ t).val.map f = s.val.map f + t.val.map f := by
  have hval : (s ∪ t).val = s.val + t.val := by
    ext a; rw [Multiset.count_add, Multiset.count_eq_of_nodup (s ∪ t).nodup,
      Multiset.count_eq_of_nodup s.nodup, Multiset.count_eq_of_nodup t.nodup]
    by_cases has : a ∈ s <;> by_cases hat : a ∈ t <;>
      first | exact absurd hat (Finset.disjoint_left.mp hdisj has) | simp [has, hat]
  rw [hval, Multiset.map_add]

private theorem map_finset_erase_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {a : α} (ha : a ∈ s) (f : α → β) :
    (s.erase a).val.map f = (s.val.map f).erase (f a) := by
  rw [Finset.erase_val]; conv_rhs => rw [← Multiset.cons_erase ha, Multiset.map_cons]; simp

/-- Prefix evolution of `HeapForest.signedSlotMultiset` from `m` to `m + 1` for any valid signed
heap forest `w`. -/
theorem signedSlotMultiset_step_eq {α : Type*} [DecidableEq α] {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForest.HeapForestParentMap k n}
    (hw : HeapForest.IsSignedHeapForestParentMap k r X τ w) (m : ℕ) (hm : m < n) :
    let i : Fin n := ⟨m, hm⟩
    HeapForest.signedSlotMultiset X τ w (m + 1) (τ i) =
        HeapForest.signedSlotMultiset X τ w m (τ i) + k • {X i} ∧
      ((w.parentOf i = none ∧ HeapForest.signedSlotMultiset X τ w (m + 1) (!(τ i)) =
            HeapForest.signedSlotMultiset X τ w m (!(τ i))) ∨
        ∃ pc₀ ∈ HeapForest.signedFreeSlots τ w m (!(τ i)), w.parentOf i = some pc₀ ∧
          r (X pc₀.1) (X i) ∧ HeapForest.signedSlotMultiset X τ w (m + 1) (!(τ i)) =
            (HeapForest.signedSlotMultiset X τ w m (!(τ i))).erase (X pc₀.1)) := by
  intro i
  let newS : Finset (Fin n × Fin k) := Finset.univ.image fun c : Fin k ↦ (i, c)
  have hnew_map : (newS.val.map fun pc ↦ X pc.1) = k • {X i} := by
    have hinj : Function.Injective (fun c : Fin k ↦ (i, c)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr
      ((Finset.univ : Finset (Fin k)).nodup.map hinj), Multiset.map_map]
    simp [Multiset.map_const', Multiset.nsmul_singleton]
  have hdisj : Disjoint (HeapForest.signedFreeSlots τ w m (τ i)) newS := by
    rw [Finset.disjoint_left]; intro pc h1 h2
    simp only [HeapForest.mem_signedFreeSlots, newS, Finset.mem_image, Finset.mem_univ,
      true_and] at h1 h2; rcases h2 with ⟨_, rfl⟩; exact Nat.lt_irrefl m h1.1
  have hsame : HeapForest.signedFreeSlots τ w (m + 1) (τ i) =
      HeapForest.signedFreeSlots τ w m (τ i) ∪ newS := by
    ext pc; simp only [HeapForest.mem_signedFreeSlots, Finset.mem_union, newS, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hp, hτ, hfree⟩ ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact Or.inl ⟨hlt, hτ, fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj)⟩
      · exact Or.inr ⟨pc.2, Prod.ext (Fin.ext heq.symm) rfl⟩
    · rintro (⟨hlt, hτ, hfree⟩ | ⟨c, rfl⟩)
      · refine ⟨Nat.lt_succ_of_lt hlt, hτ, fun j hj hpar ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · exact hfree j hjlt hpar
        · obtain rfl : j = i := Fin.ext hjeq; exact absurd (hw.sign_eq_not hpar) (by simp [hτ])
      · exact ⟨Nat.lt_succ_self m, rfl, fun j _ hpar ↦ by
          have := hw.toHeapForest.parent_lt hpar; dsimp [i] at this; omega⟩
  refine ⟨by rw [HeapForest.signedSlotMultiset_def, hsame, map_finset_union_disjoint hdisj,
      ← HeapForest.signedSlotMultiset_def, hnew_map], ?_⟩
  cases hpar : w.parentOf i with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    suffices hopp : HeapForest.signedFreeSlots τ w (m + 1) (!(τ i)) =
        HeapForest.signedFreeSlots τ w m (!(τ i)) by
      rw [HeapForest.signedSlotMultiset_def, hopp, ← HeapForest.signedSlotMultiset_def]
    ext pc; simp only [HeapForest.mem_signedFreeSlots]
    refine ⟨fun ⟨hp, hτ, hfree⟩ ↦ ?_, fun ⟨hlt, hτ, hfree⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hτ, ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact ⟨hlt, hτ, fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj)⟩
      · have hpc : pc.1 = i := Fin.ext heq; rw [hpc] at hτ; simp at hτ
    · intro j hj hjpar; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact hfree j hjlt hjpar
      · obtain rfl : j = i := Fin.ext hjeq; simp [hpar] at hjpar
  | some pc₀ =>
    have hτ₀ : τ pc₀.1 = !(τ i) := by
      have hs := hw.sign_eq_not hpar; cases h1 : τ pc₀.1 <;> simp [hs, h1]
    have hmem₀ : pc₀ ∈ HeapForest.signedFreeSlots τ w m (!(τ i)) :=
      HeapForest.mem_signedFreeSlots.mpr ⟨hw.toHeapForest.parent_lt hpar, hτ₀, fun j hj hjpar ↦ by
        have hji := hw.toHeapForest.inj_of_some hjpar hpar; subst hji; exact Nat.lt_irrefl m hj⟩
    refine Or.inr ⟨pc₀, hmem₀, rfl, hw.toHeapForest.parent_rel hpar, ?_⟩
    suffices hopp : HeapForest.signedFreeSlots τ w (m + 1) (!(τ i)) =
        (HeapForest.signedFreeSlots τ w m (!(τ i))).erase pc₀ by
      rw [HeapForest.signedSlotMultiset_def, hopp, map_finset_erase_of_mem hmem₀,
        ← HeapForest.signedSlotMultiset_def]
    ext pc; simp only [HeapForest.mem_signedFreeSlots, Finset.mem_erase]
    refine ⟨fun ⟨hp, hτ, hfree⟩ ↦ ?_, fun ⟨hne, hlt, hτ, hfree⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hτ, ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact ⟨fun hpc ↦ hfree i (Nat.lt_succ_self m) (hpc ▸ hpar), hlt, hτ,
          fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj)⟩
      · have hpc : pc.1 = i := Fin.ext heq; rw [hpc] at hτ; simp at hτ
    · intro j hj hjpar; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact hfree j hjlt hjpar
      · obtain rfl : j = i := Fin.ext hjeq; exact hne (Option.some.inj (hjpar.symm.trans hpar))

theorem signedSlotMultiset_opp_of_isGreedySignedStep {α : Type*} [LinearOrder α] {k n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForest.HeapForestParentMap k n}
    (hw : HeapForest.IsSignedHeapForestParentMap k (· < ·) X τ w) {m : ℕ} (hm : m < n)
    (hg : IsGreedySignedStep X τ w m hm) :
    let i : Fin n := ⟨m, hm⟩
    HeapForest.signedSlotMultiset X τ w (m + 1) (!(τ i)) =
      (HeapForest.signedSlotMultiset X τ w m (!(τ i))).eraseMaxLt (X i) := by
  intro i; obtain ⟨_, hopp⟩ := signedSlotMultiset_step_eq X τ hw m hm
  rw [isGreedySignedStep_iff] at hg
  rcases hg with ⟨hnone, hno⟩ | ⟨pc₁, hmem₁, hsome, hlt₁, hmax₁⟩
  · rcases hopp with ⟨_, heq⟩ | ⟨_, _, hpar, _⟩
    · rw [heq]; symm; refine Multiset.eraseMaxLt_of_not_exists fun ⟨z, hz, hzx⟩ ↦ ?_
      rw [HeapForest.signedSlotMultiset_def, Multiset.mem_map] at hz
      rcases hz with ⟨pc, hpc, rfl⟩; exact hno pc hpc hzx
    · simp [hnone] at hpar
  · rcases hopp with ⟨hpar, _⟩ | ⟨pc₀, _, hpar, _, heq⟩
    · simp [hsome] at hpar
    · obtain rfl : pc₀ = pc₁ := Option.some.inj (hpar.symm.trans hsome); rw [heq]; symm
      refine Multiset.eraseMaxLt_eq_erase
        (by rw [HeapForest.signedSlotMultiset_def]; exact Multiset.mem_map.mpr ⟨pc₀, hmem₁, rfl⟩)
        hlt₁ fun z hz hzx ↦ ?_
      rw [HeapForest.signedSlotMultiset_def, Multiset.mem_map] at hz
      rcases hz with ⟨pc, hpc, rfl⟩; exact hmax₁ pc hpc hzx

/-- Inserting `X ⟨m, hm⟩` greedily into `w₁` and at any compatible slot in `w₂` preserves
`ForestDominates` from step `m` to step `m + 1`. -/
theorem dom_forest_greedy_step {α : Type*} [LinearOrder α] {k n : ℕ} {X : Fin n → α}
    {τ : Fin n → Bool} {w₁ w₂ : HeapForest.HeapForestParentMap k n}
    (hw₁ : HeapForest.IsSignedHeapForestParentMap k (· < ·) X τ w₁)
    (hw₂ : HeapForest.IsSignedHeapForestParentMap k (· < ·) X τ w₂)
    {m : ℕ} (hm : m < n) (hdom : ForestDominates X τ w₁ w₂ m)
    (hg₁ : IsGreedySignedStep X τ w₁ m hm) : ForestDominates X τ w₁ w₂ (m + 1) := by
  let i : Fin n := ⟨m, hm⟩; rw [forestDominates_iff_domLe] at hdom ⊢; intro b
  obtain ⟨hsame₁, _⟩ := signedSlotMultiset_step_eq X τ hw₁ m hm
  obtain ⟨hsame₂, hopp₂⟩ := signedSlotMultiset_step_eq X τ hw₂ m hm
  rcases Bool.eq_or_eq_not b (τ i) with rfl | rfl
  · rw [hsame₁, hsame₂]; exact (dom_two_insert_and_delete k 0 (X i) (hdom (τ i))).1
  · rw [signedSlotMultiset_opp_of_isGreedySignedStep X τ hw₁ hm hg₁]
    refine (hdom (!(τ i))).erase_max_lt_of_erase_lt (X i) ?_
    rcases hopp₂ with ⟨_, heq₂⟩ | ⟨pc₀, hmem₀, _, hlt₀, heq₂⟩
    · exact Or.inl heq₂
    · exact Or.inr ⟨X pc₀.1, (by
        rw [HeapForest.signedSlotMultiset_def]; exact Multiset.mem_map.mpr ⟨pc₀, hmem₀, rfl⟩),
        hlt₀, heq₂⟩
/-- Algorithm `GREEDY` constructs a valid signed `k`-ary min-heap forest on `σ : SignedPerm n`. -/
theorem greedySignedPermForest_isSignedHeapForest (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    HeapForest.IsSignedHeapForestParentMap k (· < ·) (fun i ↦ σ.perm i) σ.sign
      (greedySignedPermForest k σ) := by
  exact HeapForest.isSignedHeapForestParentMap_greedySignedHeapParentMap k true
    (fun i ↦ σ.perm i) σ.sign
/-- At every prefix step `m ≤ n`, `greedySignedPermForest k σ` signature-dominates every valid
signed `k`-ary min-heap forest `w` on `σ`. -/
theorem forestDominates_greedySignedPermForest (k : ℕ) {n : ℕ} (σ : SignedPerm n)
    {w : HeapForest.HeapForestParentMap k n}
    (hw : HeapForest.IsSignedHeapForestParentMap k (· < ·) (fun i ↦ σ.perm i) σ.sign w)
    {m : ℕ} (hm : m ≤ n) :
    ForestDominates (fun i ↦ σ.perm i) σ.sign (greedySignedPermForest k σ) w m := by
  rw [forestDominates_iff_domLe, greedySignedPermForest_apply]
  exact HeapForest.domLe_signedSlotMultiset_greedySignedHeapParentMap k true
    (fun i ↦ σ.perm i) σ.sign hw m hm
/-- Optimality of algorithm `GREEDY` among all valid signed `k`-ary min-heap forests for `σ`. -/
theorem greedySignedPermForest_optimal (k : ℕ) {n : ℕ} (σ : SignedPerm n)
    {w : HeapForest.HeapForestParentMap k n}
    (hw : HeapForest.IsSignedHeapForestParentMap k (· < ·) (fun i ↦ σ.perm i) σ.sign w) :
    (greedySignedPermForest k σ).treeCount ≤ w.treeCount := by
  exact HeapForest.treeCount_greedySignedHeapParentMap_le k true hw
@[grind =] theorem signedPermArityHeapNumber_eq_greedy_treeCount (k : ℕ) {n : ℕ}
    (σ : SignedPerm n) :
    signedPermArityHeapNumber k σ = (greedySignedPermForest k σ).treeCount := by
  exact HeapForest.signedHeapNumber_lt_eq_treeCount_greedy k (fun i ↦ σ.perm i) σ.sign
@[grind =] theorem signedPermHeapNumber_eq_greedy_treeCount {n : ℕ} (σ : SignedPerm n) :
    signedPermHeapNumber σ = (greedySignedPermForest 2 σ).treeCount := by
  exact signedPermArityHeapNumber_eq_greedy_treeCount 2 σ
theorem isSignedPermLeArityHeapable_iff_greedy_treeCount_le (k m : ℕ) {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermLeArityHeapable k m σ ↔ (greedySignedPermForest k σ).treeCount ≤ m := by
  exact HeapForest.isSignedLeKHeapable_iff_treeCount_greedy_le k true m (fun i ↦ σ.perm i) σ.sign
/-- Algorithm `GREEDY` decides binary heapability of any signed permutation `σ : SignedPerm n`. -/
theorem isSignedPermHeapable_iff_greedy_treeCount_le_one {n : ℕ} (σ : SignedPerm n) :
    IsSignedPermHeapable σ ↔ (greedySignedPermForest 2 σ).treeCount ≤ 1 := by
  exact isSignedPermLeArityHeapable_iff_greedy_treeCount_le 2 1 σ

/-! ### Genuine-carrier errata counterexamples -/

/-- Literal non-decreasing signature domination (`· ≤ ·` sort) on signed heap forests. -/
def AscForestDominates {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w₁ w₂ : HeapForest.HeapForestParentMap k n) (m : ℕ) : Prop :=
  SignatureDominates ((HeapForest.signedSlotMultiset X τ w₁ m true).sort (· ≤ ·))
      ((HeapForest.signedSlotMultiset X τ w₂ m true).sort (· ≤ ·)) ∧
    SignatureDominates ((HeapForest.signedSlotMultiset X τ w₁ m false).sort (· ≤ ·))
      ((HeapForest.signedSlotMultiset X τ w₂ m false).sort (· ≤ ·))
/-- Literal non-decreasing multiset signature domination (`· ≤ ·` sort). -/
def AscMultisetDominates {α : Type*} [LinearOrder α] (A₁ A₂ : Multiset α) : Prop :=
  SignatureDominates (A₁.sort (· ≤ ·)) (A₂.sort (· ≤ ·))
/-- Literal max-heap-direction Hammersley multiset insertion (erasing some `y > x`). -/
def IsMaxDirHammersleyInsertion {α : Type*} [LinearOrder α] (k : ℕ) (x : α)
    (A A' : Multiset α) : Prop := A' = A + k • {x} ∨ ∃ y ∈ A, x < y ∧ A' = A.erase y + k • {x}
/-- Literal greedy max-heap-direction Hammersley multiset insertion (erasing smallest `y > x`). -/
def IsGreedyMaxDirHammersleyInsertion {α : Type*} [LinearOrder α] (k : ℕ) (x : α)
    (A A' : Multiset α) : Prop := (A' = A + k • {x} ∧ ∀ y ∈ A, ¬ x < y) ∨
      ∃ y ∈ A, x < y ∧ (∀ z ∈ A, x < z → y ≤ z) ∧ A' = A.erase y + k • {x}
private theorem eq_of_perm_of_pairwise_le {α : Type*} [LinearOrder α] {L₁ L₂ : List α}
    (hp : List.Perm L₁ L₂) (h₁ : L₁.Pairwise (· ≤ ·)) (h₂ : L₂.Pairwise (· ≤ ·)) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact hp.nil_eq
  | cons a xs ih =>
    rcases L₂ with _ | ⟨b, ys⟩
    · exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a xs)
    · rw [List.pairwise_cons] at h₁ h₂
      obtain rfl : a = b := le_antisymm
        ((List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim (fun e ↦ e.ge) (h₁.1 b))
        ((List.mem_cons.mp (hp.subset List.mem_cons_self)).elim (fun e ↦ e.ge) (h₂.1 a))
      exact congrArg (a :: ·) (ih hp.cons_inv h₁.2 h₂.2)

private theorem sort_le_eq_of_coe_eq {α : Type*} [LinearOrder α] {A : Multiset α} {L : List α}
    (hcoe : (L : Multiset α) = A) (hpw : L.Pairwise (· ≤ ·)) : A.sort (· ≤ ·) = L :=
  eq_of_perm_of_pairwise_le (Multiset.coe_eq_coe.mp ((A.sort_eq (· ≤ ·)).trans hcoe.symm))
    (A.pairwise_sort (· ≤ ·)) hpw

private theorem signatureDominates_of_bool {α : Type*} [LE α] [DecidableLE α] {s₁ s₂ : List α}
    (h : (decide (s₁.length ≤ s₂.length) && (List.finRange s₁.length).all fun i ↦
        if h₂ : i.val < s₂.length then decide (s₁[i.val] ≤ s₂[i.val]) else false) = true) :
    SignatureDominates s₁ s₂ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at h; exact ⟨h.1, fun i h₁ h₂ ↦ by simpa [h₂] using h.2 ⟨i, h₁⟩⟩

private theorem count_signedSlotMultiset_id {k n : ℕ} (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) (b : Bool) (x : Fin n) :
    (HeapForest.signedSlotMultiset (fun i : Fin n ↦ i) τ w m b).count x =
      if x.val < m ∧ τ x = b then (List.finRange k).countP fun c ↦
        (List.finRange n).all fun j ↦ decide (m ≤ j.val) || (w.parentOf j != some (x, c))
      else 0 := by
  rw [HeapForest.signedSlotMultiset_def, Multiset.count_map]
  change ((HeapForest.signedFreeSlots τ w m b).filter fun pc ↦ x = pc.1).card = _
  split_ifs with hx
  · have hbij : ((HeapForest.signedFreeSlots τ w m b).filter fun pc ↦ x = pc.1) =
        (Finset.univ.filter fun c : Fin k ↦
          ∀ j : Fin n, j.val < m → w.parentOf j ≠ some (x, c)).image (fun c ↦ (x, c)) := by
      ext ⟨p, c⟩; simp only [Finset.mem_filter, HeapForest.mem_signedFreeSlots, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, _, hf⟩, hxp⟩ ↦ ⟨c, fun j hj ↦ hxp ▸ hf j hj, hxp, rfl⟩,
        fun ⟨_, hf, hxp, hcc⟩ ↦ ⟨⟨hxp ▸ hx.1, hxp ▸ hx.2, fun j hj ↦ hxp ▸ hcc ▸ hf j hj⟩, hxp⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    change (Multiset.filter (fun c : Fin k ↦ ∀ j : Fin n, j.val < m → w.parentOf j ≠ some (x, c))
      ↑(List.finRange k)).card = _
    rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]
    congr 1; funext c; rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      decide_eq_true_eq, bne_iff_ne]
    exact ⟨fun h j ↦ if hmj : m ≤ j.val then Or.inl hmj else Or.inr (h j (by omega)),
      fun h j hj ↦ (h j).resolve_left (by omega)⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro pc hpc hxp; subst hxp
    exact hx ⟨(HeapForest.mem_signedFreeSlots.mp hpc).1,
      (HeapForest.mem_signedFreeSlots.mp hpc).2.1⟩

/-- Counterexample on `SignedPerm 4` (`σ = ⟨1, ![true, true, false, true]⟩`, `k = 2`) showing that
non-decreasing (`· ≤ ·`) prefix signature domination holds at step `3` between `GREEDY` and a valid
binary signed heap forest `w₂`, yet fails at step `4`, while repaired `ForestDominates` holds. -/
theorem ascSignatureDomination_forest_counterexample :
    let σ : SignedPerm 4 := ⟨1, ![true, true, false, true]⟩
    let w₁ := greedySignedPermForest 2 σ
    let w₂ : HeapForest.HeapForestParentMap 2 4 := { parentOf := ![none, none, none, some (2, 0)] }
    HeapForest.IsSignedHeapForestParentMap 2 (· < ·) (fun i ↦ σ.perm i) σ.sign w₁ ∧
      HeapForest.IsSignedHeapForestParentMap 2 (· < ·) (fun i ↦ σ.perm i) σ.sign w₂ ∧
      IsGreedySignedStep (fun i ↦ σ.perm i) σ.sign w₁ 3 (by omega) ∧
      AscForestDominates (fun i ↦ σ.perm i) σ.sign w₁ w₂ 3 ∧
      ¬ AscForestDominates (fun i ↦ σ.perm i) σ.sign w₁ w₂ 4 ∧
      ForestDominates (fun i ↦ σ.perm i) σ.sign w₁ w₂ 4 := by
  intro σ w₁ w₂; have hw₁ := greedySignedPermForest_isSignedHeapForest 2 σ
  have hw₂ : HeapForest.IsSignedHeapForestParentMap 2 (· < ·) (fun i ↦ σ.perm i) σ.sign w₂ :=
    ⟨⟨fun i p c hpc ↦ by fin_cases i <;> fin_cases p <;> fin_cases c <;> revert hpc <;> decide,
      fun i j _ hi hj ↦ by fin_cases i <;> fin_cases j <;> simp [w₂] at hi hj ⊢⟩,
     fun i p c hpc ↦ by fin_cases i <;> fin_cases p <;> fin_cases c <;> revert hpc <;> decide⟩
  have hg₁ : IsGreedySignedStep (fun i ↦ σ.perm i) σ.sign w₁ 3 (by omega) := by
    rw [isGreedySignedStep_iff]; right
    refine ⟨(2, 0), HeapForest.mem_signedFreeSlots.mpr ⟨by decide, by decide, fun j hj ↦ by
      fin_cases j <;> [decide; decide; decide; simp at hj]⟩,
      by decide, by decide, fun ⟨p, _⟩ hpc _ ↦ ?_⟩
    have hps := (HeapForest.mem_signedFreeSlots.mp hpc).2.1
    have hplt := (HeapForest.mem_signedFreeSlots.mp hpc).1
    fin_cases p <;> [simp [σ] at hps; simp [σ] at hps; simp [σ]; simp at hplt]
  have hsort : ∀ (w : HeapForest.HeapForestParentMap 2 4) (m : ℕ) (b : Bool) (L : List (Fin 4)),
      L.Pairwise (· ≤ ·) → (∀ x : Fin 4, L.count x = if x.val < m ∧ σ.sign x = b then
        (List.finRange 2).countP fun c ↦
          (List.finRange 4).all fun j ↦ decide (m ≤ j.val) || (w.parentOf j != some (x, c))
        else 0) →
      (HeapForest.signedSlotMultiset (fun i ↦ σ.perm i) σ.sign w m b).sort (· ≤ ·) = L :=
    fun w m b L hpw hcnt ↦ sort_le_eq_of_coe_eq (by
      ext x; rw [Multiset.coe_count, hcnt x]
      exact (count_signedSlotMultiset_id σ.sign w m b x).symm) hpw
  have hasc3 : AscForestDominates (fun i ↦ σ.perm i) σ.sign w₁ w₂ 3 := by
    dsimp [AscForestDominates]
    rw [hsort w₁ 3 true [0, 0, 1] (by decide) (fun x ↦ by fin_cases x <;> decide),
      hsort w₂ 3 true [0, 0, 1, 1] (by decide) (fun x ↦ by fin_cases x <;> decide),
      hsort w₁ 3 false [2, 2] (by decide) (fun x ↦ by fin_cases x <;> decide),
      hsort w₂ 3 false [2, 2] (by decide) (fun x ↦ by fin_cases x <;> decide)]
    exact ⟨signatureDominates_of_bool (by decide), signatureDominates_of_bool (by decide)⟩
  have hnot_asc4 : ¬ AscForestDominates (fun i ↦ σ.perm i) σ.sign w₁ w₂ 4 := fun h ↦ by
    dsimp [AscForestDominates, SignatureDominates] at h
    rw [hsort w₁ 4 true [0, 0, 1, 3, 3] (by decide) (fun x ↦ by fin_cases x <;> decide),
      hsort w₂ 4 true [0, 0, 1, 1, 3, 3] (by decide) (fun x ↦ by fin_cases x <;> decide)] at h
    have hidx := h.1.2 3 (by decide) (by decide); simp at hidx
  exact ⟨hw₁, hw₂, hg₁, hasc3, hnot_asc4,
    forestDominates_greedySignedPermForest 2 σ hw₂ (le_rfl : 4 ≤ 4)⟩

private theorem isKMultiset_one_singleton (a : ℤ) : IsKMultiset 1 ({a} : Multiset ℤ) :=
  fun z ↦ by simp only [Multiset.count_singleton]; split_ifs <;> omega

/-- Counterexample on integer `1`-multisets (`A₁ = {1}`, `A₂ = {1, 2}`, `x = 3`, `k = 1`) refuting
the insertion clause of multiset domination under non-decreasing (`· ≤ ·`) sort. -/
theorem ascMultisetDomination_dom2_counterexample :
    let A₁ : Multiset ℤ := {1}; let A₂ : Multiset ℤ := {1, 2}; let x : ℤ := 3
    IsKMultiset 1 A₁ ∧ IsKMultiset 1 A₂ ∧ x ∉ A₁ ∧ x ∉ A₂ ∧
      AscMultisetDominates A₁ A₂ ∧ ¬ AscMultisetDominates (A₁ + 1 • {x}) (A₂ + 1 • {x}) := by
  intro A₁ A₂ x
  have hk₂ : IsKMultiset 1 A₂ := fun z ↦ by
    change Multiset.count z (1 ::ₘ {2}) ≤ 1
    rw [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  have hasc : AscMultisetDominates A₁ A₂ := by
    dsimp [AscMultisetDominates]
    rw [sort_le_eq_of_coe_eq (A := A₁) (L := [1]) rfl (by decide),
      sort_le_eq_of_coe_eq (A := A₂) (L := [1, 2]) rfl (by decide)]
    exact signatureDominates_of_bool (by decide)
  have hnot : ¬ AscMultisetDominates (A₁ + 1 • {x}) (A₂ + 1 • {x}) := fun h ↦ by
    have hs₁ : (A₁ + 1 • {x}).sort (· ≤ ·) = [1, 3] :=
      sort_le_eq_of_coe_eq (by simp [A₁, x]; rfl) (by decide)
    have hs₂ : (A₂ + 1 • {x}).sort (· ≤ ·) = [1, 2, 3] := sort_le_eq_of_coe_eq
      (by dsimp [A₂, x]; simp only [one_nsmul]; exact (Multiset.cons_add 1 {2} {3}).symm)
      (by decide)
    dsimp [AscMultisetDominates, SignatureDominates] at h; rw [hs₁, hs₂] at h
    have hidx := h.2 1 (by decide) (by decide); simp at hidx
  exact ⟨isKMultiset_one_singleton 1, hk₂, by decide, by decide, hasc, hnot⟩

/-- Counterexample on integer `1`-multisets (`A₁ = {1}`, `A₂ = {3}`, `x = 2`, `k = 1`) refuting
greedy Hammersley domination when deleting the smallest `y > x`. -/
theorem maxHeapDirection_dom1_counterexample :
    let A₁ : Multiset ℤ := {1}; let A₂ : Multiset ℤ := {3}
    let A₁' : Multiset ℤ := {1, 2}; let A₂' : Multiset ℤ := {2}
    IsKMultiset 1 A₁ ∧ IsKMultiset 1 A₂ ∧ (2 : ℤ) ∉ A₁ ∧ (2 : ℤ) ∉ A₂ ∧
      Multiset.DomLe A₁ A₂ ∧ AscMultisetDominates A₁ A₂ ∧
      IsGreedyMaxDirHammersleyInsertion 1 2 A₁ A₁' ∧
      IsMaxDirHammersleyInsertion 1 2 A₂ A₂' ∧
      ¬ Multiset.DomLe A₁' A₂' ∧ ¬ AscMultisetDominates A₁' A₂' := by
  intro A₁ A₂ A₁' A₂'
  have hdom : Multiset.DomLe A₁ A₂ := ⟨by decide, fun t ↦ by
    simp only [A₁, A₂, Multiset.gtCount_singleton]; split_ifs <;> omega⟩
  have hasc : AscMultisetDominates A₁ A₂ := by
    dsimp [AscMultisetDominates]
    rw [sort_le_eq_of_coe_eq (A := A₁) (L := [1]) rfl (by decide),
      sort_le_eq_of_coe_eq (A := A₂) (L := [3]) rfl (by decide)]
    exact signatureDominates_of_bool (by decide)
  exact ⟨isKMultiset_one_singleton 1, isKMultiset_one_singleton 3, by decide, by decide, hdom, hasc,
    Or.inl ⟨by simp [A₁, A₁'], fun y hy ↦ by simp [A₁] at hy; omega⟩,
    Or.inr ⟨3, by simp [A₂], by omega, by simp [A₂, A₂']⟩,
    fun h ↦ by have hc := h.1; simp [A₁', A₂'] at hc,
    fun h ↦ by have hc := h.1; simp [A₁', A₂'] at hc⟩

end Papers.arxiv_2405_14275
