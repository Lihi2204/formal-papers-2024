module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Leo Douhovnikoff, "Diametric
   problem for permutations with the Ulam metric (optimal anticodes)", arXiv:2403.02276,
   https://arxiv.org/abs/2403.02276, DOI: https://doi.org/10.1016/j.jcta.2024.106002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeletionDistance

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Ulam Deletion Anticodes, Cylinders, and Basic Monotonicity

This module formalizes the foundational definitions, cylinder constructions, ball bounds,
monotonicity inequalities, codiameter limit reformulation, and boundary sharpness witnesses
for the diametric (optimal anticode) problem on `Equiv.Perm (Fin n)` under the symbol-deletion
(Ulam) metric `Equiv.Perm.delDist`.

## Main declarations

- **Deletion-metric anticodes, maximum anticode size $f_k(n)$, and finite-set deletion diameter**:
  - `IsDelAnticode`, `delAnticodes`, `maxDelAnticodeCard`:
    `k`-anticodes in `Equiv.Perm (Fin n)` and the extremal size $f_k(n)$.
  - `delDiam`, `delDiam_le_iff`, `exists_mem_delDist_eq_delDiam`: finite-set deletion diameter and
    its equivalence with `IsDelAnticode`.
- **Deletion balls and ball intersections**:
  - `delBall`, `delBallInter`, `delBallInter_eq_inter`, `subset_delBall_of_isDelAnticode`,
    `subset_delBallInter_of_isDelAnticode`: closed deletion balls and two-center ball intersections
    containing bounded-diameter families.
- **Deletion cylinders and crude ball upper bounds**:
  - `delCylinder`, `card_delCylinder`, `isDelAnticode_delCylinder`, `delDiam_delCylinder`,
    `delDiam_delCylinder_of_card_lt`: projection cylinders
    $\{\gamma \in \mathfrak{S}_n : \gamma - A = \alpha - A\}$ of cardinality
    `Nat.descFactorial n A.card` and exact diameter `min A.card (n - 1)`.
  - `descFactorial_le_maxDelAnticodeCard`, `card_delBall_le`,
    `maxDelAnticodeCard_le_descFactorial_mul_choose`: cylinder lower bound and union-bound ball
    upper bound $n^{\underline{k}} \le f_k(n) \le n^{\underline{k}} \binom{n}{k}$.
- **Monotonicity, tensoring contraction, codiameter limits, and open conjectures**:
  - `contractLast`, `contractLastEquiv`, `extendLast`:
    order-preserving contraction deleting `Fin.last n` and isometric fixed-last-symbol extension.
  - `maxDelAnticodeCard_mono_right`, `maxDelAnticodeCard_le_succ_right`,
    `maxDelAnticodeCard_le_succ_left`, `maxDelAnticodeCard_mono_left`,
    `mul_maxDelAnticodeCard_le_succ_succ`: basic monotonicity and $(n+1)$-fold tensoring bounds on
    $f_k(n)$.
  - `normalizedCodiamAnticode`, `normalizedCodiamAnticode_le_succ`,
    `monoOn_normalizedCodiamAnticode`, `exists_tendsto_normalizedCodiamAnticode`: monotonicity and
    convergence of $f_{n-L}(n) / n!$ on $[L, \infty)$.
  - `DelAnticodeUpperConjecture`, `DelAnticodeConjecture`, `DelAnticodeLimitConjecture`,
    `delAnticodeUpperConjecture_iff_limit`: `Prop` formulations under standard Lean axioms of the
    optimal-anticode conjecture and equivalence of its upper bound with
    $\lim_{n \to \infty} f_{n-L}(n) / n! \le 1 / L!$.
- **Concrete `[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)`**:
  - `isDelAnticode_delCylinder_singleton_fin3`, `not_isDelAnticode_univ_fin3_one`,
    `delDiam_delCylinder_univ_fin3`, `altPerm3Anticode`,
    `not_exists_delCylinder_eq_altPerm3Anticode`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (lines 66–155):
- Main Question (`main.tex:77-79`) ↔ `IsDelAnticode`, `delAnticodes`, `maxDelAnticodeCard`,
  `delDiam`.
- `\label{example:best}` (`main.tex:83-87`) ↔ `delCylinder`, `card_delCylinder`,
  `delDiam_delCylinder`, `delDiam_delCylinder_of_card_lt`, `descFactorial_le_maxDelAnticodeCard`.
- `\label{conjecture:upper bound}` (`main.tex:89-91, 142`) ↔
  `DelAnticodeUpperConjecture`, `DelAnticodeConjecture`, `DelAnticodeLimitConjecture`,
  `delAnticodeUpperConjecture_iff_limit`.
- Ball union bound (`main.tex:98-101, 113-118`) ↔ `delBall`, `delBallInter`, `card_delBall_le`,
  `maxDelAnticodeCard_le_descFactorial_mul_choose`.
- `\label{proposition:basic properties}` (`main.tex:130-142`) ↔
  `maxDelAnticodeCard_le_succ_right`, `maxDelAnticodeCard_le_succ_left`,
  `mul_maxDelAnticodeCard_le_succ_succ`, `normalizedCodiamAnticode_le_succ`,
  `exists_tendsto_normalizedCodiamAnticode`.

## Formalization Notes

- `\label{example:best}` (`main.tex:83-85`) states without restriction on $|A|$ that for
  $A \subseteq \{1, \ldots, n\}$ and $\alpha \in \mathfrak{S}_n$, the cylinder
  $\{\gamma \in \mathfrak{S}_n : \gamma - A = \alpha - A\}$ has diameter $|A|$. When $|A| = n$
  and $n \ge 1$ ($A = \mathrm{Finset.univ}$), every permutation satisfies
  $\gamma - A = [] = \alpha - A$, so the cylinder is all of $\mathfrak{S}_n$, whose deletion
  diameter is $n - 1 < n = |A|$ (since any two permutations share a common subsequence of length
  at least $1$). A compiling nontrivial counterexample on `Equiv.Perm (Fin 3)` is proved in
  `delDiam_delCylinder_univ_fin3`, and the exact formula `min A.card (n - 1)` valid for all $n$ and
  $A$ (along with the sharp equality `A.card` for `A.card < n`) is proved in `delDiam_delCylinder`
  and `delDiam_delCylinder_of_card_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2403_02276

open Equiv.Perm

section AnticodesAndDiameter

/-- A finite family `F` of permutations of `Fin n` is a `k`-anticode under the symbol-deletion
(Ulam) metric if every pair of permutations `α, β ∈ F` satisfies `α.delDist β ≤ k`. -/
def IsDelAnticode (n k : ℕ) (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ ⦃α⦄, α ∈ F → ∀ ⦃β⦄, β ∈ F → α.delDist β ≤ k

lemma isDelAnticode_def (n k : ℕ) (F : Finset (Equiv.Perm (Fin n))) :
    IsDelAnticode n k F = ∀ ⦃α⦄, α ∈ F → ∀ ⦃β⦄, β ∈ F → α.delDist β ≤ k := rfl

theorem isDelAnticode_iff {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))} :
    IsDelAnticode n k F ↔ ∀ α ∈ F, ∀ β ∈ F, α.delDist β ≤ k := Iff.rfl

/-- Decidability of `IsDelAnticode` on finite permutation families. -/
noncomputable instance instDecidablePredIsDelAnticode (n k : ℕ) :
    DecidablePred (IsDelAnticode n k) :=
  fun F ↦ decidable_of_iff (∀ α ∈ F, ∀ β ∈ F, α.delDist β ≤ k) isDelAnticode_iff.symm

@[simp] theorem isDelAnticode_empty (n k : ℕ) :
    IsDelAnticode n k (∅ : Finset (Equiv.Perm (Fin n))) :=
  fun α hα ↦ False.elim (Finset.notMem_empty α hα)

@[simp] theorem isDelAnticode_singleton (n k : ℕ) (α : Equiv.Perm (Fin n)) :
    IsDelAnticode n k ({α} : Finset (Equiv.Perm (Fin n))) := by
  intro x hx y hy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, delDist_self]
  exact Nat.zero_le k

/-- Subfamilies of a `k`-anticode are `k`-anticodes. -/
theorem IsDelAnticode.subset {n k : ℕ} {F G : Finset (Equiv.Perm (Fin n))}
    (hG : IsDelAnticode n k G) (hFG : F ⊆ G) : IsDelAnticode n k F :=
  fun _ hα _ hβ ↦ hG (hFG hα) (hFG hβ)

/-- Monotonicity of `IsDelAnticode` in the diameter bound `k`. -/
theorem IsDelAnticode.mono_right {n k₁ k₂ : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (hF : IsDelAnticode n k₁ F) (hk : k₁ ≤ k₂) : IsDelAnticode n k₂ F :=
  fun _ hα _ hβ ↦ (hF hα hβ).trans hk

/-- Whenever `n - 1 ≤ k`, the full symmetric group `Finset.univ` is a `k`-anticode. -/
theorem isDelAnticode_univ_of_sub_one_le {n k : ℕ} (hk : n - 1 ≤ k) :
    IsDelAnticode n k (Finset.univ : Finset (Equiv.Perm (Fin n))) :=
  fun α _ β _ ↦ (delDist_le_sub_one α β).trans hk

/-- The finite collection of all `k`-anticodes in `Equiv.Perm (Fin n)`. -/
noncomputable def delAnticodes (n k : ℕ) : Finset (Finset (Equiv.Perm (Fin n))) :=
  Finset.univ.powerset.filter (IsDelAnticode n k)

lemma delAnticodes_def (n k : ℕ) :
    delAnticodes n k = Finset.univ.powerset.filter (IsDelAnticode n k) := rfl

@[simp, grind =] theorem mem_delAnticodes {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))} :
    F ∈ delAnticodes n k ↔ IsDelAnticode n k F := by
  simp [delAnticodes_def]

/-- The empty family belongs to `delAnticodes n k`. -/
theorem empty_mem_delAnticodes (n k : ℕ) :
    (∅ : Finset (Equiv.Perm (Fin n))) ∈ delAnticodes n k :=
  mem_delAnticodes.mpr (isDelAnticode_empty n k)

/-- The collection `delAnticodes n k` is always nonempty. -/
theorem delAnticodes_nonempty (n k : ℕ) : (delAnticodes n k).Nonempty :=
  ⟨∅, empty_mem_delAnticodes n k⟩

/-- Maximum cardinality $f_k(n)$ of a `k`-anticode in `Equiv.Perm (Fin n)`. -/
noncomputable def maxDelAnticodeCard (n k : ℕ) : ℕ :=
  (delAnticodes n k).sup Finset.card

lemma maxDelAnticodeCard_def (n k : ℕ) :
    maxDelAnticodeCard n k = (delAnticodes n k).sup Finset.card := rfl

/-- Every `k`-anticode in `Equiv.Perm (Fin n)` has cardinality at most
`maxDelAnticodeCard n k`. -/
theorem IsDelAnticode.card_le_maxDelAnticodeCard {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (hF : IsDelAnticode n k F) : F.card ≤ maxDelAnticodeCard n k :=
  Finset.le_sup (f := Finset.card) (mem_delAnticodes.mpr hF)

/-- Existence of an extremal `k`-anticode in `Equiv.Perm (Fin n)` attaining
`maxDelAnticodeCard n k`. -/
theorem exists_isDelAnticode_card_eq_maxDelAnticodeCard (n k : ℕ) :
    ∃ F : Finset (Equiv.Perm (Fin n)), IsDelAnticode n k F ∧ F.card = maxDelAnticodeCard n k := by
  obtain ⟨F, hF, hcard⟩ :=
    Finset.exists_mem_eq_sup (delAnticodes n k) (delAnticodes_nonempty n k) Finset.card
  exact ⟨F, mem_delAnticodes.mp hF, hcard.symm⟩

theorem maxDelAnticodeCard_le_iff {n k m : ℕ} :
    maxDelAnticodeCard n k ≤ m ↔
      ∀ F : Finset (Equiv.Perm (Fin n)), IsDelAnticode n k F → F.card ≤ m := by
  simp [maxDelAnticodeCard_def]

theorem le_maxDelAnticodeCard_iff {n k m : ℕ} :
    m ≤ maxDelAnticodeCard n k ↔
      ∃ F : Finset (Equiv.Perm (Fin n)), IsDelAnticode n k F ∧ m ≤ F.card := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hF, hm⟩ ↦ hm.trans hF.card_le_maxDelAnticodeCard⟩
  obtain ⟨F, hF, hcard⟩ := exists_isDelAnticode_card_eq_maxDelAnticodeCard n k
  exact ⟨F, hF, hcard ▸ hm⟩

/-- `maxDelAnticodeCard n k` is the greatest cardinality among all `k`-anticodes in
`Equiv.Perm (Fin n)`. -/
theorem isGreatest_maxDelAnticodeCard (n k : ℕ) :
    IsGreatest {m : ℕ | ∃ F : Finset (Equiv.Perm (Fin n)), IsDelAnticode n k F ∧ F.card = m}
      (maxDelAnticodeCard n k) :=
  ⟨exists_isDelAnticode_card_eq_maxDelAnticodeCard n k,
    by rintro _ ⟨_, hF, rfl⟩; exact hF.card_le_maxDelAnticodeCard⟩

/-- For all `n` and `k`, singleton families witness `1 ≤ maxDelAnticodeCard n k`. -/
theorem one_le_maxDelAnticodeCard (n k : ℕ) : 1 ≤ maxDelAnticodeCard n k := by
  simpa using (isDelAnticode_singleton n k (1 : Equiv.Perm (Fin n))).card_le_maxDelAnticodeCard

/-- At radius `0`, the maximum `0`-anticode size is `1` for every `n`. -/
@[simp, grind =] theorem maxDelAnticodeCard_zero_right (n : ℕ) : maxDelAnticodeCard n 0 = 1 := by
  refine le_antisymm (maxDelAnticodeCard_le_iff.mpr fun F hF ↦ Finset.card_le_one.mpr ?_)
    (one_le_maxDelAnticodeCard n 0)
  exact fun _ hα _ hβ ↦ delDist_eq_zero.mp (Nat.eq_zero_of_le_zero (hF hα hβ))

/-- The maximum `k`-anticode size in `Equiv.Perm (Fin n)` never exceeds `n!`. -/
theorem maxDelAnticodeCard_le_factorial (n k : ℕ) : maxDelAnticodeCard n k ≤ n.factorial :=
  maxDelAnticodeCard_le_iff.mpr fun F _ ↦
    (Finset.card_le_univ F).trans (by simp [Fintype.card_perm])

/-- Whenever `n - 1 ≤ k`, `maxDelAnticodeCard n k = n!`. -/
theorem maxDelAnticodeCard_eq_factorial_of_sub_one_le {n k : ℕ} (hk : n - 1 ≤ k) :
    maxDelAnticodeCard n k = n.factorial :=
  le_antisymm (maxDelAnticodeCard_le_factorial n k)
    (by simpa [Fintype.card_perm] using
      (isDelAnticode_univ_of_sub_one_le (n := n) hk).card_le_maxDelAnticodeCard)

/-- Symbol-deletion diameter of a finite set `F` of permutations of `Fin n`, defined as the
maximum pairwise deletion distance across `F ×ˢ F` (and `0` when `F` is empty). -/
noncomputable def delDiam {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : ℕ :=
  (F ×ˢ F).sup fun p ↦ p.1.delDist p.2

lemma delDiam_def {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) :
    delDiam F = (F ×ˢ F).sup fun p ↦ p.1.delDist p.2 := rfl

@[simp, grind =] theorem delDiam_empty (n : ℕ) :
    delDiam (∅ : Finset (Equiv.Perm (Fin n))) = 0 := by simp [delDiam_def]

@[simp, grind =] theorem delDiam_singleton {n : ℕ} (α : Equiv.Perm (Fin n)) :
    delDiam ({α} : Finset (Equiv.Perm (Fin n))) = 0 := by simp [delDiam_def]

/-- Any two elements of `F` lie at deletion distance at most `delDiam F`. -/
theorem delDist_le_delDiam {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {α β : Equiv.Perm (Fin n)} (hα : α ∈ F) (hβ : β ∈ F) : α.delDist β ≤ delDiam F := by
  rw [delDiam_def]
  exact Finset.le_sup (f := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1.delDist p.2)
    (Finset.mk_mem_product hα hβ)

/-- Monotonicity of `delDiam` under set inclusion. -/
theorem delDiam_mono {n : ℕ} {F G : Finset (Equiv.Perm (Fin n))} (hFG : F ⊆ G) :
    delDiam F ≤ delDiam G :=
  Finset.sup_mono (Finset.product_subset_product hFG hFG)

/-- A finite family `F` has deletion diameter at most `k` if and only if `F` is a `k`-anticode. -/
theorem delDiam_le_iff {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))} :
    delDiam F ≤ k ↔ IsDelAnticode n k F := by
  rw [delDiam_def, Finset.sup_le_iff]
  exact ⟨fun h α hα β hβ ↦ h (α, β) (Finset.mk_mem_product hα hβ),
    fun h ⟨_, _⟩ hp ↦ h (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2⟩

/-- Every nonempty finite set `F` of permutations contains a pair achieving `delDiam F`. -/
theorem exists_mem_delDist_eq_delDiam {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (hF : F.Nonempty) : ∃ α ∈ F, ∃ β ∈ F, α.delDist β = delDiam F := by
  obtain ⟨⟨α, β⟩, hp, heq⟩ := Finset.exists_mem_eq_sup (F ×ˢ F) (hF.product hF)
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1.delDist p.2)
  exact ⟨α, (Finset.mem_product.mp hp).1, β, (Finset.mem_product.mp hp).2, heq.symm⟩

/-- Every finite family of permutations of `Fin n` has deletion diameter at most `n - 1`. -/
theorem delDiam_le_sub_one {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : delDiam F ≤ n - 1 :=
  delDiam_le_iff.mpr ((isDelAnticode_univ_of_sub_one_le le_rfl).subset (Finset.subset_univ F))

end AnticodesAndDiameter

section BallsAndIntersections

/-- Closed ball of radius `k` centered at `α : Equiv.Perm (Fin n)` under `Equiv.Perm.delDist`. -/
noncomputable def delBall {n : ℕ} (α : Equiv.Perm (Fin n)) (k : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun γ ↦ α.delDist γ ≤ k

lemma delBall_def {n : ℕ} (α : Equiv.Perm (Fin n)) (k : ℕ) :
    delBall α k = Finset.univ.filter fun γ ↦ α.delDist γ ≤ k := rfl

@[simp, grind =] theorem mem_delBall {n : ℕ} {α γ : Equiv.Perm (Fin n)} {k : ℕ} :
    γ ∈ delBall α k ↔ α.delDist γ ≤ k := by simp [delBall_def]

/-- Every permutation belongs to its own closed deletion ball of any radius `k`. -/
theorem self_mem_delBall {n : ℕ} (α : Equiv.Perm (Fin n)) (k : ℕ) : α ∈ delBall α k :=
  mem_delBall.mpr (by simp)

@[simp, grind =] theorem delBall_zero {n : ℕ} (α : Equiv.Perm (Fin n)) : delBall α 0 = {α} := by
  ext γ
  simp only [mem_delBall, Nat.le_zero, delDist_eq_zero, Finset.mem_singleton]
  exact eq_comm

/-- Closed deletion balls are monotone in the radius `k`. -/
theorem delBall_mono {n : ℕ} (α : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    delBall α k₁ ⊆ delBall α k₂ :=
  fun _ hγ ↦ mem_delBall.mpr ((mem_delBall.mp hγ).trans hk)

/-- Any `k`-anticode `F` containing `α` is contained in `delBall α k`. -/
theorem subset_delBall_of_isDelAnticode {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {α : Equiv.Perm (Fin n)} (hF : IsDelAnticode n k F) (hα : α ∈ F) : F ⊆ delBall α k :=
  fun _ hγ ↦ mem_delBall.mpr (hF hα hγ)

/-- Intersection of the two closed deletion balls of radius `k` centered at `α` and `β`. -/
noncomputable def delBallInter {n : ℕ} (α β : Equiv.Perm (Fin n)) (k : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun γ ↦ α.delDist γ ≤ k ∧ β.delDist γ ≤ k

lemma delBallInter_def {n : ℕ} (α β : Equiv.Perm (Fin n)) (k : ℕ) :
    delBallInter α β k = Finset.univ.filter fun γ ↦ α.delDist γ ≤ k ∧ β.delDist γ ≤ k := rfl

@[simp, grind =] theorem mem_delBallInter {n : ℕ} {α β γ : Equiv.Perm (Fin n)} {k : ℕ} :
    γ ∈ delBallInter α β k ↔ α.delDist γ ≤ k ∧ β.delDist γ ≤ k := by simp [delBallInter_def]

/-- `delBallInter α β k` is the intersection `delBall α k ∩ delBall β k`. -/
theorem delBallInter_eq_inter {n : ℕ} (α β : Equiv.Perm (Fin n)) (k : ℕ) :
    delBallInter α β k = delBall α k ∩ delBall β k := by ext; simp

/-- Symmetry of `delBallInter` in its two centers. -/
theorem delBallInter_comm {n : ℕ} (α β : Equiv.Perm (Fin n)) (k : ℕ) :
    delBallInter α β k = delBallInter β α k := by ext; simp [and_comm]

/-- Any `k`-anticode `F` containing both `α` and `β` is contained in `delBallInter α β k`. -/
theorem subset_delBallInter_of_isDelAnticode {n k : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {α β : Equiv.Perm (Fin n)} (hF : IsDelAnticode n k F) (hα : α ∈ F) (hβ : β ∈ F) :
    F ⊆ delBallInter α β k :=
  fun _ hγ ↦ mem_delBallInter.mpr ⟨hF hα hγ, hF hβ hγ⟩

end BallsAndIntersections

section CylindersAndBallBounds

/-- The deletion cylinder $\{\gamma \in \mathfrak{S}_n : \gamma - A = \alpha - A\}$ consisting of
all permutations agreeing with `α` after deleting the symbol set `A`. -/
def delCylinder {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun γ ↦ γ.del A = α.del A

lemma delCylinder_def {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    delCylinder α A = Finset.univ.filter fun γ ↦ γ.del A = α.del A := rfl

@[simp, grind =] theorem mem_delCylinder {n : ℕ} {α γ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} :
    γ ∈ delCylinder α A ↔ γ.del A = α.del A := by simp [delCylinder_def]

/-- Every permutation belongs to the deletion cylinder it generates. -/
theorem self_mem_delCylinder {n : ℕ} (α : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) : α ∈ delCylinder α A :=
  mem_delCylinder.mpr rfl

/-- Every deletion cylinder is nonempty, witnessed by its base permutation `α`. -/
theorem delCylinder_nonempty {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (delCylinder α A).Nonempty :=
  ⟨α, self_mem_delCylinder α A⟩

/-- Every deletion cylinder `delCylinder α A` has cardinality `Nat.descFactorial n A.card`. -/
@[simp, grind =] theorem card_delCylinder {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (delCylinder α A).card = Nat.descFactorial n A.card := by
  rw [delCylinder_def, card_filter_del_eq]

/-- When `A.card ≤ k`, the deletion cylinder `delCylinder α A` lies inside `delBall α k`. -/
theorem delCylinder_subset_delBall {n k : ℕ} (α : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (hA : A.card ≤ k) : delCylinder α A ⊆ delBall α k :=
  fun _ hγ ↦ mem_delBall.mpr (delDist_le_iff.mpr ⟨A, hA, (mem_delCylinder.mp hγ).symm⟩)

/-- Every deletion cylinder `delCylinder α A` is an `A.card`-anticode. -/
theorem isDelAnticode_delCylinder {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    IsDelAnticode n A.card (delCylinder α A) :=
  fun _ h₁ _ h₂ ↦
    delDist_le_iff.mpr ⟨A, le_rfl, (mem_delCylinder.mp h₁).trans (mem_delCylinder.mp h₂).symm⟩

/-- Strengthened anticode bound: `delCylinder α A` is a `min A.card (n - 1)`-anticode. -/
theorem isDelAnticode_min_delCylinder {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    IsDelAnticode n (min A.card (n - 1)) (delCylinder α A) :=
  fun γ₁ h₁ γ₂ h₂ ↦ le_min (isDelAnticode_delCylinder α A h₁ h₂) (delDist_le_sub_one γ₁ γ₂)

private lemma exists_mem_delCylinder_delDist_eq_card {n : ℕ} (α : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hA : A.card < n - 1) :
    ∃ γ₁ ∈ delCylinder α A, ∃ γ₂ ∈ delCylinder α A, γ₁.delDist γ₂ = A.card := by
  classical
  let k := A.card
  have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ A
  let Q : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i ∉ A
  have hQ_eq : Q = (Finset.univ \ A).map α.symm.toEmbedding := by ext i; simp [Q]
  have hQ_card : Q.card = n - k := by
    rw [hQ_eq, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
  let eA : Fin k ≃o ↥A := A.orderIsoOfFin rfl
  let eQ : Fin (n - k) ≃o ↥Q := Q.orderIsoOfFin hQ_card
  let baseEquiv : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    { toFun := fun x ↦
        if hx : x ∈ A then Sum.inl (eA.symm ⟨x, hx⟩)
        else Sum.inr (eQ.symm ⟨α.symm x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩)
      invFun := Sum.elim (fun i ↦ (eA i).1) (fun j ↦ α (eQ j).1)
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      right_inv := fun s ↦ by
        rcases s with i | j
        · have hi : (eA i).1 ∈ A := (eA i).2
          simp [hi]
        · have hj : α (eQ j).1 ∉ A := (Finset.mem_filter.mp (eQ j).2).2
          simp [hj] }
  let σ₁ : Equiv.Perm (Fin n) :=
    baseEquiv.trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk_le)))
  let σ₂ : Equiv.Perm (Fin n) :=
    baseEquiv.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin (n - k)))).trans
      ((Equiv.sumComm (Fin k) (Fin (n - k))).trans
        (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk_le)))))
  let γ₁ : Equiv.Perm (Fin n) := σ₁.symm
  let γ₂ : Equiv.Perm (Fin n) := σ₂.symm
  have hσ₁_mem : ∀ {x : Fin n} (hx : x ∈ A), (σ₁ x).val = (eA.symm ⟨x, hx⟩).val := fun hx ↦ by
    simp [σ₁, baseEquiv, hx]
  have hσ₁_notMem : ∀ {x : Fin n} (hx : x ∉ A),
      (σ₁ x).val = k + (eQ.symm ⟨α.symm x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩).val := fun hx ↦ by
    simp [σ₁, baseEquiv, hx]
  have hσ₂_mem : ∀ {x : Fin n} (hx : x ∈ A),
      (σ₂ x).val = (n - k) + (Fin.rev (eA.symm ⟨x, hx⟩)).val := fun hx ↦ by
    simp [σ₂, baseEquiv, hx]
  have hσ₂_notMem : ∀ {x : Fin n} (hx : x ∉ A),
      (σ₂ x).val = (eQ.symm ⟨α.symm x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩).val := fun hx ↦ by
    simp [σ₂, baseEquiv, hx]
  have hγ₁_cyl : γ₁ ∈ delCylinder α A := by
    rw [mem_delCylinder, del_eq_iff_forall_lt]
    intro x y hx hy
    change σ₁ x < σ₁ y ↔ α.symm x < α.symm y
    rw [Fin.lt_def, hσ₁_notMem hx, hσ₁_notMem hy, Nat.add_lt_add_iff_left, ← Fin.lt_def,
      OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have hγ₂_cyl : γ₂ ∈ delCylinder α A := by
    rw [mem_delCylinder, del_eq_iff_forall_lt]
    intro x y hx hy
    change σ₂ x < σ₂ y ↔ α.symm x < α.symm y
    rw [Fin.lt_def, hσ₂_notMem hx, hσ₂_notMem hy, ← Fin.lt_def, OrderIso.lt_iff_lt,
      Subtype.mk_lt_mk]
  refine ⟨γ₁, hγ₁_cyl, γ₂, hγ₂_cyl, le_antisymm
    (isDelAnticode_delCylinder α A hγ₁_cyl hγ₂_cyl) ?_⟩
  obtain ⟨C, hC_card, hC_eq⟩ := delDist_le_iff.mp (le_refl (γ₁.delDist γ₂))
  suffices hA_le_C : k ≤ C.card from hA_le_C.trans hC_card
  by_cases hsub : A ⊆ C
  · exact Finset.card_le_card hsub
  · obtain ⟨a, haA, haC⟩ := Finset.not_subset.mp hsub
    have hord := del_eq_iff_forall_lt.mp hC_eq
    have hCc_sub : Cᶜ ⊆ ({a} : Finset (Fin n)) := by
      intro x hxC
      have hx_notC : x ∉ C := Finset.mem_compl.mp hxC
      rw [Finset.mem_singleton]
      by_cases hxA : x ∈ A
      · by_contra hxa
        have hne_sub : (⟨x, hxA⟩ : ↥A) ≠ ⟨a, haA⟩ := fun h ↦ hxa (congrArg Subtype.val h)
        rcases lt_or_gt_of_ne (eA.symm.injective.ne hne_sub) with hlt | hgt
        · have h1 : σ₁ x < σ₁ a := by rw [Fin.lt_def, hσ₁_mem hxA, hσ₁_mem haA]; exact hlt
          have h2 : σ₂ a < σ₂ x := by
            rw [Fin.lt_def, hσ₂_mem haA, hσ₂_mem hxA, Nat.add_lt_add_iff_left]
            exact Fin.rev_lt_rev.mpr hlt
          exact lt_asymm ((hord x a hx_notC haC).mp h1) h2
        · have h1 : σ₁ a < σ₁ x := by rw [Fin.lt_def, hσ₁_mem haA, hσ₁_mem hxA]; exact hgt
          have h2 : σ₂ x < σ₂ a := by
            rw [Fin.lt_def, hσ₂_mem hxA, hσ₂_mem haA, Nat.add_lt_add_iff_left]
            exact Fin.rev_lt_rev.mpr hgt
          exact lt_asymm ((hord a x haC hx_notC).mp h1) h2
      · exfalso
        have h1 : σ₁ a < σ₁ x := by
          rw [Fin.lt_def, hσ₁_mem haA, hσ₁_notMem hxA]
          have ha_lt := (eA.symm ⟨a, haA⟩).2
          omega
        have h2 : σ₂ x < σ₂ a := by
          rw [Fin.lt_def, hσ₂_notMem hxA, hσ₂_mem haA]
          have hx_lt := (eQ.symm ⟨α.symm x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxA⟩⟩).2
          omega
        exact lt_asymm ((hord a x haC hx_notC).mp h1) h2
    have hCc_card : (Cᶜ).card ≤ 1 := (Finset.card_le_card hCc_sub).trans (by simp)
    have hC_le_n : C.card ≤ n := by simpa using Finset.card_le_univ C
    rw [Finset.card_compl, Fintype.card_fin] at hCc_card
    omega

/-- Exact deletion diameter of any cylinder `delCylinder α A`: `min A.card (n - 1)`. -/
theorem delDiam_delCylinder {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    delDiam (delCylinder α A) = min A.card (n - 1) := by
  refine le_antisymm (delDiam_le_iff.mpr (isDelAnticode_min_delCylinder α A)) ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    by_cases hA : A.card < n - 1
    · obtain ⟨γ₁, h₁, γ₂, h₂, hdist⟩ := exists_mem_delCylinder_delDist_eq_card α A hA
      rw [min_eq_left hA.le, ← hdist]
      exact delDist_le_delDiam h₁ h₂
    · push Not at hA
      rw [min_eq_right hA]
      have hAc_le : (Aᶜ).card ≤ 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      have huniv : ∀ γ : Equiv.Perm (Fin n), γ ∈ delCylinder α A := by
        intro γ
        rw [mem_delCylinder, del_eq_iff_forall_lt]
        intro x y hx hy
        have hxy : x = y :=
          Finset.card_le_one.mp hAc_le x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy)
        subst hxy; simp
      have hrev := delDist_le_delDiam (huniv (α * Fin.revPerm)) (huniv α)
      rwa [delDist_mul_revPerm α hn1] at hrev

/-- `delDiam (delCylinder α A) = A.card` holds if and only if `A.card ≤ n - 1`. -/
theorem delDiam_delCylinder_eq_card_iff {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    delDiam (delCylinder α A) = A.card ↔ A.card ≤ n - 1 := by
  rw [delDiam_delCylinder, min_eq_left_iff]

/-- For every proper symbol subset (`A.card < n`), `delCylinder α A` has exact deletion diameter
`A.card`. -/
theorem delDiam_delCylinder_of_card_lt {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (hA : A.card < n) : delDiam (delCylinder α A) = A.card :=
  (delDiam_delCylinder_eq_card_iff α A).mpr (by omega)

/-- Cylinder lower bound on the maximum `k`-anticode size: for `k ≤ n`,
`Nat.descFactorial n k ≤ maxDelAnticodeCard n k`. -/
theorem descFactorial_le_maxDelAnticodeCard {n k : ℕ} (hk : k ≤ n) :
    Nat.descFactorial n k ≤ maxDelAnticodeCard n k := by
  have hk_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq hk_univ
  have hle := (isDelAnticode_delCylinder (1 : Equiv.Perm (Fin n)) A).card_le_maxDelAnticodeCard
  rwa [card_delCylinder, hA] at hle

/-- Union-bound upper estimate on the cardinality of a radius-`k` deletion ball in falling-factorial
form: `(delBall α k).card ≤ Nat.descFactorial n k * n.choose k` for `k ≤ n`. -/
theorem card_delBall_le_descFactorial_mul_choose {n k : ℕ} (hk : k ≤ n)
    (α : Equiv.Perm (Fin n)) :
    (delBall α k).card ≤ Nat.descFactorial n k * n.choose k := by
  classical
  have hsub : delBall α k ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (delCylinder α) := by
    intro γ hγ
    obtain ⟨A, hA_card, hA_eq⟩ := (delDist_le_iff_exists_card_eq hk).mp (mem_delBall.mp hγ)
    exact Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA_card⟩,
        mem_delCylinder.mpr hA_eq.symm⟩
  calc (delBall α k).card
      ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (delCylinder α)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (delCylinder α A).card :=
        Finset.card_biUnion_le
    _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Nat.descFactorial n k :=
        Finset.sum_congr rfl fun A hA ↦ by rw [card_delCylinder, (Finset.mem_powersetCard.mp hA).2]
    _ = n.choose k * Nat.descFactorial n k := by simp
    _ = Nat.descFactorial n k * n.choose k := Nat.mul_comm _ _

/-- Union-bound upper estimate on the cardinality of a radius-`k` deletion ball:
`(delBall α k).card ≤ k! * (n.choose k) ^ 2` for `k ≤ n`. -/
theorem card_delBall_le {n k : ℕ} (hk : k ≤ n) (α : Equiv.Perm (Fin n)) :
    (delBall α k).card ≤ k.factorial * (n.choose k) ^ 2 := by
  calc (delBall α k).card ≤ Nat.descFactorial n k * n.choose k :=
        card_delBall_le_descFactorial_mul_choose hk α
    _ = k.factorial * (n.choose k) ^ 2 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- Crude ball upper bound on the maximum `k`-anticode size: for `k ≤ n`,
`maxDelAnticodeCard n k ≤ Nat.descFactorial n k * n.choose k`. -/
theorem maxDelAnticodeCard_le_descFactorial_mul_choose {n k : ℕ} (hk : k ≤ n) :
    maxDelAnticodeCard n k ≤ Nat.descFactorial n k * n.choose k := by
  rw [maxDelAnticodeCard_le_iff]
  intro F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
  · simp
  · exact (Finset.card_le_card (subset_delBall_of_isDelAnticode hF hα)).trans
      (card_delBall_le_descFactorial_mul_choose hk α)

end CylindersAndBallBounds

section MonotonicityAndConjectures

/-- Monotonicity of `maxDelAnticodeCard` in the diameter parameter `k`. -/
theorem maxDelAnticodeCard_mono_right (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    maxDelAnticodeCard n k₁ ≤ maxDelAnticodeCard n k₂ :=
  maxDelAnticodeCard_le_iff.mpr fun _ hF ↦ (hF.mono_right hk).card_le_maxDelAnticodeCard

/-- One-step monotonicity of `maxDelAnticodeCard` in `k`:
`maxDelAnticodeCard n k ≤ maxDelAnticodeCard n (k + 1)`. -/
theorem maxDelAnticodeCard_le_succ_right (n k : ℕ) :
    maxDelAnticodeCard n k ≤ maxDelAnticodeCard n (k + 1) :=
  maxDelAnticodeCard_mono_right n (Nat.le_succ k)

/-- Order-preserving contraction of `γ : Equiv.Perm (Fin (n + 1))` to `Equiv.Perm (Fin n)` obtained
by deleting `Fin.last n` from `γ`'s one-line representation and reindexing the remaining `n`
positions and symbols via `Fin.succAbove` and `Fin.castSucc`. -/
def contractLast {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (γ.symm (Fin.last n))).trans
    (({ toFun := fun i ↦ ⟨γ i.1, fun h ↦ i.2 (γ.injective (by simpa using h))⟩
        invFun := fun y ↦ ⟨γ.symm y.1, fun h ↦ y.2 (by simpa using congrArg γ h)⟩
        left_inv := fun i ↦ Subtype.ext (γ.symm_apply_apply i.1)
        right_inv := fun y ↦ Subtype.ext (γ.apply_symm_apply y.1) } :
      {i : Fin (n + 1) // i ≠ γ.symm (Fin.last n)} ≃ {y : Fin (n + 1) // y ≠ Fin.last n}).trans
      (finSuccAboveEquiv (Fin.last n)).symm)

lemma contractLast_def {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) :
    contractLast γ = (finSuccAboveEquiv (γ.symm (Fin.last n))).trans
      (({ toFun := fun i ↦ ⟨γ i.1, fun h ↦ i.2 (γ.injective (by simpa using h))⟩
          invFun := fun y ↦ ⟨γ.symm y.1, fun h ↦ y.2 (by simpa using congrArg γ h)⟩
          left_inv := fun i ↦ Subtype.ext (γ.symm_apply_apply i.1)
          right_inv := fun y ↦ Subtype.ext (γ.apply_symm_apply y.1) } :
        {i : Fin (n + 1) // i ≠ γ.symm (Fin.last n)} ≃ {y : Fin (n + 1) // y ≠ Fin.last n}).trans
        (finSuccAboveEquiv (Fin.last n)).symm) := rfl

@[simp, grind =] theorem castSucc_contractLast_apply {n : ℕ} (γ : Equiv.Perm (Fin (n + 1)))
    (j : Fin n) :
    Fin.castSucc (contractLast γ j) = γ ((γ.symm (Fin.last n)).succAbove j) := by
  dsimp only [contractLast_def, Equiv.trans_apply]
  rw [← Fin.succAbove_last]
  exact congrArg Subtype.val ((finSuccAboveEquiv (Fin.last n)).apply_symm_apply _)

@[simp, grind =] theorem succAbove_contractLast_symm_apply {n : ℕ} (γ : Equiv.Perm (Fin (n + 1)))
    (x : Fin n) :
    (γ.symm (Fin.last n)).succAbove ((contractLast γ).symm x) = γ.symm (Fin.castSucc x) := by
  apply γ.injective
  rw [γ.apply_symm_apply, ← castSucc_contractLast_apply, Equiv.apply_symm_apply]

/-- Bijection decomposing `γ : Equiv.Perm (Fin (n + 1))` into the position
`γ.symm (Fin.last n) : Fin (n + 1)` of the largest symbol and the contracted permutation
`contractLast γ : Equiv.Perm (Fin n)`. -/
def contractLastEquiv {n : ℕ} :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun γ := (γ.symm (Fin.last n), contractLast γ)
  invFun pσ := (finSuccEquiv' pσ.1).trans ((Equiv.optionCongr pσ.2).trans finSuccEquivLast.symm)
  left_inv γ := by
    ext i
    refine Fin.succAboveCases (γ.symm (Fin.last n)) ?_ (fun j ↦ ?_) i
    · simp
    · simp [castSucc_contractLast_apply]
  right_inv := fun ⟨p, σ⟩ ↦ by
    let γ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
    have hp : γ.symm (Fin.last n) = p := γ.injective (by simp [γ])
    refine Prod.ext hp ?_
    ext1 j
    apply Fin.castSucc_injective n
    change Fin.castSucc (contractLast γ j) = Fin.castSucc (σ j)
    rw [castSucc_contractLast_apply, hp]
    simp [γ]

@[simp, grind =] theorem contractLastEquiv_apply {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) :
    contractLastEquiv γ = (γ.symm (Fin.last n), contractLast γ) := rfl

@[simp, grind =] theorem contractLast_contractLastEquiv_symm {n : ℕ}
    (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    contractLast (contractLastEquiv.symm (p, σ)) = σ :=
  congrArg Prod.snd (contractLastEquiv.apply_symm_apply (p, σ))

@[simp, grind =] theorem symm_last_contractLastEquiv_symm {n : ℕ}
    (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (contractLastEquiv.symm (p, σ)).symm (Fin.last n) = p :=
  congrArg Prod.fst (contractLastEquiv.apply_symm_apply (p, σ))

/-- Deleting `{Fin.last n}` from `γ : Equiv.Perm (Fin (n + 1))` equals the one-line list of
`contractLast γ` mapped into `Fin (n + 1)` via `Fin.castSucc`. -/
theorem map_castSucc_map_contractLast {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) :
    (((List.finRange n).map (contractLast γ)).map Fin.castSucc) = γ.del {Fin.last n} := by
  have hnd₁ : (((List.finRange n).map (contractLast γ)).map Fin.castSucc).Nodup :=
    ((List.nodup_finRange n).map (contractLast γ).injective).map (Fin.castSucc_injective n)
  have hnd₂ : (γ.del {Fin.last n}).Nodup := nodup_del γ {Fin.last n}
  rw [List.eq_iff_idxOf_lt_of_nodup hnd₁ hnd₂]
  have hmem₁ : ∀ y : Fin (n + 1),
      y ∈ ((List.finRange n).map (contractLast γ)).map Fin.castSucc ↔ y ≠ Fin.last n := fun y ↦ by
    cases y using Fin.lastCases with
    | last =>
      simp only [List.mem_map, List.mem_finRange, true_and, ne_eq, not_true_eq_false, iff_false,
        not_exists]
      rintro a ⟨-, hab⟩
      exact Fin.castSucc_ne_last a hab
    | cast x =>
      simp only [List.mem_map, List.mem_finRange, true_and, Fin.castSucc_inj, ne_eq,
        Fin.castSucc_ne_last, not_false_eq_true, iff_true]
      exact ⟨x, ⟨(contractLast γ).symm x, (contractLast γ).apply_symm_apply x⟩, rfl⟩
  refine ⟨fun y ↦ (hmem₁ y).trans (by simp), fun x' y' hx' hy' ↦ ?_⟩
  cases x' using Fin.lastCases with
  | last => exact False.elim (((hmem₁ _).mp hx') rfl)
  | cast x =>
    cases y' using Fin.lastCases with
    | last => exact False.elim (((hmem₁ _).mp hy') rfl)
    | cast y =>
  have hidx₁ : ∀ z : Fin n,
      (((List.finRange n).map (contractLast γ)).map Fin.castSucc).idxOf (Fin.castSucc z) =
        ((contractLast γ).symm z).val := fun z ↦ by
    have hlt : ((contractLast γ).symm z).val <
        (((List.finRange n).map (contractLast γ)).map Fin.castSucc).length := by simp
    have hget : (((List.finRange n).map (contractLast γ)).map Fin.castSucc)[
        ((contractLast γ).symm z).val]'hlt = Fin.castSucc z := by simp
    conv_lhs => rw [← hget]
    exact List.Nodup.idxOf_getElem hnd₁ ((contractLast γ).symm z).val hlt
  have hx_not : Fin.castSucc x ∉ ({Fin.last n} : Finset (Fin (n + 1))) :=
    Finset.notMem_singleton.mpr (Fin.castSucc_ne_last x)
  have hy_not : Fin.castSucc y ∉ ({Fin.last n} : Finset (Fin (n + 1))) :=
    Finset.notMem_singleton.mpr (Fin.castSucc_ne_last y)
  rw [hidx₁ x, hidx₁ y, idxOf_del_lt_iff hx_not hy_not, ← Fin.lt_def,
    ← succAbove_contractLast_symm_apply γ x, ← succAbove_contractLast_symm_apply γ y,
    Fin.succAbove_lt_succAbove_iff]

/-- Deleting `Fin.last n` increases deletion distance by at most `1`:
`γ₁.delDist γ₂ ≤ (contractLast γ₁).delDist (contractLast γ₂) + 1`. -/
theorem delDist_le_delDist_contractLast_add_one {n : ℕ}
    (γ₁ γ₂ : Equiv.Perm (Fin (n + 1))) :
    γ₁.delDist γ₂ ≤ (contractLast γ₁).delDist (contractLast γ₂) + 1 := by
  classical
  obtain ⟨A, hA_card, hA_eq⟩ :=
    delDist_le_iff.mp (le_refl ((contractLast γ₁).delDist (contractLast γ₂)))
  let B : Finset (Fin (n + 1)) := insert (Fin.last n) (A.map Fin.castSuccEmb)
  refine delDist_le_iff.mpr ⟨B, ?_, ?_⟩
  · calc B.card ≤ (A.map Fin.castSuccEmb).card + 1 := Finset.card_insert_le _ _
      _ = A.card + 1 := by simp
      _ ≤ (contractLast γ₁).delDist (contractLast γ₂) + 1 := Nat.add_le_add_right hA_card 1
  · rw [del_eq_iff_forall_lt]
    intro x' y' hx' hy'
    cases x' using Fin.lastCases with
    | last => exact False.elim (hx' (Finset.mem_insert_self _ _))
    | cast x =>
      cases y' using Fin.lastCases with
      | last => exact False.elim (hy' (Finset.mem_insert_self _ _))
      | cast y =>
        have hxA : x ∉ A := fun hxA ↦
          hx' (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxA, rfl⟩))
        have hyA : y ∉ A := fun hyA ↦
          hy' (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyA, rfl⟩))
        rw [← succAbove_contractLast_symm_apply γ₁ x, ← succAbove_contractLast_symm_apply γ₁ y,
          ← succAbove_contractLast_symm_apply γ₂ x, ← succAbove_contractLast_symm_apply γ₂ y,
          Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff]
        exact (del_eq_iff_forall_lt.mp hA_eq) x y hxA hyA

/-- Extension of `σ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` and
acting via `Fin.castSucc` on the first `n` elements. -/
def extendLast {n : ℕ} : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin (n + 1)) where
  toFun σ := contractLastEquiv.symm (Fin.last n, σ)
  inj' _ _ h := by simpa using congrArg Prod.snd (contractLastEquiv.symm.injective h)

lemma extendLast_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendLast σ = contractLastEquiv.symm (Fin.last n, σ) := rfl

@[simp, grind =] theorem contractLast_extendLast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    contractLast (extendLast σ) = σ :=
  contractLast_contractLastEquiv_symm (Fin.last n) σ

@[simp, grind =] theorem extendLast_symm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (extendLast σ).symm (Fin.last n) = Fin.last n :=
  symm_last_contractLastEquiv_symm (Fin.last n) σ

@[simp, grind =] theorem extendLast_symm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (extendLast σ).symm (Fin.castSucc x) = Fin.castSucc (σ.symm x) := by
  have h := succAbove_contractLast_symm_apply (extendLast σ) x
  rw [extendLast_symm_last, contractLast_extendLast, Fin.succAbove_last] at h
  exact h.symm

/-- `extendLast` preserves `Equiv.Perm.delDist` isometrically. -/
@[simp, grind =] theorem delDist_extendLast {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (extendLast σ).delDist (extendLast τ) = σ.delDist τ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA_eq⟩ := delDist_le_iff.mp (le_refl (σ.delDist τ))
    refine delDist_le_iff.mpr ⟨A.map Fin.castSuccEmb, by simpa using hA_card, ?_⟩
    rw [del_eq_iff_forall_lt]
    intro x' y' hx' hy'
    cases x' using Fin.lastCases with
    | last =>
      cases y' using Fin.lastCases with
      | last => simp [extendLast_symm_last]
      | cast y =>
        simp only [extendLast_symm_last, extendLast_symm_castSucc]
        exact ⟨fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _)),
          fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _))⟩
    | cast x =>
      cases y' using Fin.lastCases with
      | last =>
        simp only [extendLast_symm_last, extendLast_symm_castSucc]
        exact ⟨fun _ ↦ Fin.castSucc_lt_last _, fun _ ↦ Fin.castSucc_lt_last _⟩
      | cast y =>
        have hxA : x ∉ A := fun hx ↦ hx' (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        have hyA : y ∉ A := fun hy ↦ hy' (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
        simp only [extendLast_symm_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact (del_eq_iff_forall_lt.mp hA_eq) x y hxA hyA
  · obtain ⟨B, hB_card, hB_eq⟩ :=
      delDist_le_iff.mp (le_refl ((extendLast σ).delDist (extendLast τ)))
    let A : Finset (Fin n) := Finset.univ.filter fun x ↦ Fin.castSucc x ∈ B
    have hA_sub : A.map Fin.castSuccEmb ⊆ B := fun _ hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    refine delDist_le_iff.mpr ⟨A, ?_, ?_⟩
    · calc A.card = (A.map Fin.castSuccEmb).card := (Finset.card_map _).symm
        _ ≤ B.card := Finset.card_le_card hA_sub
        _ ≤ (extendLast σ).delDist (extendLast τ) := hB_card
    · rw [del_eq_iff_forall_lt]
      intro x y hx hy
      have hxB : Fin.castSucc x ∉ B := by simpa [A] using hx
      have hyB : Fin.castSucc y ∉ B := by simpa [A] using hy
      simpa [extendLast_symm_castSucc] using
        (del_eq_iff_forall_lt.mp hB_eq) (Fin.castSucc x) (Fin.castSucc y) hxB hyB

/-- One-step monotonicity of `maxDelAnticodeCard` in the number of symbols `n`:
`maxDelAnticodeCard n k ≤ maxDelAnticodeCard (n + 1) k`. -/
theorem maxDelAnticodeCard_le_succ_left (n k : ℕ) :
    maxDelAnticodeCard n k ≤ maxDelAnticodeCard (n + 1) k := by
  obtain ⟨F, hF, hcard⟩ := exists_isDelAnticode_card_eq_maxDelAnticodeCard n k
  have hF' : IsDelAnticode (n + 1) k (F.map extendLast) := by
    intro α' hα' β' hβ'
    rcases Finset.mem_map.mp hα' with ⟨α, hα, rfl⟩
    rcases Finset.mem_map.mp hβ' with ⟨β, hβ, rfl⟩
    simpa using hF hα hβ
  have hle := hF'.card_le_maxDelAnticodeCard
  rwa [Finset.card_map, hcard] at hle

/-- Monotonicity of `maxDelAnticodeCard` in the number of symbols `n`. -/
theorem maxDelAnticodeCard_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (k : ℕ) :
    maxDelAnticodeCard n₁ k ≤ maxDelAnticodeCard n₂ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (maxDelAnticodeCard_le_succ_left (n₁ + d) k)

/-- Tensoring inequality for optimal deletion anticodes:
`(n + 1) * maxDelAnticodeCard n k ≤ maxDelAnticodeCard (n + 1) (k + 1)`. -/
theorem mul_maxDelAnticodeCard_le_succ_succ (n k : ℕ) :
    (n + 1) * maxDelAnticodeCard n k ≤ maxDelAnticodeCard (n + 1) (k + 1) := by
  obtain ⟨F, hF, hcard⟩ := exists_isDelAnticode_card_eq_maxDelAnticodeCard n k
  let G : Finset (Equiv.Perm (Fin (n + 1))) :=
    ((Finset.univ : Finset (Fin (n + 1))) ×ˢ F).map contractLastEquiv.symm.toEmbedding
  have hG : IsDelAnticode (n + 1) (k + 1) G := by
    intro γ₁ hγ₁ γ₂ hγ₂
    rcases Finset.mem_map.mp hγ₁ with ⟨⟨p₁, σ₁⟩, hp₁, rfl⟩
    rcases Finset.mem_map.mp hγ₂ with ⟨⟨p₂, σ₂⟩, hp₂, rfl⟩
    calc (contractLastEquiv.symm (p₁, σ₁)).delDist (contractLastEquiv.symm (p₂, σ₂))
        ≤ (contractLast (contractLastEquiv.symm (p₁, σ₁))).delDist
            (contractLast (contractLastEquiv.symm (p₂, σ₂))) + 1 :=
          delDist_le_delDist_contractLast_add_one _ _
      _ = σ₁.delDist σ₂ + 1 := by simp
      _ ≤ k + 1 :=
        Nat.add_le_add_right (hF (Finset.mem_product.mp hp₁).2 (Finset.mem_product.mp hp₂).2) 1
  have hG_card : G.card = (n + 1) * maxDelAnticodeCard n k := by simp [G, hcard]
  exact hG_card ▸ hG.card_le_maxDelAnticodeCard

/-- Normalized codiameter-`L` maximum anticode density $f_{n-L}(n) / n!$ in `ℝ`. -/
noncomputable def normalizedCodiamAnticode (L n : ℕ) : ℝ :=
  (maxDelAnticodeCard n (n - L) : ℝ) / (n.factorial : ℝ)

lemma normalizedCodiamAnticode_def (L n : ℕ) :
    normalizedCodiamAnticode L n = (maxDelAnticodeCard n (n - L) : ℝ) / (n.factorial : ℝ) := rfl

/-- For `L ≤ n`, `normalizedCodiamAnticode L n ≤ normalizedCodiamAnticode L (n + 1)`. -/
theorem normalizedCodiamAnticode_le_succ {L n : ℕ} (hL : L ≤ n) :
    normalizedCodiamAnticode L n ≤ normalizedCodiamAnticode L (n + 1) := by
  rw [normalizedCodiamAnticode_def, normalizedCodiamAnticode_def, Nat.succ_sub hL]
  have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmul : ((n + 1 : ℝ) * (maxDelAnticodeCard n (n - L) : ℝ)) ≤
      (maxDelAnticodeCard (n + 1) (n - L + 1) : ℝ) := by
    exact_mod_cast mul_maxDelAnticodeCard_le_succ_succ n (n - L)
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac, div_le_div_iff₀ hfn_pos (mul_pos hn1_pos hfn_pos)]
  calc (maxDelAnticodeCard n (n - L) : ℝ) * ((n + 1 : ℝ) * (n.factorial : ℝ))
      = ((n + 1 : ℝ) * (maxDelAnticodeCard n (n - L) : ℝ)) * (n.factorial : ℝ) := by ring
    _ ≤ (maxDelAnticodeCard (n + 1) (n - L + 1) : ℝ) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hfn_pos.le

/-- `normalizedCodiamAnticode L` is monotone on `Set.Ici L`. -/
theorem monoOn_normalizedCodiamAnticode (L : ℕ) :
    MonotoneOn (normalizedCodiamAnticode L) (Set.Ici L) := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact ih.trans
      (normalizedCodiamAnticode_le_succ ((Set.mem_Ici.mp ha).trans (Nat.le_add_right a d)))

/-- `normalizedCodiamAnticode L n` is bounded above by `1` for all `L` and `n`. -/
theorem normalizedCodiamAnticode_le_one (L n : ℕ) : normalizedCodiamAnticode L n ≤ 1 := by
  rw [normalizedCodiamAnticode_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  exact_mod_cast maxDelAnticodeCard_le_factorial n (n - L)

/-- For `L ≤ n`, cylinder anticodes yield `(L!)⁻¹ ≤ normalizedCodiamAnticode L n`. -/
theorem inv_factorial_le_normalizedCodiamAnticode {L n : ℕ} (hL : L ≤ n) :
    ((L.factorial : ℝ))⁻¹ ≤ normalizedCodiamAnticode L n := by
  rw [normalizedCodiamAnticode_def, inv_eq_one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos L))
      (Nat.cast_pos.mpr (Nat.factorial_pos n)), one_mul]
  have hdesc := Nat.factorial_mul_descFactorial (Nat.sub_le n L)
  rw [Nat.sub_sub_self hL] at hdesc
  have hle : n.factorial ≤ L.factorial * maxDelAnticodeCard n (n - L) := by
    rw [← hdesc]
    exact Nat.mul_le_mul_left L.factorial (descFactorial_le_maxDelAnticodeCard (Nat.sub_le n L))
  have hle_cast : (n.factorial : ℝ) ≤ (L.factorial : ℝ) * (maxDelAnticodeCard n (n - L) : ℝ) := by
    exact_mod_cast hle
  linarith

/-- For every fixed codiameter `L`, the sequence `n ↦ normalizedCodiamAnticode L n` converges as
`n → ∞` to a real limit `c` satisfying `(L!)⁻¹ ≤ c ≤ 1`. -/
theorem exists_tendsto_normalizedCodiamAnticode (L : ℕ) :
    ∃ c : ℝ, ((L.factorial : ℝ))⁻¹ ≤ c ∧ c ≤ 1 ∧
      Filter.Tendsto (normalizedCodiamAnticode L) Filter.atTop (nhds c) := by
  let g : ℕ → ℝ := fun m ↦ normalizedCodiamAnticode L (m + L)
  have hg_mono : Monotone g := fun m₁ m₂ hm ↦
    monoOn_normalizedCodiamAnticode L (Nat.le_add_left L m₁) (Nat.le_add_left L m₂)
      (Nat.add_le_add_right hm L)
  have hg_bdd : BddAbove (Set.range g) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact normalizedCodiamAnticode_le_one L (m + L)⟩
  have htc : Filter.Tendsto (normalizedCodiamAnticode L) Filter.atTop (nhds (⨆ m, g m)) :=
    (Filter.tendsto_add_atTop_iff_nat L).mp (tendsto_atTop_ciSup hg_mono hg_bdd)
  refine ⟨⨆ m, g m, ?_, ciSup_le fun m ↦ normalizedCodiamAnticode_le_one L (m + L), htc⟩
  calc ((L.factorial : ℝ))⁻¹ ≤ g 0 := by
        simpa [g] using inv_factorial_le_normalizedCodiamAnticode (le_refl L)
    _ ≤ ⨆ m, g m := le_ciSup hg_bdd 0

/-- Open upper-bound conjecture for optimal deletion anticodes: for all `n` and `k ≤ n`,
`maxDelAnticodeCard n k = Nat.descFactorial n k`. -/
def DelAnticodeUpperConjecture : Prop :=
  ∀ n k : ℕ, k ≤ n → maxDelAnticodeCard n k = Nat.descFactorial n k

lemma delAnticodeUpperConjecture_def :
    DelAnticodeUpperConjecture =
      ∀ n k : ℕ, k ≤ n → maxDelAnticodeCard n k = Nat.descFactorial n k := rfl

/-- Full optimal deletion-anticode conjecture: `DelAnticodeUpperConjecture` together
with uniqueness of cylinders `delCylinder α A` (`A.card = k`) among maximum
`k`-anticodes whenever `k + 2 < n`. -/
def DelAnticodeConjecture : Prop :=
  DelAnticodeUpperConjecture ∧
    ∀ n k : ℕ, k + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)),
      IsDelAnticode n k F → F.card = Nat.descFactorial n k →
        ∃ α : Equiv.Perm (Fin n), ∃ A : Finset (Fin n), A.card = k ∧ F = delCylinder α A

lemma delAnticodeConjecture_def :
    DelAnticodeConjecture =
      (DelAnticodeUpperConjecture ∧
        ∀ n k : ℕ, k + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)),
          IsDelAnticode n k F → F.card = Nat.descFactorial n k →
            ∃ α : Equiv.Perm (Fin n), ∃ A : Finset (Fin n), A.card = k ∧ F = delCylinder α A) :=
  rfl

/-- Asymptotic codiameter-limit formulation of `DelAnticodeUpperConjecture`: for every
fixed `L : ℕ`, the limit of `normalizedCodiamAnticode L n` as `n → ∞` is at most `(L!)⁻¹`. -/
def DelAnticodeLimitConjecture : Prop :=
  ∀ L : ℕ, ∃ c : ℝ,
    Filter.Tendsto (normalizedCodiamAnticode L) Filter.atTop (nhds c) ∧
      c ≤ ((L.factorial : ℝ))⁻¹

lemma delAnticodeLimitConjecture_def :
    DelAnticodeLimitConjecture =
      ∀ L : ℕ, ∃ c : ℝ,
        Filter.Tendsto (normalizedCodiamAnticode L) Filter.atTop (nhds c) ∧
          c ≤ ((L.factorial : ℝ))⁻¹ := rfl

/-- Equivalence between the exact finite upper-bound conjecture
`DelAnticodeUpperConjecture` and the asymptotic codiameter-limit conjecture
`DelAnticodeLimitConjecture`. -/
theorem delAnticodeUpperConjecture_iff_limit :
    DelAnticodeUpperConjecture ↔ DelAnticodeLimitConjecture := by
  constructor
  · intro h L
    refine ⟨((L.factorial : ℝ))⁻¹, ?_, le_rfl⟩
    have hev : (fun _ : ℕ ↦ ((L.factorial : ℝ))⁻¹) =ᶠ[Filter.atTop] normalizedCodiamAnticode L := by
      refine Filter.eventually_atTop.mpr ⟨L, fun n hn ↦ ?_⟩
      rw [normalizedCodiamAnticode_def, h n (n - L) (Nat.sub_le n L)]
      have hdesc := Nat.factorial_mul_descFactorial (Nat.sub_le n L)
      rw [Nat.sub_sub_self hn] at hdesc
      have hdesc_cast : ((L.factorial : ℝ) * (Nat.descFactorial n (n - L) : ℝ)) =
          (n.factorial : ℝ) := by exact_mod_cast hdesc
      have hL_ne : (L.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
      have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [← hdesc_cast]
      field_simp [hL_ne, hn_ne]
    exact tendsto_const_nhds.congr' hev
  · intro h n k hk
    refine le_antisymm ?_ (descFactorial_le_maxDelAnticodeCard hk)
    let L := n - k
    have hL_le : L ≤ n := Nat.sub_le n k
    have hn_sub_L : n - L = k := Nat.sub_sub_self hk
    obtain ⟨c, htc, hc_le⟩ := h L
    have hle_c : normalizedCodiamAnticode L n ≤ c :=
      ge_of_tendsto htc (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦
        monoOn_normalizedCodiamAnticode L hL_le (hL_le.trans hm) hm⟩)
    have hle_inv : normalizedCodiamAnticode L n ≤ ((L.factorial : ℝ))⁻¹ := hle_c.trans hc_le
    rw [normalizedCodiamAnticode_def, hn_sub_L, inv_eq_one_div,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (Nat.cast_pos.mpr (Nat.factorial_pos L)), one_mul] at hle_inv
    have hdesc_cast : (n.factorial : ℝ) = (L.factorial : ℝ) * (Nat.descFactorial n k : ℝ) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
    have hL_pos : (0 : ℝ) < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
    have hcard_le_real : (maxDelAnticodeCard n k : ℝ) ≤ (Nat.descFactorial n k : ℝ) := by
      nlinarith
    exact_mod_cast hcard_le_real

end MonotonicityAndConjectures

section Witnesses

/-- Positive `[Nontrivial]` witness on `Equiv.Perm (Fin 3)`: the singleton cylinder
`delCylinder 1 {0}` is a `1`-anticode of size `3` and exact deletion diameter `1`. -/
theorem isDelAnticode_delCylinder_singleton_fin3 :
    IsDelAnticode 3 1 (delCylinder (1 : Equiv.Perm (Fin 3)) {0}) ∧
      (delCylinder (1 : Equiv.Perm (Fin 3)) {0}).card = 3 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 3)) {0}) = 1 := by
  refine ⟨by simpa using isDelAnticode_delCylinder (1 : Equiv.Perm (Fin 3)) {0}, by simp, ?_⟩
  rw [delDiam_delCylinder_of_card_lt (1 : Equiv.Perm (Fin 3)) {0} (by simp)]
  simp

/-- Negative `[Nontrivial]` witness on `Equiv.Perm (Fin 3)`: `Finset.univ` is not a `1`-anticode,
since `(Fin.revPerm : Equiv.Perm (Fin 3)).delDist 1 = 2`. -/
theorem not_isDelAnticode_univ_fin3_one :
    ¬ IsDelAnticode 3 1 (Finset.univ : Finset (Equiv.Perm (Fin 3))) := by
  intro h
  have hle := h (Finset.mem_univ (Fin.revPerm : Equiv.Perm (Fin 3)))
    (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
  rw [delDist_revPerm_one_fin3] at hle
  omega

/-- Boundary counterexample on `Equiv.Perm (Fin 3)` for cylinder diameter at `A = Finset.univ`:
`A.card = 3`, whereas `delDiam (delCylinder 1 Finset.univ) = 2 ≠ 3`. -/
theorem delDiam_delCylinder_univ_fin3 :
    (Finset.univ : Finset (Fin 3)).card = 3 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 3)) Finset.univ) = 2 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 3)) Finset.univ) ≠
        (Finset.univ : Finset (Fin 3)).card := by
  have hdiam : delDiam (delCylinder (1 : Equiv.Perm (Fin 3)) Finset.univ) = 2 := by
    rw [delDiam_delCylinder]; simp
  exact ⟨by simp, hdiam, by simp [hdiam]⟩

/-- The alternating subgroup family `{1, c[0, 1, 2], c[0, 2, 1]}` in `Equiv.Perm (Fin 3)`, serving
as a non-cylinder extremal `1`-anticode at the boundary `k = n - 2` (`n = 3, k = 1`). -/
def altPerm3Anticode : Finset (Equiv.Perm (Fin 3)) :=
  {1, c[0, 1, 2], c[0, 2, 1]}

lemma altPerm3Anticode_def :
    altPerm3Anticode = ({1, c[0, 1, 2], c[0, 2, 1]} : Finset (Equiv.Perm (Fin 3))) := rfl

/-- Membership characterization for `altPerm3Anticode`. -/
@[simp, grind =] theorem mem_altPerm3Anticode {σ : Equiv.Perm (Fin 3)} :
    σ ∈ altPerm3Anticode ↔ σ = 1 ∨ σ = c[0, 1, 2] ∨ σ = c[0, 2, 1] := by
  simp [altPerm3Anticode_def]

/-- Sharpness witness for the `k + 2 < n` uniqueness threshold in `DelAnticodeConjecture`
at `n = 3, k = 1`: `altPerm3Anticode` is a `1`-anticode of size `3 = Nat.descFactorial 3 1` that
is not equal to `delCylinder α A` for any `α` and `A` with `A.card = 1`. -/
theorem not_exists_delCylinder_eq_altPerm3Anticode :
    IsDelAnticode 3 1 altPerm3Anticode ∧
      altPerm3Anticode.card = Nat.descFactorial 3 1 ∧
      ¬ ∃ α : Equiv.Perm (Fin 3), ∃ A : Finset (Fin 3),
        A.card = 1 ∧ altPerm3Anticode = delCylinder α A := by
  have h12 : (1 : Equiv.Perm (Fin 3)).delDist c[0, 1, 2] ≤ 1 :=
    delDist_le_iff.mpr ⟨{0}, le_rfl, by decide⟩
  have h13 : (1 : Equiv.Perm (Fin 3)).delDist c[0, 2, 1] ≤ 1 :=
    delDist_le_iff.mpr ⟨{2}, le_rfl, by decide⟩
  have h23 : (c[0, 1, 2] : Equiv.Perm (Fin 3)).delDist c[0, 2, 1] ≤ 1 :=
    delDist_le_iff.mpr ⟨{1}, le_rfl, by decide⟩
  have hanti : IsDelAnticode 3 1 altPerm3Anticode := by
    intro x hx y hy
    simp only [altPerm3Anticode_def, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · exact h12
    · exact h13
    · rwa [delDist_comm]
    · simp
    · exact h23
    · rwa [delDist_comm]
    · rwa [delDist_comm]
    · simp
  refine ⟨hanti, by decide, ?_⟩
  rintro ⟨α, A, hAcard, hEq⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAcard
  have h1_mem : (1 : Equiv.Perm (Fin 3)) ∈ delCylinder α {a} := by
    rw [← hEq, altPerm3Anticode_def]; simp
  have hc1_mem : (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∈ delCylinder α {a} := by
    rw [← hEq, altPerm3Anticode_def]; simp
  have hc2_mem : (c[0, 2, 1] : Equiv.Perm (Fin 3)) ∈ delCylinder α {a} := by
    rw [← hEq, altPerm3Anticode_def]; simp
  have heq1 : (c[0, 1, 2] : Equiv.Perm (Fin 3)).del {a} = (1 : Equiv.Perm (Fin 3)).del {a} :=
    (mem_delCylinder.mp hc1_mem).trans (mem_delCylinder.mp h1_mem).symm
  have heq2 : (c[0, 2, 1] : Equiv.Perm (Fin 3)).del {a} = (1 : Equiv.Perm (Fin 3)).del {a} :=
    (mem_delCylinder.mp hc2_mem).trans (mem_delCylinder.mp h1_mem).symm
  fin_cases a
  · exact absurd heq2 (by decide)
  · exact absurd heq1 (by decide)
  · exact absurd heq1 (by decide)

end Witnesses

end Papers.arxiv_2403_02276
