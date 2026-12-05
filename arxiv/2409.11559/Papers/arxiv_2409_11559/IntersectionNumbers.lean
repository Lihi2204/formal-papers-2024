module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Parity
public import Papers.arxiv_2409_11559.SubtreeInvariance

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Intersection Numbers and Additive Formulas for $M$, $\delta$, and $g$

This module formalizes intersection numbers $I(X, Y)$ and $I(\alpha)$, per-arrow multiplicities
$M_\alpha(\mathcal{T})$, the single-arrow difference identity $M(\mathcal{T}_\alpha) -
M_\alpha(\mathcal{T}) = I(\alpha)$, and the additive decomposition formulas for $M(\mathcal{T})$,
$\delta(\mathcal{T})$, and $g(\mathcal{T}) - 1$ over single arrows and partitions when every
nonzero arrow is decorated by $1$, under standard Lean axioms, following Cassou-Noguès and Daigle
(`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.interNum`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowInterNum`: intersection numbers $I(X, Y)$ and
  $I(\alpha)$, with `interNum_comm`, `interNum_union_self`, `interNum_partition`,
  `sum_offDiag_interNum_fin`, `even_interNum_self`, `arrowInterNum_eq_sum`,
  `arrowInterNum_eq_f_mul_pVal`, `f_dvd_interNum_singleton`, `Iso.interNum_eq`,
  `Iso.arrowInterNum_eq`, `PseudoRootedTree.interNum_subTree`,
  `PseudoRootedTree.arrowInterNum_subTree`.
* `Papers.arxiv_2409_11559.DecoratedTree.arrowM`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_eq_sum_arrowM`: per-arrow multiplicity
  $M_\alpha(\mathcal{T})$ and $M(\mathcal{T}) = \sum_{\alpha} M_\alpha(\mathcal{T})$.
* `Papers.arxiv_2409_11559.PseudoRootedTree.M_arrowSubTree_sub_arrowM`:
  $M(\mathcal{T}_\alpha) - M_\alpha(\mathcal{T}) = I(\alpha)$.
* `Papers.arxiv_2409_11559.PseudoRootedTree.M_eq_sum_arrowSubTree_sub_interNum`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.M_eq_sum_subTree_sub_interNum_partition`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.M_eq_sum_subTree_sub_interNum_partition_fin`:
  additive formulas for $M(\mathcal{T})$.
* `Papers.arxiv_2409_11559.PseudoRootedTree.deltaInv_eq_sum_arrowSubTree_add_half_interNum`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.deltaInv_eq_sum_subTree_add_interNum_partition`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.genus_sub_one_eq_sum_arrowSubTree_add_half_interNum`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.genus_sub_one_eq_sum_subTree_add_interNum_partition`:
  additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$.

## Source correspondence

* Intersection numbers $I(X, Y)$ and $I(\alpha)$ — `DecoratedTree.interNum`,
  `DecoratedTree.arrowInterNum`, `DecoratedTree.arrowInterNum_eq_sum`,
  `DecoratedTree.arrowInterNum_eq_f_mul_pVal`, `DecoratedTree.f_dvd_interNum_singleton`,
  `PseudoRootedTree.interNum_subTree`, `PseudoRootedTree.arrowInterNum_subTree`
* Symmetry and partition identities (`fgfvgertjuIPPWeCdEew8hju834hnf893krfcnfFVH6t8`) —
  `DecoratedTree.interNum_comm`, `DecoratedTree.interNum_union_self`,
  `DecoratedTree.interNum_partition`, `DecoratedTree.sum_offDiag_interNum_fin`,
  `DecoratedTree.even_interNum_self`
* Per-arrow multiplicity $M_\alpha(\mathcal{T})$ — `DecoratedTree.arrowM`,
  `DecoratedTree.M_eq_sum_arrowM`
* Single-arrow difference identity (`0d9f09gf909s990q9e0j3m3mn2mnm2moeiu83cdwx4`) —
  `PseudoRootedTree.M_arrowSubTree_sub_arrowM`
* Additive formulas for $M(\mathcal{T})$ (`2wsxcdr45tfvbhy7ujnmEli7tfvbnmki90`) —
  `PseudoRootedTree.M_eq_sum_arrowSubTree_sub_interNum`,
  `PseudoRootedTree.M_eq_sum_subTree_sub_interNum_partition`
* Additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$ (`9837487239rpejf9d88`) —
  `PseudoRootedTree.deltaInv_eq_sum_arrowSubTree_add_half_interNum`,
  `PseudoRootedTree.deltaInv_eq_sum_subTree_add_interNum_partition`,
  `PseudoRootedTree.genus_sub_one_eq_sum_arrowSubTree_add_half_interNum`,
  `PseudoRootedTree.genus_sub_one_eq_sum_subTree_add_interNum_partition`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u v

/-! ### Intersection numbers $I(X, Y)$ and $I(\alpha)$ -/

namespace DecoratedTree

section IntersectionNumbers

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The intersection number $I(X, Y) = \sum_{(\alpha, \beta) \in X \times Y, \, \alpha \neq \beta}
Q^*(\gamma_{\alpha, \beta}) f(\alpha) f(\beta)$ of two arrow subsets $X, Y \subseteq \mathcal{A}$.
-/
noncomputable def interNum (T : DecoratedTree V A) (X Y : Finset A) : ℤ := by
  classical
  exact ∑ p ∈ (X ×ˢ Y).filter (fun p ↦ p.1 ≠ p.2),
    T.pathQStar (T.uniquePath (.inr p.1) (.inr p.2)) * T.f p.1 * T.f p.2

/-- Product-sum formula for `DecoratedTree.interNum`. -/
theorem interNum_def [DecidableEq A] (T : DecoratedTree V A) (X Y : Finset A) :
    T.interNum X Y =
      ∑ p ∈ (X ×ˢ Y).filter (fun p ↦ p.1 ≠ p.2),
        T.pathQStar (T.uniquePath (.inr p.1) (.inr p.2)) * T.f p.1 * T.f p.2 := by
  dsimp only [interNum]
  congr 1; ext; simp

/-- Double-sum formula $I(X, Y) = \sum_{\alpha \in X} \sum_{\beta \in Y \setminus \{\alpha\}}
Q^*(\gamma_{\alpha, \beta}) f(\alpha) f(\beta)$. -/
theorem interNum_eq_sum_erase [DecidableEq A] (T : DecoratedTree V A) (X Y : Finset A) :
    T.interNum X Y =
      ∑ α ∈ X, ∑ β ∈ Y.erase α,
        T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f α * T.f β := by
  rw [T.interNum_def, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_erase.mpr ⟨hp.2.symm, hp.1.2⟩⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨α, β⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_erase] at h
      exact ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2⟩, h.2.1.symm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

@[simp]
theorem interNum_empty_left (T : DecoratedTree V A) (Y : Finset A) : T.interNum ∅ Y = 0 := by
  classical rw [T.interNum_def]; simp

@[simp]
theorem interNum_empty_right (T : DecoratedTree V A) (X : Finset A) : T.interNum X ∅ = 0 := by
  classical rw [T.interNum_def]; simp

@[simp]
theorem interNum_singleton_self (T : DecoratedTree V A) (α : A) : T.interNum {α} {α} = 0 := by
  classical rw [T.interNum_eq_sum_erase]; simp

theorem interNum_singleton_left [DecidableEq A] (T : DecoratedTree V A) (α : A) (Y : Finset A) :
    T.interNum {α} Y =
      ∑ β ∈ Y.erase α, T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f α * T.f β := by
  rw [T.interNum_eq_sum_erase, Finset.sum_singleton]

theorem interNum_singleton_singleton (T : DecoratedTree V A) {α β : A} (hne : α ≠ β) :
    T.interNum {α} {β} = T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f α * T.f β := by
  classical
  rw [T.interNum_singleton_left, Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]

/-- Symmetry $I(X, Y) = I(Y, X)$ of intersection numbers. -/
theorem interNum_comm (T : DecoratedTree V A) (X Y : Finset A) :
    T.interNum X Y = T.interNum Y X := by
  classical
  rw [T.interNum_def, T.interNum_def]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨β, α⟩ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2.symm⟩, rfl⟩)
    (fun ⟨α, β⟩ _ ↦ by
      dsimp only; rw [← T.uniquePath_reverse (.inr α) (.inr β), T.pathQStar_reverse]; ring)

theorem interNum_singleton_right [DecidableEq A] (T : DecoratedTree V A) (X : Finset A) (β : A) :
    T.interNum X {β} =
      ∑ α ∈ X.erase β, T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f α * T.f β := by
  rw [T.interNum_comm, T.interNum_singleton_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← T.uniquePath_reverse (.inr α) (.inr β), T.pathQStar_reverse]; ring

/-- Additivity of $I(X, Y)$ in the first argument on disjoint unions. -/
theorem interNum_union_left [DecidableEq A] (T : DecoratedTree V A) {X₁ X₂ : Finset A}
    (hdisj : Disjoint X₁ X₂) (Y : Finset A) :
    T.interNum (X₁ ∪ X₂) Y = T.interNum X₁ Y + T.interNum X₂ Y := by
  rw [T.interNum_eq_sum_erase, T.interNum_eq_sum_erase, T.interNum_eq_sum_erase,
    Finset.sum_union hdisj]

/-- Additivity of $I(X, Y)$ in the second argument on disjoint unions. -/
theorem interNum_union_right [DecidableEq A] (T : DecoratedTree V A) (X : Finset A)
    {Y₁ Y₂ : Finset A} (hdisj : Disjoint Y₁ Y₂) :
    T.interNum X (Y₁ ∪ Y₂) = T.interNum X Y₁ + T.interNum X Y₂ := by
  rw [T.interNum_comm, T.interNum_union_left hdisj, T.interNum_comm Y₁, T.interNum_comm Y₂]

/-- Additivity of $I(X, Y)$ in the first argument over a pairwise disjoint `biUnion`. -/
theorem interNum_biUnion_left [DecidableEq A] {ι : Type*} (T : DecoratedTree V A) (s : Finset ι)
    (g : ι → Finset A) (hdisj : (s : Set ι).PairwiseDisjoint g) (Y : Finset A) :
    T.interNum (s.biUnion g) Y = ∑ i ∈ s, T.interNum (g i) Y := by
  rw [T.interNum_eq_sum_erase, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (T.interNum_eq_sum_erase (g i) Y).symm

/-- Additivity of $I(X, Y)$ in the second argument over a pairwise disjoint `biUnion`. -/
theorem interNum_biUnion_right [DecidableEq A] {ι : Type*} (T : DecoratedTree V A) (X : Finset A)
    (s : Finset ι) (g : ι → Finset A) (hdisj : (s : Set ι).PairwiseDisjoint g) :
    T.interNum X (s.biUnion g) = ∑ i ∈ s, T.interNum X (g i) := by
  rw [T.interNum_comm, T.interNum_biUnion_left s g hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ T.interNum_comm (g i) X

/-- Disjoint-union quadratic identity $I(X \cup Y, X \cup Y) = I(X, X) + 2 I(X, Y) + I(Y, Y)$. -/
theorem interNum_union_self [DecidableEq A] (T : DecoratedTree V A) {X Y : Finset A}
    (hdisj : Disjoint X Y) :
    T.interNum (X ∪ Y) (X ∪ Y) = T.interNum X X + 2 * T.interNum X Y + T.interNum Y Y := by
  rw [T.interNum_union_left hdisj, T.interNum_union_right X hdisj,
    T.interNum_union_right Y hdisj, T.interNum_comm Y X]
  ring

/-- For every subset $X \subseteq \mathcal{A}$, the self-intersection number $I(X, X)$ is even. -/
theorem even_interNum_self (T : DecoratedTree V A) (X : Finset A) : Even (T.interNum X X) := by
  classical
  induction X using Finset.induction_on with
  | empty => rw [T.interNum_empty_left]; exact Even.zero
  | @insert α s hα ih =>
    rw [← Finset.singleton_union,
      T.interNum_union_self (Finset.disjoint_singleton_left.mpr hα),
      T.interNum_singleton_self, zero_add]
    exact (even_two_mul _).add ih

/-- Partition decomposition $I(\bigcup_{i \in s} g_i, \bigcup_{i \in s} g_i) =
\sum_{i \in s} I(g_i, g_i) + \sum_{(i, j) \in s^{\mathrm{off}}} I(g_i, g_j)$. -/
theorem interNum_biUnion_self [DecidableEq A] {ι : Type*}
    (T : DecoratedTree V A) (s : Finset ι) (g : ι → Finset A)
    (hdisj : (s : Set ι).PairwiseDisjoint g) :
    T.interNum (s.biUnion g) (s.biUnion g) =
      ∑ i ∈ s, T.interNum (g i) (g i) + ∑ p ∈ s.offDiag, T.interNum (g p.1) (g p.2) := by
  classical
  rw [T.interNum_biUnion_left s g hdisj,
    Finset.sum_congr rfl (fun i _ ↦ T.interNum_biUnion_right (g i) s g hdisj),
    ← Finset.sum_product']
  have hpart : (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 = p.2) ∪ s.offDiag = s ×ˢ s := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]; tauto
  have hdisj_p : Disjoint ((s ×ˢ s).filter (fun p : ι × ι ↦ p.1 = p.2)) s.offDiag :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
      (Finset.mem_offDiag.mp h2).2.2 (Finset.mem_filter.mp h1).2
  rw [← hpart, Finset.sum_union hdisj_p]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦
      Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2)))
    (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
    (fun ⟨a, b⟩ h ↦ by rw [(Finset.mem_filter.mp h).2])

/-- Partition decomposition of $I(\mathcal{A} \setminus \mathcal{A}_0,
\mathcal{A} \setminus \mathcal{A}_0)$ over a partition $\mathcal{P}$ of
$\mathcal{A} \setminus \mathcal{A}_0$. -/
theorem interNum_partition [DecidableEq A] (T : DecoratedTree V A) (P : Finset (Finset A))
    (hP_disj : (P : Set (Finset A)).PairwiseDisjoint id)
    (hP_cov : P.biUnion id = T.nonZeroArrows) :
    T.interNum T.nonZeroArrows T.nonZeroArrows =
      ∑ X ∈ P, T.interNum X X + ∑ p ∈ P.offDiag, T.interNum p.1 p.2 := by
  rw [← hP_cov]; exact T.interNum_biUnion_self P id hP_disj

/-- Ordered-pair symmetry identity $\sum_{i \neq j} I(X_i, X_j) = 2 \sum_{i < j} I(X_i, X_j)$
for a `Fin n`-indexed family of arrow subsets. -/
theorem sum_offDiag_interNum_fin (T : DecoratedTree V A) {n : ℕ} (X : Fin n → Finset A) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, T.interNum (X p.1) (X p.2) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.interNum (X i) (X j) := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hpart : (Finset.univ : Finset (Fin n)).offDiag = U ∪ L := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, U, L]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint U L := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsymm : ∑ p ∈ L, T.interNum (X p.1) (X p.2) = ∑ p ∈ U, T.interNum (X p.1) (X p.2) :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h).2⟩, rfl⟩)
      (fun p _ ↦ T.interNum_comm (X p.1) (X p.2))
  have hU : ∑ p ∈ U, T.interNum (X p.1) (X p.2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.interNum (X i) (X j) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ h ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hpart, Finset.sum_union hdisj, hsymm, hU, two_mul]

/-- Partition decomposition of $I(\mathcal{A} \setminus \mathcal{A}_0,
\mathcal{A} \setminus \mathcal{A}_0)$ for a `Fin n`-indexed partition. -/
theorem interNum_partition_fin [DecidableEq A] (T : DecoratedTree V A) {n : ℕ}
    (X : Fin n → Finset A) (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.nonZeroArrows) :
    T.interNum T.nonZeroArrows T.nonZeroArrows =
      ∑ i : Fin n, T.interNum (X i) (X i) +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.interNum (X i) (X j) := by
  rw [← hX_cov, T.interNum_biUnion_self Finset.univ X (fun _ _ _ _ hne ↦ hX_disj hne),
    T.sum_offDiag_interNum_fin X]

/-- The single-arrow intersection number
$I(\alpha) = I(\{\alpha\}, (\mathcal{A} \setminus \mathcal{A}_0) \setminus \{\alpha\})$. -/
noncomputable def arrowInterNum (T : DecoratedTree V A) (α : A) : ℤ := by
  classical
  exact T.interNum {α} (T.nonZeroArrows.erase α)

theorem arrowInterNum_def [DecidableEq A] (T : DecoratedTree V A) (α : A) :
    T.arrowInterNum α = T.interNum {α} (T.nonZeroArrows.erase α) := by
  dsimp only [arrowInterNum]; congr 1; ext; simp

/-- Explicit sum formula for $I(\alpha)$. -/
theorem arrowInterNum_eq_sum [DecidableEq A] (T : DecoratedTree V A) (α : A) :
    T.arrowInterNum α =
      ∑ β ∈ T.nonZeroArrows.erase α,
        T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f α * T.f β := by
  rw [T.arrowInterNum_def, T.interNum_singleton_left, Finset.erase_idem]

/-- Equivalence $I(\alpha) = I(\{\alpha\}, \mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem arrowInterNum_eq_interNum_singleton (T : DecoratedTree V A) (α : A) :
    T.arrowInterNum α = T.interNum {α} T.nonZeroArrows := by
  classical rw [T.arrowInterNum_eq_sum, T.interNum_singleton_left]

/-- Summing $I(\alpha)$ over $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$ yields
$I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem sum_arrowInterNum (T : DecoratedTree V A) :
    ∑ α ∈ T.nonZeroArrows, T.arrowInterNum α = T.interNum T.nonZeroArrows T.nonZeroArrows := by
  classical
  rw [T.interNum_eq_sum_erase]
  exact Finset.sum_congr rfl fun α _ ↦ T.arrowInterNum_eq_sum α

/-- Divisibility $f(\alpha) \mid I(\{\alpha\}, Y)$ for every arrow $\alpha$ and subset $Y$. -/
theorem f_dvd_interNum_singleton (T : DecoratedTree V A) (α : A) (Y : Finset A) :
    T.f α ∣ T.interNum {α} Y := by
  classical
  rw [T.interNum_singleton_left]
  exact Finset.dvd_sum fun β _ ↦ ⟨T.pathQStar (T.uniquePath (.inr α) (.inr β)) * T.f β, by ring⟩

/-- Divisibility $f(\alpha) \mid I(\alpha)$ for every arrow $\alpha$. -/
theorem f_dvd_arrowInterNum (T : DecoratedTree V A) (α : A) : T.f α ∣ T.arrowInterNum α :=
  T.arrowInterNum_eq_interNum_singleton α ▸ T.f_dvd_interNum_singleton α T.nonZeroArrows

/-- Identity $I(\alpha) = f(\alpha) p(\alpha, e_\alpha)$ where $e_\alpha$ is the unique edge
incident to $\alpha$. -/
theorem arrowInterNum_eq_f_mul_pVal_arrowEdge (T : DecoratedTree V A) (α : A) :
    T.arrowInterNum α = T.f α * T.pVal (.inr α) (T.arrowEdge α) := by
  classical
  rw [T.arrowInterNum_eq_sum, T.pVal_def, Finset.mul_sum]
  have hdir : T.arrowDir (.inr α) (T.arrowEdge α) = T.nonZeroArrows.erase α := by
    ext β
    rw [T.mem_arrowDir, Finset.mem_erase]
    refine ⟨fun ⟨hβ, hm⟩ ↦ ⟨fun h ↦ by subst h; simp at hm, hβ⟩, fun ⟨hne, hβ⟩ ↦ ⟨hβ, ?_⟩⟩
    have hnil : ¬(T.uniquePath (.inr α) (.inr β)).Nil :=
      SimpleGraph.Walk.not_nil_of_ne (Sum.inr_injective.ne hne.symm)
    have hsnd : (T.uniquePath (.inr α) (.inr β)).snd = T.arrowNeighbor α :=
      T.adj_inr_iff.mp ((T.uniquePath (.inr α) (.inr β)).adj_snd hnil)
    have hm : s(.inr α, (T.uniquePath (.inr α) (.inr β)).snd) ∈
        (T.uniquePath (.inr α) (.inr β)).edges :=
      (T.uniquePath (.inr α) (.inr β)).edge_firstDart hnil ▸
        List.mem_map_of_mem ((T.uniquePath (.inr α) (.inr β)).firstDart_mem_darts hnil)
    rwa [hsnd, ← T.arrowEdge_def] at hm
  refine Finset.sum_bij (fun β hβ ↦ ⟨β, hdir.symm ▸ hβ⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
    (fun β _ ↦ ⟨β.1, hdir ▸ β.2, Subtype.ext rfl⟩)
    (fun β _ ↦ by rw [T.xHatVal_eq_f_mul_pathQStar]; ring)

/-- Identity $I(\alpha) = f(\alpha) p(\alpha, \{v, \alpha\})$ for an edge $\{v, \alpha\}$ incident
to $\alpha$. -/
theorem arrowInterNum_eq_f_mul_pVal (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.arrowInterNum α = T.f α * T.pVal (.inr α) s(.inl v, .inr α) := by
  have he : s(.inl v, .inr α) = T.arrowEdge α :=
    T.mem_incidenceSet_inr_iff.mp ⟨T.graph.mem_edgeSet.mpr hadj, Sym2.mem_mk_right _ _⟩
  rw [he]; exact T.arrowInterNum_eq_f_mul_pVal_arrowEdge α

/-- Isomorphism invariance of intersection numbers $I(X, Y)$. -/
theorem Iso.interNum_eq {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂}
    (φ : T₁.Iso T₂) (X Y : Finset A₁) :
    T₂.interNum (X.map φ.arrowEquiv.toEmbedding) (Y.map φ.arrowEquiv.toEmbedding) =
      T₁.interNum X Y := by
  classical
  rw [T₁.interNum_eq_sum_erase, T₂.interNum_eq_sum_erase, Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.map_erase, Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [Equiv.coe_toEmbedding]
  have hQ : T₂.pathQStar (T₂.uniquePath (.inr (φ.arrowEquiv α)) (.inr (φ.arrowEquiv β))) =
      T₁.pathQStar (T₁.uniquePath (.inr α) (.inr β)) := by
    rw [← φ.cellEquiv_inr α, ← φ.cellEquiv_inr β]
    exact (congrArg T₂.pathQStar (φ.uniquePath_map (.inr α) (.inr β))).trans (φ.pathQStar_eq _)
  rw [hQ, φ.f_apply, φ.f_apply]

/-- Isomorphism invariance of single-arrow intersection numbers $I(\alpha)$. -/
theorem Iso.arrowInterNum_eq {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂}
    (φ : T₁.Iso T₂) (α : A₁) :
    T₂.arrowInterNum (φ.arrowEquiv α) = T₁.arrowInterNum α := by
  rw [T₁.arrowInterNum_eq_interNum_singleton, T₂.arrowInterNum_eq_interNum_singleton]
  have h1 : ({φ.arrowEquiv α} : Finset A₂) = ({α} : Finset A₁).map φ.arrowEquiv.toEmbedding := by
    simp
  have h2 : T₂.nonZeroArrows = T₁.nonZeroArrows.map φ.arrowEquiv.toEmbedding := by
    ext β
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hβ ↦ ⟨φ.arrowEquiv.symm β,
      (φ.mem_nonZeroArrows_iff _).mp (by simpa using hβ), by simp⟩,
      fun ⟨γ, hγ, h⟩ ↦ h ▸ (φ.mem_nonZeroArrows_iff γ).mpr hγ⟩
  rw [h1, h2]; exact φ.interNum_eq {α} T₁.nonZeroArrows

end IntersectionNumbers

/-! ### Per-arrow multiplicity $M_\alpha(\mathcal{T})$ -/

section ArrowMultiplicity

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The per-arrow multiplicity $M_\alpha(\mathcal{T}) = -\sum_{v \in \mathcal{V} \cup
\mathcal{A}_0} x_{v, \alpha} (\delta_v - 2)$. -/
noncomputable def arrowM (T : DecoratedTree V A) (α : A) : ℤ := by
  classical
  exact -∑ v ∈ T.zeroCells,
    (if h : v ≠ .inr α then T.xVal v α h else 0) * ((T.valency v : ℤ) - 2)

theorem arrowM_def [DecidableEq V] [DecidableEq A] (T : DecoratedTree V A) (α : A) :
    T.arrowM α = -∑ v ∈ T.zeroCells,
      (if h : v ≠ .inr α then T.xVal v α h else 0) * ((T.valency v : ℤ) - 2) := by
  dsimp only [arrowM]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl

/-- For $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$, $M_\alpha(\mathcal{T})$ can be written
without a conditional guard using `zeroCells.attach`. -/
theorem arrowM_eq_sum_attach (T : DecoratedTree V A) {α : A} (hα : α ∈ T.nonZeroArrows) :
    T.arrowM α = -∑ v ∈ T.zeroCells.attach,
      T.xVal v.1 α (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows (T.mem_zeroCells.mp v.2) hα) *
        ((T.valency v.1 : ℤ) - 2) := by
  classical
  rw [T.arrowM_def, ← Finset.sum_attach T.zeroCells]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hne := T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows (T.mem_zeroCells.mp v.2) hα
  simp [hne]

/-- Global multiplicity decomposes as $M(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus
\mathcal{A}_0} M_\alpha(\mathcal{T})$. -/
theorem M_eq_sum_arrowM (T : DecoratedTree V A) :
    T.M = ∑ α ∈ T.nonZeroArrows, T.arrowM α := by
  classical
  rw [T.M_def]
  have hmult : ∀ v ∈ T.zeroCells,
      T.mult v * ((T.valency v : ℤ) - 2) =
        ∑ α ∈ T.nonZeroArrows,
          (if h : v ≠ .inr α then T.xVal v α h else 0) * ((T.valency v : ℤ) - 2) := by
    intro v hv
    rw [T.mult_eq_sum_nonZeroArrows (T.mem_zeroCells.mp hv), Finset.sum_mul,
      ← Finset.sum_attach T.nonZeroArrows]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hne := T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows (T.mem_zeroCells.mp hv) α.2
    simp [hne]
  rw [Finset.sum_congr rfl hmult, Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ (T.arrowM_def α).symm

end ArrowMultiplicity

end DecoratedTree

/-! ### Subtree preservation of intersection numbers -/

namespace PseudoRootedTree

private theorem map_univ_subtype_val {A : Type u} (X : Finset A) :
    (Finset.univ : Finset { α : A // α ∈ X }).map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
  ext α
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hα ↦ ⟨⟨α, hα⟩, rfl⟩⟩

section SubTreeIntersectionNumbers

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Intersection numbers of subsets $Y, Z \subseteq X$ are preserved in the pseudo-rooted subtree
$\mathcal{T}_X$: $I_{\mathcal{T}_X}(Y, Z) = I_{\mathcal{T}}(Y, Z)$. -/
theorem interNum_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (Y Z : Finset { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.interNum
        (Y.map ⟨Sum.inl, Sum.inl_injective⟩) (Z.map ⟨Sum.inl, Sum.inl_injective⟩) =
      T.tree.interNum
        (Y.map ⟨Subtype.val, Subtype.val_injective⟩)
        (Z.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let S := (T.subTree X hX_sub hX_ne).tree
  let eL : { α : A // α ∈ X } ↪
      { α : A // α ∈ X } ⊕ { u : T.SubTreeVert X // T.subTreeCoeff X u ≠ 1 } :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let eV : { α : A // α ∈ X } ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  change S.interNum (Y.map eL) (Z.map eL) = T.tree.interNum (Y.map eV) (Z.map eV)
  rw [S.interNum_eq_sum_erase, T.tree.interNum_eq_sum_erase, Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.map_erase, ← Finset.map_erase, Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [eL, eV, Function.Embedding.coeFn_mk, S]
  rw [T.pathQStar_subTree_inr X hX_sub hX_ne α β, T.subTree_f_inl, T.subTree_f_inl]

/-- The nonzero arrows of $\mathcal{T}_X$ equal the image of `Finset.univ` under `Sum.inl`. -/
theorem nonZeroArrows_subTree_eq (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.nonZeroArrows =
      (Finset.univ : Finset { α : A // α ∈ X }).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext a
  simp only [T.mem_nonZeroArrows_subTree_iff, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, eq_comm]

/-- Self-intersection number preservation $I_{\mathcal{T}_X}(X, X) = I_{\mathcal{T}}(X, X)$. -/
theorem interNum_subTree_nonZeroArrows (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.interNum
        (T.subTree X hX_sub hX_ne).tree.nonZeroArrows
        (T.subTree X hX_sub hX_ne).tree.nonZeroArrows =
      T.tree.interNum X X := by
  rw [T.nonZeroArrows_subTree_eq X hX_sub hX_ne,
    T.interNum_subTree X hX_sub hX_ne Finset.univ Finset.univ, map_univ_subtype_val]

/-- Single-arrow intersection number in $\mathcal{T}_X$:
$I_{\mathcal{T}_X}(\alpha) = I_{\mathcal{T}}(\{\alpha\}, X)$ for $\alpha \in X$. -/
theorem arrowInterNum_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (α : { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.arrowInterNum (.inl α) = T.tree.interNum {α.1} X := by
  let eL : { γ : A // γ ∈ X } ↪
      { γ : A // γ ∈ X } ⊕ { u : T.SubTreeVert X // T.subTreeCoeff X u ≠ 1 } :=
    ⟨Sum.inl, Sum.inl_injective⟩
  have hsing₁ : ({eL α} : Finset _) = ({α} : Finset _).map eL := by simp
  have hsing₂ : ({α.1} : Finset A) = ({α} : Finset _).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp
  rw [DecoratedTree.arrowInterNum_eq_interNum_singleton,
    T.nonZeroArrows_subTree_eq X hX_sub hX_ne]
  change (T.subTree X hX_sub hX_ne).tree.interNum {eL α} (Finset.univ.map eL) = _
  rw [hsing₁, T.interNum_subTree X hX_sub hX_ne {α} Finset.univ, ← hsing₂, map_univ_subtype_val]

end SubTreeIntersectionNumbers

/-! ### Single-arrow difference identity -/

section SingleArrowDiff

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Replacing the decoration of a single arrow `β` by `0` leaves the underlying tree, all edge
decorations, and the pseudo-root unchanged (turning `β` into a zero-arrow, equivalent to
subdividing its incident edge and deleting `β`). -/
private def zeroOutArrow [DecidableEq A] (T : PseudoRootedTree V A) (β : A) :
    PseudoRootedTree V A where
  tree :=
    { graph := T.tree.graph
      is_tree := T.tree.is_tree
      arrow_valency_one := T.tree.arrow_valency_one
      f := fun γ ↦ if γ = β then 0 else T.tree.f γ
      q := T.tree.q
      q_arrow := T.tree.q_arrow
      q_coprime := T.tree.q_coprime }
  root := T.root
  is_pseudoRoot := T.is_pseudoRoot

private theorem zeroOutArrow_xVal [DecidableEq A] (T : PseudoRootedTree V A) {α β : A}
    (hne : α ≠ β) (x : V ⊕ A) (hx : x ≠ .inr α) :
    (zeroOutArrow T β).tree.xVal x α hx = T.tree.xVal x α hx := by
  classical
  let T₀ := zeroOutArrow T β
  rw [T₀.tree.xVal_eq_f_mul_prod_support, T.tree.xVal_eq_f_mul_prod_support]
  have hf : T₀.tree.f α = T.tree.f α := by simp [T₀, zeroOutArrow, hne]
  rw [hf]
  congr 1

private theorem zeroOutArrow_M_arrowSubTree [DecidableEq A] (T : PseudoRootedTree V A)
    {α β : A} (hα : α ∈ T.tree.nonZeroArrows) (hne : α ≠ β)
    (hα₀ : α ∈ (zeroOutArrow T β).tree.nonZeroArrows) :
    ((zeroOutArrow T β).arrowSubTree hα₀).tree.M = (T.arrowSubTree hα).tree.M := by
  let T₀ := zeroOutArrow T β
  have hsub₀ : ({α} : Finset A) ⊆ T₀.tree.nonZeroArrows := Finset.singleton_subset_iff.mpr hα₀
  have hsub : ({α} : Finset A) ⊆ T.tree.nonZeroArrows := Finset.singleton_subset_iff.mpr hα
  have hne_s : ({α} : Finset A).Nonempty := Finset.singleton_nonempty α
  rw [T₀.arrowSubTree_def hα₀, T.arrowSubTree_def hα]
  let eV : T₀.SubTreeVert {α} ≃ T.SubTreeVert {α} :=
    { toFun := fun u ↦ ⟨u.1, u.2⟩
      invFun := fun u ↦ ⟨u.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcoeff : ∀ u : T₀.SubTreeVert {α},
      T₀.subTreeCoeff {α} u = T.subTreeCoeff {α} (eV u) := fun u ↦ by
    rw [T₀.subTreeCoeff_singleton α u, T.subTreeCoeff_singleton α (eV u)]
    rfl
  let eOld : T₀.SubTreeVert {α} ⊕ { γ : A // γ ∈ ({α} : Finset A) } ≃
      T.SubTreeVert {α} ⊕ { γ : A // γ ∈ ({α} : Finset A) } :=
    eV.sumCongr (Equiv.refl _)
  let eArr : { γ : A // γ ∈ ({α} : Finset A) } ⊕
        { u : T₀.SubTreeVert {α} // T₀.subTreeCoeff {α} u ≠ 1 } ≃
      { γ : A // γ ∈ ({α} : Finset A) } ⊕
        { u : T.SubTreeVert {α} // T.subTreeCoeff {α} u ≠ 1 } :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquiv eV fun u ↦ by rw [hcoeff u])
  have hold_map : ∀ x₀ : T₀.SubTreeVert {α} ⊕ { γ : A // γ ∈ ({α} : Finset A) },
      Equiv.sumCongr eV eArr (T₀.subTreeOldIncl {α} x₀) = T.subTreeOldIncl {α} (eOld x₀) := by
    rintro (u | γ) <;> rfl
  have hprime_map : ∀ x₀ : T₀.SubTreeVert {α} ⊕ { γ : A // γ ∈ ({α} : Finset A) },
      T.subTreePrimeIncl {α} (eOld x₀) = T₀.subTreePrimeIncl {α} x₀ := by
    rintro (u | γ)
    · simp [eOld]; rfl
    · simp [eOld]
  have hadded_map : ∀ w : { u : T₀.SubTreeVert {α} // T₀.subTreeCoeff {α} u ≠ 1 },
      Equiv.sumCongr eV eArr (.inr (.inr w)) = .inr (.inr ⟨eV w.1, hcoeff w.1 ▸ w.2⟩) :=
    fun _ ↦ rfl
  let φ : (T₀.subTree {α} hsub₀ hne_s).tree.Iso (T.subTree {α} hsub hne_s).tree :=
    { vertEquiv := eV
      arrowEquiv := eArr
      adj_iff := fun x y ↦ by
        rcases T₀.subTree_cell_old_or_added {α} x with ⟨x₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
          rcases T₀.subTree_cell_old_or_added {α} y with ⟨y₀, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hold_map x₀, hold_map y₀, T.subTree_adj_old_iff, T₀.subTree_adj_old_iff,
            hprime_map x₀, hprime_map y₀]
          rfl
        · rw [hold_map x₀, hadded_map w₂, T.subTree_adj_added_right_iff,
            T₀.subTree_adj_added_right_iff]
          rcases x₀ with u | γ <;> simp [eOld]
        · rw [hadded_map w₁, hold_map y₀, T.subTree_adj_added_iff, T₀.subTree_adj_added_iff]
          rcases y₀ with u | γ <;> simp [eOld]
        · rw [hadded_map w₁, hadded_map w₂, T.subTree_adj_added_iff, T₀.subTree_adj_added_iff]
          simp
      f_map := fun a ↦ by
        rcases a with ⟨γ, hγ⟩ | w
        · have hγα : γ = α := Finset.mem_singleton.mp hγ
          subst hγα
          change (T.subTree {γ} hsub hne_s).tree.f (.inl ⟨γ, hγ⟩) =
            (T₀.subTree {γ} hsub₀ hne_s).tree.f (.inl ⟨γ, hγ⟩)
          rw [T.subTree_f_inl, T₀.subTree_f_inl]
          simp [T₀, zeroOutArrow, hne]
        · change (T.subTree {α} hsub hne_s).tree.f (.inr ⟨eV w.1, hcoeff w.1 ▸ w.2⟩) =
            (T₀.subTree {α} hsub₀ hne_s).tree.f (.inr w)
          rw [T.subTree_f_inr, T₀.subTree_f_inr]
      adjDec_map := fun {x y} h₁ h₂ ↦ by
        rcases T₀.subTree_cell_old_or_added {α} x with ⟨x₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
          rcases T₀.subTree_cell_old_or_added {α} y with ⟨y₀, rfl⟩ | ⟨w₂, rfl⟩
        · have h₂' := hold_map x₀ ▸ hold_map y₀ ▸ h₂
          refine (DecoratedTree.adjDec_congr _ (hold_map x₀) (hold_map y₀) h₂ h₂').trans ?_
          rw [T.subTree_adjDec_old {α} hsub hne_s h₂', T₀.subTree_adjDec_old {α} hsub₀ hne_s h₁]
          have hT : T.tree.graph.Adj (T₀.subTreePrimeIncl {α} x₀)
              (T₀.subTreePrimeIncl {α} y₀) :=
            hprime_map x₀ ▸ hprime_map y₀ ▸ (T.subTree_adj_old_iff _ _ _ _ _).mp h₂'
          refine (DecoratedTree.adjDec_congr _ (hprime_map x₀) (hprime_map y₀) _ hT).trans ?_
          rw [T.tree.adjDec_def, T₀.tree.adjDec_def, T.tree.incDec_def, T₀.tree.incDec_def]
          rfl
        · rcases x₀ with u | γ
          · cases Sum.inl.inj ((T₀.subTree_adj_added_iff {α} hsub₀ hne_s w₂ (.inl u)).mp h₁.symm)
            let w₂' : { u : T.SubTreeVert {α} // T.subTreeCoeff {α} u ≠ 1 } :=
              ⟨eV w₂.1, hcoeff w₂.1 ▸ w₂.2⟩
            have h₂' : (T.subTree {α} hsub hne_s).tree.graph.Adj (.inl w₂'.1) (.inr (.inr w₂')) :=
              by simp [w₂']
            exact (DecoratedTree.adjDec_congr _ rfl rfl h₂ h₂').trans
              ((T.subTree_adjDec_added {α} hsub hne_s w₂' h₂').trans
                ((hcoeff w₂.1).symm.trans (T₀.subTree_adjDec_added {α} hsub₀ hne_s w₂ h₁).symm))
          · have habs := (T₀.subTree_adj_added_right_iff {α} hsub₀ hne_s (.inr (.inl γ)) w₂).mp h₁
            cases habs
        · exact ((T.subTree {α} hsub hne_s).tree.adjDec_inr h₂).trans
            ((T₀.subTree {α} hsub₀ hne_s).tree.adjDec_inr h₁).symm
        · exact ((T.subTree {α} hsub hne_s).tree.adjDec_inr h₂).trans
            ((T₀.subTree {α} hsub₀ hne_s).tree.adjDec_inr h₁).symm }
  exact φ.M_eq.symm

private theorem M_arrowSubTree_sub_arrowM_aux (n : ℕ) :
    ∀ (T : PseudoRootedTree V A),
      T.tree.nonZeroArrows.card = n →
      (∀ γ ∈ T.tree.nonZeroArrows, T.tree.f γ = 1) →
      ∀ {α : A} (hα : α ∈ T.tree.nonZeroArrows),
        (T.arrowSubTree hα).tree.M - T.tree.arrowM α = T.tree.arrowInterNum α := by
  refine Nat.strongRecOn n fun m ih T hcard hf α hα ↦ ?_
  classical
  have hpos : 1 ≤ m := hcard ▸ Finset.one_le_card.mpr ⟨α, hα⟩
  by_cases hm1 : m = 1
  · have hsing : T.tree.nonZeroArrows = {α} := by
      obtain ⟨γ, hγ⟩ := Finset.card_eq_one.mp (hcard.trans hm1)
      exact (Finset.mem_singleton.mp (hγ ▸ hα)) ▸ hγ
    have hMsub : (T.arrowSubTree hα).tree.M = T.tree.M := by
      convert T.M_arrowSubTree_of_nonZeroArrows_eq_singleton hsing
    have hMα : T.tree.arrowM α = T.tree.M := by
      rw [T.tree.M_eq_sum_arrowM, hsing, Finset.sum_singleton]
    have hIα : T.tree.arrowInterNum α = 0 := by
      rw [T.tree.arrowInterNum_eq_sum, hsing, Finset.erase_singleton, Finset.sum_empty]
    rw [hMsub, hMα, hIα, sub_self]
  · obtain ⟨β, hβ_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hα]; omega : 0 < (T.tree.nonZeroArrows.erase α).card)
    obtain ⟨hβα, hβ⟩ := Finset.mem_erase.mp hβ_mem
    let T₀ := zeroOutArrow T β
    have hnz₀ : T₀.tree.nonZeroArrows = T.tree.nonZeroArrows.erase β := by
      ext γ
      simp only [DecoratedTree.mem_nonZeroArrows, Finset.mem_erase, T₀, zeroOutArrow]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hcard₀ : T₀.tree.nonZeroArrows.card < m := by
      rw [hnz₀, ← hcard]; exact Finset.card_erase_lt_of_mem hβ
    have hf₀ : ∀ γ ∈ T₀.tree.nonZeroArrows, T₀.tree.f γ = 1 := fun γ hγ ↦ by
      rw [hnz₀, Finset.mem_erase] at hγ
      simpa [T₀, zeroOutArrow, hγ.1] using hf γ hγ.2
    have hα₀ : α ∈ T₀.tree.nonZeroArrows := hnz₀ ▸ Finset.mem_erase.mpr ⟨hβα.symm, hα⟩
    have hih := ih _ hcard₀ T₀ rfl hf₀ hα₀
    have hM_eq : (T₀.arrowSubTree hα₀).tree.M = (T.arrowSubTree hα).tree.M :=
      zeroOutArrow_M_arrowSubTree T hα hβα.symm hα₀
    have hI_diff : T.tree.arrowInterNum α - T₀.tree.arrowInterNum α =
        T.tree.interNum {α} {β} := by
      have hβ_in : β ∈ T.tree.nonZeroArrows.erase α := Finset.mem_erase.mpr ⟨hβα, hβ⟩
      rw [T.tree.arrowInterNum_eq_sum, T₀.tree.arrowInterNum_eq_sum,
        T.tree.interNum_singleton_singleton hβα.symm, ← Finset.add_sum_erase _ _ hβ_in, hnz₀,
        Finset.erase_right_comm]
      have hsum_eq : ∑ γ ∈ (T.tree.nonZeroArrows.erase β).erase α,
            T₀.tree.pathQStar (T₀.tree.uniquePath (.inr α) (.inr γ)) * T₀.tree.f α * T₀.tree.f γ =
          ∑ γ ∈ (T.tree.nonZeroArrows.erase β).erase α,
            T.tree.pathQStar (T.tree.uniquePath (.inr α) (.inr γ)) * T.tree.f α * T.tree.f γ := by
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hγβ : γ ≠ β := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
        have hfα : T₀.tree.f α = T.tree.f α := by simp [T₀, zeroOutArrow, hβα.symm]
        have hfγ : T₀.tree.f γ = T.tree.f γ := by simp [T₀, zeroOutArrow, hγβ]
        rw [hfα, hfγ]; rfl
      rw [hsum_eq]; ring
    have hM_diff : T₀.tree.arrowM α = T.tree.arrowM α + T.tree.interNum {α} {β} := by
      have hzc₀ : T₀.tree.zeroCells = insert (.inr β) T.tree.zeroCells := by
        ext u
        simp only [DecoratedTree.mem_zeroCells, Finset.mem_insert]
        rcases u with v | γ
        · simp [DecoratedTree.isZeroCell_inl]
        · simp only [DecoratedTree.isZeroCell_inr, DecoratedTree.mem_zeroArrows,
            Sum.inr.injEq, T₀, zeroOutArrow]
          by_cases h : γ = β
          · subst h; simp
          · simp [h]
      have hnot_mem : (Sum.inr β : V ⊕ A) ∉ T.tree.zeroCells := by
        rw [T.tree.mem_zeroCells, T.tree.isZeroCell_inr, T.tree.mem_zeroArrows]
        exact T.tree.mem_nonZeroArrows.mp hβ
      rw [T₀.tree.arrowM_def, T.tree.arrowM_def, hzc₀, Finset.sum_insert hnot_mem]
      have hrest : ∑ v ∈ T.tree.zeroCells,
            (if h : v ≠ .inr α then T₀.tree.xVal v α h else 0) * ((T₀.tree.valency v : ℤ) - 2) =
          ∑ v ∈ T.tree.zeroCells,
            (if h : v ≠ .inr α then T.tree.xVal v α h else 0) * ((T.tree.valency v : ℤ) - 2) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with h
        · rw [zeroOutArrow_xVal T hβα.symm v h]; rfl
        · rfl
      have hne_inr : (Sum.inr β : V ⊕ A) ≠ .inr α := Sum.inr_injective.ne hβα
      have hval_β : T₀.tree.valency (.inr β) = 1 := T₀.tree.valency_inr β
      have hx_β : T₀.tree.xVal (.inr β) α hne_inr = T.tree.interNum {α} {β} := by
        rw [zeroOutArrow_xVal T hβα.symm (.inr β) hne_inr,
          T.tree.xVal_eq_adjBigQ_mul_xHatVal, T.tree.adjBigQ_inr, one_mul,
          T.tree.xHatVal_eq_f_mul_pathQStar, T.tree.interNum_singleton_singleton hβα.symm,
          ← T.tree.uniquePath_reverse (.inr α) (.inr β), T.tree.pathQStar_reverse, hf β hβ]
        ring
      rw [hrest, hval_β]
      split_ifs
      rw [hx_β]
      ring
    omega

/-- For a pseudo-rooted tree `T` in which every nonzero arrow is decorated by `1`,
$M(\mathcal{T}_\alpha) - M_\alpha(\mathcal{T}) = I(\alpha)$ for every
$\alpha \in \mathcal{A} \setminus \mathcal{A}_0$. -/
theorem M_arrowSubTree_sub_arrowM (T : PseudoRootedTree V A)
    (hf : ∀ γ ∈ T.tree.nonZeroArrows, T.tree.f γ = 1)
    {α : A} (hα : α ∈ T.tree.nonZeroArrows) :
    (T.arrowSubTree hα).tree.M - T.tree.arrowM α = T.tree.arrowInterNum α :=
  M_arrowSubTree_sub_arrowM_aux T.tree.nonZeroArrows.card T rfl hf hα

end SingleArrowDiff

/-! ### Additive formulas for $M$, $\delta$, and $g - 1$ -/

section AdditiveFormulas

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem F_eq_card_nonZeroArrows_of_f_eq_one (T : DecoratedTree V A)
    (hf : ∀ α ∈ T.nonZeroArrows, T.f α = 1) :
    T.F = (T.nonZeroArrows.card : ℤ) :=
  T.F_eq_card_nonZeroArrows fun α ↦ by
    by_cases h0 : T.f α = 0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (hf α (T.mem_nonZeroArrows.mpr h0)))

private theorem subTree_f_eq_one (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    ∀ a ∈ (T.subTree X hX_sub hX_ne).tree.nonZeroArrows,
      (T.subTree X hX_sub hX_ne).tree.f a = 1 := by
  intro a ha
  obtain ⟨α, rfl⟩ := (T.mem_nonZeroArrows_subTree_iff X hX_sub hX_ne a).mp ha
  rw [T.subTree_f_inl]; exact hf α.1 (hX_sub α.2)

private theorem F_subTree_eq_card (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.F = (X.card : ℤ) := by
  rw [F_eq_card_nonZeroArrows_of_f_eq_one _ (T.subTree_f_eq_one hf X hX_sub hX_ne),
    T.card_nonZeroArrows_subTree X hX_sub hX_ne]

private theorem F_arrowSubTree_eq_one (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1)
    {α : A} (hα : α ∈ T.tree.nonZeroArrows) :
    (T.arrowSubTree hα).tree.F = 1 := by
  rw [T.arrowSubTree_def hα,
    T.F_subTree_eq_card hf {α} (Finset.singleton_subset_iff.mpr hα) (Finset.singleton_nonempty α)]
  simp

private theorem F_eq_sum_subTree_fin [DecidableEq A] (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.F = ∑ i : Fin n,
      (T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
        (hX_ne i)).tree.F := by
  have hcard : T.tree.nonZeroArrows.card = ∑ i : Fin n, (X i).card := by
    rw [← hX_cov, Finset.card_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)]
  rw [F_eq_card_nonZeroArrows_of_f_eq_one T.tree hf, hcard, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (T.F_subTree_eq_card hf (X i) _ (hX_ne i)).symm

/-- Additive formula for global multiplicity over single arrows:
$M(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0} M(\mathcal{T}_\alpha) -
I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$ when every nonzero
arrow is decorated by `1`. -/
theorem M_eq_sum_arrowSubTree_sub_interNum (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) :
    T.tree.M =
      ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M -
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by
  rw [T.tree.M_eq_sum_arrowM, ← Finset.sum_attach T.tree.nonZeroArrows,
    ← T.tree.sum_arrowInterNum, ← Finset.sum_attach T.tree.nonZeroArrows,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h := T.M_arrowSubTree_sub_arrowM hf α.2; omega

private theorem M_subTree_eq_sum_arrowSubTree (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.M =
      (∑ α ∈ X.attach, (T.arrowSubTree (hX_sub α.2)).tree.M) - T.tree.interNum X X := by
  let S := T.subTree X hX_sub hX_ne
  rw [S.M_eq_sum_arrowSubTree_sub_interNum (T.subTree_f_eq_one hf X hX_sub hX_ne),
    T.interNum_subTree_nonZeroArrows X hX_sub hX_ne]
  congr 1; symm
  refine Finset.sum_bij (fun α _ ↦ ⟨.inl α, T.inl_mem_nonZeroArrows_subTree X hX_sub hX_ne α⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ Sum.inl.inj (congrArg Subtype.val heq))
    (fun a _ ↦ by
      obtain ⟨α, hα⟩ := (T.mem_nonZeroArrows_subTree_iff X hX_sub hX_ne a.1).mp a.2
      exact ⟨α, Finset.mem_attach _ _, Subtype.ext hα.symm⟩)
    (fun α _ ↦ (T.M_subTree_arrowSubTree X hX_sub α.2).symm)

/-- Additive formula for global multiplicity over a partition $\mathcal{P}$ of
$\mathcal{A} \setminus \mathcal{A}_0$ into nonempty blocks:
$M(\mathcal{T}) = \sum_{X \in \mathcal{P}} M(\mathcal{T}_X) -
\sum_{(X, Y) \in \mathcal{P}^{\mathrm{off}}} I(X, Y)$ when every nonzero arrow is decorated by `1`.
-/
theorem M_eq_sum_subTree_sub_interNum_partition [DecidableEq A] (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) (P : Finset (Finset A))
    (hP_ne : ∀ X ∈ P, X.Nonempty)
    (hP_disj : (P : Set (Finset A)).PairwiseDisjoint id)
    (hP_cov : P.biUnion id = T.tree.nonZeroArrows) :
    T.tree.M =
      ∑ X ∈ P.attach,
          (T.subTree X.1 (fun _ h ↦ hP_cov ▸ Finset.mem_biUnion.mpr ⟨X.1, X.2, h⟩)
            (hP_ne X.1 X.2)).tree.M -
        ∑ p ∈ P.offDiag, T.tree.interNum p.1 p.2 := by
  have hsub : ∀ X ∈ P, X ⊆ T.tree.nonZeroArrows := fun X hX _ h ↦
    hP_cov ▸ Finset.mem_biUnion.mpr ⟨X, hX, h⟩
  have hsum_blocks :
      ∑ X ∈ P.attach, (T.subTree X.1 (hsub X.1 X.2) (hP_ne X.1 X.2)).tree.M =
        (∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M) -
          ∑ X ∈ P, T.tree.interNum X X := by
    rw [Finset.sum_congr rfl (fun X _ ↦ T.M_subTree_eq_sum_arrowSubTree hf X.1 _ (hP_ne X.1 X.2)),
      Finset.sum_sub_distrib, Finset.sum_attach P (fun X ↦ T.tree.interNum X X)]
    congr 1
    let g : A → ℤ := fun α ↦ if h : α ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0
    have hL : ∑ X ∈ P.attach, ∑ α ∈ X.1.attach, (T.arrowSubTree (hsub X.1 X.2 α.2)).tree.M =
        ∑ X ∈ P, ∑ α ∈ X, g α := by
      rw [← Finset.sum_attach P (fun X ↦ ∑ α ∈ X, g α)]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← Finset.sum_attach X.1 g]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [g]
      exact (dite_eq_left_iff.mpr fun h ↦ (h (hsub X.1 X.2 α.2)).elim).symm
    have hR : ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M =
        ∑ α ∈ T.tree.nonZeroArrows, g α := by
      rw [← Finset.sum_attach T.tree.nonZeroArrows g]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [g]
      exact (dite_eq_left_iff.mpr fun h ↦ (h α.2).elim).symm
    rw [hL, hR, ← hP_cov, Finset.sum_biUnion hP_disj]; rfl
  have hpart := T.tree.interNum_partition P hP_disj hP_cov
  have hmain := T.M_eq_sum_arrowSubTree_sub_interNum hf
  omega

/-- Additive formula for global multiplicity over an indexed partition
$\mathcal{P} = \{X_1, \dots, X_n\}$ of $\mathcal{A} \setminus \mathcal{A}_0$:
$M(\mathcal{T}) = \sum_{i=1}^n M(\mathcal{T}_{X_i}) - 2 \sum_{i < j} I(X_i, X_j)$. -/
theorem M_eq_sum_subTree_sub_interNum_partition_fin [DecidableEq A] (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.M =
      ∑ i : Fin n,
          (T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.M -
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  have hsum_blocks :
      ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M =
        (∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M) -
          ∑ i : Fin n, T.tree.interNum (X i) (X i) := by
    rw [Finset.sum_congr rfl
        (fun i _ ↦ T.M_subTree_eq_sum_arrowSubTree hf (X i) (hsub i) (hX_ne i)),
      Finset.sum_sub_distrib]
    congr 1
    let g : A → ℤ := fun α ↦ if h : α ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0
    have hL : ∑ i : Fin n, ∑ α ∈ (X i).attach, (T.arrowSubTree (hsub i α.2)).tree.M =
        ∑ i : Fin n, ∑ α ∈ X i, g α := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach (X i) g]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [g]
      exact (dite_eq_left_iff.mpr fun h ↦ (h (hsub i α.2)).elim).symm
    have hR : ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M =
        ∑ α ∈ T.tree.nonZeroArrows, g α := by
      rw [← Finset.sum_attach T.tree.nonZeroArrows g]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [g]
      exact (dite_eq_left_iff.mpr fun h ↦ (h α.2).elim).symm
    rw [hL, hR, ← hX_cov, Finset.sum_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)]
  have hpart := T.tree.interNum_partition_fin X hX_disj hX_cov
  have hmain := T.M_eq_sum_arrowSubTree_sub_interNum hf
  omega

/-- Additive formula for $\delta(\mathcal{T})$ over single arrows:
$\delta(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
\delta(\mathcal{T}_\alpha) + \frac{1}{2} I(\mathcal{A} \setminus \mathcal{A}_0,
\mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem deltaInv_eq_sum_arrowSubTree_add_half_interNum (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) :
    T.tree.deltaInv =
      ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.deltaInv +
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2 := by
  have h2d := T.tree.two_mul_deltaInv
  have hF := F_eq_card_nonZeroArrows_of_f_eq_one T.tree hf
  have hM := T.M_eq_sum_arrowSubTree_sub_interNum hf
  obtain ⟨k, hk⟩ := T.tree.even_interNum_self T.tree.nonZeroArrows
  have hhalf : 2 * (T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2) =
      T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by omega
  have hsum : 2 * ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.deltaInv =
      (T.tree.nonZeroArrows.card : ℤ) -
        ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M := by
    rw [Finset.mul_sum,
      show (T.tree.nonZeroArrows.card : ℤ) = ∑ _ ∈ T.tree.nonZeroArrows.attach, (1 : ℤ) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [(T.arrowSubTree α.2).tree.two_mul_deltaInv, T.F_arrowSubTree_eq_one hf α.2]
  omega

/-- Additive formula for $\delta(\mathcal{T})$ over an indexed partition
$\mathcal{P} = \{X_1, \dots, X_n\}$ of $\mathcal{A} \setminus \mathcal{A}_0$:
$\delta(\mathcal{T}) = \sum_{i=1}^n \delta(\mathcal{T}_{X_i}) + \sum_{i < j} I(X_i, X_j)$. -/
theorem deltaInv_eq_sum_subTree_add_interNum_partition [DecidableEq A] (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.deltaInv =
      ∑ i : Fin n,
          (T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.deltaInv +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  have h2d := T.tree.two_mul_deltaInv
  have hF := T.F_eq_sum_subTree_fin hf X hX_ne hX_disj hX_cov
  have hM := T.M_eq_sum_subTree_sub_interNum_partition_fin hf X hX_ne hX_disj hX_cov
  have hsum : 2 * ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.deltaInv =
      ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F -
        ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (T.subTree (X i) (hsub i) (hX_ne i)).tree.two_mul_deltaInv
  omega

/-- Additive formula for $g(\mathcal{T}) - 1$ over single arrows:
$g(\mathcal{T}) - 1 = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
(g(\mathcal{T}_\alpha) - 1) + \frac{1}{2} I(\mathcal{A} \setminus \mathcal{A}_0,
\mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem genus_sub_one_eq_sum_arrowSubTree_add_half_interNum (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) :
    T.tree.genus - 1 =
      ∑ α ∈ T.tree.nonZeroArrows.attach, ((T.arrowSubTree α.2).tree.genus - 1) +
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2 := by
  have h2g := T.tree.two_mul_genus
  have hF := F_eq_card_nonZeroArrows_of_f_eq_one T.tree hf
  have hM := T.M_eq_sum_arrowSubTree_sub_interNum hf
  obtain ⟨k, hk⟩ := T.tree.even_interNum_self T.tree.nonZeroArrows
  have hhalf : 2 * (T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2) =
      T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by omega
  have hsum : 2 * ∑ α ∈ T.tree.nonZeroArrows.attach, ((T.arrowSubTree α.2).tree.genus - 1) =
      -∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M -
        (T.tree.nonZeroArrows.card : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
      show (T.tree.nonZeroArrows.card : ℤ) = ∑ _ ∈ T.tree.nonZeroArrows.attach, (1 : ℤ) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h2 := (T.arrowSubTree α.2).tree.two_mul_genus
    have h1 := T.F_arrowSubTree_eq_one hf α.2; omega
  omega

/-- Additive formula for $g(\mathcal{T}) - 1$ over an indexed partition
$\mathcal{P} = \{X_1, \dots, X_n\}$ of $\mathcal{A} \setminus \mathcal{A}_0$:
$g(\mathcal{T}) - 1 = \sum_{i=1}^n (g(\mathcal{T}_{X_i}) - 1) + \sum_{i < j} I(X_i, X_j)$. -/
theorem genus_sub_one_eq_sum_subTree_add_interNum_partition [DecidableEq A]
    (T : PseudoRootedTree V A)
    (hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.genus - 1 =
      ∑ i : Fin n,
          ((T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.genus - 1) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  have h2g := T.tree.two_mul_genus
  have hF := T.F_eq_sum_subTree_fin hf X hX_ne hX_disj hX_cov
  have hM := T.M_eq_sum_subTree_sub_interNum_partition_fin hf X hX_ne hX_disj hX_cov
  have hsum : 2 * ∑ i : Fin n, ((T.subTree (X i) (hsub i) (hX_ne i)).tree.genus - 1) =
      -∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M -
        ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := (T.subTree (X i) (hsub i) (hX_ne i)).tree.two_mul_genus; omega
  omega

end AdditiveFormulas

end PseudoRootedTree

end Papers.arxiv_2409_11559
