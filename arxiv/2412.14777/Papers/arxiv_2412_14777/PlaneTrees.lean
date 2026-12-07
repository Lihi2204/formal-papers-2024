module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v2), https://arxiv.org/abs/2412.14777v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.Grafting
public import PaperLib.Combinatorics.RecursiveTree.LeafHeight
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2412_14777.TreeEnumeration

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Combinatorial Enumeration of Plane Unlabeled Trees

Formalizes the combinatorial enumeration of plane unlabeled trees in Section 4 of Yoshiaki Itoh,
*"Narayana numbers in 'explicit sufficient invariants for an interacting particle system (by Itoh,
Mallows, and Shepp)'"* (`arXiv:2412.14777v2`, citing Flajolet and Sedgewick, *Analytic
Combinatorics*, p. 182), under standard Lean axioms, built on the canonical `OrderedTree Unit`
carrier and `OrderedTree.nodeCount`, `OrderedTree.numLeaves`, and `OrderedTree.planeTreesOfSize`
from `PaperLib.Combinatorics.RecursiveTree`.

## Main declarations

* `Papers.arxiv_2412_14777.numLeaves_le_nodeCount_sub_one`: sharp leaf-count upper bound
  $\mathrm{numLeaves}(T) \le |T| - 1$ for ordered trees with $|T| \ge 2$.
* `Papers.arxiv_2412_14777.planeTreesOfSizeLeaves`,
  `Papers.arxiv_2412_14777.planeTreeCount`,
  `Papers.arxiv_2412_14777.card_planeTreeSubtype_eq_planeTreeCount`: exact finite enumeration of
  plane unlabeled trees `t : OrderedTree Unit` with $n$ nodes and $i$ leaves.
* `Papers.arxiv_2412_14777.planeTreeLeafPoly`,
  `Papers.arxiv_2412_14777.planeTreeBivariateSeries`,
  `Papers.arxiv_2412_14777.planeTreeBivariateSeries_eq_X_mul_subst`,
  `Papers.arxiv_2412_14777.coeff_succ_planeTreeBivariateSeries_eq_sum_pow`: the combinatorial
  bivariate generating function $G(s, w) = ws + \sum_{n \ge 2} w^n \sum_{i=1}^{n-1} G_{n,i} s^i
  \in \mathbb{R}[s]\llbracket w \rrbracket$ satisfying $G(s, w) = ws + w(G + G^2 + \cdots) =
  w(s + \frac{G}{1 - G})$.
* `Papers.arxiv_2412_14777.planeTreeCount_eq_planeTreeNarayana`,
  `Papers.arxiv_2412_14777.planeTreeCount_eq_narayanaNumber`,
  `Papers.arxiv_2412_14777.mul_planeTreeCount_eq_choose_mul_choose`,
  `Papers.arxiv_2412_14777.coeff_coeff_planeTreeBivariateSeries_eq_planeTreeNarayana`: Lagrange
  inversion proof in $(\mathbb{R}[s, s^{-1}])\llbracket w \rrbracket$ showing that for all
  $n \ge 2$ and $1 \le i \le n - 1$, $G_{n,i} = \frac{1}{n} \binom{n}{i} \binom{n-2}{i-1} =
  N(n - 1, i)$, together with concrete small values.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset Polynomial PowerSeries
open scoped Nat PowerSeries
open PaperLib

/-! ### Ordered-tree leaf bounds and exact finite enumeration -/

/-- Any ordered tree with at least two nodes has at most `nodeCount - 1` leaves. -/
theorem numLeaves_le_nodeCount_sub_one {α : Type*} {t : OrderedTree α} (ht : 2 ≤ t.nodeCount) :
    t.numLeaves ≤ t.nodeCount - 1 := by
  have hsum := t.nodeCount_eq_numLeaves_add_numNonleaves
  have hne : t.numNonleaves ≠ 0 := by
    intro h0
    have hleaf : t.IsLeaf := t.numNonleaves_eq_zero_iff_isLeaf.mp h0
    have h1 : t.nodeCount = 1 := t.isLeaf_iff_nodeCount_eq_one.mp hleaf
    omega
  omega

private lemma sum_map_nodeCount_pos_of_ne_nil {f : List (OrderedTree Unit)} (hf : f ≠ []) :
    1 ≤ (f.map OrderedTree.nodeCount).sum := by
  cases f with
  | nil => exact False.elim (hf rfl)
  | cons c cs => have := c.one_le_nodeCount; simp only [List.map_cons, List.sum_cons]; omega

private def planeForestsOfSize (n : ℕ) : Finset (List (OrderedTree Unit)) :=
  if n = 0 then ∅ else (OrderedTree.planeTreesOfSize (n + 1)).image OrderedTree.children

private lemma planeForestsOfSize_zero : planeForestsOfSize 0 = ∅ := by
  simp [planeForestsOfSize]

private lemma mem_planeForestsOfSize_iff {n : ℕ} {f : List (OrderedTree Unit)} :
    f ∈ planeForestsOfSize n ↔ f ≠ [] ∧ (f.map OrderedTree.nodeCount).sum = n := by
  cases n with
  | zero =>
    simp only [planeForestsOfSize_zero, notMem_empty, false_iff, not_and]
    intro hf
    have := sum_map_nodeCount_pos_of_ne_nil hf
    omega
  | succ m =>
    simp only [planeForestsOfSize, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Finset.mem_image, OrderedTree.mem_planeTreesOfSize_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | node _ cs =>
        rw [OrderedTree.nodeCount_node] at ht
        rw [OrderedTree.children_node]
        have hsum : (cs.map OrderedTree.nodeCount).sum = m + 1 := by omega
        have hne : cs ≠ [] := by rintro rfl; simp at hsum
        exact ⟨hne, hsum⟩
    · rintro ⟨_, hsum⟩
      refine ⟨OrderedTree.node () f, ?_, rfl⟩
      rw [OrderedTree.nodeCount_node, hsum]
      omega

private lemma planeTreesOfSize_succ_of_pos {m : ℕ} (hm : 1 ≤ m) :
    OrderedTree.planeTreesOfSize (m + 1) =
      (planeForestsOfSize m).image (OrderedTree.node ()) := by
  ext t
  simp only [Finset.mem_image, OrderedTree.mem_planeTreesOfSize_iff, mem_planeForestsOfSize_iff]
  refine ⟨?_, ?_⟩
  · intro ht
    cases t with
    | node l cs =>
      cases l
      rw [OrderedTree.nodeCount_node] at ht
      have hsum : (cs.map OrderedTree.nodeCount).sum = m := by omega
      have hne : cs ≠ [] := by rintro rfl; simp at hsum; omega
      exact ⟨cs, ⟨hne, hsum⟩, rfl⟩
  · rintro ⟨f, ⟨_, hsum⟩, rfl⟩
    rw [OrderedTree.nodeCount_node, hsum]
    omega

private lemma planeForestsOfSize_eq (m : ℕ) :
    planeForestsOfSize m =
      (OrderedTree.planeTreesOfSize m).image (fun t ↦ [t]) ∪
        (Finset.Ico 1 m).biUnion fun k ↦
          ((OrderedTree.planeTreesOfSize k) ×ˢ (planeForestsOfSize (m - k))).image
            fun p ↦ p.1 :: p.2 := by
  ext f
  simp only [mem_planeForestsOfSize_iff, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_product, OrderedTree.mem_planeTreesOfSize_iff,
    Finset.mem_Ico]
  refine ⟨?_, ?_⟩
  · rintro ⟨hfne, hsum⟩
    cases f with
    | nil => exact False.elim (hfne rfl)
    | cons t f' =>
      simp only [List.map_cons, List.sum_cons] at hsum
      cases f' with
      | nil => exact Or.inl ⟨t, by simpa using hsum, rfl⟩
      | cons t' f'' =>
        right
        have htpos := t.one_le_nodeCount
        have hf'pos := sum_map_nodeCount_pos_of_ne_nil (f := t' :: f'') (List.cons_ne_nil _ _)
        refine ⟨t.nodeCount, ⟨htpos, by omega⟩, ⟨t, t' :: f''⟩,
          ⟨rfl, List.cons_ne_nil _ _, ?_⟩, rfl⟩
        dsimp only
        omega
  · rintro (⟨t, ht, rfl⟩ | ⟨k, ⟨_, hkm⟩, ⟨t, f'⟩, ⟨ht, _, hf'⟩, rfl⟩)
    · exact ⟨List.cons_ne_nil _ _, by simp [ht]⟩
    · exact ⟨List.cons_ne_nil _ _, by simp only [List.map_cons, List.sum_cons, ht, hf']; omega⟩

/-- The finite set of plane unlabeled trees with `n` nodes and `i` leaves. -/
def planeTreesOfSizeLeaves (n i : ℕ) : Finset (OrderedTree Unit) :=
  (OrderedTree.planeTreesOfSize n).filter fun t ↦ t.numLeaves = i

/-- Definitional expansion of `planeTreesOfSizeLeaves`. -/
theorem planeTreesOfSizeLeaves_def (n i : ℕ) :
    planeTreesOfSizeLeaves n i =
      (OrderedTree.planeTreesOfSize n).filter fun t ↦ t.numLeaves = i := by
  unfold planeTreesOfSizeLeaves; rfl

/-- Membership characterization of `planeTreesOfSizeLeaves n i`. -/
theorem mem_planeTreesOfSizeLeaves_iff {n i : ℕ} {t : OrderedTree Unit} :
    t ∈ planeTreesOfSizeLeaves n i ↔ t.nodeCount = n ∧ t.numLeaves = i := by
  simp [planeTreesOfSizeLeaves_def]

/-- The combinatorial count $G_{n,i}$ of plane unlabeled trees with `n` nodes and `i` leaves. -/
def planeTreeCount (n i : ℕ) : ℕ :=
  (planeTreesOfSizeLeaves n i).card

/-- Definitional expansion of `planeTreeCount`. -/
theorem planeTreeCount_def (n i : ℕ) :
    planeTreeCount n i = (planeTreesOfSizeLeaves n i).card := by
  unfold planeTreeCount; rfl

/-- Equivalence between `{t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i}` and the
finite set `planeTreesOfSizeLeaves n i`. -/
def planeTreeSubtypeEquiv (n i : ℕ) :
    {t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i} ≃ planeTreesOfSizeLeaves n i where
  toFun t := ⟨t.1, mem_planeTreesOfSizeLeaves_iff.mpr t.2⟩
  invFun t := ⟨t.1, mem_planeTreesOfSizeLeaves_iff.mp t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `{t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i}`.
-/
scoped instance instFintypePlaneTreeSubtype (n i : ℕ) :
    Fintype {t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i} :=
  Fintype.ofEquiv (planeTreesOfSizeLeaves n i) (planeTreeSubtypeEquiv n i).symm

/-- The cardinality of `{t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i}` equals
`planeTreeCount n i`. -/
theorem card_planeTreeSubtype_eq_planeTreeCount (n i : ℕ)
    [Fintype {t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i}] :
    Fintype.card {t : OrderedTree Unit // t.nodeCount = n ∧ t.numLeaves = i} =
      planeTreeCount n i := by
  rw [Fintype.card_congr (planeTreeSubtypeEquiv n i), Fintype.card_coe, planeTreeCount_def]

/-! ### Leaf-counting polynomials and the combinatorial functional equation -/

noncomputable section

/-- The leaf-counting polynomial $\sum_{|T| = n} s^{\mathrm{leaves}(T)} \in \mathbb{R}[s]$ for
plane unlabeled trees with `n` nodes. -/
def planeTreeLeafPoly (n : ℕ) : ℝ[X] :=
  ∑ t ∈ OrderedTree.planeTreesOfSize n, (Polynomial.X : ℝ[X]) ^ t.numLeaves

/-- Definitional expansion of `planeTreeLeafPoly`. -/
theorem planeTreeLeafPoly_def (n : ℕ) :
    planeTreeLeafPoly n =
      ∑ t ∈ OrderedTree.planeTreesOfSize n, (Polynomial.X : ℝ[X]) ^ t.numLeaves := by
  unfold planeTreeLeafPoly; rfl

private def forestPoly (m : ℕ) : ℝ[X] :=
  ∑ f ∈ planeForestsOfSize m, (Polynomial.X : ℝ[X]) ^ (f.map OrderedTree.numLeaves).sum

@[simp]
theorem planeTreeLeafPoly_zero : planeTreeLeafPoly 0 = 0 := by
  simp [planeTreeLeafPoly_def]

@[simp]
theorem planeTreeLeafPoly_one : planeTreeLeafPoly 1 = Polynomial.X := by
  simp [planeTreeLeafPoly_def]

private lemma forestPoly_zero : forestPoly 0 = 0 := by
  simp [forestPoly, planeForestsOfSize_zero]

/-- Extracting the coefficient of $s^i$ in `planeTreeLeafPoly n` yields `planeTreeCount n i`. -/
@[simp]
theorem coeff_planeTreeLeafPoly (n i : ℕ) :
    (planeTreeLeafPoly n).coeff i = (planeTreeCount n i : ℝ) := by
  rw [planeTreeLeafPoly_def, ← Polynomial.lcoeff_apply i, map_sum, planeTreeCount_def,
    planeTreesOfSizeLeaves_def]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  norm_cast; congr 1; ext t; simp [eq_comm]

private lemma planeTreeLeafPoly_eq_sum_count_of_maps (n : ℕ) (S : Finset ℕ)
    (hmaps : ∀ t ∈ OrderedTree.planeTreesOfSize n, t.numLeaves ∈ S) :
    planeTreeLeafPoly n = ∑ i ∈ S, (planeTreeCount n i : ℝ) • (Polynomial.X : ℝ[X]) ^ i := by
  rw [planeTreeLeafPoly_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, planeTreeCount_def, planeTreesOfSizeLeaves_def]

/-- Expansion of `planeTreeLeafPoly n` by leaf count over `i ∈ Icc 1 n`. -/
theorem planeTreeLeafPoly_eq_sum_count (n : ℕ) :
    planeTreeLeafPoly n = ∑ i ∈ Icc 1 n, (planeTreeCount n i : ℝ) • (Polynomial.X : ℝ[X]) ^ i :=
  planeTreeLeafPoly_eq_sum_count_of_maps n (Icc 1 n) fun t ht ↦
    have hnt := OrderedTree.mem_planeTreesOfSize_iff.mp ht
    mem_Icc.mpr ⟨t.one_le_numLeaves, hnt ▸ t.numLeaves_le_nodeCount⟩

/-- For $n \ge 2$, the leaf-counting polynomial sums over $1 \le i \le n - 1$. -/
theorem planeTreeLeafPoly_eq_sum_count_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    planeTreeLeafPoly n =
      ∑ i ∈ Icc 1 (n - 1), (planeTreeCount n i : ℝ) • (Polynomial.X : ℝ[X]) ^ i :=
  planeTreeLeafPoly_eq_sum_count_of_maps n (Icc 1 (n - 1)) fun t ht ↦
    have hnt := OrderedTree.mem_planeTreesOfSize_iff.mp ht
    mem_Icc.mpr ⟨t.one_le_numLeaves, hnt ▸ numLeaves_le_nodeCount_sub_one (hnt.symm ▸ hn)⟩

private lemma planeTreeLeafPoly_succ_eq_forestPoly {m : ℕ} (hm : 1 ≤ m) :
    planeTreeLeafPoly (m + 1) = forestPoly m := by
  rw [planeTreeLeafPoly_def, planeTreesOfSize_succ_of_pos hm, forestPoly,
    Finset.sum_image (fun f₁ _ f₂ _ h ↦ by cases h; rfl)]
  exact Finset.sum_congr rfl fun f hf ↦ by
    rw [OrderedTree.numLeaves_node_of_ne_nil () (mem_planeForestsOfSize_iff.mp hf).1]

private lemma forestPoly_eq_recurrence (m : ℕ) :
    forestPoly m =
      planeTreeLeafPoly m + ∑ k ∈ Ico 1 m, planeTreeLeafPoly k * forestPoly (m - k) := by
  cases m with
  | zero => simp [forestPoly_zero]
  | succ r =>
    rw [forestPoly, planeForestsOfSize_eq (r + 1), Finset.sum_union]
    · congr 1
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl), planeTreeLeafPoly_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl),
            Finset.sum_product, planeTreeLeafPoly_def, forestPoly, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by simp [pow_add]
        · intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro f hf1 hf2
          rcases Finset.mem_image.mp hf1 with ⟨⟨t₁, f₁⟩, h1, rfl⟩
          rcases Finset.mem_image.mp hf2 with ⟨⟨t₂, f₂⟩, h2, heq⟩
          cases heq
          have h1' := OrderedTree.mem_planeTreesOfSize_iff.mp (Finset.mem_product.mp h1).1
          have h2' := OrderedTree.mem_planeTreesOfSize_iff.mp (Finset.mem_product.mp h2).1
          exact hne (h1'.symm.trans h2')
    · rw [Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hf1 with ⟨t, _, rfl⟩
      rcases Finset.mem_biUnion.mp hf2 with ⟨k, _, hfk⟩
      rcases Finset.mem_image.mp hfk with ⟨⟨t', f'⟩, hmem, heq⟩
      cases heq
      exact (mem_planeForestsOfSize_iff.mp (Finset.mem_product.mp hmem).2).1 rfl

/-- The bivariate formal generating function
$G(s, w) = w s + \sum_{n \ge 2} w^n \sum_{i=1}^{n-1} G_{n,i} s^i \in \mathbb{R}[s]\llbracket w
\rrbracket$ for plane unlabeled trees. -/
def planeTreeBivariateSeries : (ℝ[X])⟦X⟧ :=
  PowerSeries.mk planeTreeLeafPoly

/-- Definitional expansion of `planeTreeBivariateSeries`. -/
theorem planeTreeBivariateSeries_def :
    planeTreeBivariateSeries = PowerSeries.mk planeTreeLeafPoly := by
  unfold planeTreeBivariateSeries; rfl

private def forestSeries : (ℝ[X])⟦X⟧ :=
  PowerSeries.mk forestPoly

@[simp]
theorem coeff_planeTreeBivariateSeries (n : ℕ) :
    PowerSeries.coeff n planeTreeBivariateSeries = planeTreeLeafPoly n := by
  rw [planeTreeBivariateSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_planeTreeBivariateSeries :
    PowerSeries.constantCoeff planeTreeBivariateSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_planeTreeBivariateSeries,
    planeTreeLeafPoly_zero]

theorem coeff_one_planeTreeBivariateSeries :
    PowerSeries.coeff 1 planeTreeBivariateSeries = Polynomial.X := by
  rw [coeff_planeTreeBivariateSeries, planeTreeLeafPoly_one]

/-- Extracting $[s^i][w^n] G(s, w)$ gives the exact combinatorial tree count `planeTreeCount n i`.
-/
theorem coeff_coeff_planeTreeBivariateSeries (n i : ℕ) :
    (PowerSeries.coeff n planeTreeBivariateSeries).coeff i = (planeTreeCount n i : ℝ) := by
  rw [coeff_planeTreeBivariateSeries, coeff_planeTreeLeafPoly]

private lemma one_sub_mul_forestSeries :
    (1 - planeTreeBivariateSeries) * forestSeries = planeTreeBivariateSeries := by
  have hadd :
      forestSeries = planeTreeBivariateSeries + planeTreeBivariateSeries * forestSeries := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [forestSeries, map_add, PowerSeries.coeff_mk, coeff_planeTreeBivariateSeries,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j ↦ PowerSeries.coeff k planeTreeBivariateSeries *
          PowerSeries.coeff j (PowerSeries.mk forestPoly))]
    simp only [coeff_planeTreeBivariateSeries, PowerSeries.coeff_mk]
    rw [forestPoly_eq_recurrence m]
    congr 1
    cases m with
    | zero => simp [forestPoly_zero]
    | succ r =>
      rw [Finset.sum_range_succ, Nat.sub_self, forestPoly_zero, mul_zero, add_zero,
        Finset.sum_range_succ', Nat.sub_zero, planeTreeLeafPoly_zero, zero_mul, add_zero,
        show Finset.Ico 1 (r + 1) = (Finset.range r).image (· + 1) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  calc (1 - planeTreeBivariateSeries) * forestSeries
      = forestSeries - planeTreeBivariateSeries * forestSeries := by ring
    _ = (planeTreeBivariateSeries + planeTreeBivariateSeries * forestSeries) -
          planeTreeBivariateSeries * forestSeries := by rw [← hadd]
    _ = planeTreeBivariateSeries := by ring

private lemma planeTreeBivariateSeries_eq_X_mul_add_forest :
    planeTreeBivariateSeries =
      PowerSeries.X * (PowerSeries.C (Polynomial.X : ℝ[X]) + forestSeries) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_planeTreeBivariateSeries, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_C, forestSeries, PowerSeries.coeff_mk]
    cases m with
    | zero => simp [forestPoly_zero]
    | succ r =>
      simp only [Nat.succ_ne_zero r, ↓reduceIte, zero_add]
      exact planeTreeLeafPoly_succ_eq_forestPoly (Nat.succ_pos r)

private lemma one_sub_mul_subst_invOneSubPow :
    (1 - planeTreeBivariateSeries) *
      ((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries = 1 := by
  have hsubst : PowerSeries.HasSubst planeTreeBivariateSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_planeTreeBivariateSeries
  have hmul : (1 - PowerSeries.X : (ℝ[X])⟦X⟧) * (PowerSeries.invOneSubPow (ℝ[X]) 1).val = 1 := by
    have h : (PowerSeries.invOneSubPow (ℝ[X]) 1).inv *
        (PowerSeries.invOneSubPow (ℝ[X]) 1).val = 1 := (PowerSeries.invOneSubPow (ℝ[X]) 1).inv_mul
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    exact h
  have hmap := congrArg (PowerSeries.substAlgHom hsubst) hmul
  rw [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsubst] at hmap
  exact hmap

/-- The combinatorial bivariate generating function $G(s, w)$ satisfies the functional equation
$G(s, w) = w\bigl(s + \frac{G(s, w)}{1 - G(s, w)}\bigr)$ in $(\mathbb{R}[s])\llbracket w
\rrbracket$. -/
theorem planeTreeBivariateSeries_eq_X_mul_subst :
    planeTreeBivariateSeries =
      PowerSeries.X *
        (planeTreeKernel (Polynomial.X : ℝ[X])).subst planeTreeBivariateSeries := by
  have hsubst : PowerSeries.HasSubst planeTreeBivariateSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_planeTreeBivariateSeries
  have hforest :
      forestSeries =
        planeTreeBivariateSeries *
          ((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries := by
    calc forestSeries
        = (((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
            (1 - planeTreeBivariateSeries)) * forestSeries := by
          rw [mul_comm _ (1 - planeTreeBivariateSeries), one_sub_mul_subst_invOneSubPow, one_mul]
      _ = ((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
            planeTreeBivariateSeries := by rw [mul_assoc, one_sub_mul_forestSeries]
      _ = planeTreeBivariateSeries *
            ((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries := mul_comm _ _
  have hker :
      (planeTreeKernel (Polynomial.X : ℝ[X])).subst planeTreeBivariateSeries =
        PowerSeries.C (Polynomial.X : ℝ[X]) + forestSeries := by
    rw [planeTreeKernel_def, PowerSeries.subst_add hsubst, PowerSeries.subst_mul hsubst,
      PowerSeries.subst_C, PowerSeries.subst_X hsubst, hforest]
    rfl
  rw [hker]
  exact planeTreeBivariateSeries_eq_X_mul_add_forest

/-- Coefficient-wise geometric-series form of the tree functional equation: for every $m \ge 1$,
$[w^{m+1}] G(s, w) = \sum_{k=1}^{m} [w^m] G(s, w)^k$, corresponding to
$G(s, w) = ws + w(G(s, w) + G(s, w)^2 + G(s, w)^3 + \cdots)$. -/
theorem coeff_succ_planeTreeBivariateSeries_eq_sum_pow {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff (m + 1) planeTreeBivariateSeries =
      ∑ k ∈ Icc 1 m, PowerSeries.coeff m (planeTreeBivariateSeries ^ k) := by
  have hgeom :
      (1 - planeTreeBivariateSeries) * (∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k) =
        planeTreeBivariateSeries - planeTreeBivariateSeries ^ (m + 1) := by
    have hsum : ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k =
        planeTreeBivariateSeries * ∑ j ∈ range m, planeTreeBivariateSeries ^ j := by
      rw [show Icc 1 m = (range m).image (· + 1) by
        ext j; simp only [mem_Icc, mem_image, mem_range]
        exact ⟨fun hj ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ pow_succ' _ _
    rw [hsum, mul_left_comm, mul_comm (1 - planeTreeBivariateSeries), geom_sum_mul_neg]
    ring
  have hrem :
      forestSeries - ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k =
        PowerSeries.X ^ (m + 1) *
          (((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
            (PowerSeries.C (Polynomial.X : ℝ[X]) + forestSeries) ^ (m + 1)) := by
    have hdiff :
        (1 - planeTreeBivariateSeries) *
            (forestSeries - ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k) =
          planeTreeBivariateSeries ^ (m + 1) := by
      rw [mul_sub, one_sub_mul_forestSeries, hgeom]; ring
    calc forestSeries - ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k
        = (((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
            (1 - planeTreeBivariateSeries)) *
            (forestSeries - ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k) := by
          rw [mul_comm _ (1 - planeTreeBivariateSeries), one_sub_mul_subst_invOneSubPow, one_mul]
      _ = ((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
            (PowerSeries.X ^ (m + 1) *
              (PowerSeries.C (Polynomial.X : ℝ[X]) + forestSeries) ^ (m + 1)) := by
          rw [mul_assoc, hdiff, planeTreeBivariateSeries_eq_X_mul_add_forest, mul_pow]
      _ = PowerSeries.X ^ (m + 1) *
            (((PowerSeries.invOneSubPow (ℝ[X]) 1).val).subst planeTreeBivariateSeries *
              (PowerSeries.C (Polynomial.X : ℝ[X]) + forestSeries) ^ (m + 1)) := by ring
  have hzero :
      PowerSeries.coeff m (forestSeries - ∑ k ∈ Icc 1 m, planeTreeBivariateSeries ^ k) = 0 := by
    rw [hrem, PowerSeries.coeff_X_pow_mul']
    simp [show ¬(m + 1 ≤ m) by omega]
  rw [map_sub, map_sum, sub_eq_zero] at hzero
  rw [coeff_planeTreeBivariateSeries, planeTreeLeafPoly_succ_eq_forestPoly hm]
  simpa [forestSeries, PowerSeries.coeff_mk] using hzero

/-! ### Lagrange inversion in Laurent polynomials and the Narayana formula -/

private lemma map_planeTreeKernel {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) :
    (planeTreeKernel s).map f = planeTreeKernel (f s) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_map, coeff_planeTreeKernel, coeff_planeTreeKernel]
  split_ifs <;> simp

private lemma laurent_T_one_pow (m : ℕ) :
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) ^ m = LaurentPolynomial.T (m : ℤ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1

/-- The indeterminate `LaurentPolynomial.T 1` is a unit in `LaurentPolynomial ℝ`. -/
theorem isUnit_laurent_T_one :
    IsUnit (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) := by
  refine isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1 : ℤ), ?_⟩
  rw [← LaurentPolynomial.T_add]; simp

/-- Embedding the combinatorial bivariate generating function $G(s, w)$ into
$(\mathbb{R}[s, s^{-1}])\llbracket w \rrbracket$ identifies it with the unique Lagrange series
solution `planeTreeLagrangeSeries (LaurentPolynomial.T 1)`. -/
theorem map_toLaurent_planeTreeBivariateSeries_eq_lagrangeSeries :
    planeTreeBivariateSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ) =
      planeTreeLagrangeSeries (LaurentPolynomial.T 1) isUnit_laurent_T_one := by
  have hsubst : PowerSeries.HasSubst planeTreeBivariateSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_planeTreeBivariateSeries
  have huniq := existsUnique_planeTreeLagrangeSeries (LaurentPolynomial.T 1) isUnit_laurent_T_one
  refine huniq.unique ⟨?_, ?_⟩
    ⟨constantCoeff_planeTreeLagrangeSeries _ _, planeTreeLagrangeSeries_eq_X_mul_subst _ _⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_planeTreeBivariateSeries, map_zero]
  · have hmap := congrArg
      (PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ))
      planeTreeBivariateSeries_eq_X_mul_subst
    rw [map_mul, PowerSeries.map_X] at hmap
    have hms :
        PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ)
            ((planeTreeKernel (Polynomial.X : ℝ[X])).subst planeTreeBivariateSeries) =
          (planeTreeKernel (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ)).subst
            (PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ)
              planeTreeBivariateSeries) := by
      have h1 :
          PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ)
              ((planeTreeKernel (Polynomial.X : ℝ[X])).subst planeTreeBivariateSeries) =
            (PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ)
              (planeTreeKernel (Polynomial.X : ℝ[X]))).subst
              (PowerSeries.map (Polynomial.toLaurent : ℝ[X] →+* LaurentPolynomial ℝ)
                planeTreeBivariateSeries) :=
        PowerSeries.map_subst hsubst _
      rw [h1, map_planeTreeKernel, Polynomial.toLaurent_X]
    rw [hms] at hmap; exact hmap

/-- For $n \ge 2$, the degree-$n$ leaf-counting polynomial of plane unlabeled trees has exact
Narayana coefficients: `planeTreeLeafPoly n = ∑ i ∈ Icc 1 (n - 1), planeTreeNarayana n i • X ^ i`.
-/
theorem planeTreeLeafPoly_eq_sum_planeTreeNarayana {n : ℕ} (hn : 2 ≤ n) :
    planeTreeLeafPoly n =
      ∑ i ∈ Icc 1 (n - 1), (planeTreeNarayana n i) • (Polynomial.X : ℝ[X]) ^ i := by
  apply Polynomial.toLaurent_injective
  have hcoeff := congrArg (PowerSeries.coeff n)
    map_toLaurent_planeTreeBivariateSeries_eq_lagrangeSeries
  rw [PowerSeries.coeff_map, coeff_planeTreeBivariateSeries] at hcoeff
  rw [hcoeff, planeTreeLagrangeSeries_def, coeff_lagrangeSeries_of_pos _ _ (by omega : 1 ≤ n),
    coeff_sub_one_planeTreeKernel_pow (LaurentPolynomial.T 1) hn, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin1⟩
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
    planeTreeNarayana_of_le hn hi1 hin1, laurent_T_one_pow]
  have halg : algebraMap ℚ (LaurentPolynomial ℝ) (1 / (n : ℚ)) =
      LaurentPolynomial.C (1 / (n : ℝ)) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℝ (LaurentPolynomial ℝ),
      ← LaurentPolynomial.C_eq_algebraMap]; simp
  rw [halg, ← map_natCast LaurentPolynomial.C (n.choose i),
    ← map_natCast LaurentPolynomial.C ((n - 2).choose (i - 1)), ← mul_assoc, ← mul_assoc]
  congr 1; simp only [← map_mul]

/-- For all $n \ge 2$ and $1 \le i \le n - 1$, the combinatorial count of plane unlabeled trees
with $n$ nodes and $i$ leaves equals $G_{n,i} = \frac{1}{n} \binom{n}{i} \binom{n-2}{i-1}$. -/
theorem planeTreeCount_eq_planeTreeNarayana {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hin1 : i ≤ n - 1) :
    (planeTreeCount n i : ℝ) = planeTreeNarayana n i := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff i) (planeTreeLeafPoly_eq_sum_planeTreeNarayana hn)
  rw [coeff_planeTreeLeafPoly, ← Polynomial.lcoeff_apply i, map_sum, Finset.sum_eq_single i] at h
  · simpa [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h
  · intro j _ hji
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Ne.symm hji]
  · intro hni; exact False.elim (hni (mem_Icc.mpr ⟨hi1, hin1⟩))

/-- For all $n \ge 2$ and $1 \le i \le n - 1$, the count of plane unlabeled trees with $n$ nodes
and $i$ leaves equals the canonical Narayana number `Nat.narayanaNumber (n - 1) i`. -/
theorem planeTreeCount_eq_narayanaNumber {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hin1 : i ≤ n - 1) :
    planeTreeCount n i = Nat.narayanaNumber (n - 1) i :=
  Nat.cast_injective <|
    (planeTreeCount_eq_planeTreeNarayana hn hi1 hin1).trans
      (planeTreeNarayana_eq_narayanaNumber hn hi1)

/-- Natural-number binomial identity for plane unlabeled trees: for all $n \ge 2$ and
$1 \le i \le n - 1$, $n \cdot G_{n,i} = \binom{n}{i} \binom{n - 2}{i - 1}$. -/
theorem mul_planeTreeCount_eq_choose_mul_choose {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hin1 : i ≤ n - 1) :
    n * planeTreeCount n i = n.choose i * (n - 2).choose (i - 1) := by
  rw [planeTreeCount_eq_narayanaNumber hn hi1 hin1]
  exact (choose_mul_choose_sub_two_eq_mul_narayanaNumber hn hi1).symm

/-- Bivariate coefficient extraction identity matching Lagrange inversion: for all $n \ge 2$ and
$1 \le i \le n - 1$, $[s^i][w^n] G(s, w) = G_{n,i} = [s^i] \frac{1}{n} [y^{n-1}]
(s + \frac{y}{1 - y})^n = \frac{1}{n} \binom{n}{i} \binom{n - 2}{i - 1}$. -/
theorem coeff_coeff_planeTreeBivariateSeries_eq_planeTreeNarayana {n i : ℕ} (hn : 2 ≤ n)
    (hi1 : 1 ≤ i) (hin1 : i ≤ n - 1) :
    (PowerSeries.coeff n planeTreeBivariateSeries).coeff i = planeTreeNarayana n i ∧
    (PowerSeries.coeff n planeTreeBivariateSeries).coeff i =
      ((1 / (n : ℝ)) •
        PowerSeries.coeff (n - 1) (planeTreeKernel (Polynomial.X : ℝ[X]) ^ n)).coeff i := by
  have h1 : (PowerSeries.coeff n planeTreeBivariateSeries).coeff i = planeTreeNarayana n i := by
    rw [coeff_coeff_planeTreeBivariateSeries, planeTreeCount_eq_planeTreeNarayana hn hi1 hin1]
  exact ⟨h1, h1.trans (coeff_poly_coeff_planeTreeKernel_pow hn hi1 hin1).symm⟩

/-! ### Small concrete values -/

/-- There is a unique plane unlabeled tree with 1 node and 1 leaf. -/
theorem planeTreeCount_one_one : planeTreeCount 1 1 = 1 := by
  simp [planeTreeCount_def, planeTreesOfSizeLeaves_def, Finset.filter_singleton]

/-- There is a unique plane unlabeled tree with 2 nodes and 1 leaf. -/
theorem planeTreeCount_two_one : planeTreeCount 2 1 = 1 := by
  have h := mul_planeTreeCount_eq_choose_mul_choose (n := 2) (i := 1) (by omega) (by omega)
    (by omega)
  norm_num [Nat.choose] at h; omega

/-- There is a unique plane unlabeled tree with 3 nodes and 1 leaf. -/
theorem planeTreeCount_three_one : planeTreeCount 3 1 = 1 := by
  have h := mul_planeTreeCount_eq_choose_mul_choose (n := 3) (i := 1) (by omega) (by omega)
    (by omega)
  norm_num [Nat.choose] at h; omega

/-- There is a unique plane unlabeled tree with 3 nodes and 2 leaves. -/
theorem planeTreeCount_three_two : planeTreeCount 3 2 = 1 := by
  have h := mul_planeTreeCount_eq_choose_mul_choose (n := 3) (i := 2) (by omega) (by omega)
    (by omega)
  norm_num [Nat.choose] at h; omega

/-- There are exactly 3 plane unlabeled trees with 4 nodes and 2 leaves. -/
theorem planeTreeCount_four_two : planeTreeCount 4 2 = 3 := by
  have h := mul_planeTreeCount_eq_choose_mul_choose (n := 4) (i := 2) (by omega) (by omega)
    (by omega)
  norm_num [Nat.choose] at h; omega

end

end Papers.arxiv_2412_14777
