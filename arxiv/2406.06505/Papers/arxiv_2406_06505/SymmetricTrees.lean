/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Biagi, Fabio Punzo,
   "Phragm\`en-Lindel\"of type theorems for elliptic equations on infinite graphs",
   arXiv:2406.06505, https://arxiv.org/abs/2406.06505, DOI:
   https://doi.org/10.1007/s11118-025-10259-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06505.PhragmenLindelof
public import Papers.arxiv_2406_06505.Nonuniqueness
public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimality and Comparison on Spherically Symmetric Trees

This module formalizes Section 3.2 and Section 5 (proof of Theorem 3.7) of arXiv:2406.06505
(*Phragmèn-Lindelöf type theorems for elliptic equations on infinite graphs* by Stefano Biagi and
Fabio Punzo) under standard Lean axioms:

1. **Spherically symmetric trees (`Section 3.2`)**: `IsSphericallySymmetricTree` characterizes
   weakly symmetric graphs with $\{0, 1\}$-valued weights, no intra-sphere edges, unit vertex
   measure $\mu \equiv 1$, outer degree $\mathfrak{D}_+(x) = b(r)$, and inner degree
   $\mathfrak{D}_-(x) = 1$ on $S_r(\{o\})$ ($r \ge 1$), together with the radial Laplacian
   formula `weightedGraphLaplacian_of_isSphericallySymmetricTree`.
2. **Concrete spherically symmetric trees**: `symmTreeWeight b` equips
   `SimpleGraph.sphericallySymmetricTree b` on `SimpleGraph.SphericallySymmetricVertex b` (with
   root `SimpleGraph.SphericallySymmetricVertex.root b`) with unit edge weights, establishing
   `isGraphWeight_symmTreeWeight`, `locallyFinite_symmTreeWeight`,
   `connected_supportGraph_symmTreeWeight`, `combDist_symmTreeWeight_root`,
   `combSphere_symmTreeWeight_singleton_root`, `isSphericallySymmetricTree_symmTreeWeight`, and
   `exists_symmTree_witness` (instantiating binary and polynomial branching trees).
3. **Sharpness of $\alpha \in [0, 1]$ (`Corollary 3.6`)**:
   `optimality_alpha_sphericallySymmetricTree` proves that on a spherically symmetric tree with
   constant branching $b_0 \ge 2$ and $0 < V(x) \le C_0 \rho(x, o)^{-\alpha}$ ($\alpha > 1$),
   there exist infinitely many bounded global solutions of $\Delta u - V u = 0$ and for every
   $\gamma > 0$ a solution converging to $\gamma$ at infinity.
4. **Sharpness of bounded outer degree (`Theorem 3.7`, Section 5)**:
   `optimality_outerDegree_sphericallySymmetricTree` proves non-uniqueness when $b(r) = (r + 1)^p$
   ($p \ge 1$), $V(x) = (1 + \rho(x, o))^{-\alpha}$ with $\alpha \in [0, 1]$, and $\alpha + p > 1$.
5. **Uniqueness vs. non-uniqueness dichotomy (`Remark 3.8`)**:
   `comparison_sphericallySymmetricTree` contrasts bounded branching ($u = 0$ is the unique
   bounded solution) against polynomial branching $b(r) = (r + 1)^p$ with $p \ge 2$ (infinitely
   many bounded solutions).

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (lines 579–596): `IsSphericallySymmetricTree`,
  `weightedGraphLaplacian_of_isSphericallySymmetricTree`.
- Section 3.2 Corollary 3.6 (`\label{nonuni}`, `\eqref{e8k}`, lines 601–616):
  `optimality_alpha_sphericallySymmetricTree`.
- Section 3.2 Theorem 3.7 (`\label{thm:OptimalityDplus}`, lines 622–633) and Section 5
  (`\eqref{eq:hsupersolOptimal}`–`\eqref{eq:StimaFinaleOptimal}`, lines 919–965):
  `optimality_outerDegree_sphericallySymmetricTree`.
- Section 3.2 Remark 3.8 (`\label{rem:comparisonResult}`, lines 634–644):
  `comparison_sphericallySymmetricTree`.

## References

- Stefano Biagi and Fabio Punzo, *Phragmèn-Lindelöf type theorems for elliptic equations on
  infinite graphs*, arXiv:2406.06505 (2024).
-/

public section

namespace Papers.arxiv_2406_06505

open WeightedGraph

section SphericallySymmetricTreeDef

variable {G : Type*}

/-- A weighted graph `(G, ω, μ)` is a spherically symmetric tree with root `o` and branching
function `b : ℕ → ℕ` if it is weakly symmetric with respect to `{o}`, `ω` takes values in
`{0, 1}` with no edges within any sphere `combSphere ω hω {o} r`, `μ ≡ 1`,
`outerDegree = b r` on `combSphere ω hω {o} r` for all `r ≥ 1`, and `innerDegree = 1` on
`combSphere ω hω {o} r` for all `r ≥ 1`. -/
@[expose] def IsSphericallySymmetricTree (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ)
    (o : G) (b : ℕ → ℕ) : Prop :=
  IsWeaklySymmetric ω hω μ {o} ∧
  (∀ x y, ω x y = 0 ∨ ω x y = 1) ∧
  (∀ r : ℕ, ∀ x ∈ combSphere ω hω {o} r, ∀ y ∈ combSphere ω hω {o} r, ω x y = 0) ∧
  (∀ x, μ x = 1) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, outerDegree ω hω μ {o} x = (b r : ℝ)) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, innerDegree ω hω μ {o} x = 1)

/-- Definitional unfolding of `IsSphericallySymmetricTree`. -/
lemma isSphericallySymmetricTree_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ)
    (o : G) (b : ℕ → ℕ) :
    IsSphericallySymmetricTree ω hω μ o b =
      (IsWeaklySymmetric ω hω μ {o} ∧
        (∀ x y, ω x y = 0 ∨ ω x y = 1) ∧
        (∀ r : ℕ, ∀ x ∈ combSphere ω hω {o} r, ∀ y ∈ combSphere ω hω {o} r, ω x y = 0) ∧
        (∀ x, μ x = 1) ∧
        (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, outerDegree ω hω μ {o} x = (b r : ℝ)) ∧
        (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, innerDegree ω hω μ {o} x = 1)) :=
  rfl

/-- Logical characterization of `IsSphericallySymmetricTree`. -/
@[simp]
lemma isSphericallySymmetricTree_iff (ω : G → G → ℝ) (hω : IsGraphWeight ω) (μ : G → ℝ)
    (o : G) (b : ℕ → ℕ) :
    IsSphericallySymmetricTree ω hω μ o b ↔
      IsWeaklySymmetric ω hω μ {o} ∧
        (∀ x y, ω x y = 0 ∨ ω x y = 1) ∧
        (∀ r : ℕ, ∀ x ∈ combSphere ω hω {o} r, ∀ y ∈ combSphere ω hω {o} r, ω x y = 0) ∧
        (∀ x, μ x = 1) ∧
        (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, outerDegree ω hω μ {o} x = (b r : ℝ)) ∧
        (∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere ω hω {o} r, innerDegree ω hω μ {o} x = 1) :=
  Iff.rfl

/-- On a connected weighted graph, the combinatorial distance from `x` to `{o}` equals
`combDist ω hω o x`. -/
@[simp]
lemma distToSet_singleton {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) (o x : G) :
    distToSet ω hω x {o} = combDist ω hω o x := by
  obtain ⟨y, hy, heq⟩ := exists_mem_combDist_eq_distToSet hconn (Set.singleton_nonempty o) x
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rw [← heq, combDist_comm]

/-- Radial Laplacian formula on a spherically symmetric tree: for `f` spherically symmetric with
respect to `{o}` and `x` at distance `r := distToSet ω hω x {o} ≥ 1`,
$\Delta f(x) = b(r)[f(r+1) - f(r)] + [f(r-1) - f(r)]$. -/
theorem weightedGraphLaplacian_of_isSphericallySymmetricTree {ω : G → G → ℝ}
    (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ : G → ℝ} {o : G} {b : ℕ → ℕ}
    (htree : IsSphericallySymmetricTree ω hω μ o b) {f : G → ℝ}
    (hf : IsSphericallySymmetric ω hω {o} f) (x : G) (hr : 1 ≤ distToSet ω hω x {o}) :
    weightedGraphLaplacian ω μ f x =
      (b (distToSet ω hω x {o}) : ℝ) *
          (radialVal ω hω {o} f (distToSet ω hω x {o} + 1) -
            radialVal ω hω {o} f (distToSet ω hω x {o})) +
        (radialVal ω hω {o} f (distToSet ω hω x {o} - 1) -
          radialVal ω hω {o} f (distToSet ω hω x {o})) := by
  have hlap := weightedGraphLaplacian_of_isSphericallySymmetric hω hfin hconn
    (Set.singleton_nonempty o) μ hf x hr
  have hx : x ∈ combSphere ω hω {o} (distToSet ω hω x {o}) := rfl
  have hout := htree.2.2.2.2.1 (distToSet ω hω x {o}) hr x hx
  have hinn := htree.2.2.2.2.2 (distToSet ω hω x {o}) hr x hx
  rw [hlap, hout, hinn, one_mul]

end SphericallySymmetricTreeDef

section ConcreteSphericallySymmetricTree

/-- Unit edge weight on `SimpleGraph.sphericallySymmetricTree b`. -/
@[expose] noncomputable def symmTreeWeight (b : ℕ → ℕ) :
    SimpleGraph.SphericallySymmetricVertex b → SimpleGraph.SphericallySymmetricVertex b → ℝ :=
  simpleGraphWeight (SimpleGraph.sphericallySymmetricTree b)

/-- Definitional unfolding of `symmTreeWeight`. -/
lemma symmTreeWeight_def (b : ℕ → ℕ) :
    symmTreeWeight b = simpleGraphWeight (SimpleGraph.sphericallySymmetricTree b) := rfl

/-- The edge weight `symmTreeWeight b` is a valid graph weight. -/
theorem isGraphWeight_symmTreeWeight (b : ℕ → ℕ) :
    IsGraphWeight (symmTreeWeight b) :=
  isGraphWeight_simpleGraphWeight (SimpleGraph.sphericallySymmetricTree b)

/-- `symmTreeWeight b` has finite support at every vertex. -/
theorem locallyFinite_symmTreeWeight (b : ℕ → ℕ) :
    ∀ x : SimpleGraph.SphericallySymmetricVertex b, {y | 0 < symmTreeWeight b x y}.Finite := by
  intro x
  refine ((SimpleGraph.sphericallySymmetricTree b).neighborFinset x).finite_toSet.subset
    fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hy
  by_contra hnot
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hnot
  rw [symmTreeWeight_def, simpleGraphWeight_of_not_adj hnot] at hy
  exact lt_irrefl 0 hy

/-- The support graph of `symmTreeWeight b` is connected. -/
theorem connected_supportGraph_symmTreeWeight (b : ℕ → ℕ) :
    (supportGraph (symmTreeWeight b) (isGraphWeight_symmTreeWeight b)).Connected := by
  simp only [symmTreeWeight_def, supportGraph_simpleGraphWeight]
  exact (SimpleGraph.isTree_sphericallySymmetricTree b).connected

/-- Combinatorial distance from the root `.root b` to `v` in `symmTreeWeight b` equals `v.1.length`.
-/
theorem combDist_symmTreeWeight_root (b : ℕ → ℕ) (v : SimpleGraph.SphericallySymmetricVertex b) :
    combDist (symmTreeWeight b) (isGraphWeight_symmTreeWeight b) (.root b) v = v.1.length := by
  simp only [combDist_def, symmTreeWeight_def, supportGraph_simpleGraphWeight,
    SimpleGraph.dist_root_sphericallySymmetricTree]

/-- The `r`-sphere around `{.root b}` in `symmTreeWeight b` consists of all vertices of sequence
length `r`. -/
theorem combSphere_symmTreeWeight_singleton_root (b : ℕ → ℕ) (r : ℕ) :
    combSphere (symmTreeWeight b) (isGraphWeight_symmTreeWeight b) {.root b} r =
      {v : SimpleGraph.SphericallySymmetricVertex b | v.1.length = r} := by
  ext v
  rw [mem_combSphere_iff, distToSet_singleton (connected_supportGraph_symmTreeWeight b) _ v,
    combDist_symmTreeWeight_root]
  rfl

/-- `symmTreeWeight b` with unit vertex measure `μ ≡ 1` and root `.root b` satisfies
`IsSphericallySymmetricTree` with branching function `b`. -/
theorem isSphericallySymmetricTree_symmTreeWeight (b : ℕ → ℕ) :
    IsSphericallySymmetricTree (symmTreeWeight b) (isGraphWeight_symmTreeWeight b)
      (fun _ ↦ 1) (.root b) b := by
  let T := SimpleGraph.sphericallySymmetricTree b
  let hT := SimpleGraph.isTree_sphericallySymmetricTree b
  let o := SimpleGraph.SphericallySymmetricVertex.root b
  let hω := isGraphWeight_symmTreeWeight b
  have hconn := connected_supportGraph_symmTreeWeight b
  have hdist : ∀ x : SimpleGraph.SphericallySymmetricVertex b,
      distToSet (symmTreeWeight b) hω x {o} = x.1.length := fun x ↦ by
    rw [distToSet_singleton hconn o x, combDist_symmTreeWeight_root]
  have hout : ∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere (symmTreeWeight b) hω {o} r,
      outerDegree (symmTreeWeight b) hω (fun _ ↦ 1) {o} x = (b r : ℝ) := by
    intro r _ x hx
    have hxr : x.1.length = r := by
      rw [mem_combSphere_iff, hdist] at hx
      exact hx
    rw [outerDegree_def, inv_one, one_mul, hdist x, hxr]
    let C : Finset (SimpleGraph.SphericallySymmetricVertex b) := hT.childrenFinset o x
    have hterm_eq : ∀ y : SimpleGraph.SphericallySymmetricVertex b,
        (combSphere (symmTreeWeight b) hω {o} (r + 1)).indicator
          (symmTreeWeight b x) y = if y ∈ C then (1 : ℝ) else 0 := by
      intro y
      by_cases hyC : y ∈ C
      · have hchild : hT.IsChild o x y := hT.mem_childrenFinset_iff.mp hyC
        obtain ⟨hadj, hd⟩ := hT.isChild_iff_adj_and_dist_eq.mp hchild
        rw [SimpleGraph.dist_root_sphericallySymmetricTree,
          SimpleGraph.dist_root_sphericallySymmetricTree, hxr] at hd
        have hmem : y ∈ combSphere (symmTreeWeight b) hω {o} (r + 1) := by
          rw [mem_combSphere_iff, hdist]
          exact hd
        rw [Set.indicator_of_mem hmem, symmTreeWeight_def, simpleGraphWeight_of_adj hadj]
        simp [hyC]
      · by_cases hmem : y ∈ combSphere (symmTreeWeight b) hω {o} (r + 1)
        · have hyr : y.1.length = r + 1 := by
            rw [mem_combSphere_iff, hdist] at hmem
            exact hmem
          have hnot_adj : ¬ T.Adj x y := by
            intro hadj
            apply hyC
            rw [hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq,
              SimpleGraph.dist_root_sphericallySymmetricTree,
              SimpleGraph.dist_root_sphericallySymmetricTree, hxr, hyr]
            exact ⟨hadj, rfl⟩
          rw [Set.indicator_of_mem hmem, symmTreeWeight_def, simpleGraphWeight_of_not_adj hnot_adj]
          simp [hyC]
        · simp [hyC, hmem]
    simp_rw [hterm_eq]
    rw [tsum_eq_sum (s := C) (fun _ hy ↦ by simp [hy]),
      Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl (fun _ hy ↦ by simp [hy]),
      Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_childrenFinset_sphericallySymmetricTree, hxr]
  have hinn : ∀ r : ℕ, 1 ≤ r → ∀ x ∈ combSphere (symmTreeWeight b) hω {o} r,
      innerDegree (symmTreeWeight b) hω (fun _ ↦ 1) {o} x = 1 := by
    intro r hr x hx
    have hxr : x.1.length = r := by
      rw [mem_combSphere_iff, hdist] at hx
      exact hx
    have hx_ne : x ≠ o := fun h ↦ by
      have hlen := congrArg (fun v : SimpleGraph.SphericallySymmetricVertex b ↦ v.1.length) h
      simp [o, hxr] at hlen
      omega
    simp only [innerDegree_def, hdist x, hxr, hr, ↓reduceIte, inv_one, one_mul]
    rw [tsum_eq_single x.parent]
    · have hpar_len : x.parent.1.length = r - 1 := by simp [hxr]
      have hmem : x.parent ∈ combSphere (symmTreeWeight b) hω {o} (r - 1) := by
        rw [mem_combSphere_iff, hdist]
        exact hpar_len
      obtain ⟨k, hk, hx_eq⟩ :=
        SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hx_ne, rfl⟩
      have hadj : T.Adj x x.parent :=
        SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inr ⟨k, hk, hx_eq⟩)
      rw [Set.indicator_of_mem hmem, symmTreeWeight_def, simpleGraphWeight_of_adj hadj]
    · intro y hy
      by_cases hmem : y ∈ combSphere (symmTreeWeight b) hω {o} (r - 1)
      · rw [Set.indicator_of_mem hmem]
        have hyr : y.1.length = r - 1 := by
          rw [mem_combSphere_iff, hdist] at hmem
          exact hmem
        have hnot_adj : ¬ T.Adj x y := by
          rw [SimpleGraph.sphericallySymmetricTree_adj]
          rintro (⟨_, _, rfl⟩ | ⟨k, hk, hx_eq⟩)
          · simp [hxr] at hyr
            omega
          · apply hy
            rw [hx_eq, SimpleGraph.SphericallySymmetricVertex.parent_snoc]
        rw [symmTreeWeight_def]
        exact simpleGraphWeight_of_not_adj hnot_adj
      · simp [hmem]
  refine ⟨⟨fun x y hr1 hxy ↦ ?_, fun x y hr1 hxy ↦ ?_⟩, fun x y ↦ ?_, fun r x hx y hy ↦ ?_,
    fun _ ↦ rfl, hout, hinn⟩
  · have hx : x ∈ combSphere (symmTreeWeight b) hω {o} (distToSet (symmTreeWeight b) hω x {o}) :=
      rfl
    have hy : y ∈ combSphere (symmTreeWeight b) hω {o} (distToSet (symmTreeWeight b) hω y {o}) :=
      rfl
    rw [hout _ hr1 x hx, hout _ (hxy ▸ hr1) y hy, hxy]
  · have hx : x ∈ combSphere (symmTreeWeight b) hω {o} (distToSet (symmTreeWeight b) hω x {o}) :=
      rfl
    have hy : y ∈ combSphere (symmTreeWeight b) hω {o} (distToSet (symmTreeWeight b) hω y {o}) :=
      rfl
    rw [hinn _ hr1 x hx, hinn _ (hxy ▸ hr1) y hy]
  · by_cases hadj : T.Adj x y
    · exact Or.inr (by rw [symmTreeWeight_def]; exact simpleGraphWeight_of_adj hadj)
    · exact Or.inl (by rw [symmTreeWeight_def]; exact simpleGraphWeight_of_not_adj hadj)
  · rw [mem_combSphere_iff, hdist] at hx hy
    have hnot_adj : ¬ T.Adj x y := by
      rw [SimpleGraph.sphericallySymmetricTree_adj]
      rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
      · simp [hx] at hy
      · simp [hy] at hx
    rw [symmTreeWeight_def]
    exact simpleGraphWeight_of_not_adj hnot_adj

/-- Intended-domain non-vacuity witness: instantiates `IsSphericallySymmetricTree` on both
the infinite binary tree ($b \equiv 2$) and the polynomial-branching tree $b(r) = (r + 1)^2$. -/
theorem exists_symmTree_witness :
    (∃ (ω : SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2) →
        SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2) → ℝ)
      (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected)
      (_ : Infinite (SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2))),
      IsSphericallySymmetricTree ω hω (fun _ ↦ 1) (.root (fun _ ↦ 2)) (fun _ ↦ 2)) ∧
    (∃ (ω : SimpleGraph.SphericallySymmetricVertex (fun r ↦ (r + 1) ^ 2) →
        SimpleGraph.SphericallySymmetricVertex (fun r ↦ (r + 1) ^ 2) → ℝ)
      (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected)
      (_ : Infinite (SimpleGraph.SphericallySymmetricVertex (fun r ↦ (r + 1) ^ 2))),
      IsSphericallySymmetricTree ω hω (fun _ ↦ 1)
        (.root (fun r ↦ (r + 1) ^ 2)) (fun r ↦ (r + 1) ^ 2)) :=
  ⟨⟨symmTreeWeight (fun _ ↦ 2), isGraphWeight_symmTreeWeight _,
      locallyFinite_symmTreeWeight _, connected_supportGraph_symmTreeWeight _,
      SimpleGraph.infinite_sphericallySymmetricVertex_of_pos (fun _ ↦ by omega),
      isSphericallySymmetricTree_symmTreeWeight _⟩,
    ⟨symmTreeWeight (fun r ↦ (r + 1) ^ 2), isGraphWeight_symmTreeWeight _,
      locallyFinite_symmTreeWeight _, connected_supportGraph_symmTreeWeight _,
      SimpleGraph.infinite_sphericallySymmetricVertex_of_pos (fun r ↦ by positivity),
      isSphericallySymmetricTree_symmTreeWeight _⟩⟩

end ConcreteSphericallySymmetricTree

section OptimalityAndComparison

private lemma rpow_neg_sub_rpow_neg_le {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) :
    b ^ (-β) - a ^ (-β) ≤ -β * b ^ (-β - 1) * (b - a) := by
  set x := a / b
  have hx : 0 < x := div_pos ha hb
  have hw1 : 0 ≤ β / (β + 1) := by positivity
  have hw2 : 0 ≤ 1 / (β + 1) := by positivity
  have hw_sum : β / (β + 1) + 1 / (β + 1) = 1 := by
    field_simp [show β + 1 ≠ 0 by linarith]
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := x) (p₂ := x ^ (-β))
    hw1 hw2 hx.le (Real.rpow_nonneg hx.le _) hw_sum
  have hlhs : x ^ (β / (β + 1)) * (x ^ (-β)) ^ (1 / (β + 1)) = 1 := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    have hexp : β / (β + 1) + -β * (1 / (β + 1)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hlhs] at hamgm
  have hβ1 : 0 < β + 1 := by linarith
  have hbern : 1 + β * (1 - x) ≤ x ^ (-β) := by
    have hmul := mul_le_mul_of_nonneg_left hamgm hβ1.le
    have hrhs : (β + 1) * (β / (β + 1) * x + 1 / (β + 1) * x ^ (-β)) =
        β * x + x ^ (-β) := by
      field_simp [hβ1.ne']
    rw [mul_one, hrhs] at hmul
    linarith
  have hscale := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hb.le (-β))
  have hrhs2 : b ^ (-β) * x ^ (-β) = a ^ (-β) := by
    rw [← Real.mul_rpow hb.le hx.le]
    congr 1
    dsimp only [x]
    exact mul_div_cancel₀ a hb.ne'
  have hb_inv : b ^ (-β) * b⁻¹ = b ^ (-β - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]
  have hlhs2 : b ^ (-β) * (1 + β * (1 - x)) = b ^ (-β) + β * b ^ (-β - 1) * (b - a) := by
    calc b ^ (-β) * (1 + β * (1 - a / b))
        = b ^ (-β) + β * (b ^ (-β) * b⁻¹) * (b - a) := by
          field_simp [hb.ne']
      _ = b ^ (-β) + β * b ^ (-β - 1) * (b - a) := by rw [hb_inv]
  rw [hlhs2, hrhs2] at hscale
  linarith

private theorem infinite_bounded_sol_of_supersol_combDist {G : Type*} [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 < V x) (o : G) {Rhat : ℕ} {h : G → ℝ}
    (hh_sup : IsSupersol ω μ (fun _ ↦ 0) {x | Rhat ≤ combDist ω hω o x} (-V) h)
    (hh_pos : ∀ x, Rhat ≤ combDist ω hω o x → 0 < h x)
    (hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds 0)) :
    {u : G → ℝ | IsSol ω μ V Set.univ 0 u ∧ BddAbove (Set.range (fun x ↦ |u x|))}.Infinite := by
  let _ : PseudoMetricSpace G := (combMetricSpace ω hω hconn).toPseudoMetricSpace
  have hdist_eq : ∀ x : G, dist x o = (combDist ω hω o x : ℝ) := fun x ↦ by
    change (combDist ω hω x o : ℝ) = (combDist ω hω o x : ℝ)
    rw [combDist_comm]
  have hball_compl : (Metric.ball o (Rhat : ℝ))ᶜ = {x | Rhat ≤ combDist ω hω o x} := by
    ext x
    simp only [Set.mem_compl_iff, Metric.mem_ball, hdist_eq, not_lt, Set.mem_ofPred_eq,
      Nat.cast_le]
  have hballs : ∀ R : ℝ, (Metric.ball o R).Finite := by
    intro R
    by_cases hR : R ≤ 0
    · have hempty : Metric.ball o R = ∅ := by
        ext x
        simp only [Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hR.trans dist_nonneg
      rw [hempty]
      exact Set.finite_empty
    · push Not at hR
      refine (finite_combDist_le hfin hconn o ⌈R⌉₊).subset fun x hx ↦ ?_
      rw [Metric.mem_ball, hdist_eq] at hx
      rw [Set.mem_ofPred_eq]
      have hceil : (combDist ω hω o x : ℝ) ≤ (⌈R⌉₊ : ℕ) := hx.le.trans (Nat.le_ceil R)
      exact_mod_cast hceil
  have hcomap_eq : (Filter.atTop : Filter ℝ).comap (fun x ↦ dist x o) =
      (Filter.atTop : Filter ℕ).comap (fun x ↦ combDist ω hω o x) := by
    have hfun : (fun x : G ↦ dist x o) = (Nat.cast : ℕ → ℝ) ∘ fun x ↦ combDist ω hω o x :=
      funext hdist_eq
    rw [hfun, ← Filter.comap_comap, Nat.comap_cast_atTop]
  have hh_lim' : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x o)) (nhds 0) := by
    rwa [hcomap_eq]
  exact infinite_bounded_sol_of_supersol hω hfin hconn hμ hV o hballs (by rwa [hball_compl])
    (fun x hx ↦ by rw [hball_compl] at hx; exact hh_pos x hx) hh_lim'

/-- **Optimality of $\alpha \in [0, 1]$ on Spherically Symmetric Trees** (`Corollary 3.6`): on
an infinite connected locally finite spherically symmetric tree with
constant branching $b(r) = b_0 \ge 2$, if $0 < V(x)$ everywhere and
$V(x) \le C_0 \rho(x, o)^{-\alpha}$ for $\rho(x, o) \ge R_0 \ge 2$ with $\alpha > 1$, then
there exist infinitely many bounded global solutions of $\Delta u - V u = 0$, and for every
$\gamma > 0$ there exists a global solution $u$ with $0 \le u \le \gamma$ and
$\lim_{\rho(x, o) \to \infty} u(x) = \gamma$. -/
theorem optimality_alpha_sphericallySymmetricTree {G : Type*} [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} {o : G} {b₀ : ℕ}
    (htree : IsSphericallySymmetricTree ω hω μ o (fun _ ↦ b₀)) (hb₀ : 2 ≤ b₀)
    (hV_pos : ∀ x, 0 < V x)
    (hV_decay : ∃ C₀ R₀ α : ℝ, 0 < C₀ ∧ 1 < α ∧ 2 ≤ R₀ ∧
      ∀ x, R₀ ≤ (distToSet ω hω x {o} : ℝ) → V x ≤ C₀ * (distToSet ω hω x {o} : ℝ) ^ (-α)) :
    {u : G → ℝ | IsSol ω μ V Set.univ 0 u ∧ BddAbove (Set.range (fun x ↦ |u x|))}.Infinite ∧
      ∀ {γ : ℝ}, 0 < γ → ∃ u : G → ℝ, IsSol ω μ V Set.univ 0 u ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ γ) ∧
        Filter.Tendsto u (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds γ) := by
  obtain ⟨C₀, R₀, α, hC₀, hα, hR₀, hV_upper⟩ := hV_decay
  have hμ : ∀ x, 0 < μ x := fun x ↦ by rw [htree.2.2.2.1 x]; exact zero_lt_one
  let β : ℝ := (α - 1) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  let h : G → ℝ := fun x ↦
    if distToSet ω hω x {o} = 0 then 0 else (distToSet ω hω x {o} : ℝ) ^ (-β)
  have hh_symm : IsSphericallySymmetric ω hω {o} h := fun x y hxy ↦ by
    simp only [h, hxy]
  have hh_rad : ∀ r : ℕ, 1 ≤ r → radialVal ω hω {o} h r = (r : ℝ) ^ (-β) := by
    intro r hr
    obtain ⟨y, hy⟩ := combSphere_nonempty hfin hconn (Set.finite_singleton o)
      (Set.singleton_nonempty o) r
    rw [radialVal_eq_of_mem hh_symm hy]
    have hdy : distToSet ω hω y {o} = r := hy
    have hr0 : r ≠ 0 := by omega
    simp [h, hdy, hr0]
  have hratio_lim : Filter.Tendsto
      (fun r : ℕ ↦ (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ (β + 1)) Filter.atTop (nhds 1) := by
    have hsub1 : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) - 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Filter.Tendsto (fun r : ℕ ↦ 2 * ((r : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub1)
    have hquot : Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1) / ((r : ℝ) - 1))
        Filter.atTop (nhds 1) := by
      have hev : ∀ᶠ r : ℕ in Filter.atTop,
          ((r : ℝ) + 1) / ((r : ℝ) - 1) = 1 + 2 * ((r : ℝ) - 1)⁻¹ := by
        refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
        have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
        field_simp [show (r : ℝ) - 1 ≠ 0 by linarith]
        ring
      rw [Filter.tendsto_congr' hev]
      simpa using tendsto_const_nhds.add hinv
    obtain ⟨k, hk⟩ := exists_nat_ge (β + 1)
    have hpowk : Filter.Tendsto (fun r : ℕ ↦ (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ k)
        Filter.atTop (nhds 1) := by
      simpa using hquot.pow k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpowk ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
      have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hge1 : 1 ≤ ((r : ℝ) + 1) / ((r : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      exact Real.one_le_rpow hge1 (by linarith)
    · refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
      have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hge1 : 1 ≤ ((r : ℝ) + 1) / ((r : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      calc (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ (β + 1)
          ≤ (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hk
        _ = (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ k := Real.rpow_natCast _ k
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hratio_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)))
  let c₁ : ℝ := (β / 2) * (2 : ℝ) ^ (-β - 1)
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((C₀ / c₁) ^ (1 / β))
  let Rhat : ℕ := max 2 (max ⌈R₀⌉₊ (max N₁ N₂))
  have hh_sup : IsSupersol ω μ (fun _ ↦ 0) {x | Rhat ≤ combDist ω hω o x} (-V) h := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← distToSet_singleton hconn o x] at hx
    set r := distToSet ω hω x {o}
    have hr2 : 2 ≤ r := (le_max_left 2 _).trans hx
    have hr1 : 1 ≤ r := by omega
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
    have hr_pos : 0 < (r : ℝ) := by linarith
    have hrp_pos : 0 < (r : ℝ) + 1 := by linarith
    have hrm_pos : 0 < (r : ℝ) - 1 := by linarith
    have hlap := weightedGraphLaplacian_of_isSphericallySymmetricTree hω hfin hconn htree
      hh_symm x hr1
    rw [hh_rad (r + 1) (by omega), hh_rad r hr1, hh_rad (r - 1) (by omega)] at hlap
    have hcast_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_one, hcast_sub] at hlap
    have hstep_p := rpow_neg_sub_rpow_neg_le hr_pos hrp_pos hβ
    have hstep_m := rpow_neg_sub_rpow_neg_le hr_pos hrm_pos hβ
    have hb₀_real : (2 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_le.mpr hb₀
    have hdiff_p_nonpos : ((r : ℝ) + 1) ^ (-β) - (r : ℝ) ^ (-β) ≤ 0 := by
      have : -β * ((r : ℝ) + 1) ^ (-β - 1) * (((r : ℝ) + 1) - (r : ℝ)) ≤ 0 := by
        nlinarith [Real.rpow_pos_of_pos hrp_pos (-β - 1)]
      linarith
    have hb_term : (b₀ : ℝ) * (((r : ℝ) + 1) ^ (-β) - (r : ℝ) ^ (-β)) ≤
        -2 * β * ((r : ℝ) + 1) ^ (-β - 1) := by
      have h1 : (b₀ : ℝ) * (((r : ℝ) + 1) ^ (-β) - (r : ℝ) ^ (-β)) ≤
          (2 : ℝ) * (((r : ℝ) + 1) ^ (-β) - (r : ℝ) ^ (-β)) :=
        mul_le_mul_of_nonpos_right hb₀_real hdiff_p_nonpos
      linarith
    have hrN₁ : N₁ ≤ r := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans
      ((le_max_right 2 _).trans hx))
    have hrat_le : (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ (β + 1) ≤ 3 / 2 := (hN₁ r hrN₁).le
    have hrm_eq : ((r : ℝ) - 1) ^ (-β - 1) =
        (((r : ℝ) + 1) / ((r : ℝ) - 1)) ^ (β + 1) * ((r : ℝ) + 1) ^ (-β - 1) := by
      rw [Real.div_rpow hrp_pos.le hrm_pos.le]
      have h1 : ((r : ℝ) + 1) ^ (β + 1) * ((r : ℝ) + 1) ^ (-β - 1) = 1 := by
        rw [← Real.rpow_add hrp_pos]
        have : (β + 1) + (-β - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      have h2 : (((r : ℝ) - 1) ^ (β + 1))⁻¹ = ((r : ℝ) - 1) ^ (-β - 1) := by
        rw [← Real.rpow_neg hrm_pos.le]
        congr 1
        ring
      calc ((r : ℝ) - 1) ^ (-β - 1)
          = 1 * (((r : ℝ) - 1) ^ (β + 1))⁻¹ := by rw [one_mul, h2]
        _ = (((r : ℝ) + 1) ^ (β + 1) * ((r : ℝ) + 1) ^ (-β - 1)) *
              (((r : ℝ) - 1) ^ (β + 1))⁻¹ := by rw [h1]
        _ = ((r : ℝ) + 1) ^ (β + 1) / ((r : ℝ) - 1) ^ (β + 1) *
              ((r : ℝ) + 1) ^ (-β - 1) := by ring
    have hm_term : ((r : ℝ) - 1) ^ (-β) - (r : ℝ) ^ (-β) ≤
        (3 / 2) * β * ((r : ℝ) + 1) ^ (-β - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hrat_le
        (Real.rpow_nonneg hrp_pos.le (-β - 1))
      rw [← hrm_eq] at hmul
      nlinarith
    have h2r : (2 : ℝ) ^ (-β - 1) * (r : ℝ) ^ (-β - 1) ≤ ((r : ℝ) + 1) ^ (-β - 1) := by
      rw [← Real.mul_rpow (by norm_num) hr_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hrp_pos (by linarith) (by linarith)
    have hlap_le : weightedGraphLaplacian ω μ h x ≤ -c₁ * (r : ℝ) ^ (-β - 1) := by
      dsimp only [c₁]
      nlinarith
    have hrN₂ : N₂ ≤ r := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans
      ((le_max_right 2 _).trans hx))
    have hpow_ge : C₀ / c₁ ≤ (r : ℝ) ^ β := by
      have hbase_nn : 0 ≤ C₀ / c₁ := div_nonneg hC₀.le hc₁.le
      have hlt : (C₀ / c₁) ^ (1 / β) ≤ (r : ℝ) := hN₂.le.trans (Nat.cast_le.mpr hrN₂)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hlt hβ.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
      exact hpow
    have hV_dom : C₀ * (r : ℝ) ^ (-α) ≤ c₁ * (r : ℝ) ^ (-β - 1) := by
      have h1 : C₀ ≤ c₁ * (r : ℝ) ^ β := (div_le_iff₀' hc₁).mp hpow_ge
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le (-α))
      have hexp : β + -α = -β - 1 := by dsimp only [β]; ring
      rw [mul_assoc, ← Real.rpow_add hr_pos, hexp] at h2
      exact h2
    have hrR₀ : R₀ ≤ (r : ℝ) := (Nat.le_ceil R₀).trans
      (Nat.cast_le.mpr ((le_max_left ⌈R₀⌉₊ _).trans ((le_max_right 2 _).trans hx)))
    have hV_bound := hV_upper x hrR₀
    have hVx_nn : 0 ≤ V x * h x := by
      refine mul_nonneg (hV_pos x).le ?_
      have hr0 : distToSet ω hω x {o} ≠ 0 := by omega
      simp only [h, hr0, ↓reduceIte]
      exact Real.rpow_nonneg hr_pos.le _
    simp only [Pi.neg_apply]
    linarith
  have hh_pos : ∀ x, Rhat ≤ combDist ω hω o x → 0 < h x := by
    intro x hx
    rw [← distToSet_singleton hconn o x] at hx
    have hr2 : 2 ≤ distToSet ω hω x {o} := (le_max_left 2 _).trans hx
    have hr0 : distToSet ω hω x {o} ≠ 0 := by omega
    simp only [h, hr0, ↓reduceIte]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds 0) := by
    have hbase : Filter.Tendsto (fun x : G ↦ (combDist ω hω o x : ℝ))
        (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp Filter.tendsto_id).comp Filter.tendsto_comap
    have hrpow_lim : Filter.Tendsto (fun x : G ↦ (combDist ω hω o x : ℝ) ^ (-β))
        (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds 0) :=
      (tendsto_rpow_neg_atTop hβ).comp hbase
    have hev : ∀ᶠ x : G in Filter.atTop.comap (fun x ↦ combDist ω hω o x),
        (combDist ω hω o x : ℝ) ^ (-β) = h x := by
      rw [Filter.eventually_comap]
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop 1) fun m hm x hmx ↦ ?_
      have hd : distToSet ω hω x {o} = m := by rw [distToSet_singleton hconn o x, hmx]
      have hm0 : m ≠ 0 := by omega
      simp [h, hd, hmx, hm0]
    exact hrpow_lim.congr' hev
  exact ⟨infinite_bounded_sol_of_supersol_combDist hω hfin hconn hμ hV_pos o hh_sup hh_pos hh_lim,
    fun hγ ↦ exists_bounded_sol_tendsto_combDist hω hfin hconn hμ hV_pos o hh_sup hh_pos hh_lim hγ⟩

/-- **Optimality of Bounded Outer Degree on Spherically Symmetric Trees** (`Theorem 3.7`, proved
in Section 5 lines 920–965): on an infinite connected
locally finite spherically symmetric tree with branching function $b(r) = (r + 1)^p$ ($p \ge 1$),
potential $V(x) = (1 + \rho(x, o))^{-\alpha}$ with $\alpha \in [0, 1]$, and $\alpha + p > 1$,
there exist infinitely many bounded global solutions of $\Delta u - V u = 0$, and for every
$\gamma > 0$ there exists a global solution $u$ with $0 \le u \le \gamma$ and
$\lim_{\rho(x, o) \to \infty} u(x) = \gamma$. -/
theorem optimality_outerDegree_sphericallySymmetricTree {G : Type*} [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} {o : G} {p : ℕ}
    (htree : IsSphericallySymmetricTree ω hω μ o (fun r ↦ (r + 1) ^ p)) (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hαp : 1 < α + (p : ℝ))
    (hV : ∀ x, V x = (1 + (distToSet ω hω x {o} : ℝ)) ^ (-α)) :
    {u : G → ℝ | IsSol ω μ V Set.univ 0 u ∧ BddAbove (Set.range (fun x ↦ |u x|))}.Infinite ∧
      ∀ {γ : ℝ}, 0 < γ → ∃ u : G → ℝ, IsSol ω μ V Set.univ 0 u ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ γ) ∧
        Filter.Tendsto u (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds γ) := by
  have hμ : ∀ x, 0 < μ x := fun x ↦ by rw [htree.2.2.2.1 x]; exact zero_lt_one
  have hV_pos : ∀ x, 0 < V x := fun x ↦ by
    rw [hV x]
    exact Real.rpow_pos_of_pos (by positivity) _
  let β : ℝ := (α + (p : ℝ) - 1) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hexp_pos : 0 < (p : ℝ) + α - β - 1 := by dsimp only [β]; linarith
  let h : G → ℝ := fun x ↦ (1 + (distToSet ω hω x {o} : ℝ)) ^ (-β)
  have hh_symm : IsSphericallySymmetric ω hω {o} h := fun x y hxy ↦ by
    simp only [h, hxy]
  have hh_rad : ∀ r : ℕ, radialVal ω hω {o} h r = (1 + (r : ℝ)) ^ (-β) := by
    intro r
    obtain ⟨y, hy⟩ := combSphere_nonempty hfin hconn (Set.finite_singleton o)
      (Set.singleton_nonempty o) r
    rw [radialVal_eq_of_mem hh_symm hy]
    simp only [h, mem_combSphere_iff.mp hy]
  let c₁ : ℝ := (2 : ℝ) ^ (-β - 1) * β
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := (2 : ℝ) ^ α * β
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * c₂ / c₁)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 / c₁) ^ (1 / ((p : ℝ) + α - β - 1)))
  let Rhat : ℕ := max 2 (max N₁ N₂)
  have hh_sup : IsSupersol ω μ (fun _ ↦ 0) {x | Rhat ≤ combDist ω hω o x} (-V) h := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← distToSet_singleton hconn o x] at hx
    set r := distToSet ω hω x {o}
    have hr2 : 2 ≤ r := (le_max_left 2 _).trans hx
    have hr1 : 1 ≤ r := by omega
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
    have hr_pos : 0 < (r : ℝ) := by linarith
    have hr1_pos : 0 < (r : ℝ) + 1 := by linarith
    have hr2_pos : 0 < (r : ℝ) + 2 := by linarith
    have hlap := weightedGraphLaplacian_of_isSphericallySymmetricTree hω hfin hconn htree
      hh_symm x hr1
    rw [hh_rad (r + 1), hh_rad r, hh_rad (r - 1)] at hlap
    have hcast_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    push_cast at hlap
    rw [hcast_sub] at hlap
    have hsimp1 : 1 + ((r : ℝ) + 1) = (r : ℝ) + 2 := by ring
    have hsimp2 : 1 + (r : ℝ) = (r : ℝ) + 1 := by ring
    have hsimp3 : 1 + ((r : ℝ) - 1) = (r : ℝ) := by ring
    rw [hsimp1, hsimp2, hsimp3] at hlap
    have hstep_p := rpow_neg_sub_rpow_neg_le hr1_pos hr2_pos hβ
    have hstep_m := rpow_neg_sub_rpow_neg_le hr1_pos hr_pos hβ
    have h2r : (2 : ℝ) ^ (-β - 1) * (r : ℝ) ^ (-β - 1) ≤ ((r : ℝ) + 2) ^ (-β - 1) := by
      rw [← Real.mul_rpow (by norm_num) hr_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hr2_pos (by linarith) (by linarith)
    have hrp_le : (r : ℝ) ^ p ≤ ((r : ℝ) + 1) ^ p :=
      pow_le_pow_left₀ hr_pos.le (by linarith) p
    have hdiff_p_nonpos : ((r : ℝ) + 2) ^ (-β) - ((r : ℝ) + 1) ^ (-β) ≤ 0 := by
      have : -β * ((r : ℝ) + 2) ^ (-β - 1) * (((r : ℝ) + 2) - ((r : ℝ) + 1)) ≤ 0 := by
        nlinarith [Real.rpow_pos_of_pos hr2_pos (-β - 1)]
      linarith
    have hp_prod : (r : ℝ) ^ p * (r : ℝ) ^ (-β - 1) = (r : ℝ) ^ ((p : ℝ) - β - 1) := by
      rw [← Real.rpow_natCast (r : ℝ) p, ← Real.rpow_add hr_pos]
      congr 1
      ring
    have hp_term : ((r : ℝ) + 1) ^ p * (((r : ℝ) + 2) ^ (-β) - ((r : ℝ) + 1) ^ (-β)) ≤
        -c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) := by
      have h1 : ((r : ℝ) + 1) ^ p * (((r : ℝ) + 2) ^ (-β) - ((r : ℝ) + 1) ^ (-β)) ≤
          (r : ℝ) ^ p * (((r : ℝ) + 2) ^ (-β) - ((r : ℝ) + 1) ^ (-β)) :=
        mul_le_mul_of_nonpos_right hrp_le hdiff_p_nonpos
      have h2 : (r : ℝ) ^ p * (((r : ℝ) + 2) ^ (-β) - ((r : ℝ) + 1) ^ (-β)) ≤
          (r : ℝ) ^ p * (-β * ((r : ℝ) + 2) ^ (-β - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le p)
      have h3 : (r : ℝ) ^ p * (-β * ((r : ℝ) + 2) ^ (-β - 1)) ≤
          (r : ℝ) ^ p * (-β * ((2 : ℝ) ^ (-β - 1) * (r : ℝ) ^ (-β - 1))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hr_pos.le p)
      have h4 : (r : ℝ) ^ p * (-β * ((2 : ℝ) ^ (-β - 1) * (r : ℝ) ^ (-β - 1))) =
          -c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) := by
        dsimp only [c₁]
        rw [← hp_prod]
        ring
      linarith
    have hlap_est : weightedGraphLaplacian ω μ h x ≤
        -c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) + β * (r : ℝ) ^ (-β - 1) := by
      linarith
    have h1r_ge : (r : ℝ) ^ α ≤ (1 + (r : ℝ)) ^ α :=
      Real.rpow_le_rpow hr_pos.le (by linarith) hα0
    have h1r_le : (1 + (r : ℝ)) ^ α ≤ (2 : ℝ) ^ α * (r : ℝ) ^ α := by
      rw [← Real.mul_rpow (by norm_num) hr_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hα0
    have hinvV : (V x)⁻¹ = (1 + (r : ℝ)) ^ α := by
      rw [hV x, ← Real.rpow_neg (by positivity), neg_neg]
    have hprod1 : (r : ℝ) ^ ((p : ℝ) - β - 1) * (r : ℝ) ^ α =
        (r : ℝ) ^ ((p : ℝ) + α - β - 1) := by
      rw [← Real.rpow_add hr_pos]
      congr 1
      ring
    have hprod2 : (r : ℝ) ^ (-β - 1) * (r : ℝ) ^ α = (r : ℝ) ^ (α - β - 1) := by
      rw [← Real.rpow_add hr_pos]
      congr 1
      ring
    have hratio_est : weightedGraphLaplacian ω μ h x * (V x)⁻¹ ≤
        -c₁ * (r : ℝ) ^ ((p : ℝ) + α - β - 1) + c₂ * (r : ℝ) ^ (α - β - 1) := by
      rw [hinvV]
      have h1 : weightedGraphLaplacian ω μ h x * (1 + (r : ℝ)) ^ α ≤
          (-c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) + β * (r : ℝ) ^ (-β - 1)) * (1 + (r : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_right hlap_est (Real.rpow_nonneg (by positivity) α)
      have h2 : -c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) * (1 + (r : ℝ)) ^ α ≤
          -c₁ * (r : ℝ) ^ ((p : ℝ) - β - 1) * (r : ℝ) ^ α :=
        mul_le_mul_of_nonpos_left h1r_ge
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _))
      have h3 : β * (r : ℝ) ^ (-β - 1) * (1 + (r : ℝ)) ^ α ≤
          β * (r : ℝ) ^ (-β - 1) * ((2 : ℝ) ^ α * (r : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left h1r_le
          (mul_nonneg hβ.le (Real.rpow_nonneg hr_pos.le _))
      dsimp only [c₂]
      rw [← hprod1, ← hprod2]
      linarith
    have hr_tail : (r : ℝ) ^ (α - β - 1) ≤ (r : ℝ) ^ ((p : ℝ) + α - β - 1) * (r : ℝ)⁻¹ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      have hexp_le : α - β - 1 ≤ ((p : ℝ) + α - β - 1) + (-1) := by linarith
      calc (r : ℝ) ^ (α - β - 1)
          ≤ (r : ℝ) ^ (((p : ℝ) + α - β - 1) + (-1)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ = (r : ℝ) ^ ((p : ℝ) + α - β - 1) * (r : ℝ) ^ (-1 : ℝ) := Real.rpow_add hr_pos _ _
        _ = (r : ℝ) ^ ((p : ℝ) + α - β - 1) * (r : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
    have hrN₁ : N₁ ≤ r := (le_max_left N₁ N₂).trans ((le_max_right 2 _).trans hx)
    have hsmall : c₂ * (r : ℝ)⁻¹ ≤ c₁ / 2 := by
      have hlt : 2 * c₂ / c₁ ≤ (r : ℝ) := hN₁.le.trans (Nat.cast_le.mpr hrN₁)
      rw [← div_eq_mul_inv, div_le_iff₀ hr_pos]
      have hmul := (div_le_iff₀' hc₁).mp hlt
      linarith
    have hratio_half : weightedGraphLaplacian ω μ h x * (V x)⁻¹ ≤
        -(c₁ / 2) * (r : ℝ) ^ ((p : ℝ) + α - β - 1) := by
      have h1 : c₂ * (r : ℝ) ^ (α - β - 1) ≤
          (c₂ * (r : ℝ)⁻¹) * (r : ℝ) ^ ((p : ℝ) + α - β - 1) := by
        have := mul_le_mul_of_nonneg_left hr_tail hc₂.le
        linarith
      have h2 : (c₂ * (r : ℝ)⁻¹) * (r : ℝ) ^ ((p : ℝ) + α - β - 1) ≤
          (c₁ / 2) * (r : ℝ) ^ ((p : ℝ) + α - β - 1) :=
        mul_le_mul_of_nonneg_right hsmall
          (Real.rpow_nonneg hr_pos.le ((p : ℝ) + α - β - 1))
      linarith
    have hrN₂ : N₂ ≤ r := (le_max_right N₁ N₂).trans ((le_max_right 2 _).trans hx)
    have hpow_ge : 2 / c₁ ≤ (r : ℝ) ^ ((p : ℝ) + α - β - 1) := by
      have hbase_nn : 0 ≤ 2 / c₁ := by positivity
      have hlt : (2 / c₁) ^ (1 / ((p : ℝ) + α - β - 1)) ≤ (r : ℝ) :=
        hN₂.le.trans (Nat.cast_le.mpr hrN₂)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hlt hexp_pos.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hratio_neg_one : weightedGraphLaplacian ω μ h x * (V x)⁻¹ ≤ -1 := by
      have hmul : 1 ≤ (c₁ / 2) * (r : ℝ) ^ ((p : ℝ) + α - β - 1) := by
        have h1 := (div_le_iff₀' hc₁).mp hpow_ge
        linarith
      linarith
    have hfinal : weightedGraphLaplacian ω μ h x ≤ -V x := by
      have hmul := mul_le_mul_of_nonneg_right hratio_neg_one (hV_pos x).le
      rw [mul_assoc, inv_mul_cancel₀ (hV_pos x).ne', mul_one] at hmul
      linarith
    have hVx_nn : 0 ≤ V x * h x := mul_nonneg (hV_pos x).le
      (Real.rpow_nonneg (by positivity) _)
    simp only [Pi.neg_apply]
    linarith
  have hh_pos : ∀ x, Rhat ≤ combDist ω hω o x → 0 < h x := fun x _ ↦
    Real.rpow_pos_of_pos (by positivity) _
  have hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds 0) := by
    have hbase : Filter.Tendsto (fun x : G ↦ 1 + (combDist ω hω o x : ℝ))
        (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1
        ((tendsto_natCast_atTop_atTop.comp Filter.tendsto_id).comp Filter.tendsto_comap)
    have heq : h = fun x : G ↦ (1 + (combDist ω hω o x : ℝ)) ^ (-β) := by
      ext x
      simp only [h, distToSet_singleton hconn o x]
    rw [heq]
    exact (tendsto_rpow_neg_atTop hβ).comp hbase
  exact ⟨infinite_bounded_sol_of_supersol_combDist hω hfin hconn hμ hV_pos o hh_sup hh_pos hh_lim,
    fun hγ ↦ exists_bounded_sol_tendsto_combDist hω hfin hconn hμ hV_pos o hh_sup hh_pos hh_lim hγ⟩

private lemma tendsto_div_tildeZRadial_zero_of_bdd {G : Type*} {ω : G → G → ℝ}
    (hω : IsGraphWeight ω) (Ω : Set G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u : G → ℝ} (hu_bdd : BddAbove (Set.range (fun x ↦ |u x|))) :
    Filter.Tendsto (fun x ↦ u x / tildeZRadial ω hω Ω α x)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) (nhds 0) := by
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hu_le : ∀ x : G, |u x| ≤ M := fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 0)
  let l := Filter.atTop.comap (fun x : G ↦ distToSet ω hω x Ω)
  have hdist_lim : Filter.Tendsto (fun x : G ↦ (distToSet ω hω x Ω : ℝ)) l Filter.atTop :=
    (tendsto_natCast_atTop_atTop.comp Filter.tendsto_id).comp Filter.tendsto_comap
  have habs_lim : Filter.Tendsto (fun x ↦ |u x / tildeZRadial ω hω Ω α x|) l (nhds 0) := by
    by_cases hα_lt : α < 1
    · have h1α : 0 < 1 - α := by linarith
      have hdom : ∀ᶠ x in l,
          |u x / tildeZRadial ω hω Ω α x| ≤ M * (distToSet ω hω x Ω : ℝ) ^ (-(1 - α)) := by
        rw [Filter.eventually_comap]
        refine Filter.Eventually.mono (Filter.eventually_ge_atTop 2) fun m hm x hmx ↦ ?_
        have hr_pos : (0 : ℝ) < (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          linarith
        have hzt : |tildeZRadial ω hω Ω α x| = (m : ℝ) ^ (1 - α) := by
          simp only [tildeZRadial_apply, hα_lt, ↓reduceIte, abs_neg]
          rw [hmx, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        rw [abs_div, hzt, hmx, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
        exact mul_le_mul_of_nonneg_right (hu_le x) (Real.rpow_nonneg hr_pos.le _)
      have hupper : Filter.Tendsto (fun x : G ↦ M * (distToSet ω hω x Ω : ℝ) ^ (-(1 - α)))
          l (nhds 0) := by
        simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h1α).comp hdist_lim)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
    · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp hα_lt)
      subst hα_eq
      have hdom : ∀ᶠ x in l,
          |u x / tildeZRadial ω hω Ω 1 x| ≤ M * (Real.log (distToSet ω hω x Ω : ℝ))⁻¹ := by
        rw [Filter.eventually_comap]
        refine Filter.Eventually.mono (Filter.eventually_ge_atTop 2) fun m hm x hmx ↦ ?_
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
        have hzt : |tildeZRadial ω hω Ω 1 x| = Real.log (m : ℝ) := by
          simp only [tildeZRadial_apply, lt_irrefl, ↓reduceIte, abs_neg]
          rw [hmx, abs_of_pos hlog_pos]
        rw [abs_div, hzt, hmx, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hu_le x) (inv_nonneg.mpr hlog_pos.le)
      have hupper : Filter.Tendsto (fun x : G ↦ M * (Real.log (distToSet ω hω x Ω : ℝ))⁻¹)
          l (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          ((Real.tendsto_log_atTop.comp hdist_lim).inv_tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_lim)

/-- **Comparison Dichotomy on Spherically Symmetric Trees**: on an infinite connected locally
finite spherically symmetric tree with branching function $b : \mathbb{N} \to \mathbb{N}$,
fixed $\alpha \in [0, 1]$, and $V(x) = (1 + \rho(x, o))^{-\alpha}$:
1. If $b$ is bounded above, then $u = 0$ is the unique bounded global solution of
   $\Delta u - V u = 0$ (hence there exists at most one bounded solution).
2. If $b(r) = (r + 1)^p$ for some $p \ge 2$, then there exist infinitely many bounded global
   solutions of $\Delta u - V u = 0$. -/
theorem comparison_sphericallySymmetricTree {G : Type*} [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} {o : G} {b : ℕ → ℕ}
    (htree : IsSphericallySymmetricTree ω hω μ o b)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hV : ∀ x, V x = (1 + (distToSet ω hω x {o} : ℝ)) ^ (-α)) :
    ((∃ B : ℕ, ∀ r : ℕ, b r ≤ B) →
      ∀ u : G → ℝ, IsSol ω μ V Set.univ 0 u → BddAbove (Set.range (fun x ↦ |u x|)) → u = 0) ∧
    (∀ p : ℕ, 2 ≤ p → b = (fun r ↦ (r + 1) ^ p) →
      {u : G → ℝ | IsSol ω μ V Set.univ 0 u ∧ BddAbove (Set.range (fun x ↦ |u x|))}.Infinite) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩ u hu_sol hu_bdd
    have hμ : ∀ x, 0 < μ x := fun x ↦ by rw [htree.2.2.2.1 x]; exact zero_lt_one
    let k₀ : ℝ := (B : ℝ) + 1
    have hk₀ : 0 < k₀ := by positivity
    have hDplus : ∀ x : G, 1 ≤ distToSet ω hω x {o} → outerDegree ω hω μ {o} x ≤ k₀ := by
      intro x hr
      have hx : x ∈ combSphere ω hω {o} (distToSet ω hω x {o}) := rfl
      rw [htree.2.2.2.2.1 _ hr x hx]
      have hBr : (b (distToSet ω hω x {o}) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hB _)
      dsimp only [k₀]
      linarith
    have hV_lower : ∀ x : G, 1 * (1 + (distToSet ω hω x {o} : ℝ)) ^ (-α) ≤ V x := fun x ↦ by
      rw [one_mul, hV x]
    have hzero_sol : IsSol ω μ V Set.univ 0 0 := by
      rw [isSol_iff_eq]
      intro x _
      simp [weightedGraphLaplacian_zero]
    have hzero_lim : Filter.Tendsto (fun x : G ↦ (0 : G → ℝ) x / tildeZRadial ω hω {o} α x)
        (Filter.atTop.comap (fun x ↦ distToSet ω hω x {o})) (nhds 0) := by
      simp [tendsto_const_nhds]
    exact uniqueness_outerDegree hω hfin hconn hμ (Set.finite_singleton o)
      (Set.singleton_nonempty o) hk₀ hDplus hα0 hα1 one_pos hV_lower hu_sol hzero_sol
      (tendsto_div_tildeZRadial_zero_of_bdd hω {o} hα0 hα1 hu_bdd) hzero_lim
  · intro p hp hb_eq
    subst hb_eq
    have hp1 : 1 ≤ p := by omega
    have hαp : 1 < α + (p : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
      linarith
    exact (optimality_outerDegree_sphericallySymmetricTree hω hfin hconn htree hp1 hα0 hα1 hαp
      hV).1

end OptimalityAndComparison

end Papers.arxiv_2406_06505
