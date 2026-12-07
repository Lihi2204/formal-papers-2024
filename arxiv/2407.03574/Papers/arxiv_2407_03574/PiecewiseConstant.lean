module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Elizabeth Coda, "An
   Axiomatic Definition of Hierarchical Clustering", arXiv:2407.03574 (v1),
   https://arxiv.org/abs/2407.03574v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03574.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Axioms for Hierarchical Clustering of Piecewise Constant Densities

Formalization of Section 3 of Ery Arias-Castro and Elizabeth Coda,
*An Axiomatic Definition of Hierarchical Clustering* (`arXiv:2407.03574v1`):

- The class $\mathcal{F}$ of piecewise constant functions
  $f = \sum_{i \in \iota} \lambda_i \mathbf{1}_{A_i}$ on finitely many pairwise disjoint,
  bounded, connected regions $A_i$ with connected interior, positive weights $\lambda_i > 0$,
  and support $\mathrm{supp}(f) = \bigcup_i \overline{A_i}$ having connected interior
  (`PiecewiseConstantRep`);
- Axioms (A1), (A2), and (A3) for clusters of $f \in \mathcal{F}$ (`SatisfiesAxiom1`,
  `SatisfiesAxiom2`, `SatisfiesAxiom3`, `IsAxiomCluster`, `IsAxiomClusterTree`);
- Existence and uniqueness of the finest axiom cluster tree $\mathcal{C}_f^*$
  (`finestAxiomClusterTree`, `isAxiomClusterTree_finestAxiomClusterTree`,
  `unique_finestAxiomClusterTree`) and its canonical dendrogram (`finestAxiomDendrogram`);
- Equivalence $\mathcal{C}_f^* = \mathcal{H}_f$ with Hartigan's cluster tree under the internally
  connected property and connected neighbor unions (`hartiganTree_eq_finestAxiomClusterTree`),
  together with concrete counterexamples illustrating both conditions (`openIntervalRep`,
  `twoDiamondRep`).

## Main declarations

- `Papers.arxiv_2407_03574.PiecewiseConstantRep`
- `Papers.arxiv_2407_03574.SatisfiesAxiom1`, `Papers.arxiv_2407_03574.SatisfiesAxiom2`,
  `Papers.arxiv_2407_03574.clusterNeighborhood`, `Papers.arxiv_2407_03574.SatisfiesAxiom3`
- `Papers.arxiv_2407_03574.IsAxiomCluster`, `Papers.arxiv_2407_03574.IsAxiomClusterTree`
- `Papers.arxiv_2407_03574.IsFinerClusterTree`,
  `Papers.arxiv_2407_03574.finestAxiomClusterTree`,
  `Papers.arxiv_2407_03574.isAxiomClusterTree_finestAxiomClusterTree`,
  `Papers.arxiv_2407_03574.unique_finestAxiomClusterTree`,
  `Papers.arxiv_2407_03574.finestAxiomDendrogram`
- `Papers.arxiv_2407_03574.HasInternallyConnectedRep`,
  `Papers.arxiv_2407_03574.HasConnectedNeighborUnions`,
  `Papers.arxiv_2407_03574.hartiganTree_eq_finestAxiomClusterTree`
- `Papers.arxiv_2407_03574.openIntervalRep`,
  `Papers.arxiv_2407_03574.openInterval_finestAxiomClusterTree_ne_hartiganTree`
- `Papers.arxiv_2407_03574.twoDiamondRep`,
  `Papers.arxiv_2407_03574.twoDiamond_mem_hartiganTree`,
  `Papers.arxiv_2407_03574.twoDiamond_not_mem_finestAxiomClusterTree`

## Source correspondence (`main.tex`, `arXiv:2407.03574v1`)

- Eq. (7): `PiecewiseConstantRep`
- Axioms (A1)–(A3): `SatisfiesAxiom1`, `SatisfiesAxiom2`,
  `clusterNeighborhood`, `SatisfiesAxiom3`, `IsAxiomCluster`, `IsAxiomClusterTree`
- Proposition 1, Definition 9:
  `isAxiomClusterTree_finestAxiomClusterTree`, `finestAxiomClusterTree_isFiner`,
  `unique_finestAxiomClusterTree`
- Theorem 1: `hartiganTree_eq_finestAxiomClusterTree`
- Figure 6: `twoDiamondRep`, `twoDiamond_mem_hartiganTree`,
  `twoDiamond_not_mem_finestAxiomClusterTree`
-/

public section

namespace Papers.arxiv_2407_03574

/-! ### Piecewise Constant Density Class $\mathcal{F}$ -/

section PiecewiseConstant

variable {α : Type*} [TopologicalSpace α] [Bornology α]

/-- A representation of $f : \alpha \to \mathbb{R}$ in the piecewise constant density class
$\mathcal{F}$ (Eq. (7)): $f = \sum_{i \in \iota} \lambda_i \mathbf{1}_{A_i}$ where
$\iota$ is finite, each $\lambda_i > 0$, each $A_i$ is connected and bounded with connected
interior, the $A_i$ are pairwise disjoint, and $\mathrm{supp}(f) = \bigcup_i \overline{A_i}$
has connected interior. -/
structure PiecewiseConstantRep {ι : Type*} [Fintype ι] (f : α → ℝ) where
  /-- The finite family of constant-density regions $A_i$. -/
  regions : ι → Set α
  /-- The positive density values $\lambda_i$ on each region $A_i$. -/
  values : ι → ℝ
  /-- Each region carries a strictly positive value $\lambda_i > 0$. -/
  values_pos : ∀ i, 0 < values i
  /-- Each region $A_i$ is connected. -/
  regions_connected : ∀ i, IsConnected (regions i)
  /-- Each region $A_i$ is bounded. -/
  regions_bounded : ∀ i, Bornology.IsBounded (regions i)
  /-- Each region $A_i$ has connected interior. -/
  regions_interior_connected : ∀ i, IsConnected (interior (regions i))
  /-- The regions $A_i$ are pairwise disjoint. -/
  regions_disjoint : Pairwise (Function.onFun Disjoint regions)
  /-- The topological support $\bigcup_i \overline{A_i}$ has connected interior. -/
  support_interior_connected : IsConnected (interior (⋃ i, closure (regions i)))
  /-- Pointwise representation $f(x) = \sum_i \lambda_i \mathbf{1}_{A_i}(x)$. -/
  eq_sum : ∀ x, f x = by classical exact ∑ i, if x ∈ regions i then values i else 0

namespace PiecewiseConstantRep

/-- A function in $\mathcal{F}$ is everywhere non-negative. -/
lemma nonneg {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f) (x : α) :
    0 ≤ f x := by
  rw [P.eq_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact (P.values_pos i).le
  · exact le_rfl

/-- On $A_i$, $f$ evaluates to $\lambda_i$. -/
lemma apply_of_mem {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f)
    {i : ι} {x : α} (hx : x ∈ P.regions i) : f x = P.values i := by
  rw [P.eq_sum, Finset.sum_eq_single i]
  · split_ifs
    rfl
  · intro j _ hji
    have hdisj : Disjoint (P.regions i) (P.regions j) := P.regions_disjoint hji.symm
    split_ifs with h
    · exact absurd h (Set.disjoint_left.mp hdisj hx)
    · rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Outside $\bigcup_i A_i$, $f$ evaluates to $0$. -/
lemma apply_of_not_mem {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f)
    {x : α} (hx : ∀ i, x ∉ P.regions i) : f x = 0 := by
  rw [P.eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · exact absurd h (hx i)
  · rfl

/-- The set-theoretic support $\{x \mid f(x) \ne 0\}$ equals $\bigcup_i A_i$. -/
lemma support_eq {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f) :
    Function.support f = ⋃ i, P.regions i := by
  ext x
  simp only [Function.mem_support, ne_eq, Set.mem_iUnion]
  constructor
  · intro hfx
    by_contra hnot
    push Not at hnot
    exact hfx (P.apply_of_not_mem hnot)
  · rintro ⟨i, hx⟩
    rw [P.apply_of_mem hx]
    exact ne_of_gt (P.values_pos i)

/-- The topological support $\mathrm{supp}(f)$ equals $\bigcup_i \overline{A_i}$. -/
lemma tsupport_eq {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f) :
    tsupport f = ⋃ i, closure (P.regions i) := by
  rw [tsupport, P.support_eq, closure_iUnion_of_finite]

/-- For $\lambda > 0$, the upper $\lambda$-level set is $\bigcup_{\lambda_i \ge \lambda} A_i$. -/
lemma upperLevelSet_eq {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f)
    {lam : ℝ} (hlam : 0 < lam) :
    upperLevelSet f lam = ⋃ i ∈ {i | lam ≤ P.values i}, P.regions i := by
  ext x
  simp only [mem_upperLevelSet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hle
    have hfx : f x ≠ 0 := ne_of_gt (hlam.trans_le hle)
    have hx : x ∈ ⋃ i, P.regions i := P.support_eq ▸ hfx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    refine ⟨i, ?_, hxi⟩
    rwa [P.apply_of_mem hxi] at hle
  · rintro ⟨i, hle, hxi⟩
    rwa [P.apply_of_mem hxi]

/-- If $A_j \subseteq \bigcup_{i \in I} A_i$, then $j \in I$. -/
lemma mem_of_regions_subset_iUnion {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) {I : Set ι} {j : ι}
    (hsub : P.regions j ⊆ ⋃ i ∈ I, P.regions i) : j ∈ I := by
  rcases (P.regions_connected j).nonempty with ⟨x, hxj⟩
  rcases Set.mem_iUnion₂.mp (hsub hxj) with ⟨i, hi, hxi⟩
  by_cases hij : i = j
  · rwa [← hij]
  · exact absurd hxi (Set.disjoint_left.mp (P.regions_disjoint (Ne.symm hij)) hxj)

/-- Equivalence $A_j \subseteq \bigcup_{i \in I} A_i \iff j \in I$. -/
lemma regions_subset_iUnion_iff {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) {I : Set ι} {j : ι} :
    P.regions j ⊆ ⋃ i ∈ I, P.regions i ↔ j ∈ I :=
  ⟨P.mem_of_regions_subset_iUnion, fun hj => Set.subset_biUnion_of_mem hj⟩

/-- The image of $\bigcup_{i \in I} A_i$ under $f$ equals $\{\lambda_i \mid i \in I\}$. -/
lemma image_iUnion_eq {f : α → ℝ} {ι : Type*} [Fintype ι] (P : PiecewiseConstantRep (ι := ι) f)
    (I : Set ι) :
    f '' (⋃ i ∈ I, P.regions i) = P.values '' I := by
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, ⟨i, hi, hxi⟩, rfl⟩
    exact ⟨i, hi, by rw [P.apply_of_mem hxi]⟩
  · rintro ⟨i, hi, rfl⟩
    rcases (P.regions_connected i).nonempty with ⟨x, hxi⟩
    exact ⟨x, ⟨i, hi, hxi⟩, by rw [P.apply_of_mem hxi]⟩

/-- On a union of regions $C = \bigcup_{i \in I} A_i$, the Hartigan height $h_f(C)$ equals
$\inf_{i \in I} \lambda_i$. -/
lemma hartiganHeight_eq_sInf_values {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) (I : Set ι) :
    hartiganHeight f (⋃ i ∈ I, P.regions i) = sInf (P.values '' I) := by
  rw [hartiganHeight_def, P.image_iUnion_eq]

end PiecewiseConstantRep

end PiecewiseConstant

/-! ### Axioms (A1), (A2), and (A3) -/

section Axioms

variable {α : Type*} [TopologicalSpace α] [Bornology α] {f : α → ℝ}
variable {ι : Type*} [Fintype ι]

/-- Axiom (A1) (Axiom (A1)): any two regions $A_i, A_j \subseteq C$ are joined by a finite
chain of neighboring regions inside $C$. -/
def SatisfiesAxiom1 (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  ∀ i j, P.regions i ⊆ C → P.regions j ⊆ C →
    Relation.ReflTransGen
      (fun a b => P.regions a ⊆ C ∧ P.regions b ⊆ C ∧ AreNeighbors (P.regions a) (P.regions b))
      i j

lemma satisfiesAxiom1_def (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    SatisfiesAxiom1 P C =
      (∀ i j, P.regions i ⊆ C → P.regions j ⊆ C →
        Relation.ReflTransGen
          (fun a b => P.regions a ⊆ C ∧ P.regions b ⊆ C ∧ AreNeighbors (P.regions a) (P.regions b))
          i j) := by rfl

/-- Axiom (A2) (Axiom (A2)): $C$ is a nonempty union of constant-density regions
$C = \bigcup_{i \in I} A_i$. -/
def SatisfiesAxiom2 (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  ∃ I : Set ι, I.Nonempty ∧ C = ⋃ i ∈ I, P.regions i

lemma satisfiesAxiom2_def (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    SatisfiesAxiom2 P C = (∃ I : Set ι, I.Nonempty ∧ C = ⋃ i ∈ I, P.regions i) := by rfl

/-- The region neighborhood $\mathcal{N}(C) = \bigcup_{A_i \subseteq C} \mathcal{N}(A_i)$ of a
cluster $C$ relative to the representation $P$. -/
def clusterNeighborhood (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Set α :=
  ⋃ i ∈ {i | P.regions i ⊆ C}, regionNeighborhood (Set.range P.regions) (P.regions i)

lemma clusterNeighborhood_def (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    clusterNeighborhood P C =
      ⋃ i ∈ {i | P.regions i ⊆ C}, regionNeighborhood (Set.range P.regions) (P.regions i) := by rfl

@[simp, grind =]
lemma mem_clusterNeighborhood {P : PiecewiseConstantRep (ι := ι) f} {C : Set α} {y : α} :
    y ∈ clusterNeighborhood P C ↔
      ∃ i j, P.regions i ⊆ C ∧ AreNeighbors (P.regions i) (P.regions j) ∧ y ∈ P.regions j := by
  simp only [clusterNeighborhood_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    mem_regionNeighborhood, Set.mem_range]
  constructor
  · rintro ⟨i, hi, B, ⟨j, rfl⟩, hnb, hy⟩
    exact ⟨i, j, hi, hnb, hy⟩
  · rintro ⟨i, j, hi, hnb, hy⟩
    exact ⟨i, hi, P.regions j, ⟨j, rfl⟩, hnb, hy⟩

/-- Axiom (A3) (Axiom (A3)): $C$ is surrounded by lower-density regions, i.e.,
$f(y) < h_f(C)$ for every $y \in \mathcal{N}(C) \setminus C$. -/
def SatisfiesAxiom3 (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  ∀ y ∈ clusterNeighborhood P C \ C, f y < hartiganHeight f C

lemma satisfiesAxiom3_def (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    SatisfiesAxiom3 P C = (∀ y ∈ clusterNeighborhood P C \ C, f y < hartiganHeight f C) := by rfl

/-- A set $C \subseteq \alpha$ is an axiom cluster for $P \in \mathcal{F}$ if it is connected and
satisfies Axioms (A1), (A2), and (A3). -/
def IsAxiomCluster (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  IsConnected C ∧ SatisfiesAxiom1 P C ∧ SatisfiesAxiom2 P C ∧ SatisfiesAxiom3 P C

lemma isAxiomCluster_def (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    IsAxiomCluster P C =
      (IsConnected C ∧ SatisfiesAxiom1 P C ∧ SatisfiesAxiom2 P C ∧ SatisfiesAxiom3 P C) := by rfl

/-- A collection $\mathcal{C}$ is an axiom cluster tree for $P \in \mathcal{F}$ if it is a
cluster tree of $\mathrm{supp}(f)$ whose elements all satisfy Axioms (A1)–(A3). -/
def IsAxiomClusterTree (P : PiecewiseConstantRep (ι := ι) f) (𝒞 : Set (Set α)) : Prop :=
  IsClusterTreeOf f 𝒞 ∧ ∀ C ∈ 𝒞, IsAxiomCluster P C

lemma isAxiomClusterTree_def (P : PiecewiseConstantRep (ι := ι) f) (𝒞 : Set (Set α)) :
    IsAxiomClusterTree P 𝒞 = (IsClusterTreeOf f 𝒞 ∧ ∀ C ∈ 𝒞, IsAxiomCluster P C) := by rfl

end Axioms

/-! ### Finest Hierarchical Clustering (Proposition 1) -/

section FinestClusterTree

/-- A cluster tree $\mathcal{C}$ is finer than $\mathcal{C}'$ if every cluster of $\mathcal{C}'$
belongs to $\mathcal{C}$. -/
def IsFinerClusterTree {α : Type*} (𝒞 𝒞' : Set (Set α)) : Prop :=
  𝒞' ⊆ 𝒞

lemma isFinerClusterTree_def {α : Type*} (𝒞 𝒞' : Set (Set α)) :
    IsFinerClusterTree 𝒞 𝒞' = (𝒞' ⊆ 𝒞) := by rfl

variable {α : Type*} [TopologicalSpace α] [Bornology α] {f : α → ℝ}
variable {ι : Type*} [Fintype ι]

/-- The collection $\mathcal{C}_f^*$ (Definition 9) of all subsets satisfying
Axioms (A1)–(A3). -/
def finestAxiomClusterTree (P : PiecewiseConstantRep (ι := ι) f) : Set (Set α) :=
  {C | IsAxiomCluster P C}

lemma finestAxiomClusterTree_def (P : PiecewiseConstantRep (ι := ι) f) :
    finestAxiomClusterTree P = {C | IsAxiomCluster P C} := by rfl

@[simp, grind =]
lemma mem_finestAxiomClusterTree {P : PiecewiseConstantRep (ι := ι) f} {C : Set α} :
    C ∈ finestAxiomClusterTree P ↔ IsAxiomCluster P C := Iff.rfl

private lemma not_mem_biUnion_of_mem_of_not_mem
    {P : PiecewiseConstantRep (ι := ι) f} {I : Set ι} {j : ι} {z : α}
    (hj : j ∉ I) (hz : z ∈ P.regions j) : z ∉ ⋃ k ∈ I, P.regions k := by
  intro hzI
  rcases Set.mem_iUnion₂.mp hzI with ⟨k, hk, hzk⟩
  by_cases hkj : k = j
  · exact hj (hkj ▸ hk)
  · exact Set.disjoint_left.mp (P.regions_disjoint hkj) hzk hz

private lemma exists_boundary_neighbor_of_reflTransGen
    {P : PiecewiseConstantRep (ι := ι) f} {C₁ C₂ : Set α} {i j : ι}
    (hchain : Relation.ReflTransGen
      (fun a b => P.regions a ⊆ C₁ ∧ P.regions b ⊆ C₁ ∧ AreNeighbors (P.regions a) (P.regions b))
      i j)
    (hi : P.regions i ⊆ C₂) (hj : ¬P.regions j ⊆ C₂) :
    ∃ u v, P.regions u ⊆ C₂ ∧ ¬P.regions v ⊆ C₂ ∧ P.regions v ⊆ C₁ ∧
      AreNeighbors (P.regions u) (P.regions v) := by
  induction hchain with
  | refl => exact absurd hi hj
  | @tail b c _ hbc ih =>
    by_cases hb : P.regions b ⊆ C₂
    · exact ⟨b, c, hb, hj, hbc.2.1, hbc.2.2⟩
    · exact ih hb

private lemma hartiganHeight_lt_of_not_disjoint_not_subset
    {P : PiecewiseConstantRep (ι := ι) f} {C₁ C₂ : Set α}
    (h₁ : IsAxiomCluster P C₁) (h₂ : IsAxiomCluster P C₂)
    (hnd : ¬Disjoint C₁ C₂) (hnsub : ¬C₁ ⊆ C₂) :
    hartiganHeight f C₁ < hartiganHeight f C₂ := by
  rcases h₁ with ⟨_, ha1₁, ⟨I₁, _, hC₁eq⟩, _⟩
  rcases h₂ with ⟨_, _, ⟨I₂, _, hC₂eq⟩, ha3₂⟩
  rw [Set.not_disjoint_iff] at hnd
  rcases hnd with ⟨x, hx₁, hx₂⟩
  rw [hC₁eq] at hx₁; rw [hC₂eq] at hx₂
  rcases Set.mem_iUnion₂.mp hx₁ with ⟨i₁, hi₁, hxi₁⟩
  rcases Set.mem_iUnion₂.mp hx₂ with ⟨i₂, hi₂, hxi₂⟩
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (P.regions_disjoint hne) hxi₁ hxi₂
  subst hi_eq
  rw [Set.not_subset] at hnsub
  rcases hnsub with ⟨y, hy₁, hy₂⟩
  rw [hC₁eq] at hy₁
  rcases Set.mem_iUnion₂.mp hy₁ with ⟨j, hj₁, hyj⟩
  have hi₁_sub : P.regions i₁ ⊆ C₁ := hC₁eq ▸ Set.subset_biUnion_of_mem hi₁
  have hi₁_sub₂ : P.regions i₁ ⊆ C₂ := hC₂eq ▸ Set.subset_biUnion_of_mem hi₂
  have hj₁_sub : P.regions j ⊆ C₁ := hC₁eq ▸ Set.subset_biUnion_of_mem hj₁
  have hj_nsub₂ : ¬P.regions j ⊆ C₂ := fun hsub => hy₂ (hsub hyj)
  rcases exists_boundary_neighbor_of_reflTransGen (ha1₁ i₁ j hi₁_sub hj₁_sub) hi₁_sub₂ hj_nsub₂
    with ⟨u, v, hu₂, hv₂, hv₁, huv⟩
  rcases (P.regions_connected v).nonempty with ⟨z, hzv⟩
  have hz_nb : z ∈ clusterNeighborhood P C₂ :=
    mem_clusterNeighborhood.mpr ⟨u, v, hu₂, huv, hzv⟩
  have hv_not_I₂ : v ∉ I₂ := fun hvI₂ => hv₂ (hC₂eq ▸ Set.subset_biUnion_of_mem hvI₂)
  have hz_not_C₂ : z ∉ C₂ := hC₂eq ▸ not_mem_biUnion_of_mem_of_not_mem hv_not_I₂ hzv
  have hlt : f z < hartiganHeight f C₂ := ha3₂ z ⟨hz_nb, hz_not_C₂⟩
  have hle : hartiganHeight f C₁ ≤ f z := by
    rw [hartiganHeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact P.nonneg w⟩ (Set.mem_image_of_mem f (hv₁ hzv))
  exact hle.trans_lt hlt

/-- Proposition 1 (existence): $\mathcal{C}_f^*$ is an axiom cluster
tree of $f$. -/
theorem isAxiomClusterTree_finestAxiomClusterTree (P : PiecewiseConstantRep (ι := ι) f) :
    IsAxiomClusterTree P (finestAxiomClusterTree P) := by
  rw [isAxiomClusterTree_def, isClusterTreeOf_iff, isClusterTree_iff]
  refine ⟨⟨?_, ?_⟩, fun _ hC => hC⟩
  · intro C hC
    rcases hC with ⟨hconn, _, ⟨I, _, rfl⟩, _⟩
    refine ⟨?_, hconn⟩
    rw [P.tsupport_eq]
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, subset_closure hxi⟩
  · intro C₁ h₁ C₂ h₂
    by_cases hdisj : Disjoint C₁ C₂
    · exact Or.inl hdisj
    · right
      by_cases h₁₂ : C₁ ⊆ C₂
      · exact Or.inl h₁₂
      · right
        by_cases h₂₁ : C₂ ⊆ C₁
        · exact h₂₁
        · exfalso
          have hlt₁ := hartiganHeight_lt_of_not_disjoint_not_subset h₁ h₂ hdisj h₁₂
          have hlt₂ :=
            hartiganHeight_lt_of_not_disjoint_not_subset h₂ h₁ (fun h => hdisj h.symm) h₂₁
          linarith

/-- $\mathcal{C}_f^*$ is finer than every axiom cluster tree of $P$. -/
lemma finestAxiomClusterTree_isFiner (P : PiecewiseConstantRep (ι := ι) f)
    {𝒞 : Set (Set α)} (h𝒞 : IsAxiomClusterTree P 𝒞) :
    IsFinerClusterTree (finestAxiomClusterTree P) 𝒞 :=
  fun _ hC => h𝒞.2 _ hC

/-- Proposition 1 (uniqueness): $\mathcal{C}_f^*$ is the unique finest
axiom cluster tree of $f \in \mathcal{F}$. -/
theorem unique_finestAxiomClusterTree (P : PiecewiseConstantRep (ι := ι) f)
    {𝒞 : Set (Set α)} (h𝒞 : IsAxiomClusterTree P 𝒞)
    (hfiner : ∀ 𝒞', IsAxiomClusterTree P 𝒞' → IsFinerClusterTree 𝒞 𝒞') :
    𝒞 = finestAxiomClusterTree P :=
  Set.Subset.antisymm
    (finestAxiomClusterTree_isFiner P h𝒞)
    (hfiner (finestAxiomClusterTree P) (isAxiomClusterTree_finestAxiomClusterTree P))

/-- The canonical dendrogram $(\mathcal{C}_f^*, h_f)$ induced by the finest axiom cluster tree. -/
noncomputable def finestAxiomDendrogram (P : PiecewiseConstantRep (ι := ι) f) :
    Dendrogram (tsupport f) where
  clusters := finestAxiomClusterTree P
  height := hartiganHeight f
  isClusterTree := isClusterTreeOf_iff.mp (isAxiomClusterTree_finestAxiomClusterTree P).1
  antitoneOn := fun _ h₁ _ _ hsub => hartiganHeight_anti P.nonneg h₁.1.nonempty hsub

@[simp]
lemma finestAxiomDendrogram_clusters (P : PiecewiseConstantRep (ι := ι) f) :
    (finestAxiomDendrogram P).clusters = finestAxiomClusterTree P := by rfl

@[simp]
lemma finestAxiomDendrogram_height (P : PiecewiseConstantRep (ι := ι) f) :
    (finestAxiomDendrogram P).height = hartiganHeight f := by rfl

/-! ### Equivalence with Hartigan's Cluster Tree (Theorem 1) -/

/-- A piecewise constant representation $P$ has the internally connected property
(Definition 7) if its family of regions does. -/
def HasInternallyConnectedRep (P : PiecewiseConstantRep (ι := ι) f) : Prop :=
  HasInternallyConnectedProperty (Set.range P.regions)

lemma hasInternallyConnectedRep_def (P : PiecewiseConstantRep (ι := ι) f) :
    HasInternallyConnectedRep P = HasInternallyConnectedProperty (Set.range P.regions) := by rfl

lemma hasInternallyConnectedRep_iff (P : PiecewiseConstantRep (ι := ι) f) :
    HasInternallyConnectedRep P ↔ HasInternallyConnectedProperty (Set.range P.regions) := Iff.rfl

/-- Neighboring regions of $P$ have connected union $A_i \cup A_j$. -/
def HasConnectedNeighborUnions (P : PiecewiseConstantRep (ι := ι) f) : Prop :=
  ∀ i j, AreNeighbors (P.regions i) (P.regions j) → IsConnected (P.regions i ∪ P.regions j)

lemma hasConnectedNeighborUnions_def (P : PiecewiseConstantRep (ι := ι) f) :
    HasConnectedNeighborUnions P =
      (∀ i j, AreNeighbors (P.regions i) (P.regions j) →
        IsConnected (P.regions i ∪ P.regions j)) := by
  rfl

lemma hasConnectedNeighborUnions_iff (P : PiecewiseConstantRep (ι := ι) f) :
    HasConnectedNeighborUnions P ↔
      ∀ i j, AreNeighbors (P.regions i) (P.regions j) → IsConnected (P.regions i ∪ P.regions j) :=
  Iff.rfl

private lemma connectedComponentIn_upperLevelSet_eq_biUnion
    {P : PiecewiseConstantRep (ι := ι) f} {lam : ℝ} (hlam : 0 < lam) {x : α} :
    connectedComponentIn (upperLevelSet f lam) x =
      ⋃ i ∈ {i | P.regions i ⊆ connectedComponentIn (upperLevelSet f lam) x}, P.regions i := by
  apply Set.Subset.antisymm
  · intro y hy
    have hyU : y ∈ upperLevelSet f lam := connectedComponentIn_subset (upperLevelSet f lam) x hy
    rw [P.upperLevelSet_eq hlam] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨i, hi_lam, hyi⟩
    refine Set.mem_biUnion ?_ hyi
    have hreg_sub_U : P.regions i ⊆ upperLevelSet f lam := fun w hw => by
      rw [mem_upperLevelSet, P.apply_of_mem hw]; exact hi_lam
    rw [Set.mem_ofPred_eq, connectedComponentIn_eq hy]
    exact (P.regions_connected i).isPreconnected.subset_connectedComponentIn hyi hreg_sub_U
  · exact Set.iUnion₂_subset fun _ hi => hi

private lemma exists_neighbor_between_parts
    {P : PiecewiseConstantRep (ι := ι) f} (hint : HasInternallyConnectedRep P)
    {I J : Set ι} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hconn : IsConnected ((⋃ i ∈ I, P.regions i) ∪ (⋃ j ∈ J, P.regions j))) :
    ∃ i ∈ I, ∃ j ∈ J, AreNeighbors (P.regions i) (P.regions j) := by
  set U := ⋃ i ∈ I, P.regions i
  set V := ⋃ j ∈ J, P.regions j
  have hU_ne : U.Nonempty := by
    rcases hI with ⟨i, hi⟩
    rcases (P.regions_connected i).nonempty with ⟨x, hxi⟩
    exact ⟨x, Set.mem_biUnion hi hxi⟩
  have hV_ne : V.Nonempty := by
    rcases hJ with ⟨j, hj⟩
    rcases (P.regions_connected j).nonempty with ⟨x, hxj⟩
    exact ⟨x, Set.mem_biUnion hj hxj⟩
  have hnot_disj : ¬Disjoint (closure U) (closure V) := by
    intro hdisj
    have hsub : U ∪ V ⊆ (closure V)ᶜ ∪ (closure U)ᶜ := fun z hz => hz.elim
      (fun hzU => Or.inl (Set.disjoint_left.mp hdisj (subset_closure hzU)))
      (fun hzV => Or.inr (Set.disjoint_right.mp hdisj (subset_closure hzV)))
    have hne₁ : ((U ∪ V) ∩ (closure V)ᶜ).Nonempty := by
      rcases hU_ne with ⟨z, hzU⟩
      exact ⟨z, Or.inl hzU, Set.disjoint_left.mp hdisj (subset_closure hzU)⟩
    have hne₂ : ((U ∪ V) ∩ (closure U)ᶜ).Nonempty := by
      rcases hV_ne with ⟨z, hzV⟩
      exact ⟨z, Or.inr hzV, Set.disjoint_right.mp hdisj (subset_closure hzV)⟩
    rcases hconn.isPreconnected (closure V)ᶜ (closure U)ᶜ
        isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hsub hne₁ hne₂ with
      ⟨z, hzUV, hzV', hzU'⟩
    exact hzUV.elim (fun hzU => hzU' (subset_closure hzU)) (fun hzV => hzV' (subset_closure hzV))
  rw [Set.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzU, hzV⟩
  have hclU : closure U = ⋃ i ∈ I, closure (P.regions i) := by
    simp only [U, Set.biUnion_eq_iUnion]; exact closure_iUnion_of_finite _
  have hclV : closure V = ⋃ j ∈ J, closure (P.regions j) := by
    simp only [V, Set.biUnion_eq_iUnion]; exact closure_iUnion_of_finite _
  rw [hclU] at hzU; rw [hclV] at hzV
  rcases Set.mem_iUnion₂.mp hzU with ⟨i, hi, hzi⟩
  rcases Set.mem_iUnion₂.mp hzV with ⟨j, hj, hzj⟩
  refine ⟨i, hi, j, hj,
    hasInternallyConnectedProperty_iff.mp ((hasInternallyConnectedRep_iff P).mp hint)
      (P.regions i) ⟨i, rfl⟩ (P.regions j) ⟨j, rfl⟩ ?_⟩
  exact (P.regions_connected i).closure.union ⟨z, hzi, hzj⟩ (P.regions_connected j).closure

/-- First inclusion of Theorem 1: under the internally
connected property, every axiom cluster belongs to Hartigan's cluster tree. -/
theorem finestAxiomClusterTree_subset_hartiganTree
    (P : PiecewiseConstantRep (ι := ι) f) (hint : HasInternallyConnectedRep P) :
    finestAxiomClusterTree P ⊆ hartiganTree f := by
  classical
  intro C hC
  rcases hC with ⟨hconn, _, ⟨I, hI, hCeq⟩, ha3⟩
  set lam := hartiganHeight f C
  have hsI : I.toFinset.Nonempty := Set.toFinset_nonempty.mpr hI
  have hmin_pos : 0 < I.toFinset.inf' hsI P.values :=
    (Finset.lt_inf'_iff hsI).mpr fun i _ => P.values_pos i
  have hmin_le : I.toFinset.inf' hsI P.values ≤ lam := by
    change I.toFinset.inf' hsI P.values ≤ hartiganHeight f C
    rw [hartiganHeight_def, hCeq, P.image_iUnion_eq]
    refine le_csInf (hI.image P.values) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.inf'_le P.values (Set.mem_toFinset.mpr hi)
  have hlam_pos : 0 < lam := hmin_pos.trans_le hmin_le
  have hC_sub_U : C ⊆ upperLevelSet f lam := fun z hz => by
    rw [mem_upperLevelSet]
    change hartiganHeight f C ≤ f z
    rw [hartiganHeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact P.nonneg w⟩ (Set.mem_image_of_mem f hz)
  rcases hconn.nonempty with ⟨x, hxC⟩
  set M := connectedComponentIn (upperLevelSet f lam) x
  have hCM : C ⊆ M := hconn.isPreconnected.subset_connectedComponentIn hxC hC_sub_U
  suffices hMC : M ⊆ C by
    rw [Set.Subset.antisymm hCM hMC]
    exact connectedComponentIn_mem_hartiganTree hlam_pos (hC_sub_U hxC)
  set J := {j | P.regions j ⊆ M}
  have hM_eq_J : M = ⋃ j ∈ J, P.regions j :=
    connectedComponentIn_upperLevelSet_eq_biUnion hlam_pos
  have hIJ : I ⊆ J := fun i hi => (hCeq ▸ Set.subset_biUnion_of_mem hi).trans hCM
  by_contra hnot_sub
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨y, hyM, hyC⟩
  rw [hM_eq_J] at hyM
  rcases Set.mem_iUnion₂.mp hyM with ⟨j₀, hj₀J, hyj₀⟩
  have hj₀_not_I : j₀ ∉ I := fun hj₀I => hyC (hCeq ▸ Set.mem_biUnion hj₀I hyj₀)
  have hJI_ne : (J \ I).Nonempty := ⟨j₀, hj₀J, hj₀_not_I⟩
  have hM_split : M = (⋃ i ∈ I, P.regions i) ∪ (⋃ j ∈ J \ I, P.regions j) := by
    rw [hM_eq_J]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
    exact ⟨fun ⟨j, hjJ, hzj⟩ => by_cases (fun hjI : j ∈ I => Or.inl ⟨j, hjI, hzj⟩)
      (fun hjI => Or.inr ⟨j, ⟨hjJ, hjI⟩, hzj⟩),
      fun h => h.elim (fun ⟨i, hiI, hzi⟩ => ⟨i, hIJ hiI, hzi⟩)
        (fun ⟨j, ⟨hjJ, _⟩, hzj⟩ => ⟨j, hjJ, hzj⟩)⟩
  have hM_conn : IsConnected M := isConnected_connectedComponentIn_iff.mpr (hC_sub_U hxC)
  rcases exists_neighbor_between_parts hint hI hJI_ne (hM_split ▸ hM_conn) with
    ⟨i, hiI, j, ⟨hjJ, hj_not_I⟩, hij⟩
  rcases (P.regions_connected j).nonempty with ⟨z, hzj⟩
  have hz_nb : z ∈ clusterNeighborhood P C :=
    mem_clusterNeighborhood.mpr ⟨i, j, hCeq ▸ Set.subset_biUnion_of_mem hiI, hij, hzj⟩
  have hz_not_C : z ∉ C := hCeq ▸ not_mem_biUnion_of_mem_of_not_mem hj_not_I hzj
  have hlt : f z < lam := ha3 z ⟨hz_nb, hz_not_C⟩
  have hge : lam ≤ f z :=
    mem_upperLevelSet.mp (connectedComponentIn_subset (upperLevelSet f lam) x (hjJ hzj))
  linarith

/-- Second inclusion of Theorem 1: under the internally
connected property and connected neighbor unions, every Hartigan cluster satisfies Axioms (A1)–(A3).
-/
theorem hartiganTree_subset_finestAxiomClusterTree
    (P : PiecewiseConstantRep (ι := ι) f) (hint : HasInternallyConnectedRep P)
    (hunion : HasConnectedNeighborUnions P) :
    hartiganTree f ⊆ finestAxiomClusterTree P := by
  intro C hC
  rw [mem_hartiganTree] at hC
  rcases hC with ⟨lam, hlam, x, hx, rfl⟩
  set C := connectedComponentIn (upperLevelSet f lam) x
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  set I := {i | P.regions i ⊆ C}
  have hC_eq_I : C = ⋃ i ∈ I, P.regions i := connectedComponentIn_upperLevelSet_eq_biUnion hlam
  have hI : I.Nonempty := by
    rcases hconn.nonempty with ⟨y, hy⟩
    rw [hC_eq_I] at hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  refine ⟨hconn, ?_, ⟨I, hI, hC_eq_I⟩, ?_⟩
  · intro i j hi hj
    let R : ι → ι → Prop := fun a b =>
      P.regions a ⊆ C ∧ P.regions b ⊆ C ∧ AreNeighbors (P.regions a) (P.regions b)
    set I₀ := {k ∈ I | Relation.ReflTransGen R i k}
    by_contra hnot_reach
    set I₁ := I \ I₀
    have hI₀ : I₀.Nonempty := ⟨i, hi, Relation.ReflTransGen.refl⟩
    have hI₁ : I₁.Nonempty := ⟨j, hj, fun hj₀ => hnot_reach hj₀.2⟩
    have hC_split : C = (⋃ a ∈ I₀, P.regions a) ∪ (⋃ b ∈ I₁, P.regions b) := by
      rw [hC_eq_I]
      ext z
      simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      exact ⟨fun ⟨k, hkI, hzk⟩ => by_cases (fun hk₀ : k ∈ I₀ => Or.inl ⟨k, hk₀, hzk⟩)
        (fun hk₀ => Or.inr ⟨k, ⟨hkI, hk₀⟩, hzk⟩),
        fun h => h.elim (fun ⟨a, ha₀, hza⟩ => ⟨a, ha₀.1, hza⟩)
          (fun ⟨b, ⟨hbI, _⟩, hzb⟩ => ⟨b, hbI, hzb⟩)⟩
    rcases exists_neighbor_between_parts hint hI₀ hI₁ (hC_split ▸ hconn) with
      ⟨a, ha₀, b, ⟨hbI, hb_not_I₀⟩, hab⟩
    exact hb_not_I₀ ⟨hbI, ha₀.2.tail ⟨ha₀.1, hbI, hab⟩⟩
  · intro y ⟨hy_nb, hy_not_C⟩
    rcases mem_clusterNeighborhood.mp hy_nb with ⟨i, j, hi, hij, hyj⟩
    have hlam_le : lam ≤ hartiganHeight f C :=
      le_hartiganHeight_of_subset_upperLevelSet hconn.nonempty
        (connectedComponentIn_subset (upperLevelSet f lam) x)
    suffices hfy_lt : f y < lam from hfy_lt.trans_le hlam_le
    by_contra hnot_lt
    push Not at hnot_lt
    rw [P.apply_of_mem hyj] at hnot_lt
    have hj_sub_U : P.regions j ⊆ upperLevelSet f lam := fun w hw => by
      rw [mem_upperLevelSet, P.apply_of_mem hw]; exact hnot_lt
    rcases (P.regions_connected i).nonempty with ⟨w, hwi⟩
    have hCw_eq : C = connectedComponentIn (upperLevelSet f lam) w :=
      connectedComponentIn_eq (hi hwi)
    have hC_union_conn : IsConnected (C ∪ (P.regions i ∪ P.regions j)) :=
      hconn.union ⟨w, hi hwi, Or.inl hwi⟩ (hunion i j hij)
    have hC_union_sub : C ∪ (P.regions i ∪ P.regions j) ⊆ upperLevelSet f lam :=
      Set.union_subset (connectedComponentIn_subset (upperLevelSet f lam) x)
        (Set.union_subset (hi.trans (connectedComponentIn_subset (upperLevelSet f lam) x))
          hj_sub_U)
    have hsub_C :
        C ∪ (P.regions i ∪ P.regions j) ⊆ connectedComponentIn (upperLevelSet f lam) w :=
      hC_union_conn.isPreconnected.subset_connectedComponentIn (Or.inl (hi hwi)) hC_union_sub
    exact hy_not_C (hCw_eq ▸ hsub_C (Or.inr (Or.inr hyj)))

/-- Theorem 1: for a piecewise constant density
$P \in \mathcal{F}$ satisfying the internally connected property and connected neighbor unions,
the finest axiom cluster tree coincides with Hartigan's cluster tree
$\mathcal{C}_f^* = \mathcal{H}_f$. -/
theorem hartiganTree_eq_finestAxiomClusterTree
    (P : PiecewiseConstantRep (ι := ι) f) (hint : HasInternallyConnectedRep P)
    (hunion : HasConnectedNeighborUnions P) :
    finestAxiomClusterTree P = hartiganTree f :=
  Set.Subset.antisymm
    (finestAxiomClusterTree_subset_hartiganTree P hint)
    (hartiganTree_subset_finestAxiomClusterTree P hint hunion)

end FinestClusterTree

/-! ### Concrete Counterexamples -/

section Counterexamples

/-! #### Counterexample 1: Adjacent Open Intervals $(-1, 0)$ and $(0, 1)$ on $\mathbb{R}$ -/

/-- The two disjoint open intervals $A_0 = (-1, 0)$ and $A_1 = (0, 1)$ on $\mathbb{R}$. -/
def openIntervalRegions : Fin 2 → Set ℝ :=
  fun i => if i = 0 then Set.Ioo (-1) 0 else Set.Ioo 0 1

/-- The piecewise constant density $f = \mathbf{1}_{(-1, 0)} + \mathbf{1}_{(0, 1)}$ on
$\mathbb{R}$. -/
noncomputable def openIntervalFn (x : ℝ) : ℝ := by
  classical exact ∑ i : Fin 2, if x ∈ openIntervalRegions i then (1 : ℝ) else 0

/-- Representation of `openIntervalFn` in $\mathcal{F}$. -/
noncomputable def openIntervalRep : PiecewiseConstantRep (ι := Fin 2) openIntervalFn where
  regions := openIntervalRegions
  values := fun _ => 1
  values_pos := fun _ => zero_lt_one
  regions_connected := fun i => by fin_cases i <;> exact isConnected_Ioo (by norm_num)
  regions_bounded := fun i => by fin_cases i <;> exact Metric.isBounded_Ioo _ _
  regions_interior_connected := fun i => by
    fin_cases i <;> dsimp [openIntervalRegions] <;> rw [isOpen_Ioo.interior_eq] <;>
      exact isConnected_Ioo (by norm_num)
  regions_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    · exact Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2]
  support_interior_connected := by
    have hu : (⋃ i : Fin 2, closure (openIntervalRegions i)) = Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_iUnion, Fin.exists_fin_two, openIntervalRegions, Fin.isValue, ↓reduceIte,
        one_ne_zero, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0),
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), Set.mem_Icc]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩)
        (fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩),
        fun ⟨h1, h2⟩ => (le_or_gt x 0).elim (fun hx => Or.inl ⟨h1, hx⟩)
          (fun hx => Or.inr ⟨hx.le, h2⟩)⟩
    rw [hu, interior_Icc]
    exact isConnected_Ioo (by norm_num)
  eq_sum := fun _ => rfl

/-- In `openIntervalRep`, every pair of regions is neighboring (`AreNeighbors`). -/
lemma openInterval_areNeighbors (i j : Fin 2) :
    AreNeighbors (openIntervalRegions i) (openIntervalRegions j) := by
  have hcc : Set.Icc (-1 : ℝ) 0 ∪ Set.Icc 0 1 = Set.Icc (-1) 1 :=
    Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  rw [areNeighbors_def]
  fin_cases i <;> fin_cases j <;>
    simp only [openIntervalRegions, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, one_ne_zero, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0),
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  · rw [Set.union_self, interior_Icc]; exact isConnected_Ioo (by norm_num)
  · rw [hcc, interior_Icc]; exact isConnected_Ioo (by norm_num)
  · rw [Set.union_comm, hcc, interior_Icc]; exact isConnected_Ioo (by norm_num)
  · rw [Set.union_self, interior_Icc]; exact isConnected_Ioo (by norm_num)

/-- `openIntervalRep` has the internally connected property, while failing
`HasConnectedNeighborUnions`. -/
theorem openInterval_hasInternallyConnectedRep :
    HasInternallyConnectedRep openIntervalRep := by
  rw [hasInternallyConnectedRep_def, hasInternallyConnectedProperty_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact openInterval_areNeighbors i j

/-- Because $(-1, 0) \cup (0, 1)$ is disconnected while $(-1, 0)$ and $(0, 1)$ are equal-height
neighbors, `finestAxiomClusterTree openIntervalRep` is empty. -/
theorem finestAxiomClusterTree_openIntervalRep :
    finestAxiomClusterTree openIntervalRep = ∅ := by
  ext C
  simp only [mem_finestAxiomClusterTree, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hconn, _, ⟨I, hI, rfl⟩, ha3⟩
  have hval0 : openIntervalFn (-1 / 2) = 1 :=
    openIntervalRep.apply_of_mem (i := 0) (by norm_num [openIntervalRep, openIntervalRegions])
  have hval1 : openIntervalFn (1 / 2) = 1 :=
    openIntervalRep.apply_of_mem (i := 1) (by norm_num [openIntervalRep, openIntervalRegions])
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · have hsub : (⋃ i ∈ I, openIntervalRep.regions i) ⊆ Set.Iio 0 ∪ Set.Ioi 0 := fun x hx => by
      rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
      fin_cases i
      · exact Or.inl hxi.2
      · exact Or.inr hxi.1
    rcases hconn.isPreconnected (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
        ⟨-1 / 2, Set.mem_biUnion h0 (by norm_num [openIntervalRep, openIntervalRegions]),
          by norm_num⟩
        ⟨1 / 2, Set.mem_biUnion h1 (by norm_num [openIntervalRep, openIntervalRegions]),
          by norm_num⟩
      with ⟨x, _, hx1, hx2⟩
    linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
  · have hlt := ha3 (1 / 2)
      ⟨mem_clusterNeighborhood.mpr ⟨0, 1, Set.subset_biUnion_of_mem h0,
        openInterval_areNeighbors 0 1, by norm_num [openIntervalRep, openIntervalRegions]⟩,
       not_mem_biUnion_of_mem_of_not_mem (P := openIntervalRep) h1
        (by norm_num [openIntervalRep, openIntervalRegions])⟩
    have hle : hartiganHeight openIntervalFn (⋃ i ∈ I, openIntervalRep.regions i) ≤
        openIntervalFn (-1 / 2) := by
      rw [hartiganHeight_def]
      exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact openIntervalRep.nonneg w⟩
        (Set.mem_image_of_mem _
          (Set.mem_biUnion h0 (by norm_num [openIntervalRep, openIntervalRegions])))
    linarith
  · have hlt := ha3 (-1 / 2)
      ⟨mem_clusterNeighborhood.mpr ⟨1, 0, Set.subset_biUnion_of_mem h1,
        openInterval_areNeighbors 1 0, by norm_num [openIntervalRep, openIntervalRegions]⟩,
       not_mem_biUnion_of_mem_of_not_mem (P := openIntervalRep) h0
        (by norm_num [openIntervalRep, openIntervalRegions])⟩
    have hle : hartiganHeight openIntervalFn (⋃ i ∈ I, openIntervalRep.regions i) ≤
        openIntervalFn (1 / 2) := by
      rw [hartiganHeight_def]
      exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact openIntervalRep.nonneg w⟩
        (Set.mem_image_of_mem _
          (Set.mem_biUnion h1 (by norm_num [openIntervalRep, openIntervalRegions])))
    linarith
  · rcases hI with ⟨i, hi⟩
    fin_cases i <;> simp_all

private lemma connectedComponentIn_openInterval {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) :
    connectedComponentIn (Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) x =
      if x < 0 then Set.Ioo (-1) 0 else Set.Ioo 0 1 := by
  have hsub : connectedComponentIn (Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) x ⊆
      Set.Iio 0 ∪ Set.Ioi 0 := fun w hw =>
    (connectedComponentIn_subset _ x hw).elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)
  have hconn := isConnected_connectedComponentIn_iff.mpr hx
  rcases hx with hx0 | hx1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hx0.2 h)]
    refine Set.Subset.antisymm
      (fun z hz => (connectedComponentIn_subset _ x hz).elim id fun hz1 => ?_)
      ((isConnected_Ioo (by norm_num)).isPreconnected.subset_connectedComponentIn hx0
        Set.subset_union_left)
    rcases hconn.isPreconnected (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
        ⟨x, mem_connectedComponentIn (Or.inl hx0), hx0.2⟩ ⟨z, hz, hz1.1⟩ with ⟨w, _, hw1, hw2⟩
    exact False.elim (by linarith [Set.mem_Iio.mp hw1, Set.mem_Ioi.mp hw2])
  · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hx1.1.le))]
    refine Set.Subset.antisymm
      (fun z hz => (connectedComponentIn_subset _ x hz).elim (fun hz0 => ?_) id)
      ((isConnected_Ioo (by norm_num)).isPreconnected.subset_connectedComponentIn hx1
        Set.subset_union_right)
    rcases hconn.isPreconnected (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
        ⟨z, hz, hz0.2⟩ ⟨x, mem_connectedComponentIn (Or.inr hx1), hx1.1⟩ with ⟨w, _, hw1, hw2⟩
    exact False.elim (by linarith [Set.mem_Iio.mp hw1, Set.mem_Ioi.mp hw2])

private lemma upperLevelSet_openIntervalFn {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1) :
    upperLevelSet openIntervalFn lam = Set.Ioo (-1) 0 ∪ Set.Ioo 0 1 := by
  rw [openIntervalRep.upperLevelSet_eq hlam]
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Fin.exists_fin_two, openIntervalRep,
    openIntervalRegions, Fin.isValue, ↓reduceIte, one_ne_zero, hle, Set.mem_union, exists_const]

/-- Hartigan's cluster tree for `openIntervalFn` consists of the two open intervals
$\{(-1, 0), (0, 1)\}$. -/
theorem hartiganTree_openIntervalFn :
    hartiganTree openIntervalFn = {Set.Ioo (-1) 0, Set.Ioo 0 1} := by
  ext C
  simp only [mem_hartiganTree, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, x, hx, rfl⟩
    have hle : lam ≤ 1 := by
      rw [mem_upperLevelSet] at hx
      by_cases hx0 : x ∈ openIntervalRegions 0
      · rwa [openIntervalRep.apply_of_mem (i := 0) hx0] at hx
      · by_cases hx1 : x ∈ openIntervalRegions 1
        · rwa [openIntervalRep.apply_of_mem (i := 1) hx1] at hx
        · have h0 : openIntervalFn x = 0 := openIntervalRep.apply_of_not_mem fun i => by
            fin_cases i <;> assumption
          linarith
    rw [upperLevelSet_openIntervalFn hlam hle] at hx ⊢
    rw [connectedComponentIn_openInterval hx]
    split_ifs <;> [left; right] <;> rfl
  · rintro (rfl | rfl)
    · refine ⟨1, zero_lt_one, -1 / 2, ?_, ?_⟩
      · rw [mem_upperLevelSet, openIntervalRep.apply_of_mem (i := 0)
          (by norm_num [openIntervalRep, openIntervalRegions])]
        exact le_rfl
      · rw [upperLevelSet_openIntervalFn zero_lt_one le_rfl,
          connectedComponentIn_openInterval (Or.inl (by norm_num)),
          ite_eq_left_iff.mpr (by norm_num)]
    · refine ⟨1, zero_lt_one, 1 / 2, ?_, ?_⟩
      · rw [mem_upperLevelSet, openIntervalRep.apply_of_mem (i := 1)
          (by norm_num [openIntervalRep, openIntervalRegions])]
        exact le_rfl
      · rw [upperLevelSet_openIntervalFn zero_lt_one le_rfl,
          connectedComponentIn_openInterval (Or.inr (by norm_num)),
          ite_eq_right_iff.mpr (by norm_num)]

/-- Without `HasConnectedNeighborUnions`, the finest axiom cluster tree need not equal
Hartigan's cluster tree. -/
theorem openInterval_finestAxiomClusterTree_ne_hartiganTree :
    finestAxiomClusterTree openIntervalRep ≠ hartiganTree openIntervalFn := by
  rw [finestAxiomClusterTree_openIntervalRep, hartiganTree_openIntervalFn]
  intro h
  exact (h ▸ Set.mem_insert _ _ : Set.Ioo (-1 : ℝ) 0 ∈ (∅ : Set (Set ℝ)))

/-! #### Counterexample 2: Two Touching Diamonds Inside a Box (Figure 6) -/

/-- The left closed $\ell_1$-diamond $A_0 = \{(x, y) \in \mathbb{R}^2 \mid |x + 1| + |y| \le 1\}$.
-/
def diamond1 : Set (ℝ × ℝ) := {p | |p.1 + 1| + |p.2| ≤ 1}

/-- The right half-open $\ell_1$-diamond
$A_1 = \{(x, y) \in \mathbb{R}^2 \mid |x - 1| + |y| \le 1\} \setminus \{(0, 0)\}$. -/
def diamond2 : Set (ℝ × ℝ) := {p | |p.1 - 1| + |p.2| ≤ 1} \ {(0, 0)}

/-- The surrounding open box $(-3, 3)^2$ minus the two closed diamonds. -/
def outerBoxMinusDiamonds : Set (ℝ × ℝ) :=
  (Set.Ioo (-3) 3 ×ˢ Set.Ioo (-3) 3) \
    ({p | |p.1 + 1| + |p.2| ≤ 1} ∪ {p | |p.1 - 1| + |p.2| ≤ 1})

/-- The three disjoint regions $A_0, A_1, A_2$ in Figure 6. -/
def twoDiamondRegions : Fin 3 → Set (ℝ × ℝ)
  | 0 => diamond1
  | 1 => diamond2
  | 2 => outerBoxMinusDiamonds

/-- The density values $\lambda_0 = 3 > \lambda_1 = 2 > \lambda_2 = 1 > 0$. -/
def twoDiamondValues : Fin 3 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 1

/-- The piecewise constant density $f = 3\mathbf{1}_{A_0} + 2\mathbf{1}_{A_1} + \mathbf{1}_{A_2}$
on $\mathbb{R}^2$. -/
noncomputable def twoDiamondFn (p : ℝ × ℝ) : ℝ := by
  classical exact ∑ i : Fin 3, if p ∈ twoDiamondRegions i then twoDiamondValues i else 0

private lemma convex_isPreconnected_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) :
    IsPreconnected s := by
  intro U V hU hV hsub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
  let γ : ℝ → E := fun t => (1 - t) • x + t • y
  have hγ_sub : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' s := fun t ht =>
    hs hxS hyS (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rcases (isConnected_Icc zero_le_one).isPreconnected (γ ⁻¹' U) (γ ⁻¹' V)
      (hU.preimage (by fun_prop)) (hV.preimage (by fun_prop))
      (fun t ht => hsub (hγ_sub ht)) ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simpa [γ]⟩
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simpa [γ]⟩ with ⟨t, ht, htU, htV⟩
  exact ⟨γ t, hγ_sub ht, htU, htV⟩

private lemma convex_closedDiamond (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | |p.1 - c| + |p.2| ≤ 1} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  have h1 : a * p.1 + b * q.1 - c = a * (p.1 - c) + b * (q.1 - c) := by
    calc a * p.1 + b * q.1 - c = a * p.1 + b * q.1 - (a + b) * c := by rw [hab, one_mul]
      _ = a * (p.1 - c) + b * (q.1 - c) := by ring
  calc
    |a * p.1 + b * q.1 - c| + |a * p.2 + b * q.2|
        = |a * (p.1 - c) + b * (q.1 - c)| + |a * p.2 + b * q.2| := by rw [h1]
    _ ≤ (|a * (p.1 - c)| + |b * (q.1 - c)|) + (|a * p.2| + |b * q.2|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = a * (|p.1 - c| + |p.2|) + b * (|q.1 - c| + |q.2|) := by
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = 1 := by linarith

private lemma convex_openDiamond (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | |p.1 - c| + |p.2| < 1} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  have h1 : a * p.1 + b * q.1 - c = a * (p.1 - c) + b * (q.1 - c) := by
    calc a * p.1 + b * q.1 - c = a * p.1 + b * q.1 - (a + b) * c := by rw [hab, one_mul]
      _ = a * (p.1 - c) + b * (q.1 - c) := by ring
  have hbound : a * (|p.1 - c| + |p.2|) + b * (|q.1 - c| + |q.2|) < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · nlinarith
    · have := mul_le_mul_of_nonneg_left hq.le hb
      have := mul_lt_mul_of_pos_left hp ha_pos
      linarith
  calc
    |a * p.1 + b * q.1 - c| + |a * p.2 + b * q.2|
        = |a * (p.1 - c) + b * (q.1 - c)| + |a * p.2 + b * q.2| := by rw [h1]
    _ ≤ (|a * (p.1 - c)| + |b * (q.1 - c)|) + (|a * p.2| + |b * q.2|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = a * (|p.1 - c| + |p.2|) + b * (|q.1 - c| + |q.2|) := by
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    _ < 1 := hbound

private lemma interior_closedDiamond (c : ℝ) :
    interior {p : ℝ × ℝ | |p.1 - c| + |p.2| ≤ 1} = {p : ℝ × ℝ | |p.1 - c| + |p.2| < 1} := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr, hball⟩
    set δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    rcases le_or_gt 0 p.2 with hy | hy
    · have hmem : (p.1, p.2 + δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hδ]
        exact max_lt hr hδr
      have hle : |p.1 - c| + |p.2 + δ| ≤ 1 := interior_subset (hball hmem)
      rw [abs_of_nonneg (add_nonneg hy hδ.le)] at hle
      simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg hy]; linarith
    · have hmem : (p.1, p.2 - δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
        exact max_lt hr hδr
      have hle : |p.1 - c| + |p.2 - δ| ≤ 1 := interior_subset (hball hmem)
      have hp2δ : |p.2 - δ| = -(p.2 - δ) := abs_of_neg (by linarith)
      rw [hp2δ] at hle
      simp only [Set.mem_ofPred_eq]; rw [abs_of_neg hy]; linarith
  · exact interior_maximal (fun _ hp => by simp only [Set.mem_ofPred_eq] at hp ⊢; exact le_of_lt hp)
      (isOpen_lt (by continuity) continuous_const)

private lemma closure_diamond1 :
    closure diamond1 = {p : ℝ × ℝ | |p.1 + 1| + |p.2| ≤ 1} :=
  (isClosed_le (by continuity) continuous_const).closure_eq

private lemma closure_diamond2 :
    closure diamond2 = {p : ℝ × ℝ | |p.1 - 1| + |p.2| ≤ 1} := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.sdiff_subset (isClosed_le (by continuity) continuous_const)
  · intro p hp
    by_cases hp0 : p = (0, 0)
    · subst hp0
      rw [mem_closure_iff]
      intro U hU h0U
      rcases Metric.isOpen_iff.mp hU _ h0U with ⟨r, hr, hball⟩
      set δ := min (r / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
      refine ⟨(δ, 0), hball ?_, ⟨?_, fun h => by simp [hδ.ne'] at h⟩⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_zero, sub_self, abs_zero, abs_of_pos hδ]
        exact max_lt hδr hr
      · simp only [Set.mem_ofPred_eq, abs_zero, add_zero, abs_of_nonpos (by linarith : δ - 1 ≤ 0)]
        linarith
    · exact subset_closure ⟨hp, hp0⟩

private lemma interior_diamond1 :
    interior diamond1 = {p : ℝ × ℝ | |p.1 + 1| + |p.2| < 1} := by
  simpa [diamond1, sub_neg_eq_add] using interior_closedDiamond (-1)

private lemma interior_diamond2 :
    interior diamond2 = {p : ℝ × ℝ | |p.1 - 1| + |p.2| < 1} := by
  apply Set.Subset.antisymm
  · exact (interior_mono Set.sdiff_subset).trans (interior_closedDiamond 1).le
  · refine interior_maximal (fun p hp => ?_) (isOpen_lt (by continuity) continuous_const)
    simp only [diamond2, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨le_of_lt hp, fun h => by simp [h] at hp⟩

private lemma isConnected_diamond1 : IsConnected diamond1 :=
  ⟨⟨(-1, 0), by simp [diamond1]⟩, convex_isPreconnected_real
    (by simpa [diamond1, sub_neg_eq_add] using convex_closedDiamond (-1))⟩

private lemma isConnected_of_forall_mem_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {s : Set X} {x₀ : X} (hx₀ : x₀ ∈ s) (h : ∀ x ∈ s, x ∈ connectedComponentIn s x₀) :
    IsConnected s := by
  rw [Set.Subset.antisymm h (connectedComponentIn_subset s x₀)]
  exact isConnected_connectedComponentIn_iff.mpr hx₀

private lemma isConnected_diamond2 : IsConnected diamond2 := by
  refine isConnected_of_forall_mem_connectedComponentIn (x₀ := (1, 0)) (by simp [diamond2]) ?_
  intro p hp
  have hseg_sub : segment ℝ (1, 0) p ⊆ diamond2 := by
    rintro q ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨convex_closedDiamond 1 (by simp) hp.1 ha hb hab, fun hq0 => ?_⟩
    have hq1 : a + b * p.1 = 0 := by simpa using congrArg Prod.fst hq0
    have hq2 : b * p.2 = 0 := by simpa using congrArg Prod.snd hq0
    have hp1 : 0 ≤ p.1 := by
      have := hp.1; simp only [Set.mem_ofPred_eq] at this
      linarith [neg_abs_le (p.1 - 1), abs_nonneg p.2]
    have ha0 : a = 0 := by nlinarith
    have hb1 : b = 1 := by linarith
    subst ha0 hb1
    simp only [zero_add, one_mul] at hq1 hq2
    exact hp.2 (Prod.ext hq1 hq2)
  exact (convex_isPreconnected_real (convex_segment (1, 0) p)).subset_connectedComponentIn
    (left_mem_segment ℝ (1, 0) p) hseg_sub (right_mem_segment ℝ (1, 0) p)

private lemma seg_subset_cc {s : Set (ℝ × ℝ)} (f : ℝ → ℝ × ℝ) {a b t₀ t₁ : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b)
    (hsub : ∀ t ∈ Set.Icc a b, f t ∈ s) (hp : f t₀ ∈ connectedComponentIn s (2, 2)) :
    f t₁ ∈ connectedComponentIn s (2, 2) := by
  rw [connectedComponentIn_eq hp]
  exact ((isConnected_Icc hab).image f hf.continuousOn).isPreconnected.subset_connectedComponentIn
    ⟨t₀, ht₀, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht) ⟨t₁, ht₁, rfl⟩

private lemma isConnected_outerBoxMinusDiamonds : IsConnected outerBoxMinusDiamonds := by
  have h22 : (2, 2) ∈ outerBoxMinusDiamonds := by
    simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
      Set.mem_ofPred_eq]; norm_num
  refine isConnected_of_forall_mem_connectedComponentIn h22 ?_
  have h_horiz : ∀ (y x₁ x₂ : ℝ), y ∈ Set.Ioo (-3) 3 → x₁ ∈ Set.Ioo (-3) 3 →
      x₂ ∈ Set.Ioo (-3) 3 → 1 < |y| → ∀ t ∈ Set.Icc x₁ x₂, (t, y) ∈ outerBoxMinusDiamonds := by
    intro y x₁ x₂ hy hx₁ hx₂ hy1 t ht
    simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨⟨⟨hx₁.1.trans_le ht.1, ht.2.trans_lt hx₂.2⟩, hy⟩, ?_⟩
    rintro (h1 | h2) <;> linarith [abs_nonneg (t + 1), abs_nonneg (t - 1)]
  have h_vert : ∀ (x y₁ y₂ : ℝ), x ∈ Set.Ioo (-3) 3 → y₁ ∈ Set.Ioo (-3) 3 →
      y₂ ∈ Set.Ioo (-3) 3 → 2 < |x| → ∀ t ∈ Set.Icc y₁ y₂, (x, t) ∈ outerBoxMinusDiamonds := by
    intro x y₁ y₂ hx hy₁ hy₂ hx2 t ht
    simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨⟨hx, ⟨hy₁.1.trans_le ht.1, ht.2.trans_lt hy₂.2⟩⟩, ?_⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx2
      rintro (h1 | h2) <;> linarith [abs_nonneg t, le_abs_self (x + 1), le_abs_self (x - 1)]
    · rw [abs_of_neg hx0] at hx2
      rintro (h1 | h2) <;> linarith [abs_nonneg t, neg_le_abs (x + 1), neg_le_abs (x - 1)]
  have htop : ∀ x ∈ Set.Ioo (-3 : ℝ) 3,
      (x, 2) ∈ connectedComponentIn outerBoxMinusDiamonds (2, 2) := fun x hx =>
    seg_subset_cc (fun t => (t, 2)) min_le_max (by fun_prop)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      (h_horiz 2 (min x 2) (max x 2) (by norm_num)
        ⟨lt_min hx.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
        ⟨(by norm_num : (-3 : ℝ) < 2).trans_le (le_max_right _ _), max_lt hx.2 (by norm_num)⟩
        (by norm_num))
      (mem_connectedComponentIn h22)
  have hrbridge : ((5 / 2 : ℝ), -2) ∈ connectedComponentIn outerBoxMinusDiamonds (2, 2) :=
    seg_subset_cc (fun t => (5 / 2, t)) (by norm_num : (-2 : ℝ) ≤ 2) (by fun_prop)
      (Set.right_mem_Icc.mpr (by norm_num)) (Set.left_mem_Icc.mpr (by norm_num))
      (h_vert (5 / 2) (-2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (htop (5 / 2) (by norm_num))
  have hbot : ∀ x ∈ Set.Ioo (-3 : ℝ) 3,
      (x, -2) ∈ connectedComponentIn outerBoxMinusDiamonds (2, 2) := fun x hx =>
    seg_subset_cc (fun t => (t, -2)) min_le_max (by fun_prop)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      (h_horiz (-2) (min x (5 / 2)) (max x (5 / 2)) (by norm_num)
        ⟨lt_min hx.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
        ⟨(by norm_num : (-3 : ℝ) < 5 / 2).trans_le (le_max_right _ _), max_lt hx.2 (by norm_num)⟩
        (by norm_num))
      hrbridge
  rintro ⟨x, y⟩ hp
  have hp' := hp
  simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
    Set.mem_ofPred_eq] at hp'
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · refine seg_subset_cc (fun t => (x, t)) min_le_max (by fun_prop)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      (fun t ht => ?_) (hbot x hp'.1.1)
    simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨⟨hp'.1.1, ⟨(lt_min hp'.1.2.1 (by norm_num)).trans_le ht.1,
      ht.2.trans_lt (max_lt hp'.1.2.2 (by norm_num))⟩⟩, ?_⟩
    rcases le_total y (-2) with hy2 | hy2
    · rw [min_eq_left hy2, max_eq_right hy2] at ht
      rintro (h1 | h2) <;> linarith [ht.2, abs_nonneg (x + 1), abs_nonneg (x - 1), neg_le_abs t]
    · rw [min_eq_right hy2, max_eq_left hy2] at ht
      rw [abs_of_neg hy_neg] at hp'; rw [abs_of_neg (ht.2.trans_lt hy_neg)]
      rintro (h1 | h2) <;> apply hp'.2 <;> [left; right] <;> linarith [ht.2]
  · have hx_gt2 : 2 < |x| := by
      by_contra hle2; rw [not_lt] at hle2
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hle2
        apply hp'.2; right; simp only [abs_zero, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [abs_of_neg hx0] at hle2
        apply hp'.2; left; simp only [abs_zero, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx_gt2
      have h520 := seg_subset_cc (fun t => (5 / 2, t)) (by norm_num : (-2 : ℝ) ≤ 0) (by fun_prop)
        (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
        (h_vert (5 / 2) (-2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hrbridge
      refine seg_subset_cc (fun t => (t, 0)) (min_le_max (a := x) (b := 5 / 2)) (by fun_prop)
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        (fun t ht => ?_) h520
      simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
        Set.mem_ofPred_eq]
      have ht2 : 2 < t := (lt_min hx_gt2 (by norm_num)).trans_le ht.1
      refine ⟨⟨⟨(lt_min hp'.1.1.1 (by norm_num)).trans_le ht.1,
        ht.2.trans_lt (max_lt hp'.1.1.2 (by norm_num))⟩, hp'.1.2⟩, ?_⟩
      rintro (h1 | h2) <;>
        linarith [ht2, abs_nonneg (0 : ℝ), le_abs_self (t + 1), le_abs_self (t - 1)]
    · rw [abs_of_neg hx0] at hx_gt2
      have hm520 := seg_subset_cc (fun t => (-5 / 2, t)) (by norm_num : (0 : ℝ) ≤ 2) (by fun_prop)
        (Set.right_mem_Icc.mpr (by norm_num)) (Set.left_mem_Icc.mpr (by norm_num))
        (h_vert (-5 / 2) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (htop (-5 / 2) (by norm_num))
      refine seg_subset_cc (fun t => (t, 0)) (min_le_max (a := x) (b := -5 / 2)) (by fun_prop)
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        (fun t ht => ?_) hm520
      simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
        Set.mem_ofPred_eq]
      have ht2 : t < -2 := ht.2.trans_lt (max_lt (by linarith) (by norm_num))
      refine ⟨⟨⟨(lt_min hp'.1.1.1 (by norm_num)).trans_le ht.1,
        ht.2.trans_lt (max_lt hp'.1.1.2 (by norm_num))⟩, hp'.1.2⟩, ?_⟩
      rintro (h1 | h2) <;>
        linarith [ht2, abs_nonneg (0 : ℝ), neg_le_abs (t + 1), neg_le_abs (t - 1)]
  · refine seg_subset_cc (fun t => (x, t)) min_le_max (by fun_prop)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      (fun t ht => ?_) (htop x hp'.1.1)
    simp only [outerBoxMinusDiamonds, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨⟨hp'.1.1, ⟨(lt_min hp'.1.2.1 (by norm_num)).trans_le ht.1,
      ht.2.trans_lt (max_lt hp'.1.2.2 (by norm_num))⟩⟩, ?_⟩
    rcases le_total y 2 with hy2 | hy2
    · rw [min_eq_left hy2, max_eq_right hy2] at ht
      rw [abs_of_pos hy_pos] at hp'; rw [abs_of_pos (hy_pos.trans_le ht.1)]
      rintro (h1 | h2) <;> apply hp'.2 <;> [left; right] <;> linarith [ht.1]
    · rw [min_eq_right hy2, max_eq_left hy2] at ht
      rintro (h1 | h2) <;> linarith [ht.1, abs_nonneg (x + 1), abs_nonneg (x - 1), le_abs_self t]

/-- Representation of `twoDiamondFn` in $\mathcal{F}$ (Figure 6). -/
noncomputable def twoDiamondRep : PiecewiseConstantRep (ι := Fin 3) twoDiamondFn where
  regions := twoDiamondRegions
  values := twoDiamondValues
  values_pos := fun i => by fin_cases i <;> norm_num [twoDiamondValues]
  regions_connected := fun i => by
    fin_cases i <;> dsimp [twoDiamondRegions]
    · exact isConnected_diamond1
    · exact isConnected_diamond2
    · exact isConnected_outerBoxMinusDiamonds
  regions_bounded := fun i => by
    have hbox : Bornology.IsBounded (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :=
      (Metric.isBounded_Icc (-3) 3).prod (Metric.isBounded_Icc (-3) 3)
    refine hbox.subset fun p hp => ?_
    fin_cases i <;> simp only [twoDiamondRegions, diamond1, diamond2, outerBoxMinusDiamonds,
      Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq] at hp ⊢
    · constructor <;> constructor <;>
        linarith [abs_nonneg (p.1 + 1), abs_nonneg p.2, le_abs_self (p.1 + 1), neg_le_abs (p.1 + 1),
          le_abs_self p.2, neg_le_abs p.2]
    · constructor <;> constructor <;>
        linarith [abs_nonneg (p.1 - 1), abs_nonneg p.2, le_abs_self (p.1 - 1), neg_le_abs (p.1 - 1),
          le_abs_self p.2, neg_le_abs p.2]
    · exact ⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩, ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩
  regions_interior_connected := fun i => by
    fin_cases i <;> dsimp [twoDiamondRegions]
    · rw [interior_diamond1]
      exact ⟨⟨(-1, 0), by simp⟩,
        convex_isPreconnected_real (by simpa [sub_neg_eq_add] using convex_openDiamond (-1))⟩
    · rw [interior_diamond2]
      exact ⟨⟨(1, 0), by simp⟩, convex_isPreconnected_real (convex_openDiamond 1)⟩
    · have hopen : IsOpen outerBoxMinusDiamonds :=
        (isOpen_Ioo.prod isOpen_Ioo).sdiff
          ((isClosed_le (by continuity) continuous_const).union
            (isClosed_le (by continuity) continuous_const))
      rw [hopen.interior_eq]
      exact isConnected_outerBoxMinusDiamonds
  regions_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [twoDiamondRegions, diamond1, diamond2, outerBoxMinusDiamonds,
        Set.disjoint_left, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_ofPred_eq] <;>
      intro p hp1 hp2
    · have hy0 : p.2 = 0 :=
        abs_nonpos_iff.mp (by linarith [le_abs_self (p.1 + 1), neg_le_abs (p.1 - 1)])
      have hx0 : p.1 = 0 := by
        linarith [le_abs_self (p.1 + 1), neg_le_abs (p.1 - 1), abs_nonneg p.2]
      exact hp2.2 (Prod.ext hx0 hy0)
    · exact hp2.2 (Or.inl hp1)
    · have hy0 : p.2 = 0 :=
        abs_nonpos_iff.mp (by linarith [le_abs_self (p.1 + 1), neg_le_abs (p.1 - 1)])
      have hx0 : p.1 = 0 := by
        linarith [le_abs_self (p.1 + 1), neg_le_abs (p.1 - 1), abs_nonneg p.2]
      exact hp1.2 (Prod.ext hx0 hy0)
    · exact hp2.2 (Or.inr hp1.1)
    · exact hp1.2 (Or.inl hp2)
    · exact hp1.2 (Or.inr hp2.1)
  support_interior_connected := by
    have hu : (⋃ i : Fin 3, closure (twoDiamondRegions i)) =
        Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        fin_cases i <;> simp only [twoDiamondRegions, closure_diamond1, closure_diamond2]
        · intro p hp; simp only [Set.mem_ofPred_eq] at hp; simp only [Set.mem_prod, Set.mem_Icc]
          constructor <;> constructor <;>
            linarith [abs_nonneg (p.1 + 1), abs_nonneg p.2, le_abs_self (p.1 + 1),
              neg_le_abs (p.1 + 1), le_abs_self p.2, neg_le_abs p.2]
        · intro p hp; simp only [Set.mem_ofPred_eq] at hp; simp only [Set.mem_prod, Set.mem_Icc]
          constructor <;> constructor <;>
            linarith [abs_nonneg (p.1 - 1), abs_nonneg p.2, le_abs_self (p.1 - 1),
              neg_le_abs (p.1 - 1), le_abs_self p.2, neg_le_abs p.2]
        · exact closure_minimal (fun p hp => ⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩,
            ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩) (isClosed_Icc.prod isClosed_Icc)
      · intro p hp
        set D := {p : ℝ × ℝ | |p.1 + 1| + |p.2| ≤ 1} ∪ {p : ℝ × ℝ | |p.1 - 1| + |p.2| ≤ 1}
        by_cases hpD : p ∈ D
        · rcases hpD with h1 | h2
          · exact Set.mem_iUnion.mpr ⟨0, by simpa [twoDiamondRegions, closure_diamond1] using h1⟩
          · exact Set.mem_iUnion.mpr ⟨1, by simpa [twoDiamondRegions, closure_diamond2] using h2⟩
        · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
          have hDclosed : IsClosed D :=
            (isClosed_le (by continuity) continuous_const).union
              (isClosed_le (by continuity) continuous_const)
          rw [mem_closure_iff]
          intro U hU hpU
          rcases Metric.isOpen_iff.mp (hU.inter hDclosed.isOpen_compl) p ⟨hpU, hpD⟩ with
            ⟨r, hr, hball⟩
          set t := min (r / 8) (1 / 4)
          have ht : 0 < t := lt_min (by positivity) (by norm_num)
          have htr : t < r / 4 := (min_le_left _ _).trans_lt (by linarith)
          have ht1 : t ≤ 1 / 4 := min_le_right _ _
          set q : ℝ × ℝ := ((1 - t) * p.1, (1 - t) * p.2)
          have hq_ball : q ∈ Metric.ball p r := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            simp only [Set.mem_prod, Set.mem_Icc] at hp
            have h1 : |(1 - t) * p.1 - p.1| ≤ t * 3 := by
              have : (1 - t) * p.1 - p.1 = -(t * p.1) := by ring
              rw [this, abs_neg, abs_mul, abs_of_pos ht]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr hp.1) ht.le
            have h2 : |(1 - t) * p.2 - p.2| ≤ t * 3 := by
              have : (1 - t) * p.2 - p.2 = -(t * p.2) := by ring
              rw [this, abs_neg, abs_mul, abs_of_pos ht]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) ht.le
            exact max_lt (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith))
          rcases hball hq_ball with ⟨hqU, hqD⟩
          refine ⟨q, hqU, ?_, hqD⟩
          simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Ioo] at hp ⊢
          constructor <;> constructor <;> nlinarith
    rw [hu, interior_prod_eq, interior_Icc]
    exact (isConnected_Ioo (by norm_num : (-3 : ℝ) < 3)).prod
      (isConnected_Ioo (by norm_num : (-3 : ℝ) < 3))
  eq_sum := fun _ => rfl

/-- In `twoDiamondRep`, $A_0 \cup A_1$ belongs to Hartigan's cluster tree $\mathcal{H}_f$ at
threshold $\lambda = 2$. -/
theorem twoDiamond_mem_hartiganTree :
    diamond1 ∪ diamond2 ∈ hartiganTree twoDiamondFn := by
  have hU : upperLevelSet twoDiamondFn 2 = diamond1 ∪ diamond2 := by
    rw [twoDiamondRep.upperLevelSet_eq (by norm_num : (0 : ℝ) < 2)]
    ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨i, hi, hpi⟩
      fin_cases i
      · exact Or.inl hpi
      · exact Or.inr hpi
      · simp [twoDiamondRep, twoDiamondValues] at hi
    · rintro (hp1 | hp2)
      · exact ⟨0, by norm_num [twoDiamondRep, twoDiamondValues], hp1⟩
      · exact ⟨1, by norm_num [twoDiamondRep, twoDiamondValues], hp2⟩
  have hconn : IsConnected (diamond1 ∪ diamond2) := by
    have hu : diamond1 ∪ diamond2 = diamond1 ∪ {p : ℝ × ℝ | |p.1 - 1| + |p.2| ≤ 1} := by
      ext p; simp only [diamond1, diamond2, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h => h.elim Or.inl fun h2 => Or.inr h2.1,
        fun h => h.elim Or.inl fun h2 => if hp0 : p = (0, 0) then Or.inl (by subst hp0; norm_num)
          else Or.inr ⟨h2, hp0⟩⟩
    rw [hu]
    exact isConnected_diamond1.union ⟨(0, 0), by simp [diamond1], by simp⟩
      ⟨⟨(1, 0), by simp⟩, convex_isPreconnected_real (convex_closedDiamond 1)⟩
  rw [mem_hartiganTree]
  refine ⟨2, by norm_num, (0, 0), ?_, ?_⟩
  · rw [hU]; left; simp [diamond1]
  · rw [hU, Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn (Or.inl (by simp [diamond1]))
        Set.Subset.rfl)]

/-- In `twoDiamondRep`, $A_0$ and $A_1$ are not neighbors (`AreNeighbors`), so $A_0 \cup A_1$
violates Axiom (A1) and does not belong to $\mathcal{C}_f^*$, while `HasInternallyConnectedRep`
also fails (Figure 6). -/
theorem twoDiamond_not_areNeighbors : ¬AreNeighbors diamond1 diamond2 := by
  intro hnb
  rw [areNeighbors_def] at hnb
  have hint_sub : interior (closure diamond1 ∪ closure diamond2) ⊆
      {p : ℝ × ℝ | p.1 < 0} ∪ {p : ℝ × ℝ | 0 < p.1} := by
    intro p hp
    have hmem : p ∈ closure diamond1 ∪ closure diamond2 := interior_subset hp
    rw [closure_diamond1, closure_diamond2] at hmem
    rcases lt_trichotomy p.1 0 with hx | hx0 | hx
    · exact Or.inl hx
    · exfalso
      rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr, hball⟩
      set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      rcases le_or_gt 0 p.2 with hy | hy
      · have hq : (p.1, p.2 + δ) ∈ Metric.ball p r := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hδ]; exact max_lt hr hδr
        have hq' := interior_subset (hball hq)
        rw [closure_diamond1, closure_diamond2] at hq'
        simp only [Set.mem_union, Set.mem_ofPred_eq, hx0] at hmem hq'
        rw [abs_of_nonneg hy] at hmem
        rcases hq' with h1 | h2 <;> norm_num at * <;> linarith
      · have hq : (p.1, p.2 - δ) ∈ Metric.ball p r := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          exact max_lt hr hδr
        have hq' := interior_subset (hball hq)
        rw [closure_diamond1, closure_diamond2] at hq'
        simp only [Set.mem_union, Set.mem_ofPred_eq, hx0] at hmem hq'
        rw [abs_of_neg hy] at hmem
        rcases hq' with h1 | h2 <;> norm_num at * <;> linarith
    · exact Or.inr hx
  have h1 : (-1, 0) ∈ interior (closure diamond1 ∪ closure diamond2) :=
    interior_mono (subset_closure.trans Set.subset_union_left) (by rw [interior_diamond1]; simp)
  have h2 : (1, 0) ∈ interior (closure diamond1 ∪ closure diamond2) :=
    interior_mono (subset_closure.trans Set.subset_union_right) (by rw [interior_diamond2]; simp)
  rcases hnb.isPreconnected {p : ℝ × ℝ | p.1 < 0} {p : ℝ × ℝ | 0 < p.1}
      (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
      hint_sub ⟨(-1, 0), h1, by norm_num⟩ ⟨(1, 0), h2, by norm_num⟩ with ⟨p, _, hp1, hp2⟩
  linarith [show p.1 < 0 from hp1, show 0 < p.1 from hp2]

/-- `twoDiamondRep` does not have the internally connected property (Figure 6). -/
theorem twoDiamond_not_hasInternallyConnectedRep :
    ¬HasInternallyConnectedRep twoDiamondRep := by
  intro hint
  rw [hasInternallyConnectedRep_def, hasInternallyConnectedProperty_iff] at hint
  apply twoDiamond_not_areNeighbors
  refine hint diamond1 ⟨0, rfl⟩ diamond2 ⟨1, rfl⟩ ?_
  rw [closure_diamond1, closure_diamond2]
  have hc1 : IsConnected {p : ℝ × ℝ | |p.1 + 1| + |p.2| ≤ 1} := isConnected_diamond1
  have hc2 : IsConnected {p : ℝ × ℝ | |p.1 - 1| + |p.2| ≤ 1} :=
    ⟨⟨(1, 0), by simp⟩, convex_isPreconnected_real (convex_closedDiamond 1)⟩
  exact hc1.union ⟨(0, 0), by simp, by simp⟩ hc2

/-- $A_0 \cup A_1$ does not belong to $\mathcal{C}_f^*$ for `twoDiamondRep`, giving
$\mathcal{C}_f^* \ne \mathcal{H}_f$ (Figure 6). -/
theorem twoDiamond_not_mem_finestAxiomClusterTree :
    diamond1 ∪ diamond2 ∉ finestAxiomClusterTree twoDiamondRep := by
  rintro ⟨_, ha1, _, _⟩
  have hstep : ∀ {a b : Fin 3},
      (twoDiamondRep.regions a ⊆ diamond1 ∪ diamond2 ∧
        twoDiamondRep.regions b ⊆ diamond1 ∪ diamond2 ∧
        AreNeighbors (twoDiamondRep.regions a) (twoDiamondRep.regions b)) →
      a = 0 → b = 0 := by
    intro a b ⟨_, hb_sub, hab⟩ ha0
    subst ha0
    fin_cases b
    · rfl
    · exact absurd hab twoDiamond_not_areNeighbors
    · exfalso
      have h22 : (2, 2) ∈ twoDiamondRep.regions 2 := by
        simp only [twoDiamondRep, twoDiamondRegions, outerBoxMinusDiamonds, Set.mem_sdiff,
          Set.mem_prod, Set.mem_Ioo, Set.mem_union, Set.mem_ofPred_eq]; norm_num
      have := hb_sub h22
      simp only [diamond1, diamond2, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq] at this
      norm_num at this
  have hreach : ∀ b, Relation.ReflTransGen
      (fun a b => twoDiamondRep.regions a ⊆ diamond1 ∪ diamond2 ∧
        twoDiamondRep.regions b ⊆ diamond1 ∪ diamond2 ∧
        AreNeighbors (twoDiamondRep.regions a) (twoDiamondRep.regions b)) 0 b → b = 0 := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail x y _ hxy ih => exact hstep hxy ih
  exact absurd (hreach 1 (ha1 0 1 Set.subset_union_left Set.subset_union_right)) (by decide)

end Counterexamples

end Papers.arxiv_2407_03574
