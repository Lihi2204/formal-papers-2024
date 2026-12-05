module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.GameGraph
public import Papers.arxiv_2409_02660.BooleanComparison

import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic

/-!
# Strategy Minimal Witnesses, Projections, and Tree Comparison

Formalizes Section 2.2 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Strategy outcome sets** (`stratZeroSet`, `stratOneSet`, `stratZeroSets`, `stratOneSets`,
   Lemma `L:ZZZ`): minimal zero-sets (resp. minimal one-sets) of `G.booleanFn` are realized by
   pure strategies ($\mathcal{Z}(L) \subseteq \mathcal{Z}_{\rm strat} \subseteq
   \mathcal{Z}^\uparrow(L)$ and $\mathcal{A}(L) \subseteq \mathcal{A}_{\rm strat} \subseteq
   \mathcal{A}^\uparrow(L)$).
2. **Decision-graph projection property** (`projectBoundary`, `booleanFn_project_eq`,
   Lemma `L:project`): any out-neighborhood-surjective root-preserving morphism $\ell : D \to D'$
   satisfies $L'_n(x) = L_n(x \circ \ell)$, instantiated to $\ell_1 : \mathbb{T} \ltimes \mathbb{T}
   \to \mathbb{N}^2 \ltimes \mathbb{T}$ and $\ell_2 : \mathbb{T} \ltimes \mathbb{T} \to \mathbb{T}
   \ltimes \mathbb{N}^2$.
3. **Functional strategy property on the binary tree** (`ltimesLayerEquiv`,
   `existsUnique_alice_of_stratZeroSet_truncate`, `existsUnique_bob_of_stratOneSet_truncate`,
   `existsUnique_alice_of_stratZeroSet_gameAB`, `existsUnique_bob_of_stratOneSet_gameAB`,
   Lemma `L:funcstrat`): proved both in the sharp `G_{2n}` formulation and in general depth-$m$
   form $G_m(\mathbb{T} \ltimes \mathbb{T})$ with layer lengths $\lceil m / 2 \rceil$ and
   $\lfloor m / 2 \rfloor$.
4. **Comparison with the game on a tree** (`probAb_le_probAB`, `probAB_le_probaB`,
   Proposition `P:treecomp`): $P^{\rm Ab}_n(p) \le P^{\rm AB}_n(p) \le P^{\rm aB}_n(p)$ for all
   $n \in \mathbb{N}$ and $p \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2409_02660.GameGraph.stratZeroSet`,
  `Papers.arxiv_2409_02660.GameGraph.stratOneSet`,
  `Papers.arxiv_2409_02660.GameGraph.minZeroSets_subset_stratZeroSets`,
  `Papers.arxiv_2409_02660.GameGraph.minOneSets_subset_stratOneSets` (Lemma `L:ZZZ`)
- `Papers.arxiv_2409_02660.DecisionGraph.booleanFn_project_eq` (Lemma `L:project`)
- `Papers.arxiv_2409_02660.existsUnique_alice_of_stratZeroSet_truncate`,
  `Papers.arxiv_2409_02660.existsUnique_bob_of_stratOneSet_truncate`,
  `Papers.arxiv_2409_02660.existsUnique_alice_of_stratZeroSet_gameAB`,
  `Papers.arxiv_2409_02660.existsUnique_bob_of_stratOneSet_gameAB` (Lemma `L:funcstrat`)
- `Papers.arxiv_2409_02660.probAb_le_probAB`, `Papers.arxiv_2409_02660.probAB_le_probaB`
  (Proposition `P:treecomp`)

## Source correspondence

- `minmax.tex` §2.2 (`\label{L:ZZZ}`,
  `\eqref{ellT}`, `\eqref{ell12}`, `\eqref{Lproj}`, `\eqref{prescard}`).

## Formalization Notes

- Lemma `L:funcstrat` in `minmax.tex` (L927) writes $G_n(\mathbb{T}\ltimes\mathbb{T})$ with
  layers $\partial_n\mathbb{T}$ on both coordinates, which holds literally for $G_{2n}$ and
  requires $\lceil m/2 \rceil, \lfloor m/2 \rfloor$ for general $m$. Here we prove both the sharp
  $G_{2n}$ theorem and the generalized depth-$m$ theorem; the $m = 1$ counterexample is formalized
  in `ToomRemarks` and documented in `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open ProbabilityTheory Filter
open scoped Topology

/-! ### Lemma `L:ZZZ`: Strategy Outcome Sets and Minimal Witnesses -/

section StrategySets

namespace GameGraph

variable {V : Type*} (G : GameGraph V) [hG : IsGameGraph G]

/-- Outcome set $Z(\sigma_1) = \{o(\sigma_1, \sigma') \mid \sigma' \in \Sigma_2\}$
(`\eqref{AZstrat}`). -/
def stratZeroSet (σ₁ : G.AliceStrategy) : Finset G.boundary :=
  have := G.finite_boundary
  let _ := Fintype.ofFinite G.boundary
  (Set.toFinite (Set.range fun σ₂ : G.BobStrategy ↦ G.outcome σ₁ σ₂)).toFinset

/-- Outcome set $A(\sigma_2) = \{o(\sigma', \sigma_2) \mid \sigma' \in \Sigma_1\}$
(`\eqref{AZstrat}`). -/
def stratOneSet (σ₂ : G.BobStrategy) : Finset G.boundary :=
  have := G.finite_boundary
  let _ := Fintype.ofFinite G.boundary
  (Set.toFinite (Set.range fun σ₁ : G.AliceStrategy ↦ G.outcome σ₁ σ₂)).toFinset

@[simp, grind =] lemma mem_stratZeroSet_iff {σ₁ : G.AliceStrategy} {v : G.boundary} :
    v ∈ G.stratZeroSet σ₁ ↔ ∃ σ₂ : G.BobStrategy, G.outcome σ₁ σ₂ = v := by
  simp [stratZeroSet]

@[simp, grind =] lemma mem_stratOneSet_iff {σ₂ : G.BobStrategy} {v : G.boundary} :
    v ∈ G.stratOneSet σ₂ ↔ ∃ σ₁ : G.AliceStrategy, G.outcome σ₁ σ₂ = v := by
  simp [stratOneSet]

/-- Family $\mathcal{Z}_{\rm strat} = \{Z(\sigma_1) \mid \sigma_1 \in \Sigma_1\}$
(`\eqref{Ztrat}`). -/
def stratZeroSets : Set (Finset G.boundary) :=
  Set.range G.stratZeroSet

/-- Family $\mathcal{A}_{\rm strat} = \{A(\sigma_2) \mid \sigma_2 \in \Sigma_2\}$
(`\eqref{Ztrat}`). -/
def stratOneSets : Set (Finset G.boundary) :=
  Set.range G.stratOneSet

lemma mem_stratZeroSets_iff {Z : Finset G.boundary} :
    Z ∈ G.stratZeroSets ↔ ∃ σ₁ : G.AliceStrategy, G.stratZeroSet σ₁ = Z := Iff.rfl

lemma mem_stratOneSets_iff {A : Finset G.boundary} :
    A ∈ G.stratOneSets ↔ ∃ σ₂ : G.BobStrategy, G.stratOneSet σ₂ = A := Iff.rfl

private lemma zeroSets_eq_upper_stratZeroSets :
    zeroSets G.booleanFn = {Z : Finset G.boundary | ∃ Z' ∈ G.stratZeroSets, Z' ⊆ Z} := by
  classical
  ext Z
  simp only [mem_zeroSets_iff, Set.mem_ofPred_eq, mem_stratZeroSets_iff]
  rw [← G.alice_winning_iff_booleanFn_eq_false]
  constructor
  · rintro ⟨σ₁, hWin⟩
    refine ⟨G.stratZeroSet σ₁, ⟨σ₁, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨σ₂, rfl⟩ := G.mem_stratZeroSet_iff.mp hv
    have hF := hWin σ₂
    simpa using hF
  · rintro ⟨Z', ⟨σ₁, rfl⟩, hSub⟩
    refine ⟨σ₁, fun σ₂ ↦ ?_⟩
    have hMem : G.outcome σ₁ σ₂ ∈ Z := hSub (G.mem_stratZeroSet_iff.mpr ⟨σ₂, rfl⟩)
    simp [hMem]

private lemma oneSets_eq_upper_stratOneSets :
    oneSets G.booleanFn = {A : Finset G.boundary | ∃ A' ∈ G.stratOneSets, A' ⊆ A} := by
  classical
  ext A
  simp only [mem_oneSets_iff, Set.mem_ofPred_eq, mem_stratOneSets_iff]
  rw [← G.bob_winning_iff_booleanFn_eq_true]
  constructor
  · rintro ⟨σ₂, hWin⟩
    refine ⟨G.stratOneSet σ₂, ⟨σ₂, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨σ₁, rfl⟩ := G.mem_stratOneSet_iff.mp hv
    have hT := hWin σ₁
    simpa using hT
  · rintro ⟨A', ⟨σ₂, rfl⟩, hSub⟩
    refine ⟨σ₂, fun σ₁ ↦ ?_⟩
    have hMem : G.outcome σ₁ σ₂ ∈ A := hSub (G.mem_stratOneSet_iff.mpr ⟨σ₁, rfl⟩)
    simp [hMem]

/-- **Lemma `L:ZZZ`** ($\mathcal{Z}_{\rm strat} \subseteq \mathcal{Z}^\uparrow(L)$). -/
theorem stratZeroSets_subset_zeroSets : G.stratZeroSets ⊆ zeroSets G.booleanFn := fun Z hZ ↦ by
  rw [G.zeroSets_eq_upper_stratZeroSets]
  exact ⟨Z, hZ, subset_rfl⟩

/-- **Lemma `L:ZZZ`** ($\mathcal{Z}(L) \subseteq \mathcal{Z}_{\rm strat}$). -/
theorem minZeroSets_subset_stratZeroSets : minZeroSets G.booleanFn ⊆ G.stratZeroSets := by
  intro Z hZ
  have hUp : Z ∈ zeroSets G.booleanFn := hZ.1
  rw [G.zeroSets_eq_upper_stratZeroSets] at hUp
  obtain ⟨Z', hZ'Strat, hSub⟩ := hUp
  have hZ'Zero : Z' ∈ zeroSets G.booleanFn := G.stratZeroSets_subset_zeroSets hZ'Strat
  have hEq : Z' = Z := hZ.2 Z' hZ'Zero hSub
  exact hEq ▸ hZ'Strat

/-- **Lemma `L:ZZZ`** ($\mathcal{A}_{\rm strat} \subseteq \mathcal{A}^\uparrow(L)$). -/
theorem stratOneSets_subset_oneSets : G.stratOneSets ⊆ oneSets G.booleanFn := fun A hA ↦ by
  rw [G.oneSets_eq_upper_stratOneSets]
  exact ⟨A, hA, subset_rfl⟩

/-- **Lemma `L:ZZZ`** ($\mathcal{A}(L) \subseteq \mathcal{A}_{\rm strat}$). -/
theorem minOneSets_subset_stratOneSets : minOneSets G.booleanFn ⊆ G.stratOneSets := by
  intro A hA
  have hUp : A ∈ oneSets G.booleanFn := hA.1
  rw [G.oneSets_eq_upper_stratOneSets] at hUp
  obtain ⟨A', hA'Strat, hSub⟩ := hUp
  have hA'One : A' ∈ oneSets G.booleanFn := G.stratOneSets_subset_oneSets hA'Strat
  have hEq : A' = A := hA.2 A' hA'One hSub
  exact hEq ▸ hA'Strat

end GameGraph

end StrategySets

/-! ### Lemma `L:project`: Decision-Graph Projections and Concrete Games -/

section DecisionProjection

namespace DecisionGraph

section General

variable {α β : Type*} (D : DecisionGraph α) (D' : DecisionGraph β)
  [hD : IsDecisionGraph D] [hD' : IsDecisionGraph D']

private lemma depth_map_eq (ℓ : α → β) (h0 : ℓ D.root = D'.root)
    (hAdj : ∀ v w : α, D.graph.Adj v w → D'.graph.Adj (ℓ v) (ℓ w)) (v : α) :
    D'.depth (ℓ v) = D.depth v := by
  have hReach := hD.reachable v
  induction hReach with
  | refl => rw [h0, hD'.depth_root, hD.depth_root]
  | @tail b c _ hbc ih =>
    rw [hD'.depth_adj (hAdj b c hbc), hD.depth_adj hbc, ih]

/-- Boundary map $\partial G_n(D) \to \partial G_n(D')$ induced by a decision-graph morphism
`ℓ : α → β`. -/
def projectBoundary (ℓ : α → β) (h0 : ℓ D.root = D'.root)
    (hAdj : ∀ v w : α, D.graph.Adj v w → D'.graph.Adj (ℓ v) (ℓ w)) (n : ℕ) :
    (D.truncateGraph n).boundary → (D'.truncateGraph n).boundary :=
  fun v ↦
    ⟨⟨ℓ v.1.1, by rw [D.depth_map_eq D' ℓ h0 hAdj v.1.1]; exact v.1.2⟩,
      (D'.mem_boundary_truncateGraph_iff n _).mpr
        (by rw [D.depth_map_eq D' ℓ h0 hAdj v.1.1]
            exact (D.mem_boundary_truncateGraph_iff n v.1).mp v.2)⟩

@[simp] lemma projectBoundary_val (ℓ : α → β) (h0 : ℓ D.root = D'.root)
    (hAdj : ∀ v w : α, D.graph.Adj v w → D'.graph.Adj (ℓ v) (ℓ w)) (n : ℕ)
    (v : (D.truncateGraph n).boundary) :
    (D.projectBoundary D' ℓ h0 hAdj n v).1.1 = ℓ v.1.1 := rfl

private lemma evalExtend_project_eq (ℓ : α → β) (h0 : ℓ D.root = D'.root)
    (hAdj : ∀ v w : α, D.graph.Adj v w → D'.graph.Adj (ℓ v) (ℓ w))
    (hSurj : ∀ (v : α) (w' : β), D'.graph.Adj (ℓ v) w' → ∃ w : α, D.graph.Adj v w ∧ ℓ w = w')
    (n : ℕ) (x : (D'.truncateGraph n).boundary → Bool) :
    ∀ (k : ℕ) (v : D.LeDepth n), n - D.depth v.1 = k →
      (D'.truncateGraph n).evalExtend x
          ⟨ℓ v.1, by rw [D.depth_map_eq D' ℓ h0 hAdj v.1]; exact v.2⟩ =
        (D.truncateGraph n).evalExtend (x ∘ D.projectBoundary D' ℓ h0 hAdj n) v := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have hvDepth : D.depth v.1 = n := by have := v.2; omega
    have hvB : v ∈ (D.truncateGraph n).boundary :=
      (D.mem_boundary_truncateGraph_iff n v).mpr hvDepth
    have hv'B : ⟨ℓ v.1, by rw [D.depth_map_eq D' ℓ h0 hAdj v.1]; exact v.2⟩ ∈
        (D'.truncateGraph n).boundary :=
      (D'.mem_boundary_truncateGraph_iff n _).mpr
        (by rw [D.depth_map_eq D' ℓ h0 hAdj v.1, hvDepth])
    rw [(D'.truncateGraph n).evalExtend_boundary x hv'B,
      (D.truncateGraph n).evalExtend_boundary _ hvB]
    rfl
  | succ m ih =>
    intro v hk
    have hvLt : D.depth v.1 < n := by omega
    have hvNotB : v ∉ (D.truncateGraph n).boundary := by
      rw [D.mem_boundary_truncateGraph_iff n v]; omega
    have hvInt : v ∈ (D.truncateGraph n).interior :=
      (GameGraph.not_mem_boundary_iff_mem_interior (D.truncateGraph n)).mp hvNotB
    let v' : D'.LeDepth n := ⟨ℓ v.1, by rw [D.depth_map_eq D' ℓ h0 hAdj v.1]; exact v.2⟩
    have hv'Depth : D'.depth v'.1 = D.depth v.1 := D.depth_map_eq D' ℓ h0 hAdj v.1
    have hv'NotB : v' ∉ (D'.truncateGraph n).boundary := by
      rw [D'.mem_boundary_truncateGraph_iff n v', hv'Depth]; omega
    have hv'Int : v' ∈ (D'.truncateGraph n).interior :=
      (GameGraph.not_mem_boundary_iff_mem_interior (D'.truncateGraph n)).mp hv'NotB
    have hTurn : (D'.truncateGraph n).turn v' = (D.truncateGraph n).turn v := by
      simp only [truncateGraph_turn, hv'Depth]
    by_cases hPar : D.depth v.1 % 2 = 0
    · have ht : (D.truncateGraph n).turn v = .alice := by simp [hPar]
      have ht' : (D'.truncateGraph n).turn v' = .alice := hTurn.trans ht
      rw [Bool.eq_iff_iff, (D'.truncateGraph n).evalExtend_alice_eq_true_iff x hv'Int ht',
        (D.truncateGraph n).evalExtend_alice_eq_true_iff _ hvInt ht]
      constructor
      · intro hAll w hvw
        have hw' : (D'.truncateGraph n).graph.Adj v'
            ⟨ℓ w.1, by rw [D.depth_map_eq D' ℓ h0 hAdj w.1]; exact w.2⟩ := hAdj v.1 w.1 hvw
        have hStep := hAll _ hw'
        have hwDepth : n - D.depth w.1 = m := by have := hD.depth_adj hvw; omega
        rwa [ih w hwDepth] at hStep
      · intro hAll w' hv'w'
        obtain ⟨w, hvw, hwEq⟩ := hSurj v.1 w'.1 hv'w'
        have hwLe : D.depth w ≤ n := by have := hD.depth_adj hvw; omega
        have hw'Eq : (⟨ℓ w, by rw [D.depth_map_eq D' ℓ h0 hAdj w]; exact hwLe⟩ : D'.LeDepth n) =
            w' := Subtype.ext hwEq
        have hStep := hAll ⟨w, hwLe⟩ hvw
        have hwDepth : n - D.depth w = m := by have := hD.depth_adj hvw; omega
        rw [← ih ⟨w, hwLe⟩ hwDepth, hw'Eq] at hStep
        exact hStep
    · have ht : (D.truncateGraph n).turn v = .bob := by simp [hPar]
      have ht' : (D'.truncateGraph n).turn v' = .bob := hTurn.trans ht
      rw [Bool.eq_iff_iff, (D'.truncateGraph n).evalExtend_bob_eq_true_iff x hv'Int ht',
        (D.truncateGraph n).evalExtend_bob_eq_true_iff _ hvInt ht]
      constructor
      · rintro ⟨w', hv'w', hw'True⟩
        obtain ⟨w, hvw, hwEq⟩ := hSurj v.1 w'.1 hv'w'
        have hwLe : D.depth w ≤ n := by have := hD.depth_adj hvw; omega
        have hw'Eq : (⟨ℓ w, by rw [D.depth_map_eq D' ℓ h0 hAdj w]; exact hwLe⟩ : D'.LeDepth n) =
            w' := Subtype.ext hwEq
        refine ⟨⟨w, hwLe⟩, hvw, ?_⟩
        have hwDepth : n - D.depth w = m := by have := hD.depth_adj hvw; omega
        rw [← ih ⟨w, hwLe⟩ hwDepth, hw'Eq]
        exact hw'True
      · rintro ⟨w, hvw, hwTrue⟩
        have hw'Adj : (D'.truncateGraph n).graph.Adj v'
            ⟨ℓ w.1, by rw [D.depth_map_eq D' ℓ h0 hAdj w.1]; exact w.2⟩ := hAdj v.1 w.1 hvw
        refine ⟨_, hw'Adj, ?_⟩
        have hwDepth : n - D.depth w.1 = m := by have := hD.depth_adj hvw; omega
        rwa [ih w hwDepth]

/-- **Projection property** (`minmax.tex`, Lemma `L:project`): if $\ell : D \to D'$ preserves the
root and maps $\mathcal{O}(v)$ surjectively onto $\mathcal{O}(\ell(v))$ for every $v \in D$, then
$L'_n(x) = L_n(x \circ \ell)$ for every $n \in \mathbb{N}$ and $x : \partial G_n(D') \to
\{0, 1\}$. -/
theorem booleanFn_project_eq (ℓ : α → β) (h0 : ℓ D.root = D'.root)
    (hAdj : ∀ v w : α, D.graph.Adj v w → D'.graph.Adj (ℓ v) (ℓ w))
    (hSurj : ∀ (v : α) (w' : β), D'.graph.Adj (ℓ v) w' → ∃ w : α, D.graph.Adj v w ∧ ℓ w = w')
    (n : ℕ) (x : (D'.truncateGraph n).boundary → Bool) :
    (D'.truncateGraph n).booleanFn x =
      (D.truncateGraph n).booleanFn (x ∘ D.projectBoundary D' ℓ h0 hAdj n) := by
  rw [GameGraph.booleanFn_def, GameGraph.booleanFn_def]
  have hRes := D.evalExtend_project_eq D' ℓ h0 hAdj hSurj n x n (D.truncateGraph n).root
    (by simp [hD.depth_root])
  have hRoot : (⟨ℓ (D.truncateGraph n).root.1,
      by rw [D.depth_map_eq D' ℓ h0 hAdj (D.truncateGraph n).root.1]
         exact (D.truncateGraph n).root.2⟩ : D'.LeDepth n) = (D'.truncateGraph n).root := by
    apply Subtype.ext
    simp [h0]
  rwa [hRoot] at hRes

end General

end DecisionGraph

/-- Canonical letter-count projection $\ell : \mathbb{T} \to \mathbb{N}^2$ (`\eqref{ellT}`). -/
def wordCount (w : List (Fin 2)) : ℕ × ℕ :=
  (w.count 0, w.count 1)

@[simp] lemma wordCount_nil : wordCount [] = (0, 0) := rfl

@[simp] lemma wordCount_append_zero (w : List (Fin 2)) :
    wordCount (w ++ [0]) = ((wordCount w).1 + 1, (wordCount w).2) := by
  simp [wordCount, List.count_append]

@[simp] lemma wordCount_append_one (w : List (Fin 2)) :
    wordCount (w ++ [1]) = ((wordCount w).1, (wordCount w).2 + 1) := by
  simp [wordCount, List.count_append]

lemma wordCount_depth (w : List (Fin 2)) :
    gridGraph.depth (wordCount w) = binTreeGraph.depth w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    fin_cases k
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
      simp only [wordCount_append_zero, gridGraph_depth, binTreeGraph_depth,
        List.length_append, List.length_singleton] at ih ⊢
      omega
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      simp only [wordCount_append_one, gridGraph_depth, binTreeGraph_depth,
        List.length_append, List.length_singleton] at ih ⊢
      omega

private lemma wordCount_adj {u v : List (Fin 2)} (h : binTreeGraph.graph.Adj u v) :
    gridGraph.graph.Adj (wordCount u) (wordCount v) := by
  obtain ⟨k, rfl⟩ := (binTreeGraph_adj u v).mp h
  fin_cases k <;> simp

private lemma wordCount_surj (u : List (Fin 2)) (q : ℕ × ℕ)
    (hq : gridGraph.graph.Adj (wordCount u) q) :
    ∃ v : List (Fin 2), binTreeGraph.graph.Adj u v ∧ wordCount v = q := by
  rcases (gridGraph_adj _ _).mp hq with rfl | rfl
  · exact ⟨u ++ [0], ⟨0, rfl⟩, by simp⟩
  · exact ⟨u ++ [1], ⟨1, rfl⟩, by simp⟩

/-- Vertex projection $\ell_1 : \mathbb{T} \ltimes \mathbb{T} \to \mathbb{N}^2 \ltimes
\mathbb{T}$ (`\eqref{ell12}`). -/
def ell1Vert (p : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    DecisionGraph.LtimesVert gridGraph binTreeGraph :=
  ⟨(wordCount p.1.1, p.1.2), by rw [wordCount_depth]; exact p.2⟩

/-- Vertex projection $\ell_2 : \mathbb{T} \ltimes \mathbb{T} \to \mathbb{T} \ltimes
\mathbb{N}^2$ (`\eqref{ell12}`). -/
def ell2Vert (p : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    DecisionGraph.LtimesVert binTreeGraph gridGraph :=
  ⟨(p.1.1, wordCount p.1.2), by rw [wordCount_depth]; exact p.2⟩

lemma ell1Vert_root : ell1Vert treeTree.root = gridTree.root := by
  apply Subtype.ext; rfl

lemma ell2Vert_root : ell2Vert treeTree.root = treeGrid.root := by
  apply Subtype.ext; rfl

lemma ell1Vert_adj (p q : DecisionGraph.LtimesVert binTreeGraph binTreeGraph)
    (h : treeTree.graph.Adj p q) : gridTree.graph.Adj (ell1Vert p) (ell1Vert q) := by
  rcases h with ⟨hEq, ha, hb⟩ | ⟨hSucc, ha, hb⟩
  · refine Or.inl ⟨?_, wordCount_adj ha, hb⟩
    change gridGraph.depth (wordCount p.1.1) = binTreeGraph.depth p.1.2
    rw [wordCount_depth]; exact hEq
  · refine Or.inr ⟨?_, congrArg wordCount ha, hb⟩
    change gridGraph.depth (wordCount p.1.1) = binTreeGraph.depth p.1.2 + 1
    rw [wordCount_depth]; exact hSucc

lemma ell2Vert_adj (p q : DecisionGraph.LtimesVert binTreeGraph binTreeGraph)
    (h : treeTree.graph.Adj p q) : treeGrid.graph.Adj (ell2Vert p) (ell2Vert q) := by
  rcases h with ⟨hEq, ha, hb⟩ | ⟨hSucc, ha, hb⟩
  · refine Or.inl ⟨?_, ha, congrArg wordCount hb⟩
    change binTreeGraph.depth p.1.1 = gridGraph.depth (wordCount p.1.2)
    rw [wordCount_depth]; exact hEq
  · refine Or.inr ⟨?_, ha, wordCount_adj hb⟩
    change binTreeGraph.depth p.1.1 = gridGraph.depth (wordCount p.1.2) + 1
    rw [wordCount_depth]; exact hSucc

private lemma ell1Vert_surj (p : DecisionGraph.LtimesVert binTreeGraph binTreeGraph)
    (q' : DecisionGraph.LtimesVert gridGraph binTreeGraph)
    (h : gridTree.graph.Adj (ell1Vert p) q') :
    ∃ q : DecisionGraph.LtimesVert binTreeGraph binTreeGraph,
      treeTree.graph.Adj p q ∧ ell1Vert q = q' := by
  have hAdj : (gridGraph.depth (wordCount p.1.1) = binTreeGraph.depth p.1.2 ∧
      gridGraph.graph.Adj (wordCount p.1.1) q'.1.1 ∧ p.1.2 = q'.1.2) ∨
      (gridGraph.depth (wordCount p.1.1) = binTreeGraph.depth p.1.2 + 1 ∧
        wordCount p.1.1 = q'.1.1 ∧ binTreeGraph.graph.Adj p.1.2 q'.1.2) := h
  rcases hAdj with ⟨hEq, ha', hb'⟩ | ⟨hSucc, ha', hb'⟩
  · obtain ⟨a, ha, haEq⟩ := wordCount_surj p.1.1 q'.1.1 ha'
    have hEq' : binTreeGraph.depth p.1.1 = binTreeGraph.depth p.1.2 := by
      rwa [wordCount_depth] at hEq
    have hD : binTreeGraph.depth a = binTreeGraph.depth p.1.2 + 1 := by
      rw [instIsDecisionGraphBinTreeGraph.depth_adj ha, hEq']
    refine ⟨⟨(a, p.1.2), Or.inr hD⟩, Or.inl ⟨hEq', ha, rfl⟩,
      Subtype.ext (Prod.ext haEq hb')⟩
  · have hSucc' : binTreeGraph.depth p.1.1 = binTreeGraph.depth p.1.2 + 1 := by
      rwa [wordCount_depth] at hSucc
    have hD : binTreeGraph.depth p.1.1 = binTreeGraph.depth q'.1.2 := by
      rw [instIsDecisionGraphBinTreeGraph.depth_adj hb', hSucc']
    refine ⟨⟨(p.1.1, q'.1.2), Or.inl hD⟩, Or.inr ⟨hSucc', rfl, hb'⟩,
      Subtype.ext (Prod.ext ha' rfl)⟩

private lemma ell2Vert_surj (p : DecisionGraph.LtimesVert binTreeGraph binTreeGraph)
    (q' : DecisionGraph.LtimesVert binTreeGraph gridGraph)
    (h : treeGrid.graph.Adj (ell2Vert p) q') :
    ∃ q : DecisionGraph.LtimesVert binTreeGraph binTreeGraph,
      treeTree.graph.Adj p q ∧ ell2Vert q = q' := by
  have hAdj : (binTreeGraph.depth p.1.1 = gridGraph.depth (wordCount p.1.2) ∧
      binTreeGraph.graph.Adj p.1.1 q'.1.1 ∧ wordCount p.1.2 = q'.1.2) ∨
      (binTreeGraph.depth p.1.1 = gridGraph.depth (wordCount p.1.2) + 1 ∧
        p.1.1 = q'.1.1 ∧ gridGraph.graph.Adj (wordCount p.1.2) q'.1.2) := h
  rcases hAdj with ⟨hEq, ha', hb'⟩ | ⟨hSucc, ha', hb'⟩
  · have hEq' : binTreeGraph.depth p.1.1 = binTreeGraph.depth p.1.2 := by
      rwa [wordCount_depth] at hEq
    have hD : binTreeGraph.depth q'.1.1 = binTreeGraph.depth p.1.2 + 1 := by
      rw [instIsDecisionGraphBinTreeGraph.depth_adj ha', hEq']
    refine ⟨⟨(q'.1.1, p.1.2), Or.inr hD⟩, Or.inl ⟨hEq', ha', rfl⟩,
      Subtype.ext (Prod.ext rfl hb')⟩
  · obtain ⟨b, hb, hbEq⟩ := wordCount_surj p.1.2 q'.1.2 hb'
    have hSucc' : binTreeGraph.depth p.1.1 = binTreeGraph.depth p.1.2 + 1 := by
      rwa [wordCount_depth] at hSucc
    have hD : binTreeGraph.depth p.1.1 = binTreeGraph.depth b := by
      rw [instIsDecisionGraphBinTreeGraph.depth_adj hb, hSucc']
    refine ⟨⟨(p.1.1, b), Or.inl hD⟩, Or.inr ⟨hSucc', rfl, hb⟩,
      Subtype.ext (Prod.ext ha' hbEq)⟩

/-- Boundary projection $\ell_1 : \partial G_{2n}(\mathbb{T} \ltimes \mathbb{T}) \to
\partial G_{2n}(\mathbb{N}^2 \ltimes \mathbb{T})$. -/
def ell1Boundary (n : ℕ) : (gameAB n).boundary → (gameaB n).boundary :=
  DecisionGraph.projectBoundary treeTree gridTree ell1Vert ell1Vert_root ell1Vert_adj (2 * n)

/-- Boundary projection $\ell_2 : \partial G_{2n}(\mathbb{T} \ltimes \mathbb{T}) \to
\partial G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$. -/
def ell2Boundary (n : ℕ) : (gameAB n).boundary → (gameAb n).boundary :=
  DecisionGraph.projectBoundary treeTree treeGrid ell2Vert ell2Vert_root ell2Vert_adj (2 * n)

@[simp] lemma ell1Boundary_val (n : ℕ) (v : (gameAB n).boundary) :
    (ell1Boundary n v).1.1 = ell1Vert v.1.1 := rfl

@[simp] lemma ell2Boundary_val (n : ℕ) (v : (gameAB n).boundary) :
    (ell2Boundary n v).1.1 = ell2Vert v.1.1 := rfl

/-- Formula `\eqref{Lproj}` for ${\rm aB}_n$: $L^{\rm aB}_{2n}(x) = L^{\rm AB}_{2n}(x \circ
\ell_1)$. -/
theorem booleanFn_aB_eq_AB_comp_ell1 (n : ℕ) (x : (gameaB n).boundary → Bool) :
    (gameaB n).booleanFn x = (gameAB n).booleanFn (x ∘ ell1Boundary n) :=
  DecisionGraph.booleanFn_project_eq treeTree gridTree ell1Vert ell1Vert_root ell1Vert_adj
    ell1Vert_surj (2 * n) x

/-- Formula `\eqref{Lproj}` for ${\rm Ab}_n$: $L^{\rm Ab}_{2n}(x) = L^{\rm AB}_{2n}(x \circ
\ell_2)$. -/
theorem booleanFn_Ab_eq_AB_comp_ell2 (n : ℕ) (x : (gameAb n).boundary → Bool) :
    (gameAb n).booleanFn x = (gameAB n).booleanFn (x ∘ ell2Boundary n) :=
  DecisionGraph.booleanFn_project_eq treeTree treeGrid ell2Vert ell2Vert_root ell2Vert_adj
    ell2Vert_surj (2 * n) x

end DecisionProjection

/-! ### Lemma `L:funcstrat`: Functional Strategy Property on $G_m(\mathbb{T} \ltimes \mathbb{T})$ -/

section TreeFunctionalStrategy

/-- Decomposition of $\partial G_m(\mathbb{T} \ltimes \mathbb{T})$ into pairs
$\partial_{\lceil m / 2 \rceil}\mathbb{T} \times \partial_{\lfloor m / 2 \rfloor}\mathbb{T}$. -/
def ltimesLayerEquiv (m : ℕ) :
    (treeTree.truncateGraph m).boundary ≃
      binTreeGraph.Layer ((m + 1) / 2) × binTreeGraph.Layer (m / 2) where
  toFun v :=
    ⟨⟨v.1.1.1.1, by
        have hD : treeTree.depth v.1.1 = m :=
          (treeTree.mem_boundary_truncateGraph_iff m v.1).mp v.2
        have hV := v.1.1.2
        rw [treeTree_depth] at hD
        simp only [binTreeGraph_depth] at hV ⊢
        omega⟩,
      ⟨v.1.1.1.2, by
        have hD : treeTree.depth v.1.1 = m :=
          (treeTree.mem_boundary_truncateGraph_iff m v.1).mp v.2
        have hV := v.1.1.2
        rw [treeTree_depth] at hD
        simp only [binTreeGraph_depth] at hV ⊢
        omega⟩⟩
  invFun q :=
    let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
      ⟨(q.1.1, q.2.1), by
        have h1 := q.1.2; have h2 := q.2.2
        simp only [binTreeGraph_depth] at h1 h2 ⊢
        omega⟩
    have hLe : treeTree.depth vert ≤ m := by
      rw [treeTree_depth]
      dsimp only [vert]
      have h1 := q.1.2; have h2 := q.2.2
      simp only [binTreeGraph_depth] at h1 h2
      omega
    have hEq : treeTree.depth vert = m := by
      rw [treeTree_depth]
      dsimp only [vert]
      have h1 := q.1.2; have h2 := q.2.2
      simp only [binTreeGraph_depth] at h1 h2
      omega
    ⟨⟨vert, hLe⟩, (treeTree.mem_boundary_truncateGraph_iff m ⟨vert, hLe⟩).mpr hEq⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma ltimesLayerEquiv_apply_fst (m : ℕ) (v : (treeTree.truncateGraph m).boundary) :
    ((ltimesLayerEquiv m v).1 : List (Fin 2)) = v.1.1.1.1 := rfl

@[simp] lemma ltimesLayerEquiv_apply_snd (m : ℕ) (v : (treeTree.truncateGraph m).boundary) :
    ((ltimesLayerEquiv m v).2 : List (Fin 2)) = v.1.1.1.2 := rfl

@[simp] lemma ltimesLayerEquiv_symm_apply_val (m : ℕ)
    (q : binTreeGraph.Layer ((m + 1) / 2) × binTreeGraph.Layer (m / 2)) :
    ((ltimesLayerEquiv m).symm q).1.1.1 = (q.1.1, q.2.1) := rfl

private lemma treeTree_mem_interior_of_depth_lt {m : ℕ} {v : treeTree.LeDepth m}
    (hLt : treeTree.depth v.1 < m) : v ∈ (treeTree.truncateGraph m).interior := by
  rw [← GameGraph.not_mem_boundary_iff_mem_interior, treeTree.mem_boundary_truncateGraph_iff]
  omega

private lemma treeTree_turn_alice {m : ℕ} {v : treeTree.LeDepth m}
    (hPar : treeTree.depth v.1 % 2 = 0) :
    (treeTree.truncateGraph m).turn v = .alice := by
  rw [DecisionGraph.truncateGraph_turn, ite_eq_left_iff.mpr (fun h ↦ absurd hPar h)]

private lemma treeTree_turn_bob {m : ℕ} {v : treeTree.LeDepth m}
    (hPar : treeTree.depth v.1 % 2 ≠ 0) :
    (treeTree.truncateGraph m).turn v = .bob := by
  rw [DecisionGraph.truncateGraph_turn, ite_eq_right_iff.mpr (fun h ↦ absurd h hPar)]

private lemma append_singleton_getElem_prefix {α : Type*} {p q : List α}
    (hPre : p <+: q) (hLt : p.length < q.length) : p ++ [q[p.length]] <+: q := by
  obtain ⟨s, hs⟩ := hPre
  rcases s with _ | ⟨c, s'⟩
  · have hLen : p.length = q.length := by simp [← hs]
    omega
  · have hc : q[p.length] = c := by
      have hIdx : (p ++ c :: s')[p.length]'(by rw [hs]; exact hLt) = q[p.length] := by simp [hs]
      rw [List.getElem_append_right le_rfl] at hIdx
      simpa using hIdx.symm
    refine ⟨s', ?_⟩
    rw [hc, List.append_assoc, List.singleton_append]
    exact hs

private lemma treeTree_alice_nxt_spec {m r : ℕ} {v : treeTree.LeDepth m}
    (hPar : treeTree.depth v.1 % 2 = 0) (hvInt : v ∈ (treeTree.truncateGraph m).interior)
    (ht : (treeTree.truncateGraph m).turn v = .alice) (hDepth : m - treeTree.depth v.1 = r + 1)
    (σ₁ : (treeTree.truncateGraph m).AliceStrategy) :
    m - treeTree.depth (σ₁ ⟨v, hvInt, ht⟩).1.1 = r ∧
      (∃ c : Fin 2, (σ₁ ⟨v, hvInt, ht⟩).1.1.1.1 = v.1.1.1 ++ [c]) ∧
      (σ₁ ⟨v, hvInt, ht⟩).1.1.1.2 = v.1.1.2 := by
  let nxt := σ₁ ⟨v, hvInt, ht⟩
  have hAdj : treeTree.graph.Adj v.1 nxt.1.1 := nxt.2
  have hDepthNxt : m - treeTree.depth nxt.1.1 = r := by
    have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
  rcases hAdj with ⟨_, ⟨c, hc⟩, hb⟩ | ⟨hS, _, _⟩
  · exact ⟨hDepthNxt, ⟨c, hc⟩, hb.symm⟩
  · have hP := v.1.2
    simp only [treeTree_depth, binTreeGraph_depth] at hPar hS
    omega

private lemma treeTree_bob_nxt_spec {m r : ℕ} {v : treeTree.LeDepth m}
    (hPar : treeTree.depth v.1 % 2 ≠ 0) (hvInt : v ∈ (treeTree.truncateGraph m).interior)
    (ht : (treeTree.truncateGraph m).turn v = .bob) (hDepth : m - treeTree.depth v.1 = r + 1)
    (σ₂ : (treeTree.truncateGraph m).BobStrategy) :
    m - treeTree.depth (σ₂ ⟨v, hvInt, ht⟩).1.1 = r ∧
      (σ₂ ⟨v, hvInt, ht⟩).1.1.1.1 = v.1.1.1 ∧
      (∃ c : Fin 2, (σ₂ ⟨v, hvInt, ht⟩).1.1.1.2 = v.1.1.2 ++ [c]) := by
  let nxt := σ₂ ⟨v, hvInt, ht⟩
  have hAdj : treeTree.graph.Adj v.1 nxt.1.1 := nxt.2
  have hDepthNxt : m - treeTree.depth nxt.1.1 = r := by
    have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
  rcases hAdj with ⟨hE, _, _⟩ | ⟨_, ha, ⟨c, hc⟩⟩
  · have hP := v.1.2
    simp only [treeTree_depth, binTreeGraph_depth] at hPar hE
    omega
  · exact ⟨hDepthNxt, ha.symm, ⟨c, hc⟩⟩

private lemma outcomeFrom_treeTree_prefix {m : ℕ}
    (σ₁ : (treeTree.truncateGraph m).AliceStrategy)
    (σ₂ : (treeTree.truncateGraph m).BobStrategy) :
    ∀ (k : ℕ) (v : treeTree.LeDepth m), m - treeTree.depth v.1 = k →
      v.1.1.1 <+: ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v).1.1.1.1 ∧
      v.1.1.2 <+: ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v).1.1.1.2 := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have hvDepth : treeTree.depth v.1 = m := by have := v.2; omega
    have hvB : v ∈ (treeTree.truncateGraph m).boundary :=
      (treeTree.mem_boundary_truncateGraph_iff m v).mpr hvDepth
    rw [(treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂ hvB]
    exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | succ r ih =>
    intro v hk
    have hvInt := treeTree_mem_interior_of_depth_lt (by omega : treeTree.depth v.1 < m)
    by_cases hPar : treeTree.depth v.1 % 2 = 0
    · have ht := treeTree_turn_alice hPar
      obtain ⟨hDepthNxt, ⟨c, hc⟩, hb⟩ := treeTree_alice_nxt_spec hPar hvInt ht hk σ₁
      rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂ hvInt ht]
      obtain ⟨hP1, hP2⟩ := ih (σ₁ ⟨v, hvInt, ht⟩).1 hDepthNxt
      exact ⟨(List.prefix_append _ [c]).trans (hc ▸ hP1), hb ▸ hP2⟩
    · have ht := treeTree_turn_bob hPar
      obtain ⟨hDepthNxt, ha, ⟨c, hc⟩⟩ := treeTree_bob_nxt_spec hPar hvInt ht hk σ₂
      rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂ hvInt ht]
      obtain ⟨hP1, hP2⟩ := ih (σ₂ ⟨v, hvInt, ht⟩).1 hDepthNxt
      exact ⟨ha ▸ hP1, (List.prefix_append _ [c]).trans (hc ▸ hP2)⟩

private lemma getElem_eq_of_append_singleton_prefix {α : Type*} {b t : List α} {c : α}
    (hPre : b ++ [c] <+: t) : c = t[b.length]'(by
      obtain ⟨s, rfl⟩ := hPre
      simp) := by
  obtain ⟨s, rfl⟩ := hPre
  simp only [List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
    List.singleton_append, List.getElem_cons_zero]

theorem existsUnique_alice_of_stratZeroSet_truncate (m : ℕ)
    (σ₁ : (treeTree.truncateGraph m).AliceStrategy) (j : binTreeGraph.Layer (m / 2)) :
    ∃! i : binTreeGraph.Layer ((m + 1) / 2),
      (ltimesLayerEquiv m).symm (i, j) ∈ (treeTree.truncateGraph m).stratZeroSet σ₁ := by
  have hjLen : j.1.length = m / 2 := j.2
  let σ₂ : (treeTree.truncateGraph m).BobStrategy := fun v ↦ by
    have hvInt := v.2.1
    have hvTurn := v.2.2
    have hV := v.1.1.2
    have hDepthLt : treeTree.depth v.1.1 < m := by
      have hvNotB := (GameGraph.not_mem_boundary_iff_mem_interior (treeTree.truncateGraph m)).mpr
        hvInt
      have := v.1.2
      rw [treeTree.mem_boundary_truncateGraph_iff m v.1] at hvNotB
      omega
    have hPar : treeTree.depth v.1.1 % 2 ≠ 0 := by
      intro h
      rw [treeTree_turn_alice h] at hvTurn
      cases hvTurn
    simp only [treeTree_depth, binTreeGraph_depth] at hV hDepthLt hPar
    have haEq : v.1.1.1.1.length = v.1.1.1.2.length + 1 := by omega
    have hbLt : v.1.1.1.2.length < j.1.length := by omega
    let c : Fin 2 := j.1[v.1.1.1.2.length]
    let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
      ⟨(v.1.1.1.1, v.1.1.1.2 ++ [c]), Or.inl (by simp [haEq])⟩
    have hVertLe : treeTree.depth vert ≤ m := by
      rw [treeTree_depth]; dsimp only [vert]
      rw [List.length_append, List.length_singleton]
      omega
    exact ⟨⟨vert, hVertLe⟩, Or.inr ⟨haEq, rfl, ⟨c, rfl⟩⟩⟩
  have hSndEq : ∀ (k : ℕ) (v : treeTree.LeDepth m),
      m - treeTree.depth v.1 = k → v.1.1.2 <+: j.1 →
        ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v).1.1.1.2 = j.1 := by
    intro k
    induction k with
    | zero =>
      intro v hk hPre
      have hvDepth : treeTree.depth v.1 = m := by have := v.2; omega
      have hvB : v ∈ (treeTree.truncateGraph m).boundary :=
        (treeTree.mem_boundary_truncateGraph_iff m v).mpr hvDepth
      rw [(treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂ hvB]
      have hB := (ltimesLayerEquiv m ⟨v, hvB⟩).2.2
      exact List.IsPrefix.eq_of_length hPre (by simpa [hjLen] using hB)
    | succ r ih =>
      intro v hk hPre
      have hvLt : treeTree.depth v.1 < m := by omega
      have hvInt := treeTree_mem_interior_of_depth_lt hvLt
      by_cases hPar : treeTree.depth v.1 % 2 = 0
      · have ht := treeTree_turn_alice hPar
        obtain ⟨hDepthNxt, _, hbNxt⟩ := treeTree_alice_nxt_spec hPar hvInt ht hk σ₁
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂ hvInt ht]
        exact ih (σ₁ ⟨v, hvInt, ht⟩).1 hDepthNxt (hbNxt ▸ hPre)
      · have ht := treeTree_turn_bob hPar
        obtain ⟨hDepthNxt, _, _⟩ := treeTree_bob_nxt_spec hPar hvInt ht hk σ₂
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂ hvInt ht]
        have hV := v.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hV hPar hvLt
        have hbLt : v.1.1.2.length < j.1.length := by omega
        have hPrefixApp := append_singleton_getElem_prefix hPre hbLt
        have hNxtSnd : (σ₂ ⟨v, hvInt, ht⟩).1.1.1.2 = v.1.1.2 ++ [j.1[v.1.1.2.length]] := rfl
        exact ih (σ₂ ⟨v, hvInt, ht⟩).1 hDepthNxt (hNxtSnd ▸ hPrefixApp)
  have hOutcomeEq : ∀ (σ₂' : (treeTree.truncateGraph m).BobStrategy) (k : ℕ)
      (v : treeTree.LeDepth m), m - treeTree.depth v.1 = k →
      ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂' v).1.1.1.2 = j.1 →
        (treeTree.truncateGraph m).outcomeFrom σ₁ σ₂' v =
          (treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v := by
    intro σ₂' k
    induction k with
    | zero =>
      intro v hk _
      have hvDepth : treeTree.depth v.1 = m := by have := v.2; omega
      have hvB : v ∈ (treeTree.truncateGraph m).boundary :=
        (treeTree.mem_boundary_truncateGraph_iff m v).mpr hvDepth
      rw [(treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂' hvB,
        (treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂ hvB]
    | succ r ih =>
      intro v hk hEnd
      have hvLt : treeTree.depth v.1 < m := by omega
      have hvInt := treeTree_mem_interior_of_depth_lt hvLt
      by_cases hPar : treeTree.depth v.1 % 2 = 0
      · have ht := treeTree_turn_alice hPar
        obtain ⟨hDepthNxt, _, _⟩ := treeTree_alice_nxt_spec hPar hvInt ht hk σ₁
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂' hvInt ht,
          (treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂ hvInt ht]
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂' hvInt ht] at hEnd
        exact ih (σ₁ ⟨v, hvInt, ht⟩).1 hDepthNxt hEnd
      · have ht := treeTree_turn_bob hPar
        obtain ⟨hDepthNxt, ha', ⟨c', hc'⟩⟩ := treeTree_bob_nxt_spec hPar hvInt ht hk σ₂'
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂' hvInt ht,
          (treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂ hvInt ht]
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂' hvInt ht] at hEnd
        have hPreNxt := (outcomeFrom_treeTree_prefix σ₁ σ₂' r
          (σ₂' ⟨v, hvInt, ht⟩).1 hDepthNxt).2
        rw [hEnd] at hPreNxt
        have hV := v.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hV hPar hvLt
        have hbLt : v.1.1.2.length < j.1.length := by omega
        have hcEq : c' = j.1[v.1.1.2.length] :=
          getElem_eq_of_append_singleton_prefix (hc' ▸ hPreNxt)
        have hNxtEq : (σ₂' ⟨v, hvInt, ht⟩).1 = (σ₂ ⟨v, hvInt, ht⟩).1 := by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · exact ha'
          · dsimp [σ₂]; rw [hc', hcEq]
        rw [hNxtEq]
        refine ih (σ₂ ⟨v, hvInt, ht⟩).1 (by rw [← hNxtEq]; exact hDepthNxt) ?_
        rw [← hNxtEq]; exact hEnd
  let out := (treeTree.truncateGraph m).outcome σ₁ σ₂
  have hOutSnd : out.1.1.1.2 = j.1 :=
    hSndEq m (treeTree.truncateGraph m).root (by simp) (by simp)
  let i₀ : binTreeGraph.Layer ((m + 1) / 2) := (ltimesLayerEquiv m out).1
  have hOutEq : (ltimesLayerEquiv m).symm (i₀, j) = out := by
    apply (ltimesLayerEquiv m).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Subtype.ext hOutSnd.symm)
  refine ⟨i₀, ?_, ?_⟩
  · dsimp only
    rw [hOutEq]
    exact (GameGraph.mem_stratZeroSet_iff _).mpr ⟨σ₂, rfl⟩
  · intro i hi
    obtain ⟨σ₂', hσ₂'⟩ := (GameGraph.mem_stratZeroSet_iff _).mp hi
    have hEnd : ((treeTree.truncateGraph m).outcome σ₁ σ₂').1.1.1.2 = j.1 := by
      rw [hσ₂']; simp
    have hEq := hOutcomeEq σ₂' m (treeTree.truncateGraph m).root (by simp) hEnd
    have hLayer : (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcome σ₁ σ₂')).1 =
        (ltimesLayerEquiv m out).1 := by
      change (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂' _)).1 =
        (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ _)).1
      rw [hEq]
    have hLeft : (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcome σ₁ σ₂')).1 = i := by
      rw [hσ₂', Equiv.apply_symm_apply]
    exact hLeft.symm.trans hLayer

/-- **Functional strategy property on $G_m(\mathbb{T} \ltimes \mathbb{T})$** (generalized Lemma
`L:funcstrat`, Bob's strategy): for any $m \in \mathbb{N}$, Bob strategy $\sigma_2 \in \Sigma_2$,
and $\mathbf{i} \in \partial_{\lceil m / 2 \rceil}\mathbb{T}$, there exists a unique
$\mathbf{j} \in \partial_{\lfloor m / 2 \rfloor}\mathbb{T}$ such that
$(\mathbf{i}, \mathbf{j}) \in A(\sigma_2)$. -/
theorem existsUnique_bob_of_stratOneSet_truncate (m : ℕ)
    (σ₂ : (treeTree.truncateGraph m).BobStrategy) (i : binTreeGraph.Layer ((m + 1) / 2)) :
    ∃! j : binTreeGraph.Layer (m / 2),
      (ltimesLayerEquiv m).symm (i, j) ∈ (treeTree.truncateGraph m).stratOneSet σ₂ := by
  have hiLen : i.1.length = (m + 1) / 2 := i.2
  let σ₁ : (treeTree.truncateGraph m).AliceStrategy := fun v ↦ by
    have hvInt := v.2.1
    have hvTurn := v.2.2
    have hV := v.1.1.2
    have hDepthLt : treeTree.depth v.1.1 < m := by
      have hvNotB := (GameGraph.not_mem_boundary_iff_mem_interior (treeTree.truncateGraph m)).mpr
        hvInt
      have := v.1.2
      rw [treeTree.mem_boundary_truncateGraph_iff m v.1] at hvNotB
      omega
    have hPar : treeTree.depth v.1.1 % 2 = 0 := by
      by_contra h
      rw [treeTree_turn_bob h] at hvTurn
      cases hvTurn
    simp only [treeTree_depth, binTreeGraph_depth] at hV hDepthLt hPar
    have haEq : v.1.1.1.1.length = v.1.1.1.2.length := by omega
    have haLt : v.1.1.1.1.length < i.1.length := by omega
    let c : Fin 2 := i.1[v.1.1.1.1.length]
    let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
      ⟨(v.1.1.1.1 ++ [c], v.1.1.1.2), Or.inr (by simp [haEq])⟩
    have hVertLe : treeTree.depth vert ≤ m := by
      rw [treeTree_depth]; dsimp only [vert]
      rw [List.length_append, List.length_singleton]
      omega
    exact ⟨⟨vert, hVertLe⟩, Or.inl ⟨haEq, ⟨c, rfl⟩, rfl⟩⟩
  have hFstEq : ∀ (k : ℕ) (v : treeTree.LeDepth m),
      m - treeTree.depth v.1 = k → v.1.1.1 <+: i.1 →
        ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v).1.1.1.1 = i.1 := by
    intro k
    induction k with
    | zero =>
      intro v hk hPre
      have hvDepth : treeTree.depth v.1 = m := by have := v.2; omega
      have hvB : v ∈ (treeTree.truncateGraph m).boundary :=
        (treeTree.mem_boundary_truncateGraph_iff m v).mpr hvDepth
      rw [(treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂ hvB]
      have hA := (ltimesLayerEquiv m ⟨v, hvB⟩).1.2
      exact List.IsPrefix.eq_of_length hPre (by simpa [hiLen] using hA)
    | succ r ih =>
      intro v hk hPre
      have hvLt : treeTree.depth v.1 < m := by omega
      have hvInt := treeTree_mem_interior_of_depth_lt hvLt
      by_cases hPar : treeTree.depth v.1 % 2 = 0
      · have ht := treeTree_turn_alice hPar
        obtain ⟨hDepthNxt, _, _⟩ := treeTree_alice_nxt_spec hPar hvInt ht hk σ₁
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂ hvInt ht]
        have hV := v.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hV hPar hvLt
        have haLt : v.1.1.1.length < i.1.length := by omega
        have hPrefixApp := append_singleton_getElem_prefix hPre haLt
        have hNxtFst : (σ₁ ⟨v, hvInt, ht⟩).1.1.1.1 = v.1.1.1 ++ [i.1[v.1.1.1.length]] := rfl
        exact ih (σ₁ ⟨v, hvInt, ht⟩).1 hDepthNxt (hNxtFst ▸ hPrefixApp)
      · have ht := treeTree_turn_bob hPar
        obtain ⟨hDepthNxt, haNxt, _⟩ := treeTree_bob_nxt_spec hPar hvInt ht hk σ₂
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂ hvInt ht]
        exact ih (σ₂ ⟨v, hvInt, ht⟩).1 hDepthNxt (haNxt ▸ hPre)
  have hOutcomeEq : ∀ (σ₁' : (treeTree.truncateGraph m).AliceStrategy) (k : ℕ)
      (v : treeTree.LeDepth m), m - treeTree.depth v.1 = k →
      ((treeTree.truncateGraph m).outcomeFrom σ₁' σ₂ v).1.1.1.1 = i.1 →
        (treeTree.truncateGraph m).outcomeFrom σ₁' σ₂ v =
          (treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ v := by
    intro σ₁' k
    induction k with
    | zero =>
      intro v hk _
      have hvDepth : treeTree.depth v.1 = m := by have := v.2; omega
      have hvB : v ∈ (treeTree.truncateGraph m).boundary :=
        (treeTree.mem_boundary_truncateGraph_iff m v).mpr hvDepth
      rw [(treeTree.truncateGraph m).outcomeFrom_boundary σ₁' σ₂ hvB,
        (treeTree.truncateGraph m).outcomeFrom_boundary σ₁ σ₂ hvB]
    | succ r ih =>
      intro v hk hEnd
      have hvLt : treeTree.depth v.1 < m := by omega
      have hvInt := treeTree_mem_interior_of_depth_lt hvLt
      by_cases hPar : treeTree.depth v.1 % 2 = 0
      · have ht := treeTree_turn_alice hPar
        obtain ⟨hDepthNxt, ⟨c', hc'⟩, hb'⟩ := treeTree_alice_nxt_spec hPar hvInt ht hk σ₁'
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁' σ₂ hvInt ht,
          (treeTree.truncateGraph m).outcomeFrom_alice σ₁ σ₂ hvInt ht]
        rw [(treeTree.truncateGraph m).outcomeFrom_alice σ₁' σ₂ hvInt ht] at hEnd
        have hPreNxt := (outcomeFrom_treeTree_prefix σ₁' σ₂ r
          (σ₁' ⟨v, hvInt, ht⟩).1 hDepthNxt).1
        rw [hEnd] at hPreNxt
        have hV := v.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hV hPar hvLt
        have haLt : v.1.1.1.length < i.1.length := by omega
        have hcEq : c' = i.1[v.1.1.1.length] :=
          getElem_eq_of_append_singleton_prefix (hc' ▸ hPreNxt)
        have hNxtEq : (σ₁' ⟨v, hvInt, ht⟩).1 = (σ₁ ⟨v, hvInt, ht⟩).1 := by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · dsimp [σ₁]; rw [hc', hcEq]
          · exact hb'
        rw [hNxtEq]
        refine ih (σ₁ ⟨v, hvInt, ht⟩).1 (by rw [← hNxtEq]; exact hDepthNxt) ?_
        rw [← hNxtEq]; exact hEnd
      · have ht := treeTree_turn_bob hPar
        obtain ⟨hDepthNxt, _, _⟩ := treeTree_bob_nxt_spec hPar hvInt ht hk σ₂
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁' σ₂ hvInt ht,
          (treeTree.truncateGraph m).outcomeFrom_bob σ₁ σ₂ hvInt ht]
        rw [(treeTree.truncateGraph m).outcomeFrom_bob σ₁' σ₂ hvInt ht] at hEnd
        exact ih (σ₂ ⟨v, hvInt, ht⟩).1 hDepthNxt hEnd
  let out := (treeTree.truncateGraph m).outcome σ₁ σ₂
  have hOutFst : out.1.1.1.1 = i.1 :=
    hFstEq m (treeTree.truncateGraph m).root (by simp) (by simp)
  let j₀ : binTreeGraph.Layer (m / 2) := (ltimesLayerEquiv m out).2
  have hOutEq : (ltimesLayerEquiv m).symm (i, j₀) = out := by
    apply (ltimesLayerEquiv m).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext hOutFst.symm) rfl
  refine ⟨j₀, ?_, ?_⟩
  · dsimp only
    rw [hOutEq]
    exact (GameGraph.mem_stratOneSet_iff _).mpr ⟨σ₁, rfl⟩
  · intro j hj
    obtain ⟨σ₁', hσ₁'⟩ := (GameGraph.mem_stratOneSet_iff _).mp hj
    have hEnd : ((treeTree.truncateGraph m).outcome σ₁' σ₂).1.1.1.1 = i.1 := by
      rw [hσ₁']; simp
    have hEq := hOutcomeEq σ₁' m (treeTree.truncateGraph m).root (by simp) hEnd
    have hLayer : (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcome σ₁' σ₂)).2 =
        (ltimesLayerEquiv m out).2 := by
      change (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcomeFrom σ₁' σ₂ _)).2 =
        (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcomeFrom σ₁ σ₂ _)).2
      rw [hEq]
    have hLeft : (ltimesLayerEquiv m ((treeTree.truncateGraph m).outcome σ₁' σ₂)).2 = j := by
      rw [hσ₁', Equiv.apply_symm_apply]
    exact hLeft.symm.trans hLayer

/-- Canonical equivalence $\partial G_{2n}(\mathbb{T} \ltimes \mathbb{T}) \simeq
\partial_n \mathbb{T} \times \partial_n \mathbb{T}$. -/
def gameABBoundaryEquiv (n : ℕ) :
    (gameAB n).boundary ≃ binTreeGraph.Layer n × binTreeGraph.Layer n where
  toFun v :=
    ⟨⟨v.1.1.1.1, by
        have hD : treeTree.depth v.1.1 = 2 * n :=
          (treeTree.mem_boundary_truncateGraph_iff (2 * n) v.1).mp v.2
        have hV := v.1.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hD hV
        change v.1.1.1.1.length = n
        omega⟩,
      ⟨v.1.1.1.2, by
        have hD : treeTree.depth v.1.1 = 2 * n :=
          (treeTree.mem_boundary_truncateGraph_iff (2 * n) v.1).mp v.2
        have hV := v.1.1.2
        simp only [treeTree_depth, binTreeGraph_depth] at hD hV
        change v.1.1.1.2.length = n
        omega⟩⟩
  invFun q :=
    let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
      ⟨(q.1.1, q.2.1), Or.inl (by rw [q.1.2, q.2.2])⟩
    have hLe : treeTree.depth vert ≤ 2 * n := by
      rw [treeTree_depth]; dsimp only [vert]
      have h1 := q.1.2; have h2 := q.2.2
      simp only [binTreeGraph_depth] at h1 h2
      omega
    have hEq : treeTree.depth vert = 2 * n := by
      rw [treeTree_depth]; dsimp only [vert]
      have h1 := q.1.2; have h2 := q.2.2
      simp only [binTreeGraph_depth] at h1 h2
      omega
    ⟨⟨vert, hLe⟩, (treeTree.mem_boundary_truncateGraph_iff (2 * n) ⟨vert, hLe⟩).mpr hEq⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma gameABBoundaryEquiv_apply_fst (n : ℕ) (v : (gameAB n).boundary) :
    ((gameABBoundaryEquiv n v).1 : List (Fin 2)) = v.1.1.1.1 := rfl

@[simp] lemma gameABBoundaryEquiv_apply_snd (n : ℕ) (v : (gameAB n).boundary) :
    ((gameABBoundaryEquiv n v).2 : List (Fin 2)) = v.1.1.1.2 := rfl

@[simp] lemma gameABBoundaryEquiv_symm_apply_val (n : ℕ)
    (q : binTreeGraph.Layer n × binTreeGraph.Layer n) :
    ((gameABBoundaryEquiv n).symm q).1.1.1 = (q.1.1, q.2.1) := rfl

/-- **Sharp Lemma `L:funcstrat` on $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$** (Alice's strategy):
for each $\mathbf{j} \in \partial_n \mathbb{T}$, there exists a unique $\mathbf{i} \in \partial_n
\mathbb{T}$ with $(\mathbf{i}, \mathbf{j}) \in Z(\sigma_1)$. -/
theorem existsUnique_alice_of_stratZeroSet_gameAB (n : ℕ)
    (σ₁ : (gameAB n).AliceStrategy) (j : binTreeGraph.Layer n) :
    ∃! i : binTreeGraph.Layer n,
      (gameABBoundaryEquiv n).symm (i, j) ∈ (gameAB n).stratZeroSet σ₁ := by
  have hGen := existsUnique_alice_of_stratZeroSet_truncate (2 * n) σ₁
    ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩
  obtain ⟨i₀, hi₀, hUniq⟩ := hGen
  refine ⟨⟨i₀.1, by have := i₀.2; simp only [binTreeGraph_depth] at *; omega⟩, ?_, ?_⟩
  · dsimp only
    have hEqV : (gameABBoundaryEquiv n).symm
        (⟨i₀.1, by have := i₀.2; simp only [binTreeGraph_depth] at *; omega⟩, j) =
        (ltimesLayerEquiv (2 * n)).symm
          (i₀, ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩) := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
    rwa [hEqV]
  · intro i hi
    have hEqV : (ltimesLayerEquiv (2 * n)).symm
        (⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩,
          ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩) =
        (gameABBoundaryEquiv n).symm (i, j) := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
    have hi' : (ltimesLayerEquiv (2 * n)).symm
        (⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩,
          ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩) ∈
        (treeTree.truncateGraph (2 * n)).stratZeroSet σ₁ := by
      rwa [hEqV]
    have hEq := hUniq ⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩ hi'
    have hVal : i.1 = i₀.1 := congrArg (Subtype.val : binTreeGraph.Layer ((2 * n + 1) / 2) → _) hEq
    exact Subtype.ext hVal

/-- **Sharp Lemma `L:funcstrat` on $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$** (Bob's strategy):
for each $\mathbf{i} \in \partial_n \mathbb{T}$, there exists a unique $\mathbf{j} \in \partial_n
\mathbb{T}$ with $(\mathbf{i}, \mathbf{j}) \in A(\sigma_2)$. -/
theorem existsUnique_bob_of_stratOneSet_gameAB (n : ℕ)
    (σ₂ : (gameAB n).BobStrategy) (i : binTreeGraph.Layer n) :
    ∃! j : binTreeGraph.Layer n,
      (gameABBoundaryEquiv n).symm (i, j) ∈ (gameAB n).stratOneSet σ₂ := by
  have hGen := existsUnique_bob_of_stratOneSet_truncate (2 * n) σ₂
    ⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩
  obtain ⟨j₀, hj₀, hUniq⟩ := hGen
  refine ⟨⟨j₀.1, by have := j₀.2; simp only [binTreeGraph_depth] at *; omega⟩, ?_, ?_⟩
  · dsimp only
    have hEqV : (gameABBoundaryEquiv n).symm
        (i, ⟨j₀.1, by have := j₀.2; simp only [binTreeGraph_depth] at *; omega⟩) =
        (ltimesLayerEquiv (2 * n)).symm
          (⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩, j₀) := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
    rwa [hEqV]
  · intro j hj
    have hEqV : (ltimesLayerEquiv (2 * n)).symm
        (⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩,
          ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩) =
        (gameABBoundaryEquiv n).symm (i, j) := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
    have hj' : (ltimesLayerEquiv (2 * n)).symm
        (⟨i.1, by have := i.2; simp only [binTreeGraph_depth] at *; omega⟩,
          ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩) ∈
        (treeTree.truncateGraph (2 * n)).stratOneSet σ₂ := by
      rwa [hEqV]
    have hEq := hUniq ⟨j.1, by have := j.2; simp only [binTreeGraph_depth] at *; omega⟩ hj'
    have hVal : j.1 = j₀.1 := congrArg (Subtype.val : binTreeGraph.Layer (2 * n / 2) → _) hEq
    exact Subtype.ext hVal

end TreeFunctionalStrategy

/-! ### Proposition `P:treecomp`: Comparison with the Game on a Tree -/

section ComparisonMain

/-- **Comparison with the game on a tree** (`minmax.tex`, Proposition `P:treecomp`, part 1):
$P^{\rm Ab}_n(p) \le P^{\rm AB}_n(p)$ for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem probAb_le_probAB (n : ℕ) (p : ℝ) : probAb n p ≤ probAB n p := by
  classical
  have := (gameAB n).finite_boundary
  have := (gameAb n).finite_boundary
  cases nonempty_fintype (gameAb n).boundary
  rw [probAb_def, probAB_def]
  have hEq : {x : (gameAb n).boundary → Bool | (gameAb n).booleanFn x = true} =
      {x | (gameAB n).booleanFn (x ∘ ell2Boundary n) = true} := by
    ext x; simp [booleanFn_Ab_eq_AB_comp_ell2]
  rw [hEq]
  refine prob_comp_le_of_card_image_minOneSets (gameAB n).booleanFn_monotone (ell2Boundary n)
    (fun A hA ↦ ?_) (Set.projIcc 0 1 zero_le_one p)
  have hAStrat : A ∈ (gameAB n).stratOneSets :=
    GameGraph.minOneSets_subset_stratOneSets (gameAB n) hA
  obtain ⟨σ₂, rfl⟩ := ((gameAB n).mem_stratOneSets_iff).mp hAStrat
  refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ hEll ↦ ?_
  have hFst : ((gameABBoundaryEquiv n v₁).1 : List (Fin 2)) = (gameABBoundaryEquiv n v₂).1 := by
    have hV : (ell2Boundary n v₁).1.1 = (ell2Boundary n v₂).1.1 := congrArg (fun u ↦ u.1.1) hEll
    have hF : (ell2Vert v₁.1.1).1.1 = (ell2Vert v₂.1.1).1.1 := congrArg (fun u ↦ u.1.1) hV
    simpa [ell2Vert] using hF
  have hEqFst : (gameABBoundaryEquiv n v₁).1 = (gameABBoundaryEquiv n v₂).1 :=
    Subtype.ext hFst
  have hUniq := existsUnique_bob_of_stratOneSet_gameAB n σ₂ (gameABBoundaryEquiv n v₁).1
  have hMem1 : (gameABBoundaryEquiv n).symm ((gameABBoundaryEquiv n v₁).1,
      (gameABBoundaryEquiv n v₁).2) ∈ (gameAB n).stratOneSet σ₂ := by
    simpa using hv₁
  have hMem2 : (gameABBoundaryEquiv n).symm ((gameABBoundaryEquiv n v₁).1,
      (gameABBoundaryEquiv n v₂).2) ∈ (gameAB n).stratOneSet σ₂ := by
    rw [hEqFst]; simpa using hv₂
  have hSnd : (gameABBoundaryEquiv n v₁).2 = (gameABBoundaryEquiv n v₂).2 :=
    hUniq.unique hMem1 hMem2
  exact (gameABBoundaryEquiv n).injective (Prod.ext hEqFst hSnd)

/-- **Comparison with the game on a tree** (`minmax.tex`, Proposition `P:treecomp`, part 2):
$P^{\rm AB}_n(p) \le P^{\rm aB}_n(p)$ for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem probAB_le_probaB (n : ℕ) (p : ℝ) : probAB n p ≤ probaB n p := by
  classical
  have := (gameAB n).finite_boundary
  have := (gameaB n).finite_boundary
  cases nonempty_fintype (gameaB n).boundary
  rw [probAB_def, probaB_def]
  have hEq : {x : (gameaB n).boundary → Bool | (gameaB n).booleanFn x = true} =
      {x | (gameAB n).booleanFn (x ∘ ell1Boundary n) = true} := by
    ext x; simp [booleanFn_aB_eq_AB_comp_ell1]
  rw [hEq]
  refine prob_le_comp_of_card_image_minZeroSets (gameAB n).booleanFn_monotone (ell1Boundary n)
    (fun Z hZ ↦ ?_) (Set.projIcc 0 1 zero_le_one p)
  have hZStrat : Z ∈ (gameAB n).stratZeroSets :=
    GameGraph.minZeroSets_subset_stratZeroSets (gameAB n) hZ
  obtain ⟨σ₁, rfl⟩ := ((gameAB n).mem_stratZeroSets_iff).mp hZStrat
  refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ hEll ↦ ?_
  have hSnd : ((gameABBoundaryEquiv n v₁).2 : List (Fin 2)) = (gameABBoundaryEquiv n v₂).2 := by
    have hV : (ell1Boundary n v₁).1.1 = (ell1Boundary n v₂).1.1 := congrArg (fun u ↦ u.1.1) hEll
    have hS : (ell1Vert v₁.1.1).1.2 = (ell1Vert v₂.1.1).1.2 := congrArg (fun u ↦ u.1.2) hV
    simpa [ell1Vert] using hS
  have hEqSnd : (gameABBoundaryEquiv n v₁).2 = (gameABBoundaryEquiv n v₂).2 :=
    Subtype.ext hSnd
  have hUniq := existsUnique_alice_of_stratZeroSet_gameAB n σ₁ (gameABBoundaryEquiv n v₁).2
  have hMem1 : (gameABBoundaryEquiv n).symm ((gameABBoundaryEquiv n v₁).1,
      (gameABBoundaryEquiv n v₁).2) ∈ (gameAB n).stratZeroSet σ₁ := by
    simpa using hv₁
  have hMem2 : (gameABBoundaryEquiv n).symm ((gameABBoundaryEquiv n v₂).1,
      (gameABBoundaryEquiv n v₁).2) ∈ (gameAB n).stratZeroSet σ₁ := by
    rw [hEqSnd]; simpa using hv₂
  have hFst : (gameABBoundaryEquiv n v₁).1 = (gameABBoundaryEquiv n v₂).1 :=
    hUniq.unique hMem1 hMem2
  exact (gameABBoundaryEquiv n).injective (Prod.ext hFst hEqSnd)

end ComparisonMain

end Papers.arxiv_2409_02660

