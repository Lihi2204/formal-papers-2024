module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_09617.Stability

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Balanced Graph Parameters and Edge-Critical Partitions

Formalization of vertex cloning (`cloneVertex`), real-valued minimum part size predicates for
complete multipartite graphs, Definition 4.1 (`IsBalancedForWithExp`, `IsBalancedFor`,
`IsBalancedForNonneg`), Definition 4.2 (`GraphPartition.IsEdgeCritical`), Proposition 4.6
(`\label{prop4.5}`, `isEdgeCritical_rainbowPartition`), and shared edit-distance / embedding helper
lemmas from Section 4 of Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya,
*On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 297–317 and 366–377), proved under standard Lean
axioms.

## Main declarations

- **Vertex cloning (`Papers.«arxiv-2410.09617»`)**: `cloneVertex`, `cloneVertex_def`,
  `cloneVertex_adj_some_some`, `cloneVertex_adj_none_some`, `cloneVertex_adj_some_none`,
  `cloneVertex_adj_none_none`, `instDecidableRelCloneVertexAdj`, `cloneVertex_bot`,
  `cloneVertex_congr`, `card_edgeFinset_cloneVertex`.
- **Real minimum part size**: `IsCompleteMultipartiteWithRealMinPart`,
  `isCompleteMultipartiteWithRealMinPart_def`, `isCompleteMultipartiteWithRealMinPart_iff_ceil`,
  `IsCompleteMultipartiteWithRealMinPart.isCompleteMultipartiteWithParts`,
  `IsCompleteMultipartiteWithRealMinPart.mono`, `isCompleteMultipartiteWithRealMinPart_congr`,
  `isCompleteMultipartiteWithRealMinPart_comap_top`, `isCompleteMultipartiteWithMinPart_one_bot`,
  `isCompleteMultipartiteWithMinPart_of_realMinPart`.
- **Definition 4.1 (balanced parameters)**: `GraphParameter.IsBalancedForWithExp`,
  `GraphParameter.isBalancedForWithExp_def`, `GraphParameter.IsBalancedFor`,
  `GraphParameter.isBalancedFor_def`, `GraphParameter.IsBalancedForNonneg`,
  `GraphParameter.isBalancedForNonneg_def`, `GraphParameter.IsBalancedFor.isBalancedForNonneg`.
- **Definition 4.2 & Proposition 4.6**: `GraphPartition.IsEdgeCritical`,
  `GraphPartition.isEdgeCritical_def`, `isEdgeCritical_rainbowPartition`.
- **Edit-distance & Turán-plus helpers**: `exists_lipschitz_editDist_of_isBalancedForWithExp`,
  `editDist_le_card_of_le`, `card_le_editDist_of_le`, `editDist_sup_fromEdgeSet_of_le`,
  `editDist_inf_add`, `eq_of_le_of_editDist_eq_zero`, `editDist_le_card`, `card_le_editDist`,
  `sum_filter_le_two_mul_card_sym2`, `pairInsertEmb`, `pairInsertEmb_zero`, `pairInsertEmb_one`,
  `pairInsertEmb_mem`, `eq_bot_of_turanGraphPlus_one_free`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 301–309 (`Definition 4.1`): `cloneVertex`, `GraphParameter.IsBalancedForWithExp`,
  `GraphParameter.IsBalancedFor`, `GraphParameter.IsBalancedForNonneg`.
- Lines 312–314 (`Definition 4.2`): `GraphPartition.IsEdgeCritical`.
- Lines 366–377 (`Proposition 4.6` `\label{prop4.5}`): `isEdgeCritical_rainbowPartition`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Finset SimpleGraph

/-! ### 1. Concrete Graph Perturbations (`cloneVertex`) -/

section CloneVertex

/-- Adding a new vertex (`none : Option V`) to `G` and joining it to all neighbors of `v : V`. -/
@[expose] def cloneVertex {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x y | none, some y => G.Adj v y
    | some x, none => G.Adj x v | none, none => False
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | x) h <;> first | exact h | exact G.loopless.irrefl x h⟩

/-- Unfolding lemma for `cloneVertex`. -/
lemma cloneVertex_def {V : Type*} (G : SimpleGraph V) (v : V) :
    cloneVertex G v =
      { Adj := fun a b ↦ match a, b with
          | some x, some y => G.Adj x y | none, some y => G.Adj v y
          | some x, none => G.Adj x v | none, none => False
        symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by rintro (_ | x) h <;> first | exact h | exact G.loopless.irrefl x h⟩ } :=
  rfl

/-- Adjacency between original vertices in `cloneVertex G v`. -/
@[simp, grind =]
theorem cloneVertex_adj_some_some {V : Type*} (G : SimpleGraph V) (v x y : V) :
    (cloneVertex G v).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency between the cloned vertex `none` and `some y` in `cloneVertex G v`. -/
@[simp, grind =]
theorem cloneVertex_adj_none_some {V : Type*} (G : SimpleGraph V) (v y : V) :
    (cloneVertex G v).Adj none (some y) ↔ G.Adj v y := Iff.rfl

/-- Adjacency between `some x` and the cloned vertex `none` in `cloneVertex G v`. -/
@[simp, grind =]
theorem cloneVertex_adj_some_none {V : Type*} (G : SimpleGraph V) (v x : V) :
    (cloneVertex G v).Adj (some x) none ↔ G.Adj x v := Iff.rfl

/-- The cloned vertex `none` is not adjacent to itself in `cloneVertex G v`. -/
theorem cloneVertex_adj_none_none {V : Type*} (G : SimpleGraph V) (v : V) :
    ¬ (cloneVertex G v).Adj none none := id

/-- Decidable adjacency instance for `cloneVertex G v`. -/
instance instDecidableRelCloneVertexAdj {V : Type*} (G : SimpleGraph V) (v : V)
    [DecidableRel G.Adj] : DecidableRel (cloneVertex G v).Adj
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (G.Adj v y))
  | some x, none => inferInstanceAs (Decidable (G.Adj x v))
  | some x, some y => inferInstanceAs (Decidable (G.Adj x y))

/-- Cloning any vertex of the empty graph `⊥` yields the empty graph `⊥` on `Option V`. -/
@[simp]
theorem cloneVertex_bot (V : Type*) (v : V) :
    cloneVertex (⊥ : SimpleGraph V) v = (⊥ : SimpleGraph (Option V)) := by
  ext (_ | x) (_ | y) <;> simp

/-- Graph isomorphism invariance of `cloneVertex`. -/
def cloneVertex_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (v : V₁) : cloneVertex G₁ v ≃g cloneVertex G₂ (e v) where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := by rintro (_ | x) (_ | y) <;> simp [e.map_rel_iff]

/-- Cloning `v` increases the edge count by `G.degree v`. -/
theorem card_edgeFinset_cloneVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(cloneVertex G v).edgeFinset = #G.edgeFinset + G.degree v := by
  classical
  have hnone : (cloneVertex G v).degree none = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      show (cloneVertex G v).neighborFinset none =
        (G.neighborFinset v).map ⟨Option.some, Option.some_injective V⟩ by
          ext (_ | y) <;> simp [mem_neighborFinset], Finset.card_map]
  have hsome : ∀ x : V,
      (cloneVertex G v).degree (some x) = G.degree x + if G.Adj v x then 1 else 0 := fun x ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    let S₁ := (G.neighborFinset x).map ⟨Option.some, Option.some_injective V⟩
    let S₂ : Finset (Option V) := if G.Adj v x then {none} else ∅
    have hnf : (cloneVertex G v).neighborFinset (some x) = S₁ ∪ S₂ := by
      ext (_ | y) <;> dsimp [S₁, S₂] <;> split_ifs <;> simp_all [mem_neighborFinset, adj_comm]
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩; dsimp [S₂]; split_ifs <;> simp
    rw [hnf, Finset.card_union_of_disjoint hdisj]; dsimp [S₁, S₂]; split_ifs <;> simp
  have hadj : (∑ x : V, if G.Adj v x then 1 else 0) = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]; congr 1; ext x
    simp [mem_neighborFinset]
  have h2 := (cloneVertex G v).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, hnone] at h2
  simp_rw [hsome, Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges, hadj] at h2; omega

end CloneVertex

/-! ### 2. Real Minimum Part Size and Definition 4.1: Balanced Graph Parameters -/

section BalancedParameters

/-- A graph `G` is **complete `r`-partite with real minimum part size `B`** if it is isomorphic to
a `completeMultipartiteGraph` over `Fin r` whose parts are finite and each of size at least `B`. -/
def IsCompleteMultipartiteWithRealMinPart (r : ℕ) (B : ℝ) {W : Type*} (G : SimpleGraph W) :
    Prop :=
  ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
    (∀ i, B ≤ (Fintype.card (V i) : ℝ)) ∧ Nonempty (G ≃g completeMultipartiteGraph V)

/-- Defining equivalence for `IsCompleteMultipartiteWithRealMinPart`. -/
lemma isCompleteMultipartiteWithRealMinPart_def (r : ℕ) (B : ℝ) {W : Type*} (G : SimpleGraph W) :
    IsCompleteMultipartiteWithRealMinPart r B G ↔
      ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
        (∀ i, B ≤ (Fintype.card (V i) : ℝ)) ∧ Nonempty (G ≃g completeMultipartiteGraph V) :=
  Iff.rfl

/-- Equivalence between `IsCompleteMultipartiteWithRealMinPart r B G` and
`IsCompleteMultipartiteWithMinPart r ⌈B⌉₊ G`. -/
theorem isCompleteMultipartiteWithRealMinPart_iff_ceil (r : ℕ) (B : ℝ) {W : Type*}
    (G : SimpleGraph W) :
    IsCompleteMultipartiteWithRealMinPart r B G ↔ IsCompleteMultipartiteWithMinPart r ⌈B⌉₊ G := by
  simp only [isCompleteMultipartiteWithRealMinPart_def, isCompleteMultipartiteWithMinPart_def,
    Nat.ceil_le]

/-- Forgetful projection from `IsCompleteMultipartiteWithRealMinPart` to
`IsCompleteMultipartiteWithParts`. -/
lemma IsCompleteMultipartiteWithRealMinPart.isCompleteMultipartiteWithParts {r : ℕ} {B : ℝ}
    {W : Type*} {G : SimpleGraph W} (h : IsCompleteMultipartiteWithRealMinPart r B G) :
    IsCompleteMultipartiteWithParts r G :=
  let ⟨V, _, _, e⟩ := h; ⟨V, inferInstance, e⟩

/-- Downward monotonicity of `IsCompleteMultipartiteWithRealMinPart` in the threshold `B`. -/
lemma IsCompleteMultipartiteWithRealMinPart.mono {r : ℕ} {B B' : ℝ} {W : Type*}
    {G : SimpleGraph W} (h : IsCompleteMultipartiteWithRealMinPart r B G) (hB : B' ≤ B) :
    IsCompleteMultipartiteWithRealMinPart r B' G :=
  let ⟨V, _, hcard, e⟩ := h; ⟨V, inferInstance, fun i ↦ hB.trans (hcard i), e⟩

/-- Isomorphism invariance of `IsCompleteMultipartiteWithRealMinPart`. -/
lemma isCompleteMultipartiteWithRealMinPart_congr {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) (r : ℕ) (B : ℝ) :
    IsCompleteMultipartiteWithRealMinPart r B G₁ ↔
      IsCompleteMultipartiteWithRealMinPart r B G₂ := by
  simp only [isCompleteMultipartiteWithRealMinPart_iff_ceil,
    isCompleteMultipartiteWithMinPart_congr e]

/-- Complete `ℓ`-partite comap of `⊤ : SimpleGraph (Fin ℓ)` has real minimum part size `B` when
every color class has cardinality at least `B`. -/
lemma isCompleteMultipartiteWithRealMinPart_comap_top {n ℓ : ℕ} {B : ℝ}
    (f : Fin n → Fin ℓ) (hcard : ∀ i : Fin ℓ, B ≤ (#(univ.filter (fun v ↦ f v = i)) : ℝ)) :
    IsCompleteMultipartiteWithRealMinPart ℓ B ((⊤ : SimpleGraph (Fin ℓ)).comap f) :=
  ⟨fun i ↦ {v : Fin n // f v = i}, fun _ ↦ inferInstance,
    fun i ↦ by rw [Fintype.card_subtype]; exact hcard i,
    ⟨(Equiv.sigmaFiberEquiv f).symm, fun {_ _} ↦ by simp only [comap_adj, top_adj, ne_eq]; rfl⟩⟩

/-- Every empty graph `⊥` on `Fin n` with `m ≤ n` is complete `1`-partite with minimum part
size `m`. -/
lemma isCompleteMultipartiteWithMinPart_one_bot {m n : ℕ} (hmn : m ≤ n) :
    IsCompleteMultipartiteWithMinPart 1 m (⊥ : SimpleGraph (Fin n)) :=
  ⟨fun _ ↦ Fin n, fun _ ↦ inferInstance, fun _ ↦ by simpa using hmn,
    ⟨⟨⟨fun x ↦ ⟨0, x⟩, fun y ↦ y.2, fun _ ↦ rfl, fun ⟨i, _⟩ ↦ by fin_cases i; rfl⟩,
      fun {_ _} ↦ by simp⟩⟩⟩

/-- Converts linear real minimum part size `ε * n` into an integer threshold `m` for large `n`. -/
lemma isCompleteMultipartiteWithMinPart_of_realMinPart {r m n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn : (m : ℝ) / ε ≤ (n : ℝ)) {G : SimpleGraph (Fin n)}
    (hG : IsCompleteMultipartiteWithRealMinPart r (ε * (n : ℝ)) G) :
    IsCompleteMultipartiteWithMinPart r m G := by
  have hm : (m : ℝ) ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).mp hn]
  exact ((isCompleteMultipartiteWithRealMinPart_iff_ceil r (ε * (n : ℝ)) G).mp hG).mono
    (Nat.cast_le.mp (hm.trans (Nat.le_ceil _)))

/-- **Definition 4.1 (with explicit exponent `a`)**: a `GraphParameter` `h` is balanced for `k`
with exponent `a : ℝ` if `1 ≤ k` and the four asymptotic edge/vertex perturbation conditions
(a)–(d) hold with exponent `a`. -/
def GraphParameter.IsBalancedForWithExp (h : GraphParameter) (k : ℕ) (a : ℝ) : Prop :=
  1 ≤ k ∧
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (u v : Fin n),
    u ≠ v → ¬ G.Adj u v →
      |h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G| ≤ C₁ * (n : ℝ) ^ a) ∧
  (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (v : Fin n),
    |h (cloneVertex G v) - h G| ≤ C₂ * (n : ℝ) ^ (a + 1)) ∧
  (∀ c : ℝ, 0 < c → ∃ (c₃ C₃ : ℝ) (n₀ : ℕ), 0 < c₃ ∧ c₃ ≤ C₃ ∧
    ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      IsCompleteMultipartiteWithRealMinPart (k - 1) (c * (n : ℝ)) G →
        (∀ u v : Fin n, u ≠ v → ¬ G.Adj u v →
          c₃ * (n : ℝ) ^ a ≤ h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G ∧
            h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G ≤ C₃ * (n : ℝ) ^ a) ∧
        (∀ v : Fin n,
          c₃ * (n : ℝ) ^ (a + 1) ≤ h (cloneVertex G v) - h G ∧
            h (cloneVertex G v) - h G ≤ C₃ * (n : ℝ) ^ (a + 1))) ∧
  (∀ c : ℝ, 0 < c → ∃ (c₄ C₄ : ℝ) (n₀ : ℕ), 0 < c₄ ∧ c₄ ≤ C₄ ∧
    ∀ n ≥ n₀, ∀ (G G' : SimpleGraph (Fin n)),
      IsCompleteMultipartiteWithRealMinPart (k - 1) (c * (n : ℝ)) G → G' ≤ G →
        c₄ * (editDist G G' : ℝ) * (n : ℝ) ^ a ≤ h G - h G' ∧
          h G - h G' ≤ C₄ * (editDist G G' : ℝ) * (n : ℝ) ^ a)

/-- Defining equivalence for `GraphParameter.IsBalancedForWithExp`. -/
lemma GraphParameter.isBalancedForWithExp_def (h : GraphParameter) (k : ℕ) (a : ℝ) :
    h.IsBalancedForWithExp k a ↔
      1 ≤ k ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (u v : Fin n),
        u ≠ v → ¬ G.Adj u v →
          |h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G| ≤ C₁ * (n : ℝ) ^ a) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (v : Fin n),
        |h (cloneVertex G v) - h G| ≤ C₂ * (n : ℝ) ^ (a + 1)) ∧
      (∀ c : ℝ, 0 < c → ∃ (c₃ C₃ : ℝ) (n₀ : ℕ), 0 < c₃ ∧ c₃ ≤ C₃ ∧
        ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
          IsCompleteMultipartiteWithRealMinPart (k - 1) (c * (n : ℝ)) G →
            (∀ u v : Fin n, u ≠ v → ¬ G.Adj u v →
              c₃ * (n : ℝ) ^ a ≤ h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G ∧
                h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G ≤ C₃ * (n : ℝ) ^ a) ∧
            (∀ v : Fin n,
              c₃ * (n : ℝ) ^ (a + 1) ≤ h (cloneVertex G v) - h G ∧
                h (cloneVertex G v) - h G ≤ C₃ * (n : ℝ) ^ (a + 1))) ∧
      (∀ c : ℝ, 0 < c → ∃ (c₄ C₄ : ℝ) (n₀ : ℕ), 0 < c₄ ∧ c₄ ≤ C₄ ∧
        ∀ n ≥ n₀, ∀ (G G' : SimpleGraph (Fin n)),
          IsCompleteMultipartiteWithRealMinPart (k - 1) (c * (n : ℝ)) G → G' ≤ G →
            c₄ * (editDist G G' : ℝ) * (n : ℝ) ^ a ≤ h G - h G' ∧
              h G - h G' ≤ C₄ * (editDist G G' : ℝ) * (n : ℝ) ^ a) := Iff.rfl

/-- **Definition 4.1 (`a > 0`)**: a `GraphParameter` `h` is **balanced** for `k` if there exists
`a > 0` such that `h.IsBalancedForWithExp k a`. -/
def GraphParameter.IsBalancedFor (h : GraphParameter) (k : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ h.IsBalancedForWithExp k a

/-- Defining equivalence for `GraphParameter.IsBalancedFor`. -/
lemma GraphParameter.isBalancedFor_def (h : GraphParameter) (k : ℕ) :
    h.IsBalancedFor k ↔ ∃ a : ℝ, 0 < a ∧ h.IsBalancedForWithExp k a := Iff.rfl

/-- **Definition 4.1 (`a ≥ 0`)**: non-negative-exponent balancedness, encompassing edge counting
(`a = 0`) alongside strictly positive exponents (`a > 0`). -/
def GraphParameter.IsBalancedForNonneg (h : GraphParameter) (k : ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ h.IsBalancedForWithExp k a

/-- Defining equivalence for `GraphParameter.IsBalancedForNonneg`. -/
lemma GraphParameter.isBalancedForNonneg_def (h : GraphParameter) (k : ℕ) :
    h.IsBalancedForNonneg k ↔ ∃ a : ℝ, 0 ≤ a ∧ h.IsBalancedForWithExp k a := Iff.rfl

/-- Every `IsBalancedFor` parameter (`a > 0`) satisfies `IsBalancedForNonneg` (`a ≥ 0`). -/
theorem GraphParameter.IsBalancedFor.isBalancedForNonneg {h : GraphParameter} {k : ℕ}
    (hBal : h.IsBalancedFor k) : h.IsBalancedForNonneg k :=
  let ⟨a, ha, hExp⟩ := hBal; ⟨a, ha.le, hExp⟩

end BalancedParameters

/-! ### 3. Definition 4.2 and Proposition 4.6: Edge-Critical Partitions -/

section EdgeCriticalPartitions

/-- **Definition 4.2**: a `GraphPartition` `P` is **edge-critical** with abstract chromatic number
`k` if `P` is Turán-suitable with `P.abstractChromaticNumber = k` and for sufficiently large `n`,
no finite allowed graph contains `turanGraphPlus n (k - 1)`. -/
def GraphPartition.IsEdgeCritical (P : GraphPartition) (k : ℕ) : Prop :=
  P.IsSuitable ∧ P.abstractChromaticNumber = (k : ℕ∞) ∧
    ∀ᶠ n in atTop, ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
      P.allowed G → (turanGraphPlus n (k - 1)).Free G

/-- Defining equivalence for `GraphPartition.IsEdgeCritical`. -/
lemma GraphPartition.isEdgeCritical_def (P : GraphPartition) (k : ℕ) :
    P.IsEdgeCritical k ↔
      P.IsSuitable ∧ P.abstractChromaticNumber = (k : ℕ∞) ∧
        ∀ᶠ n in atTop, ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
          P.allowed G → (turanGraphPlus n (k - 1)).Free G := Iff.rfl

private lemma unbalancedMultipartiteGraph_isContained_turanGraph {k t m n : ℕ}
    (hk : 1 ≤ k) (htm : t ≤ m) (hkm : k * m ≤ n) :
    unbalancedMultipartiteGraph k t m ⊑ turanGraph n k := by
  have hlt : ∀ x : Σ i : Fin k, Fin (if i.1 = 0 then t else m), x.2.1 * k + x.1.1 < n := by
    rintro ⟨i, j⟩
    have hj : j.1 < m := by have := j.2; split_ifs at this <;> omega
    calc j.1 * k + i.1 < (j.1 + 1) * k := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ m * k := Nat.mul_le_mul_right k hj
      _ ≤ n := Nat.mul_comm m k ▸ hkm
  let f : (Σ i : Fin k, Fin (if i.1 = 0 then t else m)) → Fin n :=
    fun x ↦ ⟨x.2.1 * k + x.1.1, hlt x⟩
  have hmod : ∀ x, (f x).1 % k = x.1.1 := fun x ↦ by
    dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.1.2]
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ ?_⟩⟩
  · rw [turanGraph_adj, hmod x, hmod y]; exact Fin.val_injective.ne hxy
  · rcases x with ⟨i₁, j₁⟩; rcases y with ⟨i₂, j₂⟩
    have hval : j₁.1 * k + i₁.1 = j₂.1 * k + i₂.1 := congrArg Fin.val heq
    have hi : i₁ = i₂ := Fin.ext (by
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] using
        congrArg (· % k) hval)
    subst hi
    exact congrArg (Sigma.mk i₁) (Fin.ext (Nat.mul_right_cancel hk (Nat.add_right_cancel hval)))

/-- **Proposition 4.6 (`\label{prop4.5}`)**: for any finite `k`-chromatic graph `F` with a
color-critical edge (`F.IsEdgeCritical`), the rainbow Turán partition `rainbowPartition F` is an
edge-critical partition with abstract chromatic number `k`. -/
theorem isEdgeCritical_rainbowPartition {W : Type*} [Finite W] (F : SimpleGraph W) {k : ℕ}
    (hχ : F.chromaticNumber = (k : ℕ∞)) (hcrit : F.IsEdgeCritical) :
    (rainbowPartition F).IsEdgeCritical k := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨u₀, v₀, huv₀⟩ := hcrit.exists_adj
  have : Nonempty W := ⟨u₀⟩
  have hk2 : 2 ≤ k := by
    have h2 : (2 : ℕ∞) ≤ F.chromaticNumber := two_le_chromaticNumber_of_adj huv₀
    rw [hχ] at h2; exact_mod_cast h2
  have hnot_col : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hχ]
    exact fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)
  let t := minColorClassCard F
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_hasRainbowCopy_unbalancedMultipartiteGraph F hχ rfl)
  let m₀ := max N₀ t
  have hSuitAt : (rainbowPartition F).IsSuitableAt k := by
    refine ⟨by omega, eventually_atTop.mpr ⟨0, fun _ _ _ _ G ⟨Vp, _, _, ⟨e⟩⟩ ↦ ?_⟩,
      eventually_atTop.mpr ⟨k * m₀, fun n hn _ _ G hG hcont ↦ ?_⟩⟩
    · rw [rainbowPartition_allowed]
      exact admitsRainbowFreeProperEdgeColoring_of_free ((free_congr .refl e).mpr
        (free_of_colorable hnot_col (by simpa using completeMultipartiteGraph.colorable Vp)))
    · obtain ⟨α, c, hc_p, hc_nr⟩ := hG.of_isContained
        ((unbalancedMultipartiteGraph_isContained_turanGraph (by omega)
          (le_max_right N₀ t) hn).trans hcont)
      exact hc_nr (hN₀ m₀ (le_max_left N₀ t) c hc_p)
  refine ⟨Or.inr ⟨k, hSuitAt⟩, hSuitAt.abstractChromaticNumber_eq, ?_⟩
  filter_upwards [eventually_hasRainbowCopy_turanGraphPlus_of_isEdgeCritical F hχ hcrit]
    with n hn _ _ G hG hcont
  obtain ⟨α, c, hc_p, hc_nr⟩ := hG.of_isContained hcont
  exact hc_nr (hn c hc_p)

end EdgeCriticalPartitions

/-! ### 4. Shared Edit-Distance and Turán-Plus Embedding Helpers -/

section ExactnessSupport

/-- Upper bound on `editDist G H` for `H ≤ G` from a covering finset `S` of differing pairs. -/
lemma editDist_le_card_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hle : H ≤ G) {S : Finset (Sym2 V)}
    (hsub : ∀ x y : V, G.Adj x y → ¬ H.Adj x y → s(x, y) ∈ S) : editDist G H ≤ #S := by
  classical
  rw [editDist_eq_card_sdiff_of_le hle]
  refine Finset.card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he; exact hsub x y he.1 he.2

/-- Lower bound on `editDist G H` for `H ≤ G` from a subset `S` of edges in `G \ H`. -/
lemma card_le_editDist_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hle : H ≤ G) {S : Finset (Sym2 V)}
    (hsub : ∀ e ∈ S, e ∈ G.edgeSet ∧ e ∉ H.edgeSet) : #S ≤ editDist G H := by
  classical
  rw [editDist_eq_card_sdiff_of_le hle]
  exact Finset.card_le_card fun e he ↦ Finset.mem_sdiff.mpr
    ⟨mem_edgeFinset.mpr (hsub e he).1, mt mem_edgeFinset.mp (hsub e he).2⟩

/-- Adding one edge of `G \ H` to `H ≤ G` decreases `editDist G H` by `1`. -/
lemma editDist_sup_fromEdgeSet_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} {u v : V} (hle : H ≤ G) (hG : G.Adj u v) (hnH : ¬ H.Adj u v) :
    editDist G (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) + 1 = editDist G H := by
  classical
  have hH'_le : H ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := sup_le hle fun a b hab ↦ by
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hG; exact hG.symm]
  have hmem : s(u, v) ∈ G.edgeFinset \ H.edgeFinset :=
    Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hG, mt mem_edgeFinset.mp hnH⟩
  rw [editDist_eq_card_sdiff_of_le hH'_le, editDist_eq_card_sdiff_of_le hle,
    ← Finset.card_erase_add_one hmem]
  congr 2; ext x; induction x using Sym2.ind with | _ a b =>
  simp only [Finset.mem_sdiff, Finset.mem_erase, mem_edgeFinset, mem_edgeSet, sup_adj,
    fromEdgeSet_adj, Set.mem_singleton_iff]
  exact ⟨fun ⟨hGa, hnot⟩ ↦ ⟨fun h ↦ hnot (Or.inr ⟨h, G.ne_of_adj hGa⟩), hGa,
    fun hHa ↦ hnot (Or.inl hHa)⟩,
    fun ⟨hne, hGa, hnHa⟩ ↦ ⟨hGa, fun h ↦ h.elim hnHa fun hh ↦ hne hh.1⟩⟩

/-- Splitting `editDist G H` along the intersection graph `G ⊓ H`. -/
lemma editDist_inf_add {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    editDist G (G ⊓ H) + editDist H (G ⊓ H) = editDist G H := by
  classical
  rw [editDist_eq_card_sdiff_of_le inf_le_left, editDist_eq_card_sdiff_of_le inf_le_right,
    editDist_def, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  congr 2 <;> (ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, inf_adj]; tauto)

/-- Two comparable graphs `H ≤ G` at edit distance `0` are equal. -/
lemma eq_of_le_of_editDist_eq_zero {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hle : H ≤ G) (hed : editDist G H = 0) : G = H := by
  classical
  rw [editDist_eq_card_sdiff_of_le hle] at hed
  have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hed)
  ext u v; refine ⟨fun huv ↦ ?_, fun huv ↦ hle huv⟩
  rw [← mem_edgeSet, ← mem_edgeFinset]; exact hsub (by rwa [mem_edgeFinset, mem_edgeSet])

private lemma abs_sub_le_of_le_of_single_edge {h : GraphParameter} {n : ℕ} {B : ℝ}
    (hsing : ∀ (G : SimpleGraph (Fin n)) (u v : Fin n), u ≠ v → ¬ G.Adj u v →
      |h (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) - h G| ≤ B) :
    ∀ (m : ℕ) (G H : SimpleGraph (Fin n)),
      H ≤ G → editDist G H = m → |h G - h H| ≤ (m : ℝ) * B
  | 0, G, H, hle, hcard => by rw [eq_of_le_of_editDist_eq_zero hle hcard]; simp
  | m + 1, G, H, hle, hcard => by
    classical
    have hcs : #(G.edgeFinset \ H.edgeFinset) = m + 1 := by
      rwa [← editDist_eq_card_sdiff_of_le hle]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(G.edgeFinset \ H.edgeFinset))
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet] at he
    let H' : SimpleGraph (Fin n) := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hH'_le : H' ≤ G := sup_le hle fun a b hab ↦ by
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he.1; exact he.1.symm]
    have hcard' : editDist G H' = m := by
      have := editDist_sup_fromEdgeSet_of_le hle he.1 he.2
      change editDist G H' + 1 = editDist G H at this; omega
    have h1 := abs_sub_le_of_le_of_single_edge hsing m G H' hH'_le hcard'
    have h2 := hsing H u v (G.ne_of_adj he.1) he.2
    have htri : |h G - h H| ≤ |h G - h H'| + |h H' - h H| := by
      simpa [sub_add_sub_cancel] using abs_add_le (h G - h H') (h H' - h H)
    push_cast; linarith

/-- Global edit-distance Lipschitz bound derived from condition (a) of `IsBalancedForWithExp`. -/
lemma exists_lipschitz_editDist_of_isBalancedForWithExp {h : GraphParameter} {k : ℕ}
    {a : ℝ} (hBal : h.IsBalancedForWithExp k a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop, ∀ G H : SimpleGraph (Fin n),
      |h G - h H| ≤ C₁ * (editDist G H : ℝ) * (n : ℝ) ^ a := by
  obtain ⟨C₁, hC₁, ha_ev⟩ := (GraphParameter.isBalancedForWithExp_def h k a).mp hBal |>.2.1
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [ha_ev] with n hsing G H
  let M := G ⊓ H
  have hGM := abs_sub_le_of_le_of_single_edge hsing (editDist G M) G M inf_le_left rfl
  have hHM := abs_sub_le_of_le_of_single_edge hsing (editDist H M) H M inf_le_right rfl
  have hcast : (editDist G M : ℝ) + (editDist H M : ℝ) = (editDist G H : ℝ) := by
    exact_mod_cast editDist_inf_add G H
  have htri : |h G - h H| ≤ |h G - h M| + |h H - h M| := by
    simpa [sub_add_sub_cancel, abs_sub_comm (h M) (h H)] using abs_add_le (h G - h M) (h M - h H)
  calc |h G - h H| ≤ ((editDist G M : ℝ) + (editDist H M : ℝ)) * (C₁ * (n : ℝ) ^ a) := by linarith
    _ = C₁ * (editDist G H : ℝ) * (n : ℝ) ^ a := by rw [hcast]; ring

/-- Upper bound on `editDist G H` from a covering finset `S` of symmetric-difference pairs. -/
lemma editDist_le_card {V : Type*} [Fintype V] {G H : SimpleGraph V} {S : Finset (Sym2 V)}
    (hsub : ∀ x y : V, ((G.Adj x y ∧ ¬ H.Adj x y) ∨ (H.Adj x y ∧ ¬ G.Adj x y)) → s(x, y) ∈ S) :
    editDist G H ≤ #S := by
  classical
  rw [editDist_def]; refine Finset.card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeFinset] at he; exact hsub x y he

/-- Lower bound on `editDist G H` from a subset `S` of edges in the symmetric difference. -/
lemma card_le_editDist {V : Type*} [Fintype V] {G H : SimpleGraph V} {S : Finset (Sym2 V)}
    (hsub : ∀ e ∈ S, (e ∈ G.edgeSet ∧ e ∉ H.edgeSet) ∨ (e ∈ H.edgeSet ∧ e ∉ G.edgeSet)) :
    #S ≤ editDist G H := by
  classical
  rw [editDist_def]
  exact Finset.card_le_card fun e he ↦ Finset.mem_symmDiff.mpr <| (hsub e he).imp
    (fun h ↦ ⟨mem_edgeFinset.mpr h.1, mt mem_edgeFinset.mp h.2⟩)
    (fun h ↦ ⟨mem_edgeFinset.mpr h.1, mt mem_edgeFinset.mp h.2⟩)

/-- Double-counting bound relating ordered pairs satisfying `R` to unordered `Sym2` pairs. -/
lemma sum_filter_le_two_mul_card_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] :
    (∑ v : V, #(univ.filter (R v))) ≤
      2 * #((univ.filter (fun xy : V × V ↦ R xy.1 xy.2)).image (fun xy ↦ s(xy.1, xy.2))) := by
  have hsum : (∑ v : V, #(univ.filter (R v))) = #(univ.filter (fun xy : V × V ↦ R xy.1 xy.2)) := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]; refine Finset.card_le_mul_card_image _ 2 fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  refine (Finset.card_le_card (t := {(a, b), (b, a)}) fun ⟨x, y⟩ hxy ↦ ?_).trans
    ((Finset.card_insert_le _ _).trans_eq (by simp))
  rcases Sym2.eq_iff.mp (Finset.mem_filter.mp hxy).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Embedding `Fin m ↪ Fin n` sending `0 ↦ u`, `1 ↦ v`, and `2..m-1` monotonically into `S`. -/
noncomputable def pairInsertEmb {n m : ℕ} {u v : Fin n} (huv : u ≠ v)
    {S : Finset (Fin n)} (huS : u ∉ S) (hvS : v ∉ S) (hcard : #S = m - 2) : Fin m ↪ Fin n :=
  ⟨fun p ↦ if hp0 : p.1 = 0 then u else if hp1 : p.1 = 1 then v
      else (S.orderEmbOfFin hcard) ⟨p.1 - 2, by omega⟩,
   fun p₁ p₂ heq ↦ by
     dsimp at heq; split_ifs at heq
     · exact Fin.ext (by omega)
     · exact absurd heq huv
     · exact absurd (heq ▸ Finset.orderEmbOfFin_mem S hcard _) huS
     · exact absurd heq.symm huv
     · exact Fin.ext (by omega)
     · exact absurd (heq ▸ Finset.orderEmbOfFin_mem S hcard _) hvS
     · exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S hcard _) huS
     · exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S hcard _) hvS
     · have hsub := congrArg Fin.val ((S.orderEmbOfFin hcard).injective heq)
       exact Fin.ext (by dsimp at hsub; omega)⟩

/-- Value of `pairInsertEmb` at index `0`. -/
lemma pairInsertEmb_zero {n m : ℕ} {u v : Fin n} (huv : u ≠ v) {S : Finset (Fin n)}
    (huS : u ∉ S) (hvS : v ∉ S) (hcard : #S = m - 2) {p : Fin m} (hp : p.1 = 0) :
    pairInsertEmb huv huS hvS hcard p = u := by
  change (if hp0 : p.1 = 0 then u else _) = u; simp [hp]

/-- Value of `pairInsertEmb` at index `1`. -/
lemma pairInsertEmb_one {n m : ℕ} {u v : Fin n} (huv : u ≠ v) {S : Finset (Fin n)}
    (huS : u ∉ S) (hvS : v ∉ S) (hcard : #S = m - 2) {p : Fin m} (hp : p.1 = 1) :
    pairInsertEmb huv huS hvS hcard p = v := by
  change (if hp0 : p.1 = 0 then u else if hp1 : p.1 = 1 then v else _) = v; simp [hp]

/-- Every image point of `pairInsertEmb` lies in `insert u (insert v S)`. -/
lemma pairInsertEmb_mem {n m : ℕ} {u v : Fin n} (huv : u ≠ v) {S : Finset (Fin n)}
    (huS : u ∉ S) (hvS : v ∉ S) (hcard : #S = m - 2) (p : Fin m) :
    pairInsertEmb huv huS hvS hcard p ∈ insert u (insert v S) := by
  change (if hp0 : p.1 = 0 then u else if hp1 : p.1 = 1 then v
    else (S.orderEmbOfFin hcard) ⟨p.1 - 2, _⟩) ∈ insert u (insert v S)
  split_ifs
  · exact Finset.mem_insert_self u _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v S)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S hcard _))

/-- A `(turanGraphPlus m 1)`-free graph on `n ≥ m ≥ 2` vertices is edgeless. -/
lemma eq_bot_of_turanGraphPlus_one_free {m n : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {G : SimpleGraph (Fin n)} (hfree : (turanGraphPlus m 1).Free G) : G = ⊥ := by
  classical
  by_contra hne
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin n, G.Adj u v := by
    by_contra hno; push Not at hno; exact hne (by ext a b; simp [hno a b])
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hR_card : m - 2 ≤ #(univ \ ({u, v} : Finset (Fin n))) := by
    have h1 := Finset.card_sdiff_add_card_inter (univ : Finset (Fin n)) {u, v}
    have : #((univ : Finset (Fin n)) ∩ {u, v}) ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_insert_le u {v}).trans_eq (by simp))
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hR_card
  have huS : u ∉ S := fun h ↦ by have := (Finset.mem_sdiff.mp (hS_sub h)).2; simp at this
  have hvS : v ∉ S := fun h ↦ by have := (Finset.mem_sdiff.mp (hS_sub h)).2; simp at this
  let f : Fin m ↪ Fin n := pairInsertEmb huv_ne huS hvS hS_card
  refine hfree ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, f.injective⟩⟩
  rw [turanGraphPlus_adj, turanGraph_adj] at hxy
  rcases hxy with htur | ⟨_, _, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · simp [Nat.mod_one] at htur
  · rwa [pairInsertEmb_zero huv_ne huS hvS hS_card hx, pairInsertEmb_one huv_ne huS hvS hS_card hy]
  · rwa [pairInsertEmb_zero huv_ne huS hvS hS_card hy,
      pairInsertEmb_one huv_ne huS hvS hS_card hx, adj_comm]

end ExactnessSupport

end Papers.arxiv_2410_09617
