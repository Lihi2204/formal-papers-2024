module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Separator
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

/-!
# Almost-Exact Hop-Distance Oracle for Geodesic Disk Intersection Graphs (Section 3)

Constructs the separator-tree hop-distance oracle of Aronov, de Berg, and Theocharous
(arXiv:2403.04905, Section 3) from `CliqueSeparatorTree` and proves **Theorem 3.1**:

- `DistanceOracle`: explicit recursive data structure storing at each internal node `(U, S, A, B)`
  the `|U| × |S|` table of induced hop-distances `hdist(v, C) = min_{u ∈ C} hdist_{G[U]}(v, u)`.
- `buildDistanceOracle`: constructs a `DistanceOracle` from any `CliqueSeparatorTree`.
- `oracleStorage`, `oracleQuery`, `oracleQuerySteps`: total table storage, recursive query
  evaluation, and query step count.
- **Theorem 3.1** (`theorem_3_1_distance_oracle`): for every `ε > 0`, there exist constants
  `C₁, C₂ > 0` (depending only on `ε`) such that every intersection graph of `n` geodesic disks in
  a well-behaved shortest-path metric admits a `DistanceOracle` using at most `C₁ * n^(7/4 + ε)`
  storage and answering every pair query `(i, j)` in at most `C₂ * n^(3/4 + ε)` steps with a value
  `d* : ℕ∞` satisfying `d* ≤ G.edist i j ∧ G.edist i j ≤ d* + 1`.

## Main definitions

- `subEdist`: induced hop-distance in `G.induce (U : Set V)` extended by `⊤` outside `U`.
- `DistanceOracle`, `buildDistanceOracle`: recursive distance oracle data structure and builder.
- `oracleStorage`, `oracleQuery`, `oracleQuerySteps`: storage, query evaluation, and query time.

## Main results

- `oracleQuery_approx`: exact additive-one accuracy `d* ≤ subEdist G U i j ≤ d* + 1`.
- `oracleStorage_le`: storage recurrence bound `O(n^{7/4 + ε})`.
- `oracleQuerySteps_le`: query-time recurrence bound `O(n^{3/4 + ε})`.
- `theorem_3_1_distance_oracle`: main theorem of Section 3.

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905, Section 3.
-/

namespace Papers.arxiv_2403_04905

public section

open SimpleGraph Set
open scoped BigOperators

section DistanceOracle

/-! ### 1. Induced Hop-Distance Helpers -/

/-- Induced hop-distance between `u, v : V` in `G.induce (U : Set V)`, returning `⊤` if either
endpoint lies outside `U`. -/
noncomputable def subEdist {V : Type*} (G : SimpleGraph V) (U : Finset V) (u v : V) : ℕ∞ :=
  @dite ℕ∞ (u ∈ U) (Classical.propDecidable _)
    (fun hu ↦ @dite ℕ∞ (v ∈ U) (Classical.propDecidable _)
      (fun hv ↦ (G.induce (U : Set V)).edist ⟨u, hu⟩ ⟨v, hv⟩) (fun _ ↦ ⊤))
    (fun _ ↦ ⊤)

private lemma subEdist_self {V : Type*} (G : SimpleGraph V) {U : Finset V} {u : V} (hu : u ∈ U) :
    subEdist G U u u = 0 := by
  classical
  simp [subEdist, hu]

private lemma subEdist_comm {V : Type*} (G : SimpleGraph V) (U : Finset V) (u v : V) :
    subEdist G U u v = subEdist G U v u := by
  classical
  unfold subEdist
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv, SimpleGraph.edist_comm]

private lemma subEdist_triangle {V : Type*} (G : SimpleGraph V) {U : Finset V} {u v w : V}
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U) :
    subEdist G U u w ≤ subEdist G U u v + subEdist G U v w := by
  classical
  simp only [subEdist, hu, hv, hw, ↓reduceDIte]
  exact SimpleGraph.edist_triangle

private lemma subEdist_le_one_of_clique {V : Type*} {G : SimpleGraph V} {U C : Finset V}
    (hC_clq : G.IsClique (C : Set V)) (hCU : C ⊆ U) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    subEdist G U u v ≤ 1 := by
  classical
  have huU : u ∈ U := hCU hu
  have hvU : v ∈ U := hCU hv
  simp only [subEdist, huU, hvU, ↓reduceDIte]
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : (G.induce (U : Set V)).Adj ⟨u, huU⟩ ⟨v, hvU⟩ := hC_clq hu hv huv
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]

private lemma subEdist_mono_subset {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Finset V}
    (hsub : U₁ ⊆ U₂) (u v : V) :
    subEdist G U₂ u v ≤ subEdist G U₁ u v := by
  classical
  by_cases hu₁ : u ∈ U₁
  · by_cases hv₁ : v ∈ U₁
    · have hu₂ : u ∈ U₂ := hsub hu₁
      have hv₂ : v ∈ U₂ := hsub hv₁
      simp only [subEdist, hu₁, hv₁, hu₂, hv₂, ↓reduceDIte]
      let f : G.induce (U₁ : Set V) →g G.induce (U₂ : Set V) :=
        { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
          map_rel' := fun h ↦ h }
      rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro d ⟨w, rfl⟩
      refine sInf_le ⟨w.map f, ?_⟩
      simp
    · simp only [subEdist, hu₁, hv₁, ↓reduceDIte]; exact le_top
  · simp only [subEdist, hu₁, ↓reduceDIte]; exact le_top

private lemma subEdist_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    subEdist G Finset.univ u v = G.edist u v := by
  classical
  simp only [subEdist, Finset.mem_univ, ↓reduceDIte]
  let f : G.induce ((Finset.univ : Finset V) : Set V) →g G :=
    { toFun := Subtype.val
      map_rel' := fun h ↦ h }
  let g : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      map_rel' := fun h ↦ h }
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro d ⟨w, rfl⟩
    exact sInf_le ⟨w.map g, by simp⟩
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro d ⟨w, rfl⟩
    exact sInf_le ⟨w.map f, by simp⟩

/-- Extract a shortest walk achieving `G.edist u v` whenever `G.edist u v ≠ ⊤`. -/
private lemma exists_shortest_walk_of_edist_ne_top {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : G.edist u v ≠ ⊤) :
    ∃ w : G.Walk u v, (w.length : ℕ∞) = G.edist u v := by
  classical
  have hreach : G.Reachable u v := by
    by_contra hnot
    exact hne (SimpleGraph.edist_eq_top_of_not_reachable hnot)
  obtain ⟨w₀⟩ := hreach
  have hex : ∃ k : ℕ, ∃ w : G.Walk u v, w.length = k := ⟨w₀.length, w₀, rfl⟩
  let k := Nat.find hex
  obtain ⟨w, hw_len⟩ := Nat.find_spec hex
  refine ⟨w, le_antisymm ?_ (SimpleGraph.edist_le w)⟩
  rw [hw_len, SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro d ⟨p, rfl⟩
  exact Nat.cast_le.mpr (Nat.find_min' hex ⟨p, rfl⟩)

/-- Every nonempty finite set attains its `ℕ∞` infimum. -/
private lemma exists_mem_eq_iInf_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ∞) : ∃ a ∈ s, f a = ⨅ x ∈ s, f x := by
  classical
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  refine ⟨a, ha, le_antisymm ?_ (biInf_le f ha)⟩
  exact le_iInf₂ fun x hx ↦ hmin x hx

/-- Every nonempty finite type attains its `ℕ∞` infimum. -/
private lemma exists_eq_iInf_fintype {α : Type*} [Finite α] [Nonempty α] (f : α → ℕ∞) :
    ∃ a : α, f a = ⨅ x : α, f x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨a, _, hmin⟩ := exists_mem_eq_iInf_finset (Finset.univ : Finset α) Finset.univ_nonempty f
  refine ⟨a, ?_⟩
  rw [hmin]
  simp

/-! ### 2. Distance Oracle Data Structure, Builder, Storage, and Queries -/

/-- Recursive hop-distance oracle built over a balanced clique-separator decomposition of `U`.
Each internal node `(U, S, A, B)` stores the `|U| × |S|` table of induced hop-distances from every
vertex `v ∈ U` to every separator clique `C ∈ S`. -/
inductive DistanceOracle {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Finset V → Type _
  | leaf (U : Finset V) (hU : U.card ≤ 1) : DistanceOracle G U
  | node (U : Finset V) (hU : 2 ≤ U.card) (S : Finset (Finset V)) (A B : Finset V)
      (table : U → S → ℕ∞)
      (left : DistanceOracle G A)
      (right : DistanceOracle G B) :
      DistanceOracle G U

/-- Construct a `DistanceOracle` from a `CliqueSeparatorTree`, populating each node's table with
exact induced hop-distances `hdist_{G[U]}(v, C) = min_{u ∈ C} hdist_{G[U]}(v, u)`. -/
noncomputable def buildDistanceOracle {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {U : Finset V}, CliqueSeparatorTree G U → DistanceOracle G U
  | U, .leaf _ hU => .leaf U hU
  | U, .node _ hU S A B _ _ _ _ _ _ _ _ _ left right =>
      .node U hU S A B
        (fun v C ↦ ⨅ u ∈ C.1, subEdist G U v.1 u)
        (buildDistanceOracle left)
        (buildDistanceOracle right)

/-- Total storage used by a `DistanceOracle`: at each internal node `(U, S, A, B)`,
`|U| * (|S| + 1)` words for the `|U| × |S|` distance table and the `|U|`-entry partition-membership
array, plus the storage of the two subtrees; at each leaf, `|U|` words. -/
def oracleStorage {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {U : Finset V}, DistanceOracle G U → ℕ
  | U, .leaf _ _ => U.card
  | U, .node _ _ S _ _ _ left right =>
      U.card * (S.card + 1) + oracleStorage left + oracleStorage right

/-- Answer a hop-distance query between `i` and `j` using only the stored node tables of a
`DistanceOracle` (`main.tex:1067-1071`). -/
noncomputable def oracleQuery {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {U : Finset V}, DistanceOracle G U → V → V → ℕ∞
  | _, .leaf _ _, i, j =>
      if i = j then 0 else ⊤
  | U, .node _ _ S A B table left right, i, j =>
      if hi : i ∈ U then
        if hj : j ∈ U then
          let Z₁ : ℕ∞ := ⨅ C : S, table ⟨i, hi⟩ C + table ⟨j, hj⟩ C
          if i ∈ A ∧ j ∈ A then min Z₁ (oracleQuery left i j)
          else if i ∈ B ∧ j ∈ B then min Z₁ (oracleQuery right i j)
          else Z₁
        else ⊤
      else ⊤

/-- Number of elementary lookup steps performed by `oracleQuery` on query `(i, j)`: scanning the
`|S|` separator cliques at the current node (plus `O(1)` membership test) and recursing into at
most one child subtree. -/
def oracleQuerySteps {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {U : Finset V}, DistanceOracle G U → V → V → ℕ
  | _, .leaf _ _, _, _ => 1
  | _, .node _ _ S A B _ left right, i, j =>
      if i ∈ A ∧ j ∈ A then (S.card + 1) + oracleQuerySteps left i j
      else if i ∈ B ∧ j ∈ B then (S.card + 1) + oracleQuerySteps right i j
      else S.card + 1

/-! ### 3. Additive-One Approximation Accuracy -/

/-- **Additive-one accuracy (`main.tex:1073-1074`)**: For every `i, j ∈ U`, the value `d*` returned
by `oracleQuery (buildDistanceOracle T) i j` satisfies
`d* ≤ subEdist G U i j ∧ subEdist G U i j ≤ d* + 1`. -/
theorem oracleQuery_approx {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U) {i j : V},
      i ∈ U → j ∈ U →
      let dstar := oracleQuery (buildDistanceOracle T) i j
      dstar ≤ subEdist G U i j ∧ subEdist G U i j ≤ dstar + 1
  | U, .leaf _ hU, i, j, hi, hj => by
      dsimp only [buildDistanceOracle, oracleQuery]
      have hij : i = j := by
        by_contra hne
        have hpair : ({i, j} : Finset V) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi
          · rw [Finset.mem_singleton.mp hx']; exact hj
        have h2 : 2 ≤ U.card := by
          calc 2 = ({i, j} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ U.card := Finset.card_le_card hpair
        omega
      subst hij
      simp [subEdist_self G hi]
  | U, .node _ hU S A B hclq hsub hAB hAS hBS hcov hno hA_le hB_le left right, i, j, hi, hj => by
      classical
      dsimp only [buildDistanceOracle, oracleQuery]
      simp only [hi, hj, ↓reduceDIte]
      let table : U → S → ℕ∞ := fun v C ↦ ⨅ u ∈ C.1, subEdist G U v.1 u
      let Z₁ : ℕ∞ := ⨅ C : S, table ⟨i, hi⟩ C + table ⟨j, hj⟩ C
      have hA_sub : A ⊆ U := fun a ha ↦ hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      have hB_sub : B ⊆ U := fun b hb ↦ hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hb)
      -- Upper bound: `subEdist G U i j ≤ Z₁ + 1`
      have hZ₁_ub : subEdist G U i j ≤ Z₁ + 1 := by
        by_cases hSne : S.Nonempty
        · have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
          obtain ⟨C, hC_eq⟩ :=
            exists_eq_iInf_fintype (fun C : S ↦ table ⟨i, hi⟩ C + table ⟨j, hj⟩ C)
          have hZ₁_eq : Z₁ = table ⟨i, hi⟩ C + table ⟨j, hj⟩ C := hC_eq.symm
          rw [hZ₁_eq]
          by_cases hCne : C.1.Nonempty
          · obtain ⟨u₁, hu₁, hmin₁⟩ := exists_mem_eq_iInf_finset C.1 hCne (fun u ↦ subEdist G U i u)
            obtain ⟨u₂, hu₂, hmin₂⟩ := exists_mem_eq_iInf_finset C.1 hCne (fun u ↦ subEdist G U j u)
            have hCU : C.1 ⊆ U := fun x hx ↦ hsub (Finset.mem_biUnion.mpr ⟨C.1, C.2, hx⟩)
            have hu₁U : u₁ ∈ U := hCU hu₁
            have hu₂U : u₂ ∈ U := hCU hu₂
            have hclq_ed : subEdist G U u₁ u₂ ≤ 1 :=
              subEdist_le_one_of_clique (hclq C.1 C.2) hCU hu₁ hu₂
            have htri1 := subEdist_triangle G hi hu₁U hj
            have htri2 := subEdist_triangle G hu₁U hu₂U hj
            have hcomm : subEdist G U u₂ j = subEdist G U j u₂ := subEdist_comm G U u₂ j
            have h1 : table ⟨i, hi⟩ C = subEdist G U i u₁ := hmin₁.symm
            have h2 : table ⟨j, hj⟩ C = subEdist G U j u₂ := hmin₂.symm
            rw [h1, h2]
            calc subEdist G U i j
                ≤ subEdist G U i u₁ + subEdist G U u₁ j := htri1
              _ ≤ subEdist G U i u₁ + (subEdist G U u₁ u₂ + subEdist G U u₂ j) :=
                  add_le_add (le_refl _) htri2
              _ ≤ subEdist G U i u₁ + (1 + subEdist G U j u₂) := by
                  rw [hcomm]; exact add_le_add (le_refl _) (add_le_add hclq_ed (le_refl _))
              _ = subEdist G U i u₁ + subEdist G U j u₂ + 1 := by ac_rfl
          · rw [Finset.not_nonempty_iff_eq_empty] at hCne
            have htop : table ⟨i, hi⟩ C = ⊤ := by simp [table, hCne]
            rw [htop]; simp
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          have : IsEmpty S := ⟨fun C ↦ by rw [hSne] at C; exact Finset.notMem_empty _ C.2⟩
          have htop : Z₁ = ⊤ := by simp [Z₁]
          rw [htop]; simp
      -- Helper: if `w` is a walk in `G.induce U` from `i` to `j`, either `w` visits `S.biUnion id`
      -- (forcing `Z₁ ≤ w.length`) or `w` stays entirely in `A` (or entirely in `B`).
      have hwalk_case : ∀ w : (G.induce (U : Set V)).Walk ⟨i, hi⟩ ⟨j, hj⟩,
          Z₁ ≤ (w.length : ℕ∞) ∨
          (i ∈ A ∧ j ∈ A ∧ subEdist G A i j ≤ (w.length : ℕ∞)) ∨
          (i ∈ B ∧ j ∈ B ∧ subEdist G B i j ≤ (w.length : ℕ∞)) := by
        intro w
        by_cases hhit : ∃ x ∈ w.support, x.1 ∈ S.biUnion id
        · left
          obtain ⟨x, hx_supp, hxS⟩ := hhit
          rcases Finset.mem_biUnion.mp hxS with ⟨C, hCS, hxC⟩
          let w₁ := w.takeUntil x hx_supp
          let w₂ := w.dropUntil x hx_supp
          have hlen : (w₁.length : ℕ∞) + (w₂.length : ℕ∞) = (w.length : ℕ∞) := by
            have hnat : w₁.length + w₂.length = w.length := by
              rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
            exact_mod_cast hnat
          have hxU : x.1 ∈ U := x.2
          have hd1 : table ⟨i, hi⟩ ⟨C, hCS⟩ ≤ (w₁.length : ℕ∞) := by
            calc table ⟨i, hi⟩ ⟨C, hCS⟩
                ≤ subEdist G U i x.1 := biInf_le (fun u ↦ subEdist G U i u) hxC
              _ ≤ (w₁.length : ℕ∞) := by
                  simp only [subEdist, hi, hxU, ↓reduceDIte]
                  exact SimpleGraph.edist_le w₁
          have hd2 : table ⟨j, hj⟩ ⟨C, hCS⟩ ≤ (w₂.length : ℕ∞) := by
            calc table ⟨j, hj⟩ ⟨C, hCS⟩
                ≤ subEdist G U j x.1 := biInf_le (fun u ↦ subEdist G U j u) hxC
              _ ≤ (w₂.length : ℕ∞) := by
                  simp only [subEdist, hj, hxU, ↓reduceDIte]
                  rw [SimpleGraph.edist_comm]
                  exact SimpleGraph.edist_le w₂
          calc Z₁ ≤ table ⟨i, hi⟩ ⟨C, hCS⟩ + table ⟨j, hj⟩ ⟨C, hCS⟩ :=
                iInf_le (fun C' : S ↦ table ⟨i, hi⟩ C' + table ⟨j, hj⟩ C') ⟨C, hCS⟩
            _ ≤ (w₁.length : ℕ∞) + (w₂.length : ℕ∞) := add_le_add hd1 hd2
            _ = (w.length : ℕ∞) := hlen
        · push Not at hhit
          have hall_AB : ∀ x ∈ w.support, x.1 ∈ A ∨ x.1 ∈ B := fun x hx ↦ by
            have hm : x.1 ∈ A ∪ B ∪ S.biUnion id := hcov ▸ x.2
            rcases Finset.mem_union.mp hm with hABm | hSm
            · exact Finset.mem_union.mp hABm
            · exact (hhit x hx hSm).elim
          have hstay : ∀ {T₁ T₂ : Finset V},
              (∀ x ∈ w.support, x.1 ∈ T₁ ∨ x.1 ∈ T₂) →
              (∀ a ∈ T₁, ∀ b ∈ T₂, ¬ G.Adj a b) →
              i ∈ T₁ → ∀ x ∈ w.support, x.1 ∈ T₁ := by
            intro T₁ T₂ hAB' hno' hiT₁
            have hrec : ∀ {a b : (U : Set V)} (p : (G.induce (U : Set V)).Walk a b),
                (∀ x ∈ p.support, x.1 ∈ T₁ ∨ x.1 ∈ T₂) →
                a.1 ∈ T₁ → ∀ x ∈ p.support, x.1 ∈ T₁ := by
              intro a b p
              induction p with
              | nil =>
                intro _ ha x hx
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
                rwa [hx]
              | @cons a₁ a₂ a₃ hadj rest ih =>
                intro hall ha₁ x hx
                have ha₂ : a₂.1 ∈ T₁ := by
                  rcases hall a₂ (List.mem_cons_of_mem _ rest.start_mem_support) with h1 | h2
                  · exact h1
                  · exact (hno' a₁.1 ha₁ a₂.1 h2 hadj).elim
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx_r
                · exact ha₁
                · exact ih (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) ha₂ x hx_r
            exact hrec w hAB' hiT₁
          have hlift : ∀ {T : Finset V} (hiT : i ∈ T) (hjT : j ∈ T),
              (∀ x ∈ w.support, x.1 ∈ T) → subEdist G T i j ≤ (w.length : ℕ∞) := by
            intro T hiT hjT hallT
            have hex_walk : ∀ {a b : (U : Set V)} (p : (G.induce (U : Set V)).Walk a b)
                (ha : a.1 ∈ T) (hb : b.1 ∈ T),
                (∀ x ∈ p.support, x.1 ∈ T) →
                ∃ p' : (G.induce (T : Set V)).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩, p'.length = p.length := by
              intro a b p
              induction p with
              | nil => intro ha _ _; exact ⟨.nil, rfl⟩
              | @cons a₁ a₂ a₃ hadj rest ih =>
                intro ha₁ ha₃ hall
                have ha₂ : a₂.1 ∈ T := hall a₂ (List.mem_cons_of_mem _ rest.start_mem_support)
                obtain ⟨rest', hlen'⟩ :=
                  ih ha₂ ha₃ (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
                exact ⟨SimpleGraph.Walk.cons
                  (show (G.induce (T : Set V)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from hadj) rest',
                  by simp [hlen']⟩
            obtain ⟨w', hw'_len⟩ := hex_walk w hiT hjT hallT
            simp only [subEdist, hiT, hjT, ↓reduceDIte]
            rw [← hw'_len]
            exact SimpleGraph.edist_le w'
          rcases hall_AB ⟨i, hi⟩ w.start_mem_support with hiA | hiB
          · have hallA := hstay hall_AB hno hiA
            have hjA : j ∈ A := hallA ⟨j, hj⟩ w.end_mem_support
            exact Or.inr (Or.inl ⟨hiA, hjA, hlift hiA hjA hallA⟩)
          · have hallB := hstay (fun x hx ↦ (hall_AB x hx).symm)
              (fun b hb a ha hadj ↦ hno a ha b hb hadj.symm) hiB
            have hjB : j ∈ B := hallB ⟨j, hj⟩ w.end_mem_support
            exact Or.inr (Or.inr ⟨hiB, hjB, hlift hiB hjB hallB⟩)
      -- Now split into the three query branches!
      split_ifs with hAA hBB
      · rcases hAA with ⟨hiA, hjA⟩
        obtain ⟨hL_lb, hL_ub⟩ := oracleQuery_approx left hiA hjA
        constructor
        · by_cases htop : subEdist G U i j = ⊤
          · rw [htop]; exact le_top
          · have hne : (G.induce (U : Set V)).edist ⟨i, hi⟩ ⟨j, hj⟩ ≠ ⊤ := by
              simpa [subEdist, hi, hj] using htop
            obtain ⟨w, hw_len⟩ := exists_shortest_walk_of_edist_ne_top hne
            have hw_eq : (w.length : ℕ∞) = subEdist G U i j := by
              simpa [subEdist, hi, hj] using hw_len
            rcases hwalk_case w with hZ | ⟨_, _, hA_ed⟩ | ⟨hiB, _, _⟩
            · exact (min_le_left _ _).trans (hZ.trans_eq hw_eq)
            · exact (min_le_right _ _).trans (hL_lb.trans (hA_ed.trans_eq hw_eq))
            · exact (Finset.disjoint_left.mp hAB hiA hiB).elim
        · rcases le_total Z₁ (oracleQuery (buildDistanceOracle left) i j) with hle | hle
          · rw [min_eq_left hle]; exact hZ₁_ub
          · rw [min_eq_right hle]
            exact (subEdist_mono_subset G hA_sub i j).trans hL_ub
      · rcases hBB with ⟨hiB, hjB⟩
        obtain ⟨hR_lb, hR_ub⟩ := oracleQuery_approx right hiB hjB
        constructor
        · by_cases htop : subEdist G U i j = ⊤
          · rw [htop]; exact le_top
          · have hne : (G.induce (U : Set V)).edist ⟨i, hi⟩ ⟨j, hj⟩ ≠ ⊤ := by
              simpa [subEdist, hi, hj] using htop
            obtain ⟨w, hw_len⟩ := exists_shortest_walk_of_edist_ne_top hne
            have hw_eq : (w.length : ℕ∞) = subEdist G U i j := by
              simpa [subEdist, hi, hj] using hw_len
            rcases hwalk_case w with hZ | ⟨hiA, _, _⟩ | ⟨_, _, hB_ed⟩
            · exact (min_le_left _ _).trans (hZ.trans_eq hw_eq)
            · exact (Finset.disjoint_left.mp hAB hiA hiB).elim
            · exact (min_le_right _ _).trans (hR_lb.trans (hB_ed.trans_eq hw_eq))
        · rcases le_total Z₁ (oracleQuery (buildDistanceOracle right) i j) with hle | hle
          · rw [min_eq_left hle]; exact hZ₁_ub
          · rw [min_eq_right hle]
            exact (subEdist_mono_subset G hB_sub i j).trans hR_ub
      · refine ⟨?_, hZ₁_ub⟩
        by_cases htop : subEdist G U i j = ⊤
        · rw [htop]; exact le_top
        · have hne : (G.induce (U : Set V)).edist ⟨i, hi⟩ ⟨j, hj⟩ ≠ ⊤ := by
            simpa [subEdist, hi, hj] using htop
          obtain ⟨w, hw_len⟩ := exists_shortest_walk_of_edist_ne_top hne
          have hw_eq : (w.length : ℕ∞) = subEdist G U i j := by
            simpa [subEdist, hi, hj] using hw_len
          rcases hwalk_case w with hZ | ⟨hiA, hjA, _⟩ | ⟨hiB, hjB, _⟩
          · exact hZ.trans_eq hw_eq
          · exact (hAA ⟨hiA, hjA⟩).elim
          · exact (hBB ⟨hiB, hjB⟩).elim

/-! ### 4. Storage and Query-Time Recurrences and Theorem 3.1 -/

/-- **Storage recurrence (`main.tex:1062-1064`)**: If `T.HasSizeBound C β` with `β ≥ 3/4`,
then `oracleStorage (buildDistanceOracle T) ≤ K₁ * |U|^(1 + β)` for
`K₁ := max 1 ((C + 1) / (1 - (2/3)^(3/4)))`. -/
theorem oracleStorage_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C β : ℝ} (hβ : (3 : ℝ) / 4 ≤ β) :
    let θ : ℝ := ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)
    let K₁ : ℝ := max 1 ((C + 1) / (1 - θ))
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U), T.HasSizeBound C β →
      (oracleStorage (buildDistanceOracle T) : ℝ) ≤ K₁ * (U.card : ℝ) ^ (1 + β) := by
  intro θ K₁
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith
  have hK₁_ge_div : (C + 1) / (1 - θ) ≤ K₁ := le_max_right _ _
  have hβ_pos : 0 < β := by linarith
  have h23_le : ((2 : ℝ) / 3) ^ β ≤ θ :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ
  intro U T
  induction T with
  | leaf U hU =>
    intro _
    simp only [buildDistanceOracle, oracleStorage]
    by_cases hU0 : U.card = 0
    · simp only [hU0, Nat.cast_zero]
      exact mul_nonneg (le_of_lt hK₁_pos) (Real.rpow_nonneg (le_refl 0) _)
    · have hU1 : U.card = 1 := by omega
      simp [hU1, hK₁_ge1]
  | node U hU S A B _ _ hAB _ _ hcov _ hA_le hB_le left right ihL ihR =>
    rintro ⟨hS_le, hleft, hright⟩
    simp only [buildDistanceOracle, oracleStorage, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
    have hU_rpow_ge1 : (1 : ℝ) ≤ (U.card : ℝ) ^ β := Real.one_le_rpow hU_ge1 (le_of_lt hβ_pos)
    have hroot : (U.card : ℝ) * ((S.card : ℝ) + 1) ≤ (C + 1) * (U.card : ℝ) ^ (1 + β) := by
      have h1 : (S.card : ℝ) + 1 ≤ (C + 1) * (U.card : ℝ) ^ β := by nlinarith
      have h2 : (U.card : ℝ) * ((C + 1) * (U.card : ℝ) ^ β) =
          (C + 1) * (U.card : ℝ) ^ (1 + β) := by
        rw [Real.rpow_add hU_pos, Real.rpow_one]; ring
      nlinarith
    have hAB_sum : (A.card : ℝ) + (B.card : ℝ) ≤ (U.card : ℝ) := by
      have hsub : A ∪ B ⊆ U := fun x hx ↦ hcov ▸ Finset.mem_union_left _ hx
      have hnat : A.card + B.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hAB]
        exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hpow_split : ∀ (X : Finset V), (X.card : ℝ) ≤ 2 * (U.card : ℝ) / 3 →
        (X.card : ℝ) ^ (1 + β) ≤ θ * (X.card : ℝ) * (U.card : ℝ) ^ β := by
      intro X hX_le
      by_cases hX0 : X.card = 0
      · simp only [hX0, Nat.cast_zero, mul_zero, zero_mul]
        rw [Real.zero_rpow (by linarith)]
      · have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
        rw [Real.rpow_add hX_pos, Real.rpow_one]
        have hX_β : (X.card : ℝ) ^ β ≤ θ * (U.card : ℝ) ^ β := by
          have h1 : (X.card : ℝ) ^ β ≤ (2 / 3 * (U.card : ℝ)) ^ β :=
            Real.rpow_le_rpow (le_of_lt hX_pos) (by linarith) (le_of_lt hβ_pos)
          rw [Real.mul_rpow (by norm_num) (le_of_lt hU_pos)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h23_le (Real.rpow_nonneg (le_of_lt hU_pos) _))
        nlinarith
    have hA_pow := hpow_split A hA_le
    have hB_pow := hpow_split B hB_le
    have hsub_sum : (A.card : ℝ) ^ (1 + β) + (B.card : ℝ) ^ (1 + β) ≤
        θ * (U.card : ℝ) ^ (1 + β) := by
      have hθ_nn : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
      have hU_β_nn : 0 ≤ (U.card : ℝ) ^ β := Real.rpow_nonneg (le_of_lt hU_pos) _
      have hU_split : (U.card : ℝ) * (U.card : ℝ) ^ β = (U.card : ℝ) ^ (1 + β) := by
        rw [Real.rpow_add hU_pos, Real.rpow_one]
      calc (A.card : ℝ) ^ (1 + β) + (B.card : ℝ) ^ (1 + β)
          ≤ θ * (A.card : ℝ) * (U.card : ℝ) ^ β + θ * (B.card : ℝ) * (U.card : ℝ) ^ β :=
            add_le_add hA_pow hB_pow
        _ = θ * ((A.card : ℝ) + (B.card : ℝ)) * (U.card : ℝ) ^ β := by ring
        _ ≤ θ * (U.card : ℝ) * (U.card : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_sum hθ_nn) hU_β_nn
        _ = θ * (U.card : ℝ) ^ (1 + β) := by rw [mul_assoc, hU_split]
    have hL := ihL hleft
    have hR := ihR hright
    have hK₁_rel : (C + 1) + K₁ * θ ≤ K₁ := by
      have := (div_le_iff₀ h1mθ_pos).mp hK₁_ge_div
      linarith
    have hU_1β_nn : 0 ≤ (U.card : ℝ) ^ (1 + β) := Real.rpow_nonneg (le_of_lt hU_pos) _
    nlinarith

/-- **Query-time recurrence (`main.tex:1072-1073`)**: If `T.HasSizeBound C β` with `C > 0` and
`β ≥ 3/4`, then for every pair of vertices `i, j ∈ U` (which automatically guarantees `|U| ≥ 1`),
`oracleQuerySteps (buildDistanceOracle T) i j ≤ K₂ * |U|^β` for
`K₂ := (C + 1) / (1 - (2/3)^(3/4))`. -/
theorem oracleQuerySteps_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C β : ℝ} (hC : 0 < C) (hβ : (3 : ℝ) / 4 ≤ β) :
    let θ : ℝ := ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)
    let K₂ : ℝ := (C + 1) / (1 - θ)
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U), T.HasSizeBound C β →
      ∀ {i j : V}, i ∈ U → j ∈ U →
        (oracleQuerySteps (buildDistanceOracle T) i j : ℝ) ≤ K₂ * (U.card : ℝ) ^ β := by
  intro θ K₂
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hK₂_pos : 0 < K₂ := div_pos (by linarith) h1mθ_pos
  have hK₂_ge1 : 1 ≤ K₂ := by
    rw [le_div_iff₀ h1mθ_pos]
    have hθ_nn : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
    linarith
  have hβ_pos : 0 < β := by linarith
  have h23_le : ((2 : ℝ) / 3) ^ β ≤ θ :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ
  intro U T
  induction T with
  | leaf U hU =>
    intro _ i _ hi _
    simp only [buildDistanceOracle, oracleQuerySteps, Nat.cast_one]
    have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
    have hU_rpow : (1 : ℝ) ≤ (U.card : ℝ) ^ β := Real.one_le_rpow hU_ge1 (le_of_lt hβ_pos)
    nlinarith
  | node U hU S A B _ _ _ _ _ _ _ hA_le hB_le left right ihL ihR =>
    rintro ⟨hS_le, hleft, hright⟩ i j _ _
    simp only [buildDistanceOracle, oracleQuerySteps]
    have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hU_rpow : (1 : ℝ) ≤ (U.card : ℝ) ^ β := Real.one_le_rpow hU_ge1 (le_of_lt hβ_pos)
    have hroot : ((S.card + 1 : ℕ) : ℝ) ≤ (C + 1) * (U.card : ℝ) ^ β := by
      push_cast; nlinarith
    have hK₂_eq : (C + 1) + K₂ * θ = K₂ := by
      have h1 : K₂ * (1 - θ) = C + 1 := div_mul_cancel₀ _ (ne_of_gt h1mθ_pos)
      linarith
    have hchild_pow : ∀ (X : Finset V), (X.card : ℝ) ≤ 2 * (U.card : ℝ) / 3 →
        (X.card : ℝ) ^ β ≤ θ * (U.card : ℝ) ^ β := by
      intro X hX_le
      have h1 : (X.card : ℝ) ^ β ≤ (2 / 3 * (U.card : ℝ)) ^ β :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (le_of_lt hβ_pos)
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h23_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    split_ifs with hAA hBB
    · push_cast
      have hL := ihL hleft hAA.1 hAA.2
      have hA_p := hchild_pow A hA_le
      nlinarith
    · push_cast
      have hR := ihR hright hBB.1 hBB.2
      have hB_p := hchild_pow B hB_le
      nlinarith
    · have hθ_nn : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
      have hU_nn : 0 ≤ (U.card : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith

/-- **Theorem 3.1 (`main.tex:1075-1082`)**: For every `ε > 0`, there exist constants `C₁, C₂ > 0`
(depending only on `ε`) such that for every well-behaved shortest-path metric `M` on a closed
path-connected `F ⊆ ℝ²` and every finite collection `D` of `n` geodesic disks, there is a
`DistanceOracle` for `G := diskIntersectionGraph D` using at most `C₁ * n^(7/4 + ε)` storage that
answers every pair query `(i, j)` in at most `C₂ * n^(3/4 + ε)` steps with an estimate `d* : ℕ∞`
satisfying `d* ≤ G.edist i j` and `G.edist i j ≤ d* + 1`. -/
theorem theorem_3_1_distance_oracle {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {F : Set Plane} {M : ShortestPathMetric F} (_ : IsWellBehavedMetric M)
        {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M),
        ∃ O : DistanceOracle (diskIntersectionGraph D) Finset.univ,
          (oracleStorage O : ℝ) ≤ C₁ * (Fintype.card ι : ℝ) ^ ((7 : ℝ) / 4 + ε) ∧
          ∀ i j : ι,
            (oracleQuerySteps O i j : ℝ) ≤ C₂ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 4 + ε) ∧
            oracleQuery O i j ≤ (diskIntersectionGraph D).edist i j ∧
            (diskIntersectionGraph D).edist i j ≤ oracleQuery O i j + 1 := by
  let θ : ℝ := ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)
  let C : ℝ := separatorConst ε
  let C₁ : ℝ := max 1 ((C + 1) / (1 - θ))
  let C₂ : ℝ := (C + 1) / (1 - θ)
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hC_pos : 0 < C := separatorConst_pos ε
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₂_pos : 0 < C₂ := div_pos (by linarith) h1mθ_pos
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, ?_⟩
  intro F M hM ι _ _ D
  obtain ⟨T, hT⟩ := exists_cliqueSeparatorTree hM D hε
  refine ⟨buildDistanceOracle T, ?_, ?_⟩
  · have hst := oracleStorage_le (C := C) (by linarith : (3 : ℝ) / 4 ≤ (3 : ℝ) / 4 + ε) T hT
    have hexp : (1 : ℝ) + ((3 : ℝ) / 4 + ε) = (7 : ℝ) / 4 + ε := by ring
    simpa only [Finset.card_univ, hexp] using hst
  · intro i j
    have hq := oracleQuerySteps_le hC_pos (by linarith : (3 : ℝ) / 4 ≤ (3 : ℝ) / 4 + ε) T hT
      (Finset.mem_univ i) (Finset.mem_univ j)
    have hacc := oracleQuery_approx T (Finset.mem_univ i) (Finset.mem_univ j)
    rw [subEdist_univ] at hacc
    exact ⟨by simpa only [Finset.card_univ] using hq, hacc.1, hacc.2⟩

end DistanceOracle

end

end Papers.arxiv_2403_04905
