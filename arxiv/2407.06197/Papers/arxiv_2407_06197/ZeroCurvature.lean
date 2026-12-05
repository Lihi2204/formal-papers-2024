module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06197.Examples

/-!
# Section 3: Zero-Curvature Matching Configuration

This module formalizes Theorem 3.1 of Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`):
for two complete communities of size $(n, n)$ ($n \ge 2$), the matching configuration
`zeroCurvGraph n` with $n - 1$ intercommunity edges $a_i b_i$ ($i = 0, \dots, n - 2$) has
$\kappa^\alpha(a_i, b_i) = 0$ on every intercommunity edge for all $\alpha \in [0, 1]$, via the
Table 1 Kantorovich potential `zeroCurvPotential` and matching transference plan
(`thm_zero_curv_matching`, bundled in `thm_zero_curv`).

Remark 3.2 (the non-isomorphic star configuration `zeroCurvStarGraph n`) lives in
`Papers.«arxiv-2407.06197».ZeroCurvatureStar`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open scoped BigOperators
open MeasureTheory SimpleGraph

/-! ### 1. Section 3, Theorem 3.1: Matching Configuration of $n - 1$ Intercommunity Edges -/

/-- Adjacency relation of the Section 3 matching zero-curvature graph on `Fin n ⊕ Fin n`: two
complete communities $K_n$ joined by $n - 1$ parallel intercommunity edges
`(Sum.inl i, Sum.inr i)` for $i < n - 1$. -/
def zeroCurvAdj (n : ℕ) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => i = j ∧ i.val + 1 < n
  | Sum.inr i, Sum.inl j => i = j ∧ i.val + 1 < n

/-- Decidability of `zeroCurvAdj n`. -/
instance instDecidableRelZeroCurvAdj (n : ℕ) : DecidableRel (zeroCurvAdj n)
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (i = j ∧ i.val + 1 < n))
  | Sum.inr i, Sum.inl j => inferInstanceAs (Decidable (i = j ∧ i.val + 1 < n))

/-- The **matching zero-curvature graph** (`zeroCurvGraph n`, Section 3, Figure 1, p. 6) on
`Fin n ⊕ Fin n`: two complete communities of size $n$ joined by the $n - 1$ matching edges
`s(Sum.inl i, Sum.inr i)` for $0 \le i < n - 1$. -/
def zeroCurvGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj := zeroCurvAdj n
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [zeroCurvAdj]⟩

/-- Decidability of `(zeroCurvGraph n).Adj`. -/
instance instDecidableRelZeroCurvGraphAdj (n : ℕ) : DecidableRel (zeroCurvGraph n).Adj :=
  instDecidableRelZeroCurvAdj n

@[simp] theorem zeroCurvGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (zeroCurvGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp] theorem zeroCurvGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (zeroCurvGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

@[simp] theorem zeroCurvGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (zeroCurvGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j ∧ i.val + 1 < n := Iff.rfl

@[simp] theorem zeroCurvGraph_adj_inr_inl (n : ℕ) (i j : Fin n) :
    (zeroCurvGraph n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j ∧ i.val + 1 < n := Iff.rfl

/-- Left community $A = \{\mathrm{inl}(0), \dots, \mathrm{inl}(n-1)\}$ of `Fin n ⊕ Fin n`. -/
def leftCommunityFinset (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Right community $B = \{\mathrm{inr}(0), \dots, \mathrm{inr}(n-1)\}$ of `Fin n ⊕ Fin n`. -/
def rightCommunityFinset (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem mem_leftCommunityFinset (n : ℕ) (z : Fin n ⊕ Fin n) :
    z ∈ leftCommunityFinset n ↔ ∃ i : Fin n, z = Sum.inl i := by simp [leftCommunityFinset, eq_comm]

@[simp] theorem mem_rightCommunityFinset (n : ℕ) (z : Fin n ⊕ Fin n) :
    z ∈ rightCommunityFinset n ↔ ∃ i : Fin n, z = Sum.inr i := by
  simp [rightCommunityFinset, eq_comm]

@[simp] theorem card_leftCommunityFinset (n : ℕ) : (leftCommunityFinset n).card = n := by
  simp [leftCommunityFinset]

@[simp] theorem card_rightCommunityFinset (n : ℕ) : (rightCommunityFinset n).card = n := by
  simp [rightCommunityFinset]

/-- The left and right community finsets are disjoint. -/
theorem disjoint_left_rightCommunityFinset (n : ℕ) :
    Disjoint (leftCommunityFinset n) (rightCommunityFinset n) := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  rcases (mem_leftCommunityFinset n z).1 hz1 with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n (Sum.inl i)).1 hz2 with ⟨j, h⟩; nomatch h

/-- The left and right community finsets cover `Fin n ⊕ Fin n`. -/
theorem union_left_rightCommunityFinset (n : ℕ) :
    leftCommunityFinset n ∪ rightCommunityFinset n = Finset.univ := by
  ext z; cases z <;> simp

/-- In `zeroCurvGraph n` ($n \ge 2$), the left community `leftCommunityFinset n` is a community in
the sense of Subsection 2.1. -/
theorem isCommunity_left_zeroCurvGraph {n : ℕ} (hn : 2 ≤ n) :
    IsCommunity (zeroCurvGraph n) (leftCommunityFinset n) := by
  refine ⟨Finset.card_pos.1 (by rw [card_leftCommunityFinset]; omega), fun u hu v hv huv ↦ ?_⟩
  rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_leftCommunityFinset n v).1 hv with ⟨j, rfl⟩
  exact fun h ↦ huv (congrArg Sum.inl h)

/-- In `zeroCurvGraph n` ($n \ge 2$), the right community `rightCommunityFinset n` is a community in
the sense of Subsection 2.1. -/
theorem isCommunity_right_zeroCurvGraph {n : ℕ} (hn : 2 ≤ n) :
    IsCommunity (zeroCurvGraph n) (rightCommunityFinset n) := by
  refine ⟨Finset.card_pos.1 (by rw [card_rightCommunityFinset]; omega), fun u hu v hv huv ↦ ?_⟩
  rcases (mem_rightCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
  exact fun h ↦ huv (congrArg Sum.inr h)

/-- The number of intercommunity edges between `leftCommunityFinset n` and `rightCommunityFinset n`
in `zeroCurvGraph n` ($n \ge 1$) is $n - 1$. -/
theorem card_intercommunityEdgesBetween_zeroCurvGraph {n : ℕ} (hn : 1 ≤ n) :
    (intercommunityEdgesBetween (zeroCurvGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n)).card = n - 1 := by
  classical
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase ilast
  have hS_mem : ∀ i : Fin n, i ∈ S ↔ i.val + 1 < n := fun i ↦ by
    rw [Finset.mem_erase, ne_eq, Fin.ext_iff]; simp only [Finset.mem_univ, and_true, ilast]
    have hi := i.isLt; omega
  have hmap : intercommunityEdgesBetween (zeroCurvGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n) =
        S.map ⟨fun i : Fin n ↦ s(Sum.inl i, Sum.inr i), fun i j h ↦ by
          rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Sum.inl.inj h1
          · nomatch h1⟩ := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_intercommunityEdgesBetween, Finset.mem_map]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨huv, u', hu', v', hv', heq⟩
        rcases (mem_leftCommunityFinset n u').1 hu' with ⟨i, rfl⟩
        rcases (mem_rightCommunityFinset n v').1 hv' with ⟨j, rfl⟩
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases huv with ⟨rfl, hi⟩; exact ⟨i, (hS_mem i).2 hi, rfl⟩
        · rcases huv with ⟨rfl, hj⟩; exact ⟨j, (hS_mem j).2 hj, Sym2.eq_swap⟩
      · rintro ⟨i, hiS, h⟩; have hi : i.val + 1 < n := (hS_mem i).1 hiS
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨rfl, hi⟩, Sum.inl i, (mem_leftCommunityFinset n _).2 ⟨i, rfl⟩,
            Sum.inr i, (mem_rightCommunityFinset n _).2 ⟨i, rfl⟩, rfl⟩
        · exact ⟨⟨rfl, hi⟩, Sum.inl i, (mem_leftCommunityFinset n _).2 ⟨i, rfl⟩,
            Sum.inr i, (mem_rightCommunityFinset n _).2 ⟨i, rfl⟩, Sym2.eq_swap⟩
  rw [hmap, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- For every $i < n - 1$, `Sum.inl i` has degree $n$ in `zeroCurvGraph n`. -/
theorem zeroCurvGraph_degree_inl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (zeroCurvGraph n).degree (Sum.inl i) = n := by
  classical
  have hne : 1 ≤ n := by omega
  rw [← (zeroCurvGraph n).card_neighborFinset_eq_degree]
  have hset : (zeroCurvGraph n).neighborFinset (Sum.inl i) =
      (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr i} := by
    ext z; rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl j => simp [ne_comm]
    | inr j =>
      simp only [zeroCurvGraph_adj_inl_inr, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
        Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, Finset.mem_singleton, Sum.inr.injEq, false_or]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hi⟩⟩
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, Nat.sub_add_cancel hne]

/-- For every $i < n - 1$, `Sum.inr i` has degree $n$ in `zeroCurvGraph n`. -/
theorem zeroCurvGraph_degree_inr {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (zeroCurvGraph n).degree (Sum.inr i) = n := by
  classical
  have hne : 1 ≤ n := by omega
  rw [← (zeroCurvGraph n).card_neighborFinset_eq_degree]
  have hset : (zeroCurvGraph n).neighborFinset (Sum.inr i) =
      {Sum.inl i} ∪ (Finset.univ.erase i).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl j =>
      simp only [zeroCurvGraph_adj_inr_inl, Finset.mem_union, Finset.mem_singleton, Sum.inl.injEq,
        Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hi⟩⟩
    | inr j => simp [ne_comm]
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_comm, Nat.sub_add_cancel hne]

/-- Every vertex of `zeroCurvGraph n` has degree at most $n$. -/
theorem zeroCurvGraph_degree_le {n : ℕ} (z : Fin n ⊕ Fin n) :
    (zeroCurvGraph n).degree z ≤ n := by
  classical
  rw [← (zeroCurvGraph n).card_neighborFinset_eq_degree]
  cases z with
  | inl i =>
    have hne : 1 ≤ n := by have := i.isLt; omega
    have hsub : (zeroCurvGraph n).neighborFinset (Sum.inl i) ⊆
        (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr i} := by
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | inl j => exact Finset.mem_union_left _ (Finset.mem_map.2
          ⟨j, Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ _⟩, rfl⟩)
      | inr j =>
        rcases hw with ⟨rfl, _⟩
        simp
    calc ((zeroCurvGraph n).neighborFinset (Sum.inl i)).card
        ≤ ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr i}).card :=
          Finset.card_le_card hsub
      _ = n := by
          rw [Finset.card_union_of_disjoint (by simp), Finset.card_map,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_singleton, Nat.sub_add_cancel hne]
  | inr i =>
    have hne : 1 ≤ n := by have := i.isLt; omega
    have hsub : (zeroCurvGraph n).neighborFinset (Sum.inr i) ⊆
        {Sum.inl i} ∪ (Finset.univ.erase i).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | inl j =>
        rcases hw with ⟨rfl, _⟩
        simp
      | inr j => exact Finset.mem_union_right _ (Finset.mem_map.2
          ⟨j, Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ _⟩, rfl⟩)
    calc ((zeroCurvGraph n).neighborFinset (Sum.inr i)).card
        ≤ ({Sum.inl i} ∪ (Finset.univ.erase i).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card hsub
      _ = n := by
          rw [Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Finset.card_map,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_comm, Nat.sub_add_cancel hne]

/-- **Table 1 Kantorovich potential** (`tab:zero_curv`, Section 3, p. 6) on `zeroCurvGraph n`:
$f(a_{n-1}) = 0$, $f(a_i) = -1$ ($i \le n - 2$), $f(b_i) = -2$ ($i \le n - 2$),
$f(b_{n-1}) = -3$. -/
def zeroCurvPotential (n : ℕ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => if i.val + 1 < n then -1 else 0
  | Sum.inr i => if i.val + 1 < n then -2 else -3

/-- `zeroCurvPotential n` is `1`-Lipschitz on `zeroCurvGraph n`. -/
theorem lipschitz_zeroCurvPotential (n : ℕ) :
    ∀ u v : Fin n ⊕ Fin n, (zeroCurvGraph n).Adj u v →
      |zeroCurvPotential n u - zeroCurvPotential n v| ≤ 1 := by
  intro u v huv
  cases u <;> cases v
  · dsimp only [zeroCurvPotential]; split_ifs <;> norm_num
  · rcases huv with ⟨rfl, hi⟩; simp [zeroCurvPotential, hi]; norm_num
  · rcases huv with ⟨rfl, hi⟩; simp [zeroCurvPotential, hi]; norm_num
  · dsimp only [zeroCurvPotential]; split_ifs <;> norm_num

/-- Bijection $\tau$ on `Fin n ⊕ Fin n` for an intercommunity edge `(Sum.inl i₀, Sum.inr i₀)`
($i_0 < n - 1$) in `zeroCurvGraph n`, cycling
$\mathrm{inl}(n-1) \mapsto \mathrm{inl}(i_0) \mapsto \mathrm{inr}(i_0) \mapsto
\mathrm{inr}(n-1) \mapsto \mathrm{inl}(n-1)$ and swapping $\mathrm{inl}(j) \leftrightarrow
\mathrm{inr}(j)$ for $j \notin \{i_0, n - 1\}$. -/
def zeroCurvEquiv {n : ℕ} (i₀ ilast : Fin n) : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) where
  toFun
    | Sum.inl j => if j = ilast then Sum.inl i₀ else Sum.inr j
    | Sum.inr j => if j = i₀ then Sum.inr ilast else if j = ilast then Sum.inl ilast else Sum.inl j
  invFun
    | Sum.inl j => if j = i₀ then Sum.inl ilast else if j = ilast then Sum.inr ilast else Sum.inr j
    | Sum.inr j => if j = ilast then Sum.inr i₀ else Sum.inl j
  left_inv z := by cases z <;> { dsimp only; split_ifs <;> simp_all }
  right_inv z := by cases z <;> { dsimp only; split_ifs <;> simp_all }

/-- **Theorem 3.1 (`thm_zero_curv_matching`, Section 3, p. 6)**:
For two complete communities of size $(n, n)$ ($n \ge 2$), the matching configuration
`zeroCurvGraph n` has $n - 1$ intercommunity edges, and every intercommunity edge
`(Sum.inl i, Sum.inr i)` ($i < n - 1$) has $\kappa^\alpha(\mathrm{inl}(i), \mathrm{inr}(i)) = 0$
for all $\alpha \in [0, 1]$. -/
theorem thm_zero_curv_matching {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (i₀ : Fin n) (hi₀ : i₀.val + 1 < n) :
    lazyOllivierRicci (zeroCurvGraph n) α (Sum.inl i₀) (Sum.inr i₀) = 0 := by
  have hadj : (zeroCurvGraph n).Adj (Sum.inl i₀) (Sum.inr i₀) := ⟨rfl, hi₀⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hilast_not : ¬(ilast.val + 1 < n) := by dsimp [ilast]; omega
  have hi₀_ne_last : i₀ ≠ ilast := fun h ↦ hilast_not (h ▸ hi₀)
  have hlt_of_ne_last : ∀ j : Fin n, j ≠ ilast → j.val + 1 < n := fun j hj ↦ by
    have := j.isLt; have : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h); omega
  have hdeg_x : ((zeroCurvGraph n).degree (Sum.inl i₀) : ℝ) = n := by
    exact_mod_cast zeroCurvGraph_degree_inl i₀ hi₀
  have hdeg_y : ((zeroCurvGraph n).degree (Sum.inr i₀) : ℝ) = n := by
    exact_mod_cast zeroCurvGraph_degree_inr i₀ hi₀
  let τ := zeroCurvEquiv i₀ ilast
  have hτ_weight : ∀ z : Fin n ⊕ Fin n,
      lazyNeighborWeight (zeroCurvGraph n) α (Sum.inr i₀) (τ z) =
        lazyNeighborWeight (zeroCurvGraph n) α (Sum.inl i₀) z := fun z ↦ by
    cases z with
    | inl j =>
      by_cases hlast : j = ilast
      · rw [hlast]; have hτ : τ (Sum.inl ilast) = Sum.inl i₀ := by simp [τ, zeroCurvEquiv]
        rw [hτ, lazyNeighborWeight_of_adj _ _ hadj.symm,
          lazyNeighborWeight_of_adj _ _
            (hi₀_ne_last : (zeroCurvGraph n).Adj (Sum.inl i₀) (Sum.inl ilast)),
          hdeg_x, hdeg_y]
      · have hτ : τ (Sum.inl j) = Sum.inr j := by simp [τ, zeroCurvEquiv, hlast]
        rw [hτ]
        by_cases hj : j = i₀
        · rw [hj, lazyNeighborWeight_self, lazyNeighborWeight_self]
        · rw [lazyNeighborWeight_of_adj _ _
              (Ne.symm hj : (zeroCurvGraph n).Adj (Sum.inr i₀) (Sum.inr j)),
            lazyNeighborWeight_of_adj _ _
              (Ne.symm hj : (zeroCurvGraph n).Adj (Sum.inl i₀) (Sum.inl j)),
            hdeg_x, hdeg_y]
    | inr j =>
      by_cases hj : j = i₀
      · rw [hj]; have hτ : τ (Sum.inr i₀) = Sum.inr ilast := by simp [τ, zeroCurvEquiv]
        rw [hτ, lazyNeighborWeight_of_adj _ _
            (hi₀_ne_last : (zeroCurvGraph n).Adj (Sum.inr i₀) (Sum.inr ilast)),
          lazyNeighborWeight_of_adj _ _ hadj, hdeg_x, hdeg_y]
      · by_cases hlast : j = ilast
        · rw [hlast]
          have hτ : τ (Sum.inr ilast) = Sum.inl ilast := by
            simp [τ, zeroCurvEquiv, hi₀_ne_last.symm]
          rw [hτ, lazyNeighborWeight_of_not_adj _ _ (by simp) (by simp [hi₀_ne_last]),
            lazyNeighborWeight_of_not_adj _ _ (by simp) (by simp [hi₀_ne_last])]
        · have hτ : τ (Sum.inr j) = Sum.inl j := by simp [τ, zeroCurvEquiv, hj, hlast]
          rw [hτ, lazyNeighborWeight_of_not_adj _ _ (by simp) (by simp [Ne.symm hj]),
            lazyNeighborWeight_of_not_adj _ _ (by simp) (by simp [Ne.symm hj])]
  have hτ_adj : ∀ z : Fin n ⊕ Fin n,
      lazyNeighborWeight (zeroCurvGraph n) α (Sum.inl i₀) z ≠ 0 →
        (zeroCurvGraph n).Adj z (τ z) := fun z hnz ↦ by
    cases z with
    | inl j =>
      by_cases hlast : j = ilast
      · rw [hlast]; have hτ : τ (Sum.inl ilast) = Sum.inl i₀ := by simp [τ, zeroCurvEquiv]
        rw [hτ]; exact hi₀_ne_last.symm
      · have hτ : τ (Sum.inl j) = Sum.inr j := by simp [τ, zeroCurvEquiv, hlast]
        rw [hτ]; exact ⟨rfl, hlt_of_ne_last j hlast⟩
    | inr j =>
      by_cases hj : j = i₀
      · rw [hj]; have hτ : τ (Sum.inr i₀) = Sum.inr ilast := by simp [τ, zeroCurvEquiv]
        rw [hτ]; exact hi₀_ne_last
      · exfalso; apply hnz
        exact lazyNeighborWeight_of_not_adj _ α (by simp) (by simp [Ne.symm hj])
  have hτ_pot : ∀ z : Fin n ⊕ Fin n,
      lazyNeighborWeight (zeroCurvGraph n) α (Sum.inl i₀) z ≠ 0 →
        zeroCurvPotential n z - zeroCurvPotential n (τ z) = 1 := fun z hnz ↦ by
    cases z with
    | inl j =>
      by_cases hlast : j = ilast
      · rw [hlast]; have hτ : τ (Sum.inl ilast) = Sum.inl i₀ := by simp [τ, zeroCurvEquiv]
        rw [hτ]; simp [zeroCurvPotential, hilast_not, hi₀]
      · have hτ : τ (Sum.inl j) = Sum.inr j := by simp [τ, zeroCurvEquiv, hlast]
        rw [hτ]; simp [zeroCurvPotential, hlt_of_ne_last j hlast]; norm_num
    | inr j =>
      by_cases hj : j = i₀
      · rw [hj]; have hτ : τ (Sum.inr i₀) = Sum.inr ilast := by simp [τ, zeroCurvEquiv]
        rw [hτ]; simp [zeroCurvPotential, hi₀, hilast_not]; norm_num
      · exfalso; apply hnz
        exact lazyNeighborWeight_of_not_adj _ α (by simp) (by simp [Ne.symm hj])
  exact lazyOllivierRicci_eq_zero_of_equiv_step (zeroCurvGraph n) hα₀ hα₁ hadj
    (lipschitz_zeroCurvPotential n) τ hτ_weight hτ_adj hτ_pot

/-- Existence of a zero-curvature intercommunity configuration: for every $n \ge 2$ and
$\alpha \in [0, 1]$, there is a graph on `Fin n ⊕ Fin n` partitioned into two disjoint complete
communities of size $n$ with $n - 1$ intercommunity edges such that every intercommunity edge has
zero $\alpha$-lazy Ollivier–Ricci curvature. -/
theorem thm_zero_curv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj)
      (A B : Finset (Fin n ⊕ Fin n)),
      IsCommunity G A ∧ IsCommunity G B ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      A.card = n ∧ B.card = n ∧ (intercommunityEdgesBetween G A B).card = n - 1 ∧
      ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → lazyOllivierRicci G α u v = 0 := by
  refine ⟨zeroCurvGraph n, instDecidableRelZeroCurvGraphAdj n,
    leftCommunityFinset n, rightCommunityFinset n,
    isCommunity_left_zeroCurvGraph hn, isCommunity_right_zeroCurvGraph hn,
    disjoint_left_rightCommunityFinset n, union_left_rightCommunityFinset n,
    card_leftCommunityFinset n, card_rightCommunityFinset n,
    card_intercommunityEdgesBetween_zeroCurvGraph (by omega), ?_⟩
  intro u hu v hv huv
  rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
  rcases huv with ⟨rfl, hi⟩
  exact thm_zero_curv_matching hn hα₀ hα₁ i hi

end Papers.arxiv_2407_06197

end
