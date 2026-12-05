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

public import Papers.arxiv_2407_06197.ZeroCurvature

/-!
# Section 3, Remark 3.2: Zero-Curvature Star Configuration and Non-Uniqueness

This module formalizes Remark 3.2 of Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`, Figure 2):
for two complete communities of size $(n, n)$ ($n \ge 2$), the star configuration
`zeroCurvStarGraph n` with $n - 1$ intercommunity edges $a_0 b_j$ ($j = 0, \dots, n - 2$)
emanating from a single hub $a_0$ also has $\kappa^\alpha(a_0, b_j) = 0$ on every intercommunity
edge for all $\alpha \in [0, 1]$ (`remark_zero_curv_star`). For $n \ge 3$, `zeroCurvStarGraph n`
is not isomorphic to `zeroCurvGraph n` (`not_iso_zeroCurvGraph_zeroCurvStarGraph`), establishing
non-uniqueness of the zero-curvature configuration with $n - 1$ intercommunity edges
(`remark_zero_curv_nonunique`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open scoped BigOperators
open MeasureTheory SimpleGraph

/-! ### 1. Star Configuration of $n - 1$ Intercommunity Edges -/

/-- Adjacency relation of the star zero-curvature graph on `Fin n ⊕ Fin n`: two complete
communities $K_n$ joined by $n - 1$ intercommunity edges `(Sum.inl 0, Sum.inr j)` for
$0 \le j < n - 1$ emanating from the single hub `Sum.inl 0`. -/
def zeroCurvStarAdj (n : ℕ) [NeZero n] : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => i = 0 ∧ j.val + 1 < n
  | Sum.inr i, Sum.inl j => j = 0 ∧ i.val + 1 < n

/-- Decidability of `zeroCurvStarAdj n`. -/
instance instDecidableRelZeroCurvStarAdj (n : ℕ) [NeZero n] :
    DecidableRel (zeroCurvStarAdj n)
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (i = 0 ∧ j.val + 1 < n))
  | Sum.inr i, Sum.inl j => inferInstanceAs (Decidable (j = 0 ∧ i.val + 1 < n))

/-- The star zero-curvature graph on `Fin n ⊕ Fin n`: two complete communities of size $n$ joined
by $n - 1$ intercommunity edges from `Sum.inl 0` to `Sum.inr j` ($0 \le j < n - 1$). -/
def zeroCurvStarGraph (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) where
  Adj := zeroCurvStarAdj n
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [zeroCurvStarAdj, ne_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [zeroCurvStarAdj]⟩

/-- Decidability of `(zeroCurvStarGraph n).Adj`. -/
instance instDecidableRelZeroCurvStarGraphAdj (n : ℕ) [NeZero n] :
    DecidableRel (zeroCurvStarGraph n).Adj :=
  instDecidableRelZeroCurvStarAdj n

@[simp] theorem zeroCurvStarGraph_adj_inl_inl (n : ℕ) [NeZero n] (i j : Fin n) :
    (zeroCurvStarGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp] theorem zeroCurvStarGraph_adj_inr_inr (n : ℕ) [NeZero n] (i j : Fin n) :
    (zeroCurvStarGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

@[simp] theorem zeroCurvStarGraph_adj_inl_inr (n : ℕ) [NeZero n] (i j : Fin n) :
    (zeroCurvStarGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∧ j.val + 1 < n := Iff.rfl

@[simp] theorem zeroCurvStarGraph_adj_inr_inl (n : ℕ) [NeZero n] (i j : Fin n) :
    (zeroCurvStarGraph n).Adj (Sum.inr i) (Sum.inl j) ↔ j = 0 ∧ i.val + 1 < n := Iff.rfl

/-- In `zeroCurvStarGraph n`, the left community `leftCommunityFinset n` is a community. -/
theorem isCommunity_left_zeroCurvStarGraph {n : ℕ} [NeZero n] :
    IsCommunity (zeroCurvStarGraph n) (leftCommunityFinset n) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨Finset.card_pos.1 (by rw [card_leftCommunityFinset]; exact hpos), fun u hu v hv huv ↦ ?_⟩
  rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_leftCommunityFinset n v).1 hv with ⟨j, rfl⟩
  exact fun h ↦ huv (congrArg Sum.inl h)

/-- In `zeroCurvStarGraph n`, the right community `rightCommunityFinset n` is a community. -/
theorem isCommunity_right_zeroCurvStarGraph {n : ℕ} [NeZero n] :
    IsCommunity (zeroCurvStarGraph n) (rightCommunityFinset n) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨Finset.card_pos.1 (by rw [card_rightCommunityFinset]; exact hpos), fun u hu v hv huv ↦ ?_⟩
  rcases (mem_rightCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
  exact fun h ↦ huv (congrArg Sum.inr h)

/-- The number of intercommunity edges between `leftCommunityFinset n` and `rightCommunityFinset n`
in `zeroCurvStarGraph n` is $n - 1$. -/
theorem card_intercommunityEdgesBetween_zeroCurvStarGraph {n : ℕ} [NeZero n] :
    (intercommunityEdgesBetween (zeroCurvStarGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n)).card = n - 1 := by
  classical
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase ilast
  have hS_mem : ∀ j : Fin n, j ∈ S ↔ j.val + 1 < n := fun j ↦ by
    rw [Finset.mem_erase, ne_eq, Fin.ext_iff]; simp only [Finset.mem_univ, and_true, ilast]
    have hj := j.isLt; omega
  have hmap : intercommunityEdgesBetween (zeroCurvStarGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n) =
        S.map ⟨fun j : Fin n ↦ s(Sum.inl 0, Sum.inr j), fun i j h ↦ by
          rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h2
          · nomatch h1⟩ := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_intercommunityEdgesBetween, Finset.mem_map]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨huv, u', hu', v', hv', heq⟩
        rcases (mem_leftCommunityFinset n u').1 hu' with ⟨i, rfl⟩
        rcases (mem_rightCommunityFinset n v').1 hv' with ⟨j, rfl⟩
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases huv with ⟨rfl, hj⟩; exact ⟨j, (hS_mem j).2 hj, rfl⟩
        · rcases huv with ⟨rfl, hj⟩; exact ⟨j, (hS_mem j).2 hj, Sym2.eq_swap⟩
      · rintro ⟨j, hjS, h⟩; have hj : j.val + 1 < n := (hS_mem j).1 hjS
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨rfl, hj⟩, Sum.inl 0, (mem_leftCommunityFinset n _).2 ⟨0, rfl⟩,
            Sum.inr j, (mem_rightCommunityFinset n _).2 ⟨j, rfl⟩, rfl⟩
        · exact ⟨⟨rfl, hj⟩, Sum.inl 0, (mem_leftCommunityFinset n _).2 ⟨0, rfl⟩,
            Sum.inr j, (mem_rightCommunityFinset n _).2 ⟨j, rfl⟩, Sym2.eq_swap⟩
  rw [hmap, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- The hub `Sum.inl 0` in `zeroCurvStarGraph n` has degree $2(n - 1)$. -/
theorem zeroCurvStarGraph_degree_inl_zero (n : ℕ) [NeZero n] :
    (zeroCurvStarGraph n).degree (Sum.inl 0) = 2 * (n - 1) := by
  classical
  have hne : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let ilast : Fin n := ⟨n - 1, by omega⟩
  rw [← (zeroCurvStarGraph n).card_neighborFinset_eq_degree]
  have hset : (zeroCurvStarGraph n).neighborFinset (Sum.inl 0) =
      (Finset.univ.erase (0 : Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.erase ilast).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp [ne_comm]
    | inr j =>
      simp only [zeroCurvStarGraph_adj_inl_inr, true_and, Finset.mem_union, Finset.mem_map,
        Finset.mem_erase, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, reduceCtorEq,
        and_false, exists_false, Sum.inr.injEq, false_or]
      refine ⟨fun hj ↦ ⟨j, fun h ↦ ?_, rfl⟩, fun ⟨k, hk, h⟩ ↦ ?_⟩
      · have hval := congrArg Fin.val h; dsimp [ilast] at hval; omega
      · subst h; have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hk (Fin.ext h); omega
  have hdisj : Disjoint
      ((Finset.univ.erase (0 : Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.erase ilast).map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.2 (by
      rintro _ h1 h2; simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨i, _, rfl⟩; rcases h2 with ⟨j, _, h⟩; nomatch h)
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Each connected right-community vertex `Sum.inr j` ($j < n - 1$) in `zeroCurvStarGraph n` has
degree $n$. -/
theorem zeroCurvStarGraph_degree_inr {n : ℕ} [NeZero n] (j : Fin n) (hj : j.val + 1 < n) :
    (zeroCurvStarGraph n).degree (Sum.inr j) = n := by
  classical
  have hne : 1 ≤ n := by omega
  rw [← (zeroCurvStarGraph n).card_neighborFinset_eq_degree]
  have hset : (zeroCurvStarGraph n).neighborFinset (Sum.inr j) =
      {Sum.inl (0 : Fin n)} ∪
        (Finset.univ.erase j).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp [hj]
    | inr k => simp [ne_comm]
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_comm, Nat.sub_add_cancel hne]

/-- For $n \ge 3$, the matching configuration `zeroCurvGraph n` and the star configuration
`zeroCurvStarGraph n` are not isomorphic, since the hub `Sum.inl 0` has degree $2(n - 1) > n$
while every vertex of `zeroCurvGraph n` has degree at most $n$. -/
theorem not_iso_zeroCurvGraph_zeroCurvStarGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    IsEmpty (zeroCurvGraph n ≃g zeroCurvStarGraph n) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  have hdeg_eq : (zeroCurvGraph n).degree (e.symm (Sum.inl 0)) =
      (zeroCurvStarGraph n).degree (Sum.inl 0) := by
    rw [← (zeroCurvGraph n).card_neighborFinset_eq_degree,
      ← (zeroCurvStarGraph n).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      simpa using e.map_adj_iff.2 hw
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact e.symm.map_adj_iff.2 hw
  have hle := zeroCurvGraph_degree_le (e.symm (Sum.inl 0))
  rw [hdeg_eq, zeroCurvStarGraph_degree_inl_zero] at hle
  omega

/-! ### 2. Kantorovich Potential and Optimal Coupling on `zeroCurvStarGraph n` -/

/-- Kantorovich potential on `zeroCurvStarGraph n`: $f(a_i) = 0$ ($i \neq 0$), $f(a_0) = -1$,
$f(b_k) = -2$ ($k \le n - 2$), $f(b_{n-1}) = -3$. -/
def zeroCurvStarPotential (n : ℕ) [NeZero n] : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => if i = 0 then -1 else 0
  | Sum.inr k => if k.val + 1 < n then -2 else -3

/-- `zeroCurvStarPotential n` is `1`-Lipschitz on `zeroCurvStarGraph n`. -/
theorem lipschitz_zeroCurvStarPotential (n : ℕ) [NeZero n] :
    ∀ u v : Fin n ⊕ Fin n, (zeroCurvStarGraph n).Adj u v →
      |zeroCurvStarPotential n u - zeroCurvStarPotential n v| ≤ 1 := by
  intro u v huv
  cases u <;> cases v
  · dsimp only [zeroCurvStarPotential]; split_ifs <;> norm_num
  · rcases huv with ⟨rfl, hj⟩; simp [zeroCurvStarPotential, hj]; norm_num
  · rcases huv with ⟨rfl, hi⟩; simp [zeroCurvStarPotential, hi]; norm_num
  · dsimp only [zeroCurvStarPotential]; split_ifs <;> norm_num

/-- Phase-1 transference plan on `zeroCurvStarGraph n` for edge `(Sum.inl 0, Sum.inr j₀)`
($j_0 < n - 1$), keeping mass $\frac{1-\alpha}{2(n-1)}$ fixed at $\mathrm{inr}(k) \to
\mathrm{inr}(k)$ ($k < n - 1, k \neq j_0$) and shifting $\frac{1-\alpha}{2(n-1)}$ along
$\mathrm{inr}(j_0) \to \mathrm{inr}(n - 1)$. -/
def zeroCurvStarPhase1 {n : ℕ} (α : ℝ) (j₀ : Fin n) :
    (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ
  | Sum.inr k, Sum.inr l =>
    if k.val + 1 < n then
      if k = j₀ then if l.val + 1 = n then (1 - α) / (2 * (n - 1 : ℝ)) else 0
      else if l = k then (1 - α) / (2 * (n - 1 : ℝ)) else 0
    else 0
  | _, _ => 0

/-- Residual source weight on `zeroCurvStarGraph n` after subtracting `zeroCurvStarPhase1`, which
equals $m_{a_0}^\alpha$ restricted to the left community $A$. -/
def zeroCurvStarSourceRem {n : ℕ} [NeZero n] (α : ℝ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inl i)
  | Sum.inr _ => 0

/-- Residual target weight on `zeroCurvStarGraph n` after subtracting column sums of
`zeroCurvStarPhase1` from $m_{b_{j_0}}^\alpha$. -/
def zeroCurvStarTargetRem {n : ℕ} [NeZero n] (α : ℝ) (j₀ : Fin n) (v : Fin n ⊕ Fin n) : ℝ :=
  lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) v -
    ∑ u : Fin n ⊕ Fin n, zeroCurvStarPhase1 α j₀ u v

/-- Full transference plan on `zeroCurvStarGraph n` between $m_{a_0}^\alpha$ and
$m_{b_{j_0}}^\alpha$ achieving cost $1$: combines `zeroCurvStarPhase1` with the product coupling of
`zeroCurvStarSourceRem` and `zeroCurvStarTargetRem` normalized by $\frac{1+\alpha}{2} > 0$. -/
def zeroCurvStarCoupling {n : ℕ} [NeZero n] (α : ℝ) (j₀ : Fin n)
    (u v : Fin n ⊕ Fin n) : ℝ :=
  zeroCurvStarPhase1 α j₀ u v +
    zeroCurvStarSourceRem α u * zeroCurvStarTargetRem α j₀ v / ((1 + α) / 2)

private lemma sum_zeroCurvStarPhase1_row {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : ℝ) (j₀ : Fin n)
    (u : Fin n ⊕ Fin n) :
    (∑ v : Fin n ⊕ Fin n, zeroCurvStarPhase1 α j₀ u v) + zeroCurvStarSourceRem α u =
      lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) u := by
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hdeg : ((zeroCurvStarGraph n).degree (Sum.inl 0) : ℝ) = 2 * (n - 1 : ℝ) := by
    rw [zeroCurvStarGraph_degree_inl_zero]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]
  cases u with
  | inl i =>
    rw [Finset.sum_eq_zero fun v _ ↦ (rfl : zeroCurvStarPhase1 α j₀ (Sum.inl i) v = 0), zero_add]
    rfl
  | inr k =>
    dsimp only [zeroCurvStarSourceRem]; rw [add_zero, Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero fun i _ ↦ (rfl : zeroCurvStarPhase1 α j₀ (Sum.inr k) (Sum.inl i) = 0),
      zero_add]
    by_cases hk : k.val + 1 < n
    · by_cases hkj : k = j₀
      · rw [hkj] at hk ⊢; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ilast)]
        have hrem : ∑ l ∈ Finset.univ.erase ilast,
            zeroCurvStarPhase1 α j₀ (Sum.inr j₀) (Sum.inr l) = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            have hne : l ≠ ilast := (Finset.mem_erase.1 hl).1
            have hval : l.val + 1 ≠ n := by
              have := l.isLt; intro h; apply hne; ext; dsimp [ilast]; omega
            simp [zeroCurvStarPhase1, hk, hval]
        have hilast : ilast.val + 1 = n := by dsimp [ilast]; omega
        rw [hrem, add_zero]
        dsimp only [zeroCurvStarPhase1]
        simp only [hk, ↓reduceIte, hilast]
        have hadj_0j₀ : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr j₀) := ⟨rfl, hk⟩
        rw [lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_0j₀, hdeg]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hrem : ∑ l ∈ Finset.univ.erase k,
            zeroCurvStarPhase1 α j₀ (Sum.inr k) (Sum.inr l) = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            simp [zeroCurvStarPhase1, hk, hkj, (Finset.mem_erase.1 hl).1]
        rw [hrem, add_zero]
        dsimp only [zeroCurvStarPhase1]
        simp only [hk, ↓reduceIte, hkj]
        have hadj_0k : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr k) := ⟨rfl, hk⟩
        rw [lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_0k, hdeg]
    · rw [Finset.sum_eq_zero fun l _ ↦ by simp [zeroCurvStarPhase1, hk]]
      exact (lazyNeighborWeight_of_not_adj (zeroCurvStarGraph n) α
        (by simp) (by simp [hk])).symm

private lemma sum_zeroCurvStarPhase1_col {n : ℕ} (α : ℝ)
    (j₀ : Fin n) (hj₀ : j₀.val + 1 < n) (v : Fin n ⊕ Fin n) :
    ∑ u : Fin n ⊕ Fin n, zeroCurvStarPhase1 α j₀ u v =
      match v with
      | Sum.inl _ => 0
      | Sum.inr l => if l = j₀ then 0 else (1 - α) / (2 * (n - 1 : ℝ)) := by
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_zero fun i _ ↦ (rfl : zeroCurvStarPhase1 α j₀ (Sum.inl i) v = 0), zero_add]
  cases v with
  | inl i => exact Finset.sum_eq_zero fun k _ ↦ rfl
  | inr l =>
    by_cases hlj : l = j₀
    · rw [hlj]; simp only [↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [zeroCurvStarPhase1]
      by_cases hk : k.val + 1 < n
      · by_cases hkj : k = j₀
        · rw [hkj]; have hne : j₀.val + 1 ≠ n := by omega
          simp [hj₀, hne]
        · simp [hk, hkj, Ne.symm hkj]
      · simp [hk]
    · simp only [hlj, ↓reduceIte]
      by_cases hll : l.val + 1 < n
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
        have hrem : ∑ k ∈ Finset.univ.erase l,
            zeroCurvStarPhase1 α j₀ (Sum.inr k) (Sum.inr l) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hne : k ≠ l := (Finset.mem_erase.1 hk).1
            dsimp only [zeroCurvStarPhase1]; have hval : l.val + 1 ≠ n := by omega
            split_ifs <;> simp_all [Ne.symm hne]
        rw [hrem, add_zero]; simp [zeroCurvStarPhase1, hll, hlj]
      · have hval : l.val + 1 = n := by have := l.isLt; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hrem : ∑ k ∈ Finset.univ.erase j₀,
            zeroCurvStarPhase1 α j₀ (Sum.inr k) (Sum.inr l) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hne : k ≠ j₀ := (Finset.mem_erase.1 hk).1
            dsimp only [zeroCurvStarPhase1]
            by_cases hkl : l = k
            · rw [← hkl]; simp [hll]
            · simp [hne, hkl]
        rw [hrem, add_zero]; simp [zeroCurvStarPhase1, hj₀, hval]

private lemma sum_zeroCurvStarSourceRem {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : ℝ) :
    ∑ u : Fin n ⊕ Fin n, zeroCurvStarSourceRem α u = (1 + α) / 2 := by
  have hdeg : ((zeroCurvStarGraph n).degree (Sum.inl 0) : ℝ) = 2 * (n - 1 : ℝ) := by
    rw [zeroCurvStarGraph_degree_inl_zero]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_zero fun k _ ↦ (rfl : zeroCurvStarSourceRem (n := n) α (Sum.inr k) = 0),
    add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  have h0 : zeroCurvStarSourceRem (n := n) α (Sum.inl 0) = α := by
    dsimp only [zeroCurvStarSourceRem]
    exact lazyNeighborWeight_self (zeroCurvStarGraph n) α (Sum.inl 0)
  have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin n),
      zeroCurvStarSourceRem (n := n) α (Sum.inl i) = (1 - α) / (2 * (n - 1 : ℝ)) := fun i hi ↦ by
    have hne : i ≠ 0 := (Finset.mem_erase.1 hi).1
    dsimp only [zeroCurvStarSourceRem]
    have hadj_0i : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inl i) := hne.symm
    rw [lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_0i, hdeg]
  rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  field_simp [hn1]; ring

private lemma isDiscreteCoupling_zeroCurvStarCoupling {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (j₀ : Fin n) (hj₀ : j₀.val + 1 < n) :
    MeasureTheory.IsDiscreteCoupling
      (lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0))
      (lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀))
      (zeroCurvStarCoupling α j₀) := by
  have hadj : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr j₀) := ⟨rfl, hj₀⟩
  have hS_pos : 0 < (1 + α) / 2 := by linarith
  have hS_ne : (1 + α) / 2 ≠ 0 := ne_of_gt hS_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hdeg_y : ((zeroCurvStarGraph n).degree (Sum.inr j₀) : ℝ) = n := by
    exact_mod_cast zeroCurvStarGraph_degree_inr j₀ hj₀
  have hμx := isWeightVec_lazyNeighborWeight (zeroCurvStarGraph n) hα₀ hα₁
    ((zeroCurvStarGraph n).degree_pos_of_adj hadj)
  have hμy := isWeightVec_lazyNeighborWeight (zeroCurvStarGraph n) hα₀ hα₁
    ((zeroCurvStarGraph n).degree_pos_of_adj hadj.symm)
  have hsum_rem_u := sum_zeroCurvStarSourceRem (n := n) hn α
  have hsum_rem_v : ∑ v : Fin n ⊕ Fin n, zeroCurvStarTargetRem α j₀ v = (1 + α) / 2 := by
    dsimp only [zeroCurvStarTargetRem]; rw [Finset.sum_sub_distrib, hμy.sum_eq_one, Finset.sum_comm]
    have h1 : (∑ u : Fin n ⊕ Fin n,
        ((∑ v : Fin n ⊕ Fin n, zeroCurvStarPhase1 α j₀ u v) + zeroCurvStarSourceRem α u)) = 1 := by
      rw [Finset.sum_congr rfl fun u _ ↦ sum_zeroCurvStarPhase1_row hn α j₀ u, hμx.sum_eq_one]
    rw [Finset.sum_add_distrib, hsum_rem_u] at h1; linarith
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · refine add_nonneg ?_ (div_nonneg (mul_nonneg ?_ ?_) (le_of_lt hS_pos))
    · cases u <;> cases v <;> try exact le_rfl
      dsimp only [zeroCurvStarPhase1]; split_ifs <;> positivity
    · cases u with | inl i => exact hμx.nonneg (Sum.inl i) | inr _ => exact le_rfl
    · dsimp only [zeroCurvStarTargetRem]; rw [sum_zeroCurvStarPhase1_col α j₀ hj₀ v]
      cases v with
      | inl i => rw [sub_zero]; exact hμy.nonneg (Sum.inl i)
      | inr l =>
        by_cases hlj : l = j₀
        · simp only [hlj, ↓reduceIte, sub_zero]; exact hμy.nonneg (Sum.inr j₀)
        · simp only [hlj, ↓reduceIte, sub_nonneg]
          have hly : lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) (Sum.inr l) =
              (1 - α) / n := by
            have hadj_j₀l : (zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr l) := Ne.symm hlj
            rw [lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_j₀l, hdeg_y]
          rw [hly]; exact div_le_div_of_nonneg_left (by linarith) hn_pos (by linarith)
  · dsimp only [zeroCurvStarCoupling]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_rem_v,
      mul_div_cancel_right₀ _ hS_ne]
    exact sum_zeroCurvStarPhase1_row hn α j₀ u
  · dsimp only [zeroCurvStarCoupling]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_rem_u,
      mul_div_cancel_left₀ _ hS_ne]
    dsimp only [zeroCurvStarTargetRem]; ring

/-- For two complete communities of size $(n, n)$ ($n \ge 2$), the star configuration
`zeroCurvStarGraph n` with $n - 1$ intercommunity edges emanating from `Sum.inl 0` to
`Sum.inr j₀` ($j_0 < n - 1$) satisfies $\kappa^\alpha(\mathrm{inl}(0), \mathrm{inr}(j_0)) = 0$
on every intercommunity edge for all $\alpha \in [0, 1]$. -/
theorem remark_zero_curv_star {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (j₀ : Fin n) (hj₀ : j₀.val + 1 < n) :
    lazyOllivierRicci (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inr j₀) = 0 := by
  have hadj : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr j₀) := ⟨rfl, hj₀⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hilast_not : ¬(ilast.val + 1 < n) := by dsimp [ilast]; omega
  have hj₀_ne_last : j₀ ≠ ilast := fun h ↦ hilast_not (h ▸ hj₀)
  have hW := isDiscreteCoupling_zeroCurvStarCoupling hn hα₀ hα₁ j₀ hj₀
  have hdist : ∀ u v : Fin n ⊕ Fin n,
      zeroCurvStarCoupling α j₀ u v ≠ 0 →
        ((zeroCurvStarGraph n).dist u v : ℝ) ≤
          zeroCurvStarPotential n u - zeroCurvStarPotential n v := by
    intro u v hnz
    have hcases : zeroCurvStarPhase1 α j₀ u v ≠ 0 ∨
        (zeroCurvStarSourceRem α u ≠ 0 ∧ zeroCurvStarTargetRem α j₀ v ≠ 0) := by
      by_cases h1 : zeroCurvStarPhase1 α j₀ u v = 0
      · refine Or.inr ⟨fun h2 ↦ hnz (by simp [zeroCurvStarCoupling, h1, h2]),
          fun h3 ↦ hnz (by simp [zeroCurvStarCoupling, h1, h3])⟩
      · exact Or.inl h1
    rcases hcases with h1 | ⟨hu, hv⟩
    · cases u with
      | inl _ => exact absurd rfl h1
      | inr k =>
        cases v with
        | inl _ => exact absurd rfl h1
        | inr l =>
          dsimp only [zeroCurvStarPhase1] at h1
          by_cases hk : k.val + 1 < n
          · by_cases hkj : k = j₀
            · rw [hkj] at h1 hk ⊢
              by_cases hln : l.val + 1 = n
              · have hnot : ¬(l.val + 1 < n) := by omega
                have hadj_kl : (zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr l) :=
                  fun h ↦ hnot (h ▸ hk)
                rw [(zeroCurvStarGraph n).dist_eq_one_iff_adj.2 hadj_kl]
                simp [zeroCurvStarPotential, hk, hnot]; norm_num
              · simp [hk, hln] at h1
            · by_cases hlk : l = k
              · rw [hlk]; simp
              · simp [hk, hkj, hlk] at h1
          · simp [hk] at h1
    · cases u with
      | inr _ => exact absurd rfl hu
      | inl i =>
        cases v with
        | inl i' =>
          have hi'0 : i' = 0 := by
            by_contra hne; apply hv
            rw [zeroCurvStarTargetRem, sum_zeroCurvStarPhase1_col α j₀ hj₀ (Sum.inl i'), sub_zero]
            have hne_v : Sum.inl i' ≠ (Sum.inr j₀ : Fin n ⊕ Fin n) := fun h ↦ by nomatch h
            have hnot_adj : ¬(zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inl i') := by simp [hne]
            exact lazyNeighborWeight_of_not_adj (zeroCurvStarGraph n) α hne_v hnot_adj
          rw [hi'0]
          by_cases hi0 : i = 0
          · rw [hi0]; simp
          · have hadj_i0 : (zeroCurvStarGraph n).Adj (Sum.inl i) (Sum.inl 0) := hi0
            rw [(zeroCurvStarGraph n).dist_eq_one_iff_adj.2 hadj_i0]
            simp [zeroCurvStarPotential, hi0]
        | inr l =>
          by_cases hi0 : i = 0
          · rw [hi0]
            by_cases hll : l.val + 1 < n
            · have hadj_0l : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr l) := ⟨rfl, hll⟩
              rw [(zeroCurvStarGraph n).dist_eq_one_iff_adj.2 hadj_0l]
              simp [zeroCurvStarPotential, hll]; norm_num
            · have hstep2 : (zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr l) :=
                fun h ↦ hll (h ▸ hj₀)
              have hd2 : ((zeroCurvStarGraph n).dist (Sum.inl 0) (Sum.inr l) : ℝ) ≤ 2 := by
                exact_mod_cast ((zeroCurvStarGraph n).dist_le (SimpleGraph.Walk.cons hadj
                  (SimpleGraph.Walk.cons hstep2 SimpleGraph.Walk.nil))).trans_eq (by simp)
              have hpot : zeroCurvStarPotential n (Sum.inl 0) -
                  zeroCurvStarPotential n (Sum.inr l) = 2 := by
                simp [zeroCurvStarPotential, hll]; norm_num
              linarith
          · have hstep0 : (zeroCurvStarGraph n).Adj (Sum.inl i) (Sum.inl 0) := hi0
            by_cases hll : l.val + 1 < n
            · have hstep1 : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr l) := ⟨rfl, hll⟩
              have hd2 : ((zeroCurvStarGraph n).dist (Sum.inl i) (Sum.inr l) : ℝ) ≤ 2 := by
                exact_mod_cast ((zeroCurvStarGraph n).dist_le (SimpleGraph.Walk.cons hstep0
                  (SimpleGraph.Walk.cons hstep1 SimpleGraph.Walk.nil))).trans_eq (by simp)
              have hpot : zeroCurvStarPotential n (Sum.inl i) -
                  zeroCurvStarPotential n (Sum.inr l) = 2 := by
                simp [zeroCurvStarPotential, hi0, hll]
              linarith
            · have hstep2 : (zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr l) :=
                fun h ↦ hll (h ▸ hj₀)
              have hd3 : ((zeroCurvStarGraph n).dist (Sum.inl i) (Sum.inr l) : ℝ) ≤ 3 := by
                exact_mod_cast SimpleGraph.dist_le_three_of_adj_of_adj (zeroCurvStarGraph n)
                  hadj hstep0.symm hstep2
              have hpot : zeroCurvStarPotential n (Sum.inl i) -
                  zeroCurvStarPotential n (Sum.inr l) = 3 := by
                simp [zeroCurvStarPotential, hi0, hll]
              linarith
  rw [lazyOllivierRicci_eq_of_lipschitz_and_coupling (zeroCurvStarGraph n) hα₀ hα₁ hadj
    (lipschitz_zeroCurvStarPotential n) hW hdist]
  have hsum : (∑ z : Fin n ⊕ Fin n, zeroCurvStarPotential n z *
      (lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) z -
        lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z)) = 1 := by
    have hdeg_x : ((zeroCurvStarGraph n).degree (Sum.inl 0) : ℝ) = 2 * (n - 1 : ℝ) := by
      rw [zeroCurvStarGraph_degree_inl_zero]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hdeg_y : ((zeroCurvStarGraph n).degree (Sum.inr j₀) : ℝ) = n := by
      exact_mod_cast zeroCurvStarGraph_degree_inr j₀ hj₀
    have hμy := isWeightVec_lazyNeighborWeight (zeroCurvStarGraph n) hα₀ hα₁
      ((zeroCurvStarGraph n).degree_pos_of_adj hadj.symm)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hx : (∑ z : Fin n ⊕ Fin n, zeroCurvStarPotential n z *
        lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) z) = -1 := by
      rw [Fintype.sum_sum_type]
      have hxl : (∑ i : Fin n, zeroCurvStarPotential n (Sum.inl i) *
          lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inl i)) = -α := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
        have hrem : ∑ i ∈ Finset.univ.erase (0 : Fin n),
            zeroCurvStarPotential n (Sum.inl i) *
              lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inl i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [zeroCurvStarPotential, (Finset.mem_erase.1 hi).1]
        rw [hrem, add_zero, lazyNeighborWeight_self]
        simp [zeroCurvStarPotential]
      have hxr : (∑ k : Fin n, zeroCurvStarPotential n (Sum.inr k) *
          lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inr k)) = -(1 - α) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ilast)]
        have hlast0 : zeroCurvStarPotential n (Sum.inr ilast) *
            lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inr ilast) = 0 := by
          rw [lazyNeighborWeight_of_not_adj (zeroCurvStarGraph n) α (by simp)
            (by simp [hilast_not]), mul_zero]
        have hrest : ∀ k ∈ Finset.univ.erase ilast,
            zeroCurvStarPotential n (Sum.inr k) *
              lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inl 0) (Sum.inr k) =
                (-2 : ℝ) * ((1 - α) / (2 * (n - 1 : ℝ))) := fun k hk ↦ by
          have hne : k ≠ ilast := (Finset.mem_erase.1 hk).1
          have hlt : k.val + 1 < n := by
            have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
          have hadj_0k : (zeroCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr k) := ⟨rfl, hlt⟩
          rw [lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_0k, hdeg_x]
          simp [zeroCurvStarPotential, hlt]
        rw [hlast0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        field_simp [hn1]
      rw [hxl, hxr]; ring
    have hy : (∑ z : Fin n ⊕ Fin n, zeroCurvStarPotential n z *
        lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z) = -2 := by
      have hdecomp : ∀ z : Fin n ⊕ Fin n,
          zeroCurvStarPotential n z *
            lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z =
            (-2 : ℝ) * lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z +
              (zeroCurvStarPotential n z + 2) *
                lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z := fun z ↦ by ring
      rw [Finset.sum_congr rfl fun z _ ↦ hdecomp z, Finset.sum_add_distrib, ← Finset.mul_sum,
        hμy.sum_eq_one, mul_one]
      have hcancel : (∑ z : Fin n ⊕ Fin n, (zeroCurvStarPotential n z + 2) *
          lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) z) = 0 := by
        rw [Fintype.sum_sum_type]
        have hyl : (∑ i : Fin n, (zeroCurvStarPotential n (Sum.inl i) + 2) *
            lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) (Sum.inl i)) =
              (1 - α) / n := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
          have hrem : ∑ i ∈ Finset.univ.erase (0 : Fin n),
              (zeroCurvStarPotential n (Sum.inl i) + 2) *
                lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) (Sum.inl i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
              rw [lazyNeighborWeight_of_not_adj (zeroCurvStarGraph n) α (by simp)
                (by simp [hi0]), mul_zero]
          rw [hrem, add_zero, lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj.symm, hdeg_y]
          simp [zeroCurvStarPotential]; ring
        have hyr : (∑ k : Fin n, (zeroCurvStarPotential n (Sum.inr k) + 2) *
            lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) (Sum.inr k)) =
              -((1 - α) / n) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ilast)]
          have hrem : ∑ k ∈ Finset.univ.erase ilast,
              (zeroCurvStarPotential n (Sum.inr k) + 2) *
                lazyNeighborWeight (zeroCurvStarGraph n) α (Sum.inr j₀) (Sum.inr k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hne : k ≠ ilast := (Finset.mem_erase.1 hk).1
              have hlt : k.val + 1 < n := by
                have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
              simp [zeroCurvStarPotential, hlt]
          have hadj_j₀_last : (zeroCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr ilast) :=
            hj₀_ne_last
          rw [hrem, add_zero, lazyNeighborWeight_of_adj (zeroCurvStarGraph n) α hadj_j₀_last,
            hdeg_y]
          simp [zeroCurvStarPotential, hilast_not]; ring
        rw [hyl, hyr, add_neg_cancel]
      rw [hcancel, add_zero]
    rw [hx, hy]; ring
  rw [hsum, sub_self]

/-- Non-uniqueness of zero-curvature intercommunity configurations for $n \ge 3$:
`zeroCurvStarGraph n` partitions `Fin n ⊕ Fin n` into two disjoint complete communities of size $n$
joined by $n - 1$ intercommunity edges, is not isomorphic to `zeroCurvGraph n`, and satisfies
$\kappa^\alpha(u, v) = 0$ on every intercommunity edge for all $\alpha \in [0, 1]$. -/
theorem remark_zero_curv_nonunique {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsCommunity (zeroCurvStarGraph n) (leftCommunityFinset n) ∧
    IsCommunity (zeroCurvStarGraph n) (rightCommunityFinset n) ∧
    Disjoint (leftCommunityFinset n) (rightCommunityFinset n) ∧
    leftCommunityFinset n ∪ rightCommunityFinset n = Finset.univ ∧
    (intercommunityEdgesBetween (zeroCurvStarGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n)).card = n - 1 ∧
    IsEmpty (zeroCurvGraph n ≃g zeroCurvStarGraph n) ∧
    ∀ u ∈ leftCommunityFinset n, ∀ v ∈ rightCommunityFinset n,
      (zeroCurvStarGraph n).Adj u v →
        lazyOllivierRicci (zeroCurvStarGraph n) α u v = 0 := by
  refine ⟨isCommunity_left_zeroCurvStarGraph, isCommunity_right_zeroCurvStarGraph,
    disjoint_left_rightCommunityFinset n, union_left_rightCommunityFinset n,
    card_intercommunityEdgesBetween_zeroCurvStarGraph,
    not_iso_zeroCurvGraph_zeroCurvStarGraph hn, ?_⟩
  intro u hu v hv huv
  rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
  rcases huv with ⟨rfl, hj⟩
  exact remark_zero_curv_star (by omega) hα₀ hα₁ j hj

end Papers.arxiv_2407_06197

end
