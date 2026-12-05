module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hamid Beigy, Mohammad Mahini, Salman Qadami, and
Morteza Saghafian, "Approximating Simplet Frequency Distribution for Simplicial Complexes",
arXiv:2402.16777 (v1), https://arxiv.org/abs/2402.16777v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2402_16777.Simplet

/-!
# Simplet Uniform Sampling Markov Chain

Formalization of Section 3.2, Section 3.3 Lemma 3.4, and the sound components of Section 3.3
Lemma 3.5 of Beigy, Mahini, Qadami, and Saghafian, *Approximating Simplet Frequency Distribution
for Simplicial Complexes* (`arXiv:2402.16777v1`), under standard Lean axioms.

## Main declarations

- **Section 3.2 (state graph and Metropolis chain)**:
  - `Papers.arxiv_2402_16777.simpletGraph`, `simpletGraph_def`, `simpletGraph_adj_iff`,
    `simpletGraph_adj_iff_add_remove_replace`, `instDecidableRelSimpletGraphAdj`.
  - `simpletTransitionMatrix`, `simpletTransitionMatrix_def`,
    `simpletTransitionMatrix_apply_self`, `simpletTransitionMatrix_apply_of_ne`,
    `simpletTransitionMatrix_apply_of_adj`,
    `simpletTransitionMatrix_apply_eq_zero_of_not_adj_of_ne`,
    `simpletTransitionMatrix_pos_of_adj`, `simpletTransitionMatrix_nonneg`.
  - `isSymm_simpletTransitionMatrix`, `isStochasticMatrix_simpletTransitionMatrix`,
    `isReversibleMeasure_simpletTransitionMatrix_uniform`,
    `isStationaryMeasure_simpletTransitionMatrix_uniform`, `exists_triangle_simpletGraph`.
- **Section 3.3 Lemma 3.4 (maximum degree of $\mathcal{P}_{\mathcal{K}}^m$)**:
  - `degree_simpletGraph_le`, `degree_simpletGraph_le_sq_mul_maxDegree_add`,
    `maxDegree_simpletGraph_le_sq_mul_maxDegree_add`,
    `maxDegree_simpletGraph_le_two_mul_sq_mul_maxDegree`.
- **Section 3.2 & Lemma 3.5 (diameter, primitivity, convergence, and sound mixing bounds)**:
  - `reachable_and_dist_simpletGraph_le_diam_add_sub_one`, `reachable_simpletGraph`,
    `dist_simpletGraph_le_diam_add_sub_one`, `connected_simpletGraph`.
  - `diam_simpletGraph_le_diam_add_sub_one`, `diam_simpletGraph_le_diam_add`,
    `diam_simpletGraph_top_fin_three`, `diam_simpletGraph_top_fin_three_ne_diam_add`.
  - `isIrreducible_simpletTransitionMatrix`, `isAperiodic_simpletTransitionMatrix`,
    `isPrimitive_simpletTransitionMatrix`, `tendsto_maxTvDist_simpletTransitionMatrix`.
  - `card_simplet_le_card_pow`,
    `mixingTime_simpletTransitionMatrix_le_relaxationTime_mul_log_card_simplet`,
    `mixingTime_simpletTransitionMatrix_le_relaxationTime_mul`,
    `log_card_mul_maxDegree_mul_diam_sq_simpletGraph_le`.

## Source correspondence and formalization notes

- `eurocg24.tex`: Section 3.2 (lines 267–275), Lemma 3.4
  (lines 290–297), and Lemma 3.5 (lines 299–312).
- In Lemma 3.5 (line 309), the walk construction yields the inequality
  $\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^m) \le \mathrm{diam}(\mathcal{K}) + m - 1 \le
  \mathrm{diam}(\mathcal{K}) + m$ rather than literal equality
  (`diam_simpletGraph_top_fin_three_ne_diam_add`).
- The headline polynomial mixing-time bound of Lemma 3.5 (lines 299–312) does not hold as stated
  (disproved in `Papers.arxiv_2402_16777.MixingTimeRefutation`), and Corollary 3.6
  (lines 314–318), which strictly depends on Lemma 3.5, is consequently omitted. See
  `Papers/arxiv_2402_16777/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2402_16777

open scoped BigOperators ENNReal Matrix Topology
open AbstractSimplicialComplex Filter

/-! ### 1. Simplet State Graph $\mathcal{P}_{\mathcal{K}}^m$ and Metropolis Matrix -/

section SimpletMarkovChain
variable {V : Type*} [Fintype V]

/-- The simplet state graph $\mathcal{P}_{\mathcal{K}}^m$ on `Simplet K m`: two distinct simplets
$s \ne s'$ are adjacent iff $|s \setminus s'| \le 1$ and $|s' \setminus s| \le 1$. -/
def simpletGraph (K : AbstractSimplicialComplex V) (m : ℕ) : SimpleGraph (Simplet K m) where
  Adj s s' :=
    have := Classical.decEq V
    s ≠ s' ∧ (s.val \ s'.val).card ≤ 1 ∧ (s'.val \ s.val).card ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidability of adjacency in `simpletGraph K m`. -/
noncomputable instance instDecidableRelSimpletGraphAdj (K : AbstractSimplicialComplex V) (m : ℕ) :
    DecidableRel (simpletGraph K m).Adj := Classical.decRel _

/-- Definitional expansion of adjacency in `simpletGraph`. -/
theorem simpletGraph_def (K : AbstractSimplicialComplex V) (m : ℕ) (s s' : Simplet K m) :
    (simpletGraph K m).Adj s s' =
      (have := Classical.decEq V;
        s ≠ s' ∧ (s.val \ s'.val).card ≤ 1 ∧ (s'.val \ s.val).card ≤ 1) := by
  rfl

/-- Adjacency characterization in `simpletGraph K m` under `[DecidableEq V]`. -/
@[simp, grind =] theorem simpletGraph_adj_iff [DecidableEq V]
    {K : AbstractSimplicialComplex V} {m : ℕ} {s s' : Simplet K m} :
    (simpletGraph K m).Adj s s' ↔
      s ≠ s' ∧ (s.val \ s'.val).card ≤ 1 ∧ (s'.val \ s.val).card ≤ 1 := by
  rw [simpletGraph_def]; congr!

/-- Characterization of adjacency in $\mathcal{P}_{\mathcal{K}}^m$ by adding one vertex, removing
one vertex, or replacing one vertex. -/
theorem simpletGraph_adj_iff_add_remove_replace [DecidableEq V]
    {K : AbstractSimplicialComplex V} {m : ℕ} {s s' : Simplet K m} :
    (simpletGraph K m).Adj s s' ↔
      (∃ v ∉ s.val, s'.val = insert v s.val) ∨
      (∃ u ∈ s.val, s'.val = s.val.erase u) ∨
      (∃ u ∈ s.val, ∃ v ∉ s.val, s'.val = insert v (s.val.erase u)) := by
  rw [simpletGraph_adj_iff]; constructor
  · rintro ⟨hne, h1, h2⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with hc1 | hc1
    · have hsub : s.val ⊆ s'.val :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc1)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with hc2 | hc2
      · have hsub' : s'.val ⊆ s.val :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc2)
        exact (hne (Simplet.ext (Finset.Subset.antisymm hsub hsub'))).elim
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc2
        have hv_mem : v ∈ s'.val \ s.val := hv ▸ Finset.mem_singleton_self v
        refine Or.inl ⟨v, (Finset.mem_sdiff.mp hv_mem).2, ?_⟩
        rw [← Finset.sdiff_union_of_subset hsub, hv, Finset.singleton_union]
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hu_s : u ∈ s.val := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hinter : s'.val ∩ s.val = s.val.erase u := by
        rw [Finset.inter_comm, ← Finset.sdiff_sdiff_self_left, hu, Finset.sdiff_singleton_eq_erase]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with hc2 | hc2
      · refine Or.inr (Or.inl ⟨u, hu_s, ?_⟩)
        rw [← Finset.sdiff_union_inter s'.val s.val, Finset.card_eq_zero.mp hc2,
          Finset.empty_union, hinter]
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc2
        have hv_mem : v ∈ s'.val \ s.val := hv ▸ Finset.mem_singleton_self v
        refine Or.inr (Or.inr ⟨u, hu_s, v, (Finset.mem_sdiff.mp hv_mem).2, ?_⟩)
        rw [← Finset.sdiff_union_inter s'.val s.val, hv, Finset.singleton_union, hinter]
  · rintro (⟨v, hv, heq⟩ | ⟨u, hu, heq⟩ | ⟨u, hu, v, hv, heq⟩)
    · refine ⟨fun h ↦ hv (h ▸ heq ▸ Finset.mem_insert_self v s.val), ?_, ?_⟩
      · rw [heq, Finset.sdiff_insert_of_notMem hv, Finset.sdiff_self, Finset.card_empty]
        exact Nat.zero_le 1
      · rw [heq, Finset.insert_sdiff_of_notMem s.val hv, Finset.sdiff_self]; simp
    · refine ⟨fun h ↦ (Finset.notMem_erase u s.val) (heq ▸ h ▸ hu), ?_, ?_⟩
      · have hsub : s.val \ s'.val ⊆ {u} := fun x hx ↦ by
          rw [heq, Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_ne_iff] at hx
          exact Finset.mem_singleton.mpr (hx.2.resolve_right (not_not.mpr hx.1))
        exact (Finset.card_le_card hsub).trans (by simp)
      · rw [heq, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset u s.val)]; simp
    · refine ⟨fun h ↦ hv (h ▸ heq ▸ Finset.mem_insert_self v (s.val.erase u)), ?_, ?_⟩
      · have hsub : s.val \ s'.val ⊆ {u} := fun x hx ↦ by
          rw [heq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and_or,
            not_ne_iff] at hx
          exact Finset.mem_singleton.mpr (hx.2.2.resolve_right (not_not.mpr hx.1))
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : s'.val \ s.val ⊆ {v} := fun x hx ↦ by
          rw [heq, Finset.mem_sdiff, Finset.mem_insert] at hx
          exact Finset.mem_singleton.mpr
            (hx.1.resolve_right fun hxe ↦ hx.2 (Finset.mem_of_mem_erase hxe))
        exact (Finset.card_le_card hsub).trans (by simp)

/-- The Metropolis transition probability matrix $T$ on `Simplet K m`. -/
noncomputable def simpletTransitionMatrix (K : AbstractSimplicialComplex V) (m : ℕ) :
    Matrix (Simplet K m) (Simplet K m) ℝ := fun i j ↦
  if i = j then
    1 - ∑ k ∈ (simpletGraph K m).neighborFinset i,
      min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree k : ℝ))
  else if (simpletGraph K m).Adj i j then
    min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree j : ℝ))
  else 0

/-- Definitional expansion of `simpletTransitionMatrix`. -/
theorem simpletTransitionMatrix_def (K : AbstractSimplicialComplex V) (m : ℕ) :
    simpletTransitionMatrix K m = fun i j ↦
      if i = j then
        1 - ∑ k ∈ (simpletGraph K m).neighborFinset i,
          min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree k : ℝ))
      else if (simpletGraph K m).Adj i j then
        min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree j : ℝ))
      else 0 := by
  rfl

/-- Diagonal entry of `simpletTransitionMatrix K m`. -/
@[simp, grind =] theorem simpletTransitionMatrix_apply_self
    (K : AbstractSimplicialComplex V) (m : ℕ) (i : Simplet K m) :
    simpletTransitionMatrix K m i i =
      1 - ∑ k ∈ (simpletGraph K m).neighborFinset i,
        min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree k : ℝ)) := by
  simp [simpletTransitionMatrix_def]

/-- Off-diagonal entry of `simpletTransitionMatrix K m` for `i ≠ j`. -/
theorem simpletTransitionMatrix_apply_of_ne (K : AbstractSimplicialComplex V) (m : ℕ)
    {i j : Simplet K m} (hne : i ≠ j) :
    simpletTransitionMatrix K m i j =
      if (simpletGraph K m).Adj i j then
        min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree j : ℝ))
      else 0 := by
  simp [simpletTransitionMatrix_def, hne]

/-- Entry of `simpletTransitionMatrix K m` on an edge `(simpletGraph K m).Adj i j`. -/
theorem simpletTransitionMatrix_apply_of_adj (K : AbstractSimplicialComplex V) (m : ℕ)
    {i j : Simplet K m} (hadj : (simpletGraph K m).Adj i j) :
    simpletTransitionMatrix K m i j =
      min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree j : ℝ)) := by
  simp [simpletTransitionMatrix_def, hadj.ne, hadj]

/-- Off-diagonal non-adjacent entries of `simpletTransitionMatrix K m` vanish. -/
theorem simpletTransitionMatrix_apply_eq_zero_of_not_adj_of_ne
    (K : AbstractSimplicialComplex V) (m : ℕ) {i j : Simplet K m}
    (hne : i ≠ j) (hnadj : ¬ (simpletGraph K m).Adj i j) :
    simpletTransitionMatrix K m i j = 0 := by
  simp [simpletTransitionMatrix_apply_of_ne K m hne, hnadj]

/-- Every edge of `simpletGraph K m` has strictly positive transition probability. -/
theorem simpletTransitionMatrix_pos_of_adj {K : AbstractSimplicialComplex V} {m : ℕ}
    {i j : Simplet K m} (hadj : (simpletGraph K m).Adj i j) :
    0 < simpletTransitionMatrix K m i j := by
  rw [simpletTransitionMatrix_apply_of_adj K m hadj, lt_min_iff]
  have hdi : 0 < (simpletGraph K m).degree i := Finset.card_pos.mpr ⟨j, by simpa using hadj⟩
  have hdj : 0 < (simpletGraph K m).degree j := Finset.card_pos.mpr ⟨i, by simpa using hadj.symm⟩
  exact ⟨by positivity, by positivity⟩

/-- The Metropolis transition matrix `simpletTransitionMatrix K m` is symmetric ($T = T^T$). -/
theorem isSymm_simpletTransitionMatrix (K : AbstractSimplicialComplex V) (m : ℕ) :
    (simpletTransitionMatrix K m).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [simpletTransitionMatrix_apply_of_ne K m (Ne.symm hij),
      simpletTransitionMatrix_apply_of_ne K m hij]
    by_cases hadj : (simpletGraph K m).Adj i j
    · simp [hadj, hadj.symm, min_comm]
    · have hadj' : ¬ (simpletGraph K m).Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']

/-- The Metropolis transition matrix `simpletTransitionMatrix K m` is row-stochastic. -/
theorem isStochasticMatrix_simpletTransitionMatrix (K : AbstractSimplicialComplex V) (m : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (simpletTransitionMatrix K m) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [simpletTransitionMatrix_apply_self, sub_nonneg]
      rcases Nat.eq_zero_or_pos ((simpletGraph K m).degree i) with hdeg0 | hdeg_pos
      · rw [Finset.card_eq_zero.mp hdeg0, Finset.sum_empty]; exact zero_le_one
      · refine (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq ?_
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hdeg_pos.ne')]
    · rw [simpletTransitionMatrix_apply_of_ne K m hij]
      split_ifs <;> [exact le_min (by positivity) (by positivity); exact le_rfl]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      simpletTransitionMatrix_apply_self]
    have heq : ∀ j ∈ Finset.univ.erase i,
        simpletTransitionMatrix K m i j =
          if j ∈ (simpletGraph K m).neighborFinset i then
            min (1 / ((simpletGraph K m).degree i : ℝ)) (1 / ((simpletGraph K m).degree j : ℝ))
          else 0 := fun j hj ↦ by
      rw [simpletTransitionMatrix_apply_of_ne K m (Finset.ne_of_mem_erase hj).symm]
      simp only [SimpleGraph.mem_neighborFinset]
    have hfilt : (Finset.univ.erase i).filter (· ∈ (simpletGraph K m).neighborFinset i) =
        (simpletGraph K m).neighborFinset i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]; exact fun hadj ↦ hadj.ne'
    rw [Finset.sum_congr rfl heq, ← Finset.sum_filter, hfilt, sub_add_cancel]

/-- Every entry of `simpletTransitionMatrix K m` is nonnegative. -/
theorem simpletTransitionMatrix_nonneg (K : AbstractSimplicialComplex V) (m : ℕ)
    (i j : Simplet K m) : 0 ≤ simpletTransitionMatrix K m i j :=
  (isStochasticMatrix_simpletTransitionMatrix K m).nonneg i j

/-- Detailed balance of `simpletTransitionMatrix K m` with respect to `simpletUniformDist K m`. -/
theorem isReversibleMeasure_simpletTransitionMatrix_uniform
    (K : AbstractSimplicialComplex V) (m : ℕ) :
    ProbabilityTheory.IsReversibleMeasure
      (simpletTransitionMatrix K m) (simpletUniformDist K m) := fun i j ↦ by
  rw [simpletUniformDist_apply, simpletUniformDist_apply,
    (isSymm_simpletTransitionMatrix K m).apply i j]

/-- The uniform distribution `simpletUniformDist K m` is stationary for
`simpletTransitionMatrix K m`. -/
theorem isStationaryMeasure_simpletTransitionMatrix_uniform
    (K : AbstractSimplicialComplex V) (m : ℕ) :
    ProbabilityTheory.IsStationaryMeasure
      (simpletTransitionMatrix K m) (simpletUniformDist K m) :=
  (isReversibleMeasure_simpletTransitionMatrix_uniform K m).isStationaryMeasure
    (isStochasticMatrix_simpletTransitionMatrix K m)

omit [Fintype V] in
private lemma exists_mem_adj_notMem_of_walk {G : SimpleGraph V} {A : Finset V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u ∈ A, ∃ w ∉ A, G.Adj u w := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y _ hadj _ ih =>
    by_cases hy : y ∈ A <;> [exact ih hy hb; exact ⟨x, ha, y, hy, hadj⟩]

omit [Fintype V] in
private lemma reachable_induce_mono {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    {u v : A} (h : (G.induce A).Reachable u v) :
    (G.induce B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ hadj _ ih =>
    exact (SimpleGraph.Adj.reachable (G := G.induce B)
      (u := ⟨x.1, hAB x.2⟩) (v := ⟨y.1, hAB y.2⟩) hadj).trans ih

omit [Fintype V] in
private lemma isConnectedSet_insert_of_adj [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (hA : G.IsConnectedSet (A : Set V)) {u v : V}
    (hu : u ∈ A) (hadj : G.Adj u v) :
    G.IsConnectedSet ((insert v A : Finset V) : Set V) := by
  rw [SimpleGraph.isConnectedSet_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u, Finset.mem_insert_of_mem hu⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp hw with rfl | hwA
  · exact SimpleGraph.Adj.reachable hadj
  · exact reachable_induce_mono (Finset.coe_subset.mpr (Finset.subset_insert v A))
      (hA.preconnected ⟨u, hu⟩ ⟨w, hwA⟩)

/-- When `K.oneSkeleton` is connected, `3 ≤ Fintype.card V`, and `3 ≤ m`, there exist three
simplets $\{u, v\}$, $\{u, w\}$, and $\{u, v, w\}$ forming a triangle in `simpletGraph K m`. -/
theorem exists_triangle_simpletGraph {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m) :
    ∃ s₁ s₂ s₃ : Simplet K m,
      (simpletGraph K m).Adj s₁ s₂ ∧
      (simpletGraph K m).Adj s₂ s₃ ∧
      (simpletGraph K m).Adj s₁ s₃ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne V; obtain ⟨p₀⟩ := hconn x₀ y₀
  obtain ⟨u₀, v₀, hadj₀⟩ : ∃ u₀ v₀ : V, K.oneSkeleton.Adj u₀ v₀ := by
    cases p₀ with
    | nil => exact (hxy₀ rfl).elim
    | @cons _ w _ hadj _ => exact ⟨x₀, w, hadj⟩
  have hlt : ({u₀, v₀} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hadj₀.ne, Finset.card_univ]; omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p₁⟩ := hconn u₀ z
  obtain ⟨u, hu, w, hw, hadj_uw⟩ :=
    exists_mem_adj_notMem_of_walk p₁ (Finset.mem_insert_self u₀ {v₀}) hz
  let v : V := if u = u₀ then v₀ else u₀
  have hv_mem : v ∈ ({u₀, v₀} : Finset V) := by dsimp [v]; split_ifs <;> simp
  have hadj_uv : K.oneSkeleton.Adj u v := by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · have hv_eq : v = v₀ := by simp [v]
      exact hv_eq ▸ hadj₀
    · rcases Finset.mem_singleton.mp hu' with rfl
      have hv_eq : v = u₀ := by simp [v, hadj₀.ne.symm]
      exact hv_eq ▸ hadj₀.symm
  have hvw : v ≠ w := fun h ↦ hw (h ▸ hv_mem)
  have hw_not_uv : w ∉ ({u, v} : Finset V) := by simp [hadj_uw.ne.symm, hvw.symm]
  have hv_not_uw : v ∉ ({u, w} : Finset V) := by simp [hadj_uv.ne.symm, hvw]
  have hs₁ : ({u, v} : Finset V) ∈ simplets K m := pair_mem_simplets_of_adj hadj_uv (by omega)
  have hs₂ : ({u, w} : Finset V) ∈ simplets K m := pair_mem_simplets_of_adj hadj_uw (by omega)
  have hs₃ : (insert w ({u, v} : Finset V)) ∈ simplets K m := by
    rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff]
    have hcard₃ : (insert w ({u, v} : Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem hw_not_uv, Finset.card_pair hadj_uv.ne]
    exact ⟨⟨by omega, isConnectedSet_insert_of_adj (isSimplet_pair_of_adj hadj_uv).isConnectedSet
      (Finset.mem_insert_self u {v}) hadj_uw⟩, by omega⟩
  refine ⟨⟨{u, v}, hs₁⟩, ⟨{u, w}, hs₂⟩, ⟨insert w {u, v}, hs₃⟩, ?_, ?_, ?_⟩
  · rw [simpletGraph_adj_iff_add_remove_replace]
    refine Or.inr (Or.inr
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), w, hw_not_uv, ?_⟩)
    have huv_ne : u ≠ v := hadj_uv.ne
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]; grind
  · rw [simpletGraph_adj_iff_add_remove_replace]; refine Or.inl ⟨v, hv_not_uw, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [simpletGraph_adj_iff_add_remove_replace]; exact Or.inl ⟨w, hw_not_uv, rfl⟩

end SimpletMarkovChain

/-! ### 2. Maximum Degree of $\mathcal{P}_{\mathcal{K}}^m$ -/

section DegreeBounds
variable {V : Type*} [Fintype V]

private lemma exists_adj_of_isConnectedSet_insert [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} {v : V} (hA : A.Nonempty) (hv : v ∉ A)
    (hB : B = insert v A) (hconn : G.IsConnectedSet (B : Set V)) :
    ∃ w ∈ A, v ∈ G.neighborFinset w := by
  subst hB; obtain ⟨u, huA⟩ := hA
  obtain ⟨p⟩ := hconn.preconnected ⟨v, Finset.mem_insert_self v A⟩ ⟨u, Finset.mem_insert_of_mem huA⟩
  cases p with
  | nil => exact (hv huA).elim
  | @cons _ w _ hadj _ =>
    have hadj' : G.Adj v w.1 := hadj
    exact ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hadj'.ne.symm, by simpa using hadj'.symm⟩

/-- Decomposed degree bound in `simpletGraph K m` via vertex addition, removal, and replacement:
$\deg_{\mathcal{P}_{\mathcal{K}}^m}(s) \le m\Delta + m + m(m - 1)\Delta$. -/
theorem degree_simpletGraph_le (K : AbstractSimplicialComplex V) [DecidableRel K.oneSkeleton.Adj]
    (m : ℕ) (s : Simplet K m) :
    (simpletGraph K m).degree s ≤
      m * K.oneSkeleton.maxDegree + m + m * (m - 1) * K.oneSkeleton.maxDegree := by
  have := Classical.decEq V
  have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
  have hs_card : s.val.card ≤ m := hs.card_le
  let A_add : Finset (Finset V) :=
    s.val.biUnion fun w ↦ (K.oneSkeleton.neighborFinset w).image fun v ↦ insert v s.val
  let A_rem : Finset (Finset V) := s.val.image fun u ↦ s.val.erase u
  let A_rep : Finset (Finset V) :=
    s.val.biUnion fun u ↦ (s.val.erase u).biUnion fun w ↦
      (K.oneSkeleton.neighborFinset w).image fun v ↦ insert v (s.val.erase u)
  have hsub : ((simpletGraph K m).neighborFinset s).image Simplet.val ⊆
      A_add ∪ A_rem ∪ A_rep := by
    intro B hB
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hB
    have hadj : (simpletGraph K m).Adj s s' := by simpa using hs'
    have hs'_conn := s'.isBoundedSimplet.isConnectedSet
    rcases simpletGraph_adj_iff_add_remove_replace.mp hadj with
      ⟨v, hv, heq⟩ | ⟨u, hu, heq⟩ | ⟨u, hu, v, hv, heq⟩
    · obtain ⟨w, hw, hvw⟩ := exists_adj_of_isConnectedSet_insert hs.nonempty hv heq hs'_conn
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨v, hvw, heq.symm⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩))
    · have herase_ne : (s.val.erase u).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hu]; exact Nat.sub_pos_of_lt hs.two_le_card)
      have hv_erase : v ∉ s.val.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
      obtain ⟨w, hw, hvw⟩ := exists_adj_of_isConnectedSet_insert herase_ne hv_erase heq hs'_conn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨v, hvw, heq.symm⟩⟩⟩)
  have hadd_le : A_add.card ≤ m * K.oneSkeleton.maxDegree := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ K.oneSkeleton.maxDegree)
        fun w _ ↦ Finset.card_image_le.trans (K.oneSkeleton.degree_le_maxDegree w)).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs_card
  have hrem_le : A_rem.card ≤ m := Finset.card_image_le.trans hs_card
  have hrep_le : A_rep.card ≤ m * (m - 1) * K.oneSkeleton.maxDegree := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (g := fun _ ↦ (m - 1) * K.oneSkeleton.maxDegree) fun u hu ↦ ?_).trans ?_)
    · refine Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ ↦ K.oneSkeleton.maxDegree)
          fun w _ ↦ Finset.card_image_le.trans (K.oneSkeleton.degree_le_maxDegree w)).trans ?_)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hs_card 1)
    · rw [Finset.sum_const, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ hs_card
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Simplet.val_injective]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hadd_le hrem_le)) hrep_le))

/-- Every simplet `s : Simplet K m` has degree at most $m^2\Delta(\mathcal{K}) + m$ in
`simpletGraph K m`. -/
theorem degree_simpletGraph_le_sq_mul_maxDegree_add
    (K : AbstractSimplicialComplex V) [DecidableRel K.oneSkeleton.Adj]
    (m : ℕ) (s : Simplet K m) :
    (simpletGraph K m).degree s ≤ m ^ 2 * K.oneSkeleton.maxDegree + m := by
  have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) (hs.two_le_card.trans hs.card_le)
  have hsq : m + m * (m - 1) = m ^ 2 := by zify [hm1]; ring
  refine (degree_simpletGraph_le K m s).trans_eq ?_
  calc m * K.oneSkeleton.maxDegree + m + m * (m - 1) * K.oneSkeleton.maxDegree
      = (m + m * (m - 1)) * K.oneSkeleton.maxDegree + m := by ring
    _ = m ^ 2 * K.oneSkeleton.maxDegree + m := by rw [hsq]

/-- Maximum degree bound $\Delta(\mathcal{P}_{\mathcal{K}}^m) \le m^2\Delta(\mathcal{K}) + m$. -/
theorem maxDegree_simpletGraph_le_sq_mul_maxDegree_add
    (K : AbstractSimplicialComplex V) [DecidableRel K.oneSkeleton.Adj] (m : ℕ) :
    (simpletGraph K m).maxDegree ≤ m ^ 2 * K.oneSkeleton.maxDegree + m :=
  (simpletGraph K m).maxDegree_le_of_forall_degree_le _
    (degree_simpletGraph_le_sq_mul_maxDegree_add K m)

/-- Multiplicative maximum degree bound
$\Delta(\mathcal{P}_{\mathcal{K}}^m) \le 2m^2\Delta(\mathcal{K})$. -/
theorem maxDegree_simpletGraph_le_two_mul_sq_mul_maxDegree
    (K : AbstractSimplicialComplex V) [DecidableRel K.oneSkeleton.Adj] (m : ℕ) :
    (simpletGraph K m).maxDegree ≤ 2 * m ^ 2 * K.oneSkeleton.maxDegree := by
  refine (simpletGraph K m).maxDegree_le_of_forall_degree_le _ fun s ↦ ?_
  have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) (hs.two_le_card.trans hs.card_le)
  obtain ⟨u, v, hu, hv, hne⟩ :=
    Finset.one_lt_card_iff.mp (lt_of_lt_of_le Nat.one_lt_two hs.two_le_card)
  obtain ⟨p⟩ := hs.isConnectedSet.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hdeg_pos : 1 ≤ K.oneSkeleton.maxDegree := by
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hadj _ =>
      have hu_deg : 1 ≤ K.oneSkeleton.degree u :=
        Finset.card_pos.mpr ⟨w.1, by simpa using hadj⟩
      exact hu_deg.trans (K.oneSkeleton.degree_le_maxDegree u)
  have hm_le : m ≤ m ^ 2 * K.oneSkeleton.maxDegree := by
    calc m = m * 1 * 1 := by ring
      _ ≤ (m * m) * K.oneSkeleton.maxDegree :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m hm1) hdeg_pos
      _ = m ^ 2 * K.oneSkeleton.maxDegree := by ring
  calc (simpletGraph K m).degree s
      ≤ m ^ 2 * K.oneSkeleton.maxDegree + m := degree_simpletGraph_le_sq_mul_maxDegree_add K m s
    _ ≤ m ^ 2 * K.oneSkeleton.maxDegree + m ^ 2 * K.oneSkeleton.maxDegree :=
        Nat.add_le_add_left hm_le _
    _ = 2 * m ^ 2 * K.oneSkeleton.maxDegree := by ring

end DegreeBounds

/-! ### 3. Diameter, Primitivity, Convergence, and Sound Mixing-Time Reductions -/

section DiameterAndMixing
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma reachable_induce_erase_of_notMem_support [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {w : A} {a b : A} (p : (G.induce (A : Set V)).Walk a b)
    (hw : w ∉ p.support) (ha : a.1 ∈ A.erase w.1) (hb : b.1 ∈ A.erase w.1) :
    (G.induce ((A.erase w.1 : Finset V) : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
    have hyw : y ≠ w := fun h ↦ hw.2 (h ▸ SimpleGraph.Walk.start_mem_support q)
    have hy : y.1 ∈ A.erase w.1 := Finset.mem_erase.mpr ⟨Subtype.ext_iff.not.mp hyw, y.2⟩
    exact (SimpleGraph.Adj.reachable (G := G.induce ((A.erase w.1 : Finset V) : Set V))
      (u := ⟨x.1, ha⟩) (v := ⟨y.1, hy⟩) hadj).trans (ih hw.2 hy hb)

omit [Fintype V] in
private lemma exists_mem_sdiff_isConnectedSet_erase [DecidableEq V] {G : SimpleGraph V}
    {A C : Finset V} (hA : G.IsConnectedSet (A : Set V)) (hC : G.IsConnectedSet (C : Set V))
    (hCA : C ⊆ A) (hne : (A \ C).Nonempty) :
    ∃ w ∈ A \ C, G.IsConnectedSet ((A.erase w : Finset V) : Set V) := by
  obtain ⟨x, hxC⟩ := Finset.coe_nonempty.mp hC.nonempty; have hxA : x ∈ A := hCA hxC
  let d : V → ℕ := fun y ↦
    if hy : y ∈ A then (G.induce (A : Set V)).dist ⟨x, hxA⟩ ⟨y, hy⟩ else 0
  obtain ⟨w, hwAC, hmax⟩ := Finset.exists_max_image (A \ C) d hne
  have hwA : w ∈ A := (Finset.mem_sdiff.mp hwAC).1
  have hwC : w ∉ C := (Finset.mem_sdiff.mp hwAC).2
  have hx_erase : x ∈ A.erase w := Finset.mem_erase.mpr ⟨by rintro rfl; exact hwC hxC, hxA⟩
  refine ⟨w, hwAC, ?_⟩
  rw [SimpleGraph.isConnectedSet_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx_erase⟩, fun ⟨u, hu_erase⟩ ↦ ?_⟩
  have huw : u ≠ w := (Finset.mem_erase.mp hu_erase).1
  have huA : u ∈ A := (Finset.mem_erase.mp hu_erase).2
  by_cases huC : u ∈ C
  · have hsub : (C : Set V) ⊆ ((A.erase w : Finset V) : Set V) := fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by rintro rfl; exact hwC hz, hCA hz⟩)
    exact reachable_induce_mono hsub (hC.preconnected ⟨x, hxC⟩ ⟨u, huC⟩)
  · have hdu_le : (G.induce (A : Set V)).dist ⟨x, hxA⟩ ⟨u, huA⟩ ≤
        (G.induce (A : Set V)).dist ⟨x, hxA⟩ ⟨w, hwA⟩ := by
      simpa [d, huA, hwA] using hmax u (Finset.mem_sdiff.mpr ⟨huA, huC⟩)
    obtain ⟨p, hp_len⟩ := (hA.preconnected ⟨x, hxA⟩ ⟨u, huA⟩).exists_walk_length_eq_dist
    have hw_not_supp : (⟨w, hwA⟩ : A) ∉ p.support := by
      intro hmem
      obtain ⟨p₁, p₂, hp_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hmem
      have hp₂_pos : 0 < p₂.length := by
        cases p₂ with | nil => exact (huw rfl).elim | cons _ _ => exact Nat.succ_pos _
      have hdist_w := SimpleGraph.dist_le p₁
      have hlen_eq : p.length = p₁.length + p₂.length := by
        rw [hp_eq, SimpleGraph.Walk.length_append]
      omega
    exact reachable_induce_erase_of_notMem_support p hw_not_supp hx_erase hu_erase

private lemma dist_le_succ_of_adj {α : Type*} {G : SimpleGraph α} {a b c : α}
    (hadj : G.Adj a b) {n : ℕ} (h : G.dist b c ≤ n) : G.dist a c ≤ n + 1 := by
  calc G.dist a c ≤ G.dist a b + G.dist b c := hadj.reachable.dist_triangle_left c
    _ ≤ 1 + n := Nat.add_le_add (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le h
    _ = n + 1 := add_comm 1 n

private lemma reachable_dist_le_of_walk_oneSkeleton {K : AbstractSimplicialComplex V} {m : ℕ}
    {v u : V} (p : K.oneSkeleton.Walk v u) (s : Simplet K m) (hv : v ∈ s.val) :
    ∃ s₁ : Simplet K m, u ∈ s₁.val ∧
      (simpletGraph K m).Reachable s s₁ ∧ (simpletGraph K m).dist s s₁ ≤ p.length := by
  classical
  induction p generalizing s with
  | nil => exact ⟨s, hv, SimpleGraph.Reachable.rfl, by simp⟩
  | @cons x y _ hadj _ ih =>
    by_cases hy : y ∈ s.val
    · obtain ⟨s₁, hu, hreach, hdist⟩ := ih s hy
      exact ⟨s₁, hu, hreach, hdist.trans (Nat.le_succ _)⟩
    · have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
      have hne : (s.val \ {x}).Nonempty := by
        rw [Finset.sdiff_singleton_eq_erase]
        exact Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hv]; exact Nat.sub_pos_of_lt hs.two_le_card)
      obtain ⟨w, hw, hconn_erase⟩ := exists_mem_sdiff_isConnectedSet_erase hs.isConnectedSet
        (by simp) (Finset.singleton_subset_iff.mpr hv) hne
      have hw_s : w ∈ s.val := (Finset.mem_sdiff.mp hw).1
      have hwx : w ≠ x := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hw).2
      have hx_erase : x ∈ s.val.erase w := Finset.mem_erase.mpr ⟨hwx.symm, hv⟩
      have hy_erase : y ∉ s.val.erase w := fun h ↦ hy (Finset.mem_of_mem_erase h)
      let B : Finset V := insert y (s.val.erase w)
      have hB_card : B.card = s.val.card := by
        rw [Finset.card_insert_of_notMem hy_erase, Finset.card_erase_add_one hw_s]
      have hB_mem : B ∈ simplets K m := by
        rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff, hB_card]
        exact ⟨⟨hs.two_le_card, isConnectedSet_insert_of_adj hconn_erase hx_erase hadj⟩,
          hs.card_le⟩
      let s' : Simplet K m := ⟨B, hB_mem⟩
      have hadj_ss' : (simpletGraph K m).Adj s s' :=
        simpletGraph_adj_iff_add_remove_replace.mpr (Or.inr (Or.inr ⟨w, hw_s, y, hy, rfl⟩))
      obtain ⟨s₁, hu, hreach, hdist⟩ := ih s' (Finset.mem_insert_self y _)
      exact ⟨s₁, hu, hadj_ss'.reachable.trans hreach, dist_le_succ_of_adj hadj_ss' hdist⟩

omit [Fintype V] in
private lemma exists_adj_sdiff_of_walk_induce [DecidableEq V] {G : SimpleGraph V}
    {B C : Finset V} {u z : B} (p : (G.induce (B : Set V)).Walk u z)
    (hu : u.1 ∈ C) (hz : z.1 ∉ C) : ∃ c ∈ C, ∃ v ∈ B \ C, G.Adj c v := by
  induction p with
  | nil => exact (hz hu).elim
  | @cons x y _ hadj _ ih =>
    by_cases hyC : y.1 ∈ C
    · exact ih hyC hz
    · exact ⟨x.1, hu, y.1, Finset.mem_sdiff.mpr ⟨y.2, hyC⟩, hadj⟩

omit [Fintype V] in
private lemma exists_adj_sdiff_of_isConnectedSet [DecidableEq V] {G : SimpleGraph V}
    {B C : Finset V} (hB : G.IsConnectedSet (B : Set V)) (hCB : C ⊆ B)
    (hCne : C.Nonempty) (hsdiff : (B \ C).Nonempty) : ∃ c ∈ C, ∃ v ∈ B \ C, G.Adj c v := by
  obtain ⟨c₀, hc₀⟩ := hCne; obtain ⟨z₀, hz₀⟩ := hsdiff
  obtain ⟨p⟩ := hB.preconnected ⟨c₀, hCB hc₀⟩ ⟨z₀, (Finset.mem_sdiff.mp hz₀).1⟩
  exact exists_adj_sdiff_of_walk_induce p hc₀ (Finset.mem_sdiff.mp hz₀).2

omit [Fintype V] in
private lemma sdiff_insert_eq_erase [DecidableEq V] (A C : Finset V) (v : V) :
    A \ insert v C = (A \ C).erase v := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

private lemma reachable_dist_le_max_sdiff [DecidableEq V] {K : AbstractSimplicialComplex V}
    {m : ℕ} (s' : Simplet K m) :
    ∀ (n : ℕ) (s : Simplet K m) (C : Finset V),
      K.oneSkeleton.IsConnectedSet (C : Set V) → C ⊆ s.val → C ⊆ s'.val →
      max (s'.val \ C).card (s.val \ C).card ≤ n →
      (simpletGraph K m).Reachable s s' ∧ (simpletGraph K m).dist s s' ≤ n := by
  intro n; induction n with
  | zero =>
    intro s C _ hCs hCs' hmax
    have hs'_sub : s'.val ⊆ C :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    have hs_sub : s.val ⊆ C :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    have hss' : s = s' :=
      Simplet.ext ((Finset.Subset.antisymm hs_sub hCs).trans (Finset.Subset.antisymm hCs' hs'_sub))
    subst hss'; exact ⟨SimpleGraph.Reachable.rfl, by simp⟩
  | succ n ih =>
    intro s C hC hCs hCs' hmax
    have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
    have hs' : IsBoundedSimplet K m s'.val := s'.isBoundedSimplet
    have hCne : C.Nonempty := Finset.coe_nonempty.mp hC.nonempty
    by_cases h1 : (s'.val \ C).Nonempty
    · obtain ⟨c, hcC, v, hv_sdiff, hadj_cv⟩ :=
        exists_adj_sdiff_of_isConnectedSet hs'.isConnectedSet hCs' hCne h1
      have hv_s' : v ∈ s'.val := (Finset.mem_sdiff.mp hv_sdiff).1
      have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
      let C' : Finset V := insert v C
      have hC'_conn : K.oneSkeleton.IsConnectedSet (C' : Set V) :=
        isConnectedSet_insert_of_adj hC hcC hadj_cv
      have hC'_s' : C' ⊆ s'.val := Finset.insert_subset hv_s' hCs'
      have hcard_s'_C' : (s'.val \ C').card = (s'.val \ C).card - 1 := by
        dsimp [C']; rw [sdiff_insert_eq_erase, Finset.card_erase_of_mem hv_sdiff]
      have hpos1 : 1 ≤ (s'.val \ C).card := Finset.card_pos.mpr h1
      by_cases hvs : v ∈ s.val
      · have hv_s_C : v ∈ s.val \ C := Finset.mem_sdiff.mpr ⟨hvs, hv_notC⟩
        have hcard_s_C' : (s.val \ C').card = (s.val \ C).card - 1 := by
          dsimp [C']; rw [sdiff_insert_eq_erase, Finset.card_erase_of_mem hv_s_C]
        have hpos2 : 1 ≤ (s.val \ C).card := Finset.card_pos.mpr ⟨v, hv_s_C⟩
        obtain ⟨hreach, hdist⟩ :=
          ih s C' hC'_conn (Finset.insert_subset hvs hCs) hC'_s' (by omega)
        exact ⟨hreach, hdist.trans (Nat.le_succ n)⟩
      · by_cases h2 : (s.val \ C).Nonempty
        · obtain ⟨w, hw_sdiff, hconn_erase⟩ :=
            exists_mem_sdiff_isConnectedSet_erase hs.isConnectedSet hC hCs h2
          have hw_s : w ∈ s.val := (Finset.mem_sdiff.mp hw_sdiff).1
          have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hw_sdiff).2
          have hc_erase : c ∈ s.val.erase w :=
            Finset.mem_erase.mpr ⟨by rintro rfl; exact hw_notC hcC, hCs hcC⟩
          have hv_erase : v ∉ s.val.erase w := fun h ↦ hvs (Finset.mem_of_mem_erase h)
          let B : Finset V := insert v (s.val.erase w)
          have hB_card : B.card = s.val.card := by
            rw [Finset.card_insert_of_notMem hv_erase, Finset.card_erase_add_one hw_s]
          have hB_mem : B ∈ simplets K m := by
            rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff, hB_card]
            exact ⟨⟨hs.two_le_card, isConnectedSet_insert_of_adj hconn_erase hc_erase hadj_cv⟩,
              hs.card_le⟩
          let s_next : Simplet K m := ⟨B, hB_mem⟩
          have hadj_next : (simpletGraph K m).Adj s s_next :=
            simpletGraph_adj_iff_add_remove_replace.mpr (Or.inr (Or.inr ⟨w, hw_s, v, hvs, rfl⟩))
          have hC'_B : C' ⊆ B := Finset.insert_subset_insert v
            (fun x hx ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact hw_notC hx, hCs hx⟩)
          have hB_sdiff : B \ C' = (s.val \ C).erase w := by
            ext x; simp only [B, C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            rcases eq_or_ne x v with rfl | hxv <;> [simp [hvs]; simp [hxv, and_assoc]]
          have hpos2 : 1 ≤ (s.val \ C).card := Finset.card_pos.mpr h2
          have hcard_B_C' : (s_next.val \ C').card = (s.val \ C).card - 1 := by
            change (B \ C').card = _; rw [hB_sdiff, Finset.card_erase_of_mem hw_sdiff]
          obtain ⟨hreach, hdist⟩ := ih s_next C' hC'_conn hC'_B hC'_s' (by omega)
          exact ⟨hadj_next.reachable.trans hreach, dist_le_succ_of_adj hadj_next hdist⟩
        · have hs_eq_C : s.val = C := Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h2)) hCs
          let B : Finset V := insert v s.val
          have hB_eq_C' : B = C' := by dsimp [B, C']; rw [hs_eq_C]
          have hB_mem : B ∈ simplets K m := by
            rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff]
            exact ⟨⟨hs.two_le_card.trans (Finset.card_le_card (Finset.subset_insert v s.val)),
              hB_eq_C' ▸ hC'_conn⟩, hB_eq_C' ▸ (Finset.card_le_card hC'_s').trans hs'.card_le⟩
          let s_next : Simplet K m := ⟨B, hB_mem⟩
          have hadj_next : (simpletGraph K m).Adj s s_next :=
            simpletGraph_adj_iff_add_remove_replace.mpr (Or.inl ⟨v, hvs, rfl⟩)
          have hcard_B_C' : (s_next.val \ C').card = 0 := by
            change (B \ C').card = 0; rw [hB_eq_C', Finset.sdiff_self, Finset.card_empty]
          obtain ⟨hreach, hdist⟩ :=
            ih s_next C' hC'_conn (by rw [← hB_eq_C']) hC'_s' (by omega)
          exact ⟨hadj_next.reachable.trans hreach, dist_le_succ_of_adj hadj_next hdist⟩
    · have hs'_eq_C : s'.val = C := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)) hCs'
      by_cases h2 : (s.val \ C).Nonempty
      · obtain ⟨w, hw_sdiff, hconn_erase⟩ :=
          exists_mem_sdiff_isConnectedSet_erase hs.isConnectedSet hC hCs h2
        have hw_s : w ∈ s.val := (Finset.mem_sdiff.mp hw_sdiff).1
        have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hw_sdiff).2
        let B : Finset V := s.val.erase w
        have hC_B : C ⊆ B := fun x hx ↦
          Finset.mem_erase.mpr ⟨by rintro rfl; exact hw_notC hx, hCs hx⟩
        have hB_mem : B ∈ simplets K m := by
          rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff]
          exact ⟨⟨hs'.two_le_card.trans (Finset.card_le_card (hs'_eq_C ▸ hC_B)), hconn_erase⟩,
            (Finset.card_le_card (Finset.erase_subset w s.val)).trans hs.card_le⟩
        let s_next : Simplet K m := ⟨B, hB_mem⟩
        have hadj_next : (simpletGraph K m).Adj s s_next :=
          simpletGraph_adj_iff_add_remove_replace.mpr (Or.inr (Or.inl ⟨w, hw_s, rfl⟩))
        have hpos2 : 1 ≤ (s.val \ C).card := Finset.card_pos.mpr h2
        have hcard_B_C : (s_next.val \ C).card = (s.val \ C).card - 1 := by
          change (B \ C).card = _
          rw [Finset.erase_sdiff_comm s.val C w, Finset.card_erase_of_mem hw_sdiff]
        have hcard_s'_C : (s'.val \ C).card = 0 := by
          rw [hs'_eq_C, Finset.sdiff_self, Finset.card_empty]
        obtain ⟨hreach, hdist⟩ := ih s_next C hC hC_B hCs' (by omega)
        exact ⟨hadj_next.reachable.trans hreach, dist_le_succ_of_adj hadj_next hdist⟩
      · have hs_eq_C : s.val = C := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h2)) hCs
        have hss' : s = s' := Simplet.ext (hs_eq_C.trans hs'_eq_C.symm)
        subst hss'; exact ⟨SimpleGraph.Reachable.rfl, by simp⟩

/-- Shortest-path replacement reachability and distance bound: any two simplets in a connected
simplicial complex are within distance `K.oneSkeleton.diam + m - 1` in `simpletGraph K m`. -/
theorem reachable_and_dist_simpletGraph_le_diam_add_sub_one
    {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (s s' : Simplet K m) :
    (simpletGraph K m).Reachable s s' ∧
      (simpletGraph K m).dist s s' ≤ K.oneSkeleton.diam + m - 1 := by
  classical
  have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
  have hs' : IsBoundedSimplet K m s'.val := s'.isBoundedSimplet
  have hm2 : 2 ≤ m := hs.two_le_card.trans hs.card_le
  obtain ⟨v, hv⟩ := hs.nonempty; obtain ⟨u, hu⟩ := hs'.nonempty; have : Nonempty V := ⟨v⟩
  obtain ⟨p, hp_len⟩ := (hconn v u).exists_walk_length_eq_dist
  obtain ⟨s₁, hu₁, hreach₁, hdist₁⟩ := reachable_dist_le_of_walk_oneSkeleton p s hv
  have hs₁ : IsBoundedSimplet K m s₁.val := s₁.isBoundedSimplet
  have hmax : max (s'.val \ {u}).card (s₁.val \ {u}).card ≤ m - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hu₁]
    exact max_le (Nat.sub_le_sub_right hs'.card_le 1) (Nat.sub_le_sub_right hs₁.card_le 1)
  obtain ⟨hreach₂, hdist₂⟩ := reachable_dist_le_max_sdiff s' (m - 1) s₁ {u}
    (by simp) (Finset.singleton_subset_iff.mpr hu₁) (Finset.singleton_subset_iff.mpr hu) hmax
  have hdist_vu : K.oneSkeleton.dist v u ≤ K.oneSkeleton.diam :=
    SimpleGraph.dist_le_diam (K.oneSkeleton.connected_iff_ediam_ne_top.mp hconn)
  refine ⟨hreach₁.trans hreach₂, ?_⟩
  calc (simpletGraph K m).dist s s'
      ≤ (simpletGraph K m).dist s s₁ + (simpletGraph K m).dist s₁ s' :=
        hreach₁.dist_triangle_left s'
    _ ≤ K.oneSkeleton.diam + (m - 1) :=
        Nat.add_le_add (hdist₁.trans (hp_len.le.trans hdist_vu)) hdist₂
    _ = K.oneSkeleton.diam + m - 1 := by omega

/-- Every pair of simplets in `Simplet K m` is connected by a walk in `simpletGraph K m`. -/
theorem reachable_simpletGraph {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (s s' : Simplet K m) :
    (simpletGraph K m).Reachable s s' :=
  (reachable_and_dist_simpletGraph_le_diam_add_sub_one hconn s s').1

/-- Distance bound in `simpletGraph K m` between any two simplets `s, s' : Simplet K m`. -/
theorem dist_simpletGraph_le_diam_add_sub_one {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (s s' : Simplet K m) :
    (simpletGraph K m).dist s s' ≤ K.oneSkeleton.diam + m - 1 :=
  (reachable_and_dist_simpletGraph_le_diam_add_sub_one hconn s s').2

/-- When `K.oneSkeleton` is connected, `2 ≤ Fintype.card V`, and `2 ≤ m`, `simpletGraph K m` is
connected. -/
theorem connected_simpletGraph {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 2 ≤ Fintype.card V) (hm : 2 ≤ m) :
    (simpletGraph K m).Connected :=
  have := nonempty_simplet_of_connected hconn hcard hm
  ⟨reachable_simpletGraph hconn⟩

/-- Diameter upper bound $\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^m) \le
\mathrm{diam}(\mathcal{K}) + m - 1$ for any connected simplicial complex `K`. -/
theorem diam_simpletGraph_le_diam_add_sub_one {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) :
    (simpletGraph K m).diam ≤ K.oneSkeleton.diam + m - 1 := by
  rcases isEmpty_or_nonempty (Simplet K m) with hE | hne
  · simp [SimpleGraph.diam, SimpleGraph.ediam]
  · obtain ⟨s, s', hss'⟩ := (simpletGraph K m).exists_dist_eq_diam
    exact hss' ▸ dist_simpletGraph_le_diam_add_sub_one hconn s s'

/-- Diameter upper bound $\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^m) \le
\mathrm{diam}(\mathcal{K}) + m$ for any connected simplicial complex `K`. -/
theorem diam_simpletGraph_le_diam_add {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) :
    (simpletGraph K m).diam ≤ K.oneSkeleton.diam + m :=
  (diam_simpletGraph_le_diam_add_sub_one hconn).trans (Nat.sub_le _ 1)

/-- On the 3-vertex complete simplicial complex $\mathcal{K} = \top$ on `Fin 3` with $m = 3$,
$\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^3) = 1$. -/
theorem diam_simpletGraph_top_fin_three :
    (simpletGraph (⊤ : AbstractSimplicialComplex (Fin 3)) 3).diam = 1 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have htop : simpletGraph K 3 = ⊤ := by
    ext s s'; rw [simpletGraph_adj_iff, SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ?_⟩
    have hle : ∀ a b : Simplet K 3, (a.val \ b.val).card ≤ 1 := fun a b ↦ by
      have hb : 2 ≤ b.val.card := b.isBoundedSimplet.two_le_card
      have hsub : a.val \ b.val ⊆ Finset.univ \ b.val :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have hcard : (Finset.univ \ b.val).card = 3 - b.val.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans (by omega)
    exact ⟨hne, hle s s', hle s' s⟩
  have hadj01 : K.oneSkeleton.Adj 0 1 := by simp [K]
  have hadj02 : K.oneSkeleton.Adj 0 2 := by simp [K]
  let s₁ : Simplet K 3 := ⟨{0, 1}, pair_mem_simplets_of_adj hadj01 (by decide)⟩
  let s₂ : Simplet K 3 := ⟨{0, 2}, pair_mem_simplets_of_adj hadj02 (by decide)⟩
  have hne₁₂ : s₁ ≠ s₂ := fun h ↦ by
    have hval : ({0, 1} : Finset (Fin 3)) = {0, 2} := congrArg Simplet.val h
    have hmem : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) :=
      hval ▸ (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
    revert hmem; decide
  have : Nontrivial (Simplet K 3) := ⟨⟨s₁, s₂, hne₁₂⟩⟩
  exact SimpleGraph.diam_eq_one.mpr htop

/-- On the 3-vertex complete simplicial complex $\mathcal{K} = \top$ on `Fin 3` with $m = 3$,
$\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^3) \ne \mathrm{diam}(\mathcal{K}) + 3$. -/
theorem diam_simpletGraph_top_fin_three_ne_diam_add :
    (simpletGraph (⊤ : AbstractSimplicialComplex (Fin 3)) 3).diam ≠
      (⊤ : AbstractSimplicialComplex (Fin 3)).oneSkeleton.diam + 3 := by
  rw [diam_simpletGraph_top_fin_three]; omega

private lemma hasAccess_simpletTransitionMatrix_of_ne {K : AbstractSimplicialComplex V} {m : ℕ}
    {s s' : Simplet K m} (p : (simpletGraph K m).Walk s s') (hne : s ≠ s') :
    Matrix.HasAccess (simpletTransitionMatrix K m) s s' := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hadj _ ih =>
    have hstep := Matrix.hasAccess_of_pos (simpletTransitionMatrix_pos_of_adj hadj)
    by_cases hbc : b = c
    · exact hbc ▸ hstep
    · exact hstep.trans (simpletTransitionMatrix_nonneg K m) (ih hbc)

/-- When `K.oneSkeleton` is connected, `3 ≤ Fintype.card V`, and `3 ≤ m`,
`simpletTransitionMatrix K m` is irreducible. -/
theorem isIrreducible_simpletTransitionMatrix {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m) :
    (simpletTransitionMatrix K m).IsIrreducible := by
  have hnn := simpletTransitionMatrix_nonneg K m
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  obtain ⟨s₁, s₂, _, hadj₁₂, _, _⟩ := exists_triangle_simpletGraph hconn hcard hm
  intro s s'
  by_cases hss' : s = s'
  · subst hss'
    have hex : ∃ t : Simplet K m, s ≠ t := by
      by_cases hs₁ : s = s₁ <;> [exact ⟨s₂, hs₁ ▸ hadj₁₂.ne⟩; exact ⟨s₁, hs₁⟩]
    obtain ⟨t, hst⟩ := hex
    obtain ⟨p⟩ := reachable_simpletGraph hconn s t; obtain ⟨q⟩ := reachable_simpletGraph hconn t s
    exact (hasAccess_simpletTransitionMatrix_of_ne p hst).trans hnn
      (hasAccess_simpletTransitionMatrix_of_ne q hst.symm)
  · obtain ⟨p⟩ := reachable_simpletGraph hconn s s'
    exact hasAccess_simpletTransitionMatrix_of_ne p hss'

/-- When `K.oneSkeleton` is connected, `3 ≤ Fintype.card V`, and `3 ≤ m`,
`simpletTransitionMatrix K m` is aperiodic. -/
theorem isAperiodic_simpletTransitionMatrix {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m) :
    (simpletTransitionMatrix K m).IsAperiodic := by
  have : Nonempty (Simplet K m) := nonempty_simplet_of_connected hconn (by omega) (by omega)
  have hIrr := isIrreducible_simpletTransitionMatrix hconn hcard hm
  have hnn := simpletTransitionMatrix_nonneg K m
  obtain ⟨s₁, s₂, s₃, h₁₂, h₂₃, h₁₃⟩ := exists_triangle_simpletGraph hconn hcard hm
  have hp₁₂ : 0 < (simpletTransitionMatrix K m ^ 1) s₁ s₂ := by
    simpa using simpletTransitionMatrix_pos_of_adj h₁₂
  have hp₂₁ : 0 < (simpletTransitionMatrix K m ^ 1) s₂ s₁ := by
    simpa using simpletTransitionMatrix_pos_of_adj h₁₂.symm
  have hp₂₃ : 0 < (simpletTransitionMatrix K m ^ 1) s₂ s₃ := by
    simpa using simpletTransitionMatrix_pos_of_adj h₂₃
  have hp₃₁ : 0 < (simpletTransitionMatrix K m ^ 1) s₃ s₁ := by
    simpa using simpletTransitionMatrix_pos_of_adj h₁₃.symm
  have hpow2 := Matrix.pow_apply_add_pos_of_pos hnn hp₁₂ hp₂₁
  have hpow3 := Matrix.pow_apply_add_pos_of_pos hnn
    (Matrix.pow_apply_add_pos_of_pos hnn hp₁₂ hp₂₃) hp₃₁
  have h2 := Matrix.mem_returnTimeSubgroup_of_pow_pos (by decide : 1 ≤ 2) hpow2
  have h3 := Matrix.mem_returnTimeSubgroup_of_pow_pos (by decide : 1 ≤ 3) hpow3
  have hone : (1 : ℤ) ∈ Matrix.returnTimeSubgroup (simpletTransitionMatrix K m) s₁ := by
    simpa using (Matrix.returnTimeSubgroup (simpletTransitionMatrix K m) s₁).sub_mem h3 h2
  rw [Matrix.returnTimeSubgroup_eq_zmultiples_statePeriod, Int.mem_zmultiples_iff,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.ofNat_dvd] at hone
  rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr,
    Matrix.matrixPeriod_eq_statePeriod hIrr s₁]
  exact Nat.dvd_one.mp hone

/-- When `K.oneSkeleton` is connected, `3 ≤ Fintype.card V`, and `3 ≤ m`,
`simpletTransitionMatrix K m` is primitive. -/
theorem isPrimitive_simpletTransitionMatrix {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m) :
    (simpletTransitionMatrix K m).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_simpletTransitionMatrix hconn hcard hm,
      isAperiodic_simpletTransitionMatrix hconn hcard hm⟩

/-- Total-variation convergence of `simpletTransitionMatrix K m` to `simpletUniformDist K m`. -/
theorem tendsto_maxTvDist_simpletTransitionMatrix {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m) :
    Tendsto ((simpletTransitionMatrix K m).maxTvDist (simpletUniformDist K m)) atTop (𝓝 0) :=
  (isPrimitive_simpletTransitionMatrix hconn hcard hm).tendsto_maxTvDist
    (isStochasticMatrix_simpletTransitionMatrix K m)
    (isStationaryMeasure_simpletTransitionMatrix_uniform K m)
    (isProbDist_simpletUniformDist (simplets_nonempty_of_connected hconn (by omega) (by omega)))

/-- The number $|\mathcal{S}_{\mathcal{K}}^m|$ of `m`-bounded simplets of `K` is at most $|V|^m$.
-/
theorem card_simplet_le_card_pow (K : AbstractSimplicialComplex V) (m : ℕ) :
    Fintype.card (Simplet K m) ≤ Fintype.card V ^ m := by
  classical
  rcases isEmpty_or_nonempty (Simplet K m) with hemp | hne
  · simp
  · let f : Simplet K m → (Fin m → V) := fun s i ↦
      if hi : i.1 < s.val.card then (s.val.equivFin.symm ⟨i.1, hi⟩).1
      else (Classical.choice s.isBoundedSimplet.nonempty.coe_sort).1
    have himg (s : Simplet K m) : Finset.univ.image (f s) = s.val := by
      have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      refine ⟨?_, fun hv ↦ ?_⟩
      · rintro ⟨i, rfl⟩
        split_ifs with hi
        · exact (s.val.equivFin.symm ⟨i.1, hi⟩).2
        · exact (Classical.choice hs.nonempty.coe_sort).2
      · let j : Fin s.val.card := s.val.equivFin ⟨v, hv⟩
        refine ⟨⟨j.1, j.2.trans_le hs.card_le⟩, ?_⟩
        simp only [j.2, ↓reduceDIte, Fin.eta]; dsimp [j]; rw [Equiv.symm_apply_apply]
    have hinj : Function.Injective f := fun s₁ s₂ h ↦
      Simplet.ext ((himg s₁).symm.trans ((congrArg (Finset.univ.image ·) h).trans (himg s₂)))
    simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Relaxation-time upper bound on the mixing time of `simpletTransitionMatrix K m` in terms of
$|\mathcal{S}_{\mathcal{K}}^m|$:
$t_{\mathrm{mix}}(\epsilon) \le \tau_{\mathrm{rel}}(T)(\ln |\mathcal{S}_{\mathcal{K}}^m| +
\ln \epsilon^{-1})$. -/
theorem mixingTime_simpletTransitionMatrix_le_relaxationTime_mul_log_card_simplet
    {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (((simpletTransitionMatrix K m).mixingTime (simpletUniformDist K m) ε : ℕ) : ℝ) ≤
      (simpletTransitionMatrix K m).relaxationTime *
        (Real.log (Fintype.card (Simplet K m) : ℝ) + Real.log ε⁻¹) := by
  have hne : (simplets K m).Nonempty := simplets_nonempty_of_connected hconn (by omega) (by omega)
  have : Nonempty (Simplet K m) := nonempty_simplet_iff.mpr hne
  have hpos : (0 : ℝ) < Fintype.card (Simplet K m) := Nat.cast_pos.mpr Fintype.card_pos
  have hbd := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
    (isStochasticMatrix_simpletTransitionMatrix K m)
    (isPrimitive_simpletTransitionMatrix hconn hcard hm)
    (isReversibleMeasure_simpletTransitionMatrix_uniform K m)
    (isProbDist_simpletUniformDist hne) hε hε1
  rw [inf'_simpletUniformDist, ← card_simplet, mul_one_div, inv_div, div_eq_mul_inv,
    Real.log_mul hpos.ne' (inv_pos.mpr hε).ne'] at hbd
  exact hbd

/-- Relaxation-time upper bound on the mixing time of `simpletTransitionMatrix K m` in terms of
$|V|$:
$t_{\mathrm{mix}}(\epsilon) \le \tau_{\mathrm{rel}}(T)(m \ln |V| + \ln \epsilon^{-1})$. -/
theorem mixingTime_simpletTransitionMatrix_le_relaxationTime_mul
    {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 3 ≤ Fintype.card V) (hm : 3 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (((simpletTransitionMatrix K m).mixingTime (simpletUniformDist K m) ε : ℕ) : ℝ) ≤
      (simpletTransitionMatrix K m).relaxationTime *
        ((m : ℝ) * Real.log (Fintype.card V : ℝ) + Real.log ε⁻¹) := by
  have : Nonempty (Simplet K m) := nonempty_simplet_of_connected hconn (by omega) (by omega)
  have hpos : (0 : ℝ) < Fintype.card (Simplet K m) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card (Simplet K m) : ℝ) ≤
      (m : ℝ) * Real.log (Fintype.card V : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos (by exact_mod_cast card_simplet_le_card_pow K m)
  have hτ : 0 ≤ (simpletTransitionMatrix K m).relaxationTime :=
    (Matrix.relaxationTime_pos_of_isPrimitive
      (isStochasticMatrix_simpletTransitionMatrix K m)
      (isPrimitive_simpletTransitionMatrix hconn hcard hm)).le
  exact (mixingTime_simpletTransitionMatrix_le_relaxationTime_mul_log_card_simplet
    hconn hcard hm hε hε1).trans
    (mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) hτ)

/-- Degree-diameter reduction for `simpletGraph K m`:
$\ln(|\mathcal{S}_{\mathcal{K}}^m|) \Delta(\mathcal{P}_{\mathcal{K}}^m)
\mathrm{diam}(\mathcal{P}_{\mathcal{K}}^m)^2 \le
2 m^5 \ln(|V|) \Delta(\mathcal{K}) \mathrm{diam}(\mathcal{K})^2$. -/
theorem log_card_mul_maxDegree_mul_diam_sq_simpletGraph_le
    {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) [DecidableRel K.oneSkeleton.Adj]
    (hcard : 2 ≤ Fintype.card V) (hm : 2 ≤ m) :
    Real.log (Fintype.card (Simplet K m) : ℝ) *
        ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2 ≤
      2 * (m : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ) *
        (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 := by
  have : Nonempty (Simplet K m) := nonempty_simplet_of_connected hconn hcard hm
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hdiam_pos : 1 ≤ K.oneSkeleton.diam :=
    (Nat.succ_le_of_lt ((hconn u v).pos_dist_of_ne huv)).trans
      (SimpleGraph.dist_le_diam (K.oneSkeleton.connected_iff_ediam_ne_top.mp hconn))
  have hdiam_le_mul : (simpletGraph K m).diam ≤ m * K.oneSkeleton.diam := by
    refine (diam_simpletGraph_le_diam_add_sub_one (m := m) hconn).trans ?_
    rcases Nat.exists_eq_add_of_le' hdiam_pos with ⟨d, hd⟩
    rcases Nat.exists_eq_add_of_le' hm with ⟨k, hk⟩
    rw [hd, hk]
    calc (d + 1) + (k + 2) - 1 = d + k + 2 := by omega
      _ ≤ d + k + 2 + (k * d + d) := Nat.le_add_right _ _
      _ = (k + 2) * (d + 1) := by ring
  have hdiam_sq : ((simpletGraph K m).diam : ℝ) ^ 2 ≤
      ((m : ℝ) * (K.oneSkeleton.diam : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdiam_le_mul) 2
  have hdeg_le : ((simpletGraph K m).maxDegree : ℝ) ≤
      2 * (m : ℝ) ^ 2 * (K.oneSkeleton.maxDegree : ℝ) := by
    exact_mod_cast maxDegree_simpletGraph_le_two_mul_sq_mul_maxDegree K m
  have hpos_S : (0 : ℝ) < Fintype.card (Simplet K m) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card (Simplet K m) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hlog_le : Real.log (Fintype.card (Simplet K m) : ℝ) ≤
      (m : ℝ) * Real.log (Fintype.card V : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos_S (by exact_mod_cast card_simplet_le_card_pow K m)
  have hlog_V_nn : 0 ≤ (m : ℝ) * Real.log (Fintype.card V : ℝ) := hlog_nn.trans hlog_le
  calc Real.log (Fintype.card (Simplet K m) : ℝ) *
        ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2
      ≤ ((m : ℝ) * Real.log (Fintype.card V : ℝ)) *
          (2 * (m : ℝ) ^ 2 * (K.oneSkeleton.maxDegree : ℝ)) *
          ((m : ℝ) * (K.oneSkeleton.diam : ℝ)) ^ 2 :=
        mul_le_mul (mul_le_mul hlog_le hdeg_le (Nat.cast_nonneg _) hlog_V_nn)
          hdiam_sq (sq_nonneg _) (by positivity)
    _ = 2 * (m : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ) *
          (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 := by ring

end DiameterAndMixing

end Papers.arxiv_2402_16777
