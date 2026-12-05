module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "An
   information-geometric approach for network decomposition using the q-state Potts model",
   arXiv:2406.17144 (v1), https://arxiv.org/abs/2406.17144. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2406_17144.TensorShape
import Mathlib.Data.List.Sort

/-!
# LO-HI Network Decomposition and Community Evaluation Metrics

Formalizes Sections 5.3 and 6 (and Figure 1) of Alexandre L. M. Levada, *An information-geometric
approach for network decomposition using the q-state Potts model* (`arXiv:2406.17144v1`).

## Main declarations

- `minMaxNormalize`: min-max normalization mapping node scores into $[0, 1]$ (`paper.tex:290`).
- `empiricalQuantile`, `firstQuartile`, `medianValue`, `thirdQuartile`: empirical order-statistic
  quantiles $Q_1, Q_2, Q_3$ (`paper.tex:291, 348-355`, `Quartiles.png`).
- `lowInfoVerts`, `highInfoVerts`, `lowInfoSubgraph`, `highInfoSubgraph`: complementary
  low-information and high-information vertex sets and induced subgraphs (`paper.tex:292-296`).
- `cutConductance`, `partitionCoverage`, `partitionPerformance`, `partitionModularity`: the four
  network partition quality metrics from Section 6 (`paper.tex:305-310`).

## Source correspondence

- `paper.tex:287-296` (Steps 1–5): `minMaxNormalize`, `thirdQuartile`, `lowInfoVerts`,
  `highInfoVerts`, `lowInfoSubgraph`, `highInfoSubgraph`,
  `disjoint_lowInfoVerts_highInfoVerts`, `union_lowInfoVerts_highInfoVerts`.
- `paper.tex:348-355` (`Quartiles.png`): `firstQuartile`, `medianValue`, `thirdQuartile`,
  `firstQuartile_le_median_le_thirdQuartile`.
- `paper.tex:305-310`: `cutConductance`, `partitionCoverage`, `partitionPerformance`,
  `partitionModularity`.
-/

public section

namespace Papers.arxiv_2406_17144

open Finset

section NormalizationAndQuantiles

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Min-max normalization mapping a node score function $f : V \to \mathbb{R}$ into $[0, 1]$,
returning $0$ identically when $f$ is constant. -/
noncomputable def minMaxNormalize (f : V → ℝ) (i : V) : ℝ :=
  let smin := Finset.univ.inf' Finset.univ_nonempty f
  let smax := Finset.univ.sup' Finset.univ_nonempty f
  if smin < smax then (f i - smin) / (smax - smin) else 0

lemma minMaxNormalize_def (f : V → ℝ) (i : V) :
    minMaxNormalize f i =
      let smin := Finset.univ.inf' Finset.univ_nonempty f
      let smax := Finset.univ.sup' Finset.univ_nonempty f
      if smin < smax then (f i - smin) / (smax - smin) else 0 := by
  unfold minMaxNormalize
  rfl

/-- Min-max normalized scores are always non-negative. -/
theorem minMaxNormalize_nonneg (f : V → ℝ) (i : V) :
    0 ≤ minMaxNormalize f i := by
  rw [minMaxNormalize_def]
  dsimp only
  split_ifs with h
  · apply div_nonneg
    · linarith [Finset.inf'_le f (Finset.mem_univ i)]
    · linarith
  · exact le_rfl

/-- Min-max normalized scores never exceed $1$. -/
theorem minMaxNormalize_le_one (f : V → ℝ) (i : V) :
    minMaxNormalize f i ≤ 1 := by
  rw [minMaxNormalize_def]
  dsimp only
  split_ifs with h
  · rw [div_le_one (sub_pos.mpr h)]
    linarith [Finset.le_sup' f (Finset.mem_univ i)]
  · norm_num

/-- Min-max normalization preserves the order of node scores. -/
theorem minMaxNormalize_mono (f : V → ℝ) {i j : V} (hij : f i ≤ f j) :
    minMaxNormalize f i ≤ minMaxNormalize f j := by
  rw [minMaxNormalize_def, minMaxNormalize_def]
  dsimp only
  split_ifs with h
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hij _) (sub_pos.mpr h).le
  · exact le_rfl

/-- Whenever $f$ is constant across all vertices, its min-max normalization vanishes identically. -/
theorem minMaxNormalize_eq_zero_of_const (f : V → ℝ) (hconst : ∀ i j : V, f i = f j) (i : V) :
    minMaxNormalize f i = 0 := by
  rw [minMaxNormalize_def]
  dsimp only
  split_ifs with h
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    linarith [hconst a b]
  · rfl

/-- Some vertex attains the normalized minimum $0$. -/
theorem exists_minMaxNormalize_eq_zero (f : V → ℝ) :
    ∃ i : V, minMaxNormalize f i = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine ⟨i, ?_⟩
  rw [minMaxNormalize_def]
  dsimp only
  split_ifs with h
  · simp [← hi]
  · rfl

/-- Whenever $f$ is non-constant, some vertex attains the normalized maximum $1$. -/
theorem exists_minMaxNormalize_eq_one (f : V → ℝ)
    (hnc : Finset.univ.inf' Finset.univ_nonempty f < Finset.univ.sup' Finset.univ_nonempty f) :
    ∃ i : V, minMaxNormalize f i = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine ⟨i, ?_⟩
  rw [minMaxNormalize_def]
  dsimp only
  split_ifs
  simp [← hi, div_self (sub_pos.mpr hnc).ne']

private noncomputable def sortedScores (f : V → ℝ) : List ℝ :=
  (Finset.univ.toList.map f).mergeSort (· ≤ ·)

omit [Nonempty V] in
private theorem length_sortedScores (f : V → ℝ) :
    (sortedScores f).length = Fintype.card V := by
  simp [sortedScores]

/-- Empirical $p$-quantile ($p \in [0, 1]$) of a finite node score vector $f : V \to \mathbb{R}$,
computed via order statistics of the sorted sample. -/
noncomputable def empiricalQuantile (f : V → ℝ) (p : ℝ) : ℝ :=
  let L := sortedScores f
  let idx := min (Nat.floor (p * ((Fintype.card V - 1 : ℕ) : ℝ))) (L.length - 1)
  L.getD idx 0

/-- First quartile $Q_1$ ($25\%$ quantile, Fig. 1). -/
noncomputable def firstQuartile (f : V → ℝ) : ℝ :=
  empiricalQuantile f (1 / 4)

/-- Median $Q_2$ ($50\%$ quantile, Fig. 1). -/
noncomputable def medianValue (f : V → ℝ) : ℝ :=
  empiricalQuantile f (1 / 2)

/-- Third quartile $Q_3$ ($75\%$ quantile, Eq. 29 / Step 4). -/
noncomputable def thirdQuartile (f : V → ℝ) : ℝ :=
  empiricalQuantile f (3 / 4)

omit [Nonempty V] in
lemma thirdQuartile_def (f : V → ℝ) :
    thirdQuartile f = empiricalQuantile f (3 / 4) := by
  unfold thirdQuartile
  rfl

/-- The empirical quantile $Q_p(f)$ is attained at some vertex of $V$. -/
theorem empiricalQuantile_mem_range (f : V → ℝ) (p : ℝ) :
    ∃ i : V, empiricalQuantile f p = f i := by
  unfold empiricalQuantile
  dsimp only
  set L := sortedScores f
  set idx := min (Nat.floor (p * ((Fintype.card V - 1 : ℕ) : ℝ))) (L.length - 1)
  have hlen : 0 < L.length := by
    rw [length_sortedScores]
    exact Fintype.card_pos
  have hidx : idx < L.length :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hlen zero_lt_one)
  have hget : L.getD idx 0 = L[idx] := by
    simp [List.getD, List.getElem?_eq_getElem hidx]
  have hmem : L[idx] ∈ L := List.getElem_mem hidx
  have hperm : L.Perm (Finset.univ.toList.map f) := List.mergeSort_perm _ _
  rw [hperm.mem_iff, List.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  exact ⟨i, hget.trans hi.symm⟩

/-- If $0 \le f(i) \le 1$ for all $i \in V$, then $0 \le Q_3(f) \le 1$. -/
theorem thirdQuartile_mem_Icc (f : V → ℝ) (h0 : ∀ i : V, 0 ≤ f i) (h1 : ∀ i : V, f i ≤ 1) :
    thirdQuartile f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, hi⟩ := empiricalQuantile_mem_range f (3 / 4)
  rw [thirdQuartile, hi]
  exact ⟨h0 i, h1 i⟩

/-- Monotonicity of empirical quantiles in $p \in [0, 1]$:
$p_1 \le p_2 \implies Q_{p_1}(f) \le Q_{p_2}(f)$. -/
theorem empiricalQuantile_mono (f : V → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    empiricalQuantile f p₁ ≤ empiricalQuantile f p₂ := by
  unfold empiricalQuantile
  dsimp only
  set L := sortedScores f
  set idx₁ := min (Nat.floor (p₁ * ((Fintype.card V - 1 : ℕ) : ℝ))) (L.length - 1)
  set idx₂ := min (Nat.floor (p₂ * ((Fintype.card V - 1 : ℕ) : ℝ))) (L.length - 1)
  have hlen : 0 < L.length := by
    rw [length_sortedScores]
    exact Fintype.card_pos
  have hidx₁ : idx₁ < L.length :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hlen zero_lt_one)
  have hidx₂ : idx₂ < L.length :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hlen zero_lt_one)
  have hfloor : Nat.floor (p₁ * ((Fintype.card V - 1 : ℕ) : ℝ)) ≤
      Nat.floor (p₂ * ((Fintype.card V - 1 : ℕ) : ℝ)) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  have hle : idx₁ ≤ idx₂ := by
    dsimp only [idx₁, idx₂]
    omega
  have hpair : List.Pairwise (· ≤ ·) L :=
    List.pairwise_mergeSort' (· ≤ ·) (Finset.univ.toList.map f)
  simp only [List.getD, List.getElem?_eq_getElem hidx₁, List.getElem?_eq_getElem hidx₂,
    Option.getD_some]
  exact hpair.rel_get_of_le hle

/-- The quartiles satisfy $Q_1(f) \le Q_2(f) \le Q_3(f)$ (Fig. 1). -/
theorem firstQuartile_le_median_le_thirdQuartile (f : V → ℝ) :
    firstQuartile f ≤ medianValue f ∧ medianValue f ≤ thirdQuartile f :=
  ⟨empiricalQuantile_mono f (by norm_num), empiricalQuantile_mono f (by norm_num)⟩

/-- If every vertex score satisfies $f(i) \le M$, then every empirical quantile satisfies
$Q_p(f) \le M$. -/
theorem empiricalQuantile_le_of_forall_le (f : V → ℝ) (p M : ℝ) (hM : ∀ i : V, f i ≤ M) :
    empiricalQuantile f p ≤ M := by
  obtain ⟨i, hi⟩ := empiricalQuantile_mem_range f p
  rw [hi]
  exact hM i

/-- If strictly fewer than $k + 1$ vertices have score strictly below $t$ (where
$k = \min(\lfloor p(|V|-1)\rfloor, |V|-1)$), then $t \le Q_p(f)$. -/
theorem le_empiricalQuantile_of_card_lt_le (f : V → ℝ) (p t : ℝ)
    (hcard : (Finset.univ.filter (fun i : V ↦ f i < t)).card ≤
      min (Nat.floor (p * ((Fintype.card V - 1 : ℕ) : ℝ))) (Fintype.card V - 1)) :
    t ≤ empiricalQuantile f p := by
  classical
  by_contra hlt
  push Not at hlt
  unfold empiricalQuantile at hlt
  dsimp only at hlt
  set L := sortedScores f
  set idx := min (Nat.floor (p * ((Fintype.card V - 1 : ℕ) : ℝ))) (L.length - 1)
  have hlen : L.length = Fintype.card V := length_sortedScores f
  have hlen_pos : 0 < L.length := by rw [hlen]; exact Fintype.card_pos
  have hidx : idx < L.length :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hlen_pos zero_lt_one)
  have hget : L.getD idx 0 = L[idx] := by
    simp [List.getD, List.getElem?_eq_getElem hidx]
  rw [hget] at hlt
  have hpair : List.Pairwise (· ≤ ·) L :=
    List.pairwise_mergeSort' (· ≤ ·) (Finset.univ.toList.map f)
  have hsub_count : idx + 1 ≤ (L.filter (fun x ↦ decide (x < t))).length := by
    have htake : (L.take (idx + 1)).length = idx + 1 :=
      List.length_take_of_le (Nat.succ_le_of_lt hidx)
    rw [← htake]
    have hsub : List.Sublist (L.take (idx + 1)) L := List.take_sublist _ _
    have hall : ∀ x ∈ L.take (idx + 1), decide (x < t) = true := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [List.length_take, lt_min_iff] at hj
      rw [List.getElem_take, decide_eq_true_eq]
      exact lt_of_le_of_lt (hpair.rel_get_of_le (Nat.le_of_lt_succ hj.1)) hlt
    have heq_filt : (L.take (idx + 1)).filter (fun x ↦ decide (x < t)) = L.take (idx + 1) :=
      List.filter_eq_self.mpr hall
    rw [← heq_filt]
    exact (hsub.filter _).length_le
  have hperm : L.Perm (Finset.univ.toList.map f) := List.mergeSort_perm _ _
  have hfilt_eq : (L.filter (fun x ↦ decide (x < t))).length =
      (Finset.univ.filter (fun i : V ↦ f i < t)).card := by
    rw [(hperm.filter _).length_eq, List.filter_map, List.length_map, Finset.card_filter,
      ← Finset.sum_map_toList]
    induction (Finset.univ : Finset V).toList with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, Function.comp_apply,
        decide_eq_true_eq]
      split_ifs <;> simp [ih]
      omega
  have hidx_eq :
      idx = min (Nat.floor (p * ((Fintype.card V - 1 : ℕ) : ℝ))) (Fintype.card V - 1) := by
    simp [idx, hlen]
  omega

end NormalizationAndQuantiles

section LOHIDecomposition

variable {V : Type*} [Fintype V] [Nonempty V] {q : ℕ}

/-- Min-max normalized local shape-operator score $\tilde{S}_i(\beta) \in [0, 1]$ (Step 3). -/
noncomputable def normalizedShapeScore (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) (i : V) : ℝ :=
  minMaxNormalize (fun j ↦ localShapeScore G x j β lam) i

lemma normalizedShapeScore_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) (i : V) :
    normalizedShapeScore G x β lam i =
      minMaxNormalize (fun j ↦ localShapeScore G x j β lam) i := by
  unfold normalizedShapeScore
  rfl

/-- Information threshold $T = Q_3(\tilde{S}(\beta))$ defined as the 75% quantile (Step 4). -/
noncomputable def lohiThreshold (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) : ℝ :=
  thirdQuartile (normalizedShapeScore G x β lam)

lemma lohiThreshold_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) :
    lohiThreshold G x β lam = thirdQuartile (normalizedShapeScore G x β lam) := by
  unfold lohiThreshold
  rfl

/-- Low-information vertex set $V_L = \{i \in V \mid \tilde{S}_i(\beta) < T\}$ (Step 5). -/
def lowInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) : Set V :=
  {i : V | normalizedShapeScore G x β lam i < lohiThreshold G x β lam}

@[simp]
theorem mem_lowInfoVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) (i : V) :
    i ∈ lowInfoVerts G x β lam ↔
      normalizedShapeScore G x β lam i < lohiThreshold G x β lam := by
  unfold lowInfoVerts
  rfl

/-- High-information vertex set $V_H = \{i \in V \mid \tilde{S}_i(\beta) \ge T\}$ (Step 5). -/
def highInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) : Set V :=
  {i : V | lohiThreshold G x β lam ≤ normalizedShapeScore G x β lam i}

@[simp]
theorem mem_highInfoVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) (i : V) :
    i ∈ highInfoVerts G x β lam ↔
      lohiThreshold G x β lam ≤ normalizedShapeScore G x β lam i := by
  unfold highInfoVerts
  rfl

/-- Low-information induced subgraph $G_L = G[V_L]$ (Step 5). -/
abbrev lowInfoSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) : SimpleGraph (lowInfoVerts G x β lam) :=
  G.induce (lowInfoVerts G x β lam)

/-- High-information induced subgraph $G_H = G[V_H]$ (Step 5). -/
abbrev highInfoSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) : SimpleGraph (highInfoVerts G x β lam) :=
  G.induce (highInfoVerts G x β lam)

/-- The low-information and high-information vertex sets are disjoint:
$V_L \cap V_H = \emptyset$. -/
theorem disjoint_lowInfoVerts_highInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) :
    Disjoint (lowInfoVerts G x β lam) (highInfoVerts G x β lam) := by
  simp only [Set.disjoint_left, lowInfoVerts, highInfoVerts, Set.mem_ofPred_eq]
  intro i hiL hiH
  exact not_lt_of_ge hiH hiL

/-- The low-information and high-information vertex sets cover the entire vertex set:
$V_L \cup V_H = V$. -/
theorem union_lowInfoVerts_highInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) :
    lowInfoVerts G x β lam ∪ highInfoVerts G x β lam = Set.univ := by
  ext i
  simp only [Set.mem_union, lowInfoVerts, highInfoVerts, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact lt_or_ge _ _

/-- $(V_L, V_H)$ is a complementary bipartition of $V$. -/
theorem isCompl_lowInfoVerts_highInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) :
    IsCompl (lowInfoVerts G x β lam) (highInfoVerts G x β lam) :=
  ⟨disjoint_lowInfoVerts_highInfoVerts G x β lam,
    by rw [codisjoint_iff, union_lowInfoVerts_highInfoVerts, Set.top_eq_univ]⟩

/-- The cardinalities of $V_L$ and $V_H$ sum to $|V|$. -/
theorem card_lowInfoVerts_add_card_highInfoVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ) :
    by
      classical
      exact (lowInfoVerts G x β lam).toFinset.card +
        (highInfoVerts G x β lam).toFinset.card = Fintype.card V := by
  classical
  have hdisj : Disjoint (lowInfoVerts G x β lam).toFinset (highInfoVerts G x β lam).toFinset := by
    rw [Set.disjoint_toFinset]
    exact disjoint_lowInfoVerts_highInfoVerts G x β lam
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (lowInfoVerts G x β lam).toFinset ∪ (highInfoVerts G x β lam).toFinset =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    exact lt_or_ge (normalizedShapeScore G x β lam i) (lohiThreshold G x β lam)
  rw [hunion, Finset.card_univ]

/-- Whenever the local shape-operator score is uniform across all nodes (e.g. on an edgeless
graph or a regular graph with uniform labeling), $T = 0$, $V_L = \emptyset$, and $V_H = V$. -/
theorem lowInfoVerts_eq_empty_of_const_score (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β lam : ℝ)
    (hconst : ∀ i j : V, localShapeScore G x i β lam = localShapeScore G x j β lam) :
    lowInfoVerts G x β lam = ∅ ∧ highInfoVerts G x β lam = Set.univ := by
  have hnorm0 : ∀ i : V, normalizedShapeScore G x β lam i = 0 :=
    fun i ↦ minMaxNormalize_eq_zero_of_const _ hconst i
  have hT0 : lohiThreshold G x β lam = 0 := by
    obtain ⟨i, hi⟩ := empiricalQuantile_mem_range (normalizedShapeScore G x β lam) (3 / 4)
    rw [lohiThreshold, thirdQuartile, hi, hnorm0 i]
  have hL : lowInfoVerts G x β lam = ∅ := by
    ext i
    simp [lowInfoVerts, hnorm0 i, hT0]
  refine ⟨hL, ?_⟩
  have hu := union_lowInfoVerts_highInfoVerts G x β lam
  rw [hL, Set.empty_union] at hu
  exact hu

end LOHIDecomposition

section CutMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of cut edges between $S$ and $S^c$ in simple graph $G$. -/
def cutEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2)).card

lemma cutEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdgeCount G S = ((S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  unfold cutEdgeCount
  rfl

/-- Volume $\mathrm{vol}_G(S) = \sum_{v \in S} \deg_G(v)$ of vertex subset $S$. -/
def subsetVolume (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.degree v

omit [DecidableEq V] in
lemma subsetVolume_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    subsetVolume G S = ∑ v ∈ S, G.degree v := by
  unfold subsetVolume
  rfl

/-- Cut edge count never exceeds $\mathrm{vol}_G(S)$. -/
theorem cutEdgeCount_le_subsetVolume (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdgeCount G S ≤ subsetVolume G S := by
  rw [cutEdgeCount, subsetVolume]
  have hpart : (S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2) =
      S.biUnion (fun u ↦ ((G.neighborFinset u).filter (fun v ↦ v ∈ Sᶜ)).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hu, hv⟩, hadj⟩
      exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
    · rintro ⟨a, ha, b, ⟨hadj, hb⟩, hEq⟩
      cases hEq
      exact ⟨⟨ha, hb⟩, hadj⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.card_map, ← G.card_neighborFinset_eq_degree u]
    exact Finset.card_filter_le _ _
  · intro u _ w _ huw
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hp1 hp2
    rcases hp1 with ⟨v₁, _, rfl⟩
    rcases hp2 with ⟨v₂, _, hEq⟩
    exact huw (Prod.mk.inj hEq).1.symm

/-- Cut edge count is symmetric under complementation: $|\mathrm{cut}(S)| = |\mathrm{cut}(S^c)|$. -/
theorem cutEdgeCount_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdgeCount G Sᶜ = cutEdgeCount G S := by
  simp only [cutEdgeCount, compl_compl]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    obtain ⟨hv, hu⟩ := Prod.mk.inj h
    exact Prod.ext hu hv
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(v, u), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

/-- Conductance $\phi(S) = |\mathrm{cut}_G(S)| / \min(\mathrm{vol}_G(S), \mathrm{vol}_G(S^c))$
of a vertex subset $S \subseteq V$ (Section 6). -/
noncomputable def cutConductance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (cutEdgeCount G S : ℝ) / (min (subsetVolume G S) (subsetVolume G Sᶜ) : ℝ)

lemma cutConductance_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutConductance G S =
      (cutEdgeCount G S : ℝ) / (min (subsetVolume G S) (subsetVolume G Sᶜ) : ℝ) := by
  unfold cutConductance
  rfl

/-- Conductance is always non-negative. -/
theorem cutConductance_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ cutConductance G S :=
  div_nonneg (Nat.cast_nonneg _) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Conductance is symmetric under complementation: $\phi(S^c) = \phi(S)$. -/
theorem cutConductance_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutConductance G Sᶜ = cutConductance G S := by
  simp [cutConductance, cutEdgeCount_compl, min_comm]

/-- Conductance never exceeds $1$. -/
theorem cutConductance_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutConductance G S ≤ 1 := by
  rw [cutConductance]
  by_cases h0 : min (subsetVolume G S) (subsetVolume G Sᶜ) = 0
  · rw [← Nat.cast_min, h0]
    simp
  · rw [← Nat.cast_min, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (le_min (cutEdgeCount_le_subsetVolume G S)
      (by rw [← cutEdgeCount_compl]; exact cutEdgeCount_le_subsetVolume G Sᶜ))

end CutMetrics

section PartitionMetrics

variable {V : Type*} [Fintype V]

/-- Total number of ordered adjacent pairs $2|E(G)|$. -/
def totalAdjPairs (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).card

lemma totalAdjPairs_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalAdjPairs G = ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  unfold totalAdjPairs
  rfl

/-- Number of ordered intra-community adjacent pairs $2|E_{\mathrm{intra}}(G, c)|$. -/
def intraClusterAdjPairs {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card

lemma intraClusterAdjPairs_def {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) :
    intraClusterAdjPairs G c =
      ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card := by
  unfold intraClusterAdjPairs
  rfl

/-- Coverage of a community assignment $c : V \to \kappa$, defined as the ratio of
intra-community edges to total edges (Section 6). -/
noncomputable def partitionCoverage {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) : ℝ :=
  (intraClusterAdjPairs G c : ℝ) / (totalAdjPairs G : ℝ)

lemma partitionCoverage_def {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) :
    partitionCoverage G c = (intraClusterAdjPairs G c : ℝ) / (totalAdjPairs G : ℝ) := by
  unfold partitionCoverage
  rfl

/-- Coverage always lies in $[0, 1]$. -/
theorem partitionCoverage_mem_Icc {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) :
    partitionCoverage G c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [partitionCoverage]
  by_cases h0 : totalAdjPairs G = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

/-- Placing all vertices into a single community yields coverage $1$ on any nonempty-edge graph. -/
theorem partitionCoverage_const {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k₀ : κ) (hE : 0 < totalAdjPairs G) :
    partitionCoverage G (fun _ ↦ k₀) = 1 := by
  simp only [partitionCoverage, intraClusterAdjPairs, totalAdjPairs, and_true]
  exact div_self (Nat.cast_ne_zero.mpr hE.ne')

/-- Performance of a community assignment $c : V \to \kappa$, defined as the fraction of vertex
pairs that are either adjacent within the same community or non-adjacent across distinct
communities (Section 6). -/
noncomputable def partitionPerformance {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) : ℝ :=
  let agrees := (Finset.univ : Finset V).offDiag.filter
    (fun p ↦ (G.Adj p.1 p.2 ∧ c p.1 = c p.2) ∨ (¬ G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2))
  (agrees.card : ℝ) / ((Finset.univ : Finset V).offDiag.card : ℝ)

/-- Performance always lies in $[0, 1]$. -/
theorem partitionPerformance_mem_Icc {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) :
    partitionPerformance G c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [partitionPerformance]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases h0 : (Finset.univ : Finset V).offDiag.card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Newman modularity
$Q(G, c) = \frac{1}{2m} \sum_{u, v} (A_{uv} - \frac{d_u d_v}{2m}) \mathbf{1}_{c(u) = c(v)}$
of a community assignment $c : V \to \kappa$ (Section 6). -/
noncomputable def partitionModularity {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) : ℝ :=
  let m2 : ℝ := totalAdjPairs G
  (1 / m2) * ∑ p : V × V,
    if c p.1 = c p.2 then
      (if G.Adj p.1 p.2 then (1 : ℝ) else 0) -
        ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)) / m2
    else 0

/-- Handshake identity: $\sum_{v \in V} \deg_G(v) = 2|E(G)|$. -/
theorem sum_degree_eq_totalAdjPairs (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = totalAdjPairs G := by
  classical
  rw [totalAdjPairs]
  have hpart : (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2) =
      Finset.univ.biUnion (fun u ↦ (G.neighborFinset u).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro hadj
      exact ⟨u, v, hadj, rfl⟩
    · rintro ⟨a, b, hadj, hEq⟩
      cases hEq
      exact hadj
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_map, G.card_neighborFinset_eq_degree u]
  · intro u _ w _ huw
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset] at hp1 hp2
    rcases hp1 with ⟨v₁, _, rfl⟩
    rcases hp2 with ⟨v₂, _, hEq⟩
    exact huw (Prod.mk.inj hEq).1.symm

/-- Placing all vertices into a single community yields Newman modularity
$Q(G, \mathrm{const}) = 0$. -/
theorem partitionModularity_const_eq_zero {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k₀ : κ) :
    partitionModularity G (fun _ ↦ k₀) = 0 := by
  rw [partitionModularity]
  simp only [↓reduceIte, Finset.sum_sub_distrib]
  have hadj : (∑ p : V × V, if G.Adj p.1 p.2 then (1 : ℝ) else 0) = (totalAdjPairs G : ℝ) := by
    simp only [totalAdjPairs, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have hdeg : (∑ p : V × V, ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)) / (totalAdjPairs G : ℝ)) =
      (totalAdjPairs G : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum (f := fun v : V ↦ (G.degree v : ℝ))
      (g := fun v : V ↦ (G.degree v : ℝ))]
    have hs : (∑ v : V, (G.degree v : ℝ)) = (totalAdjPairs G : ℝ) := by
      exact_mod_cast sum_degree_eq_totalAdjPairs G
    rw [hs]
    by_cases h0 : (totalAdjPairs G : ℝ) = 0
    · simp [h0]
    · exact mul_inv_cancel_right₀ h0 _
  rw [hadj, hdeg, sub_self, mul_zero]

end PartitionMetrics

end Papers.arxiv_2406_17144

end
