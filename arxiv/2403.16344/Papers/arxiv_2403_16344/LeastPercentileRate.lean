module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16344.ParallelGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least-Percentile (LqP) Rate Optimization on Parallel Gaussian Channels (Section III-D)

Formalizes Section III-D of `arXiv:2403.16344v1` under standard Lean axioms:
continuity and existence of optimal power allocations for least-$q^{\mathrm{th}}$-percentile (LqP)
rate maximization; vanishing of the $K_q - 1$ smallest sorted rates at every LqP optimum; a
non-strict descending-noise tie witness; exact user-indexed zero-power/zero-rate structure under
strict noise ordering together with existential zero-rate optimality under weak noise ordering;
and equivalence to the reduced tail max-min-rate optimization problem over users $K_q, \ldots, K$.

## Main declarations

- **Continuity, order-statistic form, and existence of LqP optima**:
  `Papers.arxiv_2403_16344.continuousOn_parallelLqPObj`,
  `Papers.arxiv_2403_16344.exists_isMaxOn_parallelLqPObj`,
  `Papers.arxiv_2403_16344.parallelLqPObj_eq_incSort`.
- **Zero-rate structure at LqP optima**:
  `Papers.arxiv_2403_16344.incSort_parallelRate_eq_zero_of_isMaxOn_parallelLqPObj`,
  `Papers.arxiv_2403_16344.parallelLqPObj_tie_counterexample`,
  `Papers.arxiv_2403_16344.parallelRate_eq_zero_of_isMaxOn_parallelLqPObj_of_strictAnti`,
  `Papers.arxiv_2403_16344.exists_isMaxOn_parallelLqPObj_zero_rates_of_antitone`.
- **Equivalence to reduced tail max-min-rate optimization**:
  `Papers.arxiv_2403_16344.parallelTailMinRateObj`,
  `Papers.arxiv_2403_16344.parallelTailMinRateObj_eq_inf'`,
  `Papers.arxiv_2403_16344.parallelLqPOptVal`,
  `Papers.arxiv_2403_16344.parallelTailMinRateOptVal`,
  `Papers.arxiv_2403_16344.isMaxOn_parallelLqPObj_of_isMaxOn_parallelTailMinRateObj`,
  `Papers.arxiv_2403_16344.parallelLqPOptVal_eq_parallelTailMinRateOptVal`,
  `Papers.arxiv_2403_16344.isMaxOn_parallelLqPObj_iff_parallelTailMinRateObj_of_strictAnti`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section III-D, lines
  447–490): `\label{PPR_problem_interference_free}`,
  `\label{PPR_zero_rates}` (lines 466–471), and `\label{PPR_optimal_solution}` /
  `\label{PPR_problem_equiv_max_min}` (lines 475–487).

## Formalization Notes

In `bare_jrnl.tex` (`arXiv:2403.16344v1`, Remark 5, lines 466–471),
under the weak descending-noise convention $z_1 \ge z_2 \ge \cdots \ge z_K > 0$, tied noise
powers allow LqP-optimal solutions to permute which tied users receive zero power: for $K = 3$,
$q = 50$ ($K_q = 2$), $z = (1, 1, 1)$, and $P_{\max} = 2$, the allocation $p = (1, 0, 1)$ is
globally LqP-optimal yet $r_1(p) = \log 2 \ne 0$. The sorted rate identity
$r^\uparrow_1 = \cdots = r^\uparrow_{K_q - 1} = 0$ holds unconditionally, the indexed identity
$r_1 = \cdots = r_{K_q - 1} = 0$ holds at every optimal solution under strict noise ordering
$z_1 > z_2 > \cdots > z_K > 0$, and at least one optimal solution satisfies the indexed identity
under weak descending noise $z_1 \ge \cdots \ge z_K > 0$.
-/

public section

namespace Papers.arxiv_2403_16344

open TauCeti

/-! ### 1. Continuity, Existence, and Order-Statistic Characterization -/

/-- When $z_k > 0$ for all $k$, the LqP rate objective `parallelLqPObj m z` is continuous on
`parallelFeasibleSet K Pmax`. -/
theorem continuousOn_parallelLqPObj {K : ℕ} (m : ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k)
    (Pmax : ℝ) : ContinuousOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) := by
  have heq : parallelLqPObj m z = fun p ↦ parallelSLqPObj m z p - parallelSLqPObj (m - 1) z p := by
    ext p; rw [parallelLqPObj_def, parallelSLqPObj_def, parallelSLqPObj_def]
  rw [heq]
  exact (continuousOn_parallelSLqPObj m hz Pmax).sub (continuousOn_parallelSLqPObj (m - 1) hz Pmax)

/-- Existence of a globally optimal power allocation for the parallel Gaussian LqP rate
maximization problem whenever $P_{\max} \ge 0$ and $z_k > 0$ for all $k$. -/
theorem exists_isMaxOn_parallelLqPObj {K : ℕ} (m : ℕ) {z : Fin K → ℝ} {Pmax : ℝ}
    (hP : 0 ≤ Pmax) (hz : ∀ k, 0 < z k) :
    ∃ p ∈ parallelFeasibleSet K Pmax,
      IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p :=
  (isCompact_parallelFeasibleSet K Pmax).exists_isMaxOn (nonempty_parallelFeasibleSet K hP)
    (continuousOn_parallelLqPObj m hz Pmax)

/-- For $1 \le m \le K$, the LqP rate objective equals the $m^{\mathrm{th}}$ smallest user rate
$r^\uparrow_m(p)$. -/
theorem parallelLqPObj_eq_incSort {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) (z p : Fin K → ℝ) :
    parallelLqPObj m z p = incSort (parallelRate z p) ⟨m - 1, by omega⟩ := by
  rw [parallelLqPObj_def, slqp_sub_slqp_pred_eq_incSort hm1 hmK]

/-! ### 2. Zero-Rate Structure at LqP Optima -/

private lemma apply_sort_eq_incSort {K : ℕ} (r : Fin K → ℝ) (i : Fin K) :
    r (Tuple.sort r i) = incSort r i := by
  rw [incSort_def]; rfl

private lemma incSort_nonneg_of_nonneg {K : ℕ} {r : Fin K → ℝ} (hr : ∀ k, 0 ≤ r k) (i : Fin K) :
    0 ≤ incSort r i := by
  rw [← apply_sort_eq_incSort]; exact hr _

private lemma card_filter_lt_eq' {K n : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ i.val < n).card = n := by
  have hbij : (Finset.univ.filter fun i : Fin K ↦ i.val < n) =
      Finset.univ.map (Fin.castLEEmb hn) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_filter_ge_eq {K n : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ n ≤ i.val).card = K - n := by
  let emb : Fin (K - n) ↪ Fin K :=
    ⟨fun j ↦ ⟨n + j.val, by omega⟩,
      fun j₁ j₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hbij : (Finset.univ.filter fun i : Fin K ↦ n ≤ i.val) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val - n, by omega⟩, Fin.ext (by change n + (i.val - n) = i.val; omega)⟩,
      fun ⟨j, hj⟩ ↦ by subst hj; change n ≤ n + j.val; omega⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma le_incSort_of_card_le {K idx : ℕ} (hidx : idx < K) {x : Fin K → ℝ} {c : ℝ}
    {U : Finset (Fin K)} (hU_card : K - idx ≤ U.card) (hU : ∀ k ∈ U, c ≤ x k) :
    c ≤ incSort x ⟨idx, hidx⟩ := by
  let A : Finset (Fin K) :=
    (Finset.univ.filter fun i : Fin K ↦ i.val < idx + 1).map (Tuple.sort x).toEmbedding
  have hA_card : A.card = idx + 1 := by rw [Finset.card_map, card_filter_lt_eq' (by omega)]
  have hunion : (A ∪ U).card ≤ K := (Finset.card_le_univ (A ∪ U)).trans (by simp)
  have hsum := Finset.card_union_add_card_inter A U
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ U).card)
  rw [Finset.mem_inter] at hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk.1
  have hi_lt : i.val < idx + 1 := (Finset.mem_filter.mp hi).2
  have hi_le : i ≤ ⟨idx, hidx⟩ := Fin.le_def.mpr (by change i.val ≤ idx; omega)
  have h1 : c ≤ incSort x i := by
    simpa only [Equiv.toEmbedding_apply, apply_sort_eq_incSort] using hU _ hk.2
  exact h1.trans (incSort_monotone x hi_le)

private lemma incSort_le_of_card_le {K idx : ℕ} (hidx : idx < K) {x : Fin K → ℝ} {c : ℝ}
    {L : Finset (Fin K)} (hL_card : idx + 1 ≤ L.card) (hL : ∀ k ∈ L, x k ≤ c) :
    incSort x ⟨idx, hidx⟩ ≤ c := by
  let B : Finset (Fin K) :=
    (Finset.univ.filter fun i : Fin K ↦ idx ≤ i.val).map (Tuple.sort x).toEmbedding
  have hB_card : B.card = K - idx := by rw [Finset.card_map, card_filter_ge_eq hidx.le]
  have hunion : (L ∪ B).card ≤ K := (Finset.card_le_univ (L ∪ B)).trans (by simp)
  have hsum := Finset.card_union_add_card_inter L B
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (L ∩ B).card)
  rw [Finset.mem_inter] at hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk.2
  have hi_ge : (⟨idx, hidx⟩ : Fin K) ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hi).2
  have h1 : incSort x i ≤ c := by
    simpa only [Equiv.toEmbedding_apply, apply_sort_eq_incSort] using hL _ hk.1
  exact (incSort_monotone x hi_ge).trans h1

/-- At any optimal solution $p \in \mathcal{P}$ of `parallelLqPObj m z` ($1 \le m \le K$,
$z_k > 0$), the $m - 1$ smallest sorted rates vanish: $r^\uparrow_j(p) = 0$ for $j < m - 1$. -/
theorem incSort_parallelRate_eq_zero_of_isMaxOn_parallelLqPObj {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p)
    {j : Fin K} (hj : j.val < m - 1) :
    incSort (parallelRate z p) j = 0 := by
  classical
  set r := parallelRate z p
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ parallelRate_nonneg (hz k) (hp_nn k)
  let σ := Tuple.sort r
  have hge0 : 0 ≤ incSort r j := incSort_nonneg_of_nonneg hr_nn j
  by_contra hne
  have hgt0 : 0 < r (σ j) := by
    simpa only [σ, apply_sort_eq_incSort] using lt_of_le_of_ne hge0 (Ne.symm hne)
  have hp_pos : 0 < p (σ j) := by
    by_contra hnp
    have hpz : p (σ j) = 0 := le_antisymm (not_lt.mp hnp) (hp_nn (σ j))
    have hrz : r (σ j) = 0 := by simp [r, parallelRate_apply, hpz]
    linarith
  let U : Finset (Fin K) :=
    (Finset.univ.filter fun i : Fin K ↦ m - 1 ≤ i.val).map σ.toEmbedding
  have hU_card : U.card = K - (m - 1) := by rw [Finset.card_map, card_filter_ge_eq (by omega)]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hσj_notU : σ j ∉ U := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hmem
    have hij : i = j := σ.injective heq
    have hi_ge := (Finset.mem_filter.mp hi).2
    subst hij; omega
  let q : Fin K → ℝ := fun k ↦
    p k - (if k = σ j then p (σ j) else 0) + (if k ∈ U then p (σ j) / (U.card : ℝ) else 0)
  have hq_mem : q ∈ parallelFeasibleSet K Pmax := by
    rw [mem_parallelFeasibleSet_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hpk := hp_nn k; have hdiv := div_nonneg hp_pos.le hU_pos.le
      by_cases hk : k = σ j
      · subst hk; simp [q, hσj_notU]
      · by_cases hkU : k ∈ U <;> simp only [q, hk, hkU, ↓reduceIte, sub_zero, add_zero] <;> linarith
    · have hsum_q : ∑ k, q k = ∑ k, p k := by
        simp only [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hU_pos.ne']; ring
      exact hsum_q.trans_le hp_sum
  set v := incSort r ⟨m - 1, by omega⟩
  have hU_gt : ∀ k ∈ U, v < parallelRate z q k := by
    intro k hkU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hkU
    have hi_ge := (Finset.mem_filter.mp hi).2
    have hv_le : v ≤ r (σ i) := by
      rw [show r (σ i) = incSort r i from apply_sort_eq_incSort r i]
      exact incSort_monotone r (Fin.le_def.mpr hi_ge)
    have hne_ij : σ i ≠ σ j := fun h ↦ hσj_notU (h ▸ hkU)
    have hp_lt : p (σ i) < q (σ i) := by
      have hkU' : σ i ∈ U := hkU
      simp only [q, hne_ij, hkU', ↓reduceIte, sub_zero]; linarith [div_pos hp_pos hU_pos]
    exact hv_le.trans_lt (parallelRate_lt_of_lt (hz (σ i)) (hp_nn (σ i)) hp_lt)
  let μ : ℝ := U.inf' hU_ne (parallelRate z q)
  have hv_lt_μ : v < μ := (Finset.lt_inf'_iff hU_ne).mpr hU_gt
  have hμ_le : μ ≤ incSort (parallelRate z q) ⟨m - 1, by omega⟩ :=
    le_incSort_of_card_le (by omega) hU_card.ge (fun k hk ↦ Finset.inf'_le _ hk)
  have hmax_le : parallelLqPObj m z q ≤ parallelLqPObj m z p := isMaxOn_iff.mp hp_max q hq_mem
  rw [parallelLqPObj_eq_incSort hm1 hmK, parallelLqPObj_eq_incSort hm1 hmK] at hmax_le; linarith

private abbrev tailFinset (K m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun k : Fin K ↦ m - 1 ≤ k.val

private lemma tailFinset_card {K m : ℕ} (hmK : m ≤ K) :
    (tailFinset K m).card = K - (m - 1) :=
  card_filter_ge_eq (by omega)

private lemma tailFinset_nonempty {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    (tailFinset K m).Nonempty :=
  ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

private lemma tailNoiseSum_pos {K m : ℕ} {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m)
    (hmK : m ≤ K) : 0 < ∑ k ∈ tailFinset K m, z k :=
  Finset.sum_pos (fun k _ ↦ hz k) (tailFinset_nonempty hm1 hmK)

private lemma sum_sdiff_add_inter_eq {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma sum_tailFinset_le_of_antitone {K m : ℕ} {z : Fin K → ℝ} (hz_anti : Antitone z)
    (hm1 : 1 ≤ m) (hmK : m ≤ K) {U : Finset (Fin K)}
    (hU_card : U.card = (tailFinset K m).card) :
    ∑ k ∈ tailFinset K m, z k ≤ ∑ k ∈ U, z k := by
  classical
  set T := tailFinset K m; let idx : Fin K := ⟨m - 1, by omega⟩
  have hTU_card : (T \ U).card = (U \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T U
    have h2 := Finset.card_sdiff_add_card_inter U T
    rw [Finset.inter_comm] at h1; omega
  have h1 : ∑ j ∈ T \ U, z j ≤ (T \ U).card • z idx := by
    rw [← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦
      hz_anti (Fin.le_def.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)
  have h2 : (U \ T).card • z idx ≤ ∑ k ∈ U \ T, z k := by
    rw [← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k.val < m - 1 := not_le.mp fun hge ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact hz_anti (Fin.le_def.mpr hk_lt.le)
  rw [hTU_card] at h1
  linarith [sum_sdiff_add_inter_eq T U z, sum_sdiff_add_inter_eq U T z,
    show ∑ k ∈ T ∩ U, z k = ∑ k ∈ U ∩ T, z k by rw [Finset.inter_comm]]

private lemma sum_tailFinset_lt_of_strictAnti {K m : ℕ} {z : Fin K → ℝ}
    (hz_strict : StrictAnti z) (hm1 : 1 ≤ m) (hmK : m ≤ K) {U : Finset (Fin K)}
    (hU_card : U.card = (tailFinset K m).card) (hne : U ≠ tailFinset K m) :
    ∑ k ∈ tailFinset K m, z k < ∑ k ∈ U, z k := by
  classical
  set T := tailFinset K m; let idx : Fin K := ⟨m - 1, by omega⟩
  have hnot_sub : ¬ U ⊆ T := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hU_card.ge)
  obtain ⟨k₀, hk₀U, hk₀T⟩ := Finset.not_subset.mp hnot_sub
  have hUT_ne : (U \ T).Nonempty := ⟨k₀, Finset.mem_sdiff.mpr ⟨hk₀U, hk₀T⟩⟩
  have hTU_card : (T \ U).card = (U \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T U
    have h2 := Finset.card_sdiff_add_card_inter U T
    rw [Finset.inter_comm] at h1; omega
  have h1 : ∑ j ∈ T \ U, z j ≤ (T \ U).card • z idx := by
    rw [← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦
      hz_strict.antitone (Fin.le_def.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)
  have h2 : (U \ T).card • z idx < ∑ k ∈ U \ T, z k := by
    rw [← Finset.sum_const]
    refine Finset.sum_lt_sum_of_nonempty hUT_ne fun k hk ↦ ?_
    have hk_lt : k.val < m - 1 := not_le.mp fun hge ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact hz_strict (Fin.lt_def.mpr hk_lt)
  rw [hTU_card] at h1
  linarith [sum_sdiff_add_inter_eq T U z, sum_sdiff_add_inter_eq U T z,
    show ∑ k ∈ T ∩ U, z k = ∑ k ∈ U ∩ T, z k by rw [Finset.inter_comm]]

private lemma mul_exp_sub_one_le_of_le_parallelRate {K : ℕ} {z p : Fin K → ℝ} {k : Fin K}
    {w : ℝ} (hzk : 0 < z k) (hpk : 0 ≤ p k) (hw : w ≤ parallelRate z p k) :
    z k * (Real.exp w - 1) ≤ p k := by
  rw [parallelRate_apply] at hw
  have h1_pos : 0 < 1 + p k / z k := by linarith [div_nonneg hpk hzk.le]
  have hexp_le : Real.exp w ≤ 1 + p k / z k := by
    rw [← Real.exp_log h1_pos]; exact Real.exp_le_exp.mpr hw
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hexp_le) hzk.le
  linarith [mul_div_cancel₀ (p k) hzk.ne']

private noncomputable def tailEqualPower {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ)
    (k : Fin K) : ℝ :=
  if m - 1 ≤ k.val then Pmax * z k / ∑ j ∈ tailFinset K m, z j else 0

private lemma tailEqualPower_mem {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} (hz : ∀ k, 0 < z k)
    (hP : 0 ≤ Pmax) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    tailEqualPower m z Pmax ∈ parallelFeasibleSet K Pmax := by
  have hZ : 0 < ∑ j ∈ tailFinset K m, z j := tailNoiseSum_pos hz hm1 hmK
  rw [mem_parallelFeasibleSet_iff]
  refine ⟨fun k ↦ by have hzk := (hz k).le; dsimp [tailEqualPower]; split_ifs <;> positivity, ?_⟩
  have hsum : ∑ k, tailEqualPower m z Pmax k = Pmax := by
    have hsplit : ∑ k, tailEqualPower m z Pmax k =
        ∑ k ∈ tailFinset K m, (Pmax * z k / ∑ j ∈ tailFinset K m, z j) := by
      simp [tailEqualPower, tailFinset, Finset.sum_filter]
    have hfactor : ∑ k ∈ tailFinset K m, (Pmax * z k / ∑ j ∈ tailFinset K m, z j) =
        Pmax * (∑ k ∈ tailFinset K m, z k) / ∑ j ∈ tailFinset K m, z j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit, hfactor, mul_div_cancel_right₀ _ hZ.ne']
  exact hsum.le

private lemma parallelRate_tailEqualPower_lt {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} {k : Fin K}
    (hk : k.val < m - 1) : parallelRate z (tailEqualPower m z Pmax) k = 0 := by
  have hnot : ¬ m - 1 ≤ k.val := by omega
  simp [tailEqualPower, hnot, parallelRate_apply]

private lemma parallelRate_tailEqualPower_ge {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hz : ∀ k, 0 < z k) {k : Fin K} (hk : m - 1 ≤ k.val) :
    parallelRate z (tailEqualPower m z Pmax) k =
      Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) := by
  simp only [parallelRate_apply, tailEqualPower, hk, ↓reduceIte]
  congr 1; field_simp [(hz k).ne']

private lemma eq_tailEqualPower_of_tail_lb {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ} {p : Fin K → ℝ}
    (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K) (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hlb : ∀ k ∈ tailFinset K m, Pmax * z k / (∑ j ∈ tailFinset K m, z j) ≤ p k) :
    p = tailEqualPower m z Pmax := by
  classical
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  set T := tailFinset K m
  have hZ : 0 < ∑ j ∈ T, z j := tailNoiseSum_pos hz hm1 hmK
  have hT_sum_eq : ∑ k ∈ T, Pmax * z k / ∑ j ∈ T, z j = Pmax := by
    have hfactor : ∑ k ∈ T, Pmax * z k / ∑ j ∈ T, z j =
        Pmax * (∑ k ∈ T, z k) / ∑ j ∈ T, z j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfactor, mul_div_cancel_right₀ _ hZ.ne']
  have hsum_T_ge : Pmax ≤ ∑ k ∈ T, p k := hT_sum_eq ▸ Finset.sum_le_sum hlb
  have hsplit : ∑ k, p k = (∑ k ∈ Finset.univ \ T, p k) + ∑ k ∈ T, p k := by
    rw [Finset.sum_sdiff (Finset.subset_univ T)]
  have hsdiff_nn : 0 ≤ ∑ k ∈ Finset.univ \ T, p k := Finset.sum_nonneg fun k _ ↦ hp_nn k
  have hzero_out : ∀ k ∈ Finset.univ \ T, p k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp_nn k).mp (by linarith)
  have hdiff_T_zero : ∑ k ∈ T, (p k - Pmax * z k / ∑ j ∈ T, z j) = 0 := by
    rw [Finset.sum_sub_distrib, hT_sum_eq]; linarith
  have heq_in : ∀ k ∈ T, p k = Pmax * z k / ∑ j ∈ T, z j := fun k hk ↦
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j hj ↦ sub_nonneg.mpr (hlb j hj)).mp hdiff_T_zero k hk)
  ext k; by_cases hk : m - 1 ≤ k.val
  · simp [tailEqualPower, hk, heq_in k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩), T]
  · have hk_out : k ∈ Finset.univ \ T :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun h ↦ hk (Finset.mem_filter.mp h).2⟩
    simp [tailEqualPower, hk, hzero_out k hk_out]

private lemma parallelLqPObj_tailEqualPower {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hz : ∀ k, 0 < z k) (hP : 0 ≤ Pmax) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    parallelLqPObj m z (tailEqualPower m z Pmax) =
      Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) := by
  classical
  rw [parallelLqPObj_eq_incSort hm1 hmK]
  set v := Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j)
  have hZ : 0 < ∑ j ∈ tailFinset K m, z j := tailNoiseSum_pos hz hm1 hmK
  have hv_nn : 0 ≤ v := Real.log_nonneg (by linarith [div_nonneg hP hZ.le])
  refine le_antisymm ?_ ?_
  · let k₀ : Fin K := ⟨m - 1, by omega⟩
    let L : Finset (Fin K) := insert k₀ (Finset.univ.filter fun k : Fin K ↦ k.val < m - 1)
    have hk₀_not : k₀ ∉ Finset.univ.filter fun k : Fin K ↦ k.val < m - 1 := by simp [k₀]
    have hL_card : (m - 1) + 1 ≤ L.card := by
      rw [Finset.card_insert_of_notMem hk₀_not, card_filter_lt_eq' (by omega)]
    refine incSort_le_of_card_le (by omega) hL_card fun k hk ↦ ?_
    rcases Finset.mem_insert.mp hk with rfl | hk_lt
    · exact (parallelRate_tailEqualPower_ge hz (k := k₀) le_rfl).le
    · rw [parallelRate_tailEqualPower_lt (Finset.mem_filter.mp hk_lt).2]; exact hv_nn
  · exact le_incSort_of_card_le (by omega) (tailFinset_card hmK).ge fun k hk ↦
      (parallelRate_tailEqualPower_ge hz (Finset.mem_filter.mp hk).2).ge

private lemma parallelLqPObj_le_closedForm {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K)
    {z : Fin K → ℝ} {Pmax : ℝ} (hz_anti : Antitone z) (hz : ∀ k, 0 < z k)
    {p : Fin K → ℝ} (hp_mem : p ∈ parallelFeasibleSet K Pmax) :
    parallelLqPObj m z p ≤ Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) := by
  classical
  rw [parallelLqPObj_eq_incSort hm1 hmK]
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  set r := parallelRate z p; set w := incSort r ⟨m - 1, by omega⟩
  have hw_nn : 0 ≤ w :=
    incSort_nonneg_of_nonneg (fun k ↦ parallelRate_nonneg (hz k) (hp_nn k)) _
  let U : Finset (Fin K) := (tailFinset K m).map (Tuple.sort r).toEmbedding
  have hU_card : U.card = (tailFinset K m).card := Finset.card_map _
  have hZ : 0 < ∑ j ∈ tailFinset K m, z j := tailNoiseSum_pos hz hm1 hmK
  have hexp_nn : 0 ≤ Real.exp w - 1 := sub_nonneg.mpr (Real.one_le_exp hw_nn)
  have hU_lb : ∀ k ∈ U, z k * (Real.exp w - 1) ≤ p k := by
    intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    simp only [Equiv.toEmbedding_apply]
    refine mul_exp_sub_one_le_of_le_parallelRate (hz _) (hp_nn _) ?_
    rw [show parallelRate z p (Tuple.sort r i) = incSort r i from apply_sort_eq_incSort r i]
    exact incSort_monotone r (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)
  have hsum_U : (∑ k ∈ tailFinset K m, z k) * (Real.exp w - 1) ≤ Pmax :=
    (mul_le_mul_of_nonneg_right (sum_tailFinset_le_of_antitone hz_anti hm1 hmK hU_card)
      hexp_nn).trans ((Finset.sum_mul _ _ _).trans_le ((Finset.sum_le_sum hU_lb).trans
      ((Finset.sum_le_univ_sum_of_nonneg hp_nn).trans hp_sum)))
  have hexp_bound : Real.exp w ≤ 1 + Pmax / ∑ j ∈ tailFinset K m, z j := by
    have hdiv := (le_div_iff₀ hZ).mpr
      (by linarith : (Real.exp w - 1) * ∑ j ∈ tailFinset K m, z j ≤ Pmax)
    linarith
  rw [← Real.log_exp w]
  exact Real.log_le_log (Real.exp_pos w) hexp_bound

/-- Witness demonstrating that under non-strict descending noise powers ($z = (1, 1, 1)$, $K = 3$,
$q = 50$, $P_{\max} = 2$), the allocation $p = (1, 0, 1)$ is globally LqP-optimal yet user $0$
has strictly positive rate $\log 2 \ne 0$. -/
theorem parallelLqPObj_tie_counterexample :
    let z : Fin 3 → ℝ := fun _ ↦ 1
    let p : Fin 3 → ℝ := ![1, 0, 1]
    Antitone z ∧ (∀ k, 0 < z k) ∧ percentileNum 3 50 = 2 ∧
      p ∈ parallelFeasibleSet 3 2 ∧
      IsMaxOn (parallelLqPObj (percentileNum 3 50) z) (parallelFeasibleSet 3 2) p ∧
      parallelRate z p 0 = Real.log 2 ∧ parallelRate z p 0 ≠ 0 := by
  dsimp only
  set z : Fin 3 → ℝ := fun _ ↦ 1; set p : Fin 3 → ℝ := ![1, 0, 1]
  have hz_anti : Antitone z := antitone_const
  have hz_pos : ∀ k, 0 < z k := fun _ ↦ zero_lt_one
  have hperc : percentileNum 3 50 = 2 := by
    refine le_antisymm (percentileNum_le_of_le (by omega) (by norm_num)) ?_
    have h1 := one_le_percentileNum (K := 3) (q := 50) (by omega) (by norm_num)
    by_contra hlt
    have heq1 : percentileNum 3 50 = 1 := by omega
    have hspec := (percentileNum_spec (K := 3) (q := 50) (by omega) (by norm_num)).2
    rw [heq1] at hspec; norm_num at hspec
  have hp_mem : p ∈ parallelFeasibleSet 3 2 := by
    rw [mem_parallelFeasibleSet_iff]
    refine ⟨fun k ↦ by fin_cases k <;> simp [p], ?_⟩
    simp [Fin.sum_univ_three, p]; norm_num
  have hZ : ∑ j ∈ tailFinset 3 2, z j = 2 := by
    have hcard : (tailFinset 3 2).card = 2 := tailFinset_card (by omega)
    simp [z, hcard]
  have hp_val : parallelLqPObj 2 z p = Real.log 2 := by
    refine le_antisymm ?_ ?_
    · have hle := parallelLqPObj_le_closedForm (m := 2) (by omega) (by omega) hz_anti hz_pos hp_mem
      rw [hZ] at hle; norm_num at hle; exact hle
    · rw [parallelLqPObj_eq_incSort (by omega) (by omega)]
      let U : Finset (Fin 3) := {0, 2}
      have hU_card : 3 - 1 ≤ U.card := by decide
      refine le_incSort_of_card_le (by omega) hU_card fun k hk ↦ ?_
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · simp [parallelRate_apply, p, z]; norm_num
      · rw [Finset.mem_singleton.mp hk2]; simp [parallelRate_apply, p, z]; norm_num
  have hp_max : IsMaxOn (parallelLqPObj (percentileNum 3 50) z) (parallelFeasibleSet 3 2) p := by
    rw [hperc, isMaxOn_iff]; intro q hq; rw [hp_val]
    have hle := parallelLqPObj_le_closedForm (m := 2) (by omega) (by omega) hz_anti hz_pos hq
    rw [hZ] at hle; norm_num at hle; exact hle
  have hr0 : parallelRate z p 0 = Real.log 2 := by simp [parallelRate_apply, p, z]; norm_num
  exact ⟨hz_anti, hz_pos, hperc, hp_mem, hp_max, hr0, hr0 ▸ (Real.log_pos (by norm_num)).ne'⟩

private lemma eq_tailEqualPower_of_parallelLqPObj_ge_of_strictAnti {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz_strict : StrictAnti z) (hz : ∀ k, 0 < z k)
    (hm1 : 1 ≤ m) (hmK : m ≤ K) (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hge : Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) ≤ parallelLqPObj m z p) :
    p = tailEqualPower m z Pmax := by
  classical
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hP : 0 ≤ Pmax := (Finset.sum_nonneg fun k _ ↦ hp_nn k).trans hp_sum
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · exact eq_tailEqualPower_of_tail_lb hz hm1 hmK hp_mem fun k _ ↦ by simp [hp_nn k]
  · set T := tailFinset K m
    have hZ : 0 < ∑ j ∈ T, z j := tailNoiseSum_pos hz hm1 hmK
    set r := parallelRate z p; set w := incSort r ⟨m - 1, by omega⟩
    have hw_eq : w = Real.log (1 + Pmax / ∑ j ∈ T, z j) := by
      have hle := parallelLqPObj_le_closedForm hm1 hmK hz_strict.antitone hz hp_mem
      rw [parallelLqPObj_eq_incSort hm1 hmK] at hge hle
      exact le_antisymm hle hge
    have hexp_sub : Real.exp w - 1 = Pmax / ∑ j ∈ T, z j := by
      rw [hw_eq, Real.exp_log (by positivity)]; ring
    have hexp_pos : 0 < Real.exp w - 1 := by rw [hexp_sub]; positivity
    let U : Finset (Fin K) := T.map (Tuple.sort r).toEmbedding
    have hU_card : U.card = T.card := Finset.card_map _
    have hU_lb : ∀ k ∈ U, z k * (Real.exp w - 1) ≤ p k := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      simp only [Equiv.toEmbedding_apply]
      refine mul_exp_sub_one_le_of_le_parallelRate (hz _) (hp_nn _) ?_
      rw [show parallelRate z p (Tuple.sort r i) = incSort r i from apply_sort_eq_incSort r i]
      exact incSort_monotone r (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)
    have hU_eq_T : U = T := by
      by_contra hne
      have hlt_Z := sum_tailFinset_lt_of_strictAnti hz_strict hm1 hmK hU_card hne
      have hZ_prod : (∑ k ∈ T, z k) * (Real.exp w - 1) = Pmax := by
        rw [hexp_sub, mul_div_cancel₀ _ hZ.ne']
      have hlt_prod : Pmax < (∑ k ∈ U, z k) * (Real.exp w - 1) :=
        hZ_prod ▸ mul_lt_mul_of_pos_right hlt_Z hexp_pos
      have hle_P : (∑ k ∈ U, z k) * (Real.exp w - 1) ≤ Pmax :=
        (Finset.sum_mul _ _ _).trans_le ((Finset.sum_le_sum hU_lb).trans
          ((Finset.sum_le_univ_sum_of_nonneg hp_nn).trans hp_sum))
      linarith
    rw [hU_eq_T] at hU_lb
    refine eq_tailEqualPower_of_tail_lb hz hm1 hmK hp_mem fun k hk ↦ ?_
    have h := hU_lb k hk; rw [hexp_sub] at h
    linarith [show z k * (Pmax / ∑ j ∈ T, z j) = Pmax * z k / ∑ j ∈ T, z j by ring]

/-- Under strict descending noise powers $z_1 > z_2 > \cdots > z_K > 0$, every optimal solution
$p \in \mathcal{P}$ of `parallelLqPObj m z` ($1 \le m \le K$) assigns zero power and zero rate to
users $0, \ldots, m - 2$ and equalizes the remaining rates at
$\log(1 + P_{\max} / \sum_{j \ge m - 1} z_j)$. -/
theorem parallelRate_eq_zero_of_isMaxOn_parallelLqPObj_of_strictAnti {K m : ℕ}
    {z : Fin K → ℝ} {Pmax : ℝ} {p : Fin K → ℝ} (hz_strict : StrictAnti z)
    (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p) :
    (∀ k : Fin K, k.val < m - 1 → p k = 0 ∧ parallelRate z p k = 0) ∧
      (∀ k : Fin K, m - 1 ≤ k.val →
        parallelRate z p k =
          Real.log
            (1 + Pmax / ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ m - 1 ≤ j.val), z j)) := by
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hP : 0 ≤ Pmax := (Finset.sum_nonneg fun k _ ↦ hp_nn k).trans hp_sum
  have hge : Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) ≤ parallelLqPObj m z p := by
    rw [← parallelLqPObj_tailEqualPower hz hP hm1 hmK]
    exact isMaxOn_iff.mp hp_max _ (tailEqualPower_mem hz hP hm1 hmK)
  have hp_eq := eq_tailEqualPower_of_parallelLqPObj_ge_of_strictAnti hz_strict hz hm1 hmK hp_mem hge
  subst hp_eq
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ parallelRate_tailEqualPower_ge hz hk⟩
  have hnot : ¬ m - 1 ≤ k.val := by omega
  exact ⟨by simp [tailEqualPower, hnot], parallelRate_tailEqualPower_lt hk⟩

/-- Under weak descending noise powers $z_1 \ge z_2 \ge \cdots \ge z_K > 0$ ($P_{\max} \ge 0$,
$1 \le m \le K$), there exists a globally optimal LqP power allocation assigning zero power and
zero rate to users $0, \ldots, m - 2$. -/
theorem exists_isMaxOn_parallelLqPObj_zero_rates_of_antitone {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} (hz_anti : Antitone z) (hz : ∀ k, 0 < z k) (hP : 0 ≤ Pmax) (hm1 : 1 ≤ m)
    (hmK : m ≤ K) :
    ∃ p ∈ parallelFeasibleSet K Pmax,
      IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p ∧
        ∀ k : Fin K, k.val < m - 1 → p k = 0 ∧ parallelRate z p k = 0 := by
  refine ⟨tailEqualPower m z Pmax, tailEqualPower_mem hz hP hm1 hmK, ?_, fun k hk ↦ ?_⟩
  · rw [isMaxOn_iff]; intro q hq
    exact (parallelLqPObj_le_closedForm hm1 hmK hz_anti hz hq).trans_eq
      (parallelLqPObj_tailEqualPower hz hP hm1 hmK).symm
  · have hnot : ¬ m - 1 ≤ k.val := by omega
    exact ⟨by simp [tailEqualPower, hnot], parallelRate_tailEqualPower_lt hk⟩

/-! ### 3. Equivalence to Tail Max-Min-Rate Optimization -/

/-- Tail minimum-rate objective $f_1(r_m(p), \ldots, r_K(p))$ over the $K - (m - 1)$ strongest
users. -/
noncomputable def parallelTailMinRateObj {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) : ℝ :=
  slqp 1 (fun j : Fin (K - (m - 1)) ↦ parallelRate z p ⟨m - 1 + j.val, by omega⟩)

lemma parallelTailMinRateObj_def {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) :
    parallelTailMinRateObj m z p =
      slqp 1 (fun j : Fin (K - (m - 1)) ↦ parallelRate z p ⟨m - 1 + j.val, by omega⟩) := by rfl

/-- For $1 \le m \le K$, `parallelTailMinRateObj m z p` equals the minimum rate across user
indices $m - 1 \le k < K$. -/
theorem parallelTailMinRateObj_eq_inf' {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (z p : Fin K → ℝ) :
    parallelTailMinRateObj m z p =
      (Finset.univ.filter fun k : Fin K ↦ m - 1 ≤ k.val).inf'
        ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        (parallelRate z p) := by
  have hne : NeZero (K - (m - 1)) := ⟨by omega⟩
  rw [parallelTailMinRateObj_def, slqp_one_eq_inf']
  refine le_antisymm (Finset.le_inf' _ _ fun k hk ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · have hk_ge : m - 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    let j : Fin (K - (m - 1)) := ⟨k.val - (m - 1), by omega⟩
    have hj_eq : (⟨m - 1 + j.val, by omega⟩ : Fin K) = k := by
      ext; change m - 1 + (k.val - (m - 1)) = k.val; omega
    have hle := Finset.inf'_le (fun u : Fin (K - (m - 1)) ↦
      parallelRate z p ⟨m - 1 + u.val, by omega⟩) (Finset.mem_univ j)
    rwa [hj_eq] at hle
  · exact Finset.inf'_le (parallelRate z p)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m - 1 ≤ m - 1 + j.val; omega⟩)

private lemma parallelTailMinRateObj_tailEqualPower {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    parallelTailMinRateObj m z (tailEqualPower m z Pmax) =
      Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) := by
  rw [parallelTailMinRateObj_eq_inf' hm1 hmK]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk ↦
    (parallelRate_tailEqualPower_ge hz (Finset.mem_filter.mp hk).2).ge)
  have hmem : (⟨m - 1, by omega⟩ : Fin K) ∈ tailFinset K m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  exact (Finset.inf'_le (parallelRate z (tailEqualPower m z Pmax)) hmem).trans_eq
    (parallelRate_tailEqualPower_ge hz le_rfl)

private lemma parallelTailMinRateObj_le_closedForm {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    {p : Fin K → ℝ} (hp_mem : p ∈ parallelFeasibleSet K Pmax) :
    parallelTailMinRateObj m z p ≤ Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) := by
  rw [parallelTailMinRateObj_eq_inf' hm1 hmK]
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  set T := tailFinset K m; set μ := T.inf' (tailFinset_nonempty hm1 hmK) (parallelRate z p)
  have hZ : 0 < ∑ j ∈ T, z j := tailNoiseSum_pos hz hm1 hmK
  have hT_lb : ∀ k ∈ T, z k * (Real.exp μ - 1) ≤ p k := fun k hk ↦
    mul_exp_sub_one_le_of_le_parallelRate (hz k) (hp_nn k) (Finset.inf'_le (parallelRate z p) hk)
  have hsum_T : (∑ k ∈ T, z k) * (Real.exp μ - 1) ≤ Pmax :=
    (Finset.sum_mul _ _ _).trans_le ((Finset.sum_le_sum hT_lb).trans
      ((Finset.sum_le_univ_sum_of_nonneg hp_nn).trans hp_sum))
  have hexp_bound : Real.exp μ ≤ 1 + Pmax / ∑ j ∈ T, z j := by
    linarith [(le_div_iff₀ hZ).mpr (by linarith : (Real.exp μ - 1) * ∑ j ∈ T, z j ≤ Pmax)]
  rw [← Real.log_exp μ]
  exact Real.log_le_log (Real.exp_pos μ) hexp_bound

private lemma eq_tailEqualPower_of_isMaxOn_parallelTailMinRateObj {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelTailMinRateObj m z) (parallelFeasibleSet K Pmax) p) :
    p = tailEqualPower m z Pmax := by
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hP : 0 ≤ Pmax := (Finset.sum_nonneg fun k _ ↦ hp_nn k).trans hp_sum
  set T := tailFinset K m; have hZ : 0 < ∑ j ∈ T, z j := tailNoiseSum_pos hz hm1 hmK
  set μ := parallelTailMinRateObj m z p
  have hμ_eq : μ = Real.log (1 + Pmax / ∑ j ∈ T, z j) := by
    refine le_antisymm (parallelTailMinRateObj_le_closedForm hz hm1 hmK hp_mem) ?_
    rw [← parallelTailMinRateObj_tailEqualPower hz hm1 hmK]
    exact isMaxOn_iff.mp hp_max _ (tailEqualPower_mem hz hP hm1 hmK)
  have hexp_sub : Real.exp μ - 1 = Pmax / ∑ j ∈ T, z j := by
    rw [hμ_eq, Real.exp_log (by positivity)]; ring
  refine eq_tailEqualPower_of_tail_lb hz hm1 hmK hp_mem fun k hk ↦ ?_
  have hμ_le : μ ≤ parallelRate z p k := by
    dsimp [μ]; rw [parallelTailMinRateObj_eq_inf' hm1 hmK]
    exact Finset.inf'_le (parallelRate z p) hk
  have h := mul_exp_sub_one_le_of_le_parallelRate (hz k) (hp_nn k) hμ_le
  rw [hexp_sub] at h
  linarith [show z k * (Pmax / ∑ j ∈ T, z j) = Pmax * z k / ∑ j ∈ T, z j by ring]

private lemma csSup_image_eq_of_isMaxOn {α : Type*} {s : Set α} {f : α → ℝ} {p : α}
    (hp_mem : p ∈ s) (hp_max : IsMaxOn f s p) : sSup (f '' s) = f p :=
  IsLUB.csSup_eq ⟨fun _ ⟨q, hq, hfq⟩ ↦ hfq ▸ isMaxOn_iff.mp hp_max q hq,
    fun _ hb ↦ hb ⟨p, hp_mem, rfl⟩⟩ ⟨f p, p, hp_mem, rfl⟩

/-- Optimal objective value $\sup_{p \in \mathcal{P}} (f_m(r(p)) - f_{m-1}(r(p)))$ of the parallel
Gaussian LqP rate maximization problem. -/
noncomputable def parallelLqPOptVal {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) : ℝ :=
  sSup (parallelLqPObj m z '' parallelFeasibleSet K Pmax)

lemma parallelLqPOptVal_def {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) :
    parallelLqPOptVal m z Pmax = sSup (parallelLqPObj m z '' parallelFeasibleSet K Pmax) := by rfl

/-- Optimal objective value $\sup_{p \in \mathcal{P}} f_1(r_m(p), \ldots, r_K(p))$ of the reduced
tail max-min-rate problem. -/
noncomputable def parallelTailMinRateOptVal {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) : ℝ :=
  sSup (parallelTailMinRateObj m z '' parallelFeasibleSet K Pmax)

lemma parallelTailMinRateOptVal_def {K : ℕ} (m : ℕ) (z : Fin K → ℝ) (Pmax : ℝ) :
    parallelTailMinRateOptVal m z Pmax =
      sSup (parallelTailMinRateObj m z '' parallelFeasibleSet K Pmax) := by rfl

/-- Under descending noise powers $z_1 \ge z_2 \ge \cdots \ge z_K > 0$ ($1 \le m \le K$), every
optimal solution $p \in \mathcal{P}$ of the tail max-min-rate problem `parallelTailMinRateObj m z`
assigns zero power and zero rate to users $0, \ldots, m - 2$ and is globally optimal for the LqP
rate maximization problem `parallelLqPObj m z`. -/
theorem isMaxOn_parallelLqPObj_of_isMaxOn_parallelTailMinRateObj {K m : ℕ} {z : Fin K → ℝ}
    {Pmax : ℝ} {p : Fin K → ℝ} (hz_anti : Antitone z) (hz : ∀ k, 0 < z k)
    (hm1 : 1 ≤ m) (hmK : m ≤ K) (hp_mem : p ∈ parallelFeasibleSet K Pmax)
    (hp_max : IsMaxOn (parallelTailMinRateObj m z) (parallelFeasibleSet K Pmax) p) :
    (∀ k : Fin K, k.val < m - 1 → p k = 0 ∧ parallelRate z p k = 0) ∧
      IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p := by
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hP : 0 ≤ Pmax := (Finset.sum_nonneg fun k _ ↦ hp_nn k).trans hp_sum
  have hp_eq := eq_tailEqualPower_of_isMaxOn_parallelTailMinRateObj hz hm1 hmK hp_mem hp_max
  subst hp_eq
  refine ⟨fun k hk ↦ ?_, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
  · have hnot : ¬ m - 1 ≤ k.val := by omega
    exact ⟨by simp [tailEqualPower, hnot], parallelRate_tailEqualPower_lt hk⟩
  · exact (parallelLqPObj_le_closedForm hm1 hmK hz_anti hz hq).trans_eq
      (parallelLqPObj_tailEqualPower hz hP hm1 hmK).symm

/-- Under descending noise powers $z_1 \ge z_2 \ge \cdots \ge z_K > 0$ ($P_{\max} \ge 0$,
$1 \le m \le K$), the LqP rate maximization problem and the reduced tail max-min-rate problem
have identical optimal objective values. -/
theorem parallelLqPOptVal_eq_parallelTailMinRateOptVal {K m : ℕ} {z : Fin K → ℝ} {Pmax : ℝ}
    (hz_anti : Antitone z) (hz : ∀ k, 0 < z k) (hP : 0 ≤ Pmax) (hm1 : 1 ≤ m)
    (hmK : m ≤ K) :
    parallelLqPOptVal m z Pmax = parallelTailMinRateOptVal m z Pmax := by
  have hp_mem := tailEqualPower_mem hz hP hm1 hmK
  have hmax_lqp : IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax)
      (tailEqualPower m z Pmax) := isMaxOn_iff.mpr fun q hq ↦
    (parallelLqPObj_le_closedForm hm1 hmK hz_anti hz hq).trans_eq
      (parallelLqPObj_tailEqualPower hz hP hm1 hmK).symm
  have hmax_tail : IsMaxOn (parallelTailMinRateObj m z) (parallelFeasibleSet K Pmax)
      (tailEqualPower m z Pmax) := isMaxOn_iff.mpr fun q hq ↦
    (parallelTailMinRateObj_le_closedForm hz hm1 hmK hq).trans_eq
      (parallelTailMinRateObj_tailEqualPower hz hm1 hmK).symm
  rw [parallelLqPOptVal_def, parallelTailMinRateOptVal_def,
    csSup_image_eq_of_isMaxOn hp_mem hmax_lqp, csSup_image_eq_of_isMaxOn hp_mem hmax_tail,
    parallelLqPObj_tailEqualPower hz hP hm1 hmK, parallelTailMinRateObj_tailEqualPower hz hm1 hmK]

/-- Under strict descending noise powers $z_1 > z_2 > \cdots > z_K > 0$ ($1 \le m \le K$), a
feasible power allocation $p \in \mathcal{P}$ maximizes the LqP rate objective if and only if it
maximizes the reduced tail minimum-rate objective. -/
theorem isMaxOn_parallelLqPObj_iff_parallelTailMinRateObj_of_strictAnti {K m : ℕ}
    {z : Fin K → ℝ} {Pmax : ℝ} {p : Fin K → ℝ} (hz_strict : StrictAnti z)
    (hz : ∀ k, 0 < z k) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hp_mem : p ∈ parallelFeasibleSet K Pmax) :
    IsMaxOn (parallelLqPObj m z) (parallelFeasibleSet K Pmax) p ↔
      IsMaxOn (parallelTailMinRateObj m z) (parallelFeasibleSet K Pmax) p := by
  refine ⟨fun hp_max ↦ ?_, fun hp_max ↦
    (isMaxOn_parallelLqPObj_of_isMaxOn_parallelTailMinRateObj hz_strict.antitone hz hm1 hmK
      hp_mem hp_max).2⟩
  obtain ⟨hp_nn, hp_sum⟩ := mem_parallelFeasibleSet_iff.mp hp_mem
  have hP : 0 ≤ Pmax := (Finset.sum_nonneg fun k _ ↦ hp_nn k).trans hp_sum
  have hge : Real.log (1 + Pmax / ∑ j ∈ tailFinset K m, z j) ≤ parallelLqPObj m z p := by
    rw [← parallelLqPObj_tailEqualPower hz hP hm1 hmK]
    exact isMaxOn_iff.mp hp_max _ (tailEqualPower_mem hz hP hm1 hmK)
  have hp_eq := eq_tailEqualPower_of_parallelLqPObj_ge_of_strictAnti hz_strict hz hm1 hmK hp_mem hge
  subst hp_eq
  exact isMaxOn_iff.mpr fun q hq ↦ (parallelTailMinRateObj_le_closedForm hz hm1 hmK hq).trans_eq
    (parallelTailMinRateObj_tailEqualPower hz hm1 hmK).symm

end Papers.arxiv_2403_16344
