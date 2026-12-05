module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, and Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2024-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_19773.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy Oriented Neighborhood Bounds and Bipartite $A$–$B$ Trimming

This module formalizes the two auxiliary lemmas from Appendix A of Chen, He, Lo, Luo, Ma, and
Zhao for finding complete tripartite octahedra $K_3(2)$
(`SimpleGraph.completeEquipartiteGraph 3 2`) in balanced tripartite graphs $G = G_3(n)$
(`SimpleGraph.IsBalancedTripartiteWith`), in Lean with standard axioms:

1. **Bipartite $A$–$B$ trimming proposition**:
   `exists_subset_degreeIn_ge_of_forall_degreeIn_ge` shows that for $0 \le \lambda \le 1 / 10$, if
   every $a \in A$ satisfies $d_G(a, B) \ge (1 - \lambda) |B|$, then restricting $B$ to the subset
   $B' = \{b \in B : d_G(b, A) \ge \frac{4}{5} |A|\}$ yields $|B'| \ge (1 - 5 \lambda) |B|$ and
   preserves $d_G(a, B') \ge (1 - 2 \lambda) |B'|$ for all $a \in A$.
2. **Upper bound on vertices with large triangle-heavy oriented neighborhoods**:
   `completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors` proves that for $n \ge 1$
   and $k > 1$, any subset $W \subseteq P_i$ of size $|W| \ge k^2 n^{1/2}$ such that every
   $w \in W$ has $|\widetilde{D}^+_{G, 2/k}(w)| \ge k^2 n^{1/2}$ forces $K_3(2) \sqsubseteq G$,
   via reduction to size $m = \lceil k^2 n^{1/2} \rceil$, double counting, Cauchy–Schwarz on
   $P_{i+1} \times P_{i-1}$, and the rectangle-free Zarankiewicz bound
   (`Finset.IsRectFree.card_le_mul_sqrt_add`). Orientation reversal (`reverseTripartition`) yields
   the symmetric $\widetilde{D}^-_{G, 2/k}$ theorem, combined disjunction, and $K_3(2)$-free
   contrapositive cardinality bounds.
3. **Intended-domain non-vacuity benchmarks**:
   explicit verification of `exists_subset_degreeIn_ge_of_forall_degreeIn_ge` on a non-complete
   $10 \times 10$ bipartite graph missing a perfect matching, and of the heavy-neighborhood bounds
   on `completeEquipartiteGraph 3 16` at $k = 2$.

## Main declarations

- `exists_subset_degreeIn_ge_of_forall_degreeIn_ge`
- `completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors`
- `completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors`
- `completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors`
- `card_heavyOutNeighbors_subset_lt_of_free`
- `card_heavyInNeighbors_subset_lt_of_free`
- `heavyNeighborhoods_nonvacuity_benchmarks`

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Appendix A, `\label{Proposition: A-B set}` (lines 761–779):
  `exists_subset_degreeIn_ge_of_forall_degreeIn_ge`.
- Appendix A, `\label{proposition: upper bound for N^+G,alpha}` (lines 512–538):
  `completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors`,
  `completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors`,
  `completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors`,
  `card_heavyOutNeighbors_subset_lt_of_free`,
  `card_heavyInNeighbors_subset_lt_of_free`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Bipartite $A$–$B$ Degree Trimming Proposition -/

section BipartiteTrimming

/-- Bipartite trimming proposition: given `0 ≤ lam ≤ 1 / 10` and `A, B : Finset V` such that every
`a ∈ A` satisfies `(1 - lam) * #B ≤ degreeIn G a B`, there exists `B' ⊆ B` of size at least
`(1 - 5 * lam) * #B` such that `degreeIn G a B' ≥ (1 - 2 * lam) * #B'` for all `a ∈ A` and
`degreeIn G b A ≥ (4 / 5) * #A` for all `b ∈ B'`. -/
theorem exists_subset_degreeIn_ge_of_forall_degreeIn_ge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 10)
    (hdeg : ∀ a ∈ A, (1 - lam) * (#B : ℝ) ≤ (degreeIn G a B : ℝ)) :
    ∃ B' ⊆ B,
      (1 - 5 * lam) * (#B : ℝ) ≤ (#B' : ℝ) ∧
      (∀ a ∈ A, (1 - 2 * lam) * (#B' : ℝ) ≤ (degreeIn G a B' : ℝ)) ∧
      (∀ b ∈ B', (4 : ℝ) / 5 * (#A : ℝ) ≤ (degreeIn G b A : ℝ)) := by
  let B' : Finset V := B.filter fun b ↦ (4 : ℝ) / 5 * (#A : ℝ) ≤ (degreeIn G b A : ℝ)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hB'_deg : ∀ b ∈ B', (4 : ℝ) / 5 * (#A : ℝ) ≤ (degreeIn G b A : ℝ) :=
    fun b hb ↦ (Finset.mem_filter.mp hb).2
  have hB'_card : (1 - 5 * lam) * (#B : ℝ) ≤ (#B' : ℝ) := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hB'_eq : B' = B := Finset.filter_eq_self.mpr fun b _ ↦ by
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Nat.cast_nonneg]
      rw [hB'_eq]
      have hB_nonneg : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hdouble : (∑ b ∈ B, (degreeIn G b A : ℝ)) = ∑ a ∈ A, (degreeIn G a B : ℝ) := by
        exact_mod_cast (sum_degreeIn_eq_sum_degreeIn_symm G A B).symm
      have hrhs : (#A : ℝ) * ((1 - lam) * (#B : ℝ)) ≤ ∑ a ∈ A, (degreeIn G a B : ℝ) := by
        have hsum_ge :
            ∑ _a ∈ A, (1 - lam) * (#B : ℝ) ≤ ∑ a ∈ A, (degreeIn G a B : ℝ) :=
          Finset.sum_le_sum fun a ha ↦ hdeg a ha
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_ge
      have hsplit : ∑ b ∈ B, (degreeIn G b A : ℝ) =
          (∑ b ∈ B', (degreeIn G b A : ℝ)) + ∑ b ∈ B \ B', (degreeIn G b A : ℝ) := by
        rw [← Finset.sum_sdiff hB'_sub, add_comm]
      have hsum_B' : ∑ b ∈ B', (degreeIn G b A : ℝ) ≤ (#B' : ℝ) * (#A : ℝ) := by
        have hle : ∑ b ∈ B', (degreeIn G b A : ℝ) ≤ ∑ _b ∈ B', (#A : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ by exact_mod_cast degreeIn_le_card G b A
        simpa [Finset.sum_const, nsmul_eq_mul] using hle
      have hsum_sdiff :
          ∑ b ∈ B \ B', (degreeIn G b A : ℝ) ≤ (#(B \ B') : ℝ) * ((4 : ℝ) / 5 * (#A : ℝ)) := by
        have hle : ∑ b ∈ B \ B', (degreeIn G b A : ℝ) ≤
            ∑ _b ∈ B \ B', (4 : ℝ) / 5 * (#A : ℝ) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hb
          exact (hb.2 hb.1).le
        simpa [Finset.sum_const, nsmul_eq_mul] using hle
      have hsdiff_card : (#(B \ B') : ℝ) = (#B : ℝ) - (#B' : ℝ) := by
        rw [Finset.card_sdiff_of_subset hB'_sub,
          Nat.cast_sub (Finset.card_le_card hB'_sub)]
      have hmain : (#A : ℝ) * ((1 - lam) * (#B : ℝ)) ≤
          (#B' : ℝ) * (#A : ℝ) + ((#B : ℝ) - (#B' : ℝ)) * ((4 : ℝ) / 5 * (#A : ℝ)) := by
        rw [hsdiff_card] at hsum_sdiff
        linarith
      have hmul_A : (#A : ℝ) * ((1 - 5 * lam) * (#B : ℝ)) ≤ (#A : ℝ) * (#B' : ℝ) := by
        linarith
      exact le_of_mul_le_mul_left hmul_A hA_pos
  have ha_deg : ∀ a ∈ A, (1 - 2 * lam) * (#B' : ℝ) ≤ (degreeIn G a B' : ℝ) := by
    intro a ha
    have haB : (#B : ℝ) - lam * (#B : ℝ) ≤ (degreeIn G a B : ℝ) := by
      have := hdeg a ha
      linarith
    have haB' : (#B' : ℝ) - lam * (#B : ℝ) ≤ (degreeIn G a B' : ℝ) :=
      sub_le_degreeIn_of_subset G a hB'_sub haB
    have hB_nonneg : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
    have hB_le : (#B : ℝ) ≤ 2 * (#B' : ℝ) := by nlinarith
    have hlam_le : lam * (#B : ℝ) ≤ 2 * lam * (#B' : ℝ) := by nlinarith
    linarith
  exact ⟨B', hB'_sub, hB'_card, ha_deg, hB'_deg⟩

end BipartiteTrimming

/-! ### 2. Upper Bound on Large Triangle-Heavy Oriented Neighborhoods -/

section HeavyNeighborhoodBounds

private theorem zmod_three_add_one_add_one (i : ZMod 3) : i + 1 + 1 = i - 1 := by
  decide +revert

private theorem nat_sq_eq_add_two_mul_choose_two (d : ℕ) :
    d ^ 2 = d + 2 * d.choose 2 := by
  have h1 : 2 * d.choose 2 = d * (d - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
  cases d with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel] at h1
    calc
      (m + 1) ^ 2 = (m + 1) + (m + 1) * m := by ring
      _ = (m + 1) + 2 * (m + 1).choose 2 := by rw [h1]

private theorem two_mul_choose_two_le_sq (m : ℕ) : 2 * m.choose 2 ≤ m ^ 2 := by
  have h := nat_sq_eq_add_two_mul_choose_two m
  omega

private theorem zarankiewicz_threshold_lt {k : ℝ} {n m : ℕ}
    (hk : 1 < k) (hn : 1 ≤ n) (hm : k ^ 2 * Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    (m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) <
      (4 / k ^ 2) * (m : ℝ) ^ 2 - (2 / k) * (n : ℝ) := by
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  have hsq_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnr_pos.le
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt_lt_m : Real.sqrt (n : ℝ) < (m : ℝ) := by
    have hk2_gt1 : 1 < k ^ 2 := by nlinarith
    have : Real.sqrt (n : ℝ) < k ^ 2 * Real.sqrt (n : ℝ) := by nlinarith
    linarith
  have hn_lt_msqrt : (n : ℝ) < (m : ℝ) * Real.sqrt (n : ℝ) := by
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := hsq_sqrt.symm
      _ < (m : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hsqrt_lt_m hsqrt_pos
  have hk2_msqrt : k ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ)) ≤ (m : ℝ) ^ 2 := by
    have : (m : ℝ) * (k ^ 2 * Real.sqrt (n : ℝ)) ≤ (m : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm hm_nonneg
    linarith
  have hk2_n : k ^ 2 * (n : ℝ) < (m : ℝ) ^ 2 := by
    have : k ^ 2 * (n : ℝ) < k ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ)) :=
      mul_lt_mul_of_pos_left hn_lt_msqrt hk2_pos
    linarith
  have hk4_n : k ^ 4 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hsq : (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    have hid : (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 = k ^ 4 * (n : ℝ) := by
      calc
        (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 = k ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          ring
        _ = k ^ 4 * (n : ℝ) := by rw [hsq_sqrt]
    linarith
  have hk_n : k * (n : ℝ) < (m : ℝ) ^ 2 := by
    have hk_lt_k4 : k < k ^ 4 := by
      have hk2_gt1 : 1 < k ^ 2 := by nlinarith
      have hk3_gt1 : 1 < k ^ 3 := by nlinarith
      nlinarith
    have : k * (n : ℝ) < k ^ 4 * (n : ℝ) := mul_lt_mul_of_pos_right hk_lt_k4 hnr_pos
    linarith
  have hscaled :
      k ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) <
        k ^ 2 * ((4 / k ^ 2) * (m : ℝ) ^ 2 - (2 / k) * (n : ℝ)) := by
    have hrhs_eq :
        k ^ 2 * ((4 / k ^ 2) * (m : ℝ) ^ 2 - (2 / k) * (n : ℝ)) =
          4 * (m : ℝ) ^ 2 - 2 * k * (n : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hrhs_eq]
    linarith
  exact lt_of_mul_lt_mul_left hscaled hk2_pos.le

private theorem two_mul_sq_le_base_edges {k : ℝ} {n m : ℕ}
    (hk : 1 < k) (hn : 1 ≤ n) (hm : k ^ 2 * Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    2 * (n : ℝ) ^ 2 ≤ (2 / k) * (m : ℝ) ^ 2 * (n : ℝ) := by
  have hk_pos : 0 < k := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnr_pos.le
  have hk4_n : k ^ 4 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hsq : (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    have hid : (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 = k ^ 4 * (n : ℝ) := by
      calc
        (k ^ 2 * Real.sqrt (n : ℝ)) ^ 2 = k ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          ring
        _ = k ^ 4 * (n : ℝ) := by rw [hsq_sqrt]
    linarith
  have hk_lt_k4 : k ≤ k ^ 4 := by
    have hk2_gt1 : 1 < k ^ 2 := by nlinarith
    have hk3_gt1 : 1 < k ^ 3 := by nlinarith
    nlinarith
  have hmul : k * (2 * (n : ℝ) ^ 2) ≤ k * ((2 / k) * (m : ℝ) ^ 2 * (n : ℝ)) := by
    have hrhs : k * ((2 / k) * (m : ℝ) ^ 2 * (n : ℝ)) = 2 * (m : ℝ) ^ 2 * (n : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hrhs]
    calc
      k * (2 * (n : ℝ) ^ 2) ≤ k ^ 4 * (2 * (n : ℝ) ^ 2) := by
        exact mul_le_mul_of_nonneg_right hk_lt_k4 (by positivity)
      _ = 2 * (k ^ 4 * (n : ℝ)) * (n : ℝ) := by ring
      _ ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) := by gcongr
  exact le_of_mul_le_mul_left hmul hk_pos

/-- Upper bound on vertices in `P i` having large triangle-heavy out-neighborhoods
$\widetilde{D}^+_{G, 2/k}(w)$: if `1 ≤ n`, `IsBalancedTripartiteWith G P n`, `1 < k`, and
`W ⊆ P i` has `#W ≥ k^2 * √n` with `#(heavyOutNeighbors G P n (2 / k) w) ≥ k^2 * √n` for every
`w ∈ W`, then `completeEquipartiteGraph 3 2 ⊑ G`. -/
theorem completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {k : ℝ}
    (hn : 1 ≤ n) (hP : IsBalancedTripartiteWith G P n) (hk : 1 < k)
    {i : ZMod 3} {W : Finset V} (hW_sub : W ⊆ P i)
    (hW_card : k ^ 2 * Real.sqrt (n : ℝ) ≤ (#W : ℝ))
    (hD : ∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyOutNeighbors G P n (2 / k) w) : ℝ)) :
    completeEquipartiteGraph 3 2 ⊑ G := by
  have htri : IsTripartiteWith G P := (isBalancedTripartiteWith_iff.mp hP).1
  have hPcard : ∀ j : ZMod 3, #(P j) = n := (isBalancedTripartiteWith_iff.mp hP).2
  have hk_pos : 0 < k := by linarith
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hnr_ge1
  let m : ℕ := ⌈k ^ 2 * Real.sqrt (n : ℝ)⌉₊
  have hm_ge2 : 2 ≤ m := by
    refine Nat.add_one_le_ceil_iff.mpr ?_
    have hk2_gt1 : 1 < k ^ 2 := by nlinarith
    have : (1 : ℝ) < k ^ 2 * Real.sqrt (n : ℝ) := by nlinarith
    simpa using this
  have hm_ge_real : k ^ 2 * Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_W : m ≤ #W := Nat.ceil_le.mpr hW_card
  obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := Finset.exists_subset_card_eq hm_le_W
  have hW₀_P : W₀ ⊆ P i := hW₀_sub.trans hW_sub
  have hex_sub : ∀ w : V, w ∈ W₀ →
      ∃ S : Finset V, S ⊆ heavyOutNeighbors G P n (2 / k) w ∧ #S = m := fun w hw ↦
    Finset.exists_subset_card_eq (Nat.ceil_le.mpr (hD w (hW₀_sub hw)))
  let W_of : V → Finset V := fun w ↦
    if hw : w ∈ W₀ then Classical.choose (hex_sub w hw) else ∅
  have hW_of_sub : ∀ {w : V}, w ∈ W₀ → W_of w ⊆ heavyOutNeighbors G P n (2 / k) w := by
    intro w hw
    dsimp [W_of]
    split_ifs
    exact (Classical.choose_spec (hex_sub w hw)).1
  have hW_of_card : ∀ {w : V}, w ∈ W₀ → #(W_of w) = m := by
    intro w hw
    dsimp [W_of]
    split_ifs
    exact (Classical.choose_spec (hex_sub w hw)).2
  have hW_of_adj : ∀ {w v₁ : V}, w ∈ W₀ → v₁ ∈ W_of w → G.Adj w v₁ := by
    intro w v₁ hw hv₁
    have hm := mem_heavyOutNeighbors_iff.mp (hW_of_sub hw hv₁)
    exact ((mem_outNeighbors_of_mem htri (hW₀_P hw)).mp hm.1).1
  have hW_of_Pi1 : ∀ {w v₁ : V}, w ∈ W₀ → v₁ ∈ W_of w → v₁ ∈ P (i + 1) := by
    intro w v₁ hw hv₁
    have hm := mem_heavyOutNeighbors_iff.mp (hW_of_sub hw hv₁)
    exact ((mem_outNeighbors_of_mem htri (hW₀_P hw)).mp hm.1).2
  let U : Finset (V × V) := P (i + 1) ×ˢ P (i - 1)
  let E : Finset (V × (V × V)) :=
    (W₀ ×ˢ U).filter fun e ↦ e.2.1 ∈ W_of e.1 ∧ G.Adj e.1 e.2.2 ∧ G.Adj e.2.1 e.2.2
  have hE_sub : E ⊆ W₀ ×ˢ U := Finset.filter_subset _ _
  have hU_card : #U = n ^ 2 := by
    rw [Finset.card_product, hPcard (i + 1), hPcard (i - 1), sq]
  have hE_eq_sum_left : #E = ∑ w ∈ W₀, #(U.filter fun u ↦ (w, u) ∈ E) := by
    have hE_eq : E = (W₀ ×ˢ U).filter fun e ↦ e ∈ E := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hE_sub h, h⟩, And.right⟩
    calc
      #E = #((W₀ ×ˢ U).filter fun e ↦ e ∈ E) := congrArg Finset.card hE_eq
      _ = ∑ w ∈ W₀, ∑ u ∈ U, if (w, u) ∈ E then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_product]
      _ = ∑ w ∈ W₀, #(U.filter fun u ↦ (w, u) ∈ E) := by
        simp_rw [Finset.card_filter]
  have hE_eq_sum_right : #E = ∑ u ∈ U, #(W₀.filter fun w ↦ (w, u) ∈ E) := by
    have hE_eq : E = (W₀ ×ˢ U).filter fun e ↦ e ∈ E := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hE_sub h, h⟩, And.right⟩
    calc
      #E = #((W₀ ×ˢ U).filter fun e ↦ e ∈ E) := congrArg Finset.card hE_eq
      _ = ∑ u ∈ U, ∑ w ∈ W₀, if (w, u) ∈ E then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_product_right]
      _ = ∑ u ∈ U, #(W₀.filter fun w ↦ (w, u) ∈ E) := by
        simp_rw [Finset.card_filter]
  have hw_deg_eq : ∀ w ∈ W₀,
      #(U.filter fun u ↦ (w, u) ∈ E) = ∑ v₁ ∈ W_of w, edgeTriangleCount G w v₁ := by
    intro w hw
    have hw_Pi : w ∈ P i := hW₀_P hw
    have hfilt_W : (P (i + 1)).filter (fun v₁ ↦ v₁ ∈ W_of w) = W_of w := by
      ext v₁
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv₁ ↦ ⟨hW_of_Pi1 hw hv₁, hv₁⟩⟩
    have htri_fiber : ∀ v₁ ∈ W_of w,
        #((P (i - 1)).filter fun v₂ ↦ G.Adj w v₂ ∧ G.Adj v₁ v₂) = edgeTriangleCount G w v₁ := by
      intro v₁ hv₁
      have hadj : G.Adj w v₁ := hW_of_adj hw hv₁
      have hv₁_Pi1 : v₁ ∈ P (i + 1) := hW_of_Pi1 hw hv₁
      rw [htri.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hw_Pi hv₁_Pi1 hadj]
      congr 1
      ext v₂
      simp only [Finset.mem_filter, Finset.mem_inter, mem_inNeighbors_of_mem htri hw_Pi,
        mem_outNeighbors_of_mem htri hv₁_Pi1, zmod_three_add_one_add_one]
      tauto
    calc
      #(U.filter fun u ↦ (w, u) ∈ E)
        = ∑ u ∈ P (i + 1) ×ˢ P (i - 1), if (w, u) ∈ E then 1 else 0 := Finset.card_filter _ _
      _ = ∑ v₁ ∈ P (i + 1), ∑ v₂ ∈ P (i - 1),
            if v₁ ∈ W_of w ∧ G.Adj w v₂ ∧ G.Adj v₁ v₂ then 1 else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun v₁ hv₁ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
          have hmem : (w, (v₁, v₂)) ∈ E ↔ v₁ ∈ W_of w ∧ G.Adj w v₂ ∧ G.Adj v₁ v₂ := by
            simp [E, U, hw, hv₁, hv₂]
          simp [hmem]
      _ = ∑ v₁ ∈ P (i + 1),
            if v₁ ∈ W_of w then #((P (i - 1)).filter fun v₂ ↦ G.Adj w v₂ ∧ G.Adj v₁ v₂)
            else 0 := by
          refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
          split_ifs with hv₁
          · rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun v₂ _ ↦ by simp [hv₁]
          · simp [hv₁]
      _ = ∑ v₁ ∈ W_of w, #((P (i - 1)).filter fun v₂ ↦ G.Adj w v₂ ∧ G.Adj v₁ v₂) := by
          rw [← Finset.sum_filter, hfilt_W]
      _ = ∑ v₁ ∈ W_of w, edgeTriangleCount G w v₁ := Finset.sum_congr rfl htri_fiber
  have hE_lower : (2 / k) * (m : ℝ) ^ 2 * (n : ℝ) ≤ (#E : ℝ) := by
    have hw_lower : ∀ w ∈ W₀,
        (m : ℝ) * ((2 / k) * (n : ℝ)) ≤ (#(U.filter fun u ↦ (w, u) ∈ E) : ℝ) := by
      intro w hw
      have hsum :
          ∑ _v₁ ∈ W_of w, (2 / k) * (n : ℝ) ≤ ∑ v₁ ∈ W_of w, (edgeTriangleCount G w v₁ : ℝ) :=
        Finset.sum_le_sum fun v₁ hv₁ ↦ (mem_heavyOutNeighbors_iff.mp (hW_of_sub hw hv₁)).2
      have hcard_eq : ∑ _v₁ ∈ W_of w, (2 / k) * (n : ℝ) = (m : ℝ) * ((2 / k) * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hW_of_card hw]
      have hw_cast : (#(U.filter fun u ↦ (w, u) ∈ E) : ℝ) =
          ∑ v₁ ∈ W_of w, (edgeTriangleCount G w v₁ : ℝ) := by
        exact_mod_cast hw_deg_eq w hw
      linarith
    have hsum_W₀ :
        ∑ _w ∈ W₀, (m : ℝ) * ((2 / k) * (n : ℝ)) ≤
          ∑ w ∈ W₀, (#(U.filter fun u ↦ (w, u) ∈ E) : ℝ) :=
      Finset.sum_le_sum hw_lower
    have hleft_const :
        ∑ _w ∈ W₀, (m : ℝ) * ((2 / k) * (n : ℝ)) = (2 / k) * (m : ℝ) ^ 2 * (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hW₀_card]
      ring
    have hE_cast : (#E : ℝ) = ∑ w ∈ W₀, (#(U.filter fun u ↦ (w, u) ∈ E) : ℝ) := by
      exact_mod_cast hE_eq_sum_left
    linarith
  let common : Finset V → Finset (V × V) := fun p ↦ U.filter fun u ↦ ∀ w ∈ p, (w, u) ∈ E
  let degU : V × V → ℕ := fun u ↦ #(W₀.filter fun w ↦ (w, u) ∈ E)
  have hdouble : ∑ p ∈ W₀.powersetCard 2, #(common p) = ∑ u ∈ U, (degU u).choose 2 := by
    have hcomm :
        ∑ p ∈ W₀.powersetCard 2, #(common p) =
          ∑ u ∈ U, #((W₀.powersetCard 2).filter fun p ↦ ∀ w ∈ p, (w, u) ∈ E) := by
      simp_rw [common, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt :
        ((W₀.powersetCard 2).filter fun p ↦ ∀ w ∈ p, (w, u) ∈ E) =
          (W₀.filter fun w ↦ (w, u) ∈ E).powersetCard 2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      exact ⟨fun ⟨⟨hp_sub, hp_card⟩, hadj⟩ ↦ ⟨fun w hw ↦ ⟨hp_sub hw, hadj w hw⟩, hp_card⟩,
        fun ⟨hsub, hp_card⟩ ↦ ⟨⟨fun w hw ↦ (hsub hw).1, hp_card⟩, fun w hw ↦ (hsub hw).2⟩⟩
    rw [hfilt, Finset.card_powersetCard]
  have hsum_deg : ∑ u ∈ U, (degU u : ℝ) = (#E : ℝ) := by
    exact_mod_cast hE_eq_sum_right.symm
  have htwo_sum :
      2 * ∑ p ∈ W₀.powersetCard 2, (#(common p) : ℝ) =
        (∑ u ∈ U, (degU u : ℝ) ^ 2) - (#E : ℝ) := by
    have hnat : 2 * ∑ p ∈ W₀.powersetCard 2, #(common p) + #E = ∑ u ∈ U, (degU u) ^ 2 := by
      rw [hdouble, Finset.mul_sum, hE_eq_sum_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact (add_comm _ _).trans (nat_sq_eq_add_two_mul_choose_two (degU u)).symm
    have hcast : ((2 * ∑ p ∈ W₀.powersetCard 2, #(common p) + #E : ℕ) : ℝ) =
        ((∑ u ∈ U, (degU u) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hcs : (#E : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ u ∈ U, (degU u : ℝ) ^ 2 := by
    have hcs0 := sq_sum_le_card_mul_sum_sq (s := U) (f := fun u ↦ (degU u : ℝ))
    rw [hsum_deg, hU_card] at hcs0
    push_cast at hcs0
    exact hcs0
  have hpair_exists : ∃ p ∈ W₀.powersetCard 2,
      (m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) < (#(common p) : ℝ) := by
    by_contra hno
    rw [not_exists] at hno
    have hno' : ∀ p ∈ W₀.powersetCard 2,
        (#(common p) : ℝ) ≤ (m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) := by
      intro p hp
      exact le_of_not_gt fun hgt ↦ hno p ⟨hp, hgt⟩
    have hsum_upper :
        2 * (n : ℝ) ^ 2 * ∑ p ∈ W₀.powersetCard 2, (#(common p) : ℝ) ≤
          (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by
      have h1 :
          ∑ p ∈ W₀.powersetCard 2, (#(common p) : ℝ) ≤
            (#(W₀.powersetCard 2) : ℝ) * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by
        have hle := Finset.sum_le_sum hno'
        rwa [Finset.sum_const, nsmul_eq_mul] at hle
      have hcard_choose : (2 * #(W₀.powersetCard 2) : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [Finset.card_powersetCard, hW₀_card]
        exact_mod_cast two_mul_choose_two_le_sq m
      have hrhs_nonneg : 0 ≤ (n : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by
        positivity
      calc
        2 * (n : ℝ) ^ 2 * ∑ p ∈ W₀.powersetCard 2, (#(common p) : ℝ)
          ≤ 2 * (n : ℝ) ^ 2 *
              ((#(W₀.powersetCard 2) : ℝ) * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ))) := by
            gcongr
        _ = (2 * #(W₀.powersetCard 2) : ℝ) *
              ((n : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ))) := by
            ring
        _ ≤ (m : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_choose hrhs_nonneg
        _ = (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by ring
    let e₀ : ℝ := (2 / k) * (m : ℝ) ^ 2 * (n : ℝ)
    have he₀_ge : 2 * (n : ℝ) ^ 2 ≤ e₀ := two_mul_sq_le_base_edges hk hn hm_ge_real
    have hE_quad_lower :
        e₀ ^ 2 - (n : ℝ) ^ 2 * e₀ ≤ (#E : ℝ) ^ 2 - (n : ℝ) ^ 2 * (#E : ℝ) := by
      have hdiff_nonneg : 0 ≤ ((#E : ℝ) - e₀) * ((#E : ℝ) + e₀ - (n : ℝ) ^ 2) := by
        refine mul_nonneg (by linarith) ?_
        have hE_ge_e₀ : e₀ ≤ (#E : ℝ) := hE_lower
        nlinarith
      linarith
    have he₀_quad :
        e₀ ^ 2 - (n : ℝ) ^ 2 * e₀ =
          (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((4 / k ^ 2) * (m : ℝ) ^ 2 - (2 / k) * (n : ℝ)) := by
      dsimp [e₀]
      ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hstrict :
        (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) <
          e₀ ^ 2 - (n : ℝ) ^ 2 * e₀ := by
      rw [he₀_quad]
      exact mul_lt_mul_of_pos_left (zarankiewicz_threshold_lt hk hn hm_ge_real) (by positivity)
    have hsum_lower :
        (#E : ℝ) ^ 2 - (n : ℝ) ^ 2 * (#E : ℝ) ≤
          2 * (n : ℝ) ^ 2 * ∑ p ∈ W₀.powersetCard 2, (#(common p) : ℝ) := by
      nlinarith
    linarith
  obtain ⟨p, hp_mem, hp_gt⟩ := hpair_exists
  obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp_mem
  obtain ⟨w₁, w₂, hw_ne, rfl⟩ := Finset.card_eq_two.mp hp_card
  have hw₁ : w₁ ∈ W₀ := hp_sub (by simp)
  have hw₂ : w₂ ∈ W₀ := hp_sub (by simp)
  let S : Finset (V × V) := common {w₁, w₂}
  have hS_sub : S ⊆ W_of w₁ ×ˢ P (i - 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_product]
    have huE : (w₁, u) ∈ E := hu.2 w₁ (by simp)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at huE
    exact ⟨huE.2.1, huE.1.2.2⟩
  have hnot_rect : ¬ S.IsRectFree := by
    intro hrect
    have hbound := hrect.card_le_mul_sqrt_add hS_sub
    rw [hW_of_card hw₁, hPcard (i - 1)] at hbound
    exact not_lt_of_ge hbound hp_gt
  rw [Finset.isRectFree_iff] at hnot_rect
  push Not at hnot_rect
  obtain ⟨b₁, b₂, c₁, c₂, hb_ne, hc_ne, h11, h12, h21, h22⟩ := hnot_rect
  let A : Finset V := {w₁, w₂}
  let B : Finset V := {b₁, b₂}
  let C : Finset V := {c₁, c₂}
  have hA : #A = 2 := Finset.card_pair hw_ne
  have hB : #B = 2 := Finset.card_pair hb_ne
  have hC : #C = 2 := Finset.card_pair hc_ne
  have hS_mem : ∀ {w b c : V}, w ∈ A → (b, c) ∈ S →
      w ∈ W₀ ∧ b ∈ W_of w ∧ G.Adj w c ∧ G.Adj b c := by
    intro w b c hw hbc
    have hw_W₀ : w ∈ W₀ := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hbcE : (w, (b, c)) ∈ E := (Finset.mem_filter.mp hbc).2 w hw
    rw [Finset.mem_filter] at hbcE
    exact ⟨hw_W₀, hbcE.2.1, hbcE.2.2.1, hbcE.2.2.2⟩
  have hAB : G.IsCompleteBetween (A : Set V) (B : Set V) := by
    intro w hw b hb
    rw [Finset.mem_coe] at hw hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · obtain ⟨hw₀, hbw, -⟩ := hS_mem hw h11
      exact hW_of_adj hw₀ hbw
    · obtain ⟨hw₀, hbw, -⟩ := hS_mem hw h21
      exact hW_of_adj hw₀ hbw
  have hBC : G.IsCompleteBetween (B : Set V) (C : Set V) := by
    intro b hb c hc
    rw [Finset.mem_coe] at hb hc
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    have hw₁A : w₁ ∈ A := by simp [A]
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (hS_mem hw₁A h11).2.2.2
    · exact (hS_mem hw₁A h12).2.2.2
    · exact (hS_mem hw₁A h21).2.2.2
    · exact (hS_mem hw₁A h22).2.2.2
  have hAC : G.IsCompleteBetween (A : Set V) (C : Set V) := by
    intro w hw c hc
    rw [Finset.mem_coe] at hw hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (hS_mem hw h11).2.2.1
    · exact (hS_mem hw h12).2.2.1
  exact completeEquipartiteGraph_three_isContained_of_parts hA hB hC hAB hBC hAC

/-- Upper bound on vertices in `P i` having large triangle-heavy in-neighborhoods
$\widetilde{D}^-_{G, 2/k}(w)$, deduced from
`completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors` by reversing the cyclic
tripartition (`reverseTripartition`). -/
theorem completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {k : ℝ}
    (hn : 1 ≤ n) (hP : IsBalancedTripartiteWith G P n) (hk : 1 < k)
    {i : ZMod 3} {W : Finset V} (hW_sub : W ⊆ P i)
    (hW_card : k ^ 2 * Real.sqrt (n : ℝ) ≤ (#W : ℝ))
    (hD : ∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyInNeighbors G P n (2 / k) w) : ℝ)) :
    completeEquipartiteGraph 3 2 ⊑ G := by
  have hW_rev : W ⊆ reverseTripartition P (2 - i) := by
    simpa [reverseTripartition_apply, show (2 : ZMod 3) - (2 - i) = i by ring] using hW_sub
  have hD_rev : ∀ w ∈ W,
      k ^ 2 * Real.sqrt (n : ℝ) ≤
        (#(heavyOutNeighbors G (reverseTripartition P) n (2 / k) w) : ℝ) := by
    simpa [heavyOutNeighbors_reverseTripartition] using hD
  exact completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors
    hn hP.reverse hk hW_rev hW_card hD_rev

/-- Combined heavy oriented neighborhood lemma: if `1 ≤ n`, `IsBalancedTripartiteWith G P n`,
`1 < k`, and `W ⊆ P i` has size at least `k^2 * √n` such that either every `w ∈ W` has
`#(heavyOutNeighbors G P n (2 / k) w) ≥ k^2 * √n` or every `w ∈ W` has
`#(heavyInNeighbors G P n (2 / k) w) ≥ k^2 * √n`, then `completeEquipartiteGraph 3 2 ⊑ G`. -/
theorem completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {k : ℝ}
    (hn : 1 ≤ n) (hP : IsBalancedTripartiteWith G P n) (hk : 1 < k)
    {i : ZMod 3} {W : Finset V} (hW_sub : W ⊆ P i)
    (hW_card : k ^ 2 * Real.sqrt (n : ℝ) ≤ (#W : ℝ))
    (hD :
      (∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyOutNeighbors G P n (2 / k) w) : ℝ)) ∨
      (∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyInNeighbors G P n (2 / k) w) : ℝ))) :
    completeEquipartiteGraph 3 2 ⊑ G :=
  hD.elim
    (completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors hn hP hk hW_sub hW_card)
    (completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors hn hP hk hW_sub hW_card)

/-- Contrapositive form for $K_3(2)$-free balanced tripartite graphs: at most strictly fewer than
`k^2 * √n` vertices in `P i` can satisfy `#(heavyOutNeighbors G P n (2 / k) w) ≥ k^2 * √n`. -/
theorem card_heavyOutNeighbors_subset_lt_of_free
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {k : ℝ}
    (hfree : (completeEquipartiteGraph 3 2).Free G) (hn : 1 ≤ n)
    (hP : IsBalancedTripartiteWith G P n) (hk : 1 < k)
    {i : ZMod 3} {W : Finset V} (hW_sub : W ⊆ P i)
    (hD : ∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyOutNeighbors G P n (2 / k) w) : ℝ)) :
    (#W : ℝ) < k ^ 2 * Real.sqrt (n : ℝ) := by
  by_contra hle
  rw [not_lt] at hle
  exact hfree
    (completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors hn hP hk hW_sub hle hD)

/-- Contrapositive form for $K_3(2)$-free balanced tripartite graphs: at most strictly fewer than
`k^2 * √n` vertices in `P i` can satisfy `#(heavyInNeighbors G P n (2 / k) w) ≥ k^2 * √n`. -/
theorem card_heavyInNeighbors_subset_lt_of_free
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {k : ℝ}
    (hfree : (completeEquipartiteGraph 3 2).Free G) (hn : 1 ≤ n)
    (hP : IsBalancedTripartiteWith G P n) (hk : 1 < k)
    {i : ZMod 3} {W : Finset V} (hW_sub : W ⊆ P i)
    (hD : ∀ w ∈ W, k ^ 2 * Real.sqrt (n : ℝ) ≤ (#(heavyInNeighbors G P n (2 / k) w) : ℝ)) :
    (#W : ℝ) < k ^ 2 * Real.sqrt (n : ℝ) := by
  by_contra hle
  rw [not_lt] at hle
  exact hfree
    (completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors hn hP hk hW_sub hle hD)

end HeavyNeighborhoodBounds

/-! ### 3. Intended-Domain Non-Vacuity Benchmarks -/

section NonVacuity

/-- Non-vacuity benchmarks:
1. On the $10 \times 10$ bipartite graph missing a perfect matching with `lam = 1 / 10`, every
   vertex in `A` has relative degree `9 = (1 - lam) * #B`, and
   `exists_subset_degreeIn_ge_of_forall_degreeIn_ge` produces a genuine trimmed subset `B' ⊆ B`
   of size at least `5`.
2. On `completeEquipartiteGraph 3 16` with `k = 2` and `W = equipartiteTripartition 16 0`, all
   hypotheses of `completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors` hold jointly,
   yielding `completeEquipartiteGraph 3 2 ⊑ completeEquipartiteGraph 3 16`. -/
theorem heavyNeighborhoods_nonvacuity_benchmarks :
    (∃ (G : SimpleGraph (Fin 10 ⊕ Fin 10)) (_ : DecidableRel G.Adj)
        (A B B' : Finset (Fin 10 ⊕ Fin 10)),
      #A = 10 ∧ #B = 10 ∧ B' ⊆ B ∧ (5 : ℝ) ≤ (#B' : ℝ) ∧
      (∀ a ∈ A, (4 : ℝ) / 5 * (#B' : ℝ) ≤ (degreeIn G a B' : ℝ)) ∧
      (∀ b ∈ B', (4 : ℝ) / 5 * (#A : ℝ) ≤ (degreeIn G b A : ℝ))) ∧
    (completeEquipartiteGraph 3 2 ⊑ completeEquipartiteGraph 3 16) := by
  refine ⟨?_, ?_⟩
  · let G : SimpleGraph (Fin 10 ⊕ Fin 10) := {
      Adj x y := match x, y with
        | .inl i, .inr j => i ≠ j
        | .inr j, .inl i => i ≠ j
        | _, _ => False
      symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
      loopless := ⟨by rintro (i | j) h <;> exact h⟩
    }
    let instG : DecidableRel G.Adj := fun x y ↦ by
      cases x <;> cases y <;> dsimp [G] <;> infer_instance
    let A : Finset (Fin 10 ⊕ Fin 10) := Finset.univ.image Sum.inl
    let B : Finset (Fin 10 ⊕ Fin 10) := Finset.univ.image Sum.inr
    have hA_card : #A = 10 := by decide
    have hB_card : #B = 10 := by decide
    have hdeg_nat : ∀ a ∈ A, 9 ≤ degreeIn G a B := by decide
    have hdeg : ∀ a ∈ A, (1 - (1 / 10 : ℝ)) * (#B : ℝ) ≤ (degreeIn G a B : ℝ) := by
      intro a ha
      have h9 : (9 : ℝ) ≤ (degreeIn G a B : ℝ) := by exact_mod_cast hdeg_nat a ha
      have hB10 : (#B : ℝ) = 10 := by exact_mod_cast hB_card
      linarith
    obtain ⟨B', hB'_sub, hB'_card, ha_deg, hb_deg⟩ :=
      exists_subset_degreeIn_ge_of_forall_degreeIn_ge G A B
        (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10) hdeg
    have hB10 : (#B : ℝ) = 10 := by exact_mod_cast hB_card
    have hB'_five : (5 : ℝ) ≤ (#B' : ℝ) := by linarith
    have ha_deg' : ∀ a ∈ A, (4 : ℝ) / 5 * (#B' : ℝ) ≤ (degreeIn G a B' : ℝ) := by
      intro a ha
      have := ha_deg a ha
      linarith
    exact ⟨G, instG, A, B, B', hA_card, hB_card, hB'_sub, hB'_five, ha_deg', hb_deg⟩
  · let G := completeEquipartiteGraph 3 16
    let P := equipartiteTripartition 16
    have hP : IsBalancedTripartiteWith G P 16 :=
      isBalancedTripartiteWith_completeEquipartiteGraph_three 16
    have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hW_card : (2 : ℝ) ^ 2 * Real.sqrt (16 : ℝ) ≤ (#(P 0) : ℝ) := by
      rw [card_equipartiteTripartition, hsqrt16]
      norm_num
    have hD : ∀ w ∈ P 0, (2 : ℝ) ^ 2 * Real.sqrt (16 : ℝ) ≤
        (#(heavyOutNeighbors G P 16 (2 / 2) w) : ℝ) := by
      intro w hw
      have hout : heavyOutNeighbors G P 16 (2 / 2) w = P 1 := by
        ext v
        rw [mem_heavyOutNeighbors_iff, mem_outNeighbors_of_mem hP.1 hw]
        refine ⟨fun h ↦ h.1.2, fun hv ↦ ?_⟩
        have hadj : G.Adj w v := by
          intro heq
          have hw0 := mem_equipartiteTripartition_iff.mp hw
          have hv1 := mem_equipartiteTripartition_iff.mp hv
          have h01 : (0 : ZMod 3) = 1 :=
            hw0.symm.trans ((congrArg (fun x : Fin 3 ↦ (x.val : ZMod 3)) heq).trans hv1)
          exact absurd h01 (by decide)
        have htri : edgeTriangleCount G w v = 16 := by
          rw [hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hw hv hadj]
          have hinter : inNeighbors G P w ∩ outNeighbors G P v = P 2 := by
            ext z
            rw [Finset.mem_inter, mem_inNeighbors_of_mem hP.1 hw,
              mem_outNeighbors_of_mem hP.1 hv]
            have hz0 : (0 : ZMod 3) - 1 = 2 := by decide
            have hz1 : (1 : ZMod 3) + 1 = 2 := by decide
            rw [hz0, hz1]
            refine ⟨fun h ↦ h.1.2, fun hz ↦ ⟨⟨fun heq ↦ ?_, hz⟩, ⟨fun heq ↦ ?_, hz⟩⟩⟩
            · have h02 : (0 : ZMod 3) = 2 :=
                (mem_equipartiteTripartition_iff.mp hw).symm.trans
                  ((congrArg (fun x : Fin 3 ↦ (x.val : ZMod 3)) heq).trans
                    (mem_equipartiteTripartition_iff.mp hz))
              exact absurd h02 (by decide)
            · have h12 : (1 : ZMod 3) = 2 :=
                (mem_equipartiteTripartition_iff.mp hv).symm.trans
                  ((congrArg (fun x : Fin 3 ↦ (x.val : ZMod 3)) heq).trans
                    (mem_equipartiteTripartition_iff.mp hz))
              exact absurd h12 (by decide)
          rw [hinter, card_equipartiteTripartition]
        refine ⟨⟨hadj, hv⟩, ?_⟩
        rw [htri]
        norm_num
      rw [hout, card_equipartiteTripartition, hsqrt16]
      norm_num
    exact completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors
      (by decide : 1 ≤ 16) hP (by norm_num : (1 : ℝ) < 2) Subset.rfl hW_card (Or.inl hD)

end NonVacuity

end Papers.arxiv_2411_19773
