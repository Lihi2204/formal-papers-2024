module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

/-!
# Discrete Simplex Cardinality Asymptotics and Non-Commutative Binomial Expansion

This module establishes the combinatorial cardinality formulas, quantitative volume-approximation
asymptotics, and non-commutative operator binomial expansions for discrete simplices in Robert
Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*
(`arXiv:2409.06469v1`).

## Main declarations

- `Papers.arxiv_2409_06469.discreteSimplexInterior_subset`,
  `Papers.arxiv_2409_06469.discreteSimplexInterior_zero`,
  `Papers.arxiv_2409_06469.sum_add_lastGap_eq`,
  `Papers.arxiv_2409_06469.le_fullExponents_of_mem_discreteSimplexInterior`: subset, zero-offset,
  and full-exponent bounds for discrete simplices and their shifted interiors.
- `Papers.arxiv_2409_06469.card_discreteSimplex_eq_choose`,
  `Papers.arxiv_2409_06469.card_discreteSimplexInterior_eq_choose`,
  `Papers.arxiv_2409_06469.card_discreteSimplexInterior_eq_zero`,
  `Papers.arxiv_2409_06469.card_discreteSimplexInterior_eq_choose_of_pos`: exact stars-and-bars
  binomial cardinalities of discrete simplices and shifted interior discrete simplices.
- `Papers.arxiv_2409_06469.card_discreteSimplex_div_le_inv_factorial`,
  `Papers.arxiv_2409_06469.abs_card_discreteSimplex_div_sub_inv_factorial_le`,
  `Papers.arxiv_2409_06469.tendsto_card_discreteSimplex_div`,
  `Papers.arxiv_2409_06469.abs_card_discreteSimplex_sub_interior_div_le`,
  `Papers.arxiv_2409_06469.abs_card_discreteSimplex_sub_interior_div_all_le`: uniform upper bound,
  quantitative convergence speed, limit `1 / k!`, and interior-complement cardinality bounds.
- `Papers.arxiv_2409_06469.add_smul_pow_eq_sum_discreteSimplex`,
  `Papers.arxiv_2409_06469.add_smul_pow_eq_pow_add_sum_discreteSimplex`,
  `Papers.arxiv_2409_06469.genBinomProd_eq_pow_add_sum_simplexOpSum`,
  `Papers.arxiv_2409_06469.genBinomProd_apply_eq_pow_add_sum_simplexOpSum`: non-commutative
  binomial expansion of `(M + c • L)^n` and `(M + n⁻¹ • L)^n` over discrete simplices.

## Source correspondence

- `General_Bino_Formel_and_Application.tex` (, `\eqref{eq:Ink}`):
  `discreteSimplexInterior_subset`, `discreteSimplexInterior_zero`, `sum_add_lastGap_eq`,
  `le_fullExponents_of_mem_discreteSimplexInterior`, `card_discreteSimplex_eq_choose`,
  `card_discreteSimplexInterior_eq_choose`.
- `General_Bino_Formel_and_Application.tex` (,
  `\eqref{eq:CardLimitDelta}`, `\eqref{eq:SimplUniUpperBound}`, `\eqref{eq:SimplexBound2}`):
  `card_discreteSimplex_div_le_inv_factorial`, `abs_card_discreteSimplex_div_sub_inv_factorial_le`,
  `tendsto_card_discreteSimplex_div`, `abs_card_discreteSimplex_sub_interior_div_le`.
- `General_Bino_Formel_and_Application.tex`:
  `add_smul_pow_eq_sum_discreteSimplex`, `add_smul_pow_eq_pow_add_sum_discreteSimplex`,
  `genBinomProd_eq_pow_add_sum_simplexOpSum`, `genBinomProd_apply_eq_pow_add_sum_simplexOpSum`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2409_06469

/-! ### Section 1: Subset relations, exponent decompositions, and exact cardinalities -/

section DiscreteSimplexCombinatorics

/-- The shifted interior discrete simplex `I_{n,k}(N)` is contained in `Δ^k_disc(n)`. -/
theorem discreteSimplexInterior_subset (n k : ℕ) (N : Fin (k + 1) → ℕ) :
    discreteSimplexInterior n k N ⊆ discreteSimplex k n := by
  intro i hi
  rw [mem_discreteSimplexInterior_iff] at hi
  rw [mem_discreteSimplex_iff]
  omega

/-- Setting all lower shifts `N = 0` recovers the full discrete simplex `Δ^k_disc(n)`. -/
@[simp]
theorem discreteSimplexInterior_zero (n k : ℕ) :
    discreteSimplexInterior n k 0 = discreteSimplex k n := by
  ext i
  simp [mem_discreteSimplexInterior_iff, mem_discreteSimplex_iff]

/-- For `i ∈ Δ^k_disc(n)`, the coordinate sum plus `k` and `lastGap n k i` equals `n`. -/
theorem sum_add_lastGap_eq {k n : ℕ} {i : Fin k → ℕ} (hi : i ∈ discreteSimplex k n) :
    (∑ l, i l) + k + lastGap n k i = n := by
  rw [mem_discreteSimplex_iff] at hi
  rw [lastGap_def]
  omega

/-- Every element `i ∈ I_{n,k}(N)` satisfies `N_l ≤ fullExponents n k i l` for all `l ≤ k`. -/
theorem le_fullExponents_of_mem_discreteSimplexInterior {n k : ℕ} {N : Fin (k + 1) → ℕ}
    {i : Fin k → ℕ} (hi : i ∈ discreteSimplexInterior n k N) (l : Fin (k + 1)) :
    N l ≤ fullExponents n k i l := by
  rw [mem_discreteSimplexInterior_iff] at hi
  refine Fin.lastCases ?_ (fun j ↦ ?_) l
  · rw [fullExponents_last, lastGap_def]
    omega
  · rw [fullExponents_castSucc]
    exact hi.1 j

private theorem sum_range_choose_eq (k n : ℕ) :
    ∑ m ∈ Finset.range n, m.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private theorem discreteSimplex_zero_eq_univ (n : ℕ) :
    discreteSimplex 0 n = Finset.univ := by
  ext i
  simp only [mem_discreteSimplex_iff, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    Nat.zero_le, Finset.mem_univ]

private theorem discreteSimplex_succ_eq_biUnion (k n : ℕ) :
    discreteSimplex (k + 1) n =
      (Finset.range n).biUnion fun a ↦
        (discreteSimplex k (n - 1 - a)).image (Fin.cons (α := fun _ ↦ ℕ) a) := by
  ext i
  rw [mem_discreteSimplex_iff, Finset.mem_biUnion]
  constructor
  · intro hi
    refine ⟨i 0, Finset.mem_range.mpr ?_, ?_⟩
    · have h0 : i 0 ≤ ∑ l, i l :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      omega
    · rw [Finset.mem_image]
      refine ⟨Fin.tail i, ?_, Fin.cons_self_tail i⟩
      rw [mem_discreteSimplex_iff]
      dsimp [Fin.tail]
      rw [Fin.sum_univ_succ] at hi
      omega
  · rintro ⟨a, ha, hi⟩
    rw [Finset.mem_image] at hi
    rcases hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at ha
    rw [mem_discreteSimplex_iff] at hj
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- The cardinality of the discrete `k`-simplex `Δ^k_disc(n)` is `n.choose k`. -/
theorem card_discreteSimplex_eq_choose (k n : ℕ) :
    (discreteSimplex k n).card = n.choose k := by
  induction k generalizing n with
  | zero =>
    rw [discreteSimplex_zero_eq_univ]
    simp
  | succ k ih =>
    rw [discreteSimplex_succ_eq_biUnion, Finset.card_biUnion]
    · have hcard : ∀ a ∈ Finset.range n,
          ((discreteSimplex k (n - 1 - a)).image (Fin.cons (α := fun _ ↦ ℕ) a)).card =
            (n - 1 - a).choose k := by
        intro a _
        rw [Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ ℕ) a), ih]
      rw [Finset.sum_congr rfl hcard]
      have hrefl : ∑ a ∈ Finset.range n, (n - 1 - a).choose k =
          ∑ m ∈ Finset.range n, m.choose k := by
        rw [← Finset.sum_range_reflect (fun m ↦ m.choose k) n]
      rw [hrefl, sum_range_choose_eq]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun i hia hib ↦ ?_
      rw [Finset.mem_image] at hia hib
      rcases hia with ⟨ja, _, rfl⟩
      rcases hib with ⟨jb, _, hEq⟩
      have h0 : Fin.cons (α := fun _ ↦ ℕ) a ja 0 = Fin.cons (α := fun _ ↦ ℕ) b jb 0 :=
        (congrFun hEq 0).symm
      simp only [Fin.cons_zero] at h0
      exact hab h0

private theorem discreteSimplexInterior_eq_image (n k : ℕ) (N : Fin (k + 1) → ℕ)
    (hN : ∑ l, N l ≤ n) :
    discreteSimplexInterior n k N =
      (discreteSimplex k (n - ∑ l, N l)).image (fun j l ↦ j l + N l.castSucc) := by
  ext i
  rw [mem_discreteSimplexInterior_iff, Finset.mem_image]
  constructor
  · rintro ⟨hlow, hsum⟩
    refine ⟨fun l ↦ i l - N l.castSucc, ?_, ?_⟩
    · rw [mem_discreteSimplex_iff]
      have hlowSum : ∑ l : Fin k, N l.castSucc ≤ ∑ l, i l :=
        Finset.sum_le_sum fun l _ ↦ hlow l
      have hsub : ∑ l : Fin k, (i l - N l.castSucc) = (∑ l, i l) - ∑ l : Fin k, N l.castSucc :=
        Finset.sum_tsub_distrib Finset.univ (fun l _ ↦ hlow l)
      have hNsplit : ∑ l, N l = (∑ l : Fin k, N l.castSucc) + N (Fin.last k) :=
        Fin.sum_univ_castSucc N
      omega
    · ext l
      exact Nat.sub_add_cancel (hlow l)
  · rintro ⟨j, hj, rfl⟩
    rw [mem_discreteSimplex_iff] at hj
    have hNsplit : ∑ l, N l = (∑ l : Fin k, N l.castSucc) + N (Fin.last k) :=
      Fin.sum_univ_castSucc N
    refine ⟨fun l ↦ Nat.le_add_left _ _, ?_⟩
    rw [Finset.sum_add_distrib]
    omega

/-- When `(∑ l, N l) + k ≤ n`, the cardinality of `I_{n,k}(N)` is `(n - ∑ l, N l).choose k`. -/
theorem card_discreteSimplexInterior_eq_choose {n k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : (∑ l, N l) + k ≤ n) :
    (discreteSimplexInterior n k N).card = (n - ∑ l, N l).choose k := by
  rw [discreteSimplexInterior_eq_image n k N (by omega), Finset.card_image_of_injective,
    card_discreteSimplex_eq_choose]
  intro j₁ j₂ h
  ext l
  have hl : j₁ l + N l.castSucc = j₂ l + N l.castSucc := congrFun h l
  omega

/-- When `¬ ((∑ l, N l) + k ≤ n)`, the interior discrete simplex `I_{n,k}(N)` is empty. -/
theorem card_discreteSimplexInterior_eq_zero {n k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : ¬ (∑ l, N l) + k ≤ n) :
    (discreteSimplexInterior n k N).card = 0 := by
  have hemp : discreteSimplexInterior n k N = ∅ := by
    ext i
    simp only [mem_discreteSimplexInterior_iff, Finset.notMem_empty, iff_false, not_and]
    intro hlow hsum
    have hlowSum : ∑ l : Fin k, N l.castSucc ≤ ∑ l, i l :=
      Finset.sum_le_sum fun l _ ↦ hlow l
    have hNsplit : ∑ l, N l = (∑ l : Fin k, N l.castSucc) + N (Fin.last k) :=
      Fin.sum_univ_castSucc N
    omega
  rw [hemp, Finset.card_empty]

/-- For `1 ≤ k`, `(discreteSimplexInterior n k N).card = (n - ∑ l, N l).choose k` unconditionally.
-/
theorem card_discreteSimplexInterior_eq_choose_of_pos {n k : ℕ} (hk : 1 ≤ k)
    (N : Fin (k + 1) → ℕ) :
    (discreteSimplexInterior n k N).card = (n - ∑ l, N l).choose k := by
  by_cases hN : (∑ l, N l) + k ≤ n
  · exact card_discreteSimplexInterior_eq_choose hN
  · have hlt : n - ∑ l, N l < k := by omega
    rw [card_discreteSimplexInterior_eq_zero hN, Nat.choose_eq_zero_of_lt hlt]

end DiscreteSimplexCombinatorics

/-! ### Section 2: Quantitative cardinality asymptotics and simplex volume bounds -/

section CardinalityAsymptotics

/-- Uniform volume upper bound `|Δ^k_disc(n)| / n^k ≤ 1 / k!` for all `k, n : ℕ`. -/
theorem card_discreteSimplex_div_le_inv_factorial (k n : ℕ) :
    ((discreteSimplex k n).card : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) := by
  rw [card_discreteSimplex_eq_choose]
  by_cases hn : (n : ℝ) ^ k = 0
  · rw [hn, div_zero]
    positivity
  · have hnk_pos : 0 < (n : ℝ) ^ k :=
      lt_of_le_of_ne (pow_nonneg (Nat.cast_nonneg n) k) (Ne.symm hn)
    have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hreal : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hdesc
    rw [div_le_div_iff₀ hnk_pos hfac_pos, one_mul, mul_comm]
    exact hreal

private theorem sub_pow_le_descFactorial {k n : ℕ} (hkn : k ≤ n) :
    ((n - k : ℕ) : ℝ) ^ k ≤ (n.descFactorial k : ℝ) := by
  have hnat : (n - k) ^ k ≤ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    have hcard : (n - k) ^ k = ∏ _j ∈ Finset.range k, (n - k) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [hcard]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    omega
  exact_mod_cast hnat

private theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (1 - x) ^ k ≤ (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc 1 - (1 - x) ^ (k + 1)
        = (1 - (1 - x) ^ k) + x * (1 - x) ^ k := by ring
      _ ≤ (k : ℝ) * x + x * 1 :=
          add_le_add ih (mul_le_mul_of_nonneg_left (pow_le_one₀ hy0 (by linarith)) hx0)
      _ = ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring

/-- Quantitative rate bound `| |Δ^k_disc(n)| / n^k - 1 / k! | ≤ 2^k / ((k - 1)! n)` for `1 ≤ k ≤ n`.
-/
theorem abs_card_discreteSimplex_div_sub_inv_factorial_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |((discreteSimplex k n).card : ℝ) / (n : ℝ) ^ k - 1 / (k.factorial : ℝ)| ≤
      (2 : ℝ) ^ k / (((k - 1).factorial : ℝ) * (n : ℝ)) := by
  have hupper : ((discreteSimplex k n).card : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) :=
    card_discreteSimplex_div_le_inv_factorial k n
  rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub, card_discreteSimplex_eq_choose]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hlower_desc : ((n - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (n.choose k : ℝ) := by
    have h1 := sub_pow_le_descFactorial hkn
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    push_cast at h1
    exact h1
  have hcast_sub : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn, sub_div, div_self (ne_of_gt hn_pos)]
  have hlower : (1 - (k : ℝ) / (n : ℝ)) ^ k / (k.factorial : ℝ) ≤
      (n.choose k : ℝ) / (n : ℝ) ^ k := by
    rw [← hcast_sub, div_pow, div_div, div_le_div_iff₀ (mul_pos hnk_pos hfac_pos) hnk_pos]
    calc ((n - k : ℕ) : ℝ) ^ k * (n : ℝ) ^ k
        ≤ ((k.factorial : ℝ) * (n.choose k : ℝ)) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hlower_desc (le_of_lt hnk_pos)
      _ = (n.choose k : ℝ) * ((n : ℝ) ^ k * (k.factorial : ℝ)) := by ring
  have hx0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hx1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
  have hbernoulli : 1 - (1 - (k : ℝ) / (n : ℝ)) ^ k ≤ (k : ℝ) * ((k : ℝ) / (n : ℝ)) :=
    one_sub_pow_le_mul hx0 hx1 k
  have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := k))
  have hfac_pred : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc 1 / (k.factorial : ℝ) - (n.choose k : ℝ) / (n : ℝ) ^ k
      ≤ 1 / (k.factorial : ℝ) - (1 - (k : ℝ) / (n : ℝ)) ^ k / (k.factorial : ℝ) :=
        sub_le_sub_left hlower _
    _ = (1 - (1 - (k : ℝ) / (n : ℝ)) ^ k) / (k.factorial : ℝ) := by ring
    _ ≤ ((k : ℝ) * ((k : ℝ) / (n : ℝ))) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hbernoulli (le_of_lt hfac_pos)
    _ ≤ ((2 : ℝ) ^ k * ((k : ℝ) / (n : ℝ))) / ((k : ℝ) * ((k - 1).factorial : ℝ)) := by
        rw [hfac_pred]
        gcongr
    _ = (2 : ℝ) ^ k / (((k - 1).factorial : ℝ) * (n : ℝ)) := by
        field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]

/-- As `n → ∞`, `|Δ^k_disc(n)| / n^k → 1 / k!` for every `k : ℕ`. -/
theorem tendsto_card_discreteSimplex_div (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((discreteSimplex k n).card : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  cases k with
  | zero =>
    have hconst : (fun n : ℕ ↦ ((discreteSimplex 0 n).card : ℝ) / (n : ℝ) ^ 0) =
        fun _ ↦ 1 / ((0 : ℕ).factorial : ℝ) := by
      ext n
      simp [card_discreteSimplex_eq_choose]
    rw [hconst]
    exact tendsto_const_nhds
  | succ k =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := (2 : ℝ) ^ (k + 1) / (k.factorial : ℝ)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
    refine ⟨max (k + 1) N₀, fun n hn ↦ ?_⟩
    have hkn : k + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hN₀n : N₀ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos k) hkn)
    rw [Real.dist_eq]
    have hbound := abs_card_discreteSimplex_div_sub_inv_factorial_le (Nat.succ_pos k) hkn
    refine lt_of_le_of_lt hbound ?_
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have hC_lt : C < ε * (n : ℝ) := by
      have h1 : C / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN₀n)
      rw [div_lt_iff₀ hε, mul_comm] at h1
      exact h1
    rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) hn_pos)]
    have hC_mul : (2 : ℝ) ^ (k + 1) = C * (k.factorial : ℝ) := by
      dsimp [C]
      field_simp [ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    calc (2 : ℝ) ^ (k + 1) = C * (k.factorial : ℝ) := hC_mul
      _ < (ε * (n : ℝ)) * (k.factorial : ℝ) :=
          mul_lt_mul_of_pos_right hC_lt (Nat.cast_pos.mpr (Nat.factorial_pos k))
      _ = ε * ((k.factorial : ℝ) * (n : ℝ)) := by ring

private theorem choose_add_sub_choose_le {k m S : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m + S).choose k - m.choose k ≤ S * (m + S).choose (k - 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hpascal : (m + S + 1).choose k = (m + S).choose k + (m + S).choose (k - 1) := by
      conv_lhs => rw [hk_eq, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk_eq, add_comm]
    have hmono_k : m.choose k ≤ (m + S).choose k := Nat.choose_le_choose k (Nat.le_add_right m S)
    have hmono_pred : (m + S).choose (k - 1) ≤ (m + S + 1).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (Nat.le_succ (m + S))
    have _ := hkm
    calc (m + (S + 1)).choose k - m.choose k
        = (m + S + 1).choose k - m.choose k := by ring_nf
      _ = ((m + S).choose k - m.choose k) + (m + S).choose (k - 1) := by omega
      _ ≤ S * (m + S).choose (k - 1) + (m + S).choose (k - 1) := Nat.add_le_add_right ih _
      _ = (S + 1) * (m + S).choose (k - 1) := by ring
      _ ≤ (S + 1) * (m + (S + 1)).choose (k - 1) :=
          Nat.mul_le_mul_left (S + 1) (by simpa [add_assoc] using hmono_pred)

/-- Quantitative cardinality difference bound between `Δ^k_disc(n)` and `I_{n,k}(N)`:
`| |Δ^k_disc(n)| - |I_{n,k}(N)| | / n^k ≤ ((k - 1)! n)^{-1} ∑_{l=1}^{k+1} N_l` for `1 ≤ k ≤ n`. -/
theorem abs_card_discreteSimplex_sub_interior_div_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : Fin (k + 1) → ℕ) :
    |((discreteSimplex k n).card : ℝ) - ((discreteSimplexInterior n k N).card : ℝ)| /
      (n : ℝ) ^ k ≤
      (1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hfac_pred_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  have hsub_nonneg : ((discreteSimplexInterior n k N).card : ℝ) ≤
      ((discreteSimplex k n).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (discreteSimplexInterior_subset n k N)
  rw [abs_of_nonneg (sub_nonneg.mpr hsub_nonneg)]
  by_cases hN : (∑ l, N l) + k ≤ n
  · set S : ℕ := ∑ l, N l
    have hcard_diff :
        ((discreteSimplex k n).card : ℝ) - ((discreteSimplexInterior n k N).card : ℝ) =
          ((n.choose k - (n - S).choose k : ℕ) : ℝ) := by
      rw [card_discreteSimplex_eq_choose, card_discreteSimplexInterior_eq_choose hN,
        Nat.cast_sub (Nat.choose_le_choose k (Nat.sub_le n S))]
    rw [hcard_diff]
    have hnat_bound : n.choose k - (n - S).choose k ≤ S * n.choose (k - 1) := by
      have h1 := choose_add_sub_choose_le (m := n - S) (S := S) hk (by omega)
      have hsub_add : n - S + S = n := Nat.sub_add_cancel (by omega)
      rw [hsub_add] at h1
      exact h1
    have hpred_upper : (n.choose (k - 1) : ℝ) / (n : ℝ) ^ (k - 1) ≤
        1 / ((k - 1).factorial : ℝ) := by
      simpa [card_discreteSimplex_eq_choose] using
        card_discreteSimplex_div_le_inv_factorial (k - 1) n
    have hpow_split : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ]
    have hsum_cast : (S : ℝ) = ∑ l, (N l : ℝ) := by
      dsimp [S]
      push_cast
      rfl
    calc ((n.choose k - (n - S).choose k : ℕ) : ℝ) / (n : ℝ) ^ k
        ≤ ((S : ℝ) * (n.choose (k - 1) : ℝ)) / ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by
          rw [← hpow_split]
          gcongr
          exact_mod_cast hnat_bound
      _ = (S : ℝ) * ((n.choose (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) / (n : ℝ) := by ring
      _ ≤ (S : ℝ) * (1 / ((k - 1).factorial : ℝ)) / (n : ℝ) := by gcongr
      _ = (1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ) := by
          rw [← hsum_cast]
          ring
  · rw [card_discreteSimplexInterior_eq_zero hN, Nat.cast_zero, sub_zero]
    have hupper := card_discreteSimplex_div_le_inv_factorial k n
    have hfac_eq : (k.factorial : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
      have h1 : k.factorial = k * (k - 1).factorial :=
        (Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm
      exact_mod_cast h1 |>.trans (mul_comm _ _)
    have hn_le_kS : (n : ℝ) ≤ (k : ℝ) * ∑ l, (N l : ℝ) := by
      have h1 : n - k + 1 ≤ ∑ l, N l := by omega
      have hnat : n ≤ k * ∑ l, N l := by
        calc n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
          _ ≤ (n - k + 1) * k := by
              have : 1 ≤ k := hk
              nlinarith
          _ ≤ (∑ l, N l) * k := Nat.mul_le_mul_right k h1
          _ = k * ∑ l, N l := mul_comm _ _
      have hsum_cast : ((∑ l, N l : ℕ) : ℝ) = ∑ l, (N l : ℝ) := by push_cast; rfl
      rw [← hsum_cast]
      exact_mod_cast hnat
    refine le_trans hupper ?_
    rw [hfac_eq, one_div_mul_eq_div, div_le_div_iff₀
      (mul_pos hfac_pred_pos (Nat.cast_pos.mpr hk)) (mul_pos hfac_pred_pos hn_pos), one_mul]
    calc ((k - 1).factorial : ℝ) * (n : ℝ)
        ≤ ((k - 1).factorial : ℝ) * ((k : ℝ) * ∑ l, (N l : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_kS (le_of_lt hfac_pred_pos)
      _ = (∑ l, (N l : ℝ)) * (((k - 1).factorial : ℝ) * (k : ℝ)) := by ring

/-- Interior-complement cardinality bound with division inside the absolute value:
`| (|Δ^k_disc(n)| - |I_{n,k}(N)|) / n^k | ≤ ((k - 1)! n)^{-1} ∑_{l=1}^{k+1} N_l` for `1 ≤ k ≤ n`. -/
theorem abs_card_discreteSimplex_sub_interior_div_all_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : Fin (k + 1) → ℕ) :
    |(((discreteSimplex k n).card : ℝ) - ((discreteSimplexInterior n k N).card : ℝ)) /
      (n : ℝ) ^ k| ≤
      (1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ) := by
  rw [abs_div, abs_of_nonneg (a := (n : ℝ) ^ k) (pow_nonneg (Nat.cast_nonneg n) k)]
  exact abs_card_discreteSimplex_sub_interior_div_le hk hkn N

end CardinalityAsymptotics

/-! ### Section 3: Non-commutative binomial expansion over discrete simplices -/

section NonCommutativeBinomial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem wordProd_eq_pow_last_mul (M L : X →L[ℂ] X) :
    ∀ (k : ℕ) (e : Fin (k + 1) → ℕ),
      ∃ R : X →L[ℂ] X, wordProd M L k e = (M ^ e (Fin.last k)) * R ∧
        ∀ m : ℕ, wordProd M L k (Function.update e (Fin.last k) m) = (M ^ m) * R
  | 0, e => ⟨1, by simp [wordProd_zero], fun m ↦ by simp [wordProd_zero]⟩
  | k + 1, e => by
    refine ⟨L * wordProd M L k (Fin.init e), ?_, fun m ↦ ?_⟩
    · rw [wordProd_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    · have hinit : Fin.init (Function.update e (Fin.last (k + 1)) m) = Fin.init e := by
        ext j
        simp [Fin.init, Function.update, Fin.castSucc_ne_last]
      rw [wordProd_succ, Function.update_self, hinit, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def]

private theorem mul_binomTerm_left_eq (M L : X →L[ℂ] X) {n k : ℕ} {i : Fin k → ℕ}
    (hi : i ∈ discreteSimplex k n) :
    M * binomTerm M L n k i = binomTerm M L (n + 1) k i := by
  rw [mem_discreteSimplex_iff] at hi
  rw [binomTerm_def, binomTerm_def]
  obtain ⟨R, hR1, hR2⟩ := wordProd_eq_pow_last_mul M L k (fullExponents n k i)
  have hupd : Function.update (fullExponents n k i) (Fin.last k) (lastGap (n + 1) k i) =
      fullExponents (n + 1) k i := by
    ext l
    refine Fin.lastCases ?_ (fun j ↦ ?_) l
    · simp
    · simp [Function.update, Fin.castSucc_ne_last]
  have hgap : lastGap (n + 1) k i = fullExponents n k i (Fin.last k) + 1 := by
    rw [fullExponents_last, lastGap_def, lastGap_def]
    omega
  rw [hR1, ← hupd, hR2, hgap, pow_succ', mul_assoc]

private theorem mul_binomTerm_right_L_eq (M L : X →L[ℂ] X) {n k : ℕ} {j : Fin k → ℕ}
    (hj : j ∈ discreteSimplex k n) :
    L * binomTerm M L n k j = binomTerm M L (n + 1) (k + 1) (fullExponents n k j) := by
  rw [mem_discreteSimplex_iff] at hj
  rw [binomTerm_def, binomTerm_def, wordProd_succ]
  have hgap0 : lastGap (n + 1) (k + 1) (fullExponents n k j) = 0 := by
    rw [lastGap_def, Fin.sum_univ_castSucc, fullExponents_last, lastGap_def]
    simp only [fullExponents_castSucc]
    omega
  rw [fullExponents_last, hgap0, pow_zero, init_fullExponents, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.mul_def]

private theorem discreteSimplex_filter_lastGap_pos (k n : ℕ) :
    (discreteSimplex k (n + 1)).filter (fun i ↦ 0 < lastGap (n + 1) k i) =
      discreteSimplex k n := by
  ext i
  simp only [Finset.mem_filter, mem_discreteSimplex_iff, lastGap_def]
  omega

private theorem fullExponents_injective (n k : ℕ) :
    Function.Injective (fullExponents n k) := by
  intro j₁ j₂ h
  have h' := congrArg Fin.init h
  simpa using h'

private theorem discreteSimplex_filter_lastGap_zero (k n : ℕ) :
    (discreteSimplex (k + 1) (n + 1)).filter (fun i ↦ lastGap (n + 1) (k + 1) i = 0) =
      (discreteSimplex k n).image (fullExponents n k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_image, mem_discreteSimplex_iff, lastGap_def]
  constructor
  · rintro ⟨hsum, hgap⟩
    refine ⟨Fin.init i, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc] at hsum hgap
      simp only [Fin.init_def]
      omega
    · ext l
      refine Fin.lastCases ?_ (fun j ↦ ?_) l
      · rw [fullExponents_last, lastGap_def]
        rw [Fin.sum_univ_castSucc] at hsum hgap
        simp only [Fin.init_def]
        omega
      · rw [fullExponents_castSucc]
        rfl
  · rintro ⟨j, hj, rfl⟩
    rw [Fin.sum_univ_castSucc, fullExponents_last, lastGap_def]
    simp only [fullExponents_castSucc]
    omega

private theorem discreteSimplex_zero_filter_lastGap_zero (n : ℕ) :
    (discreteSimplex 0 (n + 1)).filter (fun i ↦ lastGap (n + 1) 0 i = 0) = ∅ := by
  ext i
  simp [lastGap_def]

private theorem discreteSimplex_top_filter_lastGap_pos (n : ℕ) :
    (discreteSimplex (n + 1) (n + 1)).filter (fun i ↦ 0 < lastGap (n + 1) (n + 1) i) = ∅ := by
  ext i
  simp only [Finset.mem_filter, mem_discreteSimplex_iff, lastGap_def, Finset.notMem_empty,
    iff_false]
  omega

/-- Full non-commutative binomial expansion of `(M + c • L) ^ n` indexed by `k ∈ 0..n` and
`i ∈ Δ^k_disc(n)`. -/
theorem add_smul_pow_eq_sum_discreteSimplex (M L : X →L[ℂ] X) (c : ℝ) (n : ℕ) :
    (M + c • L) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (c ^ k) • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.sum_range_one, pow_zero, one_smul, discreteSimplex_zero_eq_univ,
      Finset.univ_unique, Finset.sum_singleton, binomTerm_def, wordProd_zero, ← Fin.last_zero,
      fullExponents_last, lastGap_def]
    simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum]
    have hM_term :
        ∑ k ∈ Finset.range (n + 1),
          M * ((c ^ k) • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i) =
          ∑ k ∈ Finset.range (n + 2),
            (c ^ k) • ∑ i ∈ (discreteSimplex k (n + 1)).filter
              (fun i ↦ 0 < lastGap (n + 1) k i), binomTerm M L (n + 1) k i := by
      conv_rhs =>
        rw [Finset.sum_range_succ, discreteSimplex_top_filter_lastGap_pos, Finset.sum_empty,
          smul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, Finset.mul_sum, discreteSimplex_filter_lastGap_pos]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ mul_binomTerm_left_eq M L hi
    have hL_term :
        (c • L) *
          ∑ k ∈ Finset.range (n + 1),
            (c ^ k) • ∑ j ∈ discreteSimplex k n, binomTerm M L n k j =
          ∑ k ∈ Finset.range (n + 2),
            (c ^ k) • ∑ i ∈ (discreteSimplex k (n + 1)).filter
              (fun i ↦ lastGap (n + 1) k i = 0), binomTerm M L (n + 1) k i := by
      rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
      conv_rhs =>
        rw [Finset.sum_range_succ', discreteSimplex_zero_filter_lastGap_zero, Finset.sum_empty,
          smul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, smul_smul, ← pow_succ', Finset.mul_sum,
        discreteSimplex_filter_lastGap_zero,
        Finset.sum_image (fun x _ y _ h ↦ fullExponents_injective n k h)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ mul_binomTerm_right_L_eq M L hj
    rw [hM_term, hL_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add]
    congr 1
    have hcompl :
        (discreteSimplex k (n + 1)).filter (fun i ↦ ¬ 0 < lastGap (n + 1) k i) =
          (discreteSimplex k (n + 1)).filter (fun i ↦ lastGap (n + 1) k i = 0) := by
      ext i
      simp only [Finset.mem_filter, Nat.not_lt, Nat.le_zero]
    rw [← hcompl, Finset.sum_filter_add_sum_filter_not]

/-- Non-commutative binomial expansion separating the leading `M^n` term from the `k ∈ [1, n]`
simplex sums. -/
theorem add_smul_pow_eq_pow_add_sum_discreteSimplex (M L : X →L[ℂ] X) (c : ℝ) (n : ℕ) :
    (M + c • L) ^ n =
      M ^ n +
        ∑ k ∈ Finset.Icc 1 n,
          (c ^ k) • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i := by
  rw [add_smul_pow_eq_sum_discreteSimplex, Finset.sum_range_succ']
  have h0 :
      (c ^ 0) • ∑ i ∈ discreteSimplex 0 n, binomTerm M L n 0 i = M ^ n := by
    rw [pow_zero, one_smul, discreteSimplex_zero_eq_univ, Finset.univ_unique,
      Finset.sum_singleton, binomTerm_def, wordProd_zero, ← Fin.last_zero,
      fullExponents_last, lastGap_def]
    simp
  have htail :
      ∑ k ∈ Finset.range n,
        (c ^ (k + 1)) • ∑ i ∈ discreteSimplex (k + 1) n, binomTerm M L n (k + 1) i =
        ∑ k ∈ Finset.Icc 1 n,
          (c ^ k) • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm 1 k]
  rw [h0, htail, add_comm]

/-- Expansion of `genBinomProd M L n = (M + n⁻¹ • L)^n` into `M^n + ∑_{k=1}^n simplexOpSum M L n k`.
-/
theorem genBinomProd_eq_pow_add_sum_simplexOpSum (M L : X →L[ℂ] X) (n : ℕ) :
    genBinomProd M L n = M ^ n + ∑ k ∈ Finset.Icc 1 n, simplexOpSum M L n k := by
  rw [genBinomProd_def, add_smul_pow_eq_pow_add_sum_discreteSimplex]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simplexOpSum_def, inv_pow]

/-- Pointwise evaluation of `genBinomProd_eq_pow_add_sum_simplexOpSum` at `x : X`. -/
theorem genBinomProd_apply_eq_pow_add_sum_simplexOpSum (M L : X →L[ℂ] X) (n : ℕ) (x : X) :
    genBinomProd M L n x = (M ^ n) x + ∑ k ∈ Finset.Icc 1 n, simplexOpSum M L n k x := by
  rw [genBinomProd_eq_pow_add_sum_simplexOpSum]
  simp

end NonCommutativeBinomial

end Papers.arxiv_2409_06469
