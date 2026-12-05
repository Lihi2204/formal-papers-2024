module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Papers.arxiv_2407_11495.Defs

import PaperLib.Probability.Percolation.ThinningSprinkling
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2407_11495.CycleSprinkling
import Papers.arxiv_2407_11495.KstExpansion
import Papers.arxiv_2407_11495.LongPath

/-!
# Long Cycles in Percolated Expanders and Dense $K_{s,t}$-Free Graphs

This module completes the formalization of *Long Cycles in Percolated Expanders*
(`arXiv:2407.11495`), proving the main theorem on linear-length cycles in percolated vertex
expanders (Theorem 3), the Introduction Corollary for dense $K_{s,t}$-free
graphs, and non-vacuity witnesses inhabiting all standing hypotheses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_11495.long_cycle_percolated_expander_linear`: linear-scale
  $(k, d)$-expander long-cycle theorem combining round-1 path finding
  (`long_path_percolated_expander_explicit`) with round-2 sprinkling
  (`twoRound_bondHasCycleEvent_real_ge`).
- `Papers.arxiv_2407_11495.long_cycle_percolated_expander`: main theorem
  for $( \lfloor c n / d \rfloor, d )$-vertex-expanders at $p = (1 + \varepsilon) / d$.
- `Papers.arxiv_2407_11495.kstFree_percolated_long_cycle`: exponential-probability form of the
  Introduction Corollary for dense $K_{s,t}$-free graphs ($2 \le s \le t$).
- `Papers.arxiv_2407_11495.kstFree_percolated_long_cycle_whp`: high-probability (`1 - δ`) form
  of the Introduction Corollary.
- `Papers.arxiv_2407_11495.completeGraph_isKDExpander`,
  `Papers.arxiv_2407_11495.exists_theorem2_and_theorem3_witness`,
  `Papers.arxiv_2407_11495.exists_kstFree_corollary_witness`: non-vacuity witnesses for cliques
  and affine-plane incidence graphs.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`):
- Section 1, Remark (line 96): `completeGraph_isKDExpander`.
- Section 1, Theorem 3 (`\label{t:longcycle}`, lines 99–101) and Section 4 (`\label{s: cycle}`,
  lines 185–206): `long_cycle_percolated_expander_linear`, `long_cycle_percolated_expander`.
- Section 1, Introduction Corollary (lines 105–114): `kstFree_percolated_long_cycle`,
  `kstFree_percolated_long_cycle_whp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped Finset ProbabilityTheory

section PrivateHelpers

/-- Monotonicity of `bondHasCycleEvent` in the length lower bound (antitone in `L`). -/
private theorem bondHasCycleEvent_mono_len {V : Type*} (G : SimpleGraph V) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) :
    bondHasCycleEvent G L₂ ⊆ bondHasCycleEvent G L₁ := by
  intro ω hω
  rw [mem_bondHasCycleEvent_iff, hasCycleOfLength_iff] at hω ⊢
  rcases hω with ⟨u, c, hc, hlen⟩
  exact ⟨u, c, hc, hL.trans hlen⟩

/-- The cardinality of the subtype of a finset coerced to a set equals the finset cardinality. -/
private theorem card_coe_set {α : Type*} (s : Finset α) [Fintype ↥(s : Set α)] :
    Fintype.card ↥(s : Set α) = s.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe), Fintype.card_coe]

/-- Elementary exponential combination: if `0 ≤ n`, `M = min A B`, and `2 ≤ M * n`,
then `1 - exp(-(M / 2) * n) ≤ (1 - exp(-A * n)) * (1 - exp(-B * n))`. -/
private theorem one_sub_exp_mul_ge {A B n : ℝ} (hn : 0 ≤ n)
    (hMn : 2 ≤ min A B * n) :
    1 - Real.exp (-(min A B / 2) * n) ≤ (1 - Real.exp (-A * n)) * (1 - Real.exp (-B * n)) := by
  set M : ℝ := min A B
  have hAM : Real.exp (-A * n) ≤ Real.exp (-M * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left A B])
  have hBM : Real.exp (-B * n) ≤ Real.exp (-M * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right A B])
  have hprod : 1 - 2 * Real.exp (-M * n) ≤ (1 - Real.exp (-A * n)) * (1 - Real.exp (-B * n)) := by
    have hnn : 0 ≤ Real.exp (-A * n) * Real.exp (-B * n) := by positivity
    nlinarith
  have hexp_half : 2 * Real.exp (-(M / 2) * n) ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp ((M / 2) * n) := by
      have hlin := Real.add_one_le_exp ((M / 2) * n)
      linarith
    have hpos : 0 < Real.exp (-(M / 2) * n) := Real.exp_pos _
    have hmul : 2 * Real.exp (-(M / 2) * n) ≤ Real.exp ((M / 2) * n) * Real.exp (-(M / 2) * n) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [← Real.exp_add] at hmul
    have hzero : (M / 2) * n + -(M / 2) * n = 0 := by ring
    rwa [hzero, Real.exp_zero] at hmul
  have h2M : 2 * Real.exp (-M * n) ≤ Real.exp (-(M / 2) * n) := by
    have hsplit : Real.exp (-M * n) = Real.exp (-(M / 2) * n) * Real.exp (-(M / 2) * n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hpos : 0 ≤ Real.exp (-(M / 2) * n) := le_of_lt (Real.exp_pos _)
    nlinarith
  linarith

/-- For `x ∈ [0, 1]` and `m : ℕ`, `(1 - x) ^ m ≤ exp (-m * x)`. -/
private theorem one_sub_pow_le_exp_neg_mul {x : ℝ} (hx : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-((m : ℝ) * x)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow : (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
  rw [← Real.exp_nat_mul] at hpow
  simpa [mul_neg] using hpow

end PrivateHelpers

section LongCycleMain

/-- Linear-scale long-cycle theorem for percolated $(k, d)$-vertex-expanders: whenever
`k * d ≥ c_lo * |V|` with `c_lo > 0`, `0 < ε ≤ 1 / 10`, `d` is sufficiently large, and
`p = (1 + ε) / d`, the bond percolation subgraph `G_p` contains a simple cycle of length at least
`⌈c_lo ^ 2 * ε ^ 2 * |V| / 600⌉₊` with probability at least `1 - exp(-C_prob * |V|)`. -/
theorem long_cycle_percolated_expander_linear.{u} {c_lo ε : ℝ}
    (hc : 0 < c_lo) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    ∃ (d₀ : ℕ) (C_prob : ℝ), 0 < C_prob ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k d : ℕ) (p : unitInterval),
        d₀ ≤ d → 1 ≤ k → k ≤ Fintype.card V →
        c_lo * (Fintype.card V : ℝ) ≤ (k : ℝ) * (d : ℝ) →
        IsKDExpander G k d →
        (p : ℝ) = (1 + ε) / (d : ℝ) →
        1 - Real.exp (-C_prob * (Fintype.card V : ℝ)) ≤
          (G.bondMeasure p).real
            (bondHasCycleEvent G ⌈c_lo ^ 2 * ε ^ 2 * (Fintype.card V : ℝ) / 600⌉₊) := by
  set A : ℝ := (ε ^ 3 / 6400) * c_lo
  set p_s : ℝ := (1 - Real.exp (-(c_lo * ε ^ 3 / 1200))) ^ 2
  set B : ℝ := p_s * c_lo / 4
  set M : ℝ := min A B
  set C_prob : ℝ := M / 2
  have hA_pos : 0 < A := by positivity
  have hps_inner_pos : 0 < 1 - Real.exp (-(c_lo * ε ^ 3 / 1200)) := by
    have hlt : Real.exp (-(c_lo * ε ^ 3 / 1200)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < c_lo * ε ^ 3 / 1200 := by positivity
      linarith
    linarith
  have hps_pos : 0 < p_s := sq_pos_of_pos hps_inner_pos
  have hB_pos : 0 < B := by positivity
  have hM_pos : 0 < M := lt_min hA_pos hB_pos
  have hC_pos : 0 < C_prob := by positivity
  let d₀ : ℕ := max ⌈1200 / (c_lo * ε ^ 2)⌉₊ (max ⌈800 / ε ^ 2⌉₊ ⌈2 / M⌉₊)
  refine ⟨d₀, C_prob, hC_pos, ?_⟩
  intro V _ G k d p hd hk1 hkV hkd_lin hexp hp
  set n_nat : ℕ := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  have hd_1 : 1200 / (c_lo * ε ^ 2) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hd))
  have hd_2_nat : ⌈800 / ε ^ 2⌉₊ ≤ d :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_2 : 800 / ε ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd_2_nat)
  have hd_3 : 2 / M ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd))
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le : ε ^ 2 ≤ 1 / 100 := by nlinarith
  have hε2d_ge : 800 ≤ ε ^ 2 * (d : ℝ) := by
    have := (div_le_iff₀ hε2_pos).mp hd_2
    linarith
  have hcε2d_ge : 1200 ≤ c_lo * ε ^ 2 * (d : ℝ) := by
    have := (div_le_iff₀ (mul_pos hc hε2_pos)).mp hd_1
    linarith
  have hd_ge_80000 : (80000 : ℝ) ≤ (d : ℝ) := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_ge : k * (d + 1) ≤ n_nat := card_ge_of_isKDExpander hkV hexp
  have hd_le_n_nat : d ≤ n_nat := by
    have h1 : d ≤ 1 * (d + 1) := by omega
    have h2 : 1 * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hk1
    exact h1.trans (h2.trans hcard_ge)
  have hd_le_n : (d : ℝ) ≤ n := Nat.cast_le.mpr hd_le_n_nat
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le_n
  have hMn_ge2 : 2 ≤ M * n := by
    have h1 : 2 ≤ M * (d : ℝ) := by
      have := (div_le_iff₀ hM_pos).mp hd_3
      linarith
    nlinarith
  -- Round-1 and Round-2 probabilities.
  have hp₁_nn : 0 ≤ (1 + ε / 2) / (d : ℝ) := by positivity
  have hp₁_lt1 : (1 + ε / 2) / (d : ℝ) < 1 := by
    rw [div_lt_one hd_pos]
    linarith
  let p₁ : unitInterval := ⟨(1 + ε / 2) / (d : ℝ), hp₁_nn, le_of_lt hp₁_lt1⟩
  have hp₁p : p₁ ≤ p := by
    change (p₁ : ℝ) ≤ (p : ℝ)
    rw [hp]
    dsimp [p₁]
    gcongr
    linarith
  set p₂ : unitInterval := sprinklingProb p₁ p
  have hp₂_ge : ε / (2 * (d : ℝ)) ≤ (p₂ : ℝ) := by
    have hcoe : (p₂ : ℝ) = ((p : ℝ) - (p₁ : ℝ)) / (1 - (p₁ : ℝ)) :=
      ProbabilityTheory.coe_sprinklingProb hp₁p hp₁_lt1
    have hdiff : (p : ℝ) - (p₁ : ℝ) = ε / (2 * (d : ℝ)) := by
      rw [hp]
      dsimp [p₁]
      field_simp [ne_of_gt hd_pos]
      ring
    rw [hcoe, hdiff]
    have hden_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr hp₁_lt1
    have hden_le1 : 1 - (p₁ : ℝ) ≤ 1 := sub_le_self 1 hp₁_nn
    rw [le_div_iff₀ hden_pos]
    have hnn : 0 ≤ ε / (2 * (d : ℝ)) := by positivity
    nlinarith
  -- Round 1: obtain a long path in `G_{p₁}`.
  set L : ℕ := ⌈(ε / 2) ^ 2 * (k : ℝ) * (d : ℝ) / 10⌉₊
  have hd_round1 : ⌈200 / (ε / 2) ^ 2⌉₊ ≤ d := by
    have hEq : 200 / (ε / 2) ^ 2 = 800 / ε ^ 2 := by
      field_simp [ne_of_gt hε0]
      ring
    rwa [hEq]
  have hround1_raw :
      1 - Real.exp (-((ε / 2) ^ 3 / 800) * ((k : ℝ) * (d : ℝ))) ≤
        (G.bondMeasure p₁).real (bondHasPathEvent G L) :=
    long_path_percolated_expander_explicit G (ε := ε / 2) (p := p₁)
      (by linarith) (by linarith) hd_round1 hkV hexp rfl
  have hround1 : 1 - Real.exp (-A * n) ≤ (G.bondMeasure p₁).real (bondHasPathEvent G L) := by
    have hexp_le :
        Real.exp (-((ε / 2) ^ 3 / 800) * ((k : ℝ) * (d : ℝ))) ≤ Real.exp (-A * n) := by
      apply Real.exp_le_exp.mpr
      have hfactor : (ε / 2) ^ 3 / 800 = ε ^ 3 / 6400 := by ring
      rw [hfactor]
      have hmul := mul_le_mul_of_nonneg_left hkd_lin (by positivity : 0 ≤ ε ^ 3 / 6400)
      dsimp [A]
      linarith only [hmul]
    linarith only [hround1_raw, hexp_le]
  -- Block parameters for Round 2.
  set r : ℕ := ⌊ε ^ 2 * (d : ℝ) / 40⌋₊
  have hr_ge20 : 20 ≤ r := Nat.le_floor (by push_cast; linarith only [hε2d_ge])
  have hr_pos : 0 < r := by omega
  have hr_le : (r : ℝ) ≤ ε ^ 2 * (d : ℝ) / 40 := Nat.floor_le (by positivity)
  have hr_ge : ε ^ 2 * (d : ℝ) / 50 ≤ (r : ℝ) := by
    have hlt : ε ^ 2 * (d : ℝ) / 40 - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hlt, hε2d_ge]
  have hrk_le_L : r * k ≤ L + 1 := by
    have hR : ((r * k : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.cast_mul]
      have h1 : (r : ℝ) * (k : ℝ) ≤ (ε ^ 2 * (d : ℝ) / 40) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hr_le (le_of_lt hk_pos)
      have h2 : (ε ^ 2 * (d : ℝ) / 40) * (k : ℝ) = (ε / 2) ^ 2 * (k : ℝ) * (d : ℝ) / 10 := by
        ring
      exact h1.trans (h2.symm ▸ Nat.le_ceil _)
    have hnat : r * k ≤ L := Nat.cast_le.mp hR
    omega
  set θ : ℕ := ⌊(c_lo / 2) * (r : ℝ)⌋₊
  have hθ_ge12_real : (12 : ℝ) ≤ (c_lo / 2) * (r : ℝ) := by
    have hmul : c_lo * (ε ^ 2 * (d : ℝ) / 50) ≤ c_lo * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hr_ge (le_of_lt hc)
    linarith only [hmul, hcε2d_ge]
  have hθ_le : (θ : ℝ) ≤ (c_lo / 2) * (r : ℝ) := Nat.floor_le (by positivity)
  have hθ_ge : (c_lo / 3) * (r : ℝ) ≤ (θ : ℝ) := by
    have hlt : (c_lo / 2) * (r : ℝ) - 1 < (θ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hlt, hθ_ge12_real]
  have hθ_ge8 : (8 : ℝ) ≤ (θ : ℝ) := by
    have : 12 ≤ θ := Nat.le_floor (by push_cast; exact hθ_ge12_real)
    have : (12 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast this
    linarith only [this]
  set q : ℕ := θ / 3
  have h3q_le : 3 * q ≤ θ := Nat.mul_div_le θ 3
  have hq_ge : c_lo * ε ^ 2 * (d : ℝ) / 600 ≤ (q : ℝ) := by
    have hdiv : θ ≤ 3 * q + 2 := by omega
    have hdivR : (θ : ℝ) ≤ 3 * (q : ℝ) + 2 := by exact_mod_cast hdiv
    have hq_ge_θ : (θ : ℝ) / 4 ≤ (q : ℝ) := by linarith only [hdivR, hθ_ge8]
    have hq_ge_r : (c_lo / 12) * (r : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge_θ, hθ_ge]
    have hmul : (c_lo / 12) * (ε ^ 2 * (d : ℝ) / 50) ≤ (c_lo / 12) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hr_ge (by positivity)
    linarith only [hmul, hq_ge_r]
  set g₀ : ℕ := ⌊(c_lo / 3) * n⌋₊
  have hcn_ge : 120000 ≤ c_lo * n := by
    have h1 : 1200 ≤ (c_lo * ε ^ 2) * n :=
      hcε2d_ge.trans (mul_le_mul_of_nonneg_left hd_le_n (by positivity))
    have h2 : (c_lo * ε ^ 2) * n ≤ (c_lo * (1 / 100)) * n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε2_le (le_of_lt hc)) (le_of_lt hn_pos)
    linarith only [h1, h2]
  have hg₀_le : (g₀ : ℝ) ≤ (c_lo / 3) * n := Nat.floor_le (by positivity)
  have hg₀_ge : (c_lo / 4) * n ≤ (g₀ : ℝ) := by
    have hlt : (c_lo / 3) * n - 1 < (g₀ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hlt, hcn_ge]
  have hg₀_cond :
      (g₀ : ℝ) * (r : ℝ) ≤
        (r : ℝ) * ((k : ℝ) * (d : ℝ) - (r : ℝ) * (k : ℝ)) - n * (θ : ℝ) := by
    have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrk_ub : (r : ℝ) * (k : ℝ) ≤ (ε ^ 2 / 40) * ((k : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hr_le (le_of_lt hk_pos)
      linarith only [hmul]
    have hdiff_lb : (1 - ε ^ 2 / 40) * (c_lo * n) ≤ (k : ℝ) * (d : ℝ) - (r : ℝ) * (k : ℝ) := by
      have hcoef : 0 ≤ 1 - ε ^ 2 / 40 := by linarith only [hε2_le]
      have hmul := mul_le_mul_of_nonneg_left hkd_lin hcoef
      linarith only [hmul, hrk_ub]
    have hterm1 : (r : ℝ) * ((1 - ε ^ 2 / 40) * (c_lo * n)) ≤
        (r : ℝ) * ((k : ℝ) * (d : ℝ) - (r : ℝ) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff_lb hr_nn
    have hterm2 : n * (θ : ℝ) ≤ n * ((c_lo / 2) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hθ_le (le_of_lt hn_pos)
    have hg_ub : (g₀ : ℝ) * (r : ℝ) ≤ ((c_lo / 3) * n) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hg₀_le hr_nn
    have hcnr_nn : 0 ≤ c_lo * n * (r : ℝ) := by positivity
    have hcoef_gap : (1 : ℝ) / 3 ≤ 1 / 2 - ε ^ 2 / 40 := by linarith only [hε2_le]
    have hgap := mul_le_mul_of_nonneg_right hcoef_gap hcnr_nn
    linarith only [hterm1, hterm2, hg_ub, hgap]
  -- Apply two-round exposure reduction.
  have htwo := twoRound_bondHasCycleEvent_real_ge G hexp hr_pos hrk_le_L h3q_le
    hg₀_cond hp₁p hp₁_lt1
  -- Cycle-length lower bound: `⌈c_lo ^ 2 * ε ^ 2 * n / 600⌉₊ ≤ q * k + 2`.
  have hlen_le : ⌈c_lo ^ 2 * ε ^ 2 * n / 600⌉₊ ≤ q * k + 2 := by
    rw [Nat.ceil_le]
    have h1 : (c_lo * ε ^ 2 * (d : ℝ) / 600) * (k : ℝ) ≤ (q : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hq_ge (le_of_lt hk_pos)
    have h2 : c_lo ^ 2 * ε ^ 2 * n / 600 ≤ (c_lo * ε ^ 2 / 600) * ((k : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hkd_lin (by positivity : 0 ≤ c_lo * ε ^ 2 / 600)
      linarith only [hmul]
    have h3 : c_lo ^ 2 * ε ^ 2 * n / 600 ≤ (q : ℝ) * (k : ℝ) := by linarith only [h1, h2]
    push_cast
    linarith only [h3]
  have hcyc_mono :
      (G.bondMeasure p).real (bondHasCycleEvent G (q * k + 2)) ≤
        (G.bondMeasure p).real (bondHasCycleEvent G ⌈c_lo ^ 2 * ε ^ 2 * n / 600⌉₊) :=
    MeasureTheory.measureReal_mono (bondHasCycleEvent_mono_len G hlen_le)
  -- Round-2 probability lower bound.
  have hround2 :
      1 - Real.exp (-B * n) ≤
        1 - (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^ g₀ := by
    have hqp₂ : c_lo * ε ^ 3 / 1200 ≤ (q : ℝ) * (p₂ : ℝ) := by
      have h1 : (c_lo * ε ^ 2 * (d : ℝ) / 600) * (ε / (2 * (d : ℝ))) ≤ (q : ℝ) * (p₂ : ℝ) :=
        mul_le_mul hq_ge hp₂_ge (by positivity) (Nat.cast_nonneg q)
      have h2 : (c_lo * ε ^ 2 * (d : ℝ) / 600) * (ε / (2 * (d : ℝ))) = c_lo * ε ^ 3 / 1200 := by
        field_simp [ne_of_gt hd_pos]
        ring
      linarith only [h1, h2]
    have hqpow : (1 - (p₂ : ℝ)) ^ q ≤ Real.exp (-(c_lo * ε ^ 3 / 1200)) :=
      (one_sub_pow_le_exp_neg_mul p₂.2.2 q).trans (Real.exp_le_exp.mpr (by linarith only [hqp₂]))
    have hsucc : p_s ≤ (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 := by
      have hsub : 1 - Real.exp (-(c_lo * ε ^ 3 / 1200)) ≤ 1 - (1 - (p₂ : ℝ)) ^ q := by
        linarith only [hqpow]
      exact pow_le_pow_left₀ (le_of_lt hps_inner_pos) hsub 2
    have hbase_nn : 0 ≤ 1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 := by
      have h1 : 0 ≤ (1 - (p₂ : ℝ)) ^ q := pow_nonneg (sub_nonneg.mpr p₂.2.2) q
      have h2 : (1 - (p₂ : ℝ)) ^ q ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr p₂.2.2) (by linarith only [p₂.2.1])
      have hsq : (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 ≤ 1 :=
        pow_le_one₀ (by linarith only [h2]) (by linarith only [h1])
      linarith only [hsq]
    have hps_le1 : p_s ≤ 1 := by
      have h0 : 0 ≤ Real.exp (-(c_lo * ε ^ 3 / 1200)) := le_of_lt (Real.exp_pos _)
      have hle : 1 - Real.exp (-(c_lo * ε ^ 3 / 1200)) ≤ 1 := by linarith only [h0]
      exact pow_le_one₀ (le_of_lt hps_inner_pos) hle
    have hfail : (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^ g₀ ≤ Real.exp (-B * n) := by
      have hstep1 : (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^ g₀ ≤ (1 - p_s) ^ g₀ :=
        pow_le_pow_left₀ hbase_nn (by linarith only [hsucc]) g₀
      have hstep2 : (1 - p_s) ^ g₀ ≤ Real.exp (-((g₀ : ℝ) * p_s)) :=
        one_sub_pow_le_exp_neg_mul hps_le1 g₀
      have hstep3 : Real.exp (-((g₀ : ℝ) * p_s)) ≤ Real.exp (-B * n) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hg₀_ge (le_of_lt hps_pos)
        dsimp [B]
        linarith only [hmul]
      exact hstep1.trans (hstep2.trans hstep3)
    linarith only [hfail]
  -- Combine Round 1 and Round 2 bounds.
  have h2_nn : 0 ≤ 1 - Real.exp (-B * n) := by
    have hBn : 0 ≤ B * n := mul_nonneg (le_of_lt hB_pos) (le_of_lt hn_pos)
    have : Real.exp (-B * n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hBn])
    linarith only [this]
  have hcomb :
      1 - Real.exp (-C_prob * n) ≤
        (1 - Real.exp (-A * n)) * (1 - Real.exp (-B * n)) :=
    one_sub_exp_mul_ge (le_of_lt hn_pos) hMn_ge2
  have hmul :
      (1 - Real.exp (-A * n)) * (1 - Real.exp (-B * n)) ≤
        (G.bondMeasure p₁).real (bondHasPathEvent G L) *
          (1 - (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^ g₀) :=
    mul_le_mul hround1 hround2 h2_nn (MeasureTheory.measureReal_nonneg)
  exact hcomb.trans (hmul.trans (htwo.trans hcyc_mono))

/-- Main long-cycle theorem for percolated vertex expanders: there exists an absolute constant
`c_len > 0` such that for all `0 < c < 1`, sufficiently small `ε > 0`, and sufficiently large `d`,
every `(⌊c * |V| / d⌋₊, d)`-vertex-expander `G` with `d ≤ c * |V|` percolated at
`p = (1 + ε) / d` contains a simple cycle of length at least `⌈c_len * ε ^ 2 * c ^ 2 * |V|⌉₊`
with probability at least `1 - exp(-C_prob * |V|)`. -/
theorem long_cycle_percolated_expander.{u} :
    ∃ c_len > (0 : ℝ), ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ (d₀ : ℕ) (C_prob : ℝ), 0 < C_prob ∧
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (d : ℕ) (p : unitInterval),
            d₀ ≤ d → (d : ℝ) ≤ c * (Fintype.card V : ℝ) →
            IsKDExpander G ⌊c * (Fintype.card V : ℝ) / (d : ℝ)⌋₊ d →
            (p : ℝ) = (1 + ε) / (d : ℝ) →
            1 - Real.exp (-C_prob * (Fintype.card V : ℝ)) ≤
              (G.bondMeasure p).real
                (bondHasCycleEvent G ⌈c_len * ε ^ 2 * c ^ 2 * (Fintype.card V : ℝ)⌉₊) := by
  refine ⟨1 / 2400, by norm_num, fun c hc0 hc1 ↦ ⟨1 / 10, by norm_num, fun ε hε0 hε ↦ ?_⟩⟩
  obtain ⟨d₀, C_prob, hC_pos, hlin⟩ :=
    long_cycle_percolated_expander_linear.{u} (c_lo := c / 2) (ε := ε)
      (by positivity) hε0 hε
  refine ⟨max d₀ 1, C_prob, hC_pos, ?_⟩
  intro V _ G d p hd hdc hexp hp
  set n : ℝ := (Fintype.card V : ℝ)
  set k : ℕ := ⌊c * n / (d : ℝ)⌋₊
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_ratio : (1 : ℝ) ≤ c * n / (d : ℝ) := by
    rwa [one_le_div hd_pos]
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; exact h1_le_ratio)
  have hk_le_n : k ≤ Fintype.card V := by
    have hratio_le : c * n / (d : ℝ) ≤ n := by
      rw [div_le_iff₀ hd_pos]
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have hfl : (k : ℝ) ≤ (Fintype.card V : ℝ) := (Nat.floor_le (by positivity)).trans hratio_le
    exact_mod_cast hfl
  have hkd_lin : (c / 2) * n ≤ (k : ℝ) * (d : ℝ) := by
    have hlt : c * n / (d : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hratio : c * n / (d : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have hmul := (div_le_iff₀ hd_pos).mp hratio
    linarith
  have hmain := hlin V G k d p (le_trans (le_max_left _ _) hd) hk1 hk_le_n hkd_lin hexp hp
  have hlen_eq :
      (c / 2) ^ 2 * ε ^ 2 * (Fintype.card V : ℝ) / 600 =
        (1 / 2400) * ε ^ 2 * c ^ 2 * (Fintype.card V : ℝ) := by ring
  rwa [hlen_eq] at hmain

end LongCycleMain

section KstCorollary

/-- Exponential-probability long-cycle corollary for dense $K_{s,t}$-free graphs
($2 \le s \le t$): for any `α > 0` and `t ≥ 2`, there exist constants `K, c_cyc, C_prob > 0`
depending only on `(α, t)` such that for every `2 ≤ s ≤ t` and every sufficiently large
$K_{s,t}$-free graph `G` with at least `α * |V| ^ (2 - 1 / s)` edges, percolation at
`p ≥ K / |V| ^ (1 - 1 / s)` yields a cycle of length at least `⌈c_cyc * |V|⌉₊` with probability
at least `1 - exp(-C_prob * |V|)`. -/
theorem kstFree_percolated_long_cycle.{u} {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (K c_cyc C_prob : ℝ), 0 < K ∧ 0 < c_cyc ∧ 0 < C_prob ∧
      ∀ {s : ℕ}, 2 ≤ s → s ≤ t →
        ∃ n₀ : ℕ,
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
            (p : unitInterval),
            n₀ ≤ Fintype.card V →
            (completeBipartiteGraph (Fin s) (Fin t)).Free G →
            α * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) ≤ (G.edgeFinset.card : ℝ) →
            K / (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (p : ℝ) →
            1 - Real.exp (-C_prob * (Fintype.card V : ℝ)) ≤
              (G.bondMeasure p).real (bondHasCycleEvent G ⌈c_cyc * (Fintype.card V : ℝ)⌉₊) := by
  obtain ⟨c_exp, c_sub, hc_exp_pos, _, hc_sub_pos, hsub⟩ :=
    kstFree_minDegree_subgraph_expander.{u} hα ht
  obtain ⟨d₀, C_prob₀, hC_prob₀_pos, hcyc⟩ :=
    long_cycle_percolated_expander_linear.{u} (c_lo := c_exp / 2) (ε := 1 / 10)
      (by positivity) (by norm_num) (le_refl _)
  set K : ℝ := 11 / (5 * c_exp * c_sub)
  set c_cyc : ℝ := (c_exp / 2) ^ 2 * (1 / 10 : ℝ) ^ 2 * c_sub / 600
  set C_prob : ℝ := C_prob₀ * c_sub
  have hK_pos : 0 < K := by positivity
  have hc_cyc_pos : 0 < c_cyc := by positivity
  have hC_prob_pos : 0 < C_prob := by positivity
  refine ⟨K, c_cyc, C_prob, hK_pos, hc_cyc_pos, hC_prob_pos, ?_⟩
  intro s hs hst
  obtain ⟨n₁, hsub_s⟩ := hsub hs hst
  set d_req : ℕ := max d₀ 2
  set n₂ : ℕ := ⌈((d_req : ℝ) / (c_exp * c_sub / 2)) ^ 2⌉₊
  refine ⟨max n₁ (max 1 n₂), ?_⟩
  intro V _ G _ p hn₀ hfree hedges hp_lb
  set n_nat : ℕ := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  have hn₁ : n₁ ≤ n_nat := le_trans (le_max_left _ _) hn₀
  have hn1_nat : 1 ≤ n_nat := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn₀
  have hn₂ : n₂ ≤ n_nat := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn₀
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1_nat
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  obtain ⟨U, hU_card, hk1, hkU, hd1, _, hd_ge_sub, hkd_ge, _, hexp⟩ := hsub_s G hn₁ hfree hedges
  set k : ℕ := ⌊n ^ ((1 : ℝ) / (s : ℝ))⌋₊
  set d : ℕ := ⌊c_exp * (U.card : ℝ) / (k : ℝ)⌋₊
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1_sub_ge : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (s : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos zero_lt_two]
      linarith
    linarith
  have hd_ge_req : d_req ≤ d := by
    have hsq_le : ((d_req : ℝ) / (c_exp * c_sub / 2)) ^ 2 ≤ n :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn₂)
    have hr := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast ((d_req : ℝ) / (c_exp * c_sub / 2)) 2,
      ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    have hr' : (d_req : ℝ) / (c_exp * c_sub / 2) ≤ n ^ (1 - (1 : ℝ) / (s : ℝ)) :=
      hr.trans (Real.rpow_le_rpow_of_exponent_le hn1 h1_sub_ge)
    have hmul : (d_req : ℝ) ≤ (c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      have := (div_le_iff₀ (by positivity : 0 < c_exp * c_sub / 2)).mp hr'
      linarith
    exact_mod_cast hmul.trans hd_ge_sub
  have hd₀_le : d₀ ≤ d := le_trans (le_max_left _ _) hd_ge_req
  have hd2_le : 2 ≤ d := le_trans (le_max_right _ _) hd_ge_req
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp'_nn : 0 ≤ (1 + (1 / 10 : ℝ)) / (d : ℝ) := by positivity
  have hp'_le1 : (1 + (1 / 10 : ℝ)) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2_le
    linarith
  let p' : unitInterval := ⟨(1 + (1 / 10 : ℝ)) / (d : ℝ), hp'_nn, hp'_le1⟩
  have hp'p : p' ≤ p := by
    change (p' : ℝ) ≤ (p : ℝ)
    have hpow_pos : 0 < n ^ (1 - (1 : ℝ) / (s : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have h1 : (p' : ℝ) ≤ (11 / 10 : ℝ) / ((c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ))) := by
      dsimp [p']
      have hnum : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
      rw [hnum]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd_ge_sub
    have h2 : (11 / 10 : ℝ) / ((c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ))) =
        K / n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      dsimp [K]
      field_simp [ne_of_gt hc_exp_pos, ne_of_gt hc_sub_pos, ne_of_gt hpow_pos]
      ring
    exact h1.trans (h2 ▸ hp_lb)
  -- Apply the linear-scale cycle theorem to the induced expander `G[U]`.
  set G₀ : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
  have hcard_U : Fintype.card ↥(U : Set V) = U.card := card_coe_set U
  have hu_pos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (mul_pos hc_sub_pos hn_pos) hU_card
  have hkd_lin : (c_exp / 2) * (Fintype.card ↥(U : Set V) : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
    rw [hcard_U]
    exact (le_div_iff₀ hu_pos).mp hkd_ge
  have hcyc_U := hcyc ↥(U : Set V) G₀ k d p' hd₀_le hk1 (hcard_U.symm ▸ hkU) hkd_lin hexp rfl
  -- Transport probability and cycle-length bounds back to `G` at `p`.
  have hprob_lb : 1 - Real.exp (-C_prob * n) ≤
      1 - Real.exp (-C_prob₀ * (Fintype.card ↥(U : Set V) : ℝ)) := by
    have hexp_le :
        Real.exp (-C_prob₀ * (Fintype.card ↥(U : Set V) : ℝ)) ≤ Real.exp (-C_prob * n) := by
      apply Real.exp_le_exp.mpr
      rw [hcard_U]
      dsimp [C_prob]
      nlinarith [hU_card, hC_prob₀_pos]
    linarith
  have hlen_le :
      ⌈c_cyc * n⌉₊ ≤
        ⌈(c_exp / 2) ^ 2 * (1 / 10 : ℝ) ^ 2 * (Fintype.card ↥(U : Set V) : ℝ) / 600⌉₊ := by
    apply Nat.ceil_mono
    rw [hcard_U]
    dsimp [c_cyc]
    have hcoef_nn : 0 ≤ (c_exp / 2) ^ 2 * (1 / 10 : ℝ) ^ 2 / 600 := by positivity
    nlinarith [hU_card]
  have hlen_mono :
      (G₀.bondMeasure p').real
          (bondHasCycleEvent G₀
            ⌈(c_exp / 2) ^ 2 * (1 / 10 : ℝ) ^ 2 * (Fintype.card ↥(U : Set V) : ℝ) / 600⌉₊) ≤
        (G₀.bondMeasure p').real (bondHasCycleEvent G₀ ⌈c_cyc * n⌉₊) :=
    MeasureTheory.measureReal_mono (bondHasCycleEvent_mono_len G₀ hlen_le)
  have hemb_mono :
      (G₀.bondMeasure p').real (bondHasCycleEvent G₀ ⌈c_cyc * n⌉₊) ≤
        (G.bondMeasure p').real (bondHasCycleEvent G ⌈c_cyc * n⌉₊) :=
    bondHasCycleEvent_mono_embedding (SimpleGraph.Embedding.induce (U : Set V)) _ p'
  have hprob_mono :
      (G.bondMeasure p').real (bondHasCycleEvent G ⌈c_cyc * n⌉₊) ≤
        (G.bondMeasure p).real (bondHasCycleEvent G ⌈c_cyc * n⌉₊) :=
    bondHasCycleEvent_mono_prob G _ hp'p
  exact hprob_lb.trans (hcyc_U.trans (hlen_mono.trans (hemb_mono.trans hprob_mono)))

/-- High-probability (`1 - δ`) form of the long-cycle corollary for dense
$K_{s,t}$-free graphs. -/
theorem kstFree_percolated_long_cycle_whp.{u} {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (K c_cyc : ℝ), 0 < K ∧ 0 < c_cyc ∧
      ∀ {s : ℕ}, 2 ≤ s → s ≤ t →
        ∀ δ > (0 : ℝ), ∃ n₀ : ℕ,
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
            (p : unitInterval),
            n₀ ≤ Fintype.card V →
            (completeBipartiteGraph (Fin s) (Fin t)).Free G →
            α * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) ≤ (G.edgeFinset.card : ℝ) →
            K / (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (p : ℝ) →
            1 - δ ≤
              (G.bondMeasure p).real (bondHasCycleEvent G ⌈c_cyc * (Fintype.card V : ℝ)⌉₊) := by
  obtain ⟨K, c_cyc, C_prob, hK, hc_cyc, hC_prob, hmain⟩ :=
    kstFree_percolated_long_cycle.{u} hα ht
  refine ⟨K, c_cyc, hK, hc_cyc, ?_⟩
  intro s hs hst δ hδ
  obtain ⟨n₁, hmain_s⟩ := hmain hs hst
  refine ⟨max n₁ ⌈-Real.log δ / C_prob⌉₊, ?_⟩
  intro V _ G _ p hn₀ hfree hedges hp_lb
  have h1 := hmain_s V G p (le_trans (le_max_left _ _) hn₀) hfree hedges hp_lb
  have h2 : -Real.log δ / C_prob ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn₀))
  have h3 : -C_prob * (Fintype.card V : ℝ) ≤ Real.log δ := by
    have := (div_le_iff₀ hC_prob).mp h2
    linarith
  have hexp : Real.exp (-C_prob * (Fintype.card V : ℝ)) ≤ δ := by
    calc
      Real.exp (-C_prob * (Fintype.card V : ℝ)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h3
      _ = δ := Real.exp_log hδ
  linarith

end KstCorollary

section NonVacuityWitnesses

/-- A complete graph on `n ≥ k * (d + 1)` vertices is a `(k, d)`-vertex-expander. -/
theorem completeGraph_isKDExpander (k d n : ℕ) (h : k * (d + 1) ≤ n) :
    IsKDExpander (⊤ : SimpleGraph (Fin n)) k d := by
  classical
  rw [isKDExpander_iff]
  intro S hScard
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huS⟩ := hSne
  have hsub : (Finset.univ \ S) ⊆ (⊤ : SimpleGraph (Fin n)).externalNeighborFinset S := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [SimpleGraph.mem_externalNeighborFinset_iff]
    refine ⟨hv.2, u, huS, ?_⟩
    exact fun hEq ↦ hv.2 (hEq ▸ huS)
  have hcard : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  have hmul : k * (d + 1) = k * d + k := Nat.mul_succ k d
  omega

/-- Non-vacuity witness for both the long-path and long-cycle percolated expander theorems: for
every `0 < c < 1`, `0 < ε ≤ 1 / 10`, and `d₀ : ℕ`, there exist `d ≥ d₀`, `n : ℕ`, a graph
`G : SimpleGraph (Fin n)`, and `p : unitInterval` simultaneously satisfying all hypotheses of both
theorems with `k = ⌊c * n / d⌋₊ ≥ 1`. -/
theorem exists_theorem2_and_theorem3_witness {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) (d₀ : ℕ) :
    ∃ (d n : ℕ) (G : SimpleGraph (Fin n)) (p : unitInterval),
      let k : ℕ := ⌊c * (n : ℝ) / (d : ℝ)⌋₊
      d₀ ≤ d ∧ 1 ≤ k ∧ k ≤ Fintype.card (Fin n) ∧
      (d : ℝ) ≤ c * (Fintype.card (Fin n) : ℝ) ∧
      IsKDExpander G k d ∧
      (p : ℝ) = (1 + ε) / (d : ℝ) := by
  let d : ℕ := max (max d₀ 2) ⌈c / (1 - c)⌉₊
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_c : c / (1 - c) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hc_mul : c * ((d : ℝ) + 1) ≤ (d : ℝ) := by
    have h1mc : 0 < 1 - c := sub_pos.mpr hc1
    have := (div_le_iff₀ h1mc).mp hd_ge_c
    linarith
  let n : ℕ := ⌈(d : ℝ) / c⌉₊
  have hdc : (d : ℝ) ≤ c * (n : ℝ) := by
    have hle : (d : ℝ) / c ≤ (n : ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ hc0).mp hle
    linarith
  have hp_nn : 0 ≤ (1 + ε) / (d : ℝ) := by positivity
  have hp_le1 : (1 + ε) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  let p : unitInterval := ⟨(1 + ε) / (d : ℝ), hp_nn, hp_le1⟩
  refine ⟨d, n, (⊤ : SimpleGraph (Fin n)), p, ?_⟩
  dsimp only
  set k : ℕ := ⌊c * (n : ℝ) / (d : ℝ)⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; exact (one_le_div hd_pos).mpr hdc)
  have hkd_le_n : k * (d + 1) ≤ n := by
    have hfl : (k : ℝ) ≤ c * (n : ℝ) / (d : ℝ) := Nat.floor_le (by positivity)
    have hR : (k : ℝ) * ((d : ℝ) + 1) ≤ (n : ℝ) := by
      have h1 : (k : ℝ) * ((d : ℝ) + 1) ≤ (c * (n : ℝ) / (d : ℝ)) * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
      have h2 :
          (c * (n : ℝ) / (d : ℝ)) * ((d : ℝ) + 1) = (c * ((d : ℝ) + 1) / (d : ℝ)) * (n : ℝ) := by
        ring
      have h3 : c * ((d : ℝ) + 1) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hc_mul
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast hR
  have hk_le_n : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have h1 : k ≤ k * (d + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos d)
    exact h1.trans hkd_le_n
  refine ⟨hd₀, hk1, hk_le_n, ?_, completeGraph_isKDExpander k d n hkd_le_n, rfl⟩
  simpa [Fintype.card_fin] using hdc

/-- Affine-plane point-line incidence graph over `ZMod q`: vertices are points `inl (x, y)` and
lines `inr (a, b)` with edges `y = a * x + b`. -/
private def affinePlaneGraph (q : ℕ) :
    SimpleGraph ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr l => p.2 = l.1 * p.1 + l.2
    | Sum.inr l, Sum.inl p => p.2 = l.1 * p.1 + l.2
    | _, _ => False
  symm := ⟨by
    rintro (p | l) (p' | l') h <;> exact h⟩
  loopless := ⟨by
    rintro (p | l) h <;> exact h⟩

/-- The affine-plane incidence graph over a prime field `ZMod q` is $K_{2,2}$-free. -/
private theorem affinePlaneGraph_free_K22 (q : ℕ) [Fact q.Prime] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (affinePlaneGraph q) := by
  intro ⟨c⟩
  set u₀ := c (Sum.inl 0)
  set u₁ := c (Sum.inl 1)
  set w₀ := c (Sum.inr 0)
  set w₁ := c (Sum.inr 1)
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by
    have h01 := c.injective h
    exact (by decide : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1) h01
  have hw_ne : w₀ ≠ w₁ := fun h ↦ by
    have h01 := c.injective h
    exact (by decide : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1) h01
  have h00 : (affinePlaneGraph q).Adj u₀ w₀ := c.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  have h01 : (affinePlaneGraph q).Adj u₀ w₁ := c.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  have h10 : (affinePlaneGraph q).Adj u₁ w₀ := c.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  have h11 : (affinePlaneGraph q).Adj u₁ w₁ := c.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  have hsolve : ∀ (x₀ y₀ x₁ y₁ a₀ b₀ a₁ b₁ : ZMod q),
      (x₀, y₀) ≠ (x₁, y₁) → (a₀, b₀) ≠ (a₁, b₁) →
      y₀ = a₀ * x₀ + b₀ → y₀ = a₁ * x₀ + b₁ →
      y₁ = a₀ * x₁ + b₀ → y₁ = a₁ * x₁ + b₁ → False := by
    intro x₀ y₀ x₁ y₁ a₀ b₀ a₁ b₁ hxy hab e00 e01 e10 e11
    have hmul : (a₀ - a₁) * (x₀ - x₁) = 0 := by
      calc
        (a₀ - a₁) * (x₀ - x₁) = (a₀ * x₀ + b₀ - (a₁ * x₀ + b₁)) -
            (a₀ * x₁ + b₀ - (a₁ * x₁ + b₁)) := by ring
        _ = (y₀ - y₀) - (y₁ - y₁) := by rw [← e00, ← e01, ← e10, ← e11]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with ha | hx
    · have haEq : a₀ = a₁ := sub_eq_zero.mp ha
      have hbEq : b₀ = b₁ := by
        have : a₀ * x₀ + b₀ = a₀ * x₀ + b₁ := by rw [← e00, e01, haEq]
        exact add_left_cancel this
      exact hab (Prod.ext haEq hbEq)
    · have hxEq : x₀ = x₁ := sub_eq_zero.mp hx
      have hyEq : y₀ = y₁ := by rw [e00, e10, hxEq]
      exact hxy (Prod.ext hxEq hyEq)
  cases hu₀ : u₀ with
  | inl p₀ =>
    cases hw₀ : w₀ with
    | inl _ => rw [hu₀, hw₀] at h00; exact h00
    | inr l₀ =>
      cases hw₁ : w₁ with
      | inl _ => rw [hu₀, hw₁] at h01; exact h01
      | inr l₁ =>
        cases hu₁ : u₁ with
        | inr _ => rw [hu₁, hw₀] at h10; exact h10
        | inl p₁ =>
          rw [hu₀, hw₀] at h00; rw [hu₀, hw₁] at h01
          rw [hu₁, hw₀] at h10; rw [hu₁, hw₁] at h11
          exact hsolve p₀.1 p₀.2 p₁.1 p₁.2 l₀.1 l₀.2 l₁.1 l₁.2
            (fun h ↦ hu_ne (by rw [hu₀, hu₁]; exact congrArg Sum.inl h))
            (fun h ↦ hw_ne (by rw [hw₀, hw₁]; exact congrArg Sum.inr h)) h00 h01 h10 h11
  | inr l₀ =>
    cases hw₀ : w₀ with
    | inr _ => rw [hu₀, hw₀] at h00; exact h00
    | inl p₀ =>
      cases hw₁ : w₁ with
      | inr _ => rw [hu₀, hw₁] at h01; exact h01
      | inl p₁ =>
        cases hu₁ : u₁ with
        | inl _ => rw [hu₁, hw₀] at h10; exact h10
        | inr l₁ =>
          rw [hu₀, hw₀] at h00; rw [hu₀, hw₁] at h01
          rw [hu₁, hw₀] at h10; rw [hu₁, hw₁] at h11
          exact hsolve p₀.1 p₀.2 p₁.1 p₁.2 l₀.1 l₀.2 l₁.1 l₁.2
            (fun h ↦ hw_ne (by rw [hw₀, hw₁]; exact congrArg Sum.inl h))
            (fun h ↦ hu_ne (by rw [hu₀, hu₁]; exact congrArg Sum.inr h)) h00 h10 h01 h11

/-- The affine-plane incidence graph over `ZMod q` (`q > 0`) has exactly `q ^ 3` edges. -/
private theorem card_edgeFinset_affinePlaneGraph (q : ℕ) [NeZero q]
    [DecidableRel (affinePlaneGraph q).Adj] :
    (affinePlaneGraph q).edgeFinset.card = q ^ 3 := by
  have hbij :
      (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).card =
        (affinePlaneGraph q).edgeFinset.card := by
    refine Finset.card_bij
      (fun (t : ZMod q × ZMod q × ZMod q) _ ↦
        s(Sum.inl (t.1, t.2.1 * t.1 + t.2.2), Sum.inr (t.2.1, t.2.2))) ?_ ?_ ?_
    · intro t _
      rw [SimpleGraph.mem_edgeFinset]
      rfl
    · intro t₁ _ t₂ _ hEq
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
        and_false, or_false] at hEq
      exact Prod.ext hEq.1.1 (Prod.ext hEq.2.1 hEq.2.2)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | inl p =>
          cases v with
          | inl _ => exact False.elim he
          | inr l =>
            refine ⟨(p.1, l.1, l.2), Finset.mem_univ _, ?_⟩
            dsimp only
            have hp : p.2 = l.1 * p.1 + l.2 := he
            rw [← hp]
        | inr l =>
          cases v with
          | inr _ => exact False.elim he
          | inl p =>
            refine ⟨(p.1, l.1, l.2), Finset.mem_univ _, ?_⟩
            dsimp only
            have hp : p.2 = l.1 * p.1 + l.2 := he
            rw [← hp, Sym2.eq_swap]
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

/-- Non-vacuity witness for the $K_{s,t}$-free long-cycle corollary (`s = 2, t = 2, α = 1 / 3`):
for every `n₀ : ℕ` and threshold constant `K : ℝ`, the affine-plane incidence graph over a
sufficiently large prime field `ZMod q` has order `2 * q ^ 2 ≥ n₀`, is $K_{2,2}$-free, has
`q ^ 3 ≥ (1 / 3) * |V| ^ (3 / 2)` edges, and admits a strictly interior percolation probability
`p ∈ (0, 1)` with `p ≥ K / |V| ^ (1 / 2)`. -/
theorem exists_kstFree_corollary_witness (n₀ : ℕ) (K : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : unitInterval),
      n₀ ≤ Fintype.card V ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free G ∧
      (1 / 3 : ℝ) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (2 : ℝ)) ≤ (G.edgeFinset.card : ℝ) ∧
      K / (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) ≤ (p : ℝ) ∧
      0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  classical
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max n₀ (max 2 ⌈2 * max K 1⌉₊))
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hq_ne0 : NeZero q := ⟨hq_prime.ne_zero⟩
  have hq_ge_n₀ : n₀ ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq_ge2 : 2 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge
  have hq_ge_K : ⌈2 * max K 1⌉₊ ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge
  let V : Type := (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)
  let G : SimpleGraph V := affinePlaneGraph q
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hcardV : Fintype.card V = 2 * q ^ 2 := by
    simp [V, Fintype.card_sum, Fintype.card_prod, ZMod.card]
    ring
  have hn₀_le : n₀ ≤ Fintype.card V := by
    rw [hcardV]
    have hq_le_sq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
    omega
  have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := affinePlaneGraph_free_K22 q
  have hedge : (1 / 3 : ℝ) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (2 : ℝ)) ≤
      (G.edgeFinset.card : ℝ) := by
    rw [hcardV, card_edgeFinset_affinePlaneGraph q]
    have hexp_eq : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [hexp_eq]
    have hsq : (((2 * q ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 * (q : ℝ) ^ 3) ^ 2 := by
      rw [← Real.rpow_natCast (((2 * q ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      have hq6 : 0 ≤ (q : ℝ) ^ 6 := by positivity
      nlinarith [show (2 * (q : ℝ) ^ 2) ^ 3 = 8 * (q : ℝ) ^ 6 by ring,
        show (3 * (q : ℝ) ^ 3) ^ 2 = 9 * (q : ℝ) ^ 6 by ring]
    have hle : ((2 * q ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (q : ℝ) ^ 3 :=
      le_of_sq_le_sq hsq (by positivity)
    push_cast at hle ⊢
    linarith
  have hp_lb : K / (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ)) ≤ (p : ℝ) := by
    rw [hcardV]
    have hexp_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hexp_eq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_le_sqrt : (q : ℝ) ≤ ((2 * q ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (q : ℝ) ^ 2 ≤ ((2 * q ^ 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith [sq_nonneg (q : ℝ)]
      have h2 := Real.rpow_le_rpow (sq_nonneg (q : ℝ)) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul (le_of_lt hq_pos)] at h2
      norm_num at h2
      push_cast
      exact h2
    have hden_pos : 0 < ((2 * q ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := lt_of_lt_of_le hq_pos hq_le_sqrt
    have h2K_le : 2 * K ≤ (q : ℝ) := by
      have h1 : 2 * max K 1 ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq_ge_K)
      linarith [le_max_left K 1]
    dsimp [p]
    rw [div_le_iff₀ hden_pos]
    linarith
  exact ⟨V, inferInstance, G, inferInstance, p, hn₀_le, hfree, hedge, hp_lb,
    by norm_num, by norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_11495
