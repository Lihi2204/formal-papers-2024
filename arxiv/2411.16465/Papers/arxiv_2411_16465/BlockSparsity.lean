module

/- Source paper attribution (adapted work):
   Adapted from: Raphael Steiner, "Fractional chromatic number vs. Hall ratio",
   arXiv:2411.16465 (v1), https://arxiv.org/abs/2411.16465 (Combinatorica,
   https://doi.org/10.1007/s00493-025-00164-0). Copyright (c) 2024 Raphael Steiner,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2411_16465.RandomBlockGraph

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Block Parameters and High-Probability Sparsity for the Unbalanced Block Random Graph

This module formalizes the block parameter definitions, asymptotic growth estimates, and
high-probability sparsity claim (Claim 4.2) of Raphael Steiner, *Fractional chromatic number vs.
Hall ratio* (`arXiv:2411.16465v1`, Section 4), together with $2$-degeneracy and $4$-coloring
helpers.

## Main declarations

- **Block parameters and sparsity**: `Papers.arxiv_2411_16465.secFourNumBlocks`,
  `Papers.arxiv_2411_16465.secFourNumBlocks_def`, `Papers.arxiv_2411_16465.secFourEps`,
  `Papers.arxiv_2411_16465.secFourEps_def`, `Papers.arxiv_2411_16465.secFourBlockSizes`,
  `Papers.arxiv_2411_16465.secFourBlockSizes_def`, `Papers.arxiv_2411_16465.secFourNextBlockSize`,
  `Papers.arxiv_2411_16465.secFourNextBlockSize_def`,
  `Papers.arxiv_2411_16465.secFourNextBlockSize_of_lt`,
  `Papers.arxiv_2411_16465.secFourNextBlockSize_of_ge`,
  `Papers.arxiv_2411_16465.HasSecFourSparsity`, and
  `Papers.arxiv_2411_16465.hasSecFourSparsity_def`.
- **Probabilistic sparsity**: `tendsto_blockRandomMeasure_hasSecFourSparsity`.

## Source correspondence

- `arXiv:2411.16465v1`, Section 4:
  - Claim 4.2: `Papers.arxiv_2411_16465.HasSecFourSparsity`,
    `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_hasSecFourSparsity`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16465

open Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset Topology

/-! ### 1. Section 4 Parameter Definitions and Sparsity Predicate -/

section Parameters

/-- Number of vertex blocks $k(n) = \lfloor \frac{1}{3} \log_4(\log n) \rfloor$ in the rapidly
decreasing block random graph construction. -/
noncomputable def secFourNumBlocks (n : ℕ) : ℕ :=
  Nat.floor (Real.logb 4 (Real.log (n : ℝ)) / 3)

/-- Definitional expansion of `secFourNumBlocks`. -/
theorem secFourNumBlocks_def (n : ℕ) :
    secFourNumBlocks n = Nat.floor (Real.logb 4 (Real.log (n : ℝ)) / 3) := by rfl

/-- Decay parameter $\varepsilon(n) = 1 / \sqrt{\log n}$ governing the block exponents. -/
noncomputable def secFourEps (n : ℕ) : ℝ :=
  1 / Real.sqrt (Real.log (n : ℝ))

/-- Definitional expansion of `secFourEps`. -/
theorem secFourEps_def (n : ℕ) :
    secFourEps n = 1 / Real.sqrt (Real.log (n : ℝ)) := by rfl

/-- Target size $\lfloor n^{1 - 4^{i+1} \varepsilon(n)} \rfloor$ of the $i$-th block
(`0`-indexed, corresponding to $1$-based index $i + 1$). -/
noncomputable def secFourBlockSizes (n : ℕ) (i : Fin (secFourNumBlocks n)) : ℕ :=
  Nat.floor ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n))

/-- Definitional expansion of `secFourBlockSizes`. -/
theorem secFourBlockSizes_def (n : ℕ) (i : Fin (secFourNumBlocks n)) :
    secFourBlockSizes n i =
      Nat.floor ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) := by rfl

/-- Size of the $(i + 1)$-st block when `i.1 + 1 < secFourNumBlocks n`, and `0` at the last
index (`B_{k+1} = ∅`). -/
noncomputable def secFourNextBlockSize (n : ℕ) (i : Fin (secFourNumBlocks n)) : ℕ :=
  if h : i.1 + 1 < secFourNumBlocks n then secFourBlockSizes n ⟨i.1 + 1, h⟩ else 0

/-- Definitional expansion of `secFourNextBlockSize`. -/
theorem secFourNextBlockSize_def (n : ℕ) (i : Fin (secFourNumBlocks n)) :
    secFourNextBlockSize n i =
      if h : i.1 + 1 < secFourNumBlocks n then secFourBlockSizes n ⟨i.1 + 1, h⟩ else 0 := by rfl

/-- Evaluation of `secFourNextBlockSize` when `i.1 + 1 < secFourNumBlocks n`. -/
@[simp]
theorem secFourNextBlockSize_of_lt {n : ℕ} {i : Fin (secFourNumBlocks n)}
    (h : i.1 + 1 < secFourNumBlocks n) :
    secFourNextBlockSize n i = secFourBlockSizes n ⟨i.1 + 1, h⟩ := by
  rw [secFourNextBlockSize_def, dite_eq_left h]

/-- Evaluation of `secFourNextBlockSize` at the final block index. -/
@[simp]
theorem secFourNextBlockSize_of_ge {n : ℕ} {i : Fin (secFourNumBlocks n)}
    (h : ¬ i.1 + 1 < secFourNumBlocks n) :
    secFourNextBlockSize n i = 0 := by
  rw [secFourNextBlockSize_def, dite_eq_right h]

/-- Sparsity property for a graph `G` on `↥(blockUnion B)`:
(1) for every `i`, no nonempty subgraph `H` on earlier blocks (`blockIndex < i`) of size at most
`k ^ 5 * secFourBlockSizes n i` satisfies `(3 / 2) * |V(H)| ≤ |E(H)|`; and
(2) for every `i`, at most `k ^ 4 * secFourNextBlockSize n i` edges of `G` have both endpoints in
later blocks (`i < blockIndex`). -/
def HasSecFourSparsity {α : Type*} {n : ℕ} (B : Fin (secFourNumBlocks n) → Finset α)
    (hdisj : Pairwise (Disjoint on B)) (G : SimpleGraph ↥(blockUnion B)) : Prop :=
  (∀ i : Fin (secFourNumBlocks n),
    ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
      H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u < i} ∧
      (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)) ∧
  (∀ i : Fin (secFourNumBlocks n),
    ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ) ≤
      ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ))

/-- Definitional expansion of `HasSecFourSparsity`. -/
theorem hasSecFourSparsity_def {α : Type*} {n : ℕ} (B : Fin (secFourNumBlocks n) → Finset α)
    (hdisj : Pairwise (Disjoint on B)) (G : SimpleGraph ↥(blockUnion B)) :
    HasSecFourSparsity B hdisj G =
      ((∀ i : Fin (secFourNumBlocks n),
        ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
          H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
          H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u < i} ∧
          (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)) ∧
      (∀ i : Fin (secFourNumBlocks n),
        ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ) ≤
          ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ))) := by rfl

end Parameters

/-! ### 2. Asymptotic Growth and Size Estimates for Section 4 Blocks -/

section Asymptotics

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

/-- As `n → ∞`, `secFourNumBlocks n` tends to `+∞`. -/
theorem tendsto_secFourNumBlocks_atTop :
    Filter.Tendsto secFourNumBlocks Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.logb 4 (Real.log (n : ℝ)) / 3)
      Filter.atTop Filter.atTop := by
    have hmul := tendsto_log_log_natCast_atTop.const_mul_atTop
      (by positivity : 0 < (3 * Real.log 4)⁻¹)
    refine hmul.congr fun n ↦ ?_
    rw [Real.logb]; ring
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hdiv (M : ℝ)
  exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

/-- For any positive constant `c > 0` and threshold `M`, eventually `(secFourNumBlocks n : ℝ) * c`
is at least `M`. -/
theorem eventually_secFourNumBlocks_mul_ge {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ (secFourNumBlocks n : ℝ) * c := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, M / c ≤ (secFourNumBlocks n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_secFourNumBlocks_atTop).eventually
      (Filter.eventually_ge_atTop (M / c))
  filter_upwards [h1] with n hn
  exact (div_le_iff₀ hc).mp hn

private lemma rpow_four_pow_mul_eps_le {n : ℕ} (hL : 1 ≤ Real.log (n : ℝ))
    (i : Fin (secFourNumBlocks n)) :
    (4 : ℝ) ^ (i.1 + 1) * secFourEps n ≤ (Real.log (n : ℝ)) ^ (-(1 / 6 : ℝ)) := by
  set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith
  have hk_le : (secFourNumBlocks n : ℝ) ≤ Real.logb 4 L / 3 :=
    Nat.floor_le (div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 4) hL) (by norm_num))
  have hi_le : (i.1 + 1 : ℝ) ≤ Real.logb 4 L / 3 :=
    (by exact_mod_cast i.2 : (i.1 + 1 : ℝ) ≤ (secFourNumBlocks n : ℝ)).trans hk_le
  have h4_le : (4 : ℝ) ^ (i.1 + 1) ≤ L ^ (1 / 3 : ℝ) := by
    calc
      (4 : ℝ) ^ (i.1 + 1) = (4 : ℝ) ^ ((i.1 + 1 : ℝ)) := by norm_cast
      _ ≤ (4 : ℝ) ^ (Real.logb 4 L / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hi_le
      _ = ((4 : ℝ) ^ Real.logb 4 L) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), div_eq_mul_inv, one_div]
      _ = L ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hL_pos]
  have heps_eq : secFourEps n = L ^ (-(1 / 2 : ℝ)) := by
    rw [secFourEps_def, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL_pos.le]
  calc
    (4 : ℝ) ^ (i.1 + 1) * secFourEps n
        ≤ L ^ (1 / 3 : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
          rw [heps_eq]; exact mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hL_pos.le _)
    _ = L ^ (1 / 3 + -(1 / 2 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
    _ = L ^ (-(1 / 6 : ℝ)) := by norm_num

private lemma rpow_neg_six_le_half_of_log_ge {L : ℝ} (hL : 64 ≤ L) :
    L ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
  have hL_pos : 0 < L := by linarith
  have h2_le : (2 : ℝ) ≤ L ^ (1 / 6 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
  calc
    L ^ (-(1 / 6 : ℝ)) = (L ^ (1 / 6 : ℝ))⁻¹ := by rw [← Real.rpow_neg hL_pos.le]
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2_le
    _ = 1 / 2 := by norm_num

private lemma exp_four_sqrt_ge_sq {L : ℝ} (hL : 0 ≤ L) :
    L ^ 2 ≤ Real.exp (4 * Real.sqrt L) := by
  have hterm := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt L) 5
  have hsingle : (4 * Real.sqrt L) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (4 * Real.sqrt L) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (4 * Real.sqrt L) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 4 < 5))).trans hterm
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have hpow4 : (4 * Real.sqrt L) ^ 4 = 256 * L ^ 2 := by
    calc
      (4 * Real.sqrt L) ^ 4 = 256 * (Real.sqrt L ^ 2) ^ 2 := by ring
      _ = 256 * L ^ 2 := by rw [hsq]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hpow4, hfac] at hsingle
  linarith [show (0 : ℝ) ≤ L ^ 2 by positivity]

private lemma pow_five_add_le_exp_half {x : ℝ} (hx : 100000 ≤ x) :
    x ^ 5 + x + 10 ≤ Real.exp (x / 2) := by
  have hterm := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x / 2) 7
  have hsingle : (x / 2) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp (x / 2) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (x / 2) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 6 < 7))).trans hterm
  have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at hsingle
  have hx5_pos : 0 < x ^ 5 := pow_pos (by linarith) 5
  have h2_le : (2 : ℝ) ≤ x / 46080 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have h6_ge : 2 * x ^ 5 ≤ (x / 2) ^ 6 / 720 := by
    calc
      2 * x ^ 5 ≤ (x / 46080) * x ^ 5 := mul_le_mul_of_nonneg_right h2_le hx5_pos.le
      _ = (x / 2) ^ 6 / 720 := by ring
  have hsq_le : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 5)
  have hlin : x + 10 ≤ x ^ 5 := by nlinarith
  linarith

/-- The target block sizes `secFourBlockSizes n` are antitone in the block index. -/
theorem antitone_secFourBlockSizes (n : ℕ) : Antitone (secFourBlockSizes n) := by
  intro i j hij
  rw [secFourBlockSizes_def, secFourBlockSizes_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · exfalso
    have hk0 : secFourNumBlocks 0 = 0 := by
      rw [secFourNumBlocks_def, Nat.cast_zero, Real.log_zero, Real.logb, Real.log_zero,
        zero_div, zero_div, Nat.floor_zero]
    exact Nat.not_lt_zero i.1 (by simpa [hk0] using i.2)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have heps : 0 ≤ secFourEps n := by rw [secFourEps_def]; positivity
    have hpow : (4 : ℝ) ^ (i.1 + 1) ≤ (4 : ℝ) ^ (j.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1)
    have hexp : 1 - (4 : ℝ) ^ (j.1 + 1) * secFourEps n ≤
        1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n := by nlinarith
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hexp)

/-- The block count `secFourNumBlocks n` is bounded above by `Real.log (n : ℝ)`. -/
theorem secFourNumBlocks_le_log (n : ℕ) :
    (secFourNumBlocks n : ℝ) ≤ Real.log (n : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  have hL_nonneg : 0 ≤ L := Real.log_natCast_nonneg n
  by_cases hL1 : L ≤ 1
  · have hlogb_nonpos : Real.logb 4 L / 3 ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hL_nonneg hL1)
          (Real.log_nonneg (by norm_num))) (by norm_num)
    rw [secFourNumBlocks_def, Nat.floor_of_nonpos hlogb_nonpos, Nat.cast_zero]
    exact hL_nonneg
  · push Not at hL1
    have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hk_le : (secFourNumBlocks n : ℝ) ≤ Real.logb 4 L / 3 :=
      Nat.floor_le (div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 4) hL1.le) (by norm_num))
    have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hdiv_le : Real.logb 4 L / 3 ≤ L := by
      rw [Real.logb]
      calc
        Real.log L / Real.log 4 / 3 ≤ Real.log L / 1 / 3 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (Real.log_nonneg hL1.le) zero_lt_one hlog4) (by norm_num)
        _ ≤ Real.log L := by linarith [Real.log_nonneg hL1.le]
        _ ≤ L := hlogL_le
    exact hk_le.trans hdiv_le

/-- Key asymptotic parameter inequalities satisfied by `secFourNumBlocks n` and
`secFourBlockSizes n` for sufficiently large `n`. -/
structure SecFourParamBounds (n : ℕ) : Prop where
  /-- At least three blocks are present. -/
  numBlocks_ge_three : 3 ≤ secFourNumBlocks n
  /-- Block sizes are nonincreasing in the block index. -/
  antitone_sizes : Antitone (secFourBlockSizes n)
  /-- Each block has size at least `secFourNumBlocks n`. -/
  size_ge_numBlocks : ∀ i : Fin (secFourNumBlocks n), secFourNumBlocks n ≤ secFourBlockSizes n i
  /-- The total number of vertices across all blocks is at most `n`. -/
  sum_sizes_le : ∑ i : Fin (secFourNumBlocks n), secFourBlockSizes n i ≤ n
  /-- Each block size is at least `9 / 10` of its continuous power target. -/
  size_ge_nine_tenths : ∀ i : Fin (secFourNumBlocks n),
    (9 / 10 : ℝ) * (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) ≤
      (secFourBlockSizes n i : ℝ)
  /-- Each block size is at most its continuous power target. -/
  size_le_rpow : ∀ i : Fin (secFourNumBlocks n),
    (secFourBlockSizes n i : ℝ) ≤ (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)
  /-- Each block size is at least `(secFourNumBlocks n) ^ 5`. -/
  numBlocks_pow_five_le : ∀ i : Fin (secFourNumBlocks n),
    ((secFourNumBlocks n) ^ 5 : ℝ) ≤ (secFourBlockSizes n i : ℝ)

/-- Eventually as `n → ∞`, all parameter estimates in `SecFourParamBounds n` hold. -/
theorem eventually_secFourParamBounds :
    ∀ᶠ n : ℕ in Filter.atTop, SecFourParamBounds n := by
  have hlog100k : ∀ᶠ n : ℕ in Filter.atTop, 100000 ≤ Real.log (n : ℝ) :=
    tendsto_log_natCast_atTop.eventually (Filter.eventually_ge_atTop 100000)
  have hk3 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ secFourNumBlocks n :=
    tendsto_secFourNumBlocks_atTop.eventually (Filter.eventually_ge_atTop 3)
  filter_upwards [hlog100k, hk3, Filter.eventually_ge_atTop 1] with n hL hk hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdom : (Real.log (n : ℝ)) ^ 5 + Real.log (n : ℝ) + 10 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (Real.log (n : ℝ)) ^ 5 + Real.log (n : ℝ) + 10 ≤ Real.exp (Real.log (n : ℝ) / 2) :=
        pow_five_add_le_exp_half hL
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hk_le_L : (secFourNumBlocks n : ℝ) ≤ Real.log (n : ℝ) := secFourNumBlocks_le_log n
  have hhalf_le_size : ∀ i : Fin (secFourNumBlocks n),
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) := fun i ↦ by
    have h1 := (rpow_four_pow_mul_eps_le (by linarith) i).trans
      (rpow_neg_six_le_half_of_log_ge (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le h1_le_n (by linarith)
  have hsize_le : ∀ i : Fin (secFourNumBlocks n),
      (secFourBlockSizes n i : ℝ) ≤ (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) := fun i ↦ by
    rw [secFourBlockSizes_def]; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hsize_ge_nine : ∀ i : Fin (secFourNumBlocks n),
      (9 / 10 : ℝ) * (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) ≤
        (secFourBlockSizes n i : ℝ) := fun i ↦ by
    set x : ℝ := (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)
    have hx10 : 10 ≤ x := by
      have : (0 : ℝ) ≤ Real.log (n : ℝ) ^ 5 + Real.log (n : ℝ) := by positivity
      linarith [hhalf_le_size i]
    have hfl := Nat.sub_one_lt_floor x
    rw [secFourBlockSizes_def]; linarith
  have hpow5 : ∀ i : Fin (secFourNumBlocks n),
      ((secFourNumBlocks n) ^ 5 : ℝ) ≤ (secFourBlockSizes n i : ℝ) := fun i ↦ by
    have hk5 : ((secFourNumBlocks n) ^ 5 : ℝ) ≤ Real.log (n : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_L 5
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n))
    rw [secFourBlockSizes_def]
    have : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    linarith [hhalf_le_size i]
  have hge_k : ∀ i : Fin (secFourNumBlocks n),
      secFourNumBlocks n ≤ secFourBlockSizes n i := fun i ↦ by
    have hk1 : (secFourNumBlocks n : ℝ) ≤ ((secFourNumBlocks n) ^ 5 : ℝ) :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ secFourNumBlocks n)) (by omega)
    exact_mod_cast hk1.trans (hpow5 i)
  have hsum_le : ∑ i : Fin (secFourNumBlocks n), secFourBlockSizes n i ≤ n := by
    have hsumR : (∑ i : Fin (secFourNumBlocks n), (secFourBlockSizes n i : ℝ)) ≤ (n : ℝ) := by
      calc
        ∑ i : Fin (secFourNumBlocks n), (secFourBlockSizes n i : ℝ)
            ≤ ∑ _i : Fin (secFourNumBlocks n), (n : ℝ) ^ (1 - 4 * secFourEps n) := by
              refine Finset.sum_le_sum fun i _ ↦ (hsize_le i).trans ?_
              have heps : 0 ≤ secFourEps n := by rw [secFourEps_def]; positivity
              have h4i : (4 : ℝ) ≤ (4 : ℝ) ^ (i.1 + 1) := by
                have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (i.1 + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              exact Real.rpow_le_rpow_of_exponent_le h1_le_n (by nlinarith)
        _ = (secFourNumBlocks n : ℝ) * (n : ℝ) ^ (1 - 4 * secFourEps n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) * ((secFourNumBlocks n : ℝ) * (n : ℝ) ^ (-4 * secFourEps n)) := by
              rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, neg_mul]; ring
        _ ≤ (n : ℝ) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
              have hexp_eq : (n : ℝ) ^ (-4 * secFourEps n) =
                  (Real.exp (4 * Real.sqrt (Real.log (n : ℝ))))⁻¹ := by
                rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1
                rw [secFourEps_def]
                have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
                  Real.sqrt_pos.mpr (by linarith)
                have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
                  Real.sq_sqrt (by linarith)
                calc
                  Real.log (n : ℝ) * (-4 * (1 / Real.sqrt (Real.log (n : ℝ))))
                      = -4 * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ *
                          (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) := by
                        conv_lhs => arg 1; rw [← hsq, sq]
                        rw [one_div]; ring
                  _ = -(4 * Real.sqrt (Real.log (n : ℝ))) := by
                        rw [← mul_assoc _⁻¹ _ _, inv_mul_cancel₀ hsqrt_pos.ne']
                        ring
              rw [hexp_eq, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
              have hL_sq : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
              exact hk_le_L.trans (hL_sq.trans (exp_four_sqrt_ge_sq (by linarith)))
        _ = (n : ℝ) := mul_one _
    exact_mod_cast hsumR
  exact ⟨hk, antitone_secFourBlockSizes n, hge_k, hsum_le, hsize_ge_nine, hsize_le, hpow5⟩

end Asymptotics

/-! ### 3. High-Probability Sparsity of the Block Random Graph (Claim 4.2) -/

section ClaimFourTwo

private lemma exists_subgraph_exact_edges_of_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) {r₀ : ℕ} (hr₀ : r₀ ≤ H.edgeSet.ncard) :
    ∃ H' : G.Subgraph, H'.verts = H.verts ∧ H'.edgeSet.ncard = r₀ := by
  classical
  have hfin : H.edgeSet.Finite := Set.toFinite H.edgeSet
  let E : Finset (Sym2 V) := hfin.toFinset
  have hE_ncard : (E : Set (Sym2 V)).ncard = #E := Set.ncard_coe_finset E
  rw [hfin.coe_toFinset] at hE_ncard
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq (hE_ncard ▸ hr₀)
  let H' : G.Subgraph :=
    { verts := H.verts
      Adj := fun u v ↦ s(u, v) ∈ E₀
      adj_sub := fun hadj ↦
        H.adj_sub (Subgraph.mem_edgeSet.mp (hfin.mem_toFinset.mp (hE₀_sub hadj)))
      edge_vert := fun hadj ↦
        H.edge_vert (Subgraph.mem_edgeSet.mp (hfin.mem_toFinset.mp (hE₀_sub hadj)))
      symm := ⟨fun _ _ hadj ↦ by rwa [Sym2.eq_swap]⟩ }
  have hEdgeSet : H'.edgeSet = (E₀ : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | _ u v => simp [H', Subgraph.mem_edgeSet]
  exact ⟨H', rfl, by rw [hEdgeSet, Set.ncard_coe_finset, hE₀_card]⟩

private lemma sum_Icc_pow_succ (q : ℝ) (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, q ^ (s + 1) =
      (∑ s ∈ Finset.Icc 1 m, q ^ s) + q ^ (m + 1) - q := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hs1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]; ring

private lemma geom_sum_Icc_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, q ^ s ≤ 2 * q := by
  induction M with
  | zero => simp; linarith
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hmul : q * ∑ s ∈ Finset.Icc 1 m, q ^ s ≤ (1 / 2) * (2 * q) :=
      mul_le_mul hqhalf ih (Finset.sum_nonneg fun s _ ↦ pow_nonneg hq0 s) (by norm_num)
    have hshift : q * ∑ s ∈ Finset.Icc 1 m, q ^ s = ∑ s ∈ Finset.Icc 1 m, q ^ (s + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ (pow_succ' q s).symm
    have hcomp := sum_Icc_pow_succ q m
    linarith

private lemma rpow_three_halves_algebra (n s bm : ℝ) (hs : 0 < s) (hbm : 0 < bm) :
    (Real.exp 1 * n / s) * (Real.exp 1 * s / 3 * (1 / bm)) ^ (3 / 2 : ℝ) =
      (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
        (n * s ^ (1 / 2 : ℝ) / bm ^ (3 / 2 : ℝ)) := by
  have he_pow : Real.exp 1 * (Real.exp 1) ^ (3 / 2 : ℝ) = Real.exp 1 ^ (5 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.exp 1)]
    rw [← Real.rpow_add (Real.exp_pos 1)]; norm_num
  have hs_pow : s ^ (3 / 2 : ℝ) / s = s ^ (1 / 2 : ℝ) := by
    rw [div_eq_iff hs.ne']
    conv_rhs => arg 2; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  have h1 : (Real.exp 1 * s / 3 * (1 / bm)) ^ (3 / 2 : ℝ) =
      (Real.exp 1 ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
        (1 / bm ^ (3 / 2 : ℝ)) := by
    have ha : 0 ≤ Real.exp 1 * s := mul_nonneg (Real.exp_pos 1).le hs.le
    have hb : 0 ≤ Real.exp 1 * s / 3 := div_nonneg ha (by norm_num)
    have hc : 0 ≤ 1 / bm := one_div_nonneg.mpr hbm.le
    rw [Real.mul_rpow hb hc, Real.div_rpow ha (by norm_num),
      Real.mul_rpow (Real.exp_pos 1).le hs.le,
      Real.div_rpow zero_le_one hbm.le, Real.one_rpow]
  rw [h1]
  calc
    Real.exp 1 * n / s *
        ((Real.exp 1 ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
          (1 / bm ^ (3 / 2 : ℝ)))
        = (Real.exp 1 * Real.exp 1 ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
          (n * (s ^ (3 / 2 : ℝ) / s) / bm ^ (3 / 2 : ℝ)) := by ring
    _ = (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
          (n * s ^ (1 / 2 : ℝ) / bm ^ (3 / 2 : ℝ)) := by rw [he_pow, hs_pow]

private lemma rpow_sq_seven_halves {y : ℝ} (hy : 0 ≤ y) :
    (y ^ 2) ^ (7 / 2 : ℝ) = y ^ 7 := by
  calc
    (y ^ 2) ^ (7 / 2 : ℝ) = (y ^ (2 : ℝ)) ^ (7 / 2 : ℝ) := by norm_cast
    _ = y ^ ((7 : ℕ) : ℝ) := by rw [← Real.rpow_mul hy]; norm_num
    _ = y ^ 7 := Real.rpow_natCast y 7

private lemma prob_dense_subgraph_fixed_le {α : Type*} {n : ℕ} (hb : SecFourParamBounds n)
    (B : Fin (secFourNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i, #(B i) = secFourBlockSizes n i)
    (i : Fin (secFourNumBlocks n)) {s : ℕ} (hs1 : 1 ≤ s)
    (hs_ub : s ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts.ncard = s ∧
            H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u < i} ∧
            (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} ≤
      (6 * ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
        Real.exp (-2 * Real.sqrt (Real.log (n : ℝ)))) ^ s := by
  by_cases hi0 : i.1 = 0
  · have hempty : {G : SimpleGraph ↥(blockUnion B) |
        ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts.ncard = s ∧
          H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u < i} ∧
          (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro H ⟨u, hu⟩ _ hsub _
      have hlt : blockIndex hdisj u < i := hsub hu
      rw [Fin.lt_def, hi0] at hlt; omega
    rw [hempty, measureReal_empty]
    exact pow_nonneg (by positivity) s
  · let m : Fin (secFourNumBlocks n) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i.1 = m.1 + 1 := by dsimp only [m]; omega
    let U : Set ↥(blockUnion B) := {u : ↥(blockUnion B) | blockIndex hdisj u ≤ m}
    have hU_eq : {u : ↥(blockUnion B) | blockIndex hdisj u < i} = U := by
      ext u; simp only [U, Set.mem_ofPred_eq, Fin.lt_def, Fin.le_def, hi_eq]; omega
    let r₀ : ℕ := (3 * s + 1) / 2
    have hr₀_ge : (3 : ℝ) / 2 * (s : ℝ) ≤ (r₀ : ℝ) := by
      have : (3 : ℝ) * (s : ℝ) ≤ 2 * (r₀ : ℝ) := by
        exact_mod_cast (by dsimp only [r₀]; omega : 3 * s ≤ 2 * r₀)
      linarith
    have hr₀_pos : 1 ≤ r₀ := by dsimp only [r₀]; omega
    have hsub_ev : {G : SimpleGraph ↥(blockUnion B) |
        ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts.ncard = s ∧
          H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u < i} ∧
          (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} ⊆
        {G : SimpleGraph ↥(blockUnion B) |
          ∃ H : G.Subgraph, H.verts ⊆ U ∧ H.verts.ncard = s ∧ H.edgeSet.ncard = r₀} := by
      intro G ⟨H, _, hHv, hHsub, hHe⟩
      rw [hHv] at hHe
      have hr₀_le : r₀ ≤ H.edgeSet.ncard := by
        have : 3 * s ≤ 2 * H.edgeSet.ncard := by
          exact_mod_cast (by linarith : (3 : ℝ) * s ≤ 2 * H.edgeSet.ncard)
        dsimp only [r₀]; omega
      obtain ⟨H', hH'v, hH'e⟩ := exists_subgraph_exact_edges_of_le H hr₀_le
      exact ⟨H', hH'v ▸ hU_eq ▸ hHsub, hH'v ▸ hHv, hH'e⟩
    have hanti : Antitone (fun j : Fin (secFourNumBlocks n) ↦ #(B j)) := by
      intro a b hab; dsimp only; rw [hB a, hB b]; exact hb.antitone_sizes hab
    have hm_pos : 0 < #(B m) := by
      rw [hB m]; exact lt_of_lt_of_le (by omega) (hb.size_ge_numBlocks m)
    have hunion := (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
      (blockRandomMeasure_exists_subgraph_le B hdisj hanti hm_pos (fun _ hu ↦ hu) s r₀)
    have hU_le_n : U.ncard ≤ n := by
      calc
        U.ncard ≤ (Set.univ : Set ↥(blockUnion B)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = Fintype.card ↥(blockUnion B) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = ∑ j, #(B j) := fintypeCard_blockUnion hdisj
        _ = ∑ j, secFourBlockSizes n j := Finset.sum_congr rfl fun j _ ↦ hB j
        _ ≤ n := hb.sum_sizes_le
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hBm_rpos : (0 : ℝ) < (#(B m) : ℝ) := by exact_mod_cast hm_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hbi_le_n : secFourBlockSizes n i ≤ n :=
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hb.sum_sizes_le
      have h1_le : 1 ≤ secFourNumBlocks n ^ 5 * n :=
        hs1.trans (hs_ub.trans (Nat.mul_le_mul_left _ hbi_le_n))
      exact_mod_cast (show 0 < n by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1_le)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by
      have : 2 ≤ n := by
        by_contra hlt
        have hbi1 : secFourBlockSizes n i ≤ 1 :=
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (hb.sum_sizes_le.trans (by omega))
        have := hb.numBlocks_ge_three; have := hb.size_ge_numBlocks i; omega
      exact_mod_cast (by omega : 1 < n))
    have hbin1 : (U.ncard.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s :=
      (nat_choose_le_exp_mul_div_pow hs1).trans (pow_le_pow_left₀ (by positivity) (by gcongr) s)
    have hbin2 : ((s.choose 2).choose r₀ : ℝ) ≤ (Real.exp 1 * (s : ℝ) / 3) ^ r₀ := by
      refine (nat_choose_le_exp_mul_div_pow hr₀_pos).trans (pow_le_pow_left₀ (by positivity) ?_ r₀)
      have hs2 : ((s.choose 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
        have hnat : 2 * s.choose 2 ≤ s * s := by
          rw [Nat.choose_two_right,
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self s))]
          exact Nat.mul_le_mul_left s (Nat.sub_le s 1)
        have hreal : (2 : ℝ) * ((s.choose 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
          have h1 : ((2 * s.choose 2 : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          have h2 : (2 : ℝ) * ((s.choose 2 : ℕ) : ℝ) = ((2 * s.choose 2 : ℕ) : ℝ) := by norm_cast
          have h3 : ((s * s : ℕ) : ℝ) = (s : ℝ) ^ 2 := by rw [Nat.cast_mul, sq]
          linarith
        linarith
      calc
        Real.exp 1 * ((s.choose 2 : ℕ) : ℝ) / (r₀ : ℝ)
            ≤ Real.exp 1 * ((s : ℝ) ^ 2 / 2) / ((3 : ℝ) / 2 * (s : ℝ)) :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) hr₀_ge
        _ = Real.exp 1 * (s : ℝ) / 3 := by field_simp [hs_pos.ne']
    have hbase_le_one : Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ)) ≤ 1 := by
      have hL9 : 9 ≤ Real.log (n : ℝ) := by
        have hL3 : (3 : ℝ) ≤ Real.log (n : ℝ) :=
          (by exact_mod_cast hb.numBlocks_ge_three : (3 : ℝ) ≤ (secFourNumBlocks n : ℝ)).trans
            (secFourNumBlocks_le_log n)
        have h3_le : (3 : ℝ) ≤ Real.logb 4 (Real.log (n : ℝ)) / 3 := by
          have hfl := Nat.floor_le (div_nonneg
            (Real.logb_nonneg (by norm_num : (1 : ℝ) < 4)
              (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ)))
            (by norm_num : (0 : ℝ) ≤ 3))
          rw [← secFourNumBlocks_def] at hfl
          linarith [show (3 : ℝ) ≤ (secFourNumBlocks n : ℝ) from by
            exact_mod_cast hb.numBlocks_ge_three]
        have hlog4_ge1 : 1 ≤ Real.log (4 : ℝ) := by
          calc
            (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        rw [Real.logb] at h3_le
        have h9_div : (9 : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log 4 := by
          linarith [(le_div_iff₀ (by norm_num)).mp h3_le]
        have h9_le : 9 * Real.log 4 ≤ Real.log (Real.log (n : ℝ)) :=
          (le_div_iff₀ (Real.log_pos (by norm_num))).mp h9_div
        have hlogL : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
        have h9_le' : (9 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by nlinarith
        linarith
      have hk5_exp : ((secFourNumBlocks n) ^ 5 : ℝ) *
          Real.exp (-12 * Real.sqrt (Real.log (n : ℝ))) ≤ 9 / 10 := by
        have h2 : (Real.log (n : ℝ) ^ 2) ^ 3 ≤ Real.exp (12 * Real.sqrt (Real.log (n : ℝ))) := by
          calc
            (Real.log (n : ℝ) ^ 2) ^ 3 ≤ (Real.exp (4 * Real.sqrt (Real.log (n : ℝ)))) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (exp_four_sqrt_ge_sq (by linarith)) 3
            _ = Real.exp (12 * Real.sqrt (Real.log (n : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h3 : ((secFourNumBlocks n) ^ 5 : ℝ) ≤ Real.log (n : ℝ) ^ 5 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (secFourNumBlocks_le_log n) 5
        have h4 : 2 * Real.log (n : ℝ) ^ 5 ≤ (Real.log (n : ℝ) ^ 2) ^ 3 := by
          have : (Real.log (n : ℝ) ^ 2) ^ 3 = Real.log (n : ℝ) * Real.log (n : ℝ) ^ 5 := by ring
          rw [this]; nlinarith [show (0 : ℝ) ≤ Real.log (n : ℝ) ^ 5 by positivity]
        rw [show (-12 : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
          -(12 * Real.sqrt (Real.log (n : ℝ))) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        nlinarith [show (0 : ℝ) ≤ Real.log (n : ℝ) ^ 5 by positivity]
      have hs_le_Bm : (s : ℝ) ≤ (#(B m) : ℝ) := by
        have h4pow : (4 : ℝ) ^ (i.1 + 1) = 4 * (4 : ℝ) ^ (m.1 + 1) := by
          rw [hi_eq, show m.1 + 1 + 1 = (m.1 + 1) + 1 by omega, pow_succ']
        have hbi_eq : (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) =
            (n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n) *
              (n : ℝ) ^ (-3 * (4 : ℝ) ^ (m.1 + 1) * secFourEps n) := by
          rw [← Real.rpow_add hn_pos, h4pow]; congr 1; ring
        have htail_le : (n : ℝ) ^ (-3 * (4 : ℝ) ^ (m.1 + 1) * secFourEps n) ≤
            Real.exp (-12 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]
          refine Real.exp_le_exp.mpr ?_
          have heps_nn : 0 ≤ secFourEps n := by rw [secFourEps_def]; positivity
          have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ (m.1 + 1) := by
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have hprod : 12 * secFourEps n ≤ 3 * (4 : ℝ) ^ (m.1 + 1) * secFourEps n := by nlinarith
          have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
          have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
            Real.sq_sqrt hlog_pos.le
          have hid : -12 * secFourEps n * Real.log (n : ℝ) =
              -12 * Real.sqrt (Real.log (n : ℝ)) := by
            rw [secFourEps_def]; field_simp [hsqrt_pos.ne']; linarith
          linarith [mul_le_mul_of_nonneg_right (neg_le_neg hprod) hlog_pos.le]
        have hbi_le : (secFourBlockSizes n i : ℝ) ≤
            (10 / 9 : ℝ) * (secFourBlockSizes n m : ℝ) *
              Real.exp (-12 * Real.sqrt (Real.log (n : ℝ))) := by
          calc
            (secFourBlockSizes n i : ℝ)
                ≤ (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) := hb.size_le_rpow i
            _ = (n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n) *
                  (n : ℝ) ^ (-3 * (4 : ℝ) ^ (m.1 + 1) * secFourEps n) := hbi_eq
            _ ≤ ((10 / 9 : ℝ) * (secFourBlockSizes n m : ℝ)) *
                  Real.exp (-12 * Real.sqrt (Real.log (n : ℝ))) :=
                mul_le_mul (by linarith [hb.size_ge_nine_tenths m]) htail_le
                  (Real.rpow_nonneg hn_pos.le _) (by positivity)
        rw [hB m]
        calc
          (s : ℝ) ≤ ((secFourNumBlocks n) ^ 5 : ℝ) * (secFourBlockSizes n i : ℝ) := by
            exact_mod_cast hs_ub
          _ ≤ ((secFourNumBlocks n) ^ 5 : ℝ) * ((10 / 9 : ℝ) * (secFourBlockSizes n m : ℝ) *
                Real.exp (-12 * Real.sqrt (Real.log (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hbi_le (by positivity)
          _ = (10 / 9 : ℝ) * (((secFourNumBlocks n) ^ 5 : ℝ) *
                Real.exp (-12 * Real.sqrt (Real.log (n : ℝ)))) * (secFourBlockSizes n m : ℝ) := by
              ring
          _ ≤ (10 / 9 : ℝ) * (9 / 10 : ℝ) * (secFourBlockSizes n m : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk5_exp (by norm_num)) (Nat.cast_nonneg _)
          _ = (secFourBlockSizes n m : ℝ) := by ring
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))
            ≤ (3 * (#(B m) : ℝ) / 3) * (1 / (#(B m) : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
                (one_div_nonneg.mpr hBm_rpos.le)
        _ = 1 := by
          rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), mul_one_div_cancel hBm_rpos.ne']
    have hb_pos : 0 < Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ)) :=
      mul_pos (div_pos (mul_pos (Real.exp_pos 1) hs_pos) (by norm_num))
        (one_div_pos.mpr hBm_rpos)
    have hb_nn : 0 ≤ Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ)) := hb_pos.le
    have hpow_r₀ : (Real.exp 1 * (s : ℝ) / 3) ^ r₀ * (1 / (#(B m) : ℝ)) ^ r₀ ≤
        (Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))) ^ ((3 / 2 : ℝ) * (s : ℝ)) := by
      rw [← mul_pow]
      exact (Real.rpow_natCast _ r₀).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hb_pos hbase_le_one hr₀_ge)
    have hsplit_s : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        (Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))) ^ ((3 / 2 : ℝ) * (s : ℝ)) =
        ((Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
          ((n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) / (#(B m) : ℝ) ^ (3 / 2 : ℝ))) ^ s := by
      have hrpow_s : (Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))) ^ ((3 / 2 : ℝ) * (s : ℝ)) =
          ((Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))) ^ (3 / 2 : ℝ)) ^ s := by
        rw [Real.rpow_mul hb_nn, Real.rpow_natCast]
      rw [hrpow_s, ← mul_pow,
        rpow_three_halves_algebra (n : ℝ) (s : ℝ) (#(B m) : ℝ) hs_pos hBm_rpos]
    have hcore : (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
        ((n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) / (#(B m) : ℝ) ^ (3 / 2 : ℝ)) ≤
        6 * ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by
      have hs_rpow : (s : ℝ) ^ (1 / 2 : ℝ) ≤
          (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
            ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) := by
        have hs_le' : (s : ℝ) ≤ (secFourNumBlocks n : ℝ) ^ (5 : ℝ) *
            (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) := by
          calc
            (s : ℝ) ≤ ((secFourNumBlocks n) ^ 5 : ℝ) * (secFourBlockSizes n i : ℝ) := by
              exact_mod_cast hs_ub
            _ ≤ ((secFourNumBlocks n) ^ 5 : ℝ) *
                (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) :=
                mul_le_mul_of_nonneg_left (hb.size_le_rpow i) (by positivity)
            _ = (secFourNumBlocks n : ℝ) ^ (5 : ℝ) *
                (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) := by norm_cast
        calc
          (s : ℝ) ^ (1 / 2 : ℝ) ≤ ((secFourNumBlocks n : ℝ) ^ (5 : ℝ) *
              (n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hs_le' (by norm_num)
          _ = ((secFourNumBlocks n : ℝ) ^ (5 : ℝ)) ^ (1 / 2 : ℝ) *
              ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _)
          _ = (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
              ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hBm_rpow : (9 / 10 : ℝ) ^ (3 / 2 : ℝ) *
          ((n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n)) ^ (3 / 2 : ℝ) ≤
          (#(B m) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hB m, ← Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _)]
        exact Real.rpow_le_rpow (by positivity) (hb.size_ge_nine_tenths m) (by norm_num)
      have hBm_lb_pos : 0 < (9 / 10 : ℝ) ^ (3 / 2 : ℝ) *
          ((n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n)) ^ (3 / 2 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn_pos _) _)
      have hn_comb : (n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) /
          ((n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n)) ^ (3 / 2 : ℝ) ≤
          Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by
        rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
        have hexp_simp : 1 + (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n) * (1 / 2 : ℝ) -
            (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n) * (3 / 2 : ℝ) =
            -(1 / 2 : ℝ) * (4 : ℝ) ^ (m.1 + 1) * secFourEps n := by
          have h4pow : (4 : ℝ) ^ (i.1 + 1) = 4 * (4 : ℝ) ^ (m.1 + 1) := by
            rw [hi_eq, show m.1 + 1 + 1 = (m.1 + 1) + 1 by omega, pow_succ']
          rw [h4pow]; ring
        rw [hexp_simp, Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have heps_nn : 0 ≤ secFourEps n := by rw [secFourEps_def]; positivity
        have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ (m.1 + 1) := by
          have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hprod : 2 * secFourEps n ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ (m.1 + 1) * secFourEps n := by
          nlinarith
        have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
        have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
          Real.sq_sqrt hlog_pos.le
        have hid : -2 * secFourEps n * Real.log (n : ℝ) =
            -2 * Real.sqrt (Real.log (n : ℝ)) := by
          rw [secFourEps_def]; field_simp [hsqrt_pos.ne']; linarith
        linarith [mul_le_mul_of_nonneg_right (neg_le_neg hprod) hlog_pos.le]
      have hconst_le : Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) /
          (9 / 10 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
        have he_pow_le : Real.exp 1 ^ (5 / 2 : ℝ) ≤ (3 : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by norm_num)
        have h3_div : (3 : ℝ) ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) = 3 := by
          rw [← Real.rpow_sub (by norm_num)]; norm_num
        have h910_ge : (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
          calc
            (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
        calc
          Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) / (9 / 10 : ℝ) ^ (3 / 2 : ℝ)
              ≤ (3 : ℝ) ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) :=
                div_le_div₀ (div_nonneg (Real.rpow_nonneg (by norm_num) _) h3_pos.le)
                  (div_le_div_of_nonneg_right he_pow_le h3_pos.le) (by norm_num) h910_ge
          _ = 6 := by rw [h3_div]; norm_num
      have hnum_le : (n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) ≤
          (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
            ((n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ)) := by
        calc
          (n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
              ≤ (n : ℝ) * ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
                  ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_rpow hn_pos.le
          _ = (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
                ((n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ)) := by
              ring
      have hfront_nn : 0 ≤ Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) :=
        div_nonneg (Real.rpow_nonneg (Real.exp_pos 1).le _) (Real.rpow_nonneg (by norm_num) _)
      have hk5_nn : 0 ≤ (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hrhs_num_nn : 0 ≤ (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
          ((n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ)) :=
        mul_nonneg hk5_nn (mul_nonneg hn_pos.le (Real.rpow_nonneg (Real.rpow_nonneg hn_pos.le _) _))
      calc
        (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
            ((n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) / (#(B m) : ℝ) ^ (3 / 2 : ℝ))
            ≤ (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
              (((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
                ((n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ))) /
                ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) *
                  ((n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n)) ^ (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ hrhs_num_nn hnum_le hBm_lb_pos hBm_rpow) hfront_nn
        _ = (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) / (9 / 10 : ℝ) ^ (3 / 2 : ℝ)) *
              ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
              ((n : ℝ) * ((n : ℝ) ^ (1 - (4 : ℝ) ^ (i.1 + 1) * secFourEps n)) ^ (1 / 2 : ℝ) /
                ((n : ℝ) ^ (1 - (4 : ℝ) ^ (m.1 + 1) * secFourEps n)) ^ (3 / 2 : ℝ)) := by ring
        _ ≤ 6 * ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
              Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hconst_le hk5_nn) hn_comb
              (div_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg (Real.rpow_nonneg hn_pos.le _) _))
                (Real.rpow_nonneg (Real.rpow_nonneg hn_pos.le _) _))
              (mul_nonneg (by norm_num) hk5_nn)
    have hstep1 : (U.ncard.choose s : ℝ) * ((s.choose 2).choose r₀ : ℝ) * (1 / (#(B m) : ℝ)) ^ r₀ ≤
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          ((Real.exp 1 * (s : ℝ) / 3) ^ r₀ * (1 / (#(B m) : ℝ)) ^ r₀) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hbin1 hbin2 (Nat.cast_nonneg _) (pow_nonneg (by positivity) s))
        (pow_nonneg (one_div_nonneg.mpr hBm_rpos.le) r₀)
    have hstep2 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        ((Real.exp 1 * (s : ℝ) / 3) ^ r₀ * (1 / (#(B m) : ℝ)) ^ r₀) ≤
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          (Real.exp 1 * (s : ℝ) / 3 * (1 / (#(B m) : ℝ))) ^ ((3 / 2 : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_r₀
        (pow_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le hn_pos.le) hs_pos.le) s)
    have hcore_nn : 0 ≤ (Real.exp 1 ^ (5 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) *
        ((n : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) / (#(B m) : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (Real.exp_pos 1).le _)
        (Real.rpow_nonneg (by norm_num) _))
        (div_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hs_pos.le _))
          (Real.rpow_nonneg hBm_rpos.le _))
    have hpow_core := pow_le_pow_left₀ hcore_nn hcore s
    rw [← hsplit_s] at hpow_core
    exact hunion.trans (hstep1.trans (hstep2.trans hpow_core))

private lemma tendsto_dense_subgraph_error_zero :
    Filter.Tendsto (fun n : ℕ ↦ 12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) *
      Real.exp (-2 * Real.sqrt (Real.log (n : ℝ)))) Filter.atTop (𝓝 0) := by
  have htend_y :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_natCast_atTop
  have hinv_tend : Filter.Tendsto (fun n : ℕ ↦
      12 * ((40320 / 256 : ℝ) * (Real.sqrt (Real.log (n : ℝ)))⁻¹)) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using Filter.Tendsto.const_mul (12 : ℝ)
      ((tendsto_inv_atTop_zero.comp htend_y).const_mul (40320 / 256 : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hinv_tend
  filter_upwards [tendsto_log_natCast_atTop.eventually (Filter.eventually_ge_atTop 1)] with n hL
  set y : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hk_le : (secFourNumBlocks n : ℝ) ≤ y ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; exact secFourNumBlocks_le_log n
  have hk_rpow : (secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ) ≤ y ^ 7 :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le (by norm_num)).trans_eq
      (rpow_sq_seven_halves hy_pos.le)
  have hexp_ge : (256 / 40320 : ℝ) * y ^ 8 ≤ Real.exp (2 * y) := by
    have hterm := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * y) 9
    have hsingle : (2 * y) ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp (2 * y) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (2 * y) ^ i / (Nat.factorial i : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 8 < 9))).trans hterm
    have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac] at hsingle
    linarith [show (2 * y) ^ 8 / 40320 = (256 / 40320 : ℝ) * y ^ 8 by ring]
  have hexp_inv : Real.exp (-2 * y) ≤ (40320 / 256 : ℝ) * (y ^ 8)⁻¹ := by
    rw [show -2 * y = -(2 * y) by ring, Real.exp_neg]
    calc
      (Real.exp (2 * y))⁻¹ ≤ ((256 / 40320 : ℝ) * y ^ 8)⁻¹ := inv_anti₀ (by positivity) hexp_ge
      _ = (40320 / 256 : ℝ) * (y ^ 8)⁻¹ := by ring
  have hy7_inv :
      y ^ 7 * ((40320 / 256 : ℝ) * (y ^ 8)⁻¹) = (40320 / 256 : ℝ) * y⁻¹ := by
    have : y ^ 8 = y ^ 7 * y := by ring
    rw [this]; field_simp [hy_pos.ne']
  calc
    12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) * Real.exp (-2 * y)
        ≤ 12 * y ^ 7 * ((40320 / 256 : ℝ) * (y ^ 8)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_rpow (by norm_num)) hexp_inv
            (Real.exp_pos _).le (by positivity)
    _ = 12 * (y ^ 7 * ((40320 / 256 : ℝ) * (y ^ 8)⁻¹)) := by ring
    _ = 12 * ((40320 / 256 : ℝ) * y⁻¹) := by rw [hy7_inv]

private lemma tendsto_prob_bad_dense_zero
    (B : ∀ n : ℕ, Fin (secFourNumBlocks n) → Finset ℕ)
    (hdisj : ∀ n : ℕ, Pairwise (Disjoint on B n))
    (hB : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, #(B n i) = secFourBlockSizes n i) :
    Filter.Tendsto (fun n : ℕ ↦ (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
            H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
            H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
            (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)})
      Filter.atTop (𝓝 0) := by
  have hq_small : ∀ᶠ n : ℕ in Filter.atTop,
      12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) *
        Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) ≤ 1 :=
    tendsto_dense_subgraph_error_zero.eventually (eventually_le_nhds (by norm_num))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    tendsto_dense_subgraph_error_zero
  filter_upwards [eventually_secFourParamBounds, hB, hq_small] with n hb hBn hq1
  let q : ℝ := 6 * ((secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
    Real.exp (-2 * Real.sqrt (Real.log (n : ℝ)))
  have hk_ge1 : (1 : ℝ) ≤ (secFourNumBlocks n : ℝ) := by
    exact_mod_cast (by have := hb.numBlocks_ge_three; omega : 1 ≤ secFourNumBlocks n)
  have hqhalf : q ≤ 1 / 2 := by
    have hk_rpow : (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) ≤
        (secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hk_rpow (by norm_num : (0 : ℝ) ≤ 12)
    have hexp := mul_le_mul_of_nonneg_right hmul
      (Real.exp_pos (-2 * Real.sqrt (Real.log (n : ℝ)))).le
    have h1 : 2 * q ≤ 12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) *
        Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by
      dsimp only [q]; linarith
    linarith
  let BadI : Fin (secFourNumBlocks n) → Set (SimpleGraph ↥(blockUnion (B n))) := fun i ↦
    {G | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
      H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
      (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)}
  have hsub1 : {G : SimpleGraph ↥(blockUnion (B n)) |
      ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
        H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
        H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
        (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (secFourNumBlocks n))), BadI i := fun _ ⟨i, h⟩ ↦
    Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, h⟩
  have hper_i : ∀ i : Fin (secFourNumBlocks n),
      (blockRandomMeasure (B n) (hdisj n)).real (BadI i) ≤ 2 * q := by
    intro i
    let M : ℕ := (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i
    let BadIS : ℕ → Set (SimpleGraph ↥(blockUnion (B n))) := fun s ↦
      {G | ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts.ncard = s ∧
        H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
        (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)}
    have hsub2 : BadI i ⊆ ⋃ s ∈ Finset.Icc 1 M, BadIS s := by
      intro G ⟨H, hne, hle, hsub, hedge⟩
      have hpos_s : 1 ≤ H.verts.ncard := (Set.ncard_pos (Set.toFinite H.verts)).mpr hne
      exact Set.mem_iUnion₂.mpr ⟨H.verts.ncard, Finset.mem_Icc.mpr ⟨hpos_s, hle⟩,
        ⟨H, hne, rfl, hsub, hedge⟩⟩
    calc
      (blockRandomMeasure (B n) (hdisj n)).real (BadI i)
          ≤ ∑ s ∈ Finset.Icc 1 M, (blockRandomMeasure (B n) (hdisj n)).real (BadIS s) :=
            (measureReal_mono hsub2 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ s ∈ Finset.Icc 1 M, q ^ s :=
            Finset.sum_le_sum fun s hs ↦
              prob_dense_subgraph_fixed_le hb (B n) (hdisj n) hBn i
                (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
      _ ≤ 2 * q := geom_sum_Icc_le_two_mul (by positivity) hqhalf M
  calc
    (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
            H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
            H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
            (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)}
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin (secFourNumBlocks n))),
            (blockRandomMeasure (B n) (hdisj n)).real (BadI i) :=
          (measureReal_mono hsub1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _i : Fin (secFourNumBlocks n), (2 * q) :=
          Finset.sum_le_sum fun i _ ↦ hper_i i
    _ = 12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) *
          Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_split : (secFourNumBlocks n : ℝ) * (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) =
              (secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (secFourNumBlocks n : ℝ)]
            rw [← Real.rpow_add (by linarith)]; norm_num
          dsimp only [q]
          calc
            (secFourNumBlocks n : ℝ) * (2 * (6 * (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ) *
                Real.exp (-2 * Real.sqrt (Real.log (n : ℝ)))))
                = 12 * ((secFourNumBlocks n : ℝ) * (secFourNumBlocks n : ℝ) ^ (5 / 2 : ℝ)) *
                  Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by ring
            _ = 12 * ((secFourNumBlocks n : ℝ) ^ (7 / 2 : ℝ)) *
                  Real.exp (-2 * Real.sqrt (Real.log (n : ℝ))) := by rw [hk_split]

private lemma prob_bad_tail_fixed_le {α : Type*} {n : ℕ} (hb : SecFourParamBounds n)
    (B : Fin (secFourNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i, #(B i) = secFourBlockSizes n i) (i : Fin (secFourNumBlocks n)) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
            ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ)} ≤
      1 / (secFourNumBlocks n : ℝ) ^ 2 := by
  by_cases hi : i.1 + 1 < secFourNumBlocks n
  · let m : Fin (secFourNumBlocks n) := ⟨i.1 + 1, hi⟩
    have hidx_eq : ∀ u : ↥(blockUnion B), i < blockIndex hdisj u ↔ m ≤ blockIndex hdisj u :=
      fun u ↦ by simp only [Fin.lt_def, Fin.le_def, m]; omega
    let f : SimpleGraph ↥(blockUnion B) → ℝ := fun G ↦
      ({e ∈ G.edgeSet | ∀ u ∈ e, m ≤ blockIndex hdisj u}.ncard : ℝ)
    let c : ℝ := ((secFourNumBlocks n) ^ 4 * #(B m) : ℝ)
    have hBm_pos : 0 < #(B m) := by
      rw [hB m]; exact lt_of_lt_of_le (by omega) (hb.size_ge_numBlocks m)
    have hk_pos : (0 : ℝ) < (secFourNumBlocks n : ℝ) := by
      exact_mod_cast (by have := hb.numBlocks_ge_three; omega : 0 < secFourNumBlocks n)
    have hc_pos : 0 < c := by
      have : (0 : ℝ) < (#(B m) : ℝ) := by exact_mod_cast hBm_pos
      dsimp only [c]; positivity
    have hsub_ev : {G : SimpleGraph ↥(blockUnion B) |
        ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
          ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ)} ⊆
        {G : SimpleGraph ↥(blockUnion B) | c ≤ f G} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, secFourNextBlockSize_of_lt hi] at hG
      have heq : {e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u} =
          {e ∈ G.edgeSet | ∀ u ∈ e, m ≤ blockIndex hdisj u} := by
        ext e; simp only [Set.mem_ofPred_eq, hidx_eq]
      rw [heq] at hG
      change c ≤ f G; dsimp only [c, f]; rw [hB m]; exact hG.le
    have hanti : Antitone (fun j : Fin (secFourNumBlocks n) ↦ #(B j)) := by
      intro a b hab; dsimp only; rw [hB a, hB b]; exact hb.antitone_sizes hab
    have hpos_all : ∀ j : Fin (secFourNumBlocks n), 0 < #(B j) := fun j ↦ by
      rw [hB j]; exact lt_of_lt_of_le (by omega) (hb.size_ge_numBlocks j)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := blockRandomMeasure B hdisj)
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (Integrable.of_finite : Integrable f (blockRandomMeasure B hdisj)) c
    have hint := integral_ncard_edgeSet_ge_le_blockRandomMeasure B hdisj hanti hpos_all m
    have hBm_rpos : (0 : ℝ) < (#(B m) : ℝ) := by exact_mod_cast hBm_pos
    calc
      (blockRandomMeasure B hdisj).real
          {G : SimpleGraph ↥(blockUnion B) |
            ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
              ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ)}
          ≤ (blockRandomMeasure B hdisj).real {G : SimpleGraph ↥(blockUnion B) | c ≤ f G} :=
            measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ (∫ G, f G ∂(blockRandomMeasure B hdisj)) / c := (le_div_iff₀' hc_pos).mpr hmarkov
      _ ≤ ((secFourNumBlocks n : ℝ) ^ 2 * (#(B m) : ℝ)) / c :=
            div_le_div_of_nonneg_right hint hc_pos.le
      _ = 1 / (secFourNumBlocks n : ℝ) ^ 2 := by
            dsimp only [c]; field_simp [hk_pos.ne', hBm_rpos.ne']
  · have hempty : {G : SimpleGraph ↥(blockUnion B) |
        ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
          ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u}.ncard : ℝ)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        secFourNextBlockSize_of_ge hi, mul_zero, Nat.cast_zero]
      have hset_empty : {e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u} = ∅ := by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
        intro _; refine ⟨u, Sym2.mem_mk_left u v, ?_⟩
        have hu := (blockIndex hdisj u).2; simp only [Fin.lt_def]; omega
      rw [hset_empty, Set.ncard_empty, Nat.cast_zero]
    rw [hempty, measureReal_empty]; positivity

private lemma tendsto_prob_bad_tail_zero
    (B : ∀ n : ℕ, Fin (secFourNumBlocks n) → Finset ℕ)
    (hdisj : ∀ n : ℕ, Pairwise (Disjoint on B n))
    (hB : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, #(B n i) = secFourBlockSizes n i) :
    Filter.Tendsto (fun n : ℕ ↦ (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ i : Fin (secFourNumBlocks n),
            ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
              ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)})
      Filter.atTop (𝓝 0) := by
  have hinv_tend : Filter.Tendsto (fun n : ℕ ↦ (secFourNumBlocks n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_secFourNumBlocks_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv_tend
  filter_upwards [eventually_secFourParamBounds, hB] with n hb hBn
  have hk_pos : (0 : ℝ) < (secFourNumBlocks n : ℝ) := by
    exact_mod_cast (by have := hb.numBlocks_ge_three; omega : 0 < secFourNumBlocks n)
  let BadT : Fin (secFourNumBlocks n) → Set (SimpleGraph ↥(blockUnion (B n))) := fun i ↦
    {G | ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
      ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)}
  have hsub : {G : SimpleGraph ↥(blockUnion (B n)) |
      ∃ i : Fin (secFourNumBlocks n),
        ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
          ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (secFourNumBlocks n))), BadT i := fun _ ⟨i, h⟩ ↦
    Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, h⟩
  calc
    (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ i : Fin (secFourNumBlocks n),
            ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
              ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)}
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin (secFourNumBlocks n))),
            (blockRandomMeasure (B n) (hdisj n)).real (BadT i) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _i : Fin (secFourNumBlocks n), (1 / (secFourNumBlocks n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ prob_bad_tail_fixed_le hb (B n) (hdisj n) hBn i
    _ = (secFourNumBlocks n : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk_pos.ne']

/-- With probability tending to `1` as `n → ∞`, the unbalanced block random graph on blocks of
sizes `secFourBlockSizes n` satisfies the two sparsity conditions `HasSecFourSparsity`. -/
theorem tendsto_blockRandomMeasure_hasSecFourSparsity
    (B : ∀ n : ℕ, Fin (secFourNumBlocks n) → Finset ℕ)
    (hdisj : ∀ n : ℕ, Pairwise (Disjoint on B n))
    (hB : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, #(B n i) = secFourBlockSizes n i) :
    Filter.Tendsto
      (fun n : ℕ ↦ (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) | HasSecFourSparsity (B n) (hdisj n) G})
      Filter.atTop (𝓝 1) := by
  have hbad_sum : Filter.Tendsto (fun n : ℕ ↦
      (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
            H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
            H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
            (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} +
      (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ i : Fin (secFourNumBlocks n),
            ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
              ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)})
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_prob_bad_dense_zero B hdisj hB).add (tendsto_prob_bad_tail_zero B hdisj hB)
  have hsub_lim : Filter.Tendsto (fun n : ℕ ↦
      1 - ((blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
            H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
            H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
            (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)} +
      (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          ∃ i : Fin (secFourNumBlocks n),
            ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
              ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)}))
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hbad_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine Filter.Eventually.of_forall fun n ↦ ?_
  let A : Set (SimpleGraph ↥(blockUnion (B n))) :=
    {G | HasSecFourSparsity (B n) (hdisj n) G}
  let E₁ : Set (SimpleGraph ↥(blockUnion (B n))) :=
    {G | ∃ (i : Fin (secFourNumBlocks n)) (H : G.Subgraph), H.verts.Nonempty ∧
      H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
      H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
      (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)}
  let E₂ : Set (SimpleGraph ↥(blockUnion (B n))) :=
    {G | ∃ i : Fin (secFourNumBlocks n),
      ((secFourNumBlocks n) ^ 4 * secFourNextBlockSize n i : ℝ) <
        ({e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex (hdisj n) u}.ncard : ℝ)}
  have hcompl_sub : Aᶜ ⊆ E₁ ∪ E₂ := by
    intro G hG
    rw [Set.mem_compl_iff] at hG; dsimp only [A] at hG
    rw [Set.mem_ofPred_eq, hasSecFourSparsity_def] at hG
    by_cases h1 : ∀ i : Fin (secFourNumBlocks n),
        ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
          H.verts.ncard ≤ (secFourNumBlocks n) ^ 5 * secFourBlockSizes n i ∧
          H.verts ⊆ {u : ↥(blockUnion (B n)) | blockIndex (hdisj n) u < i} ∧
          (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)
    · apply Or.inr; by_contra h2; exact hG ⟨h1, fun i ↦ not_lt.mp fun hlt ↦ h2 ⟨i, hlt⟩⟩
    · push Not at h1; exact Or.inl h1
  have hcompl := probReal_compl_eq_one_sub (μ := blockRandomMeasure (B n) (hdisj n))
    (Set.toFinite A).measurableSet
  have hmono := measureReal_mono (μ := blockRandomMeasure (B n) (hdisj n)) hcompl_sub
    (measure_ne_top _ _)
  have hunion := measureReal_union_le (μ := blockRandomMeasure (B n) (hdisj n)) E₁ E₂
  change 1 - ((blockRandomMeasure (B n) (hdisj n)).real E₁ +
      (blockRandomMeasure (B n) (hdisj n)).real E₂) ≤
    (blockRandomMeasure (B n) (hdisj n)).real A
  linarith

/-- If no nonempty subgraph `H` of `G` with `H.verts ⊆ X` satisfies `(3 / 2) * |V(H)| ≤ |E(H)|`,
then the induced subgraph `G.induce X` is `3`-colorable. -/
theorem colorable_three_of_no_dense_subgraph {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) (hno : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts ⊆ X ∧
      (3 : ℝ) / 2 * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ)) :
    (G.induce X).Colorable 3 := by
  classical
  have hdeg2 : (G.induce X).IsSubgraphDegenerate 2 := by
    rw [isSubgraphDegenerate_iff_forall_induce]
    intro S hSne
    by_contra hall3; push Not at hall3
    let F : SimpleGraph (S : Set X) := (G.induce X).induce (S : Set X)
    have hdeg_sum : 3 * #S ≤ ∑ v : (S : Set X), F.degree v := by
      have h1 : ∑ _v : (S : Set X), 3 ≤ ∑ v : (S : Set X), F.degree v :=
        Finset.sum_le_sum fun v _ ↦ hall3 v
      simpa [Fintype.card_coe, mul_comm] using h1
    have hhand := F.sum_degrees_eq_twice_card_edges
    let V_S : Finset V := S.image (fun x : X ↦ x.1)
    let E_S : Finset (Sym2 V) := F.edgeFinset.image (Sym2.map fun x : (S : Set X) ↦ x.1.1)
    let H : G.Subgraph :=
      { verts := (V_S : Set V)
        Adj := fun u v ↦ s(u, v) ∈ E_S
        adj_sub := fun hadj ↦ by
          obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hadj
          induction e using Sym2.ind with | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he
          · exact he.symm
        edge_vert := fun hadj ↦ by
          obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hadj
          induction e using Sym2.ind with | _ a b =>
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩)
          · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩)
        symm := ⟨fun _ _ hadj ↦ by rwa [Sym2.eq_swap]⟩ }
    have hH_verts : H.verts = (V_S : Set V) := rfl
    have hH_edges : H.edgeSet = (E_S : Set (Sym2 V)) := by
      ext e; induction e using Sym2.ind with | _ u v => simp [H, Subgraph.mem_edgeSet]
    have hVS_card : #V_S = #S := Finset.card_image_of_injective S Subtype.val_injective
    have hES_card : #E_S = #F.edgeFinset :=
      Finset.card_image_of_injective _
        (Sym2.map.injective (Subtype.val_injective.comp Subtype.val_injective))
    refine hno ⟨H, hH_verts ▸ Finset.coe_nonempty.mpr (hSne.image _), ?_, ?_⟩
    · rw [hH_verts]; intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); exact x.2
    · rw [hH_verts, hH_edges, Set.ncard_coe_finset, Set.ncard_coe_finset, hVS_card, hES_card]
      have : 3 * #S ≤ 2 * #F.edgeFinset := by omega
      have : (3 : ℝ) * (#S : ℝ) ≤ 2 * (#F.edgeFinset : ℝ) := by exact_mod_cast this
      linarith
  exact hdeg2.colorable_of_finite

/-- If `G.induce X` is `3`-colorable and `X' \ X` is an independent set in `G`, then
`G.induce X'` is `4`-colorable. -/
theorem colorable_four_of_indep_last {V : Type*} (G : SimpleGraph V) (X X' : Set V)
    (hcol3 : (G.induce X).Colorable 3) (hindep : G.IsIndepSet (X' \ X)) :
    (G.induce X').Colorable 4 := by
  classical
  obtain ⟨c3⟩ := hcol3
  refine ⟨Coloring.mk (fun u : X' ↦
    if hu : u.1 ∈ X then (c3 ⟨u.1, hu⟩).castSucc else Fin.last 3) ?_⟩
  intro u v hadj
  by_cases hu : u.1 ∈ X <;> by_cases hv : v.1 ∈ X
  · simp only [hu, hv, ↓reduceDIte]
    have hadjX : (G.induce X).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := hadj
    exact fun hEq ↦ c3.valid hadjX (Fin.castSucc_injective 3 hEq)
  · simp only [hu, hv, ↓reduceDIte]; exact Fin.castSucc_ne_last _
  · simp only [hu, hv, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
  · exact (hindep ⟨u.2, hu⟩ ⟨v.2, hv⟩ (Subtype.coe_ne_coe.mpr hadj.ne) hadj).elim

end ClaimFourTwo

end Papers.arxiv_2411_16465
