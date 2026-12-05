module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuma Hidaka, Yusuke Matsui, "FlexFlood:
   Efficiently Updatable Learned Multi-dimensional Index", arXiv:2411.09205,
   https://arxiv.org/abs/2411.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_09205.DataStructure
public import Papers.arxiv_2411_09205.Defs
public import Papers.arxiv_2411_09205.WorstCase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FlexFlood: Amortized Time Complexity Analysis, Potential Method, and Non-Vacuity Witnesses

This module formalizes Appendix C.3 and the headline `O(D log N)` amortized update theorem of
`arXiv:2411.09205` (`main.tex:93, 137, 162-172, 222, 352-356`),
together with:
1. Faithful 1:1 proofs of every algebraic identity and frequency bound in Appendix C.3.
2. Public counterexamples and sharp repairs for two literal edge-case slips in Appendix C.3
   (unpartitioned sort axis `x_d = 1` with `Δ = 1`, and strict `<` vs `≤` under Assumption (2)).
3. An operational Tarjan potential-function proof (`slicePotential`, `AxisState`, `AxisStep`,
   `AxisTrace`) proving `O(D log N)` amortized update time over arbitrary discrete interleaved
   traces of `insert`, `erase`, `split`, `merge`, and `equalize` steps.
4. Unconditional intended-domain joint-hypothesis non-vacuity witnesses matching all three
   experimental datasets of Table 1 (`main.tex:166-168`), plus concrete inhabited `GridIndex`
   and `CellBTree` instances.

## Main results

- `Papers.arxiv_2411_09205.insert_erase_counts_of_linear_growth`, `split_trigger_identity`,
  `erasion_trigger_identity`, `growth_trigger_identity`, `repartition_count_sum_eq`,
  `repartition_coeff_bounds`: exact Appendix C.3 macro-rate derivation (`main.tex:353`).
- `Papers.arxiv_2411_09205.repartition_coeff_neg_at_unit_partition`,
  `split_denom_zero_at_two_one`, `assumption_two_strict_ineq_counterexample`: compiling
  edge-case witnesses documented in `README.md` `## Formalization Notes`.
- `Papers.arxiv_2411_09205.flexflood_amortized_update_bound`,
  `flexflood_amortized_update_isBigO`, `flexflood_amortized_update_bound_log2`: main `O(D log N)`
  amortized update time complexity theorems (`main.tex:137, 355`).
- `Papers.arxiv_2411_09205.operational_repartition_count_bound`,
  `operational_flexflood_amortized_bound`: discrete potential-function strengthening on arbitrary
  interleaved execution traces.
- `Papers.arxiv_2411_09205.nonvacuity_table1_normal3D`, `nonvacuity_table1_stock4D`,
  `nonvacuity_table1_osm5D`, `nonvacuity_concrete_grid_trace_and_btree`: joint-hypothesis
  witnesses.
-/

public section

namespace Papers.arxiv_2411_09205

/-! ### Appendix C.3 Macro-Rate Formulas and Identities (`main.tex:352-356`) -/

/-- Intensive-insertion split count bound over `k` updates from Appendix C.3:
`((1 + Δ) k / 2) · ((x_d - 2Δ) / N)` (`main.tex:353`). -/
noncomputable def splitCountFormula (k N x_d Δ : ℝ) : ℝ :=
  ((1 + Δ) * k / 2) * ((x_d - 2 * Δ) / N)

/-- Nonnegative clamped split count bound, valid even when `x_d ≤ 2Δ`. -/
noncomputable def splitCountClamped (k N x_d Δ : ℝ) : ℝ :=
  ((1 + Δ) * k / 2) * (max 0 (x_d - 2 * Δ) / N)

/-- Intensive-erasion merge/equalize count bound over `k` updates from Appendix C.3:
`((1 - Δ) k / 2) · ((3 x_d + Δ) / (2 N))` (`main.tex:353`). -/
noncomputable def erasionMergeEqCountFormula (k N x_d Δ : ℝ) : ℝ :=
  ((1 - Δ) * k / 2) * ((3 * x_d + Δ) / (2 * N))

/-- Growth-driven merge/equalize count bound over `k` updates from Appendix C.3:
`x_d · (k / (2N / Δ)) = k · Δ · x_d / (2N)` (`main.tex:353`). -/
noncomputable def growthMergeEqCountFormula (k N x_d Δ : ℝ) : ℝ :=
  k * Δ * x_d / (2 * N)

/-- Combined numerator coefficient `(5 + Δ) x_d - 3Δ - 5Δ²` from Appendix C.3 (`main.tex:353`). -/
def repartitionCoeff (x_d Δ : ℝ) : ℝ :=
  (5 + Δ) * x_d - 3 * Δ - 5 * Δ ^ 2

/-- Combined re-partition count formula `k · ((5 + Δ) x_d - 3Δ - 5Δ²) / (4N)` (`main.tex:353`). -/
noncomputable def repartitionCountFormula (k N x_d Δ : ℝ) : ℝ :=
  k * repartitionCoeff x_d Δ / (4 * N)

/-- Per-update re-partition frequency on axis `d`, returning `0` on unpartitioned axes (`x_d ≤ 1`)
and the clamped sum otherwise. -/
noncomputable def repartitionRateAxis (N x_d Δ : ℝ) : ℝ :=
  if x_d ≤ 1 then 0 else
    splitCountClamped 1 N x_d Δ + erasionMergeEqCountFormula 1 N x_d Δ +
      growthMergeEqCountFormula 1 N x_d Δ

/-- Total amortized update cost per query (vector update + multi-axis cell re-partitioning)
under the Appendix C cost model (`main.tex:330, 350, 353, 355`). -/
noncomputable def amortizedUpdateCost {D : ℕ} (c₁ c₂ c₃ c₄ : ℝ) (x : Fin D → ℝ)
    (N Δ : ℝ) : ℝ :=
  vectorUpdateCost c₁ c₂ x N +
    ∑ d : Fin D, repartitionRateAxis N (x d) Δ *
      splitMergeWorstCost c₃ c₄ (totalCellsReal x) N (x d)

/-- Exact insert/erase count decomposition under constant growth rate `N = N₀ + k Δ`:
`I + E = k` and `I - E = k Δ` iff `I = (1 + Δ) k / 2` and `E = (1 - Δ) k / 2` (`main.tex:353`). -/
theorem insert_erase_counts_of_linear_growth (I E k Δ : ℝ) :
    (I + E = k ∧ I - E = k * Δ) ↔ I = (1 + Δ) * k / 2 ∧ E = (1 - Δ) * k / 2 := by
  constructor
  · rintro ⟨hadd, hsub⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- Exact split-trigger fixed-point equation from Appendix C.3 (`main.tex:353`):
starting from baseline `N / x_d`, after `t = N / (x_d - 2Δ)` consecutive insertions while
`N(t) = N + t Δ`, the cell count reaches the moving split threshold `2 N(t) / x_d`. -/
theorem split_trigger_identity {N x_d Δ : ℝ} (hx : x_d ≠ 0) (hden : x_d - 2 * Δ ≠ 0) :
    N / x_d + N / (x_d - 2 * Δ) = 2 * ((N + (N / (x_d - 2 * Δ)) * Δ) / x_d) := by
  field_simp [hx, hden]
  ring

/-- Sharpness of the split-trigger domain condition (`x_d > 2Δ`): when `0 < x_d ≤ 2Δ` and `N > 0`,
even consecutive insertions at rate `1` per step never catch up to the moving split threshold
`2 (N + t Δ) / x_d` for any `t ≥ 0`. -/
theorem no_split_of_le_two_mul_delta {N x_d Δ t : ℝ} (hN : 0 < N) (hx : 0 < x_d)
    (hle : x_d ≤ 2 * Δ) (ht : 0 ≤ t) :
    N / x_d + t < 2 * ((N + t * Δ) / x_d) := by
  have h1 : N + t * x_d < 2 * (N + t * Δ) := by nlinarith
  have hdiv : (N + t * x_d) / x_d < (2 * (N + t * Δ)) / x_d := div_lt_div_of_pos_right h1 hx
  have hlhs : N / x_d + t = (N + t * x_d) / x_d := by field_simp [ne_of_gt hx]
  have hrhs : 2 * ((N + t * Δ) / x_d) = (2 * (N + t * Δ)) / x_d := by ring
  linarith

/-- Exact erasion-trigger fixed-point equation from Appendix C.3 (`main.tex:353`):
starting from baseline `N / x_d`, after `t = 2N / (3 x_d + Δ)` consecutive erasures while
`N(t) = N + t Δ`, the cell count reaches the merge/equalize threshold `N(t) / (3 x_d)`. -/
theorem erasion_trigger_identity {N x_d Δ : ℝ} (hx : x_d ≠ 0) (hden : 3 * x_d + Δ ≠ 0) :
    N / x_d - 2 * N / (3 * x_d + Δ) = (N + (2 * N / (3 * x_d + Δ)) * Δ) / (3 * x_d) := by
  have hden' : x_d * 3 + Δ ≠ 0 := by
    rwa [mul_comm]
  have h3x : 3 * x_d ≠ 0 := mul_ne_zero (by norm_num) hx
  calc
    N / x_d - 2 * N / (3 * x_d + Δ)
      = (N * (3 * x_d + Δ) - 2 * N * x_d) / (x_d * (3 * x_d + Δ)) := by
          field_simp [hx, hden, hden']
    _ = (N * (3 * x_d + 3 * Δ)) / (3 * x_d * (3 * x_d + Δ)) := by
          field_simp [hx, h3x, hden, hden']
          ring
    _ = (N + (2 * N / (3 * x_d + Δ)) * Δ) / (3 * x_d) := by
          field_simp [hx, h3x, hden, hden']
          ring

/-- Exact growth-driven merge/equalize fixed-point equation from Appendix C.3 (`main.tex:353`):
a static cell holding `N / x_d` vectors reaches the merge/equalize threshold `(N + t Δ) / (3 x_d)`
after `t = 2N / Δ` updates. -/
theorem growth_trigger_identity {N x_d Δ : ℝ} (hx : x_d ≠ 0) (hΔ : Δ ≠ 0) :
    N / x_d = (N + (2 * N / Δ) * Δ) / (3 * x_d) := by
  field_simp [hx, hΔ]
  ring

/-- Extremality remark from Appendix C.3 (`main.tex:353`): for a static cell holding `c ≥ N / x_d`
vectors, the waiting time `t = (3 c x_d - N) / Δ` until `(N + t Δ) / (3 x_d) = c` is minimized at
`c = N / x_d`, where it equals `2N / Δ`. -/
theorem growth_wait_minimized_at_baseline {N x_d Δ c : ℝ} (hx : 0 < x_d) (hΔ : 0 < Δ)
    (hc : N / x_d ≤ c) :
    2 * N / Δ ≤ (3 * c * x_d - N) / Δ ∧
      (N + ((3 * c * x_d - N) / Δ) * Δ) / (3 * x_d) = c := by
  have hcx : N ≤ c * x_d := (div_le_iff₀ hx).mp hc
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ)
  · field_simp [ne_of_gt hx, ne_of_gt hΔ]
    ring

/-- Discrete growth-trigger bound: if each growth-driven re-partition triples the dataset size
(`N₀ · 3^m ≤ N₀ + k Δ`), then the number of triggers `m` satisfies `m ≤ k Δ / (2 N₀)`. -/
theorem growth_triggers_le_of_tripling {m : ℕ} {N₀ k Δ : ℝ} (hN₀ : 0 < N₀)
    (htriple : N₀ * (3 : ℝ) ^ m ≤ N₀ + k * Δ) :
    (m : ℝ) ≤ k * Δ / (2 * N₀) := by
  have hpow : ∀ n : ℕ, (1 : ℝ) + 2 * (n : ℝ) ≤ (3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  have hmul : N₀ * (1 + 2 * (m : ℝ)) ≤ N₀ + k * Δ :=
    le_trans (mul_le_mul_of_nonneg_left (hpow m) (le_of_lt hN₀)) htriple
  have h2m : (m : ℝ) * (2 * N₀) ≤ k * Δ := by linarith
  exact (le_div_iff₀ (by positivity)).mpr h2m

/-- Exact combined re-partition count identity from Appendix C.3 (`main.tex:353`):
summing the intensive-insertion split bound, intensive-erasion merge/equalize bound, and
growth-driven merge/equalize bound yields `k ((5 + Δ) x_d - 3Δ - 5Δ²) / (4 N)`. -/
theorem repartition_count_sum_eq (k N x_d Δ : ℝ) :
    splitCountFormula k N x_d Δ + erasionMergeEqCountFormula k N x_d Δ +
      growthMergeEqCountFormula k N x_d Δ =
      repartitionCountFormula k N x_d Δ := by
  unfold splitCountFormula erasionMergeEqCountFormula growthMergeEqCountFormula
    repartitionCountFormula repartitionCoeff
  by_cases hN : N = 0
  · simp [hN]
  · field_simp [hN]
    ring

/-- Two-sided linear bounds on the Appendix C.3 numerator coefficient (`main.tex:353`):
for every partitioned axis `x_d ≥ 2` and every growth rate `Δ ∈ [0, 1]`,
`2 x_d ≤ (5 + Δ) x_d - 3Δ - 5Δ² ≤ 6 x_d`. -/
theorem repartition_coeff_bounds {x_d Δ : ℝ} (hx : 2 ≤ x_d) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    2 * x_d ≤ repartitionCoeff x_d Δ ∧ repartitionCoeff x_d Δ ≤ 6 * x_d := by
  unfold repartitionCoeff
  have hsq : Δ ^ 2 ≤ Δ := by nlinarith
  have hsq0 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  constructor <;> nlinarith

/-- Exact `Θ(N / x_d)` interval bounds between consecutive re-partitions (`main.tex:353`):
for `x_d ≥ 2`, `Δ ∈ [0, 1]`, and `N > 0`,
`2 N / (3 x_d) ≤ 4 N / ((5 + Δ) x_d - 3Δ - 5Δ²) ≤ 2 N / x_d`. -/
theorem repartition_interval_bounds {N x_d Δ : ℝ} (hN : 0 < N) (hx : 2 ≤ x_d)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    2 * N / (3 * x_d) ≤ 4 * N / repartitionCoeff x_d Δ ∧
    4 * N / repartitionCoeff x_d Δ ≤ 2 * N / x_d := by
  have ⟨hlo, hhi⟩ := repartition_coeff_bounds hx hΔ0 hΔ1
  have hxpos : 0 < x_d := by linarith
  have hcpos : 0 < repartitionCoeff x_d Δ := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hcpos]
    nlinarith
  · rw [div_le_div_iff₀ hcpos hxpos]
    nlinarith

/-! ### Formalization Notes: Edge-Case Counterexamples (`main.tex:353, 355`) -/

/-- Counterexample to the unguarded sign of `(5 + Δ) x_d - 3Δ - 5Δ²` on an unpartitioned axis
`x_d = 1` (such as the sort axis listed in Table 1, `main.tex:166-168`): at `x_d = 1` and `Δ = 1`,
`repartitionCoeff 1 1 = -2 < 0` and the unguarded formula `repartitionCountFormula k N 1 1` is
strictly negative for `k, N > 0`. -/
theorem repartition_coeff_neg_at_unit_partition {k N : ℝ} (hk : 0 < k) (hN : 0 < N) :
    repartitionCoeff 1 1 = -2 ∧ repartitionCountFormula k N 1 1 < 0 := by
  unfold repartitionCountFormula repartitionCoeff
  constructor
  · norm_num
  · have hnum : k * ((5 + 1) * 1 - 3 * 1 - 5 * (1 : ℝ) ^ 2) = -2 * k := by ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Edge case of the split-trigger denominator `x_d - 2Δ` at `x_d = 2, Δ = 1` (`main.tex:353`):
the denominator vanishes (`2 - 2 · 1 = 0`), corresponding to zero possible intensive-insertion
splits (matching `no_split_of_le_two_mul_delta`). -/
theorem split_denom_zero_at_two_one : (2 : ℝ) - 2 * 1 = 0 := by
  norm_num

/-- Counterexample to the strict inequality `(X / N) ∑_d x_d < D log N` claimed on `main.tex:355`
as a consequence of Assumption (2) `(∏_d x_d)(∑_d x_d) ≤ D N log N`: at equality
`D = 1`, `x = ![√(2 e²)]`, `N = e²`, `SatisfiesAssumptionTwo` holds while strict `<` fails.
(Non-strict `≤` holds and suffices for the `O(D log N)` bound.) -/
theorem assumption_two_strict_ineq_counterexample :
    ∃ (D : ℕ) (x : Fin D → ℝ) (N : ℝ),
      0 < D ∧ (∀ d, 1 ≤ x d) ∧ 1 < N ∧
      SatisfiesAssumptionTwo x N ∧
      ¬ (totalCellsReal x / N * sumPartitionsReal x < (D : ℝ) * Real.log N) := by
  refine ⟨1, fun _ ↦ Real.sqrt (Real.exp 2 * 2), Real.exp 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro _
    have h1 := Real.add_one_le_exp (2 : ℝ)
    have hge1 : (1 : ℝ) ≤ Real.exp 2 * 2 := by linarith
    exact Real.one_le_sqrt.mpr hge1
  · have h1 := Real.add_one_le_exp (2 : ℝ)
    linarith
  · rw [satisfiesAssumptionTwo_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.sum_singleton, Nat.cast_one, one_mul, Real.log_exp]
    have hnonneg : 0 ≤ Real.exp 2 * 2 := by positivity
    rw [Real.mul_self_sqrt hnonneg]
  · intro hlt
    rw [totalCellsReal_eq, sumPartitionsReal_eq] at hlt
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.sum_singleton, Nat.cast_one, one_mul, Real.log_exp] at hlt
    have hnonneg : 0 ≤ Real.exp 2 * 2 := by positivity
    have hmul : Real.sqrt (Real.exp 2 * 2) / Real.exp 2 * Real.sqrt (Real.exp 2 * 2) = 2 := by
      have hexp_ne : Real.exp 2 ≠ 0 := ne_of_gt (Real.exp_pos 2)
      calc
        Real.sqrt (Real.exp 2 * 2) / Real.exp 2 * Real.sqrt (Real.exp 2 * 2)
          = (Real.sqrt (Real.exp 2 * 2) * Real.sqrt (Real.exp 2 * 2)) / Real.exp 2 := by ring
        _ = (Real.exp 2 * 2) / Real.exp 2 := by rw [Real.mul_self_sqrt hnonneg]
        _ = 2 := by field_simp [hexp_ne]
    linarith

/-! ### Main Amortized Time Complexity Theorems (`main.tex:137, 355`) -/

/-- Upper bound on the per-update re-partition frequency `repartitionRateAxis N x_d Δ`:
for all `x_d ≥ 1`, `Δ ∈ [0, 1]`, and `N > 0`,
`0 ≤ repartitionRateAxis N x_d Δ ≤ 3 x_d / (2 N)`. -/
theorem repartitionRateAxis_bounds {N x_d Δ : ℝ} (hN : 0 < N) (hx : 1 ≤ x_d)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    0 ≤ repartitionRateAxis N x_d Δ ∧ repartitionRateAxis N x_d Δ ≤ 3 * x_d / (2 * N) := by
  unfold repartitionRateAxis
  split_ifs with hx1
  · exact ⟨le_refl 0, by positivity⟩
  · have hpos_x : 1 < x_d := lt_of_not_ge hx1
    unfold splitCountClamped erasionMergeEqCountFormula growthMergeEqCountFormula
    have hnonneg : 0 ≤ ((1 + Δ) * 1 / 2) * (max 0 (x_d - 2 * Δ) / N) +
        ((1 - Δ) * 1 / 2) * ((3 * x_d + Δ) / (2 * N)) + 1 * Δ * x_d / (2 * N) := by
      have h1 : 0 ≤ 1 - Δ := by linarith
      have h2 : 0 ≤ max 0 (x_d - 2 * Δ) := le_max_left 0 _
      have h3 : 0 ≤ 3 * x_d + Δ := by linarith
      positivity
    refine ⟨hnonneg, ?_⟩
    by_cases hcase : x_d - 2 * Δ ≤ 0
    · rw [max_eq_left hcase]
      have hcalc : ((1 + Δ) * 1 / 2) * (0 / N) +
          ((1 - Δ) * 1 / 2) * ((3 * x_d + Δ) / (2 * N)) + 1 * Δ * x_d / (2 * N) =
          ((3 - Δ) * x_d + Δ - Δ ^ 2) / (4 * N) := by
        field_simp [ne_of_gt hN]; ring
      rw [hcalc]
      have hnum : (3 - Δ) * x_d + Δ - Δ ^ 2 ≤ 6 * x_d := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 4 * N)
      have hrhs : 6 * x_d / (4 * N) = 3 * x_d / (2 * N) := by field_simp [ne_of_gt hN]; ring
      linarith
    · push Not at hcase
      rw [max_eq_right (le_of_lt hcase)]
      have hsum : ((1 + Δ) * 1 / 2) * ((x_d - 2 * Δ) / N) +
          ((1 - Δ) * 1 / 2) * ((3 * x_d + Δ) / (2 * N)) + 1 * Δ * x_d / (2 * N) =
          repartitionCountFormula 1 N x_d Δ := repartition_count_sum_eq 1 N x_d Δ
      rw [hsum]
      unfold repartitionCountFormula repartitionCoeff
      have hnum : 1 * ((5 + Δ) * x_d - 3 * Δ - 5 * Δ ^ 2) ≤ 6 * x_d := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 4 * N)
      have hrhs : 6 * x_d / (4 * N) = 3 * x_d / (2 * N) := by field_simp [ne_of_gt hN]; ring
      linarith

/-- Non-strict consequence of Assumption (2) (`main.tex:345, 355`):
from `(∏_d x_d)(∑_d x_d) ≤ D N log N` and `N > 0`, `(X / N) ∑_d x_d ≤ D log N`. -/
theorem totalCells_div_mul_sum_le_of_assumptionTwo {D : ℕ} {x : Fin D → ℝ} {N : ℝ}
    (hN : 0 < N) (hA2 : SatisfiesAssumptionTwo x N) :
    (totalCellsReal x / N) * sumPartitionsReal x ≤ (D : ℝ) * Real.log N := by
  have h1 : totalCellsReal x * sumPartitionsReal x ≤ ((D : ℝ) * Real.log N) * N := by
    have h0 := (satisfiesAssumptionTwo_iff x N).mp hA2
    rw [← totalCellsReal_eq, ← sumPartitionsReal_eq] at h0
    linarith
  have h2 := (div_le_iff₀ hN).mpr h1
  calc
    (totalCellsReal x / N) * sumPartitionsReal x
      = (totalCellsReal x * sumPartitionsReal x) / N := by ring
    _ ≤ (D : ℝ) * Real.log N := h2

/-- Per-axis amortized re-partition cost bound (`main.tex:355`):
`repartitionRateAxis N x_d Δ · splitMergeWorstCost c₃ c₄ X N x_d` is at most
`3 c₃ (X / N) x_d + 3 c₄ log N`. -/
theorem amortized_repartition_axis_bound {c₃ c₄ X N x_d Δ : ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hX : 0 ≤ X) (hN : 1 ≤ N) (hx : 1 ≤ x_d)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    repartitionRateAxis N x_d Δ * splitMergeWorstCost c₃ c₄ X N x_d ≤
      3 * c₃ * (X / N) * x_d + 3 * c₄ * Real.log N := by
  have hNpos : 0 < N := by linarith
  have hxpos : 0 < x_d := by linarith
  have ⟨hrate0, hrate_le⟩ := repartitionRateAxis_bounds hNpos hx hΔ0 hΔ1
  have hwc0 := splitMergeWorstCost_nonneg hc₃ hc₄ hX hN hxpos
  have hwc_le := splitMergeWorstCost_le (c₂ := c₄) (N := N) hc₃ hX hx
  have hprod : repartitionRateAxis N x_d Δ * splitMergeWorstCost c₃ c₄ X N x_d ≤
      (3 * x_d / (2 * N)) * (2 * c₃ * X + 2 * c₄ * (N / x_d) * Real.log N) := by
    calc
      repartitionRateAxis N x_d Δ * splitMergeWorstCost c₃ c₄ X N x_d
        ≤ (3 * x_d / (2 * N)) * splitMergeWorstCost c₃ c₄ X N x_d :=
            mul_le_mul_of_nonneg_right hrate_le hwc0
      _ ≤ (3 * x_d / (2 * N)) * (2 * c₃ * X + 2 * c₄ * (N / x_d) * Real.log N) :=
            mul_le_mul_of_nonneg_left hwc_le (by positivity)
  have hsimp : (3 * x_d / (2 * N)) * (2 * c₃ * X + 2 * c₄ * (N / x_d) * Real.log N) =
      3 * c₃ * (X / N) * x_d + 3 * c₄ * Real.log N := by
    field_simp [ne_of_gt hNpos, ne_of_gt hxpos]
  linarith

/-- Summed multi-axis amortized cell re-partition cost bound under Assumption (2) (`main.tex:355`):
`∑_d rate_d · worstCost_d ≤ 3 (c₃ + c₄) D log N`. -/
theorem amortized_repartition_total_bound {D : ℕ} {c₃ c₄ N Δ : ℝ} {x : Fin D → ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hN : 1 ≤ N) (hx : ∀ d, 1 ≤ x d)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hA2 : SatisfiesAssumptionTwo x N) :
    ∑ d : Fin D, repartitionRateAxis N (x d) Δ *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) N (x d) ≤
      3 * (c₃ + c₄) * (D : ℝ) * Real.log N := by
  have hNpos : 0 < N := by linarith
  have hxpos : ∀ d, 0 < x d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx d)
  have hXnonneg : 0 ≤ totalCellsReal x := le_of_lt (totalCellsReal_pos hxpos)
  have hsum_le : ∑ d : Fin D, repartitionRateAxis N (x d) Δ *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) N (x d) ≤
      ∑ d : Fin D, (3 * c₃ * (totalCellsReal x / N) * x d + 3 * c₄ * Real.log N) :=
    Finset.sum_le_sum fun d _ ↦
      amortized_repartition_axis_bound hc₃ hc₄ hXnonneg hN (hx d) hΔ0 hΔ1
  have hsum_eq : ∑ d : Fin D, (3 * c₃ * (totalCellsReal x / N) * x d + 3 * c₄ * Real.log N) =
      3 * c₃ * ((totalCellsReal x / N) * sumPartitionsReal x) +
        3 * c₄ * (D : ℝ) * Real.log N := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumPartitionsReal_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hA2' := totalCells_div_mul_sum_le_of_assumptionTwo hNpos hA2
  nlinarith

/-- **Main Theorem (Section 4 & Appendix C, `main.tex:137, 355`)**:
Under Assumption (1) (`Δ ∈ [0, 1]`), Assumption (2) (`(∏_d x_d)(∑_d x_d) ≤ D N log N`), `D ≥ 1`,
`x_d ≥ 1`, and `X < N`, the total amortized time complexity of FlexFlood's update operation
(vector insert/erase + multi-axis cell re-partitioning) satisfies the explicit bound
`amortizedUpdateCost ≤ (c₁ + c₂ + 3 c₃ + 3 c₄) · D · log N`. -/
theorem flexflood_amortized_update_bound {D : ℕ} {c₁ c₂ c₃ c₄ N Δ : ℝ} {x : Fin D → ℝ}
    (hD : 1 ≤ D) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hx : ∀ d, 1 ≤ x d) (hXN : totalCellsReal x < N)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hA2 : SatisfiesAssumptionTwo x N) :
    amortizedUpdateCost c₁ c₂ c₃ c₄ x N Δ ≤
      (c₁ + c₂ + 3 * c₃ + 3 * c₄) * ((D : ℝ) * Real.log N) := by
  have hxpos : ∀ d, 0 < x d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx d)
  have hXge1 : 1 ≤ totalCellsReal x := by
    have hlogX : 0 ≤ Real.log (totalCellsReal x) := by
      rw [← sum_log_eq_log_prod hxpos]
      exact Finset.sum_nonneg fun d _ ↦ Real.log_nonneg (hx d)
    exact (Real.log_nonneg_iff (totalCellsReal_pos hxpos)).mp hlogX
  have hNge1 : 1 ≤ N := le_of_lt (lt_of_le_of_lt hXge1 hXN)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNge1
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hvec := vectorUpdateCost_le_of_totalCells_lt (c₂ := c₂) hc₁ hxpos hXN
  have hrep := amortized_repartition_total_bound hc₃ hc₄ hNge1 hx hΔ0 hΔ1 hA2
  have hlog_le_D : Real.log N ≤ (D : ℝ) * Real.log N := le_mul_of_one_le_left hlogN hDreal
  have hvec_D : (c₁ + c₂) * Real.log N ≤ (c₁ + c₂) * ((D : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left hlog_le_D (by linarith)
  unfold amortizedUpdateCost
  linarith

/-- Base-2 logarithm variant of the Main Theorem (`main.tex:137, 165-168, 355`):
under `SatisfiesAssumptionTwoLog2 x N`, the amortized update cost is bounded by
`(c₁ + c₂ + 3 c₃ / log 2 + 3 c₄) · D · log N` (equivalently `O(D log₂ N)`). -/
theorem flexflood_amortized_update_bound_log2 {D : ℕ} {c₁ c₂ c₃ c₄ N Δ : ℝ} {x : Fin D → ℝ}
    (hD : 1 ≤ D) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hx : ∀ d, 1 ≤ x d) (hXN : totalCellsReal x < N)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hA2 : SatisfiesAssumptionTwoLog2 x N) :
    amortizedUpdateCost c₁ c₂ c₃ c₄ x N Δ ≤
      (c₁ + c₂ + 3 * c₃ / Real.log 2 + 3 * c₄) * ((D : ℝ) * Real.log N) := by
  have hxpos : ∀ d, 0 < x d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx d)
  have hXge1 : 1 ≤ totalCellsReal x := by
    have hlogX : 0 ≤ Real.log (totalCellsReal x) := by
      rw [← sum_log_eq_log_prod hxpos]
      exact Finset.sum_nonneg fun d _ ↦ Real.log_nonneg (hx d)
    exact (Real.log_nonneg_iff (totalCellsReal_pos hxpos)).mp hlogX
  have hNge1 : 1 ≤ N := le_of_lt (lt_of_le_of_lt hXge1 hXN)
  have hNpos : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNge1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hvec := vectorUpdateCost_le_of_totalCells_lt (c₂ := c₂) hc₁ hxpos hXN
  have hlog_le_D : Real.log N ≤ (D : ℝ) * Real.log N := le_mul_of_one_le_left hlogN hDreal
  have hvec_D : (c₁ + c₂) * Real.log N ≤ (c₁ + c₂) * ((D : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left hlog_le_D (by linarith)
  have hsum_le : ∑ d : Fin D, repartitionRateAxis N (x d) Δ *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) N (x d) ≤
      3 * c₃ * ((totalCellsReal x / N) * sumPartitionsReal x) +
        3 * c₄ * (D : ℝ) * Real.log N := by
    have h1 : ∑ d : Fin D, repartitionRateAxis N (x d) Δ *
          splitMergeWorstCost c₃ c₄ (totalCellsReal x) N (x d) ≤
        ∑ d : Fin D, (3 * c₃ * (totalCellsReal x / N) * x d + 3 * c₄ * Real.log N) :=
      Finset.sum_le_sum fun d _ ↦
        amortized_repartition_axis_bound hc₃ hc₄ (le_of_lt (totalCellsReal_pos hxpos))
          hNge1 (hx d) hΔ0 hΔ1
    have h2 : ∑ d : Fin D, (3 * c₃ * (totalCellsReal x / N) * x d + 3 * c₄ * Real.log N) =
        3 * c₃ * ((totalCellsReal x / N) * sumPartitionsReal x) +
          3 * c₄ * (D : ℝ) * Real.log N := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumPartitionsReal_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hA2_div : (totalCellsReal x / N) * sumPartitionsReal x ≤
      ((D : ℝ) * Real.log N) / Real.log 2 := by
    have h1 : totalCellsReal x * sumPartitionsReal x ≤
        (((D : ℝ) * Real.log N) / Real.log 2) * N := by
      have h0 := (satisfiesAssumptionTwoLog2_iff x N).mp hA2
      rw [← totalCellsReal_eq, ← sumPartitionsReal_eq, Real.logb] at h0
      have hrhs : (D : ℝ) * N * (Real.log N / Real.log 2) =
          ((D : ℝ) * Real.log N / Real.log 2) * N := by ring
      linarith
    have h2 := (div_le_iff₀ hNpos).mpr h1
    calc
      (totalCellsReal x / N) * sumPartitionsReal x
        = (totalCellsReal x * sumPartitionsReal x) / N := by ring
      _ ≤ ((D : ℝ) * Real.log N) / Real.log 2 := h2
  have hterm : 3 * c₃ * ((totalCellsReal x / N) * sumPartitionsReal x) ≤
      (3 * c₃ / Real.log 2) * ((D : ℝ) * Real.log N) := by
    calc
      3 * c₃ * ((totalCellsReal x / N) * sumPartitionsReal x)
        ≤ 3 * c₃ * (((D : ℝ) * Real.log N) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hA2_div (by positivity)
      _ = (3 * c₃ / Real.log 2) * ((D : ℝ) * Real.log N) := by ring
  unfold amortizedUpdateCost
  linarith

/-- **Asymptotic Main Theorem (`main.tex:93, 137, 222, 327, 355`)**:
Along any filter `l` of valid FlexFlood configurations satisfying Assumptions (1) and (2) and
`X < N`, the amortized update time complexity is `O(D log N)` (`Asymptotics.IsBigO`). -/
theorem flexflood_amortized_update_isBigO {ι : Type*} {l : Filter ι}
    (c₁ c₂ c₃ c₄ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (D : ι → ℕ) (x : ∀ i, Fin (D i) → ℝ) (N Δ : ι → ℝ)
    (hvalid : ∀ᶠ i in l,
      1 ≤ D i ∧ (∀ d, 1 ≤ x i d) ∧ totalCellsReal (x i) < N i ∧
      0 ≤ Δ i ∧ Δ i ≤ 1 ∧ SatisfiesAssumptionTwo (x i) (N i)) :
    (fun i ↦ amortizedUpdateCost c₁ c₂ c₃ c₄ (x i) (N i) (Δ i)) =O[l]
      (fun i ↦ (D i : ℝ) * Real.log (N i)) := by
  refine Asymptotics.IsBigO.of_bound (c₁ + c₂ + 3 * c₃ + 3 * c₄) ?_
  filter_upwards [hvalid] with i ⟨hD, hx, hXN, hΔ0, hΔ1, hA2⟩
  have hxpos : ∀ d, 0 < x i d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx d)
  have hXge1 : 1 ≤ totalCellsReal (x i) := by
    have hlogX : 0 ≤ Real.log (totalCellsReal (x i)) := by
      rw [← sum_log_eq_log_prod hxpos]
      exact Finset.sum_nonneg fun d _ ↦ Real.log_nonneg (hx d)
    exact (Real.log_nonneg_iff (totalCellsReal_pos hxpos)).mp hlogX
  have hNge1 : 1 ≤ N i := le_of_lt (lt_of_le_of_lt hXge1 hXN)
  have hNpos : 0 < N i := by linarith
  have hnonneg : 0 ≤ amortizedUpdateCost c₁ c₂ c₃ c₄ (x i) (N i) (Δ i) := by
    unfold amortizedUpdateCost
    have h1 := vectorUpdateCost_nonneg hc₁ hc₂ hx hNge1
    have h2 : 0 ≤ ∑ d : Fin (D i), repartitionRateAxis (N i) (x i d) (Δ i) *
        splitMergeWorstCost c₃ c₄ (totalCellsReal (x i)) (N i) (x i d) := by
      refine Finset.sum_nonneg fun d _ ↦ ?_
      exact mul_nonneg (repartitionRateAxis_bounds hNpos (hx d) hΔ0 hΔ1).1
        (splitMergeWorstCost_nonneg hc₃ hc₄ (le_of_lt (totalCellsReal_pos hxpos)) hNge1 (hxpos d))
    linarith
  have hrhs_nonneg : 0 ≤ (D i : ℝ) * Real.log (N i) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hNge1)
  have hbound := flexflood_amortized_update_bound hD hc₁ hc₂ hc₃ hc₄ hx hXN hΔ0 hΔ1 hA2
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact hbound

/-! ### Operational Potential-Function Amortized Analysis on Discrete Interleaved Traces -/

/-- Piecewise-linear potential of a single slice with count `c` relative to baseline target
`μ = N / x_d`: zero on the safe band `[2μ/3, 3μ/2]` and growing linearly with slope `1` outside. -/
noncomputable def slicePotential (c μ : ℝ) : ℝ :=
  max 0 (max (2 / 3 * μ - c) (c - 3 / 2 * μ))

/-- Discrete state of slice counts along one axis with target partition parameter `x_d`. -/
@[ext]
structure AxisState where
  /-- Current list of slice counts along the axis. -/
  counts : List ℕ
  /-- Total number of stored elements `N`. -/
  total : ℕ
  /-- Conservation invariant: slice counts sum to `total`. -/
  sum_eq : counts.sum = total

/-- Total potential `Φ(s; x_d) = ∑_i slicePotential c_i (N / x_d)` of an axis state. -/
noncomputable def AxisState.potential (s : AxisState) (x_d : ℝ) : ℝ :=
  (s.counts.map fun c : ℕ ↦ slicePotential (c : ℝ) ((s.total : ℝ) / x_d)).sum

/-- One discrete operational step on an axis state: point `insert` or `erase`, or a FlexFlood
`split`, `merge`, or `equalize` triggered by the Section 4 thresholds (`main.tex:129-133`). -/
inductive AxisStep (x_d : ℝ) : AxisState → AxisState → Prop where
  /-- Insert one vector into a slice, incrementing its count and `total` by `1`. -/
  | insert (pre suf : List ℕ) (c N : ℕ)
      (hsum : (pre ++ c :: suf).sum = N) :
      AxisStep x_d
        ⟨pre ++ c :: suf, N, hsum⟩
        ⟨pre ++ (c + 1) :: suf, N + 1, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Erase one vector from a nonempty slice, decrementing its count and `total` by `1`. -/
  | erase (pre suf : List ℕ) (c N : ℕ)
      (hsum : (pre ++ (c + 1) :: suf).sum = N + 1) :
      AxisStep x_d
        ⟨pre ++ (c + 1) :: suf, N + 1, hsum⟩
        ⟨pre ++ c :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Split a slice with count `c ≥ 2N / x_d` into two balanced halves `⌊c/2⌋` and `⌈c/2⌉`. -/
  | split (pre suf : List ℕ) (c N : ℕ)
      (hsum : (pre ++ c :: suf).sum = N)
      (hthresh : splitThreshold (N : ℝ) x_d ≤ (c : ℝ)) :
      AxisStep x_d
        ⟨pre ++ c :: suf, N, hsum⟩
        ⟨pre ++ (c / 2) :: (c - c / 2) :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Merge adjacent slices with `c₁ ≤ N / (3 x_d)` and `c₂ ≤ 7N / (6 x_d)`. -/
  | merge (pre suf : List ℕ) (c₁ c₂ N : ℕ)
      (hsum : (pre ++ c₁ :: c₂ :: suf).sum = N)
      (h₁ : (c₁ : ℝ) ≤ mergeEqualizeThreshold (N : ℝ) x_d)
      (h₂ : (c₂ : ℝ) ≤ switchThreshold (N : ℝ) x_d) :
      AxisStep x_d
        ⟨pre ++ c₁ :: c₂ :: suf, N, hsum⟩
        ⟨pre ++ (c₁ + c₂) :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Merge adjacent slices symmetrically (`c₂ ≤ N / (3 x_d)` and `c₁ ≤ 7N / (6 x_d)`). -/
  | mergeRight (pre suf : List ℕ) (c₁ c₂ N : ℕ)
      (hsum : (pre ++ c₁ :: c₂ :: suf).sum = N)
      (h₁ : (c₁ : ℝ) ≤ switchThreshold (N : ℝ) x_d)
      (h₂ : (c₂ : ℝ) ≤ mergeEqualizeThreshold (N : ℝ) x_d) :
      AxisStep x_d
        ⟨pre ++ c₁ :: c₂ :: suf, N, hsum⟩
        ⟨pre ++ (c₁ + c₂) :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Equalize adjacent slices with `c₁ ≤ N / (3 x_d)` and `c₂ ≥ 7N / (6 x_d)`. -/
  | equalize (pre suf : List ℕ) (c₁ c₂ N : ℕ)
      (hsum : (pre ++ c₁ :: c₂ :: suf).sum = N)
      (h₁ : (c₁ : ℝ) ≤ mergeEqualizeThreshold (N : ℝ) x_d)
      (h₂ : switchThreshold (N : ℝ) x_d ≤ (c₂ : ℝ)) :
      AxisStep x_d
        ⟨pre ++ c₁ :: c₂ :: suf, N, hsum⟩
        ⟨pre ++ ((c₁ + c₂) / 2) :: ((c₁ + c₂) - (c₁ + c₂) / 2) :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩
  /-- Equalize adjacent slices symmetrically (`c₂ ≤ N / (3 x_d)` and `c₁ ≥ 7N / (6 x_d)`). -/
  | equalizeRight (pre suf : List ℕ) (c₁ c₂ N : ℕ)
      (hsum : (pre ++ c₁ :: c₂ :: suf).sum = N)
      (h₁ : switchThreshold (N : ℝ) x_d ≤ (c₁ : ℝ))
      (h₂ : (c₂ : ℝ) ≤ mergeEqualizeThreshold (N : ℝ) x_d) :
      AxisStep x_d
        ⟨pre ++ c₁ :: c₂ :: suf, N, hsum⟩
        ⟨pre ++ ((c₁ + c₂) / 2) :: ((c₁ + c₂) - (c₁ + c₂) / 2) :: suf, N, by
          simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩

/-- Multi-step operational trace of FlexFlood axis steps recording `u` updates and `r`
re-partitions while maintaining `total ≥ Nmin` at re-partitions and `counts.length ≤ Mmax` at
updates. -/
inductive AxisTrace (x_d : ℝ) (Nmin Mmax : ℕ) : AxisState → AxisState → ℕ → ℕ → Prop where
  /-- Empty execution trace (`0` updates, `0` re-partitions). -/
  | refl (s : AxisState) : AxisTrace x_d Nmin Mmax s s 0 0
  /-- Append an `insert` step. -/
  | stepInsert {s₀ s₁ s₂ : AxisState} {u r : ℕ}
      (htr : AxisTrace x_d Nmin Mmax s₀ s₁ u r)
      (pre suf : List ℕ) (c N : ℕ) (hsum : (pre ++ c :: suf).sum = N)
      (hs₁ : s₁ = ⟨pre ++ c :: suf, N, hsum⟩)
      (hs₂ : s₂ = ⟨pre ++ (c + 1) :: suf, N + 1, by
        simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩)
      (hlen : s₁.counts.length ≤ Mmax) :
      AxisTrace x_d Nmin Mmax s₀ s₂ (u + 1) r
  /-- Append an `erase` step. -/
  | stepErase {s₀ s₁ s₂ : AxisState} {u r : ℕ}
      (htr : AxisTrace x_d Nmin Mmax s₀ s₁ u r)
      (pre suf : List ℕ) (c N : ℕ) (hsum : (pre ++ (c + 1) :: suf).sum = N + 1)
      (hs₁ : s₁ = ⟨pre ++ (c + 1) :: suf, N + 1, hsum⟩)
      (hs₂ : s₂ = ⟨pre ++ c :: suf, N, by
        simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega⟩)
      (hlen : s₁.counts.length ≤ Mmax) :
      AxisTrace x_d Nmin Mmax s₀ s₂ (u + 1) r
  /-- Append a `split`, `merge`, or `equalize` re-partition step (preserving `total ≥ Nmin`). -/
  | stepRepartition {s₀ s₁ s₂ : AxisState} {u r : ℕ}
      (htr : AxisTrace x_d Nmin Mmax s₀ s₁ u r)
      (hstep : AxisStep x_d s₁ s₂)
      (htotal_eq : s₂.total = s₁.total)
      (hmin : Nmin ≤ s₁.total) :
      AxisTrace x_d Nmin Mmax s₀ s₂ u (r + 1)

/-- `slicePotential` is always nonnegative. -/
theorem slicePotential_nonneg (c μ : ℝ) : 0 ≤ slicePotential c μ :=
  le_max_left 0 _

/-- `slicePotential` vanishes inside the safe band `[2μ/3, 3μ/2]`. -/
theorem slicePotential_eq_zero_of_band {c μ : ℝ} (hlo : 2 / 3 * μ ≤ c) (hhi : c ≤ 3 / 2 * μ) :
    slicePotential c μ = 0 := by
  unfold slicePotential
  have h1 : 2 / 3 * μ - c ≤ 0 := by linarith
  have h2 : c - 3 / 2 * μ ≤ 0 := by linarith
  exact max_eq_left (max_le h1 h2)

/-- `AxisState.potential` is always nonnegative. -/
theorem AxisState.potential_nonneg (s : AxisState) (x_d : ℝ) : 0 ≤ s.potential x_d := by
  unfold AxisState.potential
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨c, _, rfl⟩
    exact slicePotential_nonneg _ _

private theorem list_len_mul_le_sum_of_forall {l : List ℕ} {b : ℝ}
    (hb : ∀ c ∈ l, b ≤ (c : ℝ)) :
    (l.length : ℝ) * b ≤ (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hc := hb c List.mem_cons_self
    have hcs := ih (fun y hy ↦ hb y (List.mem_cons_of_mem c hy))
    linarith

/-- If every slice count is at least `N / (3 x_d)` (with `N > 0, x_d > 0`), the number of slices
along the axis is automatically at most `3 x_d`. -/
theorem AxisState.length_le_three_mul_of_lower {s : AxisState} {x_d : ℝ}
    (hN : 0 < s.total) (hx : 0 < x_d)
    (hlo : ∀ c ∈ s.counts, mergeEqualizeThreshold (s.total : ℝ) x_d ≤ (c : ℝ)) :
    (s.counts.length : ℝ) ≤ 3 * x_d := by
  have hlo' : ∀ c ∈ s.counts, (s.total : ℝ) / (3 * x_d) ≤ (c : ℝ) := by
    intro c hc
    simpa [mergeEqualizeThreshold_eq] using hlo c hc
  have hsum : (s.counts.length : ℝ) * ((s.total : ℝ) / (3 * x_d)) ≤ (s.total : ℝ) := by
    have h := list_len_mul_le_sum_of_forall hlo'
    rwa [s.sum_eq] at h
  have hNpos : (0 : ℝ) < (s.total : ℝ) := by exact_mod_cast hN
  have hmul : (s.counts.length : ℝ) * (s.total : ℝ) ≤ (3 * x_d) * (s.total : ℝ) := by
    have h3 : (s.counts.length : ℝ) * ((s.total : ℝ) / (3 * x_d)) =
        ((s.counts.length : ℝ) * (s.total : ℝ)) / (3 * x_d) := by ring
    rw [h3, div_le_iff₀ (by positivity)] at hsum
    linarith
  exact le_of_mul_le_mul_right hmul hNpos

private theorem slicePotential_lipschitz_count (c₁ c₂ μ : ℝ) :
    slicePotential c₁ μ - slicePotential c₂ μ ≤ |c₁ - c₂| := by
  unfold slicePotential
  have h0 : (0 : ℝ) ≤ max 0 (max (2 / 3 * μ - c₂) (c₂ - 3 / 2 * μ)) := le_max_left _ _
  have h1 : 2 / 3 * μ - c₂ ≤ max 0 (max (2 / 3 * μ - c₂) (c₂ - 3 / 2 * μ)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : c₂ - 3 / 2 * μ ≤ max 0 (max (2 / 3 * μ - c₂) (c₂ - 3 / 2 * μ)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have habs1 : c₂ - c₁ ≤ |c₁ - c₂| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have habs2 : c₁ - c₂ ≤ |c₁ - c₂| := le_abs_self _
  have habs0 : 0 ≤ |c₁ - c₂| := abs_nonneg _
  have hmax : max 0 (max (2 / 3 * μ - c₁) (c₁ - 3 / 2 * μ)) ≤
      max 0 (max (2 / 3 * μ - c₂) (c₂ - 3 / 2 * μ)) + |c₁ - c₂| :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

private theorem slicePotential_lipschitz_target (c μ₁ μ₂ : ℝ) :
    slicePotential c μ₁ - slicePotential c μ₂ ≤ 3 / 2 * |μ₁ - μ₂| := by
  unfold slicePotential
  have h0 : (0 : ℝ) ≤ max 0 (max (2 / 3 * μ₂ - c) (c - 3 / 2 * μ₂)) := le_max_left _ _
  have h1 : 2 / 3 * μ₂ - c ≤ max 0 (max (2 / 3 * μ₂ - c) (c - 3 / 2 * μ₂)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : c - 3 / 2 * μ₂ ≤ max 0 (max (2 / 3 * μ₂ - c) (c - 3 / 2 * μ₂)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have habs1 : μ₁ - μ₂ ≤ |μ₁ - μ₂| := le_abs_self _
  have habs2 : μ₂ - μ₁ ≤ |μ₁ - μ₂| := by rw [abs_sub_comm]; exact le_abs_self _
  have habs0 : 0 ≤ |μ₁ - μ₂| := abs_nonneg _
  have hmax : max 0 (max (2 / 3 * μ₁ - c) (c - 3 / 2 * μ₁)) ≤
      max 0 (max (2 / 3 * μ₂ - c) (c - 3 / 2 * μ₂)) + 3 / 2 * |μ₁ - μ₂| :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

/-- Potential drop of an exact discrete integer split `c ↦ (⌊c/2⌋, ⌈c/2⌉)` when `c ≥ 2μ` and
`μ ≥ 3/2`: `φ(⌊c/2⌋; μ) + φ(⌈c/2⌉; μ) + μ/2 ≤ φ(c; μ)`. -/
theorem slicePotential_split_drop {c : ℕ} {μ : ℝ} (hμ : 3 / 2 ≤ μ) (hc : 2 * μ ≤ (c : ℝ)) :
    slicePotential ((c / 2 : ℕ) : ℝ) μ + slicePotential ((c - c / 2 : ℕ) : ℝ) μ + 1 / 2 * μ ≤
      slicePotential (c : ℝ) μ := by
  set a : ℝ := ((c / 2 : ℕ) : ℝ)
  set b : ℝ := ((c - c / 2 : ℕ) : ℝ)
  have hab_sum : a + b = (c : ℝ) := by
    dsimp only [a, b]
    exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self c 2)
  have hab_le : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast show c / 2 ≤ c - c / 2 by omega
  have hab_diff : b ≤ a + 1 := by
    dsimp only [a, b]
    exact_mod_cast show c - c / 2 ≤ c / 2 + 1 by omega
  have ha_lo : 2 / 3 * μ ≤ a := by linarith
  have hb_lo : 2 / 3 * μ ≤ b := by linarith
  have hφc : (c : ℝ) - 3 / 2 * μ ≤ slicePotential (c : ℝ) μ := by
    unfold slicePotential
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hφa : slicePotential a μ = max 0 (a - 3 / 2 * μ) := by
    unfold slicePotential
    have : 2 / 3 * μ - a ≤ 0 := by linarith
    rcases le_total 0 (a - 3 / 2 * μ) with h | h
    · rw [max_eq_right (le_trans this h), max_eq_right h]
    · rw [max_eq_left (max_le this h), max_eq_left h]
  have hφb : slicePotential b μ = max 0 (b - 3 / 2 * μ) := by
    unfold slicePotential
    have : 2 / 3 * μ - b ≤ 0 := by linarith
    rcases le_total 0 (b - 3 / 2 * μ) with h | h
    · rw [max_eq_right (le_trans this h), max_eq_right h]
    · rw [max_eq_left (max_le this h), max_eq_left h]
  rw [hφa, hφb]
  rcases le_total b (3 / 2 * μ) with hb3 | hb3
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rcases le_total a (3 / 2 * μ) with ha3 | ha3
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith

/-- Potential drop of an exact discrete integer merge `(c₁, c₂) ↦ c₁ + c₂` when `c₁ ≤ μ/3` and
`c₂ ≤ 7μ/6`: `φ(c₁ + c₂; μ) + μ/3 ≤ φ(c₁; μ) + φ(c₂; μ)`. -/
theorem slicePotential_merge_drop {c₁ c₂ : ℕ} {μ : ℝ}
    (h₁ : (c₁ : ℝ) ≤ 1 / 3 * μ) (h₂ : (c₂ : ℝ) ≤ 7 / 6 * μ) :
    slicePotential ((c₁ + c₂ : ℕ) : ℝ) μ + 1 / 3 * μ ≤
      slicePotential (c₁ : ℝ) μ + slicePotential (c₂ : ℝ) μ := by
  have hsum_cast : ((c₁ + c₂ : ℕ) : ℝ) = (c₁ : ℝ) + (c₂ : ℝ) := by push_cast; rfl
  rw [hsum_cast]
  have hφ1 : 2 / 3 * μ - (c₁ : ℝ) ≤ slicePotential (c₁ : ℝ) μ := by
    unfold slicePotential; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hφ2_0 : 0 ≤ slicePotential (c₂ : ℝ) μ := slicePotential_nonneg _ _
  have hφ2_lo : 2 / 3 * μ - (c₂ : ℝ) ≤ slicePotential (c₂ : ℝ) μ := by
    unfold slicePotential; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hmerge_hi : (c₁ : ℝ) + (c₂ : ℝ) - 3 / 2 * μ ≤ 0 := by linarith
  have hmerge_le : slicePotential ((c₁ : ℝ) + (c₂ : ℝ)) μ ≤
      max 0 (2 / 3 * μ - ((c₁ : ℝ) + (c₂ : ℝ))) := by
    unfold slicePotential
    exact max_le (le_max_left _ _)
      (max_le (le_max_right _ _) (le_trans hmerge_hi (le_max_left _ _)))
  rcases le_total (2 / 3 * μ) ((c₁ : ℝ) + (c₂ : ℝ)) with hcase | hcase
  · have hm0 : max 0 (2 / 3 * μ - ((c₁ : ℝ) + (c₂ : ℝ))) = 0 := max_eq_left (by linarith)
    linarith
  · have hm1 : max 0 (2 / 3 * μ - ((c₁ : ℝ) + (c₂ : ℝ))) = 2 / 3 * μ - ((c₁ : ℝ) + (c₂ : ℝ)) :=
      max_eq_right (by linarith)
    linarith

private theorem slicePotential_equalize_real_drop {c₁ c₂ μ : ℝ} (hμ : 0 ≤ μ)
    (h₁ : c₁ ≤ 1 / 3 * μ) (h₂ : 7 / 6 * μ ≤ c₂) :
    2 * slicePotential ((c₁ + c₂) / 2) μ + 1 / 3 * μ ≤
      slicePotential c₁ μ + slicePotential c₂ μ := by
  set m := (c₁ + c₂) / 2
  have hm_eq : 2 * m = c₁ + c₂ := by dsimp only [m]; ring
  have hφ1 : 2 / 3 * μ - c₁ ≤ slicePotential c₁ μ := by
    unfold slicePotential; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hφ2_0 : 0 ≤ slicePotential c₂ μ := slicePotential_nonneg _ _
  have hφ2_hi : c₂ - 3 / 2 * μ ≤ slicePotential c₂ μ := by
    unfold slicePotential; exact le_trans (le_max_right _ _) (le_max_right _ _)
  rcases le_total m (2 / 3 * μ) with hm1 | hm1
  · have hφm : slicePotential m μ = 2 / 3 * μ - m := by
      unfold slicePotential
      have hinner : max (2 / 3 * μ - m) (m - 3 / 2 * μ) = 2 / 3 * μ - m :=
        max_eq_left (by linarith)
      rw [hinner, max_eq_right (by linarith)]
    rw [hφm]; linarith
  · rcases le_total m (3 / 2 * μ) with hm2 | hm2
    · rw [slicePotential_eq_zero_of_band hm1 hm2]; linarith
    · have hφm : slicePotential m μ = m - 3 / 2 * μ := by
        unfold slicePotential
        have hinner : max (2 / 3 * μ - m) (m - 3 / 2 * μ) = m - 3 / 2 * μ :=
          max_eq_right (by linarith)
        rw [hinner, max_eq_right (by linarith)]
      rw [hφm]; linarith

/-- Potential drop of an exact discrete integer equalize `(c₁, c₂) ↦ (⌊(c₁+c₂)/2⌋, ⌈(c₁+c₂)/2⌉)`
when `c₁ ≤ μ/3`, `c₂ ≥ 7μ/6`, and `μ ≥ 6`: `φ(a; μ) + φ(b; μ) + μ/6 ≤ φ(c₁; μ) + φ(c₂; μ)`. -/
theorem slicePotential_equalize_drop {c₁ c₂ : ℕ} {μ : ℝ} (hμ : 6 ≤ μ)
    (h₁ : (c₁ : ℝ) ≤ 1 / 3 * μ) (h₂ : 7 / 6 * μ ≤ (c₂ : ℝ)) :
    slicePotential (((c₁ + c₂) / 2 : ℕ) : ℝ) μ +
        slicePotential (((c₁ + c₂) - (c₁ + c₂) / 2 : ℕ) : ℝ) μ + 1 / 6 * μ ≤
      slicePotential (c₁ : ℝ) μ + slicePotential (c₂ : ℝ) μ := by
  set s : ℕ := c₁ + c₂
  set a : ℝ := ((s / 2 : ℕ) : ℝ)
  set b : ℝ := ((s - s / 2 : ℕ) : ℝ)
  set m : ℝ := ((c₁ : ℝ) + (c₂ : ℝ)) / 2
  have hab_sum : a + b = (c₁ : ℝ) + (c₂ : ℝ) := by
    dsimp only [a, b, s]
    have : s / 2 + (s - s / 2) = c₁ + c₂ := Nat.add_sub_of_le (Nat.div_le_self s 2)
    exact_mod_cast this
  have hm_eq : 2 * m = a + b := by dsimp only [m]; linarith
  have hab_le : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast show s / 2 ≤ s - s / 2 by omega
  have hab_diff : b ≤ a + 1 := by
    dsimp only [a, b]
    exact_mod_cast show s - s / 2 ≤ s / 2 + 1 by omega
  have ha_abs : |a - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb_abs : |b - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip_a := slicePotential_lipschitz_count a m μ
  have hlip_b := slicePotential_lipschitz_count b m μ
  have hreal := slicePotential_equalize_real_drop (by linarith) h₁ h₂
  linarith

private theorem list_sum_map_target_diff (cs : List ℕ) (μ₁ μ₂ : ℝ) :
    (cs.map fun c : ℕ ↦ slicePotential (c : ℝ) μ₁).sum -
      (cs.map fun c : ℕ ↦ slicePotential (c : ℝ) μ₂).sum ≤
      (cs.length : ℝ) * (3 / 2 * |μ₁ - μ₂|) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hc := slicePotential_lipschitz_target (c : ℝ) μ₁ μ₂
    linarith

private theorem potential_step_repartition_drop {x_d : ℝ} {s₁ s₂ : AxisState}
    (hμ : 6 ≤ (s₁.total : ℝ) / x_d)
    (hstep : AxisStep x_d s₁ s₂) (htotal : s₂.total = s₁.total) :
    s₂.potential x_d + (s₁.total : ℝ) / (6 * x_d) ≤ s₁.potential x_d := by
  cases hstep with
  | insert _ _ _ N _ => simp at htotal
  | erase _ _ _ N _ => simp at htotal
  | split pre suf c N hsum hthresh =>
    dsimp only at hμ
    rw [splitThreshold_eq] at hthresh
    have hc : 2 * ((N : ℝ) / x_d) ≤ (c : ℝ) := by
      have : 2 * (N : ℝ) / x_d = 2 * ((N : ℝ) / x_d) := by ring
      linarith
    have hdrop := slicePotential_split_drop (by linarith) hc
    unfold AxisState.potential
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h16 : (N : ℝ) / (6 * x_d) ≤ 1 / 2 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (6 * x_d) = 1 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    linarith
  | merge pre suf c₁ c₂ N hsum h₁ h₂ =>
    dsimp only at hμ
    rw [mergeEqualizeThreshold_eq] at h₁
    rw [switchThreshold_eq] at h₂
    have h1' : (c₁ : ℝ) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (3 * x_d) = 1 / 3 * ((N : ℝ) / x_d) := by ring
      linarith
    have h2' : (c₂ : ℝ) ≤ 7 / 6 * ((N : ℝ) / x_d) := by
      have : 7 * (N : ℝ) / (6 * x_d) = 7 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    have hdrop := slicePotential_merge_drop h1' h2'
    unfold AxisState.potential
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h16 : (N : ℝ) / (6 * x_d) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (6 * x_d) = 1 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    linarith
  | mergeRight pre suf c₁ c₂ N hsum h₁ h₂ =>
    dsimp only at hμ
    rw [switchThreshold_eq] at h₁
    rw [mergeEqualizeThreshold_eq] at h₂
    have h1' : (c₁ : ℝ) ≤ 7 / 6 * ((N : ℝ) / x_d) := by
      have : 7 * (N : ℝ) / (6 * x_d) = 7 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    have h2' : (c₂ : ℝ) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (3 * x_d) = 1 / 3 * ((N : ℝ) / x_d) := by ring
      linarith
    have hdrop := slicePotential_merge_drop h2' h1'
    rw [Nat.add_comm c₂ c₁] at hdrop
    unfold AxisState.potential
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h16 : (N : ℝ) / (6 * x_d) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (6 * x_d) = 1 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    linarith
  | equalize pre suf c₁ c₂ N hsum h₁ h₂ =>
    dsimp only at hμ
    rw [mergeEqualizeThreshold_eq] at h₁
    rw [switchThreshold_eq] at h₂
    have h1' : (c₁ : ℝ) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (3 * x_d) = 1 / 3 * ((N : ℝ) / x_d) := by ring
      linarith
    have h2' : 7 / 6 * ((N : ℝ) / x_d) ≤ (c₂ : ℝ) := by
      have : 7 * (N : ℝ) / (6 * x_d) = 7 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    have hdrop := slicePotential_equalize_drop hμ h1' h2'
    unfold AxisState.potential
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h16 : (N : ℝ) / (6 * x_d) = 1 / 6 * ((N : ℝ) / x_d) := by ring
    linarith
  | equalizeRight pre suf c₁ c₂ N hsum h₁ h₂ =>
    dsimp only at hμ
    rw [switchThreshold_eq] at h₁
    rw [mergeEqualizeThreshold_eq] at h₂
    have h1' : 7 / 6 * ((N : ℝ) / x_d) ≤ (c₁ : ℝ) := by
      have : 7 * (N : ℝ) / (6 * x_d) = 7 / 6 * ((N : ℝ) / x_d) := by ring
      linarith
    have h2' : (c₂ : ℝ) ≤ 1 / 3 * ((N : ℝ) / x_d) := by
      have : (N : ℝ) / (3 * x_d) = 1 / 3 * ((N : ℝ) / x_d) := by ring
      linarith
    have hdrop := slicePotential_equalize_drop hμ h2' h1'
    rw [Nat.add_comm c₂ c₁] at hdrop
    unfold AxisState.potential
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h16 : (N : ℝ) / (6 * x_d) = 1 / 6 * ((N : ℝ) / x_d) := by ring
    linarith

private theorem potential_step_point_update_bound {x_d : ℝ} (hx : 0 < x_d)
    (pre suf : List ℕ) (c₁ c₂ N₁ N₂ : ℕ)
    (hc : |(c₂ : ℝ) - (c₁ : ℝ)| ≤ 1) (hN : |(N₂ : ℝ) - (N₁ : ℝ)| ≤ 1)
    (hsum₁ : (pre ++ c₁ :: suf).sum = N₁) (hsum₂ : (pre ++ c₂ :: suf).sum = N₂) :
    (AxisState.mk (pre ++ c₂ :: suf) N₂ hsum₂).potential x_d -
      (AxisState.mk (pre ++ c₁ :: suf) N₁ hsum₁).potential x_d ≤
      1 + ((pre ++ c₁ :: suf).length : ℝ) * (3 / (2 * x_d)) := by
  have hμ_diff : |(N₂ : ℝ) / x_d - (N₁ : ℝ) / x_d| ≤ 1 / x_d := by
    rw [← sub_div, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right hN (le_of_lt hx)
  have hpre := list_sum_map_target_diff pre ((N₂ : ℝ) / x_d) ((N₁ : ℝ) / x_d)
  have hsuf := list_sum_map_target_diff suf ((N₂ : ℝ) / x_d) ((N₁ : ℝ) / x_d)
  have hmid1 := slicePotential_lipschitz_count (c₂ : ℝ) (c₁ : ℝ) ((N₂ : ℝ) / x_d)
  have hmid2 := slicePotential_lipschitz_target (c₁ : ℝ) ((N₂ : ℝ) / x_d) ((N₁ : ℝ) / x_d)
  have hscale : 3 / 2 * |(N₂ : ℝ) / x_d - (N₁ : ℝ) / x_d| ≤ 3 / (2 * x_d) := by
    have : 3 / 2 * (1 / x_d) = 3 / (2 * x_d) := by ring
    linarith
  have hlen : ((pre ++ c₁ :: suf).length : ℝ) = (pre.length : ℝ) + 1 + (suf.length : ℝ) := by
    simp only [List.length_append, List.length_cons]
    push_cast
    ring
  have hpre' : (pre.map fun c : ℕ ↦ slicePotential (c : ℝ) ((N₂ : ℝ) / x_d)).sum -
      (pre.map fun c : ℕ ↦ slicePotential (c : ℝ) ((N₁ : ℝ) / x_d)).sum ≤
      (pre.length : ℝ) * (3 / (2 * x_d)) :=
    le_trans hpre (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _))
  have hsuf' : (suf.map fun c : ℕ ↦ slicePotential (c : ℝ) ((N₂ : ℝ) / x_d)).sum -
      (suf.map fun c : ℕ ↦ slicePotential (c : ℝ) ((N₁ : ℝ) / x_d)).sum ≤
      (suf.length : ℝ) * (3 / (2 * x_d)) :=
    le_trans hsuf (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _))
  unfold AxisState.potential
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [hlen]
  nlinarith

/-- **Operational Potential-Method Bound on Interleaved FlexFlood Traces**:
Over any discrete execution trace `AxisTrace x_d Nmin Mmax s₀ s u r` with `u` updates and `r`
re-partitions along an axis of target count `x_d > 0` where `6 x_d ≤ Nmin`,
`s.potential x_d + r · (Nmin / (6 x_d)) ≤ s₀.potential x_d + u · (1 + 3 Mmax / (2 x_d))`. -/
theorem operational_repartition_potential_ineq {x_d : ℝ} {Nmin Mmax u r : ℕ}
    {s₀ s : AxisState} (hx : 0 < x_d) (hNmin : 6 * x_d ≤ (Nmin : ℝ))
    (htr : AxisTrace x_d Nmin Mmax s₀ s u r) :
    s.potential x_d + (r : ℝ) * ((Nmin : ℝ) / (6 * x_d)) ≤
      s₀.potential x_d + (u : ℝ) * (1 + 3 * (Mmax : ℝ) / (2 * x_d)) := by
  induction htr with
  | refl => simp
  | stepInsert _ pre suf c N hsum hs₁ hs₂ hlen ih =>
    subst hs₁; subst hs₂
    have hc : |((c + 1 : ℕ) : ℝ) - (c : ℝ)| ≤ 1 := by push_cast; norm_num
    have hN : |((N + 1 : ℕ) : ℝ) - (N : ℝ)| ≤ 1 := by push_cast; norm_num
    have hsum₂ : (pre ++ (c + 1) :: suf).sum = N + 1 := by
      simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
    have hstep := potential_step_point_update_bound hx pre suf c (c + 1) N (N + 1) hc hN hsum hsum₂
    have hlen_r : ((pre ++ c :: suf).length : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hlen
    have hmul : ((pre ++ c :: suf).length : ℝ) * (3 / (2 * x_d)) ≤
        3 * (Mmax : ℝ) / (2 * x_d) := by
      calc
        ((pre ++ c :: suf).length : ℝ) * (3 / (2 * x_d))
          ≤ (Mmax : ℝ) * (3 / (2 * x_d)) := mul_le_mul_of_nonneg_right hlen_r (by positivity)
        _ = 3 * (Mmax : ℝ) / (2 * x_d) := by ring
    push_cast
    linarith
  | stepErase _ pre suf c N hsum hs₁ hs₂ hlen ih =>
    subst hs₁; subst hs₂
    have hc : |(c : ℝ) - ((c + 1 : ℕ) : ℝ)| ≤ 1 := by push_cast; norm_num
    have hN : |(N : ℝ) - ((N + 1 : ℕ) : ℝ)| ≤ 1 := by push_cast; norm_num
    have hsum₂ : (pre ++ c :: suf).sum = N := by
      simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
    have hstep := potential_step_point_update_bound hx pre suf (c + 1) c (N + 1) N hc hN hsum hsum₂
    have hlen_r : ((pre ++ (c + 1) :: suf).length : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hlen
    have hmul : ((pre ++ (c + 1) :: suf).length : ℝ) * (3 / (2 * x_d)) ≤
        3 * (Mmax : ℝ) / (2 * x_d) := by
      calc
        ((pre ++ (c + 1) :: suf).length : ℝ) * (3 / (2 * x_d))
          ≤ (Mmax : ℝ) * (3 / (2 * x_d)) := mul_le_mul_of_nonneg_right hlen_r (by positivity)
        _ = 3 * (Mmax : ℝ) / (2 * x_d) := by ring
    push_cast
    linarith
  | @stepRepartition s₁ s₂ u' r' _ hstep htotal hmin ih =>
    have hmin_r : (Nmin : ℝ) ≤ (s₁.total : ℝ) := Nat.cast_le.mpr hmin
    have hμ : 6 ≤ (s₁.total : ℝ) / x_d := (le_div_iff₀ hx).mpr (by linarith)
    have hdrop := potential_step_repartition_drop hμ hstep htotal
    have hmin_div : (Nmin : ℝ) / (6 * x_d) ≤ (s₁.total : ℝ) / (6 * x_d) :=
      div_le_div_of_nonneg_right hmin_r (by positivity)
    push_cast
    linarith

/-- Operational re-partition frequency bound on discrete interleaved traces:
starting from a balanced axis state (`s₀.potential x_d = 0`) with `6 x_d ≤ Nmin` and
`Mmax ≤ 3 x_d`, `r ≤ (33 x_d / Nmin) · u`. -/
theorem operational_repartition_count_bound {x_d : ℝ} {Nmin Mmax u r : ℕ}
    {s₀ s : AxisState} (hx : 0 < x_d) (hNmin : 6 * x_d ≤ (Nmin : ℝ))
    (hMmax : (Mmax : ℝ) ≤ 3 * x_d) (hinit : s₀.potential x_d = 0)
    (htr : AxisTrace x_d Nmin Mmax s₀ s u r) :
    (r : ℝ) ≤ (33 * x_d / (Nmin : ℝ)) * (u : ℝ) := by
  have hineq := operational_repartition_potential_ineq hx hNmin htr
  have hpot : 0 ≤ s.potential x_d := s.potential_nonneg x_d
  have hNpos : (0 : ℝ) < (Nmin : ℝ) := by linarith
  have hcoef : 1 + 3 * (Mmax : ℝ) / (2 * x_d) ≤ 11 / 2 := by
    have h1 : 3 * (Mmax : ℝ) / (2 * x_d) ≤ 3 * (3 * x_d) / (2 * x_d) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 3 * (3 * x_d) / (2 * x_d) = 9 / 2 := by field_simp [ne_of_gt hx]; ring
    linarith
  have hr_mul : (r : ℝ) * ((Nmin : ℝ) / (6 * x_d)) ≤ (11 / 2 : ℝ) * (u : ℝ) := by
    rw [hinit, zero_add] at hineq
    have hu : (u : ℝ) * (1 + 3 * (Mmax : ℝ) / (2 * x_d)) ≤ (u : ℝ) * (11 / 2) :=
      mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg u)
    linarith
  have hpos_div : 0 < (Nmin : ℝ) / (6 * x_d) := by positivity
  have hdiv := (le_div_iff₀ hpos_div).mpr hr_mul
  calc
    (r : ℝ) ≤ ((11 / 2 : ℝ) * (u : ℝ)) / ((Nmin : ℝ) / (6 * x_d)) := hdiv
    _ = (33 * x_d / (Nmin : ℝ)) * (u : ℝ) := by
          field_simp [ne_of_gt hx, ne_of_gt hNpos]
          ring

/-- **Operational Multi-Axis Amortized `O(D log N)` Bound on Interleaved Discrete Traces**:
Suppose across `D` axes we execute `u ≥ 1` updates triggering `r d` re-partitions along axis `d`
under `AxisTrace` with `6 x_d ≤ Nmin ≤ Nmax ≤ C_ratio · Nmin`, `Mmax d ≤ 3 x_d`, and
Assumption (2) at `Nmax`. Then the amortized re-partition cost per update across all `D` axes is
bounded by `66 C_ratio (c₃ + c₄) · D · log Nmax`. -/
theorem operational_flexflood_amortized_bound {D u Nmin Nmax : ℕ}
    {c₃ c₄ Cratio : ℝ} {x : Fin D → ℝ} {Mmax r : Fin D → ℕ}
    {s₀ s : Fin D → AxisState}
    (hu : 1 ≤ u) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hNmax : 1 ≤ (Nmax : ℝ))
    (hratio : (Nmax : ℝ) ≤ Cratio * (Nmin : ℝ))
    (hx : ∀ d, 1 ≤ x d) (hNmin : ∀ d, 6 * x d ≤ (Nmin : ℝ))
    (hMmax : ∀ d, (Mmax d : ℝ) ≤ 3 * x d)
    (hinit : ∀ d, (s₀ d).potential (x d) = 0)
    (htr : ∀ d, AxisTrace (x d) Nmin (Mmax d) (s₀ d) (s d) u (r d))
    (hA2 : SatisfiesAssumptionTwo x (Nmax : ℝ)) :
    (∑ d : Fin D, (r d : ℝ) *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d)) / (u : ℝ) ≤
      66 * Cratio * (c₃ + c₄) * ((D : ℝ) * Real.log (Nmax : ℝ)) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hxpos : ∀ d, 0 < x d := fun d ↦ lt_of_lt_of_le zero_lt_one (hx d)
  have hXnonneg : 0 ≤ totalCellsReal x := le_of_lt (totalCellsReal_pos hxpos)
  have hNmax_pos : (0 : ℝ) < (Nmax : ℝ) := by linarith
  have hlogNmax : 0 ≤ Real.log (Nmax : ℝ) := Real.log_nonneg hNmax
  have hCratio_nonneg : 0 ≤ Cratio := by
    by_contra hlt
    push Not at hlt
    have : (Nmax : ℝ) ≤ 0 := le_trans hratio
      (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (Nat.cast_nonneg _))
    linarith
  have hper_axis : ∀ d : Fin D,
      ((r d : ℝ) / (u : ℝ)) *
          splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d) ≤
        66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * x d) +
          66 * Cratio * c₄ * Real.log (Nmax : ℝ) := by
    intro d
    have hNmin_pos : (0 : ℝ) < (Nmin : ℝ) := by linarith [hNmin d, hxpos d]
    have hx_d_pos : 0 < x d := hxpos d
    have hr_le := operational_repartition_count_bound hx_d_pos (hNmin d) (hMmax d) (hinit d) (htr d)
    have hr_div : (r d : ℝ) / (u : ℝ) ≤ 33 * x d / (Nmin : ℝ) := by
      rw [div_le_iff₀ hu_pos]; exact hr_le
    have hwc0 := splitMergeWorstCost_nonneg hc₃ hc₄ hXnonneg hNmax hx_d_pos
    have hwc_le := splitMergeWorstCost_le (c₂ := c₄) (N := (Nmax : ℝ)) hc₃ hXnonneg (hx d)
    have hstep1 : ((r d : ℝ) / (u : ℝ)) *
          splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d) ≤
        (33 * x d / (Nmin : ℝ)) *
          (2 * c₃ * totalCellsReal x + 2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hr_div hwc0)
        (mul_le_mul_of_nonneg_left hwc_le (by positivity))
    have hratio_div : 1 / (Nmin : ℝ) ≤ Cratio / (Nmax : ℝ) := by
      rw [div_le_div_iff₀ hNmin_pos hNmax_pos]
      linarith
    have hrhs_nn : 0 ≤ 2 * c₃ * totalCellsReal x +
        2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ) := by
      have h1 : 0 ≤ 2 * c₃ * totalCellsReal x := by positivity
      have h2 : 0 ≤ 2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ) := by positivity
      linarith
    have hstep2 : (33 * x d / (Nmin : ℝ)) *
          (2 * c₃ * totalCellsReal x + 2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ)) ≤
        (33 * x d * (Cratio / (Nmax : ℝ))) *
          (2 * c₃ * totalCellsReal x + 2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ)) := by
      have hfac : 33 * x d / (Nmin : ℝ) ≤ 33 * x d * (Cratio / (Nmax : ℝ)) := by
        calc
          33 * x d / (Nmin : ℝ) = (33 * x d) * (1 / (Nmin : ℝ)) := by ring
          _ ≤ (33 * x d) * (Cratio / (Nmax : ℝ)) :=
                mul_le_mul_of_nonneg_left hratio_div (by positivity)
      exact mul_le_mul_of_nonneg_right hfac hrhs_nn
    have hsimp : (33 * x d * (Cratio / (Nmax : ℝ))) *
          (2 * c₃ * totalCellsReal x + 2 * c₄ * ((Nmax : ℝ) / x d) * Real.log (Nmax : ℝ)) =
        66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * x d) +
          66 * Cratio * c₄ * Real.log (Nmax : ℝ) := by
      field_simp [ne_of_gt hNmax_pos, ne_of_gt hx_d_pos]
      ring
    linarith
  have hdiv_sum : (∑ d : Fin D, (r d : ℝ) *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d)) / (u : ℝ) =
      ∑ d : Fin D, ((r d : ℝ) / (u : ℝ)) *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hdiv_sum]
  have hsum_le : ∑ d : Fin D, ((r d : ℝ) / (u : ℝ)) *
        splitMergeWorstCost c₃ c₄ (totalCellsReal x) (Nmax : ℝ) (x d) ≤
      ∑ d : Fin D,
        (66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * x d) +
          66 * Cratio * c₄ * Real.log (Nmax : ℝ)) :=
    Finset.sum_le_sum fun d _ ↦ hper_axis d
  have hsum_eq : ∑ d : Fin D,
      (66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * x d) +
        66 * Cratio * c₄ * Real.log (Nmax : ℝ)) =
      66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * sumPartitionsReal x) +
        66 * Cratio * c₄ * ((D : ℝ) * Real.log (Nmax : ℝ)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · have : ∀ d : Fin D, 66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * x d) =
          (66 * Cratio * c₃ * (totalCellsReal x / (Nmax : ℝ))) * x d := fun _ ↦ by ring
      simp_rw [this, ← Finset.mul_sum, sumPartitionsReal_eq]
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hA2' := totalCells_div_mul_sum_le_of_assumptionTwo hNmax_pos hA2
  have hmul_A2 : 66 * Cratio * c₃ * ((totalCellsReal x / (Nmax : ℝ)) * sumPartitionsReal x) ≤
      66 * Cratio * c₃ * ((D : ℝ) * Real.log (Nmax : ℝ)) :=
    mul_le_mul_of_nonneg_left hA2' (by positivity)
  linarith

/-! ### Unconditional Intended-Domain Joint-Hypothesis Non-Vacuity Witnesses (`main.tex:166-168`) -/

private theorem ten_lt_log_of_ge_hundred_thousand {N : ℝ} (hN : 100000 ≤ N) :
    (10 : ℝ) < Real.log N := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp10 : Real.exp 10 < 100000 := by
    have hpow : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    linarith [show (3 : ℝ) ^ 10 = 59049 by norm_num]
  have h1 : (10 : ℝ) < Real.log 100000 := by
    rw [← Real.log_exp 10]
    exact Real.log_lt_log (Real.exp_pos 10) hexp10
  exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hN)

/-- Natural-log Assumption (2) implies base-2-log Assumption (2) for `N ≥ 1` (since `log 2 < 1`). -/
theorem satisfiesAssumptionTwoLog2_of_assumptionTwo {D : ℕ} {x : Fin D → ℝ} {N : ℝ}
    (hN : 1 ≤ N) (hA2 : SatisfiesAssumptionTwo x N) :
    SatisfiesAssumptionTwoLog2 x N := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlog_le : Real.log N ≤ Real.logb 2 N := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  rw [satisfiesAssumptionTwoLog2_iff]
  have hA2' := (satisfiesAssumptionTwo_iff x N).mp hA2
  have hDN : 0 ≤ (D : ℝ) * N := by positivity
  nlinarith

private theorem table1_assumptions_of_eval {D : ℕ} {x : Fin D → ℝ} {N X S : ℝ}
    (hx : ∀ d, 1 ≤ x d) (htot : totalCellsReal x = X) (hsum : sumPartitionsReal x = S)
    (hN : 100000 ≤ N) (hXN : X < N) (hprod : X * S ≤ 10 * (D : ℝ) * N) :
    (∀ d, 1 ≤ x d) ∧ totalCellsReal x = X ∧ sumPartitionsReal x = S ∧
      totalCellsReal x < N ∧
      SatisfiesAssumptionTwo x N ∧ SatisfiesAssumptionTwoLog2 x N := by
  have hlog := ten_lt_log_of_ge_hundred_thousand hN
  have hDN : 0 ≤ (D : ℝ) * N := by positivity
  have hA2 : SatisfiesAssumptionTwo x N := by
    rw [satisfiesAssumptionTwo_iff, ← totalCellsReal_eq, ← sumPartitionsReal_eq, htot, hsum]
    nlinarith
  exact ⟨hx, htot, hsum, htot.symm ▸ hXN, hA2,
    satisfiesAssumptionTwoLog2_of_assumptionTwo (by linarith) hA2⟩

/-- Non-vacuity witness from Table 1, Row 1 (`main.tex:166`):
3D Normal Distribution (`D = 3`, `x = {21, 17, 1}`, `N = 10⁵`) jointly satisfies every
standing hypothesis of `flexflood_amortized_update_bound` (both natural log and base-2 log). -/
theorem nonvacuity_table1_normal3D :
    let x : Fin 3 → ℝ := ![21, 17, 1]
    let N : ℝ := 100000
    (∀ d, 1 ≤ x d) ∧ totalCellsReal x = 357 ∧ sumPartitionsReal x = 39 ∧
      totalCellsReal x < N ∧
      SatisfiesAssumptionTwo x N ∧ SatisfiesAssumptionTwoLog2 x N := by
  intro x N
  exact table1_assumptions_of_eval
    (fun d ↦ by fin_cases d <;> norm_num [x])
    (by rw [totalCellsReal_eq, Fin.prod_univ_three]; norm_num [x])
    (by rw [sumPartitionsReal_eq, Fin.sum_univ_three]; norm_num [x])
    (by norm_num [N]) (by norm_num [N]) (by norm_num [N])

/-- Non-vacuity witness from Table 1, Row 2 (`main.tex:167`):
4D Stock Price (`D = 4`, `x = {19, 19, 1, 39}`, `N = 2 · 10⁵`) jointly satisfies every standing
hypothesis of `flexflood_amortized_update_bound` (both natural log and base-2 log). -/
theorem nonvacuity_table1_stock4D :
    let x : Fin 4 → ℝ := ![19, 19, 1, 39]
    let N : ℝ := 200000
    (∀ d, 1 ≤ x d) ∧ totalCellsReal x = 14079 ∧ sumPartitionsReal x = 78 ∧
      totalCellsReal x < N ∧
      SatisfiesAssumptionTwo x N ∧ SatisfiesAssumptionTwoLog2 x N := by
  intro x N
  exact table1_assumptions_of_eval
    (fun d ↦ by fin_cases d <;> norm_num [x])
    (by rw [totalCellsReal_eq, Fin.prod_univ_four]; norm_num [x])
    (by rw [sumPartitionsReal_eq, Fin.sum_univ_four]; norm_num [x])
    (by norm_num [N]) (by norm_num [N]) (by norm_num [N])

/-- Non-vacuity witness from Table 1, Row 3 (`main.tex:168`):
5D Open Street Map (`D = 5`, `x = {17, 17, 13, 23, 1}`, `N = 10⁶`) jointly satisfies every
standing hypothesis of `flexflood_amortized_update_bound` (both natural log and base-2 log). -/
theorem nonvacuity_table1_osm5D :
    let x : Fin 5 → ℝ := ![17, 17, 13, 23, 1]
    let N : ℝ := 1000000
    (∀ d, 1 ≤ x d) ∧ totalCellsReal x = 86411 ∧ sumPartitionsReal x = 71 ∧
      totalCellsReal x < N ∧
      SatisfiesAssumptionTwo x N ∧ SatisfiesAssumptionTwoLog2 x N := by
  intro x N
  exact table1_assumptions_of_eval
    (fun d ↦ by fin_cases d <;> norm_num [x])
    (by rw [totalCellsReal_eq, Fin.prod_univ_five]; norm_num [x])
    (by rw [sumPartitionsReal_eq, Fin.sum_univ_five]; norm_num [x])
    (by norm_num [N]) (by norm_num [N]) (by norm_num [N])

/-- Concrete non-degenerate witness of an inhabited 3D `GridIndex` with nontrivial axis partitions
(`3 × 2 × 1 = 6` cells), `2` distinct stored vectors, a nontrivial `AxisTrace` starting at zero
potential (`u = 3` updates and `r = 1` merge re-partition under `Nmin = 18 = 6 x_d`,
`Mmax = 9 = 3 x_d`), and a well-formed non-empty `Cslib.DataStructure.BTree`. -/
theorem nonvacuity_concrete_grid_trace_and_btree :
    ∃ (G : GridIndex 3) (s₀ s₁ : AxisState) (tr : CellBTree ℕ Unit),
      G.totalCells = 6 ∧
      G.points.card = 2 ∧
      s₀.potential 3 = 0 ∧
      AxisTrace 3 18 9 s₀ s₁ 3 1 ∧
      Cslib.DataStructure.BTree.IsWF 2 tr ∧
      tr.size = 3 := by
  let p0 : AxisPartition := ⟨[0, 10], by simp⟩
  let p1 : AxisPartition := ⟨[5], by simp⟩
  let parts : Fin 3 → AxisPartition := ![p0, p1, AxisPartition.trivial]
  let v₁ : Fin 3 → ℝ := ![1, 2, 3]
  let v₂ : Fin 3 → ℝ := ![12, 8, 9]
  let G : GridIndex 3 := ((GridIndex.empty parts).insert v₁).insert v₂
  have hcells : G.totalCells = 6 := by
    dsimp only [G]
    rw [GridIndex.totalCells_eq, GridIndex.partitions_insert, GridIndex.partitions_insert,
      GridIndex.partitions_empty, Fin.prod_univ_three]
    rfl
  have hne : v₂ ≠ v₁ := by
    intro h
    have h0 := congrFun h 0
    norm_num [v₁, v₂] at h0
  have hpts : G.points.card = 2 := by
    classical
    have h1 : G.points = Insert.insert v₂ (Insert.insert v₁ ∅) := by
      dsimp only [G]
      rw [GridIndex.points_insert, GridIndex.points_insert, GridIndex.points_empty]
    rw [h1, Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
  let s₀ : AxisState := ⟨[10, 6, 5], 21, by norm_num⟩
  let s₁ : AxisState := ⟨[10, 6, 4], 20, by norm_num⟩
  let s₂ : AxisState := ⟨[10, 6, 3], 19, by norm_num⟩
  let s₃ : AxisState := ⟨[10, 6, 2], 18, by norm_num⟩
  let s₄ : AxisState := ⟨[10, 8], 18, by norm_num⟩
  have hpot0 : s₀.potential 3 = 0 := by
    unfold AxisState.potential
    have h10 : slicePotential (10 : ℝ) ((21 : ℝ) / 3) = 0 :=
      slicePotential_eq_zero_of_band (by norm_num) (by norm_num)
    have h6 : slicePotential (6 : ℝ) ((21 : ℝ) / 3) = 0 :=
      slicePotential_eq_zero_of_band (by norm_num) (by norm_num)
    have h5 : slicePotential (5 : ℝ) ((21 : ℝ) / 3) = 0 :=
      slicePotential_eq_zero_of_band (by norm_num) (by norm_num)
    simp [s₀, h10, h6, h5]
  have ht1 : AxisTrace 3 18 9 s₀ s₁ 1 0 :=
    AxisTrace.stepErase (AxisTrace.refl s₀) [10, 6] [] 4 20 (by norm_num) rfl rfl (by decide)
  have ht2 : AxisTrace 3 18 9 s₀ s₂ 2 0 :=
    AxisTrace.stepErase ht1 [10, 6] [] 3 19 (by norm_num) rfl rfl (by decide)
  have ht3 : AxisTrace 3 18 9 s₀ s₃ 3 0 :=
    AxisTrace.stepErase ht2 [10, 6] [] 2 18 (by norm_num) rfl rfl (by decide)
  have hmerge : AxisStep 3 s₃ s₄ :=
    AxisStep.mergeRight [10] [] 6 2 18 (by norm_num)
      (by rw [switchThreshold_eq]; norm_num)
      (by rw [mergeEqualizeThreshold_eq]; norm_num)
  have ht4 : AxisTrace 3 18 9 s₀ s₄ 3 1 :=
    AxisTrace.stepRepartition ht3 hmerge rfl (le_refl 18)
  let tr0 : CellBTree ℕ Unit :=
    Cslib.DataStructure.BTree.insert 2 30 ()
      (Cslib.DataStructure.BTree.insert 2 20 ()
        (Cslib.DataStructure.BTree.insert 2 10 () .leaf))
  have hwf0 : Cslib.DataStructure.BTree.IsWF 2 (.leaf : CellBTree ℕ Unit) := by
    refine ⟨by norm_num, by simp, fun h ↦ (h rfl).elim, by simp,
      Cslib.DataStructure.BTree.Balanced.leaf, by simp⟩
  have hwf_tr : Cslib.DataStructure.BTree.IsWF 2 tr0 :=
    ((hwf0.insert 10 ()).insert 20 ()).insert 30 ()
  have hsize_tr : tr0.size = 3 := by decide
  exact ⟨G, s₀, s₄, tr0, hcells, hpts, hpot0, ht4, hwf_tr, hsize_tr⟩

end Papers.arxiv_2411_09205

end
