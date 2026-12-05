module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LeftEndpoint
public import Papers.arxiv_2411_06997.DimensionalModel

/-!
# Explicit Predictor–Corrector Discretization for Cadmium Yellow Photodegradation

Explicit numerical discretizations for the dimensionless cadmium yellow photodegradation model on
$[0, 1] \times [0, 1]$ from Sections 3 (`\label{sec:Num_Method}`) and 4
(`\label{sec:Simulations}`) of Maurizio Ceseri, Roberto Natalini, and Mario Pezzella,
*An Integro-differential Model of Cadmium Yellow Photodegradation*
(`Ceseri_Natalini_Pezzella_Preprint.tex`): uniform unit-interval
grids and spatial prefix quadratures (`meshStep`, `meshNode`, `spatialLeftSum`, `spatialTrapSum`,
`spatialLiteralSum`), the repaired second-order Predictor–Corrector scheme (`pcAlpha`,
`pcPredStep`, `pcBeta`, `pcGamma`, `pcStep`, `pcSol`, `pcPred`), the literal manuscript PC scheme
(`pcLiteralSol`) and first-order solo predictor (`predOnlySol`), unconditional strict positivity,
repaired time-monotonicity, impermeable-node stationarity, spatial prefix agreement, and sharpness
witnesses.

## Main declarations

- **Meshes and spatial prefix sums**: `meshStep`, `meshNode`,
  `spatialLeftSum`, `spatialLeftSum_eq_compositeLeftEndpointSum`,
  `spatialTrapSum`, `spatialTrapSum_eq_compositeTrapezoidal`,
  `spatialLiteralSum`, `spatialLiteralSum_zero`.
- **Repaired PC scheme**: `pcAlpha`, `pcPredStep`,
  `meshStep_mul_sum_pcAlpha_eq_compositeLeftEndpointSum`, `pcBeta`,
  `pcGamma`, `meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal`,
  `pcStep`, `pcSol`, `pcSol_eq_exp_sum`,
  `pcSol_zero_space_eq_exp`, `pcPred`.
- **Literal PC scheme and solo predictor**: `pcLiteralBeta`,
  `pcLiteralGamma`, `pcLiteralStep`, `pcLiteralSol`,
  `predOnlySol`, `predOnlySol_eq_exp_sum`.
- **Qualitative properties and witnesses**: `pcSol_pos`,
  `pcLiteralSol_pos`, `predOnlySol_pos`, `pcSol_antitone`,
  `pcLiteralSol_antitone`, `predOnlySol_antitone`,
  `pcSol_eq_one_of_water_eq_zero`, `pcSol_eq_of_eq_le`,
  `pcSol_one_gt_one_of_neg`, `exists_not_antitone_pcSol`,
  `pcLiteralSol_one_zero_ne_pcSol`.

## Source correspondence

- Section 3 (`\label{sec:Num_Method}`, `lines 225–249`): uniform unit-interval grids (`meshStep`,
  `meshNode`), explicit Predictor–Corrector discretization `\eqref{eq:PC method ADIM}`
  (`lines 227–240`), and the unconditional positivity and monotonicity theorem (`lines 244–249`).
- Subsection 3.1 (`lines 274–278`): first-order solo predictor `\eqref{eq:solo_predictor}`
  (`lines 275–277`: `predOnlySol`).
- Section 4 (`\label{sec:Simulations}`, Test 4 `\label{defn: WPT}`, `lines 557–564`): exact
  impermeable-node stationarity (`pcSol_eq_one_of_water_eq_zero`) and discrete prefix agreement
  (`pcSol_eq_of_eq_le`).

## Formalization notes

- **Sign hypothesis $\xi w(z_j) \ge 0$ and zero-irradiance accumulator in Theorem 3.1 (lines
  244–249)**: `lines 244–246` claim $I(\lambda) \ge 0$ alone makes $\{c_n^j\}_{n \in \mathbb{N}_0}$
  non-increasing in $n$, and `line 248` writes $\gamma_{n+1}^j > 0$ (which vanishes when
  $I \equiv 0$). When $\xi w(z_j) < 0$ and $I > 0$, $c_1^j > 1 = c_0^j$
  (`pcSol_one_gt_one_of_neg`, `exists_not_antitone_pcSol`). Adding $0 \le \xi \cdot w(z_j)$
  restores non-increasing time-monotonicity (`pcSol_antitone`, `pcLiteralSol_antitone`,
  `predOnlySol_antitone`).
- **Degenerate $j = 0$ boundary term in Equation (3.2) (lines 231–232)**: Writing
  $c_n^0 + 2 \sum_{r=1}^{j-1} c_n^r + c_n^j$ at $j = 0$ yields $2 c_n^0$, introducing a spurious
  $O(\Delta z)$ optical depth $\Delta z \cdot c_n^0$ (`spatialLiteralSum_zero`,
  `pcLiteralSol_one_zero_ne_pcSol`) for $\int_0^0 c(\zeta, t)\,d\zeta = 0$. Setting the $j = 0$
  prefix sum to $0$ (`spatialTrapSum`) matches `intervalIntegral.compositeTrapezoidal` for all
  $j \in \mathbb{N}$ (`spatialTrapSum_eq_compositeTrapezoidal`) while agreeing with
  `spatialLiteralSum` for all $j > 0$ (`spatialLiteralSum_eq_spatialTrapSum_of_pos`).
-/
@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2411_06997
noncomputable section

/-! ### 1. Uniform Unit-Interval Mesh Helpers and Spatial Quadrature Bridges -/

/-- Uniform unit-interval mesh step `1 / N`, vanishing at `N = 0`. -/
def meshStep (N : ℕ) : ℝ := 1 / (N : ℝ)
theorem meshStep_def (N : ℕ) : meshStep N = 1 / (N : ℝ) := rfl
@[simp, grind =] theorem meshStep_zero : meshStep 0 = 0 := by simp [meshStep_def]
@[simp, grind =] theorem meshStep_one : meshStep 1 = 1 := by simp [meshStep_def]

theorem meshStep_nonneg (N : ℕ) : 0 ≤ meshStep N := by rw [meshStep_def]; positivity
theorem meshStep_pos {N : ℕ} (hN : 0 < N) : 0 < meshStep N := by
  rw [meshStep_def]; exact one_div_pos.mpr (Nat.cast_pos.mpr hN)
theorem natCast_mul_meshStep {N : ℕ} (hN : 0 < N) : (N : ℝ) * meshStep N = 1 := by
  rw [meshStep_def, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')]

/-- Bridges from `meshStep` to `Quadrature.leftEndpointStep` and `intervalIntegral.trapezoidalStep`
on `[0, 1]`. -/
theorem meshStep_eq_leftEndpointStep (N : ℕ) : meshStep N = Quadrature.leftEndpointStep 0 1 N := by
  rw [meshStep_def, Quadrature.leftEndpointStep_def, sub_zero]
theorem meshStep_eq_trapezoidalStep (N : ℕ) :
    meshStep N = intervalIntegral.trapezoidalStep 0 1 N := by
  rw [meshStep_def, intervalIntegral.trapezoidalStep_def, sub_zero]

/-- The `k`-th uniform grid node `k * meshStep N` on `[0, 1]`. -/
def meshNode (N k : ℕ) : ℝ := (k : ℝ) * meshStep N
theorem meshNode_def (N k : ℕ) : meshNode N k = (k : ℝ) * meshStep N := rfl
@[simp, grind =] theorem meshNode_zero (N : ℕ) : meshNode N 0 = 0 := by simp [meshNode_def]

theorem meshNode_self {N : ℕ} (hN : 0 < N) : meshNode N N = 1 := by
  rw [meshNode_def, natCast_mul_meshStep hN]
theorem meshNode_succ (N k : ℕ) : meshNode N (k + 1) = meshNode N k + meshStep N := by
  rw [meshNode_def, meshNode_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
theorem meshNode_nonneg (N k : ℕ) : 0 ≤ meshNode N k :=
  mul_nonneg (Nat.cast_nonneg k) (meshStep_nonneg N)
theorem meshNode_mono (N : ℕ) : Monotone (meshNode N) := fun _ _ hjk ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (meshStep_nonneg N)

/-- Every grid node `meshNode N k` with `k ≤ N` lies in `[0, 1]` (for all `N : ℕ`). -/
theorem meshNode_mem_Icc {N k : ℕ} (hk : k ≤ N) : meshNode N k ∈ Icc 0 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [meshNode_def]
  · exact ⟨meshNode_nonneg N k, (meshNode_mono N hk).trans_eq (meshNode_self hN)⟩

/-- Bridges from `meshNode` to `intervalIntegral.trapezoidalNode` and
`Quadrature.leftEndpointNode` on `[0, 1]`. -/
theorem meshNode_eq_trapezoidalNode (N k : ℕ) :
    meshNode N k = intervalIntegral.trapezoidalNode 0 1 N k := by
  rw [meshNode_def, intervalIntegral.trapezoidalNode_def, meshStep_eq_trapezoidalStep, zero_add]
theorem meshNode_eq_leftEndpointNode (N : ℕ) (k : Fin N) :
    meshNode N k.1 = Quadrature.leftEndpointNode 0 1 N k := by
  rw [meshNode_def, Quadrature.leftEndpointNode_def, meshStep_eq_leftEndpointStep, zero_add]

/-- Endpoint-and-interior expansion of `intervalIntegral.compositeTrapezoidal` on `[0, 1]` in terms
of `meshStep` and `meshNode` for `0 < N`. -/
theorem compositeTrapezoidal_unit_eq_meshStep {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) :
    intervalIntegral.compositeTrapezoidal f 0 1 N =
      (meshStep N / 2) *
        (f (meshNode N 0) + 2 * (∑ l ∈ Finset.Ico 1 N, f (meshNode N l)) + f (meshNode N N)) := by
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 1 hN.ne',
    ← meshStep_eq_trapezoidalStep, meshNode_zero, meshNode_self hN,
    Finset.sum_congr rfl fun l _ ↦ by rw [← meshNode_eq_trapezoidalNode]]
  ring

/-- Discrete spatial left-endpoint prefix sum `Δz * ∑_{r=0}^{j-1} u_r` on `[0, z_j]`. -/
def spatialLeftSum (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ := meshStep N_z * ∑ r ∈ Finset.range j, u r
theorem spatialLeftSum_def (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    spatialLeftSum N_z u j = meshStep N_z * ∑ r ∈ Finset.range j, u r := rfl
@[simp, grind =] theorem spatialLeftSum_zero (N_z : ℕ) (u : ℕ → ℝ) :
    spatialLeftSum N_z u 0 = 0 := by simp [spatialLeftSum_def]

theorem spatialLeftSum_congr {N_z j : ℕ} {u v : ℕ → ℝ} (huv : ∀ r < j, u r = v r) :
    spatialLeftSum N_z u j = spatialLeftSum N_z v j :=
  congrArg _ (Finset.sum_congr rfl fun r hr ↦ huv r (Finset.mem_range.mp hr))
theorem spatialLeftSum_nonneg {N_z j : ℕ} {u : ℕ → ℝ} (hu : ∀ r < j, 0 ≤ u r) :
    0 ≤ spatialLeftSum N_z u j :=
  mul_nonneg (meshStep_nonneg N_z) (Finset.sum_nonneg fun r hr ↦ hu r (Finset.mem_range.mp hr))

/-- Uniform perturbation bound `|spatialLeftSum N_z u j - spatialLeftSum N_z v j| ≤ z_j * ε`. -/
theorem abs_spatialLeftSum_sub_le {N_z j : ℕ} {u v : ℕ → ℝ} {ε : ℝ}
    (huv : ∀ r < j, |u r - v r| ≤ ε) :
    |spatialLeftSum N_z u j - spatialLeftSum N_z v j| ≤ meshNode N_z j * ε := by
  rw [spatialLeftSum_def, spatialLeftSum_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (meshStep_nonneg N_z)]
  have hsum : |∑ r ∈ Finset.range j, (u r - v r)| ≤ (j : ℝ) * ε := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r hr ↦ huv r (Finset.mem_range.mp hr))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum (meshStep_nonneg N_z)).trans_eq (by rw [meshNode_def]; ring)

/-- Exact bridge from `spatialLeftSum` to `Quadrature.compositeLeftEndpointSum` on `[0, z_j]` for
every `j : ℕ` (including `j = 0`). -/
theorem spatialLeftSum_eq_compositeLeftEndpointSum {N_z j : ℕ} {u : ℕ → ℝ} {f : ℝ → ℝ}
    (hu : ∀ r < j, u r = f (meshNode N_z r)) :
    spatialLeftSum N_z u j = Quadrature.compositeLeftEndpointSum f 0 (meshNode N_z j) j := by
  have hquad := Quadrature.compositeLeftEndpointSum_add_natCast_mul f 0 (meshStep N_z) j
  rw [zero_add, ← meshNode_def] at hquad
  rw [hquad, spatialLeftSum_def]
  exact congrArg _ (Finset.sum_congr rfl fun r hr ↦ by
    rw [zero_add, ← meshNode_def, hu r (Finset.mem_range.mp hr)])

/-- Repaired discrete spatial trapezoidal prefix sum on `[0, z_j]`, equal to `0` at `j = 0` and
`(Δz / 2) * (u_0 + 2 * ∑_{r=1}^{j-1} u_r + u_j)` for `j > 0`. -/
def spatialTrapSum (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j)
theorem spatialTrapSum_def (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    spatialTrapSum N_z u j =
      if j = 0 then 0 else (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) :=
  rfl
@[simp, grind =] theorem spatialTrapSum_zero (N_z : ℕ) (u : ℕ → ℝ) :
    spatialTrapSum N_z u 0 = 0 := by simp [spatialTrapSum_def]

theorem spatialTrapSum_of_ne_zero {j : ℕ} (hj : j ≠ 0) (N_z : ℕ) (u : ℕ → ℝ) :
    spatialTrapSum N_z u j =
      (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) := by
  simp [spatialTrapSum_def, hj]
theorem spatialTrapSum_congr {N_z j : ℕ} {u v : ℕ → ℝ} (huv : ∀ r ≤ j, u r = v r) :
    spatialTrapSum N_z u j = spatialTrapSum N_z v j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [spatialTrapSum_of_ne_zero hj, spatialTrapSum_of_ne_zero hj, huv 0 (Nat.zero_le j),
      huv j le_rfl, Finset.sum_congr rfl fun r hr ↦ huv r (Finset.mem_Ico.mp hr).2.le]
theorem spatialTrapSum_nonneg {N_z j : ℕ} {u : ℕ → ℝ} (hu : ∀ r ≤ j, 0 ≤ u r) :
    0 ≤ spatialTrapSum N_z u j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [spatialTrapSum_of_ne_zero hj]
    exact mul_nonneg (div_nonneg (meshStep_nonneg N_z) zero_le_two)
      (add_nonneg (add_nonneg (hu 0 (Nat.zero_le j))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun r hr ↦ hu r (Finset.mem_Ico.mp hr).2.le)))
        (hu j le_rfl))

/-- Uniform perturbation bound `|spatialTrapSum N_z u j - spatialTrapSum N_z v j| ≤ z_j * ε` for
all `j : ℕ`. -/
theorem abs_spatialTrapSum_sub_le {N_z j : ℕ} {u v : ℕ → ℝ} {ε : ℝ}
    (huv : ∀ r ≤ j, |u r - v r| ≤ ε) :
    |spatialTrapSum N_z u j - spatialTrapSum N_z v j| ≤ meshNode N_z j * ε := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hstep : 0 ≤ meshStep N_z / 2 := div_nonneg (meshStep_nonneg N_z) zero_le_two
    rw [spatialTrapSum_of_ne_zero hj, spatialTrapSum_of_ne_zero hj]
    have hdiff : (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) -
        (meshStep N_z / 2) * (v 0 + 2 * (∑ r ∈ Finset.Ico 1 j, v r) + v j) =
        (meshStep N_z / 2) * ((u 0 - v 0) + 2 * (∑ r ∈ Finset.Ico 1 j, (u r - v r)) +
          (u j - v j)) := by rw [Finset.sum_sub_distrib]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hstep]
    have hsum : |∑ r ∈ Finset.Ico 1 j, (u r - v r)| ≤ ((j : ℝ) - 1) * ε := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r hr ↦ huv r (Finset.mem_Ico.mp hr).2.le)).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj), Nat.cast_one]
    have hinner : |(u 0 - v 0) + 2 * (∑ r ∈ Finset.Ico 1 j, (u r - v r)) + (u j - v j)| ≤
        2 * (j : ℝ) * ε := by
      have h1 := abs_add_le ((u 0 - v 0) + 2 * (∑ r ∈ Finset.Ico 1 j, (u r - v r))) (u j - v j)
      have h2 := abs_add_le (u 0 - v 0) (2 * (∑ r ∈ Finset.Ico 1 j, (u r - v r)))
      have h3 : |2 * (∑ r ∈ Finset.Ico 1 j, (u r - v r))| =
          2 * |∑ r ∈ Finset.Ico 1 j, (u r - v r)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [huv 0 (Nat.zero_le j), huv j le_rfl]
    exact (mul_le_mul_of_nonneg_left hinner hstep).trans_eq (by rw [meshNode_def]; ring)

/-- Exact bridge from `spatialTrapSum` to `intervalIntegral.compositeTrapezoidal` on `[0, z_j]` for
every `j : ℕ` (covering `j = 0`, `j = 1`, and `j ≥ 2`). -/
theorem spatialTrapSum_eq_compositeTrapezoidal {N_z j : ℕ} {u : ℕ → ℝ} {f : ℝ → ℝ}
    (hu : ∀ r ≤ j, u r = f (meshNode N_z r)) :
    spatialTrapSum N_z u j = intervalIntegral.compositeTrapezoidal f 0 (meshNode N_z j) j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hstep : intervalIntegral.trapezoidalStep 0 (meshNode N_z j) j = meshStep N_z := by
      rw [intervalIntegral.trapezoidalStep_def, sub_zero, meshNode_def,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hj)]
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 (meshNode N_z j) hj, hstep,
      spatialTrapSum_of_ne_zero hj]
    have h0 : u 0 = f 0 := by simpa [meshNode_zero] using hu 0 (Nat.zero_le j)
    have hsum :
        (∑ r ∈ Finset.Ico 1 j, f (intervalIntegral.trapezoidalNode 0 (meshNode N_z j) j r)) =
          ∑ r ∈ Finset.Ico 1 j, u r :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [intervalIntegral.trapezoidalNode_def, hstep, zero_add, ← meshNode_def,
          hu r (Finset.mem_Ico.mp hr).2.le]
    rw [hsum, h0, hu j le_rfl]; ring

/-- Literal spatial prefix sum `(Δz / 2) * (u_0 + 2 * ∑_{r=1}^{j-1} u_r + u_j)`, evaluating to
`Δz * u_0` at `j = 0` instead of `0`. -/
def spatialLiteralSum (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j)
theorem spatialLiteralSum_def (N_z : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    spatialLiteralSum N_z u j =
      (meshStep N_z / 2) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) := rfl

/-- At `j = 0`, `spatialLiteralSum` equals the spurious term `meshStep N_z * u 0`. -/
@[simp, grind =] theorem spatialLiteralSum_zero (N_z : ℕ) (u : ℕ → ℝ) :
    spatialLiteralSum N_z u 0 = meshStep N_z * u 0 := by
  rw [spatialLiteralSum_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty]; ring

/-- For every `0 < j`, `spatialLiteralSum` coincides with the repaired `spatialTrapSum`. -/
theorem spatialLiteralSum_eq_spatialTrapSum_of_pos {j : ℕ} (hj : 0 < j) (N_z : ℕ) (u : ℕ → ℝ) :
    spatialLiteralSum N_z u j = spatialTrapSum N_z u j := by
  rw [spatialLiteralSum_def, spatialTrapSum_of_ne_zero hj.ne']

theorem spatialLiteralSum_congr {N_z j : ℕ} {u v : ℕ → ℝ} (huv : ∀ r ≤ j, u r = v r) :
    spatialLiteralSum N_z u j = spatialLiteralSum N_z v j := by
  rw [spatialLiteralSum_def, spatialLiteralSum_def, huv 0 (Nat.zero_le j), huv j le_rfl,
    Finset.sum_congr rfl fun r hr ↦ huv r (Finset.mem_Ico.mp hr).2.le]
theorem spatialLiteralSum_nonneg {N_z j : ℕ} {u : ℕ → ℝ} (hu : ∀ r ≤ j, 0 ≤ u r) :
    0 ≤ spatialLiteralSum N_z u j :=
  mul_nonneg (div_nonneg (meshStep_nonneg N_z) zero_le_two)
    (add_nonneg (add_nonneg (hu 0 (Nat.zero_le j))
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun r hr ↦ hu r (Finset.mem_Ico.mp hr).2.le)))
      (hu j le_rfl))

/-! ### 2. Repaired Explicit Predictor–Corrector Scheme -/

/-- Predictor discrete Beer–Lambert intensity `α^{j,l}` built from `adimIntensity` and
`spatialLeftSum`. -/
def pcAlpha (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) : ℝ :=
  adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialLeftSum N_z u j)
theorem pcAlpha_def (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) :
    pcAlpha μ I ε_ν ε_g N_z N_lam u j l =
      adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialLeftSum N_z u j) :=
  rfl
@[simp, grind =] theorem pcAlpha_zero_space (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ)
    (u : ℕ → ℝ) (l : ℕ) : pcAlpha μ I ε_ν ε_g N_z N_lam u 0 l = I (meshNode N_lam l) := by
  simp [pcAlpha_def]

/-- Explicit exponential representation of `pcAlpha`. -/
theorem pcAlpha_eq_exp (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) :
    pcAlpha μ I ε_ν ε_g N_z N_lam u j l =
      I (meshNode N_lam l) * Real.exp (-μ * meshStep N_z *
        (ε_ν (meshNode N_lam l) * (∑ r ∈ Finset.range j, u r) +
          (j : ℝ) * ε_g (meshNode N_lam l))) := by
  rw [pcAlpha_def, adimIntensity_def, spatialLeftSum_def, meshNode_def N_z j]
  exact congrArg (I (meshNode N_lam l) * Real.exp ·) (by ring)

theorem pcAlpha_nonneg {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ} {u : ℕ → ℝ} {j l : ℕ}
    (hI : 0 ≤ I (meshNode N_lam l)) : 0 ≤ pcAlpha μ I ε_ν ε_g N_z N_lam u j l :=
  adimIntensity_nonneg hI
theorem pcAlpha_pos {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ} {u : ℕ → ℝ} {j l : ℕ}
    (hI : 0 < I (meshNode N_lam l)) : 0 < pcAlpha μ I ε_ν ε_g N_z N_lam u j l :=
  adimIntensity_pos hI

/-- Explicit rectangular-rule predictor step operator mapping a spatial profile `u` to its
predicted profile at the next time level. -/
def pcPredStep (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j * Real.exp (-meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z j) *
    ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l))
theorem pcPredStep_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      u j * Real.exp (-meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z j) *
        ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l)) := rfl

/-- Exact bridge from the predictor wavelength sum to `Quadrature.compositeLeftEndpointSum` on
`[0, 1]` for `0 < N_lam`. -/
theorem meshStep_mul_sum_pcAlpha_eq_compositeLeftEndpointSum
    (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z : ℕ) {N_lam : ℕ} (hN_lam : 0 < N_lam) (u : ℕ → ℝ) (j : ℕ) :
    meshStep N_lam *
        ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l) =
      Quadrature.compositeLeftEndpointSum
        (fun lam ↦ eilersPeeters
          (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) (spatialLeftSum N_z u j)))
        0 1 N_lam := by
  rw [Quadrature.compositeLeftEndpointSum_unit_eq_range _ hN_lam, ← meshStep_def]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
    rw [pcAlpha_def, meshNode_def N_lam l, meshStep_def, mul_one_div])

/-- Predictor step expressed via `Quadrature.compositeLeftEndpointSum` for `0 < N_lam`. -/
theorem pcPredStep_eq_exp_compositeLeftEndpointSum
    (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t : ℕ) {N_lam : ℕ} (hN_lam : 0 < N_lam)
    (u : ℕ → ℝ) (j : ℕ) :
    pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      u j * Real.exp (-meshStep N_t * ξ * w (meshNode N_z j) *
        Quadrature.compositeLeftEndpointSum
          (fun lam ↦ eilersPeeters
            (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) (spatialLeftSum N_z u j)))
          0 1 N_lam) := by
  rw [pcPredStep_def, ← meshStep_mul_sum_pcAlpha_eq_compositeLeftEndpointSum μ I ε_ν ε_g N_z
    hN_lam u j]
  exact congrArg (u j * Real.exp ·) (by ring)

private lemma pcPredStep_congr {ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam j : ℕ}
    {u₁ u₂ : ℕ → ℝ} (hw : w₁ (meshNode N_z j) = w₂ (meshNode N_z j))
    (hu : ∀ r ≤ j, u₁ r = u₂ r) :
    pcPredStep ξ μ w₁ I ε_ν ε_g N_z N_t N_lam u₁ j =
      pcPredStep ξ μ w₂ I ε_ν ε_g N_z N_t N_lam u₂ j := by
  rw [pcPredStep_def, pcPredStep_def, hw, hu j le_rfl]
  refine congrArg (u₂ j * Real.exp ·) (congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_))
  rw [pcAlpha_def, pcAlpha_def, spatialLeftSum_congr (fun r hr ↦ hu r hr.le)]

/-- Repaired corrector discrete Beer–Lambert intensity `β^{j,l}` built from `adimIntensity` and
`spatialTrapSum`. -/
def pcBeta (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) : ℝ :=
  adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialTrapSum N_z u j)
theorem pcBeta_def (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) :
    pcBeta μ I ε_ν ε_g N_z N_lam u j l =
      adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialTrapSum N_z u j) :=
  rfl
@[simp, grind =] theorem pcBeta_zero_space (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ)
    (u : ℕ → ℝ) (l : ℕ) : pcBeta μ I ε_ν ε_g N_z N_lam u 0 l = I (meshNode N_lam l) := by
  simp [pcBeta_def]

/-- For `0 < j`, `pcBeta` matches the explicit trapezoidal-sum exponential formula. -/
theorem pcBeta_eq_exp_of_pos (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ)
    {j : ℕ} (hj : 0 < j) (l : ℕ) :
    pcBeta μ I ε_ν ε_g N_z N_lam u j l =
      I (meshNode N_lam l) * Real.exp (-μ * (meshStep N_z / 2) *
        (ε_ν (meshNode N_lam l) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) +
          2 * (j : ℝ) * ε_g (meshNode N_lam l))) := by
  rw [pcBeta_def, adimIntensity_def, spatialTrapSum_of_ne_zero hj.ne', meshNode_def N_z j]
  exact congrArg (I (meshNode N_lam l) * Real.exp ·) (by ring)

theorem pcBeta_nonneg {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ} {u : ℕ → ℝ} {j l : ℕ}
    (hI : 0 ≤ I (meshNode N_lam l)) : 0 ≤ pcBeta μ I ε_ν ε_g N_z N_lam u j l :=
  adimIntensity_nonneg hI
theorem pcBeta_pos {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ} {u : ℕ → ℝ} {j l : ℕ}
    (hI : 0 < I (meshNode N_lam l)) : 0 < pcBeta μ I ε_ν ε_g N_z N_lam u j l :=
  adimIntensity_pos hI

private lemma trap_pair_nonneg {N_lam : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ l ≤ N_lam, 0 ≤ a l) (hb : ∀ l ≤ N_lam, 0 ≤ b l) :
    0 ≤ eilersPeeters (a 0) + eilersPeeters (b 0) +
      2 * (∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a l) + eilersPeeters (b l))) +
      eilersPeeters (a N_lam) + eilersPeeters (b N_lam) := by
  have hsum : 0 ≤ ∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a l) + eilersPeeters (b l)) :=
    Finset.sum_nonneg fun l hl ↦ add_nonneg
      (eilersPeeters_nonneg_iff.mpr (ha l (Finset.mem_Ico.mp hl).2.le))
      (eilersPeeters_nonneg_iff.mpr (hb l (Finset.mem_Ico.mp hl).2.le))
  linarith [eilersPeeters_nonneg_iff.mpr (ha 0 (Nat.zero_le N_lam)),
    eilersPeeters_nonneg_iff.mpr (hb 0 (Nat.zero_le N_lam)),
    eilersPeeters_nonneg_iff.mpr (ha N_lam le_rfl),
    eilersPeeters_nonneg_iff.mpr (hb N_lam le_rfl)]

private lemma trap_pair_pos {N_lam : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ l ≤ N_lam, 0 ≤ a l) (hb : ∀ l ≤ N_lam, 0 ≤ b l) (ha0 : 0 < a 0) (hb0 : 0 < b 0) :
    0 < eilersPeeters (a 0) + eilersPeeters (b 0) +
      2 * (∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a l) + eilersPeeters (b l))) +
      eilersPeeters (a N_lam) + eilersPeeters (b N_lam) := by
  have hsum : 0 ≤ ∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a l) + eilersPeeters (b l)) :=
    Finset.sum_nonneg fun l hl ↦ add_nonneg
      (eilersPeeters_nonneg_iff.mpr (ha l (Finset.mem_Ico.mp hl).2.le))
      (eilersPeeters_nonneg_iff.mpr (hb l (Finset.mem_Ico.mp hl).2.le))
  linarith [eilersPeeters_pos_iff.mpr ha0, eilersPeeters_pos_iff.mpr hb0,
    eilersPeeters_nonneg_iff.mpr (ha N_lam le_rfl),
    eilersPeeters_nonneg_iff.mpr (hb N_lam le_rfl)]

private lemma trap_pair_congr {N_lam : ℕ} {a₁ a₂ b₁ b₂ : ℕ → ℝ}
    (ha : ∀ l, a₁ l = a₂ l) (hb : ∀ l, b₁ l = b₂ l) :
    eilersPeeters (a₁ 0) + eilersPeeters (b₁ 0) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a₁ l) + eilersPeeters (b₁ l))) +
        eilersPeeters (a₁ N_lam) + eilersPeeters (b₁ N_lam) =
      eilersPeeters (a₂ 0) + eilersPeeters (b₂ 0) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam, (eilersPeeters (a₂ l) + eilersPeeters (b₂ l))) +
        eilersPeeters (a₂ N_lam) + eilersPeeters (b₂ N_lam) := by simp_rw [ha, hb]

/-- Repaired corrector wavelength trapezoidal accumulator `γ_{n+1}^j` combining `u` and its
predicted profile `p = pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u`. -/
def pcGamma (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  let p := pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u
  eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j 0) +
    eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j 0) +
    2 * (∑ l ∈ Finset.Ico 1 N_lam,
      (eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j l) +
        eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j l))) +
    eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j N_lam) +
    eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j N_lam)
theorem pcGamma_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      let p := pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u
      eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j 0) +
        eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j 0) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam,
          (eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j l) +
            eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j l))) +
        eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam u j N_lam) +
        eilersPeeters (pcBeta μ I ε_ν ε_g N_z N_lam p j N_lam) := rfl

/-- Exact bridge from `(meshStep N_lam / 2) * pcGamma` to the sum of the two unit-interval
`intervalIntegral.compositeTrapezoidal` wavelength quadratures for `0 < N_lam`. -/
theorem meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal
    (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t : ℕ) {N_lam : ℕ} (hN_lam : 0 < N_lam)
    (u : ℕ → ℝ) (j : ℕ) :
    (meshStep N_lam / 2) * pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      intervalIntegral.compositeTrapezoidal
        (fun lam ↦ eilersPeeters
          (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) (spatialTrapSum N_z u j)))
        0 1 N_lam +
      intervalIntegral.compositeTrapezoidal
        (fun lam ↦ eilersPeeters
          (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j)
            (spatialTrapSum N_z (pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u) j)))
        0 1 N_lam := by
  rw [compositeTrapezoidal_unit_eq_meshStep hN_lam, compositeTrapezoidal_unit_eq_meshStep hN_lam,
    pcGamma_def]
  simp_rw [pcBeta_def]; rw [Finset.sum_add_distrib]; ring

/-- Nonnegativity and strict positivity of `pcGamma` on wavelength nodes `l ≤ N_lam`. -/
theorem pcGamma_nonneg {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam : ℕ} {u : ℕ → ℝ} {j : ℕ}
    (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) :
    0 ≤ pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j :=
  trap_pair_nonneg (fun _ hl ↦ pcBeta_nonneg (hI _ hl)) (fun _ hl ↦ pcBeta_nonneg (hI _ hl))
theorem pcGamma_pos {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam : ℕ} {u : ℕ → ℝ} {j : ℕ}
    (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) (hI0 : 0 < I 0) :
    0 < pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j := by
  have hI0' : 0 < I (meshNode N_lam 0) := by simpa [meshNode_zero] using hI0
  exact trap_pair_pos (fun _ hl ↦ pcBeta_nonneg (hI _ hl)) (fun _ hl ↦ pcBeta_nonneg (hI _ hl))
    (pcBeta_pos hI0') (pcBeta_pos hI0')

/-- Single time-step update operator of the repaired Predictor–Corrector scheme. -/
def pcStep (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j * Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
    pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j)
theorem pcStep_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      u j * Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
        pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j) := rfl

/-- Repaired corrector step expressed via `intervalIntegral.compositeTrapezoidal` for `0 < N_lam`.
-/
theorem pcStep_eq_exp_compositeTrapezoidal
    (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t : ℕ) {N_lam : ℕ} (hN_lam : 0 < N_lam)
    (u : ℕ → ℝ) (j : ℕ) :
    pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      u j * Real.exp (-(meshStep N_t / 2) * ξ * w (meshNode N_z j) *
        (intervalIntegral.compositeTrapezoidal
          (fun lam ↦ eilersPeeters
            (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) (spatialTrapSum N_z u j)))
          0 1 N_lam +
        intervalIntegral.compositeTrapezoidal
          (fun lam ↦ eilersPeeters
            (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j)
              (spatialTrapSum N_z (pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u) j)))
          0 1 N_lam)) := by
  rw [pcStep_def, ← meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal ξ μ w I ε_ν ε_g N_z N_t
    hN_lam u j]
  exact congrArg (u j * Real.exp ·) (by ring)

private lemma pcStep_congr {ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam j : ℕ}
    {u₁ u₂ : ℕ → ℝ} (hw : ∀ r ≤ j, w₁ (meshNode N_z r) = w₂ (meshNode N_z r))
    (hu : ∀ r ≤ j, u₁ r = u₂ r) :
    pcStep ξ μ w₁ I ε_ν ε_g N_z N_t N_lam u₁ j =
      pcStep ξ μ w₂ I ε_ν ε_g N_z N_t N_lam u₂ j := by
  rw [pcStep_def, pcStep_def, hu j le_rfl, hw j le_rfl]
  refine congrArg (u₂ j * Real.exp ·) (congrArg _ (trap_pair_congr (fun _ ↦ ?_) (fun _ ↦ ?_)))
  · rw [pcBeta_def, pcBeta_def, spatialTrapSum_congr hu]
  · rw [pcBeta_def, pcBeta_def, spatialTrapSum_congr fun r hr ↦
      pcPredStep_congr (hw r hr) (fun s hs ↦ hu s (hs.trans hr))]

/-- Repaired explicit Predictor–Corrector numerical solution `c_n^j` with unit initial data
`c_0^j = 1`. -/
def pcSol (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n)
@[simp, grind =] theorem pcSol_zero (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam j : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam 0 j = 1 := rfl
@[simp, grind =] theorem pcSol_succ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j := rfl

theorem pcSol_succ_eq_exp (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j *
        Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
          pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j) := rfl

/-- Closed-form telescoping exponential representation of `pcSol` over `m ∈ Finset.range n`. -/
theorem pcSol_eq_exp_sum (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j =
      Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
        ∑ m ∈ Finset.range n,
          pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pcSol_succ_eq_exp, ih, ← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- Exact closed-form representation of `pcSol` at the illuminated surface `j = 0` for `0 < N_lam`.
-/
theorem pcSol_zero_space_eq_exp (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t : ℕ)
    {N_lam : ℕ} (hN_lam : 0 < N_lam) (n : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n 0 =
      Real.exp (-meshNode N_t n * ξ * w 0 *
        intervalIntegral.compositeTrapezoidal (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam) := by
  have hgamma (m : ℕ) : (meshStep N_lam / 2) *
      pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) 0 =
      2 * intervalIntegral.compositeTrapezoidal (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam := by
    rw [meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal ξ μ w I ε_ν ε_g N_z N_t hN_lam _ 0]
    simp [two_mul]
  rw [pcSol_eq_exp_sum, meshNode_zero]; refine congrArg Real.exp ?_
  have hpull : ∀ m ∈ Finset.range n,
      -(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w 0 *
        pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) 0 =
      -meshStep N_t * ξ * w 0 *
        intervalIntegral.compositeTrapezoidal (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam := by
    intro m _; linear_combination -(meshStep N_t / 2) * ξ * w 0 * hgamma m
  rw [Finset.mul_sum, Finset.sum_congr rfl hpull, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, meshNode_def]; ring

/-- Predictor stage `p_{n+1}^j` generated from the `n`-th repaired PC iterate. -/
def pcPred (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) : ℝ :=
  pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j
theorem pcPred_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcPred ξ μ w I ε_ν ε_g N_z N_t N_lam n j =
      pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j := rfl

/-! ### 3. Literal Manuscript PC Scheme and Solo Predictor Scheme -/

/-- Literal corrector discrete Beer–Lambert intensity built with `spatialLiteralSum` at all `j ≥ 0`.
-/
def pcLiteralBeta (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) : ℝ :=
  adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialLiteralSum N_z u j)
theorem pcLiteralBeta_def (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) :
    pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l =
      adimIntensity μ I ε_ν ε_g (meshNode N_lam l) (meshNode N_z j) (spatialLiteralSum N_z u j) :=
  rfl

/-- Explicit exponential formula for `pcLiteralBeta`, valid literally for all `j : ℕ`. -/
theorem pcLiteralBeta_eq_exp (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ) (j l : ℕ) :
    pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l =
      I (meshNode N_lam l) * Real.exp (-μ * (meshStep N_z / 2) *
        (ε_ν (meshNode N_lam l) * (u 0 + 2 * (∑ r ∈ Finset.Ico 1 j, u r) + u j) +
          2 * (j : ℝ) * ε_g (meshNode N_lam l))) := by
  rw [pcLiteralBeta_def, adimIntensity_def, spatialLiteralSum_def, meshNode_def N_z j]
  exact congrArg (I (meshNode N_lam l) * Real.exp ·) (by ring)

/-- At `j = 0`, `pcLiteralBeta` retains the spurious attenuation factor
`exp (-μ * (ε_ν (λ_l) * (Δz * u 0)))`. -/
@[simp, grind =] theorem pcLiteralBeta_zero_space (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ)
    (u : ℕ → ℝ) (l : ℕ) :
    pcLiteralBeta μ I ε_ν ε_g N_z N_lam u 0 l =
      I (meshNode N_lam l) * Real.exp (-μ * (ε_ν (meshNode N_lam l) * (meshStep N_z * u 0))) := by
  simp [pcLiteralBeta_def, adimIntensity_def]

/-- For every `0 < j`, `pcLiteralBeta` equals the repaired `pcBeta`. -/
theorem pcLiteralBeta_eq_pcBeta_of_pos (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (N_z N_lam : ℕ) (u : ℕ → ℝ)
    {j : ℕ} (hj : 0 < j) (l : ℕ) :
    pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l = pcBeta μ I ε_ν ε_g N_z N_lam u j l := by
  rw [pcLiteralBeta_def, pcBeta_def, spatialLiteralSum_eq_spatialTrapSum_of_pos hj]

theorem pcLiteralBeta_nonneg {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ} {u : ℕ → ℝ} {j l : ℕ}
    (hI : 0 ≤ I (meshNode N_lam l)) : 0 ≤ pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l :=
  adimIntensity_nonneg hI

/-- Literal corrector wavelength accumulator built from `pcLiteralBeta`. -/
def pcLiteralGamma (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  let p := pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u
  eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j 0) +
    eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j 0) +
    2 * (∑ l ∈ Finset.Ico 1 N_lam,
      (eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l) +
        eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j l))) +
    eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j N_lam) +
    eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j N_lam)
theorem pcLiteralGamma_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ)
    (j : ℕ) :
    pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      let p := pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u
      eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j 0) +
        eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j 0) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam,
          (eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j l) +
            eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j l))) +
        eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam u j N_lam) +
        eilersPeeters (pcLiteralBeta μ I ε_ν ε_g N_z N_lam p j N_lam) := rfl

/-- On the same input profile `u`, `pcLiteralGamma` equals `pcGamma` at every node `0 < j`. -/
theorem pcLiteralGamma_eq_pcGamma_of_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (u : ℕ → ℝ) {j : ℕ} (hj : 0 < j) :
    pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j := by
  rw [pcLiteralGamma_def, pcGamma_def]
  simp_rw [pcLiteralBeta_eq_pcBeta_of_pos μ I ε_ν ε_g N_z N_lam _ hj]
theorem pcLiteralGamma_nonneg {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam : ℕ} {u : ℕ → ℝ}
    {j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) :
    0 ≤ pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j :=
  trap_pair_nonneg (fun _ hl ↦ pcLiteralBeta_nonneg (hI _ hl))
    (fun _ hl ↦ pcLiteralBeta_nonneg (hI _ hl))

/-- Single time-step update operator of the literal manuscript Predictor–Corrector scheme. -/
def pcLiteralStep (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j * Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
    pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j)
theorem pcLiteralStep_def (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    pcLiteralStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j =
      u j * Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
        pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j) := rfl

/-- On the same input profile `u`, `pcLiteralStep` agrees with `pcStep` for every `0 < j`. -/
theorem pcLiteralStep_eq_pcStep_of_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (u : ℕ → ℝ) {j : ℕ} (hj : 0 < j) :
    pcLiteralStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j = pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j := by
  rw [pcLiteralStep_def, pcStep_def, pcLiteralGamma_eq_pcGamma_of_pos _ _ _ _ _ _ _ _ _ _ hj]

private lemma pcLiteralStep_congr {ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam j : ℕ}
    {u₁ u₂ : ℕ → ℝ} (hw : ∀ r ≤ j, w₁ (meshNode N_z r) = w₂ (meshNode N_z r))
    (hu : ∀ r ≤ j, u₁ r = u₂ r) :
    pcLiteralStep ξ μ w₁ I ε_ν ε_g N_z N_t N_lam u₁ j =
      pcLiteralStep ξ μ w₂ I ε_ν ε_g N_z N_t N_lam u₂ j := by
  rw [pcLiteralStep_def, pcLiteralStep_def, hu j le_rfl, hw j le_rfl]
  refine congrArg (u₂ j * Real.exp ·) (congrArg _ (trap_pair_congr (fun _ ↦ ?_) (fun _ ↦ ?_)))
  · rw [pcLiteralBeta_def, pcLiteralBeta_def, spatialLiteralSum_congr hu]
  · rw [pcLiteralBeta_def, pcLiteralBeta_def, spatialLiteralSum_congr fun r hr ↦
      pcPredStep_congr (hw r hr) (fun s hs ↦ hu s (hs.trans hr))]

/-- Literal manuscript Predictor–Corrector numerical solution using `spatialLiteralSum` at all
`j ≥ 0`. -/
def pcLiteralSol (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 =>
    pcLiteralStep ξ μ w I ε_ν ε_g N_z N_t N_lam (pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n)
@[simp, grind =] theorem pcLiteralSol_zero (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam j : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam 0 j = 1 := rfl
@[simp, grind =] theorem pcLiteralSol_succ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ)
    (N_z N_t N_lam n j : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      pcLiteralStep ξ μ w I ε_ν ε_g N_z N_t N_lam
        (pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j := rfl

theorem pcLiteralSol_succ_eq_exp (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j *
        Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
          pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam
            (pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j) := rfl

/-- Closed-form telescoping exponential representation of `pcLiteralSol`. -/
theorem pcLiteralSol_eq_exp_sum (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j =
      Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
        ∑ m ∈ Finset.range n,
          pcLiteralGamma ξ μ w I ε_ν ε_g N_z N_t N_lam
            (pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pcLiteralSol_succ_eq_exp, ih, ← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- After a single time step (`n = 1`), `pcLiteralSol` still agrees with `pcSol` at every positive
node `0 < j` (the `j = 0` discrepancy enters interior nodes beginning at `n = 2`). -/
theorem pcLiteralSol_one_eq_pcSol_one_of_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    {j : ℕ} (hj : 0 < j) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam 1 j = pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam 1 j :=
  pcLiteralStep_eq_pcStep_of_pos ξ μ w I ε_ν ε_g N_z N_t N_lam (fun _ ↦ 1) hj

/-- First-order solo predictor numerical solution `π_n^j` iterating `pcPredStep` from unit initial
data `π_0^j = 1`. -/
def predOnlySol (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 =>
    pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n)
@[simp, grind =] theorem predOnlySol_zero (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam j : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam 0 j = 1 := rfl
@[simp, grind =] theorem predOnlySol_succ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ)
    (N_z N_t N_lam n j : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam
        (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j := rfl

theorem predOnlySol_succ_eq_exp (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j =
      predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j *
        Real.exp (-meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z j) *
          ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam
            (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j l)) := rfl

/-- Closed-form telescoping exponential representation of `predOnlySol`. -/
theorem predOnlySol_eq_exp_sum (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j =
      Real.exp (-meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z j) *
        ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range N_lam,
          eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam
            (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j l)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [predOnlySol_succ_eq_exp, ih, ← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- Exact closed-form representation of `predOnlySol` at the illuminated surface `j = 0` for
`0 < N_lam`. -/
theorem predOnlySol_zero_space_eq_exp (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t : ℕ)
    {N_lam : ℕ} (hN_lam : 0 < N_lam) (n : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n 0 =
      Real.exp (-meshNode N_t n * ξ * w 0 *
        Quadrature.compositeLeftEndpointSum (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam) := by
  have hsum (m : ℕ) : meshStep N_lam * ∑ l ∈ Finset.range N_lam,
      eilersPeeters
        (pcAlpha μ I ε_ν ε_g N_z N_lam (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) 0 l) =
      Quadrature.compositeLeftEndpointSum (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam := by
    simpa using meshStep_mul_sum_pcAlpha_eq_compositeLeftEndpointSum μ I ε_ν ε_g N_z hN_lam
      (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) 0
  rw [predOnlySol_eq_exp_sum, meshNode_zero]; refine congrArg Real.exp ?_
  have hpull : ∀ m ∈ Finset.range n,
      -meshStep N_t * meshStep N_lam * ξ * w 0 * ∑ l ∈ Finset.range N_lam,
        eilersPeeters
          (pcAlpha μ I ε_ν ε_g N_z N_lam (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) 0 l) =
      -meshStep N_t * ξ * w 0 *
        Quadrature.compositeLeftEndpointSum (fun lam ↦ eilersPeeters (I lam)) 0 1 N_lam := by
    intro m _; linear_combination -meshStep N_t * ξ * w 0 * hsum m
  rw [Finset.mul_sum, Finset.sum_congr rfl hpull, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, meshNode_def]; ring

/-! ### 4. Unconditional Positivity, Repaired Monotonicity, Prefix Agreement, and Witnesses -/

/-- Unconditional strict positivity of `pcSol`, `pcPred`, `pcLiteralSol`, and `predOnlySol` for all
real parameters and all mesh sizes. -/
theorem pcSol_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    0 < pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j := by rw [pcSol_eq_exp_sum]; exact Real.exp_pos _
theorem pcPred_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    0 < pcPred ξ μ w I ε_ν ε_g N_z N_t N_lam n j :=
  mul_pos (pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j) (Real.exp_pos _)
theorem pcLiteralSol_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    0 < pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j := by
  rw [pcLiteralSol_eq_exp_sum]; exact Real.exp_pos _
theorem predOnlySol_pos (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam n j : ℕ) :
    0 < predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j := by
  rw [predOnlySol_eq_exp_sum]; exact Real.exp_pos _

section Qualitative
variable {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam : ℕ}

private lemma pcPredStep_le_self {u : ℕ → ℝ} {j : ℕ} (hu : 0 ≤ u j)
    (hI : ∀ l < N_lam, 0 ≤ I (meshNode N_lam l)) (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u j ≤ u j := by
  rw [pcPredStep_def]
  have hsum : 0 ≤ ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l) :=
    Finset.sum_nonneg fun l hl ↦
      eilersPeeters_nonneg_iff.mpr (pcAlpha_nonneg (hI l (Finset.mem_range.mp hl)))
  have hprod : 0 ≤ meshStep N_t * meshStep N_lam * (ξ * w (meshNode N_z j)) *
      ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l) :=
    mul_nonneg (mul_nonneg (mul_nonneg (meshStep_nonneg N_t) (meshStep_nonneg N_lam)) hξw) hsum
  exact mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (by linarith))

private lemma exp_half_step_le_self {c γ : ℝ} {j : ℕ} (hc : 0 ≤ c)
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) (hγ : 0 ≤ γ) :
    c * Real.exp (-(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) * γ) ≤ c := by
  have hprod : 0 ≤ (meshStep N_t / 2) * (meshStep N_lam / 2) * (ξ * w (meshNode N_z j)) * γ :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (meshStep_nonneg N_t) zero_le_two)
      (div_nonneg (meshStep_nonneg N_lam) zero_le_two)) hξw) hγ
  exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (by linarith))

/-- Repaired unconditional time-monotonicity of `pcSol`: when `I ≥ 0` at the wavelength nodes
`l ≤ N_lam` and `0 ≤ ξ * w (z_j)`, `n ↦ pcSol ... n j` is non-increasing for all mesh sizes. -/
theorem pcSol_antitone {j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  antitone_nat_of_succ_le fun n ↦
    exp_half_step_le_self (pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j).le hξw (pcGamma_nonneg hI)
theorem pcSol_antitone_of_nonneg_on_Icc {j : ℕ} (hI : ∀ lam ∈ Icc 0 1, 0 ≤ I lam)
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  pcSol_antitone (fun _ hl ↦ hI _ (meshNode_mem_Icc hl)) hξw
theorem pcSol_le_one {j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) (n : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j ≤ 1 := pcSol_antitone hI hξw (Nat.zero_le n)

/-- Under `I ≥ 0` on predictor wavelength nodes `l < N_lam` and `0 ≤ ξ * w (z_j)`, the predictor
stage satisfies `pcPred ... n j ≤ pcSol ... n j` (and hence `≤ 1` when `I ≥ 0` on `l ≤ N_lam`). -/
theorem pcPred_le_pcSol {n j : ℕ} (hI : ∀ l < N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    pcPred ξ μ w I ε_ν ε_g N_z N_t N_lam n j ≤ pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j :=
  pcPredStep_le_self (pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j).le hI hξw
theorem pcPred_le_one {n j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) : pcPred ξ μ w I ε_ν ε_g N_z N_t N_lam n j ≤ 1 :=
  (pcPred_le_pcSol (fun l hl ↦ hI l hl.le) hξw).trans (pcSol_le_one hI hξw n)

/-- Repaired unconditional time-monotonicity of `pcLiteralSol` under `I ≥ 0` on wavelength nodes
`l ≤ N_lam` and `0 ≤ ξ * w (z_j)`. -/
theorem pcLiteralSol_antitone {j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  antitone_nat_of_succ_le fun n ↦ exp_half_step_le_self
    (pcLiteralSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j).le hξw (pcLiteralGamma_nonneg hI)
theorem pcLiteralSol_antitone_of_nonneg_on_Icc {j : ℕ} (hI : ∀ lam ∈ Icc 0 1, 0 ≤ I lam)
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  pcLiteralSol_antitone (fun _ hl ↦ hI _ (meshNode_mem_Icc hl)) hξw
theorem pcLiteralSol_le_one {j : ℕ} (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) (n : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j ≤ 1 :=
  pcLiteralSol_antitone hI hξw (Nat.zero_le n)

/-- Repaired unconditional time-monotonicity of `predOnlySol` under `I ≥ 0` on predictor wavelength
nodes `l < N_lam` and `0 ≤ ξ * w (z_j)`. -/
theorem predOnlySol_antitone {j : ℕ} (hI : ∀ l < N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  antitone_nat_of_succ_le fun n ↦
    pcPredStep_le_self (predOnlySol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j).le hI hξw
theorem predOnlySol_antitone_of_nonneg_on_Icc {j : ℕ} (hI : ∀ lam ∈ Icc 0 1, 0 ≤ I lam)
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) :
    Antitone (fun n ↦ predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) :=
  predOnlySol_antitone (fun _ hl ↦ hI _ (meshNode_mem_Icc hl.le)) hξw
theorem predOnlySol_le_one {j : ℕ} (hI : ∀ l < N_lam, 0 ≤ I (meshNode N_lam l))
    (hξw : 0 ≤ ξ * w (meshNode N_z j)) (n : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j ≤ 1 :=
  predOnlySol_antitone hI hξw (Nat.zero_le n)

/-- Impermeable-node invariance: if `w (z_j) = 0`, all discrete iterates remain equal to `1`. -/
theorem pcSol_eq_one_of_water_eq_zero {j : ℕ} (hw : w (meshNode N_z j) = 0) (n : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j = 1 := by rw [pcSol_eq_exp_sum, hw]; simp
theorem pcPred_eq_one_of_water_eq_zero {j : ℕ} (hw : w (meshNode N_z j) = 0) (n : ℕ) :
    pcPred ξ μ w I ε_ν ε_g N_z N_t N_lam n j = 1 := by
  rw [pcPred_def, pcPredStep_def, pcSol_eq_one_of_water_eq_zero hw n, hw]; simp
theorem pcLiteralSol_eq_one_of_water_eq_zero {j : ℕ} (hw : w (meshNode N_z j) = 0) (n : ℕ) :
    pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j = 1 := by rw [pcLiteralSol_eq_exp_sum, hw]; simp
theorem predOnlySol_eq_one_of_water_eq_zero {j : ℕ} (hw : w (meshNode N_z j) = 0) (n : ℕ) :
    predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j = 1 := by rw [predOnlySol_eq_exp_sum, hw]; simp

/-- Strict single-step degradation decrease: when `0 < N_t`, `0 < N_lam`, `I ≥ 0` on wavelength
nodes with `0 < I 0`, and `0 < ξ * w (z_j)`, `pcSol` strictly decreases at every time step. -/
theorem pcSol_succ_lt {j : ℕ} (hN_t : 0 < N_t) (hN_lam : 0 < N_lam)
    (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) (hI0 : 0 < I 0)
    (hξw : 0 < ξ * w (meshNode N_z j)) (n : ℕ) :
    pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam (n + 1) j < pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j := by
  rw [pcSol_succ_eq_exp]
  have hprod : 0 < (meshStep N_t / 2) * (meshStep N_lam / 2) * (ξ * w (meshNode N_z j)) *
      pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n) j :=
    mul_pos (mul_pos (mul_pos (half_pos (meshStep_pos hN_t)) (half_pos (meshStep_pos hN_lam))) hξw)
      (pcGamma_pos hI hI0)
  exact mul_lt_of_lt_one_right (pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j)
    (Real.exp_lt_one_iff.mpr (by linarith))
theorem pcSol_one_lt_one {j : ℕ} (hN_t : 0 < N_t) (hN_lam : 0 < N_lam)
    (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) (hI0 : 0 < I 0)
    (hξw : 0 < ξ * w (meshNode N_z j)) : pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam 1 j < 1 :=
  pcSol_succ_lt hN_t hN_lam hI hI0 hξw 0

/-- Reverse-sign strict growth (`1 < pcSol ... 1 j`): when `ξ * w (z_j) < 0` alongside positive
stepsizes and `0 < I 0`, the first PC iterate strictly exceeds its initial value `1`. -/
theorem pcSol_one_gt_one_of_neg {j : ℕ} (hN_t : 0 < N_t) (hN_lam : 0 < N_lam)
    (hI : ∀ l ≤ N_lam, 0 ≤ I (meshNode N_lam l)) (hI0 : 0 < I 0)
    (hξw : ξ * w (meshNode N_z j) < 0) : 1 < pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam 1 j := by
  rw [pcSol_succ_eq_exp, pcSol_zero, one_mul, Real.one_lt_exp_iff]
  have hprod : (meshStep N_t / 2) * (meshStep N_lam / 2) * (ξ * w (meshNode N_z j)) *
      pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam 0) j < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg
        (mul_pos (half_pos (meshStep_pos hN_t)) (half_pos (meshStep_pos hN_lam))) hξw)
      (pcGamma_pos hI hI0)
  linarith

end Qualitative

section PrefixAgreement
variable {ξ μ : ℝ} {w₁ w₂ I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam j₀ : ℕ}

/-- Exact discrete spatial prefix agreement: if two humidity profiles `w₁` and `w₂` agree at all
spatial nodes `r ≤ j₀`, then all discrete iterates coincide at every time step `n` and every node
`j ≤ j₀`. -/
theorem pcSol_eq_of_eq_le (hw : ∀ r ≤ j₀, w₁ (meshNode N_z r) = w₂ (meshNode N_z r)) (n : ℕ)
    {j : ℕ} (hj : j ≤ j₀) :
    pcSol ξ μ w₁ I ε_ν ε_g N_z N_t N_lam n j = pcSol ξ μ w₂ I ε_ν ε_g N_z N_t N_lam n j := by
  induction n generalizing j with
  | zero => rfl
  | succ _ ih => exact pcStep_congr (fun r hr ↦ hw r (hr.trans hj)) (fun _ hr ↦ ih (hr.trans hj))
theorem pcPred_eq_of_eq_le (hw : ∀ r ≤ j₀, w₁ (meshNode N_z r) = w₂ (meshNode N_z r)) (n : ℕ)
    {j : ℕ} (hj : j ≤ j₀) :
    pcPred ξ μ w₁ I ε_ν ε_g N_z N_t N_lam n j = pcPred ξ μ w₂ I ε_ν ε_g N_z N_t N_lam n j :=
  pcPredStep_congr (hw j hj) (fun _ hr ↦ pcSol_eq_of_eq_le hw n (hr.trans hj))
theorem pcLiteralSol_eq_of_eq_le (hw : ∀ r ≤ j₀, w₁ (meshNode N_z r) = w₂ (meshNode N_z r)) (n : ℕ)
    {j : ℕ} (hj : j ≤ j₀) :
    pcLiteralSol ξ μ w₁ I ε_ν ε_g N_z N_t N_lam n j =
      pcLiteralSol ξ μ w₂ I ε_ν ε_g N_z N_t N_lam n j := by
  induction n generalizing j with
  | zero => rfl
  | succ _ ih =>
    exact pcLiteralStep_congr (fun r hr ↦ hw r (hr.trans hj)) (fun _ hr ↦ ih (hr.trans hj))
theorem predOnlySol_eq_of_eq_le (hw : ∀ r ≤ j₀, w₁ (meshNode N_z r) = w₂ (meshNode N_z r)) (n : ℕ)
    {j : ℕ} (hj : j ≤ j₀) :
    predOnlySol ξ μ w₁ I ε_ν ε_g N_z N_t N_lam n j =
      predOnlySol ξ μ w₂ I ε_ν ε_g N_z N_t N_lam n j := by
  induction n generalizing j with
  | zero => rfl
  | succ _ ih => exact pcPredStep_congr (hw j hj) (fun _ hr ↦ ih (hr.trans hj))

end PrefixAgreement

/-- Concrete positive witness: for unit positive parameters and stepsizes, `n ↦ pcSol ... n 0` is
antitone and strictly below `1` at `n = 1`. -/
theorem antitone_pcSol_const_one :
    Antitone (fun n ↦ pcSol 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 n 0) ∧
      pcSol 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 0 < 1 :=
  ⟨pcSol_antitone (fun _ _ ↦ zero_le_one) (by norm_num),
    pcSol_one_lt_one Nat.one_pos Nat.one_pos (fun _ _ ↦ zero_le_one) zero_lt_one (by norm_num)⟩

/-- Concrete negative witness demonstrating the necessity of `0 ≤ ξ * w (z_j)`: with `ξ = -1` and
all remaining functions equal to `1` (hence `I ≥ 0` on `[0, 1]`), `n ↦ pcSol ... n 0` is not
antitone. -/
theorem exists_not_antitone_pcSol :
    ∃ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam j : ℕ),
      0 < N_z ∧ 0 < N_t ∧ 0 < N_lam ∧ (∀ lam ∈ Icc 0 1, 0 ≤ I lam) ∧
        ¬ Antitone (fun n ↦ pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) := by
  refine ⟨-1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1, 0,
    Nat.one_pos, Nat.one_pos, Nat.one_pos, fun _ _ ↦ zero_le_one, fun hant ↦ ?_⟩
  have hle : pcSol (-1) 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 0 ≤ 1 :=
    hant (Nat.zero_le 1)
  linarith [pcSol_one_gt_one_of_neg (ξ := -1) (μ := 1) (w := fun _ ↦ 1) (I := fun _ ↦ 1)
    (ε_ν := fun _ ↦ 1) (ε_g := fun _ ↦ 1) (N_z := 1) (j := 0) Nat.one_pos Nat.one_pos
    (fun _ _ ↦ zero_le_one) zero_lt_one (by norm_num)]

/-- Concrete witness of the `j = 0` boundary discrepancy between `pcLiteralSol` and `pcSol` at
`n = 1`. -/
theorem pcLiteralSol_one_zero_ne_pcSol :
    pcLiteralSol 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 1 1 0 ≠
      pcSol 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 1 1 0 := by
  set f1 : ℝ → ℝ := fun _ ↦ 1
  set f0 : ℝ → ℝ := fun _ ↦ 0
  set u1 : ℕ → ℝ := fun _ ↦ 1
  have hrep : pcGamma 1 1 f1 f1 f1 f0 1 1 1 u1 0 = 4 := by
    rw [pcGamma_def]; norm_num [f1, Finset.Ico_self]
  have hlit_lt : pcLiteralGamma 1 1 f1 f1 f1 f0 1 1 1 u1 0 < 4 := by
    have hb0 : pcLiteralBeta 1 f1 f1 f0 1 1 u1 0 0 ≠ 1 := by simp [f1, u1]
    have hlt0 : eilersPeeters (pcLiteralBeta 1 f1 f1 f0 1 1 u1 0 0) < 1 :=
      lt_of_le_of_ne (eilersPeeters_le_one _) (mt eilersPeeters_eq_one_iff.mp hb0)
    change _ + _ + 2 * (∑ l ∈ Finset.Ico 1 1, _) + _ + _ < 4
    rw [Finset.Ico_self, Finset.sum_empty]
    linarith [eilersPeeters_le_one
        (pcLiteralBeta 1 f1 f1 f0 1 1 (pcPredStep 1 1 f1 f1 f1 f0 1 1 1 u1) 0 0),
      eilersPeeters_le_one (pcLiteralBeta 1 f1 f1 f0 1 1 u1 0 1),
      eilersPeeters_le_one
        (pcLiteralBeta 1 f1 f1 f0 1 1 (pcPredStep 1 1 f1 f1 f1 f0 1 1 1 u1) 0 1)]
  rw [pcLiteralSol_succ_eq_exp, pcSol_succ_eq_exp, pcLiteralSol_zero, pcSol_zero, one_mul, one_mul,
    meshStep_one]
  intro heq
  have hexp := Real.exp_injective heq
  change -(1 / 2) * (1 / 2) * 1 * f1 (meshNode 1 0) * pcLiteralGamma 1 1 f1 f1 f1 f0 1 1 1 u1 0 =
    -(1 / 2) * (1 / 2) * 1 * f1 (meshNode 1 0) * pcGamma 1 1 f1 f1 f1 f0 1 1 1 u1 0 at hexp
  rw [hrep] at hexp; norm_num [f1] at hexp; linarith

end
end Papers.arxiv_2411_06997
