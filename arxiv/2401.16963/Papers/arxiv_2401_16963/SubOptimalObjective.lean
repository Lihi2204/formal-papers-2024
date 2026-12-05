module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Gunsaulus, Carl De Vries, William
   Brown, Youngro Lee, Madhusudan Vijayakumar, Ossama Abdelkhalik, "Sub-Optimal Fast Fourier
   Series Approximation for Initial Trajectory Design", arXiv:2401.16963,
   https://arxiv.org/abs/2401.16963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16963.FourierShape
public import Papers.arxiv_2401_16963.EquationsOfMotion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 & Section 6: Sub-Optimal Objective and Test-Case Benchmarks

Formalization under standard Lean axioms of Section 4 (Sub-Optimal Solution Formulation) and
Section 6 (Test Cases) of Gunsaulus, De Vries, Brown, Lee, Vijayakumar, and Abdelkhalik,
*Sub-Optimal Fast Fourier Series Approximation for Initial Trajectory Design* (`arXiv:2401.16963v1`,
`main.tex`, lines 114–142 and 193–523).

## Main declarations

- `uniformNodes`, `ffsPointwiseResidual`, `ffsResidualVec`, `ffsResidualSqError`,
  `FFSTrajectory.θ_two_mul_T`, `ffsTrajectory_ne_circularKepler_angle`: equally spaced time grid on
  `[0, ToF]`, pointwise and vector equation-of-motion residuals, exact bridge to
  `trajectoryEOMResidual` and `IsPolarEOMSolutionOn`, and periodicity obstruction against secular
  circular Kepler motion.
- `subOptimalCost`, `ffsSubOptimalObjective`, `subOptimalCost_tradeoff`,
  `subOptimalCost_strict_sqError_of_tof_lt`, `subOptimalCost_strict_tof_of_sqError_lt`,
  `subOptimalCost_strict_tof_of_strict_cost`, `ffsSubOptimalObjective_minimizer_tradeoff`:
  weighted multi-objective cost functional, boundary/equal-weight specializations, nonnegativity,
  zero characterizations, and scalarization trade-off theorems.
- `FFSCoeffs.castLE`, `FFSTrajectory.castLE`, `ffsSubOptimalObjective_sInf_le_of_le`,
  `ffsResidualSqError_sInf_le_of_le`, `normalizedToF_sInf_le_of_le`: zero-padding harmonic
  embeddings and `sInf` monotonicity across increasing harmonic orders.
- `targetOrbitalRate`, `meanAnomalyChange`, `rendezvousPolarAngle`, `targetCircularAngle`,
  `isPolarEOMSolutionOn_targetCircular`, `rendezvousStateMatch_iff`,
  `exists_unique_ffsTrajectory_orbitRaising_bc`, `exists_unique_ffsTrajectory_rendezvous_bc`:
  circular target rate, mean anomaly shift, moving-target rendezvous polar angle, polar EOM
  verification of the target circular orbit, and boundary-eliminated `FFSTrajectory` uniqueness.
- `earthGravitationalParamKm`, `leoRadiusKm`, `geoRadiusKm`, `initialToFGuessSec`,
  `earthCanonicalDU`, `earthCanonicalTU`, `geoRadiusCanonical`, `initialToFGuessCanonical`,
  `maxThrustCanonical`, `timeOfFlightReductionPct`, `FFSTestCaseConfig`,
  `orbitRaisingCase1Config`, `orbitRaisingCase2Config`, `orbitRaisingCase3Config`,
  `rendezvousCase4Config`, `orbitRaisingCase1_canonical_witness`,
  `orbitRaisingCase2_canonical_witness`, `orbitRaisingCase3_canonical_witness`,
  `rendezvousCase4_canonical_witness`, `orbitRaising_cases_sInf_hierarchy`: canonical units,
  numerical enclosures, flight-time reduction benchmarks, and positive-radius test-case witnesses.

## Source correspondence

From `main.tex`:
- Discretized residual vector and periodic FFS approximation (Section 3 line 112, Section 4
  lines 115–123, Section 6 line 198): `uniformNodes`, `ffsPointwiseResidual`, `ffsResidualVec`,
  `ffsResidualSqError`, `FFSTrajectory.θ_two_mul_T`, `ffsTrajectory_ne_circularKepler_angle`.
- Weighted multi-objective cost `\label{eq:J_TOF}` (Section 4 Eq. (10), Section 6 lines 237,
  254–257, 297, Figs. 3–4): `subOptimalCost`, `ffsSubOptimalObjective`, `subOptimalCost_tradeoff`,
  `ffsSubOptimalObjective_minimizer_tradeoff`, `FFSCoeffs.castLE`, `FFSTrajectory.castLE`,
  `ffsSubOptimalObjective_sInf_le_of_le`.
- Target orbital rate `\label{eq:orbital_rate}`, mean anomaly `\label{eq:mean_anomaly}`, and
  rendezvous angle `\label{eq:rendezvous_polar_angle}` (Section 4 Eqs. (11)–(13), lines 126–142):
  `targetOrbitalRate`, `meanAnomalyChange`, `rendezvousPolarAngle`, `targetCircularAngle`,
  `isPolarEOMSolutionOn_targetCircular`, `rendezvousStateMatch_iff`,
  `exists_unique_ffsTrajectory_orbitRaising_bc`, `exists_unique_ffsTrajectory_rendezvous_bc`.
- Canonical units and Test Cases 1–4 (Section 6 Tables 1–8, lines 193–523): `earthCanonicalDU`,
  `earthCanonicalTU`, `geoRadiusCanonical`, `initialToFGuessCanonical`, `maxThrustCanonical`,
  `timeOfFlightReductionPct`, `FFSTestCaseConfig`, `orbitRaisingCase1Config`,
  `orbitRaisingCase2Config`, `orbitRaisingCase3Config`, `rendezvousCase4Config`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16963

/-! ### Uniform Time Discretization Grid and Combined Residual Vector -/

/-- Equally spaced discretization grid of `m` time nodes on `[0, ToF]`: returns `0` when `m ≤ 1`,
and `(i.1 : ℝ) * ToF / ((m - 1 : ℕ) : ℝ)` when `2 ≤ m`. -/
noncomputable def uniformNodes (m : ℕ) (ToF : ℝ) (i : Fin m) : ℝ :=
  if m ≤ 1 then 0 else (i.1 : ℝ) * ToF / ((m - 1 : ℕ) : ℝ)
/-- Defining formula for `uniformNodes`. -/
theorem uniformNodes_def (m : ℕ) (ToF : ℝ) (i : Fin m) :
    uniformNodes m ToF i = if m ≤ 1 then 0 else (i.1 : ℝ) * ToF / ((m - 1 : ℕ) : ℝ) := by rfl
/-- At the initial node index `0`, `uniformNodes` evaluates to `0`. -/
@[simp, grind =] theorem uniformNodes_zero_idx {m : ℕ} (hm : 0 < m) (ToF : ℝ) :
    uniformNodes m ToF ⟨0, hm⟩ = 0 := by rw [uniformNodes_def]; split_ifs <;> simp
/-- When `ToF = 0`, every node of `uniformNodes` equals `0`. -/
@[simp, grind =] theorem uniformNodes_zero_tof (m : ℕ) (i : Fin m) : uniformNodes m 0 i = 0 := by
  rw [uniformNodes_def]; split_ifs <;> simp
/-- At the final node index `m - 1` (for `2 ≤ m`), `uniformNodes` evaluates to `ToF`. -/
@[simp, grind =] theorem uniformNodes_last_idx {m : ℕ} (hm : 2 ≤ m) (ToF : ℝ) :
    uniformNodes m ToF ⟨m - 1, by omega⟩ = ToF := by
  rw [uniformNodes_def, ite_eq_right (by omega)]
  have hm1 : m - 1 ≠ 0 := by omega
  exact mul_div_cancel_left₀ ToF (Nat.cast_ne_zero.mpr hm1)

/-- Every node of `uniformNodes m ToF` lies in `Set.Icc 0 ToF` whenever `0 ≤ ToF`. -/
theorem uniformNodes_mem_Icc {m : ℕ} {ToF : ℝ} (hToF : 0 ≤ ToF) (i : Fin m) :
    uniformNodes m ToF i ∈ Set.Icc 0 ToF := by
  rw [uniformNodes_def]
  split_ifs with hm
  · exact ⟨le_rfl, hToF⟩
  · have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_le : (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 ≤ m - 1)
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hToF) hm1_pos.le, ?_⟩
    rw [div_le_iff₀ hm1_pos, mul_comm ToF]
    exact mul_le_mul_of_nonneg_right hi_le hToF
/-- For `2 ≤ m` and `0 < ToF`, `uniformNodes m ToF` is strictly increasing in the node index. -/
theorem strictMono_uniformNodes {m : ℕ} (hm : 2 ≤ m) {ToF : ℝ} (hToF : 0 < ToF) :
    StrictMono (uniformNodes m ToF) := fun _ _ hij ↦ by
  rw [uniformNodes_def, uniformNodes_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hToF) hm1_pos

/-- Pointwise combined equation-of-motion residual for an FFS trajectory `traj` at time `t`. -/
noncomputable def ffsPointwiseResidual (μ : ℝ) {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ :=
  combinedEOMResidual μ (traj.r t) (traj.rDot t) (traj.rDDot t) (traj.θDot t) (traj.θDDot t)
/-- Defining formula for `ffsPointwiseResidual`. -/
theorem ffsPointwiseResidual_def (μ : ℝ) {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    ffsPointwiseResidual μ traj t =
      combinedEOMResidual μ (traj.r t) (traj.rDot t) (traj.rDDot t)
        (traj.θDot t) (traj.θDDot t) := by rfl
/-- Exact bridge between `ffsPointwiseResidual` and `trajectoryEOMResidual` on `(traj.r, traj.θ)`.
-/
theorem ffsPointwiseResidual_eq_trajectoryEOMResidual (μ : ℝ) {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    ffsPointwiseResidual μ traj t = trajectoryEOMResidual μ traj.r traj.θ t := by
  rw [ffsPointwiseResidual_def, trajectoryEOMResidual_def]
  have hr2 : deriv (deriv traj.r) t = traj.rDDot t := by rw [← traj.deriv_two_r]; rfl
  have hθ2 : deriv (deriv traj.θ) t = traj.θDDot t := by rw [← traj.deriv_two_θ]; rfl
  rw [traj.deriv_r, hr2, traj.deriv_θ, hθ2]

/-- Because an `FFSTrajectory` is smooth, vanishing of `ffsPointwiseResidual` on `s` under
`traj.r t ≠ 0` and `traj.θDot t ≠ 0` is equivalent to the existence of `(T_a, α)` solving
`IsPolarEOMSolutionOn` with `IsTangentialSteering` on `s`. -/
theorem ffsPointwiseResidual_eq_zero_iff_exists_polarEOM {μ : ℝ} {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) {s : Set ℝ}
    (hndeg : ∀ t ∈ s, traj.r t ≠ 0 ∧ traj.θDot t ≠ 0) :
    (∀ t ∈ s, ffsPointwiseResidual μ traj t = 0) ↔
      ∃ T_a α : ℝ → ℝ, IsPolarEOMSolutionOn μ traj.r traj.θ T_a α s ∧
        ∀ t ∈ s, IsTangentialSteering (traj.r t) (deriv traj.r t) (deriv traj.θ t) (α t) := by
  have hreg : ∀ t ∈ s, traj.r t ≠ 0 ∧ deriv traj.θ t ≠ 0 ∧
      DifferentiableAt ℝ traj.r t ∧ DifferentiableAt ℝ (deriv traj.r) t ∧
      DifferentiableAt ℝ traj.θ t ∧ DifferentiableAt ℝ (deriv traj.θ) t := fun t ht ↦ by
    obtain ⟨hr0, hθ0⟩ := hndeg t ht
    refine ⟨hr0, by rw [traj.deriv_θ]; exact hθ0, (traj.hasDerivAt_r t).differentiableAt, ?_,
      (traj.hasDerivAt_θ t).differentiableAt, ?_⟩
    · rw [funext traj.deriv_r]; exact (traj.hasDerivAt_rDot t).differentiableAt
    · rw [funext traj.deriv_θ]; exact (traj.hasDerivAt_θDot t).differentiableAt
  simp_rw [ffsPointwiseResidual_eq_trajectoryEOMResidual]
  exact trajectoryEOMResidual_eq_zero_iff_exists_polarEOM hreg

/-- Discretized equation-of-motion residual vector `F` evaluated at `m` time nodes. -/
noncomputable def ffsResidualVec (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ffsPointwiseResidual μ traj (nodes i)
/-- Defining formula for `ffsResidualVec`. -/
theorem ffsResidualVec_def (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualVec μ traj nodes = fun i ↦ ffsPointwiseResidual μ traj (nodes i) := by rfl
/-- Componentwise evaluation of `ffsResidualVec` at node index `i`. -/
@[simp, grind =] theorem ffsResidualVec_apply (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) (i : Fin m) :
    ffsResidualVec μ traj nodes i = ffsPointwiseResidual μ traj (nodes i) := by rfl

/-- Sum of squared equation-of-motion residuals `Fᵀ F` across `m` discretization nodes. -/
noncomputable def ffsResidualSqError (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) : ℝ :=
  dotProduct (ffsResidualVec μ traj nodes) (ffsResidualVec μ traj nodes)
/-- Defining formula for `ffsResidualSqError`. -/
theorem ffsResidualSqError_def (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualSqError μ traj nodes =
      dotProduct (ffsResidualVec μ traj nodes) (ffsResidualVec μ traj nodes) := by rfl
private lemma dotProduct_self_eq_sum_sq {m : ℕ} (F : Fin m → ℝ) :
    dotProduct F F = ∑ i : Fin m, F i ^ 2 := by
  rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ (sq (F i)).symm
private lemma dotProduct_self_nonneg {m : ℕ} (F : Fin m → ℝ) : 0 ≤ dotProduct F F := by
  rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i)
private lemma dotProduct_self_eq_zero_iff {m : ℕ} (F : Fin m → ℝ) :
    dotProduct F F = 0 ↔ F = 0 := by
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (F i)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]
/-- Expansion of `ffsResidualSqError` as the finite sum of squared node residuals. -/
theorem ffsResidualSqError_eq_sum_sq (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualSqError μ traj nodes = ∑ i : Fin m, ffsPointwiseResidual μ traj (nodes i) ^ 2 := by
  rw [ffsResidualSqError_def, dotProduct_self_eq_sum_sq]; simp only [ffsResidualVec_apply]
/-- The squared equation-of-motion residual error `ffsResidualSqError` is always nonnegative. -/
theorem ffsResidualSqError_nonneg (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) : 0 ≤ ffsResidualSqError μ traj nodes := by
  rw [ffsResidualSqError_def]; exact dotProduct_self_nonneg _
/-- `ffsResidualSqError` vanishes iff `ffsPointwiseResidual` vanishes at every node. -/
theorem ffsResidualSqError_eq_zero_iff (μ : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualSqError μ traj nodes = 0 ↔
      ∀ i : Fin m, ffsPointwiseResidual μ traj (nodes i) = 0 := by
  rw [ffsResidualSqError_def, dotProduct_self_eq_zero_iff, funext_iff]
  simp only [ffsResidualVec_apply, Pi.zero_apply]

/-! ### Periodicity Obstruction Against Secular Circular Kepler Motion -/

/-- For any FFS trajectory with `traj.T ≠ 0`, `traj.r (2 * traj.T) = traj.r 0`. -/
theorem FFSTrajectory.r_two_mul_T {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ)
    (hT : traj.T ≠ 0) : traj.r (2 * traj.T) = traj.r 0 := by
  rw [traj.r_def, traj.r_def, traj.radial.eval_eq_ffsSeries, traj.radial.eval_eq_ffsSeries,
    ffsSeries_at_period _ hT]
/-- For any FFS trajectory with `traj.T ≠ 0`, `traj.θ (2 * traj.T) = traj.θ 0`. -/
theorem FFSTrajectory.θ_two_mul_T {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ)
    (hT : traj.T ≠ 0) : traj.θ (2 * traj.T) = traj.θ 0 := by
  rw [traj.θ_def, traj.θ_def, traj.angular.eval_eq_ffsSeries, traj.angular.eval_eq_ffsSeries,
    ffsSeries_at_period _ hT]
/-- For `0 < μ`, `0 < r₀`, and `0 < T`, no `FFSTrajectory` with time scale `T` can match the
secular circular Kepler angle `θ₀ + √(μ / r₀^3) * t` at both `t = 0` and `t = 2 * T`. -/
theorem ffsTrajectory_not_circularKepler_at_endpoints {μ r₀ T : ℝ}
    (hμ : 0 < μ) (hr₀ : 0 < r₀) (hT : 0 < T) (θ₀ : ℝ) {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) (hT_eq : traj.T = T) :
    ¬ (traj.θ 0 = θ₀ ∧ traj.θ (2 * T) = θ₀ + Real.sqrt (μ / r₀ ^ 3) * (2 * T)) := by
  rintro ⟨h0, h2T⟩
  have hper : traj.θ (2 * T) = traj.θ 0 := hT_eq ▸ traj.θ_two_mul_T (hT_eq ▸ hT.ne')
  have hω_pos : 0 < Real.sqrt (μ / r₀ ^ 3) := Real.sqrt_pos.mpr (div_pos hμ (pow_pos hr₀ 3))
  linarith [mul_pos hω_pos (by linarith : 0 < 2 * T)]
/-- No finite Fourier series trajectory with positive time scale `T > 0` can globally represent the
secular polar angle `t ↦ θ₀ + √(μ / r₀^3) * t` of a circular Kepler orbit (`μ > 0`, `r₀ > 0`). -/
theorem ffsTrajectory_ne_circularKepler_angle {μ r₀ T : ℝ}
    (hμ : 0 < μ) (hr₀ : 0 < r₀) (hT : 0 < T) (θ₀ : ℝ) {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) (hT_eq : traj.T = T) :
    ¬ ∀ t : ℝ, traj.θ t = θ₀ + Real.sqrt (μ / r₀ ^ 3) * t := fun hall ↦
  ffsTrajectory_not_circularKepler_at_endpoints hμ hr₀ hT θ₀ traj hT_eq
    ⟨by simpa using hall 0, hall (2 * T)⟩

/-! ### Weighted Multi-Objective Cost Functional and Scalarization Trade-Off Laws -/

/-- Weighted multi-objective cost `(1 - ω) * (Fᵀ F) + ω * (ToF / ToF_0)`. -/
noncomputable def subOptimalCost (ω : ℝ) {m : ℕ} (F : Fin m → ℝ) (ToF ToF_0 : ℝ) : ℝ :=
  (1 - ω) * dotProduct F F + ω * (ToF / ToF_0)
/-- Defining formula for `subOptimalCost`. -/
theorem subOptimalCost_def (ω : ℝ) {m : ℕ} (F : Fin m → ℝ) (ToF ToF_0 : ℝ) :
    subOptimalCost ω F ToF ToF_0 = (1 - ω) * dotProduct F F + ω * (ToF / ToF_0) := by rfl
/-- Multi-objective FFS trajectory objective evaluating `subOptimalCost` on `ffsResidualVec` and
`traj.T`. -/
noncomputable def ffsSubOptimalObjective (μ ω ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) : ℝ :=
  subOptimalCost ω (ffsResidualVec μ traj nodes) traj.T ToF_0
/-- Defining formula for `ffsSubOptimalObjective`. -/
theorem ffsSubOptimalObjective_def (μ ω ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ ω ToF_0 traj nodes =
      subOptimalCost ω (ffsResidualVec μ traj nodes) traj.T ToF_0 := by rfl
/-- Expansion of `ffsSubOptimalObjective` in terms of `ffsResidualSqError` and `traj.T / ToF_0`. -/
theorem ffsSubOptimalObjective_eq (μ ω ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ ω ToF_0 traj nodes =
      (1 - ω) * ffsResidualSqError μ traj nodes + ω * (traj.T / ToF_0) := by rfl
/-- At weight `ω = 0` (unpenalized baseline), `subOptimalCost` reduces to `Fᵀ F`. -/
@[simp, grind =] theorem subOptimalCost_weight_zero {m : ℕ} (F : Fin m → ℝ) (ToF ToF_0 : ℝ) :
    subOptimalCost 0 F ToF ToF_0 = dotProduct F F := by simp [subOptimalCost_def]
/-- At weight `ω = 0`, `ffsSubOptimalObjective` reduces to `ffsResidualSqError`. -/
@[simp, grind =] theorem ffsSubOptimalObjective_weight_zero (μ ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ 0 ToF_0 traj nodes = ffsResidualSqError μ traj nodes := by
  simp [ffsSubOptimalObjective_def, ffsResidualSqError_def]
/-- At weight `ω = 1`, `subOptimalCost` reduces to the normalized time of flight `ToF / ToF_0`. -/
@[simp, grind =] theorem subOptimalCost_weight_one {m : ℕ} (F : Fin m → ℝ) (ToF ToF_0 : ℝ) :
    subOptimalCost 1 F ToF ToF_0 = ToF / ToF_0 := by simp [subOptimalCost_def]
/-- At weight `ω = 1`, `ffsSubOptimalObjective` reduces to `traj.T / ToF_0`. -/
@[simp, grind =] theorem ffsSubOptimalObjective_weight_one (μ ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ 1 ToF_0 traj nodes = traj.T / ToF_0 := by
  simp [ffsSubOptimalObjective_def]
/-- At `ω = 1 / 2`, `subOptimalCost` weights squared error and normalized flight time equally. -/
theorem subOptimalCost_weight_half {m : ℕ} (F : Fin m → ℝ) (ToF ToF_0 : ℝ) :
    subOptimalCost (1 / 2) F ToF ToF_0 = 1 / 2 * dotProduct F F + 1 / 2 * (ToF / ToF_0) := by
  rw [subOptimalCost_def]; ring
/-- At `ω = 1 / 2`, `ffsSubOptimalObjective` weights `ffsResidualSqError` and `traj.T / ToF_0`
equally. -/
theorem ffsSubOptimalObjective_weight_half (μ ToF_0 : ℝ) {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ (1 / 2) ToF_0 traj nodes =
      1 / 2 * ffsResidualSqError μ traj nodes + 1 / 2 * (traj.T / ToF_0) := by
  rw [ffsSubOptimalObjective_def, ffsResidualSqError_def]; exact subOptimalCost_weight_half _ _ _

/-- Nonnegativity of `subOptimalCost` for `0 ≤ ω ≤ 1`, `0 ≤ ToF`, and `0 < ToF_0`. -/
theorem subOptimalCost_nonneg {ω ToF ToF_0 : ℝ} {m : ℕ} (F : Fin m → ℝ)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hToF : 0 ≤ ToF) (hToF0 : 0 < ToF_0) :
    0 ≤ subOptimalCost ω F ToF ToF_0 := by
  rw [subOptimalCost_def]
  have h1 : 0 ≤ 1 - ω := sub_nonneg.mpr hω1
  have hF : 0 ≤ dotProduct F F := dotProduct_self_nonneg F
  have hT : 0 ≤ ToF / ToF_0 := div_nonneg hToF hToF0.le
  positivity
/-- Nonnegativity of `ffsSubOptimalObjective` for `0 ≤ ω ≤ 1`, `0 ≤ traj.T`, and `0 < ToF_0`. -/
theorem ffsSubOptimalObjective_nonneg (μ : ℝ) {ω ToF_0 : ℝ} {n_r n_θ m : ℕ}
    (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hT : 0 ≤ traj.T) (hToF0 : 0 < ToF_0) :
    0 ≤ ffsSubOptimalObjective μ ω ToF_0 traj nodes := by
  rw [ffsSubOptimalObjective_def]; exact subOptimalCost_nonneg _ hω0 hω1 hT hToF0

/-- Sharp characterization of `subOptimalCost ω F ToF ToF_0 = 0` on `0 ≤ ω ≤ 1` when `0 ≤ ToF` and
`0 < ToF_0`. -/
theorem subOptimalCost_eq_zero_iff {ω ToF ToF_0 : ℝ} {m : ℕ} (F : Fin m → ℝ)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hToF : 0 ≤ ToF) (hToF0 : 0 < ToF_0) :
    subOptimalCost ω F ToF ToF_0 = 0 ↔ (ω = 1 ∨ F = 0) ∧ (ω = 0 ∨ ToF = 0) := by
  rw [subOptimalCost_def]
  have h1 : 0 ≤ 1 - ω := sub_nonneg.mpr hω1
  have hF : 0 ≤ dotProduct F F := dotProduct_self_nonneg F
  have hdiv : 0 ≤ ToF / ToF_0 := div_nonneg hToF hToF0.le
  constructor
  · intro hsum
    have ha : (1 - ω) * dotProduct F F = 0 := by nlinarith [mul_nonneg h1 hF, mul_nonneg hω0 hdiv]
    have hb : ω * (ToF / ToF_0) = 0 := by nlinarith [mul_nonneg h1 hF, mul_nonneg hω0 hdiv]
    refine ⟨?_, ?_⟩
    · exact (mul_eq_zero.mp ha).imp (fun h1z ↦ by linarith) (dotProduct_self_eq_zero_iff F).mp
    · exact (mul_eq_zero.mp hb).imp id fun hTz ↦ (div_eq_zero_iff.mp hTz).resolve_right hToF0.ne'
  · rintro ⟨hA, hB⟩
    have ha : (1 - ω) * dotProduct F F = 0 := by rcases hA with rfl | rfl <;> simp [dotProduct]
    have hb : ω * (ToF / ToF_0) = 0 := by rcases hB with rfl | rfl <;> simp
    linarith

/-- On `0 < ω < 1`, `subOptimalCost ω F ToF ToF_0 = 0` (for `0 ≤ ToF`, `0 < ToF_0`) holds iff
`F = 0 ∧ ToF = 0`. -/
theorem subOptimalCost_eq_zero_iff_of_pos_of_lt_one {ω ToF ToF_0 : ℝ} {m : ℕ} (F : Fin m → ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hToF : 0 ≤ ToF) (hToF0 : 0 < ToF_0) :
    subOptimalCost ω F ToF ToF_0 = 0 ↔ F = 0 ∧ ToF = 0 := by
  rw [subOptimalCost_eq_zero_iff F hω0.le hω1.le hToF hToF0]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hA.resolve_left hω1.ne, hB.resolve_left hω0.ne'⟩,
    fun ⟨hF, hT⟩ ↦ ⟨Or.inr hF, Or.inr hT⟩⟩

/-- Multi-objective scalarization monotonicity: for `0 ≤ ω₁ < ω₂ ≤ 1` and `0 < ToF_0`, optimality
of `(F₁, ToF₁)` relative to `(F₂, ToF₂)` at `ω₁` and of `(F₂, ToF₂)` relative to `(F₁, ToF₁)` at
`ω₂` implies `F₁ᵀ F₁ ≤ F₂ᵀ F₂` and `ToF₂ ≤ ToF₁`. -/
theorem subOptimalCost_tradeoff {ω₁ ω₂ ToF₁ ToF₂ ToF_0 : ℝ} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → ℝ) (F₂ : Fin m₂ → ℝ)
    (hω₁ : 0 ≤ ω₁) (hω₁₂ : ω₁ < ω₂) (hω₂ : ω₂ ≤ 1) (hToF0 : 0 < ToF_0)
    (h₁ : subOptimalCost ω₁ F₁ ToF₁ ToF_0 ≤ subOptimalCost ω₁ F₂ ToF₂ ToF_0)
    (h₂ : subOptimalCost ω₂ F₂ ToF₂ ToF_0 ≤ subOptimalCost ω₂ F₁ ToF₁ ToF_0) :
    dotProduct F₁ F₁ ≤ dotProduct F₂ F₂ ∧ ToF₂ ≤ ToF₁ := by
  rw [subOptimalCost_def, subOptimalCost_def] at h₁ h₂
  set E₁ := dotProduct F₁ F₁; set E₂ := dotProduct F₂ F₂
  set τ₁ := ToF₁ / ToF_0; set τ₂ := ToF₂ / ToF_0
  have herr : (ω₂ - ω₁) * (E₁ - E₂) ≤ 0 := by nlinarith
  have htof : (ω₂ - ω₁) * (τ₂ - τ₁) ≤ 0 := by nlinarith
  have hd : 0 < ω₂ - ω₁ := sub_pos.mpr hω₁₂
  have hE : E₁ ≤ E₂ := by by_contra hlt; linarith [mul_pos hd (by linarith : 0 < E₁ - E₂)]
  have hτ : τ₂ ≤ τ₁ := by by_contra hlt; linarith [mul_pos hd (by linarith : 0 < τ₂ - τ₁)]
  exact ⟨hE, (div_le_div_iff_of_pos_right hToF0).mp hτ⟩

/-- Strict error trade-off: for `0 < ω₁ < 1` and `0 < ToF_0`, if `(F₁, ToF₁)` is at least as good
as `(F₂, ToF₂)` at `ω₁` while `ToF₂ < ToF₁`, then `F₁ᵀ F₁ < F₂ᵀ F₂`. -/
theorem subOptimalCost_strict_sqError_of_tof_lt {ω₁ ToF₁ ToF₂ ToF_0 : ℝ} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → ℝ) (F₂ : Fin m₂ → ℝ)
    (hω₁0 : 0 < ω₁) (hω₁1 : ω₁ < 1) (hToF0 : 0 < ToF_0)
    (h₁ : subOptimalCost ω₁ F₁ ToF₁ ToF_0 ≤ subOptimalCost ω₁ F₂ ToF₂ ToF_0)
    (hToF_lt : ToF₂ < ToF₁) :
    dotProduct F₁ F₁ < dotProduct F₂ F₂ := by
  rw [subOptimalCost_def, subOptimalCost_def] at h₁
  have hτ_lt : ToF₂ / ToF_0 < ToF₁ / ToF_0 := div_lt_div_of_pos_right hToF_lt hToF0
  have hpos : 0 < ω₁ * (ToF₁ / ToF_0 - ToF₂ / ToF_0) := mul_pos hω₁0 (sub_pos.mpr hτ_lt)
  by_contra hle
  linarith [mul_nonneg (sub_pos.mpr hω₁1).le
    (by linarith : 0 ≤ dotProduct F₁ F₁ - dotProduct F₂ F₂)]

/-- Symmetric strict flight-time trade-off: for `0 < ω₂ < 1` and `0 < ToF_0`, if `(F₂, ToF₂)` is
at least as good as `(F₁, ToF₁)` at `ω₂` while `F₁ᵀ F₁ < F₂ᵀ F₂`, then `ToF₂ < ToF₁`. -/
theorem subOptimalCost_strict_tof_of_sqError_lt {ω₂ ToF₁ ToF₂ ToF_0 : ℝ} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → ℝ) (F₂ : Fin m₂ → ℝ)
    (hω₂0 : 0 < ω₂) (hω₂1 : ω₂ < 1) (hToF0 : 0 < ToF_0)
    (h₂ : subOptimalCost ω₂ F₂ ToF₂ ToF_0 ≤ subOptimalCost ω₂ F₁ ToF₁ ToF_0)
    (hErr_lt : dotProduct F₁ F₁ < dotProduct F₂ F₂) :
    ToF₂ < ToF₁ := by
  rw [subOptimalCost_def, subOptimalCost_def] at h₂
  have hpos : 0 < (1 - ω₂) * (dotProduct F₂ F₂ - dotProduct F₁ F₁) :=
    mul_pos (sub_pos.mpr hω₂1) (sub_pos.mpr hErr_lt)
  have hτ_lt : ToF₂ / ToF_0 < ToF₁ / ToF_0 := by
    by_contra hle
    linarith [mul_nonneg hω₂0.le (by linarith : 0 ≤ ToF₂ / ToF_0 - ToF₁ / ToF_0)]
  exact (div_lt_div_iff_of_pos_right hToF0).mp hτ_lt

/-- Strict flight-time reduction under strict penalized-cost improvement (including `ω₁ = 0`): for
`0 ≤ ω₁ < ω₂ ≤ 1` and `0 < ToF_0`, if `(F₁, ToF₁)` beats or ties `(F₂, ToF₂)` at `ω₁` and
`(F₂, ToF₂)` strictly beats `(F₁, ToF₁)` at `ω₂`, then `ToF₂ < ToF₁`. -/
theorem subOptimalCost_strict_tof_of_strict_cost {ω₁ ω₂ ToF₁ ToF₂ ToF_0 : ℝ} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → ℝ) (F₂ : Fin m₂ → ℝ)
    (hω₁ : 0 ≤ ω₁) (hω₁₂ : ω₁ < ω₂) (hω₂ : ω₂ ≤ 1) (hToF0 : 0 < ToF_0)
    (h₁ : subOptimalCost ω₁ F₁ ToF₁ ToF_0 ≤ subOptimalCost ω₁ F₂ ToF₂ ToF_0)
    (h₂ : subOptimalCost ω₂ F₂ ToF₂ ToF_0 < subOptimalCost ω₂ F₁ ToF₁ ToF_0) :
    ToF₂ < ToF₁ := by
  have hE : dotProduct F₁ F₁ ≤ dotProduct F₂ F₂ :=
    (subOptimalCost_tradeoff F₁ F₂ hω₁ hω₁₂ hω₂ hToF0 h₁ h₂.le).1
  rw [subOptimalCost_def, subOptimalCost_def] at h₂
  have hω₂_pos : 0 < ω₂ := lt_of_le_of_lt hω₁ hω₁₂
  have hnonneg : 0 ≤ (1 - ω₂) * (dotProduct F₂ F₂ - dotProduct F₁ F₁) :=
    mul_nonneg (sub_nonneg.mpr hω₂) (sub_nonneg.mpr hE)
  have hτ_lt : ToF₂ / ToF_0 < ToF₁ / ToF_0 := by
    by_contra hle
    linarith [mul_nonneg hω₂_pos.le (by linarith : 0 ≤ ToF₂ / ToF_0 - ToF₁ / ToF_0)]
  exact (div_lt_div_iff_of_pos_right hToF0).mp hτ_lt

/-- Trajectory-level scalarization trade-off theorem for minimizers of `ffsSubOptimalObjective`
over any feasible set `S : Set (FFSTrajectory n_r n_θ)` on the uniform `m`-node grid. -/
theorem ffsSubOptimalObjective_minimizer_tradeoff {μ ω₁ ω₂ ToF_0 : ℝ} {n_r n_θ m : ℕ}
    {S : Set (FFSTrajectory n_r n_θ)} {traj₁ traj₂ : FFSTrajectory n_r n_θ}
    (hω₁ : 0 ≤ ω₁) (hω₁₂ : ω₁ < ω₂) (hω₂ : ω₂ ≤ 1) (hToF0 : 0 < ToF_0)
    (htraj₁ : traj₁ ∈ S) (htraj₂ : traj₂ ∈ S)
    (hmin₁ : ∀ traj ∈ S,
      ffsSubOptimalObjective μ ω₁ ToF_0 traj₁ (uniformNodes m traj₁.T) ≤
        ffsSubOptimalObjective μ ω₁ ToF_0 traj (uniformNodes m traj.T))
    (hmin₂ : ∀ traj ∈ S,
      ffsSubOptimalObjective μ ω₂ ToF_0 traj₂ (uniformNodes m traj₂.T) ≤
        ffsSubOptimalObjective μ ω₂ ToF_0 traj (uniformNodes m traj.T)) :
    ffsResidualSqError μ traj₁ (uniformNodes m traj₁.T) ≤
        ffsResidualSqError μ traj₂ (uniformNodes m traj₂.T) ∧
      traj₂.T ≤ traj₁.T ∧
      (0 < ω₁ → traj₂.T < traj₁.T →
        ffsResidualSqError μ traj₁ (uniformNodes m traj₁.T) <
          ffsResidualSqError μ traj₂ (uniformNodes m traj₂.T)) ∧
      (ω₂ < 1 →
        ffsResidualSqError μ traj₁ (uniformNodes m traj₁.T) <
          ffsResidualSqError μ traj₂ (uniformNodes m traj₂.T) →
        traj₂.T < traj₁.T) := by
  have hc₁ := hmin₁ traj₂ htraj₂; have hc₂ := hmin₂ traj₁ htraj₁
  rw [ffsSubOptimalObjective_def, ffsSubOptimalObjective_def] at hc₁ hc₂
  obtain ⟨hE, hT⟩ := subOptimalCost_tradeoff
    (ffsResidualVec μ traj₁ (uniformNodes m traj₁.T))
    (ffsResidualVec μ traj₂ (uniformNodes m traj₂.T)) hω₁ hω₁₂ hω₂ hToF0 hc₁ hc₂
  rw [← ffsResidualSqError_def, ← ffsResidualSqError_def] at hE
  refine ⟨hE, hT, fun hω₁0 hTlt ↦ ?_, fun hω₂1 hElt ↦ ?_⟩
  · rw [ffsResidualSqError_def, ffsResidualSqError_def]
    exact subOptimalCost_strict_sqError_of_tof_lt _ _ hω₁0 (lt_of_lt_of_le hω₁₂ hω₂) hToF0 hc₁ hTlt
  · rw [ffsResidualSqError_def, ffsResidualSqError_def] at hElt
    exact subOptimalCost_strict_tof_of_sqError_lt _ _ (lt_of_le_of_lt hω₁ hω₁₂) hω₂1 hToF0 hc₂ hElt

/-! ### Harmonic-Order Hierarchy and Objective Reduction -/

namespace FFSCoeffs

/-- Zero-padding `ℝ`-linear embedding of `FFSCoeffs N` into `FFSCoeffs M` for `N ≤ M`, pushing
cosine and sine coefficients forward along `Fin.castLE h` and vanishing above harmonic `N`. -/
def castLE {N M : ℕ} (h : N ≤ M) : FFSCoeffs N →ₗ[ℝ] FFSCoeffs M where
  toFun c :=
    { a0 := c.a0
      a := fun i ↦ ∑ k : Fin N, if Fin.castLE h k = i then c.a k else 0
      b := fun i ↦ ∑ k : Fin N, if Fin.castLE h k = i then c.b k else 0 }
  map_add' x y := by
    ext i
    · rfl
    · simp only [add_a, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    · simp only [add_b, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  map_smul' r x := by
    ext i
    · rfl
    · simp only [RingHom.id_apply, smul_a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    · simp only [RingHom.id_apply, smul_b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- Zeroth-order coefficient of `FFSCoeffs.castLE`. -/
@[simp, grind =] theorem castLE_a0 {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) :
    (castLE h c).a0 = c.a0 := by rfl

/-- Cosine coefficient of `FFSCoeffs.castLE` below harmonic order `N`. -/
@[simp] theorem castLE_a_lt {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) {i : Fin M} (hi : i.1 < N) :
    (castLE h c).a i = c.a ⟨i.1, hi⟩ := by
  change (∑ k : Fin N, if Fin.castLE h k = i then c.a k else 0) = c.a ⟨i.1, hi⟩
  have hiff : ∀ k : Fin N, (Fin.castLE h k = i) ↔ (k = ⟨i.1, hi⟩) := fun k ↦ by simp [Fin.ext_iff]
  simp [hiff]

/-- Cosine coefficient of `FFSCoeffs.castLE` vanishes at or above harmonic order `N`. -/
theorem castLE_a_ge {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) {i : Fin M} (hi : N ≤ i.1) :
    (castLE h c).a i = 0 := by
  change (∑ k : Fin N, if Fin.castLE h k = i then c.a k else 0) = 0
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ by
    have hkval : k.1 = i.1 := by simpa using congrArg Fin.val hk
    omega

/-- Sine coefficient of `FFSCoeffs.castLE` below harmonic order `N`. -/
@[simp] theorem castLE_b_lt {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) {i : Fin M} (hi : i.1 < N) :
    (castLE h c).b i = c.b ⟨i.1, hi⟩ := by
  change (∑ k : Fin N, if Fin.castLE h k = i then c.b k else 0) = c.b ⟨i.1, hi⟩
  have hiff : ∀ k : Fin N, (Fin.castLE h k = i) ↔ (k = ⟨i.1, hi⟩) := fun k ↦ by simp [Fin.ext_iff]
  simp [hiff]

/-- Sine coefficient of `FFSCoeffs.castLE` vanishes at or above harmonic order `N`. -/
theorem castLE_b_ge {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) {i : Fin M} (hi : N ≤ i.1) :
    (castLE h c).b i = 0 := by
  change (∑ k : Fin N, if Fin.castLE h k = i then c.b k else 0) = 0
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ by
    have hkval : k.1 = i.1 := by simpa using congrArg Fin.val hk
    omega

/-- Zero-padding harmonic embedding `FFSCoeffs.castLE h` is injective whenever `N ≤ M`. -/
theorem castLE_injective {N M : ℕ} (h : N ≤ M) : Function.Injective (castLE h) := by
  intro c₁ c₂ heq; ext k
  · simpa [castLE_a0] using congrArg a0 heq
  · have hk := congrFun (congrArg a heq) ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩
    rwa [castLE_a_lt h c₁ k.2, castLE_a_lt h c₂ k.2] at hk
  · have hk := congrFun (congrArg b heq) ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩
    rwa [castLE_b_lt h c₁ k.2, castLE_b_lt h c₂ k.2] at hk

/-- Zero-padding harmonic coefficients via `FFSCoeffs.castLE` preserves series evaluation. -/
@[simp, grind =] theorem castLE_eval {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) (T t : ℝ) :
    (castLE h c).eval T t = c.eval T t := by
  rw [eval_def, eval_def, castLE_a0]; congr 1
  let term : Fin M → ℝ := fun i ↦
    (castLE h c).a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
      (castLE h c).b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T)
  have hfilter : ∑ i : Fin M, term i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < N), term i := by
    refine (Finset.sum_filter_of_ne ?_).symm; intro i _ hne; by_contra hge
    exact hne (by simp [term, castLE_a_ge h c (Nat.le_of_not_lt hge),
      castLE_b_ge h c (Nat.le_of_not_lt hge)])
  rw [hfilter]
  refine Finset.sum_bij (fun (i : Fin M) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun k _ ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
    fun i hi ↦ by
      have hlt : i.1 < N := (Finset.mem_filter.mp hi).2
      simp only [term, castLE_a_lt h c hlt, castLE_b_lt h c hlt]

/-- Zero-padding harmonic coefficients preserves `evalDeriv1`. -/
@[simp, grind =] theorem castLE_evalDeriv1 {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) (T t : ℝ) :
    (castLE h c).evalDeriv1 T t = c.evalDeriv1 T t := by
  rw [← deriv_eval, funext (castLE_eval h c T), deriv_eval]
/-- Zero-padding harmonic coefficients preserves `evalDeriv2`. -/
@[simp, grind =] theorem castLE_evalDeriv2 {N M : ℕ} (h : N ≤ M) (c : FFSCoeffs N) (T t : ℝ) :
    (castLE h c).evalDeriv2 T t = c.evalDeriv2 T t := by
  rw [← deriv_evalDeriv1, funext (castLE_evalDeriv1 h c T), deriv_evalDeriv1]

end FFSCoeffs

namespace FFSTrajectory

/-- Zero-padding embedding of `FFSTrajectory n_r n_θ` into `FFSTrajectory n_r' n_θ'` for
`n_r ≤ n_r'` and `n_θ ≤ n_θ'`, preserving time scale `T` and trajectory shape. -/
def castLE {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) : FFSTrajectory n_r' n_θ' :=
  ⟨traj.T, FFSCoeffs.castLE hr traj.radial, FFSCoeffs.castLE hθ traj.angular⟩

/-- Time scale of `FFSTrajectory.castLE`. -/
@[simp, grind =] theorem castLE_T {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) : (traj.castLE hr hθ).T = traj.T := by rfl
/-- Radial coefficient tuple of `FFSTrajectory.castLE`. -/
@[simp, grind =] theorem castLE_radial {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) :
    (traj.castLE hr hθ).radial = FFSCoeffs.castLE hr traj.radial := by rfl
/-- Angular coefficient tuple of `FFSTrajectory.castLE`. -/
@[simp, grind =] theorem castLE_angular {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) :
    (traj.castLE hr hθ).angular = FFSCoeffs.castLE hθ traj.angular := by rfl

/-- Injectivity of the trajectory zero-padding embedding `FFSTrajectory.castLE`. -/
theorem castLE_injective {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') :
    Function.Injective (castLE hr hθ) := fun _ _ heq ↦
  FFSTrajectory.ext (by simpa [castLE_T] using congrArg T heq)
    (FFSCoeffs.castLE_injective hr (by simpa [castLE_radial] using congrArg radial heq))
    (FFSCoeffs.castLE_injective hθ (by simpa [castLE_angular] using congrArg angular heq))

/-- `FFSTrajectory.castLE` preserves the radial state function `r`. -/
@[simp, grind =] theorem castLE_r {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).r t = traj.r t := by
  rw [r_def, r_def, castLE_T, castLE_radial, FFSCoeffs.castLE_eval]
/-- `FFSTrajectory.castLE` preserves the polar-angle state function `θ`. -/
@[simp, grind =] theorem castLE_θ {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).θ t = traj.θ t := by
  rw [θ_def, θ_def, castLE_T, castLE_angular, FFSCoeffs.castLE_eval]
/-- `FFSTrajectory.castLE` preserves the closed-form radial velocity `rDot`. -/
@[simp, grind =] theorem castLE_rDot {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).rDot t = traj.rDot t := by
  rw [rDot_def, rDot_def, castLE_T, castLE_radial, FFSCoeffs.castLE_evalDeriv1]
/-- `FFSTrajectory.castLE` preserves the closed-form radial acceleration `rDDot`. -/
@[simp, grind =] theorem castLE_rDDot {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).rDDot t = traj.rDDot t := by
  rw [rDDot_def, rDDot_def, castLE_T, castLE_radial, FFSCoeffs.castLE_evalDeriv2]
/-- `FFSTrajectory.castLE` preserves the closed-form angular rate `θDot`. -/
@[simp, grind =] theorem castLE_θDot {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).θDot t = traj.θDot t := by
  rw [θDot_def, θDot_def, castLE_T, castLE_angular, FFSCoeffs.castLE_evalDeriv1]
/-- `FFSTrajectory.castLE` preserves the closed-form angular acceleration `θDDot`. -/
@[simp, grind =] theorem castLE_θDDot {n_r n_r' n_θ n_θ' : ℕ} (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ')
    (traj : FFSTrajectory n_r n_θ) (t : ℝ) : (traj.castLE hr hθ).θDDot t = traj.θDDot t := by
  rw [θDDot_def, θDDot_def, castLE_T, castLE_angular, FFSCoeffs.castLE_evalDeriv2]

end FFSTrajectory

/-- `FFSTrajectory.castLE` preserves `ffsPointwiseResidual` everywhere. -/
@[simp, grind =] theorem ffsPointwiseResidual_castLE (μ : ℝ) {n_r n_r' n_θ n_θ' : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    ffsPointwiseResidual μ (traj.castLE hr hθ) t = ffsPointwiseResidual μ traj t := by
  simp [ffsPointwiseResidual_def]
/-- `FFSTrajectory.castLE` preserves the discretized residual vector `ffsResidualVec`. -/
@[simp, grind =] theorem ffsResidualVec_castLE (μ : ℝ) {n_r n_r' n_θ n_θ' m : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualVec μ (traj.castLE hr hθ) nodes = ffsResidualVec μ traj nodes := by ext i; simp
/-- `FFSTrajectory.castLE` preserves the squared equation-of-motion error `ffsResidualSqError`. -/
@[simp, grind =] theorem ffsResidualSqError_castLE (μ : ℝ) {n_r n_r' n_θ n_θ' m : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsResidualSqError μ (traj.castLE hr hθ) nodes = ffsResidualSqError μ traj nodes := by
  simp [ffsResidualSqError_def]
/-- `FFSTrajectory.castLE` preserves the multi-objective cost `ffsSubOptimalObjective`. -/
@[simp, grind =] theorem ffsSubOptimalObjective_castLE (μ ω ToF_0 : ℝ) {n_r n_r' n_θ n_θ' m : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (traj : FFSTrajectory n_r n_θ) (nodes : Fin m → ℝ) :
    ffsSubOptimalObjective μ ω ToF_0 (traj.castLE hr hθ) nodes =
      ffsSubOptimalObjective μ ω ToF_0 traj nodes := by simp [ffsSubOptimalObjective_def]

/-- Harmonic-order hierarchy for the multi-objective cost: for any feasibility predicate
`P : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop` depending only on `(traj.T, traj.r, traj.θ)`, increasing
`(n_r, n_θ) ≤ (n_r', n_θ')` never increases `sInf` of `ffsSubOptimalObjective` over feasible
trajectories with `0 ≤ traj.T`. -/
theorem ffsSubOptimalObjective_sInf_le_of_le (μ : ℝ) {ω ToF_0 : ℝ} {n_r n_r' n_θ n_θ' m : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hToF0 : 0 < ToF_0)
    (P : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (hne : {traj : FFSTrajectory n_r n_θ | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}.Nonempty) :
    sInf ((fun traj : FFSTrajectory n_r' n_θ' ↦
        ffsSubOptimalObjective μ ω ToF_0 traj (uniformNodes m traj.T)) ''
          {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) ≤
      sInf ((fun traj : FFSTrajectory n_r n_θ ↦
        ffsSubOptimalObjective μ ω ToF_0 traj (uniformNodes m traj.T)) ''
          {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) := by
  refine csInf_le_csInf ?_ (hne.image _) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨traj, ⟨_, hT0⟩, rfl⟩
    exact ffsSubOptimalObjective_nonneg μ traj _ hω0 hω1 hT0 hToF0
  · rintro _ ⟨traj, ⟨hP, hT0⟩, rfl⟩
    refine ⟨traj.castLE hr hθ, ⟨?_, ?_⟩, by simp⟩
    · rw [traj.castLE_T hr hθ, funext (traj.castLE_r hr hθ), funext (traj.castLE_θ hr hθ)]
      exact hP
    · rw [traj.castLE_T hr hθ]; exact hT0

/-- Specialization of the harmonic-order hierarchy at `ω = 0`: increasing `(n_r, n_θ)` never
increases the infimum equation-of-motion squared residual error `ffsResidualSqError`. -/
theorem ffsResidualSqError_sInf_le_of_le (μ : ℝ) {n_r n_r' n_θ n_θ' m : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (P : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (hne : {traj : FFSTrajectory n_r n_θ | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}.Nonempty) :
    sInf ((fun traj : FFSTrajectory n_r' n_θ' ↦
        ffsResidualSqError μ traj (uniformNodes m traj.T)) ''
          {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) ≤
      sInf ((fun traj : FFSTrajectory n_r n_θ ↦
        ffsResidualSqError μ traj (uniformNodes m traj.T)) ''
          {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) := by
  simpa using ffsSubOptimalObjective_sInf_le_of_le μ hr hθ le_rfl zero_le_one zero_lt_one P hne

/-- Specialization of the harmonic-order hierarchy at `ω = 1`: for `0 < ToF_0`, increasing
`(n_r, n_θ)` never increases the infimum normalized time of flight `traj.T / ToF_0`. -/
theorem normalizedToF_sInf_le_of_le {ToF_0 : ℝ} {n_r n_r' n_θ n_θ' : ℕ}
    (hr : n_r ≤ n_r') (hθ : n_θ ≤ n_θ') (hToF0 : 0 < ToF_0)
    (P : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (hne : {traj : FFSTrajectory n_r n_θ | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}.Nonempty) :
    sInf ((fun traj : FFSTrajectory n_r' n_θ' ↦ traj.T / ToF_0) ''
        {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) ≤
      sInf ((fun traj : FFSTrajectory n_r n_θ ↦ traj.T / ToF_0) ''
        {traj | P traj.T traj.r traj.θ ∧ 0 ≤ traj.T}) := by
  simpa using ffsSubOptimalObjective_sInf_le_of_le (m := 0) 0 hr hθ zero_le_one le_rfl hToF0 P hne

/-! ### Target Orbital Rate, Mean Anomaly Change, and Moving-Target Rendezvous -/

/-- Mean orbital angular rate `n = √(μ / r_f^3)` of a circular target orbit of radius `r_f`. -/
noncomputable def targetOrbitalRate (μ r_f : ℝ) : ℝ := Real.sqrt (μ / r_f ^ 3)

/-- Defining formula for `targetOrbitalRate`. -/
theorem targetOrbitalRate_def (μ r_f : ℝ) : targetOrbitalRate μ r_f = Real.sqrt (μ / r_f ^ 3) := by
  rfl
/-- `targetOrbitalRate` is always nonnegative. -/
theorem targetOrbitalRate_nonneg (μ r_f : ℝ) : 0 ≤ targetOrbitalRate μ r_f := by
  rw [targetOrbitalRate_def]; exact Real.sqrt_nonneg _
/-- For `0 < μ` and `0 < r_f`, `targetOrbitalRate μ r_f` is strictly positive. -/
theorem targetOrbitalRate_pos {μ r_f : ℝ} (hμ : 0 < μ) (hr : 0 < r_f) :
    0 < targetOrbitalRate μ r_f := by
  rw [targetOrbitalRate_def]; exact Real.sqrt_pos.mpr (div_pos hμ (pow_pos hr 3))
/-- Square of `targetOrbitalRate μ r_f` when `0 ≤ μ` and `0 ≤ r_f`. -/
theorem targetOrbitalRate_sq {μ r_f : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r_f) :
    targetOrbitalRate μ r_f ^ 2 = μ / r_f ^ 3 := by
  rw [targetOrbitalRate_def]; exact Real.sq_sqrt (div_nonneg hμ (pow_nonneg hr 3))
/-- In canonical units (`μ = 1`, `r = 1`), the circular orbital rate equals `1`. -/
@[simp, grind =] theorem targetOrbitalRate_one_one : targetOrbitalRate 1 1 = 1 := by
  rw [targetOrbitalRate_def]; norm_num

/-- Change in mean anomaly `ΔM = n * (ToF - ToF_0)` across flight-time variation at rate `n`. -/
def meanAnomalyChange (n ToF ToF_0 : ℝ) : ℝ := n * (ToF - ToF_0)
/-- Defining formula for `meanAnomalyChange`. -/
theorem meanAnomalyChange_def (n ToF ToF_0 : ℝ) :
    meanAnomalyChange n ToF ToF_0 = n * (ToF - ToF_0) := by rfl
/-- At `ToF = ToF_0`, the mean anomaly change vanishes. -/
@[simp, grind =] theorem meanAnomalyChange_self (n ToF_0 : ℝ) :
    meanAnomalyChange n ToF_0 ToF_0 = 0 := by simp [meanAnomalyChange_def]
/-- For positive orbital rate `0 < n`, `meanAnomalyChange n · ToF_0` is strictly increasing. -/
theorem strictMono_meanAnomalyChange {n : ℝ} (hn : 0 < n) (ToF_0 : ℝ) :
    StrictMono (fun ToF ↦ meanAnomalyChange n ToF ToF_0) := fun _ _ ht ↦ by
  dsimp only; rw [meanAnomalyChange_def, meanAnomalyChange_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht ToF_0) hn

/-- Updated terminal polar angle `θ_f = θ_{f,0} + √(μ / r_f^3) * (ToF - ToF_0)` for moving-target
spacecraft rendezvous. -/
noncomputable def rendezvousPolarAngle (μ r_f θ_f0 ToF ToF_0 : ℝ) : ℝ :=
  θ_f0 + meanAnomalyChange (targetOrbitalRate μ r_f) ToF ToF_0
/-- Defining formula for `rendezvousPolarAngle`. -/
theorem rendezvousPolarAngle_def (μ r_f θ_f0 ToF ToF_0 : ℝ) :
    rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0 =
      θ_f0 + meanAnomalyChange (targetOrbitalRate μ r_f) ToF ToF_0 := by rfl
/-- Explicit square-root expansion of `rendezvousPolarAngle`. -/
theorem rendezvousPolarAngle_eq (μ r_f θ_f0 ToF ToF_0 : ℝ) :
    rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0 =
      θ_f0 + Real.sqrt (μ / r_f ^ 3) * (ToF - ToF_0) := by rfl
/-- At `ToF = ToF_0`, `rendezvousPolarAngle` equals the reference polar angle `θ_f0`. -/
@[simp, grind =] theorem rendezvousPolarAngle_self (μ r_f θ_f0 ToF_0 : ℝ) :
    rendezvousPolarAngle μ r_f θ_f0 ToF_0 ToF_0 = θ_f0 := by simp [rendezvousPolarAngle_def]
/-- For `0 < μ` and `0 < r_f`, `rendezvousPolarAngle` is strictly increasing in `ToF`. -/
theorem strictMono_rendezvousPolarAngle {μ r_f : ℝ} (hμ : 0 < μ) (hr : 0 < r_f)
    (θ_f0 ToF_0 : ℝ) : StrictMono (fun ToF ↦ rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0) :=
  fun _ _ ht ↦ by
    dsimp only
    have hlt := strictMono_meanAnomalyChange (targetOrbitalRate_pos hμ hr) ToF_0 ht
    dsimp only at hlt; rw [rendezvousPolarAngle_def, rendezvousPolarAngle_def]; linarith

/-- Derivative of `rendezvousPolarAngle` with respect to `ToF` equals `targetOrbitalRate μ r_f`. -/
theorem hasDerivAt_rendezvousPolarAngle (μ r_f θ_f0 ToF ToF_0 : ℝ) :
    HasDerivAt (fun t ↦ rendezvousPolarAngle μ r_f θ_f0 t ToF_0)
      (targetOrbitalRate μ r_f) ToF := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - ToF_0) 1 ToF := by
    simpa using (hasDerivAt_id ToF).sub_const ToF_0
  have hmul : HasDerivAt (fun t : ℝ ↦ targetOrbitalRate μ r_f * (t - ToF_0))
      (targetOrbitalRate μ r_f) ToF := by
    simpa only [mul_one] using hsub.const_mul (targetOrbitalRate μ r_f)
  simpa only [rendezvousPolarAngle_def, meanAnomalyChange_def, zero_add] using
    (hasDerivAt_const ToF θ_f0).fun_add hmul
/-- `deriv` form of `hasDerivAt_rendezvousPolarAngle`. -/
@[simp] theorem deriv_rendezvousPolarAngle (μ r_f θ_f0 ToF ToF_0 : ℝ) :
    deriv (fun t ↦ rendezvousPolarAngle μ r_f θ_f0 t ToF_0) ToF = targetOrbitalRate μ r_f :=
  (hasDerivAt_rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0).deriv

/-- Time-dependent polar angle `θ_target(t)` of a target spacecraft in a circular Kepler orbit of
radius `r_f` passing through `θ_f0` at time `ToF_0`. -/
noncomputable def targetCircularAngle (μ r_f θ_f0 ToF_0 t : ℝ) : ℝ :=
  rendezvousPolarAngle μ r_f θ_f0 t ToF_0
/-- Defining formula for `targetCircularAngle`. -/
theorem targetCircularAngle_def (μ r_f θ_f0 ToF_0 t : ℝ) :
    targetCircularAngle μ r_f θ_f0 ToF_0 t = rendezvousPolarAngle μ r_f θ_f0 t ToF_0 := by rfl
/-- At `t = ToF_0`, `targetCircularAngle` passes through the reference angle `θ_f0`. -/
@[simp, grind =] theorem targetCircularAngle_at_ref (μ r_f θ_f0 ToF_0 : ℝ) :
    targetCircularAngle μ r_f θ_f0 ToF_0 ToF_0 = θ_f0 := by
  rw [targetCircularAngle_def, rendezvousPolarAngle_self]
/-- Time derivative of `targetCircularAngle` equals `targetOrbitalRate μ r_f`. -/
theorem hasDerivAt_targetCircularAngle (μ r_f θ_f0 ToF_0 t : ℝ) :
    HasDerivAt (targetCircularAngle μ r_f θ_f0 ToF_0) (targetOrbitalRate μ r_f) t := by
  rw [funext (targetCircularAngle_def μ r_f θ_f0 ToF_0)]
  exact hasDerivAt_rendezvousPolarAngle μ r_f θ_f0 t ToF_0
/-- `deriv` of `targetCircularAngle` equals `targetOrbitalRate μ r_f`. -/
@[simp, grind =] theorem deriv_targetCircularAngle (μ r_f θ_f0 ToF_0 t : ℝ) :
    deriv (targetCircularAngle μ r_f θ_f0 ToF_0) t = targetOrbitalRate μ r_f :=
  (hasDerivAt_targetCircularAngle μ r_f θ_f0 ToF_0 t).deriv

/-- The moving circular target state `(fun _ ↦ r_f, targetCircularAngle μ r_f θ_f0 ToF_0)` with zero
thrust solves the polar equations of motion on `Set.univ` whenever `0 ≤ μ` and `0 < r_f`. -/
theorem isPolarEOMSolutionOn_targetCircular {μ r_f : ℝ} (hμ : 0 ≤ μ) (hr_f : 0 < r_f)
    (θ_f0 ToF_0 : ℝ) (α : ℝ → ℝ) :
    IsPolarEOMSolutionOn μ (fun _ ↦ r_f) (targetCircularAngle μ r_f θ_f0 ToF_0)
      (fun _ ↦ 0) α Set.univ := by
  have heq : targetCircularAngle μ r_f θ_f0 ToF_0 =
      fun t ↦ (θ_f0 - Real.sqrt (μ / r_f ^ 3) * ToF_0) + Real.sqrt (μ / r_f ^ 3) * t := by
    ext t; rw [targetCircularAngle_def, rendezvousPolarAngle_eq]; ring
  rw [heq]
  exact isPolarEOMSolutionOn_circularKepler hμ hr_f (θ_f0 - Real.sqrt (μ / r_f ^ 3) * ToF_0) α

/-- A spacecraft trajectory `(r, θ)` matches the full position-velocity polar state of the circular
target orbit `(fun _ ↦ r_f, targetCircularAngle μ r_f θ_f0 ToF_0)` at arrival time `ToF` iff
`r ToF = r_f`, `deriv r ToF = 0`, `θ ToF = rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0`, and
`deriv θ ToF = targetOrbitalRate μ r_f`. -/
theorem rendezvousStateMatch_iff (μ r_f θ_f0 ToF ToF_0 : ℝ) (r θ : ℝ → ℝ) :
    (let r_target : ℝ → ℝ := fun _ ↦ r_f
     let θ_target : ℝ → ℝ := targetCircularAngle μ r_f θ_f0 ToF_0
     r ToF = r_target ToF ∧ deriv r ToF = deriv r_target ToF ∧
       θ ToF = θ_target ToF ∧ deriv θ ToF = deriv θ_target ToF) ↔
      (r ToF = r_f ∧ deriv r ToF = 0 ∧
        θ ToF = rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0 ∧
        deriv θ ToF = targetOrbitalRate μ r_f) := by
  dsimp only; rw [deriv_const, deriv_targetCircularAngle, targetCircularAngle_def]

/-! ### Boundary-Eliminated Coupled FFS Trajectories for Orbit Raising and Rendezvous -/

/-- General coupled boundary-condition elimination for `FFSTrajectory n_r n_θ`: for `2 ≤ n_r`,
`2 ≤ n_θ`, `ToF ≠ 0`, and any free zeroth and higher (`≥ 3`) harmonics, there is a unique
`FFSTrajectory n_r n_θ` with time scale `ToF` matching all eight endpoint boundary conditions. -/
theorem exists_unique_ffsTrajectory_satisfying_bc {n_r n_θ : ℕ}
    (hn_r : 2 ≤ n_r) (hn_θ : 2 ≤ n_θ) {ToF : ℝ} (hToF : ToF ≠ 0)
    (r_i v_i r_f v_f θ_i ω_i θ_f ω_f a0 c0 : ℝ) (aRest bRest cRest dRest : ℕ → ℝ) :
    ∃! traj : FFSTrajectory n_r n_θ,
      traj.T = ToF ∧ traj.radial.a0 = a0 ∧
      (∀ i : Fin n_r, 2 ≤ i.1 →
        traj.radial.a i = aRest (i.1 + 1) ∧ traj.radial.b i = bRest (i.1 + 1)) ∧
      traj.angular.a0 = c0 ∧
      (∀ j : Fin n_θ, 2 ≤ j.1 →
        traj.angular.a j = cRest (j.1 + 1) ∧ traj.angular.b j = dRest (j.1 + 1)) ∧
      traj.r 0 = r_i ∧ deriv traj.r 0 = v_i ∧ traj.r ToF = r_f ∧ deriv traj.r ToF = v_f ∧
      traj.θ 0 = θ_i ∧ deriv traj.θ 0 = ω_i ∧ traj.θ ToF = θ_f ∧ deriv traj.θ ToF = ω_f := by
  obtain ⟨rad, ⟨ha0, hrest_r, hr0, hdr0, hrT, hdrT⟩, hrad_uniq⟩ :=
    exists_unique_ffsCoeffs_satisfying_boundary hn_r hToF r_i v_i r_f v_f a0 aRest bRest
  obtain ⟨ang, ⟨hc0, hrest_θ, hθ0, hdθ0, hθT, hdθT⟩, hang_uniq⟩ :=
    exists_unique_ffsCoeffs_satisfying_boundary hn_θ hToF θ_i ω_i θ_f ω_f c0 cRest dRest
  refine ⟨⟨ToF, rad, ang⟩, ?_, ?_⟩
  · have hr_eq : (⟨ToF, rad, ang⟩ : FFSTrajectory n_r n_θ).r = rad.eval ToF :=
      funext (FFSTrajectory.r_def _)
    have hθ_eq : (⟨ToF, rad, ang⟩ : FFSTrajectory n_r n_θ).θ = ang.eval ToF :=
      funext (FFSTrajectory.θ_def _)
    refine ⟨rfl, ha0, hrest_r, hc0, hrest_θ, ?_⟩
    rw [hr_eq, hθ_eq]; exact ⟨hr0, hdr0, hrT, hdrT, hθ0, hdθ0, hθT, hdθT⟩
  · rintro traj ⟨hT, ha0', hrest_r', hc0', hrest_θ', hr0', hdr0', hrT', hdrT',
      hθ0', hdθ0', hθT', hdθT'⟩
    have hr_eq : traj.r = traj.radial.eval ToF := by ext t; rw [traj.r_def, hT]
    have hθ_eq : traj.θ = traj.angular.eval ToF := by ext t; rw [traj.θ_def, hT]
    rw [hr_eq] at hr0' hdr0' hrT' hdrT'; rw [hθ_eq] at hθ0' hdθ0' hθT' hdθT'
    exact FFSTrajectory.ext hT
      (hrad_uniq traj.radial ⟨ha0', hrest_r', hr0', hdr0', hrT', hdrT'⟩)
      (hang_uniq traj.angular ⟨hc0', hrest_θ', hθ0', hdθ0', hθT', hdθT'⟩)

/-- Boundary-eliminated existence and uniqueness for circular-to-circular orbit raising with any
chosen terminal polar angle `θ_f`. -/
theorem exists_unique_ffsTrajectory_orbitRaising_bc {n_r n_θ : ℕ}
    (hn_r : 2 ≤ n_r) (hn_θ : 2 ≤ n_θ) {ToF : ℝ} (hToF : ToF ≠ 0)
    (μ r_i r_f θ_i θ_f a0 c0 : ℝ) (aRest bRest cRest dRest : ℕ → ℝ) :
    ∃! traj : FFSTrajectory n_r n_θ,
      traj.T = ToF ∧ traj.radial.a0 = a0 ∧
      (∀ i : Fin n_r, 2 ≤ i.1 →
        traj.radial.a i = aRest (i.1 + 1) ∧ traj.radial.b i = bRest (i.1 + 1)) ∧
      traj.angular.a0 = c0 ∧
      (∀ j : Fin n_θ, 2 ≤ j.1 →
        traj.angular.a j = cRest (j.1 + 1) ∧ traj.angular.b j = dRest (j.1 + 1)) ∧
      traj.r 0 = r_i ∧ deriv traj.r 0 = 0 ∧ traj.r ToF = r_f ∧ deriv traj.r ToF = 0 ∧
      traj.θ 0 = θ_i ∧ deriv traj.θ 0 = targetOrbitalRate μ r_i ∧
      traj.θ ToF = θ_f ∧ deriv traj.θ ToF = targetOrbitalRate μ r_f :=
  exists_unique_ffsTrajectory_satisfying_bc hn_r hn_θ hToF r_i 0 r_f 0 θ_i
    (targetOrbitalRate μ r_i) θ_f (targetOrbitalRate μ r_f) a0 c0 aRest bRest cRest dRest

/-- Boundary-eliminated existence and uniqueness for circular-to-circular moving-target rendezvous
via `rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0`. -/
theorem exists_unique_ffsTrajectory_rendezvous_bc {n_r n_θ : ℕ}
    (hn_r : 2 ≤ n_r) (hn_θ : 2 ≤ n_θ) {ToF : ℝ} (hToF : ToF ≠ 0)
    (μ r_i r_f θ_i θ_f0 ToF_0 a0 c0 : ℝ) (aRest bRest cRest dRest : ℕ → ℝ) :
    ∃! traj : FFSTrajectory n_r n_θ,
      traj.T = ToF ∧ traj.radial.a0 = a0 ∧
      (∀ i : Fin n_r, 2 ≤ i.1 →
        traj.radial.a i = aRest (i.1 + 1) ∧ traj.radial.b i = bRest (i.1 + 1)) ∧
      traj.angular.a0 = c0 ∧
      (∀ j : Fin n_θ, 2 ≤ j.1 →
        traj.angular.a j = cRest (j.1 + 1) ∧ traj.angular.b j = dRest (j.1 + 1)) ∧
      traj.r 0 = r_i ∧ deriv traj.r 0 = 0 ∧ traj.r ToF = r_f ∧ deriv traj.r ToF = 0 ∧
      traj.θ 0 = θ_i ∧ deriv traj.θ 0 = targetOrbitalRate μ r_i ∧
      traj.θ ToF = rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0 ∧
      deriv traj.θ ToF = targetOrbitalRate μ r_f :=
  exists_unique_ffsTrajectory_orbitRaising_bc hn_r hn_θ hToF μ r_i r_f θ_i
    (rendezvousPolarAngle μ r_f θ_f0 ToF ToF_0) a0 c0 aRest bRest cRest dRest

/-! ### Earth LEO-to-GEO Canonical Units and Test Cases -/

/-- Earth gravitational parameter `μ = 398601.2` in `km^3 / s^2`. -/
noncomputable def earthGravitationalParamKm : ℝ := 3986012 / 10
/-- Initial low-Earth circular orbit radius `r_i = 6570` in `km`. -/
def leoRadiusKm : ℝ := 6570
/-- Target geostationary circular orbit radius `r_f = 42160` in `km`. -/
def geoRadiusKm : ℝ := 42160
/-- Initial time-of-flight guess `ToF_0 = 120000` in seconds. -/
def initialToFGuessSec : ℝ := 120000
/-- Canonical distance unit `1 DU = 6570 km` equal to the initial LEO radius. -/
def earthCanonicalDU : ℝ := leoRadiusKm
/-- Canonical time unit `1 TU = √(DU^3 / μ)` in seconds. -/
noncomputable def earthCanonicalTU : ℝ :=
  Real.sqrt (earthCanonicalDU ^ 3 / earthGravitationalParamKm)
/-- Target GEO radius in canonical distance units (`42160 / 6570 DU`). -/
noncomputable def geoRadiusCanonical : ℝ := geoRadiusKm / earthCanonicalDU
/-- Initial time-of-flight guess `ToF_0` expressed in canonical time units (`TU`). -/
noncomputable def initialToFGuessCanonical : ℝ := initialToFGuessSec / earthCanonicalTU
/-- Maximum allowed thrust acceleration magnitude `T_{a,max} = 0.0102` in canonical `DU / TU^2`. -/
noncomputable def maxThrustCanonical : ℝ := 102 / 10000
/-- Reference terminal polar angle `θ_{f,0} = 12π` for LEO-to-GEO orbit raising. -/
noncomputable def orbitRaisingRefAngle : ℝ := 12 * Real.pi
/-- Reference terminal polar angle `θ_{f,0} = 13π` for LEO-to-GEO rendezvous. -/
noncomputable def rendezvousRefAngle : ℝ := 13 * Real.pi

/-- Percentage reduction in time of flight `(tofUnpenalized - tofPenalized) / tofUnpenalized * 100`
relative to an unpenalized baseline flight time. -/
noncomputable def timeOfFlightReductionPct (tofUnpenalized tofPenalized : ℝ) : ℝ :=
  (tofUnpenalized - tofPenalized) / tofUnpenalized * 100
/-- Defining formula for `timeOfFlightReductionPct`. -/
theorem timeOfFlightReductionPct_def (tofUnpenalized tofPenalized : ℝ) :
    timeOfFlightReductionPct tofUnpenalized tofPenalized =
      (tofUnpenalized - tofPenalized) / tofUnpenalized * 100 := by rfl

/-- Positivity of `earthGravitationalParamKm`. -/
theorem earthGravitationalParamKm_pos : 0 < earthGravitationalParamKm := by
  norm_num [earthGravitationalParamKm]
/-- Positivity of the canonical distance unit `earthCanonicalDU`. -/
theorem earthCanonicalDU_pos : 0 < earthCanonicalDU := by norm_num [earthCanonicalDU, leoRadiusKm]
/-- Positivity of the canonical time unit `earthCanonicalTU`. -/
theorem earthCanonicalTU_pos : 0 < earthCanonicalTU :=
  Real.sqrt_pos.mpr (div_pos (pow_pos earthCanonicalDU_pos 3) earthGravitationalParamKm_pos)
/-- Tight numerical enclosure `843 < earthCanonicalTU < 844` (in seconds). -/
theorem earthCanonicalTU_bounds : 843 < earthCanonicalTU ∧ earthCanonicalTU < 844 := by
  rw [earthCanonicalTU]
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩ <;>
    norm_num [earthCanonicalDU, leoRadiusKm, earthGravitationalParamKm]
/-- Canonical gravitational normalization identity `DU^3 / TU^2 = μ`. -/
theorem earthCanonicalDU_cubed_div_TU_sq :
    earthCanonicalDU ^ 3 / earthCanonicalTU ^ 2 = earthGravitationalParamKm := by
  have hdu : 0 < earthCanonicalDU ^ 3 := pow_pos earthCanonicalDU_pos 3
  rw [earthCanonicalTU, Real.sq_sqrt (div_nonneg hdu.le earthGravitationalParamKm_pos.le),
    div_div_cancel₀ hdu.ne']
/-- Target GEO radius in canonical units strictly exceeds the LEO canonical unit radius `1`. -/
theorem one_lt_geoRadiusCanonical : 1 < geoRadiusCanonical := by
  norm_num [geoRadiusCanonical, geoRadiusKm, earthCanonicalDU, leoRadiusKm]
/-- Tight integer enclosure `6 < geoRadiusCanonical < 7` in canonical distance units. -/
theorem geoRadiusCanonical_bounds : 6 < geoRadiusCanonical ∧ geoRadiusCanonical < 7 := by
  norm_num [geoRadiusCanonical, geoRadiusKm, earthCanonicalDU, leoRadiusKm]
/-- Tight numerical enclosure `142 < initialToFGuessCanonical < 143` (in `TU`). -/
theorem initialToFGuessCanonical_bounds :
    142 < initialToFGuessCanonical ∧ initialToFGuessCanonical < 143 := by
  obtain ⟨htu_lo, htu_hi⟩ := earthCanonicalTU_bounds
  rw [initialToFGuessCanonical, initialToFGuessSec]
  exact ⟨lt_trans (by norm_num) (div_lt_div_of_pos_left (by norm_num) earthCanonicalTU_pos htu_hi),
    lt_trans (div_lt_div_of_pos_left (by norm_num) (by norm_num) htu_lo) (by norm_num)⟩
/-- Positivity of `initialToFGuessCanonical`. -/
theorem initialToFGuessCanonical_pos : 0 < initialToFGuessCanonical :=
  lt_trans (by norm_num) initialToFGuessCanonical_bounds.1

/-- For `0 < tofUnpenalized`, `timeOfFlightReductionPct` is positive iff
`tofPenalized < tofUnpenalized`. -/
theorem timeOfFlightReductionPct_pos_iff {tofUnpenalized tofPenalized : ℝ}
    (hpos : 0 < tofUnpenalized) :
    0 < timeOfFlightReductionPct tofUnpenalized tofPenalized ↔ tofPenalized < tofUnpenalized := by
  rw [timeOfFlightReductionPct_def]
  refine ⟨fun h ↦ ?_, fun hlt ↦ by linarith [div_pos (sub_pos.mpr hlt) hpos]⟩
  linarith [(div_pos_iff_of_pos_right hpos).mp (by linarith :
    0 < (tofUnpenalized - tofPenalized) / tofUnpenalized)]
/-- Verification of the reported percentage flight-time reductions to within `0.01%`. -/
theorem benchmark_tof_reduction_enclosures :
    |timeOfFlightReductionPct (3324 / 100) (2153 / 100) - 3523 / 100| < 1 / 100 ∧
      |timeOfFlightReductionPct (3334 / 100) (1791 / 100) - 4629 / 100| < 1 / 100 ∧
      |timeOfFlightReductionPct (3334 / 100) (1738 / 100) - 4787 / 100| < 1 / 100 ∧
      |timeOfFlightReductionPct (4084 / 100) (2519 / 100) - 3832 / 100| < 1 / 100 ∧
      |timeOfFlightReductionPct (4084 / 100) (2208 / 100) - 4594 / 100| < 1 / 100 := by
  simp only [timeOfFlightReductionPct_def, abs_lt]; norm_num

/-- Harmonic-order, discretization-grid, thrust-limit, and scalarization-weight configuration for an
FFS trajectory design test case. -/
@[ext]
structure FFSTestCaseConfig where
  /-- Number of radial Fourier harmonics `n_r`. -/
  n_r : ℕ
  /-- Number of polar-angle Fourier harmonics `n_θ`. -/
  n_θ : ℕ
  /-- Number of equally spaced discretization points (`DP`) along `[0, ToF]`. -/
  discretizationPoints : ℕ
  /-- Maximum allowed thrust acceleration magnitude `T_{a,max}` in canonical units. -/
  T_a_max : ℝ
  /-- Time-of-flight penalty weight `ω ∈ [0, 1]`. -/
  ω : ℝ

/-- Orbit Raising Case 1 configuration (`n_r = 2`, `n_θ = 3`, `DP = 160`, `ω = 0.5`). -/
noncomputable def orbitRaisingCase1Config : FFSTestCaseConfig :=
  ⟨2, 3, 160, maxThrustCanonical, 1 / 2⟩
/-- Orbit Raising Case 2 configuration (`n_r = 3`, `n_θ = 4`, `DP = 160`, `ω = 0.01`). -/
noncomputable def orbitRaisingCase2Config : FFSTestCaseConfig :=
  ⟨3, 4, 160, maxThrustCanonical, 1 / 100⟩
/-- Orbit Raising Case 3 configuration (`n_r = 5`, `n_θ = 7`, `DP = 40`, `ω = 0.01`). -/
noncomputable def orbitRaisingCase3Config : FFSTestCaseConfig :=
  ⟨5, 7, 40, maxThrustCanonical, 1 / 100⟩
/-- Rendezvous Case 4 configuration (`n_r = 3`, `n_θ = 4`, `DP = 160`, `ω = 0.01`). -/
noncomputable def rendezvousCase4Config : FFSTestCaseConfig :=
  ⟨3, 4, 160, maxThrustCanonical, 1 / 100⟩

private noncomputable def cosineTransferRadialCoeffs (n_r : ℕ) (hn_r : 1 ≤ n_r)
    (r_i r_f : ℝ) : FFSCoeffs n_r :=
  FFSCoeffs.castLE hn_r { a0 := r_i + r_f, a := fun _ ↦ (r_i - r_f) / 2, b := 0 }

private lemma cosineTransferRadialCoeffs_eval {n_r : ℕ} (hn_r : 1 ≤ n_r)
    (r_i r_f ToF t : ℝ) :
    (cosineTransferRadialCoeffs n_r hn_r r_i r_f).eval ToF t =
      (r_i + r_f) / 2 + (r_i - r_f) / 2 * Real.cos (Real.pi * t / ToF) := by
  rw [cosineTransferRadialCoeffs, FFSCoeffs.castLE_eval, FFSCoeffs.eval_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.zero_add, Nat.cast_one, one_mul, Pi.zero_apply, zero_mul, add_zero]

private lemma cosineTransferRadialCoeffs_props {n_r : ℕ} (hn_r : 1 ≤ n_r)
    {r_i r_f ToF : ℝ} (hr_le : r_i ≤ r_f) (hToF : 0 < ToF) :
    let rad := cosineTransferRadialCoeffs n_r hn_r r_i r_f
    rad.eval ToF 0 = r_i ∧ deriv (rad.eval ToF) 0 = 0 ∧
      rad.eval ToF ToF = r_f ∧ deriv (rad.eval ToF) ToF = 0 ∧
      ∀ t : ℝ, r_i ≤ rad.eval ToF t ∧ rad.eval ToF t ≤ r_f := by
  intro rad
  have heval : rad.eval ToF =
      fun t ↦ (r_i + r_f) / 2 + (r_i - r_f) / 2 * Real.cos (Real.pi * t / ToF) :=
    funext (cosineTransferRadialCoeffs_eval hn_r r_i r_f ToF)
  have hderiv : ∀ t : ℝ, HasDerivAt (rad.eval ToF)
      ((r_i - r_f) / 2 * (-Real.sin (Real.pi * t / ToF) * (Real.pi / ToF))) t := fun t ↦ by
    rw [heval]
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / ToF) (Real.pi / ToF) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul Real.pi).div_const ToF
    simpa only [zero_add] using
      (hasDerivAt_const t ((r_i + r_f) / 2)).fun_add (hlin.cos.const_mul ((r_i - r_f) / 2))
  refine ⟨by rw [heval]; simp; ring, by rw [(hderiv 0).deriv]; simp, ?_, ?_, ?_⟩
  · rw [heval]; dsimp only; rw [mul_div_cancel_right₀ Real.pi hToF.ne', Real.cos_pi]; ring
  · rw [(hderiv ToF).deriv, mul_div_cancel_right₀ Real.pi hToF.ne', Real.sin_pi]; ring
  · intro t; rw [heval]; dsimp only
    constructor <;>
      nlinarith [Real.neg_one_le_cos (Real.pi * t / ToF), Real.cos_le_one (Real.pi * t / ToF)]

/-- Canonical LEO-to-GEO orbit-raising feasibility predicate (circular departure at `r = 1` and
`θ = 0`, circular arrival at `r = geoRadiusCanonical`, and `1 ≤ r(t) ≤ geoRadiusCanonical` on
`[0, T]`). -/
def IsCanonicalOrbitRaisingFeasible (T : ℝ) (r θ : ℝ → ℝ) : Prop :=
  0 < T ∧ r 0 = 1 ∧ deriv r 0 = 0 ∧ r T = geoRadiusCanonical ∧ deriv r T = 0 ∧
    θ 0 = 0 ∧ deriv θ 0 = targetOrbitalRate 1 1 ∧
    deriv θ T = targetOrbitalRate 1 geoRadiusCanonical ∧
    ∀ t ∈ Set.Icc 0 T, 1 ≤ r t ∧ r t ≤ geoRadiusCanonical

/-- Unfolding lemma for `IsCanonicalOrbitRaisingFeasible`. -/
theorem isCanonicalOrbitRaisingFeasible_def (T : ℝ) (r θ : ℝ → ℝ) :
    IsCanonicalOrbitRaisingFeasible T r θ ↔
      0 < T ∧ r 0 = 1 ∧ deriv r 0 = 0 ∧ r T = geoRadiusCanonical ∧ deriv r T = 0 ∧
        θ 0 = 0 ∧ deriv θ 0 = targetOrbitalRate 1 1 ∧
        deriv θ T = targetOrbitalRate 1 geoRadiusCanonical ∧
        ∀ t ∈ Set.Icc 0 T, 1 ≤ r t ∧ r t ≤ geoRadiusCanonical := by rfl

/-- General canonical LEO-to-GEO trajectory witness theorem for any `FFSTestCaseConfig` with
`2 ≤ cfg.n_r`, `2 ≤ cfg.n_θ`, and `0 ≤ cfg.ω ≤ 1`, flight time `0 < ToF`, and angle `θ_f`. -/
theorem exists_canonical_leo_to_geo_ffsTrajectory (cfg : FFSTestCaseConfig)
    (hn_r : 2 ≤ cfg.n_r) (hn_θ : 2 ≤ cfg.n_θ) (hω0 : 0 ≤ cfg.ω) (hω1 : cfg.ω ≤ 1)
    {ToF : ℝ} (hToF : 0 < ToF) (θ_f : ℝ) :
    ∃ traj : FFSTrajectory cfg.n_r cfg.n_θ,
      traj.T = ToF ∧ IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧
      traj.θ ToF = θ_f ∧ (∀ t : ℝ, 1 ≤ traj.r t ∧ traj.r t ≤ geoRadiusCanonical) ∧
      0 ≤ ffsSubOptimalObjective 1 cfg.ω initialToFGuessCanonical traj
        (uniformNodes cfg.discretizationPoints traj.T) := by
  let rad := cosineTransferRadialCoeffs cfg.n_r (by omega) 1 geoRadiusCanonical
  obtain ⟨hr0, hdr0, hrT, hdrT, hr_bounds⟩ :=
    cosineTransferRadialCoeffs_props (n_r := cfg.n_r) (by omega) one_lt_geoRadiusCanonical.le hToF
  obtain ⟨ang, ⟨_, _, hθ0, hdθ0, hθT, hdθT⟩, _⟩ :=
    exists_unique_ffsCoeffs_satisfying_boundary hn_θ hToF.ne' 0 (targetOrbitalRate 1 1)
      θ_f (targetOrbitalRate 1 geoRadiusCanonical) 0 0 0
  let traj : FFSTrajectory cfg.n_r cfg.n_θ := ⟨ToF, rad, ang⟩
  have hr_eq : traj.r = rad.eval ToF := funext traj.r_def
  have hθ_eq : traj.θ = ang.eval ToF := funext traj.θ_def
  refine ⟨traj, rfl, (isCanonicalOrbitRaisingFeasible_def traj.T traj.r traj.θ).mpr
      ⟨hToF, hr_eq ▸ hr0, hr_eq ▸ hdr0, hr_eq ▸ hrT, hr_eq ▸ hdrT,
        hθ_eq ▸ hθ0, hθ_eq ▸ hdθ0, hθ_eq ▸ hdθT, fun t _ ↦ hr_eq ▸ hr_bounds t⟩,
    hθ_eq ▸ hθT, fun t ↦ hr_eq ▸ hr_bounds t,
    ffsSubOptimalObjective_nonneg 1 traj _ hω0 hω1 hToF.le initialToFGuessCanonical_pos⟩

/-- Canonical-unit LEO-to-GEO witness for Orbit Raising Case 1 (`n_r = 2`, `n_θ = 3`, `DP = 160`).
-/
theorem orbitRaisingCase1_canonical_witness :
    ∃ traj : FFSTrajectory orbitRaisingCase1Config.n_r orbitRaisingCase1Config.n_θ,
      traj.T = initialToFGuessCanonical ∧ IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧
      traj.θ initialToFGuessCanonical = orbitRaisingRefAngle ∧
      (∀ t : ℝ, 1 ≤ traj.r t ∧ traj.r t ≤ geoRadiusCanonical) ∧
      0 ≤ ffsSubOptimalObjective 1 orbitRaisingCase1Config.ω initialToFGuessCanonical traj
        (uniformNodes orbitRaisingCase1Config.discretizationPoints traj.T) :=
  exists_canonical_leo_to_geo_ffsTrajectory orbitRaisingCase1Config (by decide) (by decide)
    (by norm_num [orbitRaisingCase1Config]) (by norm_num [orbitRaisingCase1Config])
    initialToFGuessCanonical_pos orbitRaisingRefAngle
/-- Canonical-unit LEO-to-GEO witness for Orbit Raising Case 2 (`n_r = 3`, `n_θ = 4`, `DP = 160`).
-/
theorem orbitRaisingCase2_canonical_witness :
    ∃ traj : FFSTrajectory orbitRaisingCase2Config.n_r orbitRaisingCase2Config.n_θ,
      traj.T = initialToFGuessCanonical ∧ IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧
      traj.θ initialToFGuessCanonical = orbitRaisingRefAngle ∧
      (∀ t : ℝ, 1 ≤ traj.r t ∧ traj.r t ≤ geoRadiusCanonical) ∧
      0 ≤ ffsSubOptimalObjective 1 orbitRaisingCase2Config.ω initialToFGuessCanonical traj
        (uniformNodes orbitRaisingCase2Config.discretizationPoints traj.T) :=
  exists_canonical_leo_to_geo_ffsTrajectory orbitRaisingCase2Config (by decide) (by decide)
    (by norm_num [orbitRaisingCase2Config]) (by norm_num [orbitRaisingCase2Config])
    initialToFGuessCanonical_pos orbitRaisingRefAngle
/-- Canonical-unit LEO-to-GEO witness for Orbit Raising Case 3 (`n_r = 5`, `n_θ = 7`, `DP = 40`). -/
theorem orbitRaisingCase3_canonical_witness :
    ∃ traj : FFSTrajectory orbitRaisingCase3Config.n_r orbitRaisingCase3Config.n_θ,
      traj.T = initialToFGuessCanonical ∧ IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧
      traj.θ initialToFGuessCanonical = orbitRaisingRefAngle ∧
      (∀ t : ℝ, 1 ≤ traj.r t ∧ traj.r t ≤ geoRadiusCanonical) ∧
      0 ≤ ffsSubOptimalObjective 1 orbitRaisingCase3Config.ω initialToFGuessCanonical traj
        (uniformNodes orbitRaisingCase3Config.discretizationPoints traj.T) :=
  exists_canonical_leo_to_geo_ffsTrajectory orbitRaisingCase3Config (by decide) (by decide)
    (by norm_num [orbitRaisingCase3Config]) (by norm_num [orbitRaisingCase3Config])
    initialToFGuessCanonical_pos orbitRaisingRefAngle
/-- Canonical-unit LEO-to-GEO moving-target rendezvous witness for Rendezvous Case 4 (`0 < ToF`). -/
theorem rendezvousCase4_canonical_witness {ToF : ℝ} (hToF : 0 < ToF) :
    ∃ traj : FFSTrajectory rendezvousCase4Config.n_r rendezvousCase4Config.n_θ,
      traj.T = ToF ∧ IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧
      (let r_target : ℝ → ℝ := fun _ ↦ geoRadiusCanonical
       let θ_target : ℝ → ℝ :=
         targetCircularAngle 1 geoRadiusCanonical rendezvousRefAngle initialToFGuessCanonical
       traj.r ToF = r_target ToF ∧ deriv traj.r ToF = deriv r_target ToF ∧
         traj.θ ToF = θ_target ToF ∧ deriv traj.θ ToF = deriv θ_target ToF) ∧
      (∀ t : ℝ, 1 ≤ traj.r t ∧ traj.r t ≤ geoRadiusCanonical) ∧
      0 ≤ ffsSubOptimalObjective 1 rendezvousCase4Config.ω initialToFGuessCanonical traj
        (uniformNodes rendezvousCase4Config.discretizationPoints traj.T) := by
  obtain ⟨traj, hT, hfeas, hθT, hbounds, hobj⟩ :=
    exists_canonical_leo_to_geo_ffsTrajectory rendezvousCase4Config (by decide) (by decide)
      (by norm_num [rendezvousCase4Config]) (by norm_num [rendezvousCase4Config]) hToF
      (rendezvousPolarAngle 1 geoRadiusCanonical rendezvousRefAngle ToF initialToFGuessCanonical)
  obtain ⟨_, _, _, hrT, hdrT, _, _, hdθT, _⟩ :=
    (isCanonicalOrbitRaisingFeasible_def traj.T traj.r traj.θ).mp hfeas
  rw [hT] at hrT hdrT hdθT
  exact ⟨traj, hT, hfeas, (rendezvousStateMatch_iff 1 geoRadiusCanonical rendezvousRefAngle ToF
    initialToFGuessCanonical traj.r traj.θ).mpr ⟨hrT, hdrT, hθT, hdθT⟩, hbounds, hobj⟩

/-- Concrete harmonic-order cost hierarchy across `(2, 3) ≤ (3, 4) ≤ (5, 7)`. -/
theorem orbitRaising_cases_sInf_hierarchy {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (m : ℕ) :
    let obj := fun (n_r n_θ : ℕ) (traj : FFSTrajectory n_r n_θ) ↦
      ffsSubOptimalObjective 1 ω initialToFGuessCanonical traj (uniformNodes m traj.T)
    let S := fun (n_r n_θ : ℕ) ↦ {traj : FFSTrajectory n_r n_θ |
      IsCanonicalOrbitRaisingFeasible traj.T traj.r traj.θ ∧ 0 ≤ traj.T}
    (S 2 3).Nonempty ∧ sInf (obj 5 7 '' S 5 7) ≤ sInf (obj 3 4 '' S 3 4) ∧
      sInf (obj 3 4 '' S 3 4) ≤ sInf (obj 2 3 '' S 2 3) := by
  intro obj S
  obtain ⟨traj₁, hT, hfeas, _, _, _⟩ := orbitRaisingCase1_canonical_witness
  have hmem₁ : IsCanonicalOrbitRaisingFeasible traj₁.T traj₁.r traj₁.θ ∧ 0 ≤ traj₁.T :=
    ⟨hfeas, hT ▸ initialToFGuessCanonical_pos.le⟩
  let traj₂ : FFSTrajectory 3 4 := traj₁.castLE (by decide) (by decide)
  have hne34 : (S 3 4).Nonempty := ⟨traj₂, by
    change IsCanonicalOrbitRaisingFeasible traj₂.T traj₂.r traj₂.θ ∧ 0 ≤ traj₂.T
    rw [traj₁.castLE_T (by decide) (by decide), funext (traj₁.castLE_r (by decide) (by decide)),
      funext (traj₁.castLE_θ (by decide) (by decide))]; exact hmem₁⟩
  exact ⟨⟨traj₁, hmem₁⟩,
    ffsSubOptimalObjective_sInf_le_of_le 1 (by decide) (by decide)
      hω0 hω1 initialToFGuessCanonical_pos IsCanonicalOrbitRaisingFeasible hne34,
    ffsSubOptimalObjective_sInf_le_of_le 1 (by decide) (by decide)
      hω0 hω1 initialToFGuessCanonical_pos IsCanonicalOrbitRaisingFeasible ⟨traj₁, hmem₁⟩⟩

end Papers.arxiv_2401_16963
