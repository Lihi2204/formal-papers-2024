module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Vasilyeva, "Implicit-Explicit schemes
   for decoupling multicontinuum problems in porous media", arXiv:2404.16576 (v1),
   https://arxiv.org/abs/2404.16576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16576.FineScaleFVM
public import Papers.arxiv_2404_16576.ImplicitSchemes
public import Papers.arxiv_2404_16576.MultiscaleNLMC
public import Papers.arxiv_2404_16576.ProblemFormulation

import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Fractured Porous Media Benchmark Models, Multiscale Error Metrics, and Coupled Scheme Bounds

Formalizes Section 5 ("Numerical results") under standard Lean axioms for Maria Vasilyeva,
*Implicit-Explicit schemes for decoupling multicontinuum problems in porous media*,
`arXiv:2404.16576v1`:

1. **Two-Continuum (`2C`) and Three-Continuum (`3C`) Fractured Media Models**: physical capacities
   and high-contrast permeabilities, Peaceman fracture well source `q_w (u_f - u_w)`, uniform step
   `τ = T_max / N_t`, mixed-dimensional DOF counts (`81,474`, `161,474`, `956`, `1,756`), and
   admissible mixed-dimensional FVM meshes `twoContinuumFractureMesh` and
   `threeContinuumFractureMesh`.
2. **Fine-Scale and Multiscale Percentage Relative Error Metrics**: `relL2ErrorPct` (`e_{h,1}`),
   `relEnergyErrorPct` (`e_{h,2}`), `nlmcFineReconstruct` (`u_{ms} = R^T u_H`),
   `relMultiscaleFineErrorPct` (`e_{ms,1}`), `relMultiscaleCoarseErrorPct` (`e_{H,1}`), guarded
   zero-error characterizations, triangle inequality, and exact multiscale reconstruction-average
   consistency under `IsNLMCBasisProjection`.
3. **Concrete NLMC Projection and End-to-End Coupled Scheme Instantiation**: explicit multiscale
   basis projection `R2C` satisfying `IsNLMCBasisProjection`, mass strict positivity, stiffness
   Loewner non-negativity, genuine inter-continuum coupling (`A ≠ A.blockDiagPart'`), and unique
   solvability and `T_max`-horizon stability for `Im1`, `Im2-CN`, and `Im2-BDF`.

## Main declarations

- `twoContinuumCap`, `twoContinuumPerm`, `threeContinuumCap`, `threeContinuumPerm`,
  `fractureWellSource`, `benchmarkTau`, `twoContinuumFractureMesh`, `threeContinuumFractureMesh`.
- `relL2ErrorPct`, `relL2ErrorPct_eq_zero_iff`, `relL2ErrorPct_triangle`, `relEnergyErrorPct`,
  `relEnergyErrorPct_eq_zero_iff`, `nlmcFineReconstruct`, `relMultiscaleFineErrorPct`,
  `relMultiscaleCoarseErrorPct`, `nlmc_reconstruct_avg_consistency`.
- `coarseOf2C`, `R2C`, `isNLMCBasisProjection_R2C`, `bdf2Energy`,
  `twoContinuumFineStiffness_coupled`, `threeContinuumFineStiffness_coupled`,
  `twoContinuumCoarseStiffness_coupled`, `twoContinuum_fine_coupled_solvable_and_stable`,
  `threeContinuum_fine_coupled_solvable_and_stable`,
  `twoContinuum_nlmc_coupled_solvable_and_stable`.

## Source correspondence & errata

Corresponds to Section 5 (lines 1027–2327) of `paper6.tex`
(`arXiv:2404.16576v1`). Source discrepancies: None.
-/

public section
noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2404_16576

/-! ### 1. Two-Continuum (`2C`) and Three-Continuum (`3C`) Fractured Media Models -/

section BenchmarkParametersAndGrids

/-- Continuum capacities `[c_m, c_f] = [1 / 10, 1]` for the `2C` benchmark. -/
def twoContinuumCap : Fin 2 → ℝ := ![1 / 10, 1]
/-- Definitional formula for `twoContinuumCap`. -/
theorem twoContinuumCap_def : twoContinuumCap = ![1 / 10, 1] := by rfl

/-- Continuum permeabilities `[k_m, k_f] = [1, 10 ^ 6]` for the `2C` benchmark. -/
def twoContinuumPerm : Fin 2 → ℝ := ![1, 10 ^ 6]
/-- Definitional formula for `twoContinuumPerm`. -/
theorem twoContinuumPerm_def : twoContinuumPerm = ![1, 10 ^ 6] := by rfl

/-- Both capacities in `twoContinuumCap` are strictly positive. -/
theorem twoContinuumCap_pos (a : Fin 2) : 0 < twoContinuumCap a := by
  fin_cases a <;> simp [twoContinuumCap_def]
/-- Both permeabilities in `twoContinuumPerm` are strictly positive. -/
theorem twoContinuumPerm_pos (a : Fin 2) : 0 < twoContinuumPerm a := by
  fin_cases a <;> simp [twoContinuumPerm_def]
/-- Strict permeability contrast `k_m < k_f` (`1 < 10 ^ 6`) in the `2C` benchmark. -/
theorem twoContinuumPerm_lt : twoContinuumPerm 0 < twoContinuumPerm 1 := by
  rw [twoContinuumPerm_def]; norm_num
/-- Fracture-to-matrix permeability contrast ratio `k_f / k_m = 10 ^ 6` in the `2C` benchmark. -/
theorem twoContinuumPerm_ratio : twoContinuumPerm 1 / twoContinuumPerm 0 = 10 ^ 6 := by
  simp [twoContinuumPerm_def]
/-- Continuum capacities `[c_1, c_2, c_f] = [1 / 20, 1 / 10, 1]` for the `3C` benchmark. -/
def threeContinuumCap : Fin 3 → ℝ := ![1 / 20, 1 / 10, 1]
/-- Definitional formula for `threeContinuumCap`. -/
theorem threeContinuumCap_def : threeContinuumCap = ![1 / 20, 1 / 10, 1] := by rfl
/-- Continuum permeabilities `[k_1, k_2, k_f] = [10⁻¹ ^ 3, 1, 10 ^ 6]` (`k_1 < k_2 < k_f`). -/
def threeContinuumPerm : Fin 3 → ℝ := ![10⁻¹ ^ 3, 1, 10 ^ 6]
/-- Definitional formula for `threeContinuumPerm`. -/
theorem threeContinuumPerm_def : threeContinuumPerm = ![10⁻¹ ^ 3, 1, 10 ^ 6] := by rfl
/-- All three capacities in `threeContinuumCap` are strictly positive. -/
theorem threeContinuumCap_pos (a : Fin 3) : 0 < threeContinuumCap a := by
  fin_cases a <;> simp [threeContinuumCap_def]
/-- All three permeabilities in `threeContinuumPerm` are strictly positive. -/
theorem threeContinuumPerm_pos (a : Fin 3) : 0 < threeContinuumPerm a := by
  fin_cases a <;> simp [threeContinuumPerm_def]
/-- Strict permeability monotonicity `k_1 < k_2 < k_f` across the three continua of `3C`. -/
theorem strictMono_threeContinuumPerm : StrictMono threeContinuumPerm := by
  intro a b hab; fin_cases a <;> fin_cases b
  all_goals first | exact absurd hab (by decide) | (rw [threeContinuumPerm_def]; norm_num)
/-- Hydraulic-fracture-to-matrix permeability contrast `k_f / k_1 = 10 ^ 9` in `3C`. -/
theorem threeContinuumPerm_contrast : threeContinuumPerm 2 / threeContinuumPerm 0 = 10 ^ 9 := by
  rw [threeContinuumPerm_def]; norm_num

/-- Peaceman-type fracture well source `f_f = q_w * (u_f - u_w)`. -/
def fractureWellSource (q_w u_w u_f : ℝ) : ℝ := q_w * (u_f - u_w)
/-- Definitional formula for `fractureWellSource`. -/
theorem fractureWellSource_def (q_w u_w u_f : ℝ) :
    fractureWellSource q_w u_w u_f = q_w * (u_f - u_w) := by rfl
@[simp, grind =]
theorem fractureWellSource_self (q_w u_w : ℝ) : fractureWellSource q_w u_w u_w = 0 := by
  simp [fractureWellSource_def]
/-- Linearized implicit/RHS decomposition `q_w * (u_f - u_w) = q_w * u_f - q_w * u_w` with
non-negative reaction quadratic term `0 ≤ q_w * v ^ 2` for `0 ≤ q_w`. -/
theorem fractureWellSource_linear_decomp {q_w : ℝ} (hq : 0 ≤ q_w) (u_w u_f v : ℝ) :
    fractureWellSource q_w u_w u_f = q_w * u_f - q_w * u_w ∧ 0 ≤ q_w * v ^ 2 := by
  exact ⟨by rw [fractureWellSource_def]; ring, mul_nonneg hq (sq_nonneg v)⟩

/-- Benchmark well productivity index `q_w = 10 ^ 5`. -/
def benchmarkWellIndex : ℝ := 10 ^ 5
/-- Benchmark prescribed bottom-hole well pressure `u_w = 6 / 5 = 1.2`. -/
def benchmarkWellPressure : ℝ := 6 / 5
/-- Benchmark uniform initial continuum pressure `u_{\alpha, 0} = 1`. -/
def benchmarkInitialPressure : ℝ := 1
/-- Benchmark simulation final time `T_max = 1 / 200 = 0.005`. -/
def benchmarkFinalTime : ℝ := 1 / 200
/-- Uniform time step size `τ = T_max / N_t` for horizon `T_max` and step count `N_t`. -/
def benchmarkTau (T_max : ℝ) (N_t : ℕ) : ℝ := T_max / N_t
/-- Definitional formula for `benchmarkTau`. -/
theorem benchmarkTau_def (T_max : ℝ) (N_t : ℕ) : benchmarkTau T_max N_t = T_max / N_t := by rfl
/-- `benchmarkTau T_max N_t` is strictly positive whenever `0 < T_max` and `0 < N_t`. -/
theorem benchmarkTau_pos {T_max : ℝ} {N_t : ℕ} (hT : 0 < T_max) (hN : 0 < N_t) :
    0 < benchmarkTau T_max N_t := by rw [benchmarkTau_def]; exact div_pos hT (Nat.cast_pos.mpr hN)
/-- After `N_t ≠ 0` uniform steps of size `benchmarkTau T_max N_t`, `uniformTimeNode` is `T_max`. -/
theorem uniformTimeNode_benchmarkTau (T_max : ℝ) {N_t : ℕ} (hN : N_t ≠ 0) :
    uniformTimeNode (benchmarkTau T_max N_t) N_t = T_max := by
  rw [uniformTimeNode_def, benchmarkTau_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- Full-resolution `2C` fine-grid index family (`80,000` matrix cells, `1,474` fracture cells). -/
abbrev twoContinuumFineIndex (a : Fin 2) : Type :=
  Fin (match a.val with | 0 => 400 * 200 | _ => 1474)
/-- Full-resolution `3C` fine-grid index family (`80,000`, `80,000`, and `1,474` cells). -/
abbrev threeContinuumFineIndex (a : Fin 3) : Type :=
  Fin (match a.val with | 0 => 400 * 200 | 1 => 400 * 200 | _ => 1474)
/-- Full-resolution `2C` coarse-grid index family (`800` matrix cells, `156` fracture cells). -/
abbrev twoContinuumCoarseIndex (a : Fin 2) : Type :=
  Fin (match a.val with | 0 => 40 * 20 | _ => 156)
/-- Full-resolution `3C` coarse-grid index family (`800` cells in `Ω`, `156` in `γ`). -/
abbrev threeContinuumCoarseIndex (a : Fin 3) : Type :=
  Fin (match a.val with | 0 => 40 * 20 | 1 => 40 * 20 | _ => 156)
/-- Exact total fine-grid DOF count `80,000 + 1,474 = 81,474` for the `2C` benchmark. -/
theorem card_twoContinuumFineIndex : Fintype.card (Σ a, twoContinuumFineIndex a) = 81474 := by
  rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- Exact total fine-grid DOF count `80,000 + 80,000 + 1,474 = 161,474` for the `3C` benchmark. -/
theorem card_threeContinuumFineIndex : Fintype.card (Σ a, threeContinuumFineIndex a) = 161474 := by
  rw [Fintype.card_sigma, Fin.sum_univ_three, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  norm_num
/-- Exact total coarse-grid DOF count `800 + 156 = 956` for the `2C` NLMC benchmark. -/
theorem card_twoContinuumCoarseIndex : Fintype.card (Σ a, twoContinuumCoarseIndex a) = 956 := by
  rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- Exact total coarse-grid DOF count `800 + 800 + 156 = 1,756` for the `3C` NLMC benchmark. -/
theorem card_threeContinuumCoarseIndex :
    Fintype.card (Σ a, threeContinuumCoarseIndex a) = 1756 := by
  rw [Fintype.card_sigma, Fin.sum_univ_three, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Mixed-dimensional cell family for `twoContinuumFractureMesh` (`Fin 4` matrix, `Fin 2` fracture).
-/
abbrev twoContinuumCell (a : Fin 2) : Type := Fin (match a.val with | 0 => 4 | _ => 2)
/-- Matrix and fracture cell counts in `twoContinuumCell` are distinct (`4 ≠ 2`). -/
theorem card_twoContinuumCell_ne :
    Fintype.card (twoContinuumCell 0) ≠ Fintype.card (twoContinuumCell 1) := by
  rw [Fintype.card_fin, Fintype.card_fin]; norm_num
/-- Concrete mixed-dimensional admissible FVM mesh for the `2C` fractured porous media benchmark. -/
def twoContinuumFractureMesh : FVMMulticontinuumMesh (Fin 2) twoContinuumCell where
  cellVol _ _ := 1
  cap a _ := twoContinuumCap a
  trans a i j := if Nat.dist i.val j.val = 1 then twoContinuumPerm a else 0
  coupling a b i j :=
    if a = b then 0
    else if (if a = 0 then i.val / 2 else i.val) = (if b = 0 then j.val / 2 else j.val) then 1
    else 0
  src a j :=
    if a = 1 ∧ j.val = 1 then
      fractureWellSource benchmarkWellIndex benchmarkWellPressure benchmarkInitialPressure
    else 0
/-- Physical admissibility of `twoContinuumFractureMesh`. -/
instance instIsAdmissibleFVMMeshTwoContinuumFracture :
    IsAdmissibleFVMMesh twoContinuumFractureMesh where
  cellVol_pos _ _ := one_pos
  cap_pos a _ := twoContinuumCap_pos a
  trans_symm _ _ _ := by dsimp [twoContinuumFractureMesh]; rw [Nat.dist_comm]
  trans_nonneg a _ _ := by
    dsimp [twoContinuumFractureMesh]; split_ifs
    · exact (twoContinuumPerm_pos a).le
    · exact le_rfl
  coupling_symm a b _ _ := by
    dsimp [twoContinuumFractureMesh]; by_cases hab : a = b <;> simp [hab, Ne.symm, eq_comm]
  coupling_nonneg _ _ _ _ := by dsimp [twoContinuumFractureMesh]; split_ifs <;> norm_num

/-- Mixed-dimensional cell family for `threeContinuumFractureMesh` (`Fin 4`, `Fin 4`, `Fin 2`). -/
abbrev threeContinuumCell (a : Fin 3) : Type := Fin (match a.val with | 0 => 4 | 1 => 4 | _ => 2)
/-- Matrix and hydraulic-fracture cell counts in `threeContinuumCell` are distinct (`4 ≠ 2`). -/
theorem card_threeContinuumCell_ne :
    Fintype.card (threeContinuumCell 0) ≠ Fintype.card (threeContinuumCell 2) := by
  rw [Fintype.card_fin, Fintype.card_fin]; norm_num
/-- Concrete mixed-dimensional admissible FVM mesh for the `3C` fractured porous media benchmark. -/
def threeContinuumFractureMesh : FVMMulticontinuumMesh (Fin 3) threeContinuumCell where
  cellVol _ _ := 1
  cap a _ := threeContinuumCap a
  trans a i j := if Nat.dist i.val j.val = 1 then threeContinuumPerm a else 0
  coupling a b i j :=
    if a = b then 0
    else if a.val < 2 ∧ b.val < 2 then (if i.val = j.val then 1 else 0)
    else if (if a = 2 then i.val else i.val / 2) = (if b = 2 then j.val else j.val / 2) then 1
    else 0
  src a j :=
    if a = 2 ∧ j.val = 1 then
      fractureWellSource benchmarkWellIndex benchmarkWellPressure benchmarkInitialPressure
    else 0
/-- Physical admissibility of `threeContinuumFractureMesh`. -/
instance instIsAdmissibleFVMMeshThreeContinuumFracture :
    IsAdmissibleFVMMesh threeContinuumFractureMesh where
  cellVol_pos _ _ := one_pos
  cap_pos a _ := threeContinuumCap_pos a
  trans_symm _ _ _ := by dsimp [threeContinuumFractureMesh]; rw [Nat.dist_comm]
  trans_nonneg a _ _ := by
    dsimp [threeContinuumFractureMesh]; split_ifs
    · exact (threeContinuumPerm_pos a).le
    · exact le_rfl
  coupling_symm a b _ _ := by
    dsimp [threeContinuumFractureMesh]
    by_cases hab : a = b <;> simp [hab, Ne.symm, and_comm, eq_comm]
  coupling_nonneg _ _ _ _ := by dsimp [threeContinuumFractureMesh]; split_ifs <;> norm_num
end BenchmarkParametersAndGrids

/-! ### 2. Fine-Scale and Multiscale Percentage Relative Error Metrics -/

section RelativeErrorMetrics
section NormErrors
variable {V : Type*} [NormedAddCommGroup V]

/-- Percentage relative norm/`L²` error `e_{h,1}(t) = (‖u_ref - u_approx‖ / ‖u_ref‖) * 100`. -/
def relL2ErrorPct (u_ref u_approx : V) : ℝ := (‖u_ref - u_approx‖ / ‖u_ref‖) * 100
/-- Definitional formula for `relL2ErrorPct`. -/
theorem relL2ErrorPct_def (u_ref u_approx : V) :
    relL2ErrorPct u_ref u_approx = (‖u_ref - u_approx‖ / ‖u_ref‖) * 100 := by rfl
/-- `relL2ErrorPct` is always non-negative. -/
theorem relL2ErrorPct_nonneg (u_ref u_approx : V) : 0 ≤ relL2ErrorPct u_ref u_approx := by
  exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
/-- Numerator symmetry `‖u_ref - u_approx‖ = ‖u_approx - u_ref‖` in `relL2ErrorPct`. -/
theorem relL2ErrorPct_sub_comm (u_ref u_approx : V) :
    relL2ErrorPct u_ref u_approx = (‖u_approx - u_ref‖ / ‖u_ref‖) * 100 := by
  rw [relL2ErrorPct_def, norm_sub_rev]

@[simp, grind =]
theorem relL2ErrorPct_self (u_ref : V) : relL2ErrorPct u_ref u_ref = 0 := by
  simp [relL2ErrorPct_def]
/-- For `u_ref ≠ 0`, `relL2ErrorPct u_ref u_approx = 0` holds iff `u_approx = u_ref`. -/
theorem relL2ErrorPct_eq_zero_iff {u_ref u_approx : V} (href : u_ref ≠ 0) :
    relL2ErrorPct u_ref u_approx = 0 ↔ u_approx = u_ref := by
  rw [relL2ErrorPct_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr href), norm_eq_zero, sub_eq_zero, eq_comm]
/-- Triangle inequality for `relL2ErrorPct` over any non-zero reference `u_ref ≠ 0`. -/
theorem relL2ErrorPct_triangle {u_ref : V} (href : u_ref ≠ 0) (u_mid u_approx : V) :
    relL2ErrorPct u_ref u_approx ≤
      relL2ErrorPct u_ref u_mid + (‖u_mid - u_approx‖ / ‖u_ref‖) * 100 := by
  rw [relL2ErrorPct_def, relL2ErrorPct_def, ← add_mul, ← add_div]
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr href)).mpr
    (norm_sub_le_norm_sub_add_norm_sub u_ref u_mid u_approx)

section EnergyErrors
variable [InnerProductSpace ℝ V]

/-- Percentage relative `A`-energy error
`e_{h,2}(t) = (opSeminorm A (u_ref - u_approx) / opSeminorm A u_ref) * 100`. -/
def relEnergyErrorPct (A : V →L[ℝ] V) (u_ref u_approx : V) : ℝ :=
  (opSeminorm A (u_ref - u_approx) / opSeminorm A u_ref) * 100
/-- Definitional formula for `relEnergyErrorPct`. -/
theorem relEnergyErrorPct_def (A : V →L[ℝ] V) (u_ref u_approx : V) :
    relEnergyErrorPct A u_ref u_approx =
      (opSeminorm A (u_ref - u_approx) / opSeminorm A u_ref) * 100 := by rfl
@[simp, grind =]
theorem relEnergyErrorPct_one (u_ref u_approx : V) :
    relEnergyErrorPct (1 : V →L[ℝ] V) u_ref u_approx = relL2ErrorPct u_ref u_approx := by
  rw [relEnergyErrorPct_def, relL2ErrorPct_def, opSeminorm_one, opSeminorm_one]
/-- `relEnergyErrorPct` is always non-negative. -/
theorem relEnergyErrorPct_nonneg (A : V →L[ℝ] V) (u_ref u_approx : V) :
    0 ≤ relEnergyErrorPct A u_ref u_approx := by
  exact mul_nonneg (div_nonneg (opSeminorm_nonneg A _) (opSeminorm_nonneg A _)) (by norm_num)
@[simp, grind =]
theorem relEnergyErrorPct_self (A : V →L[ℝ] V) (u_ref : V) :
    relEnergyErrorPct A u_ref u_ref = 0 := by simp [relEnergyErrorPct_def]

section CompleteEnergyErrors
variable [CompleteSpace V]

/-- For strictly positive `A` on a complete real Hilbert space, `opSeminorm A v = 0 ↔ v = 0`. -/
theorem opSeminorm_eq_zero_iff_of_isStrictlyPositive {A : V →L[ℝ] V} (hA : IsStrictlyPositive A)
    (v : V) : opSeminorm A v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ hv ▸ opSeminorm_zero_right A⟩
  obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hA
  have hinner0 : ⟪v, A v⟫_ℝ = 0 :=
    (Real.sqrt_eq_zero (inner_self_nonneg_of_nonneg hA.nonneg v)).mp (opSeminorm_def A v ▸ h0)
  have hle : c * ‖v‖ ^ 2 ≤ 0 := by simpa only [RCLike.re_to_real, hinner0] using hcoer v
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg ‖v‖)))

/-- Under `IsStrictlyPositive A` and `u_ref ≠ 0`, `relEnergyErrorPct A u_ref u_approx = 0` holds iff
`u_approx = u_ref`. -/
theorem relEnergyErrorPct_eq_zero_iff {A : V →L[ℝ] V} (hA : IsStrictlyPositive A)
    {u_ref u_approx : V} (href : u_ref ≠ 0) :
    relEnergyErrorPct A u_ref u_approx = 0 ↔ u_approx = u_ref := by
  have hden := mt (opSeminorm_eq_zero_iff_of_isStrictlyPositive hA u_ref).mp href
  rw [relEnergyErrorPct_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hden, opSeminorm_eq_zero_iff_of_isStrictlyPositive hA,
    sub_eq_zero, eq_comm]

end CompleteEnergyErrors
end EnergyErrors
end NormErrors

section MultiscaleErrors
variable {α : Type*} {ι : α → Type*} {κ : α → Type*}

/-- Fine-scale NLMC reconstruction `u_{ms} = Rᵀ *ᵥ u_H`. -/
def nlmcFineReconstruct [Finite α] [∀ a, Finite (κ a)] (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ)
    (u_H : (Σ a, κ a) → ℝ) : (Σ a, ι a) → ℝ := by
  have := Fintype.ofFinite α; have := fun a ↦ Fintype.ofFinite (κ a); exact Rᵀ *ᵥ u_H
/-- Formula for `nlmcFineReconstruct` over `Fintype` index families. -/
theorem nlmcFineReconstruct_def [Fintype α] [∀ a, Fintype (κ a)]
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (u_H : (Σ a, κ a) → ℝ) :
    nlmcFineReconstruct R u_H = Rᵀ *ᵥ u_H := by dsimp only [nlmcFineReconstruct]; convert rfl

/-- Multiscale fine-grid `L²` percentage relative error `e_{ms,1}(t)` on `EuclideanSpace`. -/
def relMultiscaleFineErrorPct [Finite α] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) : ℝ := by
  have := Fintype.ofFinite α; have := fun a ↦ Fintype.ofFinite (ι a)
  exact relL2ErrorPct (WithLp.toLp 2 u_h : EuclideanSpace ℝ (Σ a, ι a))
    (WithLp.toLp 2 (nlmcFineReconstruct R u_H))
/-- Formula for `relMultiscaleFineErrorPct` over `Fintype` index families. -/
theorem relMultiscaleFineErrorPct_def [Fintype α] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) :
    relMultiscaleFineErrorPct R u_h u_H =
      relL2ErrorPct (WithLp.toLp 2 u_h : EuclideanSpace ℝ (Σ a, ι a))
        (WithLp.toLp 2 (Rᵀ *ᵥ u_H)) := by
  dsimp only [relMultiscaleFineErrorPct]; rw [nlmcFineReconstruct_def]; convert rfl

/-- Multiscale coarse-grid `L²` percentage relative error `e_{H,1}(t)` comparing
`coarseCellAvg mesh coarseOf u_h` against `u_H` on `EuclideanSpace ℝ (Σ a, κ a)`. -/
def relMultiscaleCoarseErrorPct [Finite α] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) : ℝ := by
  have := Fintype.ofFinite α; have := fun a ↦ Fintype.ofFinite (κ a)
  exact relL2ErrorPct
    (WithLp.toLp 2 (coarseCellAvg mesh coarseOf u_h) : EuclideanSpace ℝ (Σ a, κ a))
    (WithLp.toLp 2 u_H)
/-- Formula for `relMultiscaleCoarseErrorPct` over `Fintype` coarse index families. -/
theorem relMultiscaleCoarseErrorPct_def [Fintype α] [∀ a, Finite (ι a)] [∀ a, Fintype (κ a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) :
    relMultiscaleCoarseErrorPct mesh coarseOf u_h u_H =
      relL2ErrorPct
        (WithLp.toLp 2 (coarseCellAvg mesh coarseOf u_h) : EuclideanSpace ℝ (Σ a, κ a))
        (WithLp.toLp 2 u_H) := by dsimp only [relMultiscaleCoarseErrorPct]; convert rfl

section FiniteMultiscaleProps
variable [Finite α] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]

/-- Under `IsNLMCBasisProjection`, `nlmcFineReconstruct R` preserves non-zero vectors. -/
theorem nlmcFineReconstruct_ne_zero (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) {u_H : (Σ a, κ a) → ℝ} (hu : u_H ≠ 0) :
    nlmcFineReconstruct R u_H ≠ 0 := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (ι a)
  have := fun a ↦ Fintype.ofFinite (κ a)
  have hfull := hasFullRowRank_of_isNLMCBasisProjection mesh coarseOf hR
  rw [nlmcFineReconstruct_def]; exact mt hfull.transpose_mulVec_eq_zero_iff.mp hu

/-- `relMultiscaleFineErrorPct` is always non-negative. -/
theorem relMultiscaleFineErrorPct_nonneg (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ)
    (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) :
    0 ≤ relMultiscaleFineErrorPct R u_h u_H := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (ι a)
  have := fun a ↦ Fintype.ofFinite (κ a)
  rw [relMultiscaleFineErrorPct_def]; exact relL2ErrorPct_nonneg _ _

/-- For `u_h ≠ 0`, `relMultiscaleFineErrorPct R u_h u_H = 0 ↔ nlmcFineReconstruct R u_H = u_h`. -/
theorem relMultiscaleFineErrorPct_eq_zero_iff (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ)
    {u_h : (Σ a, ι a) → ℝ} (hu_h : u_h ≠ 0) (u_H : (Σ a, κ a) → ℝ) :
    relMultiscaleFineErrorPct R u_h u_H = 0 ↔ nlmcFineReconstruct R u_H = u_h := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (ι a)
  have := fun a ↦ Fintype.ofFinite (κ a)
  have href : (WithLp.toLp 2 u_h : EuclideanSpace ℝ (Σ a, ι a)) ≠ 0 :=
    fun h ↦ hu_h (WithLp.toLp_injective 2 h)
  rw [relMultiscaleFineErrorPct_def, nlmcFineReconstruct_def, relL2ErrorPct_eq_zero_iff href,
    (WithLp.toLp_injective 2).eq_iff]

/-- `relMultiscaleCoarseErrorPct` is always non-negative. -/
theorem relMultiscaleCoarseErrorPct_nonneg (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) (u_h : (Σ a, ι a) → ℝ) (u_H : (Σ a, κ a) → ℝ) :
    0 ≤ relMultiscaleCoarseErrorPct mesh coarseOf u_h u_H := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (κ a)
  rw [relMultiscaleCoarseErrorPct_def]; exact relL2ErrorPct_nonneg _ _

/-- For `coarseCellAvg mesh coarseOf u_h ≠ 0`, `relMultiscaleCoarseErrorPct` vanishes iff
`u_H = coarseCellAvg mesh coarseOf u_h`. -/
theorem relMultiscaleCoarseErrorPct_eq_zero_iff (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) {u_h : (Σ a, ι a) → ℝ}
    (hbar : coarseCellAvg mesh coarseOf u_h ≠ 0) (u_H : (Σ a, κ a) → ℝ) :
    relMultiscaleCoarseErrorPct mesh coarseOf u_h u_H = 0 ↔
      u_H = coarseCellAvg mesh coarseOf u_h := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (κ a)
  have href : (WithLp.toLp 2 (coarseCellAvg mesh coarseOf u_h) :
      EuclideanSpace ℝ (Σ a, κ a)) ≠ 0 := fun h ↦ hbar (WithLp.toLp_injective 2 h)
  rw [relMultiscaleCoarseErrorPct_def, relL2ErrorPct_eq_zero_iff href,
    (WithLp.toLp_injective 2).eq_iff]

/-- **Multiscale Reconstruction-Average Consistency**: under `IsNLMCBasisProjection`, whenever
`u_h = nlmcFineReconstruct R u_H`, both `relMultiscaleFineErrorPct R u_h u_H = 0` and
`relMultiscaleCoarseErrorPct mesh coarseOf u_h u_H = 0`, with `coarseCellAvg ... u_h = u_H`. -/
theorem nlmc_reconstruct_avg_consistency (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) {u_h : (Σ a, ι a) → ℝ} {u_H : (Σ a, κ a) → ℝ}
    (hrec : u_h = nlmcFineReconstruct R u_H) :
    relMultiscaleFineErrorPct R u_h u_H = 0 ∧
      coarseCellAvg mesh coarseOf u_h = u_H ∧
      relMultiscaleCoarseErrorPct mesh coarseOf u_h u_H = 0 := by
  cases nonempty_fintype α; have := fun a ↦ Fintype.ofFinite (ι a)
  have := fun a ↦ Fintype.ofFinite (κ a); subst hrec
  have havg : coarseCellAvg mesh coarseOf (nlmcFineReconstruct R u_H) = u_H := by
    rw [nlmcFineReconstruct_def]; exact coarseCellAvg_reconstruct mesh coarseOf hR u_H
  refine ⟨?_, havg, ?_⟩
  · rw [relMultiscaleFineErrorPct_def, ← nlmcFineReconstruct_def, relL2ErrorPct_self]
  · rw [relMultiscaleCoarseErrorPct_def, havg, relL2ErrorPct_self]

end FiniteMultiscaleProps
end MultiscaleErrors
end RelativeErrorMetrics

/-! ### 3. Concrete NLMC Projection and End-to-End Coupled Scheme Instantiation -/

section NLMCProjectionAndStability

/-- Three-level quadratic energy functional for `Im2-BDF` (`BDF2`, `(μ, σ) = (3 / 2, 0)`):
`(1 / 4) ‖u_next + u_curr‖_A^2 + ‖u_next - u_curr‖_{(1 / τ) M + (1 / 4) A}^2`. -/
def bdf2Energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (M A : V →L[ℝ] V) (τ : ℝ) (u_curr u_next : V) : ℝ :=
  (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
    opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A) (u_next - u_curr) ^ 2
/-- Definitional formula for `bdf2Energy`. -/
theorem bdf2Energy_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (M A : V →L[ℝ] V) (τ : ℝ) (u_curr u_next : V) :
    bdf2Energy M A τ u_curr u_next =
      (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A) (u_next - u_curr) ^ 2 := by rfl
/-- `bdf2Energy` is always non-negative. -/
theorem bdf2Energy_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (M A : V →L[ℝ] V) (τ : ℝ) (u_curr u_next : V) :
    0 ≤ bdf2Energy M A τ u_curr u_next := by rw [bdf2Energy_def]; positivity

/-- Coarse-cell index family for `twoContinuumFractureMesh` (`Fin 2` matrix, `Fin 1` fracture). -/
abbrev twoContinuumCoarseCell (a : Fin 2) : Type := Fin (match a.val with | 0 => 2 | _ => 1)
private lemma sum_twoContinuumCell_zero (f : twoContinuumCell 0 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by exact Fin.sum_univ_four f
private lemma sum_twoContinuumCell_one (f : twoContinuumCell 1 → ℝ) :
    ∑ i, f i = f 0 + f 1 := by exact Fin.sum_univ_two f
private lemma twoContinuumCoarseCell_zero_cases (k : twoContinuumCoarseCell 0) :
    k = 0 ∨ k = 1 := by let k' : Fin 2 := k; change k' = 0 ∨ k' = 1; omega
private lemma twoContinuumCoarseCell_one_eq_zero (k : twoContinuumCoarseCell 1) : k = 0 := by
  let k' : Fin 1 := k; exact Subsingleton.elim k' 0

/-- Explicit coarse aggregation `coarseOf2C` (`Fin 4 → Fin 2` on matrix, `Fin 2 → Fin 1` on
fracture). -/
def coarseOf2C (a : Fin 2) (i : twoContinuumCell a) : twoContinuumCoarseCell a :=
  ⟨if a = 0 then i.val / 2 else 0, by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hi : i.val < 4 := i.isLt; change i.val / 2 < 2; omega
    · exact Nat.zero_lt_one⟩
/-- `coarseOf2C a` is surjective on every continuum `a : Fin 2`. -/
theorem surjective_coarseOf2C (a : Fin 2) : Function.Surjective (coarseOf2C a) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · intro k; rcases twoContinuumCoarseCell_zero_cases k with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · intro k; obtain rfl := twoContinuumCoarseCell_one_eq_zero k; exact ⟨0, rfl⟩

private def r2cFun : (Σ a, twoContinuumCoarseCell a) → (Σ a, twoContinuumCell a) → ℝ :=
  fun ⟨a, k⟩ ⟨b, i⟩ ↦
    if a = 0 ∧ b = 0 then
      if k.val = 0 then
        (![5 / 4, 3 / 4, -1 / 4, 1 / 4] : Fin 4 → ℝ) ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
      else
        (![1 / 4, -1 / 4, 3 / 4, 5 / 4] : Fin 4 → ℝ) ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
    else if a = 1 ∧ b = 1 then
      (![9 / 8, 7 / 8] : Fin 2 → ℝ) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
    else 0
/-- Explicit multiscale basis projection matrix `R2C` on `twoContinuumFractureMesh` with subgrid
variation and oversampling support satisfying the NLMC coarse-cell mean constraints. -/
def R2C : Matrix (Σ a, twoContinuumCoarseCell a) (Σ a, twoContinuumCell a) ℝ := Matrix.of r2cFun

private lemma coarseCellAvg_twoContinuum_eval (u : (Σ a, twoContinuumCell a) → ℝ) :
    coarseCellAvg twoContinuumFractureMesh coarseOf2C u ⟨0, 0⟩ = (u ⟨0, 0⟩ + u ⟨0, 1⟩) / 2 ∧
      coarseCellAvg twoContinuumFractureMesh coarseOf2C u ⟨0, 1⟩ = (u ⟨0, 2⟩ + u ⟨0, 3⟩) / 2 ∧
      coarseCellAvg twoContinuumFractureMesh coarseOf2C u ⟨1, 0⟩ = (u ⟨1, 0⟩ + u ⟨1, 1⟩) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [coarseCellAvg_def, coarseCellVol_def, Finset.sum_filter, Finset.sum_filter]
  · rw [sum_twoContinuumCell_zero, sum_twoContinuumCell_zero]
    simp only [Fin.ext_iff]; dsimp [twoContinuumFractureMesh, coarseOf2C]; norm_num
  · rw [sum_twoContinuumCell_zero, sum_twoContinuumCell_zero]
    simp only [Fin.ext_iff]; dsimp [twoContinuumFractureMesh, coarseOf2C]; norm_num
  · rw [sum_twoContinuumCell_one, sum_twoContinuumCell_one]
    simp only [Fin.ext_iff]; dsimp [twoContinuumFractureMesh, coarseOf2C]; norm_num
private lemma forall_twoContinuumCoarse {P : (Σ a, twoContinuumCoarseCell a) → Prop}
    (h00 : P ⟨0, 0⟩) (h01 : P ⟨0, 1⟩) (h10 : P ⟨1, 0⟩) (x : Σ a, twoContinuumCoarseCell a) :
    P x := by
  rcases x with ⟨a, k⟩; rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rcases twoContinuumCoarseCell_zero_cases k with rfl | rfl
    · exact h00
    · exact h01
  · obtain rfl := twoContinuumCoarseCell_one_eq_zero k; exact h10

/-- `R2C` satisfies `IsNLMCBasisProjection` on `twoContinuumFractureMesh` and `coarseOf2C`. -/
theorem isNLMCBasisProjection_R2C :
    IsNLMCBasisProjection twoContinuumFractureMesh coarseOf2C R2C := by
  rw [isNLMCBasisProjection_iff]
  change ∀ x y : Σ a, twoContinuumCoarseCell a,
    (x = y → coarseCellAvg twoContinuumFractureMesh coarseOf2C (r2cFun x) y = 1) ∧
    (x ≠ y → coarseCellAvg twoContinuumFractureMesh coarseOf2C (r2cFun x) y = 0)
  refine forall_twoContinuumCoarse ?_ ?_ ?_ <;> refine forall_twoContinuumCoarse ?_ ?_ ?_
  all_goals
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals
      first
      | exact absurd rfl h
      | exact absurd h (by decide)
      | (rcases coarseCellAvg_twoContinuum_eval (r2cFun _) with ⟨h00, h01, h10⟩;
          (first | rw [h00] | rw [h01] | rw [h10]); dsimp [r2cFun]; norm_num)
/-- Full row rank of `R2C`. -/
theorem hasFullRowRank_R2C : R2C.HasFullRowRank := by
  exact hasFullRowRank_of_isNLMCBasisProjection twoContinuumFractureMesh coarseOf2C
    isNLMCBasisProjection_R2C

private lemma clm_ne_zero_and_ne_blockDiag {α : Type*} [Fintype α] [DecidableEq α]
    {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {B : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {a b : α} (hab : a ≠ b) (i : ι a) (j : ι b)
    (hne : B ⟨a, i⟩ ⟨b, j⟩ ≠ 0) :
    matrixToCLM B ≠ 0 ∧ matrixToCLM B ≠ matrixToCLM B.blockDiagPart' := by
  refine ⟨fun h0 ↦ hne ?_, fun heq ↦ hne ?_⟩
  · have hm := matrixToCLM_injective (h0.trans matrixToCLM_zero.symm)
    simpa only [Matrix.zero_apply] using congrFun (congrFun hm ⟨a, i⟩) ⟨b, j⟩
  · have hm := matrixToCLM_injective heq
    simpa only [Matrix.blockDiagPart'_apply_ne B hab] using congrFun (congrFun hm ⟨a, i⟩) ⟨b, j⟩

/-- Continuous linear mass operator on the `2C` fine-scale FVM benchmark mesh. -/
abbrev twoContinuumFineMassOp := matrixToCLM (fvmMass twoContinuumFractureMesh)
/-- Continuous linear stiffness operator on the `2C` fine-scale FVM benchmark mesh. -/
abbrev twoContinuumFineStiffOp := matrixToCLM (fvmStiffness twoContinuumFractureMesh)
/-- Continuous linear mass operator on the `3C` fine-scale FVM benchmark mesh. -/
abbrev threeContinuumFineMassOp := matrixToCLM (fvmMass threeContinuumFractureMesh)
/-- Continuous linear stiffness operator on the `3C` fine-scale FVM benchmark mesh. -/
abbrev threeContinuumFineStiffOp := matrixToCLM (fvmStiffness threeContinuumFractureMesh)
/-- Coarse-scale NLMC mass matrix on `twoContinuumFractureMesh` under `coarseOf2C`. -/
def twoContinuumCoarseMass :
    Matrix (Σ a, twoContinuumCoarseCell a) (Σ a, twoContinuumCoarseCell a) ℝ :=
  nlmcCoarseMass (fun a _ ↦ twoContinuumCap a)
    (fun a ↦ coarseCellVol twoContinuumFractureMesh coarseOf2C a)
/-- Continuous linear mass operator on the `2C` coarse NLMC benchmark grid. -/
abbrev twoContinuumCoarseMassOp := matrixToCLM twoContinuumCoarseMass
/-- Continuous linear stiffness operator on the `2C` coarse NLMC benchmark grid. -/
abbrev twoContinuumCoarseStiffOp := matrixToCLM (nlmcCoarseStiffness twoContinuumFractureMesh R2C)

/-- Fine-scale `2C` benchmark operator properties: strict positivity of mass, Loewner non-negativity
of stiffness, non-vanishing inter-continuum coupling (`A ≠ A.blockDiagPart'`), and D-scheme
positivity. -/
theorem twoContinuumFineStiffness_coupled :
    IsStrictlyPositive twoContinuumFineMassOp ∧ 0 ≤ twoContinuumFineStiffOp ∧
      twoContinuumFineStiffOp ≠ 0 ∧
      twoContinuumFineStiffOp ≠
        matrixToCLM (fvmStiffness twoContinuumFractureMesh).blockDiagPart' ∧
      0 ≤ matrixToCLM ((fvmStiffness twoContinuumFractureMesh).blockDiagPart' -
        (fvmStiffness twoContinuumFractureMesh -
          (fvmStiffness twoContinuumFractureMesh).blockDiagPart')) := by
  have hentry : fvmStiffness twoContinuumFractureMesh ⟨0, 0⟩ ⟨1, 0⟩ ≠ 0 := by
    rw [fvmStiffness_def, Matrix.add_apply, fvmDiff_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      fvmCoupling_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    dsimp [twoContinuumFractureMesh]; norm_num
  obtain ⟨hne0, hcpl⟩ := clm_ne_zero_and_ne_blockDiag (by decide : (0 : Fin 2) ≠ 1) 0 0 hentry
  exact ⟨(isStrictlyPositive_matrixToCLM_iff _).mpr (fvmMass_posDef _),
    (nonneg_matrixToCLM_iff _).mpr (fvmStiffness_posSemidef _), hne0, hcpl,
    (nonneg_matrixToCLM_iff _).mpr (fvmStiffness_blockDiag_sub_offDiag_posSemidef _)⟩

/-- Fine-scale `3C` benchmark operator properties: strict positivity of mass, Loewner non-negativity
of stiffness, non-vanishing inter-continuum coupling (`A ≠ A.blockDiagPart'`), and D-scheme
positivity. -/
theorem threeContinuumFineStiffness_coupled :
    IsStrictlyPositive threeContinuumFineMassOp ∧ 0 ≤ threeContinuumFineStiffOp ∧
      threeContinuumFineStiffOp ≠ 0 ∧
      threeContinuumFineStiffOp ≠
        matrixToCLM (fvmStiffness threeContinuumFractureMesh).blockDiagPart' ∧
      0 ≤ matrixToCLM ((fvmStiffness threeContinuumFractureMesh).blockDiagPart' -
        (fvmStiffness threeContinuumFractureMesh -
          (fvmStiffness threeContinuumFractureMesh).blockDiagPart')) := by
  have hentry : fvmStiffness threeContinuumFractureMesh ⟨0, 0⟩ ⟨2, 0⟩ ≠ 0 := by
    rw [fvmStiffness_def, Matrix.add_apply, fvmDiff_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
      fvmCoupling_apply_ne _ (by decide : (0 : Fin 3) ≠ 2)]
    dsimp [threeContinuumFractureMesh]; norm_num
  obtain ⟨hne0, hcpl⟩ := clm_ne_zero_and_ne_blockDiag (by decide : (0 : Fin 3) ≠ 2) 0 0 hentry
  exact ⟨(isStrictlyPositive_matrixToCLM_iff _).mpr (fvmMass_posDef _),
    (nonneg_matrixToCLM_iff _).mpr (fvmStiffness_posSemidef _), hne0, hcpl,
    (nonneg_matrixToCLM_iff _).mpr (fvmStiffness_blockDiag_sub_offDiag_posSemidef _)⟩

/-- Coarse-scale `2C` NLMC operator properties: strict positivity of `twoContinuumCoarseMassOp`,
positive definiteness of each `nlmcGalerkinMassBlock`, Loewner non-negativity of
`twoContinuumCoarseStiffOp`, and genuine coarse inter-continuum coupling. -/
theorem twoContinuumCoarseStiffness_coupled :
    IsStrictlyPositive twoContinuumCoarseMassOp ∧
      (∀ a : Fin 2, (nlmcGalerkinMassBlock twoContinuumFractureMesh R2C a).PosDef) ∧
      0 ≤ twoContinuumCoarseStiffOp ∧ twoContinuumCoarseStiffOp ≠ 0 ∧
      twoContinuumCoarseStiffOp ≠
        matrixToCLM (nlmcCoarseStiffness twoContinuumFractureMesh R2C).blockDiagPart' := by
  have hRdiag : ∀ a b (k : twoContinuumCoarseCell a) (i : twoContinuumCell b),
      a ≠ b → R2C ⟨a, k⟩ ⟨b, i⟩ = 0 := by
    intro a b _ _ hab; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
  have hentry : nlmcCoarseStiffness twoContinuumFractureMesh R2C ⟨0, 0⟩ ⟨1, 0⟩ ≠ 0 := by
    have hsub := congrFun (congrFun
      (nlmcCoarseStiffness_submatrix_ne_of_blockDiag twoContinuumFractureMesh hRdiag
        (by decide : (0 : Fin 2) ≠ 1)) 0) 0
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      nlmcProjBlock_apply, fvmCouplingBlock_apply] at hsub
    rw [hsub]; dsimp [R2C, r2cFun, twoContinuumFractureMesh]
    rw [sum_twoContinuumCell_one]; simp only [sum_twoContinuumCell_zero]; dsimp; norm_num
  obtain ⟨hne0, hcpl⟩ := clm_ne_zero_and_ne_blockDiag (by decide : (0 : Fin 2) ≠ 1) 0 0 hentry
  exact ⟨(isStrictlyPositive_matrixToCLM_iff _).mpr
      (nlmcCoarseMass_posDef (fun a _ ↦ twoContinuumCap_pos a)
        (fun a k ↦ coarseCellVol_pos twoContinuumFractureMesh coarseOf2C a
          (surjective_coarseOf2C a) k)),
    fun a ↦ nlmcGalerkinMassBlock_posDef_of_isNLMCBasisProjection twoContinuumFractureMesh
      coarseOf2C isNLMCBasisProjection_R2C a,
    (nonneg_matrixToCLM_iff _).mpr (nlmcCoarseStiffness_posSemidef twoContinuumFractureMesh R2C),
    hne0, hcpl⟩

private lemma coupled_matrix_schemes_solvable_and_stable {I : Type*} [Fintype I] [DecidableEq I]
    {M_mat A_mat : Matrix I I ℝ} (hM_pd : M_mat.PosDef) (hA_psd : A_mat.PosSemidef)
    {T_max : ℝ} (hT : 0 < T_max) {N_t : ℕ} (hN : 0 < N_t) (F : EuclideanSpace ℝ I) :
    (∀ u_curr, ∃! u_next, IsBackwardEulerStep (matrixToCLM M_mat) (matrixToCLM A_mat)
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBackwardEulerStep (matrixToCLM M_mat) (matrixToCLM A_mat)
          (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm (matrixToCLM A_mat) (u N_t) ^ 2 ≤ opSeminorm (matrixToCLM A_mat) (u 0) ^ 2 +
          (T_max / 2) * opSeminorm (matrixToCLM M_mat⁻¹) F ^ 2) ∧
      (∀ u_curr, ∃! u_next, IsCrankNicolsonStep (matrixToCLM M_mat) (matrixToCLM A_mat)
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsCrankNicolsonStep (matrixToCLM M_mat) (matrixToCLM A_mat)
          (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm (matrixToCLM A_mat) (u N_t) ^ 2 ≤ opSeminorm (matrixToCLM A_mat) (u 0) ^ 2 +
          (T_max / 2) * opSeminorm (matrixToCLM M_mat⁻¹) F ^ 2) ∧
      (∀ u_prev u_curr, ∃! u_next, IsBdf2Step (matrixToCLM M_mat) (matrixToCLM A_mat)
        (benchmarkTau T_max N_t) F u_prev u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBdf2Step (matrixToCLM M_mat) (matrixToCLM A_mat)
          (benchmarkTau T_max N_t) F (u k) (u (k + 1)) (u (k + 2))) →
        bdf2Energy (matrixToCLM M_mat) (matrixToCLM A_mat)
            (benchmarkTau T_max N_t) (u N_t) (u (N_t + 1)) ≤
          bdf2Energy (matrixToCLM M_mat) (matrixToCLM A_mat)
            (benchmarkTau T_max N_t) (u 0) (u 1) +
            (T_max / 2) * opSeminorm (matrixToCLM M_mat⁻¹) F ^ 2) := by
  have hM := (isStrictlyPositive_matrixToCLM_iff M_mat).mpr hM_pd
  have hA := (nonneg_matrixToCLM_iff A_mat).mpr hA_psd
  have hτ := benchmarkTau_pos hT hN
  have hprod : (N_t : ℝ) * benchmarkTau T_max N_t = T_max := by
    simpa only [uniformTimeNode_def] using uniformTimeNode_benchmarkTau T_max hN.ne'
  refine ⟨fun u_curr ↦ ?_, fun u hsteps ↦ ?_, fun u_curr ↦ ?_, fun u hsteps ↦ ?_,
    fun u_prev u_curr ↦ ?_, fun u hsteps ↦ ?_⟩
  · simp_rw [← isTwoLevelImplicitStep_one_iff]
    exact existsUnique_twoLevelImplicitStep hτ hM hA zero_le_one F u_curr
  · have hb := two_level_implicit_stability_steps hτ hM hA (by norm_num : (1 / 2 : ℝ) ≤ 1) N_t
      fun k hk ↦ (isTwoLevelImplicitStep_one_iff _ _ _ F (u k) (u (k + 1))).mpr (hsteps k hk)
    rw [hprod, ringInverse_matrixToCLM hM_pd.isUnit] at hb; exact hb
  · simp_rw [isCrankNicolsonStep_iff_twoLevel]
    exact existsUnique_twoLevelImplicitStep hτ hM hA (by norm_num) F u_curr
  · have hb := two_level_implicit_stability_steps hτ hM hA (le_refl (1 / 2 : ℝ)) N_t
      fun k hk ↦ (isCrankNicolsonStep_iff_twoLevel _ _ _ F (u k) (u (k + 1))).mp (hsteps k hk)
    rw [hprod, ringInverse_matrixToCLM hM_pd.isUnit] at hb; exact hb
  · simp_rw [← isThreeLevelImplicitStep_threeHalves_zero_iff]
    exact existsUnique_threeLevelImplicitStep hτ hM hA (by norm_num) (by norm_num) F u_prev u_curr
  · have hb := three_level_implicit_stability_steps hτ hM hA
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (by norm_num : (1 - (3 / 2 : ℝ)) / 2 ≤ 0) N_t
      fun k hk ↦ (isThreeLevelImplicitStep_threeHalves_zero_iff _ _ _ F
        (u k) (u (k + 1)) (u (k + 2))).mpr (hsteps k hk)
    rw [implicitThreeLevelS_threeHalves, zero_add, hprod,
      ringInverse_matrixToCLM hM_pd.isUnit] at hb
    simpa only [bdf2Energy_def] using hb

/-- End-to-end unique solvability and `T_max`-horizon energy stability of the coupled `Im1`,
`Im2-CN`, and `Im2-BDF` schemes on the fine-scale `twoContinuumFractureMesh` FVM system. -/
theorem twoContinuum_fine_coupled_solvable_and_stable {T_max : ℝ} (hT : 0 < T_max) {N_t : ℕ}
    (hN : 0 < N_t) (F : EuclideanSpace ℝ (Σ a, twoContinuumCell a)) :
    (∀ u_curr, ∃! u_next, IsBackwardEulerStep twoContinuumFineMassOp twoContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBackwardEulerStep twoContinuumFineMassOp twoContinuumFineStiffOp
          (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm twoContinuumFineStiffOp (u N_t) ^ 2 ≤
          opSeminorm twoContinuumFineStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM (fvmMass twoContinuumFractureMesh)⁻¹) F ^ 2) ∧
      (∀ u_curr, ∃! u_next, IsCrankNicolsonStep twoContinuumFineMassOp twoContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsCrankNicolsonStep twoContinuumFineMassOp twoContinuumFineStiffOp
          (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm twoContinuumFineStiffOp (u N_t) ^ 2 ≤
          opSeminorm twoContinuumFineStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM (fvmMass twoContinuumFractureMesh)⁻¹) F ^ 2) ∧
      (∀ u_prev u_curr, ∃! u_next, IsBdf2Step twoContinuumFineMassOp twoContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_prev u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBdf2Step twoContinuumFineMassOp twoContinuumFineStiffOp
          (benchmarkTau T_max N_t) F (u k) (u (k + 1)) (u (k + 2))) →
        bdf2Energy twoContinuumFineMassOp twoContinuumFineStiffOp (benchmarkTau T_max N_t)
            (u N_t) (u (N_t + 1)) ≤
          bdf2Energy twoContinuumFineMassOp twoContinuumFineStiffOp (benchmarkTau T_max N_t)
            (u 0) (u 1) +
            (T_max / 2) * opSeminorm (matrixToCLM (fvmMass twoContinuumFractureMesh)⁻¹) F ^ 2) := by
  exact coupled_matrix_schemes_solvable_and_stable (fvmMass_posDef _) (fvmStiffness_posSemidef _)
    hT hN F

/-- End-to-end unique solvability and `T_max`-horizon energy stability of the coupled `Im1`,
`Im2-CN`, and `Im2-BDF` schemes on the fine-scale `threeContinuumFractureMesh` FVM system. -/
theorem threeContinuum_fine_coupled_solvable_and_stable {T_max : ℝ} (hT : 0 < T_max) {N_t : ℕ}
    (hN : 0 < N_t) (F : EuclideanSpace ℝ (Σ a, threeContinuumCell a)) :
    (∀ u_curr, ∃! u_next, IsBackwardEulerStep threeContinuumFineMassOp threeContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBackwardEulerStep threeContinuumFineMassOp
          threeContinuumFineStiffOp (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm threeContinuumFineStiffOp (u N_t) ^ 2 ≤
          opSeminorm threeContinuumFineStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM (fvmMass threeContinuumFractureMesh)⁻¹) F ^ 2) ∧
      (∀ u_curr, ∃! u_next, IsCrankNicolsonStep threeContinuumFineMassOp threeContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsCrankNicolsonStep threeContinuumFineMassOp
          threeContinuumFineStiffOp (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm threeContinuumFineStiffOp (u N_t) ^ 2 ≤
          opSeminorm threeContinuumFineStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM (fvmMass threeContinuumFractureMesh)⁻¹) F ^ 2) ∧
      (∀ u_prev u_curr, ∃! u_next, IsBdf2Step threeContinuumFineMassOp threeContinuumFineStiffOp
        (benchmarkTau T_max N_t) F u_prev u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBdf2Step threeContinuumFineMassOp threeContinuumFineStiffOp
          (benchmarkTau T_max N_t) F (u k) (u (k + 1)) (u (k + 2))) →
        bdf2Energy threeContinuumFineMassOp threeContinuumFineStiffOp (benchmarkTau T_max N_t)
            (u N_t) (u (N_t + 1)) ≤
          bdf2Energy threeContinuumFineMassOp threeContinuumFineStiffOp (benchmarkTau T_max N_t)
            (u 0) (u 1) + (T_max / 2) *
              opSeminorm (matrixToCLM (fvmMass threeContinuumFractureMesh)⁻¹) F ^ 2) := by
  exact coupled_matrix_schemes_solvable_and_stable (fvmMass_posDef _) (fvmStiffness_posSemidef _)
    hT hN F

/-- End-to-end unique solvability and `T_max`-horizon energy stability of the coarse multiscale
`Ms-Im1`, `Ms-Im2-CN`, and `Ms-Im2-BDF` schemes on `twoContinuumFractureMesh` with projection
`R2C`. -/
theorem twoContinuum_nlmc_coupled_solvable_and_stable {T_max : ℝ} (hT : 0 < T_max) {N_t : ℕ}
    (hN : 0 < N_t) (F : EuclideanSpace ℝ (Σ a, twoContinuumCoarseCell a)) :
    (∀ u_curr, ∃! u_next, IsBackwardEulerStep twoContinuumCoarseMassOp twoContinuumCoarseStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBackwardEulerStep twoContinuumCoarseMassOp
          twoContinuumCoarseStiffOp (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm twoContinuumCoarseStiffOp (u N_t) ^ 2 ≤
          opSeminorm twoContinuumCoarseStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM twoContinuumCoarseMass⁻¹) F ^ 2) ∧
      (∀ u_curr, ∃! u_next, IsCrankNicolsonStep twoContinuumCoarseMassOp twoContinuumCoarseStiffOp
        (benchmarkTau T_max N_t) F u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsCrankNicolsonStep twoContinuumCoarseMassOp
          twoContinuumCoarseStiffOp (benchmarkTau T_max N_t) F (u k) (u (k + 1))) →
        opSeminorm twoContinuumCoarseStiffOp (u N_t) ^ 2 ≤
          opSeminorm twoContinuumCoarseStiffOp (u 0) ^ 2 +
            (T_max / 2) * opSeminorm (matrixToCLM twoContinuumCoarseMass⁻¹) F ^ 2) ∧
      (∀ u_prev u_curr, ∃! u_next, IsBdf2Step twoContinuumCoarseMassOp twoContinuumCoarseStiffOp
        (benchmarkTau T_max N_t) F u_prev u_curr u_next) ∧
      (∀ u : ℕ → _, (∀ k < N_t, IsBdf2Step twoContinuumCoarseMassOp twoContinuumCoarseStiffOp
          (benchmarkTau T_max N_t) F (u k) (u (k + 1)) (u (k + 2))) →
        bdf2Energy twoContinuumCoarseMassOp twoContinuumCoarseStiffOp (benchmarkTau T_max N_t)
            (u N_t) (u (N_t + 1)) ≤
          bdf2Energy twoContinuumCoarseMassOp twoContinuumCoarseStiffOp (benchmarkTau T_max N_t)
            (u 0) (u 1) +
            (T_max / 2) * opSeminorm (matrixToCLM twoContinuumCoarseMass⁻¹) F ^ 2) := by
  exact coupled_matrix_schemes_solvable_and_stable
    (nlmcCoarseMass_posDef (fun a _ ↦ twoContinuumCap_pos a)
      (fun a k ↦ coarseCellVol_pos twoContinuumFractureMesh coarseOf2C a
        (surjective_coarseOf2C a) k))
    (nlmcCoarseStiffness_posSemidef twoContinuumFractureMesh R2C) hT hN F
end NLMCProjectionAndStability
end Papers.arxiv_2404_16576
