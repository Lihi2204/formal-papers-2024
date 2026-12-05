module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v1), https://arxiv.org/abs/2408.14412v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14412.VariationalScaling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Orbit Transfers and Exact Case E Closed-Loop Synthesis

This module formalizes under standard Lean axioms the five low-thrust orbit-transfer benchmark
parameter sets (Cases A through E from Table 1 of `arXiv:2408.14412v1`), the 3D Case E initial
periapsis state and target orbital vectors $(\bm{h}_{\mathrm{T}}, \bm{e}_{\mathrm{T}})$ realizing
all five classical target elements $(h, e, i, \Omega, \omega)$, explicit coercive sum-of-squares
quadratic-form lower bounds for the reported $6 \times 6$ Case E, Run 5 weighting matrices
$\bm{K}_1$ and $\bm{K}_2$, and the end-to-end closed-loop Lyapunov synthesis theorem on
$\{\bm{K}_1, \bm{K}_2\}$ from Nicholas P. Nurre, Saeid Tafazzol, and Ehsan Taheri
(`arXiv:2408.14412v1`).

## Main declarations

* `Papers.arxiv_2408_14412.caseBParams`--`caseEParams`,
  `Papers.arxiv_2408_14412.benchmarkParams`,
  `Papers.arxiv_2408_14412.benchmarkParams_isPhysical`: spacecraft parameters for Cases A--E.
* `Papers.arxiv_2408_14412.benchmarkInitialMass`,
  `Papers.arxiv_2408_14412.benchmarkInitialSemiMajorAxis`,
  `Papers.arxiv_2408_14412.benchmarkTargetSemiMajorAxis`,
  `Papers.arxiv_2408_14412.targetAngularMomentumOfSemiMajorEcc`,
  `Papers.arxiv_2408_14412.benchmarkInitialAngularMomentum`,
  `Papers.arxiv_2408_14412.benchmarkTargetAngularMomentum`: Table 1 orbit dimensions and
  specific angular momentum magnitudes.
* `Papers.arxiv_2408_14412.degToRad`, `Papers.arxiv_2408_14412.argOfPeriapsis`,
  `Papers.arxiv_2408_14412.caseETargetH`, `Papers.arxiv_2408_14412.caseETargetE`,
  `Papers.arxiv_2408_14412.caseETarget_orbitalElements_of_errorVecE_eq_zero`,
  `Papers.arxiv_2408_14412.benchmarkDefaultTarget`: target orbit specifications across Cases A--E.
* `Papers.arxiv_2408_14412.caseEInitialPos`, `Papers.arxiv_2408_14412.caseEInitialVel`,
  `Papers.arxiv_2408_14412.caseEInitial_orbitalElements`: exact Case E initial periapsis state
  realizing all five initial orbital elements.
* `Papers.arxiv_2408_14412.le_dotProduct_caseERun5K1`,
  `Papers.arxiv_2408_14412.le_dotProduct_caseERun5K2`,
  `Papers.arxiv_2408_14412.quadraticCLF_caseERun5K2_mem_sdiff`,
  `Papers.arxiv_2408_14412.caseEEndToEndClosedLoopTheorem`: coercive quadratic-form lower
  bounds and end-to-end closed-loop ODE/Lyapunov synthesis on $\{\bm{K}_1, \bm{K}_2\}$.

## Source correspondence

* Table 1 (`orbit_transfers_table.tex` & `main.tex` lines 149--175): `benchmarkParams`,
  `benchmarkInitialMass`, `benchmarkInitialSemiMajorAxis`, `benchmarkTargetSemiMajorAxis`,
  `benchmarkDefaultTarget`, `caseETargetH`, `caseETargetE`,
  `caseETarget_orbitalElements_of_errorVecE_eq_zero`, `caseEInitialPos`, `caseEInitialVel`,
  `caseEInitial_orbitalElements`.
* Section "Results", Case E, Run 5 (`main.tex` lines 227--243 & `results_table.tex`):
  `le_dotProduct_caseERun5K1`, `le_dotProduct_caseERun5K2`,
  `quadraticCLF_caseERun5K2_mem_sdiff`, `caseEEndToEndClosedLoopTheorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped Matrix

/-! ### Benchmark Spacecraft Parameters and Exact Case E Closed-Loop Synthesis -/

/-- Benchmark spacecraft parameters for Cases B, C, D, and E in $(\mathrm{km}, \mathrm{kg},
\mathrm{s})$ units. -/
noncomputable def caseBParams : SpacecraftParams := kmConsistentParams earthMu 0.350 2000
theorem caseBParams_def : caseBParams = kmConsistentParams earthMu 0.350 2000 := by rfl
/-- Benchmark Case C spacecraft parameters ($T_{\max} = 9.3\;\mathrm{N}$, Earth). -/
noncomputable def caseCParams : SpacecraftParams := kmConsistentParams earthMu 9.3 3100
theorem caseCParams_def : caseCParams = kmConsistentParams earthMu 9.3 3100 := by rfl
/-- Benchmark Case D spacecraft parameters ($T_{\max} = 0.045\;\mathrm{N}$, Vesta). -/
noncomputable def caseDParams : SpacecraftParams := kmConsistentParams vestaMu 0.045 3045
theorem caseDParams_def : caseDParams = kmConsistentParams vestaMu 0.045 3045 := by rfl
/-- Benchmark Case E spacecraft parameters ($T_{\max} = 2\;\mathrm{N}$, Earth). -/
noncomputable def caseEParams : SpacecraftParams := kmConsistentParams earthMu 2 2000
theorem caseEParams_def : caseEParams = kmConsistentParams earthMu 2 2000 := by rfl
private lemma caseEParams_mu : caseEParams.mu = earthMu := by
  rw [caseEParams_def, kmConsistentParams_def]

/-- Dispatch mapping each benchmark transfer case to its spacecraft parameter structure. -/
noncomputable def benchmarkParams : TransferCase → SpacecraftParams
  | .caseA => caseAParams | .caseB => caseBParams | .caseC => caseCParams
  | .caseD => caseDParams | .caseE => caseEParams

theorem benchmarkParams_isPhysical (c : TransferCase) : (benchmarkParams c).IsPhysical := by
  cases c with
  | caseA => exact caseAParams_isPhysical
  | caseB => exact kmConsistentParams_isPhysical earthMu_pos (by norm_num) (by norm_num)
  | caseC => exact kmConsistentParams_isPhysical earthMu_pos (by norm_num) (by norm_num)
  | caseD => exact kmConsistentParams_isPhysical vestaMu_pos (by norm_num) (by norm_num)
  | caseE => exact kmConsistentParams_isPhysical earthMu_pos (by norm_num) (by norm_num)

/-- Initial spacecraft mass $m(t_0)$ (in $\mathrm{kg}$) for Cases A--E. -/
noncomputable def benchmarkInitialMass : TransferCase → ℝ
  | .caseA => 300 | .caseB => 2000 | .caseC => 300 | .caseD => 950 | .caseE => 2000
theorem benchmarkInitialMass_pos (c : TransferCase) : 0 < benchmarkInitialMass c := by
  cases c <;> norm_num [benchmarkInitialMass]

/-- Initial and target semi-major axes and eccentricities across Cases A--E. -/
noncomputable def benchmarkInitialSemiMajorAxis : TransferCase → ℝ
  | .caseA => 7000 | .caseB => 24505.9 | .caseC => 9222.7 | .caseD => 944.64 | .caseE => 24505.9
theorem benchmarkInitialSemiMajorAxis_pos (c : TransferCase) :
    0 < benchmarkInitialSemiMajorAxis c := by cases c <;> norm_num [benchmarkInitialSemiMajorAxis]
/-- Initial orbit eccentricity $e_0$ for Cases A--E. -/
noncomputable def benchmarkInitialEccentricity : TransferCase → ℝ
  | .caseA => 0.01 | .caseB => 0.725 | .caseC => 0.2 | .caseD => 0.015 | .caseE => 0.725
theorem abs_benchmarkInitialEccentricity_lt_one (c : TransferCase) :
    |benchmarkInitialEccentricity c| < 1 := by cases c <;> norm_num [benchmarkInitialEccentricity]
/-- Target orbit semi-major axis $a_{\mathrm{T}}$ (in $\mathrm{km}$) for Cases A--E. -/
noncomputable def benchmarkTargetSemiMajorAxis : TransferCase → ℝ
  | .caseA => 42000 | .caseB => 42165 | .caseC => 30000 | .caseD => 401.72 | .caseE => 26500
/-- Target orbit eccentricity $e_{\mathrm{T}}$ for Cases A--E. -/
noncomputable def benchmarkTargetEccentricity : TransferCase → ℝ
  | .caseA => 0.01 | .caseB => 0.001 | .caseC => 0.7 | .caseD => 0.012 | .caseE => 0.7
theorem benchmarkTargetSemiMajorAxis_pos (c : TransferCase) :
    0 < benchmarkTargetSemiMajorAxis c := by cases c <;> norm_num [benchmarkTargetSemiMajorAxis]
theorem abs_benchmarkTargetEccentricity_lt_one (c : TransferCase) :
    |benchmarkTargetEccentricity c| < 1 := by cases c <;> norm_num [benchmarkTargetEccentricity]

/-- Classical Keplerian specific angular momentum magnitude $h = \sqrt{\mu a (1 - e^2)}$. -/
noncomputable def targetAngularMomentumOfSemiMajorEcc (mu a e : ℝ) : ℝ := √(mu * a * (1 - e ^ 2))
theorem targetAngularMomentumOfSemiMajorEcc_def (mu a e : ℝ) :
    targetAngularMomentumOfSemiMajorEcc mu a e = √(mu * a * (1 - e ^ 2)) := by rfl
theorem targetAngularMomentumOfSemiMajorEcc_pos {mu a e : ℝ}
    (hmu : 0 < mu) (ha : 0 < a) (he : |e| < 1) :
    0 < targetAngularMomentumOfSemiMajorEcc mu a e := by
  rcases abs_lt.mp he with ⟨hlo, hhi⟩; rw [targetAngularMomentumOfSemiMajorEcc_def]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos hmu ha) (by nlinarith))

/-- Initial specific angular momentum magnitude $h_0$ for Cases A--E. -/
noncomputable def benchmarkInitialAngularMomentum (c : TransferCase) : ℝ :=
  targetAngularMomentumOfSemiMajorEcc (benchmarkParams c).mu
    (benchmarkInitialSemiMajorAxis c) (benchmarkInitialEccentricity c)
theorem benchmarkInitialAngularMomentum_def (c : TransferCase) :
    benchmarkInitialAngularMomentum c = targetAngularMomentumOfSemiMajorEcc (benchmarkParams c).mu
      (benchmarkInitialSemiMajorAxis c) (benchmarkInitialEccentricity c) := by rfl
theorem benchmarkInitialAngularMomentum_pos (c : TransferCase) :
    0 < benchmarkInitialAngularMomentum c :=
  targetAngularMomentumOfSemiMajorEcc_pos (benchmarkParams_isPhysical c).mu_pos
    (benchmarkInitialSemiMajorAxis_pos c) (abs_benchmarkInitialEccentricity_lt_one c)

/-- Target specific angular momentum magnitude $h_{\mathrm{T}}$ for Cases A--E. -/
noncomputable def benchmarkTargetAngularMomentum (c : TransferCase) : ℝ :=
  targetAngularMomentumOfSemiMajorEcc (benchmarkParams c).mu
    (benchmarkTargetSemiMajorAxis c) (benchmarkTargetEccentricity c)
theorem benchmarkTargetAngularMomentum_def (c : TransferCase) :
    benchmarkTargetAngularMomentum c = targetAngularMomentumOfSemiMajorEcc (benchmarkParams c).mu
      (benchmarkTargetSemiMajorAxis c) (benchmarkTargetEccentricity c) := by rfl
theorem benchmarkTargetAngularMomentum_pos (c : TransferCase) :
    0 < benchmarkTargetAngularMomentum c :=
  targetAngularMomentumOfSemiMajorEcc_pos (benchmarkParams_isPhysical c).mu_pos
    (benchmarkTargetSemiMajorAxis_pos c) (abs_benchmarkTargetEccentricity_lt_one c)

/-- Conversion from angular degrees to radians: $\mathrm{deg} \cdot (\pi / 180)$. -/
noncomputable def degToRad (deg : ℝ) : ℝ := deg * (Real.pi / 180)
theorem degToRad_def (deg : ℝ) : degToRad deg = deg * (Real.pi / 180) := by rfl

/-- Argument of periapsis $\omega \in [0, 2\pi)$ measured from $\bm{n}$ to $\bm{e}$ with $e_z < 0$
quadrant check. -/
noncomputable def argOfPeriapsis (mu : ℝ) (r v : Vec3) : ℝ :=
  let n := lineOfNodesVec r v; let e := eccentricityVec mu r v
  let ω0 := Real.arccos (inner ℝ n e / (‖n‖ * ‖e‖))
  if e 2 < 0 then 2 * Real.pi - ω0 else ω0
theorem argOfPeriapsis_def (mu : ℝ) (r v : Vec3) :
    argOfPeriapsis mu r v =
      let n := lineOfNodesVec r v; let e := eccentricityVec mu r v
      let ω0 := Real.arccos (inner ℝ n e / (‖n‖ * ‖e‖))
      if e 2 < 0 then 2 * Real.pi - ω0 else ω0 := by rfl

/-- Exact Case E target specific angular momentum vector $\bm{h}_{\mathrm{T}}$. -/
noncomputable def caseETargetH : Vec3 :=
  (benchmarkTargetAngularMomentum .caseE * Real.sin (degToRad 116)) • unitY +
    (benchmarkTargetAngularMomentum .caseE * Real.cos (degToRad 116)) • unitZ
theorem caseETargetH_def :
    caseETargetH = (benchmarkTargetAngularMomentum .caseE * Real.sin (degToRad 116)) • unitY +
      (benchmarkTargetAngularMomentum .caseE * Real.cos (degToRad 116)) • unitZ := by rfl

/-- Exact Case E target eccentricity vector $\bm{e}_{\mathrm{T}}$ ($e_{\mathrm{T}} = 0.7$,
$i_{\mathrm{T}} = 116^\circ$, $\omega_{\mathrm{T}} = 270^\circ$, $\Omega_{\mathrm{T}} = 180^\circ$).
-/
noncomputable def caseETargetE : Vec3 :=
  (0.7 * Real.cos (degToRad 116)) • unitY - (0.7 * Real.sin (degToRad 116)) • unitZ
theorem caseETargetE_def :
    caseETargetE =
      (0.7 * Real.cos (degToRad 116)) • unitY - (0.7 * Real.sin (degToRad 116)) • unitZ := by rfl

@[simp, grind =] theorem norm_caseETargetH :
    ‖caseETargetH‖ = benchmarkTargetAngularMomentum .caseE := by
  have hpos := benchmarkTargetAngularMomentum_pos .caseE
  have hsq : ‖caseETargetH‖ ^ 2 = benchmarkTargetAngularMomentum .caseE ^ 2 := by
    rw [norm_sq_vec3_eq, caseETargetH_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_zero, unitY_apply_one,
      unitY_apply_two, unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination benchmarkTargetAngularMomentum .caseE ^ 2 *
      Real.sin_sq_add_cos_sq (degToRad 116)
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at habs

@[simp, grind =] theorem norm_caseETargetE : ‖caseETargetE‖ = 0.7 := by
  have hsq : ‖caseETargetE‖ ^ 2 = (0.7 : ℝ) ^ 2 := by
    rw [norm_sq_vec3_eq, caseETargetE_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_zero, unitY_apply_one,
      unitY_apply_two, unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero,
      sub_zero, zero_sub]
    linear_combination (0.7 : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (degToRad 116)
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at habs

@[simp, grind =] theorem inner_caseETargetH_caseETargetE_eq_zero :
    inner ℝ caseETargetH caseETargetE = 0 := by
  rw [inner_vec3_eq, caseETargetH_def, caseETargetE_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    unitY_apply_zero, unitY_apply_one, unitY_apply_two,
    unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two]; ring

/-- Any state $(\bm{r}, \bm{v})$ with `errorVecE caseETargetH caseETargetE earthMu r v = 0` realizes
all five Case E target orbital elements: $h = h_{\mathrm{T}}$, $e = 0.7$, $i = 116^\circ$,
$\Omega = 180^\circ$, and $\omega = 270^\circ$. -/
theorem caseETarget_orbitalElements_of_errorVecE_eq_zero {r v : Vec3}
    (herr : errorVecE caseETargetH caseETargetE earthMu r v = 0) :
    specificAngularMomentumMag r v = benchmarkTargetAngularMomentum .caseE ∧
      eccentricityMag earthMu r v = 0.7 ∧ inclination r v = degToRad 116 ∧
      raan r v = degToRad 180 ∧ argOfPeriapsis earthMu r v = degToRad 270 := by
  obtain ⟨hh, he⟩ := errorVecE_eq_zero_iff.mp herr
  have hhT_pos := benchmarkTargetAngularMomentum_pos .caseE
  have hi_bounds : 0 < degToRad 116 ∧ degToRad 116 < Real.pi := by
    rw [degToRad_def]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hi_bounds.1 hi_bounds.2
  have hh_mag : specificAngularMomentumMag r v = benchmarkTargetAngularMomentum .caseE := by
    rw [specificAngularMomentumMag_def, hh, norm_caseETargetH]
  have he_mag : eccentricityMag earthMu r v = 0.7 := by
    rw [eccentricityMag_def, he, norm_caseETargetE]
  have hi_eq : inclination r v = degToRad 116 := by
    rw [inclination_def, hh_mag, hh, caseETargetH_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_two, unitZ_apply_two,
      mul_zero, mul_one, zero_add, mul_div_cancel_left₀ _ hhT_pos.ne']
    exact Real.arccos_cos hi_bounds.1.le hi_bounds.2.le
  have hn_vec : lineOfNodesVec r v =
      (-(benchmarkTargetAngularMomentum .caseE * Real.sin (degToRad 116))) • unitX := by
    ext k; fin_cases k <;> simp [hh, caseETargetH_def]
  have hn_norm : ‖lineOfNodesVec r v‖ =
      benchmarkTargetAngularMomentum .caseE * Real.sin (degToRad 116) := by
    rw [hn_vec, norm_smul, Real.norm_eq_abs, norm_unitX, mul_one, abs_neg,
      abs_of_pos (mul_pos hhT_pos hsin_pos)]
  have hraan_eq : raan r v = degToRad 180 := by
    rw [raan_def]; dsimp only; rw [inner_unitX_left, norm_unitX, one_mul, hn_norm, hn_vec]
    simp only [PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one, mul_one, mul_zero,
      lt_self_iff_false, ↓reduceIte]
    rw [neg_div, div_self (mul_pos hhT_pos hsin_pos).ne', Real.arccos_neg_one, degToRad_def]; ring
  have hargp_eq : argOfPeriapsis earthMu r v = degToRad 270 := by
    rw [argOfPeriapsis_def]; dsimp only
    have hne_orth : inner ℝ (lineOfNodesVec r v) (eccentricityVec earthMu r v) = 0 := by
      rw [hn_vec, he, caseETargetE_def, inner_vec3_eq]; simp
    have he2_neg : (eccentricityVec earthMu r v) 2 < 0 := by
      rw [he, caseETargetE_def]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        unitY_apply_two, unitZ_apply_two, mul_zero, mul_one, zero_sub, Left.neg_neg_iff]; positivity
    rw [hne_orth, zero_div, Real.arccos_zero, ite_eq_left_iff.mpr (fun h ↦ absurd he2_neg h),
      degToRad_def]; ring
  exact ⟨hh_mag, he_mag, hi_eq, hraan_eq, hargp_eq⟩

/-- Default target specification `benchmarkDefaultTarget c` across all five benchmark cases A--E. -/
noncomputable def benchmarkDefaultTarget : (c : TransferCase) → TransferTarget c
  | .caseA => (benchmarkTargetAngularMomentum .caseA, benchmarkTargetEccentricity .caseA)
  | .caseB =>
      (benchmarkTargetAngularMomentum .caseB, benchmarkTargetEccentricity .caseB, degToRad 0.05)
  | .caseC => (benchmarkTargetAngularMomentum .caseC, benchmarkTargetEccentricity .caseC)
  | .caseD => (benchmarkTargetAngularMomentum .caseD, benchmarkTargetEccentricity .caseD,
      degToRad 90.01, degToRad (360 - 40.73))
  | .caseE => (caseETargetH, caseETargetE)

theorem benchmarkTransferCLF_defaultTarget_nonneg_and_caseE :
    (∀ (c : TransferCase) {K : Matrix (Fin (transferErrorDim c)) (Fin (transferErrorDim c)) ℝ},
      K.PosDef → ∀ r v : Vec3,
        0 ≤ benchmarkTransferCLF c K (benchmarkDefaultTarget c) (benchmarkParams c).mu r v) ∧
    (∀ (K : Matrix (Fin 6) (Fin 6) ℝ) (r v : Vec3),
      benchmarkTransferCLF .caseE K (benchmarkDefaultTarget .caseE) (benchmarkParams .caseE).mu
        r v = transferCLFE K caseETargetH caseETargetE caseEParams.mu r v) :=
  ⟨fun _ _ hK _ _ ↦ by rw [benchmarkTransferCLF_def]; exact quadraticCLF_nonneg hK _,
    fun K r v ↦ benchmarkTransferCLF_caseE K caseETargetH caseETargetE caseEParams.mu r v⟩

/-- Exact Case E initial periapsis radius, speed, position, and velocity. -/
noncomputable def caseEInitialPeriapsisRadius : ℝ :=
  benchmarkInitialSemiMajorAxis .caseE * (1 - benchmarkInitialEccentricity .caseE)
theorem caseEInitialPeriapsisRadius_def : caseEInitialPeriapsisRadius =
    benchmarkInitialSemiMajorAxis .caseE * (1 - benchmarkInitialEccentricity .caseE) := by rfl
/-- Exact Case E initial periapsis speed $v_p$ (in $\mathrm{km/s}$). -/
noncomputable def caseEInitialPeriapsisSpeed : ℝ :=
  √(earthMu * (1 + benchmarkInitialEccentricity .caseE) / caseEInitialPeriapsisRadius)
theorem caseEInitialPeriapsisSpeed_def : caseEInitialPeriapsisSpeed =
    √(earthMu * (1 + benchmarkInitialEccentricity .caseE) / caseEInitialPeriapsisRadius) := by rfl
/-- Exact Case E initial Cartesian position $\bm{r}_0 = r_p \hat{\bm{x}}$ at periapsis. -/
noncomputable def caseEInitialPos : Vec3 := caseEInitialPeriapsisRadius • unitX
theorem caseEInitialPos_def : caseEInitialPos = caseEInitialPeriapsisRadius • unitX := by rfl
/-- Exact Case E initial Cartesian velocity $\bm{v}_0$ at periapsis. -/
noncomputable def caseEInitialVel : Vec3 :=
  (caseEInitialPeriapsisSpeed * Real.cos (degToRad 0.06)) • unitY +
    (caseEInitialPeriapsisSpeed * Real.sin (degToRad 0.06)) • unitZ
theorem caseEInitialVel_def : caseEInitialVel =
    (caseEInitialPeriapsisSpeed * Real.cos (degToRad 0.06)) • unitY +
      (caseEInitialPeriapsisSpeed * Real.sin (degToRad 0.06)) • unitZ := by rfl

private lemma caseEInitial_state_facts :
    caseEInitialPeriapsisRadius = 6739.1225 ∧ 0 < caseEInitialPeriapsisSpeed ∧
      inner ℝ caseEInitialPos caseEInitialVel = 0 ∧
      specificAngularMomentumVec caseEInitialPos caseEInitialVel =
        (-(benchmarkInitialAngularMomentum .caseE * Real.sin (degToRad 0.06))) • unitY +
          (benchmarkInitialAngularMomentum .caseE * Real.cos (degToRad 0.06)) • unitZ ∧
      eccentricityVec earthMu caseEInitialPos caseEInitialVel =
        (benchmarkInitialEccentricity .caseE) • unitX := by
  have hrp_val : caseEInitialPeriapsisRadius = 6739.1225 := by
    rw [caseEInitialPeriapsisRadius_def]
    norm_num [benchmarkInitialSemiMajorAxis, benchmarkInitialEccentricity]
  have hrp_pos : 0 < caseEInitialPeriapsisRadius := by linarith
  have hvp_sq : caseEInitialPeriapsisSpeed ^ 2 =
      earthMu * (1 + benchmarkInitialEccentricity .caseE) / caseEInitialPeriapsisRadius := by
    rw [caseEInitialPeriapsisSpeed_def]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg earthMu_pos.le
      (by norm_num [benchmarkInitialEccentricity])) hrp_pos.le)
  have hvp_pos : 0 < caseEInitialPeriapsisSpeed := by
    rw [caseEInitialPeriapsisSpeed_def]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos earthMu_pos
      (by norm_num [benchmarkInitialEccentricity])) hrp_pos)
  have hrp_vp_eq : caseEInitialPeriapsisRadius * caseEInitialPeriapsisSpeed =
      benchmarkInitialAngularMomentum .caseE := by
    have hsq : (caseEInitialPeriapsisRadius * caseEInitialPeriapsisSpeed) ^ 2 =
        benchmarkInitialAngularMomentum .caseE ^ 2 := by
      rw [mul_pow, hvp_sq, benchmarkInitialAngularMomentum_def,
        targetAngularMomentumOfSemiMajorEcc_def, Real.sq_sqrt]
      · rw [caseEInitialPeriapsisRadius_def, show (benchmarkParams .caseE).mu = earthMu from
          caseEParams_mu]; field_simp [hrp_pos.ne']; ring
      · exact (Real.sqrt_pos.mp (benchmarkInitialAngularMomentum_pos .caseE)).le
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg hrp_pos.le hvp_pos.le),
      Real.sqrt_sq (benchmarkInitialAngularMomentum_pos .caseE).le] at habs
  have hh0_vec : specificAngularMomentumVec caseEInitialPos caseEInitialVel =
      (-(benchmarkInitialAngularMomentum .caseE * Real.sin (degToRad 0.06))) • unitY +
        (benchmarkInitialAngularMomentum .caseE * Real.cos (degToRad 0.06)) • unitZ := by
    ext k; fin_cases k <;>
      simp [specificAngularMomentumVec_def, caseEInitialPos_def, caseEInitialVel_def, ← hrp_vp_eq]
      <;> ring
  have hrv_orth : inner ℝ caseEInitialPos caseEInitialVel = 0 := by
    rw [inner_vec3_eq, caseEInitialPos_def, caseEInitialVel_def]; simp
  have hnorm_r0 : ‖caseEInitialPos‖ = caseEInitialPeriapsisRadius := by
    rw [caseEInitialPos_def, norm_smul, Real.norm_eq_abs, norm_unitX, mul_one, abs_of_pos hrp_pos]
  have hnorm_v0_sq : ‖caseEInitialVel‖ ^ 2 = caseEInitialPeriapsisSpeed ^ 2 := by
    rw [caseEInitialVel_def, norm_sq_vec3_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_zero, unitY_apply_one,
      unitY_apply_two, unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination caseEInitialPeriapsisSpeed ^ 2 * Real.cos_sq_add_sin_sq (degToRad 0.06)
  have he0_vec : eccentricityVec earthMu caseEInitialPos caseEInitialVel =
      (benchmarkInitialEccentricity .caseE) • unitX := by
    rw [eccentricityVec_def, hnorm_v0_sq, hvp_sq, hnorm_r0, hrv_orth, zero_smul, sub_zero,
      caseEInitialPos_def, smul_smul, smul_smul]; congr 1
    field_simp [earthMu_pos.ne', hrp_pos.ne']; ring
  exact ⟨hrp_val, hvp_pos, hrv_orth, hh0_vec, he0_vec⟩

/-- Exact verification of all five Case E initial orbital elements realized by
`(caseEInitialPos, caseEInitialVel)`. -/
theorem caseEInitial_orbitalElements :
    specificAngularMomentumMag caseEInitialPos caseEInitialVel =
      benchmarkInitialAngularMomentum .caseE ∧
      eccentricityMag earthMu caseEInitialPos caseEInitialVel =
        benchmarkInitialEccentricity .caseE ∧
      inclination caseEInitialPos caseEInitialVel = degToRad 0.06 ∧
      raan caseEInitialPos caseEInitialVel = 0 ∧
      argOfPeriapsis earthMu caseEInitialPos caseEInitialVel = 0 := by
  obtain ⟨_, _, _, hh0_vec, he0_vec⟩ := caseEInitial_state_facts
  have hh0_pos := benchmarkInitialAngularMomentum_pos .caseE
  have hh0_mag : specificAngularMomentumMag caseEInitialPos caseEInitialVel =
      benchmarkInitialAngularMomentum .caseE := by
    have hsq : ‖specificAngularMomentumVec caseEInitialPos caseEInitialVel‖ ^ 2 =
        benchmarkInitialAngularMomentum .caseE ^ 2 := by
      rw [hh0_vec, norm_sq_vec3_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_zero, unitY_apply_one,
        unitY_apply_two, unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero,
        add_zero, zero_add]
      linear_combination benchmarkInitialAngularMomentum .caseE ^ 2 *
        Real.sin_sq_add_cos_sq (degToRad 0.06)
    rw [specificAngularMomentumMag_def]; have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hh0_pos.le] at habs
  have he0_mag : eccentricityMag earthMu caseEInitialPos caseEInitialVel =
      benchmarkInitialEccentricity .caseE := by
    rw [eccentricityMag_def, he0_vec, norm_smul, Real.norm_eq_abs, norm_unitX, mul_one]
    norm_num [benchmarkInitialEccentricity]
  have hi0_bounds : 0 < degToRad 0.06 ∧ degToRad 0.06 < Real.pi := by
    rw [degToRad_def]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsin0_pos := Real.sin_pos_of_pos_of_lt_pi hi0_bounds.1 hi0_bounds.2
  have hi0_eq : inclination caseEInitialPos caseEInitialVel = degToRad 0.06 := by
    rw [inclination_def, hh0_mag, hh0_vec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitY_apply_two, unitZ_apply_two,
      mul_zero, mul_one, zero_add, mul_div_cancel_left₀ _ hh0_pos.ne']
    exact Real.arccos_cos hi0_bounds.1.le hi0_bounds.2.le
  have hn0_vec : lineOfNodesVec caseEInitialPos caseEInitialVel =
      (benchmarkInitialAngularMomentum .caseE * Real.sin (degToRad 0.06)) • unitX := by
    ext k; fin_cases k <;> simp [hh0_vec]
  have hn0_norm : ‖lineOfNodesVec caseEInitialPos caseEInitialVel‖ =
      benchmarkInitialAngularMomentum .caseE * Real.sin (degToRad 0.06) := by
    rw [hn0_vec, norm_smul, Real.norm_eq_abs, norm_unitX, mul_one,
      abs_of_pos (mul_pos hh0_pos hsin0_pos)]
  have hraan0 : raan caseEInitialPos caseEInitialVel = 0 := by
    rw [raan_def]; dsimp only; rw [inner_unitX_left, norm_unitX, one_mul, hn0_norm, hn0_vec]
    simp only [PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one, mul_one, mul_zero,
      lt_self_iff_false, ↓reduceIte, div_self (mul_pos hh0_pos hsin0_pos).ne', Real.arccos_one]
  have hargp0 : argOfPeriapsis earthMu caseEInitialPos caseEInitialVel = 0 := by
    rw [argOfPeriapsis_def]; dsimp only
    rw [hn0_norm, ← eccentricityMag_def, he0_mag, hn0_vec, he0_vec, inner_vec3_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one, unitX_apply_two,
      mul_one, mul_zero, add_zero, lt_self_iff_false, ↓reduceIte]
    have he0_pos : 0 < benchmarkInitialEccentricity .caseE := by
      norm_num [benchmarkInitialEccentricity]
    rw [div_self (mul_pos (mul_pos hh0_pos hsin0_pos) he0_pos).ne', Real.arccos_one]
  exact ⟨hh0_mag, he0_mag, hi0_eq, hraan0, hargp0⟩

/-! ### Coercive Lower Bounds and End-to-End Case E Closed-Loop Theorem -/

/-- Explicit coercive quadratic-form lower bounds on `caseERun5K1` and `caseERun5K2`. -/
theorem le_dotProduct_caseERun5K1 (x : Fin 6 → ℝ) :
    (65225 / 10000 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ caseERun5K1 *ᵥ x := by
  rw [caseERun5K1_def, diagonalWeightMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_six,
    show (5 : Fin 6) = (4 : Fin 5).succ from rfl, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have hdiff : x 0 * (6.5225 * x 0) + x 1 * (98.1494 * x 1) + x 2 * (8.9658 * x 2) +
      x 3 * (10.2037 * x 3) + x 4 * (97.3815 * x 4) +
      x (4 : Fin 5).succ * (20.7142 * x (4 : Fin 5).succ) -
      (65225 / 10000 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 +
        x (4 : Fin 5).succ * x (4 : Fin 5).succ) =
    (916269 / 10000) * x 1 ^ 2 + (24433 / 10000) * x 2 ^ 2 + (36812 / 10000) * x 3 ^ 2 +
      (908590 / 10000) * x 4 ^ 2 + (141917 / 10000) * x (4 : Fin 5).succ ^ 2 := by ring
  linarith [show 0 ≤ (916269 / 10000 : ℝ) * x 1 ^ 2 + (24433 / 10000) * x 2 ^ 2 +
    (36812 / 10000) * x 3 ^ 2 + (908590 / 10000) * x 4 ^ 2 +
    (141917 / 10000) * x (4 : Fin 5).succ ^ 2 by positivity]

/-- Explicit 20-term sum-of-squares coercive lower bound $1.8653\,(\bm{x}^\top \bm{x}) \le
\bm{x}^\top \bm{K}_2 \bm{x}$ for `caseERun5K2`. -/
theorem le_dotProduct_caseERun5K2 (x : Fin 6 → ℝ) :
    (18653 / 10000 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ caseERun5K2 *ᵥ x := by
  let sos : ℝ := (69630 / 10000) * x 0 ^ 2 + (921818 / 40000) * x 1 ^ 2 +
    (89747 / 40000) * x 3 ^ 2 + (533647 / 10000) * x 4 ^ 2 + (522458 / 10000) * x 5 ^ 2 +
    (175941 / 40000) * (2 * x 0 + 2 * x 1) ^ 2 + (20538 / 120000) * (6 * x 0 - 2 * x 2) ^ 2 +
    (33242 / 80000) * (4 * x 0 - 2 * x 3) ^ 2 + (1723 / 20000) * (x 0 + 2 * x 4) ^ 2 +
    (3125 / 20000) * (x 0 - 2 * x 5) ^ 2 + (37857 / 120000) * (6 * x 1 - 2 * x 2) ^ 2 +
    (69744 / 80000) * (4 * x 1 - 2 * x 3) ^ 2 + (1840 / 20000) * (x 1 + 2 * x 4) ^ 2 +
    (5589 / 20000) * (x 1 - 2 * x 5) ^ 2 + (5193 / 240000) * (4 * x 2 + 6 * x 3) ^ 2 +
    (29905 / 60000) * (x 2 + 6 * x 4) ^ 2 + (2195 / 60000) * (x 2 + 6 * x 5) ^ 2 +
    (4138 / 40000) * (x 3 + 4 * x 4) ^ 2 + (56421 / 40000) * (x 3 - 4 * x 5) ^ 2 +
    (15671 / 10000) * (x 4 + x 5) ^ 2
  have hsos_nonneg : 0 ≤ sos := by dsimp only [sos]; positivity
  have hid : x ⬝ᵥ caseERun5K2 *ᵥ x - (18653 / 10000 : ℝ) * (x ⬝ᵥ x) = sos := by
    rw [caseERun5K2_def]; simp only [sos, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.of_apply, show (5 : Fin 6) = (4 : Fin 5).succ from rfl, Matrix.cons_val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; ring
  linarith

/-- `quadraticCLF caseERun5K2` belongs to `fullCLFFamily 6 \ diagonalCLFFamily 6`. -/
theorem quadraticCLF_caseERun5K2_mem_sdiff :
    quadraticCLF caseERun5K2 ∈ fullCLFFamily 6 \ diagonalCLFFamily 6 := by
  refine ⟨by rw [fullCLFFamily_eq_posDef_quadraticCLFs]; exact ⟨caseERun5K2, posDef_caseERun5K2,
    rfl⟩, ?_⟩
  rw [mem_diagonalCLFFamily_iff]; rintro ⟨k, hk, hV⟩
  exact caseERun5K2_not_mem_diagonalPosDefFamily (mem_diagonalPosDefFamily_iff.mpr
    ⟨k, hk, eq_of_isSymm_of_quadraticCLF_eq isSymm_caseERun5K2 (isSymm_diagonalWeightMatrix k) hV⟩)

private lemma caseEInitial_velocityGrad_apply_two (K : Matrix (Fin 6) (Fin 6) ℝ) :
    let w := errorVecE caseETargetH caseETargetE earthMu caseEInitialPos caseEInitialVel
    let z := K *ᵥ w
    (transferCLFEVelocityGrad K caseETargetH caseETargetE earthMu
      caseEInitialPos caseEInitialVel) 2 = -caseEInitialPeriapsisRadius * z 1 +
        (2 * caseEInitialPeriapsisRadius * caseEInitialVel 2 / earthMu) * z 3 := by
  intro w z; obtain ⟨_, _, hrv, _, _⟩ := caseEInitial_state_facts
  let zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  let ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  have hzer0 : inner ℝ ze caseEInitialPos = z 3 * caseEInitialPeriapsisRadius := by
    rw [inner_vec3_eq, caseEInitialPos_def]
    simp only [PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one, unitX_apply_two]
    change z 3 * (caseEInitialPeriapsisRadius * 1) + z 4 * (caseEInitialPeriapsisRadius * 0) +
      z 5 * (caseEInitialPeriapsisRadius * 0) = _; ring
  have hdef : transferCLFEVelocityGrad K caseETargetH caseETargetE earthMu
      caseEInitialPos caseEInitialVel = euclidCross zh caseEInitialPos +
        (1 / earthMu) • ((2 * inner ℝ ze caseEInitialPos) • caseEInitialVel -
          inner ℝ ze caseEInitialVel • caseEInitialPos -
          inner ℝ caseEInitialPos caseEInitialVel • ze) := by rw [transferCLFEVelocityGrad_def]
  rw [hdef, hrv, zero_smul, sub_zero, hzer0]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclidCross_apply_two,
    caseEInitialPos_def, unitX_apply_zero, unitX_apply_one, unitX_apply_two]
  change z 0 * (caseEInitialPeriapsisRadius * 0) - z 1 * (caseEInitialPeriapsisRadius * 1) +
    1 / earthMu * (2 * (z 3 * caseEInitialPeriapsisRadius) * caseEInitialVel 2 -
      inner ℝ ze caseEInitialVel * (caseEInitialPeriapsisRadius * 0)) = _; ring

private lemma sqrt_open_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 < x) (hhi : x < b ^ 2) : a < √x ∧ √x < b := by
  have hx : 0 ≤ x := (sq_nonneg a).trans hlo.le
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx
  exact ⟨by nlinarith [Real.sqrt_nonneg x], by nlinarith [Real.sqrt_nonneg x]⟩

private lemma caseEInitial_errorVecE_bounds :
    let w := errorVecE caseETargetH caseETargetE earthMu caseEInitialPos caseEInitialVel
    w 0 = 0 ∧ -74000 < w 1 ∧ w 1 < -58000 ∧ 0 < w 2 ∧ w 2 < 105000 ∧ w 3 = 0.725 ∧
      |w 4| ≤ 1 ∧ |w 5| ≤ 1 ∧ 0 < caseEInitialVel 2 ∧ caseEInitialVel 2 < 1 := by
  intro w; obtain ⟨hrp_val, hvp_pos, _, hh0_vec, he0_vec⟩ := caseEInitial_state_facts
  have hvp_lt : caseEInitialPeriapsisSpeed < 11 := by
    rw [caseEInitialPeriapsisSpeed_def, earthMu_def, hrp_val]
    exact (sqrt_open_bounds (by norm_num) (by norm_num)
      (by norm_num [benchmarkInitialEccentricity] : (10 : ℝ) ^ 2 < _)
      (by norm_num [benchmarkInitialEccentricity] : _ < (11 : ℝ) ^ 2)).2
  have hh0_bounds : 68000 < benchmarkInitialAngularMomentum .caseE ∧
      benchmarkInitialAngularMomentum .caseE < 68100 := by
    rw [benchmarkInitialAngularMomentum_def, targetAngularMomentumOfSemiMajorEcc_def,
      show (benchmarkParams .caseE).mu = earthMu from caseEParams_mu, earthMu_def]
    exact sqrt_open_bounds (by norm_num) (by norm_num)
      (by norm_num [benchmarkInitialSemiMajorAxis, benchmarkInitialEccentricity])
      (by norm_num [benchmarkInitialSemiMajorAxis, benchmarkInitialEccentricity])
  have hhT_bounds : 73300 < benchmarkTargetAngularMomentum .caseE ∧
      benchmarkTargetAngularMomentum .caseE < 73400 := by
    rw [benchmarkTargetAngularMomentum_def, targetAngularMomentumOfSemiMajorEcc_def,
      show (benchmarkParams .caseE).mu = earthMu from caseEParams_mu, earthMu_def]
    exact sqrt_open_bounds (by norm_num) (by norm_num)
      (by norm_num [benchmarkTargetSemiMajorAxis, benchmarkTargetEccentricity])
      (by norm_num [benchmarkTargetSemiMajorAxis, benchmarkTargetEccentricity])
  have hi0_pos : 0 < degToRad 0.06 := by rw [degToRad_def]; positivity
  have hsin0_pos := Real.sin_pos_of_pos_of_lt_pi hi0_pos
    (by rw [degToRad_def]; linarith [Real.pi_pos])
  have hsin0_lt : Real.sin (degToRad 0.06) < 1 / 500 :=
    (Real.sin_lt hi0_pos).trans (by rw [degToRad_def]; linarith [Real.pi_lt_four])
  have hcos0_gt : 1 / 2 < Real.cos (degToRad 0.06) := by
    have hanti := Real.strictAntiOn_cos ⟨hi0_pos.le, by rw [degToRad_def]; linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by rw [degToRad_def]; linarith [Real.pi_pos] : degToRad 0.06 < Real.pi / 3)
    rwa [Real.cos_pi_div_three] at hanti
  have hcos0_le := Real.cos_le_one (degToRad 0.06)
  have hsin116_gt : 4 / 5 < Real.sin (degToRad 116) := by
    rw [show degToRad 116 = Real.pi - 16 * Real.pi / 45 by rw [degToRad_def]; ring, Real.sin_pi_sub]
    have hmono := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 3 < 16 * Real.pi / 45)
    rw [Real.sin_pi_div_three] at hmono
    have hs3 : (8 / 5 : ℝ) < √3 := (sqrt_open_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (3 : ℝ) < 2 ^ 2)).1
    linarith
  have hsin116_le := Real.sin_le_one (degToRad 116)
  have hcos116_bounds : -1 / 2 < Real.cos (degToRad 116) ∧ Real.cos (degToRad 116) < 0 := by
    have ha1 := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by rw [degToRad_def]; positivity, by rw [degToRad_def]; linarith [Real.pi_pos]⟩
      (by rw [degToRad_def]; linarith [Real.pi_pos] : Real.pi / 2 < degToRad 116)
    have ha2 := Real.strictAntiOn_cos
      ⟨by rw [degToRad_def]; positivity, by rw [degToRad_def]; linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by rw [degToRad_def]; linarith [Real.pi_pos] : degToRad 116 < 2 * Real.pi / 3)
    rw [Real.cos_pi_div_two] at ha1
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at ha2
    exact ⟨by linarith, ha1⟩
  have hw0 : w 0 = 0 := (errorVecE_castAdd _ _ _ _ _ 0).trans (by simp [hh0_vec, caseETargetH_def])
  have hw1 : w 1 = -(benchmarkInitialAngularMomentum .caseE * Real.sin (degToRad 0.06)) -
      benchmarkTargetAngularMomentum .caseE * Real.sin (degToRad 116) :=
    (errorVecE_castAdd _ _ _ _ _ 1).trans (by simp [hh0_vec, caseETargetH_def])
  have hw2 : w 2 = benchmarkInitialAngularMomentum .caseE * Real.cos (degToRad 0.06) -
      benchmarkTargetAngularMomentum .caseE * Real.cos (degToRad 116) :=
    (errorVecE_castAdd _ _ _ _ _ 2).trans (by simp [hh0_vec, caseETargetH_def])
  have hw3 : w 3 = 0.725 := (errorVecE_natAdd _ _ _ _ _ 0).trans
    (by simp [he0_vec, caseETargetE_def, benchmarkInitialEccentricity])
  have hw4 : |w 4| ≤ 1 := by
    have heq : w 4 = -(0.7 * Real.cos (degToRad 116)) :=
      (errorVecE_natAdd _ _ _ _ _ 1).trans (by simp [he0_vec, caseETargetE_def])
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [Real.abs_cos_le_one (degToRad 116)]
  have hw5 : |w 5| ≤ 1 := by
    have heq : w 5 = 0.7 * Real.sin (degToRad 116) :=
      (errorVecE_natAdd _ _ _ _ _ 2).trans (by simp [he0_vec, caseETargetE_def])
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [Real.abs_sin_le_one (degToRad 116)]
  have hv2 : caseEInitialVel 2 = caseEInitialPeriapsisSpeed * Real.sin (degToRad 0.06) := by
    rw [caseEInitialVel_def]; simp
  exact ⟨hw0, by rw [hw1]; nlinarith, by rw [hw1]; nlinarith, by rw [hw2]; nlinarith,
    by rw [hw2]; nlinarith, hw3, hw4, hw5, by rw [hv2]; exact mul_pos hvp_pos hsin0_pos,
    by rw [hv2]; nlinarith⟩

/-- Unconditional end-to-end closed-loop synthesis theorem for Case E on the exact initial periapsis
state `(caseEInitialPos, caseEInitialVel, benchmarkInitialMass .caseE)` and target orbit
`(caseETargetH, caseETargetE)` across both reported $6 \times 6$ weighting matrices
$\bm{K} \in \{\bm{K}_1, \bm{K}_2\}$. -/
theorem caseEEndToEndClosedLoopTheorem :
    ∀ K ∈ ({caseERun5K1, caseERun5K2} : Set (Matrix (Fin 6) (Fin 6) ℝ)),
      ∃ (r v : ℝ → Vec3) (m : ℝ → ℝ) (α : ℝ → Vec3),
        r 0 = caseEInitialPos ∧ v 0 = caseEInitialVel ∧
        m 0 = benchmarkInitialMass .caseE ∧ r 0 ≠ 0 ∧
        SatisfiesEOM caseEParams r v m α 0 ∧ IsUnitSteering (α 0) ∧
        α 0 = optimalSteeringVec (transferCLFEVelocityGrad K
          caseETargetH caseETargetE caseEParams.mu (r 0) (v 0)) ∧
        0 < transferCLFE K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0) ∧
        deriv (fun s ↦ transferCLFE K caseETargetH caseETargetE
          caseEParams.mu (r s) (v s)) 0 < 0 ∧
        (∀ β : Vec3, IsUnitSteering β → β ≠ α 0 →
          clfTimeDerivExpr caseEParams (r 0) (v 0) (m 0)
            (transferCLFEPositionGrad K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0))
            (transferCLFEVelocityGrad K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0))
            (α 0) <
          clfTimeDerivExpr caseEParams (r 0) (v 0) (m 0)
            (transferCLFEPositionGrad K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0))
            (transferCLFEVelocityGrad K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0))
            β) := by
  have hE : caseEParams.IsPhysical := benchmarkParams_isPhysical .caseE
  have hmuE : caseEParams.mu = earthMu := caseEParams_mu
  obtain ⟨hrp_val, _, _, _, _⟩ := caseEInitial_state_facts
  have hr0_ne : caseEInitialPos ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : Vec3 ↦ u 0) h0
    simp [caseEInitialPos_def, hrp_val] at h; norm_num at h
  obtain ⟨hw0, hw1_lo, hw1_hi, hw2_lo, hw2_hi, hw3, hw4, hw5, hv2_pos, hv2_lt⟩ :=
    caseEInitial_errorVecE_bounds
  set w0 := errorVecE caseETargetH caseETargetE earthMu caseEInitialPos caseEInitialVel
  have hw0_ne : w0 ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; rw [Pi.zero_apply] at h1; linarith
  intro K hK_mem
  have hK_cases : K = caseERun5K1 ∨ K = caseERun5K2 := by simpa using hK_mem
  have hK_posDef : K.PosDef := by
    rcases hK_cases with rfl | rfl; · exact posDef_caseERun5K1
    · exact posDef_caseERun5K2
  have hK_symm : K.IsSymm := hK_posDef.isHermitian.isSymm
  have hgv_ne : transferCLFEVelocityGrad K caseETargetH caseETargetE
      caseEParams.mu caseEInitialPos caseEInitialVel ≠ 0 := by
    intro h0; set z := K *ᵥ w0
    have h2 : -caseEInitialPeriapsisRadius * z 1 +
        (2 * caseEInitialPeriapsisRadius * caseEInitialVel 2 / earthMu) * z 3 = 0 := by
      have h0_2 := congrArg (fun u : Vec3 ↦ u 2) h0
      rwa [hmuE, caseEInitial_velocityGrad_apply_two K, PiLp.zero_apply] at h0_2
    rw [hrp_val, earthMu_def] at h2
    rcases abs_le.mp hw4 with ⟨hw4_lo, hw4_hi⟩; rcases abs_le.mp hw5 with ⟨hw5_lo, hw5_hi⟩
    let c : ℝ := 2 * 6739.1225 * caseEInitialVel 2 / 398600.49
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hc_lt : c < 1 := by dsimp [c]; rw [div_lt_one (by norm_num)]; linarith
    change -6739.1225 * z 1 + c * z 3 = 0 at h2
    rcases hK_cases with rfl | rfl
    · have hz1 : z 1 = 98.1494 * w0 1 := by
        dsimp [z]; rw [caseERun5K1_def, diagonalWeightMatrix_def, Matrix.mulVec_diagonal]; rfl
      have hz3 : z 3 = 10.2037 * w0 3 := by
        dsimp [z]; rw [caseERun5K1_def, diagonalWeightMatrix_def, Matrix.mulVec_diagonal]; rfl
      linarith [show 0 < -6739.1225 * z 1 by rw [hz1]; linarith,
        show 0 < c * z 3 by rw [hz3, hw3]; positivity]
    · have hz1 : z 1 = 17.5941 * w0 0 + 68.1822 * w0 1 + -3.7857 * w0 2 +
          -6.9744 * w0 3 + 0.1840 * w0 4 + -0.5589 * w0 5 := by
        dsimp [z]; rw [caseERun5K2_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          Matrix.of_apply, show (5 : Fin 6) = (4 : Fin 5).succ from rfl, Matrix.cons_val_succ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hz3 : z 3 = -3.3242 * w0 0 + -6.9744 * w0 1 + 0.5193 * w0 2 +
          11.5512 * w0 3 + 0.4138 * w0 4 + -5.6421 * w0 5 := by
        dsimp [z]; rw [caseERun5K2_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          Matrix.of_apply, show (5 : Fin 6) = (4 : Fin 5).succ from rfl, Matrix.cons_val_succ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hz1_hi : z 1 < -3900000 := by rw [hz1, hw0, hw3]; linarith
      have hz3_lo : -700000 < z 3 := by rw [hz3, hw0, hw3]; linarith
      nlinarith [show 20000000000 < -6739.1225 * z 1 by linarith]
  let gv0 := transferCLFEVelocityGrad K caseETargetH caseETargetE
    caseEParams.mu caseEInitialPos caseEInitialVel
  let α : ℝ → Vec3 := fun _ ↦ optimalSteeringVec gv0
  let m0 : ℝ := benchmarkInitialMass .caseE
  obtain ⟨hr_at0, hv_at0, hm_at0, heom⟩ := osculatingQuadratic_satisfiesEOM
    caseEParams caseEInitialPos caseEInitialVel (optimalSteeringVec gv0) m0 0 (α := α) rfl
  set r : ℝ → Vec3 := fun s ↦ caseEInitialPos + (s - 0) • caseEInitialVel +
    ((1 / 2 : ℝ) * (s - 0) ^ 2) •
      velocityAccel caseEParams caseEInitialPos m0 (optimalSteeringVec gv0)
  set v : ℝ → Vec3 := fun s ↦ caseEInitialVel +
    (s - 0) • velocityAccel caseEParams caseEInitialPos m0 (optimalSteeringVec gv0)
  set m : ℝ → ℝ := fun s ↦ m0 + (s - 0) * massRate caseEParams
  have hunit : IsUnitSteering (α 0) := isUnitSteering_optimalSteeringVec hgv_ne
  have hopt_eq : α 0 = optimalSteeringVec (transferCLFEVelocityGrad K
      caseETargetH caseETargetE caseEParams.mu (r 0) (v 0)) := by simp [α, gv0, hr_at0, hv_at0]
  have hV_pos : 0 < transferCLFE K caseETargetH caseETargetE caseEParams.mu (r 0) (v 0) := by
    rw [hr_at0, hv_at0, hmuE, transferCLFE_def]; exact quadraticCLF_pos_of_ne_zero hK_posDef hw0_ne
  have hm_pos : 0 < m 0 := by rw [hm_at0]; exact benchmarkInitialMass_pos .caseE
  have hV_deriv_neg : deriv (fun s ↦ transferCLFE K caseETargetH caseETargetE
      caseEParams.mu (r s) (v s)) 0 < 0 :=
    deriv_transferCLFE_optimalSteering_neg hE hK_symm heom (by rwa [hr_at0]) hm_pos
      (by rwa [hr_at0, hv_at0]) hopt_eq
  refine ⟨r, v, m, α, hr_at0, hv_at0, hm_at0, by rwa [hr_at0], heom, hunit, hopt_eq,
    hV_pos, hV_deriv_neg, fun β hβ_unit hβ_ne ↦ ?_⟩
  rw [hr_at0, hv_at0]
  refine lt_of_le_of_ne (clfTimeDerivExpr_optimalSteeringVec_le hE.tMax_pos.le hm_pos
    caseEInitialPos caseEInitialVel _ gv0 hβ_unit) fun heq ↦ hβ_ne ?_
  exact (clfTimeDerivExpr_eq_min_iff_eq_optimalSteeringVec hE.tMax_pos hm_pos
    caseEInitialPos caseEInitialVel _ hgv_ne hβ_unit).mp heq.symm

end Papers.arxiv_2408_14412
