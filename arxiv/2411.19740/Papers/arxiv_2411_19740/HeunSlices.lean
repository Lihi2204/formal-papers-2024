module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_19740.ConfluentHeun
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.KerrTeukolsky
public import Papers.arxiv_2411_19740.TeukolskyTables

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Heun Slices: Spacetime Folia, Null Tetrads, Penrose Asymptotics, and Mean Curvature

Formalization of Section 4.3 (`HypHeunC.tex` `L1030–L1231`, Figure 2) of Minucci and Panosso
Macedo (2024, `arXiv:2411.19740v1`): Table 3 coefficients, constraints, `s`-homotopic radial
factor, regularized null tetrads, horizon generators, Carter–Penrose asymptotics, inverse time
norm `g^{t̃ t̃}`, conformal norm `Ñ`, extrinsic mean curvature `K`, and source discrepancies.
-/

public section
open Filter Set Matrix
open scoped Topology
namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin4_ext {f g : Fin 4 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by ext i; fin_cases i <;> assumption
private lemma kerrRadialSigma_pos {a r θ : ℝ} (hr : r ≠ 0) : 0 < kerrRadialSigma a r θ := by
  rw [kerrRadialSigma_apply]; positivity
private lemma heunConfig_bools :
    (HeunConfig.mmp.isMuCPlus = false ∧ HeunConfig.mmp.isMuHPlus = false ∧
      HeunConfig.mmp.isNuPlus = true) ∧
    (HeunConfig.ppm.isMuCPlus = true ∧ HeunConfig.ppm.isMuHPlus = true ∧
      HeunConfig.ppm.isNuPlus = false) ∧
    (HeunConfig.mmm.isMuCPlus = false ∧ HeunConfig.mmm.isMuHPlus = false ∧
      HeunConfig.mmm.isNuPlus = false) ∧
    (HeunConfig.ppp.isMuCPlus = true ∧ HeunConfig.ppp.isMuHPlus = true ∧
      HeunConfig.ppp.isNuPlus = true) ∧
    (HeunConfig.mpp.isMuCPlus = false ∧ HeunConfig.mpp.isMuHPlus = true ∧
      HeunConfig.mpp.isNuPlus = true) ∧
    (HeunConfig.pmm.isMuCPlus = true ∧ HeunConfig.pmm.isMuHPlus = false ∧
      HeunConfig.pmm.isNuPlus = false) ∧
    (HeunConfig.mpm.isMuCPlus = false ∧ HeunConfig.mpm.isMuHPlus = true ∧
      HeunConfig.mpm.isNuPlus = false) ∧
    (HeunConfig.pmp.isMuCPlus = true ∧ HeunConfig.pmp.isMuHPlus = false ∧
      HeunConfig.pmp.isNuPlus = true) := by
  decide

/-! ### Table 3 Slice Parameters, Constraints, and `s`-Homotopic Transformation -/

/-- Parameter tuple `(a_∞, b_∞, b_h, b_c, c_∞, c_h, c_c, d_h, d_c)` (Table 3). -/
@[ext] structure HeunSliceParams where
  /-- Asymptotic linear coefficient `a_∞` in `h(r)`. -/ aInf : ℝ
  /-- Logarithmic asymptotic coefficient `b_∞` in `h(r)`. -/ bInf : ℝ
  /-- Event-horizon logarithmic coefficient `b_h` in `h(r)`. -/ bh : ℝ
  /-- Cauchy-horizon logarithmic coefficient `b_c` in `h(r)`. -/ bc : ℝ
  /-- Logarithmic asymptotic coefficient `c_∞` in `ξ(r)`. -/ cInf : ℝ
  /-- Event-horizon logarithmic coefficient `c_h` in `ξ(r)`. -/ ch : ℝ
  /-- Cauchy-horizon logarithmic coefficient `c_c` in `ξ(r)`. -/ cc : ℝ
  /-- Event-horizon boost exponent `d_h` in `ζ(r)`. -/ dh : ℕ
  /-- Cauchy-horizon boost exponent `d_c` in `ζ(r)`. -/ dc : ℕ

/-- Table 3 coefficients (`L1087–L1108`) across all eight configurations `cfg : HeunConfig`. -/
noncomputable def table3SliceParams (cfg : HeunConfig) (M a : ℝ) : HeunSliceParams :=
  let rh := outerHorizonRadius M a; let kh := outerSurfaceGravity M a
  let Omh := horizonAngularVelocity M a
  match cfg with
  | .mmp => ⟨-1, -1, -1, -1, 0, -1, -1, 0, 0⟩ | .ppm => ⟨1, 1, 1, 1, 0, 1, 1, 1, 1⟩
  | .mmm => ⟨1, -1, -1, -1, 0, -1, -1, 0, 0⟩ | .ppp => ⟨-1, 1, 1, 1, 0, 1, 1, 1, 1⟩
  | .mpp => ⟨-1, (2 * rh * kh)⁻¹, 1, -1, Omh / kh, 1, -1, 1, 0⟩
  | .pmm => ⟨1, -(2 * rh * kh)⁻¹, -1, 1, -Omh / kh, -1, 1, 0, 1⟩
  | .mpm => ⟨1, (2 * rh * kh)⁻¹, 1, -1, Omh / kh, 1, -1, 1, 0⟩
  | .pmp => ⟨-1, -(2 * rh * kh)⁻¹, -1, 1, -Omh / kh, -1, 1, 0, 1⟩

@[simp, grind =] theorem table3SliceParams_aInf (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).aInf = if c.isNuPlus then -1 else 1 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_bh (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).bh = if c.isMuHPlus then 1 else -1 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_bc (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).bc = if c.isMuCPlus then 1 else -1 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_ch (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).ch = if c.isMuHPlus then 1 else -1 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_cc (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).cc = if c.isMuCPlus then 1 else -1 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_dh (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).dh = if c.isMuHPlus then 1 else 0 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_dc (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).dc = if c.isMuCPlus then 1 else 0 := by cases c <;> rfl
@[simp, grind =] theorem table3SliceParams_bInf (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).bInf = (if c.isMuHPlus then (1 : ℝ) else -1) *
      (if c.isMuCPlus = c.isMuHPlus then 1
      else (2 * outerHorizonRadius M a * outerSurfaceGravity M a)⁻¹) := by
  cases c <;> simp only [table3SliceParams, heunConfig_bools, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, mul_one, one_mul, neg_mul]
@[simp, grind =] theorem table3SliceParams_cInf (c : HeunConfig) (M a : ℝ) :
    (table3SliceParams c M a).cInf = (if c.isMuHPlus then (1 : ℝ) else -1) *
      (if c.isMuCPlus = c.isMuHPlus then 0 else horizonAngularVelocity M a /
        outerSurfaceGravity M a) := by
  cases c <;> simp only [table3SliceParams, heunConfig_bools, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, mul_zero, one_mul, neg_mul] <;> ring

private lemma kerr_real_rates_setup {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    0 < rh ∧ κ ≠ 0 ∧ 0 < 1 - κ ^ 2 ∧ 0 < 1 + κ ^ 2 ∧ a = κ * rh ∧ 2 * M = rh * (1 + κ ^ 2) ∧
      innerHorizonRadius M a = rh * κ ^ 2 ∧
      innerAngularVelocity M a = 1 / (rh * κ * (1 + κ ^ 2)) ∧
      horizonAngularVelocity M a = κ / (rh * (1 + κ ^ 2)) ∧
      innerSurfaceGravity M a = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)) ∧
      outerSurfaceGravity M a = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)) := by
  intro rh κ; have hrh := outerHorizonRadius_pos hM a
  have hlt := ha.trans (mass_lt_outerHorizonRadius hM ha); rw [← abs_of_pos hrh] at hlt
  have hκ2 : κ ^ 2 < 1 := by
    rw [show κ = a / rh from rfl, div_pow]
    exact (div_lt_one (sq_pos_of_ne_zero hrh.ne')).mpr (sq_lt_sq.mpr hlt)
  exact ⟨hrh, div_ne_zero ha0 hrh.ne', sub_pos.mpr hκ2, by positivity,
    by rw [show κ = a / rh from rfl, div_mul_cancel₀ _ hrh.ne'], two_mul_mass_eq hM ha,
    innerHorizonRadius_eq_kappa_sq hM ha, innerAngularVelocity_eq_kappa hM ha ha0,
    horizonAngularVelocity_eq_kappa hM ha, (innerSurfaceGravity_eq_kappa hM ha ha0).2,
    (outerSurfaceGravity_eq_kappa hM ha).2⟩

/-- Table 3 constraint equations (`eq:constraint_coeff`, `L1074`) for all `cfg : HeunConfig`. -/
theorem table3_constraints (cfg : HeunConfig) {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) :
    let p := table3SliceParams cfg M a; let kh := outerSurfaceGravity M a
    let kc := innerSurfaceGravity M a; let Omh := horizonAngularVelocity M a
    let Omc := innerAngularVelocity M a
    2 * M * p.bInf = p.bh / (2 * kh) + p.bc / (2 * kc) ∧
      p.cInf = p.ch * Omh / (2 * kh) + p.cc * Omc / (2 * kc) := by
  intro p kh kc Omh Omc; set rh := outerHorizonRadius M a
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, _, hoc, hoh, hkc, hkh⟩ := kerr_real_rates_setup hM ha ha0
  have h4 : 1 / (2 * kh) + 1 / (2 * kc) = 2 * M ∧
      1 / (2 * kh) - 1 / (2 * kc) = 2 * M * (2 * rh * kh)⁻¹ ∧ Omh / (2 * kh) + Omc / (2 * kc)
      = 0 ∧ Omh / (2 * kh) - Omc / (2 * kc) = Omh / kh := by
    dsimp only [kh, kc, Omh, Omc, rh]; rw [h2M, hkh, hkc, hoh, hoc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring)
  dsimp only [p, kh, kc, Omh, Omc, rh] at h4 ⊢
  cases hH : cfg.isMuHPlus <;> cases hC : cfg.isMuCPlus <;> simp only [table3SliceParams_bInf,
    table3SliceParams_cInf, table3SliceParams_bh, table3SliceParams_bc, table3SliceParams_ch,
    table3SliceParams_cc, hH, hC, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_one,
    mul_zero, neg_mul, one_mul]
  · exact ⟨by linear_combination h4.1, by linear_combination h4.2.2.1⟩
  · exact ⟨by linear_combination h4.2.1, by linear_combination h4.2.2.2⟩
  · exact ⟨by linear_combination -h4.2.1, by linear_combination -h4.2.2.2⟩
  · exact ⟨by linear_combination -h4.1, by linear_combination -h4.2.2.1⟩

/-- Height function `h(r)` for a Heun slice (`eq:Height_HeunSlices`, `L1066`). -/
noncomputable def heunSliceHeight (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let p := table3SliceParams cfg M a; let rh := outerHorizonRadius M a
  p.aInf * r + 2 * M * p.bInf * Real.log (r / rh) + p.bh / (2 * outerSurfaceGravity M a)
    * Real.log (1 - rh / r) + p.bc / (2 * innerSurfaceGravity M a) *
      Real.log (1 - innerHorizonRadius M a / r)
theorem heunSliceHeight_def (cfg : HeunConfig) (M a : ℝ) : heunSliceHeight cfg M a = fun r ↦
    let p := table3SliceParams cfg M a; let rh := outerHorizonRadius M a
    p.aInf * r + 2 * M * p.bInf * Real.log (r / rh) + p.bh / (2 * outerSurfaceGravity M a)
      * Real.log (1 - rh / r) + p.bc / (2 * innerSurfaceGravity M a) *
        Real.log (1 - innerHorizonRadius M a / r) := by unfold heunSliceHeight; rfl
@[simp, grind =] theorem heunSliceHeight_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSliceHeight cfg M a r = let p := table3SliceParams cfg M a
      let rh := outerHorizonRadius M a
      p.aInf * r + 2 * M * p.bInf * Real.log (r / rh) + p.bh / (2 * outerSurfaceGravity M a)
        * Real.log (1 - rh / r) + p.bc / (2 * innerSurfaceGravity M a) *
          Real.log (1 - innerHorizonRadius M a / r) := by unfold heunSliceHeight; rfl

/-- Azimuthal phase function `ξ(r)` for a Heun slice (`L1067`). -/
noncomputable def heunSliceXi (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let p := table3SliceParams cfg M a; let rh := outerHorizonRadius M a
  p.cInf * Real.log (r / rh) + (p.ch * horizonAngularVelocity M a /
      (2 * outerSurfaceGravity M a)) * Real.log (1 - rh / r) +
    (p.cc * innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) *
      Real.log (1 - innerHorizonRadius M a / r)
theorem heunSliceXi_def (cfg : HeunConfig) (M a : ℝ) : heunSliceXi cfg M a = fun r ↦
    let p := table3SliceParams cfg M a; let rh := outerHorizonRadius M a
    p.cInf * Real.log (r / rh) + (p.ch * horizonAngularVelocity M a /
        (2 * outerSurfaceGravity M a)) * Real.log (1 - rh / r) +
      (p.cc * innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) *
        Real.log (1 - innerHorizonRadius M a / r) := by unfold heunSliceXi; rfl
@[simp, grind =] theorem heunSliceXi_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSliceXi cfg M a r = let p := table3SliceParams cfg M a
      let rh := outerHorizonRadius M a
      p.cInf * Real.log (r / rh) + (p.ch * horizonAngularVelocity M a /
          (2 * outerSurfaceGravity M a)) * Real.log (1 - rh / r) +
        (p.cc * innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) *
          Real.log (1 - innerHorizonRadius M a / r) := by unfold heunSliceXi; rfl

/-- Boost factor `ζ(r) = (r - r_h)^{d_h} (r - r_c)^{d_c}` (`eq:boost_zeta`, `L1069`). -/
noncomputable def heunSliceZeta (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let p := table3SliceParams cfg M a
  (r - outerHorizonRadius M a) ^ p.dh * (r - innerHorizonRadius M a) ^ p.dc
theorem heunSliceZeta_def (cfg : HeunConfig) (M a : ℝ) : heunSliceZeta cfg M a = fun r ↦
    let p := table3SliceParams cfg M a; (r - outerHorizonRadius M a) ^ p.dh *
      (r - innerHorizonRadius M a) ^ p.dc := by unfold heunSliceZeta; rfl
@[simp, grind =] theorem heunSliceZeta_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSliceZeta cfg M a r = let p := table3SliceParams cfg M a
      (r - outerHorizonRadius M a) ^ p.dh *
        (r - innerHorizonRadius M a) ^ p.dc := by unfold heunSliceZeta; rfl

/-- Identification `h(r) = ∓ kerrPaperTortoise M a r` for `.mmp` and `.ppm` (`L1147`, `L1195`). -/
theorem heunSliceHeight_eq_tortoise_mmp_ppm (M a r : ℝ) :
    heunSliceHeight .mmp M a r = -kerrPaperTortoise M a r ∧
      heunSliceHeight .ppm M a r = kerrPaperTortoise M a r := by
  constructor <;>
    (simp only [heunSliceHeight_apply, kerrPaperTortoise_apply, table3SliceParams_aInf,
      table3SliceParams_bInf, table3SliceParams_bh, table3SliceParams_bc, heunConfig_bools,
      Bool.false_eq_true, ↓reduceIte]; ring)

/-- Identification `ξ(r) = ∓ kerrAngularPhase M a r` for `.mmp` and `.ppm` (`L1195`). -/
theorem heunSliceXi_eq_phase_mmp_ppm (M a r : ℝ) :
    heunSliceXi .mmp M a r = -kerrAngularPhase M a r ∧
      heunSliceXi .ppm M a r = kerrAngularPhase M a r := by
  constructor <;>
    (simp only [heunSliceXi_apply, kerrAngularPhase_apply, table3SliceParams_cInf,
      table3SliceParams_ch, table3SliceParams_cc, heunConfig_bools, Bool.false_eq_true, ↓reduceIte];
      ring)

/-- Exact derivative expression `h'(r)` obtained after applying `table3_constraints`. -/
noncomputable def heunSliceHDeriv (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let p := table3SliceParams cfg M a
  p.aInf + (p.bh / (2 * outerSurfaceGravity M a)) / (r - outerHorizonRadius M a) +
    (p.bc / (2 * innerSurfaceGravity M a)) / (r - innerHorizonRadius M a)
@[simp, grind =] theorem heunSliceHDeriv_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSliceHDeriv cfg M a r = let p := table3SliceParams cfg M a
      p.aInf + (p.bh / (2 * outerSurfaceGravity M a)) /
          (r - outerHorizonRadius M a) +
        (p.bc / (2 * innerSurfaceGravity M a)) / (r - innerHorizonRadius M a) := by
  unfold heunSliceHDeriv; rfl

/-- Exact derivative expression `ξ'(r)` obtained after applying `table3_constraints`. -/
noncomputable def heunSliceXiDeriv (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let p := table3SliceParams cfg M a
  (p.ch * horizonAngularVelocity M a / (2 * outerSurfaceGravity M a)) /
      (r - outerHorizonRadius M a) +
    (p.cc * innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) /
      (r - innerHorizonRadius M a)
@[simp, grind =] theorem heunSliceXiDeriv_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSliceXiDeriv cfg M a r = let p := table3SliceParams cfg M a
      (p.ch * horizonAngularVelocity M a / (2 * outerSurfaceGravity M a)) /
          (r - outerHorizonRadius M a) +
        (p.cc * innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) /
          (r - innerHorizonRadius M a) := by
  unfold heunSliceXiDeriv; rfl

private lemma hasDerivAt_log_combo {M a r aLin cLog ch cc : ℝ} (hM : 0 < M) (ha : |a| < M)
    (hr : outerHorizonRadius M a < r) (hcon : cLog = ch + cc) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    HasDerivAt (fun x : ℝ ↦ aLin * x + cLog * Real.log (x / rh) + ch * Real.log (1 - rh / x) +
        cc * Real.log (1 - rc / x)) (aLin + ch / (r - rh) + cc / (r - rc)) r := by
  intro rh rc; have hrh0 := outerHorizonRadius_pos hM a; have hr0 := hrh0.trans hr
  have hlog1 (c : ℝ) (hrc : r - c ≠ 0) :
      HasDerivAt (fun x : ℝ ↦ Real.log (1 - c / x)) (1 / (r - c) - 1 / r) r := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - c / x) (c / r ^ 2) r := by
      have hi : HasDerivAt (fun x : ℝ ↦ c / x) (-c / r ^ 2) r :=
        ((hasDerivAt_const r c).div (hasDerivAt_id' r) hr0.ne').congr_deriv
          (by field_simp [hr0.ne']; ring)
      exact ((hasDerivAt_const r (1 : ℝ)).sub hi).congr_deriv (by ring)
    refine (hd.log ?_).congr_deriv (by field_simp [hr0.ne', hrc]; ring)
    rw [show 1 - c / r = (r - c) / r by field_simp [hr0.ne']]; exact div_ne_zero hrc hr0.ne'
  have hld : HasDerivAt (fun x : ℝ ↦ Real.log (x / rh)) (1 / r) r :=
    (((hasDerivAt_id' r).div_const rh).log (div_ne_zero hr0.ne' hrh0.ne')).congr_deriv
      (by field_simp [hr0.ne', hrh0.ne']; exact mul_inv_cancel₀ hrh0.ne')
  refine (((((hasDerivAt_id' r).const_mul aLin).add (hld.const_mul cLog)).add
    ((hlog1 rh (sub_pos.mpr hr).ne').const_mul ch)).add ((hlog1 rc (sub_pos.mpr
      ((innerHorizonRadius_lt_outerHorizonRadius hM ha).trans hr)).ne').const_mul
      cc)).congr_deriv ?_; linear_combination (1 / r) * hcon

/-- Derivative of `heunSliceHeight` on `r > r_h`. -/
theorem hasDerivAt_heunSliceHeight (cfg : HeunConfig) {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    HasDerivAt (heunSliceHeight cfg M a) (heunSliceHDeriv cfg M a r) r := by
  rw [heunSliceHeight_def, heunSliceHDeriv_apply]
  exact hasDerivAt_log_combo hM ha hr (table3_constraints cfg hM ha ha0).1

/-- Derivative of `heunSliceXi` on `r > r_h`. -/
theorem hasDerivAt_heunSliceXi (cfg : HeunConfig) {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    HasDerivAt (heunSliceXi cfg M a) (heunSliceXiDeriv cfg M a r) r := by
  rw [heunSliceXi_def, heunSliceXiDeriv_apply]; simpa only [zero_mul, zero_add] using
    hasDerivAt_log_combo (aLin := 0) hM ha hr (table3_constraints cfg hM ha ha0).2

/-- Repaired radial gauge factor `Z~(r) = ζ(r)^{-s} exp(-i ω h(r)) exp(i m ξ(r))` (`L1059`). -/
noncomputable def heunSliceRadialFactor (cfg : HeunConfig) (M a s m : ℝ) (ω : ℂ) (r : ℝ) : ℂ :=
  ((heunSliceZeta cfg M a r : ℝ) : ℂ) ^ (-s : ℂ) * Complex.exp (-Complex.I * ω *
    heunSliceHeight cfg M a r) * Complex.exp (Complex.I * m * heunSliceXi cfg M a r)
theorem heunSliceRadialFactor_def (cfg : HeunConfig) (M a s m : ℝ) (ω : ℂ) :
    heunSliceRadialFactor cfg M a s m ω = fun r ↦ ((heunSliceZeta cfg M a r : ℝ) : ℂ) ^ (-s : ℂ) *
      Complex.exp (-Complex.I * ω * heunSliceHeight cfg M a r) *
      Complex.exp (Complex.I * m * heunSliceXi cfg M a r) := by
  unfold heunSliceRadialFactor; rfl
@[simp, grind =] theorem heunSliceRadialFactor_apply (cfg : HeunConfig) (M a s m : ℝ) (ω : ℂ)
    (r : ℝ) : heunSliceRadialFactor cfg M a s m ω r = ((heunSliceZeta cfg M a r : ℝ) : ℂ) ^
      (-s : ℂ) * Complex.exp (-Complex.I * ω * heunSliceHeight cfg M a r) *
      Complex.exp (Complex.I * m * heunSliceXi cfg M a r) := by
  unfold heunSliceRadialFactor; rfl

private lemma hasDerivAt_heunSliceZeta (cfg : HeunConfig) {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (hr : outerHorizonRadius M a < r) :
    let p := table3SliceParams cfg M a; let rh := outerHorizonRadius M a
    let rc := innerHorizonRadius M a
    0 < heunSliceZeta cfg M a r ∧ HasDerivAt (heunSliceZeta cfg M a)
      (heunSliceZeta cfg M a r * ((p.dh : ℝ) / (r - rh) + (p.dc : ℝ) / (r - rc))) r := by
  intro p rh rc; have hrh_pos : 0 < r - rh := sub_pos.mpr hr
  have hrc_pos := sub_pos.mpr ((innerHorizonRadius_lt_outerHorizonRadius hM ha).trans hr)
  refine ⟨by rw [heunSliceZeta_apply]; exact mul_pos (pow_pos hrh_pos _) (pow_pos hrc_pos _), ?_⟩
  have hsub (c : ℝ) (hc : r - c ≠ 0) {n : ℕ} (hn : n = 0 ∨ n = 1) :
      HasDerivAt (fun x : ℝ ↦ (x - c) ^ n) ((r - c) ^ n * ((n : ℝ) / (r - c))) r := by
    rcases hn with rfl | rfl <;> [simpa using hasDerivAt_const r (1 : ℝ);
      simpa [hc] using (hasDerivAt_id' r).sub_const c]
  have hdh : p.dh = 0 ∨ p.dh = 1 := by cases cfg.isMuHPlus <;> simp [p]
  have hdc : p.dc = 0 ∨ p.dc = 1 := by cases cfg.isMuCPlus <;> simp [p]
  rw [heunSliceZeta_def]; exact ((hsub rh hrh_pos.ne' hdh).mul
    (hsub rc hrc_pos.ne' hdc)).congr_deriv (by dsimp only [p, rh, rc]; ring)

/-- Exact `s`-homotopic logarithmic-derivative match for `heunSliceRadialFactor` on `r > r_h`. -/
theorem hasDerivAt_heunSliceRadialFactor (cfg : HeunConfig) {M a s m r : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) (ω : ℂ) (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let logDeriv : ℂ := heunNu rh κ ω cfg.isNuPlus / ((rh : ℂ) - rc) +
      heunMuC M a s m ω cfg.isMuCPlus / ((r : ℂ) - rc) +
      heunMuH M a s m ω cfg.isMuHPlus / ((r : ℂ) - rh)
    HasDerivAt (heunSliceRadialFactor cfg M a s m ω)
      (logDeriv * heunSliceRadialFactor cfg M a s m ω r) r := by
  intro rh rc κ logDeriv
  obtain ⟨hrh_pos, _, h1κ, _, _, _, hrc_eq, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  have hdiff_ne : (rh : ℂ) - rc ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (innerHorizonRadius_lt_outerHorizonRadius hM ha)).ne'
  obtain ⟨hζ_pos, hdζ⟩ := hasDerivAt_heunSliceZeta cfg hM ha hr
  have hd_rpowC : HasDerivAt (fun x : ℝ ↦ ((heunSliceZeta cfg M a x : ℝ) : ℂ) ^ (-s : ℂ))
      ((-s : ℂ) * ((heunSliceZeta cfg M a r : ℝ) : ℂ) ^ (-s : ℂ) *
        (((table3SliceParams cfg M a).dh : ℂ) / ((r : ℂ) - rh) +
          ((table3SliceParams cfg M a).dc : ℂ) / ((r : ℂ) - rc))) r := by
    have h := (Complex.hasStrictDerivAt_cpow_const (c := (-s : ℂ))
      (Or.inl hζ_pos : (heunSliceZeta cfg M a r : ℂ) ∈ Complex.slitPlane)).hasDerivAt.scomp
      r hdζ.ofReal_comp
    refine h.congr_deriv ?_
    have hzC : (heunSliceZeta cfg M a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ_pos.ne'
    have hpow : (heunSliceZeta cfg M a r : ℂ) ^ ((-s : ℂ) - 1) * heunSliceZeta cfg M a r =
        (heunSliceZeta cfg M a r : ℂ) ^ (-s : ℂ) := by
      conv_lhs => rhs; rw [← Complex.cpow_one (heunSliceZeta cfg M a r : ℂ)]
      rw [← Complex.cpow_add _ _ hzC, sub_add_cancel]
    simp only [smul_eq_mul]; push_cast; linear_combination (-s : ℂ) *
      (((table3SliceParams cfg M a).dh : ℂ) / ((r : ℂ) - rh) +
        ((table3SliceParams cfg M a).dc : ℂ) / ((r : ℂ) - rc)) * hpow
  have hd_h := (((hasDerivAt_heunSliceHeight cfg hM ha ha0 hr).ofReal_comp.const_mul
    (-Complex.I * ω)).cexp).congr_deriv (mul_comm _ _)
  have hd_xi := (((hasDerivAt_heunSliceXi cfg hM ha ha0 hr).ofReal_comp.const_mul
    (Complex.I * m)).cexp).congr_deriv (mul_comm _ _)
  rw [heunSliceRadialFactor_def]; refine ((hd_rpowC.mul hd_h).mul hd_xi).congr_deriv ?_
  have hnu : heunNu rh κ ω cfg.isNuPlus / ((rh : ℂ) - rc) =
      -(table3SliceParams cfg M a).aInf * Complex.I * ω := by
    have h1κC : 1 - (κ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1κ.ne'
    cases hN : cfg.isNuPlus <;> simp only [heunNu_false, heunNu_true, table3SliceParams_aInf, hN,
      Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg] <;>
      · field_simp [hdiff_ne, Complex.ofReal_ne_zero.mpr hrh_pos.ne', h1κC]
        rw [show (rh : ℂ) - rc = rh * (1 - (κ : ℂ) ^ 2) by
          dsimp [rc]; rw [hrc_eq]; push_cast; ring]; ring
  simp only [Pi.mul_apply]; dsimp only [logDeriv]
  rw [hnu, heunSliceHDeriv_apply, heunSliceXiDeriv_apply]
  cases hH : cfg.isMuHPlus <;> cases hC : cfg.isMuCPlus <;>
    simp only [heunMuH_false, heunMuH_true, heunMuC_false, heunMuC_true, table3SliceParams_dh,
      table3SliceParams_bh, table3SliceParams_ch, table3SliceParams_dc, table3SliceParams_bc,
      table3SliceParams_cc, hH, hC, Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero,
      Nat.cast_one] <;> push_cast <;> ring

/-! ### Boosted Null Tetrad in `(t̃, r, θ, φ̃)` and Horizon Generators -/

/-- Outgoing null vector `ℓ̃_+^μ` in `(t̃, r, θ, φ̃)` (`eq:GenTetrad`, `L1044`). -/
noncomputable def heunSliceLPlus (cfg : HeunConfig) (M a r _θ : ℝ) : Fin 4 → ℝ :=
  let z := heunSliceZeta cfg M a r; let lp := kinnersleyLPlus M a r
  ![z * (lp 0 + heunSliceHDeriv cfg M a r * lp 1), z * lp 1, z * lp 2,
    z * (lp 3 + heunSliceXiDeriv cfg M a r * lp 1)]
/-- Ingoing null vector `ℓ̃_-^μ` in `(t̃, r, θ, φ̃)` (`eq:GenTetrad`, `L1044`). -/
noncomputable def heunSliceLMinus (cfg : HeunConfig) (M a r θ : ℝ) : Fin 4 → ℝ :=
  let z := heunSliceZeta cfg M a r; let lm := kinnersleyLMinus M a r θ
  ![z⁻¹ * (lm 0 + heunSliceHDeriv cfg M a r * lm 1), z⁻¹ * lm 1, z⁻¹ * lm 2,
    z⁻¹ * (lm 3 + heunSliceXiDeriv cfg M a r * lm 1)]
@[simp, grind =] theorem heunSliceLPlus_apply (cfg : HeunConfig) (M a r θ : ℝ) (i : Fin 4) :
    heunSliceLPlus cfg M a r θ i = ![heunSliceZeta cfg M a r * ((r ^ 2 + a ^ 2) /
      kerrHorizonPoly M a r + heunSliceHDeriv cfg M a r), heunSliceZeta cfg M a r, 0,
      heunSliceZeta cfg M a r * (a / kerrHorizonPoly M a r +
        heunSliceXiDeriv cfg M a r)] i := by
  unfold heunSliceLPlus; fin_cases i <;>
    simp [kinnersleyLPlus_0, kinnersleyLPlus_1, kinnersleyLPlus_2, kinnersleyLPlus_3]
@[simp, grind =] theorem heunSliceLMinus_apply (cfg : HeunConfig) (M a r θ : ℝ) (i : Fin 4) :
    heunSliceLMinus cfg M a r θ i = (let z := heunSliceZeta cfg M a r
      let sig2 := 2 * kerrRadialSigma a r θ; let d := -kerrHorizonPoly M a r / sig2
      ![z⁻¹ * ((r ^ 2 + a ^ 2) / sig2 + heunSliceHDeriv cfg M a r * d), z⁻¹ * d, 0,
        z⁻¹ * (a / sig2 + heunSliceXiDeriv cfg M a r * d)] i) := by
  unfold heunSliceLMinus; fin_cases i <;>
    simp [kinnersleyLMinus_0, kinnersleyLMinus_1, kinnersleyLMinus_2, kinnersleyLMinus_3]

/-- Regularized `t̃`-component numerator shared by `ℓ̃_+^{t̃}` and dual `ℓ̃_-^{t̃}`. -/
noncomputable def heunSlicePolyZero (cfg : HeunConfig) (M a r : ℝ) : ℝ :=
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  match cfg with
  | .mmp => 0 | .mmm => 2 | .ppm => 2 * (r ^ 2 + a ^ 2) | .ppp => 4 * M * r
  | .mpp => 2 * rh * (1 + κ ^ 2) / (1 - κ ^ 2) | .mpm => 2 * r + 4 * rh * κ ^ 2 / (1 - κ ^ 2)
  | .pmm => 2 * r - 4 * rh * κ ^ 2 / (1 - κ ^ 2)
  | .pmp => -2 * rh * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2)
/-- Regularized `φ̃`-component numerator shared by `ℓ̃_+^{φ̃}` and dual `ℓ̃_-^{φ̃}`. -/
noncomputable def heunSlicePolyThree (cfg : HeunConfig) (M a : ℝ) : ℝ :=
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  match cfg with
  | .mmp | .mmm => 0 | .ppm | .ppp => 2 * a
  | .mpp | .mpm => 2 * a / (rh - rc) | .pmm | .pmp => -2 * a / (rh - rc)
/-- Dual configuration flipping `(μ_c, μ_h, ν)`, swapping `ℓ̃_+` and `ℓ̃_-` numerators. -/
def HeunConfig.dual : HeunConfig → HeunConfig
  | .mmp => .ppm | .ppm => .mmp | .mmm => .ppp | .ppp => .mmm
  | .mpp => .pmm | .pmm => .mpp | .mpm => .pmp | .pmp => .mpm

@[simp, grind =] theorem HeunConfig.dual_apply (cfg : HeunConfig) : cfg.dual = match cfg with
  | .mmp => .ppm | .ppm => .mmp | .mmm => .ppp | .ppp => .mmm
  | .mpp => .pmm | .pmm => .mpp | .mpm => .pmp | .pmp => .mpm := by
  unfold HeunConfig.dual; rfl
theorem HeunConfig.dual_dual (c : HeunConfig) : c.dual.dual = c := by
  cases c <;> rfl
theorem HeunConfig.dual_isMuCPlus (c : HeunConfig) :
    c.dual.isMuCPlus = !c.isMuCPlus := by cases c <;> rfl
theorem HeunConfig.dual_isMuHPlus (c : HeunConfig) :
    c.dual.isMuHPlus = !c.isMuHPlus := by cases c <;> rfl
theorem HeunConfig.dual_isNuPlus (c : HeunConfig) :
    c.dual.isNuPlus = !c.isNuPlus := by cases c <;> rfl
@[simp, grind =] theorem heunSlicePolyZero_apply (cfg : HeunConfig) (M a r : ℝ) :
    heunSlicePolyZero cfg M a r = let rh := outerHorizonRadius M a
      let κ := kerrSpinRatio M a
      match cfg with
      | .mmp => 0 | .mmm => 2 | .ppm => 2 * (r ^ 2 + a ^ 2) | .ppp => 4 * M * r
      | .mpp => 2 * rh * (1 + κ ^ 2) / (1 - κ ^ 2) | .mpm => 2 * r + 4 * rh * κ ^ 2 / (1 - κ ^ 2)
      | .pmm => 2 * r - 4 * rh * κ ^ 2 / (1 - κ ^ 2)
      | .pmp => -2 * rh * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2) := by
  unfold heunSlicePolyZero; rfl
@[simp, grind =] theorem heunSlicePolyThree_apply (cfg : HeunConfig) (M a : ℝ) :
    heunSlicePolyThree cfg M a = let rh := outerHorizonRadius M a
      let rc := innerHorizonRadius M a
      match cfg with
      | .mmp | .mmm => 0 | .ppm | .ppp => 2 * a
      | .mpp | .mpm => 2 * a / (rh - rc) | .pmm | .pmp => -2 * a / (rh - rc) := by
  unfold heunSlicePolyThree; rfl

/-- Regularized polynomial formula for `heunSliceLPlus` (denominator `1`). -/
noncomputable def heunSliceLPlusPoly (cfg : HeunConfig) (M a r _θ : ℝ) : Fin 4 → ℝ :=
  ![heunSlicePolyZero cfg M a r, heunSliceZeta cfg M a r, 0, heunSlicePolyThree cfg M a]
/-- Regularized rational formula for `heunSliceLMinus` (denominator `2 Σ`). -/
noncomputable def heunSliceLMinusPoly (cfg : HeunConfig) (M a r θ : ℝ) : Fin 4 → ℝ :=
  let p := table3SliceParams cfg M a; let sig2 := 2 * kerrRadialSigma a r θ
  let rad := (r - outerHorizonRadius M a) ^ (1 - p.dh) *
    (r - innerHorizonRadius M a) ^ (1 - p.dc)
  ![heunSlicePolyZero cfg.dual M a r / sig2, -rad / sig2, 0,
    heunSlicePolyThree cfg.dual M a / sig2]
@[simp, grind =] theorem heunSliceLPlusPoly_apply (cfg : HeunConfig) (M a r θ : ℝ) (i : Fin 4) :
    heunSliceLPlusPoly cfg M a r θ i = ![heunSlicePolyZero cfg M a r, heunSliceZeta cfg M a r, 0,
      heunSlicePolyThree cfg M a] i := by
  unfold heunSliceLPlusPoly; rfl
@[simp, grind =] theorem heunSliceLMinusPoly_apply (cfg : HeunConfig) (M a r θ : ℝ) (i : Fin 4) :
    heunSliceLMinusPoly cfg M a r θ i =
      (let p := table3SliceParams cfg M a; let sig2 := 2 * kerrRadialSigma a r θ
       let rad := (r - outerHorizonRadius M a) ^ (1 - p.dh) *
         (r - innerHorizonRadius M a) ^ (1 - p.dc)
       ![heunSlicePolyZero cfg.dual M a r / sig2, -rad / sig2, 0,
         heunSlicePolyThree cfg.dual M a / sig2] i) := by
  unfold heunSliceLMinusPoly; rfl

private lemma poly_delta_h_xi_alg {M a r rh rc κ kh kc Omh Omc : ℝ} (bH bC aI : Bool)
    (hrh : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0) (hdiff : rh - rc ≠ 0)
    (hrh_sub : r - rh ≠ 0) (hrc_sub : r - rc ≠ 0) (ha : a = κ * rh)
    (h2M : 2 * M = rh * (1 + κ ^ 2)) (hrc : rc = rh * κ ^ 2)
    (hkh : kh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)))
    (hkc : kc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)))
    (hoh : Omh = κ / (rh * (1 + κ ^ 2))) (hoc : Omc = 1 / (rh * κ * (1 + κ ^ 2))) :
    let sH : ℝ := if bH then 1 else -1; let sC : ℝ := if bC then 1 else -1
    let sA : ℝ := if aI then -1 else 1; let Δ := (r - rh) * (r - rc)
    let hp := sA + (sH / (2 * kh)) / (r - rh) + (sC / (2 * kc)) / (r - rc)
    let xip := (sH * Omh / (2 * kh)) / (r - rh) + (sC * Omc / (2 * kc)) / (r - rc)
    let ζ := (r - rh) ^ (if bH then 1 else 0) * (r - rc) ^ (if bC then 1 else 0)
    Δ * hp = sA * Δ + (if bH = bC then sH * (2 * M * r)
        else sH * ((rh * (1 + κ ^ 2) / (1 - κ ^ 2)) * ((1 + κ ^ 2) * r - 2 * rh * κ ^ 2))) ∧
      ζ * ((r ^ 2 + a ^ 2) / Δ + hp) = (if bH = bC then
          (if bH then (if aI then 4 * M * r else 2 * (r ^ 2 + a ^ 2)) else (if aI then 0 else 2))
        else if bH then (if aI then 2 * rh * (1 + κ ^ 2) / (1 - κ ^ 2)
          else 2 * r + 4 * rh * κ ^ 2 / (1 - κ ^ 2))
        else (if aI then -2 * rh * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2)
          else 2 * r - 4 * rh * κ ^ 2 / (1 - κ ^ 2))) ∧
      ζ * (a / Δ + xip) = (if bH = bC then (if bH then 2 * a else 0)
        else if bH then 2 * a / (rh - rc) else -2 * a / (rh - rc)) := by
  have hM_eq : M = rh * (1 + κ ^ 2) / 2 := by linarith
  cases bH <;> cases bC <;> cases aI <;> simp only [Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte, pow_zero, pow_one, mul_one, one_mul] <;>
    (rw [hkh, hkc, hoh, hoc]; refine ⟨?_, ?_, ?_⟩ <;>
      (field_simp [hrh, h1κ, hκ2, hdiff, hrh_sub, hrc_sub]; simp only [ha, hrc, hM_eq]; ring))

private lemma heunSliceLPlus_comp03 (cfg : HeunConfig) {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    heunSliceZeta cfg M a r * ((r ^ 2 + a ^ 2) / kerrHorizonPoly M a r +
      heunSliceHDeriv cfg M a r) = heunSlicePolyZero cfg M a r ∧ heunSliceZeta cfg M a r *
      (a / kerrHorizonPoly M a r + heunSliceXiDeriv cfg M a r) =
      heunSlicePolyThree cfg M a := by
  obtain ⟨hrh, _, h1κ, hκ2, ha_eq, h2M, hrc_eq, hoc, hoh, hkc, hkh⟩ :=
    kerr_real_rates_setup hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hΔ : kerrHorizonPoly M a r =
      (r - outerHorizonRadius M a) * (r - innerHorizonRadius M a) :=
    kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r
  have halg := poly_delta_h_xi_alg cfg.isMuHPlus cfg.isMuCPlus cfg.isNuPlus hrh.ne' h1κ.ne'
    hκ2.ne' (sub_pos.mpr hlt).ne' (sub_pos.mpr hr).ne' (sub_pos.mpr (hlt.trans hr)).ne'
    ha_eq h2M hrc_eq hkh hkc hoh hoc
  refine ⟨?_, ?_⟩ <;> cases cfg <;> simp only [heunSlicePolyZero_apply, heunSlicePolyThree_apply,
    heunSliceZeta_apply, heunSliceHDeriv_apply, heunSliceXiDeriv_apply, table3SliceParams_aInf,
    table3SliceParams_bh, table3SliceParams_bc, table3SliceParams_ch, table3SliceParams_cc,
    table3SliceParams_dh, table3SliceParams_dc, heunConfig_bools, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, hΔ] at halg ⊢ <;>
    first | exact halg.2.1 | exact halg.2.2
private lemma heunSliceHDeriv_dual (c : HeunConfig) (M a r : ℝ) :
    heunSliceHDeriv c.dual M a r = -heunSliceHDeriv c M a r := by
  cases c <;> simp only [heunSliceHDeriv_apply, HeunConfig.dual_apply, table3SliceParams_aInf,
    table3SliceParams_bh, table3SliceParams_bc, heunConfig_bools, Bool.false_eq_true,
    ↓reduceIte] <;> ring
private lemma heunSliceXiDeriv_dual (c : HeunConfig) (M a r : ℝ) :
    heunSliceXiDeriv c.dual M a r = -heunSliceXiDeriv c M a r := by
  cases c <;> simp only [heunSliceXiDeriv_apply, HeunConfig.dual_apply, table3SliceParams_ch,
    table3SliceParams_cc, heunConfig_bools, Bool.false_eq_true, ↓reduceIte] <;> ring
private lemma heunSliceZeta_mul_dual (c : HeunConfig) {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) (r : ℝ) :
    heunSliceZeta c M a r * heunSliceZeta c.dual M a r = kerrHorizonPoly M a r := by
  rw [kerrHorizonPoly_eq_mul_roots ha r]; cases c <;>
    simp only [heunSliceZeta_apply, HeunConfig.dual_apply, table3SliceParams_dh,
      table3SliceParams_dc, heunConfig_bools, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one,
      mul_one, one_mul] <;> ring

/-- On the exterior `r > r_h`, `heunSliceLPlus` equals `heunSliceLPlusPoly` for all 8 configs. -/
theorem heunSliceLPlus_eq_poly (cfg : HeunConfig) {M a r θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    heunSliceLPlus cfg M a r θ = heunSliceLPlusPoly cfg M a r θ := by
  obtain ⟨h0, h3⟩ := heunSliceLPlus_comp03 cfg hM ha ha0 hr
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    simp only [heunSliceLPlus_apply, heunSliceLPlusPoly_apply, vec4_0, vec4_1, vec4_2, vec4_3]
  exacts [h0, h3]

/-- On the exterior `r > r_h`, `heunSliceLMinus` equals `heunSliceLMinusPoly` for all 8 configs. -/
theorem heunSliceLMinus_eq_poly (cfg : HeunConfig) {M a r θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    heunSliceLMinus cfg M a r θ = heunSliceLMinusPoly cfg M a r θ := by
  obtain ⟨h0, h3⟩ := heunSliceLPlus_comp03 cfg.dual hM ha ha0 hr
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hζ_ne : heunSliceZeta cfg M a r ≠ 0 := (hasDerivAt_heunSliceZeta cfg hM ha hr).1.ne'
  have hΔ_ne : kerrHorizonPoly M a r ≠ 0 := by
    rw [kerrHorizonPoly_eq_mul_roots ha2 r]
    exact mul_ne_zero (sub_pos.mpr hr).ne' (sub_pos.mpr (hlt.trans hr)).ne'
  have hζd : heunSliceZeta cfg.dual M a r =
      kerrHorizonPoly M a r * (heunSliceZeta cfg M a r)⁻¹ := by
    have hm := heunSliceZeta_mul_dual cfg ha2 r; field_simp [hζ_ne]; linarith [hm]
  have hrad : (r - outerHorizonRadius M a) ^ (1 - (table3SliceParams cfg M a).dh) *
      (r - innerHorizonRadius M a) ^ (1 - (table3SliceParams cfg M a).dc) =
      heunSliceZeta cfg.dual M a r := by
    cases cfg <;> simp only [heunSliceZeta_apply, HeunConfig.dual_apply, table3SliceParams_dh,
      table3SliceParams_dc, heunConfig_bools, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
      Nat.sub_self]
  rw [hζd, heunSliceHDeriv_dual] at h0; rw [hζd, heunSliceXiDeriv_dual] at h3
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    simp only [heunSliceLMinus_apply, heunSliceLMinusPoly_apply, vec4_0, vec4_1, vec4_2, vec4_3]
  · rw [← h0]; field_simp [hΔ_ne, hζ_ne]
  · rw [hrad, hζd]; ring
  · rw [← h3]; field_simp [hΔ_ne, hζ_ne]

private lemma heunSlicePolyZero_horizon_ne_zero {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) :
    (∀ c : HeunConfig, c.isMuHPlus = true →
      heunSlicePolyZero c M a (outerHorizonRadius M a) ≠ 0) ∧
    (∀ c : HeunConfig, c.isMuCPlus = true →
      heunSlicePolyZero c M a (innerHorizonRadius M a) ≠ 0) := by
  obtain ⟨hrh, _, h1κ, hκ2, _, _, hrc_eq, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  have hrc_pos : 0 < innerHorizonRadius M a := by rw [hrc_eq]; positivity
  have h4 : 2 * innerHorizonRadius M a - 4 * outerHorizonRadius M a *
      kerrSpinRatio M a ^ 2 / (1 - kerrSpinRatio M a ^ 2) =
      -(2 * outerHorizonRadius M a * kerrSpinRatio M a ^ 2 *
        (1 + kerrSpinRatio M a ^ 2) / (1 - kerrSpinRatio M a ^ 2)) := by
    rw [hrc_eq]; field_simp [h1κ.ne']; ring
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> cases c <;>
    simp only [heunConfig_bools, Bool.false_eq_true, heunSlicePolyZero_apply] at hc ⊢ <;>
    first | positivity | (rw [h4]; exact neg_ne_zero.mpr (by positivity))

/-- Exact horizon-generator classification (`L1170`). -/
theorem heunSlice_horizon_generators (cfg : HeunConfig) {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let lpH := heunSliceLPlusPoly cfg M a rh θ; let lmH := heunSliceLMinusPoly cfg M a rh θ
    let lpC := heunSliceLPlusPoly cfg M a rc θ; let lmC := heunSliceLMinusPoly cfg M a rc θ
    ((lpH 1 = 0 ∧ lpH 0 ≠ 0) ↔ cfg.isMuHPlus = true) ∧
      ((lmH 1 = 0 ∧ lmH 0 ≠ 0) ↔ cfg.isMuHPlus = false) ∧
      ((lpC 1 = 0 ∧ lpC 0 ≠ 0) ↔ cfg.isMuCPlus = true) ∧
      ((lmC 1 = 0 ∧ lmC 0 ≠ 0) ↔ cfg.isMuCPlus = false) := by
  intro rh rc lpH lmH lpC lmC
  obtain ⟨hrh0, _, _, _, _, _, hrc_eq, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  have hrc0 : rc ≠ 0 := by dsimp [rc]; rw [hrc_eq]; positivity
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hSigh : 2 * kerrRadialSigma a (outerHorizonRadius M a) θ ≠ 0 := by
    linarith [kerrRadialSigma_pos (a := a) (θ := θ) hrh0.ne']
  have hSigc : 2 * kerrRadialSigma a (innerHorizonRadius M a) θ ≠ 0 := by
    linarith [kerrRadialSigma_pos (a := a) (θ := θ) hrc0]
  obtain ⟨hPolyH, hPolyC⟩ := heunSlicePolyZero_horizon_ne_zero hM ha ha0
  have hiff {z : ℝ} {n : ℕ} (hz : z ≠ 0) (hn : n ≤ 1) {t : ℝ} (ht : n = 1 → t ≠ 0) :
      ((0 : ℝ) ^ n * z = 0 ∧ t ≠ 0) ↔ n = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp [hz, ht]
  have hdh : (table3SliceParams cfg M a).dh ≤ 1 ∧ ((table3SliceParams cfg M a).dh = 1 ↔
      cfg.isMuHPlus = true) ∧ (1 - (table3SliceParams cfg M a).dh = 1 ↔ cfg.isMuHPlus = false) := by
    cases hH : cfg.isMuHPlus <;> simp [table3SliceParams_dh, hH]
  have hdc : (table3SliceParams cfg M a).dc ≤ 1 ∧ ((table3SliceParams cfg M a).dc = 1 ↔
      cfg.isMuCPlus = true) ∧ (1 - (table3SliceParams cfg M a).dc = 1 ↔ cfg.isMuCPlus = false) := by
    cases hC : cfg.isMuCPlus <;> simp [table3SliceParams_dc, hC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [lpH, rh]; simp only [heunSliceLPlusPoly_apply, heunSliceZeta_apply, vec4_1, vec4_0,
      sub_self]; exact (hiff (pow_ne_zero _ (sub_pos.mpr hlt).ne') hdh.1
      fun h ↦ hPolyH cfg (hdh.2.1.mp h)).trans hdh.2.1
  · dsimp only [lmH, rh]; simp only [heunSliceLMinusPoly_apply, vec4_1, vec4_0, sub_self, neg_div,
      neg_eq_zero, div_eq_zero_iff, eq_false hSigh, or_false]; exact (hiff (pow_ne_zero _
      (sub_pos.mpr hlt).ne') (by omega) fun h ↦ div_ne_zero (hPolyH cfg.dual (by
      rw [HeunConfig.dual_isMuHPlus, hdh.2.2.mp h]; rfl)) hSigh).trans hdh.2.2
  · dsimp only [lpC, rh, rc]; simp only [heunSliceLPlusPoly_apply, heunSliceZeta_apply, vec4_1,
      vec4_0, sub_self]
    rw [mul_comm ((innerHorizonRadius M a - outerHorizonRadius M a) ^ _)]
    exact (hiff (pow_ne_zero _ (sub_neg.mpr hlt).ne) hdc.1
      fun h ↦ hPolyC cfg (hdc.2.1.mp h)).trans hdc.2.1
  · dsimp only [lmC, rh, rc]; simp only [heunSliceLMinusPoly_apply, vec4_1, vec4_0, sub_self,
      neg_div, neg_eq_zero, div_eq_zero_iff, eq_false hSigc, or_false]
    rw [mul_comm ((innerHorizonRadius M a - outerHorizonRadius M a) ^ _)]
    exact (hiff (pow_ne_zero _ (sub_neg.mpr hlt).ne) (by omega) fun h ↦ div_ne_zero
      (hPolyC cfg.dual (by rw [HeunConfig.dual_isMuCPlus, hdc.2.2.mp h]; rfl)) hSigc).trans hdc.2.2

private lemma witness_5_3_setup :
    0 < (5 : ℝ) ∧ |(3 : ℝ)| < 5 ∧ (3 : ℝ) ≠ 0 ∧ outerHorizonRadius 5 3 = 9 ∧
      innerHorizonRadius 5 3 = 1 ∧ kerrSpinRatio 5 3 = 1 / 3 ∧
      Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  have hsq : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrh : outerHorizonRadius 5 3 = 9 := by
    rw [outerHorizonRadius_apply, hsq]; norm_num
  have hrc : innerHorizonRadius 5 3 = 1 := by
    rw [innerHorizonRadius_apply, hsq]; norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, hrh, hrc,
    by rw [kerrSpinRatio_apply, hrh]; norm_num, by rw [Real.sin_pi_div_four]; nlinarith,
    by rw [Real.sin_pi_div_four]; positivity, by rw [Real.cos_pi_div_four]; nlinarith⟩

/-- Counterexample refuting `L1168` (`ℓ̃^{t̃} = 0` for the non-generating null vector): holds for
`.mmp`/`.ppm`, and fails at both horizons for the other six configurations on `(M=5, a=3, θ=π/4)`.
-/
theorem l1168_horizon_tComponent_counterexample :
    (∀ {M a θ : ℝ}, 0 < M → |a| < M → a ≠ 0 →
      heunSliceLPlusPoly .mmp M a (outerHorizonRadius M a) θ 0 = 0 ∧
      heunSliceLPlusPoly .mmp M a (innerHorizonRadius M a) θ 0 = 0 ∧
      heunSliceLMinusPoly .ppm M a (outerHorizonRadius M a) θ 0 = 0 ∧
      heunSliceLMinusPoly .ppm M a (innerHorizonRadius M a) θ 0 = 0) ∧
    (∀ cfg : HeunConfig, cfg ≠ .mmp → cfg ≠ .ppm →
      let M : ℝ := 5; let a : ℝ := 3; let θ : ℝ := Real.pi / 4
      let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
      (if cfg.isMuHPlus then heunSliceLMinusPoly cfg M a rh θ 0
        else heunSliceLPlusPoly cfg M a rh θ 0) ≠ 0 ∧
      (if cfg.isMuCPlus then heunSliceLMinusPoly cfg M a rc θ 0
        else heunSliceLPlusPoly cfg M a rc θ 0) ≠ 0) := by
  refine ⟨fun {_ _ _} _ _ _ ↦ by simp [heunSliceLPlusPoly_apply, heunSliceLMinusPoly_apply,
    heunSlicePolyZero_apply, HeunConfig.dual_apply], fun cfg h1 h2 ↦ ?_⟩
  intro M a θ rh rc; obtain ⟨_, _, _, hrh, hrc, hκ, _, _, hcos2⟩ := witness_5_3_setup
  cases cfg with
  | mmp => exact absurd rfl h1 | ppm => exact absurd rfl h2
  | mmm | ppp | mpp | pmm | mpm | pmp =>
    simp only [rh, rc, M, a, θ, heunSliceLPlusPoly_apply, heunSliceLMinusPoly_apply,
      heunSlicePolyZero_apply, HeunConfig.dual_apply, heunConfig_bools,
      Bool.false_eq_true, ↓reduceIte, vec4_0, kerrRadialSigma_apply, hcos2, hrh, hrc]
    try rw [hκ]
    constructor <;> norm_num

/-! ### Carter–Penrose / Kruskal–Szekeres Asymptotics (Figure 2) -/

/-- Carter–Penrose time coordinate `T(U, V) = -arctan(U) + arctan(V)` (`L1120`). -/
noncomputable def penroseT (U V : ℝ) : ℝ := -Real.arctan U + Real.arctan V
/-- Carter–Penrose radial coordinate `R(U, V) = arctan(U) + arctan(V)` (`L1120`). -/
noncomputable def penroseR (U V : ℝ) : ℝ := Real.arctan U + Real.arctan V
/-- Exterior outgoing Kruskal–Szekeres coordinate `U(u) = exp(-κ_h u)` (`L1126`). -/
noncomputable def kruskalUExterior (M a u : ℝ) : ℝ :=
  Real.exp (-outerSurfaceGravity M a * u)
/-- Exterior ingoing Kruskal–Szekeres coordinate `V(v) = exp(κ_h v)` (`L1136`). -/
noncomputable def kruskalVExterior (M a v : ℝ) : ℝ :=
  Real.exp (outerSurfaceGravity M a * v)
/-- Null coordinates `(u(t̃, r), v(t̃, r))` along a Heun slice (`L1144–L1145`). -/
noncomputable def heunSliceNullUV (cfg : HeunConfig) (M a tTilde r : ℝ) : ℝ × ℝ :=
  (tTilde - heunSliceHeight cfg M a r - kerrPaperTortoise M a r,
    tTilde - heunSliceHeight cfg M a r + kerrPaperTortoise M a r)
@[simp, grind =] theorem penroseT_apply (U V : ℝ) :
    penroseT U V = -Real.arctan U + Real.arctan V := by unfold penroseT; rfl
@[simp, grind =] theorem penroseR_apply (U V : ℝ) :
    penroseR U V = Real.arctan U + Real.arctan V := by unfold penroseR; rfl
@[simp, grind =] theorem kruskalUExterior_apply (M a u : ℝ) :
    kruskalUExterior M a u = Real.exp (-outerSurfaceGravity M a * u) := by
  unfold kruskalUExterior; rfl
@[simp, grind =] theorem kruskalVExterior_apply (M a v : ℝ) :
    kruskalVExterior M a v = Real.exp (outerSurfaceGravity M a * v) := by
  unfold kruskalVExterior; rfl
@[simp, grind =] theorem heunSliceNullUV_apply (cfg : HeunConfig) (M a tTilde r : ℝ) :
    heunSliceNullUV cfg M a tTilde r = (tTilde - heunSliceHeight cfg M a r -
      kerrPaperTortoise M a r, tTilde - heunSliceHeight cfg M a r + kerrPaperTortoise M a r) := by
  unfold heunSliceNullUV; rfl
private lemma tendsto_div_atTop (c : ℝ) : Tendsto (fun r : ℝ ↦ c / r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id
private lemma tendsto_lin_log_atTop {rh cLin cLog c0 : ℝ} {rem f : ℝ → ℝ} (hrh : 0 < rh)
    (hrem : Tendsto rem atTop (𝓝 0))
    (hf : ∀ r, f r = cLin * r + cLog * Real.log (r / rh) + c0 + rem r)
    (hc : 0 < cLin ∨ (cLin = 0 ∧ 0 < cLog)) : Tendsto f atTop atTop := by
  have htail : Tendsto (fun r ↦ c0 + rem r) atTop (𝓝 c0) := by
    simpa using tendsto_const_nhds.add hrem
  refine Tendsto.congr (fun r ↦ (hf r).symm) ?_
  rcases hc with hpos | ⟨rfl, hlogPos⟩
  · have hq : Tendsto (fun r : ℝ ↦ cLin + cLog * (Real.log r / r) - cLog * Real.log rh / r)
        atTop (𝓝 cLin) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)).sub (tendsto_div_atTop _)
    have hev : ∀ᶠ r : ℝ in atTop, (cLin / 2) * r ≤ cLin * r + cLog * Real.log (r / rh) := by
      filter_upwards [hq (Ioi_mem_nhds (half_lt_self hpos)), eventually_gt_atTop (max 0 rh)]
        with r hqr hr_pos
      have hr0 : 0 < r := (le_max_left 0 rh).trans_lt hr_pos
      rw [Real.log_div hr0.ne' hrh.ne']; have := mul_le_mul_of_nonneg_left hqr.le hr0.le
      calc (cLin / 2) * r ≤ r * (cLin + cLog * (Real.log r / r) - cLog * Real.log rh / r) :=
              by linarith
        _ = cLin * r + cLog * (Real.log r - Real.log rh) := by field_simp [hr0.ne']; ring
    simpa only [add_assoc] using (tendsto_atTop_mono' atTop hev
      (tendsto_id.const_mul_atTop (half_pos hpos))).atTop_add htail
  · simpa only [Function.comp_def, id, zero_mul, zero_add, add_assoc] using
      ((Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hrh)).const_mul_atTop
        hlogPos).atTop_add htail

private lemma uv_arctan_U_V (cfg : HeunConfig) {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (tTilde : ℝ) (isV pos : Bool)
    (hc : let p := table3SliceParams cfg M a
      let sLin := if isV then 1 - p.aInf else p.aInf + 1
      let sLog := if isV then 1 - p.bInf else p.bInf + 1
      if pos then (0 < sLin ∨ (sLin = 0 ∧ 0 < sLog)) else (sLin < 0 ∨ (sLin = 0 ∧ sLog < 0))) :
    Tendsto (fun r ↦ Real.arctan (if isV
        then kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2
        else kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1))
      atTop (𝓝 (if pos then Real.pi / 2 else 0)) := by
  obtain ⟨hrh, _, _, _, _, _, _, _, _, _, hkh⟩ := kerr_real_rates_setup hM ha ha0
  have hkh_pos : 0 < outerSurfaceGravity M a := by rw [hkh]; positivity
  set kh := outerSurfaceGravity M a; set kc := innerSurfaceGravity M a
  set p := table3SliceParams cfg M a; set rh := outerHorizonRadius M a
  set rc := innerHorizonRadius M a
  let rem (r : ℝ) := (if isV then kh * (-p.bh / (2 * kh) + 1 / (2 * kh))
      else kh * (p.bh / (2 * kh) + 1 / (2 * kh))) * Real.log (1 - rh / r) +
    (if isV then kh * (-p.bc / (2 * kc) + 1 / (2 * kc))
      else kh * (p.bc / (2 * kc) + 1 / (2 * kc))) * Real.log (1 - rc / r)
  have hlog (c : ℝ) : Tendsto (fun r : ℝ ↦ Real.log (1 - c / r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.sub (tendsto_div_atTop c))
  have hrem : Tendsto rem atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := if isV then kh * (-p.bh / (2 * kh) + 1 / (2 * kh))
      else kh * (p.bh / (2 * kh) + 1 / (2 * kh)))).mul (hlog rh)
    have h2 := (tendsto_const_nhds (x := if isV then kh * (-p.bc / (2 * kc) + 1 / (2 * kc))
      else kh * (p.bc / (2 * kc) + 1 / (2 * kc)))).mul (hlog rc)
    simpa only [rem, mul_zero, add_zero] using h1.add h2
  let f (r : ℝ) := if isV then kh * (heunSliceNullUV cfg M a tTilde r).2
    else -kh * (heunSliceNullUV cfg M a tTilde r).1
  have hf : ∀ r, f r = (kh * (if isV then 1 - p.aInf else p.aInf + 1)) * r +
      (2 * M * kh * (if isV then 1 - p.bInf else p.bInf + 1)) * Real.log (r / rh) +
      (if isV then kh * tTilde else -kh * tTilde) + rem r := fun r ↦ by
    dsimp only [f, rem, kh, kc, p, rh, rc]; cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte,
      heunSliceNullUV_apply, heunSliceHeight_apply, kerrPaperTortoise_apply] <;> ring
  have hmain : (fun r ↦ Real.arctan (if isV
      then kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2
      else kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1)) =
      fun r ↦ Real.arctan (Real.exp (f r)) := funext fun r ↦ by
    dsimp only [f, kh]; cases isV <;> simp [kruskalUExterior_apply, kruskalVExterior_apply]
  have hs {s x : ℝ} (hs0 : 0 < s) :
      (0 < s * x ↔ 0 < x) ∧ (s * x = 0 ↔ x = 0) ∧ (s * x < 0 ↔ x < 0) :=
    ⟨mul_pos_iff_of_pos_left hs0, mul_eq_zero_iff_left hs0.ne',
      ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun h' ↦ h'.2) (fun h' ↦ absurd h'.1 hs0.asymm),
        mul_neg_of_pos_of_neg hs0⟩⟩
  rw [hmain]; cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · have hc' : 0 < -(kh * (if isV then 1 - p.aInf else p.aInf + 1)) ∨
        (-(kh * (if isV then 1 - p.aInf else p.aInf + 1)) = 0 ∧
          0 < -(2 * M * kh * (if isV then 1 - p.bInf else p.bInf + 1))) := by
      rcases hc with h | ⟨h0, h⟩
      · exact Or.inl (neg_pos.mpr ((hs hkh_pos).2.2.mpr h))
      · exact Or.inr ⟨neg_eq_zero.mpr ((hs hkh_pos).2.1.mpr h0),
          neg_pos.mpr ((hs (by positivity : 0 < 2 * M * kh)).2.2.mpr h)⟩
    have hbot := (Filter.tendsto_neg_atTop_atBot.comp (tendsto_lin_log_atTop hrh
      (by simpa only [neg_zero] using hrem.neg) (f := fun r ↦ (-f r))
      (c0 := -(if isV then kh * tTilde else -kh * tTilde))
      (fun r ↦ by rw [hf r]; ring) hc')).congr fun r ↦ neg_neg (f r)
    simpa [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp (Real.tendsto_exp_atBot.comp hbot)
  · have hc' : 0 < kh * (if isV then 1 - p.aInf else p.aInf + 1) ∨
        (kh * (if isV then 1 - p.aInf else p.aInf + 1) = 0 ∧
          0 < 2 * M * kh * (if isV then 1 - p.bInf else p.bInf + 1)) := by
      rcases hc with h | ⟨h0, h⟩
      · exact Or.inl ((hs hkh_pos).1.mpr h)
      · exact Or.inr ⟨(hs hkh_pos).2.1.mpr h0, (hs (by positivity : 0 < 2 * M * kh)).1.mpr h⟩
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp (tendsto_lin_log_atTop hrh hrem hf hc'))

private lemma penrose_of_uv_arctans {u v : ℝ → ℝ} {lU lV lT lR : ℝ}
    (hU : Tendsto (fun r ↦ Real.arctan (u r)) atTop (𝓝 lU))
    (hV : Tendsto (fun r ↦ Real.arctan (v r)) atTop (𝓝 lV)) (hT : -lU + lV = lT)
    (hR : lU + lV = lR) : Tendsto (fun r ↦ penroseT (u r) (v r)) atTop (𝓝 lT) ∧
      Tendsto (fun r ↦ penroseR (u r) (v r)) atTop (𝓝 lR) := by
  simp only [penroseT_apply, penroseR_apply]; exact ⟨hT ▸ hU.neg.add hV, hR ▸ hU.add hV⟩

private lemma penrose_uv_pair (cfg : HeunConfig) {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (tTilde : ℝ) (pU pV : Bool) {lT lR : ℝ}
    (hT : -(if pU then Real.pi / 2 else 0) + (if pV then Real.pi / 2 else 0) = lT)
    (hR : (if pU then Real.pi / 2 else 0) + (if pV then Real.pi / 2 else 0) = lR)
    (hU : let p := table3SliceParams cfg M a
      if pU then 0 < p.aInf + 1 ∨ (p.aInf + 1 = 0 ∧ 0 < p.bInf + 1)
      else p.aInf + 1 < 0 ∨ (p.aInf + 1 = 0 ∧ p.bInf + 1 < 0))
    (hV : let p := table3SliceParams cfg M a
      if pV then 0 < 1 - p.aInf ∨ (1 - p.aInf = 0 ∧ 0 < 1 - p.bInf)
      else 1 - p.aInf < 0 ∨ (1 - p.aInf = 0 ∧ 1 - p.bInf < 0)) :
    Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2)) atTop (𝓝 lT) ∧
    Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2)) atTop (𝓝 lR) :=
  penrose_of_uv_arctans (by simpa using uv_arctan_U_V cfg hM ha ha0 tTilde false pU hU)
    (by simpa using uv_arctan_U_V cfg hM ha ha0 tTilde true pV hV) hT hR

/-- Penrose asymptotics for `.mmp` (outgoing Kerr): `T + R → π` with `0 < T_lim < π/2` (`I^+`). -/
theorem heunSlice_penrose_mmp {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) (tTilde : ℝ) :
    ∃ T_lim ∈ Set.Ioo 0 (Real.pi / 2),
      Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV .mmp M a tTilde r).1)
        (kruskalVExterior M a (heunSliceNullUV .mmp M a tTilde r).2)) atTop (𝓝 T_lim) ∧
      Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV .mmp M a tTilde r).1)
        (kruskalVExterior M a (heunSliceNullUV .mmp M a tTilde r).2)) atTop
        (𝓝 (Real.pi - T_lim)) := by
  set u0 := Real.arctan (kruskalUExterior M a tTilde)
  have hu0 : u0 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (by rw [kruskalUExterior_apply]; positivity), Real.arctan_lt_pi_div_two _⟩
  have hu : (fun r ↦ Real.arctan (kruskalUExterior M a (heunSliceNullUV .mmp M a tTilde r).1)) =
      fun _ ↦ u0 := funext fun r ↦ by
    rw [show (heunSliceNullUV .mmp M a tTilde r).1 = tTilde by
      rw [heunSliceNullUV_apply, (heunSliceHeight_eq_tortoise_mmp_ppm M a r).1]; ring]
  have hV := uv_arctan_U_V .mmp hM ha ha0 tTilde true true (Or.inl (by
    simp only [table3SliceParams_aInf, heunConfig_bools, ↓reduceIte]; norm_num))
  refine ⟨Real.pi / 2 - u0, ⟨sub_pos.mpr hu0.2, by linarith [hu0.1]⟩,
    penrose_of_uv_arctans (hu ▸ tendsto_const_nhds) (by simpa using hV) (by ring) (by ring)⟩

/-- Penrose asymptotics for `.ppm` (ingoing Kerr): `R - T → π` with `-π/2 < T_lim < 0` (`I^-`). -/
theorem heunSlice_penrose_ppm {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) (tTilde : ℝ) :
    ∃ T_lim ∈ Set.Ioo (-(Real.pi / 2)) 0,
      Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV .ppm M a tTilde r).1)
        (kruskalVExterior M a (heunSliceNullUV .ppm M a tTilde r).2)) atTop (𝓝 T_lim) ∧
      Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV .ppm M a tTilde r).1)
        (kruskalVExterior M a (heunSliceNullUV .ppm M a tTilde r).2)) atTop
        (𝓝 (Real.pi + T_lim)) := by
  set v0 := Real.arctan (kruskalVExterior M a tTilde)
  have hv0 : v0 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (by rw [kruskalVExterior_apply]; positivity), Real.arctan_lt_pi_div_two _⟩
  have hv : (fun r ↦ Real.arctan (kruskalVExterior M a (heunSliceNullUV .ppm M a tTilde r).2)) =
      fun _ ↦ v0 := funext fun r ↦ by
    rw [show (heunSliceNullUV .ppm M a tTilde r).2 = tTilde by
      rw [heunSliceNullUV_apply, (heunSliceHeight_eq_tortoise_mmp_ppm M a r).2]; ring]
  have hU := uv_arctan_U_V .ppm hM ha ha0 tTilde false true (Or.inl (by
    simp only [table3SliceParams_aInf, heunConfig_bools, Bool.false_eq_true, ↓reduceIte]
    norm_num))
  refine ⟨-(Real.pi / 2) + v0, ⟨by linarith [hv0.1], by linarith [hv0.2]⟩,
    penrose_of_uv_arctans (by simpa using hU) (hv ▸ tendsto_const_nhds) (by ring) (by ring)⟩

private lemma bInf_gt_one {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    1 < (2 * outerHorizonRadius M a * outerSurfaceGravity M a)⁻¹ := by
  obtain ⟨hrh, hκ, _, hκ2, _, _, _, _, _, _, hkh⟩ := kerr_real_rates_setup hM ha ha0
  have hlt : 2 * outerHorizonRadius M a * outerSurfaceGravity M a < 1 := by
    rw [hkh, show 2 * outerHorizonRadius M a * ((1 - kerrSpinRatio M a ^ 2) /
      (2 * outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2))) =
      (1 - kerrSpinRatio M a ^ 2) / (1 + kerrSpinRatio M a ^ 2) by field_simp [hrh.ne']]
    rw [div_lt_one hκ2]; linarith [sq_pos_of_ne_zero hκ]
  exact one_lt_inv_iff₀.mpr ⟨by rw [hkh]; positivity, hlt⟩

/-- Penrose asymptotics for `.mmm, .ppp, .mpp, .pmm`: `(T, R) → (0, π)` (spatial infinity `i^0`).
-/
theorem heunSlice_penrose_i0 {cfg : HeunConfig}
    (hcfg : cfg ∈ ([HeunConfig.mmm, .ppp, .mpp, .pmm] : List HeunConfig)) {M a : ℝ}
    (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) (tTilde : ℝ) :
    Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2)) atTop (𝓝 0) ∧
    Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV cfg M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV cfg M a tTilde r).2)) atTop (𝓝 Real.pi) := by
  have hb := bInf_gt_one hM ha ha0
  have h1 : -(Real.pi / 2) + Real.pi / 2 = 0 ∧ Real.pi / 2 + Real.pi / 2 = Real.pi :=
    ⟨by ring, by ring⟩
  rcases (by simpa using hcfg : cfg = .mmm ∨ cfg = .ppp ∨ cfg = .mpp ∨ cfg = .pmm) with
    rfl | rfl | rfl | rfl
  · refine penrose_uv_pair .mmm hM ha ha0 tTilde true true h1.1 h1.2
      (Or.inl (by simp only [table3SliceParams]; norm_num)) (Or.inr ⟨by
        simp only [table3SliceParams]; norm_num, by simp only [table3SliceParams]; norm_num⟩)
  · refine penrose_uv_pair .ppp hM ha ha0 tTilde true true h1.1 h1.2 (Or.inr ⟨by
        simp only [table3SliceParams]; norm_num, by simp only [table3SliceParams]; norm_num⟩)
      (Or.inl (by simp only [table3SliceParams]; norm_num))
  · refine penrose_uv_pair .mpp hM ha ha0 tTilde true true h1.1 h1.2
      (Or.inr ⟨by simp only [table3SliceParams]; ring, by simp only [table3SliceParams]; linarith⟩)
      (Or.inl (by simp only [table3SliceParams]; norm_num))
  · refine penrose_uv_pair .pmm hM ha ha0 tTilde true true h1.1 h1.2
      (Or.inl (by simp only [table3SliceParams]; norm_num))
      (Or.inr ⟨by simp only [table3SliceParams]; ring, by simp only [table3SliceParams]; linarith⟩)

/-- Penrose asymptotics for `.mpm`: `(T, R) → (-π/2, π/2)` (past timelike infinity `i^-`). -/
theorem heunSlice_penrose_iMinus {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (tTilde : ℝ) :
    Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV .mpm M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV .mpm M a tTilde r).2)) atTop (𝓝 (-(Real.pi / 2))) ∧
    Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV .mpm M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV .mpm M a tTilde r).2)) atTop (𝓝 (Real.pi / 2)) := by
  have hb := bInf_gt_one hM ha ha0
  refine penrose_uv_pair .mpm hM ha ha0 tTilde true false (by simp) (by simp)
    (Or.inl (by simp only [table3SliceParams]; norm_num))
    (Or.inr ⟨by simp only [table3SliceParams]; ring, by simp only [table3SliceParams]; linarith⟩)

/-- Penrose asymptotics for `.pmp`: `(T, R) → (π/2, π/2)` (future timelike infinity `i^+`). -/
theorem heunSlice_penrose_iPlus {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (tTilde : ℝ) :
    Tendsto (fun r ↦ penroseT (kruskalUExterior M a (heunSliceNullUV .pmp M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV .pmp M a tTilde r).2)) atTop (𝓝 (Real.pi / 2)) ∧
    Tendsto (fun r ↦ penroseR (kruskalUExterior M a (heunSliceNullUV .pmp M a tTilde r).1)
      (kruskalVExterior M a (heunSliceNullUV .pmp M a tTilde r).2)) atTop (𝓝 (Real.pi / 2)) := by
  have hb := bInf_gt_one hM ha ha0
  refine penrose_uv_pair .pmp hM ha ha0 tTilde false true (by simp) (by simp)
    (Or.inr ⟨by simp only [table3SliceParams]; ring, by simp only [table3SliceParams]; linarith⟩)
    (Or.inl (by simp only [table3SliceParams]; norm_num))

/-! ### Inverse Time Norm `g^{t̃ t̃}`, Conformal Norm `Ñ`, and Extrinsic Mean Curvature `K` -/

/-- Inverse metric norm `g^{t̃ t̃} = g^{tt} + h'(r)^2 g^{rr}` (`L1179`). -/
noncomputable def heunSliceInvTimeNorm (cfg : HeunConfig) (M a r θ : ℝ) : ℝ :=
  -((kerrSigmaZero a r ^ 2 / kerrHorizonPoly M a r - a ^ 2 * Real.sin θ ^ 2) /
      kerrRadialSigma a r θ) +
    heunSliceHDeriv cfg M a r ^ 2 * (kerrHorizonPoly M a r / kerrRadialSigma a r θ)
@[simp, grind =] theorem heunSliceInvTimeNorm_apply (cfg : HeunConfig) (M a r θ : ℝ) :
    heunSliceInvTimeNorm cfg M a r θ = -((kerrSigmaZero a r ^ 2 / kerrHorizonPoly M a r -
      a ^ 2 * Real.sin θ ^ 2) / kerrRadialSigma a r θ) + heunSliceHDeriv cfg M a r ^ 2 *
      (kerrHorizonPoly M a r / kerrRadialSigma a r θ) := by
  unfold heunSliceInvTimeNorm; rfl

/-- Conformal normal norm `Ñ = r^2 g^{t̃ t̃}` (`L1183`). -/
noncomputable def heunSliceConformalNorm (cfg : HeunConfig) (M a r θ : ℝ) : ℝ :=
  r ^ 2 * heunSliceInvTimeNorm cfg M a r θ
@[simp, grind =] theorem heunSliceConformalNorm_apply (cfg : HeunConfig) (M a r θ : ℝ) :
    heunSliceConformalNorm cfg M a r θ = r ^ 2 * heunSliceInvTimeNorm cfg M a r θ := by
  unfold heunSliceConformalNorm; rfl

/-- Extrinsic mean curvature `K(r, θ) = -(1/Σ) ∂_r (Δ h'(r)/√|g^{t̃ t̃}|)` (`eq:1187`). -/
noncomputable def heunSliceMeanCurvature (cfg : HeunConfig) (M a r θ : ℝ) : ℝ :=
  -(1 / kerrRadialSigma a r θ) *
    deriv (fun x ↦ kerrHorizonPoly M a x * heunSliceHDeriv cfg M a x /
      Real.sqrt |heunSliceInvTimeNorm cfg M a x θ|) r
@[simp, grind =] theorem heunSliceMeanCurvature_apply (cfg : HeunConfig) (M a r θ : ℝ) :
    heunSliceMeanCurvature cfg M a r θ = -(1 / kerrRadialSigma a r θ) *
      deriv (fun x ↦ kerrHorizonPoly M a x * heunSliceHDeriv cfg M a x /
        Real.sqrt |heunSliceInvTimeNorm cfg M a x θ|) r := by
  unfold heunSliceMeanCurvature; rfl

/-- Exact metric contraction consistency `g(n, n) = g^{t̃ t̃}` for `n = g⁻¹ *ᵥ (1, h', 0, 0)`. -/
theorem heunSliceInvTimeNorm_eq_metric_norm (cfg : HeunConfig) {M a r θ : ℝ}
    (hΔ : kerrHorizonPoly M a r ≠ 0) (hSig : kerrRadialSigma a r θ ≠ 0)
    (hs : Real.sin θ ≠ 0) :
    let ω : Fin 4 → ℝ := ![1, heunSliceHDeriv cfg M a r, 0, 0]
    let n : Fin 4 → ℝ := kerrBLInvMetric M a r θ *ᵥ ω
    n ⬝ᵥ (kerrBLMetric M a r θ *ᵥ n) = heunSliceInvTimeNorm cfg M a r θ := by
  intro ω n; dsimp only [n]
  rw [Matrix.mulVec_mulVec, kerrBLMetric_mul_inv hΔ hSig hs, Matrix.one_mulVec, dotProduct_comm]
  simp only [ω, dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrBLInvMetric_def,
    Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, heunSliceInvTimeNorm_apply]; ring

/-- Unified closed form `g^{t̃ t̃} = (a^2 sin^2 θ - PolyZero(cfg) PolyZero(cfg.dual)) / Σ`
on `r > r_h` across all eight configurations. -/
theorem heunSliceInvTimeNorm_eq_sub_polyZero (cfg : HeunConfig) {M a r θ : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    heunSliceInvTimeNorm cfg M a r θ =
      (a ^ 2 * Real.sin θ ^ 2 -
          heunSlicePolyZero cfg M a r * heunSlicePolyZero cfg.dual M a r) /
        kerrRadialSigma a r θ := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hΔ_ne : kerrHorizonPoly M a r ≠ 0 := by
    rw [kerrHorizonPoly_eq_mul_roots ha2 r]
    exact mul_ne_zero (sub_pos.mpr hr).ne' (sub_pos.mpr (hlt.trans hr)).ne'
  have h1 := (heunSliceLPlus_comp03 cfg hM ha ha0 hr).1
  have h2 := (heunSliceLPlus_comp03 cfg.dual hM ha ha0 hr).1; rw [heunSliceHDeriv_dual] at h2
  have hprod : heunSlicePolyZero cfg M a r * heunSlicePolyZero cfg.dual M a r =
      (r ^ 2 + a ^ 2) ^ 2 / kerrHorizonPoly M a r -
        kerrHorizonPoly M a r * heunSliceHDeriv cfg M a r ^ 2 := by
    rw [← h1, ← h2, mul_mul_mul_comm, heunSliceZeta_mul_dual cfg ha2 r]; field_simp [hΔ_ne]; ring
  rw [heunSliceInvTimeNorm_apply, hprod, kerrSigmaZero_apply]; field_simp [hΔ_ne]; ring

private noncomputable def sliceQ1 (cfg : HeunConfig) (M a : ℝ) : ℝ :=
  let κ := kerrSpinRatio M a
  match cfg with
  | .mmp | .ppm => 0 | .mmm | .ppp => 8 * M
  | .mpp | .pmm => 8 * M / (1 - κ ^ 2) | .mpm | .pmp => 8 * M * κ ^ 2 / (1 - κ ^ 2)
private def sliceSgn : HeunConfig → ℝ | .mpm | .pmp => 1 | _ => -1

private lemma heunSlice_invTimeNorm_affine (cfg : HeunConfig) (h1 : cfg ≠ .mmp) (h2 : cfg ≠ .ppm)
    {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    0 < sliceQ1 cfg M a ∧ (sliceSgn cfg = 1 ∨ sliceSgn cfg = -1) ∧ ∃ q0 : ℝ, ∀ r : ℝ,
      outerHorizonRadius M a < r → heunSliceInvTimeNorm cfg M a r θ =
        ((sliceSgn cfg * sliceQ1 cfg M a) * r + sliceSgn cfg * q0) /
          (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := by
  obtain ⟨_, hκ, h1κ, _, _, h2M, _, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  have h8M : 4 * outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2) = 8 * M := by
    rw [show 8 * M = 4 * (2 * M) by ring, h2M]; ring
  cases cfg with
  | mmp => exact absurd rfl h1 | ppm => exact absurd rfl h2
  | mmm | ppp =>
    refine ⟨by dsimp [sliceQ1]; linarith, Or.inr rfl, -(a ^ 2 * Real.sin θ ^ 2), fun r hr ↦ ?_⟩
    rw [heunSliceInvTimeNorm_eq_sub_polyZero _ hM ha ha0 hr, kerrRadialSigma_apply]
    simp [sliceSgn, sliceQ1, heunSlicePolyZero_apply, HeunConfig.dual_apply]; ring
  | mpp | pmm =>
    refine ⟨by dsimp [sliceQ1]; exact div_pos (by linarith) h1κ, Or.inr rfl,
      -(a ^ 2 * Real.sin θ ^ 2 + 8 * outerHorizonRadius M a ^ 2 *
        kerrSpinRatio M a ^ 2 * (1 + kerrSpinRatio M a ^ 2) / (1 - kerrSpinRatio M a ^ 2) ^ 2),
      fun r hr ↦ ?_⟩
    rw [heunSliceInvTimeNorm_eq_sub_polyZero _ hM ha ha0 hr, kerrRadialSigma_apply]
    simp only [sliceSgn, sliceQ1, heunSlicePolyZero_apply, HeunConfig.dual_apply]
    rw [← h8M]; field_simp [h1κ.ne']; ring
  | mpm | pmp =>
    refine ⟨by dsimp [sliceQ1]; exact div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero hκ)) h1κ,
      Or.inl rfl, a ^ 2 * Real.sin θ ^ 2 + 8 * outerHorizonRadius M a ^ 2 *
        kerrSpinRatio M a ^ 4 * (1 + kerrSpinRatio M a ^ 2) / (1 - kerrSpinRatio M a ^ 2) ^ 2,
      fun r hr ↦ ?_⟩
    rw [heunSliceInvTimeNorm_eq_sub_polyZero _ hM ha ha0 hr, kerrRadialSigma_apply]
    simp only [sliceSgn, sliceQ1, heunSlicePolyZero_apply, HeunConfig.dual_apply]
    rw [← h8M]; field_simp [h1κ.ne']; ring

private lemma tendsto_poly_div_sq (a b c : ℝ) :
    Tendsto (fun r : ℝ ↦ a + b / r + c / r ^ 2) atTop (𝓝 a) := by
  simpa using ((tendsto_const_nhds (x := a)).add (tendsto_div_atTop b)).add
    (((tendsto_div_atTop c).div_atTop tendsto_id).congr (fun r ↦ by dsimp; rw [div_div, sq]))

/-- Conformal norm on `.mmp`/`.ppm`: `Ñ = r^2 a^2 sin^2 θ / Σ > 0` (`a, sin θ ≠ 0`), tending to
`a^2 sin^2 θ` as `r → +∞` (`L1200`, without the spurious `r_h^2`). -/
theorem heunSliceConformalNorm_mmp_ppm {cfg : HeunConfig}
    (hcfg : cfg = .mmp ∨ cfg = .ppm) {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    (∀ r : ℝ, outerHorizonRadius M a < r →
      heunSliceConformalNorm cfg M a r θ =
        r ^ 2 * a ^ 2 * Real.sin θ ^ 2 / kerrRadialSigma a r θ ∧
      (Real.sin θ ≠ 0 → 0 < heunSliceConformalNorm cfg M a r θ)) ∧
    Tendsto (fun r ↦ heunSliceConformalNorm cfg M a r θ) atTop (𝓝 (a ^ 2 * Real.sin θ ^ 2)) := by
  have heq : ∀ r : ℝ, outerHorizonRadius M a < r →
      heunSliceConformalNorm cfg M a r θ =
        r ^ 2 * a ^ 2 * Real.sin θ ^ 2 / kerrRadialSigma a r θ := fun r hr ↦ by
    rw [heunSliceConformalNorm_apply, heunSliceInvTimeNorm_eq_sub_polyZero cfg hM ha ha0 hr]
    rcases hcfg with rfl | rfl <;>
      simp [heunSlicePolyZero_apply, HeunConfig.dual_apply] <;> ring
  refine ⟨fun r hr ↦ ⟨heq r hr, fun hs ↦ ?_⟩, ?_⟩
  · rw [heq r hr]; have hr0 := (outerHorizonRadius_pos hM a).trans hr
    exact div_pos (by positivity) (kerrRadialSigma_pos hr0.ne')
  · have hlim : Tendsto (fun r ↦ a ^ 2 * Real.sin θ ^ 2 /
        (1 + 0 / r + a ^ 2 * Real.cos θ ^ 2 / r ^ 2)) atTop (𝓝 (a ^ 2 * Real.sin θ ^ 2)) := by
      have h := (tendsto_const_nhds (x := a ^ 2 * Real.sin θ ^ 2)).div
        (tendsto_poly_div_sq 1 0 (a ^ 2 * Real.cos θ ^ 2)) one_ne_zero
      rwa [div_one] at h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (outerHorizonRadius M a))] with r hr
    have hr0 : r ≠ 0 := ((le_max_left 0 _).trans_lt hr).ne'
    rw [heq r ((le_max_right 0 _).trans_lt hr), kerrRadialSigma_apply, zero_div, add_zero,
      show 1 + a ^ 2 * Real.cos θ ^ 2 / r ^ 2 = (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) / r ^ 2 by
        field_simp [hr0], div_div_eq_mul_div]
    ring

/-- Counterexample refuting `L1200`: the printed `r_h^2` factor in `Ñ` and `Ñ|_∞` is spurious
whenever `r_h ≠ 1, r > r_h, a ≠ 0, sin θ ≠ 0` (witnessed at `M=5, a=3, r=10, θ=π/4`). -/
theorem l1200_printed_conformalNorm_counterexample :
    (∀ {M a r θ : ℝ}, 0 < M → |a| < M → a ≠ 0 → outerHorizonRadius M a < r →
      Real.sin θ ≠ 0 → outerHorizonRadius M a ≠ 1 →
      heunSliceConformalNorm .mmp M a r θ ≠ r ^ 2 * a ^ 2 * Real.sin θ ^ 2 /
        (outerHorizonRadius M a ^ 2 * kerrRadialSigma a r θ)) ∧
    (let M : ℝ := 5; let a : ℝ := 3; let r : ℝ := 10; let θ : ℝ := Real.pi / 4
     heunSliceConformalNorm .mmp M a r θ ≠ r ^ 2 * a ^ 2 * Real.sin θ ^ 2 /
       (outerHorizonRadius M a ^ 2 * kerrRadialSigma a r θ) ∧
     a ^ 2 * Real.sin θ ^ 2 ≠ a ^ 2 * Real.sin θ ^ 2 / outerHorizonRadius M a ^ 2) := by
  refine ⟨fun {M a r θ} hM ha ha0 hr hs hrh1 h_eq ↦ ?_, ?_⟩
  · rw [((heunSliceConformalNorm_mmp_ppm (Or.inl rfl) hM ha ha0).1 r hr).1] at h_eq
    have hr0 := (outerHorizonRadius_pos hM a).trans hr
    have hrh0 := outerHorizonRadius_pos hM a
    have hSig0 := kerrRadialSigma_pos (a := a) (θ := θ) hr0.ne'
    have hnum : r ^ 2 * a ^ 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
    have h' := congrArg (· * kerrRadialSigma a r θ / (r ^ 2 * a ^ 2 * Real.sin θ ^ 2)) h_eq
    field_simp [hSig0.ne', hrh0.ne', hnum] at h'
    exact hrh1 ((sq_eq_one_iff.mp h').resolve_right (by linarith))
  · intro M a r θ; obtain ⟨hM, ha, ha0, hrh, _, _, hsin2, _, hcos2⟩ := witness_5_3_setup
    rw [((heunSliceConformalNorm_mmp_ppm (Or.inl rfl) hM ha ha0).1 10
      (by rw [hrh]; norm_num)).1, kerrRadialSigma_apply, hrh, hcos2, hsin2]
    constructor <;> norm_num

/-- Asymptotic conformal norm `Ñ / r → c` and eventual signature (`g^{t̃ t̃} < 0` spacelike for
`.mmm/.ppp/.mpp/.pmm`, `g^{t̃ t̃} > 0` timelike for `.mpm/.pmp`) (`L1217, L1226, L1230`). -/
theorem heunSliceConformalNorm_tendsto_i0_iPlusMinus (cfg : HeunConfig) (hcfg : cfg ≠ .mmp)
    (hcfg' : cfg ≠ .ppm) {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    let c : ℝ := match cfg with
      | .mmp | .ppm => 0 | .mmm | .ppp => -8 * M
      | .mpp | .pmm => -4 * rh * (1 + κ ^ 2) / (1 - κ ^ 2)
      | .mpm | .pmp => 4 * rh * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2)
    Tendsto (fun r ↦ heunSliceConformalNorm cfg M a r θ / r) atTop (𝓝 c) ∧
      (cfg ∈ ([HeunConfig.mmm, .ppp, .mpp, .pmm] : List HeunConfig) →
        ∀ᶠ r in atTop, heunSliceInvTimeNorm cfg M a r θ < 0) ∧
      (cfg ∈ ([HeunConfig.mpm, .pmp] : List HeunConfig) →
        ∀ᶠ r in atTop, 0 < heunSliceInvTimeNorm cfg M a r θ) := by
  intro rh κ c
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, _, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  obtain ⟨_, _, q0, hinv⟩ := heunSlice_invTimeNorm_affine (θ := θ) cfg hcfg hcfg' hM ha ha0
  have hc_match : ∀ r, rh < r → heunSliceInvTimeNorm cfg M a r θ =
      (c * r + sliceSgn cfg * q0) / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := fun r hr ↦ by
    rw [hinv r hr]; cases cfg with
    | mmp => exact absurd rfl hcfg | ppm => exact absurd rfl hcfg'
    | mmm | ppp => dsimp only [c, sliceSgn, sliceQ1]; ring
    | mpp | pmm | mpm | pmp => dsimp only [c, sliceSgn, sliceQ1, κ]; rw [show 8 * M =
        4 * rh * (1 + kerrSpinRatio M a ^ 2) by linarith [h2M]]; ring
  have hlim : Tendsto (fun r ↦ heunSliceConformalNorm cfg M a r θ / r) atTop (𝓝 c) := by
    have hq : Tendsto (fun r ↦ (c + sliceSgn cfg * q0 / r + 0 / r ^ 2) /
        (1 + 0 / r + a ^ 2 * Real.cos θ ^ 2 / r ^ 2)) atTop (𝓝 c) := by
      have h := (tendsto_poly_div_sq c (sliceSgn cfg * q0) 0).div
        (tendsto_poly_div_sq 1 0 (a ^ 2 * Real.cos θ ^ 2)) one_ne_zero
      rwa [div_one] at h
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 rh)] with r hr
    have hr0 : r ≠ 0 := ((le_max_left 0 rh).trans_lt hr).ne'
    rw [heunSliceConformalNorm_apply, hc_match r ((le_max_right 0 rh).trans_lt hr)]
    simp only [zero_div, add_zero]
    rw [show c + sliceSgn cfg * q0 / r = (c * r + sliceSgn cfg * q0) / r by field_simp [hr0],
      show 1 + a ^ 2 * Real.cos θ ^ 2 / r ^ 2 = (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) / r ^ 2 by
        field_simp [hr0], div_div_div_eq, ← mul_div_assoc (r ^ 2), div_div,
      mul_comm (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) r, mul_comm (r ^ 2) (c * r + sliceSgn cfg * q0)]
  have hdivr : ∀ᶠ r in atTop, heunSliceConformalNorm cfg M a r θ / r =
      r * heunSliceInvTimeNorm cfg M a r θ := by
    filter_upwards [eventually_gt_atTop 0] with r hr0
    rw [heunSliceConformalNorm_apply]; field_simp [hr0.ne']
  refine ⟨hlim, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hc_neg : c < 0 := by
      rcases (by simpa using hmem : cfg = .mmm ∨ cfg = .ppp ∨ cfg = .mpp ∨ cfg = .pmm) with
        rfl | rfl | rfl | rfl <;> dsimp only [c] <;>
        first | linarith | exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg κ]) h1κ
    filter_upwards [hlim (Iio_mem_nhds hc_neg), hdivr, eventually_gt_atTop 0] with r hlt hdv hr0
    change heunSliceConformalNorm cfg M a r θ / r < 0 at hlt; rw [hdv] at hlt
    exact (mul_neg_iff.mp hlt).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hr0.asymm
  · have hc_pos : 0 < c := by
      rcases (by simpa using hmem : cfg = .mpm ∨ cfg = .pmp) with rfl | rfl <;> dsimp only [c] <;>
        exact div_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hκ)) hκ2) h1κ
    filter_upwards [hlim (Ioi_mem_nhds hc_pos), hdivr, eventually_gt_atTop 0] with r hgt hdv hr0
    change 0 < heunSliceConformalNorm cfg M a r θ / r at hgt; rw [hdv] at hgt
    exact (mul_pos_iff.mp hgt).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hr0.asymm

private lemma deriv_quad_div_sqrt_linear {a2 a1 a0 q1 q0 s0 r : ℝ}
    (hQr : 0 < q1 * r + q0) (hSr : 0 < r ^ 2 + s0) :
    let P := fun x : ℝ ↦ a2 * x ^ 2 + a1 * x + a0; let Q := fun x : ℝ ↦ q1 * x + q0;
    let S := fun x : ℝ ↦ x ^ 2 + s0;
    -(1 / S r) * deriv (fun x ↦ P x / Real.sqrt (Q x / S x)) r =
      -(2 * (2 * a2 * r + a1) * Q r * S r - P r * (q1 * S r - Q r * (2 * r))) /
        (2 * Q r * S r ^ 2 * Real.sqrt (Q r / S r)) := by
  intro P Q S
  have hsqrt_ne : Real.sqrt (Q r / S r) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hQr hSr)).ne'
  have hdP : HasDerivAt P (2 * a2 * r + a1) r :=
    ((((hasDerivAt_pow 2 r).const_mul a2).add ((hasDerivAt_id' r).const_mul a1)).add
      (hasDerivAt_const r a0)).congr_deriv (by ring)
  have hdQ : HasDerivAt Q q1 r :=
    (((hasDerivAt_id' r).const_mul q1).add (hasDerivAt_const r q0)).congr_deriv (by ring)
  have hdS : HasDerivAt S (2 * r) r :=
    ((hasDerivAt_pow 2 r).add (hasDerivAt_const r s0)).congr_deriv (by ring)
  have hd := hdP.div ((hdQ.div hdS hSr.ne').sqrt (div_pos hQr hSr).ne') hsqrt_ne
  rw [show (fun x ↦ P x / Real.sqrt (Q x / S x)) = P / fun y ↦ Real.sqrt ((Q / S) y) from rfl,
    hd.deriv]; dsimp only [Pi.div_def, Q, S] at hsqrt_ne ⊢
  generalize hu : Real.sqrt ((q1 * r + q0) / (r ^ 2 + s0)) = u at hsqrt_ne ⊢
  have hu2 : u ^ 2 = (q1 * r + q0) / (r ^ 2 + s0) := hu ▸ Real.sq_sqrt (div_pos hQr hSr).le
  calc -(1 / (r ^ 2 + s0)) * (((2 * a2 * r + a1) * u - P r * ((q1 * (r ^ 2 + s0) -
          (q1 * r + q0) * (2 * r)) / (r ^ 2 + s0) ^ 2 / (2 * u))) / u ^ 2)
      = -(2 * (2 * a2 * r + a1) * u ^ 2 * (r ^ 2 + s0) ^ 2 - P r * (q1 * (r ^ 2 + s0) -
          (q1 * r + q0) * (2 * r))) / (2 * u ^ 3 * (r ^ 2 + s0) ^ 3) := by
        field_simp [hSr.ne', hsqrt_ne]
    _ = _ := by rw [show u ^ 3 = u ^ 2 * u by ring, hu2]; field_simp [hQr.ne', hSr.ne', hsqrt_ne]

private lemma tendsto_meanCurv_null {a2 a1 a0 q0 s0 : ℝ} (hq0 : 0 < q0) (_hs0 : 0 ≤ s0)
    {f : ℝ → ℝ} (hf : ∀ᶠ r in atTop, f r =
      -(2 * (2 * a2 * r + a1) * q0 * (r ^ 2 + s0) -
          (a2 * r ^ 2 + a1 * r + a0) * (-(q0 * (2 * r)))) /
        (2 * q0 * (r ^ 2 + s0) ^ 2 * Real.sqrt (q0 / (r ^ 2 + s0)))) :
    Tendsto f atTop (𝓝 (-3 * a2 / Real.sqrt q0)) := by
  have hs := tendsto_poly_div_sq 1 0 s0
  have htop : Tendsto (fun r ↦ -2 * q0 * ((2 * a2 + a1 / r + 0 / r ^ 2) *
      (1 + 0 / r + s0 / r ^ 2) + (a2 + a1 / r + a0 / r ^ 2))) atTop (𝓝 (-6 * q0 * a2)) := by
    rw [show -6 * q0 * a2 = -2 * q0 * (2 * a2 * 1 + a2) by ring]
    exact tendsto_const_nhds.mul (((tendsto_poly_div_sq (2 * a2) a1 0).mul hs).add
      (tendsto_poly_div_sq a2 a1 a0))
  have hbot : Tendsto (fun r ↦ 2 * q0 * Real.sqrt q0 * (1 + 0 / r + s0 / r ^ 2) ^ 2 /
      Real.sqrt (1 + 0 / r + s0 / r ^ 2)) atTop (𝓝 (2 * q0 * Real.sqrt q0)) := by
    have h := (tendsto_const_nhds (x := 2 * q0 * Real.sqrt q0).mul (hs.pow 2)).div
      ((Real.continuous_sqrt.tendsto 1).comp hs) (by norm_num)
    rwa [one_pow, mul_one, Real.sqrt_one, div_one] at h
  have hlim := htop.div hbot (by positivity)
  rw [show -6 * q0 * a2 / (2 * q0 * Real.sqrt q0) = -3 * a2 / Real.sqrt q0 by
    field_simp [hq0.ne', (Real.sqrt_pos.mpr hq0).ne']; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [hf, eventually_gt_atTop 0] with r hfr hr0
  have hS : 0 < r ^ 2 + s0 := by positivity
  have hS1 : 0 < 1 + 0 / r + s0 / r ^ 2 := by rw [zero_div, add_zero]; positivity
  have hsq : Real.sqrt (q0 / (r ^ 2 + s0)) =
      Real.sqrt q0 / (r * Real.sqrt (1 + 0 / r + s0 / r ^ 2)) := by
    rw [Real.sqrt_div hq0.le, show r ^ 2 + s0 = r ^ 2 * (1 + 0 / r + s0 / r ^ 2) by
      field_simp [hr0.ne']; ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
  dsimp only [Pi.div_def]; rw [hfr, hsq]; field_simp [hr0.ne', hq0.ne', hS.ne', hS1.ne',
    (Real.sqrt_pos.mpr hq0).ne', (Real.sqrt_pos.mpr hS1).ne']; ring

private lemma tendsto_sqrt_mul_meanCurv_linear {a2 a1 a0 q1 q0 s0 : ℝ} (hq1 : 0 < q1)
    (hs0 : 0 ≤ s0) {f : ℝ → ℝ} (hf : ∀ᶠ r in atTop, f r =
      -(2 * (2 * a2 * r + a1) * (q1 * r + q0) * (r ^ 2 + s0) -
          (a2 * r ^ 2 + a1 * r + a0) * (q1 * (r ^ 2 + s0) - (q1 * r + q0) * (2 * r))) /
        (2 * (q1 * r + q0) * (r ^ 2 + s0) ^ 2 * Real.sqrt ((q1 * r + q0) / (r ^ 2 + s0)))) :
    Tendsto (fun r ↦ Real.sqrt r * f r) atTop (𝓝 (-5 * a2 / (2 * Real.sqrt q1))) := by
  have hs := tendsto_poly_div_sq 1 0 s0; have hq := tendsto_poly_div_sq q1 q0 0
  have htop : Tendsto (fun r : ℝ ↦ -(2 * (2 * a2 + a1 / r + 0 / r ^ 2) *
        (q1 + q0 / r + 0 / r ^ 2) * (1 + 0 / r + s0 / r ^ 2) - (a2 + a1 / r + a0 / r ^ 2) *
        (q1 * (1 + 0 / r + s0 / r ^ 2) - (q1 + q0 / r + 0 / r ^ 2) * 2)))
      atTop (𝓝 (-5 * a2 * q1)) := by
    rw [show -5 * a2 * q1 = -(2 * (2 * a2) * q1 * 1 - a2 * (q1 * 1 - q1 * 2)) by ring]
    exact (((((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_poly_div_sq (2 * a2) a1 0)).mul
      hq).mul hs).sub ((tendsto_poly_div_sq a2 a1 a0).mul
        (((tendsto_const_nhds (x := q1)).mul hs).sub (hq.mul tendsto_const_nhds)))).neg
  have hq_div : Tendsto (fun r : ℝ ↦ (q1 + q0 / r + 0 / r ^ 2) /
      (1 + 0 / r + s0 / r ^ 2)) atTop (𝓝 q1) := by
    have h := hq.div hs one_ne_zero; rwa [div_one] at h
  have hbot : Tendsto (fun r : ℝ ↦ 2 * (q1 + q0 / r + 0 / r ^ 2) *
      (1 + 0 / r + s0 / r ^ 2) ^ 2 * Real.sqrt ((q1 + q0 / r + 0 / r ^ 2) /
        (1 + 0 / r + s0 / r ^ 2))) atTop (𝓝 (2 * q1 * Real.sqrt q1)) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).mul hq).mul (hs.pow 2)).mul
      ((Real.continuous_sqrt.tendsto q1).comp hq_div)
    rwa [one_pow, mul_one] at h
  have hlim := htop.div hbot (by positivity)
  rw [show -5 * a2 * q1 / (2 * q1 * Real.sqrt q1) = -5 * a2 / (2 * Real.sqrt q1) by
    field_simp [hq1.ne', (Real.sqrt_pos.mpr hq1).ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [hf, eventually_gt_atTop 0, hq (Ioi_mem_nhds (half_lt_self hq1))] with
    r hfr hr0 hqr
  change q1 / 2 < q1 + q0 / r + 0 / r ^ 2 at hqr; simp only [zero_div, add_zero] at hqr ⊢
  have hqr0 : 0 < q1 + q0 / r := (half_pos hq1).trans hqr
  have hS1 : 0 < 1 + s0 / r ^ 2 := by positivity
  have hQ : 0 < q1 * r + q0 := by
    rw [show q1 * r + q0 = r * (q1 + q0 / r) by field_simp [hr0.ne']]; exact mul_pos hr0 hqr0
  have hSig : 0 < r ^ 2 + s0 := by positivity
  have hsq : Real.sqrt ((q1 * r + q0) / (r ^ 2 + s0)) =
      Real.sqrt ((q1 + q0 / r) / (1 + s0 / r ^ 2)) / Real.sqrt r := by
    rw [show (q1 * r + q0) / (r ^ 2 + s0) = ((q1 + q0 / r) / (1 + s0 / r ^ 2)) / r by
      field_simp [hr0.ne'], Real.sqrt_div (div_nonneg hqr0.le hS1.le)]
  have hS_ne : Real.sqrt ((q1 + q0 / r) / (1 + s0 / r ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hqr0 hS1)).ne'
  dsimp only [Pi.div_def]; rw [hfr, hsq]
  field_simp [hr0.ne', (Real.sqrt_pos.mpr hr0).ne', hQ.ne', hSig.ne', hqr0.ne',
    hS1.ne', hS_ne]; rw [Real.sq_sqrt hr0.le]; ring

private lemma delta_hDeriv_quadratic (cfg : HeunConfig) {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) : ∃ a1 a0 : ℝ, ∀ r : ℝ, outerHorizonRadius M a < r →
      kerrHorizonPoly M a r * heunSliceHDeriv cfg M a r =
        (table3SliceParams cfg M a).aInf * r ^ 2 + a1 * r + a0 := by
  obtain ⟨hrh, _, h1κ, hκ2, ha_eq, h2M, hrc_eq, hoc, hoh, hkc, hkh⟩ :=
    kerr_real_rates_setup hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  set rh := outerHorizonRadius M a; set κ := kerrSpinRatio M a
  set c2 := rh * (1 + κ ^ 2) / (1 - κ ^ 2); set sH : ℝ := if cfg.isMuHPlus then 1 else -1
  let A : ℝ := if cfg.isMuHPlus = cfg.isMuCPlus then sH * (2 * M) else sH * c2 * (1 + κ ^ 2)
  let B : ℝ := if cfg.isMuHPlus = cfg.isMuCPlus then 0 else -(sH * c2 * (2 * rh * κ ^ 2))
  refine ⟨-2 * M * (table3SliceParams cfg M a).aInf + A,
    (table3SliceParams cfg M a).aInf * a ^ 2 + B, fun r hr ↦ ?_⟩
  have hΔ : kerrHorizonPoly M a r = (r - rh) * (r - innerHorizonRadius M a) :=
    kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r
  have halg := (poly_delta_h_xi_alg cfg.isMuHPlus cfg.isMuCPlus cfg.isNuPlus hrh.ne' h1κ.ne'
    hκ2.ne' (sub_pos.mpr hlt).ne' (sub_pos.mpr hr).ne' (sub_pos.mpr (hlt.trans hr)).ne'
    ha_eq h2M hrc_eq hkh hkc hoh hoc).1
  have heq : kerrHorizonPoly M a r * heunSliceHDeriv cfg M a r =
      (table3SliceParams cfg M a).aInf * kerrHorizonPoly M a r + (A * r + B) := by
    dsimp only [A, B, sH, c2]; cases cfg <;> simp only [heunSliceHDeriv_apply,
      table3SliceParams_aInf, table3SliceParams_bh, table3SliceParams_bc, heunConfig_bools,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hΔ] at halg ⊢ <;>
      linear_combination halg
  rw [heq, kerrHorizonPoly_apply]; ring

private lemma meanCurvature_eq_deriv_ratio (cfg : HeunConfig) {M a r θ a1 a0 q1 q0 s0 : ℝ}
    (hs0 : s0 = a ^ 2 * Real.cos θ ^ 2) (hQr : 0 < q1 * r + q0) (hSr : 0 < r ^ 2 + s0)
    (hP : ∀ᶠ x in 𝓝 r, kerrHorizonPoly M a x * heunSliceHDeriv cfg M a x =
      (table3SliceParams cfg M a).aInf * x ^ 2 + a1 * x + a0)
    (hQ : ∀ᶠ x in 𝓝 r, |heunSliceInvTimeNorm cfg M a x θ| = (q1 * x + q0) / (x ^ 2 + s0)) :
    heunSliceMeanCurvature cfg M a r θ =
      -(2 * (2 * (table3SliceParams cfg M a).aInf * r + a1) * (q1 * r + q0) * (r ^ 2 + s0) -
          ((table3SliceParams cfg M a).aInf * r ^ 2 + a1 * r + a0) *
            (q1 * (r ^ 2 + s0) - (q1 * r + q0) * (2 * r))) /
        (2 * (q1 * r + q0) * (r ^ 2 + s0) ^ 2 * Real.sqrt ((q1 * r + q0) / (r ^ 2 + s0))) := by
  have hev : (fun x ↦ kerrHorizonPoly M a x * heunSliceHDeriv cfg M a x /
        Real.sqrt |heunSliceInvTimeNorm cfg M a x θ|) =ᶠ[𝓝 r]
      (fun x ↦ ((table3SliceParams cfg M a).aInf * x ^ 2 + a1 * x + a0) /
        Real.sqrt ((q1 * x + q0) / (x ^ 2 + s0))) := by
    filter_upwards [hP, hQ] with x hxP hxQ; rw [hxP, hxQ]
  rw [heunSliceMeanCurvature_apply, hev.deriv_eq,
    show kerrRadialSigma a r θ = r ^ 2 + s0 by rw [kerrRadialSigma_apply, hs0]]
  exact deriv_quad_div_sqrt_linear hQr hSr

/-- Mean curvature limits on `.mmp`/`.ppm`: `K → 3 / (|a| |sin θ|) > 0` for `.mmp` and
`-3 / (|a| |sin θ|) < 0` for `.ppm` (`eq:1187`, `L1189`, `L1200`). -/
theorem heunSliceMeanCurvature_tendsto_mmp_ppm {cfg : HeunConfig}
    (hcfg : cfg = .mmp ∨ cfg = .ppm) {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hs : Real.sin θ ≠ 0) :
    Tendsto (fun r ↦ heunSliceMeanCurvature cfg M a r θ) atTop
      (𝓝 (-(3 * (table3SliceParams cfg M a).aInf) / (|a| * |Real.sin θ|))) := by
  obtain ⟨a1, a0, hP⟩ := delta_hDeriv_quadratic cfg hM ha ha0
  set q0 := a ^ 2 * Real.sin θ ^ 2; set s0 := a ^ 2 * Real.cos θ ^ 2
  have hs0 : 0 ≤ s0 := by dsimp [s0]; positivity
  have hq0 : 0 < q0 := mul_pos (sq_pos_of_ne_zero ha0) (sq_pos_of_ne_zero hs)
  rw [← show -3 * (table3SliceParams cfg M a).aInf / Real.sqrt q0 =
      -(3 * (table3SliceParams cfg M a).aInf) / (|a| * |Real.sin θ|) by
    rw [show Real.sqrt q0 = |a| * |Real.sin θ| by
      dsimp only [q0]; rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]]
    ring]
  refine tendsto_meanCurv_null (a1 := a1) (a0 := a0) hq0 hs0 ?_
  filter_upwards [eventually_gt_atTop (max 0 (outerHorizonRadius M a))] with r hr
  have hr0 : 0 < r := (le_max_left 0 (outerHorizonRadius M a)).trans_lt hr
  have hr_rh := (le_max_right 0 (outerHorizonRadius M a)).trans_lt hr
  simpa only [zero_mul, zero_add, zero_sub] using meanCurvature_eq_deriv_ratio cfg
    (s0 := s0) (q1 := 0) (q0 := q0) rfl (by rw [zero_mul, zero_add]; exact hq0) (by positivity)
    (Filter.mem_of_superset (Ioi_mem_nhds hr_rh) fun x hx ↦ hP x hx)
    (Filter.mem_of_superset (Ioi_mem_nhds hr_rh) fun x hx ↦ by
      have hx0 : 0 < x := (outerHorizonRadius_pos hM a).trans hx
      change |heunSliceInvTimeNorm cfg M a x θ| = (0 * x + q0) / (x ^ 2 + s0)
      rw [heunSliceInvTimeNorm_eq_sub_polyZero cfg hM ha ha0 hx, kerrRadialSigma_apply]
      have hnorm : (a ^ 2 * Real.sin θ ^ 2 - heunSlicePolyZero cfg M a x *
          heunSlicePolyZero cfg.dual M a x) / (x ^ 2 + a ^ 2 * Real.cos θ ^ 2) =
          q0 / (x ^ 2 + s0) := by
        rcases hcfg with rfl | rfl <;> simp [heunSlicePolyZero_apply, HeunConfig.dual_apply, q0, s0]
      rw [hnorm, abs_of_pos (div_pos hq0 (by positivity)), zero_mul, zero_add])

private lemma mmp_ppm_meanCurv_signs {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hs : Real.sin θ ≠ 0) : ∃ Ku Kv : ℝ, 0 < Ku ∧ Kv < 0 ∧
      Tendsto (fun r ↦ heunSliceMeanCurvature .mmp M a r θ) atTop (𝓝 Ku) ∧
      Tendsto (fun r ↦ heunSliceMeanCurvature .ppm M a r θ) atTop (𝓝 Kv) ∧
      (∀ᶠ r in atTop, 0 < heunSliceMeanCurvature .mmp M a r θ ∧
        heunSliceMeanCurvature .ppm M a r θ < 0) := by
  have h1 := heunSliceMeanCurvature_tendsto_mmp_ppm (cfg := .mmp) (Or.inl rfl) hM ha ha0 hs
  have h2 := heunSliceMeanCurvature_tendsto_mmp_ppm (cfg := .ppm) (Or.inr rfl) hM ha ha0 hs
  simp only [table3SliceParams_aInf, heunConfig_bools, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hKu : 0 < -(3 * (-1 : ℝ)) / (|a| * |Real.sin θ|) :=
    div_pos (by norm_num) (mul_pos (abs_pos.mpr ha0) (abs_pos.mpr hs))
  have hKv : -(3 * (1 : ℝ)) / (|a| * |Real.sin θ|) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (mul_pos (abs_pos.mpr ha0) (abs_pos.mpr hs))
  exact ⟨_, _, hKu, hKv, h1, h2,
    (h1.eventually (Ioi_mem_nhds hKu)).and (h2.eventually (Iio_mem_nhds hKv))⟩

/-- Counterexample refuting the mean-curvature sign claims in `L1189` and `L1200`: under
`eq:1187`, `K(u = const) → +3/(|a||sin θ|) > 0` and `K(v = const) → -3/(|a||sin θ|) < 0`. -/
theorem l1189_l1200_meanCurvature_sign_counterexample :
    (∀ {M a θ : ℝ}, 0 < M → |a| < M → a ≠ 0 → Real.sin θ ≠ 0 →
      ∃ Ku Kv : ℝ, 0 < Ku ∧ Kv < 0 ∧
        Tendsto (fun r ↦ heunSliceMeanCurvature .mmp M a r θ) atTop (𝓝 Ku) ∧
        Tendsto (fun r ↦ heunSliceMeanCurvature .ppm M a r θ) atTop (𝓝 Kv) ∧
        (∀ᶠ r in atTop, 0 < heunSliceMeanCurvature .mmp M a r θ ∧
          heunSliceMeanCurvature .ppm M a r θ < 0)) ∧
    (let M : ℝ := 5; let a : ℝ := 3; let θ : ℝ := Real.pi / 4
     ∀ᶠ r in atTop, 0 < heunSliceMeanCurvature .mmp M a r θ ∧
       heunSliceMeanCurvature .ppm M a r θ < 0) :=
  ⟨fun hM ha ha0 hs ↦ mmp_ppm_meanCurv_signs hM ha ha0 hs, by
    obtain ⟨hM, ha, ha0, _, _, _, _, hs, _⟩ := witness_5_3_setup
    exact (mmp_ppm_meanCurv_signs hM ha ha0 hs).choose_spec.choose_spec.2.2.2.2⟩

/-- Mean curvature asymptotics `√r K(r, θ) → c` for all six `i^0 / i^±` configurations
(`L1217, L1226, L1230`). -/
theorem heunSliceMeanCurvature_tendsto_i0_iPlusMinus (cfg : HeunConfig) (hcfg : cfg ≠ .mmp)
    (hcfg' : cfg ≠ .ppm) {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let κ := kerrSpinRatio M a
    let lim : ℝ := match cfg with
      | .mmp | .ppm => 0
      | .mmm => -5 / (4 * Real.sqrt (2 * M)) | .ppp => 5 / (4 * Real.sqrt (2 * M))
      | .mpp => 5 * Real.sqrt (1 - κ ^ 2) / (4 * Real.sqrt (2 * M))
      | .pmm => -(5 * Real.sqrt (1 - κ ^ 2) / (4 * Real.sqrt (2 * M)))
      | .mpm => -(5 * Real.sqrt (1 - κ ^ 2) / (4 * |κ| * Real.sqrt (2 * M)))
      | .pmp => 5 * Real.sqrt (1 - κ ^ 2) / (4 * |κ| * Real.sqrt (2 * M))
    Tendsto (fun r ↦ Real.sqrt r * heunSliceMeanCurvature cfg M a r θ) atTop (𝓝 lim) := by
  intro κ lim; obtain ⟨_, hκ, h1κ, _, _, _, _, _, _, _, _⟩ := kerr_real_rates_setup hM ha ha0
  obtain ⟨a1, a0, hP⟩ := delta_hDeriv_quadratic cfg hM ha ha0
  obtain ⟨hq1, hsgn, q0, hfn⟩ := heunSlice_invTimeNorm_affine (θ := θ) cfg hcfg hcfg' hM ha ha0
  set rh := outerHorizonRadius M a; set s0 := a ^ 2 * Real.cos θ ^ 2
  have hs0 : 0 ≤ s0 := by dsimp [s0]; positivity
  have hs2M : Real.sqrt (8 * M) = 2 * Real.sqrt (2 * M) := by
    rw [show 8 * M = 2 ^ 2 * (2 * M) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs1 : Real.sqrt (1 - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1κ).ne'
  have hs2 : Real.sqrt (2 * M) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hlim_eq :
      -5 * (table3SliceParams cfg M a).aInf / (2 * Real.sqrt (sliceQ1 cfg M a)) = lim := by
    cases cfg with
    | mmp => exact absurd rfl hcfg | ppm => exact absurd rfl hcfg'
    | mmm | ppp =>
      simp only [sliceQ1, lim, table3SliceParams_aInf, heunConfig_bools,
        Bool.false_eq_true, ↓reduceIte, hs2M]; ring
    | mpp | pmm =>
      simp only [sliceQ1, lim, κ, table3SliceParams_aInf, heunConfig_bools,
        Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
      rw [Real.sqrt_div (by linarith), hs2M]; field_simp [hs1, hs2]; ring
    | mpm | pmp =>
      simp only [sliceQ1, lim, κ, table3SliceParams_aInf, heunConfig_bools,
        Bool.false_eq_true, ↓reduceIte] at hκ hs1 ⊢
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hs2M, Real.sqrt_sq_eq_abs]
      field_simp [hs1, hs2, (abs_pos.mpr hκ).ne']; ring
  have hev_abs : ∀ᶠ x in atTop, |heunSliceInvTimeNorm cfg M a x θ| =
      (sliceQ1 cfg M a * x + q0) / (x ^ 2 + s0) ∧ 0 < sliceQ1 cfg M a * x + q0 := by
    filter_upwards [eventually_gt_atTop (max (max 0 rh) (-q0 / sliceQ1 cfg M a))] with x hx
    have hx_rh : rh < x := ((le_max_right 0 rh).trans (le_max_left _ _)).trans_lt hx
    have hx0 : 0 < x := ((le_max_left 0 rh).trans (le_max_left _ _)).trans_lt hx
    have hpos : 0 < sliceQ1 cfg M a * x + q0 := by
      have hm := (div_lt_iff₀ hq1).mp ((le_max_right _ _).trans_lt hx); linarith
    have hSig : 0 < x ^ 2 + s0 := by linarith [sq_pos_of_ne_zero hx0.ne']
    rw [hfn x hx_rh]; rcases hsgn with h | h <;> rw [h]
    · rw [abs_of_pos (div_pos (by linarith) hSig)]; exact ⟨by ring_nf, hpos⟩
    · rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hSig)]; exact ⟨by ring_nf, hpos⟩
  rw [← hlim_eq]
  refine tendsto_sqrt_mul_meanCurv_linear (a1 := a1) (a0 := a0) (q0 := q0) hq1 hs0 ?_
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp (hev_abs.and (eventually_gt_atTop (max 0 rh)))
  filter_upwards [eventually_gt_atTop R0] with r hrR
  have hr_gt0 : 0 < r := (le_max_left 0 rh).trans_lt (hR0 r hrR.le).2
  exact meanCurvature_eq_deriv_ratio cfg (s0 := s0) (q1 := sliceQ1 cfg M a) (q0 := q0) rfl
    (hR0 r hrR.le).1.2 (by positivity) (Filter.mem_of_superset (Ioi_mem_nhds hrR) fun x hx ↦
      hP x ((le_max_right 0 rh).trans_lt (hR0 x hx.le).2))
    (Filter.mem_of_superset (Ioi_mem_nhds hrR) fun x hx ↦ (hR0 x hx.le).1.1)

/-! ### Non-Vacuity Witness -/

/-- Intended-domain non-vacuity witness on `(M=5, a=3, s=-2, ω=1/3, m=2, θ=π/4, r=10)`
verifying Table 3 constraints, horizon-generator classification, and exact `g^{t̃ t̃}` signs
across all eight configurations. -/
theorem heunSlices_nonvacuity_witness :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let ω : ℂ := (1 / 3 : ℂ)
    let m : ℝ := 2; let θ : ℝ := Real.pi / 4; let r : ℝ := 10
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ outerHorizonRadius M a < r ∧
      (∀ cfg : HeunConfig,
        (2 * M * (table3SliceParams cfg M a).bInf = (table3SliceParams cfg M a).bh / (2 *
          outerSurfaceGravity M a) + (table3SliceParams cfg M a).bc /
          (2 * innerSurfaceGravity M a) ∧ (table3SliceParams cfg M a).cInf =
          (table3SliceParams cfg M a).ch * horizonAngularVelocity M a / (2 *
          outerSurfaceGravity M a) + (table3SliceParams cfg M a).cc *
          innerAngularVelocity M a / (2 * innerSurfaceGravity M a)) ∧
        ((heunSliceLPlusPoly cfg M a (outerHorizonRadius M a) θ 1 = 0 ∧
          heunSliceLPlusPoly cfg M a (outerHorizonRadius M a) θ 0 ≠ 0) ↔
          cfg.isMuHPlus = true) ∧
        HasDerivAt (heunSliceRadialFactor cfg M a s m ω)
          ((heunNu (outerHorizonRadius M a) (kerrSpinRatio M a) ω cfg.isNuPlus /
            ((outerHorizonRadius M a : ℂ) - innerHorizonRadius M a) +
            heunMuC M a s m ω cfg.isMuCPlus / ((r : ℂ) - innerHorizonRadius M a) +
            heunMuH M a s m ω cfg.isMuHPlus / ((r : ℂ) - outerHorizonRadius M a)) *
            heunSliceRadialFactor cfg M a s m ω r) r) ∧
      (0 < heunSliceInvTimeNorm .mmp M a r θ ∧ 0 < heunSliceInvTimeNorm .ppm M a r θ ∧
        heunSliceInvTimeNorm .mmm M a r θ < 0 ∧ heunSliceInvTimeNorm .ppp M a r θ < 0 ∧
        heunSliceInvTimeNorm .mpp M a r θ < 0 ∧ heunSliceInvTimeNorm .pmm M a r θ < 0 ∧
        0 < heunSliceInvTimeNorm .mpm M a r θ ∧ 0 < heunSliceInvTimeNorm .pmp M a r θ) := by
  intro M a s ω m θ r; obtain ⟨hM, ha, ha0, hrh, _, hκ, hsin, _, _⟩ := witness_5_3_setup
  have hr : outerHorizonRadius M a < r := by dsimp [M, a, r]; rw [hrh]; norm_num
  refine ⟨hM, ha, ha0, hr, fun cfg ↦ ⟨table3_constraints cfg hM ha ha0,
    (heunSlice_horizon_generators cfg hM ha ha0).1,
    hasDerivAt_heunSliceRadialFactor cfg hM ha ha0 ω hr⟩, ?_⟩
  have hSig : 0 < kerrRadialSigma a r θ := by rw [kerrRadialSigma_apply]; dsimp [a, r]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [heunSliceInvTimeNorm_eq_sub_polyZero _ hM ha ha0 hr]
     first | refine div_pos ?_ hSig | refine div_neg_of_neg_of_pos ?_ hSig
     simp only [θ, r, heunSlicePolyZero_apply, HeunConfig.dual_apply, hsin]
     try rw [hrh, hκ]
     norm_num)

end Papers.arxiv_2411_19740
