module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.MetricEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Contraction Constants, Barrier Function, and Iteration Thresholds

Defines the explicit constants (`diffConstC`, `diffConstC1`, `diffConstK`, `diffConstC7`,
`diffConstC8`, `charSepConst`), the contraction factor `contractionFactor` (`F(x)`), the barrier
function `barrierPhi` (`Φ(x)`), the uniform iteration constant `iterStepConst`, and the smallness
threshold `xTilde`, together with monotonicity, positivity, and identity bridges to `estCMain`,
inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `diffConstC`, `diffConstC1`, `diffConstK`, `diffConstC7`, `diffConstC8`, `charSepConst`
- `contractionFactor`, `contractionFactor_zero`, `continuous_contractionFactor`,
  `strictMonoOn_contractionFactor`, `exists_contraction_threshold`,
  `contractionFactor_mem_Ioo_of_mem_Ioo_xTilde`
- `barrierPhi`, `barrierPhi_zero`, `hasDerivAt_barrierPhi_zero`, `exists_barrier_peak`,
  `strictMonoOn_barrierPhi_xTilde`, `step_bound_le_of_le_barrierPhi`
- `iterStepConst`, `iterStepConst_pos`, `iterStepConst_eq_estCMain`, `xTilde`, `xTilde_pos`,
  `xTilde_le_one`, `barrierPhi_xTilde_pos`

## Source correspondence

Formalizes the constants, contraction factor `F(x)`, barrier function `\Phi(x)`, and thresholds
`x_0, x_1, \tilde{x}` in Section 3 (lines 570–688 and `(701)`) of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### Explicit constants, contraction factor, and barrier function -/

/-- Auxiliary decay constant `5 / (ε * (1 - ε))` for radial average differences. -/
noncomputable def diffConstC (ε : ℝ) : ℝ := 5 / (ε * (1 - ε))

/-- Unconditional defining equation for `diffConstC`. -/
theorem diffConstC_def (ε : ℝ) : diffConstC ε = 5 / (ε * (1 - ε)) := by rw [diffConstC]

/-- Auxiliary constant `4 * π * c² / ε` controlling `g - \bar g`. -/
noncomputable def diffConstC1 (ε : ℝ) : ℝ := 4 * Real.pi * diffConstC ε ^ 2 / ε

/-- Unconditional defining equation for `diffConstC1`. -/
theorem diffConstC1_def (ε : ℝ) : diffConstC1 ε = 4 * Real.pi * diffConstC ε ^ 2 / ε := by
  rw [diffConstC1]

/-- Uniform positive lower bound `exp(-2 * π * c² * x² / ε)` for `g` and `\bar g`. -/
noncomputable def diffConstK (ε x : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / ε)

/-- Unconditional defining equation for `diffConstK`. -/
theorem diffConstK_def (ε x : ℝ) :
    diffConstK ε x = Real.exp (-2 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / ε) := by rw [diffConstK]

/-- Auxiliary constant `16 * π² * c³ / (ε² * (1 - ε))` for metric difference quotients. -/
noncomputable def diffConstC7 (ε : ℝ) : ℝ :=
  16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε ^ 2 * (1 - ε))

/-- Unconditional defining equation for `diffConstC7`. -/
theorem diffConstC7_def (ε : ℝ) :
    diffConstC7 ε = 16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε ^ 2 * (1 - ε)) := by
  rw [diffConstC7]

/-- Combined source constant for the linearized difference transport equation. -/
noncomputable def diffConstC8 (ε : ℝ) : ℝ :=
  8 * Real.pi * diffConstC ε / (ε * (1 - ε)) +
    diffConstC1 ε / (1 - ε) + 4 * diffConstC7 ε / (1 - ε)

/-- Unconditional defining equation for `diffConstC8`. -/
theorem diffConstC8_def (ε : ℝ) :
    diffConstC8 ε = 8 * Real.pi * diffConstC ε / (ε * (1 - ε)) +
      diffConstC1 ε / (1 - ε) + 4 * diffConstC7 ε / (1 - ε) := by rw [diffConstC8]

/-- Characteristic separation factor `exp(c₁ * x² / (4 * ε))`. -/
noncomputable def charSepConst (ε x : ℝ) : ℝ := Real.exp (diffConstC1 ε * x ^ 2 / (4 * ε))

/-- Unconditional defining equation for `charSepConst`. -/
theorem charSepConst_def (ε x : ℝ) :
    charSepConst ε x = Real.exp (diffConstC1 ε * x ^ 2 / (4 * ε)) := by rw [charSepConst]

/-- Contraction factor `F(x)` governing consecutive differences in the weighted space `Y`. -/
noncomputable def contractionFactor (ε x : ℝ) : ℝ :=
  2 ^ ε * diffConstC8 ε * (x * (x + x ^ 3)) * charSepConst ε x / (2 * ε * diffConstK ε x ^ ε)

/-- Unconditional defining equation for `contractionFactor`. -/
theorem contractionFactor_def (ε x : ℝ) :
    contractionFactor ε x = 2 ^ ε * diffConstC8 ε * (x * (x + x ^ 3)) * charSepConst ε x /
      (2 * ε * diffConstK ε x ^ ε) := by rw [contractionFactor]

/-- At `x = 0`, `contractionFactor ε 0` vanishes. -/
@[simp, grind =]
theorem contractionFactor_zero (ε : ℝ) : contractionFactor ε 0 = 0 := by
  simp [contractionFactor_def]

/-- Lower bound `20 ≤ diffConstC ε` for `0 < ε < 1`. -/
theorem diffConstC_ge_twenty {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 20 ≤ diffConstC ε := by
  rw [diffConstC_def, le_div_iff₀ (mul_pos hε₀ (sub_pos.mpr hε₁))]
  nlinarith [sq_nonneg (ε - 1 / 2)]

/-- Positivity of `diffConstC ε` for `0 < ε < 1`. -/
theorem diffConstC_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < diffConstC ε :=
  lt_of_lt_of_le (by norm_num) (diffConstC_ge_twenty hε₀ hε₁)

/-- Positivity of `diffConstC1 ε` for `0 < ε < 1`. -/
theorem diffConstC1_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < diffConstC1 ε := by
  have := diffConstC_pos hε₀ hε₁; rw [diffConstC1_def]; positivity

/-- Positivity of `diffConstC7 ε` for `0 < ε < 1`. -/
theorem diffConstC7_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < diffConstC7 ε := by
  have := diffConstC_pos hε₀ hε₁; have : 0 < 1 - ε := sub_pos.mpr hε₁
  rw [diffConstC7_def]; positivity

/-- Positivity of `diffConstC8 ε` for `0 < ε < 1`. -/
theorem diffConstC8_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < diffConstC8 ε := by
  have := diffConstC_pos hε₀ hε₁; have := diffConstC1_pos hε₀ hε₁
  have := diffConstC7_pos hε₀ hε₁; have : 0 < 1 - ε := sub_pos.mpr hε₁
  rw [diffConstC8_def]; positivity

/-- Positivity of `diffConstK`. -/
theorem diffConstK_pos (ε x : ℝ) : 0 < diffConstK ε x := Real.exp_pos _

/-- For `0 < ε`, `diffConstK ε x ≤ 1`. -/
theorem diffConstK_le_one {ε : ℝ} (hε₀ : 0 < ε) (x : ℝ) : diffConstK ε x ≤ 1 := by
  rw [diffConstK_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg (diffConstC ε * x)])
    hε₀.le

/-- Antitonicity of `diffConstK ε` on `[0, ∞)` for `0 < ε`. -/
theorem diffConstK_anti {ε x y : ℝ} (hε₀ : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y) :
    diffConstK ε y ≤ diffConstK ε x := by
  rw [diffConstK_def, diffConstK_def, Real.exp_le_exp]
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hsq (by nlinarith [Real.pi_pos, sq_nonneg (diffConstC ε)])) hε₀.le

/-- For `0 < ε < 1`, `1 ≤ charSepConst ε x`. -/
theorem one_le_charSepConst {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    1 ≤ charSepConst ε x := by
  have := diffConstC1_pos hε₀ hε₁; rw [charSepConst_def, Real.one_le_exp_iff]; positivity

/-- Monotonicity of `charSepConst ε` on `[0, ∞)` for `0 < ε < 1`. -/
theorem charSepConst_mono {ε x y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    charSepConst ε x ≤ charSepConst ε y := by
  rw [charSepConst_def, charSepConst_def, Real.exp_le_exp]
  have := (diffConstC1_pos hε₀ hε₁).le
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])
  gcongr

private lemma contractionFactor_eq_exp {ε x : ℝ} (hε₀ : 0 < ε) :
    contractionFactor ε x = (2 ^ ε * diffConstC8 ε / (2 * ε)) * (x * (x + x ^ 3)) *
      Real.exp ((diffConstC1 ε / (4 * ε) + 2 * Real.pi * diffConstC ε ^ 2) * x ^ 2) := by
  have hkinv : (diffConstK ε x ^ ε)⁻¹ = Real.exp (2 * Real.pi * diffConstC ε ^ 2 * x ^ 2) := by
    rw [diffConstK_def, ← Real.exp_mul, ← Real.exp_neg]; congr 1; field_simp [hε₀.ne']
  rw [contractionFactor_def, div_mul_eq_div_mul_one_div, one_div, hkinv, charSepConst_def,
    add_mul, Real.exp_add]
  have h1 : diffConstC1 ε * x ^ 2 / (4 * ε) = diffConstC1 ε / (4 * ε) * x ^ 2 := by ring
  rw [h1]; ring

/-- Continuity of `x ↦ contractionFactor ε x`. -/
theorem continuous_contractionFactor {ε : ℝ} (hε₀ : 0 < ε) :
    Continuous (contractionFactor ε) := by
  rw [show contractionFactor ε = fun x ↦ (2 ^ ε * diffConstC8 ε / (2 * ε)) * (x * (x + x ^ 3)) *
      Real.exp ((diffConstC1 ε / (4 * ε) + 2 * Real.pi * diffConstC ε ^ 2) * x ^ 2) from
    funext fun _ ↦ contractionFactor_eq_exp hε₀]
  fun_prop

/-- Strict monotonicity of `contractionFactor ε` on `[0, ∞)` for `0 < ε < 1`. -/
theorem strictMonoOn_contractionFactor {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    StrictMonoOn (contractionFactor ε) (Ici 0) := by
  intro x hx y hy hxy; rw [mem_Ici] at hx hy
  rw [contractionFactor_eq_exp hε₀, contractionFactor_eq_exp hε₀]
  have hc8 := diffConstC8_pos hε₀ hε₁; have hc1 := diffConstC1_pos hε₀ hε₁
  have hpoly : x * (x + x ^ 3) < y * (y + y ^ 3) := by
    have : x ^ 2 < y ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
    nlinarith [pow_le_pow_left₀ hx hxy.le 3, mul_le_mul hxy.le (pow_le_pow_left₀ hx hxy.le 3)
      (by positivity) hy]
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 2)
    (by positivity : 0 ≤ diffConstC1 ε / (4 * ε) + 2 * Real.pi * diffConstC ε ^ 2))
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpoly (by positivity)) (Real.exp_pos _))

/-- Existence of a positive threshold `x₁ > 0` on which `0 < contractionFactor ε x < 1 / 2`. -/
theorem exists_contraction_threshold {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ x₁ > 0, ∀ x ∈ Ioo 0 x₁, 0 < contractionFactor ε x ∧ contractionFactor ε x < 1 / 2 := by
  obtain ⟨x₁, hx₁, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_contractionFactor hε₀).continuousAt (1 / 2) (by norm_num)
  refine ⟨x₁, hx₁, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simpa using strictMonoOn_contractionFactor hε₀ hε₁ self_mem_Ici hx.1.le hx.1
  · have hlt := hball (by rw [Real.dist_0_eq_abs, abs_of_pos hx.1]; exact hx.2)
    rw [contractionFactor_zero, Real.dist_0_eq_abs] at hlt; exact (le_abs_self _).trans_lt hlt

/-- Barrier function `Φ(x) = x * exp(-C * x²) / (C * (2 + x²)) - x³`. -/
noncomputable def barrierPhi (C x : ℝ) : ℝ :=
  x * Real.exp (-C * x ^ 2) / (C * (2 + x ^ 2)) - x ^ 3

/-- Unconditional defining equation for `barrierPhi`. -/
theorem barrierPhi_def (C x : ℝ) :
    barrierPhi C x = x * Real.exp (-C * x ^ 2) / (C * (2 + x ^ 2)) - x ^ 3 := by
  rw [barrierPhi]

/-- At `x = 0`, `barrierPhi C 0 = 0`. -/
@[simp, grind =]
theorem barrierPhi_zero (C : ℝ) : barrierPhi C 0 = 0 := by simp [barrierPhi_def]

/-- For `C ≠ 0`, `barrierPhi C` has derivative `1 / (2 * C)` at `x = 0`. -/
theorem hasDerivAt_barrierPhi_zero {C : ℝ} (hC : C ≠ 0) :
    HasDerivAt (barrierPhi C) (1 / (2 * C)) 0 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-C * x ^ 2)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-C)).exp)
  have hden : HasDerivAt (fun x : ℝ ↦ C * (2 + x ^ 2)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 2).const_mul C
  have hsub := (hnum.div hden (by simp [hC])).sub (by simpa using hasDerivAt_pow 3 (0 : ℝ))
  have hval : (1 * (C * (2 + (0 : ℝ) ^ 2)) - 0 * Real.exp (-C * (0 : ℝ) ^ 2) * 0) /
      (C * (2 + (0 : ℝ) ^ 2)) ^ 2 - 0 = 1 / (2 * C) := by field_simp [hC]; ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (barrierPhi_def C _).symm)

/-- For any `C > 0`, there exists `x₀ > 0` such that `barrierPhi C` is strictly increasing on
`[0, x₀]` and `0 < barrierPhi C x₀`. -/
theorem exists_barrier_peak {C : ℝ} (hC : 0 < C) :
    ∃ x₀ > 0, 0 < barrierPhi C x₀ ∧ StrictMonoOn (barrierPhi C) (Icc 0 x₀) := by
  have hcd : ContDiff ℝ 1 (barrierPhi C) := by
    rw [funext (barrierPhi_def C)]
    exact (ContDiff.div (by fun_prop) (by fun_prop)
      fun _ ↦ mul_ne_zero hC.ne' (by positivity)).sub (by fun_prop)
  have hd_pos0 : 0 < deriv (barrierPhi C) 0 := by
    rw [(hasDerivAt_barrierPhi_zero hC.ne').deriv]; positivity
  obtain ⟨x₀, hx₀, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioi.preimage (hcd.continuous_deriv le_rfl)) 0 hd_pos0
  have hmono : StrictMonoOn (barrierPhi C) (Icc 0 (x₀ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (x₀ / 2)) hcd.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      exact hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hx.1]; linarith [hx.2])
  have hx02 := half_pos hx₀
  exact ⟨x₀ / 2, hx02, by simpa using hmono ⟨le_rfl, hx02.le⟩ ⟨hx02.le, le_rfl⟩ hx02, hmono⟩

private noncomputable def iterConstC2 (ε x : ℝ) : ℝ :=
  diffConstC1 ε / (2 ^ (2 - ε) * diffConstK ε x ^ ε * ε * (1 - ε))

private noncomputable def iterConstC3 (ε x : ℝ) : ℝ :=
  iterConstC2 ε x * (2 * Real.pi * diffConstC ε ^ 2 + diffConstC1 ε) / (1 - ε)

private noncomputable def iterConstC4 (ε x : ℝ) : ℝ :=
  iterConstC3 ε x + diffConstC ε * diffConstC1 ε / 2

private noncomputable def iterConstC5 (ε x : ℝ) : ℝ :=
  max (2 * iterConstC2 ε x) (2 ^ ε * iterConstC4 ε x / (ε * diffConstK ε x ^ (1 + ε)))

/-- Uniform growth constant `C` for the linearized iteration on `‖h_n‖_X ≤ 1`. -/
noncomputable def iterStepConst (ε : ℝ) : ℝ := 2 * max (iterConstC5 ε 1) (iterConstC2 ε 1 ^ 2)

/-- Unconditional defining equation for `iterStepConst`. -/
theorem iterStepConst_def (ε : ℝ) :
    iterStepConst ε =
      2 * max
        (max (2 * (diffConstC1 ε / (2 ^ (2 - ε) * diffConstK ε 1 ^ ε * ε * (1 - ε))))
          (2 ^ ε *
            ((diffConstC1 ε / (2 ^ (2 - ε) * diffConstK ε 1 ^ ε * ε * (1 - ε))) *
                (2 * Real.pi * diffConstC ε ^ 2 + diffConstC1 ε) / (1 - ε) +
              diffConstC ε * diffConstC1 ε / 2) /
            (ε * diffConstK ε 1 ^ (1 + ε))))
        ((diffConstC1 ε / (2 ^ (2 - ε) * diffConstK ε 1 ^ ε * ε * (1 - ε))) ^ 2) := by
  rw [iterStepConst, iterConstC5, iterConstC4, iterConstC3, iterConstC2]

private lemma iterConstC2_pos {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < iterConstC2 ε x := by
  have := diffConstC1_pos hε₀ hε₁; have := diffConstK_pos ε x; have : 0 < 1 - ε := sub_pos.mpr hε₁
  dsimp [iterConstC2]; positivity

/-- For `0 < ε < 1`, `iterStepConst ε > 0`. -/
theorem iterStepConst_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < iterStepConst ε := by
  have hc2 : 0 < iterConstC2 ε 1 ^ 2 := sq_pos_of_pos (iterConstC2_pos hε₀ hε₁)
  exact mul_pos two_pos (hc2.trans_le (le_max_right _ _))

/-- Exact equality `diffConstC ε = estC ε`. -/
theorem diffConstC_eq_estC (ε : ℝ) : diffConstC ε = estC ε := by
  rw [diffConstC_def, estC_def]

/-- Exact equality `diffConstC1 ε = estC1 ε`. -/
theorem diffConstC1_eq_estC1 (ε : ℝ) : diffConstC1 ε = estC1 ε := by
  rw [diffConstC1_def, estC1_def, diffConstC_eq_estC]

/-- Exact equality `diffConstK ε x = estK ε x`. -/
theorem diffConstK_eq_estK (ε x : ℝ) : diffConstK ε x = estK ε x := by
  rw [diffConstK_def, estK_def, diffConstC_eq_estC]

/-- Exact equality `iterStepConst ε = estCMain ε 1`. -/
theorem iterStepConst_eq_estCMain (ε : ℝ) : iterStepConst ε = estCMain ε 1 := by
  rw [iterStepConst_def, estCMain_def, estC5_def, estC4_def, estC3_def, estC2_def,
    diffConstC1_eq_estC1, diffConstK_eq_estK, diffConstC_eq_estC]

/-- Combined smallness threshold `x̃ = min {x₀, x₁, 1} > 0` for `0 < ε < 1`. -/
noncomputable def xTilde (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 then
    min (min (exists_barrier_peak (iterStepConst_pos h.1 h.2)).choose
      (exists_contraction_threshold h.1 h.2).choose) 1
  else 1

/-- Unconditional defining equation for `xTilde`. -/
theorem xTilde_def (ε : ℝ) :
    xTilde ε = if h : 0 < ε ∧ ε < 1 then
      min (min (exists_barrier_peak (iterStepConst_pos h.1 h.2)).choose
        (exists_contraction_threshold h.1 h.2).choose) 1 else 1 := by
  rw [xTilde]

/-- Positivity of `xTilde ε` for `0 < ε < 1`. -/
theorem xTilde_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < xTilde ε := by
  rw [xTilde_def]; split_ifs with h
  · exact lt_min (lt_min (exists_barrier_peak (iterStepConst_pos h.1 h.2)).choose_spec.1
      (exists_contraction_threshold h.1 h.2).choose_spec.1) zero_lt_one
  · exact absurd ⟨hε₀, hε₁⟩ h

/-- `xTilde ε ≤ 1` for all `ε`. -/
theorem xTilde_le_one (ε : ℝ) : xTilde ε ≤ 1 := by
  rw [xTilde_def]; split_ifs with h
  · exact min_le_right _ _
  · exact le_rfl

/-- For `x ∈ (0, xTilde ε)`, `0 < contractionFactor ε x < 1 / 2`. -/
theorem contractionFactor_mem_Ioo_of_mem_Ioo_xTilde {ε x : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx : x ∈ Ioo 0 (xTilde ε)) :
    0 < contractionFactor ε x ∧ contractionFactor ε x < 1 / 2 := by
  have hxt : xTilde ε ≤ (exists_contraction_threshold hε₀ hε₁).choose := by
    rw [xTilde_def]; split_ifs with h
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact absurd ⟨hε₀, hε₁⟩ h
  exact (exists_contraction_threshold hε₀ hε₁).choose_spec.2 x ⟨hx.1, hx.2.trans_le hxt⟩

/-- `barrierPhi (iterStepConst ε)` is strictly increasing on `[0, xTilde ε]`. -/
theorem strictMonoOn_barrierPhi_xTilde {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    StrictMonoOn (barrierPhi (iterStepConst ε)) (Icc 0 (xTilde ε)) := by
  have hxt : xTilde ε ≤ (exists_barrier_peak (iterStepConst_pos hε₀ hε₁)).choose := by
    rw [xTilde_def]; split_ifs with h
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact absurd ⟨hε₀, hε₁⟩ h
  exact (exists_barrier_peak (iterStepConst_pos hε₀ hε₁)).choose_spec.2.2.mono
    (Icc_subset_Icc_right hxt)

/-- Positivity of `barrierPhi (iterStepConst ε) (xTilde ε)` for `0 < ε < 1`. -/
theorem barrierPhi_xTilde_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < barrierPhi (iterStepConst ε) (xTilde ε) := by
  have h0 := barrierPhi_zero (iterStepConst ε)
  rw [← h0]
  exact strictMonoOn_barrierPhi_xTilde hε₀ hε₁
    ⟨le_rfl, (xTilde_pos hε₀ hε₁).le⟩ ⟨(xTilde_pos hε₀ hε₁).le, le_rfl⟩ (xTilde_pos hε₀ hε₁)

/-- For any `0 < d < barrierPhi (iterStepConst ε) (xTilde ε)`, there exists `x ∈ (0, xTilde ε)` with
`d ≤ barrierPhi (iterStepConst ε) x`. -/
theorem exists_mem_Ioo_xTilde_le_barrierPhi {ε d : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hd : d < barrierPhi (iterStepConst ε) (xTilde ε)) :
    ∃ x ∈ Ioo 0 (xTilde ε), d ≤ barrierPhi (iterStepConst ε) x := by
  have hC := iterStepConst_pos hε₀ hε₁
  have hcont : Continuous (barrierPhi (iterStepConst ε)) := by
    rw [funext (barrierPhi_def (iterStepConst ε))]
    exact (Continuous.div (by fun_prop) (by fun_prop)
      fun _ ↦ mul_ne_zero hC.ne' (by positivity)).sub (by fun_prop)
  have hopen := (isOpen_Ioi (a := d)).preimage hcont
  have hxt : xTilde ε ∈ (fun x ↦ barrierPhi (iterStepConst ε) x) ⁻¹' Ioi d := hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (xTilde ε) hxt
  let x : ℝ := max (xTilde ε / 2) (xTilde ε - r / 2)
  have hxt_pos := xTilde_pos hε₀ hε₁
  refine ⟨x, ⟨lt_of_lt_of_le (half_pos hxt_pos) (le_max_left _ _), max_lt (by linarith)
    (by linarith)⟩, ?_⟩
  have hmem : x ∈ Metric.ball (xTilde ε) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> [linarith [le_max_right (xTilde ε / 2) (xTilde ε - r / 2)];
      linarith [max_lt (by linarith : xTilde ε / 2 < xTilde ε)
        (by linarith : xTilde ε - r / 2 < xTilde ε)]]
  exact (mem_Ioi.mp (hball hmem)).le

/-- Algebraic equivalence behind the barrier inequality `d ≤ barrierPhi C x`. -/
theorem step_bound_le_of_le_barrierPhi {C d x : ℝ} (hC : 0 < C) (hd : d ≤ barrierPhi C x) :
    C * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (C * x ^ 2) ≤ x := by
  rw [barrierPhi_def] at hd
  have hden : 0 < C * (2 + x ^ 2) := mul_pos hC (by positivity)
  have h2 : (d + x ^ 3) * (C * (2 + x ^ 2)) ≤ x * Real.exp (-C * x ^ 2) :=
    (le_div_iff₀ hden).mp (by linarith)
  calc C * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (C * x ^ 2)
      = (d + x ^ 3) * (C * (2 + x ^ 2)) * Real.exp (C * x ^ 2) := by ring
    _ ≤ x * Real.exp (-C * x ^ 2) * Real.exp (C * x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = x := by rw [mul_assoc, ← Real.exp_add]; simp

end Papers.arxiv_2404_19493
