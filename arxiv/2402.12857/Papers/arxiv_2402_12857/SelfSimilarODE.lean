module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Papers.arxiv_2402_12857.RadialReduction
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Similar Radial ODE Reduction and Maximal Existence Interval

Self-similar radial ODE reduction and maximal existence analysis in Section 4.2 and Appendix A of
Kunik, Kolb, Müller, and Thein (`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations
* `laiDenom`, `laiVelRHS`, `laiPresRHS`, `denomRootPos`, `denomRootNeg`: denominator `f(ϑ, V)`,
  `(V, P)` ODE right-hand sides, and root branches `V̄₁(ϑ), V̄₂(ϑ)` on `(√3, ∞)`.
* `isClassicalRadialEulerOn_selfSimilar_iff`, `isClassicalEulerSolutionOn_selfSimilar_iff`:
  equivalence between self-similar radial/multi-dimensional Euler PDE solutions and the `(V, P)`
  ODE system.
* `laiExistenceSet`, `laiThetaMax`, `laiMaxVelSol`, `laiMaxPresSol`: maximal forward existence
  bound `ϑ_max` (`√3 < ϑ_max < ∞`), unique maximal solution on `[0, ϑ_max)` for `d ∈ {2, 3}`
  and `v₀ ∈ (-1, 0)`, strict monotonicity, and singular limits at `ϑ_max`.

## Source correspondence
* `num_res.tex` `\eqref{GL_ODE_sys}` (lines 184–191) and `appendix.tex` `\eqref{rad_velo_ode}`,
  `\eqref{blowup_bound}`, `\eqref{initial}`, `\eqref{monoton}` (lines 5–63): all Section 1–3 APIs.
-/

public section

namespace Papers.arxiv_2402_12857

open Set Filter MeasureTheory
open scoped Topology Interval

/-! ### 1. Self-similar ODE denominator, right-hand sides, and root loci -/

/-- Denominator `f(ϑ, V) = 3(ϑV - 1)² - (V - ϑ)²` of the self-similar radial Euler ODE system. -/
def laiDenom (ϑ v : ℝ) : ℝ := 3 * (ϑ * v - 1) ^ 2 - (v - ϑ) ^ 2
lemma laiDenom_def : laiDenom = fun ϑ v ↦ 3 * (ϑ * v - 1) ^ 2 - (v - ϑ) ^ 2 := by rfl
@[simp] lemma laiDenom_apply (ϑ v : ℝ) : laiDenom ϑ v = 3 * (ϑ * v - 1) ^ 2 - (v - ϑ) ^ 2 := by rfl

/-- Right-hand side `(d - 1) V(V - ϑ)(1 - V²) / f(ϑ, V)` of the self-similar radial velocity ODE. -/
noncomputable def laiVelRHS (d : ℕ) (ϑ v : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (v * (v - ϑ) * (1 - v ^ 2)) / laiDenom ϑ v
lemma laiVelRHS_def (d : ℕ) :
    laiVelRHS d = fun ϑ v ↦ ((d : ℝ) - 1) * (v * (v - ϑ) * (1 - v ^ 2)) / laiDenom ϑ v := by rfl
@[simp] lemma laiVelRHS_apply (d : ℕ) (ϑ v : ℝ) :
    laiVelRHS d ϑ v = ((d : ℝ) - 1) * (v * (v - ϑ) * (1 - v ^ 2)) / laiDenom ϑ v := by rfl

/-- Right-hand side `(d - 1) 4 P V (ϑ V - 1) / f(ϑ, V)` of the self-similar radial pressure ODE. -/
noncomputable def laiPresRHS (d : ℕ) (ϑ P v : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (4 * P * v * (ϑ * v - 1)) / laiDenom ϑ v
lemma laiPresRHS_def (d : ℕ) :
    laiPresRHS d = fun ϑ P v ↦ ((d : ℝ) - 1) * (4 * P * v * (ϑ * v - 1)) / laiDenom ϑ v := by rfl
@[simp] lemma laiPresRHS_apply (d : ℕ) (ϑ P v : ℝ) :
    laiPresRHS d ϑ P v = ((d : ℝ) - 1) * (4 * P * v * (ϑ * v - 1)) / laiDenom ϑ v := by rfl

/-- Positive root branch `V̄₁(ϑ) = (ϑ + √3) / (√3 ϑ + 1)` of `f(ϑ, V) = 0`. -/
noncomputable def denomRootPos (ϑ : ℝ) : ℝ := (ϑ + Real.sqrt 3) / (Real.sqrt 3 * ϑ + 1)
lemma denomRootPos_def : denomRootPos = fun ϑ ↦ (ϑ + Real.sqrt 3) / (Real.sqrt 3 * ϑ + 1) := by rfl
@[simp] lemma denomRootPos_apply (ϑ : ℝ) :
    denomRootPos ϑ = (ϑ + Real.sqrt 3) / (Real.sqrt 3 * ϑ + 1) := by rfl

/-- Negative root branch `V̄₂(ϑ) = -(ϑ - √3) / (√3 ϑ - 1)` of `f(ϑ, V) = 0`. -/
noncomputable def denomRootNeg (ϑ : ℝ) : ℝ := -(ϑ - Real.sqrt 3) / (Real.sqrt 3 * ϑ - 1)
lemma denomRootNeg_def :
    denomRootNeg = fun ϑ ↦ -(ϑ - Real.sqrt 3) / (Real.sqrt 3 * ϑ - 1) := by rfl
@[simp] lemma denomRootNeg_apply (ϑ : ℝ) :
    denomRootNeg ϑ = -(ϑ - Real.sqrt 3) / (Real.sqrt 3 * ϑ - 1) := by rfl

private lemma one_lt_sqrt_three : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma continuous_laiDenom_uncurry : Continuous (fun q : ℝ × ℝ ↦ laiDenom q.1 q.2) := by
  simp only [laiDenom_apply]; fun_prop

/-- Fixed points `V = 0`, `V = 1`, and `V = -1` of the velocity ODE right-hand side. -/
theorem laiVelRHS_zero_right (d : ℕ) (ϑ : ℝ) : laiVelRHS d ϑ 0 = 0 := by simp
theorem laiVelRHS_one_right (d : ℕ) (ϑ : ℝ) : laiVelRHS d ϑ 1 = 0 := by simp
theorem laiVelRHS_neg_one_right (d : ℕ) (ϑ : ℝ) : laiVelRHS d ϑ (-1) = 0 := by simp

/-- At `ϑ = 0`, `f(0, v) = 3 - v² > 0` for all `v ∈ (-1, 1)`. -/
theorem laiDenom_zero_left (v : ℝ) : laiDenom 0 v = 3 - v ^ 2 := by rw [laiDenom_apply]; ring
theorem laiDenom_zero_left_pos {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) : 0 < laiDenom 0 v := by
  rw [laiDenom_zero_left]; nlinarith [hv.1, hv.2]

/-- Difference-of-squares factorization of `laiDenom ϑ v`. -/
theorem laiDenom_factorization (ϑ v : ℝ) : laiDenom ϑ v =
    (Real.sqrt 3 * (ϑ * v - 1) + (v - ϑ)) * (Real.sqrt 3 * (ϑ * v - 1) - (v - ϑ)) := by
  rw [laiDenom_apply]
  linear_combination -((ϑ * v - 1) ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- For `ϑ > √3`, `0 < V̄₁(ϑ) < 1`. -/
theorem denomRootPos_pos {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) : 0 < denomRootPos ϑ := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [denomRootPos_apply]; exact div_pos (by linarith) (by nlinarith)
theorem denomRootPos_lt_one {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) : denomRootPos ϑ < 1 := by
  have hs1 := one_lt_sqrt_three; rw [denomRootPos_apply, div_lt_one (by nlinarith)]; nlinarith

/-- At `ϑ = √3`, `V̄₂(√3) = 0`, with partial-fraction decomposition for `√3 ϑ - 1 ≠ 0`. -/
theorem denomRootNeg_sqrt_three : denomRootNeg (Real.sqrt 3) = 0 := by simp [denomRootNeg_apply]
theorem denomRootNeg_eq_neg_inv_add {ϑ : ℝ} (hden : Real.sqrt 3 * ϑ - 1 ≠ 0) :
    denomRootNeg ϑ = -1 / Real.sqrt 3 + 2 / (Real.sqrt 3 * (Real.sqrt 3 * ϑ - 1)) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden' : ϑ * Real.sqrt 3 - 1 ≠ 0 := by rwa [mul_comm] at hden
  rw [denomRootNeg_apply, ← div_div]; field_simp [hs3_ne, hden, hden']
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- For `ϑ > √3`, `-1 / √3 < V̄₂(ϑ) < 0` and `V̄₂(ϑ) ∈ (-1, 0)`. -/
theorem denomRootNeg_neg {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) : denomRootNeg ϑ < 0 := by
  rw [denomRootNeg_apply]
  exact div_neg_of_neg_of_pos (by linarith) (by nlinarith [one_lt_sqrt_three])
theorem neg_inv_sqrt_three_lt_denomRootNeg {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) :
    -1 / Real.sqrt 3 < denomRootNeg ϑ := by
  have hden : 0 < Real.sqrt 3 * ϑ - 1 := by nlinarith [one_lt_sqrt_three]
  rw [denomRootNeg_eq_neg_inv_add hden.ne']
  linarith [show 0 < 2 / (Real.sqrt 3 * (Real.sqrt 3 * ϑ - 1)) by positivity]
theorem denomRootNeg_mem_Ioo {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) : denomRootNeg ϑ ∈ Ioo (-1 : ℝ) 0 := by
  have h1 : -1 < -1 / Real.sqrt 3 := by
    rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith [one_lt_sqrt_three])]
    exact one_lt_sqrt_three
  exact ⟨h1.trans (neg_inv_sqrt_three_lt_denomRootNeg hϑ), denomRootNeg_neg hϑ⟩

/-- `denomRootNeg` is strictly decreasing and continuous on `[√3, ∞)`. -/
theorem strictAntiOn_denomRootNeg : StrictAntiOn denomRootNeg (Ici (Real.sqrt 3)) := by
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ hlt; have hs1 := one_lt_sqrt_three
  have hd₁ : 0 < Real.sqrt 3 * ϑ₁ - 1 := by nlinarith [mem_Ici.mp hϑ₁]
  have hd₂ : 0 < Real.sqrt 3 * ϑ₂ - 1 := by nlinarith [mem_Ici.mp hϑ₂]
  rw [denomRootNeg_eq_neg_inv_add hd₁.ne', denomRootNeg_eq_neg_inv_add hd₂.ne']
  have hlt_den : Real.sqrt 3 * (Real.sqrt 3 * ϑ₁ - 1) < Real.sqrt 3 * (Real.sqrt 3 * ϑ₂ - 1) :=
    mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  linarith [div_lt_div_of_pos_left two_pos (by positivity) hlt_den]
theorem strictAntiOn_denomRootNeg_Ioi : StrictAntiOn denomRootNeg (Ioi (Real.sqrt 3)) :=
  strictAntiOn_denomRootNeg.mono Ioi_subset_Ici_self
theorem continuousOn_denomRootNeg : ContinuousOn denomRootNeg (Ici (Real.sqrt 3)) := by
  rw [denomRootNeg_def]
  exact ((continuous_id.sub continuous_const).neg.continuousOn).div
    (((continuous_const.mul continuous_id).sub continuous_const).continuousOn)
    fun ϑ hϑ ↦ (by nlinarith [mem_Ici.mp hϑ, one_lt_sqrt_three] : 0 < Real.sqrt 3 * ϑ - 1).ne'

/-- Root-factored form and zero set of `laiDenom ϑ v` for `ϑ > √3`. -/
theorem laiDenom_eq_mul_sub_roots {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) (v : ℝ) :
    laiDenom ϑ v = (Real.sqrt 3 * ϑ + 1) * (Real.sqrt 3 * ϑ - 1) *
      (v - denomRootPos ϑ) * (v - denomRootNeg ϑ) := by
  have hs1 := one_lt_sqrt_three
  have hf1 : (Real.sqrt 3 * ϑ + 1) * (v - denomRootPos ϑ) =
      Real.sqrt 3 * (ϑ * v - 1) + (v - ϑ) := by
    rw [denomRootPos_apply]; field_simp [(by nlinarith : Real.sqrt 3 * ϑ + 1 ≠ 0)]; ring
  have hf2 : (Real.sqrt 3 * ϑ - 1) * (v - denomRootNeg ϑ) =
      Real.sqrt 3 * (ϑ * v - 1) - (v - ϑ) := by
    rw [denomRootNeg_apply]; field_simp [(by nlinarith : Real.sqrt 3 * ϑ - 1 ≠ 0)]; ring
  rw [laiDenom_factorization, ← hf1, ← hf2]; ring
theorem laiDenom_denomRootPos {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) :
    laiDenom ϑ (denomRootPos ϑ) = 0 := by rw [laiDenom_eq_mul_sub_roots hϑ]; ring
theorem laiDenom_denomRootNeg {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) :
    laiDenom ϑ (denomRootNeg ϑ) = 0 := by rw [laiDenom_eq_mul_sub_roots hϑ]; ring
theorem laiDenom_eq_zero_iff {ϑ v : ℝ} (hϑ : Real.sqrt 3 < ϑ) :
    laiDenom ϑ v = 0 ↔ v = denomRootPos ϑ ∨ v = denomRootNeg ϑ := by
  have hs1 := one_lt_sqrt_three
  have hc : (Real.sqrt 3 * ϑ + 1) * (Real.sqrt 3 * ϑ - 1) ≠ 0 :=
    mul_ne_zero (by nlinarith) (by nlinarith)
  rw [laiDenom_eq_mul_sub_roots hϑ, mul_assoc ((Real.sqrt 3 * ϑ + 1) * (Real.sqrt 3 * ϑ - 1)),
    mul_eq_zero_iff_left hc, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Sign laws for `laiDenom ϑ v` when `v ∈ (-1, 0)`. -/
theorem laiDenom_pos_of_mem_Icc_sqrt_three {ϑ v : ℝ} (hϑ : ϑ ∈ Icc 0 (Real.sqrt 3))
    (hv : v ∈ Ioo (-1 : ℝ) 0) : 0 < laiDenom ϑ v := by
  have hs1 := one_lt_sqrt_three
  have hf1 : Real.sqrt 3 * (ϑ * v - 1) + (v - ϑ) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hϑ.1 hv.2.le, hϑ.1, hv.2]
  have hf2 : Real.sqrt 3 * (Real.sqrt 3 * (ϑ * v - 1) - (v - ϑ)) =
      (Real.sqrt 3 - ϑ) * (-Real.sqrt 3 - v) + 2 * ϑ * v := by
    linear_combination (ϑ * v) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrhs : (Real.sqrt 3 - ϑ) * (-Real.sqrt 3 - v) + 2 * ϑ * v < 0 := by
    rcases hϑ.2.eq_or_lt with rfl | hlt
    · simp only [sub_self, zero_mul, zero_add]; nlinarith [hv.2]
    · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < Real.sqrt 3 - ϑ)
        (by linarith [hv.1] : -Real.sqrt 3 - v < 0), mul_nonpos_of_nonneg_of_nonpos hϑ.1 hv.2.le]
  rw [laiDenom_factorization]; exact mul_pos_of_neg_of_neg hf1 (by nlinarith [hf2, hrhs])
theorem laiDenom_pos_iff_lt_denomRootNeg {ϑ v : ℝ} (hϑ : Real.sqrt 3 < ϑ)
    (hv : v ∈ Ioo (-1 : ℝ) 0) : 0 < laiDenom ϑ v ↔ v < denomRootNeg ϑ := by
  have hs1 := one_lt_sqrt_three
  have hpn : (Real.sqrt 3 * ϑ + 1) * (Real.sqrt 3 * ϑ - 1) * (v - denomRootPos ϑ) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by nlinarith) (by nlinarith))
      (by linarith [hv.2, denomRootPos_pos hϑ])
  rw [laiDenom_eq_mul_sub_roots hϑ]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_pos_right h hpn.le),
    fun h ↦ mul_pos_of_neg_of_neg hpn (sub_neg.mpr h)⟩

/-- Positivity of `laiVelRHS` and `laiPresRHS` for `d ≥ 2`, `ϑ ≥ 0`, `v ∈ (-1, 0)`, `f > 0`. -/
theorem laiVelRHS_pos {d : ℕ} (hd : 2 ≤ d) {ϑ v : ℝ} (hϑ : 0 ≤ ϑ) (hv : v ∈ Ioo (-1 : ℝ) 0)
    (hf : 0 < laiDenom ϑ v) : 0 < laiVelRHS d ϑ v := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd]
  have hv1 : 0 < v * (v - ϑ) := mul_pos_of_neg_of_neg hv.2 (by linarith [hv.2])
  have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [laiVelRHS_apply]; exact div_pos (by positivity) hf
theorem laiPresRHS_pos {d : ℕ} (hd : 2 ≤ d) {ϑ P v : ℝ} (hϑ : 0 ≤ ϑ) (hP : 0 < P)
    (hv : v ∈ Ioo (-1 : ℝ) 0) (hf : 0 < laiDenom ϑ v) : 0 < laiPresRHS d ϑ P v := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd]
  have hnum : 0 < 4 * P * v * (ϑ * v - 1) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) hv.2)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hϑ hv.2.le])
  rw [laiPresRHS_apply]; exact div_pos (by positivity) hf

/-- Intermediate-value persistence of positivity of `f(ϑ, V(ϑ))` along continuous curves. -/
theorem laiDenom_pos_on_Ico_of_ne_zero {T : ℝ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ico 0 T)) (hV0 : V 0 ∈ Ioo (-1 : ℝ) 1)
    (hne : ∀ ϑ ∈ Ico 0 T, laiDenom ϑ (V ϑ) ≠ 0) : ∀ ϑ ∈ Ico 0 T, 0 < laiDenom ϑ (V ϑ) := by
  intro ϑ hϑ; by_contra hnot
  have hlt : laiDenom ϑ (V ϑ) < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne ϑ hϑ)
  have hVc := hV_cont.mono fun _ (hτ : _ ∈ Icc 0 ϑ) ↦ ⟨hτ.1, hτ.2.trans_lt hϑ.2⟩
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hϑ.1
    (continuous_laiDenom_uncurry.comp_continuousOn (continuousOn_id.prodMk hVc))
    ⟨hlt.le, (laiDenom_zero_left_pos hV0).le⟩
  exact hne c ⟨hc.1, hc.2.trans_lt hϑ.2⟩ hgc

/-! ### 2. Self-similar PDE ↔ ODE reduction -/

private lemma hasDerivAt_unboundedVelocity {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt unboundedVelocity (1 / ((1 - v ^ 2) * Real.sqrt (1 - v ^ 2))) v := by
  have hq : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hsq_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hq
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      (-(2 * v) / (2 * Real.sqrt (1 - v ^ 2))) v :=
    ((show HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * v)) v by
      simpa using (hasDerivAt_pow 2 v).const_sub (1 : ℝ))).sqrt hq.ne'
  rw [unboundedVelocity_def]
  refine ((hasDerivAt_id' v).fun_div hd_sqrt hsq_pos.ne').congr_deriv ?_
  field_simp [hq.ne', hsq_pos.ne']; nlinarith [Real.sq_sqrt hq.le]

private lemma hasDerivAt_selfSim_even {α β : ℝ} (hαβ : α + β = 4) {P V : ℝ → ℝ} {ϑ p' v' : ℝ}
    (hv : V ϑ ∈ Ioo (-1 : ℝ) 1) (hP : HasDerivAt P p' ϑ) (hV : HasDerivAt V v' ϑ) :
    HasDerivAt (fun s ↦ P s * (α + β * (V s) ^ 2) / (1 - (V s) ^ 2))
      ((p' * (1 - (V ϑ) ^ 2) * (α + β * (V ϑ) ^ 2) + 8 * P ϑ * V ϑ * v') /
        (1 - (V ϑ) ^ 2) ^ 2) ϑ := by
  have hq : 0 < 1 - (V ϑ) ^ 2 := by nlinarith [hv.1, hv.2]
  have hnum : HasDerivAt (fun s ↦ P s * (α + β * (V s) ^ 2))
      (p' * (α + β * (V ϑ) ^ 2) + P ϑ * (2 * β * V ϑ * v')) ϑ :=
    hP.fun_mul ((((hV.pow 2).const_mul β).const_add α).congr_deriv (by ring))
  have hden : HasDerivAt (fun s ↦ 1 - (V s) ^ 2) (-(2 * V ϑ * v')) ϑ := by
    simpa using (hV.pow 2).const_sub 1
  refine (hnum.fun_div hden hq.ne').congr_deriv ?_
  field_simp [hq.ne']; linear_combination 2 * P ϑ * V ϑ * v' * hαβ

private lemma hasDerivAt_selfSim_B {P V : ℝ → ℝ} {ϑ p' v' : ℝ}
    (hv : V ϑ ∈ Ioo (-1 : ℝ) 1) (hP : HasDerivAt P p' ϑ) (hV : HasDerivAt V v' ϑ) :
    HasDerivAt (fun s ↦ 4 * P s * V s / (1 - (V s) ^ 2))
      ((4 * p' * V ϑ * (1 - (V ϑ) ^ 2) + 4 * P ϑ * (1 + (V ϑ) ^ 2) * v') /
        (1 - (V ϑ) ^ 2) ^ 2) ϑ := by
  have hq : 0 < 1 - (V ϑ) ^ 2 := by nlinarith [hv.1, hv.2]
  have hden : HasDerivAt (fun s ↦ 1 - (V s) ^ 2) (-(2 * V ϑ * v')) ϑ := by
    simpa using (hV.pow 2).const_sub 1
  refine (((hP.const_mul 4).fun_mul hV).fun_div hden hq.ne').congr_deriv ?_
  field_simp [hq.ne']; ring

private lemma deriv_selfSim_time (d : ℕ) {F : ℝ → ℝ} {t x F' : ℝ} (hx : 0 < x)
    (hF : HasDerivAt F F' (t / x)) :
    deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * F (τ / x)) t = x ^ ((d : ℤ) - 2) * F' := by
  have hrt : HasDerivAt (fun τ : ℝ ↦ τ / x) (1 / x) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' t).div_const x
  have hd : HasDerivAt (fun τ ↦ x ^ ((d : ℤ) - 1) * F (τ / x))
      (x ^ ((d : ℤ) - 1) * (F' * (1 / x))) t :=
    ((hF.comp t hrt).const_mul (x ^ ((d : ℤ) - 1))).congr_of_eventuallyEq .rfl
  rw [hd.deriv, show (d : ℤ) - 1 = ((d : ℤ) - 2) + 1 by ring, zpow_add_one₀ hx.ne']
  field_simp [hx.ne']

private lemma deriv_selfSim_space (d : ℕ) {F : ℝ → ℝ} {t x F' : ℝ} (hx : 0 < x)
    (hF : HasDerivAt F F' (t / x)) :
    deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * F (t / ξ)) x =
      x ^ ((d : ℤ) - 2) * (((d : ℝ) - 1) * F (t / x) - (t / x) * F') := by
  have hrx : HasDerivAt (fun ξ : ℝ ↦ t / ξ) (-t / x ^ 2) x := by
    simpa [div_eq_mul_inv, neg_div, mul_comm] using (hasDerivAt_inv hx.ne').const_mul t
  have hFx : HasDerivAt (fun ξ ↦ F (t / ξ)) (F' * (-t / x ^ 2)) x := hF.comp x hrx
  have hd := (hasDerivAt_zpow ((d : ℤ) - 1) x (Or.inl hx.ne')).fun_mul hFx
  have hx1 : x ^ (((d : ℤ) - 1) - 1) = x ^ ((d : ℤ) - 2) := congrArg (x ^ ·) (by ring)
  have hx2 : x ^ ((d : ℤ) - 1) = x ^ ((d : ℤ) - 2) * x := by
    rw [show (d : ℤ) - 1 = ((d : ℤ) - 2) + 1 by ring, zpow_add_one₀ hx.ne']
  have htx : x * (F' * (-t / x ^ 2)) = -(t / x) * F' := by field_simp [hx.ne']
  rw [hd.deriv, hx1, hx2]; push_cast; linear_combination x ^ ((d : ℤ) - 2) * htx

private lemma selfSim_cramer_iff {d : ℕ} {ϑ p v p' v' q : ℝ} (hq_eq : q = 1 - v ^ 2)
    (hp : 0 < p) (hv : v ∈ Ioo (-1 : ℝ) 1) (hf : laiDenom ϑ v ≠ 0) :
    (((p' * q * (3 + v ^ 2) + 8 * p * v * v') / q ^ 2 +
        (((d : ℝ) - 1) * (4 * p * v / q) -
          ϑ * ((4 * p' * v * q + 4 * p * (1 + v ^ 2) * v') / q ^ 2)) = 0) ∧
      ((4 * p' * v * q + 4 * p * (1 + v ^ 2) * v') / q ^ 2 +
        (((d : ℝ) - 1) * (p * (1 + 3 * v ^ 2) / q) -
          ϑ * ((p' * q * (1 + 3 * v ^ 2) + 8 * p * v * v') / q ^ 2)) = ((d : ℝ) - 1) * p)) ↔
      v' = laiVelRHS d ϑ v ∧ p' = laiPresRHS d ϑ p v := by
  have hq : 0 < q := by rw [hq_eq]; nlinarith [hv.1, hv.2]
  have hq_ne : q ≠ 0 := hq.ne'
  rw [laiVelRHS_apply, laiPresRHS_apply]; constructor
  · rintro ⟨h1, h2⟩
    let E₁ : ℝ := p' * q * (3 + v ^ 2 - 4 * ϑ * v) +
      4 * p * (2 * v - ϑ - ϑ * v ^ 2) * v' + ((d : ℝ) - 1) * 4 * p * v * q
    let E₂ : ℝ := p' * q * (4 * v - ϑ * (1 + 3 * v ^ 2)) +
      4 * p * (1 + v ^ 2 - 2 * ϑ * v) * v' + ((d : ℝ) - 1) * 4 * p * v ^ 2 * q
    have hE1 : E₁ = 0 := (div_eq_zero_iff.mp (by
      rw [← h1]; dsimp only [E₁]; field_simp [hq_ne]; ring : E₁ / q ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 hq_ne)
    have hE2 : E₂ = 0 := (div_eq_zero_iff.mp (by
      rw [← sub_eq_zero.mpr h2]; dsimp only [E₂]; field_simp [hq_ne]; rw [hq_eq]; ring :
        E₂ / q ^ 2 = 0)).resolve_right (pow_ne_zero 2 hq_ne)
    have hid_v : (3 + v ^ 2 - 4 * ϑ * v) * E₂ - (4 * v - ϑ * (1 + 3 * v ^ 2)) * E₁ =
        4 * p * q * (laiDenom ϑ v * v' - ((d : ℝ) - 1) * (v * (v - ϑ) * (1 - v ^ 2))) := by
      dsimp only [E₁, E₂]; rw [hq_eq, laiDenom_apply]; ring
    have hid_p : (1 + v ^ 2 - 2 * ϑ * v) * E₁ - (2 * v - ϑ - ϑ * v ^ 2) * E₂ =
        q ^ 2 * (laiDenom ϑ v * p' - ((d : ℝ) - 1) * (4 * p * v * (ϑ * v - 1))) := by
      dsimp only [E₁, E₂]; rw [hq_eq, laiDenom_apply]; ring
    rw [hE1, hE2] at hid_v hid_p; simp only [mul_zero, sub_zero] at hid_v hid_p
    have hv_eq := sub_eq_zero.mp ((mul_eq_zero.mp hid_v.symm).resolve_left (by positivity))
    have hp_eq := sub_eq_zero.mp ((mul_eq_zero.mp hid_p.symm).resolve_left (pow_ne_zero 2 hq_ne))
    exact ⟨eq_div_of_mul_eq hf (by linarith), eq_div_of_mul_eq hf (by linarith)⟩
  · rintro ⟨hv', hp'⟩
    exact ⟨by rw [hv', hp']; field_simp [hq_ne, hf]; rw [hq_eq, laiDenom_apply]; ring,
      by rw [hv', hp']; field_simp [hq_ne, hf]; rw [hq_eq, laiDenom_apply]; ring⟩

/-- **Self-similar quasi-1D PDE ↔ ODE equivalence**: on any open `I ⊆ (0, ∞)`, `p(t, x) = P(t / x)`
and `u(t, x) = unboundedVelocity (V(t / x))` solve `IsClassicalRadialEulerOn d` if and only if
`(V, P)` solves the self-similar ODE system on `I`. -/
theorem isClassicalRadialEulerOn_selfSimilar_iff (d : ℕ) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_pos : I ⊆ Ioi 0) {P V : ℝ → ℝ}
    (hP_diff : DifferentiableOn ℝ P I) (hV_diff : DifferentiableOn ℝ V I)
    (hPV : ∀ ϑ ∈ I, 0 < P ϑ ∧ V ϑ ∈ Ioo (-1 : ℝ) 1 ∧ laiDenom ϑ (V ϑ) ≠ 0) :
    IsClassicalRadialEulerOn d {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 / q.2 ∈ I}
        (fun t x ↦ P (t / x)) (fun t x ↦ unboundedVelocity (V (t / x))) ↔
      ∀ ϑ ∈ I, deriv V ϑ = laiVelRHS d ϑ (V ϑ) ∧ deriv P ϑ = laiPresRHS d ϑ (P ϑ) (V ϑ) := by
  let A : ℝ → ℝ := fun s ↦ P s * (3 + 1 * (V s) ^ 2) / (1 - (V s) ^ 2)
  let B : ℝ → ℝ := fun s ↦ 4 * P s * V s / (1 - (V s) ^ 2)
  let C : ℝ → ℝ := fun s ↦ P s * (1 + 3 * (V s) ^ 2) / (1 - (V s) ^ 2)
  have hstA : ∀ s ∈ I, P s * (3 + 4 * (unboundedVelocity (V s)) ^ 2) = A s := fun s hs ↦ by
    have h := congrArg Prod.fst (stateTransform_unboundedVelocity (P s) (hPV s hs).2.1)
    rw [stateTransform_fst] at h; simpa [A] using h
  have hstB : ∀ s ∈ I, 4 * P s * unboundedVelocity (V s) *
      Real.sqrt (1 + (unboundedVelocity (V s)) ^ 2) = B s := fun s hs ↦ by
    have h := congrArg Prod.snd (stateTransform_unboundedVelocity (P s) (hPV s hs).2.1)
    rwa [stateTransform_snd] at h
  have hstC : ∀ s ∈ I, P s * (1 + 4 * (unboundedVelocity (V s)) ^ 2) = C s := fun s hs ↦ by
    obtain ⟨hPs, hVs, _⟩ := hPV s hs
    rw [← auxFlux_stateTransform (u := unboundedVelocity (V s)) hPs,
      auxFlux_stateTransform_unboundedVelocity hPs hVs]
  have hpointwise : ∀ {t x : ℝ}, 0 < t → 0 < x → t / x ∈ I →
      let ϑ := t / x;
      DifferentiableAt ℝ (fun τ ↦ P (τ / x)) t ∧ DifferentiableAt ℝ (fun ξ ↦ P (t / ξ)) x ∧
      DifferentiableAt ℝ (fun τ ↦ unboundedVelocity (V (τ / x))) t ∧
      DifferentiableAt ℝ (fun ξ ↦ unboundedVelocity (V (t / ξ))) x ∧
      ((deriv (fun τ ↦ x ^ ((d : ℤ) - 1) *
            (P (τ / x) * (3 + 4 * (unboundedVelocity (V (τ / x))) ^ 2))) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (4 * P (t / ξ) * unboundedVelocity (V (t / ξ)) *
            Real.sqrt (1 + (unboundedVelocity (V (t / ξ))) ^ 2))) x = 0 ∧
        deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * (4 * P (τ / x) * unboundedVelocity (V (τ / x)) *
            Real.sqrt (1 + (unboundedVelocity (V (τ / x))) ^ 2))) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) *
            (P (t / ξ) * (1 + 4 * (unboundedVelocity (V (t / ξ))) ^ 2))) x =
            ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * P (t / x)) ↔
        deriv V ϑ = laiVelRHS d ϑ (V ϑ) ∧ deriv P ϑ = laiPresRHS d ϑ (P ϑ) (V ϑ)) := by
    intro t x ht hx hϑI; obtain ⟨hP_pos, hV_mem, hf_ne⟩ := hPV (t / x) hϑI
    have hP_d := (hP_diff.differentiableAt (hI_open.mem_nhds hϑI)).hasDerivAt
    have hV_d := (hV_diff.differentiableAt (hI_open.mem_nhds hϑI)).hasDerivAt
    have hrt : HasDerivAt (fun τ : ℝ ↦ τ / x) (1 / x) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' t).div_const x
    have hrx : HasDerivAt (fun ξ : ℝ ↦ t / ξ) (-t / x ^ 2) x := by
      simpa [div_eq_mul_inv, neg_div, mul_comm] using (hasDerivAt_inv hx.ne').const_mul t
    have hu_d := hasDerivAt_unboundedVelocity hV_mem
    have hnt : ∀ᶠ τ in 𝓝 t, τ / x ∈ I :=
      hrt.continuousAt.preimage_mem_nhds (hI_open.mem_nhds hϑI)
    have hnx : ∀ᶠ ξ in 𝓝 x, 0 < ξ ∧ t / ξ ∈ I :=
      Filter.inter_mem (Ioi_mem_nhds hx)
        (hrx.continuousAt.preimage_mem_nhds (hI_open.mem_nhds hϑI))
    have he1 : (fun τ : ℝ ↦ x ^ ((d : ℤ) - 1) *
        (P (τ / x) * (3 + 4 * (unboundedVelocity (V (τ / x))) ^ 2))) =ᶠ[𝓝 t]
        (fun τ ↦ x ^ ((d : ℤ) - 1) * A (τ / x)) :=
      hnt.mono fun τ hτ ↦ congrArg (x ^ ((d : ℤ) - 1) * ·) (hstA _ hτ)
    have he2 : (fun ξ : ℝ ↦ ξ ^ ((d : ℤ) - 1) * (4 * P (t / ξ) * unboundedVelocity (V (t / ξ)) *
        Real.sqrt (1 + (unboundedVelocity (V (t / ξ))) ^ 2))) =ᶠ[𝓝 x]
        (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * B (t / ξ)) :=
      hnx.mono fun ξ hξ ↦ congrArg (ξ ^ ((d : ℤ) - 1) * ·) (hstB _ hξ.2)
    have hm1 : (fun τ : ℝ ↦ x ^ ((d : ℤ) - 1) * (4 * P (τ / x) * unboundedVelocity (V (τ / x)) *
        Real.sqrt (1 + (unboundedVelocity (V (τ / x))) ^ 2))) =ᶠ[𝓝 t]
        (fun τ ↦ x ^ ((d : ℤ) - 1) * B (τ / x)) :=
      hnt.mono fun τ hτ ↦ congrArg (x ^ ((d : ℤ) - 1) * ·) (hstB _ hτ)
    have hm2 : (fun ξ : ℝ ↦ ξ ^ ((d : ℤ) - 1) *
        (P (t / ξ) * (1 + 4 * (unboundedVelocity (V (t / ξ))) ^ 2))) =ᶠ[𝓝 x]
        (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * C (t / ξ)) :=
      hnx.mono fun ξ hξ ↦ congrArg (ξ ^ ((d : ℤ) - 1) * ·) (hstC _ hξ.2)
    have hx_ne : x ^ ((d : ℤ) - 2) ≠ 0 := zpow_ne_zero _ hx.ne'
    refine ⟨(hP_d.comp t hrt).differentiableAt, (hP_d.comp x hrx).differentiableAt,
      (hu_d.comp t (hV_d.comp t hrt)).differentiableAt,
      (hu_d.comp x (hV_d.comp x hrx)).differentiableAt, ?_⟩
    rw [he1.deriv_eq, he2.deriv_eq, hm1.deriv_eq, hm2.deriv_eq,
      deriv_selfSim_time d hx
        (hasDerivAt_selfSim_even (α := 3) (β := 1) (by norm_num) hV_mem hP_d hV_d),
      deriv_selfSim_space d hx (hasDerivAt_selfSim_B hV_mem hP_d hV_d),
      deriv_selfSim_time d hx (hasDerivAt_selfSim_B hV_mem hP_d hV_d),
      deriv_selfSim_space d hx
        (hasDerivAt_selfSim_even (α := 1) (β := 3) (by norm_num) hV_mem hP_d hV_d)]
    simp only [one_mul, ← mul_add, show ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * P (t / x) =
        x ^ ((d : ℤ) - 2) * (((d : ℝ) - 1) * P (t / x)) by ring,
      mul_eq_zero_iff_left hx_ne, mul_right_inj' hx_ne]
    exact selfSim_cramer_iff rfl hP_pos hV_mem hf_ne
  rw [isClassicalRadialEulerOn_iff]; constructor
  · intro hE ϑ hϑ; have hϑ_pos := hI_pos hϑ
    have h1 := hE ϑ 1 ⟨hϑ_pos, zero_lt_one, by simpa using hϑ⟩
    simpa [div_one] using ((hpointwise hϑ_pos zero_lt_one (by simpa using hϑ)).2.2.2.2).mp
      ⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
  · intro hODE t x ⟨ht, hx, htx⟩; obtain ⟨hPt, hPx, hut, hux, heq⟩ := hpointwise ht hx htx
    exact ⟨hx, (hPV _ htx).1, hPt, hPx, hut, hux, (heq.mpr (hODE (t / x) htx)).1,
      (heq.mpr (hODE (t / x) htx)).2⟩

/-- **Self-similar multi-dimensional PDE ↔ ODE equivalence** for `d ≥ 1` and `C¹` profiles. -/
theorem isClassicalEulerSolutionOn_selfSimilar_iff {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_pos : I ⊆ Ioi 0) {P V : ℝ → ℝ}
    (hP_c1 : ContDiffOn ℝ 1 P I) (hV_c1 : ContDiffOn ℝ 1 V I)
    (hPV : ∀ ϑ ∈ I, 0 < P ϑ ∧ V ϑ ∈ Ioo (-1 : ℝ) 1 ∧ laiDenom ϑ (V ϑ) ≠ 0) :
    IsClassicalEulerSolutionOn
        {q : ℝ × EuclideanSpace ℝ (Fin d) | q.2 ≠ 0 ∧ 0 < q.1 ∧ q.1 / ‖q.2‖ ∈ I}
        (radialPressure (fun t r ↦ P (t / r)))
        (radialVelocityField (fun t r ↦ unboundedVelocity (V (t / r)))) ↔
      ∀ ϑ ∈ I, deriv V ϑ = laiVelRHS d ϑ (V ϑ) ∧ deriv P ϑ = laiPresRHS d ϑ (P ϑ) (V ϑ) := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 / q.2 ∈ I}
  have hQ_open : IsOpen Q := by
    convert (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).inter
      ((continuousOn_fst.div continuousOn_snd
          fun _ (hq : (0 : ℝ) < _) ↦ hq.ne').isOpen_inter_preimage
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd) hI_open) using 1
    ext ⟨t, r⟩; simp [Q]
  have hdiv_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1 / q.2) Q :=
    contDiffOn_fst.div contDiffOn_snd (fun _ hq ↦ hq.2.1.ne')
  have hunb_c1 : ContDiffOn ℝ 1 unboundedVelocity (Ioo (-1 : ℝ) 1) := by
    rw [unboundedVelocity_def]
    exact contDiffOn_id.div (fun v hv ↦
      (Real.contDiffAt_sqrt (by nlinarith [hv.1, hv.2] : 1 - v ^ 2 ≠ 0)).comp_contDiffWithinAt v
        ((contDiffOn_const.sub (contDiffOn_id.pow 2)) v hv))
      fun v hv ↦ (Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])).ne'
  have hdom_eq : {q : ℝ × EuclideanSpace ℝ (Fin d) | q.2 ≠ 0 ∧ 0 < q.1 ∧ q.1 / ‖q.2‖ ∈ I} =
      {q : ℝ × EuclideanSpace ℝ (Fin d) | q.2 ≠ 0 ∧ (q.1, ‖q.2‖) ∈ Q} := by
    ext ⟨t, x⟩; simp only [mem_ofPred_eq, Q]
    exact ⟨fun ⟨hx, ht, hI⟩ ↦ ⟨hx, ht, norm_pos_iff.mpr hx, hI⟩,
      fun ⟨hx, ht, _, hI⟩ ↦ ⟨hx, ht, hI⟩⟩
  rw [hdom_eq, isClassicalEulerSolutionOn_radial_iff hd hQ_open (fun _ hq ↦ hq.2.1)
    (show ContDiffOn ℝ 1 (Function.uncurry fun t r ↦ P (t / r)) Q from
      hP_c1.comp hdiv_c1 fun _ hq ↦ hq.2.2)
    (show ContDiffOn ℝ 1 (Function.uncurry fun t r ↦ unboundedVelocity (V (t / r))) Q from
      hunb_c1.comp (hV_c1.comp hdiv_c1 fun _ hq ↦ hq.2.2) fun _ hq ↦ (hPV _ hq.2.2).2.1)
    (fun _ hq ↦ (hPV _ hq.2.2).1)]
  exact isClassicalRadialEulerOn_selfSimilar_iff d hI_open hI_pos
    (hP_c1.differentiableOn one_ne_zero) (hV_c1.differentiableOn one_ne_zero) hPV

/-! ### 3. Maximal existence interval `(0, ϑ_max)`, monotonicity, and singular limits -/

/-- Forward existence horizons `T ≥ 0` admitting a local solution `V` of the self-similar velocity
ODE on `[0, T]` with `V(0) = v₀`, `V(ϑ) ∈ (-1, 0)`, and `f(ϑ, V(ϑ)) > 0`. -/
def laiExistenceSet (d : ℕ) (v₀ : ℝ) : Set ℝ :=
  {T : ℝ | 0 ≤ T ∧ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
    (∀ ϑ ∈ Icc 0 T, V ϑ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom ϑ (V ϑ)) ∧
    ∀ ϑ ∈ Icc 0 T, HasDerivWithinAt V (laiVelRHS d ϑ (V ϑ)) (Icc 0 T) ϑ}
lemma laiExistenceSet_def (d : ℕ) (v₀ : ℝ) :
    laiExistenceSet d v₀ = {T : ℝ | 0 ≤ T ∧ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
      (∀ ϑ ∈ Icc 0 T, V ϑ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom ϑ (V ϑ)) ∧
      ∀ ϑ ∈ Icc 0 T, HasDerivWithinAt V (laiVelRHS d ϑ (V ϑ)) (Icc 0 T) ϑ} := by rfl
@[simp] lemma mem_laiExistenceSet_iff {d : ℕ} {v₀ T : ℝ} :
    T ∈ laiExistenceSet d v₀ ↔ 0 ≤ T ∧ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
      (∀ ϑ ∈ Icc 0 T, V ϑ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom ϑ (V ϑ)) ∧
      ∀ ϑ ∈ Icc 0 T, HasDerivWithinAt V (laiVelRHS d ϑ (V ϑ)) (Icc 0 T) ϑ := Iff.rfl

/-- Maximal forward existence bound `ϑ_max = sup (laiExistenceSet d v₀)`. -/
noncomputable def laiThetaMax (d : ℕ) (v₀ : ℝ) : ℝ := sSup (laiExistenceSet d v₀)
lemma laiThetaMax_def : laiThetaMax = fun d v₀ ↦ sSup (laiExistenceSet d v₀) := by rfl
lemma laiThetaMax_apply (d : ℕ) (v₀ : ℝ) : laiThetaMax d v₀ = sSup (laiExistenceSet d v₀) := by rfl

/-- Maximal velocity solution `V(ϑ)` of the self-similar velocity ODE with `V(0) = v₀`. -/
noncomputable def laiMaxVelSol (d : ℕ) (v₀ ϑ : ℝ) : ℝ :=
  @dite ℝ (0 ≤ ϑ ∧ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
      (∀ τ ∈ Icc 0 ϑ, V τ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom τ (V τ)) ∧
      ∀ τ ∈ Icc 0 ϑ, HasDerivWithinAt V (laiVelRHS d τ (V τ)) (Icc 0 ϑ) τ)
    (Classical.propDecidable _) (fun h ↦ h.2.choose ϑ) (fun _ ↦ v₀)
lemma laiMaxVelSol_def (d : ℕ) (v₀ : ℝ) :
    laiMaxVelSol d v₀ = fun ϑ ↦
      @dite ℝ (0 ≤ ϑ ∧ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
          (∀ τ ∈ Icc 0 ϑ, V τ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom τ (V τ)) ∧
          ∀ τ ∈ Icc 0 ϑ, HasDerivWithinAt V (laiVelRHS d τ (V τ)) (Icc 0 ϑ) τ)
        (Classical.propDecidable _) (fun h ↦ h.2.choose ϑ) (fun _ ↦ v₀) := by rfl
@[simp] theorem laiMaxVelSol_zero (d : ℕ) (v₀ : ℝ) : laiMaxVelSol d v₀ 0 = v₀ := by
  classical
  rw [laiMaxVelSol_def]; dsimp only; split_ifs with h
  · exact h.2.choose_spec.1
  · rfl

/-- Maximal pressure solution `P(ϑ)` of the self-similar ODE system with `P(0) = 1`. -/
noncomputable def laiMaxPresSol (d : ℕ) (v₀ ϑ : ℝ) : ℝ :=
  Real.exp (∫ τ in (0 : ℝ)..ϑ,
    ((d : ℝ) - 1) * (4 * laiMaxVelSol d v₀ τ * (τ * laiMaxVelSol d v₀ τ - 1)) /
      laiDenom τ (laiMaxVelSol d v₀ τ))
lemma laiMaxPresSol_def (d : ℕ) (v₀ : ℝ) :
    laiMaxPresSol d v₀ = fun ϑ ↦ Real.exp (∫ τ in (0 : ℝ)..ϑ,
      ((d : ℝ) - 1) * (4 * laiMaxVelSol d v₀ τ * (τ * laiMaxVelSol d v₀ τ - 1)) /
        laiDenom τ (laiMaxVelSol d v₀ τ)) := by rfl
lemma laiMaxPresSol_apply (d : ℕ) (v₀ ϑ : ℝ) :
    laiMaxPresSol d v₀ ϑ = Real.exp (∫ τ in (0 : ℝ)..ϑ,
      ((d : ℝ) - 1) * (4 * laiMaxVelSol d v₀ τ * (τ * laiMaxVelSol d v₀ τ - 1)) /
        laiDenom τ (laiMaxVelSol d v₀ τ)) := by rfl
@[simp] theorem laiMaxPresSol_zero (d : ℕ) (v₀ : ℝ) : laiMaxPresSol d v₀ 0 = 1 := by
  simp [laiMaxPresSol_apply]
theorem laiMaxPresSol_pos (d : ℕ) (v₀ ϑ : ℝ) : 0 < laiMaxPresSol d v₀ ϑ := Real.exp_pos _

private def laiDomain : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | -1 < q.1 ∧ q.2 ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom q.1 q.2}
private noncomputable def laiVecField (d : ℕ) (q : ℝ × ℝ) : ℝ × ℝ := (1, laiVelRHS d q.1 q.2)

private lemma isOpen_laiDomain : IsOpen laiDomain := by
  convert (isOpen_lt (continuous_const (y := (-1 : ℝ))) continuous_fst).inter
    ((isOpen_lt (continuous_const (y := (-1 : ℝ))) continuous_snd).inter
      ((isOpen_lt continuous_snd (continuous_const (y := (0 : ℝ)))).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_laiDenom_uncurry))) using 1
  ext ⟨τ, v⟩; simp [laiDomain, and_assoc]

private lemma locallyLipschitzOn_laiVecField (d : ℕ) :
    LocallyLipschitzOn laiDomain (laiVecField d) := by
  have hnum : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ((d : ℝ) - 1) * (q.2 * (q.2 - q.1) * (1 - q.2 ^ 2))) laiDomain :=
    contDiffOn_const.mul ((contDiffOn_snd.mul (contDiffOn_snd.sub contDiffOn_fst)).mul
      (contDiffOn_const.sub (contDiffOn_snd.pow 2)))
  have hden : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ laiDenom q.1 q.2) laiDomain := by
    simp only [laiDenom_apply]
    exact (contDiffOn_const.mul
      (((contDiffOn_fst.mul contDiffOn_snd).sub contDiffOn_const).pow 2)).sub
      ((contDiffOn_snd.sub contDiffOn_fst).pow 2)
  have hc1 : ContDiffOn ℝ 1 (laiVecField d) laiDomain :=
    contDiffOn_const.prodMk (hnum.div hden fun _ hq ↦ hq.2.2.ne')
  intro z hz
  obtain ⟨K, s, hs, hlip⟩ := (hc1.contDiffAt (isOpen_laiDomain.mem_nhds hz)).exists_lipschitzOnWith
  exact ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩

private lemma le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Ioo a b, 0 ≤ g' t) : g a ≤ g b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  · rw [interior_Icc]; exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro t ht; rw [(hd t ht).deriv]; exact hnn t ht

private lemma ge_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hnp : ∀ t ∈ Ioo a b, g' t ≤ 0) : g b ≤ g a := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  · rw [interior_Icc]; exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro t ht; rw [(hd t ht).deriv]; exact hnp t ht

private lemma eq_const_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t)
    {t : ℝ} (ht : t ∈ Icc a b) : g t = g a := by
  have hc := hg_cont.mono (Icc_subset_Icc_right ht.2)
  have hd : ∀ s ∈ Ioo a t, HasDerivAt g 0 s := fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩
  exact le_antisymm (ge_of_hasDerivAt_nonpos ht.1 hc hd fun _ _ ↦ le_rfl)
    (le_of_hasDerivAt_nonneg ht.1 hc hd fun _ _ ↦ le_rfl)

private lemma fst_eq_of_isLocalForwardODESol {d : ℕ} {v₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (laiVecField d) laiDomain (0, v₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (x t).1 = t := by
  have hg : (x t).1 - t = (x 0).1 - 0 :=
    eq_const_of_hasDerivAt_zero (g := fun s ↦ (x s).1 - s)
      ((continuous_fst.comp_continuousOn hx.continuousOn).fun_sub continuousOn_id)
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun τ ↦ (x τ).1) 1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hx.hasDerivAt hs)
        simpa using h1.fun_sub (hasDerivAt_id' s)) ht
  rw [hx.apply_zero] at hg; linarith

private lemma laiExistenceSet_eq_forwardExistenceSet (d : ℕ) (v₀ : ℝ) :
    laiExistenceSet d v₀ = ODE.forwardExistenceSet (laiVecField d) laiDomain (0, v₀) := by
  ext T; rw [mem_laiExistenceSet_iff, ODE.mem_forwardExistenceSet_iff]; constructor
  · rintro ⟨hT, V, hV0, hVdom, hVd⟩
    exact ⟨fun t ↦ (t, V t), hT, by simp [hV0],
      fun t ht ↦ ⟨by linarith [ht.1], (hVdom t ht).1, (hVdom t ht).2⟩,
      fun t ht ↦ (hasDerivAt_id' t).hasDerivWithinAt.prodMk (hVd t ht)⟩
  · rintro ⟨x, hx⟩
    refine ⟨hx.nonneg, fun t ↦ (x t).2, show (x 0).2 = v₀ by rw [hx.apply_zero],
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hm : -1 < (x t).1 ∧ (x t).2 ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom (x t).1 (x t).2 :=
        hx.mem_domain ht
      rw [fst_eq_of_isLocalForwardODESol hx ht] at hm; exact ⟨hm.2.1, hm.2.2⟩
    · have hsnd : HasDerivWithinAt (fun τ ↦ (x τ).2) (laiVelRHS d (x t).1 (x t).2) (Icc 0 T) t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt ht)
      rwa [fst_eq_of_isLocalForwardODESol hx ht] at hsnd

private lemma two_le_of_mem_pair {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) : 2 ≤ d := by
  rcases hd with rfl | rfl <;> omega
private lemma sub_one_le_two_of_mem_pair {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) :
    (d : ℝ) - 1 ≤ 2 := by rcases hd with rfl | rfl <;> norm_num

private lemma not_exists_globalForwardODESol_laiVecField {d : ℕ} (hd : 2 ≤ d)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ¬ ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (laiVecField d) laiDomain (0, v₀) x := by
  rintro ⟨x, hx⟩; let V : ℝ → ℝ := fun t ↦ (x t).2
  have hfst : ∀ t ≥ 0, (x t).1 = t := fun t ht ↦
    fst_eq_of_isLocalForwardODESol (hx.restrict_Icc ht) ⟨ht, le_rfl⟩
  have hV0 : V 0 = v₀ := by simp [V, hx.apply_zero]
  have hVdom : ∀ t ≥ 0, V t ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom t (V t) := fun t ht ↦ by
    have hm : -1 < (x t).1 ∧ V t ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom (x t).1 (V t) := hx.mem_domain ht
    rw [hfst t ht] at hm; exact ⟨hm.2.1, hm.2.2⟩
  have hV_cont : ContinuousOn V (Ici 0) := continuous_snd.comp_continuousOn hx.continuousOn
  have hV_deriv : ∀ t > 0, HasDerivAt V (laiVelRHS d t (V t)) t := fun t ht ↦ by
    have hsnd : HasDerivAt V (laiVelRHS d (x t).1 (V t)) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
    rwa [hfst t ht.le] at hsnd
  have hV_mono : StrictMonoOn V (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hV_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hV_deriv t ht).deriv]
    exact laiVelRHS_pos hd ht.le (hVdom t ht.le).1 (hVdom t ht.le).2
  by_cases hex : ∃ t₀ ≥ (2 : ℝ), -(1 / Real.sqrt 3) < V t₀
  · obtain ⟨t₀, ht₀, hgt⟩ := hex
    set ε : ℝ := V t₀ + 1 / Real.sqrt 3 with hε_def
    have hε : 0 < ε := by rw [hε_def]; linarith
    set T : ℝ := max (t₀ + 1) (2 / ε + 2)
    have ht₀_T : t₀ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hT_ge2 : 2 < T := lt_of_le_of_lt ht₀ ht₀_T
    have hT_pos : 0 < T := by linarith
    have hVT_gt := hV_mono (by linarith : (0 : ℝ) ≤ t₀) hT_pos.le ht₀_T
    have hVT_lt := (laiDenom_pos_iff_lt_denomRootNeg (sqrt_three_lt_two.trans hT_ge2)
      (hVdom T hT_pos.le).1).mp (hVdom T hT_pos.le).2
    have hden_T : 0 < Real.sqrt 3 * T - 1 := by nlinarith [one_lt_sqrt_three]
    have hprod_gt : 2 / ε < Real.sqrt 3 * (Real.sqrt 3 * T - 1) := by
      have hexp : Real.sqrt 3 * (Real.sqrt 3 * T - 1) = 3 * T - Real.sqrt 3 := by
        linear_combination T * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      linarith [le_max_right (t₀ + 1) (2 / ε + 2), sqrt_three_lt_two]
    have hdiv : 2 / (Real.sqrt 3 * (Real.sqrt 3 * T - 1)) < ε :=
      (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hprod_gt)
    rw [denomRootNeg_eq_neg_inv_add hden_T.ne', neg_div] at hVT_lt; linarith [hε_def]
  · push Not at hex
    have hv₀_sq : 0 < 1 - v₀ ^ 2 := by nlinarith [hv₀.1, hv₀.2]
    set c : ℝ := (1 - v₀ ^ 2) / 24 with hc_def
    have hc_pos : 0 < c := by rw [hc_def]; positivity
    have hderiv_lb : ∀ t ≥ (2 : ℝ), c / t ≤ laiVelRHS d t (V t) := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith
      have hVt_le := hex t ht
      have hVt_half : 1 / 2 ≤ -V t := by
        linarith [div_lt_div_of_pos_left one_pos
          (Real.sqrt_pos.mpr (by norm_num)) sqrt_three_lt_two]
      have hVt_ge_v0 : v₀ ≤ V t := hV0 ▸ (hV_mono le_rfl ht_pos.le ht_pos).le
      have hV_ioo := (hVdom t ht_pos.le).1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd]
      have h2 := mul_le_mul hVt_half (by linarith [hV_ioo.2] : t ≤ t - V t) ht_pos.le (by linarith)
      have h3 := mul_le_mul h2 (by nlinarith [hV_ioo.1, hV_ioo.2] : 1 - v₀ ^ 2 ≤ 1 - (V t) ^ 2)
        hv₀_sq.le (by nlinarith [hV_ioo.2])
      have hnum_lb : (1 - v₀ ^ 2) / 2 * t ≤
          ((d : ℝ) - 1) * (V t * (V t - t) * (1 - (V t) ^ 2)) := by
        have h4 := mul_le_mul hd1 h3 (mul_nonneg (by positivity) hv₀_sq.le) (by linarith)
        linarith [show V t * (V t - t) = (-V t) * (t - V t) by ring]
      have hden_ub : laiDenom t (V t) ≤ 12 * t ^ 2 := by
        rw [laiDenom_apply]
        have h1 : t * V t - 1 < 0 := by nlinarith [hV_ioo.2]
        have h2 : -(2 * t) ≤ t * V t - 1 := by nlinarith [hV_ioo.1]
        have hsq_le : (t * V t - 1) ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (V t - t)]
      rw [laiVelRHS_apply]
      calc c / t = ((1 - v₀ ^ 2) / 2 * t) / (12 * t ^ 2) := by
            rw [hc_def]; field_simp [ht_pos.ne']; ring
        _ ≤ (((d : ℝ) - 1) * (V t * (V t - t) * (1 - (V t) ^ 2))) / (12 * t ^ 2) :=
            div_le_div_of_nonneg_right hnum_lb (by positivity)
        _ ≤ (((d : ℝ) - 1) * (V t * (V t - t) * (1 - (V t) ^ 2))) / laiDenom t (V t) :=
            div_le_div_of_nonneg_left (le_trans (by positivity) hnum_lb)
              (hVdom t ht_pos.le).2 hden_ub
    set R : ℝ := (1 - V 2) / c
    have hR_pos : 0 < R := div_pos (by linarith [(hVdom 2 (by norm_num)).1.2]) hc_pos
    set T : ℝ := 2 * Real.exp R with hT_def
    have hT_gt : 2 < T := by rw [hT_def]; linarith [Real.one_lt_exp_iff.mpr hR_pos]
    let G : ℝ → ℝ := fun t ↦ V t - c * Real.log t
    have hG_cont : ContinuousOn G (Icc 2 T) :=
      (hV_cont.mono fun s (hs : s ∈ Icc 2 T) ↦ show (0 : ℝ) ≤ s by linarith [hs.1]).fun_sub
        (continuousOn_const.mul (Real.continuousOn_log.mono fun s (hs : s ∈ Icc 2 T) ↦
          show s ≠ 0 by linarith [hs.1]))
    have hG_deriv : ∀ t ∈ Ioo 2 T, HasDerivAt G (laiVelRHS d t (V t) - c / t) t := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      simpa [G, div_eq_mul_inv] using
        (hV_deriv t ht_pos).fun_sub ((Real.hasDerivAt_log ht_pos.ne').const_mul c)
    have hle := le_of_hasDerivAt_nonneg hT_gt.le hG_cont hG_deriv fun t ht ↦ by
      linarith [hderiv_lb t ht.1.le]
    have hlogT : Real.log T - Real.log 2 = R := by
      rw [hT_def, Real.log_mul two_ne_zero (Real.exp_pos R).ne', Real.log_exp]; ring
    have hcR : c * (Real.log T - Real.log 2) = 1 - V 2 := by
      rw [hlogT]; exact mul_div_cancel₀ _ hc_pos.ne'
    linarith [(hVdom T (by linarith)).1.2]

/-- No global forward solution of the self-similar velocity ODE exists on `[0, ∞)` staying in
`(-1, 0)` with positive denominator when `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`. -/
theorem not_exists_global_laiVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ¬ ∃ V : ℝ → ℝ, V 0 = v₀ ∧
      (∀ ϑ ∈ Ici 0, V ϑ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom ϑ (V ϑ)) ∧
      ∀ ϑ ∈ Ici 0, HasDerivWithinAt V (laiVelRHS d ϑ (V ϑ)) (Ici 0) ϑ := by
  rintro ⟨V, hV0, hVdom, hVd⟩
  exact not_exists_globalForwardODESol_laiVecField (two_le_of_mem_pair hd) hv₀
    ⟨fun t ↦ (t, V t), by simp [hV0],
      fun t ht ↦ ⟨by linarith [mem_Ici.mp ht], (hVdom t ht).1, (hVdom t ht).2⟩,
      fun t ht ↦ (hasDerivAt_id' t).hasDerivWithinAt.prodMk (hVd t ht)⟩

private lemma exists_compact_exit_laiVecField {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ∃ x : ℝ → ℝ × ℝ, 0 < laiThetaMax d v₀ ∧
      ODE.forwardExistenceSet (laiVecField d) laiDomain (0, v₀) = Ico 0 (laiThetaMax d v₀) ∧
      ODE.IsForwardODESolIco (laiVecField d) laiDomain (0, v₀) (laiThetaMax d v₀) x ∧
      (∀ ϑ ∈ Ico 0 (laiThetaMax d v₀), (x ϑ).1 = ϑ ∧ laiMaxVelSol d v₀ ϑ = (x ϑ).2) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ laiDomain →
        ∃ t₀ ∈ Ico 0 (laiThetaMax d v₀), ∀ t ∈ Ico t₀ (laiThetaMax d v₀), x t ∉ K := by
  classical
  have hx₀ : ((0 : ℝ), v₀) ∈ laiDomain :=
    ⟨by norm_num, hv₀, laiDenom_zero_left_pos ⟨hv₀.1, hv₀.2.trans zero_lt_one⟩⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_laiDomain
      (locallyLipschitzOn_laiVecField d) hx₀ with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hS_eq, hx, _, hexit⟩
  · exact False.elim
      (not_exists_globalForwardODESol_laiVecField (two_le_of_mem_pair hd) hv₀ ⟨x, hx⟩)
  · have hT_eq : laiThetaMax d v₀ = T_max := by
      rw [laiThetaMax_apply, laiExistenceSet_eq_forwardExistenceSet, hS_eq, csSup_Ico hT_pos]
    rw [← hT_eq] at hT_pos hS_eq hx hexit
    refine ⟨x, hT_pos, hS_eq, hx, fun ϑ hϑ ↦ ?_, hexit⟩
    refine ⟨fst_eq_of_isLocalForwardODESol (hx.restrict_Icc hϑ.1 hϑ.2) ⟨hϑ.1, le_rfl⟩, ?_⟩
    have hmem : ϑ ∈ laiExistenceSet d v₀ := by
      rw [laiExistenceSet_eq_forwardExistenceSet, hS_eq]; exact hϑ
    rw [mem_laiExistenceSet_iff] at hmem; rw [laiMaxVelSol_def]; dsimp only; split_ifs
    obtain ⟨hW0, hWdom, hWd⟩ := hmem.2.choose_spec
    have hy : ODE.IsLocalForwardODESol (laiVecField d) laiDomain (0, v₀) ϑ
        (fun t ↦ (t, hmem.2.choose t)) :=
      ⟨hϑ.1, by simp [hW0], fun t ht ↦ ⟨by linarith [ht.1], (hWdom t ht).1, (hWdom t ht).2⟩,
        fun t ht ↦ (hasDerivAt_id' t).hasDerivWithinAt.prodMk (hWd t ht)⟩
    exact congrArg Prod.snd (ODE.eqOn_Icc_of_locallyLipschitzOn
      (locallyLipschitzOn_laiVecField d) hy (hx.restrict_Icc hϑ.1 hϑ.2) ⟨hϑ.1, le_rfl⟩)

/-- For `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`, `laiExistenceSet d v₀ = [0, ϑ_max)` and `ϑ_max > 0`. -/
theorem laiThetaMax_pos {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : 0 < laiThetaMax d v₀ :=
  (exists_compact_exit_laiVecField hd hv₀).choose_spec.1
theorem laiExistenceSet_eq_Ico {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : laiExistenceSet d v₀ = Ico 0 (laiThetaMax d v₀) := by
  rw [laiExistenceSet_eq_forwardExistenceSet]
  exact (exists_compact_exit_laiVecField hd hv₀).choose_spec.2.1

/-- Domain bounds, ODE derivatives, and strict monotonicity of `laiMaxVelSol` on `[0, ϑ_max)`. -/
theorem laiMaxVelSol_mem_Ioo {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ico 0 (laiThetaMax d v₀)) :
    laiMaxVelSol d v₀ ϑ ∈ Ioo (-1 : ℝ) 0 := by
  obtain ⟨x, _, _, hx, hEq, _⟩ := exists_compact_exit_laiVecField hd hv₀
  rw [(hEq ϑ hϑ).2]; exact (hx.mem_domain hϑ).2.1
theorem laiDenom_laiMaxVelSol_pos {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ico 0 (laiThetaMax d v₀)) :
    0 < laiDenom ϑ (laiMaxVelSol d v₀ ϑ) := by
  obtain ⟨x, _, _, hx, hEq, _⟩ := exists_compact_exit_laiVecField hd hv₀
  have hm : -1 < (x ϑ).1 ∧ (x ϑ).2 ∈ Ioo (-1 : ℝ) 0 ∧ 0 < laiDenom (x ϑ).1 (x ϑ).2 :=
    hx.mem_domain hϑ
  rw [(hEq ϑ hϑ).1, ← (hEq ϑ hϑ).2] at hm; exact hm.2.2
theorem hasDerivWithinAt_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ico 0 (laiThetaMax d v₀)) :
    HasDerivWithinAt (laiMaxVelSol d v₀) (laiVelRHS d ϑ (laiMaxVelSol d v₀ ϑ))
      (Ico 0 (laiThetaMax d v₀)) ϑ := by
  obtain ⟨x, _, _, hx, hEq, _⟩ := exists_compact_exit_laiVecField hd hv₀
  have hsnd : HasDerivWithinAt (fun τ ↦ (x τ).2) (laiVelRHS d (x ϑ).1 (x ϑ).2)
      (Ico 0 (laiThetaMax d v₀)) ϑ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ϑ (hx.hasDerivWithinAt hϑ)
  rw [(hEq ϑ hϑ).1, ← (hEq ϑ hϑ).2] at hsnd
  exact hsnd.congr (fun τ hτ ↦ (hEq τ hτ).2) (hEq ϑ hϑ).2
theorem hasDerivAt_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀)) :
    HasDerivAt (laiMaxVelSol d v₀) (laiVelRHS d ϑ (laiMaxVelSol d v₀ ϑ)) ϑ :=
  (hasDerivWithinAt_laiMaxVelSol hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).hasDerivAt (Ico_mem_nhds hϑ.1 hϑ.2)
theorem deriv_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀)) :
    deriv (laiMaxVelSol d v₀) ϑ = laiVelRHS d ϑ (laiMaxVelSol d v₀ ϑ) :=
  (hasDerivAt_laiMaxVelSol hd hv₀ hϑ).deriv
theorem continuousOn_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : ContinuousOn (laiMaxVelSol d v₀) (Ico 0 (laiThetaMax d v₀)) :=
  fun _ hϑ ↦ (hasDerivWithinAt_laiMaxVelSol hd hv₀ hϑ).continuousWithinAt
theorem deriv_laiMaxVelSol_pos {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀)) :
    0 < deriv (laiMaxVelSol d v₀) ϑ := by
  rw [deriv_laiMaxVelSol hd hv₀ hϑ]
  exact laiVelRHS_pos (two_le_of_mem_pair hd) hϑ.1.le
    (laiMaxVelSol_mem_Ioo hd hv₀ ⟨hϑ.1.le, hϑ.2⟩) (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩)
theorem strictMonoOn_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : StrictMonoOn (laiMaxVelSol d v₀) (Ico 0 (laiThetaMax d v₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 _) (continuousOn_laiMaxVelSol hd hv₀) fun ϑ hϑ ↦ ?_
  rw [interior_Ico] at hϑ; exact deriv_laiMaxVelSol_pos hd hv₀ hϑ
theorem laiMaxVelSol_lt_denomRootNeg {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (Real.sqrt 3) (laiThetaMax d v₀)) :
    laiMaxVelSol d v₀ ϑ < denomRootNeg ϑ :=
  (laiDenom_pos_iff_lt_denomRootNeg hϑ.1 (laiMaxVelSol_mem_Ioo hd hv₀
    ⟨(Real.sqrt_pos.mpr (by norm_num)).le.trans hϑ.1.le, hϑ.2⟩)).mp
    (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨(Real.sqrt_pos.mpr (by norm_num)).le.trans hϑ.1.le, hϑ.2⟩)

private lemma false_of_compact_box {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ B c : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (hB : laiThetaMax d v₀ ≤ B) (hc_neg : c < 0)
    (hdom : ∀ τ ∈ Icc 0 B, ∀ v ∈ Icc v₀ c, 0 < laiDenom τ v)
    (hub : ∀ ϑ ∈ Ico 0 (laiThetaMax d v₀), laiMaxVelSol d v₀ ϑ ≤ c) : False := by
  obtain ⟨x, hT_pos, _, _, hEq, hexit⟩ := exists_compact_exit_laiVecField hd hv₀
  obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 B ×ˢ Icc v₀ c) (isCompact_Icc.prod isCompact_Icc)
    fun ⟨τ, v⟩ ⟨hτ, hv⟩ ↦ ⟨by linarith [hτ.1],
      ⟨lt_of_lt_of_le hv₀.1 hv.1, lt_of_le_of_lt hv.2 hc_neg⟩, hdom τ hτ v hv⟩
  have hv₀_le : v₀ ≤ laiMaxVelSol d v₀ t₀ := by
    rcases ht₀.1.eq_or_lt with rfl | hpos
    · simp
    · exact (laiMaxVelSol_zero d v₀).symm.trans_le
        (strictMonoOn_laiMaxVelSol hd hv₀ ⟨le_rfl, hT_pos⟩ ht₀ hpos).le
  have hx_eq : x t₀ = (t₀, laiMaxVelSol d v₀ t₀) := Prod.ext (hEq t₀ ht₀).1 (hEq t₀ ht₀).2.symm
  exact hout t₀ ⟨le_rfl, ht₀.2⟩ (hx_eq ▸ ⟨⟨ht₀.1, ht₀.2.le.trans hB⟩, ⟨hv₀_le, hub t₀ ht₀⟩⟩)

/-- **Lower bound `√3 < ϑ_max`**: for `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`, `√3 < laiThetaMax d v₀`. -/
theorem laiThetaMax_gt_sqrt_three {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : Real.sqrt 3 < laiThetaMax d v₀ := by
  set ϑMax := laiThetaMax d v₀; set V := laiMaxVelSol d v₀; let w : ℝ → ℝ := fun τ ↦ -V τ
  have hd_le := sub_one_le_two_of_mem_pair hd
  have hw_pos : ∀ τ ∈ Ico 0 ϑMax, 0 < w τ := fun τ hτ ↦
    neg_pos.mpr (laiMaxVelSol_mem_Ioo hd hv₀ hτ).2
  have h_gt_one : 1 < ϑMax := by
    by_contra hle1; push Not at hle1
    have hc0_neg : v₀ * Real.exp (-4) < 0 := mul_neg_of_neg_of_pos hv₀.2 (Real.exp_pos (-4))
    refine false_of_compact_box hd hv₀ hle1 hc0_neg
      (fun τ hτ v hv ↦ laiDenom_pos_of_mem_Icc_sqrt_three ⟨hτ.1, hτ.2.trans one_lt_sqrt_three.le⟩
        ⟨lt_of_lt_of_le hv₀.1 hv.1, lt_of_le_of_lt hv.2 hc0_neg⟩) fun ϑ hϑ ↦ ?_
    let L₀ : ℝ → ℝ := fun τ ↦ 4 * τ + Real.log (w τ)
    have hwc := ((continuousOn_laiMaxVelSol hd hv₀).mono
      fun s (hs : s ∈ Icc 0 ϑ) ↦ ⟨hs.1, hs.2.trans_lt hϑ.2⟩).neg
    have hL₀_cont : ContinuousOn L₀ (Icc 0 ϑ) := (continuousOn_const.mul continuousOn_id).fun_add
      (Real.continuousOn_log.comp hwc fun τ hτ ↦ (hw_pos τ ⟨hτ.1, hτ.2.trans_lt hϑ.2⟩).ne')
    have hL₀_d : ∀ τ ∈ Ioo 0 ϑ, HasDerivAt L₀ (4 - laiVelRHS d τ (V τ) / w τ) τ := fun τ hτ ↦ by
      have hτ_oo : τ ∈ Ioo 0 ϑMax := ⟨hτ.1, hτ.2.trans hϑ.2⟩
      have hwd : HasDerivAt w (-laiVelRHS d τ (V τ)) τ := (hasDerivAt_laiMaxVelSol hd hv₀ hτ_oo).neg
      simpa [L₀, sub_eq_add_neg, neg_div] using ((hasDerivAt_id' τ).const_mul (4 : ℝ)).fun_add
        (hwd.log (hw_pos τ ⟨hτ.1.le, hτ_oo.2⟩).ne')
    have h0_le := le_of_hasDerivAt_nonneg hϑ.1 hL₀_cont hL₀_d fun τ hτ ↦ by
      have hτ_mem : τ ∈ Ico 0 ϑMax := ⟨hτ.1.le, hτ.2.trans hϑ.2⟩
      have hτ_le1 : τ ≤ 1 := hτ.2.le.trans (hϑ.2.le.trans hle1)
      have hw_lt1 : w τ < 1 := by linarith [(laiMaxVelSol_mem_Ioo hd hv₀ hτ_mem).1]
      have hw0 := hw_pos τ hτ_mem
      have hden_gt1 : 1 < laiDenom τ (V τ) := by
        have hid : laiDenom τ (-w τ) =
            (3 - τ ^ 2 - (w τ) ^ 2) + 4 * τ * w τ + 3 * τ ^ 2 * (w τ) ^ 2 := by
          rw [laiDenom_apply]; ring
        rw [show V τ = -w τ by simp [w], hid]; nlinarith [hτ.1, sq_nonneg τ]
      have h3 : (τ + w τ) * (1 - (w τ) ^ 2) ≤ 2 := by nlinarith [hw0, hτ.1, sq_nonneg (w τ)]
      have h4 : w τ * (τ + w τ) * (1 - (w τ) ^ 2) ≤ 2 * w τ := by nlinarith
      have h4_nn : 0 ≤ w τ * (τ + w τ) * (1 - w τ ^ 2) :=
        mul_nonneg (mul_nonneg hw0.le (by linarith [hτ.1])) (by nlinarith)
      have hnum_le : ((d : ℝ) - 1) * (V τ * (V τ - τ) * (1 - (V τ) ^ 2)) ≤ 4 * w τ := by
        rw [show V τ * (V τ - τ) * (1 - (V τ) ^ 2) =
          w τ * (τ + w τ) * (1 - (w τ) ^ 2) by simp [w]; ring]
        exact (mul_le_mul hd_le h4 h4_nn zero_le_two).trans_eq (by ring)
      have hdiv_le : laiVelRHS d τ (V τ) / w τ ≤ 4 := by
        rw [div_le_iff₀ hw0, laiVelRHS_apply, div_le_iff₀ (zero_lt_one.trans hden_gt1)]; nlinarith
      linarith
    have hw0_eq : w 0 = -v₀ := by simp [w, V]
    have hϑ1 : ϑ ≤ 1 := hϑ.2.le.trans hle1
    have h0' : 4 * 0 + Real.log (w 0) ≤ 4 * ϑ + Real.log (w ϑ) := h0_le
    rw [hw0_eq] at h0'
    have hlog_lb : Real.log (-v₀ * Real.exp (-4)) ≤ Real.log (w ϑ) := by
      rw [Real.log_mul (by linarith [hv₀.2]) (Real.exp_pos _).ne', Real.log_exp]; linarith
    have hw_lb := (Real.log_le_log_iff (mul_pos (neg_pos.mpr hv₀.2) (Real.exp_pos _))
      (hw_pos ϑ hϑ)).mp hlog_lb
    dsimp [w] at hw_lb; linarith
  by_contra hle_s3; push Not at hle_s3
  let L : ℝ → ℝ := fun τ ↦ (Real.sqrt 3 - τ) / w τ - (1 / 3 : ℝ) * Real.log (w τ)
  have h1_mem : (1 : ℝ) ∈ Ico 0 ϑMax := ⟨zero_le_one, h_gt_one⟩
  let c : ℝ := max (V 1) (-Real.exp (-3 * L 1))
  have hc_neg : c < 0 :=
    max_lt (laiMaxVelSol_mem_Ioo hd hv₀ h1_mem).2 (neg_lt_zero.mpr (Real.exp_pos (-3 * L 1)))
  refine false_of_compact_box hd hv₀ hle_s3 hc_neg
    (fun τ hτ v hv ↦ laiDenom_pos_of_mem_Icc_sqrt_three hτ
      ⟨lt_of_lt_of_le hv₀.1 hv.1, lt_of_le_of_lt hv.2 hc_neg⟩) fun ϑ hϑ ↦ ?_
  rcases le_or_gt ϑ 1 with hϑ_le1 | hϑ_gt1
  · rcases hϑ_le1.eq_or_lt with rfl | hlt
    · exact le_max_left _ _
    · exact (strictMonoOn_laiMaxVelSol hd hv₀ hϑ h1_mem hlt).le.trans (le_max_left _ _)
  · have hwc := ((continuousOn_laiMaxVelSol hd hv₀).mono
      fun s (hs : s ∈ Icc 1 ϑ) ↦ ⟨zero_le_one.trans hs.1, hs.2.trans_lt hϑ.2⟩).neg
    have hL_cont : ContinuousOn L (Icc 1 ϑ) :=
      ((continuousOn_const.sub continuousOn_id).div hwc
        fun τ hτ ↦ (hw_pos τ ⟨zero_le_one.trans hτ.1, hτ.2.trans_lt hϑ.2⟩).ne').fun_sub
        (continuousOn_const.mul (Real.continuousOn_log.comp hwc
          fun τ hτ ↦ (hw_pos τ ⟨zero_le_one.trans hτ.1, hτ.2.trans_lt hϑ.2⟩).ne'))
    have hL_d : ∀ τ ∈ Ioo 1 ϑ, HasDerivAt L
        ((-w τ + ((Real.sqrt 3 - τ) + w τ / 3) * laiVelRHS d τ (V τ)) / (w τ) ^ 2) τ :=
      fun τ hτ ↦ by
        have hτ_oo : τ ∈ Ioo 0 ϑMax := ⟨zero_lt_one.trans hτ.1, hτ.2.trans hϑ.2⟩
        have hw0 := hw_pos τ ⟨hτ_oo.1.le, hτ_oo.2⟩
        have hwd : HasDerivAt w (-laiVelRHS d τ (V τ)) τ :=
          (hasDerivAt_laiMaxVelSol hd hv₀ hτ_oo).neg
        exact (((hasDerivAt_id' τ).const_sub (Real.sqrt 3)).fun_div hwd hw0.ne' |>.fun_sub
          ((hwd.log hw0.ne').const_mul (1 / 3 : ℝ))).congr_deriv (by field_simp [hw0.ne']; ring)
    have hL_le := ge_of_hasDerivAt_nonpos hϑ_gt1.le hL_cont hL_d fun τ hτ ↦ by
      have hτ_mem : τ ∈ Ico 0 ϑMax := ⟨(zero_lt_one.trans hτ.1).le, hτ.2.trans hϑ.2⟩
      have hw0 := hw_pos τ hτ_mem
      have hw_lt1 : w τ < 1 := by linarith [(laiMaxVelSol_mem_Ioo hd hv₀ hτ_mem).1]
      set s : ℝ := Real.sqrt 3 - τ with hs_def
      have hs_nn : 0 ≤ s := by rw [hs_def]; linarith [hτ.2, hϑ.2, hle_s3]
      have hsw_pos : 0 < s + w τ / 3 := by positivity
      have htw_pos : 0 < τ + w τ := by linarith [hτ.1]
      have hden_lb : 2 * (τ + w τ) * (s + w τ / 3) < laiDenom τ (V τ) := by
        have hid : laiDenom τ (-w τ) - 2 * (τ + w τ) * (s + w τ / 3) =
            s ^ 2 + (16 / 3 * τ - 2 * Real.sqrt 3) * w τ +
              (3 * τ ^ 2 - 5 / 3) * (w τ) ^ 2 := by
          rw [hs_def, laiDenom_apply]; linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        have hc1 : 0 < 16 / 3 * τ - 2 * Real.sqrt 3 := by linarith [hτ.1, sqrt_three_lt_two]
        have hc2 : 0 < 3 * τ ^ 2 - 5 / 3 := by nlinarith [hτ.1]
        have hdiff_pos : 0 < laiDenom τ (-w τ) - 2 * (τ + w τ) * (s + w τ / 3) := by
          rw [hid]; positivity
        rw [show V τ = -w τ by simp [w] ]; linarith
      have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ w τ * (τ + w τ))
        (by nlinarith [sq_nonneg (w τ)] : 1 - w τ ^ 2 ≤ 1)
      have h2_nn : 0 ≤ w τ * (τ + w τ) * (1 - w τ ^ 2) :=
        mul_nonneg (mul_nonneg hw0.le htw_pos.le) (by nlinarith)
      have hnum_le : ((d : ℝ) - 1) * (V τ * (V τ - τ) * (1 - (V τ) ^ 2)) ≤
          2 * w τ * (τ + w τ) := by
        rw [show V τ * (V τ - τ) * (1 - (V τ) ^ 2) =
          w τ * (τ + w τ) * (1 - (w τ) ^ 2) by simp [w]; ring]
        exact (mul_le_mul hd_le h2 h2_nn zero_le_two).trans_eq (by ring)
      have hrhs_le : laiVelRHS d τ (V τ) ≤ w τ / (s + w τ / 3) := by
        rw [laiVelRHS_apply]
        calc ((d : ℝ) - 1) * (V τ * (V τ - τ) * (1 - (V τ) ^ 2)) / laiDenom τ (V τ)
            ≤ (2 * w τ * (τ + w τ)) / laiDenom τ (V τ) :=
              div_le_div_of_nonneg_right hnum_le (laiDenom_laiMaxVelSol_pos hd hv₀ hτ_mem).le
          _ ≤ (2 * w τ * (τ + w τ)) / (2 * (τ + w τ) * (s + w τ / 3)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb.le
          _ = w τ / (s + w τ / 3) := by field_simp [htw_pos.ne', hsw_pos.ne']
      have htop_le := (le_div_iff₀' hsw_pos).mp hrhs_le
      exact div_nonpos_of_nonpos_of_nonneg (by rw [hs_def] at htop_le; linarith) (sq_nonneg (w τ))
    have h_s_nonneg : 0 ≤ (Real.sqrt 3 - ϑ) / w ϑ :=
      div_nonneg (by linarith [hϑ.2, hle_s3]) (hw_pos ϑ hϑ).le
    have hL_le' : (Real.sqrt 3 - ϑ) / w ϑ - (1 / 3 : ℝ) * Real.log (w ϑ) ≤ L 1 := hL_le
    have hw_ge : Real.exp (-3 * L 1) ≤ w ϑ := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (hw_pos ϑ hϑ), Real.log_exp]; linarith
    dsimp [w] at hw_ge
    exact (by linarith : V ϑ ≤ -Real.exp (-3 * L 1)).trans (le_max_right _ _)

private lemma laiMaxVelSol_tendsto_sSup {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : Tendsto (laiMaxVelSol d v₀) (𝓝[<] (laiThetaMax d v₀))
      (𝓝 (sSup (laiMaxVelSol d v₀ '' Ioo 0 (laiThetaMax d v₀)))) := by
  set ϑMax := laiThetaMax d v₀; set V := laiMaxVelSol d v₀; have hT_pos := laiThetaMax_pos hd hv₀
  let S : Set ℝ := V '' Ioo 0 ϑMax
  have hS_ne : S.Nonempty := ⟨V (ϑMax / 2), ϑMax / 2, ⟨half_pos hT_pos, half_lt_self hT_pos⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨0, by
    rintro _ ⟨ϑ, hϑ, rfl⟩; exact (laiMaxVelSol_mem_Ioo hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).2.le⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨_, ⟨ϑ₁, hϑ₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : sSup S - ε < sSup S)
  filter_upwards [Ioo_mem_nhdsLT hϑ₁.2] with ϑ hϑ
  have hϑ_oo : ϑ ∈ Ioo 0 ϑMax := ⟨hϑ₁.1.trans hϑ.1, hϑ.2⟩
  have h1 := strictMonoOn_laiMaxVelSol hd hv₀ ⟨hϑ₁.1.le, hϑ₁.2⟩ ⟨hϑ_oo.1.le, hϑ_oo.2⟩ hϑ.1
  have h2 : V ϑ ≤ sSup S := le_csSup hS_bdd ⟨ϑ, hϑ_oo, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Supremum identity**: `sup_{0 < ϑ < ϑ_max} V(ϑ) = V̄₂(ϑ_max)`. -/
theorem laiMaxVelSol_sSup_eq {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    sSup (laiMaxVelSol d v₀ '' Ioo 0 (laiThetaMax d v₀)) = denomRootNeg (laiThetaMax d v₀) := by
  set ϑMax := laiThetaMax d v₀; set V := laiMaxVelSol d v₀
  have hT_pos := laiThetaMax_pos hd hv₀; have hs3_lt := laiThetaMax_gt_sqrt_three hd hv₀
  let S : Set ℝ := V '' Ioo 0 ϑMax
  have hS_bdd : BddAbove S := ⟨0, by
    rintro _ ⟨ϑ, hϑ, rfl⟩; exact (laiMaxVelSol_mem_Ioo hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).2.le⟩
  set vStar := sSup S
  have htend_root : Tendsto denomRootNeg (𝓝[<] ϑMax) (𝓝 (denomRootNeg ϑMax)) :=
    (continuousOn_denomRootNeg.continuousAt (Ici_mem_nhds hs3_lt)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hvStar_le : vStar ≤ denomRootNeg ϑMax := by
    refine le_of_tendsto_of_tendsto (laiMaxVelSol_tendsto_sSup hd hv₀) htend_root ?_
    filter_upwards [Ioo_mem_nhdsLT hs3_lt] with ϑ hϑ
    exact (laiMaxVelSol_lt_denomRootNeg hd hv₀ hϑ).le
  refine le_antisymm hvStar_le ?_; by_contra hlt; push Not at hlt
  have hmid : ϑMax / 2 ∈ Ioo 0 ϑMax := ⟨half_pos hT_pos, half_lt_self hT_pos⟩
  have hv₀_lt_vStar : v₀ < vStar := ((laiMaxVelSol_zero d v₀).symm.trans_lt
    (strictMonoOn_laiMaxVelSol hd hv₀ ⟨le_rfl, hT_pos⟩ ⟨hmid.1.le, hmid.2⟩ hmid.1)).trans_le
    (le_csSup hS_bdd ⟨ϑMax / 2, hmid, rfl⟩)
  have hvStar_neg : vStar < 0 := hlt.trans (denomRootNeg_neg hs3_lt)
  refine false_of_compact_box hd hv₀ le_rfl hvStar_neg (fun τ hτ v hv ↦ ?_) (fun ϑ hϑ ↦ ?_)
  · have hv_ioo : v ∈ Ioo (-1 : ℝ) 0 := ⟨lt_of_lt_of_le hv₀.1 hv.1, lt_of_le_of_lt hv.2 hvStar_neg⟩
    rcases le_or_gt τ (Real.sqrt 3) with hτ_le | hτ_gt
    · exact laiDenom_pos_of_mem_Icc_sqrt_three ⟨hτ.1, hτ_le⟩ hv_ioo
    · refine (laiDenom_pos_iff_lt_denomRootNeg hτ_gt hv_ioo).mpr ?_
      have hroot_ge : denomRootNeg ϑMax ≤ denomRootNeg τ := by
        rcases hτ.2.eq_or_lt with rfl | hτ_lt
        · exact le_rfl
        · exact (strictAntiOn_denomRootNeg (mem_Ici.mpr hτ_gt.le) (mem_Ici.mpr hs3_lt.le) hτ_lt).le
      linarith [hv.2]
  · rcases hϑ.1.eq_or_lt with rfl | hϑ_pos
    · simpa [V] using hv₀_lt_vStar.le
    · exact le_csSup hS_bdd ⟨ϑ, ⟨hϑ_pos, hϑ.2⟩, rfl⟩

/-- **Boundary value and derivative blowup limits** as `ϑ ↗ ϑ_max`. -/
theorem laiMaxVelSol_tendsto_thetaMax {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    Tendsto (laiMaxVelSol d v₀) (𝓝[<] (laiThetaMax d v₀)) (𝓝 (denomRootNeg (laiThetaMax d v₀))) :=
  laiMaxVelSol_sSup_eq hd hv₀ ▸ laiMaxVelSol_tendsto_sSup hd hv₀

theorem laiMaxVelSol_deriv_tendsto_atTop {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    Tendsto (deriv (laiMaxVelSol d v₀)) (𝓝[<] (laiThetaMax d v₀)) atTop := by
  set ϑMax := laiThetaMax d v₀; set V := laiMaxVelSol d v₀
  have hs3_lt := laiThetaMax_gt_sqrt_three hd hv₀; have hT_pos := laiThetaMax_pos hd hv₀
  set vStar := denomRootNeg ϑMax; have hvStar_ioo := denomRootNeg_mem_Ioo hs3_lt
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr (two_le_of_mem_pair hd)]
  let num : ℝ → ℝ := fun ϑ ↦ ((d : ℝ) - 1) * (V ϑ * (V ϑ - ϑ) * (1 - (V ϑ) ^ 2))
  let L_num : ℝ := ((d : ℝ) - 1) * (vStar * (vStar - ϑMax) * (1 - vStar ^ 2))
  have hL_pos : 0 < L_num := by
    have h1 := mul_pos_of_neg_of_neg hvStar_ioo.2 (by linarith [hvStar_ioo.2] : vStar - ϑMax < 0)
    have h2 : 0 < 1 - vStar ^ 2 := by nlinarith [hvStar_ioo.1, hvStar_ioo.2]
    dsimp [L_num]; positivity
  have hV_lim := laiMaxVelSol_tendsto_thetaMax hd hv₀
  have hid_lim := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] ϑMax ≤ 𝓝 ϑMax)
  have hnum_lim : Tendsto num (𝓝[<] ϑMax) (𝓝 L_num) := tendsto_const_nhds.mul
    ((hV_lim.mul (hV_lim.sub hid_lim)).mul (tendsto_const_nhds.sub (hV_lim.pow 2)))
  have hden_lim : Tendsto (fun ϑ ↦ laiDenom ϑ (V ϑ)) (𝓝[<] ϑMax) (𝓝 0) := by
    have hlim :=
      (continuous_laiDenom_uncurry.tendsto (ϑMax, vStar)).comp (hid_lim.prodMk_nhds hV_lim)
    rwa [laiDenom_denomRootNeg hs3_lt] at hlim
  rw [Filter.tendsto_atTop]; intro M; let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsLT hT_pos, hnum_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)),
    hden_lim.eventually (Iio_mem_nhds (div_pos (half_pos hL_pos) hB_pos))] with ϑ hϑ hnum_gt hden_lt
  rw [deriv_laiMaxVelSol hd hv₀ hϑ, laiVelRHS_apply]
  have hden_pos := laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩
  have h1 := mul_lt_mul_of_pos_left hden_lt hB_pos; rw [mul_div_cancel₀ _ hB_pos.ne'] at h1
  exact (le_max_left M 1).trans ((le_div_iff₀ hden_pos).mpr (by linarith))

/-- Pressure ODE and strict monotonicity on `[0, ϑ_max)` for `laiMaxPresSol d v₀`. -/
theorem hasDerivWithinAt_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ico 0 (laiThetaMax d v₀)) :
    HasDerivWithinAt (laiMaxPresSol d v₀)
      (laiPresRHS d ϑ (laiMaxPresSol d v₀ ϑ) (laiMaxVelSol d v₀ ϑ))
      (Ico 0 (laiThetaMax d v₀)) ϑ := by
  let V := laiMaxVelSol d v₀
  let g : ℝ → ℝ := fun τ ↦ ((d : ℝ) - 1) * (4 * V τ * (τ * V τ - 1)) / laiDenom τ (V τ)
  let T : ℝ := (ϑ + laiThetaMax d v₀) / 2
  have hϑT : ϑ < T := by dsimp [T]; linarith [hϑ.2]
  have hT_lt : T < laiThetaMax d v₀ := by dsimp [T]; linarith [hϑ.2]
  have hVc := (continuousOn_laiMaxVelSol hd hv₀).mono
    fun s (hs : s ∈ Icc 0 T) ↦ ⟨hs.1, hs.2.trans_lt hT_lt⟩
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul ((continuousOn_const.mul hVc).mul
      ((continuousOn_id.mul hVc).sub continuousOn_const))).div
      (continuous_laiDenom_uncurry.comp_continuousOn (continuousOn_id.prodMk hVc))
      fun τ hτ ↦ (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hτ.1, hτ.2.trans_lt hT_lt⟩).ne'
  have hϑ_mem : ϑ ∈ Icc 0 T := ⟨hϑ.1, hϑT.le⟩
  have : Fact (ϑ ∈ Icc 0 T) := ⟨hϑ_mem⟩
  have hg_int : IntervalIntegrable g volume 0 ϑ :=
    (hg_cont.mono (by rw [uIcc_of_le hϑ.1]; exact Icc_subset_Icc_right hϑT.le)).intervalIntegrable
  have hint_d : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g ϑ) (Icc 0 T) ϑ :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ϑ) (hg_cont ϑ hϑ_mem)
  have hexp_d : HasDerivWithinAt (laiMaxPresSol d v₀)
      (laiPresRHS d ϑ (laiMaxPresSol d v₀ ϑ) (laiMaxVelSol d v₀ ϑ)) (Icc 0 T) ϑ :=
    (show HasDerivWithinAt (laiMaxPresSol d v₀) (laiMaxPresSol d v₀ ϑ * g ϑ) (Icc 0 T) ϑ by
      simpa [laiMaxPresSol_def, g] using hint_d.exp).congr_deriv
      (by dsimp [g, V]; rw [laiPresRHS_apply]; ring)
  exact hexp_d.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hϑT)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩)

theorem hasDerivAt_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀)) :
    HasDerivAt (laiMaxPresSol d v₀)
      (laiPresRHS d ϑ (laiMaxPresSol d v₀ ϑ) (laiMaxVelSol d v₀ ϑ)) ϑ :=
  (hasDerivWithinAt_laiMaxPresSol hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).hasDerivAt (Ico_mem_nhds hϑ.1 hϑ.2)
theorem deriv_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀)) :
    deriv (laiMaxPresSol d v₀) ϑ =
      laiPresRHS d ϑ (laiMaxPresSol d v₀ ϑ) (laiMaxVelSol d v₀ ϑ) :=
  (hasDerivAt_laiMaxPresSol hd hv₀ hϑ).deriv
theorem continuousOn_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : ContinuousOn (laiMaxPresSol d v₀) (Ico 0 (laiThetaMax d v₀)) :=
  fun _ hϑ ↦ (hasDerivWithinAt_laiMaxPresSol hd hv₀ hϑ).continuousWithinAt
theorem strictMonoOn_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    StrictMonoOn (laiMaxPresSol d v₀) (Ico 0 (laiThetaMax d v₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 _) (continuousOn_laiMaxPresSol hd hv₀)
    fun ϑ hϑ ↦ ?_
  rw [interior_Ico] at hϑ; rw [deriv_laiMaxPresSol hd hv₀ hϑ]
  exact laiPresRHS_pos (two_le_of_mem_pair hd) hϑ.1.le (laiMaxPresSol_pos d v₀ ϑ)
    (laiMaxVelSol_mem_Ioo hd hv₀ ⟨hϑ.1.le, hϑ.2⟩) (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩)

/-- Uniqueness of `(laiMaxVelSol d v₀, laiMaxPresSol d v₀)` on `[0, T)` for any `T ≤ ϑ_max`. -/
theorem laiMaxVelSol_unique_Ico {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ T : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (hT_le : T ≤ laiThetaMax d v₀) {W : ℝ → ℝ}
    (hW0 : W 0 = v₀) (hW_mem : ∀ ϑ ∈ Ico 0 T, W ϑ ∈ Ioo (-1 : ℝ) 0 ∧ laiDenom ϑ (W ϑ) ≠ 0)
    (hWd : ∀ ϑ ∈ Ico 0 T, HasDerivWithinAt W (laiVelRHS d ϑ (W ϑ)) (Ico 0 T) ϑ) :
    EqOn W (laiMaxVelSol d v₀) (Ico 0 T) := by
  have hW_pos := laiDenom_pos_on_Ico_of_ne_zero (fun _ hϑ ↦ (hWd _ hϑ).continuousWithinAt)
    (by rw [hW0]; exact ⟨hv₀.1, hv₀.2.trans zero_lt_one⟩) (fun ϑ hϑ ↦ (hW_mem ϑ hϑ).2)
  obtain ⟨x, _, _, hx, hEq, _⟩ := exists_compact_exit_laiVecField hd hv₀
  intro ϑ hϑ
  have hy : ODE.IsLocalForwardODESol (laiVecField d) laiDomain (0, v₀) ϑ (fun t ↦ (t, W t)) :=
    ⟨hϑ.1, by simp [hW0],
      fun t ht ↦ ⟨by linarith [ht.1], (hW_mem t ⟨ht.1, ht.2.trans_lt hϑ.2⟩).1,
        hW_pos t ⟨ht.1, ht.2.trans_lt hϑ.2⟩⟩,
      fun t ht ↦ (hasDerivAt_id' t).hasDerivWithinAt.prodMk
        ((hWd t ⟨ht.1, ht.2.trans_lt hϑ.2⟩).mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hϑ.2⟩)⟩
  have hϑ_max : ϑ ∈ Ico 0 (laiThetaMax d v₀) := ⟨hϑ.1, hϑ.2.trans_le hT_le⟩
  rw [(hEq ϑ hϑ_max).2]
  exact congrArg Prod.snd (ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_laiVecField d)
    hy (hx.restrict_Icc hϑ.1 hϑ_max.2) ⟨hϑ.1, le_rfl⟩)

theorem laiMaxPresSol_unique_Ico {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ T : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (hT_le : T ≤ laiThetaMax d v₀) {Q : ℝ → ℝ} (hQ0 : Q 0 = 1)
    (hQd : ∀ ϑ ∈ Ico 0 T, HasDerivWithinAt Q (laiPresRHS d ϑ (Q ϑ) (laiMaxVelSol d v₀ ϑ))
      (Ico 0 T) ϑ) : EqOn Q (laiMaxPresSol d v₀) (Ico 0 T) := by
  intro ϑ hϑ; let P := laiMaxPresSol d v₀
  have hQc := ContinuousOn.mono (fun _ hs ↦ (hQd _ hs).continuousWithinAt)
    fun _ (hs : _ ∈ Icc 0 ϑ) ↦ ⟨hs.1, hs.2.trans_lt hϑ.2⟩
  have hPc := (continuousOn_laiMaxPresSol hd hv₀).mono
    fun s (hs : s ∈ Icc 0 ϑ) ↦ ⟨hs.1, (hs.2.trans_lt hϑ.2).trans_le hT_le⟩
  have hRd : ∀ τ ∈ Ioo 0 ϑ, HasDerivAt (fun s ↦ Q s / P s) 0 τ := fun τ hτ ↦ by
    have hτ_T : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans hϑ.2⟩
    have hdQ := (hQd τ ⟨hτ_T.1.le, hτ_T.2⟩).hasDerivAt (Ico_mem_nhds hτ_T.1 hτ_T.2)
    have hdP := hasDerivAt_laiMaxPresSol hd hv₀ ⟨hτ.1, hτ_T.2.trans_le hT_le⟩
    exact (hdQ.fun_div hdP (laiMaxPresSol_pos d v₀ τ).ne').congr_deriv
      (by rw [laiPresRHS_apply, laiPresRHS_apply]; ring)
  have hR_eq := eq_const_of_hasDerivAt_zero (g := fun s ↦ Q s / P s)
    (hQc.div hPc fun τ _ ↦ (laiMaxPresSol_pos d v₀ τ).ne') hRd ⟨hϑ.1, le_rfl⟩
  rw [show Q 0 / P 0 = 1 by simp [P, hQ0] ] at hR_eq
  exact (div_eq_one_iff_eq (laiMaxPresSol_pos d v₀ ϑ).ne').mp hR_eq

/-- `C¹` regularity and PDE solutions induced by `(laiMaxPresSol d v₀, laiMaxVelSol d v₀)` on
`(0, ϑ_max)`. -/
theorem contDiffOn_laiMaxVelSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ContDiffOn ℝ 1 (laiMaxVelSol d v₀) (Ioo 0 (laiThetaMax d v₀)) := by
  have hVc := (continuousOn_laiMaxVelSol hd hv₀).mono Ioo_subset_Ico_self
  have hd_cont : ContinuousOn (deriv (laiMaxVelSol d v₀)) (Ioo 0 (laiThetaMax d v₀)) :=
    ((continuousOn_const.mul ((hVc.mul (hVc.sub continuousOn_id)).mul
      (continuousOn_const.sub (hVc.pow 2)))).div
      (continuous_laiDenom_uncurry.comp_continuousOn (continuousOn_id.prodMk hVc))
      fun ϑ hϑ ↦ (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).ne').congr
      fun ϑ hϑ ↦ deriv_laiMaxVelSol hd hv₀ hϑ
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    ⟨fun ϑ hϑ ↦ (hasDerivAt_laiMaxVelSol hd hv₀ hϑ).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hd_cont⟩

theorem contDiffOn_laiMaxPresSol {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ContDiffOn ℝ 1 (laiMaxPresSol d v₀) (Ioo 0 (laiThetaMax d v₀)) := by
  have hVc := (continuousOn_laiMaxVelSol hd hv₀).mono Ioo_subset_Ico_self
  have hPc := (continuousOn_laiMaxPresSol hd hv₀).mono Ioo_subset_Ico_self
  have hd_cont : ContinuousOn (deriv (laiMaxPresSol d v₀)) (Ioo 0 (laiThetaMax d v₀)) :=
    ((continuousOn_const.mul (((continuousOn_const.mul hPc).mul hVc).mul
      ((continuousOn_id.mul hVc).sub continuousOn_const))).div
      (continuous_laiDenom_uncurry.comp_continuousOn (continuousOn_id.prodMk hVc))
      fun ϑ hϑ ↦ (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).ne').congr
      fun ϑ hϑ ↦ deriv_laiMaxPresSol hd hv₀ hϑ
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    ⟨fun ϑ hϑ ↦ (hasDerivAt_laiMaxPresSol hd hv₀ hϑ).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hd_cont⟩

private lemma laiMaxSol_hPV {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : ∀ ϑ ∈ Ioo 0 (laiThetaMax d v₀),
    0 < laiMaxPresSol d v₀ ϑ ∧ laiMaxVelSol d v₀ ϑ ∈ Ioo (-1 : ℝ) 1 ∧
      laiDenom ϑ (laiMaxVelSol d v₀ ϑ) ≠ 0 := fun ϑ hϑ ↦
  let hm := laiMaxVelSol_mem_Ioo hd hv₀ ⟨hϑ.1.le, hϑ.2⟩
  ⟨laiMaxPresSol_pos d v₀ ϑ, ⟨hm.1, hm.2.trans zero_lt_one⟩,
    (laiDenom_laiMaxVelSol_pos hd hv₀ ⟨hϑ.1.le, hϑ.2⟩).ne'⟩

theorem laiMaxSol_isClassicalRadialEulerOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalRadialEulerOn d
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 / q.2 ∈ Ioo 0 (laiThetaMax d v₀)}
      (fun t x ↦ laiMaxPresSol d v₀ (t / x))
      (fun t x ↦ unboundedVelocity (laiMaxVelSol d v₀ (t / x))) :=
  (isClassicalRadialEulerOn_selfSimilar_iff d isOpen_Ioo (fun _ h ↦ h.1)
    ((contDiffOn_laiMaxPresSol hd hv₀).differentiableOn one_ne_zero)
    ((contDiffOn_laiMaxVelSol hd hv₀).differentiableOn one_ne_zero) (laiMaxSol_hPV hd hv₀)).mpr
    fun _ hϑ ↦ ⟨deriv_laiMaxVelSol hd hv₀ hϑ, deriv_laiMaxPresSol hd hv₀ hϑ⟩

theorem laiMaxSol_isClassicalEulerSolutionOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin d) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ q.1 / ‖q.2‖ ∈ Ioo 0 (laiThetaMax d v₀)}
      (radialPressure (fun t r ↦ laiMaxPresSol d v₀ (t / r)))
      (radialVelocityField (fun t r ↦ unboundedVelocity (laiMaxVelSol d v₀ (t / r)))) :=
  (isClassicalEulerSolutionOn_selfSimilar_iff
    (le_trans (by norm_num) (two_le_of_mem_pair hd)) isOpen_Ioo (fun _ h ↦ h.1)
    (contDiffOn_laiMaxPresSol hd hv₀) (contDiffOn_laiMaxVelSol hd hv₀) (laiMaxSol_hPV hd hv₀)).mpr
    fun _ hϑ ↦ ⟨deriv_laiMaxVelSol hd hv₀ hϑ, deriv_laiMaxPresSol hd hv₀ hϑ⟩

end Papers.arxiv_2402_12857
