module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, Denis Efimov,
   "Non-overshooting continuous in convergence sliding mode control of second-order systems",
   arXiv:2406.14000 (v1), https://arxiv.org/abs/2406.14000. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14000.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strict Lyapunov Function \eqref{eq:lyapunov} and Algebraic Dissipation Bounds

Strict Lyapunov function \eqref{eq:lyapunov}, positive definiteness, radial unboundedness,
explicit class-$\mathcal{K}_\infty$ norm bounds, differentiability off $\mathcal{X}$, Young's
inequalities, and exact Lyapunov derivative bounds along \eqref{eq:aux} and \eqref{eq:CL_syst}
for `arXiv:2406.14000v1`.

## Main declarations

- `lyapZ1`, `lyapV`, `lyapV_eq_quadForm`, `continuous_lyapV`, `lyapV_sandwich`: strict Lyapunov
  function \eqref{eq:lyapunov} and diagonal sandwich bounds.
- `isLyapunovPosDef_lyapV`, `isRadiallyUnbounded_lyapV`, `lyapLowerKInf`, `lyapUpperKInf`,
  `lyapNormOfVal`: positive definiteness, radial unboundedness, and explicit
  class-$\mathcal{K}_\infty$ comparison functions.
- `hasDerivAt_lyapZ1`, `hasDerivAt_abs_of_ne_zero`, `hasDerivAt_lyapV_of_coord0_ne_zero`:
  differentiability of `lyapV` on $\mathbb{R}^2 \setminus \mathcal{X}$.
- `young_sqrt_sq`, `young_dist_mul`, `lyapV_aux_deriv_eq`, `lyapV_aux_deriv_le`,
  `lyapV_cl_deriv_le`: Young's inequalities (Appendix L895–896) and exact dissipation bounds for
  \eqref{eq:aux} (Appendix L882–889) and \eqref{eq:CL_syst} (\eqref{eq:dV}, Section 3.2 L466–478).

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v1`):
  Section 3.2 (`eq:lyapunov`, `eq:dV`), Appendix (proof of `lem:aux`, L855–905).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2406_14000

/-! ## 1. Strict Lyapunov Function \eqref{eq:lyapunov} and Comparison Bounds -/

section LyapunovBasic

/-- Signed square-root coordinate $z_1(r) = \sqrt{|r|}\,\mathrm{sign}(r)$ from \eqref{eq:lyapunov}.
-/
noncomputable def lyapZ1 (r : ℝ) : ℝ :=
  Real.sqrt |r| * ODE.scalarSgn r

/-- Definitional unfolding of `lyapZ1`. -/
theorem lyapZ1_def (r : ℝ) : lyapZ1 r = Real.sqrt |r| * ODE.scalarSgn r := rfl

/-- Signed power $|r|^p\,\mathrm{sign}(r)$. -/
noncomputable def signedRpow (p r : ℝ) : ℝ :=
  |r| ^ p * ODE.scalarSgn r

/-- Agreement of `lyapZ1` with `signedRpow (1 / 2)`. -/
theorem lyapZ1_eq_signedRpow (r : ℝ) : lyapZ1 r = signedRpow (1 / 2) r := by
  rw [lyapZ1_def, signedRpow, Real.sqrt_eq_rpow]

/-- `lyapZ1` vanishes at `0`. -/
@[simp, grind =]
theorem lyapZ1_zero : lyapZ1 0 = 0 := by simp [lyapZ1_def]

/-- `lyapZ1` is odd. -/
@[simp, grind =]
theorem lyapZ1_neg (r : ℝ) : lyapZ1 (-r) = -lyapZ1 r := by
  simp [lyapZ1_def]

/-- `(lyapZ1 r) ^ 2 = |r|` for every `r : ℝ`. -/
@[simp]
theorem lyapZ1_sq (r : ℝ) : (lyapZ1 r) ^ 2 = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [lyapZ1_def, ODE.scalarSgn_of_neg hr, mul_neg_one, neg_sq, Real.sq_sqrt (abs_nonneg r)]
  · simp
  · rw [lyapZ1_def, ODE.scalarSgn_of_pos hr, mul_one, Real.sq_sqrt (abs_nonneg r)]

/-- `|lyapZ1 r| = Real.sqrt |r|` for every `r : ℝ`. -/
@[simp]
theorem abs_lyapZ1 (r : ℝ) : |lyapZ1 r| = Real.sqrt |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [lyapZ1_def, ODE.scalarSgn_of_neg hr, mul_neg_one, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp
  · rw [lyapZ1_def, ODE.scalarSgn_of_pos hr, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Continuity of `lyapZ1` on `ℝ`. -/
theorem continuous_lyapZ1 : Continuous lyapZ1 := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hcont : ContinuousAt (fun u ↦ -Real.sqrt (-u)) r :=
      (Real.continuous_sqrt.continuousAt.comp continuous_neg.continuousAt).neg
    have hval : lyapZ1 r = -Real.sqrt (-r) := by
      rw [lyapZ1_def, ODE.scalarSgn_of_neg hlt, abs_of_neg hlt, mul_neg_one]
    rw [ContinuousAt, hval]
    refine hcont.tendsto.congr' ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    rw [lyapZ1_def, ODE.scalarSgn_of_neg hu, abs_of_neg hu, mul_neg_one]
  · rw [ContinuousAt, lyapZ1_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs, abs_lyapZ1]
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.sqrt |u|) 0 :=
      Real.continuous_sqrt.continuousAt.comp continuous_abs.continuousAt
    simpa [abs_zero, Real.sqrt_zero] using hcont.tendsto
  · have hval : lyapZ1 r = Real.sqrt r := by
      rw [lyapZ1_def, ODE.scalarSgn_of_pos hgt, abs_of_pos hgt, mul_one]
    rw [ContinuousAt, hval]
    refine Real.continuous_sqrt.continuousAt.tendsto.congr' ?_
    filter_upwards [lt_mem_nhds hgt] with u hu
    rw [lyapZ1_def, ODE.scalarSgn_of_pos hu, abs_of_pos hu, mul_one]

/-- Strict Lyapunov function candidate \eqref{eq:lyapunov}:
$V(x) = \gamma |x_1| + \varepsilon z_1(x_1) x_2 + \frac{1}{2} x_2^2$. -/
noncomputable def lyapV (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  γ * |x 0| + ε * lyapZ1 (x 0) * x 1 + (1 / 2) * (x 1) ^ 2

/-- Definitional unfolding of `lyapV`. -/
theorem lyapV_def (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lyapV γ ε x = γ * |x 0| + ε * lyapZ1 (x 0) * x 1 + (1 / 2) * (x 1) ^ 2 := rfl

/-- Exact quadratic-form representation of \eqref{eq:lyapunov} in `(z₁, x₂)`. -/
theorem lyapV_eq_quadForm (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lyapV γ ε x =
      (1 / 2) * (2 * γ * (lyapZ1 (x 0)) ^ 2 + 2 * ε * lyapZ1 (x 0) * x 1 + (x 1) ^ 2) := by
  rw [lyapV_def, lyapZ1_sq]; ring

/-- `lyapV` vanishes at `0`. -/
@[simp]
theorem lyapV_zero (γ ε : ℝ) : lyapV γ ε 0 = 0 := by simp [lyapV_def]

/-- On $\mathcal{X}$, `lyapV γ ε x = (1 / 2) * (x 1) ^ 2`. -/
theorem lyapV_of_axisZero {γ ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ axisZeroSet) :
    lyapV γ ε x = (1 / 2) * (x 1) ^ 2 := by
  rw [mem_axisZeroSet_iff] at hx
  simp [lyapV_def, hx]

/-- `lyapV` is even under state negation. -/
@[simp, grind =]
theorem lyapV_neg (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : lyapV γ ε (-x) = lyapV γ ε x := by
  simp [lyapV_def]

/-- `lyapV γ ε` is continuous on $\mathbb{R}^2$. -/
theorem continuous_lyapV (γ ε : ℝ) : Continuous (lyapV γ ε) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold lyapV
  exact ((continuous_const.mul hc0.abs).add
    ((continuous_const.mul (continuous_lyapZ1.comp hc0)).mul hc1)).add
    (continuous_const.mul (hc1.pow 2))

/-- Two-sided diagonal sandwich for `lyapV` when `0 < γ` and `0 ≤ ε`. -/
theorem lyapV_sandwich {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin 2)) :
    (1 - ε / Real.sqrt (2 * γ)) * (γ * |x 0| + (1 / 2) * (x 1) ^ 2) ≤ lyapV γ ε x ∧
      lyapV γ ε x ≤ (1 + ε / Real.sqrt (2 * γ)) * (γ * |x 0| + (1 / 2) * (x 1) ^ 2) := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : Real.sqrt (2 * γ) ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
  have hamgm : |lyapZ1 (x 0) * x 1| ≤
      (γ * |x 0| + (1 / 2) * (x 1) ^ 2) / Real.sqrt (2 * γ) := by
    rw [le_div_iff₀ hsq, abs_mul, abs_lyapZ1]
    have hnonneg : 0 ≤ (Real.sqrt (2 * γ) * Real.sqrt |x 0| - |x 1|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (2 * γ) * Real.sqrt |x 0|) ^ 2 = 2 * γ * |x 0| := by
      rw [mul_pow, hsq2, Real.sq_sqrt (abs_nonneg _)]
    have h2 : |x 1| ^ 2 = (x 1) ^ 2 := sq_abs _
    nlinarith
  have hcross : |ε * lyapZ1 (x 0) * x 1| ≤
      (ε / Real.sqrt (2 * γ)) * (γ * |x 0| + (1 / 2) * (x 1) ^ 2) := by
    calc |ε * lyapZ1 (x 0) * x 1| = ε * |lyapZ1 (x 0) * x 1| := by
          rw [mul_assoc, abs_mul, abs_of_nonneg hε0]
      _ ≤ ε * ((γ * |x 0| + (1 / 2) * (x 1) ^ 2) / Real.sqrt (2 * γ)) :=
          mul_le_mul_of_nonneg_left hamgm hε0
      _ = (ε / Real.sqrt (2 * γ)) * (γ * |x 0| + (1 / 2) * (x 1) ^ 2) := by ring
  rw [abs_le] at hcross
  rw [lyapV_def]
  constructor <;> linarith

/-- Positive definiteness of a Lyapunov candidate `V`. -/
def IsLyapunovPosDef {E : Type*} [Zero E] (V : E → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x ≠ 0, 0 < V x

/-- Nonnegativity of a positive-definite Lyapunov candidate. -/
theorem IsLyapunovPosDef.nonneg {E : Type*} [Zero E] {V : E → ℝ}
    (hV : IsLyapunovPosDef V) (x : E) : 0 ≤ V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hV.1.symm.le
  · exact (hV.2 x hx).le

/-- Zero-vanishing characterization of a positive-definite Lyapunov candidate. -/
theorem IsLyapunovPosDef.eq_zero_iff {E : Type*} [Zero E] {V : E → ℝ}
    (hV : IsLyapunovPosDef V) {x : E} : V x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    exact (hV.2 x hne).ne' hx
  · rintro rfl; exact hV.1

/-- Positive definiteness of `lyapV γ ε` for `0 < γ` and `0 ≤ ε < √(2γ)`. -/
theorem isLyapunovPosDef_lyapV {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * γ)) : IsLyapunovPosDef (lyapV γ ε) := by
  refine ⟨lyapV_zero γ ε, fun x hx ↦ ?_⟩
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 - ε / Real.sqrt (2 * γ) := sub_pos.mpr ((div_lt_one hsq).mpr hε)
  have hdiag : 0 < γ * |x 0| + (1 / 2) * (x 1) ^ 2 := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (euclidean2_eq_zero_iff.mpr ⟨h0, h1⟩)
      have hsq1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      rw [h0, abs_zero, mul_zero, zero_add]; positivity
    · have habs : 0 < |x 0| := abs_pos.mpr h0
      have hsq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
      nlinarith
  exact lt_of_lt_of_le (mul_pos hc hdiag) (lyapV_sandwich hγ hε0 x).1

/-- Explicit class-$\mathcal{K}_\infty$ lower norm bound for `lyapV γ ε`. -/
noncomputable def lyapLowerKInf (γ ε r : ℝ) : ℝ :=
  (1 - ε / Real.sqrt (2 * γ)) * min ((γ / 2) * r) ((1 / 8) * r ^ 2)

/-- Definitional unfolding of `lyapLowerKInf`. -/
theorem lyapLowerKInf_def (γ ε r : ℝ) :
    lyapLowerKInf γ ε r = (1 - ε / Real.sqrt (2 * γ)) * min ((γ / 2) * r) ((1 / 8) * r ^ 2) := rfl

/-- `lyapLowerKInf γ ε` belongs to class $\mathcal{K}_\infty$ when `0 < γ` and `ε < √(2γ)`. -/
theorem isClassKInf_lyapLowerKInf {γ ε : ℝ} (hγ : 0 < γ) (hε : ε < Real.sqrt (2 * γ)) :
    ODE.IsClassKInf (lyapLowerKInf γ ε) := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 - ε / Real.sqrt (2 * γ) := sub_pos.mpr ((div_lt_one hsq).mpr hε)
  have h1 : ODE.IsClassKInf (fun r ↦ (γ / 2) * r) := ODE.isClassKInf_mul_left (by positivity)
  have h2 : ODE.IsClassKInf (fun r ↦ (1 / 8) * r ^ 2) :=
    (ODE.isClassKInf_pow (n := 2) (by norm_num)).const_mul (by norm_num)
  have hmin : ODE.IsClassKInf (fun r ↦ min ((γ / 2) * r) ((1 / 8) * r ^ 2)) := by
    refine ⟨⟨h1.isClassK.continuousOn.inf h2.isClassK.continuousOn,
      by simp, fun a ha b hb hab ↦ ?_⟩, ?_⟩
    · exact lt_min ((min_le_left _ _).trans_lt (h1.isClassK.strictMonoOn ha hb hab))
        ((min_le_right _ _).trans_lt (h2.isClassK.strictMonoOn ha hb hab))
    · refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [h1.tendsto_atTop.eventually_ge_atTop B,
        h2.tendsto_atTop.eventually_ge_atTop B] with r hr1 hr2
      exact le_min hr1 hr2
  exact hmin.const_mul hc

/-- Lower bound `lyapLowerKInf γ ε ‖x‖ ≤ lyapV γ ε x`. -/
theorem lyapLowerKInf_le_lyapV {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * γ)) (x : EuclideanSpace ℝ (Fin 2)) :
    lyapLowerKInf γ ε ‖x‖ ≤ lyapV γ ε x := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 ≤ 1 - ε / Real.sqrt (2 * γ) := (sub_pos.mpr ((div_lt_one hsq).mpr hε)).le
  have hdiag : min ((γ / 2) * ‖x‖) ((1 / 8) * ‖x‖ ^ 2) ≤ γ * |x 0| + (1 / 2) * (x 1) ^ 2 := by
    have hnorm := norm_le_abs_add_abs x
    rcases le_or_gt (‖x‖ / 2) |x 0| with h0 | h0
    · refine (min_le_left _ _).trans ?_
      have hsq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
      nlinarith
    · have h1 : ‖x‖ / 2 ≤ |x 1| := by linarith
      refine (min_le_right _ _).trans ?_
      have hsq1 : (‖x‖ / 2) ^ 2 ≤ (x 1) ^ 2 := by
        rw [← sq_abs (x 1)]
        exact pow_le_pow_left₀ (by positivity) h1 2
      have h0nonneg : 0 ≤ γ * |x 0| := mul_nonneg hγ.le (abs_nonneg _)
      nlinarith
  exact (mul_le_mul_of_nonneg_left hdiag hc).trans (lyapV_sandwich hγ hε0 x).1

/-- Explicit class-$\mathcal{K}_\infty$ upper norm bound for `lyapV γ ε`. -/
noncomputable def lyapUpperKInf (γ ε r : ℝ) : ℝ :=
  (1 + ε / Real.sqrt (2 * γ)) * (γ * r + (1 / 2) * r ^ 2)

/-- Definitional unfolding of `lyapUpperKInf`. -/
theorem lyapUpperKInf_def (γ ε r : ℝ) :
    lyapUpperKInf γ ε r = (1 + ε / Real.sqrt (2 * γ)) * (γ * r + (1 / 2) * r ^ 2) := rfl

/-- `lyapUpperKInf γ ε` belongs to class $\mathcal{K}_\infty$ when `0 < γ` and `0 ≤ ε`. -/
theorem isClassKInf_lyapUpperKInf {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε) :
    ODE.IsClassKInf (lyapUpperKInf γ ε) := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 + ε / Real.sqrt (2 * γ) := by positivity
  have h1 : ODE.IsClassKInf (fun r ↦ γ * r) := ODE.isClassKInf_mul_left hγ
  have h2 : ODE.IsClassKInf (fun r ↦ (1 / 2) * r ^ 2) :=
    (ODE.isClassKInf_pow (n := 2) (by norm_num)).const_mul (by norm_num)
  exact (h1.add h2).const_mul hc

/-- Upper bound `lyapV γ ε x ≤ lyapUpperKInf γ ε ‖x‖`. -/
theorem lyapV_le_lyapUpperKInf {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lyapV γ ε x ≤ lyapUpperKInf γ ε ‖x‖ := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 ≤ 1 + ε / Real.sqrt (2 * γ) := by positivity
  have h0 : |x 0| ≤ ‖x‖ := abs_coord0_le_norm x
  have h1 : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord1_le_norm x) 2
  have hdiag : γ * |x 0| + (1 / 2) * (x 1) ^ 2 ≤ γ * ‖x‖ + (1 / 2) * ‖x‖ ^ 2 := by nlinarith
  exact (lyapV_sandwich hγ hε0 x).2.trans (mul_le_mul_of_nonneg_left hdiag hc)

/-- Explicit class-$\mathcal{K}_\infty$ state-norm bound in terms of the Lyapunov value `v`. -/
noncomputable def lyapNormOfVal (γ ε v : ℝ) : ℝ :=
  v / ((1 - ε / Real.sqrt (2 * γ)) * γ) + Real.sqrt (2 * v / (1 - ε / Real.sqrt (2 * γ)))

/-- Definitional unfolding of `lyapNormOfVal`. -/
theorem lyapNormOfVal_def (γ ε v : ℝ) :
    lyapNormOfVal γ ε v =
      v / ((1 - ε / Real.sqrt (2 * γ)) * γ) + Real.sqrt (2 * v / (1 - ε / Real.sqrt (2 * γ))) :=
  rfl

/-- `lyapNormOfVal γ ε` belongs to class $\mathcal{K}_\infty$ when `0 < γ` and `ε < √(2γ)`. -/
theorem isClassKInf_lyapNormOfVal {γ ε : ℝ} (hγ : 0 < γ) (hε : ε < Real.sqrt (2 * γ)) :
    ODE.IsClassKInf (lyapNormOfVal γ ε) := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 - ε / Real.sqrt (2 * γ) := sub_pos.mpr ((div_lt_one hsq).mpr hε)
  have h1 : ODE.IsClassKInf (fun v ↦ (1 / ((1 - ε / Real.sqrt (2 * γ)) * γ)) * v) :=
    ODE.isClassKInf_mul_left (by positivity)
  have h2 : ODE.IsClassK (fun v ↦ Real.sqrt (2 * v / (1 - ε / Real.sqrt (2 * γ)))) := by
    refine ⟨?_, by simp, fun a ha b _ hab ↦ ?_⟩
    · exact Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).div_const _)
    · have ha' : 0 ≤ a := mem_Ici.mp ha
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) hc.le) (by gcongr)
  have h2inf : ODE.IsClassKInf (fun v ↦ Real.sqrt (2 * v / (1 - ε / Real.sqrt (2 * γ)))) := by
    refine ⟨h2, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
    filter_upwards [eventually_ge_atTop ((max B 0) ^ 2 * (1 - ε / Real.sqrt (2 * γ)) / 2)]
      with v hv
    have hle : (max B 0) ^ 2 ≤ 2 * v / (1 - ε / Real.sqrt (2 * γ)) := by
      rw [le_div_iff₀ hc]; linarith
    have hnonneg : 0 ≤ 2 * v / (1 - ε / Real.sqrt (2 * γ)) := (sq_nonneg _).trans hle
    exact (le_max_left B 0).trans ((Real.le_sqrt (le_max_right B 0) hnonneg).mpr hle)
  have hsum := h1.add h2inf
  have heq : lyapNormOfVal γ ε =
      fun v ↦ (1 / ((1 - ε / Real.sqrt (2 * γ)) * γ)) * v +
        Real.sqrt (2 * v / (1 - ε / Real.sqrt (2 * γ))) := by
    ext v; rw [lyapNormOfVal_def]; ring
  rwa [heq]

/-- State norm upper bound `‖x‖ ≤ lyapNormOfVal γ ε (lyapV γ ε x)`. -/
theorem norm_le_lyapNormOfVal {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * γ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ lyapNormOfVal γ ε (lyapV γ ε x) := by
  have hsq : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 - ε / Real.sqrt (2 * γ) := sub_pos.mpr ((div_lt_one hsq).mpr hε)
  have hsand := (lyapV_sandwich hγ hε0 x).1
  have h0 : |x 0| ≤ lyapV γ ε x / ((1 - ε / Real.sqrt (2 * γ)) * γ) := by
    rw [le_div_iff₀ (mul_pos hc hγ)]
    have hsq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    nlinarith
  have h1 : |x 1| ≤ Real.sqrt (2 * lyapV γ ε x / (1 - ε / Real.sqrt (2 * γ))) := by
    refine (Real.le_sqrt (abs_nonneg _) ?_).mpr ?_
    · have hV : 0 ≤ lyapV γ ε x := (isLyapunovPosDef_lyapV hγ hε0 hε).nonneg x
      positivity
    · rw [sq_abs, le_div_iff₀ hc]
      have h0nonneg : 0 ≤ γ * |x 0| := mul_nonneg hγ.le (abs_nonneg _)
      nlinarith
  rw [lyapNormOfVal_def]
  exact (norm_le_abs_add_abs x).trans (add_le_add h0 h1)

/-- Radial unboundedness of a Lyapunov candidate `V`. -/
def IsRadiallyUnbounded {E : Type*} [Norm E] (V : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x

/-- Radial unboundedness from a class-$\mathcal{K}_\infty$ lower bound. -/
theorem IsRadiallyUnbounded.of_isClassKInf_le {E : Type*} [Norm E] {V : E → ℝ} {α : ℝ → ℝ}
    (hα : ODE.IsClassKInf α) (hV : ∀ x : E, α ‖x‖ ≤ V x) : IsRadiallyUnbounded V := by
  intro M
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hα.tendsto_atTop M)
  exact ⟨R, fun x hx ↦ (hR ‖x‖ hx).trans (hV x)⟩

/-- Radial unboundedness of `lyapV γ ε` for `0 < γ` and `0 ≤ ε < √(2γ)`. -/
theorem isRadiallyUnbounded_lyapV {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * γ)) : IsRadiallyUnbounded (lyapV γ ε) :=
  IsRadiallyUnbounded.of_isClassKInf_le (isClassKInf_lyapLowerKInf hγ hε)
    (lyapLowerKInf_le_lyapV hγ hε0 hε)

end LyapunovBasic

/-! ## 2. Differentiability of `lyapV` off $\mathcal{X}$ -/

section LyapunovDeriv

/-- Derivative of `lyapZ1` away from `0`: `HasDerivAt lyapZ1 (1 / (2 * √|r|)) r`. -/
theorem hasDerivAt_lyapZ1 {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt lyapZ1 (1 / (2 * Real.sqrt |r|)) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hev : lyapZ1 =ᶠ[𝓝 r] fun u ↦ -Real.sqrt (-u) := by
      filter_upwards [gt_mem_nhds hlt] with u hu
      rw [lyapZ1_def, ODE.scalarSgn_of_neg hu, abs_of_neg hu, mul_neg_one]
    have hd : HasDerivAt (fun u ↦ -Real.sqrt (-u)) (1 / (2 * Real.sqrt (-r))) r := by
      have h1 := ((Real.hasDerivAt_sqrt (neg_pos.mpr hlt).ne').comp r (hasDerivAt_id r).neg).neg
      exact h1.congr_deriv (by ring)
    rw [abs_of_neg hlt]
    exact hd.congr_of_eventuallyEq hev
  · have hev : lyapZ1 =ᶠ[𝓝 r] Real.sqrt := by
      filter_upwards [lt_mem_nhds hgt] with u hu
      rw [lyapZ1_def, ODE.scalarSgn_of_pos hu, abs_of_pos hu, mul_one]
    rw [abs_of_pos hgt]
    exact (Real.hasDerivAt_sqrt hgt.ne').congr_of_eventuallyEq hev

/-- Derivative of `|·|` away from `0`: `HasDerivAt abs (ODE.scalarSgn r) r`. -/
theorem hasDerivAt_abs_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ |u|) (ODE.scalarSgn r) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [ODE.scalarSgn_of_neg hlt]
    refine (hasDerivAt_id r).neg.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    exact abs_of_neg hu
  · rw [ODE.scalarSgn_of_pos hgt]
    refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with u hu
    exact abs_of_pos hu

/-- Chain rule for `lyapV γ ε` along any curve differentiable at `t` with `x t 0 ≠ 0`. -/
theorem hasDerivAt_lyapV_of_coord0_ne_zero {γ ε t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hx : HasDerivAt x v t) (h0 : x t 0 ≠ 0) :
    HasDerivAt (fun s ↦ lyapV γ ε (x s))
      ((γ * ODE.scalarSgn (x t 0) + ε * x t 1 / (2 * Real.sqrt |x t 0|)) * v 0 +
        (ε * lyapZ1 (x t 0) + x t 1) * v 1) t := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_euclidean2_iff.mp hx
  have hterm1 : HasDerivAt (fun s ↦ γ * |x s 0|) (γ * (ODE.scalarSgn (x t 0) * v 0)) t := by
    simpa only [Function.comp_def] using ((hasDerivAt_abs_of_ne_zero h0).comp t hd0).const_mul γ
  have hterm2 : HasDerivAt (fun s ↦ ε * lyapZ1 (x s 0) * x s 1)
      (ε * (1 / (2 * Real.sqrt |x t 0|) * v 0) * x t 1 + ε * lyapZ1 (x t 0) * v 1) t := by
    have hz1 : HasDerivAt (fun s ↦ ε * lyapZ1 (x s 0))
        (ε * (1 / (2 * Real.sqrt |x t 0|) * v 0)) t := by
      simpa only [Function.comp_def] using ((hasDerivAt_lyapZ1 h0).comp t hd0).const_mul ε
    exact hz1.fun_mul hd1
  have hterm3 : HasDerivAt (fun s ↦ (1 / 2) * (x s 1) ^ 2)
      ((1 / 2) * (2 * (x t 1) ^ (2 - 1) * v 1)) t :=
    (hd1.pow 2).const_mul (1 / 2)
  exact ((hterm1.add hterm2).add hterm3).congr_deriv (by ring)

end LyapunovDeriv

/-! ## 3. Young's Inequalities (Appendix L895–896) and Exact Dissipation Estimates -/

section DissipationAlgebra

/-- First Young's inequality (Appendix L895):
$\sqrt{a}\,b^2 \le \frac{1}{3} \sqrt{a}\,a + \frac{2}{3} |b|^3$ for $a \ge 0$. -/
theorem young_sqrt_sq {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Real.sqrt a * b ^ 2 ≤ (1 / 3) * (Real.sqrt a * a) + (2 / 3) * |b| ^ 3 := by
  set u := Real.sqrt a
  set w := |b|
  have hu : 0 ≤ u := Real.sqrt_nonneg a
  have hw : 0 ≤ w := abs_nonneg b
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha
  have hw2 : w ^ 2 = b ^ 2 := sq_abs b
  have hfac : 0 ≤ (u - w) ^ 2 * (u + 2 * w) := by positivity
  nlinarith [hu2, hw2]

/-- Second Young's inequality (Appendix L896):
$D a |b| \le \frac{2}{3} D^{3/2} \sqrt{a}\,a + \frac{1}{3} |b|^3$ for $D, a \ge 0$. -/
theorem young_dist_mul {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (b : ℝ) :
    D * a * |b| ≤ (2 / 3) * D ^ ((3 : ℝ) / 2) * (Real.sqrt a * a) + (1 / 3) * |b| ^ 3 := by
  set u := Real.sqrt (D * a)
  set w := |b|
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hw : 0 ≤ w := abs_nonneg b
  have hu2 : u ^ 2 = D * a := Real.sq_sqrt (mul_nonneg hD ha)
  have hu3 : u ^ 3 = D ^ ((3 : ℝ) / 2) * (Real.sqrt a * a) := by
    have hsqrt : u = Real.sqrt D * Real.sqrt a := Real.sqrt_mul hD a
    have hD32 : D ^ ((3 : ℝ) / 2) = Real.sqrt D * D := by
      have h1 : ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 := by norm_num
      rcases eq_or_lt_of_le hD with rfl | hDpos
      · simp
      · rw [h1, Real.rpow_add hDpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc u ^ 3 = (Real.sqrt D * Real.sqrt a) ^ 3 := by rw [hsqrt]
      _ = (Real.sqrt D * Real.sqrt D ^ 2) * (Real.sqrt a * Real.sqrt a ^ 2) := by ring
      _ = (Real.sqrt D * D) * (Real.sqrt a * a) := by rw [Real.sq_sqrt hD, Real.sq_sqrt ha]
      _ = D ^ ((3 : ℝ) / 2) * (Real.sqrt a * a) := by rw [hD32]
  have hfac : 0 ≤ (u - w) ^ 2 * (2 * u + w) := by positivity
  nlinarith [hu2, hu3]

/-- Exact algebraic expression for $\dot V$ along the auxiliary system \eqref{eq:aux} off
$\mathcal{X}$ (Appendix L882–884). -/
theorem lyapV_aux_deriv_eq {γ ε dVal : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    (γ * ODE.scalarSgn (x 0) + ε * x 1 / (2 * Real.sqrt |x 0|)) * (|x 0| * x 1) +
        (ε * lyapZ1 (x 0) + x 1) * (-γ * x 0 - |x 1| * x 1 + |x 0| * dVal) =
      -(γ - ODE.scalarSgn (x 0) * dVal) * ε * Real.sqrt |x 0| * |x 0| - |x 1| ^ 3 +
        ε * Real.sqrt |x 0| * (x 1) ^ 2 *
          ((1 / 2) - ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1)) +
        |x 0| * x 1 * dVal := by
  have hsqrt_pos : 0 < Real.sqrt |x 0| := Real.sqrt_pos.mpr (abs_pos.mpr hx)
  have hsgn0_mul : ODE.scalarSgn (x 0) * |x 0| = x 0 := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ODE.scalarSgn_of_neg hlt, abs_of_neg hlt]; ring
    · rw [ODE.scalarSgn_of_pos hgt, abs_of_pos hgt]; ring
  have hsgn0_x0 : ODE.scalarSgn (x 0) * x 0 = |x 0| := by
    rw [mul_comm, ODE.mul_scalarSgn_eq_abs]
  have hx1_cube : x 1 * (|x 1| * x 1) = |x 1| ^ 3 := by
    calc x 1 * (|x 1| * x 1) = |x 1| * (x 1) ^ 2 := by ring
      _ = |x 1| * |x 1| ^ 2 := by rw [sq_abs]
      _ = |x 1| ^ 3 := by ring
  have hsgn1_sq : |x 1| * x 1 = ODE.scalarSgn (x 1) * (x 1) ^ 2 := by
    rcases lt_trichotomy (x 1) 0 with h | h | h
    · rw [ODE.scalarSgn_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [ODE.scalarSgn_of_pos h, abs_of_pos h]; ring
  have hdiv : ε * x 1 / (2 * Real.sqrt |x 0|) * (|x 0| * x 1) =
      (1 / 2) * ε * Real.sqrt |x 0| * (x 1) ^ 2 := by
    have hmul : |x 0| = Real.sqrt |x 0| * Real.sqrt |x 0| :=
      (Real.mul_self_sqrt (abs_nonneg _)).symm
    calc ε * x 1 / (2 * Real.sqrt |x 0|) * (|x 0| * x 1)
        = ε * x 1 / (2 * Real.sqrt |x 0|) * (Real.sqrt |x 0| * Real.sqrt |x 0| * x 1) := by
          rw [← hmul]
      _ = (1 / 2) * ε * Real.sqrt |x 0| * (x 1) ^ 2 := by field_simp [hsqrt_pos.ne']
  rw [lyapZ1_def]
  linear_combination hdiv + (γ * x 1) * hsgn0_mul - (γ * ε * Real.sqrt |x 0|) * hsgn0_x0 -
    hx1_cube - (ε * Real.sqrt |x 0| * ODE.scalarSgn (x 0)) * hsgn1_sq

/-- Dissipation bound for $\dot V$ along the auxiliary system \eqref{eq:aux} off $\mathcal{X}$
(Appendix L888–889). -/
theorem lyapV_aux_deriv_le {γ ε D dVal : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hd : |dVal| ≤ D) (hx : x 0 ≠ 0) :
    (γ * ODE.scalarSgn (x 0) + ε * x 1 / (2 * Real.sqrt |x 0|)) * (|x 0| * x 1) +
        (ε * lyapZ1 (x 0) + x 1) * (-γ * x 0 - |x 1| * x 1 + |x 0| * dVal) ≤
      -(ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * (Real.sqrt |x 0| * |x 0|) -
        (2 / 3 - ε) * |x 1| ^ 3 := by
  rw [lyapV_aux_deriv_eq hx]
  have h1 : ODE.scalarSgn (x 0) * dVal ≤ D := by
    calc ODE.scalarSgn (x 0) * dVal ≤ |ODE.scalarSgn (x 0) * dVal| := le_abs_self _
      _ = |ODE.scalarSgn (x 0)| * |dVal| := abs_mul _ _
      _ ≤ 1 * D := mul_le_mul (ODE.abs_scalarSgn_le_one _) hd (abs_nonneg _) zero_le_one
      _ = D := one_mul D
  have h2 : (1 / 2 : ℝ) - ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1) ≤ 3 / 2 := by
    have h0 := ODE.abs_scalarSgn_le_one (x 0)
    have h1s := ODE.abs_scalarSgn_le_one (x 1)
    have habs : |ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (ODE.scalarSgn (x 0)), abs_nonneg (ODE.scalarSgn (x 1))]
    linarith [(abs_le.mp habs).1]
  have h3 : |x 0| * x 1 * dVal ≤ D * |x 0| * |x 1| := by
    calc |x 0| * x 1 * dVal ≤ |(|x 0|) * x 1 * dVal| := le_abs_self _
      _ = |x 0| * |x 1| * |dVal| := by rw [abs_mul, abs_mul, abs_abs]
      _ ≤ |x 0| * |x 1| * D := by gcongr
      _ = D * |x 0| * |x 1| := by ring
  have hy1 := young_sqrt_sq (abs_nonneg (x 0)) (x 1)
  have hy2 := young_dist_mul hD (abs_nonneg (x 0)) (x 1)
  have hprod1 : 0 ≤ ε * Real.sqrt |x 0| * |x 0| := by positivity
  have hprod2 : 0 ≤ ε * Real.sqrt |x 0| * (x 1) ^ 2 := by positivity
  have ht1 : -(γ - ODE.scalarSgn (x 0) * dVal) * ε * Real.sqrt |x 0| * |x 0| ≤
      -(γ - D) * (ε * Real.sqrt |x 0| * |x 0|) := by nlinarith
  have ht2 : ε * Real.sqrt |x 0| * (x 1) ^ 2 *
        ((1 / 2) - ODE.scalarSgn (x 0) * ODE.scalarSgn (x 1)) ≤
      (3 / 2) * ε * (Real.sqrt |x 0| * (x 1) ^ 2) := by nlinarith
  nlinarith

/-- Dissipation bound \eqref{eq:dV} for $\dot V$ along the closed-loop system \eqref{eq:CL_syst}
off $\mathcal{X}$ (Section 3.2 L477). -/
theorem lyapV_cl_deriv_le {γ ε D dVal : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hd : |dVal| ≤ D) (hx : x 0 ≠ 0) :
    (γ * ODE.scalarSgn (x 0) + ε * x 1 / (2 * Real.sqrt |x 0|)) * x 1 +
        (ε * lyapZ1 (x 0) + x 1) * (controlLaw γ x + dVal) ≤
      -(2 / 3 - ε) * ((x 1) ^ 2 * (|x 1| / |x 0|)) -
        (ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * Real.sqrt |x 0| := by
  have habs : 0 < |x 0| := abs_pos.mpr hx
  have haux := lyapV_aux_deriv_le (γ := γ) hD hε hd hx
  have hdiv := div_le_div_of_nonneg_right haux habs.le
  have hlhs : ((γ * ODE.scalarSgn (x 0) + ε * x 1 / (2 * Real.sqrt |x 0|)) * (|x 0| * x 1) +
        (ε * lyapZ1 (x 0) + x 1) * (-γ * x 0 - |x 1| * x 1 + |x 0| * dVal)) / |x 0| =
      (γ * ODE.scalarSgn (x 0) + ε * x 1 / (2 * Real.sqrt |x 0|)) * x 1 +
        (ε * lyapZ1 (x 0) + x 1) * (controlLaw γ x + dVal) := by
    rw [controlLaw_of_ne_zero hx]
    field_simp [habs.ne']; ring
  have hrhs : (-(ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * (Real.sqrt |x 0| * |x 0|) -
        (2 / 3 - ε) * |x 1| ^ 3) / |x 0| =
      -(2 / 3 - ε) * ((x 1) ^ 2 * (|x 1| / |x 0|)) -
        (ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * Real.sqrt |x 0| := by
    have hcube : |x 1| ^ 3 = (x 1) ^ 2 * |x 1| := by rw [← sq_abs (x 1)]; ring
    rw [hcube]; field_simp [habs.ne']; ring
  linarith

end DissipationAlgebra

end Papers.arxiv_2406_14000
