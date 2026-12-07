module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, Denis Efimov,
   "Non-overshooting continuous in convergence sliding mode control of second-order systems",
   arXiv:2406.14000 (v3), https://arxiv.org/abs/2406.14000. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14000.ClosedLoopWellPosedness

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Loop Stability, Uniform Attractivity, and Non-Overshooting (Section 3.2)

Formalization of Section 3.2 of Michael Ruderman & Denis Efimov,
*"Non-overshooting continuous in convergence sliding mode control of second-order systems"*
(`arXiv:2406.14000v3`, `math.OC`, 2025):

- Global square-root Lyapunov dissipation $\dot V \le -\kappa \sqrt{V}$ along \eqref{eq:CL_syst}
  off $\mathcal{X}$ from \eqref{eq:dV} and Young's inequality (`clDecayRate`,
  `sqrt_lyapV_cl_le`, `lyapV_cl_le_init`, `closedLoopSol_settles_by_lyapV`).
- Explicit class-$\mathcal{K}_\infty$ uniform boundedness (`clBoundKInf`) and class-$\mathcal{KL}$
  uniform global attractivity (`clUGASBound`) establishing Theorem 2 (`closedLoop_thm2_gas`).
- Non-overshooting property and origin-only axis crossing (Remark 3, `closedLoop_no_overshoot`).

## Main declarations

- `clDecayRate`, `clDecayRate_pos`: explicit positive square-root Lyapunov decay constant.
- `lyapV_cl_deriv_le_neg_sqrt`: algebraic $\dot V \le -\kappa \sqrt{V}$ bound on $\mathbb{X}
  \setminus \{0\}$.
- `sqrt_lyapV_cl_le`, `lyapV_cl_le_init`, `closedLoopSol_settles_by_lyapV`: global Lyapunov
  decay and settling-time estimate along closed-loop solutions.
- `clBoundKInf`, `isClassKInf_clBoundKInf`, `clUGASBound`, `isClassKL_clUGASBound`: explicit
  comparison functions for Theorem 2.
- `closedLoop_thm2_gas`: Theorem 2 (uniform global boundedness and uniform global attractivity
  of the origin for \eqref{eq:CL_syst} under \eqref{eq:cond}).
- `closedLoop_no_overshoot`: Remark 3 (forward invariance of $\mathbb{X}$, absence of
  overshooting across $x_1 = 0$, origin-only axis contact, and global convergence).

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v3`):
  Section 3.2, Theorem 2 (`thm:GAS`, L435–488), Remark 3 (L491–498).
  See `README.md#formalization-notes` for Remark 6.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_14000

/-! ## 1. Square-Root Lyapunov Decay Constant and Homogeneity Inequality -/

section SqrtDecayAlgebra

/-- Explicit positive square-root Lyapunov dissipation rate $\kappa(\gamma, D)$ for
\eqref{eq:CL_syst} under `GainCond γ D`. -/
noncomputable def clDecayRate (γ D : ℝ) : ℝ :=
  let ε := lyapEps γ D
  let c₁ := ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)
  let c₂ := 2 / 3 - ε
  let C := 1 + ε / Real.sqrt (2 * γ)
  let m := min (3 * c₂) ((3 / 4) * c₁)
  min ((c₁ / 2) / (Real.sqrt C * Real.sqrt γ)) (m / (Real.sqrt C * Real.sqrt (1 / 2)))

/-- Definitional unfolding of `clDecayRate`. -/
theorem clDecayRate_def (γ D : ℝ) :
    clDecayRate γ D =
      let ε := lyapEps γ D
      let c₁ := ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)
      let c₂ := 2 / 3 - ε
      let C := 1 + ε / Real.sqrt (2 * γ)
      let m := min (3 * c₂) ((3 / 4) * c₁)
      min ((c₁ / 2) / (Real.sqrt C * Real.sqrt γ))
        (m / (Real.sqrt C * Real.sqrt (1 / 2))) := rfl

/-- Positivity of `clDecayRate γ D` when `0 ≤ D` and `GainCond γ D`. -/
theorem clDecayRate_pos {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    0 < clDecayRate γ D := by
  rw [clDecayRate_def]
  have hγpos : 0 < γ := hγ.pos hD
  have hεpos : 0 < lyapEps γ D := lyapEps_pos hD hγ
  have hc₁ : 0 < lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2) :=
    lyapEps_coeff1_pos hD hγ
  have hc₂ : 0 < 2 / 3 - lyapEps γ D := lyapEps_coeff2_pos hD hγ
  have hsq2γ : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hC : 0 < 1 + lyapEps γ D / Real.sqrt (2 * γ) := by positivity
  have hsqC : 0 < Real.sqrt (1 + lyapEps γ D / Real.sqrt (2 * γ)) := Real.sqrt_pos.mpr hC
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hsqhalf : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hm : 0 < min (3 * (2 / 3 - lyapEps γ D))
      ((3 / 4) * (lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2))) :=
    lt_min (by linarith) (by linarith)
  exact lt_min (div_pos (by linarith) (mul_pos hsqC hsqγ))
    (div_pos hm (mul_pos hsqC hsqhalf))

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hprod : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

/-- Pointwise square-root Lyapunov dissipation inequality $\dot V \le -\kappa(\gamma, D)\sqrt{V}$
along \eqref{eq:CL_syst} off $\mathcal{X}$. -/
theorem lyapV_cl_deriv_le_neg_sqrt {γ D dVal : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : |dVal| ≤ D) (hx : x 0 ≠ 0) :
    (γ * ODE.scalarSgn (x 0) + lyapEps γ D * x 1 / (2 * Real.sqrt |x 0|)) * x 1 +
        (lyapEps γ D * lyapZ1 (x 0) + x 1) * (controlLaw γ x + dVal) ≤
      -clDecayRate γ D * Real.sqrt (lyapV γ (lyapEps γ D) x) := by
  set ε := lyapEps γ D
  set c₁ := ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)
  set c₂ := 2 / 3 - ε
  set C := 1 + ε / Real.sqrt (2 * γ)
  set m := min (3 * c₂) ((3 / 4) * c₁)
  have hγpos : 0 < γ := hγ.pos hD
  have hε0 : 0 ≤ ε := (lyapEps_pos hD hγ).le
  have hc₁ : 0 < c₁ := lyapEps_coeff1_pos hD hγ
  have hc₂ : 0 < c₂ := lyapEps_coeff2_pos hD hγ
  have habs : 0 < |x 0| := abs_pos.mpr hx
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr (by
    have : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
    positivity)
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hsqhalf : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hdV := lyapV_cl_deriv_le (γ := γ) (ε := ε) hD hε0 hd hx
  have hyoung : |x 1| ≤ (2 / 3) * Real.sqrt |x 0| + (1 / 3) * ((x 1) ^ 2 * (|x 1| / |x 0|)) := by
    have h1 := young_dist_mul (D := 1) zero_le_one (abs_nonneg (x 0)) (x 1)
    simp only [one_mul, Real.one_rpow, mul_one] at h1
    have hdiv := div_le_div_of_nonneg_right h1 habs.le
    have hlhs : |x 0| * |x 1| / |x 0| = |x 1| := mul_div_cancel_left₀ _ habs.ne'
    have hrhs : ((2 / 3) * (Real.sqrt |x 0| * |x 0|) + (1 / 3) * |x 1| ^ 3) / |x 0| =
        (2 / 3) * Real.sqrt |x 0| + (1 / 3) * ((x 1) ^ 2 * (|x 1| / |x 0|)) := by
      have hcube : |x 1| ^ 3 = (x 1) ^ 2 * |x 1| := by rw [← sq_abs (x 1)]; ring
      rw [hcube]; field_simp [habs.ne']
    linarith
  have hm_nonneg : 0 ≤ m := le_min (by linarith) (by linarith)
  have hm1 : (1 / 3) * m ≤ c₂ := by have := min_le_left (3 * c₂) ((3 / 4) * c₁); linarith
  have hm2 : (2 / 3) * m ≤ c₁ / 2 := by have := min_le_right (3 * c₂) ((3 / 4) * c₁); linarith
  have hnonneg_term : 0 ≤ (x 1) ^ 2 * (|x 1| / |x 0|) := by positivity
  have hcomb : (c₁ / 2) * Real.sqrt |x 0| + m * |x 1| ≤
      c₂ * ((x 1) ^ 2 * (|x 1| / |x 0|)) + c₁ * Real.sqrt |x 0| := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hm_nonneg
    nlinarith [Real.sqrt_nonneg |x 0|]
  have hsqrtV : Real.sqrt (lyapV γ ε x) ≤
      Real.sqrt C * Real.sqrt γ * Real.sqrt |x 0| +
        Real.sqrt C * Real.sqrt (1 / 2) * |x 1| := by
    have hup := (lyapV_sandwich hγpos hε0 x).2
    have h1 : Real.sqrt (lyapV γ ε x) ≤ Real.sqrt (C * (γ * |x 0| + (1 / 2) * (x 1) ^ 2)) :=
      Real.sqrt_le_sqrt hup
    rw [Real.sqrt_mul (by
      have : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
      positivity)] at h1
    have h2 := sqrt_add_le_sqrt_add_sqrt (mul_nonneg hγpos.le (abs_nonneg (x 0)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (x 1)))
    rw [Real.sqrt_mul hγpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_sq_eq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hsqC.le
    linarith
  have hκ1 : clDecayRate γ D * (Real.sqrt C * Real.sqrt γ) ≤ c₁ / 2 := by
    rw [clDecayRate_def]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hsqC hsqγ).le).trans
      (by rw [div_mul_cancel₀ _ (mul_pos hsqC hsqγ).ne'])
  have hκ2 : clDecayRate γ D * (Real.sqrt C * Real.sqrt (1 / 2)) ≤ m := by
    rw [clDecayRate_def]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hsqC hsqhalf).le).trans
      (by rw [div_mul_cancel₀ _ (mul_pos hsqC hsqhalf).ne'])
  have hκV : clDecayRate γ D * Real.sqrt (lyapV γ ε x) ≤
      (c₁ / 2) * Real.sqrt |x 0| + m * |x 1| := by
    have hκpos := (clDecayRate_pos hD hγ).le
    have hmul := mul_le_mul_of_nonneg_left hsqrtV hκpos
    nlinarith [Real.sqrt_nonneg |x 0|, abs_nonneg (x 1)]
  change _ ≤ -c₂ * ((x 1) ^ 2 * (|x 1| / |x 0|)) - c₁ * Real.sqrt |x 0| at hdV
  linarith

end SqrtDecayAlgebra

/-! ## 2. Global Square-Root Lyapunov Decay Along Closed-Loop Solutions -/

section LyapunovDecayOnTrajectories

private lemma coord_aci {x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b := by
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm, one_mul, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
  exact hlip.comp_absolutelyContinuousOnInterval (hx.absolutelyContinuousOnInterval hab)

private lemma lipschitzOnWith_sqrt_Ici {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith ⟨1 / (2 * Real.sqrt δ), by positivity⟩ Real.sqrt (Ici δ) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hu' : δ ≤ u := mem_Ici.mp hu
  have hv' : δ ≤ v := mem_Ici.mp hv
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsum : 2 * Real.sqrt δ ≤ Real.sqrt u + Real.sqrt v := by
    linarith [Real.sqrt_le_sqrt hu', Real.sqrt_le_sqrt hv']
  have hsum_pos : 0 < Real.sqrt u + Real.sqrt v := by linarith
  have hdiff : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (hδ.le.trans hu')
    have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (hδ.le.trans hv')
    nlinarith
  change |Real.sqrt u - Real.sqrt v| ≤ (1 / (2 * Real.sqrt δ)) * |u - v|
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt δ)]
  calc |Real.sqrt u - Real.sqrt v| * (2 * Real.sqrt δ)
      ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |u - v| := hdiff

private lemma ac_lyapV_on_nonzero {γ ε a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hab : a ≤ b) (hx : ODE.IsAbsolutelyContinuousOn x a b)
    (h0 : ∀ t ∈ Icc a b, x t 0 ≠ 0) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ lyapV γ ε (x t)) a b := by
  have hx0_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t 0) a b := coord_aci hab hx 0
  have hx1_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t 1) a b := coord_aci hab hx 1
  have habs_lip : LipschitzWith 1 (fun r : ℝ ↦ |r|) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le u v
  have habs_ac : AbsolutelyContinuousOnInterval (fun t ↦ |x t 0|) a b :=
    habs_lip.comp_absolutelyContinuousOnInterval hx0_ac
  have hcont_abs : ContinuousOn (fun t ↦ |x t 0|) (Icc a b) :=
    continuous_abs.comp_continuousOn ((continuousOn_euclidean2_iff.mp (hx.continuousOn hab)).1)
  obtain ⟨tMin, htMin, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hcont_abs
  have hδ : 0 < |x tMin 0| := abs_pos.mpr (h0 tMin htMin)
  have hsqrt_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt |x t 0|) a b :=
    (lipschitzOnWith_sqrt_Ici hδ).comp_absolutelyContinuousOnInterval
      (fun t ht ↦ hMin (uIcc_of_le hab ▸ ht)) habs_ac
  have hcont0 : ContinuousOn (fun t ↦ x t 0) (Icc a b) :=
    (continuousOn_euclidean2_iff.mp (hx.continuousOn hab)).1
  have hsgn_const : ∀ t ∈ uIcc a b, ODE.scalarSgn (x t 0) = ODE.scalarSgn (x a 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    rcases lt_or_gt_of_ne (h0 a (left_mem_Icc.mpr hab)) with ha_neg | ha_pos
    · have ht_neg : x t 0 < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1
          (hcont0.mono (Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hge⟩
        exact h0 s ⟨hs.1, hs.2.trans ht.2⟩ hs0
      rw [ODE.scalarSgn_of_neg ht_neg, ODE.scalarSgn_of_neg ha_neg]
    · have ht_pos : 0 < x t 0 := by
        by_contra hle; push Not at hle
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
          (hcont0.mono (Icc_subset_Icc_right ht.2)) ⟨hle, ha_pos.le⟩
        exact h0 s ⟨hs.1, hs.2.trans ht.2⟩ hs0
      rw [ODE.scalarSgn_of_pos ht_pos, ODE.scalarSgn_of_pos ha_pos]
  have hz1_ac : AbsolutelyContinuousOnInterval (fun t ↦ lyapZ1 (x t 0)) a b :=
    (hsqrt_ac.const_mul (ODE.scalarSgn (x a 0))).congr fun t ht ↦ by
      rw [lyapZ1_def, hsgn_const t ht, mul_comm]
  have hV_ac : AbsolutelyContinuousOnInterval (fun t ↦ lyapV γ ε (x t)) a b :=
    (((habs_ac.const_mul γ).add ((hz1_ac.const_mul ε).mul hx1_ac)).add
      ((hx1_ac.mul hx1_ac).const_mul (1 / 2))).congr fun t _ ↦ by
        simp [lyapV_def, sq]
  exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab hV_ac

/-- Global square-root Lyapunov decay bound along any closed-loop solution starting in $\mathbb{X}$:
$\sqrt{V(x(t))} \le \max\bigl(0,\, \sqrt{V(x_0)} - \frac{\kappa(\gamma, D)}{2} t\bigr)$. -/
theorem sqrt_lyapV_cl_le {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hx₀ : x₀ ∈ stateDomain) :
    ∀ t ≥ 0, Real.sqrt (lyapV γ (lyapEps γ D) (x t)) ≤
      max 0 (Real.sqrt (lyapV γ (lyapEps γ D) x₀) - (clDecayRate γ D / 2) * t) := by
  intro t ht
  set ε := lyapEps γ D
  set κ := clDecayRate γ D
  have hγpos : 0 < γ := hγ.pos hD
  have hε0 : 0 ≤ ε := (lyapEps_pos hD hγ).le
  have hεlt : ε < Real.sqrt (2 * γ) := lyapEps_lt_sqrt_two_mul hD hγ
  have hposdef := isLyapunovPosDef_lyapV hγpos hε0 hεlt
  by_cases hhit : ∃ s ∈ Icc 0 t, x s 0 = 0
  · obtain ⟨s, hs, hs0⟩ := hhit
    have hxt0 : x t = 0 :=
      (closedLoopSol_sign_preserved hD (hγ.gt_dist hD).le hd hx).2.2 hx₀ s hs.1 hs0 t hs.2
    rw [hxt0, lyapV_zero, Real.sqrt_zero]
    exact le_max_left _ _
  · push Not at hhit
    have hV_ac := ac_lyapV_on_nonzero (γ := γ) (ε := ε) ht (hx.isAbsolutelyContinuousOn ht) hhit
    have hV_cont : ContinuousOn (fun s ↦ lyapV γ ε (x s)) (Icc 0 t) := hV_ac.continuousOn ht
    obtain ⟨sMin, hsMin, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr ht⟩ hV_cont
    have hm_pos : 0 < lyapV γ ε (x sMin) :=
      hposdef.2 (x sMin) fun h0 ↦ hhit sMin hsMin (by simp [h0])
    have hsqrt_aci : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (lyapV γ ε (x s))) 0 t :=
      (lipschitzOnWith_sqrt_Ici hm_pos).comp_absolutelyContinuousOnInterval
        (fun s hs ↦ hMin (uIcc_of_le ht ▸ hs)) (hV_ac.absolutelyContinuousOnInterval ht)
    have hlin_aci : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (κ / 2) * s) 0 t :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).const_mul (κ / 2)
    have hg_ac : ODE.IsAbsolutelyContinuousOn
        (fun s ↦ Real.sqrt (lyapV γ ε (x s)) + (κ / 2) * s) 0 t :=
      ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht (hsqrt_aci.add hlin_aci)
    have hg_nonpos : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
        deriv (fun u ↦ Real.sqrt (lyapV γ ε (x u)) + (κ / 2) * u) s ≤ 0 := by
      filter_upwards [hx.ae_hasDerivAt_mem ht, hd.ae_abs_le_Icc hD le_rfl,
        ae_restrict_mem measurableSet_Icc] with s ⟨hds, hmem⟩ hdle hs
      have hs0 : x s 0 ≠ 0 := hhit s hs
      have hVs_pos : 0 < lyapV γ ε (x s) := hposdef.2 (x s) fun h0 ↦ hs0 (by simp [h0])
      have hsq_pos : 0 < Real.sqrt (lyapV γ ε (x s)) := Real.sqrt_pos.mpr hVs_pos
      have hVd := hasDerivAt_lyapV_of_coord0_ne_zero (γ := γ) (ε := ε) hds hs0
      have hsqd : HasDerivAt (fun u ↦ Real.sqrt (lyapV γ ε (x u)))
          (1 / (2 * Real.sqrt (lyapV γ ε (x s))) *
            ((γ * ODE.scalarSgn (x s 0) + ε * x s 1 / (2 * Real.sqrt |x s 0|)) * (deriv x s 0) +
              (ε * lyapZ1 (x s 0) + x s 1) * (deriv x s 1))) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt hVs_pos.ne').comp s hVd
      have hlind : HasDerivAt (fun u : ℝ ↦ (κ / 2) * u) (κ / 2) s := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul (κ / 2)
      have hgd := hsqd.fun_add hlind
      rw [hgd.deriv]
      rw [mem_closedLoopField_iff, controlSet_of_ne_zero hs0] at hmem
      obtain ⟨hv0, u, hu, hv1⟩ := hmem
      rw [mem_singleton_iff] at hu
      rw [hv0, hv1, hu]
      have hle := lyapV_cl_deriv_le_neg_sqrt hD hγ hdle hs0
      have hdiv : 1 / (2 * Real.sqrt (lyapV γ ε (x s))) *
          (-κ * Real.sqrt (lyapV γ ε (x s))) = -(κ / 2) := by
        field_simp [hsq_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity :
        (0 : ℝ) ≤ 1 / (2 * Real.sqrt (lyapV γ ε (x s))))
      linarith
    have hanti := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht hg_ac hg_nonpos
    rw [hx.init, mul_zero, add_zero] at hanti
    exact (le_sub_iff_add_le.mpr hanti).trans (le_max_right _ _)

/-- Nonincrease of `lyapV γ (lyapEps γ D) (x t)` along closed-loop solutions in $\mathbb{X}$. -/
theorem lyapV_cl_le_init {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hx₀ : x₀ ∈ stateDomain) :
    ∀ t ≥ 0, lyapV γ (lyapEps γ D) (x t) ≤ lyapV γ (lyapEps γ D) x₀ := by
  intro t ht
  set ε := lyapEps γ D
  have hposdef := isLyapunovPosDef_lyapV (hγ.pos hD) (lyapEps_pos hD hγ).le
    (lyapEps_lt_sqrt_two_mul hD hγ)
  have hsq := sqrt_lyapV_cl_le hD hγ hd hx hx₀ t ht
  have hmax : max 0 (Real.sqrt (lyapV γ ε x₀) - (clDecayRate γ D / 2) * t) ≤
      Real.sqrt (lyapV γ ε x₀) :=
    max_le (Real.sqrt_nonneg _) (by
      have hκ := (clDecayRate_pos hD hγ).le
      nlinarith)
  have hle : Real.sqrt (lyapV γ ε (x t)) ≤ Real.sqrt (lyapV γ ε x₀) := hsq.trans hmax
  have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (hposdef.nonneg (x t)), Real.sq_sqrt (hposdef.nonneg x₀)] at hsq2

/-- Explicit settling-time bound from the square-root Lyapunov decay:
$x(t) = 0$ for all $t \ge \frac{2}{\kappa(\gamma, D)}\sqrt{V(x_0)}$. -/
theorem closedLoopSol_settles_by_lyapV {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (hx₀ : x₀ ∈ stateDomain) :
    ∀ t ≥ (2 / clDecayRate γ D) * Real.sqrt (lyapV γ (lyapEps γ D) x₀), x t = 0 := by
  intro t ht
  set ε := lyapEps γ D
  set κ := clDecayRate γ D
  have hκpos : 0 < κ := clDecayRate_pos hD hγ
  have ht0 : 0 ≤ t := (mul_nonneg (by positivity) (Real.sqrt_nonneg _)).trans ht
  have hposdef := isLyapunovPosDef_lyapV (hγ.pos hD) (lyapEps_pos hD hγ).le
    (lyapEps_lt_sqrt_two_mul hD hγ)
  have hsq := sqrt_lyapV_cl_le hD hγ hd hx hx₀ t ht0
  have hsub : Real.sqrt (lyapV γ ε x₀) - (κ / 2) * t ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ κ / 2)
    have hcancel : (κ / 2) * ((2 / κ) * Real.sqrt (lyapV γ ε x₀)) = Real.sqrt (lyapV γ ε x₀) := by
      field_simp [hκpos.ne']
    linarith
  have hle0 : Real.sqrt (lyapV γ ε (x t)) ≤ 0 := hsq.trans (max_le le_rfl hsub)
  have hV0 : lyapV γ ε (x t) = 0 := by
    have hsq0 : Real.sqrt (lyapV γ ε (x t)) = 0 := le_antisymm hle0 (Real.sqrt_nonneg _)
    have h : Real.sqrt (lyapV γ ε (x t)) ^ 2 = 0 ^ 2 := congr_arg (· ^ 2) hsq0
    rwa [Real.sq_sqrt (hposdef.nonneg (x t)), zero_pow (by norm_num)] at h
  exact hposdef.eq_zero_iff.mp hV0

end LyapunovDecayOnTrajectories

/-! ## 3. Theorem 2 (`thm:GAS`) and Non-Overshooting Remark 3 -/

section Theorem2AndRemark3

/-- Explicit class-$\mathcal{K}_\infty$ uniform state-norm bound for \eqref{eq:CL_syst}. -/
noncomputable def clBoundKInf (γ D r : ℝ) : ℝ :=
  lyapNormOfVal γ (lyapEps γ D) (lyapUpperKInf γ (lyapEps γ D) r)

/-- Definitional unfolding of `clBoundKInf`. -/
theorem clBoundKInf_def (γ D r : ℝ) :
    clBoundKInf γ D r = lyapNormOfVal γ (lyapEps γ D) (lyapUpperKInf γ (lyapEps γ D) r) := rfl

/-- `clBoundKInf γ D` belongs to class $\mathcal{K}_\infty$ under `0 ≤ D` and `GainCond γ D`. -/
theorem isClassKInf_clBoundKInf {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ODE.IsClassKInf (clBoundKInf γ D) :=
  (isClassKInf_lyapNormOfVal (hγ.pos hD) (lyapEps_lt_sqrt_two_mul hD hγ)).comp
    (isClassKInf_lyapUpperKInf (hγ.pos hD) (lyapEps_pos hD hγ).le)

/-- Rational square-root decay comparison kernel $(v, t) \mapsto (v / (\sqrt{v} + c t))^2$
majorizing $(\max(0, \sqrt{v} - c t))^2$ while preserving strict monotonicity in $v \ge 0$. -/
noncomputable def sqrtDecayKernel (c v t : ℝ) : ℝ :=
  if v ≤ 0 then 0 else (v / (Real.sqrt v + c * t)) ^ 2

/-- Definitional unfolding of `sqrtDecayKernel`. -/
theorem sqrtDecayKernel_def (c v t : ℝ) :
    sqrtDecayKernel c v t = if v ≤ 0 then 0 else (v / (Real.sqrt v + c * t)) ^ 2 := rfl

private lemma sq_max_sub_le_sqrtDecayKernel {c v t : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (max 0 (Real.sqrt v - c * t)) ^ 2 ≤ sqrtDecayKernel c v t := by
  rw [sqrtDecayKernel_def]
  rcases hv.eq_or_lt with rfl | hvpos
  · simp; nlinarith
  · rw [ite_eq_right (not_le.mpr hvpos)]
    have hsq : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
    have hden : 0 < Real.sqrt v + c * t := by positivity
    refine pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) ?_) 2
    rw [le_div_iff₀ hden]
    have hsq2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
    nlinarith [sq_nonneg (c * t)]

private lemma isClassKL_sqrtDecayKernel {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKL (sqrtDecayKernel c) := by
  have hval : ∀ {v t : ℝ}, 0 ≤ v → 0 ≤ t →
      sqrtDecayKernel c v t = (v / (Real.sqrt v + c * t)) ^ 2 := by
    intro v t hv ht
    rw [sqrtDecayKernel_def]
    rcases hv.eq_or_lt with rfl | hvpos
    · simp
    · exact ite_eq_right (not_le.mpr hvpos)
  refine ⟨fun t ht ↦ ?_, fun v hv ↦ ⟨?_, ?_⟩⟩
  · refine ⟨?_, by simp [sqrtDecayKernel_def], fun a ha b hb hab ↦ ?_⟩
    · intro v hv
      have hv' : 0 ≤ v := mem_Ici.mp hv
      rcases hv'.eq_or_lt with rfl | hvpos
      · rw [ContinuousWithinAt, show sqrtDecayKernel c 0 t = 0 by simp [sqrtDecayKernel_def]]
        refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun u hu hdist ↦ ?_⟩
        have hu0 : 0 ≤ u := mem_Ici.mp hu
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0] at hdist
        have hnonneg : 0 ≤ sqrtDecayKernel c u t := by
          rw [hval hu0 ht]; positivity
        have hle : sqrtDecayKernel c u t ≤ u := by
          rw [hval hu0 ht]
          rcases hu0.eq_or_lt with rfl | hupos
          · simp
          · have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
            have hct : 0 ≤ c * t := by positivity
            have h1 : u / (Real.sqrt u + c * t) ≤ Real.sqrt u := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [Real.sq_sqrt hu0]
            calc (u / (Real.sqrt u + c * t)) ^ 2 ≤ Real.sqrt u ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h1 2
              _ = u := Real.sq_sqrt hu0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
        exact hle.trans_lt hdist
      · have hden : Real.sqrt v + c * t ≠ 0 := by
          have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
          positivity
        have hcont : ContinuousAt (fun u ↦ (u / (Real.sqrt u + c * t)) ^ 2) v :=
          (continuousAt_id.div (Real.continuous_sqrt.continuousAt.add continuousAt_const) hden).pow
            2
        refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (hval hv' ht)
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hval (mem_Ici.mp hu) ht
    · have ha' : 0 ≤ a := mem_Ici.mp ha
      have hb' : 0 ≤ b := mem_Ici.mp hb
      dsimp only
      rw [hval ha' ht, hval hb' ht]
      rcases ha'.eq_or_lt with rfl | hapos
      · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hab
        positivity
      · have hbpos : 0 < b := hapos.trans hab
        have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
        have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
        have hsqlt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha' hab
        have hdena : 0 < Real.sqrt a + c * t := by positivity
        have hdenb : 0 < Real.sqrt b + c * t := by positivity
        refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
        rw [div_lt_div_iff₀ hdena hdenb]
        have h1 : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha').symm
        have h2 : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb').symm
        have hct : 0 ≤ c * t := by positivity
        nlinarith [mul_pos hsqa hsqb]
  · intro t₁ ht₁ t₂ ht₂ hle
    have ht₁' : 0 ≤ t₁ := mem_Ici.mp ht₁
    have ht₂' : 0 ≤ t₂ := mem_Ici.mp ht₂
    dsimp only
    rw [hval hv ht₁', hval hv ht₂']
    rcases hv.eq_or_lt with rfl | hvpos
    · simp
    · have hsq : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact div_le_div_of_nonneg_left hv (by positivity) (by nlinarith)
  · rcases hv.eq_or_lt with rfl | hvpos
    · simp [sqrtDecayKernel_def]
    · have hden_top : Tendsto (fun t : ℝ ↦ Real.sqrt v + c * t) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (Real.sqrt v)
          (Filter.Tendsto.const_mul_atTop hc tendsto_id)
      have hdiv0 : Tendsto (fun t : ℝ ↦ v / (Real.sqrt v + c * t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden_top
      have hsq0 : Tendsto (fun t : ℝ ↦ (v / (Real.sqrt v + c * t)) ^ 2) atTop (𝓝 0) := by
        simpa using hdiv0.pow 2
      refine hsq0.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hval hv ht).symm

/-- Explicit class-$\mathcal{KL}$ uniform global attractivity bound for \eqref{eq:CL_syst}. -/
noncomputable def clUGASBound (γ D r t : ℝ) : ℝ :=
  lyapNormOfVal γ (lyapEps γ D)
    (sqrtDecayKernel (clDecayRate γ D / 2) (lyapUpperKInf γ (lyapEps γ D) r) t)

/-- Definitional unfolding of `clUGASBound`. -/
theorem clUGASBound_def (γ D r t : ℝ) :
    clUGASBound γ D r t =
      lyapNormOfVal γ (lyapEps γ D)
        (sqrtDecayKernel (clDecayRate γ D / 2) (lyapUpperKInf γ (lyapEps γ D) r) t) := rfl

/-- `clUGASBound γ D` belongs to class $\mathcal{KL}$ under `0 ≤ D` and `GainCond γ D`. -/
theorem isClassKL_clUGASBound {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ODE.IsClassKL (clUGASBound γ D) := by
  have hK := isClassKL_sqrtDecayKernel (half_pos (clDecayRate_pos hD hγ))
  have hL := (isClassKInf_lyapUpperKInf (hγ.pos hD) (lyapEps_pos hD hγ).le).isClassK
  have hN := (isClassKInf_lyapNormOfVal (hγ.pos hD) (lyapEps_lt_sqrt_two_mul hD hγ)).isClassK
  have hcomp := hK.comp_left hL
  refine ⟨fun t ht ↦ hN.comp (hcomp.isClassK_left ht), fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    exact hN.monotoneOn (hcomp.nonneg hr ht₂) (hcomp.nonneg hr ht₁)
      (hcomp.antitoneOn_right hr ht₁ ht₂ hle)
  · have htend : Tendsto (fun t ↦ sqrtDecayKernel (clDecayRate γ D / 2)
        (lyapUpperKInf γ (lyapEps γ D) r) t) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcomp.tendsto_right hr)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hcomp.nonneg hr ht)
    have hcont0 : Tendsto (lyapNormOfVal γ (lyapEps γ D)) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa only [hN.map_zero] using (hN.continuousOn 0 le_rfl).tendsto
    exact hcont0.comp htend

/-- **Theorem 2 (`thm:GAS`, Section 3.2 L435–443).**
Under \eqref{eq:cond} ($\gamma > D^{3/2} + D + \frac{1}{2}$), for every $x_0 \in \mathbb{X}$ and
every disturbance $\|d\|_\infty \le D$, the solutions of \eqref{eq:CL_syst} are uniformly globally
bounded (`clBoundKInf`) and uniformly globally attractive to the origin (both in explicit
class-$\mathcal{KL}$ form `clUGASBound` and in uniform `(R, δ) ↦ T` form). -/
theorem closedLoop_thm2_gas {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ODE.IsClassKInf (clBoundKInf γ D) ∧ ODE.IsClassKL (clUGASBound γ D) ∧
      (∀ d : ℝ → ℝ, IsBoundedDisturbance D d → ∀ x₀ ∈ stateDomain,
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x →
        ∀ t ≥ 0, ‖x t‖ ≤ clBoundKInf γ D ‖x₀‖ ∧ ‖x t‖ ≤ clUGASBound γ D ‖x₀‖ t) ∧
      (∀ R ≥ 0, ∀ δ > 0, ∃ T ≥ 0, ∀ d : ℝ → ℝ, IsBoundedDisturbance D d → ∀ x₀ ∈ stateDomain,
        ‖x₀‖ ≤ R → ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x →
        ∀ t ≥ T, ‖x t‖ ≤ δ) := by
  set ε := lyapEps γ D
  have hγpos : 0 < γ := hγ.pos hD
  have hε0 : 0 ≤ ε := (lyapEps_pos hD hγ).le
  have hεlt : ε < Real.sqrt (2 * γ) := lyapEps_lt_sqrt_two_mul hD hγ
  have hposdef := isLyapunovPosDef_lyapV hγpos hε0 hεlt
  have hN := (isClassKInf_lyapNormOfVal hγpos hεlt).isClassK
  have hK := isClassKL_sqrtDecayKernel (half_pos (clDecayRate_pos hD hγ))
  have hKL := isClassKL_clUGASBound hD hγ
  have hpoint : ∀ d : ℝ → ℝ, IsBoundedDisturbance D d → ∀ x₀ ∈ stateDomain,
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x →
      ∀ t ≥ 0, ‖x t‖ ≤ clBoundKInf γ D ‖x₀‖ ∧ ‖x t‖ ≤ clUGASBound γ D ‖x₀‖ t := by
    intro d hd x₀ hx₀ x hx t ht
    have hV0_nonneg : 0 ≤ lyapV γ ε x₀ := hposdef.nonneg x₀
    have hV0_le : lyapV γ ε x₀ ≤ lyapUpperKInf γ ε ‖x₀‖ := lyapV_le_lyapUpperKInf hγpos hε0 x₀
    have hVt_nonneg : 0 ≤ lyapV γ ε (x t) := hposdef.nonneg (x t)
    have hnorm := norm_le_lyapNormOfVal hγpos hε0 hεlt (x t)
    constructor
    · exact hnorm.trans (hN.monotoneOn hVt_nonneg (hV0_nonneg.trans hV0_le)
        ((lyapV_cl_le_init hD hγ hd hx hx₀ t ht).trans hV0_le))
    · have hsq := sqrt_lyapV_cl_le hD hγ hd hx hx₀ t ht
      have hVt_le_ker : lyapV γ ε (x t) ≤
          sqrtDecayKernel (clDecayRate γ D / 2) (lyapV γ ε x₀) t := by
        have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
        rw [Real.sq_sqrt hVt_nonneg] at hpow
        exact hpow.trans (sq_max_sub_le_sqrtDecayKernel
          (half_pos (clDecayRate_pos hD hγ)) hV0_nonneg ht)
      have hker_mono : sqrtDecayKernel (clDecayRate γ D / 2) (lyapV γ ε x₀) t ≤
          sqrtDecayKernel (clDecayRate γ D / 2) (lyapUpperKInf γ ε ‖x₀‖) t :=
        (hK.isClassK_left ht).monotoneOn hV0_nonneg (hV0_nonneg.trans hV0_le) hV0_le
      exact hnorm.trans (hN.monotoneOn hVt_nonneg
        (hK.nonneg (hV0_nonneg.trans hV0_le) ht) (hVt_le_ker.trans hker_mono))
  refine ⟨isClassKInf_clBoundKInf hD hγ, hKL, hpoint, fun R hR δ hδ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((hKL.tendsto_right hR).eventually (Iio_mem_nhds hδ))
  refine ⟨max T₀ 0, le_max_right _ _, fun d hd x₀ hx₀ hnormR x hx t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hstep1 := (hpoint d hd x₀ hx₀ x hx t ht0).2
  have hstep2 : clUGASBound γ D ‖x₀‖ t ≤ clUGASBound γ D R t :=
    (hKL.isClassK_left ht0).monotoneOn (norm_nonneg x₀) hR hnormR
  exact (hstep1.trans hstep2).trans (hT₀ t ((le_max_left T₀ 0).trans ht)).le

/-- **Remark 3 (Section 3.2 L491–498): Non-overshooting and origin-only contact with $x_1 = 0$.**
Under \eqref{eq:cond}, every closed-loop trajectory starting in $\mathbb{X}$ remains in
$\mathbb{X}$, cannot cross $x_1 = 0$, reaches $x_1 = 0$ only at the origin (and stays there),
and converges globally to `0`. -/
theorem closedLoop_no_overshoot {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    (∀ t ≥ 0, x t ∈ stateDomain) ∧
      (0 < x₀ 0 → ∀ t ≥ 0, 0 ≤ x t 0) ∧
      (x₀ 0 < 0 → ∀ t ≥ 0, x t 0 ≤ 0) ∧
      (∀ t₀ ≥ 0, x t₀ 0 = 0 → ∀ t ≥ t₀, x t = 0) ∧
      Tendsto x atTop (𝓝 0) := by
  have hsign := closedLoopSol_sign_preserved hD (hγ.gt_dist hD).le hd hx
  have hsettle := closedLoopSol_settles_by_lyapV hD hγ hd hx hx₀
  refine ⟨closedLoopSol_mem_stateDomain hD (hγ.pos hD).le hd hx hx₀,
    hsign.1, hsign.2.1, hsign.2.2 hx₀, ?_⟩
  exact tendsto_const_nhds.congr'
    ((eventually_ge_atTop ((2 / clDecayRate γ D) * Real.sqrt (lyapV γ (lyapEps γ D) x₀))).mono
      fun t ht ↦ (hsettle t ht).symm)

end Theorem2AndRemark3

end Papers.arxiv_2406_14000
