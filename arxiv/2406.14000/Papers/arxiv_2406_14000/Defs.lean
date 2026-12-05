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

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions and Dynamical System Interfaces for `arxiv-2406.14000`

Core state domains, disturbance classes, gain conditions, feedback control laws, and Carathéodory
/ Filippov solution predicates for Michael Ruderman & Denis Efimov,
*"Non-overshooting continuous in convergence sliding mode control of second-order systems"*
(`arXiv:2406.14000v1`, `math.OC`, 2025).

## Main declarations

- `axisZeroSet`, `stateDomain`, `vec2`, `abs_coord0_le_norm`, `abs_coord1_le_norm`: state sets
  $\mathcal{X}, \mathbb{X} \subseteq \mathbb{R}^2$ and coordinate utilities on
  `EuclideanSpace ℝ (Fin 2)`.
- `IsBoundedDisturbance`, `clampDist`: essentially bounded measurable disturbances
  $\|d\|_\infty \le D$ and pointwise clamping into `[-D, D]`.
- `GainCond`, `lyapEps`: parametric gain condition \eqref{eq:cond}/\eqref{eq:cond_gamma} and
  canonical Lyapunov cross-term parameter $\varepsilon$.
- `ratioZeta`, `ratioZ`, `auxLyapZ`, `controlLaw`, `controlSet`, `thresholdControl`,
  `regularizedControl`: auxiliary ratios $\zeta, z, \mathcal{V}$, control law \eqref{eq:ctrl}
  with Filippov convexification, and §3.4 numerical schemes \eqref{eq:contFirst} and
  \eqref{eq:contSecond}.
- `auxField`, `IsAuxSol`, `closedLoopField`, `IsClosedLoopSol`, `scaledTime`: auxiliary system
  \eqref{eq:aux}, closed-loop Filippov system \eqref{eq:CL_syst}, and time scaling
  \eqref{eq:newtime}.

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v1`):
  Section 2.1 (`eq:system`, $\mathbb{X}$), Section 2.2 (`eq:ctrl`, `eq:CL_syst`),
  Section 3.1 (`eq:newtime`, $\mathcal{X}$), Section 3.2 (`eq:cond`),
  Section 3.3 ($\zeta$, $z$, $\mathcal{V}$), Section 3.4 (`eq:contFirst`, `eq:contSecond`),
  Appendix (`eq:aux`, `eq:cond_gamma`). See `README.md#formalization-notes` for Remark 6.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2406_14000

/-! ## 1. State Space $\mathbb{R}^2$, Coordinates, and Invariant Sets $\mathcal{X}, \mathbb{X}$ -/

section StateSpace

/-- The axis $\mathcal{X} = \{x \in \mathbb{R}^2 : x_1 = 0\}$ from Section 3.1 and the Appendix. -/
def axisZeroSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0}

/-- Definitional unfolding of `axisZeroSet`. -/
theorem axisZeroSet_def : axisZeroSet = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := rfl

/-- Membership characterization for `axisZeroSet`. -/
@[simp, grind =]
theorem mem_axisZeroSet_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ axisZeroSet ↔ x 0 = 0 := Iff.rfl

/-- The admissible state domain $\mathbb{X} = (\mathbb{R}^2 \setminus \mathcal{X}) \cup \{0\}$
from Section 2.1. -/
def stateDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≠ 0} ∪ {0}

/-- Definitional unfolding of `stateDomain`. -/
theorem stateDomain_def :
    stateDomain = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≠ 0} ∪ {0} := rfl

/-- Membership characterization for `stateDomain`. -/
@[simp, grind =]
theorem mem_stateDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stateDomain ↔ x 0 ≠ 0 ∨ x = 0 := Iff.rfl

/-- The origin belongs to $\mathbb{X}$. -/
theorem zero_mem_stateDomain : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stateDomain := Or.inr rfl

/-- The domain $\mathbb{X}$ is symmetric under negation. -/
theorem neg_mem_stateDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    -x ∈ stateDomain ↔ x ∈ stateDomain := by
  simp [mem_stateDomain_iff]

/-- On $\mathbb{X}$, having $x_1 = 0$ is equivalent to $x = 0$. -/
theorem eq_zero_of_mem_stateDomain_of_coord0_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stateDomain) (h0 : x 0 = 0) : x = 0 :=
  hx.elim (fun hne ↦ absurd h0 hne) id

/-- Constructor for points `(x₁, x₂)ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

/-- First coordinate of `vec2 x₁ x₂`. -/
@[simp, grind =]
theorem vec2_coord0 (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := rfl

/-- Second coordinate of `vec2 x₁ x₂`. -/
@[simp, grind =]
theorem vec2_coord1 (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := rfl

/-- Eta-expansion of any `x : EuclideanSpace ℝ (Fin 2)` in terms of its two coordinates. -/
@[simp]
theorem vec2_eta (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

/-- Equality characterization for `vec2`. -/
theorem vec2_eq_iff {x₁ x₂ y₁ y₂ : ℝ} : vec2 x₁ x₂ = vec2 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
      by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Zero characterization for `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidean2_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

/-- Negation commutes with `vec2`. -/
@[simp]
theorem neg_vec2 (x₁ x₂ : ℝ) : -vec2 x₁ x₂ = vec2 (-x₁) (-x₂) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm in coordinates: `‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2`. -/
theorem norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- First coordinate bound by Euclidean norm. -/
theorem abs_coord0_le_norm (x : EuclideanSpace ℝ (Fin 2)) : |x 0| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0

/-- Second coordinate bound by Euclidean norm. -/
theorem abs_coord1_le_norm (x : EuclideanSpace ℝ (Fin 2)) : |x 1| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1

/-- Euclidean norm is bounded by the $\ell^1$ coordinate sum. -/
theorem norm_le_abs_add_abs (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [norm_sq_eq_coords]
    have h01 : 0 ≤ |x 0| * |x 1| := by positivity
    nlinarith [sq_abs (x 0), sq_abs (x 1)]
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]

/-- Coordinatewise characterization of `HasDerivAt` for curves into `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_euclidean2_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (fun s ↦ x s 0) (v 0) t ∧ HasDerivAt (fun s ↦ x s 1) (v 1) t := by
  constructor
  · intro h
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h0, h1⟩
    have hpi : HasDerivAt (fun s ↦ EuclideanSpace.equiv (Fin 2) ℝ (x s))
        (EuclideanSpace.equiv (Fin 2) ℝ v) t :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [h0, h1]
    have hback :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hback

/-- Coordinatewise characterization of `ContinuousOn` for curves into `EuclideanSpace ℝ (Fin 2)`.
-/
theorem continuousOn_euclidean2_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} :
    ContinuousOn x s ↔
      ContinuousOn (fun t ↦ x t 0) s ∧ ContinuousOn (fun t ↦ x t 1) s := by
  constructor
  · intro h
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn h⟩
  · rintro ⟨h0, h1⟩
    have hpi : ContinuousOn (fun t ↦ EuclideanSpace.equiv (Fin 2) ℝ (x t)) s :=
      continuousOn_pi.mpr fun i ↦ by fin_cases i; exacts [h0, h1]
    have hback := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hback

end StateSpace

/-! ## 2. Essentially Bounded Measurable Disturbances -/

section Disturbances

/-- Matched unknown disturbance $d : \mathbb{R} \to \mathbb{R}$ that is Lebesgue measurable and
essentially bounded on $[0, \infty)$ with $\|d\|_\infty = \mathrm{ess\,sup}_{t \ge 0} |d(t)|
\le D$. -/
def IsBoundedDisturbance (D : ℝ) (d : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable d (volume.restrict (Ici 0)) ∧
    eLpNorm d ⊤ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal D

/-- Definitional unfolding of `IsBoundedDisturbance`. -/
theorem isBoundedDisturbance_def (D : ℝ) (d : ℝ → ℝ) :
    IsBoundedDisturbance D d =
      (AEStronglyMeasurable d (volume.restrict (Ici 0)) ∧
        eLpNorm d ⊤ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal D) := rfl

/-- Characterization of `IsBoundedDisturbance`. -/
@[simp, grind =]
theorem isBoundedDisturbance_iff {D : ℝ} {d : ℝ → ℝ} :
    IsBoundedDisturbance D d ↔
      AEStronglyMeasurable d (volume.restrict (Ici 0)) ∧
        eLpNorm d ⊤ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal D := Iff.rfl

/-- An essentially bounded disturbance satisfies `|d t| ≤ D` almost everywhere on `[0, ∞)`. -/
theorem IsBoundedDisturbance.ae_abs_le {D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D)
    (hd : IsBoundedDisturbance D d) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)), |d t| ≤ D := by
  have hle : eLpNormEssSup d (volume.restrict (Ici 0)) ≤ ENNReal.ofReal D := by
    rw [← eLpNorm_exponent_top]
    · exact hd.2
    · exact hd.1
  filter_upwards [ae_le_eLpNormEssSup (f := d) (μ := volume.restrict (Ici 0))] with t ht
  have h1 : ENNReal.ofReal |d t| ≤ ENNReal.ofReal D := by
    calc ENNReal.ofReal |d t| = ‖d t‖ₑ := by rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ eLpNormEssSup d (volume.restrict (Ici 0)) := ht
      _ ≤ ENNReal.ofReal D := hle
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp h1

/-- Restriction of the a.e. bound `|d t| ≤ D` to any compact subinterval `[a, b] ⊆ [0, ∞)`. -/
theorem IsBoundedDisturbance.ae_abs_le_Icc {D a b : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hd : IsBoundedDisturbance D d) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), |d t| ≤ D :=
  ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ha.trans ht.1) (hd.ae_abs_le hD)

/-- Constructing `IsBoundedDisturbance D d` from a.e. measurability and a.e. bound `|d t| ≤ D`. -/
theorem isBoundedDisturbance_of_ae_bound {D : ℝ} {d : ℝ → ℝ}
    (hm : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hb : ∀ᵐ t ∂(volume.restrict (Ici 0)), |d t| ≤ D) :
    IsBoundedDisturbance D d := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound (C := D) (by simpa [Real.norm_eq_abs] using hb)
  · exact hm

/-- Every bounded disturbance is interval-integrable on `[a, b]` whenever `0 ≤ a` and `0 ≤ b`. -/
theorem IsBoundedDisturbance.intervalIntegrable {D a b : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : IsBoundedDisturbance D d) :
    IntervalIntegrable d volume a b := by
  have hsub : uIoc a b ⊆ Ici 0 := fun t ht ↦ by
    have hmin : 0 ≤ min a b := le_min ha hb
    exact hmin.trans (le_of_lt ht.1)
  have hm : AEStronglyMeasurable d (volume.restrict (uIoc a b)) := hd.1.mono_set hsub
  have hae : ∀ᵐ t ∂(volume.restrict (uIoc a b)), ‖d t‖ ≤ D := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hd.ae_abs_le hD)] with t ht
    simpa [Real.norm_eq_abs] using ht
  have hint : IntegrableOn d (uIoc a b) volume :=
    Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm hae
  exact intervalIntegrable_iff.mpr hint

/-- Negating a bounded disturbance preserves `IsBoundedDisturbance D`. -/
theorem IsBoundedDisturbance.neg {D : ℝ} {d : ℝ → ℝ} (hd : IsBoundedDisturbance D d) :
    IsBoundedDisturbance D (fun t ↦ -d t) := by
  refine ⟨hd.1.neg, ?_⟩
  have hneg : eLpNorm (fun t ↦ -d t) ⊤ (volume.restrict (Ici 0)) =
      eLpNorm d ⊤ (volume.restrict (Ici 0)) := eLpNorm_neg d ⊤ (volume.restrict (Ici 0))
  simpa [hneg] using hd.2

/-- Forward time-shifting a bounded disturbance by `s ≥ 0` preserves `IsBoundedDisturbance D`. -/
theorem IsBoundedDisturbance.shift {D s : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hd : IsBoundedDisturbance D d) :
    IsBoundedDisturbance D (fun t ↦ d (t + s)) := by
  have hmeas : Measurable (fun t : ℝ ↦ t + s) := measurable_id.add measurable_const
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t + s)
      (volume.restrict (Ici 0)) (volume.restrict (Ici 0)) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) s
    refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_⟩
    rw [Measure.map_apply hmeas hE, Measure.restrict_apply (hmeas hE)]
    rw [Measure.restrict_apply hE] at hμE
    have hsub : (fun t : ℝ ↦ t + s) ⁻¹' E ∩ Ici 0 ⊆ (fun t : ℝ ↦ t + s) ⁻¹' (E ∩ Ici 0) :=
      fun t ⟨htE, ht0⟩ ↦ ⟨htE, by simp only [mem_Ici] at ht0 ⊢; linarith⟩
    refine measure_mono_null hsub ?_
    rwa [← Measure.map_apply hmeas (hE.inter measurableSet_Ici), hmp.map_eq]
  exact isBoundedDisturbance_of_ae_bound (hd.1.comp_quasiMeasurePreserving hqmp)
    (hqmp.ae (hd.ae_abs_le hD))

/-- Congruence of `IsBoundedDisturbance D` under a.e. equality on `[0, ∞)`. -/
theorem IsBoundedDisturbance.congr_ae {D : ℝ} {d₁ d₂ : ℝ → ℝ}
    (h : d₁ =ᵐ[volume.restrict (Ici 0)] d₂) (hd : IsBoundedDisturbance D d₁) :
    IsBoundedDisturbance D d₂ :=
  ⟨hd.1.congr h, (eLpNorm_congr_ae h).symm ▸ hd.2⟩

/-- Constant functions with `|c| ≤ D` are bounded disturbances. -/
theorem isBoundedDisturbance_const {D c : ℝ} (hc : |c| ≤ D) :
    IsBoundedDisturbance D (fun _ ↦ c) :=
  isBoundedDisturbance_of_ae_bound aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hc)

/-- The zero disturbance satisfies `IsBoundedDisturbance D` whenever `0 ≤ D`. -/
theorem isBoundedDisturbance_zero {D : ℝ} (hD : 0 ≤ D) :
    IsBoundedDisturbance D (fun _ ↦ 0) :=
  isBoundedDisturbance_const (by simpa using hD)

/-- Pointwise clamping of a disturbance `d` into `[-D, D]`. -/
def clampDist (D : ℝ) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (-D) (min D (d t))

/-- Definitional unfolding of `clampDist`. -/
theorem clampDist_def (D : ℝ) (d : ℝ → ℝ) (t : ℝ) :
    clampDist D d t = max (-D) (min D (d t)) := rfl

/-- Pointwise bound `|clampDist D d t| ≤ D` for every `t : ℝ` when `0 ≤ D`. -/
theorem abs_clampDist_le {D : ℝ} (hD : 0 ≤ D) (d : ℝ → ℝ) (t : ℝ) :
    |clampDist D d t| ≤ D := by
  rw [clampDist_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For a bounded disturbance `d`, `clampDist D d` agrees with `d` a.e. on `[0, ∞)`. -/
theorem IsBoundedDisturbance.ae_eq_clampDist {D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D)
    (hd : IsBoundedDisturbance D d) :
    d =ᵐ[volume.restrict (Ici 0)] clampDist D d := by
  filter_upwards [hd.ae_abs_le hD] with t ht
  rw [abs_le] at ht
  rw [clampDist_def, min_eq_right ht.2, max_eq_right ht.1]

/-- Clamping preserves `IsBoundedDisturbance D`. -/
theorem IsBoundedDisturbance.clampDist {D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D)
    (hd : IsBoundedDisturbance D d) :
    IsBoundedDisturbance D (clampDist D d) :=
  hd.congr_ae (hd.ae_eq_clampDist hD)

end Disturbances

/-! ## 3. Gain Condition \eqref{eq:cond}/\eqref{eq:cond_gamma} and Parameter $\varepsilon$ -/

section GainCondition

/-- Parametric gain condition \eqref{eq:cond}/\eqref{eq:cond_gamma}:
$\gamma > D^{3/2} + D + \frac{1}{2}$. -/
noncomputable def GainCond (γ D : ℝ) : Prop :=
  D ^ ((3 : ℝ) / 2) + D + 1 / 2 < γ

/-- Definitional unfolding of `GainCond`. -/
theorem gainCond_def (γ D : ℝ) : GainCond γ D = (D ^ ((3 : ℝ) / 2) + D + 1 / 2 < γ) := rfl

/-- Characterization of `GainCond`. -/
@[simp, grind =]
theorem gainCond_iff {γ D : ℝ} : GainCond γ D ↔ D ^ ((3 : ℝ) / 2) + D + 1 / 2 < γ := Iff.rfl

/-- `GainCond γ D` with `0 ≤ D` implies `D + 1 / 2 < γ`. -/
theorem GainCond.gt_dist_add_half {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) : D + 1 / 2 < γ := by
  rw [gainCond_iff] at h
  have hpow : 0 ≤ D ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hD _
  linarith

/-- `GainCond γ D` with `0 ≤ D` implies `D < γ`. -/
theorem GainCond.gt_dist {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) : D < γ := by
  linarith [h.gt_dist_add_half hD]

/-- `GainCond γ D` with `0 ≤ D` implies `1 / 2 < γ`. -/
theorem GainCond.gt_half {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) : 1 / 2 < γ := by
  linarith [h.gt_dist_add_half hD]

/-- `GainCond γ D` with `0 ≤ D` implies `0 < γ`. -/
theorem GainCond.pos {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) : 0 < γ := by
  linarith [h.gt_half hD]

/-- `GainCond γ D` with `0 ≤ D` implies `2 / 3 < √(2γ)` (Appendix L909–910). -/
theorem GainCond.two_thirds_lt_sqrt {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    (2 : ℝ) / 3 < Real.sqrt (2 * γ) := by
  have h1 : 1 < 2 * γ := by linarith [h.gt_half hD]
  have h2 : ((2 : ℝ) / 3) ^ 2 < 2 * γ := by nlinarith
  exact (Real.lt_sqrt (by norm_num)).mpr h2

/-- Canonical midpoint choice of the Lyapunov cross-term parameter
$\varepsilon \in \left(\frac{2}{3}\frac{D^{3/2}}{\gamma - 1/2 - D}, \frac{2}{3}\right)$. -/
noncomputable def lyapEps (γ D : ℝ) : ℝ :=
  (1 / 3) * (D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D) + 1)

/-- Definitional unfolding of `lyapEps`. -/
theorem lyapEps_def (γ D : ℝ) :
    lyapEps γ D = (1 / 3) * (D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D) + 1) := rfl

/-- Positivity of `lyapEps γ D` under `GainCond γ D` and `0 ≤ D`. -/
theorem lyapEps_pos {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) : 0 < lyapEps γ D := by
  rw [lyapEps_def]
  have hden : 0 < γ - 1 / 2 - D := by linarith [h.gt_dist_add_half hD]
  have hnum : 0 ≤ D ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hD _
  have hdiv : 0 ≤ D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D) := div_nonneg hnum hden.le
  linarith

/-- Strict lower bound `(2 / 3) * (D ^ (3 / 2) / (γ - 1 / 2 - D)) < lyapEps γ D`. -/
theorem lyapEps_gt_lower {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    (2 / 3) * (D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D)) < lyapEps γ D := by
  rw [lyapEps_def]
  have hden : 0 < γ - 1 / 2 - D := by linarith [h.gt_dist_add_half hD]
  rw [gainCond_iff] at h
  have hlt : D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D) < 1 := (div_lt_one hden).mpr (by linarith)
  linarith

/-- Strict upper bound `lyapEps γ D < 2 / 3`. -/
theorem lyapEps_lt_two_thirds {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    lyapEps γ D < 2 / 3 := by
  rw [lyapEps_def]
  have hden : 0 < γ - 1 / 2 - D := by linarith [h.gt_dist_add_half hD]
  rw [gainCond_iff] at h
  have hlt : D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D) < 1 := (div_lt_one hden).mpr (by linarith)
  linarith

/-- `lyapEps γ D < √(2γ)`, ensuring positive definiteness of `lyapV`. -/
theorem lyapEps_lt_sqrt_two_mul {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    lyapEps γ D < Real.sqrt (2 * γ) :=
  (lyapEps_lt_two_thirds hD h).trans (h.two_thirds_lt_sqrt hD)

/-- Positivity of the first dissipation coefficient
$\varepsilon (\gamma - 1/2 - D) - \frac{2}{3} D^{3/2}$ in \eqref{eq:dV}. -/
theorem lyapEps_coeff1_pos {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    0 < lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2) := by
  have hden : 0 < γ - 1 / 2 - D := by linarith [h.gt_dist_add_half hD]
  have hlo := lyapEps_gt_lower hD h
  have hmul := mul_lt_mul_of_pos_right hlo hden
  have heq : (2 / 3) * (D ^ ((3 : ℝ) / 2) / (γ - 1 / 2 - D)) * (γ - 1 / 2 - D) =
      (2 / 3) * D ^ ((3 : ℝ) / 2) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden.ne']
  linarith

/-- Positivity of the second dissipation coefficient $\frac{2}{3} - \varepsilon$ in \eqref{eq:dV}.
-/
theorem lyapEps_coeff2_pos {γ D : ℝ} (hD : 0 ≤ D) (h : GainCond γ D) :
    0 < 2 / 3 - lyapEps γ D := by
  linarith [lyapEps_lt_two_thirds hD h]

end GainCondition

/-! ## 4. Control Law \eqref{eq:ctrl}, Auxiliary Ratios, and §3.4 Implementations -/

section ControlAndRatios

/-- Auxiliary ratio variable $\zeta(x) = x_2 / x_1$ from Section 3.3 (guarded by `0` on
$x_1 = 0$). -/
noncomputable def ratioZeta (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 = 0 then 0 else x 1 / x 0

/-- Definitional unfolding of `ratioZeta`. -/
theorem ratioZeta_def (x : EuclideanSpace ℝ (Fin 2)) :
    ratioZeta x = if x 0 = 0 then 0 else x 1 / x 0 := rfl

/-- Evaluation of `ratioZeta` off $\mathcal{X}$. -/
@[simp]
theorem ratioZeta_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    ratioZeta x = x 1 / x 0 := ite_eq_right hx

/-- `ratioZeta` vanishes on $\mathcal{X}$. -/
@[simp]
theorem ratioZeta_of_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    ratioZeta x = 0 := ite_eq_left hx

/-- `ratioZeta` is even under state negation. -/
@[simp, grind =]
theorem ratioZeta_neg (x : EuclideanSpace ℝ (Fin 2)) : ratioZeta (-x) = ratioZeta x := by
  by_cases h : x 0 = 0
  · simp [h]
  · simp [ratioZeta_def, h, neg_div_neg_eq]

/-- Auxiliary nonnegative variable $z(x) = x_2^2 / |x_1|$ from Section 3.3 (guarded by `0` on
$x_1 = 0$). -/
noncomputable def ratioZ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 = 0 then 0 else (x 1) ^ 2 / |x 0|

/-- Definitional unfolding of `ratioZ`. -/
theorem ratioZ_def (x : EuclideanSpace ℝ (Fin 2)) :
    ratioZ x = if x 0 = 0 then 0 else (x 1) ^ 2 / |x 0| := rfl

/-- Evaluation of `ratioZ` off $\mathcal{X}$. -/
@[simp]
theorem ratioZ_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    ratioZ x = (x 1) ^ 2 / |x 0| := ite_eq_right hx

/-- `ratioZ` vanishes on $\mathcal{X}$. -/
@[simp]
theorem ratioZ_of_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    ratioZ x = 0 := ite_eq_left hx

/-- `ratioZ` vanishes at the origin. -/
@[simp]
theorem ratioZ_zero : ratioZ 0 = 0 := ratioZ_of_eq_zero rfl

/-- `ratioZ` is everywhere nonnegative. -/
theorem ratioZ_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ratioZ x := by
  by_cases h : x 0 = 0
  · simp [ratioZ_of_eq_zero h]
  · rw [ratioZ_of_ne_zero h]; positivity

/-- `ratioZ` is even under state negation. -/
@[simp, grind =]
theorem ratioZ_neg (x : EuclideanSpace ℝ (Fin 2)) : ratioZ (-x) = ratioZ x := by
  by_cases h : x 0 = 0
  · simp [h]
  · simp [ratioZ_def, h]

/-- Auxiliary quadratic Lyapunov function $\mathcal{V}(z) = \frac{1}{2} z^2$ from Proposition 5. -/
noncomputable def auxLyapZ (z : ℝ) : ℝ :=
  (1 / 2) * z ^ 2

/-- Definitional unfolding of `auxLyapZ`. -/
theorem auxLyapZ_def (z : ℝ) : auxLyapZ z = (1 / 2) * z ^ 2 := rfl

/-- Proposed nonlinear feedback control law \eqref{eq:ctrl}. -/
noncomputable def controlLaw (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 = 0 then -γ * ODE.scalarSgn (x 0)
  else -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1)

/-- Definitional unfolding of `controlLaw`. -/
theorem controlLaw_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlLaw γ x =
      if x 0 = 0 then -γ * ODE.scalarSgn (x 0)
      else -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1) := rfl

/-- Evaluation of `controlLaw` off $\mathcal{X}$. -/
@[simp]
theorem controlLaw_of_ne_zero {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    controlLaw γ x = -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1) := ite_eq_right hx

/-- Evaluation of `controlLaw` on $\mathcal{X}$. -/
@[simp]
theorem controlLaw_of_eq_zero {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    controlLaw γ x = 0 := by
  rw [controlLaw_def, ite_eq_left hx, hx, ODE.scalarSgn_zero, mul_zero]

/-- `controlLaw` is odd under state negation. -/
@[simp, grind =]
theorem controlLaw_neg (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlLaw γ (-x) = -controlLaw γ x := by
  by_cases h : x 0 = 0
  · simp [controlLaw_of_eq_zero, h]
  · have hneg : (-x) 0 ≠ 0 := by simpa using h
    rw [controlLaw_of_ne_zero h, controlLaw_of_ne_zero hneg]
    simp only [PiLp.neg_apply, abs_neg, mul_neg]
    ring

/-- Pointwise control amplitude estimate $|u(x)| \le \gamma + z(x)$ from Proposition 5. -/
theorem abs_controlLaw_le {γ : ℝ} (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin 2)) :
    |controlLaw γ x| ≤ γ + ratioZ x := by
  by_cases h : x 0 = 0
  · rw [controlLaw_of_eq_zero h, ratioZ_of_eq_zero h, abs_zero, add_zero]; exact hγ
  · rw [controlLaw_of_ne_zero h, ratioZ_of_ne_zero h]
    have habs : 0 < |x 0| := abs_pos.mpr h
    have htri : |γ * x 0 + |x 1| * x 1| ≤ γ * |x 0| + (x 1) ^ 2 := by
      calc |γ * x 0 + |x 1| * x 1| ≤ |γ * x 0| + |(|x 1|) * x 1| := abs_add_le _ _
        _ = γ * |x 0| + (x 1) ^ 2 := by
            rw [abs_mul, abs_of_nonneg hγ, abs_mul, abs_abs, ← sq, sq_abs]
    calc |-|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1)|
        = |x 0|⁻¹ * |γ * x 0 + |x 1| * x 1| := by
          rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr habs)]
      _ ≤ |x 0|⁻¹ * (γ * |x 0| + (x 1) ^ 2) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr habs.le)
      _ = γ + (x 1) ^ 2 / |x 0| := by field_simp [habs.ne']

/-- Filippov set-valued convexification of the control law \eqref{eq:ctrl}: singleton
`{controlLaw γ x}` for `x 0 ≠ 0`, and `{-γ * η | η ∈ [-1, 1]}` for `x 0 = 0`. -/
noncomputable def controlSet (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  if x 0 = 0 then {u | ∃ η ∈ ODE.setValuedSgn (x 0), u = -γ * η}
  else {controlLaw γ x}

/-- Definitional unfolding of `controlSet`. -/
theorem controlSet_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlSet γ x =
      if x 0 = 0 then {u | ∃ η ∈ ODE.setValuedSgn (x 0), u = -γ * η}
      else {controlLaw γ x} := rfl

/-- Evaluation of `controlSet` off $\mathcal{X}$. -/
@[simp]
theorem controlSet_of_ne_zero {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    controlSet γ x = {controlLaw γ x} := ite_eq_right hx

/-- Membership in `controlSet` on $\mathcal{X}$. -/
theorem mem_controlSet_of_eq_zero {γ u : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    u ∈ controlSet γ x ↔ ∃ η ∈ Set.Icc (-1 : ℝ) 1, u = -γ * η := by
  rw [controlSet_def, ite_eq_left hx, hx, ODE.setValuedSgn_zero]; rfl

/-- `controlLaw γ x` is a canonical selection of `controlSet γ x`. -/
theorem controlLaw_mem_controlSet (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlLaw γ x ∈ controlSet γ x := by
  by_cases h : x 0 = 0
  · rw [controlSet_def, ite_eq_left h, controlLaw_def, ite_eq_left h]
    exact ⟨ODE.scalarSgn (x 0), ODE.scalarSgn_mem_setValuedSgn (x 0), rfl⟩
  · rw [controlSet_of_ne_zero h]; rfl

/-- Oddness of `controlSet` under state negation. -/
theorem neg_mem_controlSet_neg {γ u : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ controlSet γ x) : -u ∈ controlSet γ (-x) := by
  by_cases h : x 0 = 0
  · have hneg : (-x) 0 = 0 := by simp [h]
    rw [mem_controlSet_of_eq_zero h] at hu
    rw [mem_controlSet_of_eq_zero hneg]
    rcases hu with ⟨η, hη, rfl⟩
    exact ⟨-η, ⟨by linarith [hη.2], by linarith [hη.1]⟩, by ring⟩
  · have hneg : (-x) 0 ≠ 0 := by simpa using h
    rw [controlSet_of_ne_zero h, mem_singleton_iff] at hu
    rw [controlSet_of_ne_zero hneg, mem_singleton_iff, controlLaw_neg, hu]

/-- Amplitude bound `|u| ≤ γ + ratioZ x` for every Filippov control selection `u ∈ controlSet γ x`.
-/
theorem abs_le_of_mem_controlSet {γ u : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hγ : 0 ≤ γ)
    (hu : u ∈ controlSet γ x) : |u| ≤ γ + ratioZ x := by
  by_cases h : x 0 = 0
  · rw [mem_controlSet_of_eq_zero h] at hu
    rcases hu with ⟨η, hη, rfl⟩
    rw [ratioZ_of_eq_zero h, add_zero, abs_mul, abs_neg, abs_of_nonneg hγ]
    have hηabs : |η| ≤ 1 := abs_le.mpr hη
    nlinarith
  · rw [controlSet_of_ne_zero h, mem_singleton_iff] at hu
    simpa [hu] using abs_controlLaw_le hγ x

/-- Thresholding implementation \eqref{eq:contFirst} from Section 3.4 for numerical zero `μ > 0`.
-/
noncomputable def thresholdControl (γ μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if μ ≤ |x 0| then -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1) else -γ * ODE.scalarSgn (x 0)

/-- Definitional unfolding of `thresholdControl`. -/
theorem thresholdControl_def (γ μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thresholdControl γ μ x =
      if μ ≤ |x 0| then -|x 0|⁻¹ * (γ * x 0 + |x 1| * x 1)
      else -γ * ODE.scalarSgn (x 0) := rfl

/-- Outside the threshold band `|x 0| ≥ μ > 0`, `thresholdControl` coincides with `controlLaw`. -/
theorem thresholdControl_eq_controlLaw {γ μ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ) (hx : μ ≤ |x 0|) :
    thresholdControl γ μ x = controlLaw γ x := by
  have hne : x 0 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hx; linarith
  rw [thresholdControl_def, ite_eq_left hx, controlLaw_of_ne_zero hne]

/-- Regularized implementation \eqref{eq:contSecond} from Section 3.4 with parameter `μ > 0`. -/
noncomputable def regularizedControl (γ μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(|x 0| + μ)⁻¹ * (γ * x 0 + |x 1| * x 1)

/-- Definitional unfolding of `regularizedControl`. -/
theorem regularizedControl_def (γ μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    regularizedControl γ μ x = -(|x 0| + μ)⁻¹ * (γ * x 0 + |x 1| * x 1) := rfl

/-- For `μ > 0`, `regularizedControl γ μ` is continuous on all of $\mathbb{R}^2$. -/
theorem continuous_regularizedControl {γ μ : ℝ} (hμ : 0 < μ) :
    Continuous (regularizedControl γ μ) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold regularizedControl
  refine Continuous.mul (Continuous.neg (Continuous.inv₀ (hc0.abs.add continuous_const) fun x ↦ ?_))
    ((continuous_const.mul hc0).add (hc1.abs.mul hc1))
  have : 0 ≤ |x 0| := abs_nonneg _
  linarith

/-- For `x 0 ≠ 0`, `regularizedControl γ μ x → controlLaw γ x` as `μ → 0`. -/
theorem tendsto_regularizedControl_zero {γ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    Tendsto (fun μ ↦ regularizedControl γ μ x) (𝓝 0) (𝓝 (controlLaw γ x)) := by
  rw [controlLaw_of_ne_zero hx]
  have habs : |x 0| ≠ 0 := (abs_pos.mpr hx).ne'
  have h1 : Tendsto (fun μ : ℝ ↦ |x 0| + μ) (𝓝 (0 : ℝ)) (𝓝 |x 0|) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := |x 0|)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  exact ((h1.inv₀ habs).neg).mul tendsto_const_nhds

end ControlAndRatios

/-! ## 5. Auxiliary System \eqref{eq:aux} and Closed-Loop Filippov System \eqref{eq:CL_syst} -/

section DynamicalSystems

/-- Vector field of the time-scaled auxiliary system \eqref{eq:aux} in the Appendix. -/
def auxField (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (|x 0| * x 1) (-γ * x 0 - |x 1| * x 1 + |x 0| * d τ)

/-- Definitional unfolding of `auxField`. -/
theorem auxField_def (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    auxField γ d τ x = vec2 (|x 0| * x 1) (-γ * x 0 - |x 1| * x 1 + |x 0| * d τ) := rfl

/-- First coordinate of `auxField`. -/
@[simp, grind =]
theorem auxField_coord0 (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    auxField γ d τ x 0 = |x 0| * x 1 := rfl

/-- Second coordinate of `auxField`. -/
@[simp, grind =]
theorem auxField_coord1 (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    auxField γ d τ x 1 = -γ * x 0 - |x 1| * x 1 + |x 0| * d τ := rfl

/-- The origin is an equilibrium of \eqref{eq:aux} for any disturbance `d`. -/
@[simp]
theorem auxField_zero (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) : auxField γ d τ 0 = 0 := by
  ext i; fin_cases i <;> simp [auxField_def]

/-- Odd symmetry of `auxField`: `(x, d) ↦ (-x, -d)` negates the vector field. -/
theorem auxField_neg (γ : ℝ) (d : ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    auxField γ (fun s ↦ -d s) τ (-x) = -auxField γ d τ x := by
  ext i
  fin_cases i
  · change auxField γ (fun s ↦ -d s) τ (-x) 0 = (-auxField γ d τ x) 0
    simp
  · change auxField γ (fun s ↦ -d s) τ (-x) 1 = (-auxField γ d τ x) 1
    simp only [auxField_coord1, PiLp.neg_apply, abs_neg]; ring

/-- Global Carathéodory solution of the auxiliary system \eqref{eq:aux} on `[0, ∞)` with initial
state `x₀`. -/
def IsAuxSol (γ : ℝ) (d : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun τ y ↦ {auxField γ d τ y}) 0 x

/-- Definitional unfolding of `IsAuxSol`. -/
theorem isAuxSol_def (γ : ℝ) (d : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAuxSol γ d x₀ x =
      (x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun τ y ↦ {auxField γ d τ y}) 0 x) := rfl

/-- Characterization of `IsAuxSol`. -/
@[simp, grind =]
theorem isAuxSol_iff {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAuxSol γ d x₀ x ↔
      x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun τ y ↦ {auxField γ d τ y}) 0 x := Iff.rfl

/-- Initial condition of an auxiliary-system solution. -/
theorem IsAuxSol.init {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) : x 0 = x₀ := hx.1

/-- Continuity on `[0, ∞)` of an auxiliary-system solution. -/
theorem IsAuxSol.continuousOn {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) :
    ContinuousOn x (Ici 0) := hx.2.1

/-- Absolute continuity on `[0, T]` of an auxiliary-system solution. -/
theorem IsAuxSol.isAbsolutelyContinuousOn {γ T : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) (hT : 0 ≤ T) :
    ODE.IsAbsolutelyContinuousOn x 0 T := hx.2.isAbsolutelyContinuousOn hT

/-- Almost-everywhere derivative identity on `[0, T]` for an auxiliary-system solution. -/
theorem IsAuxSol.ae_hasDerivAt {γ T : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) (hT : 0 ≤ T) :
    ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), HasDerivAt x (auxField γ d τ (x τ)) τ := by
  filter_upwards [hx.2.ae_hasDerivAt_mem hT] with τ ⟨hd, hmem⟩
  rw [mem_singleton_iff] at hmem
  rwa [hmem] at hd

/-- Symmetry `(x, d) ↦ (-x, -d)` for auxiliary-system solutions. -/
theorem IsAuxSol.neg {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) :
    IsAuxSol γ (fun τ ↦ -d τ) (-x₀) (fun τ ↦ -x τ) := by
  refine ⟨by simp [hx.1], hx.2.1.neg, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hx.2.2 T hT
  refine ⟨fun τ ↦ -v τ, hv.neg, fun τ hτ ↦ ?_, ?_⟩
  · dsimp only
    rw [intervalIntegral.integral_neg, ← neg_add, ← hrep τ hτ]
  · filter_upwards [hae] with τ hτ
    rw [mem_singleton_iff] at hτ ⊢
    rw [hτ, auxField_neg]

/-- Forward time-shift of an auxiliary-system solution by `s ≥ 0`. -/
theorem IsAuxSol.shift {γ s : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsAuxSol γ d x₀ x) (hs : 0 ≤ s) :
    IsAuxSol γ (fun τ ↦ d (τ + s)) (x s) (fun τ ↦ x (τ + s)) := by
  refine ⟨by simp, ?_⟩
  exact hx.2.shift hs

/-- Congruence of `IsAuxSol` under a.e. equality of disturbances on `[0, ∞)`. -/
theorem IsAuxSol.congr_disturbance_ae {γ : ℝ} {d₁ d₂ : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hd : d₁ =ᵐ[volume.restrict (Ici 0)] d₂)
    (hx : IsAuxSol γ d₁ x₀ x) : IsAuxSol γ d₂ x₀ x := by
  refine ⟨hx.1, hx.2.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hx.2.2 T hT
  refine ⟨v, hv, hrep, ?_⟩
  have hdT : d₁ =ᵐ[volume.restrict (Icc 0 T)] d₂ :=
    ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hd
  filter_upwards [hae, hdT] with τ hτ hdeq
  rw [mem_singleton_iff] at hτ ⊢
  rw [hτ]; ext i; fin_cases i <;> simp [auxField_def, hdeq]

/-- The constant zero curve is a global solution of \eqref{eq:aux} from `0`. -/
theorem isAuxSol_zero_const (γ : ℝ) (d : ℝ → ℝ) :
    IsAuxSol γ d 0 (fun _ ↦ 0) := by
  refine ⟨rfl, continuousOn_const, fun T _ ↦ ?_⟩
  refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Eventually.of_forall fun τ ↦ by simp [auxField_zero]⟩

/-- Set-valued Filippov right-hand side of the closed-loop system \eqref{eq:CL_syst}. -/
def closedLoopField (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 = x 1 ∧ ∃ u ∈ controlSet γ x, v 1 = u + d t}

/-- Definitional unfolding of `closedLoopField`. -/
theorem closedLoopField_def (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    closedLoopField γ d t x = {v | v 0 = x 1 ∧ ∃ u ∈ controlSet γ x, v 1 = u + d t} := rfl

/-- Membership characterization for `closedLoopField`. -/
@[simp, grind =]
theorem mem_closedLoopField_iff {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ closedLoopField γ d t x ↔ v 0 = x 1 ∧ ∃ u ∈ controlSet γ x, v 1 = u + d t := Iff.rfl

/-- Off $\mathcal{X}$, `closedLoopField` is single-valued and equals `|x 0|⁻¹ • auxField`. -/
theorem mem_closedLoopField_of_ne_zero {γ : ℝ} {d : ℝ → ℝ} {t : ℝ}
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    v ∈ closedLoopField γ d t x ↔ v = |x 0|⁻¹ • auxField γ d t x := by
  have habs : |x 0| ≠ 0 := (abs_pos.mpr hx).ne'
  rw [mem_closedLoopField_iff, controlSet_of_ne_zero hx]
  constructor
  · rintro ⟨h0, u, hu, h1⟩
    rw [mem_singleton_iff] at hu
    ext i
    fin_cases i
    · change v 0 = (|x 0|⁻¹ • auxField γ d t x) 0
      simp only [PiLp.smul_apply, smul_eq_mul, auxField_coord0, h0]
      field_simp [habs]
    · change v 1 = (|x 0|⁻¹ • auxField γ d t x) 1
      simp only [PiLp.smul_apply, smul_eq_mul, auxField_coord1, h1, hu, controlLaw_of_ne_zero hx]
      field_simp [habs]; ring
  · rintro rfl
    refine ⟨?_, controlLaw γ x, rfl, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, auxField_coord0]; field_simp [habs]
    · simp only [PiLp.smul_apply, smul_eq_mul, auxField_coord1, controlLaw_of_ne_zero hx]
      field_simp [habs]; ring

/-- Global Filippov solution of the closed-loop system \eqref{eq:CL_syst} on `[0, ∞)` with
initial state `x₀`. Forward invariance of $\mathbb{X}$ is proved as a theorem rather than
assumed here. -/
def IsClosedLoopSol (γ : ℝ) (d : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (closedLoopField γ d) 0 x

/-- Definitional unfolding of `IsClosedLoopSol`. -/
theorem isClosedLoopSol_def (γ : ℝ) (d : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsClosedLoopSol γ d x₀ x =
      (x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (closedLoopField γ d) 0 x) := rfl

/-- Characterization of `IsClosedLoopSol`. -/
@[simp, grind =]
theorem isClosedLoopSol_iff {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsClosedLoopSol γ d x₀ x ↔
      x 0 = x₀ ∧ ODE.IsNonautDiffInclusionSolFrom (closedLoopField γ d) 0 x := Iff.rfl

/-- Initial condition of a closed-loop solution. -/
theorem IsClosedLoopSol.init {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsClosedLoopSol γ d x₀ x) : x 0 = x₀ := hx.1

/-- Continuity on `[0, ∞)` of a closed-loop solution. -/
theorem IsClosedLoopSol.continuousOn {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsClosedLoopSol γ d x₀ x) :
    ContinuousOn x (Ici 0) := hx.2.1

/-- Absolute continuity on `[0, T]` of a closed-loop solution. -/
theorem IsClosedLoopSol.isAbsolutelyContinuousOn {γ T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsClosedLoopSol γ d x₀ x) (hT : 0 ≤ T) :
    ODE.IsAbsolutelyContinuousOn x 0 T := hx.2.isAbsolutelyContinuousOn hT

/-- Almost-everywhere differential inclusion membership on `[0, T]` for a closed-loop solution. -/
theorem IsClosedLoopSol.ae_hasDerivAt_mem {γ T : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsClosedLoopSol γ d x₀ x) (hT : 0 ≤ T) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt x (deriv x t) t ∧ deriv x t ∈ closedLoopField γ d t (x t) :=
  hx.2.ae_hasDerivAt_mem hT

/-- Symmetry `(x, d) ↦ (-x, -d)` for closed-loop Filippov solutions. -/
theorem IsClosedLoopSol.neg {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsClosedLoopSol γ d x₀ x) :
    IsClosedLoopSol γ (fun t ↦ -d t) (-x₀) (fun t ↦ -x t) := by
  refine ⟨by simp [hx.1], hx.2.1.neg, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hx.2.2 T hT
  refine ⟨fun t ↦ -v t, hv.neg, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    rw [intervalIntegral.integral_neg, ← neg_add, ← hrep t ht]
  · filter_upwards [hae] with t ht
    rcases ht with ⟨h0, u, hu, h1⟩
    exact ⟨by simp [h0], -u, neg_mem_controlSet_neg hu, by simp [h1]; ring⟩

/-- Forward time-shift of a closed-loop solution by `s ≥ 0`. -/
theorem IsClosedLoopSol.shift {γ s : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx : IsClosedLoopSol γ d x₀ x) (hs : 0 ≤ s) :
    IsClosedLoopSol γ (fun t ↦ d (t + s)) (x s) (fun t ↦ x (t + s)) := by
  refine ⟨by simp, ?_⟩
  exact hx.2.shift hs

/-- Congruence of `IsClosedLoopSol` under a.e. equality of disturbances on `[0, ∞)`. -/
theorem IsClosedLoopSol.congr_disturbance_ae {γ : ℝ} {d₁ d₂ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : d₁ =ᵐ[volume.restrict (Ici 0)] d₂) (hx : IsClosedLoopSol γ d₁ x₀ x) :
    IsClosedLoopSol γ d₂ x₀ x := by
  refine ⟨hx.1, hx.2.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hx.2.2 T hT
  refine ⟨v, hv, hrep, ?_⟩
  have hdT : d₁ =ᵐ[volume.restrict (Icc 0 T)] d₂ :=
    ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hd
  filter_upwards [hae, hdT] with t ⟨h0, u, hu, h1⟩ hdeq
  exact ⟨h0, u, hu, hdeq ▸ h1⟩

/-- The constant zero curve is a global Filippov solution of \eqref{eq:CL_syst} whenever
`0 ≤ D ≤ γ` and `IsBoundedDisturbance D d`. -/
theorem isClosedLoopSol_zero_const {γ D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (hγ : D ≤ γ)
    (hd : IsBoundedDisturbance D d) :
    IsClosedLoopSol γ d 0 (fun _ ↦ 0) := by
  refine ⟨rfl, continuousOn_const, fun T _ ↦ ?_⟩
  refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp, ?_⟩
  filter_upwards [hd.ae_abs_le_Icc hD le_rfl] with t ht
  refine ⟨rfl, -d t, ?_, by simp⟩
  rw [mem_controlSet_of_eq_zero (by rfl)]
  rcases eq_or_lt_of_le (hD.trans hγ) with hγ0 | hγpos
  · have hd0 : d t = 0 := abs_le.mp (by linarith : |d t| ≤ 0) |>.elim fun h1 h2 ↦ by linarith
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hd0]⟩
  · refine ⟨d t / γ, ?_, by field_simp [hγpos.ne']⟩
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hγpos, div_le_one hγpos]
    exact ht.trans hγ

/-- Scaled time functional $\phi(\tau) = \int_0^\tau |x_1(s)|\,ds$ from \eqref{eq:newtime}. -/
noncomputable def scaledTime (x : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, |x s 0|

/-- Definitional unfolding of `scaledTime`. -/
theorem scaledTime_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    scaledTime x τ = ∫ s in (0 : ℝ)..τ, |x s 0| := rfl

/-- `scaledTime x 0 = 0`. -/
@[simp]
theorem scaledTime_zero (x : ℝ → EuclideanSpace ℝ (Fin 2)) : scaledTime x 0 = 0 := by
  simp [scaledTime_def]

end DynamicalSystems

end Papers.arxiv_2406_14000
