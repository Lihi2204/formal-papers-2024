module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.IMEXDefs
public import PaperLib.Analysis.KineticTransport.MaxwellianBGK

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous

/-!
# BGK Model and Strong-Stability Theory for IMEX-MDRK and IMEX-GLM Methods

Formalization of the BGK kinetic relaxation example, strong-stability preservation theory (Theorem 5
and Theorem 6, together with discontinuous-operator witnesses showing necessity of the tacit ODE
continuity hypothesis, and the missing row-sum preconsistency counterexample and repair for Theorem
6), Remark 4, and concrete Section 4.1 IMEX-MDRK methods from Sections 4 and 5 of
`arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Section 4 (Example 3 — BGK equation, over canonical `KineticTransport.maxwellian`):
  `maxwellian_zeroth_moment`, `maxwellian_first_coord_moment`, `maxwellian_first_moment`,
  `maxwellian_second_centered_moment`, `bgkIm`, `bgkIm_eq_bgkOperator_apply`,
  `satisfiesBackwardEuler_bgkIm_of_nonneg`, `bgkIm_deriv_eq`,
  `bgkIm_second_deriv_ne_neg_bgkIm`.
- Section 4 (Theorem 5 — IMEX-MDRK SSP theory & continuity necessity witness): `maxAbsPair`,
  `counterFim`, `counterFimdot`, `counterFim_not_continuousAt`, `counterFimdot_not_continuousAt`,
  `imexSSPCounterexampleMethod`, `not_ssp_without_combined_implicit_cond`,
  `combined_implicit_step_le`, `imex_mdrk_ssp`, `imex_mdrk_ssp_repaired`,
  `imex_mdrk_ssp_of_linear_implicit_deriv`, `IMEXMDRKMethod.exists_isStageSolution_bgkIm`.
- Section 4.1 (IMEX-MDRK methods): `imex2d3s2p`, `imex2d3s2p_isValidCoeffs`,
  `not_imex2d3s2p_isAsymptoticPreservingCoeffs`, `imex2d3s2p_isOrderTwo`, `imex6s3pPrinted`,
  `not_imex6s3pPrinted_isValidCoeffs`, `imex6s3pPrinted_orderThreeMaxResidual_gt`,
  `imex6s3pRepaired`, `imex6s3pRepaired_isValidCoeffs`,
  `not_imex6s3pRepaired_isAsymptoticPreservingCoeffs`, `imex6s3pRepaired_orderThreeMaxResidual_lt`.
- Section 5 (Theorem 6 — IMEX-GLM SSP theory, row-consistency erratum & repair):
  `IMEXMDRKMethod.toIMEXGLM`, `imex_glm_counterexample_inconsistent_rows`,
  `imex_glm_counterexample_combined_implicit`, `imex_glm_ssp_repaired`,
  `imex_glm_ssp_repaired_fin`, `imex_glm_ssp_of_linear_implicit_deriv`,
  `IMEXGLMMethod.exists_isStageSolution_bgkIm`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - Section 4, Example 3 (lines 1123–1145): `maxwellian_zeroth_moment`,
    `maxwellian_first_coord_moment`, `maxwellian_first_moment`,
    `maxwellian_second_centered_moment`, `bgkIm`, `bgkIm_eq_bgkOperator_apply`,
    `satisfiesBackwardEuler_bgkIm_of_nonneg`, `bgkIm_deriv_eq`, `bgkIm_second_deriv_ne_neg_bgkIm`.
  - Section 4, Theorem 5 (lines 1176–1186):
    `combined_implicit_step_le`, `imex_mdrk_ssp`, `imex_mdrk_ssp_of_linear_implicit_deriv`,
    `not_ssp_without_combined_implicit_cond`, `IMEXMDRKMethod.exists_isStageSolution_bgkIm`.
  - Section 4.1 (lines 1189–1255): `imex2d3s2p`
    (Eq. (37)), `imex2d3s2p_isValidCoeffs`,
    `not_imex2d3s2p_isAsymptoticPreservingCoeffs`, `imex2d3s2p_isOrderTwo`, `imex6s3pPrinted`,
    `not_imex6s3pPrinted_isValidCoeffs`, `imex6s3pPrinted_orderThreeMaxResidual_gt`,
    `imex6s3pRepaired`, `imex6s3pRepaired_isValidCoeffs`,
    `not_imex6s3pRepaired_isAsymptoticPreservingCoeffs`,
    `imex6s3pRepaired_orderThreeMaxResidual_lt`.
  - Section 5, Remark 4 and Theorem 6 (lines 1284–1361):
    `IMEXMDRKMethod.toIMEXGLM`, `imex_glm_counterexample_inconsistent_rows`,
    `imex_glm_counterexample_combined_implicit`, `imex_glm_ssp_repaired`,
    `imex_glm_ssp_repaired_fin`, `imex_glm_ssp_of_linear_implicit_deriv`,
    `IMEXGLMMethod.exists_isStageSolution_bgkIm`.

## Formalization Notes

- Section 4, Example 3 (`SSP_MDRKreview.tex`, line 1143): prints
  $\dot{F}_{\mathrm{im}}(u) = -F_{\mathrm{im}}(u)$ instead of
  $\dot{F}_{\mathrm{im}}(u) = -\frac{1}{\varepsilon} F_{\mathrm{im}}(u)$
  (`bgkIm_second_deriv_ne_neg_bgkIm`, `bgkIm_deriv_eq`).
- Section 4, Theorem 5 (lines 1176–1186): in the paper's finite-dimensional ODE setting with
  tacitly continuous operators $F_{\mathrm{im}}$ and $\dot{F}_{\mathrm{im}}$, separate
  `SatisfiesBackwardEuler` and `SatisfiesImplicitNegDeriv` do imply combined implicit-stage
  monotonicity (`combined_implicit_step_le`) and hence Theorem 5 (`imex_mdrk_ssp`). The
  discontinuous witness `not_ssp_without_combined_implicit_cond` (`counterFim_not_continuousAt`,
  `counterFimdot_not_continuousAt`) shows that the paper's tacit continuity assumption on
  $F_{\mathrm{im}}$ and $\dot{F}_{\mathrm{im}}$ cannot be dropped in abstract spaces.
- Section 4.1 header (line 1192): asserts that the Section 4.1 methods satisfy
  $d_{ii} + \dot{d}_{ii} > 0$ at every stage, whereas Stage 2 of `imex2d3s2p` has
  $d_{22} + \dot{d}_{22} = -1/2 < 0$ (`not_imex2d3s2p_isAsymptoticPreservingCoeffs`) and
  Stages 1, 5, and 6 of `imex6s3pRepaired` satisfy $d_{ii} + \dot{d}_{ii} < 0$
  (`not_imex6s3pRepaired_isAsymptoticPreservingCoeffs`).
- Section 4.1, 6-stage 3rd-order method (line 1219): Stage 1 prints
  $+\dot{d}_{11} \frac{1}{2} \Delta t\,F_{\mathrm{im}}(u^{(1)})$ instead of
  $+\dot{d}_{11} \Delta t^2\,\dot{F}_{\mathrm{im}}(u^{(1)})$ (`not_imex6s3pPrinted_isValidCoeffs`,
  `imex6s3pPrinted_orderThreeMaxResidual_gt`, `imex6s3pRepaired_orderThreeMaxResidual_lt`).
- Section 5, Theorem 6 (lines 1294–1361): omits row-sum preconsistency
  (`hasConsistentRows`) from Eq. (42) (`imex_glm_counterexample_inconsistent_rows`). Once
  `hasConsistentRows` is supplied together with the paper's tacit ODE continuity of
  $F_{\mathrm{im}}$ and $\dot{F}_{\mathrm{im}}$ on finite-dimensional `E`, Theorem 6 holds under
  separate `SatisfiesBackwardEuler` and `SatisfiesImplicitNegDeriv` (`imex_glm_ssp_repaired`,
  `imex_glm_ssp_repaired_fin`), while `imex_glm_counterexample_combined_implicit` shows necessity
  of continuity.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: BGK Relaxation Model and Maxwellian Moments (Section 4, Example 3) -/

section BGKExample

open MeasureTheory

/-- Zeroth velocity moment of the canonical `d`-dimensional Maxwellian equals `ρ`. -/
theorem maxwellian_zeroth_moment (d : ℕ) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT : 0 < T) :
    ∫ v, KineticTransport.maxwellian d ρ w T v = ρ :=
  KineticTransport.integral_maxwellian d ρ w hT

/-- Coordinatewise first velocity moment `∫ M v_k dv = ρ w_k` of the canonical `d`-dimensional
Maxwellian. -/
theorem maxwellian_first_coord_moment (d : ℕ) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT : 0 < T) (k : Fin d) :
    ∫ v, KineticTransport.maxwellian d ρ w T v * v k = ρ * w k := by
  simpa [mul_comm] using KineticTransport.integral_coord_mul_maxwellian d ρ w hT k

/-- Vector first velocity moment `∫ M v dv = ρ w` of the canonical `d`-dimensional
Maxwellian. -/
theorem maxwellian_first_moment (d : ℕ) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT : 0 < T) :
    ∫ v, KineticTransport.maxwellian d ρ w T v • v = ρ • w :=
  KineticTransport.integral_smul_maxwellian d ρ w hT

/-- Second centered velocity moment `(1/2) ∫ M |v - w|² dv = (1/2) ρ d T` of the canonical
`d`-dimensional Maxwellian. -/
theorem maxwellian_second_centered_moment (d : ℕ) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT : 0 < T) :
    (1 / 2 : ℝ) * ∫ v, KineticTransport.maxwellian d ρ w T v * ‖v - w‖ ^ 2 =
      (1 / 2 : ℝ) * ρ * (d : ℝ) * T := by
  have h := KineticTransport.integral_sub_norm_sq_mul_maxwellian d ρ w hT
  simp_rw [mul_comm (KineticTransport.maxwellian d ρ w T _) _]
  rw [h]
  ring

/-- BGK stiff relaxation operator `Fim(u) = (1 / ε) • (M - u)`. -/
noncomputable def bgkIm {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : ℝ) (M u : E) : E :=
  (1 / ε) • (M - u)

lemma bgkIm_def {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : ℝ) (M u : E) :
    bgkIm ε M u = (1 / ε) • (M - u) := by rfl

/-- Compatibility between canonical `KineticTransport.bgkOperator` (at unit relaxation factor
`τ = 1`) and `bgkIm`. -/
theorem bgkIm_eq_bgkOperator_apply (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    KineticTransport.bgkOperator d 1 ε f v =
      bgkIm ε (KineticTransport.associatedMaxwellian d f v) (f v) := by
  rw [KineticTransport.bgkOperator_apply, bgkIm_def, smul_eq_mul]

/-- Backward Euler monotonicity of `bgkIm ε M` for any `ε > 0` and any convex functional `J`
satisfying `J M ≤ J u`. -/
theorem satisfiesBackwardEuler_bgkIm_of_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J) {ε : ℝ} (hε : 0 < ε) (M : E)
    (hJM : ∀ u : E, J M ≤ J u) :
    SatisfiesBackwardEuler J (bgkIm ε M) := by
  rw [satisfiesBackwardEuler_iff]
  intro dt hdt u y hy
  have hden : 0 < 1 + dt / ε := by positivity
  have hy' : y = (1 / (1 + dt / ε)) • u + ((dt / ε) / (1 + dt / ε)) • M := by
    have hsub : (1 + dt / ε) • y = u + (dt / ε) • M := by
      rw [add_smul, one_smul]
      calc y + (dt / ε) • y = u + dt • bgkIm ε M y + (dt / ε) • y := by rw [← hy]
        _ = u + (dt / ε) • (M - y) + (dt / ε) • y := by
          rw [bgkIm_def, smul_smul, mul_one_div]
        _ = u + (dt / ε) • M := by rw [smul_sub]; abel
    have hinv := congrArg ((1 / (1 + dt / ε)) • ·) hsub
    rw [smul_smul, one_div_mul_cancel hden.ne', one_smul, smul_add, smul_smul] at hinv
    simpa [div_eq_mul_inv, mul_comm] using hinv
  have hj := hJ.2 (Set.mem_univ u) (Set.mem_univ M)
    (by positivity : 0 ≤ 1 / (1 + dt / ε)) (by positivity : 0 ≤ (dt / ε) / (1 + dt / ε))
    (by have := hden.ne'; field_simp)
  rw [← hy'] at hj
  simp only [smul_eq_mul] at hj
  have hle : J y ≤ (1 / (1 + dt / ε)) * J u + ((dt / ε) / (1 + dt / ε)) * J y :=
    hj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJM y) (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left hle hden.le
  have hsimp : (1 + dt / ε) * ((1 / (1 + dt / ε)) * J u + ((dt / ε) / (1 + dt / ε)) * J y) =
      J u + (dt / ε) * J y := by have := hden.ne'; field_simp
  linarith

/-- True time-derivative identity for the BGK relaxation operator `Fim(u) = (1/ε)(M - u)` with
fixed equilibrium `M`: `Fimdot(u) = -(1/ε) Fim(u) = -(1/ε^2)(M - u)`. -/
theorem bgkIm_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (M : E) {u : ℝ → E} {t : ℝ} {u' : E}
    (hu : HasDerivAt u u' t) (hflow : u' = bgkIm ε M (u t)) :
    HasDerivAt (fun s ↦ bgkIm ε M (u s)) (-(1 / ε) • bgkIm ε M (u t)) t := by
  have hsmul := ((hasDerivAt_const t M).sub hu).const_smul (1 / ε)
  convert hsmul using 1
  · ext s; simp [bgkIm_def]
  · rw [zero_sub, hflow, smul_neg, neg_smul]

/-- Concrete witness showing `Fimdot(u) = -Fim(u)` fails when `ε ≠ 1`. -/
theorem bgkIm_second_deriv_ne_neg_bgkIm :
    -(1 / (1 / 2 : ℝ)) • bgkIm (1 / 2 : ℝ) (0 : ℝ) 1 ≠ -bgkIm (1 / 2 : ℝ) (0 : ℝ) 1 := by
  norm_num [bgkIm_def]

end BGKExample

/-! ### Part 2: IMEX-MDRK SSP Theory — Counterexample and Repaired IMEX SSP Theorem -/

section IMEXMDRKSSPTheory

/-- The `ℓ∞` norm `J (x, y) = max |x| |y|` on `ℝ × ℝ`, convex and continuous. -/
def maxAbsPair (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

lemma maxAbsPair_def (p : ℝ × ℝ) : maxAbsPair p = max |p.1| |p.2| := by rfl

lemma convexOn_maxAbsPair : ConvexOn ℝ Set.univ maxAbsPair := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [maxAbsPair_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine max_le ?_ ?_
  · calc |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
      _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max |x.1| |x.2| + b * max |y.1| |y.2| := by gcongr <;> exact le_max_left _ _
  · calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max |x.1| |x.2| + b * max |y.1| |y.2| := by gcongr <;> exact le_max_right _ _

/-- Implicit operator `Fim` on `ℝ × ℝ` satisfying `SatisfiesBackwardEuler maxAbsPair`. -/
noncomputable def counterFim (p : ℝ × ℝ) : ℝ × ℝ :=
  if |p.2| ≤ |p.1| then (-p.1 / 10, p.1) else (0, -p.2)

/-- Implicit second-derivative operator `Fimdot` on `ℝ × ℝ` satisfying
`SatisfiesImplicitNegDeriv maxAbsPair`. -/
noncomputable def counterFimdot (p : ℝ × ℝ) : ℝ × ℝ :=
  if |p.1| ≤ |p.2| then (-p.2, p.2 / 10) else (p.1, 0)

lemma satisfiesBackwardEuler_counterFim :
    SatisfiesBackwardEuler maxAbsPair counterFim := by
  rw [satisfiesBackwardEuler_iff]
  intro dt hdt u v hv
  dsimp only [counterFim] at hv
  by_cases h : |v.2| ≤ |v.1|
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc] at hv
    have hu1 : u.1 = (1 + dt / 10) * v.1 := by
      have h1 := congrArg Prod.fst hv
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1; linarith
    have h1le : |v.1| ≤ |u.1| := by
      rw [hu1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + dt / 10)]
      nlinarith [abs_nonneg v.1]
    rw [maxAbsPair_def, max_eq_left h]
    exact h1le.trans (le_max_left _ _)
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h] at hv
    have hu2 : u.2 = (1 + dt) * v.2 := by
      have h2 := congrArg Prod.snd hv
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2; linarith
    have h2le : |v.2| ≤ |u.2| := by
      rw [hu2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + dt)]
      nlinarith [abs_nonneg v.2]
    rw [maxAbsPair_def, max_eq_right (le_of_not_ge h)]
    exact h2le.trans (le_max_right _ _)

lemma satisfiesImplicitNegDeriv_counterFimdot :
    SatisfiesImplicitNegDeriv maxAbsPair counterFimdot := by
  rw [satisfiesImplicitNegDeriv_iff]
  intro dt hdt u v hv
  dsimp only [counterFimdot] at hv
  by_cases h : |v.1| ≤ |v.2|
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc] at hv
    have hu2 : u.2 = (1 + dt ^ 2 / 10) * v.2 := by
      have h2 := congrArg Prod.snd hv
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2; linarith
    have h2le : |v.2| ≤ |u.2| := by
      rw [hu2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + dt ^ 2 / 10)]
      nlinarith [abs_nonneg v.2, sq_nonneg dt]
    rw [maxAbsPair_def, max_eq_right h]
    exact h2le.trans (le_max_right _ _)
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h] at hv
    have hu1 : u.1 = (1 + dt ^ 2) * v.1 := by
      have h1 := congrArg Prod.fst hv
      simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1; linarith
    have h1le : |v.1| ≤ |u.1| := by
      rw [hu1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + dt ^ 2)]
      nlinarith [abs_nonneg v.1, sq_nonneg dt]
    rw [maxAbsPair_def, max_eq_left (le_of_not_ge h)]
    exact h1le.trans (le_max_left _ _)

/-- `counterFim` has a jump discontinuity at `(1, 1)`. -/
theorem counterFim_not_continuousAt : ¬ ContinuousAt counterFim (1, 1) := by
  intro hc
  have h1lim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Filter.Tendsto (fun n : ℕ ↦ counterFim (1, 1 + 1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds (counterFim (1, 1))) :=
    hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds h1lim)
  have hval : ∀ n : ℕ, counterFim (1, 1 + 1 / ((n : ℝ) + 1)) = (0, -(1 + 1 / ((n : ℝ) + 1))) := by
    intro n
    have hlt : |(1 : ℝ)| < |1 + 1 / ((n : ℝ) + 1)| := by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [abs_of_pos zero_lt_one, abs_of_pos (by linarith)]
      linarith
    simp only [counterFim, not_le.mpr hlt, ↓reduceIte]
  have hf : counterFim (1, 1) = (-1 / 10, 1) := by simp [counterFim]
  simp_rw [hval] at ht
  rw [hf] at ht
  have hfst : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds (-1 / 10)) :=
    (continuous_fst.tendsto _).comp ht
  have h0 : (0 : ℝ) = -1 / 10 := tendsto_nhds_unique tendsto_const_nhds hfst
  norm_num at h0

/-- `counterFimdot` has a jump discontinuity at `(1, 1)`. -/
theorem counterFimdot_not_continuousAt : ¬ ContinuousAt counterFimdot (1, 1) := by
  intro hc
  have h1lim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Filter.Tendsto (fun n : ℕ ↦ counterFimdot (1 + 1 / ((n : ℝ) + 1), 1)) Filter.atTop
      (nhds (counterFimdot (1, 1))) :=
    hc.tendsto.comp (h1lim.prodMk_nhds tendsto_const_nhds)
  have hval : ∀ n : ℕ, counterFimdot (1 + 1 / ((n : ℝ) + 1), 1) = (1 + 1 / ((n : ℝ) + 1), 0) := by
    intro n
    have hlt : |(1 : ℝ)| < |1 + 1 / ((n : ℝ) + 1)| := by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [abs_of_pos zero_lt_one, abs_of_pos (by linarith)]
      linarith
    simp only [counterFimdot, not_le.mpr hlt, ↓reduceIte]
  have hf : counterFimdot (1, 1) = (-1, 1 / 10) := by simp [counterFimdot]
  simp_rw [hval] at ht
  rw [hf] at ht
  have hfst : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (-1)) :=
    (continuous_fst.tendsto _).comp ht
  have h0 : (1 : ℝ) = -1 := tendsto_nhds_unique h1lim hfst
  norm_num at h0

/-- 1-stage valid IMEX-MDRK method (`r = 1, P = 0, W = 0, d = ![1], ddot = ![-1]`) used to
witness necessity of operator continuity in Theorem 5. -/
def imexSSPCounterexampleMethod : IMEXMDRKMethod 1 where
  r := 1
  P := 0
  W := 0
  PW_strictLower := fun _ _ _ ↦ ⟨rfl, rfl⟩
  d := ![1]
  ddot := ![-1]

/-- `imexSSPCounterexampleMethod` satisfies all IMEX-MDRK sign conditions (`isValidCoeffs`). -/
theorem imexSSP_counterexample_method_isValid :
    imexSSPCounterexampleMethod.isValidCoeffs := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff]
  refine ⟨by norm_num [imexSSPCounterexampleMethod], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; simp [imexSSPCounterexampleMethod]
  · intro i j; simp [imexSSPCounterexampleMethod]
  · intro i j; simp [imexSSPCounterexampleMethod]
  · intro i; fin_cases i; norm_num [imexSSPCounterexampleMethod]
  · intro i; fin_cases i; norm_num [imexSSPCounterexampleMethod]

/-- Witness showing that the tacit continuity hypothesis on `Fim, Fimdot` in Theorem 5 cannot be
dropped: discontinuous operators `counterFim` and `counterFimdot` satisfy separate
`SatisfiesBackwardEuler` and `SatisfiesImplicitNegDeriv` on `(ℝ × ℝ, maxAbsPair)` yet allow norm
growth on a 1-stage valid IMEX-MDRK method with `Fex = 0` and `dt = 1`. -/
theorem not_ssp_without_combined_implicit_cond :
    ∃ (M : IMEXMDRKMethod 1) (J : (ℝ × ℝ) → ℝ) (Fex Fim Fimdot : (ℝ × ℝ) → (ℝ × ℝ))
      (dt dtFE : ℝ) (u0 u1 : ℝ × ℝ) (y : Fin 1 → ℝ × ℝ),
      ConvexOn ℝ Set.univ J ∧ 0 < dtFE ∧ dt ≤ M.r * dtFE ∧ 0 ≤ dt ∧
      M.isValidCoeffs ∧ SatisfiesForwardEuler J Fex dtFE ∧
      SatisfiesBackwardEuler J Fim ∧ SatisfiesImplicitNegDeriv J Fimdot ∧
      ¬ Continuous Fim ∧ ¬ Continuous Fimdot ∧
      M.IsStageSolution Fex Fim Fimdot dt u0 y u1 ∧ J u0 < J u1 := by
  let u0 : ℝ × ℝ := (1 / 10, 1 / 10)
  let u1 : ℝ × ℝ := (1, 1)
  refine ⟨imexSSPCounterexampleMethod, maxAbsPair, 0, counterFim, counterFimdot, 1, 1,
    u0, u1, fun _ ↦ u1, convexOn_maxAbsPair, zero_lt_one,
    by norm_num [imexSSPCounterexampleMethod], zero_le_one,
    imexSSP_counterexample_method_isValid, (zero_satisfies_all_stability _ _).1,
    satisfiesBackwardEuler_counterFim, satisfiesImplicitNegDeriv_counterFimdot,
    fun h ↦ counterFim_not_continuousAt h.continuousAt,
    fun h ↦ counterFimdot_not_continuousAt h.continuousAt, ?_, ?_⟩
  · rw [IMEXMDRKMethod.isStageSolution_iff]
    refine ⟨fun i ↦ ?_, rfl⟩
    fin_cases i
    simp only [imexSSPCounterexampleMethod, IMEXMDRKMethod.rVec_apply, Matrix.zero_apply,
      add_zero, Finset.sum_const_zero, sub_zero, one_smul, Pi.zero_apply, smul_zero, zero_smul,
      one_mul, one_pow]
    ext
    · simp [counterFim, counterFimdot, u0, u1]; norm_num
    · simp [counterFim, counterFimdot, u0, u1]
  · norm_num [maxAbsPair_def, u0, u1]

/-- **Combined implicit-stage monotonicity for continuous operators**: on any finite-dimensional
real normed space `E`, for any convex functional `J : E → ℝ` and any continuous operators
`Fim, Fimdot : E → E` satisfying `SatisfiesBackwardEuler J Fim` and
`SatisfiesImplicitNegDeriv J Fimdot`, every combined implicit stage
`v = u + α • Fim v + (-β) • Fimdot v` with `α ≥ 0` and `β ≥ 0` satisfies `J v ≤ J u`. -/
theorem combined_implicit_step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fim Fimdot : E → E} (hFim : Continuous Fim) (hFimdot : Continuous Fimdot)
    (hBE : SatisfiesBackwardEuler J Fim) (hND : SatisfiesImplicitNegDeriv J Fimdot)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {u v : E}
    (hv : v = u + α • Fim v + (-β) • Fimdot v) :
    J v ≤ J u := by
  have hJ_loc : LocallyLipschitz J := hJ.locallyLipschitz
  have hJ_cont : Continuous J := hJ_loc.continuous
  obtain ⟨K, s, hs_nhds, hlip_s⟩ := hJ_loc v
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hlip : LipschitzOnWith K J (Metric.ball v r) := hlip_s.mono hr_sub
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let b := Module.Basis.ofVectorSpace ℝ E
  let μ : MeasureTheory.Measure E := b.addHaar
  have hae : ∀ᵐ x ∂μ, x ∈ Metric.ball v r → DifferentiableWithinAt ℝ J (Metric.ball v r) x :=
    hlip.ae_differentiableWithinAt_of_mem
  have hstep : ∀ n : ℕ, ∃ z : E, z ∈ Metric.ball v (min r (1 / ((n : ℝ) + 1))) ∧
      DifferentiableAt ℝ J z := by
    intro n
    have hδ : 0 < min r (1 / ((n : ℝ) + 1)) := lt_min hr_pos (by positivity)
    have hpos : μ (Metric.ball v (min r (1 / ((n : ℝ) + 1)))) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos μ ⟨v, Metric.mem_ball_self hδ⟩).ne'
    obtain ⟨z, hz_mem, hz_diff⟩ :=
      MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
        (MeasureTheory.ae_restrict_of_ae hae)
    have hz_ball : z ∈ Metric.ball v r := Metric.ball_subset_ball (min_le_left _ _) hz_mem
    exact ⟨z, hz_mem, (hz_diff hz_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)⟩
  choose z hz_mem hz_diff using hstep
  have hz_ball : ∀ n : ℕ, z n ∈ Metric.ball v r := fun n ↦
    Metric.ball_subset_ball (min_le_left _ _) (hz_mem n)
  have hnorm_bd : ∀ n : ℕ, fderiv ℝ J (z n) ∈ Metric.closedBall (0 : StrongDual ℝ E) K := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds (hz_ball n)) hlip
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℝ E) K).tendsto_subseq hnorm_bd
  have hz_lim : Filter.Tendsto (fun k ↦ z (φ k)) Filter.atTop (nhds v) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : dist (z (φ k)) v < 1 / ((φ k : ℝ) + 1) :=
      (Metric.mem_ball.mp (hz_mem (φ k))).trans_le (min_le_right _ _)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; exact hk.trans (hφ_mono.id_le k))
    linarith
  have hdiff_ineqs : ∀ x : E, DifferentiableAt ℝ J x →
      fderiv ℝ J x (Fim x) ≤ 0 ∧ 0 ≤ fderiv ℝ J x (Fimdot x) ∧
        ∀ w : E, fderiv ℝ J x (w - x) ≤ J w - J x := by
    intro x hx
    have hline : ∀ d : E,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (J (x + t • d) - J x)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (fderiv ℝ J x d)) := fun d ↦ by
      simpa [smul_eq_mul] using (hx.hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero_right
    refine ⟨?_, ?_, ?_⟩
    · have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          0 ≤ t⁻¹ * (J (x + t • (-Fim x)) - J x) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hstep := satisfiesBackwardEuler_iff.mp hBE t ht (x + t • (-Fim x)) x
          (by rw [smul_neg, add_assoc, neg_add_cancel, add_zero])
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hstep)
      have h0 : 0 ≤ fderiv ℝ J x (-Fim x) := ge_of_tendsto (hline (-Fim x)) hnonneg
      rw [map_neg] at h0
      linarith
    · have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          0 ≤ t⁻¹ * (J (x + t • Fimdot x) - J x) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
        have hstep := satisfiesImplicitNegDeriv_iff.mp hND (Real.sqrt t) hsqrt (x + t • Fimdot x) x
          (by rw [Real.sq_sqrt ht.le, add_sub_cancel_right])
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hstep)
      exact ge_of_tendsto (hline (Fimdot x)) hnonneg
    · intro w
      have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          t⁻¹ * (J (x + t • (w - x)) - J x) ≤ J w - J x := by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hpt : x + t • (w - x) = (1 - t) • x + t • w := by module
        have hcv := hJ.2 (Set.mem_univ x) (Set.mem_univ w) (sub_nonneg.mpr ht1) ht0.le (by ring)
        rw [← hpt] at hcv
        simp only [smul_eq_mul] at hcv
        rw [inv_mul_le_iff₀ ht0]
        linarith
      exact le_of_tendsto (hline (w - x)) hle
  have heval_cont : Continuous (fun p : StrongDual ℝ E × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hg_Fim : g (Fim v) ≤ 0 := by
    have htend :
        Filter.Tendsto (fun k ↦ fderiv ℝ J (z (φ k)) (Fim (z (φ k)))) Filter.atTop
          (nhds (g (Fim v))) :=
      (heval_cont.tendsto (g, Fim v)).comp
        (hφ_lim.prodMk_nhds (hFim.continuousAt.tendsto.comp hz_lim))
    exact le_of_tendsto htend
      (Filter.Eventually.of_forall fun k ↦ (hdiff_ineqs (z (φ k)) (hz_diff (φ k))).1)
  have hg_Fimdot : 0 ≤ g (Fimdot v) := by
    have htend :
        Filter.Tendsto (fun k ↦ fderiv ℝ J (z (φ k)) (Fimdot (z (φ k)))) Filter.atTop
          (nhds (g (Fimdot v))) :=
      (heval_cont.tendsto (g, Fimdot v)).comp
        (hφ_lim.prodMk_nhds (hFimdot.continuousAt.tendsto.comp hz_lim))
    exact ge_of_tendsto htend
      (Filter.Eventually.of_forall fun k ↦ (hdiff_ineqs (z (φ k)) (hz_diff (φ k))).2.1)
  have hg_sub : g (u - v) ≤ J u - J v := by
    have hlhs :
        Filter.Tendsto (fun k ↦ fderiv ℝ J (z (φ k)) (u - z (φ k))) Filter.atTop
          (nhds (g (u - v))) :=
      (heval_cont.tendsto (g, u - v)).comp
        (hφ_lim.prodMk_nhds (tendsto_const_nhds.sub hz_lim))
    have hrhs : Filter.Tendsto (fun k ↦ J u - J (z (φ k))) Filter.atTop (nhds (J u - J v)) :=
      tendsto_const_nhds.sub (hJ_cont.continuousAt.tendsto.comp hz_lim)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Filter.Eventually.of_forall fun k ↦ (hdiff_ineqs (z (φ k)) (hz_diff (φ k))).2.2 u)
  have huv : u - v = (-α) • Fim v + β • Fimdot v := by
    calc u - v = u - (u + α • Fim v + (-β) • Fimdot v) := by rw [← hv]
      _ = (-α) • Fim v + β • Fimdot v := by module
  rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hg_sub
  have hnonneg : 0 ≤ (-α) * g (Fim v) + β * g (Fimdot v) := by
    have h1 : 0 ≤ (-α) * g (Fim v) := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα) hg_Fim
    have h2 : 0 ≤ β * g (Fimdot v) := mul_nonneg hβ hg_Fimdot
    linarith
  linarith

lemma convex_finset_two_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J) {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (a : ι₁ → ℝ) (x : ι₁ → E)
    (b : ι₂ → ℝ) (z : ι₂ → E) (Mmax : ℝ)
    (ha : ∀ i ∈ s₁, 0 ≤ a i) (hb : ∀ j ∈ s₂, 0 ≤ b j)
    (hsum : ∑ i ∈ s₁, a i + ∑ j ∈ s₂, b j = 1)
    (hx : ∀ i ∈ s₁, J (x i) ≤ Mmax) (hz : ∀ j ∈ s₂, J (z j) ≤ Mmax) :
    J ((∑ i ∈ s₁, a i • x i) + ∑ j ∈ s₂, b j • z j) ≤ Mmax := by
  let s : Finset (ι₁ ⊕ ι₂) := s₁.disjSum s₂
  let w : ι₁ ⊕ ι₂ → ℝ := Sum.elim a b
  let p : ι₁ ⊕ ι₂ → E := Sum.elim x z
  have hw : ∀ k ∈ s, 0 ≤ w k := by
    rintro (i | j) hk
    · exact ha i ((Finset.mem_disjSum.mp hk).elim
        (fun ⟨_, h1, h2⟩ ↦ Sum.inl.inj h2 ▸ h1) (fun ⟨_, _, h2⟩ ↦ nomatch h2))
    · exact hb j ((Finset.mem_disjSum.mp hk).elim
        (fun ⟨_, _, h2⟩ ↦ nomatch h2) (fun ⟨_, h1, h2⟩ ↦ Sum.inr.inj h2 ▸ h1))
  have hwsum : ∑ k ∈ s, w k = 1 := by rw [Finset.sum_disjSum]; exact hsum
  have hconv := hJ.map_sum_le (p := p) hw hwsum (fun _ _ ↦ Set.mem_univ _)
  have hpt : (∑ k ∈ s, w k • p k) = (∑ i ∈ s₁, a i • x i) + ∑ j ∈ s₂, b j • z j := by
    rw [Finset.sum_disjSum]; rfl
  rw [hpt] at hconv
  refine hconv.trans ?_
  calc ∑ k ∈ s, w k * J (p k)
      ≤ ∑ k ∈ s, w k * Mmax := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw k hk)
        rcases k with i | j
        · exact hx i ((Finset.mem_disjSum.mp hk).elim
            (fun ⟨_, h1, h2⟩ ↦ Sum.inl.inj h2 ▸ h1) (fun ⟨_, _, h2⟩ ↦ nomatch h2))
        · exact hz j ((Finset.mem_disjSum.mp hk).elim
            (fun ⟨_, _, h2⟩ ↦ nomatch h2) (fun ⟨_, h1, h2⟩ ↦ Sum.inr.inj h2 ▸ h1))
    _ = (∑ k ∈ s, w k) * Mmax := (Finset.sum_mul s w Mmax).symm
    _ = Mmax := by rw [hwsum, one_mul]

lemma sum_strictLower_eq_filter_lt {s : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin s) (f : Fin s → M) (hf : ∀ j : Fin s, i ≤ j → f j = 0) :
    (∑ j : Fin s, f j) = ∑ j ∈ Finset.univ.filter (· < i), f j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  exact hf j (le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))

private lemma imex_mdrk_ssp_of_combined_implicit {s : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] {M : IMEXMDRKMethod s} {J : E → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) {Fex Fim Fimdot : E → E} {dt dtFE : ℝ} {u0 u1 : E}
    {y : Fin s → E} (hValid : M.isValidCoeffs) (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hComb : ∀ (i : Fin s) (u v : E),
      v = u + (dt * M.d i) • Fim v + (dt ^ 2 * M.ddot i) • Fimdot v → J v ≤ J u)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff] at hValid
  obtain ⟨hr, hrVec, hP, hW, _, _⟩ := hValid
  rw [IMEXMDRKMethod.isStageSolution_iff] at hSol
  rw [satisfiesForwardEuler_iff] at hFE
  have hFE_mem : dt / M.r ∈ Set.Icc 0 dtFE :=
    ⟨div_nonneg hdt_nonneg hr.le, (div_le_iff₀ hr).2 (by linarith)⟩
  have hstage : ∀ k : ℕ, ∀ hk : k < s, J (y ⟨k, hk⟩) ≤ J u0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin s := ⟨k, hk⟩
      let F : Fin s → E := fun j ↦ y j + (dt / M.r) • Fex (y j)
      let Slt : Finset (Fin s) := Finset.univ.filter (· < i)
      let S1 : Finset (Fin s ⊕ Unit) := Slt.map Function.Embedding.inl ∪ {Sum.inr ()}
      let a : Fin s ⊕ Unit → ℝ := Sum.elim (M.P i) (fun _ ↦ M.rVec i)
      let x : Fin s ⊕ Unit → E := Sum.elim y (fun _ ↦ u0)
      have hdisj : Disjoint (Slt.map Function.Embedding.inl) {Sum.inr ()} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
        exact Sum.inl_ne_inr hj
      have ha : ∀ t ∈ S1, 0 ≤ a t := by
        intro t ht
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · rcases Finset.mem_map.mp ht1 with ⟨j, _, rfl⟩; exact hP i j
        · rw [Finset.mem_singleton.mp ht2]; exact hrVec i
      have hsum : ∑ t ∈ S1, a t + ∑ j ∈ Slt, M.W i j = 1 := by
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_singleton]
        simp only [Function.Embedding.inl_apply, a, Sum.elim_inl, Sum.elim_inr]
        have hr_eq := M.rVec_apply i
        rw [Finset.sum_add_distrib,
          sum_strictLower_eq_filter_lt i (M.P i) (fun j hj ↦ (M.PW_strictLower i j hj).1),
          sum_strictLower_eq_filter_lt i (M.W i) (fun j hj ↦ (M.PW_strictLower i j hj).2)] at hr_eq
        linarith
      have hx_le : ∀ t ∈ S1, J (x t) ≤ J u0 := by
        intro t ht
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · rcases Finset.mem_map.mp ht1 with ⟨j, hj, rfl⟩
          exact ih j.1 (Finset.mem_filter.mp hj).2 j.2
        · rw [Finset.mem_singleton.mp ht2]; exact le_rfl
      have hz_le : ∀ j ∈ Slt, J (F j) ≤ J u0 := fun j hj ↦
        (hFE (dt / M.r) hFE_mem (y j)).trans (ih j.1 (Finset.mem_filter.mp hj).2 j.2)
      let y_ex : E := (∑ t ∈ S1, a t • x t) + ∑ j ∈ Slt, M.W i j • F j
      have hy_ex_eq : y_ex = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
          ∑ j : Fin s, M.W i j • F j := by
        dsimp [y_ex]
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_singleton]
        simp only [Function.Embedding.inl_apply, a, x, Sum.elim_inl, Sum.elim_inr]
        rw [sum_strictLower_eq_filter_lt i (fun j ↦ M.P i j • y j)
          (fun j hj ↦ by rw [(M.PW_strictLower i j hj).1, zero_smul]),
          sum_strictLower_eq_filter_lt i (fun j ↦ M.W i j • F j)
          (fun j hj ↦ by rw [(M.PW_strictLower i j hj).2, zero_smul]),
          add_comm (∑ j ∈ Slt, M.P i j • y j) (M.rVec i • u0)]
      have hy_eq_comb :
          y i = y_ex + (dt * M.d i) • Fim (y i) + (dt ^ 2 * M.ddot i) • Fimdot (y i) := by
        rw [hy_ex_eq]; simpa only [F, add_assoc] using hSol.1 i
      exact (hComb i y_ex (y i) hy_eq_comb).trans
        (convex_finset_two_sum_le hJ S1 Slt a x (M.W i) F (J u0) ha (fun j _ ↦ hW i j) hsum
          hx_le hz_le)
  refine ⟨fun i ↦ hstage i.1 i.2, ?_⟩
  rw [hSol.2]
  exact hstage (lastIdx s).1 (lastIdx s).2

/-- **Theorem 5**: For any finite-dimensional real normed space `E`, convex functional `J : E → ℝ`,
explicit operator `Fex` satisfying `SatisfiesForwardEuler J Fex dtFE`, and continuous implicit
operators `Fim, Fimdot : E → E` satisfying `SatisfiesBackwardEuler J Fim` and
`SatisfiesImplicitNegDeriv J Fimdot`, every valid modified Shu–Osher IMEX-MDRK method
(`M.isValidCoeffs`) preserves `J (y i) ≤ J u0` and `J u1 ≤ J u0` for all `0 ≤ dt ≤ M.r * dtFE`. -/
theorem imex_mdrk_ssp {s : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : IMEXMDRKMethod s} {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim Fimdot : E → E} (hFim : Continuous Fim) (hFimdot : Continuous Fimdot)
    {dt dtFE : ℝ} {u0 u1 : E} {y : Fin s → E}
    (hValid : M.isValidCoeffs) (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hBE : SatisfiesBackwardEuler J Fim) (hND : SatisfiesImplicitNegDeriv J Fimdot)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  refine imex_mdrk_ssp_of_combined_implicit hJ hValid hFE hdt_nonneg hdt_le ?_ hSol
  rw [IMEXMDRKMethod.isValidCoeffs_iff] at hValid
  obtain ⟨_, _, _, _, hd, hddot⟩ := hValid
  intro i u v hv
  refine combined_implicit_step_le hJ hFim hFimdot hBE hND
    (mul_nonneg hdt_nonneg (hd i))
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hddot i))) ?_
  simpa only [neg_neg] using hv

/-- Preserved Theorem 5 declaration (`imex_mdrk_ssp_repaired`), updated to assume continuous
operators `Fim, Fimdot : E → E` on finite-dimensional `E` together with separate
`SatisfiesBackwardEuler J Fim` and `SatisfiesImplicitNegDeriv J Fimdot`. -/
theorem imex_mdrk_ssp_repaired {s : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : IMEXMDRKMethod s} {J : E → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) {Fex Fim Fimdot : E → E}
    (hFim : Continuous Fim) (hFimdot : Continuous Fimdot)
    {dt dtFE : ℝ} {u0 u1 : E} {y : Fin s → E}
    (hValid : M.isValidCoeffs) (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hBE : SatisfiesBackwardEuler J Fim) (hND : SatisfiesImplicitNegDeriv J Fimdot)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 :=
  imex_mdrk_ssp hJ hFim hFimdot hValid hFE hBE hND hdt_nonneg hdt_le hSol

/-- When `Fimdot = fun x ↦ (-c) • Fim x` with `0 ≤ c` (including BGK relaxation with `c = 1/ε`),
`SatisfiesBackwardEuler J Fim` alone implies strong stability in arbitrary real vector spaces
without continuity or finite-dimensionality assumptions. -/
theorem imex_mdrk_ssp_of_linear_implicit_deriv {s : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : IMEXMDRKMethod s} {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim : E → E} {c dt dtFE : ℝ} (hc : 0 ≤ c) (hValid : M.isValidCoeffs)
    (hFE : SatisfiesForwardEuler J Fex dtFE) (hBE : SatisfiesBackwardEuler J Fim)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    {u0 u1 : E} {y : Fin s → E}
    (hSol : M.IsStageSolution Fex Fim (fun x ↦ (-c) • Fim x) dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  refine imex_mdrk_ssp_of_combined_implicit hJ hValid hFE hdt_nonneg hdt_le ?_ hSol
  rw [IMEXMDRKMethod.isValidCoeffs_iff] at hValid
  obtain ⟨_, _, _, _, hd, hddot⟩ := hValid
  intro i u v hv
  let α : ℝ := dt * M.d i + dt ^ 2 * (-M.ddot i) * c
  have hα_nonneg : 0 ≤ α := by
    have h1 : 0 ≤ dt * M.d i := mul_nonneg hdt_nonneg (hd i)
    have h2 : 0 ≤ dt ^ 2 * (-M.ddot i) * c := by
      have : 0 ≤ -M.ddot i := neg_nonneg.mpr (hddot i); positivity
    linarith
  have hv_eq : v = u + α • Fim v := by
    calc v = u + (dt * M.d i) • Fim v + (dt ^ 2 * M.ddot i) • ((-c) • Fim v) := hv
      _ = u + α • Fim v := by rw [smul_smul, add_assoc, ← add_smul]; congr 2; dsimp [α]; ring
  rcases eq_or_lt_of_le hα_nonneg with h0 | hpos
  · rw [← h0, zero_smul, add_zero] at hv_eq; rw [hv_eq]
  · exact satisfiesBackwardEuler_iff.mp hBE α hpos u v hv_eq

/-- Non-vacuity stage-solvability for BGK relaxation `Fim = bgkIm ε M_eq` and
`Fimdot(u) = -(1 / ε) • bgkIm ε M_eq u`: any valid `IMEXMDRKMethod s` (`[NeZero s]`) admits
explicit closed-form stage solutions for arbitrary `Fex`, `ε > 0`, and `dt ≥ 0`. -/
theorem IMEXMDRKMethod.exists_isStageSolution_bgkIm {s : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : IMEXMDRKMethod s) (hValid : M.isValidCoeffs)
    (Fex : E → E) {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (M_eq u0 : E) :
    ∃ (y : Fin s → E) (u1 : E),
      M.IsStageSolution Fex (bgkIm ε M_eq) (fun u : E ↦ -(1 / ε) • bgkIm ε M_eq u)
        dt u0 y u1 := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff] at hValid
  obtain ⟨hr, _, _, _, hd, hddot⟩ := hValid
  classical
  let α : Fin s → ℝ := fun i ↦ dt * M.d i - dt ^ 2 * M.ddot i / ε
  let stageFn : ℕ → E := Nat.strongRec fun n prev ↦
    if hn : n < s then
      let i : Fin s := ⟨n, hn⟩
      let yprev : Fin s → E := fun j ↦ if hj : j.1 < n then prev j.1 hj else 0
      let rhs : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j • yprev j +
        ∑ j : Fin s, M.W i j • (yprev j + (dt / M.r) • Fex (yprev j))
      (1 / (1 + α i / ε)) • (rhs + (α i / ε) • M_eq)
    else 0
  have hstage_eq : ∀ (n : ℕ) (hn : n < s),
      let i : Fin s := ⟨n, hn⟩
      let yprev : Fin s → E := fun j ↦ if j.1 < n then stageFn j.1 else 0
      let rhs : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j • yprev j +
        ∑ j : Fin s, M.W i j • (yprev j + (dt / M.r) • Fex (yprev j))
      stageFn n = (1 / (1 + α i / ε)) • (rhs + (α i / ε) • M_eq) := fun n hn ↦ by
    dsimp only [stageFn]
    rw [Nat.strongRec_eq]
    exact dite_eq_left hn
  let y : Fin s → E := fun i ↦ stageFn i.1
  refine ⟨y, y (lastIdx s), ?_⟩
  rw [IMEXMDRKMethod.isStageSolution_iff]
  refine ⟨fun i ↦ ?_, rfl⟩
  have hα : 0 ≤ α i := by
    have h1 : 0 ≤ dt * M.d i := mul_nonneg hdt (hd i)
    have h2 : 0 ≤ -(dt ^ 2 * M.ddot i / ε) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hddot i)) hε.le)
    dsimp [α]; linarith
  have hden : 0 < 1 + α i / ε := by positivity
  have hPsum : ∑ j : Fin s, M.P i j • (if j.1 < i.1 then stageFn j.1 else 0) =
      ∑ j : Fin s, M.P i j • y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, y]
    · rw [(M.PW_strictLower i j (Fin.le_def.mpr (not_lt.mp hj))).1, zero_smul, zero_smul]
  have hWsum : ∑ j : Fin s, M.W i j • ((if j.1 < i.1 then stageFn j.1 else 0) +
        (dt / M.r) • Fex (if j.1 < i.1 then stageFn j.1 else 0)) =
      ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, y]
    · rw [(M.PW_strictLower i j (Fin.le_def.mpr (not_lt.mp hj))).2, zero_smul, zero_smul]
  let rhs0 : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
    ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j))
  have hyi : (1 + α i / ε) • y i = rhs0 + (α i / ε) • M_eq := by
    dsimp [y]
    rw [hstage_eq i.1 i.2, smul_smul, mul_one_div_cancel hden.ne', one_smul]
    dsimp [rhs0]; rw [hPsum, hWsum]
  have hy_expand : (1 + α i / ε) • y i - (α i / ε) • M_eq =
      y i - (dt * M.d i) • bgkIm ε M_eq (y i) -
        (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (y i)) := by
    rw [bgkIm_def]
    have h1 : α i / ε = dt * M.d i * (1 / ε) + dt ^ 2 * M.ddot i * (-(1 / ε) * (1 / ε)) := by
      dsimp [α]; ring
    rw [h1]
    module
  have hsub : (1 + α i / ε) • y i - (α i / ε) • M_eq = rhs0 := sub_eq_of_eq_add hyi
  rw [hy_expand] at hsub
  have hsub2 : y i - (dt * M.d i) • bgkIm ε M_eq (y i) =
      rhs0 + (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (y i)) := eq_add_of_sub_eq hsub
  calc y i = rhs0 + (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (y i)) +
        (dt * M.d i) • bgkIm ε M_eq (y i) := eq_add_of_sub_eq hsub2
    _ = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
        ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j)) +
        (dt * M.d i) • bgkIm ε M_eq (y i) +
        (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (y i)) := by
        dsimp [rhs0]; abel

end IMEXMDRKSSPTheory

/-! ### Part 3: Concrete IMEX-MDRK Methods (Section 4.1) -/

section IMEXMDRKExamples

private lemma inv_eq_of_mul_eq_one {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hKM : K * M = 1) : M⁻¹ = K :=
  Matrix.inv_eq_left_inv hKM

private lemma foldr_max_abs_ge_mem {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) :
    |x| ≤ xs.foldr (fun y acc ↦ max |y| acc) 0 := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih hx').trans (le_max_right _ _)

private lemma foldr_max_abs_lt_of_forall {xs : List ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ xs, |x| < ε) :
    xs.foldr (fun y acc ↦ max |y| acc) 0 < ε := by
  induction xs with
  | nil => exact hε
  | cons a xs ih =>
    simp only [List.foldr_cons]
    exact max_lt (h a List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem a hy))

/-- Second-order 3-stage IMEX-MDRK method (`imex2d3s2p`) with `r = 1`. -/
noncomputable def imex2d3s2p : IMEXMDRKMethod 3 where
  r := 1
  P := !![0, 0, 0; 0, 0, 0; 1 / 2, 0, 0]
  W := !![0, 0, 0; 1, 0, 0; 0, 1 / 2, 0]
  PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  d := ![1 / 2, 0, 1 / 2]
  ddot := ![0, -1 / 2, 0]

/-- `imex2d3s2p` satisfies all IMEX-MDRK sign conditions (`isValidCoeffs`). -/
theorem imex2d3s2p_isValidCoeffs : imex2d3s2p.isValidCoeffs := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff]
  refine ⟨by norm_num [imex2d3s2p], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simp [imex2d3s2p, Fin.sum_univ_three]
    · simp [imex2d3s2p, Fin.sum_univ_three]
    · simp [imex2d3s2p, Fin.sum_univ_three]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [imex2d3s2p]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [imex2d3s2p]
  · intro i; fin_cases i <;> norm_num [imex2d3s2p]
  · intro i; fin_cases i <;> norm_num [imex2d3s2p]

/-- Erratum witness: stage 2 of `imex2d3s2p` has `d₁ + ddot₁ = -1/2 < 0`, violating
`IsAsymptoticPreservingCoeffs` (`dᵢᵢ + ddotᵢᵢ > 0`). -/
theorem not_imex2d3s2p_isAsymptoticPreservingCoeffs :
    ¬ imex2d3s2p.IsAsymptoticPreservingCoeffs := by
  rw [IMEXMDRKMethod.isAsymptoticPreservingCoeffs_iff]
  push Not
  exact ⟨1, by norm_num [imex2d3s2p]⟩

/-- `imex2d3s2p` satisfies all coupled second-order IMEX-MDRK conditions (`IsOrderTwo`). -/
theorem imex2d3s2p_isOrderTwo : imex2d3s2p.IsOrderTwo := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 1, 1 / 2, 1]
  have hK : (1 - imex2d3s2p.P - imex2d3s2p.W)⁻¹ = K := by
    refine inv_eq_of_mul_eq_one ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, imex2d3s2p, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  rw [IMEXMDRKMethod.isOrderTwo_iff, IMEXMDRKMethod.isOrderOne_iff, IMEXMDRKMethod.b_def,
    IMEXMDRKMethod.bhat_def, IMEXMDRKMethod.bdot_def, IMEXMDRKMethod.c_def,
    IMEXMDRKMethod.chat_def, IMEXMDRKMethod.A_def, IMEXMDRKMethod.Ahat_def,
    IMEXMDRKMethod.Adot_def, hK]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, smul_eq_mul, Pi.one_apply, lastIdx_succ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [K, imex2d3s2p, Fin.sum_univ_three] <;> norm_num

/-- Printed six-stage third-order IMEX-MDRK method (`d₀ = ddot₀ / 2 < 0`, `ddot₀ = 0`). -/
noncomputable def imex6s3pPrinted : IMEXMDRKMethod 6 where
  r := 0.904402174130635
  P := !![
    0, 0, 0, 0, 0, 0;
    0.253395246357353, 0, 0, 0, 0, 0;
    0, 0.235733481708505, 0, 0, 0, 0;
    0, 0.123961833526104, 0, 0, 0, 0;
    0.409037644509411, 0.136123556305509, 0, 0, 0, 0;
    0.203353399602184, 0, 0, 0, 0.331204417210324, 0]
  W := !![
    0, 0, 0, 0, 0, 0;
    0.058453072749259, 0, 0, 0, 0, 0;
    0.764266518291495, 0, 0, 0, 0, 0;
    0, 0, 0.292520982667463, 0, 0, 0;
    0.173788618990251, 0, 0, 0.281050180194829, 0, 0;
    0.016811671845949, 0, 0, 0.448630511341543, 0, 0]
  PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  d := ![-0.871358934880525 / 2, 2, 0.388820513661584, 0.083529464436389, 1.793313488277995, 0]
  ddot := ![0, -0.856842702601821, 0, 0, -2, -0.205134529930013]

/-- Repaired six-stage third-order IMEX-MDRK method (`d₀ = 0`, `ddot₀ = -0.871358934880525`). -/
noncomputable def imex6s3pRepaired : IMEXMDRKMethod 6 where
  r := 0.904402174130635
  P := imex6s3pPrinted.P
  W := imex6s3pPrinted.W
  PW_strictLower := imex6s3pPrinted.PW_strictLower
  d := ![0, 2, 0.388820513661584, 0.083529464436389, 1.793313488277995, 0]
  ddot := ![-0.871358934880525, -0.856842702601821, 0, 0, -2, -0.205134529930013]

/-- `imex6s3pPrinted` fails `isValidCoeffs` because `d₀ < 0`. -/
theorem not_imex6s3pPrinted_isValidCoeffs : ¬ imex6s3pPrinted.isValidCoeffs := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff]
  intro h
  have hd0 := h.2.2.2.2.1 0
  norm_num [imex6s3pPrinted] at hd0

/-- `imex6s3pRepaired` satisfies all IMEX-MDRK sign conditions (`isValidCoeffs`). -/
theorem imex6s3pRepaired_isValidCoeffs : imex6s3pRepaired.isValidCoeffs := by
  rw [IMEXMDRKMethod.isValidCoeffs_iff]
  refine ⟨by norm_num [imex6s3pRepaired], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [imex6s3pRepaired, imex6s3pPrinted, Fin.sum_univ_six] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [imex6s3pRepaired, imex6s3pPrinted]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [imex6s3pRepaired, imex6s3pPrinted]
  · intro i; fin_cases i <;> norm_num [imex6s3pRepaired]
  · intro i; fin_cases i <;> norm_num [imex6s3pRepaired]

/-- Erratum witness: stages 1, 5, and 6 (`0, 4, 5`) of `imex6s3pRepaired` satisfy `dᵢ + ddotᵢ < 0`
(`-0.871358934880525`, `-0.206686511722005`, `-0.205134529930013`), violating
`IsAsymptoticPreservingCoeffs` (`dᵢᵢ + ddotᵢᵢ > 0`). -/
theorem not_imex6s3pRepaired_isAsymptoticPreservingCoeffs :
    imex6s3pRepaired.d 0 + imex6s3pRepaired.ddot 0 = -0.871358934880525 ∧
      imex6s3pRepaired.d 4 + imex6s3pRepaired.ddot 4 = -0.206686511722005 ∧
      imex6s3pRepaired.d 5 + imex6s3pRepaired.ddot 5 = -0.205134529930013 ∧
      imex6s3pRepaired.d 0 + imex6s3pRepaired.ddot 0 < 0 ∧
      imex6s3pRepaired.d 4 + imex6s3pRepaired.ddot 4 < 0 ∧
      imex6s3pRepaired.d 5 + imex6s3pRepaired.ddot 5 < 0 ∧
      ¬ imex6s3pRepaired.IsAsymptoticPreservingCoeffs := by
  have h0 : imex6s3pRepaired.d 0 + imex6s3pRepaired.ddot 0 = -0.871358934880525 := by
    norm_num [imex6s3pRepaired]
  have h4 : imex6s3pRepaired.d 4 + imex6s3pRepaired.ddot 4 = -0.206686511722005 := by
    norm_num [imex6s3pRepaired]
  have h5 : imex6s3pRepaired.d 5 + imex6s3pRepaired.ddot 5 = -0.205134529930013 := by
    norm_num [imex6s3pRepaired]
  refine ⟨h0, h4, h5, by linarith, by linarith, by linarith, fun h ↦ ?_⟩
  rw [IMEXMDRKMethod.isAsymptoticPreservingCoeffs_iff] at h
  linarith [h 0]

private noncomputable def imex6s3pL : Matrix (Fin 6) (Fin 6) ℝ :=
  imex6s3pRepaired.P + imex6s3pRepaired.W

private noncomputable def imex6s3pK : Matrix (Fin 6) (Fin 6) ℝ :=
  let L := imex6s3pL
  let k20 := L 2 0 + L 2 1 * L 1 0
  let k31 := L 3 1 + L 3 2 * L 2 1
  let k30 := L 3 0 + L 3 1 * L 1 0 + L 3 2 * k20
  let k43 := L 4 3
  let k42 := L 4 2 + L 4 3 * L 3 2
  let k41 := L 4 1 + L 4 2 * L 2 1 + L 4 3 * k31
  let k40 := L 4 0 + L 4 1 * L 1 0 + L 4 2 * k20 + L 4 3 * k30
  let k54 := L 5 4
  let k53 := L 5 3 + L 5 4 * k43
  let k52 := L 5 2 + L 5 3 * L 3 2 + L 5 4 * k42
  let k51 := L 5 1 + L 5 2 * L 2 1 + L 5 3 * k31 + L 5 4 * k41
  let k50 := L 5 0 + L 5 1 * L 1 0 + L 5 2 * k20 + L 5 3 * k30 + L 5 4 * k40
  !![1, 0, 0, 0, 0, 0;
     L 1 0, 1, 0, 0, 0, 0;
     k20, L 2 1, 1, 0, 0, 0;
     k30, k31, L 3 2, 1, 0, 0;
     k40, k41, k42, k43, 1, 0;
     k50, k51, k52, k53, k54, 1]

private lemma imex6s3p_inv_eq_K :
    (1 - imex6s3pRepaired.P - imex6s3pRepaired.W)⁻¹ = imex6s3pK := by
  refine inv_eq_of_mul_eq_one ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [imex6s3pK, imex6s3pL, imex6s3pRepaired, imex6s3pPrinted, Matrix.mul_apply,
      Fin.sum_univ_six] <;> norm_num

private lemma imex6s3p_printed_inv_eq_K :
    (1 - imex6s3pPrinted.P - imex6s3pPrinted.W)⁻¹ = imex6s3pK := by
  change (1 - imex6s3pRepaired.P - imex6s3pRepaired.W)⁻¹ = _
  exact imex6s3p_inv_eq_K

/-- Printed `imex6s3pPrinted` violates order 3 by more than `2 / 5` (`bhat · (A *ᵥ c) +
bhat · cdot - 1/6 ≈ 0.4772` and `b · (c * c) + 2 (bdot · c) - 1/3 ≈ -0.4533`). -/
theorem imex6s3pPrinted_orderThreeMaxResidual_gt :
    (2 / 5 : ℝ) < imex6s3pPrinted.imexOrderThreeMaxResidual := by
  rw [IMEXMDRKMethod.imexOrderThreeMaxResidual_def]
  have hmem : imex6s3pPrinted.bhat ⬝ᵥ (imex6s3pPrinted.A *ᵥ imex6s3pPrinted.c) +
      imex6s3pPrinted.bhat ⬝ᵥ imex6s3pPrinted.cdot - 1 / 6 ∈
      imex6s3pPrinted.imexOrderTwoResiduals ++ imex6s3pPrinted.imexOrderThreeCubicResiduals := by
    rw [List.mem_append, IMEXMDRKMethod.imexOrderThreeCubicResiduals_def]
    right; simp
  refine lt_of_lt_of_le ?_ (foldr_max_abs_ge_mem hmem)
  rw [IMEXMDRKMethod.bhat_def, IMEXMDRKMethod.c_def, IMEXMDRKMethod.cdot_def,
    IMEXMDRKMethod.A_def, IMEXMDRKMethod.Ahat_def, IMEXMDRKMethod.Adot_def,
    imex6s3p_printed_inv_eq_K]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, smul_eq_mul, Pi.one_apply, lastIdx_succ]
  simp [imex6s3pK, imex6s3pL, imex6s3pPrinted, imex6s3pRepaired, Fin.sum_univ_six]
  norm_num

/-- Repaired `imex6s3pRepaired` satisfies all 20 coupled order-3 conditions within `10⁻¹³`. -/
theorem imex6s3pRepaired_orderThreeMaxResidual_lt :
    imex6s3pRepaired.imexOrderThreeMaxResidual < 1e-13 := by
  rw [IMEXMDRKMethod.imexOrderThreeMaxResidual_def]
  refine foldr_max_abs_lt_of_forall (by norm_num) fun x hx ↦ ?_
  rw [List.mem_append, IMEXMDRKMethod.imexOrderTwoResiduals_def,
    IMEXMDRKMethod.imexOrderThreeCubicResiduals_def] at hx
  rcases hx with hx2 | hx3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [IMEXMDRKMethod.b_def, IMEXMDRKMethod.bhat_def, IMEXMDRKMethod.bdot_def,
        IMEXMDRKMethod.c_def, IMEXMDRKMethod.chat_def, IMEXMDRKMethod.A_def,
        IMEXMDRKMethod.Ahat_def, IMEXMDRKMethod.Adot_def, imex6s3p_inv_eq_K]
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Pi.one_apply, lastIdx_succ]
      simp [imex6s3pK, imex6s3pL, imex6s3pRepaired, imex6s3pPrinted, Fin.sum_univ_six]
      norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3
    rcases hx3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    · simp only [IMEXMDRKMethod.b_def, IMEXMDRKMethod.bhat_def, IMEXMDRKMethod.bdot_def,
        IMEXMDRKMethod.c_def, IMEXMDRKMethod.chat_def, IMEXMDRKMethod.cdot_def,
        IMEXMDRKMethod.A_def, IMEXMDRKMethod.Ahat_def, IMEXMDRKMethod.Adot_def, imex6s3p_inv_eq_K]
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Pi.one_apply, Pi.mul_apply, lastIdx_succ]
      simp [imex6s3pK, imex6s3pL, imex6s3pRepaired, imex6s3pPrinted, Fin.sum_univ_six]
      norm_num

end IMEXMDRKExamples

/-! ### Part 4: IMEX-GLM SSP Theory and Embedding (Section 5) -/

section IMEXGLMSSPTheory

/-- Canonical embedding of an `s`-stage IMEX-MDRK method into `IMEXGLMMethod 1 s`. -/
def IMEXMDRKMethod.toIMEXGLM {s : ℕ} [NeZero s] (M : IMEXMDRKMethod s) : IMEXGLMMethod 1 s where
  r := M.r
  R := Matrix.of fun i _ ↦ M.rVec i
  P := M.P
  W := M.W
  PW_strictLower := M.PW_strictLower
  d := M.d
  ddot := M.ddot
  Gamma := 0
  Q := fun j ↦ if j = lastIdx s then 1 else 0
  V := 0

/-- `M.toIMEXGLM` has valid sign coefficients iff `M` has valid sign coefficients. -/
theorem IMEXMDRKMethod.toIMEXGLM_isValidCoeffs {s : ℕ} [NeZero s] (M : IMEXMDRKMethod s) :
    M.toIMEXGLM.isValidCoeffs ↔ M.isValidCoeffs := by
  rw [IMEXGLMMethod.isValidCoeffs_iff, IMEXMDRKMethod.isValidCoeffs_iff]
  simp only [IMEXMDRKMethod.toIMEXGLM, Matrix.of_apply, Pi.zero_apply, le_refl, implies_true,
    and_true]
  refine ⟨fun ⟨hr, hR, hP, hW, hd, hddot, _⟩ ↦ ⟨hr, fun i ↦ hR i 0, hP, hW, hd, hddot⟩,
    fun ⟨hr, hrVec, hP, hW, hd, hddot⟩ ↦ ⟨hr, fun i _ ↦ hrVec i, hP, hW, hd, hddot,
      ⟨trivial, fun j ↦ by split_ifs <;> norm_num⟩⟩⟩

/-- `M.toIMEXGLM` automatically satisfies preconsistency row sums (`hasConsistentRows`). -/
theorem IMEXMDRKMethod.toIMEXGLM_hasConsistentRows {s : ℕ} [NeZero s] (M : IMEXMDRKMethod s) :
    M.toIMEXGLM.hasConsistentRows := by
  rw [IMEXGLMMethod.hasConsistentRows_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [IMEXMDRKMethod.toIMEXGLM, Fin.sum_univ_one, Matrix.of_apply,
      IMEXMDRKMethod.rVec_apply, Finset.sum_add_distrib]
    ring
  · simp [IMEXMDRKMethod.toIMEXGLM]

/-- Stage solutions of `M.toIMEXGLM` coincide with stage solutions of `M`. -/
theorem IMEXMDRKMethod.toIMEXGLM_isStageSolution {s : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : IMEXMDRKMethod s) (Fex Fim Fimdot : E → E) (dt : ℝ) (u0 : E)
    (y : Fin s → E) (u1 : E) :
    M.toIMEXGLM.IsStageSolution Fex Fim Fimdot dt (fun _ ↦ u0) y u1 ↔
      M.IsStageSolution Fex Fim Fimdot dt u0 y u1 := by
  rw [IMEXGLMMethod.isStageSolution_iff, IMEXMDRKMethod.isStageSolution_iff]
  simp [IMEXMDRKMethod.toIMEXGLM]

/-- Counterexample showing `isValidCoeffs` alone without row-sum consistency (`hasConsistentRows`)
does not prevent norm growth on a 1-step 1-stage IMEX-GLM even when `Fex = Fim = Fimdot = 0`. -/
theorem imex_glm_counterexample_inconsistent_rows :
    ∃ (M : IMEXGLMMethod 1 1) (J : ℝ → ℝ) (Fex Fim Fimdot : ℝ → ℝ) (dt dtFE : ℝ)
      (U : Fin 1 → ℝ) (Y : Fin 1 → ℝ) (u1 : ℝ),
      ConvexOn ℝ Set.univ J ∧ 0 < dtFE ∧ dt ≤ M.r * dtFE ∧ 0 ≤ dt ∧
      M.isValidCoeffs ∧ ¬ M.hasConsistentRows ∧
      SatisfiesForwardEuler J Fex dtFE ∧ SatisfiesBackwardEuler J Fim ∧
      SatisfiesImplicitNegDeriv J Fimdot ∧
      M.IsStageSolution Fex Fim Fimdot dt U Y u1 ∧ J (U 0) < J u1 := by
  let M : IMEXGLMMethod 1 1 :=
    { r := 1, R := !![2], P := 0, W := 0, PW_strictLower := fun _ _ _ ↦ ⟨rfl, rfl⟩,
      d := 0, ddot := 0, Gamma := ![2], Q := 0, V := 0 }
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  have hstab := zero_satisfies_all_stability abs (1 : ℝ)
  refine ⟨M, abs, 0, 0, 0, 1, 1, ![1], ![2], 2, hconv, zero_lt_one, by norm_num [M],
    zero_le_one, ?_, ?_, hstab.1, hstab.2.2.2.2.2.2, hstab.2.2.2.2.2.1, ?_, by norm_num⟩
  · rw [IMEXGLMMethod.isValidCoeffs_iff]
    refine ⟨by norm_num [M], fun i l ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun l ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · fin_cases i; fin_cases l; norm_num [M]
    · fin_cases l; norm_num [M]
  · rw [IMEXGLMMethod.hasConsistentRows_iff]
    intro h; have h0 := h.1 0; simp [M] at h0
  · rw [IMEXGLMMethod.isStageSolution_iff]
    refine ⟨fun i ↦ ?_, ?_⟩ <;> simp [M]

/-- Witness showing that the tacit continuity hypothesis on `Fim, Fimdot` in Theorem 6 cannot be
dropped: discontinuous operators `counterFim` and `counterFimdot` satisfy `isValidCoeffs`,
`hasConsistentRows`, and separate `SatisfiesBackwardEuler` and `SatisfiesImplicitNegDeriv` on
`(ℝ × ℝ, maxAbsPair)` yet allow norm growth. -/
theorem imex_glm_counterexample_combined_implicit :
    ∃ (M : IMEXGLMMethod 1 1) (J : (ℝ × ℝ) → ℝ) (Fex Fim Fimdot : (ℝ × ℝ) → (ℝ × ℝ))
      (dt dtFE : ℝ) (U : Fin 1 → ℝ × ℝ) (Y : Fin 1 → ℝ × ℝ) (u1 : ℝ × ℝ),
      ConvexOn ℝ Set.univ J ∧ 0 < dtFE ∧ dt ≤ M.r * dtFE ∧ 0 ≤ dt ∧
      M.isValidCoeffs ∧ M.hasConsistentRows ∧
      SatisfiesForwardEuler J Fex dtFE ∧ SatisfiesBackwardEuler J Fim ∧
      SatisfiesImplicitNegDeriv J Fimdot ∧
      ¬ Continuous Fim ∧ ¬ Continuous Fimdot ∧
      M.IsStageSolution Fex Fim Fimdot dt U Y u1 ∧ J (U 0) < J u1 := by
  let M := imexSSPCounterexampleMethod.toIMEXGLM
  let u0 : ℝ × ℝ := (1 / 10, 1 / 10)
  let u1 : ℝ × ℝ := (1, 1)
  refine ⟨M, maxAbsPair, 0, counterFim, counterFimdot, 1, 1, fun _ ↦ u0, fun _ ↦ u1, u1,
    convexOn_maxAbsPair, zero_lt_one, by norm_num [M, IMEXMDRKMethod.toIMEXGLM,
      imexSSPCounterexampleMethod], zero_le_one,
    (imexSSPCounterexampleMethod.toIMEXGLM_isValidCoeffs).mpr
      imexSSP_counterexample_method_isValid,
    imexSSPCounterexampleMethod.toIMEXGLM_hasConsistentRows,
    (zero_satisfies_all_stability _ _).1,
    satisfiesBackwardEuler_counterFim, satisfiesImplicitNegDeriv_counterFimdot,
    fun h ↦ counterFim_not_continuousAt h.continuousAt,
    fun h ↦ counterFimdot_not_continuousAt h.continuousAt, ?_, ?_⟩
  · rw [IMEXMDRKMethod.toIMEXGLM_isStageSolution, IMEXMDRKMethod.isStageSolution_iff]
    refine ⟨fun i ↦ ?_, rfl⟩
    fin_cases i
    simp only [imexSSPCounterexampleMethod, IMEXMDRKMethod.rVec_apply, Matrix.zero_apply,
      add_zero, Finset.sum_const_zero, sub_zero, one_smul, Pi.zero_apply, smul_zero, zero_smul,
      one_mul, one_pow]
    ext
    · simp [counterFim, counterFimdot, u0, u1]; norm_num
    · simp [counterFim, counterFimdot, u0, u1]
  · norm_num [maxAbsPair_def, u0, u1]

private lemma imex_glm_ssp_of_combined_implicit {k s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : IMEXGLMMethod k s} {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim Fimdot : E → E} {dt dtFE : ℝ} {U : Fin k → E} {Y : Fin s → E} {u1 : E}
    (hValid : M.isValidCoeffs) (hRows : M.hasConsistentRows)
    (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hComb : ∀ (i : Fin s) (u v : E),
      v = u + (dt * M.d i) • Fim v + (dt ^ 2 * M.ddot i) • Fimdot v → J v ≤ J u)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt U Y u1)
    {Mmax : ℝ} (hU : ∀ l : Fin k, J (U l) ≤ Mmax) :
    (∀ i : Fin s, J (Y i) ≤ Mmax) ∧ J u1 ≤ Mmax := by
  rw [IMEXGLMMethod.isValidCoeffs_iff] at hValid
  obtain ⟨hr, hR, hP, hW, _, _, hGamma, hQ, hV⟩ := hValid
  rw [IMEXGLMMethod.hasConsistentRows_iff] at hRows
  rw [IMEXGLMMethod.isStageSolution_iff] at hSol
  rw [satisfiesForwardEuler_iff] at hFE
  have hFE_mem : dt / M.r ∈ Set.Icc 0 dtFE :=
    ⟨div_nonneg hdt_nonneg hr.le, (div_le_iff₀ hr).2 (by linarith)⟩
  let F : Fin s → E := fun j ↦ Y j + (dt / M.r) • Fex (Y j)
  have hstage : ∀ n : ℕ, ∀ hn : n < s, J (Y ⟨n, hn⟩) ≤ Mmax := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let i : Fin s := ⟨n, hn⟩
      let Slt : Finset (Fin s) := Finset.univ.filter (· < i)
      let S1 : Finset (Fin k ⊕ Fin s) := Finset.univ.disjSum Slt
      let a : Fin k ⊕ Fin s → ℝ := Sum.elim (M.R i) (M.P i)
      let x : Fin k ⊕ Fin s → E := Sum.elim U Y
      have ha : ∀ t ∈ S1, 0 ≤ a t := by
        rintro (l | j) _
        · exact hR i l
        · exact hP i j
      have hsum : ∑ t ∈ S1, a t + ∑ j ∈ Slt, M.W i j = 1 := by
        rw [Finset.sum_disjSum]
        dsimp [a]
        rw [← sum_strictLower_eq_filter_lt i (M.P i) (fun j hj ↦ (M.PW_strictLower i j hj).1),
          ← sum_strictLower_eq_filter_lt i (M.W i) (fun j hj ↦ (M.PW_strictLower i j hj).2)]
        exact hRows.1 i
      have hx_le : ∀ t ∈ S1, J (x t) ≤ Mmax := by
        rintro (l | j) ht
        · exact hU l
        · have hj : j ∈ Slt := (Finset.mem_disjSum.mp ht).elim
            (fun ⟨_, _, h2⟩ ↦ nomatch h2) (fun ⟨_, h1, h2⟩ ↦ Sum.inr.inj h2 ▸ h1)
          exact ih j.1 (Finset.mem_filter.mp hj).2 j.2
      have hz_le : ∀ j ∈ Slt, J (F j) ≤ Mmax := fun j hj ↦
        (hFE (dt / M.r) hFE_mem (Y j)).trans (ih j.1 (Finset.mem_filter.mp hj).2 j.2)
      let y_ex : E := (∑ t ∈ S1, a t • x t) + ∑ j ∈ Slt, M.W i j • F j
      have hy_ex_eq : y_ex = (∑ l : Fin k, M.R i l • U l) + (∑ j : Fin s, M.P i j • Y j) +
          ∑ j : Fin s, M.W i j • F j := by
        dsimp [y_ex]
        rw [Finset.sum_disjSum]
        dsimp [a, x]
        rw [← sum_strictLower_eq_filter_lt i (fun j ↦ M.P i j • Y j)
          (fun j hj ↦ by rw [(M.PW_strictLower i j hj).1, zero_smul]),
          ← sum_strictLower_eq_filter_lt i (fun j ↦ M.W i j • F j)
          (fun j hj ↦ by rw [(M.PW_strictLower i j hj).2, zero_smul])]
      have hy_eq_comb :
          Y i = y_ex + (dt * M.d i) • Fim (Y i) + (dt ^ 2 * M.ddot i) • Fimdot (Y i) := by
        rw [hy_ex_eq]; simpa only [F, add_assoc] using hSol.1 i
      exact (hComb i y_ex (Y i) hy_eq_comb).trans
        (convex_finset_two_sum_le hJ S1 Slt a x (M.W i) F Mmax ha (fun j _ ↦ hW i j) hsum
          hx_le hz_le)
  have hY : ∀ i : Fin s, J (Y i) ≤ Mmax := fun i ↦ hstage i.1 i.2
  refine ⟨hY, ?_⟩
  let Sread : Finset (Fin k ⊕ Fin s) := Finset.univ.disjSum Finset.univ
  have hu1_eq : u1 = (∑ t ∈ Sread, Sum.elim M.Gamma M.Q t • Sum.elim U Y t) +
      ∑ j ∈ Finset.univ, M.V j • F j := by
    rw [hSol.2, Finset.sum_disjSum]; rfl
  rw [hu1_eq]
  refine convex_finset_two_sum_le hJ Sread Finset.univ (Sum.elim M.Gamma M.Q) (Sum.elim U Y)
    M.V F Mmax ?_ (fun j _ ↦ hV j) (by rw [Finset.sum_disjSum]; exact hRows.2) ?_
    (fun j _ ↦ (hFE (dt / M.r) hFE_mem (Y j)).trans (hY j))
  · rintro (l | j) _
    · exact hGamma l
    · exact hQ j
  · rintro (l | j) _
    · exact hU l
    · exact hY j

/-- **Theorem 6 (Repaired with `hasConsistentRows`)**: for any finite-dimensional real normed
space `E`, convex functional `J : E → ℝ`, explicit operator `Fex` satisfying
`SatisfiesForwardEuler`, and continuous implicit operators `Fim, Fimdot : E → E` satisfying
`SatisfiesBackwardEuler J Fim` and `SatisfiesImplicitNegDeriv J Fimdot`, every valid row-consistent
`k`-step `s`-stage IMEX-GLM (`M.isValidCoeffs`, `M.hasConsistentRows`) preserves any common bound
`Mmax` on the prior steps `U l` across all stages `Y i` and the next step `u1` for
`0 ≤ dt ≤ M.r * dtFE`. -/
theorem imex_glm_ssp_repaired {k s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : IMEXGLMMethod k s} {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim Fimdot : E → E} (hFim : Continuous Fim) (hFimdot : Continuous Fimdot)
    {dt dtFE : ℝ} {U : Fin k → E} {Y : Fin s → E} {u1 : E}
    (hValid : M.isValidCoeffs) (hRows : M.hasConsistentRows)
    (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hBE : SatisfiesBackwardEuler J Fim) (hND : SatisfiesImplicitNegDeriv J Fimdot)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt U Y u1)
    {Mmax : ℝ} (hU : ∀ l : Fin k, J (U l) ≤ Mmax) :
    (∀ i : Fin s, J (Y i) ≤ Mmax) ∧ J u1 ≤ Mmax := by
  refine imex_glm_ssp_of_combined_implicit hJ hValid hRows hFE hdt_nonneg hdt_le ?_ hSol hU
  rw [IMEXGLMMethod.isValidCoeffs_iff] at hValid
  obtain ⟨_, _, _, _, hd, hddot, _, _, _⟩ := hValid
  intro i u v hv
  refine combined_implicit_step_le hJ hFim hFimdot hBE hND
    (mul_nonneg hdt_nonneg (hd i))
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hddot i))) ?_
  simpa only [neg_neg] using hv

/-- **Theorem 6 (Maximum-norm form, `k ≥ 1`)**: strong stability `J u1 ≤ max_{l} J (U l)` for
`k`-step `s`-stage IMEX-GLMs with `isValidCoeffs`, `hasConsistentRows`, and continuous operators
`Fim, Fimdot` on finite-dimensional `E`. -/
theorem imex_glm_ssp_repaired_fin {k s : ℕ} [NeZero k] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : IMEXGLMMethod k s} {J : E → ℝ}
    (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim Fimdot : E → E} (hFim : Continuous Fim) (hFimdot : Continuous Fimdot)
    {dt dtFE : ℝ} {U : Fin k → E} {Y : Fin s → E} {u1 : E}
    (hValid : M.isValidCoeffs) (hRows : M.hasConsistentRows)
    (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hBE : SatisfiesBackwardEuler J Fim) (hND : SatisfiesImplicitNegDeriv J Fimdot)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    (hSol : M.IsStageSolution Fex Fim Fimdot dt U Y u1) :
    J u1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ J (U l)) :=
  (imex_glm_ssp_repaired hJ hFim hFimdot hValid hRows hFE hBE hND hdt_nonneg hdt_le hSol
    (fun l ↦ Finset.le_sup' (fun m ↦ J (U m)) (Finset.mem_univ l))).2

/-- When `Fimdot = fun x ↦ (-c) • Fim x` with `0 ≤ c` (including BGK relaxation with `c = 1/ε`),
`SatisfiesBackwardEuler J Fim` alone implies strong stability for row-consistent IMEX-GLMs in
arbitrary real vector spaces without continuity or finite-dimensionality assumptions. -/
theorem imex_glm_ssp_of_linear_implicit_deriv {k s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : IMEXGLMMethod k s} {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {Fex Fim : E → E} {c dt dtFE : ℝ} (hc : 0 ≤ c) (hValid : M.isValidCoeffs)
    (hRows : M.hasConsistentRows) (hFE : SatisfiesForwardEuler J Fex dtFE)
    (hBE : SatisfiesBackwardEuler J Fim) (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ M.r * dtFE)
    {U : Fin k → E} {Y : Fin s → E} {u1 : E}
    (hSol : M.IsStageSolution Fex Fim (fun x ↦ (-c) • Fim x) dt U Y u1)
    {Mmax : ℝ} (hU : ∀ l : Fin k, J (U l) ≤ Mmax) :
    (∀ i : Fin s, J (Y i) ≤ Mmax) ∧ J u1 ≤ Mmax := by
  refine imex_glm_ssp_of_combined_implicit hJ hValid hRows hFE hdt_nonneg hdt_le ?_ hSol hU
  rw [IMEXGLMMethod.isValidCoeffs_iff] at hValid
  obtain ⟨_, _, _, _, hd, hddot, _, _, _⟩ := hValid
  intro i u v hv
  let α : ℝ := dt * M.d i + dt ^ 2 * (-M.ddot i) * c
  have hα_nonneg : 0 ≤ α := by
    have h1 : 0 ≤ dt * M.d i := mul_nonneg hdt_nonneg (hd i)
    have h2 : 0 ≤ dt ^ 2 * (-M.ddot i) * c := by
      have : 0 ≤ -M.ddot i := neg_nonneg.mpr (hddot i); positivity
    linarith
  have hv_eq : v = u + α • Fim v := by
    calc v = u + (dt * M.d i) • Fim v + (dt ^ 2 * M.ddot i) • ((-c) • Fim v) := hv
      _ = u + α • Fim v := by rw [smul_smul, add_assoc, ← add_smul]; congr 2; dsimp [α]; ring
  rcases eq_or_lt_of_le hα_nonneg with h0 | hpos
  · rw [← h0, zero_smul, add_zero] at hv_eq; rw [hv_eq]
  · exact satisfiesBackwardEuler_iff.mp hBE α hpos u v hv_eq

/-- Non-vacuity stage-solvability for BGK relaxation `Fim = bgkIm ε M_eq` and
`Fimdot(u) = -(1 / ε) • bgkIm ε M_eq u`: any valid `IMEXGLMMethod k s` admits explicit
closed-form stage solutions for arbitrary `Fex`, `ε > 0`, and `dt ≥ 0`. -/
theorem IMEXGLMMethod.exists_isStageSolution_bgkIm {k s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : IMEXGLMMethod k s) (hValid : M.isValidCoeffs)
    (Fex : E → E) {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (M_eq : E) (U : Fin k → E) :
    ∃ (Y : Fin s → E) (u1 : E),
      M.IsStageSolution Fex (bgkIm ε M_eq) (fun u : E ↦ -(1 / ε) • bgkIm ε M_eq u)
        dt U Y u1 := by
  rw [IMEXGLMMethod.isValidCoeffs_iff] at hValid
  obtain ⟨hr, _, _, _, hd, hddot, _, _, _⟩ := hValid
  classical
  let α : Fin s → ℝ := fun i ↦ dt * M.d i - dt ^ 2 * M.ddot i / ε
  let stageFn : ℕ → E := Nat.strongRec fun n prev ↦
    if hn : n < s then
      let i : Fin s := ⟨n, hn⟩
      let yprev : Fin s → E := fun j ↦ if hj : j.1 < n then prev j.1 hj else 0
      let rhs : E := (∑ l : Fin k, M.R i l • U l) + (∑ j : Fin s, M.P i j • yprev j) +
        ∑ j : Fin s, M.W i j • (yprev j + (dt / M.r) • Fex (yprev j))
      (1 / (1 + α i / ε)) • (rhs + (α i / ε) • M_eq)
    else 0
  have hstage_eq : ∀ (n : ℕ) (hn : n < s),
      let i : Fin s := ⟨n, hn⟩
      let yprev : Fin s → E := fun j ↦ if j.1 < n then stageFn j.1 else 0
      let rhs : E := (∑ l : Fin k, M.R i l • U l) + (∑ j : Fin s, M.P i j • yprev j) +
        ∑ j : Fin s, M.W i j • (yprev j + (dt / M.r) • Fex (yprev j))
      stageFn n = (1 / (1 + α i / ε)) • (rhs + (α i / ε) • M_eq) := fun n hn ↦ by
    dsimp only [stageFn]
    rw [Nat.strongRec_eq]
    exact dite_eq_left hn
  let Y : Fin s → E := fun i ↦ stageFn i.1
  let u1 : E := (∑ l : Fin k, M.Gamma l • U l) + (∑ j : Fin s, M.Q j • Y j) +
    ∑ j : Fin s, M.V j • (Y j + (dt / M.r) • Fex (Y j))
  refine ⟨Y, u1, ?_⟩
  rw [IMEXGLMMethod.isStageSolution_iff]
  refine ⟨fun i ↦ ?_, rfl⟩
  have hα : 0 ≤ α i := by
    have h1 : 0 ≤ dt * M.d i := mul_nonneg hdt (hd i)
    have h2 : 0 ≤ -(dt ^ 2 * M.ddot i / ε) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hddot i)) hε.le)
    dsimp [α]; linarith
  have hden : 0 < 1 + α i / ε := by positivity
  have hPsum : ∑ j : Fin s, M.P i j • (if j.1 < i.1 then stageFn j.1 else 0) =
      ∑ j : Fin s, M.P i j • Y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, Y]
    · rw [(M.PW_strictLower i j (Fin.le_def.mpr (not_lt.mp hj))).1, zero_smul, zero_smul]
  have hWsum : ∑ j : Fin s, M.W i j • ((if j.1 < i.1 then stageFn j.1 else 0) +
        (dt / M.r) • Fex (if j.1 < i.1 then stageFn j.1 else 0)) =
      ∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, Y]
    · rw [(M.PW_strictLower i j (Fin.le_def.mpr (not_lt.mp hj))).2, zero_smul, zero_smul]
  let rhs0 : E := (∑ l : Fin k, M.R i l • U l) + (∑ j : Fin s, M.P i j • Y j) +
    ∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j))
  have hyi : (1 + α i / ε) • Y i = rhs0 + (α i / ε) • M_eq := by
    dsimp [Y]
    rw [hstage_eq i.1 i.2, smul_smul, mul_one_div_cancel hden.ne', one_smul]
    dsimp [rhs0]; rw [hPsum, hWsum]
  have hy_expand : (1 + α i / ε) • Y i - (α i / ε) • M_eq =
      Y i - (dt * M.d i) • bgkIm ε M_eq (Y i) -
        (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (Y i)) := by
    rw [bgkIm_def]
    have h1 : α i / ε = dt * M.d i * (1 / ε) + dt ^ 2 * M.ddot i * (-(1 / ε) * (1 / ε)) := by
      dsimp [α]; ring
    rw [h1]
    module
  have hsub : (1 + α i / ε) • Y i - (α i / ε) • M_eq = rhs0 := sub_eq_of_eq_add hyi
  rw [hy_expand] at hsub
  have hsub2 : Y i - (dt * M.d i) • bgkIm ε M_eq (Y i) =
      rhs0 + (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (Y i)) := eq_add_of_sub_eq hsub
  calc Y i = rhs0 + (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (Y i)) +
        (dt * M.d i) • bgkIm ε M_eq (Y i) := eq_add_of_sub_eq hsub2
    _ = (∑ l : Fin k, M.R i l • U l) + (∑ j : Fin s, M.P i j • Y j) +
        ∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j)) +
        (dt * M.d i) • bgkIm ε M_eq (Y i) +
        (dt ^ 2 * M.ddot i) • (-(1 / ε) • bgkIm ε M_eq (Y i)) := by
        dsimp [rhs0]; abel

end IMEXGLMSSPTheory

end Papers.arxiv_2412_15142
