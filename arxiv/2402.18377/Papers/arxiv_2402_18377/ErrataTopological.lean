module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v2), https://arxiv.org/abs/2402.18377v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import Papers.arxiv_2402_18377.Basics
public import Papers.arxiv_2402_18377.ErrataHelpers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Topological Error, Multistable Basins, and Disconnected Basin Counterexamples

This module formalizes three `sorry`-free counterexamples on canonical carriers for
`arXiv:2402.18377v2` under standard Lean axioms:

1. **Zero maximal Lyapunov exponent (`lyapunovExponent_planarRotationFlow_eq_zero`,
   `topologicalError_planarRotationFlow_closedBall_eq_one`, Section 3.2 Eq. (10))**: On periodic
   or neutral circular flows such as `planarRotationFlow` (harmonic-oscillator center or limit
   cycle tangent direction), the maximal Lyapunov exponent is $\lambda_n = 0$, so the relative
   error $|\lambda_n - \lambda_n^R| / |\lambda_n|$ is undefined and its cleared-denominator form
   $|\lambda_n - \lambda_n^R| < \varepsilon_\lambda |\lambda_n|$ fails even for $\varphi_R =
   \varphi$, yielding $\mathcal{E}_{\mathrm{top}}^U(\varphi) = 1$.
2. **Topological error ball-exclusion and inequality in multistable systems
   (`bistable_multistable_topologicalError_counterexample`, Section 3.2 & Appendix E.1)**: For the
   bistable 1D flow $\dot{x} = x - 100x^3$ on $M = [-2, 2]$ with attractors $\{-1/10\}$ and
   $\{1/10\}$, a monostable reconstruction converging to $\{1/10\}$ achieves
   $\mathcal{E}_{\mathrm{top}}^M = 0$ at $\varepsilon_{d_H} = 2/5$ even though $S \neq \emptyset$
   and $B_0 \not\subseteq \bigcup_{y \in S} D_{\varepsilon_{d_H}}(y)$; at $\varepsilon_{d_H} =
   1/10$ with reconstruction converging to $\{1/2\}$, $\mathcal{E}_{\mathrm{top}}^M = 1 >
   \mathrm{vol}(B_0)/\mathrm{vol}(M)$.
3. **Disconnected basins in Theorem 4.2 (`disconnected_multistable_id_flow_basin_diff_empty`,
   Appendix E.3)**: For `Flow.id` on $M = [-2, -1] \cup [1, 2]$, the system is multistable and not
   topologically transitive on $B(A_1) = [1, 2]$, yet $B(A_1) \setminus A_1 = \emptyset$, showing
   connectedness is needed in Appendix E.3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

section Counterexample1

/-- **Counterexample 1 (Section 3.2, Eq. (10))**: Every Lyapunov exponent of `planarRotationFlow`
vanishes identically. -/
theorem lyapunovExponent_planarRotationFlow_eq_zero (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    lyapunovExponent planarRotationFlow x i = 0 := by
  refine lyapunovExponent_eq_of_tendsto ?_
  have h0 :
      (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt planarRotationFlow t x i)) = fun _ ↦ 0 := by
    ext t; rw [singularValuesAt_planarRotationFlow, Real.log_one, mul_zero]
  rw [h0]; exact tendsto_const_nhds

/-- **Counterexample 1 (Section 3.2, Eq. (10))**: When $\lambda_n = 0$, the strict inequality
$|\lambda_n - \lambda_n^R| < \varepsilon_\lambda |\lambda_n|$ fails even on the diagonal
$\varphi_R = \varphi$, forcing `topologicalError` to equal `1` on every domain $U$. -/
theorem topologicalError_planarRotationFlow_self_eq_one (epsLam epsDist : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 2))) :
    topologicalError planarRotationFlow planarRotationFlow epsLam epsDist U = 1 := by
  have hind : ∀ x : EuclideanSpace ℝ (Fin 2),
      topologicalAgreeIndicator planarRotationFlow planarRotationFlow epsLam epsDist x = 0 := by
    intro x; rw [topologicalAgreeIndicator_eq_zero_iff]
    rintro ⟨_, hmax, _⟩
    have hlt := hmax (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    dsimp only at hlt
    rw [lyapunovExponent_planarRotationFlow_eq_zero, sub_self, abs_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  rw [topologicalError_def]; simp_rw [hind]; simp

/-- Specialization of Counterexample 1 to the compact forward-invariant unit closed ball in
$\mathbb{R}^2$ (which has strictly positive finite Lebesgue measure). -/
theorem topologicalError_planarRotationFlow_closedBall_eq_one (epsLam epsDist : ℝ) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsCompact U ∧
      (∀ t : ℝ, ∀ x ∈ U, planarRotationFlow t x ∈ U) ∧
      0 < volume.real U ∧
      topologicalError planarRotationFlow planarRotationFlow epsLam epsDist U = 1 := by
  intro U
  have hinv : ∀ t : ℝ, ∀ x ∈ U, planarRotationFlow t x ∈ U := by
    intro t x hx
    simp only [U, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs] at hx ⊢
    rw [planarRotation_sq_sum]; exact hx
  have hvol : 0 < volume.real U := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩
  exact ⟨isCompact_closedBall 0 1, hinv, hvol,
    topologicalError_planarRotationFlow_self_eq_one epsLam epsDist U⟩

end Counterexample1

section Counterexample2

private def bistableVF (z : ℝ) : ℝ := ⇑bump45 z * (z - 100 * z ^ 3)

private lemma contDiff_bistableVF : ContDiff ℝ 1 bistableVF :=
  contDiff_bump45_mul (contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 3)))

private lemma bdd_bistableVF : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |bistableVF z| ≤ M :=
  bdd_bump45_mul (continuous_id.sub (continuous_const.mul (continuous_id.pow 3)))

/-- Smoothly cut-off bistable 1D flow on `EuclideanSpace ℝ (Fin 1)` for $\dot{x} = x - 100 x^3$,
with stable equilibria at $\pm 1/10$ and unstable equilibrium at $0$. -/
def bistableFlow : Flow ℝ (EuclideanSpace ℝ (Fin 1)) :=
  oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF

private lemma bistableFlow_def :
    bistableFlow = oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF :=
  rfl

private def singleSinkVF (a : ℝ) (z : ℝ) : ℝ := ⇑bump45 z * (-2 * (z - a))

private lemma contDiff_singleSinkVF (a : ℝ) : ContDiff ℝ 1 (singleSinkVF a) :=
  contDiff_bump45_mul (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma bdd_singleSinkVF (a : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |singleSinkVF a z| ≤ M :=
  bdd_bump45_mul (continuous_const.mul (continuous_id.sub continuous_const))

/-- Smoothly cut-off single-attractor 1D flow on `EuclideanSpace ℝ (Fin 1)` for
$\dot{x} = -2(x - a)$, converging exponentially to $a \in (-2, 2)$ with rate $-2$. -/
def singleSinkFlow (a : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 1)) :=
  oneDimFlow (singleSinkVF a) (contDiff_singleSinkVF a) (bdd_singleSinkVF a)

private lemma singleSinkFlow_def (a : ℝ) :
    singleSinkFlow a = oneDimFlow (singleSinkVF a) (contDiff_singleSinkVF a) (bdd_singleSinkVF a) :=
  rfl

private lemma bistableVF_eq_of_abs_le {z : ℝ} (hz : |z| ≤ 4) :
    bistableVF z = z - 100 * z ^ 3 := by
  simp [bistableVF, bump_one_of_abs_le bump45 (by simpa [bump45_rIn] using hz)]

private lemma singleSinkVF_eq_of_abs_le (a : ℝ) {z : ℝ} (hz : |z| ≤ 4) :
    singleSinkVF a z = -2 * (z - a) := by
  simp [singleSinkVF, bump_one_of_abs_le bump45 (by simpa [bump45_rIn] using hz)]

private lemma hasDerivAt_bistableVF_of_abs_lt {z : ℝ} (hz : |z| < 4) :
    HasDerivAt bistableVF (1 - 300 * z ^ 2) z := by
  have hev : (fun r ↦ r - 100 * r ^ 3) =ᶠ[𝓝 z] bistableVF := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with r hr
    exact (bistableVF_eq_of_abs_le hr.le).symm
  have hd : HasDerivAt (fun r : ℝ ↦ r - 100 * r ^ 3) (1 - 300 * z ^ 2) z := by
    convert (hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).const_mul 100) using 1; norm_num; ring
  exact hd.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_singleSinkVF_of_abs_lt (a : ℝ) {z : ℝ} (hz : |z| < 4) :
    HasDerivAt (singleSinkVF a) (-2) z := by
  have hev : (fun r ↦ -2 * (r - a)) =ᶠ[𝓝 z] singleSinkVF a := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with r hr
    exact (singleSinkVF_eq_of_abs_le a hr.le).symm
  have hd : HasDerivAt (fun r : ℝ ↦ -2 * (r - a)) (-2) z := by
    convert ((hasDerivAt_id' z).sub_const a).const_mul (-2) using 1; norm_num
  exact hd.congr_of_eventuallyEq hev.symm

private lemma bistable_pos_props {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 2) :
    (∀ t ≥ 0, bistableFlow t (mkVec1 z) 0 ∈ Ioc (0 : ℝ) 2) ∧
      bistableFlow.omegaLimitPt (mkVec1 z) = {mkVec1 (1 / 10)} ∧
      (z ≠ 1 / 10 → lyapunovExponent bistableFlow (mkVec1 z) ⟨0, by simp⟩ = -2) := by
  have hv_zero : bistableVF (1 / 10) = 0 := by
    rw [bistableVF_eq_of_abs_le (by norm_num)]; norm_num
  have hv_deriv : HasDerivAt bistableVF (-2) (1 / 10) := by
    convert hasDerivAt_bistableVF_of_abs_lt (z := 1 / 10) (by norm_num) using 1; norm_num
  have hv_pos_Ioo : ∀ w ∈ Ioo (0 : ℝ) (1 / 10), 0 < bistableVF w := by
    intro w hw
    rw [bistableVF_eq_of_abs_le (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
    have hfac : w - 100 * w ^ 3 = w * (1 - 10 * w) * (1 + 10 * w) := by ring
    rw [hfac]
    exact mul_pos (mul_pos hw.1 (by linarith [hw.2])) (by linarith [hw.1])
  have hv_neg_Ioc : ∀ w ∈ Ioc (1 / 10 : ℝ) 2, bistableVF w < 0 := by
    intro w hw
    rw [bistableVF_eq_of_abs_le (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
    have hfac : w - 100 * w ^ 3 = (-w) * (10 * w - 1) * (1 + 10 * w) := by ring
    rw [hfac]
    have h12 : 0 < w * (10 * w - 1) := mul_pos (by linarith [hw.1]) (by linarith [hw.1])
    linarith [mul_pos h12 (by linarith [hw.1] : 0 < 1 + 10 * w)]
  rw [bistableFlow_def]
  have hinv : ∀ t ≥ 0,
      oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 z) 0 ∈ Ioc (0 : ℝ) 2 := by
    rcases lt_trichotomy z (1 / 10) with hlt | rfl | hgt
    · intro t ht
      have hm := (oneDimFlow_tendsto_of_Ico contDiff_bistableVF bdd_bistableVF (a := z / 2)
        (ystar := 1 / 10) hv_zero (fun w hw ↦ hv_pos_Ioo w ⟨by linarith [hz.1, hw.1], hw.2⟩)
        ⟨by linarith [hz.1], hlt⟩).1 t ht
      exact ⟨by linarith [hz.1, hm.1], by linarith [hm.2, hz.2]⟩
    · intro t _
      rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero t, mkVec1_zero]
      norm_num
    · intro t ht
      have hm := (oneDimFlow_tendsto_of_Ioc contDiff_bistableVF bdd_bistableVF
        (ystar := 1 / 10) (b := 2) hv_zero hv_neg_Ioc ⟨hgt, hz.2⟩).1 t ht
      exact ⟨by linarith [hm.1], by linarith [hm.2, hz.2]⟩
  refine ⟨hinv, ?_, ?_⟩
  · by_cases hzeq : z = 1 / 10
    · subst hzeq
      refine omegaLimitPt_oneDimFlow_eq_singleton contDiff_bistableVF bdd_bistableVF
        (ystar := 1 / 10) ?_
      have hc : (fun t : ℝ ↦
          oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 (1 / 10)) 0) =
          fun _ ↦ 1 / 10 := by
        ext t
        rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero t, mkVec1_zero]
      rw [hc]; exact tendsto_const_nhds
    · exact (oneDimFlow_stable_eq_props contDiff_bistableVF bdd_bistableVF (a := z / 2)
        (ystar := 1 / 10) (b := 2) hv_zero
        (fun w hw ↦ hv_pos_Ioo w ⟨by linarith [hz.1, hw.1], hw.2⟩) hv_neg_Ioc
        (by norm_num : (-2 : ℝ) < 0) hv_deriv ⟨by linarith [hz.1], by linarith [hz.2]⟩ hzeq).1
  · intro hzeq
    exact (oneDimFlow_stable_eq_props contDiff_bistableVF bdd_bistableVF (a := z / 2)
      (ystar := 1 / 10) (b := 2) hv_zero
      (fun w hw ↦ hv_pos_Ioo w ⟨by linarith [hz.1, hw.1], hw.2⟩) hv_neg_Ioc
      (by norm_num : (-2 : ℝ) < 0) hv_deriv ⟨by linarith [hz.1], by linarith [hz.2]⟩ hzeq).2

private lemma bistable_neg_props {z : ℝ} (hz : z ∈ Ico (-2 : ℝ) 0) :
    (∀ t ≥ 0, bistableFlow t (mkVec1 z) 0 ∈ Ico (-2 : ℝ) 0) ∧
      bistableFlow.omegaLimitPt (mkVec1 z) = {mkVec1 (-1 / 10)} ∧
      (z ≠ -1 / 10 → lyapunovExponent bistableFlow (mkVec1 z) ⟨0, by simp⟩ = -2) := by
  have hv_zero : bistableVF (-1 / 10) = 0 := by
    rw [bistableVF_eq_of_abs_le (by norm_num)]; norm_num
  have hv_deriv : HasDerivAt bistableVF (-2) (-1 / 10) := by
    convert hasDerivAt_bistableVF_of_abs_lt (z := -1 / 10) (by norm_num) using 1; norm_num
  have hv_pos_Ico : ∀ u ∈ Ico (-2 : ℝ) (-1 / 10), 0 < bistableVF u := by
    intro u hu
    rw [bistableVF_eq_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
    have hfac : u - 100 * u ^ 3 = (-u) * (10 * (-u) - 1) * (1 + 10 * (-u)) := by ring
    rw [hfac]
    exact mul_pos (mul_pos (by linarith [hu.2]) (by linarith [hu.2])) (by linarith [hu.2])
  have hv_neg_Ioo : ∀ u ∈ Ioo (-1 / 10 : ℝ) 0, bistableVF u < 0 := by
    intro u hu
    rw [bistableVF_eq_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
    have hfac : u - 100 * u ^ 3 = u * (1 + 10 * u) * (1 - 10 * u) := by ring
    rw [hfac]
    have h12 : 0 < (1 + 10 * u) * (1 - 10 * u) :=
      mul_pos (by linarith [hu.1]) (by linarith [hu.2])
    nlinarith [hu.2]
  rw [bistableFlow_def]
  have hinv : ∀ t ≥ 0,
      oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 z) 0 ∈
        Ico (-2 : ℝ) 0 := by
    rcases lt_trichotomy z (-1 / 10) with hlt | rfl | hgt
    · intro t ht
      have hm := (oneDimFlow_tendsto_of_Ico contDiff_bistableVF bdd_bistableVF (a := -2)
        (ystar := -1 / 10) hv_zero hv_pos_Ico ⟨hz.1, hlt⟩).1 t ht
      exact ⟨by linarith [hz.1, hm.1], by linarith [hm.2]⟩
    · intro t _
      rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero t, mkVec1_zero]
      norm_num
    · intro t ht
      have hm := (oneDimFlow_tendsto_of_Ioc contDiff_bistableVF bdd_bistableVF (ystar := -1 / 10)
        (b := z / 2) hv_zero (fun u hu ↦ hv_neg_Ioo u ⟨hu.1, by linarith [hz.2, hu.2]⟩)
        ⟨hgt, by linarith [hz.2]⟩).1 t ht
      exact ⟨by linarith [hz.1, hm.1], by linarith [hm.2, hz.2]⟩
  refine ⟨hinv, ?_, ?_⟩
  · by_cases hzeq : z = -1 / 10
    · subst hzeq
      refine omegaLimitPt_oneDimFlow_eq_singleton contDiff_bistableVF bdd_bistableVF
        (ystar := -1 / 10) ?_
      have hc : (fun t : ℝ ↦
          oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 (-1 / 10)) 0) =
          fun _ ↦ -1 / 10 := by
        ext t
        rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero t, mkVec1_zero]
      rw [hc]; exact tendsto_const_nhds
    · exact (oneDimFlow_stable_eq_props contDiff_bistableVF bdd_bistableVF (a := -2)
        (ystar := -1 / 10) (b := z / 2) hv_zero hv_pos_Ico
        (fun u hu ↦ hv_neg_Ioo u ⟨hu.1, by linarith [hz.2, hu.2]⟩)
        (by norm_num : (-2 : ℝ) < 0) hv_deriv ⟨by linarith [hz.1], by linarith [hz.2]⟩ hzeq).1
  · intro hzeq
    exact (oneDimFlow_stable_eq_props contDiff_bistableVF bdd_bistableVF (a := -2)
      (ystar := -1 / 10) (b := z / 2) hv_zero hv_pos_Ico
      (fun u hu ↦ hv_neg_Ioo u ⟨hu.1, by linarith [hz.2, hu.2]⟩)
      (by norm_num : (-2 : ℝ) < 0) hv_deriv ⟨by linarith [hz.1], by linarith [hz.2]⟩ hzeq).2

private lemma singleSink_props {a z : ℝ} (ha : a ∈ Ioo (-2 : ℝ) 2)
    (hz : z ∈ Icc (-2 : ℝ) 2) :
    (∀ t ≥ 0, singleSinkFlow a t (mkVec1 z) 0 ∈ Icc (-2 : ℝ) 2) ∧
      (z ≠ a →
        (singleSinkFlow a).omegaLimitPt (mkVec1 z) = {mkVec1 a} ∧
          lyapunovExponent (singleSinkFlow a) (mkVec1 z) ⟨0, by simp⟩ = -2) := by
  have hv0 : singleSinkVF a a = 0 := by
    rw [singleSinkVF_eq_of_abs_le a (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩)]
    ring
  have hv_pos : ∀ w ∈ Ico (-3 : ℝ) a, 0 < singleSinkVF a w := fun w hw ↦ by
    rw [singleSinkVF_eq_of_abs_le a (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2, ha.2]⟩)]
    linarith [hw.2]
  have hv_neg : ∀ w ∈ Ioc a 3, singleSinkVF a w < 0 := fun w hw ↦ by
    rw [singleSinkVF_eq_of_abs_le a (abs_le.mpr ⟨by linarith [hw.1, ha.1], by linarith [hw.2]⟩)]
    linarith [hw.1]
  rw [singleSinkFlow_def]
  refine ⟨fun t ht ↦ ?_, fun hza ↦ ?_⟩
  · rcases lt_trichotomy z a with hlt | heq | hgt
    · have hm := (oneDimFlow_tendsto_of_Ico (contDiff_singleSinkVF a) (bdd_singleSinkVF a)
        hv0 hv_pos ⟨by linarith [hz.1], hlt⟩).1 t ht
      exact ⟨by linarith [hz.1, hm.1], by linarith [hm.2, ha.2]⟩
    · rw [heq, oneDimFlow_eq_self_of_zero (contDiff_singleSinkVF a) (bdd_singleSinkVF a) hv0 t,
        mkVec1_zero]
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · have hm := (oneDimFlow_tendsto_of_Ioc (contDiff_singleSinkVF a) (bdd_singleSinkVF a)
        hv0 hv_neg ⟨hgt, by linarith [hz.2]⟩).1 t ht
      exact ⟨by linarith [ha.1, hm.1], by linarith [hm.2, hz.2]⟩
  · exact oneDimFlow_stable_eq_props (contDiff_singleSinkVF a) (bdd_singleSinkVF a)
      (a := -3) (ystar := a) (b := 3) hv0 hv_pos hv_neg (by norm_num : (-2 : ℝ) < 0)
      (hasDerivAt_singleSinkVF_of_abs_lt a (abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩))
      ⟨by linarith [hz.1], by linarith [hz.2]⟩ hza

private lemma bistable_isAttractor_piece
    {M A_i B_i : Set (EuclideanSpace ℝ (Fin 1))} {ystar : ℝ}
    (hM : M = {x | x 0 ∈ Icc (-2) 2}) (hAi : A_i = {mkVec1 ystar})
    (hyM : ystar ∈ Icc (-2 : ℝ) 2) (hv0 : bistableVF ystar = 0)
    (hBi_sub : B_i ⊆ M)
    (hBi_open : IsOpen ((Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' B_i))
    (hBi_inv : ∀ t ≥ 0, ∀ x ∈ B_i, bistableFlow t x ∈ B_i)
    (hBi_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ B_i ↔ x ∈ M ∧ bistableFlow.omegaLimitPt x ⊆ A_i)
    (hBi_om : ∀ x ∈ B_i, bistableFlow.omegaLimitPt x = A_i) :
    IsAttractor bistableFlow M A_i B_i := by
  have hy_mem_Bi : mkVec1 ystar ∈ B_i := by
    refine (hBi_iff _).mpr ⟨by rw [hM]; simpa [mkVec1_zero] using hyM, ?_⟩
    rw [bistableFlow_def]
    have hc : (fun t : ℝ ↦
        oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 ystar) 0) =
        fun _ ↦ ystar := by
      ext t; rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv0 t, mkVec1_zero]
    have hom := omegaLimitPt_oneDimFlow_eq_singleton contDiff_bistableVF bdd_bistableVF
      (ystar := ystar) (by rw [hc]; exact tendsto_const_nhds)
    rw [hom, hAi]
  refine ⟨fun x hx ↦ by
      rw [hAi, mem_singleton_iff] at hx
      rw [hx, hM]; simpa [mkVec1_zero] using hyM,
    hBi_sub, ⟨mkVec1 ystar, hAi ▸ mem_singleton _⟩, hAi ▸ isClosed_singleton,
    fun t x hx ↦ by
      rw [hAi, mem_singleton_iff] at hx ⊢; rw [hx, bistableFlow_def]
      exact oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv0 t,
    hBi_open, hBi_inv, Set.ext hBi_iff, ?_, ?_⟩
  · have hunion : (⋃ x ∈ B_i, bistableFlow.omegaLimitPt x) = A_i := by
      ext y; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hBi_om x hx ▸ hy,
        fun hy ↦ ⟨mkVec1 ystar, hy_mem_Bi, hBi_om _ hy_mem_Bi ▸ hy⟩⟩
    rw [hunion, hAi, isClosed_singleton.closure_eq]
  · intro A' _ hsub hne _ _ _ _ _ _
    rcases hne with ⟨y, hy⟩
    rw [hAi] at hsub ⊢
    have hy_eq : y = mkVec1 ystar := mem_singleton_iff.mp (hsub hy)
    ext z; rw [mem_singleton_iff]
    exact ⟨fun hz ↦ mem_singleton_iff.mp (hsub hz), fun hz ↦ by rw [hz, ← hy_eq]; exact hy⟩

/-- **Counterexample 2 (Section 3.2, Eq. (10) & Appendix E.1)**: For the bistable 1D flow on the
compact connected-basin forward-invariant domain $M = [-2, 2]$ with attractors $A_0 = \{-1/10\}$
and $A_1 = \{1/10\}$:
1. A monostable reconstruction converging everywhere to $\{1/10\}$ misses $A_0$ and has
   $B_0 \not\subseteq \bigcup_{y \in S} D_{2/5}(y)$, yet achieves $\mathcal{E}_{\mathrm{top}}^M = 0$
   at $(\varepsilon_\lambda, \varepsilon_{d_H}) = (1/4, 2/5)$ (showing Eqs. (58)–(59) fail when
   $S \neq \emptyset$).
2. A monostable reconstruction converging everywhere to $\{1/2\}$ at
   $(\varepsilon_\lambda, \varepsilon_{d_H}) = (1/4, 1/10)$ fails on both basins and satisfies
   $\mathrm{vol}(B_0)/\mathrm{vol}(M) < \mathcal{E}_{\mathrm{top}}^M(\varphi_R) = 1$ (showing
   the exact equality in Eq. (59) fails). -/
theorem bistable_multistable_topologicalError_counterexample :
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-2) 2}
    let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![{mkVec1 (-1 / 10)}, {mkVec1 (1 / 10)}]
    let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![{x | x 0 ∈ Ico (-2) 0}, {x | x 0 ∈ Ioc 0 2}]
    let Mtilde : Set (EuclideanSpace ℝ (Fin 1)) := {mkVec1 0}
    IsCompact M ∧
      IsConnected (B 0) ∧
      IsConnected (B 1) ∧
      (∀ t ≥ 0, ∀ x ∈ M, bistableFlow t x ∈ M) ∧
      (∀ t ≥ 0, ∀ x ∈ M, singleSinkFlow (1 / 10) t x ∈ M) ∧
      (∀ t ≥ 0, ∀ x ∈ M, singleSinkFlow (1 / 2) t x ∈ M) ∧
      IsMultistableDecomposition bistableFlow M A B Mtilde ∧
      (∀ x ∈ M, (singleSinkFlow (1 / 10)).omegaLimitPt x = A 1) ∧
      (topologicalError bistableFlow (singleSinkFlow (1 / 10)) (1 / 4) (2 / 5) M = 0 ∧
        ∃ x ∈ B 0, ∀ y ∈ A 1, 2 / 5 < dist x y) ∧
      (volume.real (B 0) / volume.real M <
        topologicalError bistableFlow (singleSinkFlow (1 / 2)) (1 / 4) (1 / 10) M) := by
  intro M A B Mtilde
  have hv_zero_pos : bistableVF (1 / 10) = 0 := by
    rw [bistableVF_eq_of_abs_le (by norm_num)]; norm_num
  have hv_zero_neg : bistableVF (-1 / 10) = 0 := by
    rw [bistableVF_eq_of_abs_le (by norm_num)]; norm_num
  have hv_zero_0 : bistableVF 0 = 0 := by
    rw [bistableVF_eq_of_abs_le (by norm_num)]; norm_num
  have hbi0 : ∀ t : ℝ, bistableFlow t (mkVec1 0) = mkVec1 0 := fun t ↦ by
    rw [bistableFlow_def]
    exact oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero_0 t
  have homega0 : bistableFlow.omegaLimitPt (mkVec1 0) = {mkVec1 0} := by
    rw [bistableFlow_def]
    refine omegaLimitPt_oneDimFlow_eq_singleton contDiff_bistableVF bdd_bistableVF
      (ystar := 0) ?_
    have hc : (fun t : ℝ ↦
        oneDimFlow bistableVF contDiff_bistableVF bdd_bistableVF t (mkVec1 0) 0) = fun _ ↦ 0 := by
      ext t
      rw [oneDimFlow_eq_self_of_zero contDiff_bistableVF bdd_bistableVF hv_zero_0 t, mkVec1_zero]
    rw [hc]; exact tendsto_const_nhds
  have hM_eq_ball : M = Metric.closedBall (mkVec1 0) 2 := by
    ext x
    rw [show (x ∈ M) = (-2 ≤ x 0 ∧ x 0 ≤ 2) from rfl, Metric.mem_closedBall,
      EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero, Real.dist_eq, sub_zero,
      Real.sqrt_sq_eq_abs, abs_abs]
    exact (abs_le (a := x 0) (b := (2 : ℝ))).symm
  have hM_cpt : IsCompact M := hM_eq_ball ▸ isCompact_closedBall (mkVec1 0) 2
  have hB0_conn : IsConnected (B 0) := by
    have heq : B 0 = emb0 '' Ico (-2 : ℝ) 0 := by
      ext x; refine ⟨fun hx ↦ ⟨x 0, hx, by rw [emb0_apply, ← eq_mkVec1 x]⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩; simpa [B, emb0_apply] using hr
    rw [heq]; exact (isConnected_Ico (by norm_num)).image _ emb0.continuous.continuousOn
  have hB1_conn : IsConnected (B 1) := by
    have heq : B 1 = emb0 '' Ioc (0 : ℝ) 2 := by
      ext x; refine ⟨fun hx ↦ ⟨x 0, hx, by rw [emb0_apply, ← eq_mkVec1 x]⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩; simpa [B, emb0_apply] using hr
    rw [heq]; exact (isConnected_Ioc (by norm_num)).image _ emb0.continuous.continuousOn
  have hM_inv_bi : ∀ t ≥ 0, ∀ x ∈ M, bistableFlow t x ∈ M := by
    intro t ht x hx
    rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
    · have h := (bistable_neg_props ⟨hx.1, hlt⟩).1 t ht
      rw [← eq_mkVec1 x] at h; exact ⟨h.1, h.2.le.trans (by norm_num)⟩
    · rw [eq_mkVec1 x, heq, hbi0 t, mem_ofPred_eq, mkVec1_zero]; norm_num
    · have h := (bistable_pos_props ⟨hgt, hx.2⟩).1 t ht
      rw [← eq_mkVec1 x] at h; exact ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans h.1.le, h.2⟩
  have hM_inv_sink1 : ∀ t ≥ 0, ∀ x ∈ M, singleSinkFlow (1 / 10) t x ∈ M := fun t ht x hx ↦ by
    have h := (singleSink_props (a := 1 / 10) (by norm_num) hx).1 t ht
    rwa [← eq_mkVec1 x] at h
  have hM_inv_sink2 : ∀ t ≥ 0, ∀ x ∈ M, singleSinkFlow (1 / 2) t x ∈ M := fun t ht x hx ↦ by
    have h := (singleSink_props (a := 1 / 2) (by norm_num) hx).1 t ht
    rwa [← eq_mkVec1 x] at h
  have hM_vol_pos : 0 < volume.real M := by
    rw [hM_eq_ball, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume (mkVec1 0) zero_lt_two).trans_le
      (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩
  have hA0 : IsAttractor bistableFlow M (A 0) (B 0) := by
    refine bistable_isAttractor_piece rfl rfl (by norm_num) hv_zero_neg
      (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_ ?_ ?_ ?_
    · have heq : (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' B 0 =
          (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | coord0 x < 0} := by
        ext ⟨x, hx⟩; simp only [mem_preimage, B, Matrix.cons_val_zero, mem_ofPred_eq, mem_Ico,
          coord0_apply]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.1, h⟩⟩
      rw [heq]
      exact (isOpen_lt coord0.continuous (continuous_const (y := (0 : ℝ)))).preimage
        continuous_subtype_val
    · intro t ht x hx
      have hstep := (bistable_neg_props hx).1 t ht
      rwa [← eq_mkVec1 x] at hstep
    · intro x
      simp only [B, A, Matrix.cons_val_zero, mem_ofPred_eq, M]
      refine ⟨fun hx ↦ ⟨⟨hx.1, by linarith [hx.2]⟩, by
        rw [eq_mkVec1 x, (bistable_neg_props hx).2.1]⟩, ?_⟩
      rintro ⟨hxM, hom⟩
      rcases lt_trichotomy (x 0) 0 with hlt | heq0 | hgt
      · exact ⟨hxM.1, hlt⟩
      · exfalso
        have h0 : bistableFlow.omegaLimitPt x = {mkVec1 0} := by
          rw [eq_mkVec1 x, heq0]; exact homega0
        rw [h0, singleton_subset_iff, mem_singleton_iff] at hom
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hom
        simp only [mkVec1_zero] at this; norm_num at this
      · exfalso
        have hpos : bistableFlow.omegaLimitPt x = {mkVec1 (1 / 10)} := by
          rw [eq_mkVec1 x]; exact (bistable_pos_props ⟨hgt, hxM.2⟩).2.1
        rw [hpos, singleton_subset_iff, mem_singleton_iff] at hom
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hom
        simp only [mkVec1_zero] at this; norm_num at this
    · intro x hx; rw [eq_mkVec1 x]; exact (bistable_neg_props hx).2.1
  have hA1 : IsAttractor bistableFlow M (A 1) (B 1) := by
    refine bistable_isAttractor_piece rfl rfl (by norm_num) hv_zero_pos
      (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_ ?_ ?_ ?_
    · have heq : (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' B 1 =
          (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | 0 < coord0 x} := by
        ext ⟨x, hx⟩
        simp only [mem_preimage, B, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mem_ofPred_eq, mem_Ioc, coord0_apply]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.2⟩⟩
      rw [heq]
      exact (isOpen_lt (continuous_const (y := (0 : ℝ))) coord0.continuous).preimage
        continuous_subtype_val
    · intro t ht x hx
      have hstep := (bistable_pos_props hx).1 t ht
      rwa [← eq_mkVec1 x] at hstep
    · intro x
      simp only [B, A, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ofPred_eq, M]
      refine ⟨fun hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩, by
        rw [eq_mkVec1 x, (bistable_pos_props hx).2.1]⟩, ?_⟩
      rintro ⟨hxM, hom⟩
      rcases lt_trichotomy (x 0) 0 with hlt | heq0 | hgt
      · exfalso
        have hneg : bistableFlow.omegaLimitPt x = {mkVec1 (-1 / 10)} := by
          rw [eq_mkVec1 x]; exact (bistable_neg_props ⟨hxM.1, hlt⟩).2.1
        rw [hneg, singleton_subset_iff, mem_singleton_iff] at hom
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hom
        simp only [mkVec1_zero] at this; norm_num at this
      · exfalso
        have h0 : bistableFlow.omegaLimitPt x = {mkVec1 0} := by
          rw [eq_mkVec1 x, heq0]; exact homega0
        rw [h0, singleton_subset_iff, mem_singleton_iff] at hom
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hom
        simp only [mkVec1_zero] at this; norm_num at this
      · exact ⟨hgt, hxM.2⟩
    · intro x hx; rw [eq_mkVec1 x]; exact (bistable_pos_props hx).2.1
  have hdecomp : IsMultistableDecomposition bistableFlow M A B Mtilde := by
    refine ⟨le_rfl, fun i ↦ by fin_cases i <;> assumption, ?_, ?_, ?_,
      measure_singleton (mkVec1 0)⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
      · exact False.elim (hij rfl)
      · rw [Function.onFun, Set.disjoint_left]; intro x hx0 hx1; linarith [hx0.2, hx1.1]
      · rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx0; linarith [hx0.2, hx1.1]
      · exact False.elim (hij rfl)
    · intro i
      fin_cases i <;> dsimp only
      · rw [Set.disjoint_left]; intro x hx0 hxM
        rw [mem_singleton_iff.mp hxM] at hx0
        change (mkVec1 0) 0 ∈ Ico (-2 : ℝ) 0 at hx0
        rw [mkVec1_zero, mem_Ico] at hx0; exact absurd hx0.2 (lt_irrefl 0)
      · rw [Set.disjoint_left]; intro x hx1 hxM
        rw [mem_singleton_iff.mp hxM] at hx1
        change (mkVec1 0) 0 ∈ Ioc (0 : ℝ) 2 at hx1
        rw [mkVec1_zero, mem_Ioc] at hx1; exact absurd hx1.1 (lt_irrefl 0)
    · ext x
      simp only [B, Mtilde, M, mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ofPred_eq, mem_Ico, mem_Ioc, mem_Icc,
        mem_singleton_iff]
      constructor
      · rintro ((h0 | h1) | h2)
        · exact ⟨h0.1, by linarith [h0.2]⟩
        · exact ⟨by linarith [h1.1], h1.2⟩
        · rw [h2, mkVec1_zero]; norm_num
      · rintro ⟨hlo, hhi⟩
        rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hlo, hlt⟩)
        · exact Or.inr (by rw [eq_mkVec1 x, heq])
        · exact Or.inl (Or.inr ⟨hgt, hhi⟩)
  have hM_meas : MeasurableSet M := hM_cpt.measurableSet
  have hsink1_om : ∀ x ∈ M, (singleSinkFlow (1 / 10)).omegaLimitPt x = A 1 := by
    intro x hx
    by_cases hxeq : x 0 = 1 / 10
    · have hv0 : singleSinkVF (1 / 10) (1 / 10) = 0 := by
        rw [singleSinkVF_eq_of_abs_le (1 / 10) (by norm_num)]; norm_num
      rw [eq_mkVec1 x, hxeq, singleSinkFlow_def]
      refine omegaLimitPt_oneDimFlow_eq_singleton (contDiff_singleSinkVF (1 / 10))
        (bdd_singleSinkVF (1 / 10)) (ystar := 1 / 10) ?_
      have hc : (fun t : ℝ ↦ oneDimFlow (singleSinkVF (1 / 10))
          (contDiff_singleSinkVF (1 / 10)) (bdd_singleSinkVF (1 / 10)) t
          (mkVec1 (1 / 10)) 0) = fun _ ↦ 1 / 10 := by
        ext t
        rw [oneDimFlow_eq_self_of_zero (contDiff_singleSinkVF (1 / 10))
          (bdd_singleSinkVF (1 / 10)) hv0 t, mkVec1_zero]
      rw [hc]; exact tendsto_const_nhds
    · rw [eq_mkVec1 x]
      exact ((singleSink_props (a := 1 / 10) (z := x 0) (by norm_num) hx).2 hxeq).1
  refine ⟨hM_cpt, hB0_conn, hB1_conn, hM_inv_bi, hM_inv_sink1, hM_inv_sink2, hdecomp,
    hsink1_om, ⟨?_, ?_⟩, ?_⟩
  · refine topologicalError_eq_zero_of_ae hM_meas hM_vol_pos ?_
    let N : Set (EuclideanSpace ℝ (Fin 1)) := {mkVec1 (-1 / 10), mkVec1 0, mkVec1 (1 / 10)}
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) ((Set.toFinite N).measure_zero volume)
    by_contra hxN; simp only [N, mem_insert_iff, mem_singleton_iff] at hxN
    refine hx fun hxM ↦ ?_
    rw [topologicalAgreeIndicator_eq_one_iff]
    have hx_ne_neg : x 0 ≠ -1 / 10 := fun h ↦ hxN (Or.inl (by rw [eq_mkVec1 x, h]))
    have hx_ne_0 : x 0 ≠ 0 := fun h ↦ hxN (Or.inr (Or.inl (by rw [eq_mkVec1 x, h])))
    have hx_ne_pos : x 0 ≠ 1 / 10 := fun h ↦ hxN (Or.inr (Or.inr (by rw [eq_mkVec1 x, h])))
    obtain ⟨hsink_om, hsink_lyap⟩ := (singleSink_props (a := 1 / 10) (z := x 0)
      (by norm_num) hxM).2 hx_ne_pos
    rw [← eq_mkVec1 x] at hsink_om hsink_lyap
    have hlast : (⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1, by simp⟩ :
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) = ⟨0, by simp⟩ := Fin.ext (by simp)
    rcases lt_or_gt_of_ne hx_ne_0 with hneg | hpos
    · obtain ⟨_, hbi_om, hbi_lyap_fn⟩ := bistable_neg_props ⟨hxM.1, hneg⟩
      have hbi_lyap := hbi_lyap_fn hx_ne_neg
      rw [← eq_mkVec1 x] at hbi_om hbi_lyap
      refine ⟨fun i ↦ ?_, fun _ ↦ ?_, ?_⟩
      · have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by have h := i.2; simp at h; omega)
        rw [hi0, hbi_lyap, hsink_lyap]
      · dsimp only; rw [hlast, hbi_lyap, hsink_lyap]; norm_num
      · rw [hbi_om, hsink_om, Metric.hausdorffDist_singleton]
        simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero, Real.dist_eq,
          Real.sqrt_sq_eq_abs]; norm_num
    · obtain ⟨_, hbi_om, hbi_lyap_fn⟩ := bistable_pos_props ⟨hpos, hxM.2⟩
      have hbi_lyap := hbi_lyap_fn hx_ne_pos
      rw [← eq_mkVec1 x] at hbi_om hbi_lyap
      refine ⟨fun i ↦ ?_, fun _ ↦ ?_, ?_⟩
      · have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by have h := i.2; simp at h; omega)
        rw [hi0, hbi_lyap, hsink_lyap]
      · dsimp only; rw [hlast, hbi_lyap, hsink_lyap]; norm_num
      · rw [hbi_om, hsink_om, Metric.hausdorffDist_singleton, dist_self]; norm_num
  · refine ⟨mkVec1 (-2), by simp [B], fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero, Real.dist_eq,
      Real.sqrt_sq_eq_abs]; norm_num
  · have herr1 :
        topologicalError bistableFlow (singleSinkFlow (1 / 2)) (1 / 4) (1 / 10) M = 1 := by
      refine topologicalError_eq_one_of_ae hM_meas ?_
      let N : Set (EuclideanSpace ℝ (Fin 1)) :=
        {mkVec1 (-1 / 10), mkVec1 0, mkVec1 (1 / 10), mkVec1 (1 / 2)}
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) ((Set.toFinite N).measure_zero volume)
      by_contra hxN; simp only [N, mem_insert_iff, mem_singleton_iff] at hxN
      refine hx fun hxM ↦ ?_
      rw [topologicalAgreeIndicator_eq_zero_iff]
      rintro ⟨_, _, hdist⟩
      have hx_ne_0 : x 0 ≠ 0 := fun h ↦ hxN (Or.inr (Or.inl (by rw [eq_mkVec1 x, h])))
      have hx_ne_half : x 0 ≠ 1 / 2 :=
        fun h ↦ hxN (Or.inr (Or.inr (Or.inr (by rw [eq_mkVec1 x, h]))))
      obtain ⟨hsink_om, _⟩ := (singleSink_props (a := 1 / 2) (z := x 0)
        (by norm_num) hxM).2 hx_ne_half
      rw [← eq_mkVec1 x] at hsink_om
      rcases lt_or_gt_of_ne hx_ne_0 with hneg | hpos
      · have hbi_om := (bistable_neg_props ⟨hxM.1, hneg⟩).2.1
        rw [← eq_mkVec1 x] at hbi_om
        rw [hbi_om, hsink_om, Metric.hausdorffDist_singleton] at hdist
        simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero, Real.dist_eq,
          Real.sqrt_sq_eq_abs] at hdist; norm_num at hdist
      · have hbi_om := (bistable_pos_props ⟨hpos, hxM.2⟩).2.1
        rw [← eq_mkVec1 x] at hbi_om
        rw [hbi_om, hsink_om, Metric.hausdorffDist_singleton] at hdist
        simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero, Real.dist_eq,
          Real.sqrt_sq_eq_abs] at hdist; norm_num at hdist
    rw [herr1, div_lt_one hM_vol_pos]
    have hM_ne_top : volume M ≠ ∞ := by rw [hM_eq_ball]; exact measure_closedBall_lt_top.ne
    have hB0_sub : B 0 ⊆ M := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hball1_sub : Metric.ball (mkVec1 1) 1 ⊆ M \ B 0 := by
      intro x hx
      simp only [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one, mkVec1_zero,
        Real.dist_eq, Real.sqrt_sq_eq_abs, abs_lt] at hx
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun hx0 ↦ by linarith [hx.1, hx0.2]⟩
    have hdiff_pos : 0 < volume (M \ B 0) :=
      (Metric.measure_ball_pos volume (mkVec1 1) zero_lt_one).trans_le (measure_mono hball1_sub)
    have hmeas_B0 : MeasurableSet (B 0) := measurableSet_coord0_Ico
    have hB0_lt_M : volume (B 0) < volume M := by
      rw [← measure_inter_add_sdiff M hmeas_B0, inter_eq_right.mpr hB0_sub]
      exact ENNReal.lt_add_right
        (ne_top_of_le_ne_top hM_ne_top (measure_mono hB0_sub)) hdiff_pos.ne'
    exact ENNReal.toReal_strict_mono hM_ne_top hB0_lt_M

end Counterexample2

section Counterexample5

/-- **Counterexample 5 (Appendix E.3, proof of Theorem 4.2)**: On the disconnected compact state
space $M = [-2, -1] \cup [1, 2]$ under the smooth zero-VF identity flow $\varphi = \mathrm{id}$,
the sets $A_0 = B_0 = [-2, -1]$ and $A_1 = B_1 = [1, 2]$ form a valid multistable decomposition and
$\varphi|_{B_1}$ is not topologically transitive (nor is $\varphi$ on $M$), yet
$B_1 \setminus A_1 = \emptyset$, showing that Appendix E.3's claim $V' = B(A_2) \setminus A_2 \neq
\emptyset$ requires connectedness. -/
theorem disconnected_multistable_id_flow_basin_diff_empty :
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-2) (-1) ∪ Icc 1 2}
    let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![{x | x 0 ∈ Icc (-2) (-1)}, {x | x 0 ∈ Icc 1 2}]
    let φ : Flow ℝ (EuclideanSpace ℝ (Fin 1)) := Flow.id ℝ (EuclideanSpace ℝ (Fin 1))
    IsCompact M ∧
      (∀ x t, HasDerivAt (fun s ↦ φ s x) (0 : EuclideanSpace ℝ (Fin 1)) t) ∧
      ∃ hinv : IsInvariant φ (A 1),
        IsMultistableDecomposition φ M A A ∅ ∧
          ¬ Dynamics.IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) M ∧
          ¬ Dynamics.IsTopologicallyTransitiveFlow (φ.restrict hinv) ∧
          A 1 \ A 1 = ∅ := by
  intro M A φ
  have hM_cpt : IsCompact M := by
    have heq : M = (emb0 '' Icc (-2 : ℝ) (-1)) ∪ (emb0 '' Icc (1 : ℝ) 2) := by
      ext x; constructor
      · rintro (h | h)
        · exact Or.inl ⟨x 0, h, by rw [emb0_apply, ← eq_mkVec1 x]⟩
        · exact Or.inr ⟨x 0, h, by rw [emb0_apply, ← eq_mkVec1 x]⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact Or.inl (by simpa [emb0_apply] using hr)
        · exact Or.inr (by simpa [emb0_apply] using hr)
    rw [heq]
    exact (isCompact_Icc.image emb0.continuous).union (isCompact_Icc.image emb0.continuous)
  have hφ_deriv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (0 : EuclideanSpace ℝ (Fin 1)) t :=
    fun x t ↦ by simpa [φ] using hasDerivAt_const t x
  have hinv : IsInvariant φ (A 1) := fun _ _ hx ↦ hx
  have homega : ∀ x : EuclideanSpace ℝ (Fin 1), φ.omegaLimitPt x = {x} := by
    intro x; ext y; rw [Flow.mem_omegaLimitPt_iff_exists_seq]
    simp only [φ, Flow.id_apply, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hs⟩ ↦ tendsto_nhds_unique hs tendsto_const_nhds,
      fun h ↦ ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, h ▸ tendsto_const_nhds⟩⟩
  have hA0_eq : A 0 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-2) (-1)} := rfl
  have hA1_eq : A 1 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 1 2} := rfl
  have hattr : ∀ i : Fin 2, IsAttractor φ M (A i) (A i) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsub : A i ⊆ M := fun x hx ↦ by
      rcases hi with rfl | rfl
      · rw [hA0_eq] at hx; exact Or.inl hx
      · rw [hA1_eq] at hx; exact Or.inr hx
    have hne : (A i).Nonempty := by
      rcases hi with rfl | rfl
      · exact ⟨mkVec1 (-1), by
          rw [hA0_eq]; simp only [mem_ofPred_eq, mem_Icc, mkVec1_zero]; norm_num⟩
      · exact ⟨mkVec1 1, by
          rw [hA1_eq]; simp only [mem_ofPred_eq, mem_Icc, mkVec1_zero]; norm_num⟩
    have hclosed : IsClosed (A i) := by
      rcases hi with rfl | rfl
      · rw [show A 0 = coord0 ⁻¹' Icc (-2) (-1) from by ext x; simp [hA0_eq, coord0_apply]]
        exact isClosed_Icc.preimage coord0.continuous
      · rw [show A 1 = coord0 ⁻¹' Icc 1 2 from by ext x; simp [hA1_eq, coord0_apply]]
        exact isClosed_Icc.preimage coord0.continuous
    have hopen : IsOpen ((Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' A i) := by
      rcases hi with rfl | rfl
      · rw [hA0_eq]
        have heq : (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | x 0 ∈ Icc (-2) (-1)} =
            (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | coord0 x < 0} := by
          ext ⟨x, hx⟩; simp only [mem_preimage, mem_ofPred_eq, mem_Icc, coord0_apply]
          refine ⟨fun h ↦ by linarith [h.2], fun h ↦ ?_⟩
          rcases hx with hx0 | hx1
          · exact hx0
          · linarith [hx1.1]
        rw [heq]
        exact (isOpen_lt coord0.continuous (continuous_const (y := (0 : ℝ)))).preimage
          continuous_subtype_val
      · rw [hA1_eq]
        have heq : (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | x 0 ∈ Icc 1 2} =
            (Subtype.val : M → EuclideanSpace ℝ (Fin 1)) ⁻¹' {x | 0 < coord0 x} := by
          ext ⟨x, hx⟩; simp only [mem_preimage, mem_ofPred_eq, mem_Icc, coord0_apply]
          refine ⟨fun h ↦ by linarith [h.1], fun h ↦ ?_⟩
          rcases hx with hx0 | hx1
          · linarith [hx0.2]
          · exact hx1
        rw [heq]
        exact (isOpen_lt (continuous_const (y := (0 : ℝ))) coord0.continuous).preimage
          continuous_subtype_val
    refine ⟨hsub, hsub, hne, hclosed, fun _ _ hx ↦ hx, hopen, fun _ _ _ hx ↦ hx, ?_, ?_, ?_⟩
    · ext x; simp only [mem_ofPred_eq]; rw [homega x, singleton_subset_iff]
      exact ⟨fun hx ↦ ⟨hsub hx, hx⟩, fun h ↦ h.2⟩
    · have hunion : (⋃ x ∈ A i, φ.omegaLimitPt x) = A i := by
        ext y; simp only [mem_iUnion, exists_prop, homega, mem_singleton_iff]
        exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
      rw [hunion, hclosed.closure_eq]
    · intro A' B' hA'A hA'ne hA'closed _ hB'open _ hB' hcl
      have hsub' : A' ⊆ B' := fun x hx ↦ by
        rw [hB']; simp only [mem_ofPred_eq]; rw [homega x, singleton_subset_iff]
        exact ⟨hsub (hA'A hx), hx⟩
      have hunion' : (⋃ x ∈ B', φ.omegaLimitPt x) = B' := by
        ext y; simp only [mem_iUnion, exists_prop, homega, mem_singleton_iff]
        exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hA'B' : A' = B' :=
        Subset.antisymm hsub' (fun x hx ↦ hcl ▸ subset_closure (by rw [hunion']; exact hx))
      have hAi_conn : IsConnected (A i) := by
        rcases hi with rfl | rfl
        · rw [hA0_eq]
          have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-2) (-1)} =
              emb0 '' Icc (-2 : ℝ) (-1) := by
            ext x; refine ⟨fun hx ↦ ⟨x 0, hx, by rw [emb0_apply, ← eq_mkVec1 x]⟩, ?_⟩
            rintro ⟨r, hr, rfl⟩; simpa [emb0_apply] using hr
          rw [heq]; exact (isConnected_Icc (by norm_num)).image _ emb0.continuous.continuousOn
        · rw [hA1_eq]
          have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 : ℝ) 2} =
              emb0 '' Icc (1 : ℝ) 2 := by
            ext x; refine ⟨fun hx ↦ ⟨x 0, hx, by rw [emb0_apply, ← eq_mkVec1 x]⟩, ?_⟩
            rintro ⟨r, hr, rfl⟩; simpa [emb0_apply] using hr
          rw [heq]; exact (isConnected_Icc (by norm_num)).image _ emb0.continuous.continuousOn
      let S : Set (A i) := (Subtype.val : A i → EuclideanSpace ℝ (Fin 1)) ⁻¹' A'
      have hS_closed : IsClosed S := hA'closed.preimage continuous_subtype_val
      have hS_open : IsOpen S := by
        obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hB'open
        have hU_inter : U ∩ M = A' := by
          rw [hA'B']; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · exact (Set.ext_iff.mp hU_eq ⟨x, hx.2⟩).mp hx.1
          · have hxM : x ∈ M := hsub (hA'A (hA'B' ▸ hx))
            exact ⟨(Set.ext_iff.mp hU_eq ⟨x, hxM⟩).mpr hx, hxM⟩
        have hS_eq : S = (Subtype.val : A i → EuclideanSpace ℝ (Fin 1)) ⁻¹' U := by
          ext ⟨x, hx⟩; simp only [S, mem_preimage, ← hU_inter, mem_inter_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub hx⟩⟩
        rw [hS_eq]; exact hU_open.preimage continuous_subtype_val
      have hS_ne : S.Nonempty := by
        obtain ⟨y, hy⟩ := hA'ne; exact ⟨⟨y, hA'A hy⟩, hy⟩
      have : ConnectedSpace (A i) := isConnected_iff_connectedSpace.mp hAi_conn
      have hS_univ : S = univ := by
        rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | h1
        · exact absurd h0 hS_ne.ne_empty
        · exact h1
      refine Subset.antisymm hA'A fun x hx ↦ ?_
      change (⟨x, hx⟩ : A i) ∈ S
      rw [hS_univ]; exact mem_univ _
  have hdecomp : IsMultistableDecomposition φ M A A ∅ := by
    refine ⟨le_rfl, hattr, ?_, fun _ ↦ disjoint_empty _, ?_, measure_empty⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
      · exact False.elim (hij rfl)
      · rw [Function.onFun, Set.disjoint_left]; intro x hx0 hx1; linarith [hx0.2, hx1.1]
      · rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx0; linarith [hx0.2, hx1.1]
      · exact False.elim (hij rfl)
    · ext x
      simp only [A, M, mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, union_empty, mem_ofPred_eq]
  have hnot_M : ¬ Dynamics.IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) M := by
    rintro ⟨_, htrans⟩
    obtain ⟨t, y, ⟨x, hxU, rfl⟩, hyV⟩ := htrans {x | coord0 x < 0} {x | 0 < coord0 x}
      (isOpen_lt coord0.continuous (continuous_const (y := (0 : ℝ))))
      (isOpen_lt (continuous_const (y := (0 : ℝ))) coord0.continuous)
      ⟨mkVec1 (-1), by simp, by simp [M]⟩
      ⟨mkVec1 1, by simp, by simp [M]⟩
    simp only [φ, Flow.id_apply, mem_inter_iff, mem_ofPred_eq, coord0_apply, id_eq] at hxU hyV
    linarith [hxU.1, hyV.1]
  refine ⟨hM_cpt, hφ_deriv, hinv, hdecomp, hnot_M, ?_, Set.sdiff_self⟩
  rw [Dynamics.isTopologicallyTransitiveFlow_iff]
  intro htrans
  let U : Set (A 1) := {x : A 1 | coord0 (x : EuclideanSpace ℝ (Fin 1)) < 5 / 4}
  let V : Set (A 1) := {x : A 1 | 7 / 4 < coord0 (x : EuclideanSpace ℝ (Fin 1))}
  have hU_open : IsOpen U :=
    isOpen_lt (coord0.continuous.comp continuous_subtype_val) (continuous_const (y := (5 / 4 : ℝ)))
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_const (y := (7 / 4 : ℝ))) (coord0.continuous.comp continuous_subtype_val)
  have hU_ne : U.Nonempty := ⟨⟨mkVec1 1, by simp [A]⟩, by simp [U]; norm_num⟩
  have hV_ne : V.Nonempty := ⟨⟨mkVec1 2, by simp [A]⟩, by simp [V]; norm_num⟩
  obtain ⟨t, _, y, hyU, x, hxV, hxy⟩ := htrans U V hU_open hU_ne hV_open hV_ne 0
  have hxeq : x = y := by
    ext i; exact congrArg (fun z : A 1 ↦ (z : EuclideanSpace ℝ (Fin 1)) i) hxy
  subst hxeq
  simp only [U, V, mem_ofPred_eq, coord0_apply] at hyU hxV
  linarith

end Counterexample5

end Papers.arxiv_2402_18377
