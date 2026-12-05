module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Papers.arxiv_2406_00939.SpecificDivergences

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Sections V.A.3–V.A.6: Hellinger Bounds and Local $f$-Divergence Ratios

Formalization of Sections V.A.3–V.A.6 of Yu–Wei–Zhang (`arXiv:2406.00939v1`) under
standard Lean axioms, instantiating the local reverse Pinsker and $f$-divergence ratio bounds
from `NeighborhoodBounds.lean` and `SpecificDivergences.lean`:

* Section V.A.3 ($H_\alpha$ vs TV): Hellinger generator
  $g_{H,\alpha}(t) = (t^\alpha - 1) / (\alpha - 1)$ for $\alpha > 0, \alpha \ne 1$, piecewise
  evaluation of $\gamma_{\sup}(g_{H,\alpha})$, finiteness of the Hellinger integral in local
  quasi-$\varepsilon$-neighborhoods, and the local reverse Pinsker bound for $H_\alpha$.
* Section V.A.4 (KL vs reverse KL): reverse KL generator $g_{\mathrm{revKL}}(t) = -\log_2 t$,
  symmetric absolute continuity $P_0 \ll P_1$ when $1 - m\varepsilon > 0$, rational ratio bounds
  on $D(P_1 \| P_0) / D(P_0 \| P_1)$, and Sason–Verdú's monotone $\kappa$-ratio bounds.
* Section V.A.5 ($\chi^2$ vs KL): repaired cubic remainder thresholds (with factor $1/3$) and
  local ratio bounds on $\chi^2(P_1 \| P_0) / D(P_1 \| P_0)$.
* Section V.A.6 ($H_\alpha$ vs KL): repaired piecewise evaluation of
  $\gamma_{\inf}(g_{H,\alpha})$ (with $(1 - m\varepsilon)^{3 - \alpha}$ for
  $0 < \alpha < 2, \alpha \ne 1$) and local ratio bounds on
  $H_\alpha(P_1 \| P_0) / D(P_1 \| P_0)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_00939

/-! ### Section V.A.3: Hellinger Divergence of Order $\alpha$ vs Total Variation -/

section HellingerVsTV

/-- Generator $g_{H,\alpha}(t) = \frac{t^\alpha - 1}{\alpha - 1}$ for Hellinger divergence of
order $\alpha > 0, \alpha \ne 1$. -/
noncomputable def gHell (α t : ℝ) : ℝ := (t ^ α - 1) / (α - 1)

/-- Definitional unfolding of `gHell`. -/
theorem gHell_def (α t : ℝ) : gHell α t = (t ^ α - 1) / (α - 1) := rfl

/-- Normalization of `gHell α` at `t = 1`. -/
@[simp, grind =] theorem gHell_one (α : ℝ) : gHell α 1 = 0 := by simp [gHell_def]

/-- `gHell α` belongs to the second generator class $D_2$ for all `α > 0, α ≠ 1`. -/
theorem isD2Generator_gHell {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    IsD2Generator (gHell α) := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (gHell α) := by
    rcases hα₁.lt_or_gt with hlt | hgt
    · have hc := ((Real.concaveOn_rpow hα₀.le hlt.le).subset (Ioi_subset_Ici le_rfl)
        (convex_Ioi 0)).neg.add_const 1
      exact (hc.smul (inv_nonneg.mpr (sub_pos.mpr hlt).le)).congr fun t _ ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, gHell_def]
        field_simp [(sub_neg.mpr hlt).ne]; ring
    · have hc := ((convexOn_rpow hgt.le).subset (Ioi_subset_Ici le_rfl)
        (convex_Ioi 0)).add_const (-1)
      exact (hc.smul (inv_nonneg.mpr (sub_pos.mpr hgt).le)).congr fun t _ ↦ by
        simp [gHell_def, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]
  have hcd : ContDiffOn ℝ 3 (gHell α) (Set.Ioi 0) := fun t ht ↦
    (((contDiffAt_id.rpow_const_of_ne ht.ne').sub contDiffAt_const).div_const _).contDiffWithinAt
  exact (isD2Generator_iff (gHell α)).mpr ⟨hcvx, gHell_one α, hcd⟩

private lemma hasDerivAt_gHell {α t : ℝ} (hα₁ : α ≠ 1) (ht : 0 < t) :
    HasDerivAt (gHell α) ((α / (α - 1)) * t ^ (α - 1)) t := by
  rw [show gHell α = fun x ↦ (x ^ α - 1) / (α - 1) from funext (gHell_def α)]
  exact (((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).sub_const 1).div_const
    (α - 1)).congr_deriv (by field_simp [sub_ne_zero.mpr hα₁])

/-- First derivative of `gHell α` on `(0, ∞)`. -/
theorem deriv_gHell {α t : ℝ} (hα₁ : α ≠ 1) (ht : 0 < t) :
    deriv (gHell α) t = (α / (α - 1)) * t ^ (α - 1) := (hasDerivAt_gHell hα₁ ht).deriv

/-- Second derivative of `gHell α` on `(0, ∞)`. -/
theorem iteratedDeriv_two_gHell {α t : ℝ} (hα₁ : α ≠ 1) (ht : 0 < t) :
    iteratedDeriv 2 (gHell α) t = α * t ^ (α - 2) :=
  iteratedDeriv_two_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ α * x ^ (α - 2))
    (fun _ ↦ hasDerivAt_gHell hα₁)
    (fun _ hx ↦ ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul
      (α / (α - 1))).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; field_simp [sub_ne_zero.mpr hα₁]))
    ht

/-- Second derivative of `gHell α` at `t = 1`. -/
@[simp, grind =] theorem iteratedDeriv_two_gHell_one {α : ℝ} (hα₁ : α ≠ 1) :
    iteratedDeriv 2 (gHell α) 1 = α := by simpa using iteratedDeriv_two_gHell hα₁ zero_lt_one

/-- Third derivative of `gHell α` on `(0, ∞)`. -/
theorem iteratedDeriv_three_gHell {α t : ℝ} (hα₁ : α ≠ 1) (ht : 0 < t) :
    iteratedDeriv 3 (gHell α) t = α * (α - 2) * t ^ (α - 3) :=
  iteratedDeriv_three_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ α * x ^ (α - 2))
    (f''' := fun x ↦ α * (α - 2) * x ^ (α - 3)) (fun _ ↦ hasDerivAt_gHell hα₁)
    (fun _ hx ↦ ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul
      (α / (α - 1))).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; field_simp [sub_ne_zero.mpr hα₁]))
    (fun _ hx ↦
      ((Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hx.ne')).const_mul α).congr_deriv
        (by rw [show α - 2 - 1 = α - 3 by ring]; ring)) ht

private lemma continuousWithinAt_gHell_third_right {α a : ℝ} (hα₁ : α ≠ 1) (ha : 0 < a) :
    ContinuousWithinAt (iteratedDeriv 3 (gHell α)) (Set.Ioi a) a :=
  (continuousAt_const.mul (continuousAt_id.rpow_const
    (Or.inl ha.ne'))).continuousWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun θ (hθ : a < θ) ↦
      iteratedDeriv_three_gHell hα₁ (ha.trans hθ)) (iteratedDeriv_three_gHell hα₁ ha)

private lemma gamma_gHell_lt_two {α ε m M : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hα₂ : α < 2)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = -m * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) ∧
      gammaInf (gHell α) ε m M = M * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) := by
  have hsplit := gamma_of_thirdDeriv_nonpos_mono (isD2Generator_gHell hα₀ hα₁).contDiff
    hε hm hM hmε
    (fun θ hθ ↦ by
      rw [iteratedDeriv_three_gHell hα₁ (hmε.trans hθ.1)]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα₀.le (by linarith))
        (Real.rpow_nonneg (hmε.trans hθ.1).le _))
    (fun x hx y _ hxy ↦ by
      have hx0 : 0 < x := hmε.trans_le hx.1
      have hr : y ^ (α - 3) ≤ x ^ (α - 3) := Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
      rw [iteratedDeriv_three_gHell hα₁ hx0, iteratedDeriv_three_gHell hα₁ (hx0.trans_le hxy)]
      nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ α * (2 - α) by nlinarith)])
    (continuousWithinAt_gHell_third_right hα₁ hmε)
  rwa [iteratedDeriv_three_gHell hα₁ hmε, show α - 3 = -(3 - α) by ring,
    Real.rpow_neg hmε.le, ← div_eq_mul_inv] at hsplit

private lemma gamma_gHell_two_lt_lt_three {α ε m M : ℝ} (hα₂ : 2 < α) (hα₃ : α < 3)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = M * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) ∧
      gammaInf (gHell α) ε m M = -m * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) := by
  have hα₀ : 0 < α := by linarith
  have hα₁ : α ≠ 1 := by linarith
  have hsplit := gammaSup_gammaInf_of_thirdDeriv_nonneg (isD2Generator_gHell hα₀ hα₁).contDiff
    hε hm hM hmε fun θ hθ ↦ by
      rw [iteratedDeriv_three_gHell hα₁ (hmε.trans hθ.1)]
      exact mul_nonneg (mul_nonneg hα₀.le (by linarith)) (Real.rpow_nonneg (hmε.trans hθ.1).le _)
  have hanti : AntitoneOn (iteratedDeriv 3 (gHell α)) (Set.Icc (1 - m * ε) (1 + M * ε)) :=
    fun x hx y _ hxy ↦ by
      have hx0 : 0 < x := hmε.trans_le hx.1
      have hr : y ^ (α - 3) ≤ x ^ (α - 3) := Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
      rw [iteratedDeriv_three_gHell hα₁ hx0, iteratedDeriv_three_gHell hα₁ (hx0.trans_le hxy)]
      exact mul_le_mul_of_nonneg_left hr (by nlinarith)
  rwa [sSup_image_Ioo_of_antitoneOn (by nlinarith) hanti
    (continuousWithinAt_gHell_third_right hα₁ hmε), iteratedDeriv_three_gHell hα₁ hmε,
    show α - 3 = -(3 - α) by ring, Real.rpow_neg hmε.le, ← div_eq_mul_inv] at hsplit

private lemma gamma_gHell_three_le {α ε m M : ℝ} (hα₃ : 3 ≤ α)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = M * (α * (α - 2) * (1 + M * ε) ^ (α - 3)) ∧
      gammaInf (gHell α) ε m M = -m * (α * (α - 2) * (1 + M * ε) ^ (α - 3)) := by
  have hα₀ : 0 < α := by linarith
  have hα₁ : α ≠ 1 := by linarith
  have hsplit := gammaSup_gammaInf_of_thirdDeriv_nonneg (isD2Generator_gHell hα₀ hα₁).contDiff
    hε hm hM hmε fun θ hθ ↦ by
      rw [iteratedDeriv_three_gHell hα₁ (hmε.trans hθ.1)]
      exact mul_nonneg (mul_nonneg hα₀.le (by linarith)) (Real.rpow_nonneg (hmε.trans hθ.1).le _)
  have hmono : MonotoneOn (iteratedDeriv 3 (gHell α)) (Set.Icc (1 - m * ε) (1 + M * ε)) :=
    fun x hx y _ hxy ↦ by
      have hx0 : 0 < x := hmε.trans_le hx.1
      rw [iteratedDeriv_three_gHell hα₁ hx0, iteratedDeriv_three_gHell hα₁ (hx0.trans_le hxy)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxy (by linarith)) (by nlinarith)
  have hmem : ∀ᶠ θ in 𝓝[Set.Iio (1 + M * ε)] (1 + M * ε), θ ∈ Set.Ioi (1 - m * ε) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by nlinarith))
  have hcont : ContinuousWithinAt (iteratedDeriv 3 (gHell α)) (Set.Iio (1 + M * ε)) (1 + M * ε) :=
    (continuousAt_const.mul (continuousAt_id.rpow_const
      (Or.inl (by nlinarith : (1 + M * ε) ≠ 0)))).continuousWithinAt.congr_of_eventuallyEq
      (hmem.mono fun θ hθ ↦ iteratedDeriv_three_gHell hα₁ (hmε.trans hθ))
      (iteratedDeriv_three_gHell hα₁ (by nlinarith))
  rwa [sSup_image_Ioo_of_monotoneOn (by nlinarith) hmono hcont,
    iteratedDeriv_three_gHell hα₁ (by nlinarith)] at hsplit

/-- Exact `gammaSup (gHell α) ε m M` for `0 < α < 2, α ≠ 1`. -/
theorem gammaSup_gHell_of_lt_two {α ε m M : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hα₂ : α < 2)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = -m * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) :=
  (gamma_gHell_lt_two hα₀ hα₁ hα₂ hε hm hM hmε).1

/-- Exact `gammaSup (gHell 2) ε m M = 0`. -/
theorem gammaSup_gHell_two {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    gammaSup (gHell 2) ε m M = 0 := by
  rw [show gHell 2 = gChiSq from funext fun x ↦ by rw [gHell_def, gChiSq_def]; norm_num]
  exact gammaSup_gChiSq hε hm hM

/-- Exact `gammaSup (gHell α) ε m M` for `2 < α < 3`. -/
theorem gammaSup_gHell_of_two_lt_lt_three {α ε m M : ℝ} (hα₂ : 2 < α) (hα₃ : α < 3)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = M * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) :=
  (gamma_gHell_two_lt_lt_three hα₂ hα₃ hε hm hM hmε).1

/-- Exact `gammaSup (gHell α) ε m M` for `3 ≤ α`. -/
theorem gammaSup_gHell_of_three_le {α ε m M : ℝ} (hα₃ : 3 ≤ α)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaSup (gHell α) ε m M = M * (α * (α - 2) * (1 + M * ε) ^ (α - 3)) :=
  (gamma_gHell_three_le hα₃ hε hm hM hmε).1

/-- In any local quasi-$\varepsilon$-neighborhood, `hellingerIntegral α P₁ P₀` is finite for all
`α > 0`. -/
theorem IsInLocalQuasiEps.hellingerIntegral_ne_top {Ω : Type*} [MeasurableSpace Ω] {α ε m M : ℝ}
    (hα₀ : 0 < α) {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) :
    InformationTheory.hellingerIntegral α P₁ P₀ ≠ ⊤ := by
  rcases le_or_gt α 1 with hα₁ | hα₁
  · exact ((InformationTheory.hellingerIntegral_le_one hα₁).trans_lt ENNReal.one_lt_top).ne
  · rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα₁ h.ac]
    have hae : ∀ᵐ x ∂P₀, P₁.rnDeriv P₀ x ^ α ≤ ENNReal.ofReal ((1 + M * ε) ^ α) := by
      filter_upwards [h.ae_bounded, P₁.rnDeriv_ne_top P₀] with x hx htop
      have hle : (P₁.rnDeriv P₀ x).toReal ≤ 1 + M * ε := by
        rw [show (P₁.rnDeriv P₀ x).toReal = 1 + ε * relPerturb ε P₁ P₀ x by
          rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ h.pos_eps.ne', one_mul]; ring]
        linarith [mul_le_mul_of_nonneg_left hx.2 h.pos_eps.le]
      rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg hle hα₀.le)
    refine ((lintegral_mono_ae hae).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

/-- Local reverse Pinsker inequality for order-$\alpha$ Hellinger divergence. -/
theorem hellinger_reverse_pinsker {Ω : Type*} [MeasurableSpace Ω] {α ε m M c : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc : ε * gammaSup (gHell α) ε m M / (3 * α) ≤ c) :
    Real.sqrt (deltaCoeff ε P₁ P₀ * hellingerOrderDiv α P₁ P₀ /
        (2 * α * (1 + c) * (max m M) ^ 2)) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
  have hg2 : iteratedDeriv 2 (gHell α) 1 = α := iteratedDeriv_two_gHell_one hα₁
  have hrev := (local_reverse_pinsker (isD2Generator_gHell hα₀ hα₁)
    (by rw [hg2]; exact hα₀) (c := c) h hmε (by rw [hg2]; exact hc)).2.2
  have hbridge : (InformationTheory.fDiv (gHell α) P₁ P₀).toReal = hellingerOrderDiv α P₁ P₀ := by
    rw [show gHell α = fun t ↦ (t ^ α - 1) / (α - 1) from funext (gHell_def α)]
    exact (hellingerOrderDiv_eq_toReal_fDiv hα₀ hα₁ h.ac (h.hellingerIntegral_ne_top hα₀)).symm
  rwa [hbridge, hg2, show 2 * (1 + c) * α * (max m M) ^ 2 =
    2 * α * (1 + c) * (max m M) ^ 2 by ring] at hrev

/-- Specialization of `hellinger_reverse_pinsker` at `ε = 1 / 10`, `max m M = 1`, `0 < α < 2`,
and `c = 1`. -/
theorem hellinger_reverse_pinsker_eps_tenth {Ω : Type*} [MeasurableSpace Ω] {α m M : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hα₂ : α < 2) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps (1 / 10) m M P₁ P₀) (hmax : max m M = 1) :
    (1 / 2 : ℝ) * Real.sqrt (deltaCoeff (1 / 10) P₁ P₀ * hellingerOrderDiv α P₁ P₀ / α) ≤
      ProbabilityTheory.probTvDist P₁ P₀ := by
  have hm1 : m ≤ 1 := hmax ▸ le_max_left m M
  have hmε : 0 < 1 - m * (1 / 10) := by linarith
  have hpow_lo : (729 / 1000 : ℝ) ≤ (1 - m * (1 / 10)) ^ (3 - α) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (x := (9 / 10 : ℝ))
      (by norm_num) (by norm_num) (by linarith : 3 - α ≤ 3)
    have h2 := Real.rpow_le_rpow (by norm_num)
      (by linarith : (9 / 10 : ℝ) ≤ 1 - m * (1 / 10)) (by linarith : 0 ≤ 3 - α)
    norm_num at h1; linarith
  have hc : (1 / 10 : ℝ) * gammaSup (gHell α) (1 / 10) m M / (3 * α) ≤ 1 := by
    rw [gammaSup_gHell_of_lt_two hα₀ hα₁ hα₂ h.pos_eps h.pos_m h.pos_M hmε,
      show (1 / 10 : ℝ) * (-m * (α * (α - 2) / (1 - m * (1 / 10)) ^ (3 - α))) / (3 * α) =
        m * (2 - α) / (30 * (1 - m * (1 / 10)) ^ (3 - α)) by field_simp [hα₀.ne']; ring,
      div_le_one (by positivity)]
    have hnum : m * (2 - α) ≤ 2 := by nlinarith [h.pos_m]
    nlinarith
  have hrev := hellinger_reverse_pinsker hα₀ hα₁ h hmε hc
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [← show (1 / 2 : ℝ) * Real.sqrt (deltaCoeff (1 / 10) P₁ P₀ * hellingerOrderDiv α P₁ P₀ / α) =
      Real.sqrt (deltaCoeff (1 / 10) P₁ P₀ * hellingerOrderDiv α P₁ P₀ /
        (2 * α * (1 + 1) * (max m M) ^ 2)) by
    rw [hmax, hhalf, ← Real.sqrt_mul (by norm_num)]; congr 1; ring] at hrev

end HellingerVsTV

/-! ### Section V.A.4: Forward KL vs Reverse KL -/

section KLvsRevKL

/-- Reverse KL generator $g_{\mathrm{revKL}}(t) = -\log_2 t$. -/
noncomputable def gRevKL (t : ℝ) : ℝ := -(Real.log t / Real.log 2)

/-- Definitional unfolding of `gRevKL`. -/
theorem gRevKL_def (t : ℝ) : gRevKL t = -(Real.log t / Real.log 2) := rfl

/-- Normalization of `gRevKL` at `t = 1`. -/
@[simp, grind =] theorem gRevKL_one : gRevKL 1 = 0 := by simp [gRevKL_def]

/-- `gRevKL` belongs to the second generator class $D_2$. -/
theorem isD2Generator_gRevKL : IsD2Generator gRevKL := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) gRevKL :=
    (strictConcaveOn_log_Ioi.concaveOn.neg.smul
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).congr fun t _ ↦ by
        simp [gRevKL_def, div_eq_inv_mul]
  have hcd : ContDiffOn ℝ 3 gRevKL (Set.Ioi 0) := fun t ht ↦
    ((contDiffAt_id.log (ne_of_gt ht)).div_const _).neg.contDiffWithinAt
  exact (isD2Generator_iff gRevKL).mpr ⟨hcvx, gRevKL_one, hcd⟩

private lemma hasDerivAt_gRevKL {t : ℝ} (ht : 0 < t) :
    HasDerivAt gRevKL (-(t * Real.log 2)⁻¹) t := by
  rw [show gRevKL = fun x ↦ -(Real.log x / Real.log 2) from funext gRevKL_def]
  exact (((hasDerivAt_log ht.ne').div_const (Real.log 2)).neg).congr_deriv
    (by rw [div_eq_inv_mul, mul_inv]; ring)

/-- First derivative of `gRevKL` on `(0, ∞)`. -/
theorem deriv_gRevKL {t : ℝ} (ht : 0 < t) : deriv gRevKL t = -(t * Real.log 2)⁻¹ :=
  (hasDerivAt_gRevKL ht).deriv

/-- First derivative of `gRevKL` at `t = 1`. -/
@[simp, grind =] theorem deriv_gRevKL_one : deriv gRevKL 1 = -(Real.log 2)⁻¹ := by
  simpa using deriv_gRevKL zero_lt_one

/-- Second derivative of `gRevKL` on `(0, ∞)`. -/
theorem iteratedDeriv_two_gRevKL {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 gRevKL t = (t ^ 2 * Real.log 2)⁻¹ :=
  iteratedDeriv_two_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ (x ^ 2 * Real.log 2)⁻¹)
    (fun _ ↦ hasDerivAt_gRevKL) (fun _ hx ↦ by
      rw [show (fun x ↦ -(x * Real.log 2)⁻¹) = fun x ↦ -(x⁻¹ / Real.log 2) from
        funext fun x ↦ by rw [div_eq_inv_mul, mul_inv]; ring]
      exact (((hasDerivAt_inv hx.ne').div_const (Real.log 2)).neg).congr_deriv
        (by rw [neg_div, neg_neg, div_eq_inv_mul, mul_inv]; ring)) ht

/-- Second derivative of `gRevKL` at `t = 1`. -/
@[simp, grind =] theorem iteratedDeriv_two_gRevKL_one :
    iteratedDeriv 2 gRevKL 1 = (Real.log 2)⁻¹ := by
  simpa using iteratedDeriv_two_gRevKL zero_lt_one

/-- Third derivative of `gRevKL` on `(0, ∞)`. -/
theorem iteratedDeriv_three_gRevKL {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 gRevKL t = -2 * (t ^ 3 * Real.log 2)⁻¹ :=
  iteratedDeriv_three_eq_of_hasDerivAt_Ioi (f'' := fun x ↦ (x ^ 2 * Real.log 2)⁻¹)
    (f''' := fun x ↦ -2 * (x ^ 3 * Real.log 2)⁻¹) (fun _ ↦ hasDerivAt_gRevKL)
    (fun _ hx ↦ by
      rw [show (fun x ↦ -(x * Real.log 2)⁻¹) = fun x ↦ -(x⁻¹ / Real.log 2) from
        funext fun x ↦ by rw [div_eq_inv_mul, mul_inv]; ring]
      exact (((hasDerivAt_inv hx.ne').div_const (Real.log 2)).neg).congr_deriv
        (by rw [neg_div, neg_neg, div_eq_inv_mul, mul_inv]; ring))
    (fun _ hx ↦ by
      rw [show (fun x ↦ (x ^ 2 * Real.log 2)⁻¹) = fun x ↦ (x ^ 2)⁻¹ / Real.log 2 from
        funext fun x ↦ by rw [div_eq_inv_mul, mul_inv]; ring]
      exact (((by simpa using hasDerivAt_pow 2 _ : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * _) _).inv
        (pow_ne_zero 2 hx.ne')).div_const (Real.log 2)).congr_deriv
        (by field_simp [hx.ne', (Real.log_pos one_lt_two).ne'])) ht

private lemma gamma_gRevKL_aux {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaSup gRevKL ε m M = 2 * m / ((1 - m * ε) ^ 3 * Real.log 2) ∧
      gammaInf gRevKL ε m M = -(2 * M) / ((1 - m * ε) ^ 3 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsplit := gamma_of_thirdDeriv_nonpos_mono isD2Generator_gRevKL.contDiff hε hm hM hmε
    (fun θ hθ ↦ by
      have hθ0 : 0 < θ := hmε.trans hθ.1
      rw [iteratedDeriv_three_gRevKL hθ0]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr (by positivity)))
    (fun x hx y _ hxy ↦ by
      have hx0 : 0 < x := hmε.trans_le hx.1
      rw [iteratedDeriv_three_gRevKL hx0, iteratedDeriv_three_gRevKL (hx0.trans_le hxy)]
      linarith [inv_anti₀ (mul_pos (pow_pos hx0 3) hlog2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxy 3) hlog2.le)])
    ((show ContinuousAt (fun θ : ℝ ↦ -2 * (θ ^ 3 * Real.log 2)⁻¹) (1 - m * ε) by
      fun_prop (disch := positivity)).continuousWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun θ (hθ : 1 - m * ε < θ) ↦
        iteratedDeriv_three_gRevKL (hmε.trans hθ)) (iteratedDeriv_three_gRevKL hmε))
  rw [iteratedDeriv_three_gRevKL hmε] at hsplit
  exact ⟨by rw [hsplit.1]; ring, by rw [hsplit.2]; ring⟩

/-- Exact evaluation of `gammaSup gRevKL ε m M` for `0 < 1 - m * ε`. -/
theorem gammaSup_gRevKL {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaSup gRevKL ε m M = 2 * m / ((1 - m * ε) ^ 3 * Real.log 2) :=
  (gamma_gRevKL_aux hε hm hM hmε).1

/-- Exact evaluation of `gammaInf gRevKL ε m M` for `0 < 1 - m * ε`. -/
theorem gammaInf_gRevKL {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    gammaInf gRevKL ε m M = -(2 * M) / ((1 - m * ε) ^ 3 * Real.log 2) :=
  (gamma_gRevKL_aux hε hm hM hmε).2

/-- In a local quasi-$\varepsilon$-neighborhood with `0 < 1 - m * ε`, `P₀` is also absolutely
continuous with respect to `P₁`. -/
theorem IsInLocalQuasiEps.ac_symm {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    P₀ ≪ P₁ := by
  have hae_pos : ∀ᵐ x ∂P₀, P₁.rnDeriv P₀ x ≠ 0 :=
    (h.ae_rnDeriv_pos hmε).mono fun _ hx h0 ↦ by simp [h0] at hx
  refine Measure.AbsolutelyContinuous.mk fun s hs hs1 ↦ ?_
  have hlint0 : ∫⁻ x in s, P₁.rnDeriv P₀ x ∂P₀ = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le s).trans_eq hs1) zero_le
  rw [setLIntegral_eq_zero_iff hs (P₁.measurable_rnDeriv P₀)] at hlint0
  have hae_not : ∀ᵐ x ∂P₀, x ∉ s :=
    (hae_pos.and hlint0).mono fun _ ⟨hp, hz⟩ hxs ↦ hp (hz hxs)
  simpa [ae_iff] using hae_not

private lemma toReal_fDiv_gRevKL {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    (InformationTheory.fDiv gRevKL P₁ P₀).toReal = klDivBase2 P₀ P₁ := by
  rw [show gRevKL = fun t ↦ -(Real.log 2)⁻¹ * Real.log t from
    funext fun t ↦ by rw [gRevKL_def]; ring]
  exact (klDivBase2_comm_eq_toReal_fDiv_neg_log h.ac (h.ac_symm hmε)).symm

private lemma kl_rev_kl_c_bounds {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    ε * gammaInf gKL ε m M / (3 * iteratedDeriv 2 gKL 1) = -(ε * M) / (3 * (1 - m * ε) ^ 2) ∧
      ε * gammaSup gKL ε m M / (3 * iteratedDeriv 2 gKL 1) = ε * m / (3 * (1 - m * ε) ^ 2) ∧
      ε * gammaInf gRevKL ε m M / (3 * iteratedDeriv 2 gRevKL 1) =
        -(2 * ε * M) / (3 * (1 - m * ε) ^ 3) ∧
      ε * gammaSup gRevKL ε m M / (3 * iteratedDeriv 2 gRevKL 1) =
        2 * ε * m / (3 * (1 - m * ε) ^ 3) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨?_, eps_mul_gammaSup_div_gKL hε hm hM hmε, ?_, ?_⟩
  · rw [gammaInf_gKL hε hm hM hmε, iteratedDeriv_two_gKL_one]; field_simp [hlog2, hmε.ne']
  · rw [gammaInf_gRevKL hε hm hM hmε, iteratedDeriv_two_gRevKL_one]; field_simp [hlog2, hmε.ne']
  · rw [gammaSup_gRevKL hε hm hM hmε, iteratedDeriv_two_gRevKL_one]; field_simp [hlog2, hmε.ne']

/-- Tight rational bounds on the ratio `klDivBase2 P₁ P₀ / klDivBase2 P₀ P₁` in a local
quasi-$\varepsilon$-neighborhood. -/
theorem kl_rev_kl_ratio_bounds {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) (hchi : 0 < chiSqDivReal P₁ P₀)
    (hden : 2 * ε * M < 3 * (1 - m * ε) ^ 3) :
    1 - (2 * ε * m + ε * M * (1 - m * ε)) / (3 * (1 - m * ε) ^ 3 + 2 * ε * m) ≤
        klDivBase2 P₁ P₀ / klDivBase2 P₀ P₁ ∧
      klDivBase2 P₁ P₀ / klDivBase2 P₀ P₁ ≤
        1 + (ε * m * (1 - m * ε) + 2 * ε * M) / (3 * (1 - m * ε) ^ 3 - 2 * ε * M) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg₁_pos : 0 < iteratedDeriv 2 gKL 1 := by
    rw [iteratedDeriv_two_gKL_one]; exact inv_pos.mpr hlog2
  have hg₂_pos : 0 < iteratedDeriv 2 gRevKL 1 := by
    rw [iteratedDeriv_two_gRevKL_one]; exact inv_pos.mpr hlog2
  have hcs := kl_rev_kl_c_bounds h.pos_eps h.pos_m h.pos_M hmε
  have hcBar₂_pos : 0 < 1 + -(2 * ε * M) / (3 * (1 - m * ε) ^ 3) := by
    rw [one_add_div (by positivity)]; exact div_pos (by linarith) (by positivity)
  have hrat := local_fDiv_ratio_bounds isD2Generator_gKL isD2Generator_gRevKL hg₁_pos hg₂_pos h hmε
    hchi hcBar₂_pos hcs.1.ge hcs.2.1.le hcs.2.2.1.ge hcs.2.2.2.le
  rw [toReal_fDiv_gKL, toReal_fDiv_gRevKL h hmε, iteratedDeriv_two_gKL_one,
    iteratedDeriv_two_gRevKL_one] at hrat
  set u : ℝ := 1 - m * ε
  have hden1 : 3 * u ^ 3 + 2 * ε * m ≠ 0 := by have : 0 < u := hmε; positivity [h.pos_eps, h.pos_m]
  have hden2 : 3 * u ^ 3 - 2 * ε * M ≠ 0 := (sub_pos.mpr hden).ne'
  have hfac1 : 1 + 2 * ε * m / (3 * u ^ 3) ≠ 0 := by
    have : 0 < u := hmε; positivity [h.pos_eps, h.pos_m]
  have hlo : (1 + -(ε * M) / (3 * u ^ 2)) * (Real.log 2)⁻¹ /
      ((1 + 2 * ε * m / (3 * u ^ 3)) * (Real.log 2)⁻¹) =
      1 - (2 * ε * m + ε * M * u) / (3 * u ^ 3 + 2 * ε * m) := by
    rw [one_sub_div hden1]; field_simp [hlog2.ne', hmε.ne', hden1, hfac1]; ring
  have hhi : (1 + ε * m / (3 * u ^ 2)) * (Real.log 2)⁻¹ /
      ((1 + -(2 * ε * M) / (3 * u ^ 3)) * (Real.log 2)⁻¹) =
      1 + (ε * m * u + 2 * ε * M) / (3 * u ^ 3 - 2 * ε * M) := by
    rw [one_add_div hden2]; field_simp [hlog2.ne', hmε.ne', hden2, hcBar₂_pos.ne']; ring
  rwa [hlo, hhi] at hrat

/-- Sason–Verdú ratio function $\kappa(t)$ comparing forward and reverse KL divergences. -/
noncomputable def verduKappa (t : ℝ) : ℝ :=
  (t * (Real.log t / Real.log 2) + (1 - t) / Real.log 2) /
    ((t - 1) / Real.log 2 - Real.log t / Real.log 2)

/-- Definitional unfolding of `verduKappa`. -/
theorem verduKappa_def (t : ℝ) :
    verduKappa t = (t * (Real.log t / Real.log 2) + (1 - t) / Real.log 2) /
      ((t - 1) / Real.log 2 - Real.log t / Real.log 2) := rfl

private noncomputable def verduKappaSmooth (t : ℝ) : ℝ := if t = 1 then 1 else verduKappa t

private lemma verduKappa_eq_natRatio (t : ℝ) :
    verduKappa t = (t * Real.log t + 1 - t) / (t - 1 - Real.log t) := by
  rw [verduKappa_def]; field_simp [(Real.log_pos one_lt_two).ne']; ring

private lemma sq_mul_log_sq_lt {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    t * (Real.log t) ^ 2 < (t - 1) ^ 2 := by
  set u := Real.sqrt t
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hu1 : u ≠ 1 := fun h ↦ ht1 (by rw [← Real.sq_sqrt ht.le]; simp [u, h])
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht.le
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 - 1 - 2 * x * Real.log x
  have hφ_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt φ (2 * (x - 1 - Real.log x)) x := by
    rw [show φ = fun y ↦ (y ^ 2 - 1) - 2 * (y * Real.log y) from funext fun y ↦ by dsimp [φ]; ring]
    exact (((hasDerivAt_pow 2 x).sub_const 1).sub
      ((hasDerivAt_mul_log hx.ne').const_mul 2)).congr_deriv (by ring)
  have hφ_mono : StrictMonoOn φ (Set.Ioi 0) := by
    refine strictMonoOn_Ioi_of_deriv_pos_ne_one (fun x hx ↦ ?_) (fun x hx hx1 ↦ ?_)
    · exact (hφ_deriv x hx).continuousAt.continuousWithinAt
    · rw [(hφ_deriv x hx).deriv]
      exact mul_pos two_pos (sub_pos.mpr (Real.log_lt_sub_one_of_pos hx hx1))
  have hsq_lt : (2 * u * Real.log u) ^ 2 < (u ^ 2 - 1) ^ 2 := by
    rcases lt_or_gt_of_ne hu1 with hlt | hgt
    · have h1 := hφ_mono hu zero_lt_one hlt
      have := mul_neg_of_pos_of_neg (mul_pos two_pos hu) (Real.log_neg hu hlt)
      simp only [φ, one_pow, sub_self, mul_one, Real.log_one, mul_zero] at h1; nlinarith
    · have h1 := hφ_mono zero_lt_one hu hgt
      have := mul_pos (mul_pos two_pos hu) (Real.log_pos hgt)
      simp only [φ, one_pow, sub_self, mul_one, Real.log_one, mul_zero] at h1; nlinarith
  have hlogt : Real.log t = 2 * Real.log u := by rw [← hu2, Real.log_pow]; norm_num
  rw [hlogt, show t * (2 * Real.log u) ^ 2 = (2 * u * Real.log u) ^ 2 by rw [← hu2]; ring]
  rwa [← hu2]

private lemma tendsto_verduKappaSmooth_one : Tendsto verduKappaSmooth (𝓝 (1 : ℝ)) (𝓝 1) := by
  let N : ℝ → ℝ := fun t ↦ t * Real.log t + (1 - t)
  let D : ℝ → ℝ := fun t ↦ t - 1 - Real.log t
  have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hN' : ∀ᶠ t in 𝓝[≠] (1 : ℝ), HasDerivAt N (Real.log t) t := by
    filter_upwards [hIoi] with t ht
    exact ((hasDerivAt_mul_log (Set.mem_Ioi.mp ht).ne').add
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).congr_deriv (by ring)
  have hD' : ∀ᶠ t in 𝓝[≠] (1 : ℝ), HasDerivAt D (1 - t⁻¹) t := by
    filter_upwards [hIoi] with t ht
    exact ((hasDerivAt_id t).sub_const 1).sub (hasDerivAt_log (Set.mem_Ioi.mp ht).ne')
  have hDne : ∀ᶠ t in 𝓝[≠] (1 : ℝ), (1 - t⁻¹) ≠ 0 := by
    filter_upwards [hIoi, self_mem_nhdsWithin] with t _ ht1
    exact sub_ne_zero.mpr (inv_ne_one.mpr ht1).symm
  have hN0 : Tendsto N (𝓝[≠] (1 : ℝ)) (𝓝 0) :=
    (((continuousAt_id.mul (continuousAt_id.log one_ne_zero)).add
      (continuousAt_const.sub continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by dsimp [N]; norm_num)
  have hD0 : Tendsto D (𝓝[≠] (1 : ℝ)) (𝓝 0) :=
    (((continuousAt_id.sub continuousAt_const).sub
      (continuousAt_id.log one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by dsimp [D]; norm_num)
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / (1 - t⁻¹)) (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    refine (tendsto_verduPsi_one.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hIoi, self_mem_nhdsWithin] with t (ht : 0 < t) (ht1 : t ≠ 1)
    rw [verduPsi_def, ite_eq_right ht1]; field_simp [ht.ne']
  refine tendsto_nhds_one_of_nhdsNE (by simp [verduKappaSmooth])
    ((HasDerivAt.lhopital_zero_nhdsNE hN' hD' hDne hN0 hD0 hdiv).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht1 : t ≠ 1)
  rw [verduKappaSmooth, ite_eq_right ht1, verduKappa_eq_natRatio]; dsimp [N, D]; ring_nf

private lemma hasDerivAt_verduKappaSmooth {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt verduKappaSmooth
      (((t - 1) ^ 2 - t * (Real.log t) ^ 2) / (t * (t - 1 - Real.log t) ^ 2)) t := by
  have hden : (t - 1 - Real.log t) ≠ 0 := (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht ht1)).ne'
  have hN : HasDerivAt (fun x ↦ x * Real.log x + 1 - x) (Real.log t) t := by
    rw [show (fun x ↦ x * Real.log x + 1 - x) = fun x ↦ x * Real.log x + (1 - x) from
      funext fun x ↦ by ring]
    exact ((hasDerivAt_mul_log ht.ne').add
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).congr_deriv (by ring)
  have hD : HasDerivAt (fun x ↦ x - 1 - Real.log x) (1 - t⁻¹) t :=
    ((hasDerivAt_id t).sub_const 1).sub (hasDerivAt_log ht.ne')
  have hq : HasDerivAt (fun x ↦ (x * Real.log x + 1 - x) / (x - 1 - Real.log x))
      (((t - 1) ^ 2 - t * (Real.log t) ^ 2) / (t * (t - 1 - Real.log t) ^ 2)) t :=
    (hN.fun_div hD hden).congr_deriv (by field_simp [ht.ne', hden]; ring)
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds ht1] with x (hx1 : x ≠ 1)
  rw [verduKappaSmooth, ite_eq_right hx1, verduKappa_eq_natRatio]

private lemma monotoneOn_verduKappaSmooth : MonotoneOn verduKappaSmooth (Set.Ioi 0) := by
  refine (strictMonoOn_Ioi_of_deriv_pos_ne_one (fun t ht ↦ ?_) (fun t ht ht1 ↦ ?_)).monotoneOn
  · by_cases ht1 : t = 1
    · subst ht1
      exact (tendsto_verduKappaSmooth_one.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [verduKappaSmooth])
    · exact (hasDerivAt_verduKappaSmooth ht ht1).continuousAt.continuousWithinAt
  · rw [(hasDerivAt_verduKappaSmooth ht ht1).deriv]
    exact div_pos (sub_pos.mpr (sq_mul_log_sq_lt ht ht1))
      (mul_pos ht (sq_pos_of_ne_zero (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht ht1)).ne'))

/-- Sason–Verdú $\kappa$-ratio bounds comparing forward and reverse KL divergences on
`[1 - m * ε, 1 + M * ε]`. -/
theorem kl_rev_kl_ratio_verduKappa_bounds {Ω : Type*} [MeasurableSpace Ω] {ε m M : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    verduKappa (1 - m * ε) * klDivBase2 P₀ P₁ ≤ klDivBase2 P₁ P₀ ∧
      klDivBase2 P₁ P₀ ≤ verduKappa (1 + M * ε) * klDivBase2 P₀ P₁ := by
  have hm1 : 1 - m * ε ≠ 1 := by nlinarith [h.pos_m, h.pos_eps]
  have hM1 : 1 + M * ε ≠ 1 := by nlinarith [h.pos_M, h.pos_eps]
  have hkap := fDiv_ratio_bounds_of_kappa_monotone isD2Generator_gKL isD2Generator_gRevKL
    verduKappaSmooth monotoneOn_verduKappaSmooth (fun t ht ↦ ?_) h hmε
  · rwa [toReal_fDiv_gKL, toReal_fDiv_gRevKL h hmε, verduKappaSmooth, ite_eq_right hm1,
      verduKappaSmooth, ite_eq_right hM1] at hkap
  · by_cases ht1 : t = 1; · subst ht1; simp [gKL_one, gRevKL_one]
    · have hden : (t - 1) / Real.log 2 - Real.log t / Real.log 2 ≠ 0 := by
        rw [← sub_div]; exact div_ne_zero (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht ht1)).ne'
          (Real.log_pos one_lt_two).ne'
      rw [verduKappaSmooth, ite_eq_right ht1, verduKappa_def, deriv_gKL_one, deriv_gRevKL_one,
        gKL_def, gRevKL_def, show -(Real.log t / Real.log 2) - -(Real.log 2)⁻¹ * (t - 1) =
          (t - 1) / Real.log 2 - Real.log t / Real.log 2 by rw [div_eq_inv_mul]; ring,
        div_mul_cancel₀ _ hden, div_eq_inv_mul]
      ring

end KLvsRevKL

/-! ### Section V.A.5: Pearson $\chi^2$-Divergence vs KL Divergence (Repaired) -/

section ChiSqVsKL

/-- Exact normalized cubic remainder thresholds for the pair `(gChiSq, gKL)`, using the repaired
factor `1 / 3` (rather than `(log₂ e) / 6`) for `gKL`. -/
theorem chiSq_kl_c_bounds {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    ε * gammaSup gChiSq ε m M / (3 * iteratedDeriv 2 gChiSq 1) = 0 ∧
      ε * gammaInf gChiSq ε m M / (3 * iteratedDeriv 2 gChiSq 1) = 0 ∧
      ε * gammaSup gKL ε m M / (3 * iteratedDeriv 2 gKL 1) = ε * m / (3 * (1 - m * ε) ^ 2) ∧
      ε * gammaInf gKL ε m M / (3 * iteratedDeriv 2 gKL 1) = -(ε * M) / (3 * (1 - m * ε) ^ 2) := by
  refine ⟨by rw [gammaSup_gChiSq hε hm hM, iteratedDeriv_two_gChiSq_one]; ring,
    by rw [gammaInf_gChiSq hε hm hM, iteratedDeriv_two_gChiSq_one]; ring,
    eps_mul_gammaSup_div_gKL hε hm hM hmε,
    by rw [gammaInf_gKL hε hm hM hmε, iteratedDeriv_two_gKL_one]
       field_simp [(Real.log_pos one_lt_two).ne', hmε.ne']⟩

/-- Repaired local ratio bounds comparing `chiSqDivReal P₁ P₀` and `klDivBase2 P₁ P₀`. -/
theorem chiSq_kl_ratio_bounds {Ω : Type*} [MeasurableSpace Ω] {ε m M c₂ cBar₂ : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) (hchi : 0 < chiSqDivReal P₁ P₀)
    (hcBar₂_pos : 0 < 1 + cBar₂)
    (hcBar₂ : cBar₂ ≤ -(ε * M) / (3 * (1 - m * ε) ^ 2))
    (hc₂ : ε * m / (3 * (1 - m * ε) ^ 2) ≤ c₂) :
    2 * Real.log 2 / (1 + c₂) ≤ chiSqDivReal P₁ P₀ / klDivBase2 P₁ P₀ ∧
      chiSqDivReal P₁ P₀ / klDivBase2 P₁ P₀ ≤ 2 * Real.log 2 / (1 + cBar₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg₁_pos : 0 < iteratedDeriv 2 gChiSq 1 := by rw [iteratedDeriv_two_gChiSq_one]; norm_num
  have hg₂_pos : 0 < iteratedDeriv 2 gKL 1 := by
    rw [iteratedDeriv_two_gKL_one]; exact inv_pos.mpr hlog2
  have hcs := chiSq_kl_c_bounds h.pos_eps h.pos_m h.pos_M hmε
  have hrat := local_fDiv_ratio_bounds isD2Generator_gChiSq isD2Generator_gKL hg₁_pos hg₂_pos
    (cBar₁ := 0) (c₁ := 0) (cBar₂ := cBar₂) (c₂ := c₂) h hmε hchi hcBar₂_pos
    hcs.2.1.ge hcs.1.le (hcBar₂.trans hcs.2.2.2.ge) (hcs.2.2.1.le.trans hc₂)
  rwa [toReal_fDiv_gChiSq, toReal_fDiv_gKL, iteratedDeriv_two_gChiSq_one,
    iteratedDeriv_two_gKL_one,
    show (1 + (0 : ℝ)) * 2 / ((1 + c₂) * (Real.log 2)⁻¹) = 2 * Real.log 2 / (1 + c₂) by
      field_simp [hlog2.ne']; ring,
    show (1 + (0 : ℝ)) * 2 / ((1 + cBar₂) * (Real.log 2)⁻¹) = 2 * Real.log 2 / (1 + cBar₂) by
      field_simp [hlog2.ne']; ring] at hrat

end ChiSqVsKL

/-! ### Section V.A.6: Order-$\alpha$ Hellinger Divergence vs KL Divergence (Repaired) -/

section HellingerVsKL

/-- Exact repaired `gammaInf (gHell α) ε m M` for `0 < α < 2, α ≠ 1`, with `(1 - m * ε) ^ (3 - α)`
in the denominator rather than `(1 + M * ε) ^ (3 - α)`. -/
theorem gammaInf_gHell_of_lt_two {α ε m M : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hα₂ : α < 2)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaInf (gHell α) ε m M = M * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) :=
  (gamma_gHell_lt_two hα₀ hα₁ hα₂ hε hm hM hmε).2

/-- Exact `gammaInf (gHell 2) ε m M = 0`. -/
theorem gammaInf_gHell_two {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) :
    gammaInf (gHell 2) ε m M = 0 := by
  rw [show gHell 2 = gChiSq from funext fun x ↦ by rw [gHell_def, gChiSq_def]; norm_num]
  exact gammaInf_gChiSq hε hm hM

/-- Exact `gammaInf (gHell α) ε m M` for `2 < α < 3`. -/
theorem gammaInf_gHell_of_two_lt_lt_three {α ε m M : ℝ} (hα₂ : 2 < α) (hα₃ : α < 3)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaInf (gHell α) ε m M = -m * (α * (α - 2) / (1 - m * ε) ^ (3 - α)) :=
  (gamma_gHell_two_lt_lt_three hα₂ hα₃ hε hm hM hmε).2

/-- Exact `gammaInf (gHell α) ε m M` for `3 ≤ α`. -/
theorem gammaInf_gHell_of_three_le {α ε m M : ℝ} (hα₃ : 3 ≤ α)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    gammaInf (gHell α) ε m M = -m * (α * (α - 2) * (1 + M * ε) ^ (α - 3)) :=
  (gamma_gHell_three_le hα₃ hε hm hM hmε).2

/-- Local ratio bounds comparing `hellingerOrderDiv α P₁ P₀` and `klDivBase2 P₁ P₀`. -/
theorem hellinger_kl_ratio_bounds {Ω : Type*} [MeasurableSpace Ω] {α ε m M cBar₁ c₁ cBar₂ c₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) (hchi : 0 < chiSqDivReal P₁ P₀)
    (hcBar₂_pos : 0 < 1 + cBar₂)
    (hc₁_lo : cBar₁ ≤ ε * gammaInf (gHell α) ε m M / (3 * α))
    (hc₁_hi : ε * gammaSup (gHell α) ε m M / (3 * α) ≤ c₁)
    (hc₂_lo : cBar₂ ≤ -(ε * M) / (3 * (1 - m * ε) ^ 2))
    (hc₂_hi : ε * m / (3 * (1 - m * ε) ^ 2) ≤ c₂) :
    α * Real.log 2 * (1 + cBar₁) / (1 + c₂) ≤
        hellingerOrderDiv α P₁ P₀ / klDivBase2 P₁ P₀ ∧
      hellingerOrderDiv α P₁ P₀ / klDivBase2 P₁ P₀ ≤
        α * Real.log 2 * (1 + c₁) / (1 + cBar₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg₁_eq : iteratedDeriv 2 (gHell α) 1 = α := iteratedDeriv_two_gHell_one hα₁
  have hg₂_pos : 0 < iteratedDeriv 2 gKL 1 := by
    rw [iteratedDeriv_two_gKL_one]; exact inv_pos.mpr hlog2
  have hcs := chiSq_kl_c_bounds h.pos_eps h.pos_m h.pos_M hmε
  have hrat := local_fDiv_ratio_bounds (isD2Generator_gHell hα₀ hα₁) isD2Generator_gKL
    (by rw [hg₁_eq]; exact hα₀) hg₂_pos
    (cBar₁ := cBar₁) (c₁ := c₁) (cBar₂ := cBar₂) (c₂ := c₂) h hmε hchi hcBar₂_pos
    (by rw [hg₁_eq]; exact hc₁_lo) (by rw [hg₁_eq]; exact hc₁_hi)
    (hc₂_lo.trans hcs.2.2.2.ge) (hcs.2.2.1.le.trans hc₂_hi)
  have h1 : (InformationTheory.fDiv (gHell α) P₁ P₀).toReal = hellingerOrderDiv α P₁ P₀ := by
    rw [show gHell α = fun t ↦ (t ^ α - 1) / (α - 1) from funext (gHell_def α)]
    exact (hellingerOrderDiv_eq_toReal_fDiv hα₀ hα₁ h.ac (h.hellingerIntegral_ne_top hα₀)).symm
  rwa [h1, toReal_fDiv_gKL, hg₁_eq, iteratedDeriv_two_gKL_one,
    show (1 + cBar₁) * α / ((1 + c₂) * (Real.log 2)⁻¹) =
      α * Real.log 2 * (1 + cBar₁) / (1 + c₂) by field_simp [hlog2.ne'],
    show (1 + c₁) * α / ((1 + cBar₂) * (Real.log 2)⁻¹) =
      α * Real.log 2 * (1 + c₁) / (1 + cBar₂) by field_simp [hlog2.ne']] at hrat

end HellingerVsKL

end Papers.arxiv_2406_00939
