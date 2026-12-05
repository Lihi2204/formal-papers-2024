module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import PaperLib.NumericalAnalysis.FiniteVolume.ScalarRiemannEntropy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Flux Estimates and Riemann-Fan Entropy Inequalities

Analytic properties of directional Lipschitz fluxes, strict convex entropies, Tadmor
entropy-conservative (EC) spatial and temporal two-point fluxes, and discrete invariant-domain
and entropy inequalities (Lemma 2.1, Lemma 2.2, Remark 2.3, and interface flux comparisons) for
`arXiv:2406.14317`. All theorems rely only on standard Lean axioms.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `eq:flux_lipschitz_cst` (L193), `eq:entropy_conserv_flux` (L450),
  - `th:hec_over_fan` / Lemma 2.1 (L456–497), `th:ineq_oleta` / Lemma 2.2 (L500–517),
  - `rk:square_entropy1` / Remark 2.3 (L520–522), `eq:condition_on_dkappa` (L595),
  - `eq:bound_partial_hec` (L681–685), `eq:EC_time_flux` (L831–843).
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.FiniteVolume

/-! ### 1. Physical Flux Lipschitz Bridges -/

section FluxLipschitz

/-- Norm Lipschitz bound `‖f uR - f uL‖ ≤ Lf * |uR - uL|` on `[m, M]`. -/
theorem norm_flux_sub_le_of_isFluxLipschitzOn {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {uL uR : ℝ}
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    ‖f uR - f uL‖ ≤ Lf * |uR - uL| := by
  obtain ⟨hLf, hdir⟩ := (isFluxLipschitzOn_iff f m M Lf).mp hf
  by_cases h0 : f uR - f uL = 0
  · rw [h0, norm_zero]; exact mul_nonneg hLf (abs_nonneg _)
  · set v := f uR - f uL; set n : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr h0
    have hn : ‖n‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hinner : ⟪v, n⟫_ℝ = ‖v‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    have hbd := hdir uL huL uR huR n hn; rwa [hinner, abs_of_pos hv_pos] at hbd

/-- Arbitrary-direction inner-product Lipschitz estimate on `[m, M]`. -/
theorem abs_inner_flux_sub_le_of_isFluxLipschitzOn {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m M Lf : ℝ} (hf : IsFluxLipschitzOn f m M Lf) {uL uR : ℝ}
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (n : EuclideanSpace ℝ (Fin 2)) :
    |⟪f uR - f uL, n⟫_ℝ| ≤ Lf * ‖n‖ * |uR - uL| :=
  ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_flux_sub_le_of_isFluxLipschitzOn hf huL huR) (norm_nonneg n))).trans_eq (by ring)

/-- Equivalence between `IsFluxLipschitzOn f m M Lf` and `LipschitzOnWith Lf.toNNReal`. -/
theorem isFluxLipschitzOn_iff_lipschitzOnWith {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ} :
    IsFluxLipschitzOn f m M Lf ↔ 0 ≤ Lf ∧ LipschitzOnWith Lf.toNNReal f (Set.Icc m M) := by
  rw [isFluxLipschitzOn_iff]
  refine ⟨fun ⟨hLf, hdir⟩ ↦ ⟨hLf, lipschitzOnWith_iff_norm_sub_le.mpr fun uR huR uL huL ↦ ?_⟩,
    fun ⟨hLf, hLip⟩ ↦ ⟨hLf, fun uL huL uR huR n hn ↦ ?_⟩⟩
  · rw [Real.coe_toNNReal Lf hLf, Real.norm_eq_abs]
    exact norm_flux_sub_le_of_isFluxLipschitzOn
      ((isFluxLipschitzOn_iff f m M Lf).mpr ⟨hLf, hdir⟩) huL huR
  · calc |⟪f uR - f uL, n⟫_ℝ| ≤ ‖f uR - f uL‖ * ‖n‖ := abs_real_inner_le_norm _ _
      _ = ‖f uR - f uL‖ := by rw [hn, mul_one]
      _ ≤ (Lf.toNNReal : ℝ) * ‖uR - uL‖ := lipschitzOnWith_iff_norm_sub_le.mp hLip huR huL
      _ = Lf * |uR - uL| := by rw [Real.coe_toNNReal Lf hLf, Real.norm_eq_abs]

/-- Continuity of a directionally Lipschitz physical flux on `[m, M]`. -/
theorem continuousOn_of_isFluxLipschitzOn {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) : ContinuousOn f (Set.Icc m M) :=
  (isFluxLipschitzOn_iff_lipschitzOnWith.mp hf).2.continuousOn

end FluxLipschitz

/-! ### 2. Strict Convex Entropy, Inverse Variable, and Ratio Bound -/

section StrictConvexEntropy

private lemma contDiff_one_deriv {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp h).2.2

/-- First-derivative relation `HasDerivAt ϑ (entropyVar ϑ u) u`. -/
theorem hasDerivAt_entropy {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    HasDerivAt ϑ (entropyVar ϑ u) u := by
  rw [entropyVar_apply]
  exact (((isStrictConvexEntropy_iff ϑ).mp hϑ).1.differentiable
    (by norm_num)).differentiableAt.hasDerivAt

/-- Second-derivative relation `HasDerivAt (entropyVar ϑ) (deriv (deriv ϑ) u) u`. -/
theorem hasDerivAt_entropyVar {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    HasDerivAt (entropyVar ϑ) (deriv (deriv ϑ) u) u := by
  rw [entropyVar_def]
  exact ((contDiff_one_deriv ((isStrictConvexEntropy_iff ϑ).mp hϑ).1).differentiable
    one_ne_zero).differentiableAt.hasDerivAt

/-- Global continuity of `entropyVar ϑ`. -/
theorem continuous_entropyVar {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) :
    Continuous (entropyVar ϑ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_entropyVar hϑ u).continuousAt

/-- Global continuity of `deriv (deriv ϑ)`. -/
theorem continuous_deriv2_entropy {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) :
    Continuous (deriv (deriv ϑ)) :=
  (contDiff_one_deriv ((isStrictConvexEntropy_iff ϑ).mp hϑ).1).continuous_deriv le_rfl

/-- Strict monotonicity of `entropyVar ϑ`. -/
theorem strictMono_entropyVar {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) :
    StrictMono (entropyVar ϑ) :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_entropyVar hϑ u).deriv]; exact ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 u

/-- Global convexity of a strictly convex `C²` entropy `ϑ`. -/
theorem convexOn_entropy {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) : ConvexOn ℝ Set.univ ϑ := by
  obtain ⟨hcd, hpos⟩ := (isStrictConvexEntropy_iff ϑ).mp hϑ
  refine convexOn_of_deriv2_nonneg convex_univ hcd.continuous.continuousOn
    (hcd.differentiable (by norm_num)).differentiableOn
    ((contDiff_one_deriv hcd).differentiable one_ne_zero).differentiableOn fun u _ ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using (hpos u).le

/-- First-order convexity inequality `entropyVar ϑ a * (b - a) ≤ ϑ b - ϑ a`. -/
theorem entropy_sub_ge_mul {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (a b : ℝ) :
    entropyVar ϑ a * (b - a) ≤ ϑ b - ϑ a := by
  have hc : Continuous ϑ := ((isStrictConvexEntropy_iff ϑ).mp hϑ).1.continuous
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc_oo, hsl⟩ := exists_hasDerivAt_eq_slope ϑ (entropyVar ϑ) hab hc.continuousOn
      (fun x _ ↦ hasDerivAt_entropy hϑ x)
    rw [show ϑ b - ϑ a = entropyVar ϑ c * (b - a) by
      rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]]
    exact mul_le_mul_of_nonneg_right ((strictMono_entropyVar hϑ).monotone hc_oo.1.le)
      (sub_nonneg.mpr hab.le)
  · simp
  · obtain ⟨c, hc_oo, hsl⟩ := exists_hasDerivAt_eq_slope ϑ (entropyVar ϑ) hba hc.continuousOn
      (fun x _ ↦ hasDerivAt_entropy hϑ x)
    have hmul : ϑ a - ϑ b = entropyVar ϑ c * (a - b) := by
      rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')]
    linarith [mul_le_mul_of_nonneg_right ((strictMono_entropyVar hϑ).monotone hc_oo.2.le)
      (sub_nonneg.mpr hba.le)]

/-- Left inverse identity `entropyInv ϑ (entropyVar ϑ u) = u`. -/
theorem entropyInv_entropyVar {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    entropyInv ϑ (entropyVar ϑ u) = u := by
  rw [entropyInv_apply]; exact Function.leftInverse_invFun (strictMono_entropyVar hϑ).injective u

private lemma exists_entropyVar_eq_of_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR w : ℝ} (hw : w ∈ Set.uIcc (entropyVar ϑ uL) (entropyVar ϑ uR)) :
    ∃ u ∈ Set.uIcc uL uR, entropyVar ϑ u = w :=
  intermediate_value_uIcc (continuous_entropyVar hϑ).continuousOn hw

/-- Right inverse identity on `Set.uIcc (entropyVar ϑ uL) (entropyVar ϑ uR)`. -/
theorem entropyVar_entropyInv_of_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR w : ℝ} (hw : w ∈ Set.uIcc (entropyVar ϑ uL) (entropyVar ϑ uR)) :
    entropyVar ϑ (entropyInv ϑ w) = w := by
  obtain ⟨u, _, hu⟩ := exists_entropyVar_eq_of_mem_uIcc hϑ hw; rw [← hu, entropyInv_entropyVar hϑ]

/-- Image containment `entropyInv ϑ w ∈ Set.uIcc uL uR`. -/
theorem entropyInv_mem_uIcc_of_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR w : ℝ} (hw : w ∈ Set.uIcc (entropyVar ϑ uL) (entropyVar ϑ uR)) :
    entropyInv ϑ w ∈ Set.uIcc uL uR := by
  obtain ⟨u, hu_mem, hu⟩ := exists_entropyVar_eq_of_mem_uIcc hϑ hw
  rwa [← hu, entropyInv_entropyVar hϑ]

private lemma convexComb_mem_uIcc {a b θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    θ * b + (1 - θ) * a ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]; rcases le_total a b with hab | hba
  · left; exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · right; exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩

/-- Path containment `entropyInv ϑ (θ * vR + (1 - θ) * vL) ∈ Set.uIcc uL uR` for `θ ∈ [0, 1]`. -/
theorem entropyInv_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {uL uR θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) ∈ Set.uIcc uL uR :=
  entropyInv_mem_uIcc_of_mem_uIcc hϑ (convexComb_mem_uIcc hθ)

/-- Path inversion `entropyVar ϑ (entropyInv ϑ (θ * vR + (1 - θ) * vL)) = θ * vR + (1 - θ) * vL`.
-/
theorem entropyVar_entropyInv_convexComb {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    entropyVar ϑ (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)) =
      θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL :=
  entropyVar_entropyInv_of_mem_uIcc hϑ (convexComb_mem_uIcc hθ)

private lemma entropyInv_mem_Ioo_of_Ioo {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR θ : ℝ} (hne : uL ≠ uR) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) ∈
      Set.Ioo (min uL uR) (max uL uR) := by
  have hw_v := entropyVar_entropyInv_convexComb (uL := uL) (uR := uR) hϑ ⟨hθ.1.le, hθ.2.le⟩
  rcases ne_iff_lt_or_gt.mp hne with hLR | hRL
  · have hv := strictMono_entropyVar hϑ hLR
    rw [min_eq_left hLR.le, max_eq_right hLR.le]
    exact ⟨(strictMono_entropyVar hϑ).lt_iff_lt.mp (by rw [hw_v]; nlinarith [hθ.1, hθ.2, hv]),
      (strictMono_entropyVar hϑ).lt_iff_lt.mp (by rw [hw_v]; nlinarith [hθ.1, hθ.2, hv])⟩
  · have hv := strictMono_entropyVar hϑ hRL
    rw [min_eq_right hRL.le, max_eq_left hRL.le]
    exact ⟨(strictMono_entropyVar hϑ).lt_iff_lt.mp (by rw [hw_v]; nlinarith [hθ.1, hθ.2, hv]),
      (strictMono_entropyVar hϑ).lt_iff_lt.mp (by rw [hw_v]; nlinarith [hθ.1, hθ.2, hv])⟩

/-- Local continuity of `entropyInv ϑ` at `entropyVar ϑ u`. -/
theorem continuousAt_entropyInv {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    ContinuousAt (entropyInv ϑ) (entropyVar ϑ u) := by
  rw [Metric.continuousAt_iff]; intro ε hε; set v := entropyVar ϑ u
  have hv_lo := strictMono_entropyVar hϑ (by linarith : u - ε < u)
  have hv_hi := strictMono_entropyVar hϑ (by linarith : u < u + ε)
  refine ⟨min (v - entropyVar ϑ (u - ε)) (entropyVar ϑ (u + ε) - v),
    lt_min (sub_pos.mpr hv_lo) (sub_pos.mpr hv_hi), fun {w} hw ↦ ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have hlo : entropyVar ϑ (u - ε) < w := by
    linarith [(abs_lt.mp hw).1, min_le_left (v - entropyVar ϑ (u - ε)) (entropyVar ϑ (u + ε) - v)]
  have hhi : w < entropyVar ϑ (u + ε) := by
    linarith [(abs_lt.mp hw).2, min_le_right (v - entropyVar ϑ (u - ε)) (entropyVar ϑ (u + ε) - v)]
  have hv_inv := entropyVar_entropyInv_of_mem_uIcc hϑ (uL := u - ε) (uR := u + ε)
    (by rw [Set.uIcc_of_le (hv_lo.le.trans hv_hi.le)]; exact ⟨hlo.le, hhi.le⟩)
  have hlt1 : u - ε < entropyInv ϑ w :=
    lt_of_not_ge fun h ↦ by linarith [(strictMono_entropyVar hϑ).monotone h]
  have hlt2 : entropyInv ϑ w < u + ε :=
    lt_of_not_ge fun h ↦ by linarith [(strictMono_entropyVar hϑ).monotone h]
  rw [entropyInv_entropyVar hϑ u]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Derivative of `entropyInv ϑ` at `entropyVar ϑ u`: `(deriv (deriv ϑ) u)⁻¹`. -/
theorem hasDerivAt_entropyInv {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    HasDerivAt (entropyInv ϑ) (deriv (deriv ϑ) u)⁻¹ (entropyVar ϑ u) := by
  have hv_lo := strictMono_entropyVar hϑ (by linarith : u - 1 < u)
  have hv_hi := strictMono_entropyVar hϑ (by linarith : u < u + 1)
  have hloc : ∀ᶠ y in 𝓝 (entropyVar ϑ u), entropyVar ϑ (entropyInv ϑ y) = y := by
    filter_upwards [Ioo_mem_nhds hv_lo hv_hi] with y hy
    exact entropyVar_entropyInv_of_mem_uIcc hϑ (uL := u - 1) (uR := u + 1)
      (by rw [Set.uIcc_of_le (hv_lo.le.trans hv_hi.le)]; exact ⟨hy.1.le, hy.2.le⟩)
  have hderiv : HasDerivAt (entropyVar ϑ) (deriv (deriv ϑ) u)
      (entropyInv ϑ (entropyVar ϑ u)) := by
    rw [entropyInv_entropyVar hϑ u]; exact hasDerivAt_entropyVar hϑ u
  exact HasDerivAt.of_local_left_inverse (continuousAt_entropyInv hϑ u) hderiv
    (((isStrictConvexEntropy_iff ϑ).mp hϑ).2 u).ne' hloc

/-- Continuity of `θ ↦ entropyInv ϑ (θ * vR + (1 - θ) * vL)` on `[0, 1]`. -/
theorem continuousOn_entropyInv_comp {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    ContinuousOn (fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL))
      (Set.Icc 0 1) := by
  intro θ hθ
  obtain ⟨u, _, hu⟩ := exists_entropyVar_eq_of_mem_uIcc hϑ (convexComb_mem_uIcc hθ)
  have hc : ContinuousAt (entropyInv ϑ) (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) := by
    rw [← hu]; exact continuousAt_entropyInv hϑ u
  exact (hc.comp_of_eq (by fun_prop : Continuous fun t : ℝ ↦
    t * entropyVar ϑ uR + (1 - t) * entropyVar ϑ uL).continuousAt rfl).continuousWithinAt

private lemma entropyVar_sub_eq_deriv2_mul {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hne : a ≠ b) :
    ∃ c ∈ Set.Icc m M, entropyVar ϑ a - entropyVar ϑ b = deriv (deriv ϑ) c * (a - b) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc_oo, hc_sl⟩ := exists_hasDerivAt_eq_slope (entropyVar ϑ) (deriv (deriv ϑ))
      hlt (continuous_entropyVar hϑ).continuousOn fun x _ ↦ hasDerivAt_entropyVar hϑ x
    have hmul : entropyVar ϑ b - entropyVar ϑ a = deriv (deriv ϑ) c * (b - a) := by
      rw [hc_sl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    exact ⟨c, ⟨ha.1.trans hc_oo.1.le, hc_oo.2.le.trans hb.2⟩, by linarith⟩
  · obtain ⟨c, hc_oo, hc_sl⟩ := exists_hasDerivAt_eq_slope (entropyVar ϑ) (deriv (deriv ϑ))
      hgt (continuous_entropyVar hϑ).continuousOn fun x _ ↦ hasDerivAt_entropyVar hϑ x
    exact ⟨c, ⟨hb.1.trans hc_oo.1.le, hc_oo.2.le.trans ha.2⟩,
      by rw [hc_sl, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]⟩

/-- Nonnegativity of `entropyRatioBound ϑ m M`. -/
theorem entropyRatioBound_nonneg {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (m M : ℝ) :
    0 ≤ entropyRatioBound ϑ m M := by
  rw [entropyRatioBound_def]
  refine Real.sSup_nonneg fun r ⟨uR, _, uL, _, hne, hr⟩ ↦ ?_; subst hr
  have hd2 := (((isStrictConvexEntropy_iff ϑ).mp hϑ).2 uR).le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd2 (sub_neg.mpr hlt).le)
      (sub_neg.mpr (strictMono_entropyVar hϑ hlt)).le
  · exact div_nonneg (mul_nonneg hd2 (sub_pos.mpr hgt).le)
      (sub_pos.mpr (strictMono_entropyVar hϑ hgt)).le

/-- Upper boundedness of the defining set of `entropyRatioBound ϑ m M`. -/
theorem bddAbove_entropyRatioSet {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (m M : ℝ) :
    BddAbove { r : ℝ | ∃ uR ∈ Set.Icc m M, ∃ uL ∈ Set.Icc m M, uR ≠ uL ∧
      r = deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) } := by
  by_cases hmM : m ≤ M
  · obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, left_mem_Icc.mpr hmM⟩
      (continuous_deriv2_entropy hϑ).continuousOn
    obtain ⟨xmin, _, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hmM⟩
      (continuous_deriv2_entropy hϑ).continuousOn
    refine ⟨deriv (deriv ϑ) xmax / deriv (deriv ϑ) xmin, fun r ⟨uR, huR, uL, huL, hne_u, hr⟩ ↦ ?_⟩
    subst hr; obtain ⟨c, hc_mem, hc_eq⟩ := entropyVar_sub_eq_deriv2_mul hϑ huR huL hne_u
    have hc_pos := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 c
    rw [hc_eq, show deriv (deriv ϑ) uR * (uR - uL) / (deriv (deriv ϑ) c * (uR - uL)) =
        deriv (deriv ϑ) uR / deriv (deriv ϑ) c by field_simp [sub_ne_zero.mpr hne_u, hc_pos.ne']]
    exact div_le_div₀ (((isStrictConvexEntropy_iff ϑ).mp hϑ).2 xmax).le
      (hxmax huR) (((isStrictConvexEntropy_iff ϑ).mp hϑ).2 xmin) (hxmin hc_mem)
  · refine ⟨0, fun r ⟨uR, huR, _⟩ ↦ absurd (huR.1.trans huR.2) hmM⟩

/-- Lower bound `1 ≤ entropyRatioBound ϑ m M` whenever `m < M`. -/
theorem one_le_entropyRatioBound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M : ℝ} (hmM : m < M) : 1 ≤ entropyRatioBound ϑ m M := by
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, left_mem_Icc.mpr hmM.le⟩
    (continuous_deriv2_entropy hϑ).continuousOn
  obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ Set.Icc m M, xmax ≠ y :=
    if hxm : xmax = m then ⟨M, right_mem_Icc.mpr hmM.le, fun h ↦ hmM.ne (hxm ▸ h)⟩
    else ⟨m, left_mem_Icc.mpr hmM.le, hxm⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := entropyVar_sub_eq_deriv2_mul hϑ hxmax_mem hy_mem hy_ne
  have hc_pos := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 c
  have hge1 : 1 ≤ deriv (deriv ϑ) xmax * (xmax - y) / (entropyVar ϑ xmax - entropyVar ϑ y) := by
    rw [hc_eq, show deriv (deriv ϑ) xmax * (xmax - y) / (deriv (deriv ϑ) c * (xmax - y)) =
        deriv (deriv ϑ) xmax / deriv (deriv ϑ) c by field_simp [sub_ne_zero.mpr hy_ne, hc_pos.ne']]
    exact (one_le_div hc_pos).mpr (hxmax hc_mem)
  rw [entropyRatioBound_def]
  exact hge1.trans (le_csSup (bddAbove_entropyRatioSet hϑ m M)
    ⟨xmax, hxmax_mem, y, hy_mem, hy_ne, rfl⟩)

/-- Pointwise ratio bound `deriv (deriv ϑ) uR * |uR - uL| ≤ L_u * |vR - vL|` on `[m, M]`. -/
theorem deriv2_mul_abs_sub_le_entropyRatioBound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    deriv (deriv ϑ) uR * |uR - uL| ≤
      entropyRatioBound ϑ m M * |entropyVar ϑ uR - entropyVar ϑ uL| := by
  by_cases heq : uR = uL
  · simp [heq]
  · have hle := le_csSup (bddAbove_entropyRatioSet hϑ m M) ⟨uR, huR, uL, huL, heq, rfl⟩
    rw [← entropyRatioBound_def] at hle
    have hv_ne := sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne heq)
    have hratio : deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) =
        deriv (deriv ϑ) uR * |uR - uL| / |entropyVar ϑ uR - entropyVar ϑ uL| := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr (strictMono_entropyVar hϑ hlt)),
          mul_neg, neg_div_neg_eq]
      · rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr (strictMono_entropyVar hϑ hgt))]
    rwa [hratio, div_le_iff₀ (abs_pos.mpr hv_ne)] at hle

end StrictConvexEntropy

/-! ### 3. Entropy-Conservative Spatial and Temporal Two-Point Fluxes -/

section ECFluxSection

private lemma fluxInnerPot_eq {f : ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ} {a b : ℝ}
    (hint : IntervalIntegrable (fun w ↦ g w • f w) volume a b) (n : EuclideanSpace ℝ (Fin 2)) :
    ⟪∫ w in a..b, g w • f w, n⟫_ℝ = ∫ w in a..b, g w * ⟪f w, n⟫_ℝ := by
  have hlin := ((innerSL ℝ n).intervalIntegral_comp_comm hint).symm
  simp only [innerSL_apply_apply] at hlin
  rw [real_inner_comm]
  exact hlin.trans (intervalIntegral.integral_congr fun w _ ↦ by
    rw [real_inner_smul_right, real_inner_comm n])

/-- Diagonal consistency `ecFlux ϑ f u u n = ⟪f u, n⟫_ℝ`. -/
theorem ecFlux_self {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ecFlux ϑ f u u n = ⟪f u, n⟫_ℝ := by
  rw [ecFlux_apply]
  have hcon : (fun θ : ℝ ↦ ⟪f (entropyInv ϑ (θ * entropyVar ϑ u +
      (1 - θ) * entropyVar ϑ u)), n⟫_ℝ) = fun _ ↦ ⟪f u, n⟫_ℝ := by
    ext θ; rw [show θ * entropyVar ϑ u + (1 - θ) * entropyVar ϑ u = entropyVar ϑ u by ring,
      entropyInv_entropyVar hϑ]
  rw [hcon, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Symmetry `ecFlux ϑ f uL uR n = ecFlux ϑ f uR uL n`. -/
theorem ecFlux_symm (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ecFlux ϑ f uL uR n = ecFlux ϑ f uR uL n := by
  rw [ecFlux_apply, ecFlux_apply]
  have heq : (fun θ : ℝ ↦ ⟪f (entropyInv ϑ (θ * entropyVar ϑ uR +
      (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ) = fun θ ↦ ⟪f (entropyInv ϑ
      ((1 - θ) * entropyVar ϑ uL + (1 - (1 - θ)) * entropyVar ϑ uR)), n⟫_ℝ := by
    ext θ; congr 3; ring
  rw [heq, intervalIntegral.integral_comp_sub_left
    (fun t ↦ ⟪f (entropyInv ϑ (t * entropyVar ϑ uL + (1 - t) * entropyVar ϑ uR)), n⟫_ℝ) 1]
  simp

/-- Homogeneity of `ecFlux` in `n`. -/
theorem ecFlux_smul_dir (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ecFlux ϑ f uL uR (c • n) = c * ecFlux ϑ f uL uR n := by
  rw [ecFlux_apply, ecFlux_apply, ← intervalIntegral.integral_const_mul]
  congr 1 with θ; rw [inner_smul_right]

private lemma intervalIntegrable_ecFlux_integrand {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {uL uR : ℝ} (hf : ContinuousOn f (Set.uIcc uL uR))
    (n : EuclideanSpace ℝ (Fin 2)) :
    IntervalIntegrable (fun θ ↦
      ⟪f (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    ((hf.comp (continuousOn_entropyInv_comp hϑ uL uR)
      fun _ hθ ↦ entropyInv_mem_uIcc hϑ hθ).inner (𝕜 := ℝ) (continuousOn_const (c := n)))

/-- Additivity of `ecFlux` in `n`. -/
theorem ecFlux_add_dir {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {uL uR : ℝ} (hf : ContinuousOn f (Set.uIcc uL uR))
    (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    ecFlux ϑ f uL uR (n₁ + n₂) = ecFlux ϑ f uL uR n₁ + ecFlux ϑ f uL uR n₂ := by
  rw [ecFlux_apply, ecFlux_apply, ecFlux_apply,
    ← intervalIntegral.integral_add (intervalIntegrable_ecFlux_integrand hϑ hf n₁)
      (intervalIntegrable_ecFlux_integrand hϑ hf n₂)]
  congr 1 with θ; rw [inner_add_right]

private lemma integral_mem_uIcc_of_forall {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hb : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g θ ∈ Set.uIcc a b) :
    ∫ θ in (0 : ℝ)..1, g θ ∈ Set.uIcc a b := by
  have hlo : min a b ≤ ∫ θ in (0 : ℝ)..1, g θ := (intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const hg fun θ hθ ↦ (Set.mem_uIcc.mp (hb θ hθ)).elim
      (fun h ↦ (min_le_left a b).trans h.1) (fun h ↦ (min_le_right a b).trans h.1)).trans_eq'
    (by simp)
  have hhi : ∫ θ in (0 : ℝ)..1, g θ ≤ max a b := (intervalIntegral.integral_mono_on zero_le_one hg
    intervalIntegrable_const fun θ hθ ↦ (Set.mem_uIcc.mp (hb θ hθ)).elim
      (fun h ↦ h.2.trans (le_max_right a b)) (fun h ↦ h.2.trans (le_max_left a b))).trans_eq
    (by simp)
  exact Set.mem_uIcc.mpr (by rcases le_total a b with h | h <;> [left; right] <;>
    exact ⟨by simpa [h] using hlo, by simpa [h] using hhi⟩)

/-- Interval containment for `ecFlux ϑ f uL uR n` from uniform bounds on `⟪f ·, n⟫_ℝ`. -/
theorem ecFlux_mem_uIcc_inner {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {uL uR a b : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f (Set.uIcc uL uR))
    (hbound : ∀ w ∈ Set.uIcc uL uR, ⟪f w, n⟫_ℝ ∈ Set.uIcc a b) :
    ecFlux ϑ f uL uR n ∈ Set.uIcc a b := by
  rw [ecFlux_apply]
  exact integral_mem_uIcc_of_forall (intervalIntegrable_ecFlux_integrand hϑ hf n)
    fun _ hθ ↦ hbound _ (entropyInv_mem_uIcc hϑ hθ)

/-- `ecFlux ϑ f` satisfies `IsECFlux ϑ f m M`. -/
theorem isECFlux_ecFlux {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ} (hf : ContinuousOn f (Set.Icc m M)) :
    IsECFlux ϑ f m M (ecFlux ϑ f) := by
  rw [isECFlux_iff]
  refine ⟨fun u _ n ↦ ecFlux_self hϑ f u n, fun uL huL uR huR n ↦ ?_⟩
  by_cases heq : uL = uR
  · subst heq; simp
  · set vL := entropyVar ϑ uL; set vR := entropyVar ϑ uR
    let φ : ℝ → ℝ := fun w ↦ deriv (deriv ϑ) w * ⟪f w, n⟫_ℝ
    have hφ_cont : ContinuousOn φ (Set.Icc m M) := (continuous_deriv2_entropy hϑ).continuousOn.mul
      (hf.inner (𝕜 := ℝ) (continuousOn_const (c := n)))
    have hint_vec : IntervalIntegrable (fun w ↦ deriv (deriv ϑ) w • f w) volume uL uR :=
      ((continuous_deriv2_entropy hϑ).continuousOn.smul hf |>.mono
        (Set.uIcc_subset_Icc huL huR)).intervalIntegrable
    rw [fluxInnerPot_eq hint_vec n]
    let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * vR + (1 - θ) * vL)
    let H : ℝ → ℝ := fun y ↦ ∫ t in uL..y, φ t
    have hH_cont : ContinuousOn H (Set.Icc m M) := by
      have hmM : m ≤ M := huL.1.trans huL.2
      have hint_mM : IntervalIntegrable φ volume m M := hφ_cont.intervalIntegrable_of_Icc hmM
      have hH_prim : ContinuousOn (fun y ↦ ∫ t in m..y, φ t) (Set.Icc m M) := by
        simpa [Set.uIcc_of_le hmM] using
          intervalIntegral.continuousOn_primitive_interval' hint_mM left_mem_uIcc
      refine (hH_prim.sub (continuousOn_const (c := ∫ t in m..uL, φ t))).congr fun y hy ↦ ?_
      have h1 : IntervalIntegrable φ volume m uL := hint_mM.mono_set
        (by rw [Set.uIcc_of_le hmM]; exact Set.uIcc_subset_Icc ⟨le_rfl, hmM⟩ huL)
      have h2 : IntervalIntegrable φ volume uL y := hint_mM.mono_set
        (by rw [Set.uIcc_of_le hmM]; exact Set.uIcc_subset_Icc huL hy)
      dsimp only [H]; simp only [Pi.sub_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hg_cont : ContinuousOn (H ∘ wFn) (Set.Icc 0 1) :=
      hH_cont.comp (continuousOn_entropyInv_comp hϑ uL uR) fun _ hθ ↦
        Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)
    have hg_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (H ∘ wFn) ((vR - vL) * ⟪f (wFn θ), n⟫_ℝ) θ := fun θ hθ ↦ by
      have hw_oo := entropyInv_mem_Ioo_of_Ioo hϑ heq hθ
      have hw_mM : wFn θ ∈ Set.Ioo m M :=
        ⟨(le_min huL.1 huR.1).trans_lt hw_oo.1, hw_oo.2.trans_le (max_le huL.2 huR.2)⟩
      have hH_d : HasDerivAt H (φ (wFn θ)) (wFn θ) := intervalIntegral.integral_hasDerivAt_right
        ((hφ_cont.mono (Set.uIcc_subset_Icc huL ⟨hw_mM.1.le, hw_mM.2.le⟩)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hφ_cont.mono Ioo_subset_Icc_self) _
          hw_mM) ((hφ_cont _ ⟨hw_mM.1.le, hw_mM.2.le⟩).continuousAt
            (Icc_mem_nhds hw_mM.1 hw_mM.2))
      have hw_d : HasDerivAt wFn ((deriv (deriv ϑ) (wFn θ))⁻¹ * (vR - vL)) θ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t * vR + (1 - t) * vL) (vR - vL) θ :=
          (((hasDerivAt_id θ).mul_const vR).add
            (((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).mul_const vL)).congr_deriv (by ring)
        have hinv := hasDerivAt_entropyInv hϑ (wFn θ)
        rw [entropyVar_entropyInv_convexComb (uL := uL) (uR := uR) hϑ ⟨hθ.1.le, hθ.2.le⟩] at hinv
        exact hinv.comp θ hlin
      refine (hH_d.comp θ hw_d).congr_deriv ?_
      dsimp only [φ]; field_simp [(((isStrictConvexEntropy_iff ϑ).mp hϑ).2 (wFn θ)).ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
      ((intervalIntegrable_ecFlux_integrand hϑ
        (hf.mono (Set.uIcc_subset_Icc huL huR)) n).const_mul (vR - vL))
    have hw0 : wFn 0 = uL := by
      dsimp only [wFn, vL]; rw [zero_mul, zero_add, sub_zero, one_mul, entropyInv_entropyVar hϑ]
    have hw1 : wFn 1 = uR := by
      dsimp only [wFn, vR]; rw [one_mul, sub_self, zero_mul, add_zero, entropyInv_entropyVar hϑ]
    rw [Function.comp_apply, Function.comp_apply, hw1, hw0,
      show H uL = 0 from intervalIntegral.integral_same, sub_zero] at hftc
    dsimp only [H, φ] at hftc
    rw [← hftc, intervalIntegral.integral_const_mul, ecFlux_apply]

/-- Uniqueness of consistent EC two-point fluxes on `[m, M]`. -/
theorem eq_ecFlux_of_isECFlux {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ} (hf : ContinuousOn f (Set.Icc m M))
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hIs : IsECFlux ϑ f m M hEc)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M)
    (n : EuclideanSpace ℝ (Fin 2)) : hEc uL uR n = ecFlux ϑ f uL uR n := by
  by_cases heq : uL = uR
  · subst heq; rw [((isECFlux_iff ϑ f m M hEc).mp hIs).1 uL huL n, ecFlux_self hϑ]
  · have hv_ne := sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne (Ne.symm heq))
    exact mul_left_cancel₀ hv_ne
      ((((isECFlux_iff ϑ f m M hEc).mp hIs).2 uL huL uR huR n).trans
        (((isECFlux_iff ϑ f m M (ecFlux ϑ f)).mp (isECFlux_ecFlux hϑ hf)).2 uL huL uR huR
          n).symm)

/-- Potential jump identity for continuous physical fluxes `f`. -/
theorem ecFlux_eq_fluxPotential_sub {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    (entropyVar ϑ uR - entropyVar ϑ uL) * ecFlux ϑ f uL uR n =
      ⟪fluxPotential ϑ f uR - fluxPotential ϑ f uL, n⟫_ℝ := by
  have h1 := ((isECFlux_iff ϑ f (min uL uR) (max uL uR) (ecFlux ϑ f)).mp
    (isECFlux_ecFlux hϑ hf.continuousOn)).2 uL ⟨min_le_left _ _, le_max_left _ _⟩ uR
    ⟨min_le_right _ _, le_max_right _ _⟩ n
  have hint_fn : Continuous (fun w ↦ deriv (deriv ϑ) w • f w) :=
    (continuous_deriv2_entropy hϑ).smul hf
  rwa [show ∫ w in uL..uR, deriv (deriv ϑ) w • f w = fluxPotential ϑ f uR - fluxPotential ϑ f uL
    by rw [fluxPotential_apply, fluxPotential_apply, intervalIntegral.integral_interval_sub_left
      (hint_fn.intervalIntegrable _ _) (hint_fn.intervalIntegrable _ _)]] at h1

/-- Joint continuity of `(uL, uR) ↦ ecFlux ϑ f uL uR n` on `[m, M] × [m, M]`. -/
theorem ecFlux_continuousOn {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ} (hf : ContinuousOn f (Set.Icc m M))
    (n : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun x : ℝ × ℝ ↦ ecFlux ϑ f x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  let K : Set ((ℝ × ℝ) × ℝ) := (Set.Icc m M ×ˢ Set.Icc m M) ×ˢ Set.Icc (0 : ℝ) 1
  let wFn : (ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ entropyInv ϑ (p.2 * entropyVar ϑ p.1.2 + (1 - p.2) * entropyVar ϑ p.1.1)
  have hw_cont : ContinuousOn wFn K := fun p hp ↦ by
    obtain ⟨u, _, hu⟩ := exists_entropyVar_eq_of_mem_uIcc hϑ (convexComb_mem_uIcc hp.2)
    have hc : ContinuousAt (entropyInv ϑ)
        (p.2 * entropyVar ϑ p.1.2 + (1 - p.2) * entropyVar ϑ p.1.1) := by
      rw [← hu]; exact continuousAt_entropyInv hϑ u
    have hV := continuous_entropyVar hϑ
    have hlin : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        q.2 * entropyVar ϑ q.1.2 + (1 - q.2) * entropyVar ϑ q.1.1) :=
      (continuous_snd.mul (hV.comp (continuous_snd.comp continuous_fst))).add
        ((continuous_const.sub continuous_snd).mul (hV.comp (continuous_fst.comp continuous_fst)))
    exact (hc.comp_of_eq hlin.continuousAt rfl).continuousWithinAt
  have hUnif :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((hf.comp hw_cont fun p hp ↦ Set.uIcc_subset_Icc hp.1.1 hp.1.2
        (entropyInv_mem_uIcc hϑ hp.2)).inner (𝕜 := ℝ) (continuousOn_const (c := n)))
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUnif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun {y} hy hdist ↦ ?_⟩
  have hint_y := intervalIntegrable_ecFlux_integrand hϑ (hf.mono (Set.uIcc_subset_Icc hy.1 hy.2)) n
  have hint_x := intervalIntegrable_ecFlux_integrand hϑ (hf.mono (Set.uIcc_subset_Icc hx.1 hx.2)) n
  rw [Real.dist_eq, ecFlux_apply, ecFlux_apply, ← intervalIntegral.integral_sub hint_y hint_x]
  calc ‖∫ θ in (0 : ℝ)..1, (⟪f (wFn (y, θ)), n⟫_ℝ - ⟪f (wFn (x, θ)), n⟫_ℝ)‖
      ≤ ∫ θ in (0 : ℝ)..1, ‖⟪f (wFn (y, θ)), n⟫_ℝ - ⟪f (wFn (x, θ)), n⟫_ℝ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ε / 2 := intervalIntegral.integral_mono_on zero_le_one
        (hint_y.sub hint_x).norm (intervalIntegrable_const (c := ε / 2)) fun θ hθ ↦
          (hδ (y, θ) ⟨hy, hθ⟩ (x, θ) ⟨hx, hθ⟩
            (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist)).le
    _ < ε := by simpa using half_lt_self hε

private lemma abs_ecFlux_sub_inner_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    {u x : ℝ} (hu : u ∈ Set.Icc m M) (hx : x ∈ Set.Icc m M) (n : EuclideanSpace ℝ (Fin 2)) :
    |ecFlux ϑ f u x n - ⟪f x, n⟫_ℝ| ≤ Lf * ‖n‖ * |x - u| := by
  have hf_c := continuousOn_of_isFluxLipschitzOn hf
  have hint1 := intervalIntegrable_ecFlux_integrand hϑ (hf_c.mono (Set.uIcc_subset_Icc hu hx)) n
  have hsub : ecFlux ϑ f u x n - ⟪f x, n⟫_ℝ = ∫ θ in (0 : ℝ)..1,
      ⟪f (entropyInv ϑ (θ * entropyVar ϑ x + (1 - θ) * entropyVar ϑ u)) - f x, n⟫_ℝ := by
    rw [ecFlux_apply, show ⟪f x, n⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪f x, n⟫_ℝ by simp,
      ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    congr 1 with θ; rw [inner_sub_left]
  rw [hsub]
  have hint_abs : IntervalIntegrable (fun θ ↦
      ‖⟪f (entropyInv ϑ (θ * entropyVar ϑ x + (1 - θ) * entropyVar ϑ u)) - f x, n⟫_ℝ‖)
      volume 0 1 :=
    (ContinuousOn.norm ((hf_c.comp (continuousOn_entropyInv_comp hϑ u x)
      (fun _ hθ ↦ Set.uIcc_subset_Icc hu hx (entropyInv_mem_uIcc hϑ hθ)) |>.sub
      continuousOn_const).inner (𝕜 := ℝ) (continuousOn_const (c := n)))).intervalIntegrable_of_Icc
      zero_le_one
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hint_abs
      (intervalIntegrable_const (c := Lf * ‖n‖ * |x - u|)) fun θ hθ ↦ ?_).trans_eq (by simp))
  have hw_uIcc := entropyInv_mem_uIcc (uL := u) (uR := x) hϑ hθ
  rw [Real.norm_eq_abs]
  refine (abs_inner_flux_sub_le_of_isFluxLipschitzOn hf hx
    (Set.uIcc_subset_Icc hu hx hw_uIcc) n).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 (norm_nonneg n)))
  rcases Set.mem_uIcc.mp hw_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_sub_comm _ x, abs_of_nonneg (sub_nonneg.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm x u,
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith

private lemma abs_ecFlux_sub_right_le_of_lt {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    {u a b : ℝ} (hu : u ∈ Set.Icc m M) (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M)
    (hab : a < b) (hnot : u ∉ Set.Ioo a b) (n : EuclideanSpace ℝ (Fin 2)) :
    |ecFlux ϑ f u b n - ecFlux ϑ f u a n| ≤ Lf * entropyRatioBound ϑ m M * ‖n‖ * (b - a) := by
  let g : ℝ → ℝ := fun x ↦ ecFlux ϑ f u x n
  have hf_cont := continuousOn_of_isFluxLipschitzOn hf
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (ecFlux_continuousOn hϑ hf_cont n).comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨hu, Set.Icc_subset_Icc ha.1 hb.2 hx⟩
  let g' : ℝ → ℝ := fun x ↦
    (deriv (deriv ϑ) x / (entropyVar ϑ x - entropyVar ϑ u)) * (⟪f x, n⟫_ℝ - g x)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hxu : x ≠ u := fun h ↦ hnot (h ▸ hx)
    have hx_oo : x ∈ Set.Ioo m M := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
    have hx_icc : x ∈ Set.Icc m M := ⟨hx_oo.1.le, hx_oo.2.le⟩
    let φ : ℝ → ℝ := fun w ↦ deriv (deriv ϑ) w * ⟪f w, n⟫_ℝ
    let ψ : ℝ → ℝ := fun y ↦ ∫ w in u..y, φ w
    have hφ_cont : ContinuousOn φ (Set.Icc m M) := (continuous_deriv2_entropy hϑ).continuousOn.mul
      (hf_cont.inner (𝕜 := ℝ) (continuousOn_const (c := n)))
    have hψ_d : HasDerivAt ψ (φ x) x := intervalIntegral.integral_hasDerivAt_right
      ((hφ_cont.mono (Set.uIcc_subset_Icc hu hx_icc)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hφ_cont.mono Ioo_subset_Icc_self) _
        hx_oo) ((hφ_cont _ hx_icc).continuousAt (Icc_mem_nhds hx_oo.1 hx_oo.2))
    have hv_ne := sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne hxu)
    have hψ_eq : ∀ y ∈ Set.Icc m M, ψ y = (entropyVar ϑ y - entropyVar ϑ u) * g y := fun y hy ↦ by
      have hint_vec : IntervalIntegrable (fun w ↦ deriv (deriv ϑ) w • f w) volume u y :=
        ((continuous_deriv2_entropy hϑ).continuousOn.smul hf_cont |>.mono
          (Set.uIcc_subset_Icc hu hy)).intervalIntegrable
      rw [show ψ y = ⟪∫ w in u..y, deriv (deriv ϑ) w • f w, n⟫_ℝ from
        (fluxInnerPot_eq hint_vec n).symm]
      exact (((isECFlux_iff ϑ f m M (ecFlux ϑ f)).mp
        (isECFlux_ecFlux hϑ hf_cont)).2 u hu y hy n).symm
    have hloc : g =ᶠ[𝓝 x] (fun y ↦ ψ y / (entropyVar ϑ y - entropyVar ϑ u)) := by
      filter_upwards [(isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨hx_oo, hxu⟩] with y hy
      rw [hψ_eq y ⟨hy.1.1.le, hy.1.2.le⟩,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne hy.2))]
    refine ((HasDerivAt.div hψ_d ((hasDerivAt_entropyVar hϑ x).sub_const _)
      hv_ne).congr_of_eventuallyEq hloc).congr_deriv ?_
    dsimp only [φ, g']; rw [hψ_eq x hx_icc]; field_simp [hv_ne]
  obtain ⟨c, hc_oo, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hg_cont hg_deriv
  have hc_icc : c ∈ Set.Icc m M := ⟨ha.1.trans hc_oo.1.le, hc_oo.2.le.trans hb.2⟩
  have hcv_ne := sub_ne_zero.mpr
    ((strictMono_entropyVar hϑ).injective.ne fun (h : c = u) ↦ hnot (h ▸ hc_oo))
  have hc_pos := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2 c
  have hg'_bd : |g' c| ≤ Lf * entropyRatioBound ϑ m M * ‖n‖ := by
    dsimp only [g']; rw [abs_mul, abs_div, abs_of_pos hc_pos, abs_sub_comm ⟪f c, n⟫_ℝ]
    calc (deriv (deriv ϑ) c / |entropyVar ϑ c - entropyVar ϑ u|) * |g c - ⟪f c, n⟫_ℝ|
        ≤ (deriv (deriv ϑ) c / |entropyVar ϑ c - entropyVar ϑ u|) * (Lf * ‖n‖ * |c - u|) :=
          mul_le_mul_of_nonneg_left (abs_ecFlux_sub_inner_le hϑ hf hu hc_icc n)
            (div_nonneg hc_pos.le (abs_nonneg _))
      _ = (deriv (deriv ϑ) c * |c - u| / |entropyVar ϑ c - entropyVar ϑ u|) * (Lf * ‖n‖) := by ring
      _ ≤ entropyRatioBound ϑ m M * (Lf * ‖n‖) := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (abs_pos.mpr hcv_ne)).mpr
            (deriv2_mul_abs_sub_le_entropyRatioBound hϑ hu hc_icc))
          (mul_nonneg ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 (norm_nonneg n))
      _ = Lf * entropyRatioBound ϑ m M * ‖n‖ := by ring
  rw [show ecFlux ϑ f u b n - ecFlux ϑ f u a n = g b - g a from rfl,
    show |g b - g a| = |g' c| * (b - a) by
      rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab),
        div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]]
  exact mul_le_mul_of_nonneg_right hg'_bd (sub_pos.mpr hab).le

/-- Two-point Lipschitz estimate in the right slot for `ecFlux`. -/
theorem abs_ecFlux_sub_right_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    {u u₁ u₂ : ℝ} (hu : u ∈ Set.Icc m M) (hu₁ : u₁ ∈ Set.Icc m M) (hu₂ : u₂ ∈ Set.Icc m M)
    (n : EuclideanSpace ℝ (Fin 2)) :
    |ecFlux ϑ f u u₁ n - ecFlux ϑ f u u₂ n| ≤ Lf * entropyRatioBound ϑ m M * ‖n‖ * |u₁ - u₂| := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc m M → b ∈ Set.Icc m M → a < b →
      |ecFlux ϑ f u b n - ecFlux ϑ f u a n| ≤ Lf * entropyRatioBound ϑ m M * ‖n‖ * (b - a) := by
    intro a b ha hb hab
    by_cases hu_in : u ∈ Set.Ioo a b
    · have h1 := abs_ecFlux_sub_right_le_of_lt hϑ hf hu ha hu hu_in.1 (fun h ↦ lt_irrefl _ h.2) n
      have h2 := abs_ecFlux_sub_right_le_of_lt hϑ hf hu hu hb hu_in.2 (fun h ↦ lt_irrefl _ h.1) n
      exact (abs_sub_le _ (ecFlux ϑ f u u n) _).trans ((add_le_add h2 h1).trans_eq (by ring))
    · exact abs_ecFlux_sub_right_le_of_lt hϑ hf hu ha hb hab hu_in n
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · rw [abs_sub_comm (ecFlux ϑ f u u₁ n), abs_sub_comm u₁ u₂, abs_of_pos (sub_pos.mpr hlt)]
    exact haux hu₁ hu₂ hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]; exact haux hu₂ hu₁ hgt

/-- Two-point Lipschitz estimate in the left slot. -/
theorem abs_ecFlux_sub_left_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    {u₁ u₂ u : ℝ} (hu₁ : u₁ ∈ Set.Icc m M) (hu₂ : u₂ ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (n : EuclideanSpace ℝ (Fin 2)) :
    |ecFlux ϑ f u₁ u n - ecFlux ϑ f u₂ u n| ≤ Lf * entropyRatioBound ϑ m M * ‖n‖ * |u₁ - u₂| := by
  rw [ecFlux_symm ϑ f u₁ u n, ecFlux_symm ϑ f u₂ u n]
  exact abs_ecFlux_sub_right_le hϑ hf hu hu₁ hu₂ n

private noncomputable def timeDirVec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private lemma timeDirVec_norm : ‖timeDirVec‖ = 1 := by
  have hsq : ‖timeDirVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [timeDirVec, PiLp.single_apply]
  nlinarith [norm_nonneg timeDirVec]

private lemma timeDirVec_inner_smul (w : ℝ) : ⟪w • timeDirVec, timeDirVec⟫_ℝ = w := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, timeDirVec_norm]; norm_num

private lemma ecTimeFlux_eq_ecFlux (ϑ : ℝ → ℝ) (uL uR : ℝ) :
    ecTimeFlux ϑ uL uR = ecFlux ϑ (fun w ↦ w • timeDirVec) uL uR timeDirVec := by
  rw [ecTimeFlux_apply, ecFlux_apply]; congr 1 with θ; rw [timeDirVec_inner_smul]

private lemma isFluxLipschitzOn_timeFlux (m M : ℝ) :
    IsFluxLipschitzOn (fun w ↦ w • timeDirVec) m M 1 := by
  rw [isFluxLipschitzOn_iff]
  refine ⟨zero_le_one, fun uL _ uR _ n hn ↦ ?_⟩
  rw [← sub_smul, real_inner_smul_left, abs_mul, one_mul]
  calc |uR - uL| * |⟪timeDirVec, n⟫_ℝ| ≤ |uR - uL| * (‖timeDirVec‖ * ‖n‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ = |uR - uL| := by rw [timeDirVec_norm, hn, mul_one, mul_one]

/-- Diagonal consistency `ecTimeFlux ϑ u u = u`. -/
theorem ecTimeFlux_self {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (u : ℝ) :
    ecTimeFlux ϑ u u = u := by
  rw [ecTimeFlux_eq_ecFlux, ecFlux_self hϑ, timeDirVec_inner_smul]

/-- Symmetry `ecTimeFlux ϑ uL uR = ecTimeFlux ϑ uR uL`. -/
theorem ecTimeFlux_symm (ϑ : ℝ → ℝ) (uL uR : ℝ) : ecTimeFlux ϑ uL uR = ecTimeFlux ϑ uR uL := by
  rw [ecTimeFlux_eq_ecFlux, ecTimeFlux_eq_ecFlux, ecFlux_symm]

/-- Range containment `ecTimeFlux ϑ uL uR ∈ Set.uIcc uL uR`. -/
theorem ecTimeFlux_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    ecTimeFlux ϑ uL uR ∈ Set.uIcc uL uR := by
  rw [ecTimeFlux_eq_ecFlux]
  exact ecFlux_mem_uIcc_inner hϑ (continuous_id.smul continuous_const).continuousOn
    fun w hw ↦ by simpa [timeDirVec_inner_smul] using hw

/-- Temporal entropy-conservative jump identity for `ecTimeFlux` and `ecTimePotential`. -/
theorem ecTimeFlux_ec {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    (entropyVar ϑ uR - entropyVar ϑ uL) * ecTimeFlux ϑ uL uR =
      ecTimePotential ϑ uR - ecTimePotential ϑ uL := by
  rw [ecTimeFlux_eq_ecFlux]
  let fT : ℝ → EuclideanSpace ℝ (Fin 2) := fun w ↦ w • timeDirVec
  have h1 := ((isECFlux_iff ϑ fT (min uL uR) (max uL uR) (ecFlux ϑ fT)).mp
    (isECFlux_ecFlux hϑ (continuous_id.smul continuous_const).continuousOn)).2 uL
    ⟨min_le_left _ _, le_max_left _ _⟩ uR ⟨min_le_right _ _, le_max_right _ _⟩ timeDirVec
  have hint_vec : IntervalIntegrable (fun w ↦ deriv (deriv ϑ) w • (w • timeDirVec)) volume uL uR :=
    ((continuous_deriv2_entropy hϑ).smul (continuous_id.smul continuous_const)).intervalIntegrable
      uL uR
  have hinner : ⟪∫ w in uL..uR, deriv (deriv ϑ) w • (w • timeDirVec), timeDirVec⟫_ℝ =
      ∫ w in uL..uR, w * deriv (deriv ϑ) w := by
    rw [fluxInnerPot_eq hint_vec timeDirVec]; congr 1 with w; rw [timeDirVec_inner_smul, mul_comm]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    continuousOn_id (continuous_entropyVar hϑ).continuousOn
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_entropyVar hϑ x)
    (intervalIntegrable_const (c := (1 : ℝ)))
    ((continuous_deriv2_entropy hϑ).intervalIntegrable uL uR)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_entropy hϑ x) ((continuous_entropyVar hϑ).intervalIntegrable uL uR)
  dsimp only [fT, id_eq] at h1 hibp
  rw [h1, hinner, hibp, show ∫ x in uL..uR, (1 : ℝ) * entropyVar ϑ x =
    ∫ x in uL..uR, entropyVar ϑ x by simp, hftc, ecTimePotential_apply, ecTimePotential_apply]
  ring

/-- Right-argument Lipschitz estimate for `ecTimeFlux` on `[m, M]`. -/
theorem abs_ecTimeFlux_sub_right_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M u u₁ u₂ : ℝ} (hu : u ∈ Set.Icc m M) (hu₁ : u₁ ∈ Set.Icc m M) (hu₂ : u₂ ∈ Set.Icc m M) :
    |ecTimeFlux ϑ u u₁ - ecTimeFlux ϑ u u₂| ≤ entropyRatioBound ϑ m M * |u₁ - u₂| := by
  rw [ecTimeFlux_eq_ecFlux, ecTimeFlux_eq_ecFlux]
  simpa [timeDirVec_norm] using
    abs_ecFlux_sub_right_le hϑ (isFluxLipschitzOn_timeFlux m M) hu hu₁ hu₂ timeDirVec

/-- Left-argument Lipschitz estimate for `ecTimeFlux` on `[m, M]`. -/
theorem abs_ecTimeFlux_sub_left_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M u₁ u₂ u : ℝ} (hu₁ : u₁ ∈ Set.Icc m M) (hu₂ : u₂ ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) :
    |ecTimeFlux ϑ u₁ u - ecTimeFlux ϑ u₂ u| ≤ entropyRatioBound ϑ m M * |u₁ - u₂| := by
  rw [ecTimeFlux_symm ϑ u₁ u, ecTimeFlux_symm ϑ u₂ u]
  exact abs_ecTimeFlux_sub_right_le hϑ hu hu₁ hu₂

/-- Joint continuity of `ecTimeFlux` on `[m, M] × [m, M]`. -/
theorem ecTimeFlux_continuousOn {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (m M : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ ↦ ecTimeFlux ϑ x.1 x.2) (Set.Icc m M ×ˢ Set.Icc m M) :=
  (ecFlux_continuousOn hϑ (continuous_id.smul continuous_const).continuousOn (m := m) (M := M)
    timeDirVec).congr fun x _ ↦ ecTimeFlux_eq_ecFlux ϑ x.1 x.2

end ECFluxSection

/-! ### 4. Riemann-Fan Decomposition of EC Fluxes (Lemmas 2.1, 2.2, Remark 2.3) -/

section RiemannFanEC

/-- Weight coefficient `β(uL, uR) ∈ (0, 1/2]` in the discrete EC-flux fan decomposition. -/
noncomputable def betaEC (ϑ : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uL = uR then 1 / 4 else
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1,
      (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) - uL) / (uR - uL)

/-- Definitional unfolding of `betaEC`. -/
theorem betaEC_def (ϑ : ℝ → ℝ) (uL uR : ℝ) :
    betaEC ϑ uL uR = if uL = uR then 1 / 4 else
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1,
        (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) - uL) /
          (uR - uL) := by rfl

/-- Diagonal value `betaEC ϑ u u = 1 / 4`. -/
@[simp, grind =]
theorem betaEC_self (ϑ : ℝ → ℝ) (u : ℝ) : betaEC ϑ u u = 1 / 4 := by
  rw [betaEC_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Path-averaged entropy `olEta ϑ η uL uR = ∫_0^1 η(u(θ vR + (1 - θ) vL)) dθ`. -/
noncomputable def olEta (ϑ η : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, η (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL))

/-- Function-level unfolding of `olEta`. -/
theorem olEta_def (ϑ η : ℝ → ℝ) : olEta ϑ η = fun uL uR ↦
    ∫ θ in (0 : ℝ)..1,
      η (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)) := by rfl

/-- Pointwise evaluation formula for `olEta`. -/
@[simp, grind =]
theorem olEta_apply (ϑ η : ℝ → ℝ) (uL uR : ℝ) : olEta ϑ η uL uR =
    ∫ θ in (0 : ℝ)..1,
      η (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)) := by rfl

/-- Diagonal consistency `olEta ϑ η u u = η u`. -/
theorem olEta_self {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (η : ℝ → ℝ) (u : ℝ) :
    olEta ϑ η u u = η u := by
  rw [olEta_apply, show (fun θ : ℝ ↦ η (entropyInv ϑ (θ * entropyVar ϑ u +
      (1 - θ) * entropyVar ϑ u))) = fun _ ↦ η u from funext fun θ ↦ by
    rw [show θ * entropyVar ϑ u + (1 - θ) * entropyVar ϑ u = entropyVar ϑ u by ring,
      entropyInv_entropyVar hϑ]]
  simp

/-- Path-averaged entropy flux `q_ec(uL, uR, n) = ∫_0^1 ⟪q(u(θ vR + (1 - θ) vL)), n⟫ dθ`. -/
noncomputable def qEC (ϑ : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    ⟪q (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ

/-- Function-level unfolding of `qEC`. -/
theorem qEC_def (ϑ : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : qEC ϑ q = fun uL uR n ↦
    ∫ θ in (0 : ℝ)..1,
      ⟪q (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `qEC`. -/
@[simp, grind =]
theorem qEC_apply (ϑ : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : qEC ϑ q uL uR n =
    ∫ θ in (0 : ℝ)..1,
      ⟪q (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ := by rfl

/-- Identification `qEC ϑ q = ecFlux ϑ q`. -/
theorem qEC_eq_ecFlux (ϑ : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : qEC ϑ q = ecFlux ϑ q := by
  rw [qEC_def, ecFlux_def]

/-- Diagonal consistency `qEC ϑ q u u n = ⟪q u, n⟫_ℝ`. -/
theorem qEC_self {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    qEC ϑ q u u n = ⟪q u, n⟫_ℝ := by rw [qEC_eq_ecFlux, ecFlux_self hϑ]

/-- Symmetry `qEC ϑ q uL uR n = qEC ϑ q uR uL n`. -/
theorem qEC_symm (ϑ : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : qEC ϑ q uL uR n = qEC ϑ q uR uL n := by
  rw [qEC_eq_ecFlux, ecFlux_symm]

/-- Discrete entropy-conservative Riemann-fan intermediate state `𝒰(uL, uR, n)`. -/
noncomputable def calU (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : ℝ :=
  (1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
    (ecFlux ϑ f uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖)

/-- Function-level unfolding of `calU`. -/
theorem calU_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) : calU ϑ f = fun uL uR n α ↦
    (1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
      (ecFlux ϑ f uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖) := by rfl

/-- Pointwise evaluation formula for `calU`. -/
@[simp, grind =]
theorem calU_apply (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : calU ϑ f uL uR n α =
    (1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
      (ecFlux ϑ f uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖) := by rfl

/-- Diagonal consistency `calU ϑ f u u n α = u`. -/
theorem calU_self {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    calU ϑ f u u n α = u := by
  rw [calU_apply, betaEC_self, ecFlux_self hϑ, sub_self, zero_div, sub_zero]; ring

private lemma ratio_mem_Icc_of_mem_uIcc {uL uR w : ℝ} (hne : uL ≠ uR)
    (hw : w ∈ Set.uIcc uL uR) : (w - uL) / (uR - uL) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · rw [Set.uIcc_of_le hlt.le, Set.mem_Icc] at hw
    exact ⟨div_nonneg (sub_nonneg.mpr hw.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hw.2])⟩
  · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc] at hw; rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact ⟨div_nonneg (sub_nonneg.mpr hw.2) (sub_pos.mpr hgt).le,
      (div_le_one (sub_pos.mpr hgt)).mpr (by linarith [hw.1])⟩

/-- Positivity and upper bound `0 < betaEC ϑ uL uR ≤ 1 / 2`. -/
theorem betaEC_pos_and_le_half {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    0 < betaEC ϑ uL uR ∧ betaEC ϑ uL uR ≤ 1 / 2 := by
  by_cases heq : uL = uR
  · subst heq; rw [betaEC_self]; norm_num
  · rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    let g : ℝ → ℝ := fun θ ↦
      (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) - uL) / (uR - uL)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      ((continuousOn_entropyInv_comp hϑ uL uR).sub continuousOn_const).div_const _
    have hgi := hg_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hg_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 < g θ := fun θ hθ ↦ by
      have hw_oo := entropyInv_mem_Ioo_of_Ioo hϑ heq hθ
      rcases ne_iff_lt_or_gt.mp heq with hlt | hgt
      · rw [min_eq_left hlt.le] at hw_oo; exact div_pos (sub_pos.mpr hw_oo.1) (sub_pos.mpr hlt)
      · rw [max_eq_left hgt.le] at hw_oo
        exact div_pos_of_neg_of_neg (sub_neg.mpr hw_oo.2) (sub_neg.mpr hgt)
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hgi hg_pos zero_lt_one
    have hle1 : ∫ θ in (0 : ℝ)..1, g θ ≤ 1 := (intervalIntegral.integral_mono_on zero_le_one
      hgi intervalIntegrable_const
      fun θ hθ ↦ (ratio_mem_Icc_of_mem_uIcc heq (entropyInv_mem_uIcc hϑ hθ)).2).trans_eq (by simp)
    exact ⟨by linarith, by linarith⟩

/-- Symmetry sum `betaEC ϑ uL uR + betaEC ϑ uR uL = 1 / 2`. -/
theorem betaEC_symm_add {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    betaEC ϑ uL uR + betaEC ϑ uR uL = 1 / 2 := by
  by_cases heq : uL = uR
  · subst heq; rw [betaEC_self]; norm_num
  · rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq,
      betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm heq)]
    let wFn : ℝ → ℝ :=
      fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
    have hcont := continuousOn_entropyInv_comp hϑ uL uR
    have hi1 : IntervalIntegrable (fun θ ↦ (wFn θ - uL) / (uR - uL)) volume 0 1 :=
      ((hcont.sub continuousOn_const).div_const _).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun θ ↦ (uR - wFn θ) / (uR - uL)) volume 0 1 :=
      ((continuousOn_const.sub hcont).div_const _).intervalIntegrable_of_Icc zero_le_one
    have hsub : ∫ θ in (0 : ℝ)..1,
        (entropyInv ϑ (θ * entropyVar ϑ uL + (1 - θ) * entropyVar ϑ uR) - uR) / (uL - uR) =
        ∫ θ in (0 : ℝ)..1, (uR - wFn θ) / (uR - uL) := by
      rw [show (fun θ : ℝ ↦ (entropyInv ϑ (θ * entropyVar ϑ uL + (1 - θ) * entropyVar ϑ uR) -
          uR) / (uL - uR)) = fun θ ↦ (uR - wFn (1 - θ)) / (uR - uL) from funext fun θ ↦ by
          dsimp only [wFn]
          rw [show (1 - θ) * entropyVar ϑ uR + (1 - (1 - θ)) * entropyVar ϑ uL =
            θ * entropyVar ϑ uL + (1 - θ) * entropyVar ϑ uR by ring,
            ← neg_sub uR, ← neg_sub uR uL, neg_div_neg_eq],
        intervalIntegral.integral_comp_sub_left (fun t ↦ (uR - wFn t) / (uR - uL)) 1]
      simp
    rw [hsub, ← mul_add, ← intervalIntegral.integral_add hi1 hi2,
      show (fun θ ↦ (wFn θ - uL) / (uR - uL) + (uR - wFn θ) / (uR - uL)) = fun _ ↦ (1 : ℝ) from
        funext fun θ ↦ by field_simp [sub_ne_zero.mpr (Ne.symm heq)]; ring]
    simp

/-- Exact convex-combination representation of `ecTimeFlux` in terms of `betaEC`. -/
theorem ecTimeFlux_eq_betaEC {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) (uL uR : ℝ) :
    ecTimeFlux ϑ uL uR = 2 * betaEC ϑ uL uR * (uR - uL) + uL := by
  by_cases heq : uL = uR
  · subst heq; rw [ecTimeFlux_self hϑ]; ring
  · rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq, ecTimeFlux_apply]
    set I := ∫ θ in (0 : ℝ)..1, entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
    have hi := (continuousOn_entropyInv_comp hϑ uL uR).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hdiv : ∫ θ in (0 : ℝ)..1,
        (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) - uL) / (uR - uL) =
        (I - uL) / (uR - uL) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hdiv]; field_simp [sub_ne_zero.mpr (Ne.symm heq)]; ring

private lemma calU_eq_integral_riemannFanAvg {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {uL uR : ℝ} (hf : ContinuousOn f (Set.uIcc uL uR))
    (n : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    calU ϑ f uL uR n α = ∫ θ in (0 : ℝ)..1, riemannFanAvg f uL
      (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)) n (α * ‖n‖) := by
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  have hw_cont := continuousOn_entropyInv_comp hϑ uL uR
  have h1 : ∫ θ in (0 : ℝ)..1, (uL + wFn θ) / 2 =
      (1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (hw_cont.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const,
      sub_zero, one_smul, ← ecTimeFlux_apply, ecTimeFlux_eq_betaEC hϑ]; ring
  have h2 : ∫ θ in (0 : ℝ)..1, ⟪f (wFn θ) - f uL, n⟫_ℝ / (2 * (α * ‖n‖)) =
      (ecFlux ϑ f uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
    rw [show (fun θ ↦ ⟪f (wFn θ) - f uL, n⟫_ℝ / (2 * (α * ‖n‖))) =
        fun θ ↦ (⟪f (wFn θ), n⟫_ℝ - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖) by
        ext θ; rw [inner_sub_left, mul_assoc],
      intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_ecFlux_integrand hϑ hf n) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, ecFlux_apply]
  have hi_avg : IntervalIntegrable (fun θ ↦ (uL + wFn θ) / 2) volume 0 1 :=
    ((continuousOn_const.add hw_cont).div_const _).intervalIntegrable_of_Icc zero_le_one
  have hi_flx : IntervalIntegrable
      (fun θ ↦ ⟪f (wFn θ) - f uL, n⟫_ℝ / (2 * (α * ‖n‖))) volume 0 1 :=
    (((hf.comp hw_cont fun _ hθ ↦ entropyInv_mem_uIcc hϑ hθ).sub continuousOn_const).inner
      (𝕜 := ℝ) (continuousOn_const (c := n)) |>.div_const _).intervalIntegrable_of_Icc zero_le_one
  rw [calU_apply, ← h1, ← h2, ← intervalIntegral.integral_sub hi_avg hi_flx]
  congr 1 with θ; rw [riemannFanAvg_def]

/-- Smooth entropy pairs `(η, q)` yield convex, continuous entropies on `[m, M]`. -/
theorem convexOn_of_isSmoothEntropyPair {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ}
    {η : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hPair : IsSmoothEntropyPair f m M η q) :
    ConvexOn ℝ (Set.Icc m M) η ∧ ContinuousOn η (Set.Icc m M) := by
  obtain ⟨hη_cd, hη''_nn, _⟩ := (isSmoothEntropyPair_iff f m M η q).mp hPair
  refine ⟨convexOn_of_deriv2_nonneg (convex_Icc m M) hη_cd.continuous.continuousOn
    (hη_cd.differentiable (by norm_num)).differentiableOn
    ((contDiff_one_deriv hη_cd).differentiable one_ne_zero).differentiableOn fun x hx ↦ ?_,
    hη_cd.continuous.continuousOn⟩
  simpa [Function.iterate_succ, Function.iterate_zero] using hη''_nn x (interior_subset hx)

/-- Kružkov entropies `u ↦ |u - K|` are convex and continuous on `[m, M]`. -/
theorem convexOn_kruzkovEntropy (m M K : ℝ) :
    ConvexOn ℝ (Set.Icc m M) (kruzkovEntropy K) ∧
      ContinuousOn (kruzkovEntropy K) (Set.Icc m M) := by
  refine ⟨⟨convex_Icc m M, fun x _ y _ a b ha hb hab ↦ ?_⟩, by
    rw [kruzkovEntropy_def]; exact (continuous_id.sub continuous_const).abs.continuousOn⟩
  simp only [kruzkovEntropy_apply, smul_eq_mul]
  calc |a * x + b * y - K| = |a * (x - K) + b * (y - K)| := by
        rw [show a * x + b * y - K = a * (x - K) + b * (y - K) by linear_combination K * hab]
    _ ≤ |a * (x - K)| + |b * (y - K)| := abs_add_le _ _
    _ = a * |x - K| + b * |y - K| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma continuousOn_q_of_isSmoothEntropyPair {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m M : ℝ} {η : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f (Set.Icc m M)) (hPair : IsSmoothEntropyPair f m M η q)
    (hmM : m ≤ M) : ContinuousOn q (Set.Icc m M) := by
  obtain ⟨hη_cd, _, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η q).mp hPair
  have hη'_cont := (contDiff_one_deriv hη_cd).continuous
  have hint_mM := (((contDiff_one_deriv hη_cd).continuous_deriv le_rfl).continuousOn.smul
    hf).intervalIntegrable_of_Icc (μ := volume) hmM
  have hprim : ContinuousOn (fun u ↦ ∫ w in m..u, deriv (deriv η) w • f w) (Set.Icc m M) := by
    simpa [Set.uIcc_of_le hmM] using
      intervalIntegral.continuousOn_primitive_interval' hint_mM left_mem_uIcc
  refine (((continuousOn_const (c := q m)).add ((hη'_cont.continuousOn.smul hf).sub
    (continuousOn_const (c := deriv η m • f m)))).sub hprim).congr fun u hu ↦ ?_
  have hq := hq_ibp m ⟨le_rfl, hmM⟩ u hu
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show (deriv η • f) u = deriv η u • f u from rfl, ← sub_add_cancel (q u) (q m), hq]; abel

private lemma continuousOn_kruzkovFlux {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) (K : ℝ) :
    ContinuousOn (kruzkovFlux f K) (Set.Icc m M) := by
  intro u hu; rcases lt_trichotomy K u with hKu | rfl | huK
  · have hev : kruzkovFlux f K =ᶠ[𝓝[Set.Icc m M] u] (fun y ↦ f y - f K) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hKu)] with y hy
      simp [kruzkovFlux_apply, hy.le]
    exact ((hf u hu).sub continuousWithinAt_const).congr_of_eventuallyEq hev (by simp [hKu.le])
  · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    rw [show (fun y ↦ ‖kruzkovFlux f K y - kruzkovFlux f K K‖) = fun y ↦ ‖f y - f K‖ from
      funext fun y ↦ by simp only [kruzkovFlux_apply, sub_self, smul_zero, sub_zero, norm_smul,
        Real.norm_eq_abs]; split_ifs <;> simp, ← tendsto_iff_norm_sub_tendsto_zero]
    exact hf K hu
  · have hev : kruzkovFlux f K =ᶠ[𝓝[Set.Icc m M] u] (fun y ↦ -(f y - f K)) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds huK)] with y hy
      simp [kruzkovFlux_apply, not_le.mpr hy]
    exact ((hf u hu).sub continuousWithinAt_const).neg.congr_of_eventuallyEq hev
      (by simp [not_le.mpr huK])

private lemma lipschitzOnWith_cfl {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) :
    LipschitzOnWith Lf.toNNReal f (Set.Icc m M) ∧ 0 < α * ‖n‖ ∧
      (Lf.toNNReal : ℝ) * ‖n‖ ≤ α * ‖n‖ := by
  obtain ⟨hLf, hLip⟩ := isFluxLipschitzOn_iff_lipschitzOnWith.mp hf
  exact ⟨hLip, mul_pos hα (norm_pos_iff.mpr hn),
    by rw [Real.coe_toNNReal Lf hLf]; exact mul_le_mul_of_nonneg_right hCFL (norm_nonneg n)⟩

/-- Invariant-interval containment `calU ϑ f uL uR n α ∈ Set.uIcc uL uR` under a CFL bound. -/
theorem hec_over_fan_mem_uIcc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    calU ϑ f uL uR n α ∈ Set.uIcc uL uR := by
  obtain ⟨hLip, hαn, hCFL'⟩ := lipschitzOnWith_cfl hf hn hα hCFL
  rw [calU_eq_integral_riemannFanAvg hϑ (hLip.continuousOn.mono (Set.uIcc_subset_Icc huL huR)) n α]
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  have hw_cont := continuousOn_entropyInv_comp hϑ uL uR
  have hr_cont : ContinuousOn (fun θ ↦ riemannFanAvg f uL (wFn θ) n (α * ‖n‖)) (Set.Icc 0 1) := by
    rw [show (fun θ ↦ riemannFanAvg f uL (wFn θ) n (α * ‖n‖)) = fun θ ↦
        (uL + wFn θ) / 2 - ⟪f (wFn θ) - f uL, n⟫_ℝ / (2 * (α * ‖n‖)) from
      funext fun θ ↦ riemannFanAvg_def _ _ _ _ _]
    exact ((continuousOn_const.add hw_cont).div_const _).sub
      ((((hLip.continuousOn.comp hw_cont fun _ hθ ↦ Set.uIcc_subset_Icc huL huR
        (entropyInv_mem_uIcc hϑ hθ)).sub continuousOn_const).inner (𝕜 := ℝ)
        (continuousOn_const (c := n))).div_const _)
  refine integral_mem_uIcc_of_forall (hr_cont.intervalIntegrable_of_Icc zero_le_one) fun θ hθ ↦ ?_
  have hw_uIcc := entropyInv_mem_uIcc (uL := uL) (uR := uR) hϑ hθ
  exact Set.uIcc_subset_uIcc Set.left_mem_uIcc hw_uIcc
    (riemannFanAvg_mem_uIcc_of_mul_le hLip hαn hCFL' huL (Set.uIcc_subset_Icc huL huR hw_uIcc))

/-- Maximum-principle preservation `calU ϑ f uL uR n α ∈ Set.Icc m M` under a CFL bound. -/
theorem hec_over_fan_mpp {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    calU ϑ f uL uR n α ∈ Set.Icc m M :=
  Set.uIcc_subset_Icc huL huR (hec_over_fan_mem_uIcc hϑ hf hn hα hCFL huL huR)

private lemma jensen_intervalIntegral_le {m M : ℝ} {η g : ℝ → ℝ}
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g θ ∈ Set.Icc m M) :
    η (∫ θ in (0 : ℝ)..1, g θ) ≤ ∫ θ in (0 : ℝ)..1, η (g θ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  have hae : ∀ᵐ θ ∂μ, g θ ∈ Set.Icc m M := (ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun θ hθ ↦ hg_mem θ ⟨hθ.1.le, hθ.2⟩)
  simpa only [intervalIntegral.integral_of_le zero_le_one, μ, Function.comp_def] using
    hη_conv.map_integral_le hη_cont isClosed_Icc hae
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hη_cont.comp hg_cont hg_mem).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma hec_over_fan_of_pointwise {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f q : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ} {η : ℝ → ℝ}
    (hf : IsFluxLipschitzOn f m M Lf)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_cont : ContinuousOn q (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) (hα : 0 < α) (hCFL : Lf ≤ α)
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M)
    (hpt_rf : ∀ w ∈ Set.Icc m M, η (riemannFanAvg f uL w n (α * ‖n‖)) ≤
      (η uL + η w) / 2 - ⟪q w - q uL, n⟫_ℝ / (2 * (α * ‖n‖))) :
    η (calU ϑ f uL uR n α) ≤
      (η uL + olEta ϑ η uL uR) / 2 - (qEC ϑ q uL uR n - ⟪q uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
  obtain ⟨hLip, hαn, hCFL'⟩ := lipschitzOnWith_cfl hf hn hα hCFL
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  let rFn : ℝ → ℝ := fun θ ↦ (uL + wFn θ) / 2 - ⟪f (wFn θ) - f uL, n⟫_ℝ / (2 * (α * ‖n‖))
  have hw_cont := continuousOn_entropyInv_comp hϑ uL uR
  have hw_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, wFn θ ∈ Set.Icc m M :=
    fun θ hθ ↦ Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)
  have hr_eq : ∀ θ, riemannFanAvg f uL (wFn θ) n (α * ‖n‖) = rFn θ :=
    fun θ ↦ riemannFanAvg_def _ _ _ _ _
  have hr_cont : ContinuousOn rFn (Set.Icc 0 1) :=
    ((continuousOn_const.add hw_cont).div_const _).sub
      ((((hLip.continuousOn.comp hw_cont hw_mem).sub continuousOn_const).inner (𝕜 := ℝ)
        (continuousOn_const (c := n))).div_const _)
  have hr_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, rFn θ ∈ Set.Icc m M := fun θ hθ ↦ by
    rw [← hr_eq θ]; exact riemannFanAvg_mem_Icc_of_mul_le hLip hαn hCFL' huL (hw_mem θ hθ)
  have hi_ηw : IntervalIntegrable (fun θ ↦ η (wFn θ)) volume 0 1 :=
    (hη_cont.comp hw_cont hw_mem).intervalIntegrable_of_Icc zero_le_one
  have hi_qw : IntervalIntegrable (fun θ ↦ ⟪q (wFn θ), n⟫_ℝ) volume 0 1 :=
    ((hq_cont.comp hw_cont hw_mem).inner (𝕜 := ℝ)
      (continuousOn_const (c := n))).intervalIntegrable_of_Icc zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hη_cont.comp hr_cont hr_mem).intervalIntegrable_of_Icc zero_le_one)
    (((intervalIntegrable_const.add hi_ηw).div_const _).sub
      ((hi_qw.sub intervalIntegrable_const).div_const _)) fun θ hθ ↦ by
        have h1 := hpt_rf (wFn θ) (hw_mem θ hθ); rw [hr_eq θ] at h1
        simpa only [Function.comp_apply, inner_sub_left, mul_assoc] using h1
  rw [calU_eq_integral_riemannFanAvg hϑ (hLip.continuousOn.mono (Set.uIcc_subset_Icc huL huR)) n α,
    intervalIntegral.integral_congr fun θ _ ↦ hr_eq θ]
  refine (jensen_intervalIntegral_le hη_conv hη_cont hr_cont hr_mem).trans (hmono.trans_eq ?_)
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const.add hi_ηw).div_const _)
    ((hi_qw.sub intervalIntegrable_const).div_const _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hi_ηw,
    intervalIntegral.integral_sub hi_qw intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, one_smul,
    one_smul, olEta_apply, qEC_apply, mul_assoc]

/-- Smooth convex entropy inequality for the EC Riemann-fan intermediate state `calU`. -/
theorem hec_over_fan_entropy {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f q : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ} {η : ℝ → ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) (hPair : IsSmoothEntropyPair f m M η q)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) (hα : 0 < α) (hCFL : Lf ≤ α)
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (calU ϑ f uL uR n α) ≤
      (η uL + olEta ϑ η uL uR) / 2 - (qEC ϑ q uL uR n - ⟪q uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
  obtain ⟨hLip, hαn, hCFL'⟩ := lipschitzOnWith_cfl hf hn hα hCFL
  obtain ⟨hη_cd, hη''_nn, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η q).mp hPair
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    ((contDiff_one_deriv hη_cd).continuous_deriv le_rfl).continuousOn
  have hibp_n : ∀ u ∈ Set.Icc m M, ⟪q u - q m, n⟫_ℝ =
      deriv η u * ⟪f u, n⟫_ℝ - deriv η m * ⟪f m, n⟫_ℝ -
        ∫ K in m..u, deriv (deriv η) K * ⟪f K, n⟫_ℝ := fun u hu ↦ by
    have hint_vec : IntervalIntegrable (fun w ↦ deriv (deriv η) w • f w) volume m u :=
      (hη''_cont.smul hLip.continuousOn |>.mono
        (Set.uIcc_subset_Icc ⟨le_rfl, huL.1.trans huL.2⟩ hu)).intervalIntegrable
    rw [hq_ibp m ⟨le_rfl, huL.1.trans huL.2⟩ u hu, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, fluxInnerPot_eq hint_vec n]
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_of_isSmoothEntropyPair hPair
  exact hec_over_fan_of_pointwise hϑ hf hη_conv hη_cont
    (continuousOn_q_of_isSmoothEntropyPair hLip.continuousOn hPair (huL.1.trans huL.2))
    hn hα hCFL huL huR fun w hw ↦ riemannFanAvg_entropy_le_of_ibp hLip hαn hCFL'
      (fun u _ ↦ ((hη_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt
        |>.hasDerivWithinAt)
      (fun u _ ↦ ((contDiff_one_deriv hη_cd).differentiable one_ne_zero).differentiableAt
        |>.hasDerivAt.hasDerivWithinAt) hη''_cont hη''_nn hibp_n huL hw

/-- Kružkov entropy inequality for the EC Riemann-fan intermediate state `calU`. -/
theorem hec_over_fan_kruzkov {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    kruzkovEntropy K (calU ϑ f uL uR n α) ≤
      (kruzkovEntropy K uL + olEta ϑ (kruzkovEntropy K) uL uR) / 2 -
        (qEC ϑ (kruzkovFlux f K) uL uR n - ⟪kruzkovFlux f K uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
  obtain ⟨hLip, hαn, hCFL'⟩ := lipschitzOnWith_cfl hf hn hα hCFL
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_kruzkovEntropy m M K
  exact hec_over_fan_of_pointwise hϑ hf hη_conv hη_cont
    (continuousOn_kruzkovFlux hLip.continuousOn K) hn hα hCFL huL huR fun w hw ↦ by
      simpa only [kruzkovEntropy_apply, kruzkovFlux_apply] using
        riemannFanAvg_kruzkov_le_of_mul_le hLip hαn hCFL' huL hw K

/-- Maximum-principle preservation for any flux `hEc` satisfying `IsECFlux ϑ f m M hEc`. -/
theorem hec_over_fan_mpp_of_isECFlux {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ}
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hIs : IsECFlux ϑ f m M hEc) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    (1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
        (hEc uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖) ∈ Set.Icc m M := by
  rw [eq_ecFlux_of_isECFlux hϑ (continuousOn_of_isFluxLipschitzOn hf) hIs huL huR n]
  exact hec_over_fan_mpp hϑ hf hn hα hCFL huL huR

/-- Smooth convex entropy inequality for any flux `hEc` satisfying `IsECFlux ϑ f m M hEc`. -/
theorem hec_over_fan_entropy_of_isECFlux {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f q : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ} {η : ℝ → ℝ}
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hIs : IsECFlux ϑ f m M hEc) (hPair : IsSmoothEntropyPair f m M η q)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) (hα : 0 < α) (hCFL : Lf ≤ α)
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η ((1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
        (hEc uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖)) ≤
      (η uL + olEta ϑ η uL uR) / 2 - (qEC ϑ q uL uR n - ⟪q uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
  rw [eq_ecFlux_of_isECFlux hϑ (continuousOn_of_isFluxLipschitzOn hf) hIs huL huR n]
  exact hec_over_fan_entropy hϑ hf hPair hn hα hCFL huL huR

/-- Kružkov entropy inequality for any flux `hEc` satisfying `IsECFlux ϑ f m M hEc`. -/
theorem hec_over_fan_kruzkov_of_isECFlux {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf α uL uR : ℝ}
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hIs : IsECFlux ϑ f m M hEc) {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0)
    (hα : 0 < α) (hCFL : Lf ≤ α) (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    kruzkovEntropy K ((1 - betaEC ϑ uL uR) * uL + betaEC ϑ uL uR * uR -
        (hEc uL uR n - ⟪f uL, n⟫_ℝ) / (2 * α * ‖n‖)) ≤
      (kruzkovEntropy K uL + olEta ϑ (kruzkovEntropy K) uL uR) / 2 -
        (qEC ϑ (kruzkovFlux f K) uL uR n - ⟪kruzkovFlux f K uL, n⟫_ℝ) / (2 * α * ‖n‖) := by
  rw [eq_ecFlux_of_isECFlux hϑ (continuousOn_of_isFluxLipschitzOn hf) hIs huL huR n]
  exact hec_over_fan_kruzkov hϑ hf hn hα hCFL huL huR K

/-- Convexity bound `olEta ϑ η uL uR - η uL ≤ 2 * betaEC ϑ uL uR * (η uR - η uL)`. -/
theorem olEta_sub_le {ϑ η : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {m M uL uR : ℝ}
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    olEta ϑ η uL uR - η uL ≤ 2 * betaEC ϑ uL uR * (η uR - η uL) := by
  by_cases heq : uL = uR
  · subst heq; rw [olEta_self hϑ]; ring_nf; rfl
  · let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
    let σ : ℝ → ℝ := fun θ ↦ (wFn θ - uL) / (uR - uL)
    have hw_cont := continuousOn_entropyInv_comp hϑ uL uR
    have hw_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, wFn θ ∈ Set.Icc m M :=
      fun θ hθ ↦ Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, η (wFn θ) ≤ η uL + σ θ * (η uR - η uL) := fun θ hθ ↦ by
      have hσ_mem := ratio_mem_Icc_of_mem_uIcc heq (entropyInv_mem_uIcc hϑ hθ)
      have hconv := hη_conv.2 huL huR (sub_nonneg.mpr hσ_mem.2) hσ_mem.1 (by ring)
      rw [show (1 - σ θ) • uL + σ θ • uR = wFn θ from by
        simp only [smul_eq_mul, σ]; field_simp [sub_ne_zero.mpr (Ne.symm heq)]; ring,
        smul_eq_mul, smul_eq_mul] at hconv
      linarith
    have hi_σ : IntervalIntegrable (fun θ ↦ σ θ * (η uR - η uL)) volume 0 1 :=
      (((hw_cont.sub continuousOn_const).div_const _).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one).mul_const _
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((hη_cont.comp hw_cont hw_mem).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const.add hi_σ) hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const hi_σ,
      intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_mul_const] at hmono
    simp only [Function.comp_apply] at hmono
    have hβ : ∫ θ in (0 : ℝ)..1, σ θ = 2 * betaEC ϑ uL uR := by
      rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]; dsimp only [σ, wFn]; ring
    rw [hβ, ← olEta_apply] at hmono; linarith

/-- Quadratic square entropy `ϑ(u) = (1 / 2) * u ^ 2`. -/
noncomputable def halfSq (u : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2

/-- Function-level unfolding of `halfSq`. -/
theorem halfSq_def : halfSq = fun u ↦ (1 / 2 : ℝ) * u ^ 2 := by rfl

/-- Pointwise evaluation formula for `halfSq`. -/
@[simp, grind =]
theorem halfSq_apply (u : ℝ) : halfSq u = (1 / 2 : ℝ) * u ^ 2 := by rfl

/-- `halfSq` satisfies `IsStrictConvexEntropy`. -/
theorem isStrictConvexEntropy_halfSq : IsStrictConvexEntropy halfSq := by
  rw [isStrictConvexEntropy_iff]
  have hd : ∀ u : ℝ, deriv halfSq u = u := fun u ↦
    (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring) :
      HasDerivAt halfSq u u).deriv
  refine ⟨by rw [halfSq_def]; fun_prop, fun u ↦ ?_⟩
  rw [show deriv halfSq = id from funext hd]; simp

/-- Entropy variable for `halfSq`: `entropyVar halfSq u = u`. -/
theorem entropyVar_halfSq (u : ℝ) : entropyVar halfSq u = u := by
  rw [entropyVar_apply]
  exact (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring) :
    HasDerivAt halfSq u u).deriv

/-- Inverse entropy variable for `halfSq`: `entropyInv halfSq w = w`. -/
theorem entropyInv_halfSq (w : ℝ) : entropyInv halfSq w = w := by
  have h := entropyInv_entropyVar isStrictConvexEntropy_halfSq w; rwa [entropyVar_halfSq] at h

/-- Weight coefficient for `halfSq`: `betaEC halfSq uL uR = 1 / 4`. -/
@[simp, grind =]
theorem betaEC_halfSq (uL uR : ℝ) : betaEC halfSq uL uR = 1 / 4 := by
  by_cases heq : uL = uR
  · subst heq; exact betaEC_self halfSq uL
  · rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq,
      show (fun θ : ℝ ↦ (entropyInv halfSq (θ * entropyVar halfSq uR +
          (1 - θ) * entropyVar halfSq uL) - uL) / (uR - uL)) = fun θ ↦ θ from funext fun θ ↦ by
        rw [entropyVar_halfSq, entropyVar_halfSq, entropyInv_halfSq]
        field_simp [sub_ne_zero.mpr (Ne.symm heq)]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
        (f' := fun t : ℝ ↦ t)
        (fun x _ ↦ ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
        (continuous_id.intervalIntegrable 0 1)]
    norm_num

/-- Ratio bound for `halfSq`: `entropyRatioBound halfSq m M ≤ 1`. -/
theorem entropyRatioBound_halfSq_le_one (m M : ℝ) : entropyRatioBound halfSq m M ≤ 1 := by
  rw [entropyRatioBound_def]
  have hd : ∀ u : ℝ, deriv (deriv halfSq) u = 1 := fun u ↦ by
    have hfun : deriv halfSq = id := funext fun x ↦ by
      rw [← entropyVar_apply, entropyVar_halfSq]; rfl
    rw [hfun]; simp
  by_cases hmM : m < M
  · refine csSup_le ⟨1, M, right_mem_Icc.mpr hmM.le, m, left_mem_Icc.mpr hmM.le, hmM.ne', ?_⟩ ?_
    · rw [hd M, entropyVar_halfSq, entropyVar_halfSq, one_mul, div_self (sub_ne_zero.mpr hmM.ne')]
    · rintro r ⟨uR, _, uL, _, hne, rfl⟩
      rw [hd uR, entropyVar_halfSq, entropyVar_halfSq, one_mul, div_self (sub_ne_zero.mpr hne)]
  · have hempty : { r : ℝ | ∃ uR ∈ Set.Icc m M, ∃ uL ∈ Set.Icc m M, uR ≠ uL ∧
        r = deriv (deriv halfSq) uR * (uR - uL) /
          (entropyVar halfSq uR - entropyVar halfSq uL) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro uR huR uL huL hne _
      exact hne (le_antisymm (huR.2.trans ((not_lt.mp hmM).trans huL.1))
        (huL.2.trans ((not_lt.mp hmM).trans huR.1)))
    rw [hempty, Real.sSup_empty]; norm_num

/-- Sharp `(Lf / 2)` sensitivity bound for the square-entropy EC flux `ecFlux halfSq`. -/
theorem ecFlux_halfSq_sub_le {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) {u₁ u₂ u : ℝ}
    (hu₁ : u₁ ∈ Set.Icc m M) (hu₂ : u₂ ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (n : EuclideanSpace ℝ (Fin 2)) :
    |ecFlux halfSq f u₁ u n - ecFlux halfSq f u₂ u n| ≤ (Lf / 2) * ‖n‖ * |u₁ - u₂| := by
  have hf_cont := continuousOn_of_isFluxLipschitzOn hf
  rw [ecFlux_apply, ecFlux_apply, ← intervalIntegral.integral_sub
    (intervalIntegrable_ecFlux_integrand isStrictConvexEntropy_halfSq
      (hf_cont.mono (Set.uIcc_subset_Icc hu₁ hu)) n)
    (intervalIntegrable_ecFlux_integrand isStrictConvexEntropy_halfSq
      (hf_cont.mono (Set.uIcc_subset_Icc hu₂ hu)) n),
    show (fun θ : ℝ ↦
        ⟪f (entropyInv halfSq (θ * entropyVar halfSq u + (1 - θ) * entropyVar halfSq u₁)), n⟫_ℝ -
        ⟪f (entropyInv halfSq (θ * entropyVar halfSq u + (1 - θ) * entropyVar halfSq u₂)), n⟫_ℝ) =
      fun θ ↦ ⟪f (θ * u + (1 - θ) * u₁) - f (θ * u + (1 - θ) * u₂), n⟫_ℝ from
      funext fun θ ↦ by simp only [entropyVar_halfSq, entropyInv_halfSq, inner_sub_left]]
  have hint_abs : IntervalIntegrable (fun θ ↦
      ‖⟪f (θ * u + (1 - θ) * u₁) - f (θ * u + (1 - θ) * u₂), n⟫_ℝ‖) volume 0 1 :=
    (ContinuousOn.norm (((hf_cont.comp (by fun_prop) fun _ hθ ↦ Set.uIcc_subset_Icc hu₁ hu
      (convexComb_mem_uIcc hθ)).sub (hf_cont.comp (by fun_prop) fun _ hθ ↦
        Set.uIcc_subset_Icc hu₂ hu (convexComb_mem_uIcc hθ))).inner (𝕜 := ℝ)
        (continuousOn_const (c := n)))).intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := fun θ ↦ ⟪f (θ * u + (1 - θ) * u₁) - f (θ * u + (1 - θ) * u₂), n⟫_ℝ)
    zero_le_one).trans ?_
  calc ∫ θ in (0 : ℝ)..1, ‖⟪f (θ * u + (1 - θ) * u₁) - f (θ * u + (1 - θ) * u₂), n⟫_ℝ‖
      ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * (Lf * ‖n‖ * |u₁ - u₂|) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_abs
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (by fun_prop)) fun θ hθ ↦ ?_
        rw [Real.norm_eq_abs]
        refine (abs_inner_flux_sub_le_of_isFluxLipschitzOn hf
          (Set.uIcc_subset_Icc hu₂ hu (convexComb_mem_uIcc hθ))
          (Set.uIcc_subset_Icc hu₁ hu (convexComb_mem_uIcc hθ)) n).trans_eq ?_
        rw [show θ * u + (1 - θ) * u₁ - (θ * u + (1 - θ) * u₂) = (1 - θ) * (u₁ - u₂) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]; ring
    _ = (Lf / 2) * ‖n‖ * |u₁ - u₂| := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2)
            (fun y _ ↦ ((hasDerivAt_id y).sub
              ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ))).congr_deriv (by ring))
            ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1)]
        norm_num; ring

end RiemannFanEC

/-! ### 5. Interface Flux Bridges -/

section InterfaceBridges

/-- Bridge from `IsMonotoneInterfaceFlux` to `IsMonotoneConservativeFlux` at `‖n‖ = 1`. -/
theorem IsMonotoneInterfaceFlux.toScalar {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    IsMonotoneConservativeFlux f hIf m M L₁ L₂ n := by
  obtain ⟨hL₁, hL₂, hcons, hsym, hmL, haR, hl1, hl2⟩ :=
    (isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono
  exact isMonotoneConservativeFlux_iff.mpr ⟨hL₁, hL₂, fun u hu ↦ hcons u hu n hn,
    fun uL huL uR huR ↦ hsym uL huL uR huR n hn,
    fun u₁ h1 u₂ h2 uR h3 hle ↦ hmL n hn uR h3 h1 h2 hle,
    fun uL h1 u₁ h2 u₂ h3 hle ↦ haR n hn uL h1 h2 h3 hle,
    fun u₁ h1 u₂ h2 uR h3 ↦ hl1 n hn u₁ h1 u₂ h2 uR h3,
    fun uL h1 u₁ h2 u₂ h3 ↦ hl2 n hn uL h1 u₁ h2 u₂ h3⟩

/-- Tadmor entropy comparison for any consistent monotone two-point flux `hIf`. -/
theorem ecFlux_sub_interfaceFlux_mul_nonneg_of_mono {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) (n : EuclideanSpace ℝ (Fin 2))
    (hcons : ∀ u ∈ Set.Icc m M, hIf u u n = ⟪f u, n⟫_ℝ)
    (hmL : ∀ uR ∈ Set.Icc m M, MonotoneOn (fun uL ↦ hIf uL uR n) (Set.Icc m M))
    (haR : ∀ uL ∈ Set.Icc m M, AntitoneOn (fun uR ↦ hIf uL uR n) (Set.Icc m M))
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    0 ≤ (entropyVar ϑ uR - entropyVar ϑ uL) * (ecFlux ϑ f uL uR n - hIf uL uR n) := by
  have hint := intervalIntegrable_ecFlux_integrand hϑ (hf.mono (Set.uIcc_subset_Icc huL huR)) n
  rw [ecFlux_apply, show hIf uL uR n = ∫ _ in (0 : ℝ)..1, hIf uL uR n by simp,
    ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hint_sub := hint.sub (intervalIntegrable_const (c := hIf uL uR n))
  have hw_mM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) ∈ Set.Icc m M :=
    fun _ hθ ↦ Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)
  rcases le_total uL uR with hLR | hRL
  · refine mul_nonneg (sub_nonneg.mpr ((strictMono_entropyVar hϑ).monotone hLR))
      ((intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c := (0 : ℝ)))
        hint_sub fun θ hθ ↦ ?_).trans_eq' (by simp))
    have hw := entropyInv_mem_uIcc (uL := uL) (uR := uR) hϑ hθ
    rw [Set.uIcc_of_le hLR, Set.mem_Icc] at hw
    rw [← hcons _ (hw_mM θ hθ), sub_nonneg]
    exact (hmL uR huR huL (hw_mM θ hθ) hw.1).trans (haR _ (hw_mM θ hθ) (hw_mM θ hθ) huR hw.2)
  · refine mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((strictMono_entropyVar hϑ).monotone hRL))
      ((intervalIntegral.integral_mono_on zero_le_one hint_sub
        (intervalIntegrable_const (c := (0 : ℝ))) fun θ hθ ↦ ?_).trans_eq (by simp))
    have hw := entropyInv_mem_uIcc (uL := uL) (uR := uR) hϑ hθ
    rw [Set.uIcc_of_ge hRL, Set.mem_Icc] at hw
    rw [← hcons _ (hw_mM θ hθ), sub_nonpos]
    exact (haR _ (hw_mM θ hθ) huR (hw_mM θ hθ) hw.1).trans (hmL uR huR (hw_mM θ hθ) huL hw.2)

/-- Tadmor entropy comparison for `IsMonotoneInterfaceFlux` at `‖n‖ = 1`. -/
theorem ecFlux_sub_interfaceFlux_mul_nonneg {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (Set.Icc m M)) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    0 ≤ (entropyVar ϑ uR - entropyVar ϑ uL) * (ecFlux ϑ f uL uR n - hIf uL uR n) := by
  have hS := hMono.toScalar hn
  exact ecFlux_sub_interfaceFlux_mul_nonneg_of_mono hϑ hf n (fun _ hu ↦ hS.consistent hu)
    (fun _ hR _ h1 _ h2 hle ↦ hS.mono_left h1 h2 hR hle)
    (fun _ hL _ h1 _ h2 hle ↦ hS.anti_right hL h1 h2 hle) huL huR

/-- Reflection conservation of `ecNumEntropyFlux` for conservative `hIf` at `‖n‖ = 1`. -/
theorem ecNumEntropyFlux_conservative {ϑ : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m M L₁ L₂ : ℝ} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    ecNumEntropyFlux ϑ f hIf uR uL (-n) = -ecNumEntropyFlux ϑ f hIf uL uR n := by
  rw [ecNumEntropyFlux_apply, ecNumEntropyFlux_apply, (hMono.toScalar hn).conservative huL huR,
    inner_neg_right, add_comm (fluxPotential ϑ f uR)]
  ring

/-- Interface entropy-dissipation bound comparing `ecNumEntropyFlux` to `canonEntropyFlux`. -/
theorem ecNumEntropyFlux_sub_canonEntropyFlux_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    ecNumEntropyFlux ϑ f hIf uL uR n - ⟪canonEntropyFlux ϑ f uL, n⟫_ℝ ≤
      entropyVar ϑ uL * (hIf uL uR n - ⟪f uL, n⟫_ℝ) := by
  have hpot := ecFlux_eq_fluxPotential_sub hϑ hf uL uR n
  have hnonneg := ecFlux_sub_interfaceFlux_mul_nonneg hϑ hf.continuousOn hMono hn huL huR
  simp only [ecNumEntropyFlux_apply, canonEntropyFlux_apply, inner_sub_left, real_inner_smul_left,
    inner_add_left] at *
  have hid : (1 / 2 : ℝ) * hIf uL uR n * (entropyVar ϑ uL + entropyVar ϑ uR) -
      (1 / 2 : ℝ) * (⟪fluxPotential ϑ f uL, n⟫_ℝ + ⟪fluxPotential ϑ f uR, n⟫_ℝ) -
      (entropyVar ϑ uL * ⟪f uL, n⟫_ℝ - ⟪fluxPotential ϑ f uL, n⟫_ℝ) =
      entropyVar ϑ uL * (hIf uL uR n - ⟪f uL, n⟫_ℝ) -
        (1 / 2 : ℝ) * ((entropyVar ϑ uR - entropyVar ϑ uL) *
          (ecFlux ϑ f uL uR n - hIf uL uR n)) := by
    linear_combination (1 / 2 : ℝ) * hpot
  rw [hid]; linarith

end InterfaceBridges

end Papers.arxiv_2406_14317
