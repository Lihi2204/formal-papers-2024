module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.ConservationLaw

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Centered Simple Waves of Positive Initial Width

Centered genuinely nonlinear simple waves of positive initial width $w > 0$, their characteristic
focus $(x_c, t_c)$, uniqueness and monotonicity of the initial spatial wave $u^o(w, x)$, linear
width-dilation invariance, classical interior satisfaction of $q(u)_t + f(u)_x = 0$, and
continuation of centered compressions beyond the collapse time $t_c > 0$ from Section 3.1 of Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* Characteristic focus and edge geometry: `simpleWaveCenterTime`, `simpleWaveCenterPos`,
  `simpleWaveCenterTime_ne_zero`, `simpleWaveCenterPos_eq_add_mul`, `simpleWaveEdges_intersect_iff`,
  `rarefaction_iff_centerTime_neg`, `compression_iff_centerTime_pos`.
* Inverse characteristic speed and initial spatial wave: `charFocusMap`, `bijOn_charFocusMap`,
  `eigenvalSimpleInv`, `hasDerivAt_eigenvalSimpleInv`, `centeredWaveInitial`,
  `centeredWaveInitial_mem_domain`, `existsUnique_centeredWaveInitial`,
  `monotone_eigenval_centeredWaveInitial`, `antitone_eigenval_centeredWaveInitial`,
  `centeredWaveInitial_scale`.
* Spacetime centered simple waves and compression collapse continuation: `centeredSimpleWave`,
  `centeredSimpleWave_conservation_eq_zero`, `tendsto_centeredSimpleWave_collapse_of_lt`,
  `tendsto_centeredSimpleWave_collapse_of_gt`, `centeredCompressionContinuation`,
  `tendsto_centeredCompressionContinuation_collapse`.

## Source correspondence

* Centered simple waves of positive initial width: `simpleWaveCenterTime`,
  `simpleWaveCenterPos`, `rarefaction_iff_centerTime_neg`, `compression_iff_centerTime_pos`,
  `charFocusMap`, `bijOn_charFocusMap`, `centeredWaveInitial`, `existsUnique_centeredWaveInitial`,
  `monotone_eigenval_centeredWaveInitial`, `antitone_eigenval_centeredWaveInitial`,
  `centeredWaveInitial_scale`, `centeredSimpleWave`, `centeredSimpleWave_conservation_eq_zero`,
  `tendsto_centeredSimpleWave_collapse_of_lt`, `tendsto_centeredSimpleWave_collapse_of_gt`,
  `centeredCompressionContinuation`, `tendsto_centeredCompressionContinuation_collapse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology

/-! ### Characteristic Focus and Rarefaction / Compression Regimes -/

section CenteredSimpleWave

variable {N : ℕ} {L : ConservationLaw N}

/-- Characteristic focus time $t_c := w / (\lambda_k(u_-) - \lambda_k(u_+))$. -/
noncomputable def simpleWaveCenterTime (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (w : ℝ) : ℝ :=
  w / (L.eigenval k uL - L.eigenval k uR)

/-- Definitional formula for `simpleWaveCenterTime`. -/
theorem simpleWaveCenterTime_def (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (w : ℝ) :
    simpleWaveCenterTime L k uL uR w = w / (L.eigenval k uL - L.eigenval k uR) := by
  rw [simpleWaveCenterTime]

/-- Characteristic focus position $x_c := \lambda_k(u_-) t_c$. -/
noncomputable def simpleWaveCenterPos (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (w : ℝ) : ℝ :=
  L.eigenval k uL * simpleWaveCenterTime L k uL uR w

/-- Definitional formula for `simpleWaveCenterPos`. -/
theorem simpleWaveCenterPos_def (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (w : ℝ) :
    simpleWaveCenterPos L k uL uR w = L.eigenval k uL * simpleWaveCenterTime L k uL uR w := by
  rw [simpleWaveCenterPos]

/-- Linear scaling of `simpleWaveCenterTime` with initial width $w$. -/
@[simp] theorem simpleWaveCenterTime_mul (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (α w : ℝ) :
    simpleWaveCenterTime L k uL uR (α * w) = α * simpleWaveCenterTime L k uL uR w := by
  rw [simpleWaveCenterTime, simpleWaveCenterTime, mul_div_assoc]

/-- Linear scaling of `simpleWaveCenterPos` with initial width $w$. -/
@[simp] theorem simpleWaveCenterPos_mul (L : ConservationLaw N) (k : Fin N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (α w : ℝ) :
    simpleWaveCenterPos L k uL uR (α * w) = α * simpleWaveCenterPos L k uL uR w := by
  rw [simpleWaveCenterPos, simpleWaveCenterTime_mul, simpleWaveCenterPos]; ring

/-- On a genuinely nonlinear field with $\zeta_+ \ne 0$ and $w > 0$, $t_c \ne 0$. -/
theorem simpleWaveCenterTime_ne_zero (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) {w : ℝ} (hw : 0 < w) :
    simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w ≠ 0 :=
  div_ne_zero hw.ne' <| sub_ne_zero.mpr <| Ne.symm <|
    mt (W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr hζ_ne

/-- Right-edge focus identity $x_c = w + \lambda_k(u_+) t_c$. -/
theorem simpleWaveCenterPos_eq_add_mul {k : Fin N} {uL uR : EuclideanSpace ℝ (Fin N)}
    (hne : L.eigenval k uL ≠ L.eigenval k uR) (w : ℝ) :
    simpleWaveCenterPos L k uL uR w = w + L.eigenval k uR * simpleWaveCenterTime L k uL uR w := by
  have hsub : L.eigenval k uL - L.eigenval k uR ≠ 0 := sub_ne_zero.mpr hne
  rw [simpleWaveCenterPos, simpleWaveCenterTime]
  field_simp
  ring

/-- Unique intersection of left edge $x = \lambda_k(u_-) t$ and right edge
$x = w + \lambda_k(u_+) t$ at $(x_c, t_c)$. -/
theorem simpleWaveEdges_intersect_iff {k : Fin N} {uL uR : EuclideanSpace ℝ (Fin N)}
    (hne : L.eigenval k uL ≠ L.eigenval k uR) (w x t : ℝ) :
    x = L.eigenval k uL * t ∧ x = w + L.eigenval k uR * t ↔
      x = simpleWaveCenterPos L k uL uR w ∧ t = simpleWaveCenterTime L k uL uR w := by
  have hsub : L.eigenval k uL - L.eigenval k uR ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨fun ⟨hxL, hxR⟩ ↦ ?_, fun ⟨hx, ht⟩ ↦ ?_⟩
  · have ht : t = simpleWaveCenterTime L k uL uR w := by
      rw [simpleWaveCenterTime, eq_div_iff hsub]; linarith
    exact ⟨by rw [hxL, ht, simpleWaveCenterPos], ht⟩
  · subst hx ht
    exact ⟨rfl, simpleWaveCenterPos_eq_add_mul hne w⟩

/-- Rarefaction characterization $0 < \zeta_+ \iff \lambda_k(u_-) < \lambda_k(u_+) \iff t_c < 0$. -/
theorem rarefaction_iff_centerTime_neg (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w) :
    (0 < ζR ↔ L.eigenval k uL < L.eigenval k (W.simpleCurve k uL ζR)) ∧
      (L.eigenval k uL < L.eigenval k (W.simpleCurve k uL ζR) ↔
        simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w < 0) :=
  ⟨W.pos_iff_eigenval_lt_eigenval_simpleCurve hgnl huL hζ,
    ⟨fun hlt ↦ div_neg_of_pos_of_neg hw (sub_neg.mpr hlt), fun htc ↦ by
      by_contra hnot
      exact not_le.mpr htc (div_nonneg hw.le (sub_nonneg.mpr (not_lt.mp hnot)))⟩⟩

/-- Compression characterization $\zeta_+ < 0 \iff \lambda_k(u_+) < \lambda_k(u_-) \iff 0 < t_c$. -/
theorem compression_iff_centerTime_pos (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w) :
    (ζR < 0 ↔ L.eigenval k (W.simpleCurve k uL ζR) < L.eigenval k uL) ∧
      (L.eigenval k (W.simpleCurve k uL ζR) < L.eigenval k uL ↔
        0 < simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w) :=
  ⟨W.neg_iff_eigenval_simpleCurve_lt_eigenval hgnl huL hζ,
    ⟨fun hlt ↦ div_pos hw (sub_pos.mpr hlt), fun htc ↦ by
      by_contra hnot
      exact not_le.mpr htc
        (div_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr (not_lt.mp hnot)))⟩⟩

/-! ### Characteristic Foot-Point Map and Initial Spatial Wave -/

/-- Initial characteristic foot-point map $x^o(\zeta) := x_c - \lambda_k(W_k(u_-, \zeta)) t_c$. -/
noncomputable def charFocusMap (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w ζ : ℝ) : ℝ :=
  simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w -
    L.eigenval k (W.simpleCurve k uL ζ) * simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w

/-- Definitional formula for `charFocusMap`. -/
theorem charFocusMap_def (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w ζ : ℝ) :
    charFocusMap W k uL ζR w ζ =
      simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w -
        L.eigenval k (W.simpleCurve k uL ζ) *
          simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w := by
  rw [charFocusMap]

/-- At $\zeta = 0$, the characteristic foot-point lies at the origin $x^o(0) = 0$. -/
@[simp] theorem charFocusMap_zero (W : WaveCurveFamily L) (k : Fin N)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) (ζR w : ℝ) :
    charFocusMap W k uL ζR w 0 = 0 := by
  simp [charFocusMap, W.simpleCurve_zero k uL huL, simpleWaveCenterPos]

/-- At $\zeta = \zeta_+$, the foot-point lies at the right edge $x^o(\zeta_+) = w$. -/
theorem charFocusMap_end (W : WaveCurveFamily L) {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζR : ℝ}
    (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) (w : ℝ) :
    charFocusMap W k uL ζR w ζR = w := by
  have hne : L.eigenval k uL ≠ L.eigenval k (W.simpleCurve k uL ζR) :=
    fun h ↦ hζ_ne ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr h.symm)
  rw [charFocusMap, simpleWaveCenterPos_eq_add_mul hne w, add_sub_cancel_right]

/-- `charFocusMap` maps `uIcc 0 ζR` bijectively onto `Icc 0 w` for $\zeta_+ \ne 0$ and $w > 0$. -/
theorem bijOn_charFocusMap (W : WaveCurveFamily L) {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζR : ℝ}
    (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) {w : ℝ} (hw : 0 < w) :
    BijOn (charFocusMap W k uL ζR w) (uIcc 0 ζR) (Icc 0 w) := by
  have hsub : uIcc 0 ζR ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
  have hcontE : ContinuousOn (fun s ↦ L.eigenval k (W.simpleCurve k uL s)) (uIcc 0 ζR) :=
    fun s hs ↦ (W.hasDerivAt_eigenval_simpleCurve k huL (hsub hs)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (charFocusMap W k uL ζR w) (uIcc 0 ζR) :=
    continuousOn_const.sub (hcontE.mul continuousOn_const)
  have hz0 := charFocusMap_zero W k huL ζR w
  have hze := charFocusMap_end W hgnl huL hζ hζ_ne w
  rcases lt_or_gt_of_ne hζ_ne with hneg | hpos
  · rw [uIcc_of_ge hneg.le] at hsub hcont ⊢
    have htc : 0 < simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w :=
      (compression_iff_centerTime_pos W hgnl huL hζ hw).2.mp
        ((compression_iff_centerTime_pos W hgnl huL hζ hw).1.mp hneg)
    have hanti : StrictAntiOn (charFocusMap W k uL ζR w) (Icc ζR 0) := fun a ha b hb hab ↦ by
      have heig := W.strictMonoOn_eigenval_simpleCurve hgnl huL (hsub ha) (hsub hb) hab
      dsimp only [charFocusMap]; nlinarith
    refine ⟨fun s hs ↦ ⟨?_, (hanti.antitoneOn ⟨le_rfl, hneg.le⟩ hs hs.1).trans_eq hze⟩,
      hanti.injOn, fun y hy ↦ ?_⟩
    · rw [← hz0]; exact hanti.antitoneOn hs ⟨hneg.le, le_rfl⟩ hs.2
    · exact intermediate_value_Icc' hneg.le hcont ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [uIcc_of_le hpos.le] at hsub hcont ⊢
    have htc : simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w < 0 :=
      (rarefaction_iff_centerTime_neg W hgnl huL hζ hw).2.mp
        ((rarefaction_iff_centerTime_neg W hgnl huL hζ hw).1.mp hpos)
    have hmono : StrictMonoOn (charFocusMap W k uL ζR w) (Icc 0 ζR) := fun a ha b hb hab ↦ by
      have heig := W.strictMonoOn_eigenval_simpleCurve hgnl huL (hsub ha) (hsub hb) hab
      dsimp only [charFocusMap]; nlinarith
    refine ⟨fun s hs ↦ ⟨?_, (hmono.monotoneOn hs ⟨hpos.le, le_rfl⟩ hs.2).trans_eq hze⟩,
      hmono.injOn, fun y hy ↦ ?_⟩
    · rw [← hz0]; exact hmono.monotoneOn ⟨le_rfl, hpos.le⟩ hs hs.1
    · exact intermediate_value_Icc hpos.le hcont ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Inverse parameter map of $\zeta \mapsto \lambda_k(W_k(u_-, \zeta))$ on `W.simpleDomain k uL`. -/
noncomputable def eigenvalSimpleInv (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ξ : ℝ) : ℝ :=
  Function.invFunOn (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) (W.simpleDomain k uL) ξ

/-- Definitional formula for `eigenvalSimpleInv`. -/
theorem eigenvalSimpleInv_def (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ξ : ℝ) :
    eigenvalSimpleInv W k uL ξ =
      Function.invFunOn (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) (W.simpleDomain k uL) ξ := by
  rw [eigenvalSimpleInv]

/-- Left-inverse property of `eigenvalSimpleInv` on `W.simpleDomain k uL`. -/
theorem eigenvalSimpleInv_apply_eigenval (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k uL) :
    eigenvalSimpleInv W k uL (L.eigenval k (W.simpleCurve k uL ζ)) = ζ :=
  (W.strictMonoOn_eigenval_simpleCurve hgnl huL).injOn.bijOn_image.invOn_invFunOn.1 hζ

/-- Domain membership of `eigenvalSimpleInv` on the characteristic-speed image. -/
theorem eigenvalSimpleInv_mem_simpleDomain (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ξ : ℝ} (hξ : ξ ∈ (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL) :
    eigenvalSimpleInv W k uL ξ ∈ W.simpleDomain k uL :=
  (W.strictMonoOn_eigenval_simpleCurve hgnl huL).injOn.bijOn_image.surjOn.mapsTo_invFunOn hξ

/-- Right-inverse property of `eigenvalSimpleInv` on the characteristic-speed image. -/
theorem eigenval_simpleCurve_eigenvalSimpleInv (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ξ : ℝ} (hξ : ξ ∈ (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL) :
    L.eigenval k (W.simpleCurve k uL (eigenvalSimpleInv W k uL ξ)) = ξ :=
  (W.strictMonoOn_eigenval_simpleCurve hgnl huL).injOn.bijOn_image.invOn_invFunOn.2 hξ

/-- Differentiability of `eigenvalSimpleInv` on the characteristic-speed image. -/
theorem hasDerivAt_eigenvalSimpleInv (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ξ : ℝ} (hξ : ξ ∈ (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL) :
    HasDerivAt (eigenvalSimpleInv W k uL)
      (L.charNonlinearity k (W.simpleCurve k uL (eigenvalSimpleInv W k uL ξ)))⁻¹ ξ := by
  let S := (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL
  have hnhds : ∀ y ∈ S, S ∈ 𝓝 y := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (W.isOpen_simpleDomain k uL huL) ζ hζ
    have h1 : ζ - ε / 2 ∈ W.simpleDomain k uL := hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
      linarith)
    have h2 : ζ + ε / 2 ∈ W.simpleDomain k uL := hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have hsub := (W.ordConnected_simpleDomain k uL huL).out h1 h2
    have hm := W.strictMonoOn_eigenval_simpleCurve hgnl huL
    refine Filter.mem_of_superset (Ioo_mem_nhds (hm h1 hζ (by linarith)) (hm hζ h2 (by linarith)))
      (Ioo_subset_Icc_self.trans <| (intermediate_value_Icc (by linarith) fun s hs ↦
        (W.hasDerivAt_eigenval_simpleCurve k huL (hsub hs)).continuousAt.continuousWithinAt).trans
        (image_mono hsub))
  have hsmono : StrictMonoOn (eigenvalSimpleInv W k uL) S := fun a ha b hb hab ↦ by
    rwa [← (W.strictMonoOn_eigenval_simpleCurve hgnl huL).lt_iff_lt
      (eigenvalSimpleInv_mem_simpleDomain W hgnl huL ha)
      (eigenvalSimpleInv_mem_simpleDomain W hgnl huL hb),
      eigenval_simpleCurve_eigenvalSimpleInv W hgnl huL ha,
      eigenval_simpleCurve_eigenvalSimpleInv W hgnl huL hb]
  have hmem := eigenvalSimpleInv_mem_simpleDomain W hgnl huL hξ
  have himg : eigenvalSimpleInv W k uL '' S = W.simpleDomain k uL := Set.ext fun ζ ↦
    ⟨fun ⟨_, hy, h⟩ ↦ h ▸ eigenvalSimpleInv_mem_simpleDomain W hgnl huL hy,
     fun hζ ↦ ⟨_, ⟨ζ, hζ, rfl⟩, eigenvalSimpleInv_apply_eigenval W hgnl huL hζ⟩⟩
  exact HasDerivAt.of_local_left_inverse
    (hsmono.continuousAt_of_image_mem_nhds (hnhds ξ hξ)
      (himg ▸ (W.isOpen_simpleDomain k uL huL).mem_nhds hmem))
    (W.hasDerivAt_eigenval_simpleCurve k huL hmem)
    (hgnl _ (W.simpleCurve_mem_domain k uL huL _ hmem)).ne'
    (Filter.eventually_of_mem (hnhds ξ hξ)
      fun y hy ↦ eigenval_simpleCurve_eigenvalSimpleInv W hgnl huL hy)

/-- Initial spatial wave $u^o(w, x)$ of a centered simple $k$-wave of width $w$. -/
noncomputable def centeredWaveInitial (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if ζR = 0 then uL
  else if x ≤ 0 then uL
  else if w ≤ x then W.simpleCurve k uL ζR
  else
    let uR := W.simpleCurve k uL ζR
    W.simpleCurve k uL (eigenvalSimpleInv W k uL
      ((simpleWaveCenterPos L k uL uR w - x) / simpleWaveCenterTime L k uL uR w))

/-- Definitional formula for `centeredWaveInitial`. -/
theorem centeredWaveInitial_def (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w x : ℝ) :
    centeredWaveInitial W k uL ζR w x =
      if ζR = 0 then uL
      else if x ≤ 0 then uL
      else if w ≤ x then W.simpleCurve k uL ζR
      else
        let uR := W.simpleCurve k uL ζR
        W.simpleCurve k uL (eigenvalSimpleInv W k uL
          ((simpleWaveCenterPos L k uL uR w - x) / simpleWaveCenterTime L k uL uR w)) := by
  rw [centeredWaveInitial]

/-- Left-of-wave evaluation $u^o(w, x) = u_-$ for $x < 0$. -/
theorem centeredWaveInitial_of_lt_zero (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w : ℝ) {x : ℝ} (hx : x < 0) :
    centeredWaveInitial W k uL ζR w x = uL := by
  simp [centeredWaveInitial, hx.le]

/-- Right-of-wave evaluation $u^o(w, x) = u_+$ for $x > w > 0$. -/
theorem centeredWaveInitial_of_gt_width (W : WaveCurveFamily L) (k : Fin N)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) (ζR : ℝ) {w x : ℝ}
    (hw : 0 < w) (hx : w < x) :
    centeredWaveInitial W k uL ζR w x = W.simpleCurve k uL ζR := by
  by_cases hζ0 : ζR = 0
  · subst hζ0; simp [centeredWaveInitial, W.simpleCurve_zero k uL huL]
  · simp [centeredWaveInitial, hζ0, not_le.mpr (hw.trans hx), hx.le]

private lemma centeredWaveInitial_clamp (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    centeredWaveInitial W k uL ζR w x = centeredWaveInitial W k uL ζR w (max 0 (min w x)) := by
  by_cases hζ0 : ζR = 0
  · simp [centeredWaveInitial, hζ0]
  · by_cases hx0 : x ≤ 0
    · have hmx : max 0 (min w x) = 0 := max_eq_left ((min_le_right w x).trans hx0)
      rw [hmx]; simp [centeredWaveInitial, hζ0, hx0]
    · by_cases hxw : w ≤ x
      · have hmx : max 0 (min w x) = w := by rw [min_eq_left hxw, max_eq_right hw.le]
        rw [hmx]; simp [centeredWaveInitial, hζ0, hx0, hxw, not_le.mpr hw]
      · rw [min_eq_right (le_of_not_ge hxw), max_eq_right (le_of_not_ge hx0)]

/-- Along `charFocusMap`, `centeredWaveInitial` recovers $W_k(u_-, \zeta)$ on `uIcc 0 ζR`. -/
theorem centeredWaveInitial_charFocusMap (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) {w : ℝ} (hw : 0 < w) {ζ : ℝ}
    (hζ_mem : ζ ∈ uIcc 0 ζR) :
    centeredWaveInitial W k uL ζR w (charFocusMap W k uL ζR w ζ) = W.simpleCurve k uL ζ := by
  have hbij := bijOn_charFocusMap W hgnl huL hζ hζ_ne hw
  have hx_mem := hbij.mapsTo hζ_mem
  have hsub := (W.ordConnected_simpleDomain k uL huL).uIcc_subset
    (W.zero_mem_simpleDomain k uL huL) hζ
  by_cases hx0 : charFocusMap W k uL ζR w ζ ≤ 0
  · have hζ0 : ζ = 0 := hbij.injOn hζ_mem left_mem_uIcc
      ((le_antisymm hx0 hx_mem.1).trans (charFocusMap_zero W k huL ζR w).symm)
    subst hζ0
    simp [centeredWaveInitial, charFocusMap_zero W k huL ζR w, W.simpleCurve_zero k uL huL]
  · by_cases hxw : w ≤ charFocusMap W k uL ζR w ζ
    · have hζe : ζ = ζR := hbij.injOn hζ_mem right_mem_uIcc
        ((le_antisymm hx_mem.2 hxw).trans (charFocusMap_end W hgnl huL hζ hζ_ne w).symm)
      subst hζe
      simp [centeredWaveInitial, hζ_ne, charFocusMap_end W hgnl huL hζ hζ_ne w, not_le.mpr hw]
    · have htc_ne := simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ_ne hw
      simp only [centeredWaveInitial, hζ_ne, hx0, hxw, ↓reduceIte]
      have hq : (simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w -
          charFocusMap W k uL ζR w ζ) / simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w =
          L.eigenval k (W.simpleCurve k uL ζ) := by
        rw [charFocusMap]; field_simp; ring
      rw [hq, eigenvalSimpleInv_apply_eigenval W hgnl huL (hsub hζ_mem)]

/-- Domain invariance $u^o(w, x) \in \mathcal{U}$ across all $x \in \mathbb{R}$. -/
theorem centeredWaveInitial_mem_domain (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    centeredWaveInitial W k uL ζR w x ∈ L.domain := by
  by_cases hζ0 : ζR = 0
  · simp [centeredWaveInitial, hζ0, huL]
  · rw [centeredWaveInitial_clamp W k uL ζR hw x]
    have hx_mem : max 0 (min w x) ∈ Icc 0 w :=
      ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩
    obtain ⟨ζ, hζu, hxeq⟩ := (bijOn_charFocusMap W hgnl huL hζ hζ0 hw).surjOn hx_mem
    rw [← hxeq, centeredWaveInitial_charFocusMap W hgnl huL hζ hζ0 hw hζu]
    exact W.simpleCurve_mem_domain k uL huL ζ
      ((W.ordConnected_simpleDomain k uL huL).uIcc_subset
        (W.zero_mem_simpleDomain k uL huL) hζ hζu)

/-- Existence and uniqueness of $(x_c, t_c)$ and $u^o(w, \cdot)$ for any non-trivial simple wave
of initial width $w > 0$. -/
theorem existsUnique_centeredWaveInitial (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) {w : ℝ} (hw : 0 < w) :
    let uR := W.simpleCurve k uL ζR
    ∃! p : (ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin N)),
      p.1.1 = L.eigenval k uL * p.1.2 ∧
      p.1.1 = w + L.eigenval k uR * p.1.2 ∧
      (∀ x < 0, p.2 x = uL) ∧ (∀ x > w, p.2 x = uR) ∧
      (∀ x ∈ Icc 0 w, ∃ ζ ∈ W.simpleDomain k uL,
        p.2 x = W.simpleCurve k uL ζ ∧ p.1.1 - x = L.eigenval k (p.2 x) * p.1.2) := by
  intro uR
  have hne : L.eigenval k uL ≠ L.eigenval k uR :=
    fun h ↦ hζ_ne ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr h.symm)
  have htc_ne := simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ_ne hw
  have hsub := (W.ordConnected_simpleDomain k uL huL).uIcc_subset
    (W.zero_mem_simpleDomain k uL huL) hζ
  refine ⟨⟨(simpleWaveCenterPos L k uL uR w, simpleWaveCenterTime L k uL uR w),
    centeredWaveInitial W k uL ζR w⟩,
    ⟨rfl, simpleWaveCenterPos_eq_add_mul hne w,
      fun x hx ↦ centeredWaveInitial_of_lt_zero W k uL ζR w hx,
      fun x hx ↦ centeredWaveInitial_of_gt_width W k huL ζR hw hx, fun x hx ↦ ?_⟩, ?_⟩
  · dsimp only
    obtain ⟨ζ, hζm, rfl⟩ := (bijOn_charFocusMap W hgnl huL hζ hζ_ne hw).surjOn hx
    refine ⟨ζ, hsub hζm, centeredWaveInitial_charFocusMap W hgnl huL hζ hζ_ne hw hζm, ?_⟩
    rw [centeredWaveInitial_charFocusMap W hgnl huL hζ hζ_ne hw hζm, charFocusMap]; ring
  · rintro ⟨⟨xc', tc'⟩, u₀⟩ ⟨hL', hR', hlt, hgt, hfan⟩
    dsimp only at hL' hR' hlt hgt hfan
    obtain ⟨rfl, rfl⟩ := (simpleWaveEdges_intersect_iff hne w xc' tc').mp ⟨hL', hR'⟩
    refine Prod.ext rfl (funext fun x ↦ ?_)
    dsimp only
    by_cases hx0 : x < 0
    · rw [hlt x hx0, centeredWaveInitial_of_lt_zero W k uL ζR w hx0]
    · by_cases hxw : w < x
      · rw [hgt x hxw, centeredWaveInitial_of_gt_width W k huL ζR hw hxw]
      · obtain ⟨ζ, hζD, hu₀x, hfocus⟩ := hfan x ⟨not_lt.mp hx0, not_lt.mp hxw⟩
        obtain ⟨ζ', hζ'u, hx_eq⟩ :=
          (bijOn_charFocusMap W hgnl huL hζ hζ_ne hw).surjOn ⟨not_lt.mp hx0, not_lt.mp hxw⟩
        have heig : L.eigenval k (W.simpleCurve k uL ζ) = L.eigenval k (W.simpleCurve k uL ζ') :=
          mul_right_cancel₀ htc_ne <| by rw [← hu₀x, ← hfocus, ← hx_eq, charFocusMap]; ring
        rw [hu₀x, (W.strictMonoOn_eigenval_simpleCurve hgnl huL).injOn hζD (hsub hζ'u) heig,
          ← hx_eq, centeredWaveInitial_charFocusMap W hgnl huL hζ hζ_ne hw hζ'u]

private lemma eigenval_centeredWaveInitial_Icc (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) {w : ℝ} (hw : 0 < w) {x : ℝ}
    (hx : x ∈ Icc 0 w) :
    L.eigenval k (centeredWaveInitial W k uL ζR w x) =
      (simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w - x) /
        simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w := by
  obtain ⟨ζ, hζm, rfl⟩ := (bijOn_charFocusMap W hgnl huL hζ hζ_ne hw).surjOn hx
  have htc_ne := simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ_ne hw
  rw [centeredWaveInitial_charFocusMap W hgnl huL hζ hζ_ne hw hζm, charFocusMap]
  field_simp; ring

/-- For a rarefaction ($t_c < 0$), $\lambda_k(u^o(w, x))$ is monotone on $\mathbb{R}$ and strictly
increasing on `[0, w]`. -/
theorem monotone_eigenval_centeredWaveInitial (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w)
    (htc : simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w < 0) :
    Monotone (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) ∧
      StrictMonoOn (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) (Icc 0 w) := by
  have hζ_ne : ζR ≠ 0 := ((rarefaction_iff_centerTime_neg W hgnl huL hζ hw).1.mpr
    ((rarefaction_iff_centerTime_neg W hgnl huL hζ hw).2.mpr htc)).ne'
  have hs : StrictMonoOn (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) (Icc 0 w) :=
    fun a ha b hb hab ↦ by
      dsimp only
      rw [eigenval_centeredWaveInitial_Icc W hgnl huL hζ hζ_ne hw ha,
        eigenval_centeredWaveInitial_Icc W hgnl huL hζ hζ_ne hw hb, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr htc)
  refine ⟨fun a b hab ↦ ?_, hs⟩
  dsimp only
  rw [centeredWaveInitial_clamp W k uL ζR hw a, centeredWaveInitial_clamp W k uL ζR hw b]
  exact hs.monotoneOn ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩ (max_le_max le_rfl (min_le_min le_rfl hab))

/-- For a compression ($t_c > 0$), $\lambda_k(u^o(w, x))$ is antitone on $\mathbb{R}$ and strictly
decreasing on `[0, w]`. -/
theorem antitone_eigenval_centeredWaveInitial (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w)
    (htc : 0 < simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w) :
    Antitone (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) ∧
      StrictAntiOn (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) (Icc 0 w) := by
  have hζ_ne : ζR ≠ 0 := ((compression_iff_centerTime_pos W hgnl huL hζ hw).1.mpr
    ((compression_iff_centerTime_pos W hgnl huL hζ hw).2.mpr htc)).ne
  have hs : StrictAntiOn (fun x ↦ L.eigenval k (centeredWaveInitial W k uL ζR w x)) (Icc 0 w) :=
    fun a ha b hb hab ↦ by
      dsimp only
      rw [eigenval_centeredWaveInitial_Icc W hgnl huL hζ hζ_ne hw ha,
        eigenval_centeredWaveInitial_Icc W hgnl huL hζ hζ_ne hw hb, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr htc)
  refine ⟨fun a b hab ↦ ?_, hs⟩
  dsimp only
  rw [centeredWaveInitial_clamp W k uL ζR hw a, centeredWaveInitial_clamp W k uL ζR hw b]
  exact hs.antitoneOn ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩ (max_le_max le_rfl (min_le_min le_rfl hab))

/-- Linear width-dilation invariance $u^o(\alpha w, x) = u^o(w, x / \alpha)$ for $\alpha > 0$. -/
theorem centeredWaveInitial_scale (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w : ℝ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    centeredWaveInitial W k uL ζR (α * w) x = centeredWaveInitial W k uL ζR w (x / α) := by
  have hx0 : x ≤ 0 ↔ x / α ≤ 0 := ⟨fun h ↦ div_nonpos_of_nonpos_of_nonneg h hα.le, fun h ↦ by
    have := mul_nonpos_of_nonpos_of_nonneg h hα.le; rwa [div_mul_cancel₀ _ hα.ne'] at this⟩
  have hxw : α * w ≤ x ↔ w ≤ x / α := ⟨fun h ↦ (le_div_iff₀ hα).mpr (mul_comm α w ▸ h),
    fun h ↦ by have := (le_div_iff₀ hα).mp h; linarith⟩
  by_cases h1 : ζR = 0
  · simp [centeredWaveInitial, h1]
  · by_cases h2 : x ≤ 0
    · simp [centeredWaveInitial, h1, h2, hx0.mp h2]
    · by_cases h3 : α * w ≤ x
      · simp [centeredWaveInitial, h1, h2, hx0.not.mp h2, h3, hxw.mp h3]
      · simp only [centeredWaveInitial, h1, h2, hx0.not.mp h2, h3, hxw.not.mp h3, ↓reduceIte]
        congr 2
        rw [simpleWaveCenterPos_mul, simpleWaveCenterTime_mul]
        have hα_ne := hα.ne'
        rw [show α * simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w - x =
          α * (simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w - x / α) by field_simp,
          mul_div_mul_left _ _ hα_ne]

/-! ### Spacetime Centered Simple Waves and Collapse Continuation -/

/-- Spacetime centered simple $k$-wave $u(t, x)$ focused at $(x_c, t_c)$. -/
noncomputable def centeredSimpleWave (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if ζR = 0 then uL
  else
    let uR := W.simpleCurve k uL ζR
    let tc := simpleWaveCenterTime L k uL uR w
    let xc := simpleWaveCenterPos L k uL uR w
    if x ≤ L.eigenval k uL * t then uL
    else if w + L.eigenval k uR * t ≤ x then uR
    else W.simpleCurve k uL (eigenvalSimpleInv W k uL ((x - xc) / (t - tc)))

/-- Definitional formula for `centeredSimpleWave`. -/
theorem centeredSimpleWave_def (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w t x : ℝ) :
    centeredSimpleWave W k uL ζR w t x =
      if ζR = 0 then uL
      else
        let uR := W.simpleCurve k uL ζR
        let tc := simpleWaveCenterTime L k uL uR w
        let xc := simpleWaveCenterPos L k uL uR w
        if x ≤ L.eigenval k uL * t then uL
        else if w + L.eigenval k uR * t ≤ x then uR
        else W.simpleCurve k uL (eigenvalSimpleInv W k uL ((x - xc) / (t - tc))) := by
  rw [centeredSimpleWave]

/-- At $t = 0$, `centeredSimpleWave` coincides with `centeredWaveInitial`. -/
@[simp] theorem centeredSimpleWave_zero (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w x : ℝ) :
    centeredSimpleWave W k uL ζR w 0 x = centeredWaveInitial W k uL ζR w x := by
  dsimp only [centeredSimpleWave, centeredWaveInitial]
  simp only [mul_zero, add_zero, zero_sub, div_neg, ← neg_div, neg_sub]

/-- Inside the open fan $\lambda_k(u_-) t < x < w + \lambda_k(u_+) t$, `centeredSimpleWave`
satisfies $q(u)_t + f(u)_x = 0$ classically. -/
theorem centeredSimpleWave_conservation_eq_zero (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) (w : ℝ) {t x : ℝ}
    (hxL : L.eigenval k uL * t < x) (hxR : x < w + L.eigenval k (W.simpleCurve k uL ζR) * t) :
    ∃ q_t f_x : EuclideanSpace ℝ (Fin N),
      HasDerivAt (fun τ ↦ L.conserved (centeredSimpleWave W k uL ζR w τ x)) q_t t ∧
      HasDerivAt (fun ξ ↦ L.flux (centeredSimpleWave W k uL ζR w t ξ)) f_x x ∧
      q_t + f_x = 0 := by
  let uR := W.simpleCurve k uL ζR
  let tc := simpleWaveCenterTime L k uL uR w
  let xc := simpleWaveCenterPos L k uL uR w
  have hne : L.eigenval k uL ≠ L.eigenval k uR :=
    fun h ↦ hζ_ne ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr h.symm)
  have hxcR := simpleWaveCenterPos_eq_add_mul hne w
  have httc : t ≠ tc := fun h ↦ by
    subst h
    have hxcL : L.eigenval k uL * tc = simpleWaveCenterPos L k uL uR w := rfl
    linarith [hxL.trans hxR, hxcL, hxcR]
  have hsub_ne : t - tc ≠ 0 := sub_ne_zero.mpr httc
  have hsubD := (W.ordConnected_simpleDomain k uL huL).uIcc_subset
    (W.zero_mem_simpleDomain k uL huL) hζ
  have hslope : (x - xc) / (t - tc) ∈
      (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL := by
    refine image_mono hsubD ?_
    have hivt : uIcc (L.eigenval k uL) (L.eigenval k uR) ⊆
        (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' uIcc 0 ζR := by
      simpa [W.simpleCurve_zero k uL huL] using intermediate_value_uIcc fun s hs ↦
        (W.hasDerivAt_eigenval_simpleCurve k huL (hsubD hs)).continuousAt.continuousWithinAt
    apply hivt
    rcases lt_or_gt_of_ne httc with hlt | hgt
    · have h1 : L.eigenval k uR < (x - xc) / (t - tc) :=
        (lt_div_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith [hxcR])
      have h2 : (x - xc) / (t - tc) < L.eigenval k uL :=
        (div_lt_iff_of_neg (sub_neg.mpr hlt)).mpr (by dsimp [xc, simpleWaveCenterPos]; linarith)
      rw [uIcc_of_ge (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩
    · have h1 : L.eigenval k uL < (x - xc) / (t - tc) :=
        (lt_div_iff₀ (sub_pos.mpr hgt)).mpr (by dsimp [xc, simpleWaveCenterPos]; linarith)
      have h2 : (x - xc) / (t - tc) < L.eigenval k uR :=
        (div_lt_iff₀ (sub_pos.mpr hgt)).mpr (by linarith [hxcR])
      rw [uIcc_of_le (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩
  let ζMap : ℝ → ℝ → ℝ := fun τ ξ ↦ eigenvalSimpleInv W k uL ((ξ - xc) / (τ - tc))
  have hdΨ := hasDerivAt_eigenvalSimpleInv W hgnl huL hslope
  have hdt_inner : HasDerivAt (fun τ ↦ (x - xc) / (τ - tc)) (-(x - xc) / (t - tc) ^ 2) t := by
    convert (((hasDerivAt_id t).sub_const tc).inv hsub_ne).const_mul (x - xc) using 1
    · ext τ; exact div_eq_mul_inv _ _
    · dsimp only [id]; ring
  have hdx_inner : HasDerivAt (fun ξ ↦ (ξ - xc) / (t - tc)) (1 / (t - tc)) x := by
    convert ((hasDerivAt_id x).sub_const xc).mul_const (t - tc)⁻¹ using 1
    · ext ξ; exact div_eq_mul_inv _ _
    · ring
  have hζt : HasDerivAt (fun τ ↦ ζMap τ x) _ t := hdΨ.comp t hdt_inner
  have hζx : HasDerivAt (fun ξ ↦ ζMap t ξ) _ x := hdΨ.comp x hdx_inner
  obtain ⟨q_t, f_x, hct, hfx, hsum⟩ := W.simpleWave_conservation_eq_zero k huL (ζ := ζMap)
    (eigenvalSimpleInv_mem_simpleDomain W hgnl huL hslope) hζt hζx (by
      dsimp only [ζMap]
      rw [eigenval_simpleCurve_eigenvalSimpleInv W hgnl huL hslope]
      field_simp; ring)
  have hev_t : (fun τ ↦ L.conserved (W.simpleCurve k uL (ζMap τ x))) =ᶠ[𝓝 t]
      fun τ ↦ L.conserved (centeredSimpleWave W k uL ζR w τ x) := by
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hxL,
      (isOpen_lt continuous_const (continuous_const.add
        (continuous_const.mul continuous_id))).mem_nhds hxR] with τ h1 h2
    have h1' : L.eigenval k uL * τ < x := h1
    have h2' : x < w + L.eigenval k (W.simpleCurve k uL ζR) * τ := h2
    simp only [centeredSimpleWave, hζ_ne, not_le.mpr h1', not_le.mpr h2', ↓reduceIte]; rfl
  have hev_x : (fun ξ ↦ L.flux (W.simpleCurve k uL (ζMap t ξ))) =ᶠ[𝓝 x]
      fun ξ ↦ L.flux (centeredSimpleWave W k uL ζR w t ξ) := by
    filter_upwards [Ioo_mem_nhds hxL hxR] with ξ ⟨h1, h2⟩
    simp only [centeredSimpleWave, hζ_ne, not_le.mpr h1, not_le.mpr h2, ↓reduceIte]; rfl
  exact ⟨q_t, f_x, hct.congr_of_eventuallyEq hev_t.symm, hfx.congr_of_eventuallyEq hev_x.symm,
    hsum⟩

/-- Left-of-focus limit $u(t, x) \to u_-$ as $t \to t_c^-$ for $x < x_c$. -/
theorem tendsto_centeredSimpleWave_collapse_of_lt (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w : ℝ) {x : ℝ}
    (hx : x < simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w) :
    Tendsto (fun t ↦ centeredSimpleWave W k uL ζR w t x)
      (𝓝[<] (simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w)) (𝓝 uL) := by
  by_cases hζ0 : ζR = 0
  · subst hζ0; simp [centeredSimpleWave]
  · refine tendsto_const_nhds.congr' <| Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds <|
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx) fun t ht ↦ ?_
    have ht' : x < L.eigenval k uL * t := ht
    simp [centeredSimpleWave, hζ0, ht'.le]

/-- Right-of-focus limit $u(t, x) \to u_+$ as $t \to t_c^-$ for $x > x_c$. -/
theorem tendsto_centeredSimpleWave_collapse_of_gt (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) (w : ℝ) {x : ℝ}
    (hx : simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w < x) :
    Tendsto (fun t ↦ centeredSimpleWave W k uL ζR w t x)
      (𝓝[<] (simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w))
      (𝓝 (W.simpleCurve k uL ζR)) := by
  have hne : L.eigenval k uL ≠ L.eigenval k (W.simpleCurve k uL ζR) :=
    fun h ↦ hζ_ne ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr h.symm)
  have hxcR : w + L.eigenval k (W.simpleCurve k uL ζR) *
      simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w < x :=
    (simpleWaveCenterPos_eq_add_mul hne w) ▸ hx
  refine tendsto_const_nhds.congr' <| Filter.eventually_of_mem (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (continuous_const.add
      (continuous_const.mul continuous_id)) continuous_const).mem_nhds hxcR)
    (mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (continuous_const.mul continuous_id)
      continuous_const).mem_nhds hx)) fun t ⟨htR, htL⟩ ↦ ?_
  have htR' : w + L.eigenval k (W.simpleCurve k uL ζR) * t < x := htR
  have htL' : L.eigenval k uL * t < x := htL
  simp [centeredSimpleWave, hζ_ne, not_le.mpr htL', htR'.le]

/-- Global-in-time continuation of a centered compression by pasting a translated Riemann solution
for $t \ge t_c$. -/
noncomputable def centeredCompressionContinuation (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w : ℝ) (uRiem : ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  let uR := W.simpleCurve k uL ζR
  if t < simpleWaveCenterTime L k uL uR w then centeredSimpleWave W k uL ζR w t x
  else uRiem (t - simpleWaveCenterTime L k uL uR w) (x - simpleWaveCenterPos L k uL uR w)

/-- Definitional formula for `centeredCompressionContinuation`. -/
theorem centeredCompressionContinuation_def (W : WaveCurveFamily L) (k : Fin N)
    (uL : EuclideanSpace ℝ (Fin N)) (ζR w : ℝ) (uRiem : ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    (t x : ℝ) :
    centeredCompressionContinuation W k uL ζR w uRiem t x =
      let uR := W.simpleCurve k uL ζR
      if t < simpleWaveCenterTime L k uL uR w then centeredSimpleWave W k uL ζR w t x
      else uRiem (t - simpleWaveCenterTime L k uL uR w)
        (x - simpleWaveCenterPos L k uL uR w) := by
  rw [centeredCompressionContinuation]

/-- Continuity of `centeredCompressionContinuation` as $t \to t_c^-$ for all $x \ne x_c$. -/
theorem tendsto_centeredCompressionContinuation_collapse (W : WaveCurveFamily L) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) (hζ_ne : ζR ≠ 0) (w : ℝ)
    (uRiem : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (hRiemL : ∀ z < 0, uRiem 0 z = uL)
    (hRiemR : ∀ z > 0, uRiem 0 z = W.simpleCurve k uL ζR)
    {x : ℝ} (hx : x ≠ simpleWaveCenterPos L k uL (W.simpleCurve k uL ζR) w) :
    Tendsto (fun t ↦ centeredCompressionContinuation W k uL ζR w uRiem t x)
      (𝓝[<] (simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w))
      (𝓝 (centeredCompressionContinuation W k uL ζR w uRiem
        (simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w) x)) := by
  have heq : (fun t ↦ centeredCompressionContinuation W k uL ζR w uRiem t x) =ᶠ[
      𝓝[<] (simpleWaveCenterTime L k uL (W.simpleCurve k uL ζR) w)]
      fun t ↦ centeredSimpleWave W k uL ζR w t x :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp [centeredCompressionContinuation, ht.out]
  simp only [centeredCompressionContinuation, lt_irrefl, ↓reduceIte, sub_self]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [hRiemL _ (sub_neg.mpr hlt)]
    exact (tendsto_centeredSimpleWave_collapse_of_lt W k uL ζR w hlt).congr' heq.symm
  · rw [hRiemR _ (sub_pos.mpr hgt)]
    exact (tendsto_centeredSimpleWave_collapse_of_gt W hgnl huL hζ hζ_ne w hgt).congr' heq.symm

end CenteredSimpleWave

end Papers.arxiv_2411_09086
