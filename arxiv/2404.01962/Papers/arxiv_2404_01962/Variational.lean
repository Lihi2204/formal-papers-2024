module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.DualCurvature.Measure
public import Papers.arxiv_2404_01962.Basic

import PaperLib.Geometry.Convex.DualCurvature.Variational

/-!
# Variational Functionals and Lemma 2.1 (`lemVari`) for `arXiv:2404.01962`

This module defines the variational functionals `dualMixedFunJ` (`\eqref{J}`) and
`dualEntropyFunJ` (`\eqref{Jt}`), proves their zero-order homogeneity and Alexandrov reduction
(`J[h_{K_g}] ≤ J[g]`), and proves Lemma 2.1 (`lemVari`) of `arXiv:2404.01962`: *Existence of
solutions to the generalized dual Minkowski problem* by Mingyang Li, Yannan Liu, and Jian Lu.

## Main declarations

- `Papers.arxiv_2404_01962.dualMixedFunJ`
- `Papers.arxiv_2404_01962.dualMixedFunJ_smul`
- `Papers.arxiv_2404_01962.dualMixedFunJ_innerSupportFun_le`
- `Papers.arxiv_2404_01962.dualEntropyFunJ`
- `Papers.arxiv_2404_01962.dualEntropyFunJ_smul`
- `Papers.arxiv_2404_01962.dualEntropyFunJ_innerSupportFun_le`
- `Papers.arxiv_2404_01962.lemVari_dualMixedVolume`
- `Papers.arxiv_2404_01962.lemVari_dualMixedEntropy`
- `Papers.arxiv_2404_01962.hasDerivAt_dualMixedVolume_linearPerturb`
- `Papers.arxiv_2404_01962.hasDerivAt_dualMixedEntropy_linearPerturb`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section `\label{sec2}` Lemma
  `\label{lemVari}`, equations `\eqref{J}`, `\eqref{eq:4}`, `\eqref{Jt}`, and `\eqref{eq:107}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Variational functionals `J` and `J_tilde` -/

section Functionals

private lemma ne_zero_sph {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma measureReal_univ_pos_of_ne_zero {n : ℕ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) : 0 < μ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_lt_top μ univ).ne

/-- Variational functional for the `q`-th dual mixed volume:
`J[g] = (1 / |μ|) * ∫ log g dμ - (1 / q) * log Ṽ_q(K_g, Q)`. -/
noncomputable def dualMixedFunJ {n : ℕ} (q : ℝ)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ -
    q⁻¹ * Real.log (Convex.dualMixedVolume q (Convex.wulffShape g) Q)

/-- Definitional unfolding of `dualMixedFunJ`. -/
theorem dualMixedFunJ_def {n : ℕ} (q : ℝ)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    dualMixedFunJ q μ Q g = (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ -
      q⁻¹ * Real.log (Convex.dualMixedVolume q (Convex.wulffShape g) Q) := by rfl

/-- Zero-order homogeneity of `dualMixedFunJ`:
for `c > 0`, `q ≠ 0`, `μ ≠ 0`, `Q` a star body, and positive continuous `g`,
`J[c • g] = J[g]`. -/
theorem dualMixedFunJ_smul {n : ℕ} [NeZero n] {q : ℝ} (hq : q ≠ 0)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ u, 0 < g u) {c : ℝ} (hc : 0 < c) :
    dualMixedFunJ q μ Q (fun u ↦ c * g u) = dualMixedFunJ q μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hlog_int : Integrable (fun u ↦ Real.log (g u)) μ :=
    (hg_cont.log fun u ↦ (hg_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc_int : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log c) μ :=
    integrable_const _
  have hterm1 : (μ.real univ)⁻¹ * ∫ u, Real.log (c * g u) ∂μ =
      Real.log c + (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ := by
    have hfun : (fun u ↦ Real.log (c * g u)) = fun u ↦ Real.log c + Real.log (g u) :=
      funext fun u ↦ Real.log_mul hc.ne' (hg_pos u).ne'
    rw [hfun, integral_add hc_int hlog_int, integral_const, smul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (measureReal_univ_pos_of_ne_zero hμ).ne', one_mul]
  have hW_smul : Convex.wulffShape (fun u ↦ c * g u) = c • Convex.wulffShape g := by
    simpa [Pi.smul_def, smul_eq_mul] using Convex.wulffShape_smul (f := g) hc
  have hK : Convex.IsOriginConvexBody (Convex.wulffShape g) :=
    Convex.isOriginConvexBody_wulffShape hg_cont hg_pos
  have hV_pos : 0 < Convex.dualMixedVolume q (Convex.wulffShape g) Q :=
    Convex.dualMixedVolume_pos q hK.isStarBody hQ
  have hterm2 : q⁻¹ * Real.log (Convex.dualMixedVolume q (Convex.wulffShape (fun u ↦ c * g u)) Q) =
      Real.log c + q⁻¹ * Real.log (Convex.dualMixedVolume q (Convex.wulffShape g) Q) := by
    rw [hW_smul, Convex.dualMixedVolume_smul_left q _ Q hc,
      Real.log_mul (Real.rpow_pos_of_pos hc q).ne' hV_pos.ne', Real.log_rpow hc, mul_add]
    congr 1
    field_simp [hq]
  rw [dualMixedFunJ_def, dualMixedFunJ_def, hterm1, hterm2]
  ring

/-- Replacing `g` by the support function of `K_g` does not increase `dualMixedFunJ`:
`J[h_{K_g}] ≤ J[g]`. -/
theorem dualMixedFunJ_innerSupportFun_le {n : ℕ} {q : ℝ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)} (hg_pos : ∀ u, 0 < g u) :
    dualMixedFunJ q μ Q (fun u ↦ (Convex.wulffShapeBody g hg_pos).innerSupportFun u.1) ≤
      dualMixedFunJ q μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let K := Convex.wulffShapeBody g hg_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody g hg_pos
  have hK : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  have hW_eq : Convex.wulffShape (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) = Convex.wulffShape g := by
    rw [Convex.wulffShape_innerSupportFun_eq K, Convex.coe_wulffShapeBody]
  have hsup_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < K.innerSupportFun u.1 := by
    intro u
    simpa [Convex.supportFun_eq_innerSupportFun] using hK.supportFun_pos (ne_zero_sph u)
  have hsup_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun u.1 ≤ g u :=
    fun u ↦ Convex.innerSupportFun_wulffShapeBody_le g hg_pos u
  have hint1 : Integrable (fun u ↦ Real.log (K.innerSupportFun u.1)) μ :=
    ((Convex.continuous_innerSupportFun_sphere K).log
      fun u ↦ (hsup_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun u ↦ Real.log (g u)) μ :=
    (g.continuous.log fun u ↦ (hg_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_le : ∫ u, Real.log (K.innerSupportFun u.1) ∂μ ≤ ∫ u, Real.log (g u) ∂μ :=
    integral_mono hint1 hint2 fun u ↦ Real.log_le_log (hsup_pos u) (hsup_le u)
  rw [dualMixedFunJ_def, dualMixedFunJ_def, hW_eq]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr measureReal_nonneg)) _

/-- Variational functional for the dual mixed entropy (`q = 0`):
`J_tilde[g] = (1 / |μ|) * ∫ log g dμ - (1 / vol(Q)) * Ẽ(K_g, Q)`. -/
noncomputable def dualEntropyFunJ {n : ℕ}
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ -
    (volume.real Q)⁻¹ * Convex.dualMixedEntropy (Convex.wulffShape g) Q

/-- Definitional unfolding of `dualEntropyFunJ`. -/
theorem dualEntropyFunJ_def {n : ℕ}
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    dualEntropyFunJ μ Q g = (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ -
      (volume.real Q)⁻¹ * Convex.dualMixedEntropy (Convex.wulffShape g) Q := by rfl

/-- Zero-order homogeneity of `dualEntropyFunJ`:
for `c > 0`, `μ ≠ 0`, `Q` a star body, and positive continuous `g`, `J̃[c • g] = J̃[g]`. -/
theorem dualEntropyFunJ_smul {n : ℕ} [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ u, 0 < g u) {c : ℝ} (hc : 0 < c) :
    dualEntropyFunJ μ Q (fun u ↦ c * g u) = dualEntropyFunJ μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hlog_int : Integrable (fun u ↦ Real.log (g u)) μ :=
    (hg_cont.log fun u ↦ (hg_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc_int : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log c) μ :=
    integrable_const _
  have hterm1 : (μ.real univ)⁻¹ * ∫ u, Real.log (c * g u) ∂μ =
      Real.log c + (μ.real univ)⁻¹ * ∫ u, Real.log (g u) ∂μ := by
    have hfun : (fun u ↦ Real.log (c * g u)) = fun u ↦ Real.log c + Real.log (g u) :=
      funext fun u ↦ Real.log_mul hc.ne' (hg_pos u).ne'
    rw [hfun, integral_add hc_int hlog_int, integral_const, smul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (measureReal_univ_pos_of_ne_zero hμ).ne', one_mul]
  have hK : Convex.IsOriginConvexBody (Convex.wulffShape g) :=
    Convex.isOriginConvexBody_wulffShape hg_cont hg_pos
  have hQ_vol_pos : 0 < volume.real Q := by
    rw [← Convex.dualMixedVolume_zero_eq_volumeReal (Convex.wulffShape g) hQ]
    exact Convex.dualMixedVolume_pos 0 hK.isStarBody hQ
  have hW_smul : Convex.wulffShape (fun u ↦ c * g u) = c • Convex.wulffShape g := by
    simpa [Pi.smul_def, smul_eq_mul] using Convex.wulffShape_smul (f := g) hc
  have hterm2 : (volume.real Q)⁻¹ *
      Convex.dualMixedEntropy (Convex.wulffShape (fun u ↦ c * g u)) Q =
      Real.log c + (volume.real Q)⁻¹ * Convex.dualMixedEntropy (Convex.wulffShape g) Q := by
    rw [hW_smul, Convex.dualMixedEntropy_smul_left hK.isStarBody hQ hc, mul_add, add_comm]
    congr 1
    field_simp [hQ_vol_pos.ne']
  rw [dualEntropyFunJ_def, dualEntropyFunJ_def, hterm1, hterm2]
  ring

/-- Replacing `g` by the support function of `K_g` does not increase `dualEntropyFunJ`:
`J̃[h_{K_g}] ≤ J̃[g]`. -/
theorem dualEntropyFunJ_innerSupportFun_le {n : ℕ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)} (hg_pos : ∀ u, 0 < g u) :
    dualEntropyFunJ μ Q (fun u ↦ (Convex.wulffShapeBody g hg_pos).innerSupportFun u.1) ≤
      dualEntropyFunJ μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let K := Convex.wulffShapeBody g hg_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody g hg_pos
  have hK : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  have hW_eq : Convex.wulffShape (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) = Convex.wulffShape g := by
    rw [Convex.wulffShape_innerSupportFun_eq K, Convex.coe_wulffShapeBody]
  have hsup_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < K.innerSupportFun u.1 := by
    intro u
    simpa [Convex.supportFun_eq_innerSupportFun] using hK.supportFun_pos (ne_zero_sph u)
  have hsup_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun u.1 ≤ g u :=
    fun u ↦ Convex.innerSupportFun_wulffShapeBody_le g hg_pos u
  have hint1 : Integrable (fun u ↦ Real.log (K.innerSupportFun u.1)) μ :=
    ((Convex.continuous_innerSupportFun_sphere K).log
      fun u ↦ (hsup_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun u ↦ Real.log (g u)) μ :=
    (g.continuous.log fun u ↦ (hg_pos u).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_le : ∫ u, Real.log (K.innerSupportFun u.1) ∂μ ≤ ∫ u, Real.log (g u) ∂μ :=
    integral_mono hint1 hint2 fun u ↦ Real.log_le_log (hsup_pos u) (hsup_le u)
  rw [dualEntropyFunJ_def, dualEntropyFunJ_def, hW_eq]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr measureReal_nonneg)) _

end Functionals

/-! ### Section 2: General Wulff-shape variational lemma (`lemVari`) -/

section LemVari

private lemma exists_inner_radialBoundaryMap_wulffShape_eq_g {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ v, 0 < g v)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪Convex.radialBoundaryMap (Convex.wulffShape g) u, v.1⟫ = g v := by
  have hW : Convex.IsOriginConvexBody (Convex.wulffShape g) :=
    Convex.isOriginConvexBody_wulffShape hg_cont hg_pos
  let x := Convex.radialBoundaryMap (Convex.wulffShape g) u
  have hx_mem : x ∈ Convex.wulffShape g :=
    Convex.radialFun_smul_mem hW.isCompact hW.zero_mem (ne_zero_sph u)
  have hx_front : x ∈ frontier (Convex.wulffShape g) :=
    (Convex.range_radialBoundaryMap_of_isStarBody hW.isStarBody).symm ▸ mem_range_self u
  by_contra! hne
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn ⟨u, mem_univ u⟩
    (hg_cont.sub (continuous_const.inner continuous_subtype_val)).continuousOn
  have hε : 0 < g v₀ - ⟪x, v₀.1⟫ :=
    sub_pos.mpr (lt_of_le_of_ne (Iff.mp Convex.mem_wulffShape_iff hx_mem v₀) (hne v₀))
  refine hx_front.2 (mem_interior.mpr ⟨ball x (g v₀ - ⟪x, v₀.1⟫), fun y hy v ↦ ?_,
    isOpen_ball, mem_ball_self hε⟩)
  have hyx : ⟪y - x, v.1⟫ < g v₀ - ⟪x, v₀.1⟫ :=
    (real_inner_le_norm (y - x) v.1).trans_lt <| by
      simpa [norm_eq_of_mem_sphere v, dist_eq_norm] using mem_ball.mp hy
  have hmin : g v₀ - ⟪x, v₀.1⟫ ≤ g v - ⟪x, v.1⟫ := hv₀ (mem_univ v)
  rw [inner_sub_left] at hyx
  linarith

private lemma innerSupportFun_radialGaussMap_eq_of_wulffShape {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ v, 0 < g v) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      Convex.wulffShapeBody ⟨g, hg_cont⟩ hg_pos
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      g (Convex.radialGaussMap K u) =
        K.innerSupportFun (Convex.radialGaussMap K u).1 ∧
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u, v.1⟫ = g v →
          v = Convex.radialGaussMap K u := by
  intro K
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody ⟨g, hg_cont⟩ hg_pos
  filter_upwards [Convex.ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
  have hK_coe : (K : Set (EuclideanSpace ℝ (Fin n))) = Convex.wulffShape g := rfl
  have huniq : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u, w.1⟫ = g w →
        w = Convex.radialGaussMap K u := fun w hw ↦ by
    have hw_nor : K.IsOuterNormal
        (Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u) w.1 := by
      rw [ConvexBody.isOuterNormal_iff]
      refine ⟨Convex.range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u,
        norm_eq_of_mem_sphere w, fun y hy ↦ ?_⟩
      rw [real_inner_comm]
      nth_rw 2 [real_inner_comm]
      have hyw : ⟪y, w.1⟫ ≤ g w := (Convex.mem_wulffShapeBody_iff.mp hy) w
      linarith
    exact (Convex.radialGaussMap_eq_of_isOuterNormal K h0 hu hw_nor).symm
  obtain ⟨v, hv⟩ := exists_inner_radialBoundaryMap_wulffShape_eq_g hg_cont hg_pos u
  have hv_eq : v = Convex.radialGaussMap K u := huniq v (by simpa only [hK_coe] using hv)
  have hmem_bd : Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u ∈ K :=
    Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_sph u)
  have hsup_le : K.innerSupportFun (Convex.radialGaussMap K u).1 ≤
      g (Convex.radialGaussMap K u) :=
    Convex.innerSupportFun_wulffShapeBody_le ⟨g, hg_cont⟩ hg_pos (Convex.radialGaussMap K u)
  have hle_sup : g (Convex.radialGaussMap K u) ≤
      K.innerSupportFun (Convex.radialGaussMap K u).1 := by
    rw [← hv_eq, ← hv, ← hK_coe]
    exact K.inner_le_innerSupportFun v.1 hmem_bd
  exact ⟨le_antisymm hle_sup hsup_le, huniq⟩

private lemma tendsto_radialFun_wulffShape_general {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : ∀ t ∈ Ioo (-ε) ε, Continuous (g t))
    (hg_pos : ∀ t ∈ Ioo (-ε) ε, ∀ u, 0 < g t u)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ_cont : Continuous φ)
    (hunif : TendstoUniformly (fun t u ↦ (g t u - g 0 u) / t) φ (𝓝[≠] 0)) :
    ∃ r > 0, ∃ R ≥ r, ∃ δ > 0, δ ≤ ε ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ v, g t v ∈ Icc r R) ∧
      (∃ C > 0, ∀ t ∈ Ioo (-δ) δ, ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1| ≤ C * |t|) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hg0_cont := hg_cont 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩)
  have hg0_pos := hg_pos 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩)
  obtain ⟨vmin, _, hvmin⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩ hg0_cont.continuousOn
  obtain ⟨vmax, _, hvmax⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩ hg0_cont.continuousOn
  obtain ⟨vφmax, _, hvφmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩ hφ_cont.abs.continuousOn
  set r₀ := g 0 vmin
  set R₀ := g 0 vmax
  set M₀ := |φ vφmax| + 1
  have hr₀_pos : 0 < r₀ := hg0_pos vmin
  have hM₀_pos : 0 < M₀ := by positivity
  have hφ_le : ∀ v, |φ v| ≤ |φ vφmax| := fun v ↦ hvφmax (mem_univ v)
  obtain ⟨δ₁, hδ₁, hmem_unif⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one)
  set δ := min (min δ₁ ε) (r₀ / (2 * M₀))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hε) (div_pos hr₀_pos (mul_pos two_pos hM₀_pos))
  have hbound : ∀ t ∈ Ioo (-δ) δ, ∀ v, |(g t v - g 0 v)| ≤ M₀ * |t| := fun t ht v ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_ball : t ∈ Metric.ball 0 δ₁ ∩ ({0}ᶜ : Set ℝ) :=
        ⟨mem_ball_zero_iff.mpr ((abs_lt.mpr ht).trans_le (le_trans (min_le_left _ _)
          (min_le_left _ _))), ht0⟩
      have h1 := hmem_unif ht_ball v
      rw [Real.dist_eq, abs_sub_comm] at h1
      have hdiv : |(g t v - g 0 v) / t| ≤ M₀ := by
        have := abs_sub_abs_le_abs_sub ((g t v - g 0 v) / t) (φ v)
        linarith [hφ_le v]
      rw [abs_div] at hdiv
      rwa [div_le_iff₀ (abs_pos.mpr ht0)] at hdiv
  have hIcc : ∀ t ∈ Ioo (-δ) δ, ∀ v, g t v ∈ Icc (r₀ / 2) (R₀ + r₀ / 2) := fun t ht v ↦ by
    have hbt := hbound t ht v
    have ht_lt : |t| < r₀ / (2 * M₀) := (abs_lt.mpr ht).trans_le (min_le_right _ _)
    have hmul : M₀ * |t| < r₀ / 2 := by
      calc M₀ * |t| < M₀ * (r₀ / (2 * M₀)) := mul_lt_mul_of_pos_left ht_lt hM₀_pos
        _ = r₀ / 2 := by field_simp [hM₀_pos.ne']
    have hr0v : r₀ ≤ g 0 v := hvmin (mem_univ v)
    have hR0v : g 0 v ≤ R₀ := hvmax (mem_univ v)
    have hab := abs_lt.mp (lt_of_le_of_lt hbt hmul)
    exact ⟨by linarith, by linarith⟩
  refine ⟨r₀ / 2, half_pos hr₀_pos, R₀ + r₀ / 2, by
    have := hr₀_pos.trans_le (hvmin (mem_univ vmax))
    linarith, δ, hδ_pos, (min_le_left _ _).trans (min_le_right _ _), hIcc,
    (R₀ + r₀ / 2) / (r₀ / 2) * M₀, by
      have := hr₀_pos.trans_le (hvmin (mem_univ vmax))
      positivity, fun t ht u ↦ ?_⟩
  have ht_eps : t ∈ Ioo (-ε) ε :=
    ⟨lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) ht.1,
      lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hR_nn : 0 ≤ R₀ + r₀ / 2 := by
    have := hr₀_pos.trans_le (hvmin (mem_univ vmax))
    linarith
  exact (Convex.abs_radialFun_wulffShape_sub_le (hg_cont t ht_eps) hg0_cont
    (half_pos hr₀_pos) hR_nn (mul_nonneg hM₀_pos.le (abs_nonneg t))
    (fun v ↦ (hIcc t ht v).1) (fun v ↦ (hIcc t ht v).2)
    (fun v ↦ (hIcc 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩ v).1)
    (fun v ↦ (hIcc 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩ v).2)
    (hbound t ht) u).trans_eq (by ring)

private lemma radialFun_wulffShape_sub_le_of_touch {n : ℕ}
    {f₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hW₁ : Convex.IsOriginConvexBody (Convex.wulffShape f₁))
    {K₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {c : ℝ}
    (hc : 0 < c) (hinner : ⟪Convex.radialBoundaryMap K₂ u, v.1⟫ = c) :
    Convex.radialFun (Convex.wulffShape f₁) u.1 - Convex.radialFun K₂ u.1 ≤
      (Convex.radialFun K₂ u.1 / c) * (f₁ v - c) := by
  have hle₁ : Convex.radialFun (Convex.wulffShape f₁) u.1 * ⟪u.1, v.1⟫ ≤ f₁ v := by
    have hmem := Convex.radialFun_smul_mem hW₁.isCompact hW₁.zero_mem (ne_zero_sph u)
    simpa [Convex.radialBoundaryMap_def, real_inner_smul_left] using
      (Convex.mem_wulffShape_iff.mp hmem) v
  have heq₂ : Convex.radialFun K₂ u.1 * ⟪u.1, v.1⟫ = c := by
    simpa [Convex.radialBoundaryMap_def, real_inner_smul_left] using hinner
  have hmul : Convex.radialFun (Convex.wulffShape f₁) u.1 * c ≤
      Convex.radialFun K₂ u.1 * f₁ v := calc
    Convex.radialFun (Convex.wulffShape f₁) u.1 * c
        = Convex.radialFun K₂ u.1 *
            (Convex.radialFun (Convex.wulffShape f₁) u.1 * ⟪u.1, v.1⟫) := by
          rw [← heq₂]; ring
    _ ≤ Convex.radialFun K₂ u.1 * f₁ v :=
        mul_le_mul_of_nonneg_left hle₁ (Convex.radialFun_nonneg K₂ u.1)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

private lemma tendsto_radialFun_wulffShape_deriv_ae {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : ∀ t ∈ Ioo (-ε) ε, Continuous (g t))
    (hg_pos : ∀ t ∈ Ioo (-ε) ε, ∀ u, 0 < g t u)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ_cont : Continuous φ)
    (hunif : TendstoUniformly (fun t u ↦ (g t u - g 0 u) / t) φ (𝓝[≠] 0)) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      Convex.wulffShapeBody ⟨g 0, hg_cont 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩)⟩
        (hg_pos 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩))
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      HasDerivAt (fun t ↦ Convex.radialFun (Convex.wulffShape (g t)) u.1)
        (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 *
          (φ (Convex.radialGaussMap K u) /
            K.innerSupportFun (Convex.radialGaussMap K u).1)) 0 := by
  classical
  intro K
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩
  have hg0_cont := hg_cont 0 hε0
  have hg0_pos := hg_pos 0 hε0
  have hW0 : Convex.IsOriginConvexBody (Convex.wulffShape (g 0)) :=
    Convex.isOriginConvexBody_wulffShape hg0_cont hg0_pos
  obtain ⟨r, hr, R, hR_ge, δ, hδ, hδ_le, hIcc, C, hC, hlip⟩ :=
    tendsto_radialFun_wulffShape_general hε hg_cont hg_pos hφ_cont hunif
  filter_upwards [innerSupportFun_radialGaussMap_eq_of_wulffShape hg0_cont hg0_pos] with u hu
  rcases hu with ⟨hg_eq_h, huniq⟩
  let v₀ := Convex.radialGaussMap K u
  have hv₀_pos : 0 < g 0 v₀ := hg0_pos v₀
  have hK_coe : (K : Set (EuclideanSpace ℝ (Fin n))) = Convex.wulffShape (g 0) := rfl
  let D₀ : ℝ := Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 *
    (φ v₀ / K.innerSupportFun v₀.1)
  have hv₀_touch : ⟪Convex.radialBoundaryMap (Convex.wulffShape (g 0)) u, v₀.1⟫ = g 0 v₀ := by
    obtain ⟨v, hv⟩ := exists_inner_radialBoundaryMap_wulffShape_eq_g hg0_cont hg0_pos u
    have hveq : v = v₀ := huniq v hv
    rwa [← hveq]
  have hv₀_uniq_W0 : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪Convex.radialBoundaryMap (Convex.wulffShape (g 0)) u, w.1⟫ = g 0 w → w = v₀ := huniq
  have hg_K_eq : g 0 v₀ = K.innerSupportFun v₀.1 := hg_eq_h
  have hD₀_eq : D₀ = Convex.radialFun (Convex.wulffShape (g 0)) u.1 * (φ v₀ / g 0 v₀) := by
    simp only [D₀, hK_coe, hg_K_eq]
  let v : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦
    if ht : t ∈ Ioo (-δ) δ then
      (exists_inner_radialBoundaryMap_wulffShape_eq_g
        (hg_cont t ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1,
          lt_of_lt_of_le ht.2 hδ_le⟩)
        (hg_pos t ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1,
          lt_of_lt_of_le ht.2 hδ_le⟩) u).choose
    else v₀
  have hv_touch : ∀ t ∈ Ioo (-δ) δ,
      ⟪Convex.radialBoundaryMap (Convex.wulffShape (g t)) u, (v t).1⟫ = g t (v t) := fun t ht ↦ by
    simp only [v, ht, ↓reduceDIte]
    exact (exists_inner_radialBoundaryMap_wulffShape_eq_g
      (hg_cont t ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1, lt_of_lt_of_le ht.2 hδ_le⟩)
      (hg_pos t ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1, lt_of_lt_of_le ht.2 hδ_le⟩) u).choose_spec
  have hIoo : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hρ_tend : Tendsto (fun t ↦ Convex.radialFun (Convex.wulffShape (g t)) u.1)
      (𝓝 0) (𝓝 (Convex.radialFun (Convex.wulffShape (g 0)) u.1)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (by simpa using (continuous_id.abs.tendsto (0 : ℝ)).const_mul C)
    filter_upwards [hIoo] with t ht
    simpa [Real.norm_eq_abs] using hlip t ht u
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨vφmax, _, hvφmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩ hφ_cont.abs.continuousOn
  set M₀ := |φ vφmax| + 1
  obtain ⟨δ₁, hδ₁, hmem_unif⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one)
  have hg_tend_unif : TendstoUniformly g (g 0) (𝓝 (0 : ℝ)) := by
    refine Metric.tendstoUniformly_iff.mpr fun η hη ↦ ?_
    have hM₀_pos : 0 < M₀ := by positivity
    have hsub_ball : ∀ t ∈ Ioo (-(min δ (min δ₁ (η / (2 * M₀)))))
        (min δ (min δ₁ (η / (2 * M₀)))), ∀ w, |g 0 w - g t w| < η := fun t ht w ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [abs_zero] using hη
      · have ht_ball : t ∈ Metric.ball 0 δ₁ ∩ ({0}ᶜ : Set ℝ) :=
          ⟨mem_ball_zero_iff.mpr ((abs_lt.mpr ht).trans_le
            ((min_le_right _ _).trans (min_le_left _ _))), ht0⟩
        have h1 := hmem_unif ht_ball w
        rw [Real.dist_eq, abs_sub_comm] at h1
        have hdiv : |(g t w - g 0 w) / t| ≤ M₀ := by
          have := abs_sub_abs_le_abs_sub ((g t w - g 0 w) / t) (φ w)
          have hφw : |φ w| ≤ |φ vφmax| := hvφmax (mem_univ w)
          linarith
        rw [abs_div, div_le_iff₀ (abs_pos.mpr ht0)] at hdiv
        have ht_lt : |t| < η / (2 * M₀) :=
          (abs_lt.mpr ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hmul : M₀ * |t| < η / 2 := by
          calc M₀ * |t| < M₀ * (η / (2 * M₀)) := mul_lt_mul_of_pos_left ht_lt hM₀_pos
            _ = η / 2 := by field_simp [hM₀_pos.ne']
        rw [abs_sub_comm]
        linarith
    have hδ'_pos : 0 < min δ (min δ₁ (η / (2 * M₀))) :=
      lt_min hδ (lt_min hδ₁ (div_pos hη (mul_pos two_pos hM₀_pos)))
    exact Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ'_pos) hδ'_pos)
      fun t ht w ↦ hsub_ball t ht w
  have hv_tend : Tendsto v (𝓝 (0 : ℝ)) (𝓝 v₀) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let Φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun w ↦
      g 0 w - ⟪Convex.radialBoundaryMap (Convex.wulffShape (g 0)) u, w.1⟫
    have hΦ_cont : Continuous Φ := hg0_cont.sub (continuous_const.inner continuous_subtype_val)
    have hW0_mem_bd : Convex.radialBoundaryMap (Convex.wulffShape (g 0)) u ∈
        Convex.wulffShape (g 0) :=
      Convex.radialFun_smul_mem hW0.isCompact hW0.zero_mem (ne_zero_sph u)
    have hΦ_pos : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w ≠ v₀ → 0 < Φ w := fun w hw ↦
      sub_pos.mpr (lt_of_le_of_ne (Convex.mem_wulffShape_iff.mp hW0_mem_bd w)
        fun heq ↦ hw (hv₀_uniq_W0 w heq))
    rcases ({w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | η ≤ dist w v₀}).eq_empty_or_nonempty
        with hemp | hne
    · exact Eventually.of_forall fun t ↦ lt_of_not_ge fun hge ↦
        by have hm : v t ∈ {w | η ≤ dist w v₀} := hge; rw [hemp] at hm; exact notMem_empty _ hm
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        (isClosed_le continuous_const
          (continuous_id.dist continuous_const)).isCompact.exists_isMinOn hne hΦ_cont.continuousOn
      have hw₀_ne : w₀ ≠ v₀ := fun h ↦ by subst h; exact not_lt_of_ge hw₀_mem (by simpa using hη)
      have hΦ_tend : Tendsto (fun t ↦ Φ (v t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ <| by
          simpa using (tendsto_sub_nhds_zero_iff.mpr hρ_tend).abs.add
            ((continuous_id.abs.tendsto (0 : ℝ)).mul_const M₀)
        have hδ_min : 0 < min δ δ₁ := lt_min hδ hδ₁
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_min) hδ_min] with t ht
        have htd : t ∈ Ioo (-δ) δ :=
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
        have hvt := hv_touch t htd
        simp only [Convex.radialBoundaryMap_def, real_inner_smul_left] at hvt
        have hinner_le : |⟪u.1, (v t).1⟫| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (v t)] using
            abs_real_inner_le_norm u.1 (v t).1
        have hgt_bound : |g t (v t) - g 0 (v t)| ≤ M₀ * |t| := by
          rcases eq_or_ne t 0 with rfl | ht0
          · simp
          · have ht_ball : t ∈ Metric.ball 0 δ₁ ∩ ({0}ᶜ : Set ℝ) :=
              ⟨mem_ball_zero_iff.mpr ((abs_lt.mpr ht).trans_le (min_le_right _ _)), ht0⟩
            have h1 := hmem_unif ht_ball (v t)
            rw [Real.dist_eq, abs_sub_comm] at h1
            have hdiv : |(g t (v t) - g 0 (v t)) / t| ≤ M₀ := by
              have := abs_sub_abs_le_abs_sub ((g t (v t) - g 0 (v t)) / t) (φ (v t))
              have hφv : |φ (v t)| ≤ |φ vφmax| := hvφmax (mem_univ (v t))
              linarith
            rw [abs_div] at hdiv
            rwa [div_le_iff₀ (abs_pos.mpr ht0)] at hdiv
        have hΦ_eq : Φ (v t) =
            (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
              Convex.radialFun (Convex.wulffShape (g 0)) u.1) * ⟪u.1, (v t).1⟫ -
              (g t (v t) - g 0 (v t)) := by
          dsimp [Φ]
          simp only [Convex.radialBoundaryMap_def, real_inner_smul_left]
          linarith
        rw [Real.norm_eq_abs, hΦ_eq]
        have h1 := mul_le_mul_of_nonneg_left hinner_le
          (abs_nonneg (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
            Convex.radialFun (Convex.wulffShape (g 0)) u.1))
        exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)
      exact (hΦ_tend.eventually (gt_mem_nhds (hΦ_pos w₀ hw₀_ne))).mono fun t ht ↦
        lt_of_not_ge fun hge ↦ not_lt_of_ge (hw₀_min hge) ht
  have hQ_tend : Tendsto (fun t ↦ (g t (v t) - g 0 (v t)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (φ v₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 := (Metric.tendstoUniformly_iff.mp hunif) (η / 2) (half_pos hη)
    have h2 := Metric.tendsto_nhds.mp (hv_tend.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
    obtain ⟨ρ_cont, hρ_cont_pos, hφ_cont_v₀⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (η / 2) (half_pos hη)
    have h2_ev := h2 ρ_cont hρ_cont_pos
    filter_upwards [h1, h2_ev] with t ht1 ht2
    have h_unif := ht1 (v t)
    have h_cont := hφ_cont_v₀ ht2
    rw [Real.dist_eq, abs_sub_comm] at h_unif h_cont
    rw [Real.dist_eq]
    rw [abs_sub_comm] at h_cont
    calc |(g t (v t) - g 0 (v t)) / t - φ v₀|
        ≤ |(g t (v t) - g 0 (v t)) / t - φ (v t)| + |φ (v t) - φ v₀| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add h_unif h_cont
      _ = η := add_halves η
  have hQ0_tend : Tendsto (fun t ↦ (g t v₀ - g 0 v₀) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (φ v₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    exact ((Metric.tendstoUniformly_iff.mp hunif) η hη).mono fun t ht ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using ht v₀
  let L₁ : ℝ → ℝ := fun t ↦
    (Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀) * ((g t v₀ - g 0 v₀) / t)
  let L₂ : ℝ → ℝ := fun t ↦
    (Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t)) * ((g t (v t) - g 0 (v t)) / t)
  have hL₁_tend : Tendsto L₁ (𝓝[≠] (0 : ℝ)) (𝓝 D₀) := by
    rw [hD₀_eq]
    have hlim : Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀ * φ v₀ =
        Convex.radialFun (Convex.wulffShape (g 0)) u.1 * (φ v₀ / g 0 v₀) := by ring
    rw [← hlim]
    exact (tendsto_const_nhds (x :=
      Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀)).mul hQ0_tend
  have hgt_v_tend : Tendsto (fun t ↦ g t (v t)) (𝓝 (0 : ℝ)) (𝓝 (g 0 v₀)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 := (Metric.tendstoUniformly_iff.mp hg_tend_unif) (η / 2) (half_pos hη)
    obtain ⟨ρ_c, hρ_c, h0_c⟩ :=
      Metric.continuousAt_iff.mp hg0_cont.continuousAt (η / 2) (half_pos hη)
    have h2 := (Metric.tendsto_nhds.mp hv_tend) ρ_c hρ_c
    filter_upwards [h1, h2] with t ht1 ht2
    have ha := ht1 (v t)
    have hb := h0_c ht2
    rw [Real.dist_eq, abs_sub_comm] at ha hb
    rw [Real.dist_eq]
    calc |g t (v t) - g 0 v₀|
        ≤ |g t (v t) - g 0 (v t)| + |g 0 (v t) - g 0 v₀| := abs_sub_le _ _ _
      _ = |g t (v t) - g 0 (v t)| + |g 0 v₀ - g 0 (v t)| := by
          rw [abs_sub_comm (g 0 (v t)) (g 0 v₀)]
      _ < η / 2 + η / 2 := add_lt_add ha hb
      _ = η := add_halves η
  have hL₂_tend : Tendsto L₂ (𝓝[≠] (0 : ℝ)) (𝓝 D₀) := by
    rw [hD₀_eq]
    have hratio : Tendsto (fun t ↦ Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀)) :=
      (hρ_tend.mono_left nhdsWithin_le_nhds).div
        (hgt_v_tend.mono_left nhdsWithin_le_nhds) hv₀_pos.ne'
    have hlim : Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀ * φ v₀ =
        Convex.radialFun (Convex.wulffShape (g 0)) u.1 * (φ v₀ / g 0 v₀) := by ring
    rw [← hlim]
    exact hratio.mul hQ_tend
  have hIoo_within : Ioo (-δ) δ ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds hIoo
  have hupper_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
        Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t ≤ max (L₁ t) (L₂ t) := by
    filter_upwards [hIoo_within, self_mem_nhdsWithin] with t ht ht0
    have ht_eps : t ∈ Ioo (-ε) ε :=
      ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1, lt_of_lt_of_le ht.2 hδ_le⟩
    have hWt := Convex.isOriginConvexBody_wulffShape (hg_cont t ht_eps) (hg_pos t ht_eps)
    have h1 := radialFun_wulffShape_sub_le_of_touch hWt hv₀_pos hv₀_touch
    have h2 := radialFun_wulffShape_sub_le_of_touch hW0 (hg_pos t ht_eps (v t)) (hv_touch t ht)
    have ht_ne : t ≠ 0 := ht0
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hdiv2 : (Convex.radialFun (Convex.wulffShape (g 0)) u.1 -
          Convex.radialFun (Convex.wulffShape (g t)) u.1) / (-t) ≤ L₂ t := by
        have hden : g t (v t) ≠ 0 := (hg_pos t ht_eps (v t)).ne'
        have hnt : (-t) ≠ 0 := neg_ne_zero.mpr ht_ne
        have hL2_eq : L₂ t = (Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t)) *
            ((g 0 (v t) - g t (v t)) / (-t)) := by
          dsimp [L₂]; field_simp [ht_ne, hnt, hden]; ring
        rw [hL2_eq, div_le_iff₀ (neg_pos.mpr ht_neg)]
        have heq : (Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t)) *
            ((g 0 (v t) - g t (v t)) / (-t)) * (-t) =
            Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t) *
              (g 0 (v t) - g t (v t)) := by
          field_simp [hnt, hden]
        linarith
      have heqL : (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t =
          (Convex.radialFun (Convex.wulffShape (g 0)) u.1 -
            Convex.radialFun (Convex.wulffShape (g t)) u.1) / (-t) := by
        field_simp [ht_ne]; ring
      rw [heqL]
      exact hdiv2.trans (le_max_right _ _)
    · have hdiv1 : (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t ≤ L₁ t := by
        dsimp [L₁]
        rw [div_le_iff₀ ht_pos]
        have heq : (Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀) *
            ((g t v₀ - g 0 v₀) / t) * t =
            Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀ * (g t v₀ - g 0 v₀) := by
          field_simp [ht_ne]
        linarith
      exact hdiv1.trans (le_max_left _ _)
  have hlower_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      min (L₁ t) (L₂ t) ≤
        (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t := by
    filter_upwards [hIoo_within, self_mem_nhdsWithin] with t ht ht0
    have ht_eps : t ∈ Ioo (-ε) ε :=
      ⟨lt_of_le_of_lt (neg_le_neg hδ_le) ht.1, lt_of_lt_of_le ht.2 hδ_le⟩
    have hWt := Convex.isOriginConvexBody_wulffShape (hg_cont t ht_eps) (hg_pos t ht_eps)
    have h1 := radialFun_wulffShape_sub_le_of_touch hWt hv₀_pos hv₀_touch
    have h2 := radialFun_wulffShape_sub_le_of_touch hW0 (hg_pos t ht_eps (v t)) (hv_touch t ht)
    have ht_ne : t ≠ 0 := ht0
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hdiv1 : L₁ t ≤ (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t := by
        rw [le_div_iff_of_neg ht_neg]
        dsimp [L₁]
        have heq : (Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀) *
            ((g t v₀ - g 0 v₀) / t) * t =
            Convex.radialFun (Convex.wulffShape (g 0)) u.1 / g 0 v₀ * (g t v₀ - g 0 v₀) := by
          field_simp [ht_ne]
        linarith
      exact (min_le_left _ _).trans hdiv1
    · have hdiv2 : L₂ t ≤ (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
          Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t := by
        dsimp [L₂]
        have heq_neg : Convex.radialFun (Convex.wulffShape (g t)) u.1 -
            Convex.radialFun (Convex.wulffShape (g 0)) u.1 ≥
            (Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t)) *
              (g t (v t) - g 0 (v t)) := by
          have := h2
          linarith
        rw [le_div_iff₀ ht_pos]
        have heq : (Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t)) *
            ((g t (v t) - g 0 (v t)) / t) * t =
            Convex.radialFun (Convex.wulffShape (g t)) u.1 / g t (v t) *
              (g t (v t) - g 0 (v t)) := by
          field_simp [ht_ne]
        linarith
      exact (min_le_right _ _).trans hdiv2
  have htend_q : Tendsto (fun t ↦ (Convex.radialFun (Convex.wulffShape (g t)) u.1 -
      Convex.radialFun (Convex.wulffShape (g 0)) u.1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 D₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlower_ev hupper_ev
    · simpa [min_self] using hL₁_tend.min hL₂_tend
    · simpa [max_self] using hL₁_tend.max hL₂_tend
  rw [hasDerivAt_iff_tendsto_slope]
  have htend_slope : Tendsto (slope (fun t ↦ Convex.radialFun (Convex.wulffShape (g t)) u.1) 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 D₀) := by
    refine htend_q.congr fun t ↦ ?_
    rw [slope_def_field, sub_zero]
  simpa only [D₀] using htend_slope

private lemma abs_rpow_sub_rpow_le_Icc {r R : ℝ} (hr : 0 < r) (q : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |y₁ ^ q - y₂ ^ q| ≤ (|q| * max (r ^ (q - 1)) (R ^ (q - 1))) * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hr hx.1).ne')).hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hr hx.1) (q - 1))]
      rcases le_or_gt 0 (q - 1) with hq1 | hq1
      · exact mul_le_mul_of_nonneg_left
          ((rpow_le_rpow (hr.le.trans hx.1) hx.2 hq1).trans (le_max_right _ _)) (abs_nonneg q)
      · exact mul_le_mul_of_nonneg_left
          ((rpow_le_rpow_of_nonpos hr hx.1 hq1.le).trans (le_max_left _ _)) (abs_nonneg q))
    hy₂ hy₁

private lemma abs_log_sub_log_le_Icc {r R : ℝ} (hr : 0 < r)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |Real.log y₁ - Real.log y₂| ≤ r⁻¹ * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (Real.hasDerivAt_log (lt_of_lt_of_le hr hx.1).ne').hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hx.1))]
      exact (inv_le_inv₀ (lt_of_lt_of_le hr hx.1) hr).mpr hx.1) hy₂ hy₁

/-- Shared dominated-convergence slope argument for `lemVari`. -/
private lemma hasDerivAt_integral_of_bound_and_ae_tendsto {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (B : ℝ) (hB : 0 ≤ B)
    (F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (I : ℝ → ℝ)
    (hI_eq : ∀ t, I t = ∫ u, F t u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hF_int : ∀ τ ∈ Ioo (-δ) δ,
      Integrable (F τ) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hF_bound : ∀ τ ∈ Ioo (-δ) δ, τ ≠ 0 →
      ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
        |F τ u - F 0 u| ≤ B * |τ|)
    (hF_deriv : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      HasDerivAt (fun τ ↦ F τ u) (F' u) 0) :
    HasDerivAt I (∫ u, F' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) 0 := by
  classical
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  by_contra! hfail
  have hseq_exists : ∀ k : ℕ, ∃ t : ℝ, t ≠ 0 ∧ |t| < min δ (1 / ((k : ℝ) + 1)) ∧
      η ≤ |slope I 0 t -
        ∫ u, F' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere| := by
    intro k
    have hk : (0 : ℝ) < min δ (1 / ((k : ℝ) + 1)) := lt_min hδ (by positivity)
    have hnhds : Metric.ball (0 : ℝ) (min δ (1 / ((k : ℝ) + 1))) ∩ ({0}ᶜ : Set ℝ) ∈
        𝓝[≠] (0 : ℝ) := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin ({0}ᶜ : Set ℝ) (Metric.ball_mem_nhds 0 hk)
    have hnot : ¬ ∀ t ∈ Metric.ball (0 : ℝ) (min δ (1 / ((k : ℝ) + 1))) ∩ ({0}ᶜ : Set ℝ),
        dist (slope I 0 t)
          (∫ u, F' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) < η :=
      fun hall ↦ hfail (Filter.mem_of_superset hnhds fun x hx ↦ not_le_of_gt (hall x hx))
    push Not at hnot
    obtain ⟨t, ⟨ht_ball, ht0⟩, ht_ge⟩ := hnot
    rw [Real.dist_eq] at ht_ge
    exact ⟨t, ht0, by simpa [Real.dist_eq] using ht_ball, ht_ge⟩
  choose t ht0 ht_lt ht_ge using hseq_exists
  have ht_Ioo : ∀ k, t k ∈ Ioo (-δ) δ := fun k ↦
    abs_lt.mp ((ht_lt k).trans_le (min_le_left _ _))
  have ht_tend : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall ht0)
    refine squeeze_zero_norm' (Eventually.of_forall fun k ↦
      (ht_lt k).le.trans (min_le_right _ _)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hF0_int : Integrable (F 0) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    hF_int 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hslope_eq : ∀ k, slope I 0 (t k) =
      ∫ u, slope (fun τ ↦ F τ u) 0 (t k)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun k ↦ by
    rw [slope_def_field, hI_eq (t k), hI_eq 0, sub_zero, div_eq_inv_mul,
      ← integral_sub (hF_int (t k) (ht_Ioo k)) hF0_int, ← smul_eq_mul, ← integral_smul]
    simp_rw [slope_def_field, sub_zero, div_eq_inv_mul, smul_eq_mul]
  have hQ_meas : ∀ k, AEStronglyMeasurable (fun u ↦ slope (fun τ ↦ F τ u) 0 (t k))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun k ↦ by
    have hdiff_int := (hF_int (t k) (ht_Ioo k)).sub hF0_int
    have : (fun u ↦ slope (fun τ ↦ F τ u) 0 (t k)) =
        fun u ↦ (t k)⁻¹ • (F (t k) u - F 0 u) := by
      ext u; simp [slope_def_field, div_eq_inv_mul]
    rw [this]
    exact (hdiff_int.smul (t k)⁻¹).aestronglyMeasurable
  have hQ_bound : ∀ k, ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      ‖slope (fun τ ↦ F τ u) 0 (t k)‖ ≤ B := fun k ↦ by
    filter_upwards [hF_bound (t k) (ht_Ioo k) (ht0 k)] with u hu
    rw [Real.norm_eq_abs, slope_def_field, sub_zero, abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) hB hu
  have hQ_tend : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      Tendsto (fun k ↦ slope (fun τ ↦ F τ u) 0 (t k)) atTop (𝓝 (F' u)) := by
    filter_upwards [hF_deriv] with u hu
    rw [hasDerivAt_iff_tendsto_slope] at hu
    exact hu.comp ht_tend
  have htend_int : Tendsto (fun k ↦ ∫ u, slope (fun τ ↦ F τ u) 0 (t k)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) atTop
      (𝓝 (∫ u, F' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hQ_meas (integrable_const B)
      hQ_bound hQ_tend
  have htend_slope : Tendsto (fun k ↦ slope I 0 (t k)) atTop
      (𝓝 (∫ u, F' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
    simpa only [hslope_eq] using htend_int
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp htend_slope) η hη).exists
  rw [Real.dist_eq] at hk
  exact (ht_ge k).not_gt hk

/-- First variation of the `q`-th dual mixed volume along a Wulff-shape perturbation (valid for
every `q : ℝ`): if `{g_t}_{t ∈ (-ε, ε)}` is a family of positive continuous functions on `S^{n-1}`
such that `(g_t - g_0)/t → φ` uniformly on `S^{n-1}` as `t → 0`, then for any star body `Q`,
`HasDerivAt (fun t ↦ Convex.dualMixedVolume q (Convex.wulffShape (g t)) Q)
(q * ∫ φ h_{K_{g_0}}^{-1} dC̃_q(K_{g_0}, Q)) 0`. -/
theorem lemVari_dualMixedVolume {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : ∀ t ∈ Ioo (-ε) ε, Continuous (g t))
    (hg_pos : ∀ t ∈ Ioo (-ε) ε, ∀ u, 0 < g t u)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ_cont : Continuous φ)
    (hunif : TendstoUniformly (fun t u ↦ (g t u - g 0 u) / t) φ (𝓝[≠] 0))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) (q : ℝ) :
    let K₀ : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      Convex.wulffShapeBody ⟨g 0, hg_cont 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩)⟩
        (hg_pos 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩))
    HasDerivAt (fun t ↦ Convex.dualMixedVolume q (Convex.wulffShape (g t)) Q)
      (q * ∫ v, φ v / K₀.innerSupportFun v.1 ∂(Convex.dualCurvatureMeasure q K₀ Q)) 0 := by
  intro K₀
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody ⟨g 0, hg_cont 0 hε0⟩ (hg_pos 0 hε0)
  have hK₀ : Convex.IsOriginConvexBody (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K₀).mpr h0
  obtain ⟨r, hr, R, _, δ, hδ, hδ_le, hIcc, C, hC, hlip⟩ :=
    tendsto_radialFun_wulffShape_general hε hg_cont hg_pos hφ_cont hunif
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨uQ, _, huQ⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    (Convex.continuous_radialFun_rpow hQ ((n : ℝ) - q)).continuousOn
  set MQ : ℝ := Convex.radialFun Q uQ.1 ^ ((n : ℝ) - q)
  have hMQ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ≤ MQ := fun u ↦ huQ (mem_univ u)
  have hMQ_nn : 0 ≤ MQ := rpow_nonneg (Convex.radialFun_nonneg Q uQ.1) _
  set Lq : ℝ := |q| * max (r ^ (q - 1)) (R ^ (q - 1))
  set B : ℝ := (n : ℝ)⁻¹ * (Lq * C * MQ)
  let Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u ↦
    (n : ℝ)⁻¹ * (Convex.radialFun (Convex.wulffShape (g t)) u.1 ^ q *
      Convex.radialFun Q u.1 ^ ((n : ℝ) - q))
  let Φ' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
    (n : ℝ)⁻¹ * (q * Convex.radialFun (K₀ : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
      (φ (Convex.radialGaussMap K₀ u) / K₀.innerSupportFun (Convex.radialGaussMap K₀ u).1) *
      Convex.radialFun Q u.1 ^ ((n : ℝ) - q))
  have hΦ_eq : ∀ t : ℝ, Convex.dualMixedVolume q (Convex.wulffShape (g t)) Q =
      ∫ u, Φ t u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun t ↦ by
    rw [Convex.dualMixedVolume_def, ← integral_const_mul]
    simp only [Φ, finrank_euclideanSpace_fin]
  have hsupp_pos : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < K₀.innerSupportFun v.1 := by
    intro v
    simpa [Convex.supportFun_eq_innerSupportFun] using hK₀.supportFun_pos (ne_zero_sph v)
  have hdiv_cont : Continuous (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ v / K₀.innerSupportFun v.1) :=
    hφ_cont.div (Convex.continuous_innerSupportFun_sphere K₀) fun v ↦ (hsupp_pos v).ne'
  have hderiv_target : q * ∫ v, φ v / K₀.innerSupportFun v.1
      ∂(Convex.dualCurvatureMeasure q K₀ Q) =
      ∫ u, Φ' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [Convex.integral_dualCurvatureMeasure q K₀ h0 hQ hdiv_cont.aestronglyMeasurable,
      ← mul_assoc, mul_comm q, mul_assoc, ← integral_const_mul q, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Φ', finrank_euclideanSpace_fin]
    ring
  rw [hderiv_target]
  refine hasDerivAt_integral_of_bound_and_ae_tendsto hδ B (by positivity) Φ Φ' _ hΦ_eq
    (fun τ hτ ↦ by
      have hτ_eps : τ ∈ Ioo (-ε) ε :=
        ⟨lt_of_le_of_lt (neg_le_neg hδ_le) hτ.1, lt_of_lt_of_le hτ.2 hδ_le⟩
      have hWτ := Convex.isOriginConvexBody_wulffShape (hg_cont τ hτ_eps) (hg_pos τ hτ_eps)
      exact (continuous_const.mul ((Convex.continuous_radialFun_rpow hWτ.isStarBody q).mul
        (Convex.continuous_radialFun_rpow hQ _))).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    (fun τ hτ _ ↦ ae_of_all _ fun u ↦ by
      have hrad_mem : ∀ s ∈ Ioo (-δ) δ,
          Convex.radialFun (Convex.wulffShape (g s)) u.1 ∈ Icc r R := fun s hs ↦ by
        have hs_eps : s ∈ Ioo (-ε) ε :=
          ⟨lt_of_le_of_lt (neg_le_neg hδ_le) hs.1, lt_of_lt_of_le hs.2 hδ_le⟩
        have hWs := Convex.isOriginConvexBody_wulffShape (hg_cont s hs_eps) (hg_pos s hs_eps)
        refine ⟨?_, ?_⟩
        · refine le_csSup (Convex.bddAbove_radialSet hWs.isCompact (ne_zero_sph u)) ⟨hr.le, ?_⟩
          intro v
          calc ⟪r • u.1, v.1⟫ = r * ⟪u.1, v.1⟫ := real_inner_smul_left _ _ _
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left
                ((real_inner_le_norm u.1 v.1).trans_eq (by
                  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, one_mul])) hr.le
            _ ≤ g s v := by rw [mul_one]; exact (hIcc s hs v).1
        · have hmem := Convex.radialFun_smul_mem hWs.isCompact hWs.zero_mem (ne_zero_sph u)
          have hdot := (Convex.mem_wulffShape_iff.mp hmem) u
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
            one_pow, mul_one] at hdot
          exact hdot.trans (hIcc s hs u).2
      have hQ_nn : 0 ≤ Convex.radialFun Q u.1 ^ ((n : ℝ) - q) :=
        rpow_nonneg (Convex.radialFun_nonneg Q u.1) _
      have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      calc |Φ τ u - Φ 0 u|
          = (n : ℝ)⁻¹ * (|Convex.radialFun (Convex.wulffShape (g τ)) u.1 ^ q -
              Convex.radialFun (Convex.wulffShape (g 0)) u.1 ^ q| *
              Convex.radialFun Q u.1 ^ ((n : ℝ) - q)) := by
            dsimp [Φ]
            rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hn_nn, abs_of_nonneg hQ_nn]
        _ ≤ (n : ℝ)⁻¹ * ((Lq * |Convex.radialFun (Convex.wulffShape (g τ)) u.1 -
              Convex.radialFun (Convex.wulffShape (g 0)) u.1|) * MQ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (abs_rpow_sub_rpow_le_Icc hr q (hrad_mem τ hτ)
                (hrad_mem 0 ⟨neg_lt_zero.mpr hδ, hδ⟩))
              (hMQ u) hQ_nn (by positivity)) hn_nn
        _ ≤ (n : ℝ)⁻¹ * ((Lq * (C * |τ|)) * MQ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlip τ hτ u) (by positivity)) hMQ_nn) hn_nn
        _ = B * |τ| := by dsimp [B]; ring)
    (by
      filter_upwards [tendsto_radialFun_wulffShape_deriv_ae hε hg_cont hg_pos hφ_cont hunif]
        with u hu
      have hK_coe : (K₀ : Set (EuclideanSpace ℝ (Fin n))) = Convex.wulffShape (g 0) := rfl
      have hρ0_pos : 0 < Convex.radialFun (Convex.wulffShape (g 0)) u.1 :=
        hK₀.isStarBody.radialFun_pos (ne_zero_sph u)
      have hrpow := hu.rpow_const (p := q) (Or.inl hρ0_pos.ne')
      have hmul := (hrpow.mul_const (Convex.radialFun Q u.1 ^ ((n : ℝ) - q))).const_mul (n : ℝ)⁻¹
      refine hmul.congr_deriv ?_
      dsimp only [Φ']
      have hrpow_eq : Convex.radialFun (Convex.wulffShape (g 0)) u.1 ^ (q - 1) *
          Convex.radialFun (K₀ : Set (EuclideanSpace ℝ (Fin n))) u.1 =
          Convex.radialFun (K₀ : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q := by
        rw [hK_coe, Real.rpow_sub hρ0_pos, Real.rpow_one, div_mul_cancel₀ _ hρ0_pos.ne']
      rw [← hrpow_eq]
      ring)

/-- First variation of the dual mixed entropy (`q = 0`) along a Wulff-shape perturbation:
`HasDerivAt (fun t ↦ Convex.dualMixedEntropy (Convex.wulffShape (g t)) Q)
(∫ φ h_{K_{g_0}}^{-1} dC̃_0(K_{g_0}, Q)) 0`. -/
theorem lemVari_dualMixedEntropy {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : ∀ t ∈ Ioo (-ε) ε, Continuous (g t))
    (hg_pos : ∀ t ∈ Ioo (-ε) ε, ∀ u, 0 < g t u)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ_cont : Continuous φ)
    (hunif : TendstoUniformly (fun t u ↦ (g t u - g 0 u) / t) φ (𝓝[≠] 0))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    let K₀ : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      Convex.wulffShapeBody ⟨g 0, hg_cont 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩)⟩
        (hg_pos 0 (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩))
    HasDerivAt (fun t ↦ Convex.dualMixedEntropy (Convex.wulffShape (g t)) Q)
      (∫ v, φ v / K₀.innerSupportFun v.1 ∂(Convex.dualCurvatureMeasure 0 K₀ Q)) 0 := by
  intro K₀
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody ⟨g 0, hg_cont 0 hε0⟩ (hg_pos 0 hε0)
  have hK₀ : Convex.IsOriginConvexBody (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K₀).mpr h0
  obtain ⟨r, hr, R, _, δ, hδ, hδ_le, hIcc, C, hC, hlip⟩ :=
    tendsto_radialFun_wulffShape_general hε hg_cont hg_pos hφ_cont hunif
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨uQ, _, huQ⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    (Convex.continuous_radialFun_rpow hQ (n : ℝ)).continuousOn
  set MQ : ℝ := Convex.radialFun Q uQ.1 ^ (n : ℝ)
  have hMQ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun Q u.1 ^ (n : ℝ) ≤ MQ := fun u ↦ huQ (mem_univ u)
  have hMQ_nn : 0 ≤ MQ := rpow_nonneg (Convex.radialFun_nonneg Q uQ.1) _
  set B : ℝ := (n : ℝ)⁻¹ * (r⁻¹ * C * MQ)
  let Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u ↦
    (n : ℝ)⁻¹ * (Real.log (Convex.radialFun (Convex.wulffShape (g t)) u.1 /
      Convex.radialFun Q u.1) * Convex.radialFun Q u.1 ^ n)
  let Φ' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
    (n : ℝ)⁻¹ * ((φ (Convex.radialGaussMap K₀ u) /
        K₀.innerSupportFun (Convex.radialGaussMap K₀ u).1) *
      Convex.radialFun Q u.1 ^ n)
  have hΦ_eq : ∀ t : ℝ, Convex.dualMixedEntropy (Convex.wulffShape (g t)) Q =
      ∫ u, Φ t u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun t ↦ by
    rw [Convex.dualMixedEntropy_def, ← integral_const_mul]
    simp only [Φ, finrank_euclideanSpace_fin]
  have hsupp_pos : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < K₀.innerSupportFun v.1 := by
    intro v
    simpa [Convex.supportFun_eq_innerSupportFun] using hK₀.supportFun_pos (ne_zero_sph v)
  have hdiv_cont : Continuous (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ v / K₀.innerSupportFun v.1) :=
    hφ_cont.div (Convex.continuous_innerSupportFun_sphere K₀) fun v ↦ (hsupp_pos v).ne'
  have hderiv_target : ∫ v, φ v / K₀.innerSupportFun v.1
      ∂(Convex.dualCurvatureMeasure 0 K₀ Q) =
      ∫ u, Φ' u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [Convex.integral_dualCurvatureMeasure 0 K₀ h0 hQ hdiv_cont.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Φ', finrank_euclideanSpace_fin, Real.rpow_zero, one_mul, sub_zero,
      Real.rpow_natCast]
  rw [hderiv_target]
  refine hasDerivAt_integral_of_bound_and_ae_tendsto hδ B (by positivity) Φ Φ' _ hΦ_eq
    (fun τ hτ ↦ by
      have hτ_eps : τ ∈ Ioo (-ε) ε :=
        ⟨lt_of_le_of_lt (neg_le_neg hδ_le) hτ.1, lt_of_lt_of_le hτ.2 hδ_le⟩
      have hWτ := Convex.isOriginConvexBody_wulffShape (hg_cont τ hτ_eps) (hg_pos τ hτ_eps)
      have hcont : Continuous (Φ τ) := continuous_const.mul
        (((hWτ.isStarBody.continuous_radialFun.div hQ.continuous_radialFun fun u ↦
          (hQ.radialFun_pos (ne_zero_sph u)).ne').log fun u ↦
          (div_pos (hWτ.isStarBody.radialFun_pos (ne_zero_sph u))
            (hQ.radialFun_pos (ne_zero_sph u))).ne').mul (hQ.continuous_radialFun.pow n))
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun τ hτ _ ↦ ae_of_all _ fun u ↦ by
      have hrad_mem : ∀ s ∈ Ioo (-δ) δ,
          Convex.radialFun (Convex.wulffShape (g s)) u.1 ∈ Icc r R := fun s hs ↦ by
        have hs_eps : s ∈ Ioo (-ε) ε :=
          ⟨lt_of_le_of_lt (neg_le_neg hδ_le) hs.1, lt_of_lt_of_le hs.2 hδ_le⟩
        have hWs := Convex.isOriginConvexBody_wulffShape (hg_cont s hs_eps) (hg_pos s hs_eps)
        refine ⟨?_, ?_⟩
        · refine le_csSup (Convex.bddAbove_radialSet hWs.isCompact (ne_zero_sph u)) ⟨hr.le, ?_⟩
          intro v
          calc ⟪r • u.1, v.1⟫ = r * ⟪u.1, v.1⟫ := real_inner_smul_left _ _ _
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left
                ((real_inner_le_norm u.1 v.1).trans_eq (by
                  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, one_mul])) hr.le
            _ ≤ g s v := by rw [mul_one]; exact (hIcc s hs v).1
        · have hmem := Convex.radialFun_smul_mem hWs.isCompact hWs.zero_mem (ne_zero_sph u)
          have hdot := (Convex.mem_wulffShape_iff.mp hmem) u
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
            one_pow, mul_one] at hdot
          exact hdot.trans (hIcc s hs u).2
      have hmem_k := hrad_mem τ hτ
      have hmem_0 := hrad_mem 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
      have hQ_pos : 0 < Convex.radialFun Q u.1 := hQ.radialFun_pos (ne_zero_sph u)
      have hQ_nn : 0 ≤ Convex.radialFun Q u.1 ^ n := pow_nonneg hQ_pos.le n
      have hQ_le : Convex.radialFun Q u.1 ^ n ≤ MQ := by
        simpa [Real.rpow_natCast] using hMQ u
      have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have hlog_sub : Real.log (Convex.radialFun (Convex.wulffShape (g τ)) u.1 /
            Convex.radialFun Q u.1) -
          Real.log (Convex.radialFun (Convex.wulffShape (g 0)) u.1 / Convex.radialFun Q u.1) =
          Real.log (Convex.radialFun (Convex.wulffShape (g τ)) u.1) -
            Real.log (Convex.radialFun (Convex.wulffShape (g 0)) u.1) := by
        rw [Real.log_div (lt_of_lt_of_le hr hmem_k.1).ne' hQ_pos.ne',
          Real.log_div (lt_of_lt_of_le hr hmem_0.1).ne' hQ_pos.ne']
        ring
      calc |Φ τ u - Φ 0 u|
          = (n : ℝ)⁻¹ * (|Real.log (Convex.radialFun (Convex.wulffShape (g τ)) u.1) -
              Real.log (Convex.radialFun (Convex.wulffShape (g 0)) u.1)| *
              Convex.radialFun Q u.1 ^ n) := by
            dsimp [Φ]
            rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hn_nn,
              abs_of_nonneg hQ_nn, hlog_sub]
        _ ≤ (n : ℝ)⁻¹ * ((r⁻¹ * |Convex.radialFun (Convex.wulffShape (g τ)) u.1 -
              Convex.radialFun (Convex.wulffShape (g 0)) u.1|) * MQ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (abs_log_sub_log_le_Icc hr hmem_k hmem_0) hQ_le hQ_nn (by positivity)) hn_nn
        _ ≤ (n : ℝ)⁻¹ * ((r⁻¹ * (C * |τ|)) * MQ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlip τ hτ u) (inv_nonneg.mpr hr.le)) hMQ_nn) hn_nn
        _ = B * |τ| := by dsimp [B]; ring)
    (by
      filter_upwards [tendsto_radialFun_wulffShape_deriv_ae hε hg_cont hg_pos hφ_cont hunif]
        with u hu
      have hK_coe : (K₀ : Set (EuclideanSpace ℝ (Fin n))) = Convex.wulffShape (g 0) := rfl
      have hρ0_pos : 0 < Convex.radialFun (Convex.wulffShape (g 0)) u.1 :=
        hK₀.isStarBody.radialFun_pos (ne_zero_sph u)
      have hQ_pos : 0 < Convex.radialFun Q u.1 := hQ.radialFun_pos (ne_zero_sph u)
      have hdiv_deriv : HasDerivAt (fun τ ↦
          Convex.radialFun (Convex.wulffShape (g τ)) u.1 / Convex.radialFun Q u.1)
          ((Convex.radialFun (K₀ : Set (EuclideanSpace ℝ (Fin n))) u.1 *
            (φ (Convex.radialGaussMap K₀ u) /
              K₀.innerSupportFun (Convex.radialGaussMap K₀ u).1)) /
            Convex.radialFun Q u.1) 0 := hu.div_const (Convex.radialFun Q u.1)
      have hlog_deriv : HasDerivAt (fun τ ↦ Real.log
          (Convex.radialFun (Convex.wulffShape (g τ)) u.1 / Convex.radialFun Q u.1))
          (φ (Convex.radialGaussMap K₀ u) /
            K₀.innerSupportFun (Convex.radialGaussMap K₀ u).1) 0 := by
        refine (hdiv_deriv.log (div_pos hρ0_pos hQ_pos).ne').congr_deriv ?_
        rw [hK_coe]
        field_simp [hρ0_pos.ne', hQ_pos.ne']
      simpa only [Φ, Φ'] using (hlog_deriv.mul_const (Convex.radialFun Q u.1 ^ n)).const_mul
        (n : ℝ)⁻¹)

/-- Specialized `lemVari` when `g t = K.innerSupportFun + t * φ` (direct wrapper around
`Convex.hasDerivAt_dualMixedVolume_wulffPerturb`). -/
theorem hasDerivAt_dualMixedVolume_linearPerturb {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ) (q : ℝ) :
    HasDerivAt (fun t ↦ Convex.dualMixedVolume q
        (Convex.wulffShape (fun v ↦ K.innerSupportFun v.1 + t * φ v)) Q)
      (q * ∫ v, φ v / K.innerSupportFun v.1 ∂(Convex.dualCurvatureMeasure q K Q)) 0 := by
  have h := Convex.hasDerivAt_dualMixedVolume_wulffPerturb K h0 hQ hφ q
  simpa only [Convex.wulffPerturb_def, Convex.supportFun_eq_innerSupportFun] using h

/-- Specialized `lemVari` when `g t = K.innerSupportFun + t * φ` for dual mixed entropy. -/
theorem hasDerivAt_dualMixedEntropy_linearPerturb {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ) :
    HasDerivAt (fun t ↦ Convex.dualMixedEntropy
        (Convex.wulffShape (fun v ↦ K.innerSupportFun v.1 + t * φ v)) Q)
      (∫ v, φ v / K.innerSupportFun v.1 ∂(Convex.dualCurvatureMeasure 0 K Q)) 0 := by
  have h := Convex.hasDerivAt_dualMixedEntropy_wulffPerturb K h0 hQ hφ
  simpa only [Convex.wulffPerturb_def, Convex.supportFun_eq_innerSupportFun] using h

end LemVari

end Papers.arxiv_2404_01962
