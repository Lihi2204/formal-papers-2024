module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# General Semiparametric Bernstein–von Mises Theorem

This module formalizes the general semiparametric Bernstein–von Mises theorem
(`th:bvmMultiGeneral` and `rem_BvM_misspecified`, `BvM.tex` L620–685) of Claudia Kirch,
Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear
model with nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».lanRemSup`, `lanRemSup_def`, `lanRemSup_apply`: supremum of the
  normalized local asymptotic normality (LAN) remainder over `Θ_n ×ˢ H_n`.
- `Papers.«arxiv-2409.16207».IsThetaPriorAssump.exists_open_withDensity`: extracts the local
  open-neighborhood prior density representation from `IsThetaPriorAssump`.
- `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_marginalThetaPosterior_misspecified_of_exists`,
  `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_marginalThetaPosterior_misspecified`: general
  semiparametric BvM theorem under potentially misspecified working likelihoods
  (`rem_BvM_misspecified`).
- `Papers.«arxiv-2409.16207».tendsto_tvDistHalf_marginalThetaPosterior`: well-specified
  specialization (`th:bvmMultiGeneral`).

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{eq:LANwhatwastoShow}` (L646): `lanRemSup`.
  - `\label{th:bvmMultiGeneral}` (L620–679): `tendsto_tvDistHalf_marginalThetaPosterior`.
  - `\label{rem_BvM_misspecified}` (L681–685):
    `tendsto_tvDistHalf_marginalThetaPosterior_misspecified`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### LAN Remainder Supremum and Total-Variation Helpers -/

/-- Supremum `sup_{(θ, η) ∈ Θ_n × ℋ_n} |R_n(z, θ, η)| / (1 + ⟨θ - θ₀, S_n (θ - θ₀)⟩)` of the
scaled LAN remainder over `thetaConcSet Θ θ₀ S hS ×ˢ H`. -/
def lanRemSup {r : ℕ} [NeZero r] {𝓧 ℋ : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin r))) (θ₀ : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) (H : Set ℋ)
    (R : 𝓧 → EuclideanSpace ℝ (Fin r) → ℋ → ℝ) (z : 𝓧) : ℝ :=
  sSup ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
    |R z q.1 q.2| / (1 + ⟪q.1 - θ₀, S.toEuclideanLin (q.1 - θ₀)⟫)) ''
      (thetaConcSet Θ θ₀ S hS ×ˢ H))

/-- Unfolding equation for `lanRemSup`. -/
theorem lanRemSup_def {r : ℕ} [NeZero r] {𝓧 ℋ : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin r))) (θ₀ : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) (H : Set ℋ)
    (R : 𝓧 → EuclideanSpace ℝ (Fin r) → ℋ → ℝ) :
    lanRemSup Θ θ₀ S hS H R = fun z ↦
      sSup ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
        |R z q.1 q.2| / (1 + ⟪q.1 - θ₀, S.toEuclideanLin (q.1 - θ₀)⟫)) ''
          (thetaConcSet Θ θ₀ S hS ×ˢ H)) := by rfl

@[simp, grind =]
theorem lanRemSup_apply {r : ℕ} [NeZero r] {𝓧 ℋ : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin r))) (θ₀ : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) (H : Set ℋ)
    (R : 𝓧 → EuclideanSpace ℝ (Fin r) → ℋ → ℝ) (z : 𝓧) :
    lanRemSup Θ θ₀ S hS H R z =
      sSup ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
        |R z q.1 q.2| / (1 + ⟪q.1 - θ₀, S.toEuclideanLin (q.1 - θ₀)⟫)) ''
          (thetaConcSet Θ θ₀ S hS ×ˢ H)) := by rfl

private theorem measureReal_exists_le_lanRemSup {r : ℕ} [NeZero r] {𝓧 ℋ : Type*}
    [MeasurableSpace 𝓧] (P : Measure 𝓧) [IsFiniteMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin r))) (θ₀ : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) (H : Set ℋ)
    (R : 𝓧 → EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (hBdd : ∀ z, BddAbove ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
      |R z q.1 q.2| / (1 + ⟪q.1 - θ₀, S.toEuclideanLin (q.1 - θ₀)⟫)) ''
        (thetaConcSet Θ θ₀ S hS ×ˢ H))) (ε : ℝ) :
    P.real {z | ∃ θ ∈ thetaConcSet Θ θ₀ S hS, ∃ η ∈ H,
        ε ≤ |R z θ η| / (1 + ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫)} ≤
      P.real {z | ε ≤ lanRemSup Θ θ₀ S hS H R z} := by
  refine measureReal_mono (fun z ⟨θ, hθ, η, hη, hε⟩ ↦ ?_) (measure_ne_top P _)
  rw [Set.mem_ofPred_eq, lanRemSup_apply]
  exact hε.trans (le_csSup (hBdd z) ⟨(θ, η), ⟨hθ, hη⟩, rfl⟩)

private theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have := Measure.isFiniteMeasure_map μ f; have := Measure.isFiniteMeasure_map ν f
    refine ENNReal.toReal_mono (etvDist_ne_top μ ν) ?_
    rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
    refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_) <;>
      rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    · exact le_iSup₂ (f := fun B _ ↦ μ B - ν B) (f ⁻¹' A) (hf hA)
    · exact le_iSup₂ (f := fun B _ ↦ ν B - μ B) (f ⁻¹' A) (hf hA)
  · have hmap : ¬ (IsFiniteMeasure (μ.map f) ∧ IsFiniteMeasure (ν.map f)) := fun ⟨h1, h2⟩ ↦
      hfin ⟨⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h1.measure_univ_lt_top⟩,
        ⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h2.measure_univ_lt_top⟩⟩
    rw [tvDist_of_not_isFiniteMeasure hmap, tvDist_of_not_isFiniteMeasure hfin]

private theorem tvDist_map_eq_of_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ ν : Measure α) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν :=
  le_antisymm (tvDist_map_le e.measurable μ ν)
    (by simpa [Measure.map_map e.symm.measurable e.measurable] using
      tvDist_map_le e.symm.measurable (μ.map e) (ν.map e))

private theorem tvDist_withDensity_ofReal_eq_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) = ∫ x, |p x - q x| ∂μ := by
  have hfin : ∀ {r : α → ℝ}, (∀ x, 0 ≤ r x) → Integrable r μ →
      IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (r x)) := fun hr_nn hr_int ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr_int (ae_of_all _ hr_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hfin_p := hfin hp_nn hp_int; have hfin_q := hfin hq_nn hq_int
  set s : Set α := {x | p x ≤ q x}
  have hs : MeasurableSet s := measurableSet_le hp_meas hq_meas
  have hH : IsHahnDecomposition (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [restrict_withDensity hs, restrict_withDensity hs]
      exact withDensity_mono (ae_restrict_of_forall_mem hs fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
    · rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
      exact withDensity_mono
        (ae_restrict_of_forall_mem hs.compl fun _ hx ↦ ENNReal.ofReal_le_ofReal (le_of_not_ge hx))
  rw [hH.tvDist_eq,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hq_nn) hs hq_meas.aemeasurable,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hp_nn) hs hp_meas.aemeasurable,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hp_nn) hs.compl
      hp_meas.aemeasurable,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hq_nn) hs.compl
      hq_meas.aemeasurable,
    ← integral_sub hq_int.integrableOn hp_int.integrableOn,
    ← integral_sub hp_int.integrableOn hq_int.integrableOn,
    setIntegral_congr_fun hs fun _ hx ↦
      (abs_of_nonneg (sub_nonneg.mpr hx)).symm.trans (abs_sub_comm _ _),
    setIntegral_congr_fun hs.compl fun _ hx ↦
      (abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (α := ℝ) hx))).symm]
  exact integral_add_compl hs (hp_int.sub hq_int).abs

private theorem tvDistHalf_normalized_withDensity_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu_meas : Measurable u)
    (hv_meas : Measurable v) (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_int : Integrable u μ) (hv_int : Integrable v μ)
    (hu_pos : 0 < ∫ x, u x ∂μ) (hv_pos : 0 < ∫ x, v x ∂μ) :
    tvDistHalf (μ.withDensity fun x ↦ ENNReal.ofReal ((∫ y, u y ∂μ)⁻¹ * u x))
        (μ.withDensity fun x ↦ ENNReal.ofReal ((∫ y, v y ∂μ)⁻¹ * v x)) ≤
      (∫ y, v y ∂μ)⁻¹ * ∫ x, |u x - v x| ∂μ := by
  set Zu := ∫ y, u y ∂μ; set Zv := ∫ y, v y ∂μ
  have hpu := hu_int.const_mul Zu⁻¹; have hpv := hv_int.const_mul Zv⁻¹
  have htv := tvDist_withDensity_ofReal_eq_integral_abs_sub
    (measurable_const.mul hu_meas) (measurable_const.mul hv_meas)
    (fun x ↦ mul_nonneg (inv_nonneg.mpr hu_pos.le) (hu_nn x))
    (fun x ↦ mul_nonneg (inv_nonneg.mpr hv_pos.le) (hv_nn x)) hpu hpv
  dsimp only [Pi.mul_apply] at htv; rw [tvDistHalf_apply, htv]
  have h2_int : Integrable (fun x ↦ Zv⁻¹ * |u x - v x|) μ :=
    (hu_int.sub hv_int).abs.const_mul Zv⁻¹
  have hint_le : ∫ x, |Zu⁻¹ * u x - Zv⁻¹ * v x| ∂μ ≤
      |Zu⁻¹ - Zv⁻¹| * Zu + Zv⁻¹ * ∫ x, |u x - v x| ∂μ :=
    (integral_mono (hpu.sub hpv).abs ((hu_int.const_mul _).add h2_int) fun x ↦ by
      calc |Zu⁻¹ * u x - Zv⁻¹ * v x| = |(Zu⁻¹ - Zv⁻¹) * u x + Zv⁻¹ * (u x - v x)| := by ring_nf
        _ ≤ |(Zu⁻¹ - Zv⁻¹) * u x| + |Zv⁻¹ * (u x - v x)| := abs_add_le _ _
        _ = |Zu⁻¹ - Zv⁻¹| * u x + Zv⁻¹ * |u x - v x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hu_nn x),
              abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]).trans_eq
      (by dsimp only [Pi.add_apply]
          rw [integral_add (hu_int.const_mul _) h2_int, integral_const_mul, integral_const_mul])
  have hZdiff : |Zu⁻¹ - Zv⁻¹| * Zu ≤ Zv⁻¹ * ∫ x, |u x - v x| ∂μ := by
    rw [show |Zu⁻¹ - Zv⁻¹| * Zu = Zv⁻¹ * |Zv - Zu| by
      rw [show Zu⁻¹ - Zv⁻¹ = (Zv - Zu) / (Zu * Zv) by field_simp [hu_pos.ne', hv_pos.ne'],
        abs_div, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
      field_simp [hu_pos.ne', hv_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv_pos.le)
    calc |Zv - Zu| = |∫ x, v x - u x ∂μ| := by rw [integral_sub hv_int hu_int]
      _ ≤ ∫ x, |v x - u x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, |u x - v x| ∂μ := integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
  linarith

/-! ### Matrix Square-Root Geometry and Gaussian Change of Variables -/

private theorem posDef_sqrt_det_ne_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
  have hpos := hS.det_pos
  rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem isHermitian_cfc_sqrt {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    (CFC.sqrt S).IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian

private theorem inner_sqrt_toEuclideanLin_self {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin r)) :
    ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫ := by
  rw [← real_inner_self_eq_norm_sq, show ⟪(CFC.sqrt S).toEuclideanLin v,
      (CFC.sqrt S).toEuclideanLin v⟫ = ⟪(CFC.sqrt S).toEuclideanLin v,
        (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin v)⟫ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
    Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S) 1 v, Matrix.mul_one,
    (isHermitian_cfc_sqrt S).eq, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

private theorem inner_toEuclideanLin_sqrt_eq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ)
    (v g : EuclideanSpace ℝ (Fin r)) :
    ⟪v, (CFC.sqrt S).toEuclideanLin g⟫ = ⟪(CFC.sqrt S).toEuclideanLin v, g⟫ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc_sqrt S)) v g).symm

private theorem map_affine_multivariateGaussian_sqrt {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) (θ₀ g : EuclideanSpace ℝ (Fin r)) :
    (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt S)⁻¹).toEuclideanLin g) S⁻¹).map
        (fun θ ↦ (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀)) =
      ProbabilityTheory.multivariateGaussian g 1 := by
  set C := CFC.sqrt S
  have hC_tr : Cᵀ = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (isHermitian_cfc_sqrt S).eq
  have hC_det : IsUnit C.det := isUnit_iff_ne_zero.mpr (posDef_sqrt_det_ne_zero hS)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have h1 : (C⁻¹ * C⁻¹) * S = 1 := by
    rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_assoc,
      ← Matrix.mul_assoc C⁻¹ C C, Matrix.nonsing_inv_mul C hC_det, Matrix.one_mul,
      Matrix.nonsing_inv_mul C hC_det]
  have hinv : C⁻¹ * C⁻¹ = S⁻¹ := by
    calc C⁻¹ * C⁻¹ = (C⁻¹ * C⁻¹) * (S * S⁻¹) := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      _ = ((C⁻¹ * C⁻¹) * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = S⁻¹ := by rw [h1, Matrix.one_mul]
  have hcov : C * S⁻¹ * Cᵀ = 1 := by
    calc C * S⁻¹ * Cᵀ = (C * C⁻¹) * (C⁻¹ * C) := by rw [hC_tr, ← hinv]; simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv C hC_det, Matrix.nonsing_inv_mul C hC_det, Matrix.mul_one]
  rw [TauCeti.Probability.map_affine_multivariateGaussian _ hS.inv.posSemidef, hcov]; congr 1
  have hcancel : C.toEuclideanLin ((C⁻¹).toEuclideanLin g) = g := by
    have hmul : (C * C⁻¹).toEuclideanLin g = g := by
      rw [Matrix.mul_nonsing_inv _ hC_det]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hmul
  rw [map_add, hcancel]; abel

private theorem measurableSet_thetaConcSet {r : ℕ} [NeZero r]
    {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) :
    MeasurableSet (thetaConcSet Θ θ₀ S hS) := by
  rw [thetaConcSet_def]
  change MeasurableSet (Θ ∩ {θ : EuclideanSpace ℝ (Fin r) |
      ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.minEigenvalue})
  exact hΘ.inter (measurableSet_le (Continuous.inner (continuous_id.sub continuous_const)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp
      (continuous_id.sub continuous_const))).measurable measurable_const)

private theorem sq_norm_sub_le_of_quad_le {r : ℕ} [NeZero r] {θ₀ θ : EuclideanSpace ℝ (Fin r)}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef)
    (hquad : ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.isHermitian.minEigenvalue) :
    ‖θ - θ₀‖ ^ 2 ≤ (Real.sqrt hS.isHermitian.minEigenvalue)⁻¹ := by
  have hlam := hS.minEigenvalue_pos
  have hray : hS.isHermitian.minEigenvalue * ‖θ - θ₀‖ ^ 2 ≤
      ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ := by
    simpa only [RCLike.re_to_real] using
      hS.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (θ - θ₀)
  refine ((le_div_iff₀' hlam).mpr (hray.trans hquad)).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hlam
  field_simp [hs.ne', hlam.ne']; rw [Real.sq_sqrt hlam.le]

private theorem thetaConcSet_subset_closedBall {r : ℕ} [NeZero r]
    (Θ : Set (EuclideanSpace ℝ (Fin r))) (θ₀ : EuclideanSpace ℝ (Fin r))
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    thetaConcSet Θ θ₀ S hS.isHermitian ⊆
      Metric.closedBall θ₀ (Real.sqrt ((Real.sqrt hS.isHermitian.minEigenvalue)⁻¹)) := by
  intro θ hθ; rw [mem_thetaConcSet_iff] at hθ; rw [Metric.mem_closedBall, dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (sq_norm_sub_le_of_quad_le hS hθ.2)

private theorem thetaConcSet_eq_preimage_closedBall {r : ℕ} [NeZero r]
    {Θ : Set (EuclideanSpace ℝ (Fin r))} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) {ρ : ℝ}
    (hball : Metric.closedBall θ₀ ρ ⊆ Θ)
    (hρ : Real.sqrt ((Real.sqrt hS.isHermitian.minEigenvalue)⁻¹) ≤ ρ) :
    thetaConcSet Θ θ₀ S hS.isHermitian =
      (fun θ ↦ (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀)) ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin r))
          (Real.sqrt (Real.sqrt hS.isHermitian.minEigenvalue)) := by
  ext θ
  have hlin : (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀) =
      (CFC.sqrt S).toEuclideanLin (θ - θ₀) := by rw [map_sub, sub_eq_add_neg]
  rw [mem_thetaConcSet_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hlin]
  constructor
  · rintro ⟨_, hθ⟩; rw [← inner_sqrt_toEuclideanLin_self hS] at hθ
    exact Real.le_sqrt_of_sq_le hθ
  · intro hnorm
    have hquad :
        ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.isHermitian.minEigenvalue := by
      rw [← inner_sqrt_toEuclideanLin_self hS]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
        (Real.sq_sqrt (Real.sqrt_nonneg _))
    have hdist : dist θ θ₀ ≤ ρ := by
      rw [dist_eq_norm]
      exact (Real.le_sqrt_of_sq_le (sq_norm_sub_le_of_quad_le hS hquad)).trans hρ
    exact ⟨hball (Metric.mem_closedBall.mpr hdist), hquad⟩

/-! ### Elementary Gaussian Domination and Tail Bounds -/

private theorem exp_neg_mul_norm_sq_integrable_and_integral (r : ℕ) (g : EuclideanSpace ℝ (Fin r))
    {c : ℝ} (hc : 0 < c) :
    let v : EuclideanSpace ℝ (Fin r) → ℝ := fun h ↦ Real.exp (-c * ‖h - g‖ ^ 2)
    Integrable v volume ∧
      0 < ∫ h, v h ∂volume ∧
      (c = 1 / 2 → (∫ h, v h ∂volume = (2 * Real.pi) ^ ((r : ℝ) / 2)) ∧
        ProbabilityTheory.multivariateGaussian g 1 =
          volume.withDensity (fun h ↦ ENNReal.ofReal ((∫ y, v y ∂volume)⁻¹ * v h))) := by
  dsimp only
  set v : EuclideanSpace ℝ (Fin r) → ℝ := fun h ↦ Real.exp (-c * ‖h - g‖ ^ 2)
  set Sc : Matrix (Fin r) (Fin r) ℝ := (2 * c)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)
  have hSc_pos : Sc.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos two_pos hc))
  have hSc_inv : Sc⁻¹ = (2 * c) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    apply Matrix.inv_eq_left_inv; dsimp only [Sc]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (mul_pos two_pos hc).ne', one_smul]
  have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity hSc_pos g
  rw [TauCeti.Probability.multivariateGaussianPDF_def] at hdens
  have hint_pdf : Integrable
      (fun h ↦ TauCeti.Probability.multivariateGaussianPDFReal g Sc h) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hdens
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal g Sc).aemeasurable
      (ae_of_all _ fun h ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg g Sc h)
  have hconst_pos :
      0 < (2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * Sc.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < Sc.det := hSc_pos.det_pos; positivity
  have hpdf_eq : (fun h ↦ TauCeti.Probability.multivariateGaussianPDFReal g Sc h) =
      fun h ↦ ((2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2) *
        Sc.det ^ (-(1 : ℝ) / 2)) * v h := by
    funext h; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [hSc_inv, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      v]
    rw [show -(2 * c * ‖h - g‖ ^ 2) / 2 = -c * ‖h - g‖ ^ 2 by ring]
  have hv_eq : v = fun h ↦ ((2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2) *
      Sc.det ^ (-(1 : ℝ) / 2))⁻¹ *
      TauCeti.Probability.multivariateGaussianPDFReal g Sc h := by
    funext h; rw [congrFun hpdf_eq h, ← mul_assoc, inv_mul_cancel₀ hconst_pos.ne', one_mul]
  have hprob : (ProbabilityTheory.multivariateGaussian g Sc).real Set.univ = 1 := probReal_univ
  rw [hdens, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun h ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg g Sc h)
      MeasurableSet.univ
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal g Sc).aemeasurable,
    Measure.restrict_univ] at hprob
  have hZ : ∫ y, v y ∂volume =
      ((2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * Sc.det ^ (-(1 : ℝ) / 2))⁻¹ := by
    rw [hv_eq, integral_const_mul, hprob, mul_one]
  refine ⟨hv_eq ▸ hint_pdf.const_mul _, hZ ▸ inv_pos.mpr hconst_pos, fun hc_half ↦ ?_⟩
  subst hc_half
  have hSc_one : Sc = 1 := by simp [Sc]
  have hinv_rpow : ((2 * Real.pi) ^ (-(r : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  have hZ_half : ∫ y, v y ∂volume = (2 * Real.pi) ^ ((r : ℝ) / 2) := by
    rw [hZ, hSc_one]; simp [Fintype.card_fin, hinv_rpow]
  refine ⟨hZ_half, ?_⟩
  rw [← hSc_one, hdens, hZ_half, ← hinv_rpow, inv_inv]
  congr 1; funext h; exact congrArg ENNReal.ofReal (by
    rw [congrFun hpdf_eq h]; simp [hSc_one, Fintype.card_fin, v])

private theorem abs_sub_le_of_mul_exp_bounds {x y η d : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hlo : (1 - η) * y * Real.exp (-d) ≤ x) (hup : x ≤ (1 + η) * y * Real.exp d) :
    |x - y| ≤ η * y + (1 + η) * d * (y * Real.exp d) := by
  have hge := Real.one_le_exp hd
  have hexp_le : Real.exp (-d) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hge
  have hsub_one : Real.exp d - 1 ≤ d * Real.exp d := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (Real.exp_pos d).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos d).ne'] at h2; linarith
  have hneg_sub : 1 - Real.exp (-d) ≤ Real.exp d - 1 := by
    rw [Real.exp_neg]
    have hmul : (1 - (Real.exp d)⁻¹) * Real.exp d = Real.exp d - 1 := by
      field_simp [(Real.exp_pos d).ne']
    linarith [le_mul_of_one_le_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge)) hge]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : y - x ≤ η * (y * Real.exp (-d)) + y * (1 - Real.exp (-d)) := by linarith
    have h2 : η * (y * Real.exp (-d)) ≤ η * y :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hy hexp_le) hη
    have h3 : y * (1 - Real.exp (-d)) ≤ y * (d * Real.exp d) :=
      mul_le_mul_of_nonneg_left (hneg_sub.trans hsub_one) hy
    have h4 : 1 * (d * (y * Real.exp d)) ≤ (1 + η) * (d * (y * Real.exp d)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg hd (mul_nonneg hy (Real.exp_pos d).le))
    linarith
  · calc x - y ≤ η * y + (1 + η) * y * (Real.exp d - 1) := by linarith
      _ ≤ η * y + (1 + η) * y * (d * Real.exp d) := by gcongr
      _ = η * y + (1 + η) * d * (y * Real.exp d) := by ring

private theorem tvDistHalf_uv_bound {r : ℕ} (g_z : EuclideanSpace ℝ (Fin r))
    {K η_g δ_rem R_n : ℝ} (hg_z : ‖g_z‖ ≤ K) (hη_g0 : 0 ≤ η_g) (hη_g1 : η_g ≤ 1 / 2)
    (hδ0 : 0 ≤ δ_rem) (hδ1 : δ_rem ≤ 1 / 8) (hR0 : 0 ≤ R_n)
    {u : EuclideanSpace ℝ (Fin r) → ℝ} (hu_meas : Measurable u)
    (hu_nn : ∀ h, 0 ≤ u h) (hu_int : Integrable u volume)
    (hu_pos : 0 < ∫ h, u h ∂volume) (hu_zero : ∀ h, R_n < ‖h‖ → u h = 0)
    (hu_bounds : ∀ h, ‖h‖ ≤ R_n →
      (1 - η_g) * Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) *
          Real.exp (-(δ_rem * (1 + ‖h‖ ^ 2))) ≤ u h ∧
        u h ≤ (1 + η_g) * Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) *
          Real.exp (δ_rem * (1 + ‖h‖ ^ 2))) :
    let Zv : ℝ := (2 * Real.pi) ^ ((r : ℝ) / 2)
    let Itail : ℝ := ∫ h : EuclideanSpace ℝ (Fin r), Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) ∂volume
    tvDistHalf (volume.withDensity fun h ↦ ENNReal.ofReal ((∫ y, u y ∂volume)⁻¹ * u h))
        (ProbabilityTheory.multivariateGaussian g_z 1) ≤
      η_g + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * (Itail / Zv) +
        Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * (Itail / Zv) := by
  intro Zv Itail
  set v : EuclideanSpace ℝ (Fin r) → ℝ := fun h ↦ Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2)
  obtain ⟨hv_int, _, h_half⟩ := exp_neg_mul_norm_sq_integrable_and_integral r g_z
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨hZv_eq, hN_eq⟩ := h_half rfl
  have hZv_pos : 0 < Zv := by positivity
  have hv_nn : ∀ h, 0 ≤ v h := fun h ↦ (Real.exp_pos _).le
  have htv_le :
      tvDistHalf (volume.withDensity fun h ↦ ENNReal.ofReal ((∫ y, u y ∂volume)⁻¹ * u h))
        (ProbabilityTheory.multivariateGaussian g_z 1) ≤ Zv⁻¹ * ∫ h, |u h - v h| ∂volume := by
    dsimp only [v, Zv] at *; rw [hN_eq, ← hZv_eq]
    exact tvDistHalf_normalized_withDensity_le hu_meas (by fun_prop) hu_nn hv_nn hu_int hv_int
      hu_pos (hZv_eq ▸ hZv_pos)
  set B : Set (EuclideanSpace ℝ (Fin r)) := Metric.closedBall 0 R_n
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have htail_int : Integrable (fun h : EuclideanSpace ℝ (Fin r) ↦
      Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2)) volume := by
    simpa only [sub_zero] using
      (exp_neg_mul_norm_sq_integrable_and_integral r 0 (by norm_num : (0 : ℝ) < 1 / 8)).1
  have hdiff_int : Integrable (fun h ↦ |u h - v h|) volume := (hu_int.sub hv_int).abs
  have hK_sq : ‖g_z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_z 2
  have h_in_B : ∀ h ∈ B, |u h - v h| ≤ η_g * v h +
      12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) *
        Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) := fun h hh ↦ by
    obtain ⟨hlo, hup⟩ :=
      hu_bounds h (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hh)
    have hstep := abs_sub_le_of_mul_exp_bounds (hv_nn h) hη_g0
      (mul_nonneg hδ0 (by positivity)) hlo hup
    have hq0 : (0 : ℝ) ≤ (1 / 8 : ℝ) * ‖h - (4 : ℝ) • g_z‖ ^ 2 := by positivity
    have hqid : (1 / 2 : ℝ) * ‖h - g_z‖ ^ 2 - ((3 / 8 : ℝ) * ‖h‖ ^ 2 - (3 / 2 : ℝ) * ‖g_z‖ ^ 2) =
        (1 / 8 : ℝ) * ‖h - (4 : ℝ) • g_z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_ofNat, inner_smul_right]; ring
    have hexp_bound : v h * Real.exp (δ_rem * (1 + ‖h‖ ^ 2)) ≤
        Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2) := by
      have h1 : δ_rem * (1 + ‖h‖ ^ 2) ≤ (1 / 8 : ℝ) * (1 + ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hδ1 (by positivity)
      rw [show v h * Real.exp (δ_rem * (1 + ‖h‖ ^ 2)) =
          Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2 + δ_rem * (1 + ‖h‖ ^ 2)) from
          (Real.exp_add _ _).symm, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpoly : (1 + ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2) ≤
        8 * Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) := by
      have h2 : 1 + ‖h‖ ^ 2 ≤ 8 * Real.exp (‖h‖ ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (‖h‖ ^ 2 / 8)]
      calc (1 + ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2)
          ≤ (8 * Real.exp (‖h‖ ^ 2 / 8)) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 8 * Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h1_le : 1 + η_g ≤ 3 / 2 := by linarith
    have hterm2 := calc
        (1 + η_g) * (δ_rem * (1 + ‖h‖ ^ 2)) * (v h * Real.exp (δ_rem * (1 + ‖h‖ ^ 2)))
          ≤ (3 / 2 : ℝ) * (δ_rem * (1 + ‖h‖ ^ 2)) *
              (Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2)) := by
            gcongr
        _ = (3 / 2 : ℝ) * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) *
              ((1 + ‖h‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖h‖ ^ 2)) := by ring
        _ ≤ (3 / 2 : ℝ) * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) *
              (8 * Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2)) := by gcongr
        _ = 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) *
              Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) := by ring
    linarith
  have hB_bound : ∫ h in B, |u h - v h| ∂volume ≤
      η_g * Zv + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * Itail :=
    (setIntegral_mono_on hdiff_int.integrableOn
        ((hv_int.const_mul η_g).add (htail_int.const_mul _)).integrableOn hB_meas h_in_B).trans
      ((setIntegral_le_integral ((hv_int.const_mul η_g).add (htail_int.const_mul _))
          (ae_of_all _ fun h ↦ add_nonneg (mul_nonneg hη_g0 (hv_nn h))
            (mul_nonneg (by positivity) (Real.exp_pos _).le))).trans_eq (by
        dsimp only [Pi.add_apply]
        rw [integral_add (hv_int.const_mul _) (htail_int.const_mul _),
          integral_const_mul, integral_const_mul, hZv_eq]))
  have h_out_B : ∀ h ∈ Bᶜ, |u h - v h| ≤
      Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) *
        Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) := fun h hh ↦ by
    have hh_gt : R_n < ‖h‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hh
    rw [hu_zero h hh_gt, zero_sub, abs_neg, abs_of_nonneg (hv_nn h)]
    have hq0 : (0 : ℝ) ≤ (1 / 4 : ℝ) * ‖h - (2 : ℝ) • g_z‖ ^ 2 := by positivity
    have hqid : (1 / 2 : ℝ) * ‖h - g_z‖ ^ 2 - ((1 / 4 : ℝ) * ‖h‖ ^ 2 - (1 / 2 : ℝ) * ‖g_z‖ ^ 2) =
        (1 / 4 : ℝ) * ‖h - (2 : ℝ) • g_z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_ofNat, inner_smul_right]; ring
    have hR_sq : R_n ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ hR0 hh_gt.le 2
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hBc_bound : ∫ h in Bᶜ, |u h - v h| ∂volume ≤
      Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * Itail :=
    ((setIntegral_mono_on hdiff_int.integrableOn (htail_int.const_mul _).integrableOn
        hB_meas.compl h_out_B).trans
      (setIntegral_le_integral (htail_int.const_mul _)
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le))).trans_eq
      (integral_const_mul _ _)
  calc tvDistHalf (volume.withDensity fun h ↦ ENNReal.ofReal ((∫ y, u y ∂volume)⁻¹ * u h))
        (ProbabilityTheory.multivariateGaussian g_z 1)
      ≤ Zv⁻¹ * ((∫ h in B, |u h - v h| ∂volume) + ∫ h in Bᶜ, |u h - v h| ∂volume) :=
        htv_le.trans_eq (by rw [(integral_add_compl hB_meas hdiff_int).symm])
    _ ≤ Zv⁻¹ * (η_g * Zv + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * Itail +
          Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * Itail) := by
        gcongr
    _ = η_g + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * (Itail / Zv) +
          Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * (Itail / Zv) := by
        field_simp [hZv_pos.ne']

/-! ### Deterministic Posterior Conditioning and Density Factorization -/

private theorem lintegral_lik_pos_of_support {r : ℕ} {ℋ : Type*}
    [MeasurableSpace ℋ] {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ)
    {ℋ₀ : Set ℋ} (hℋ₀ : MeasurableSet ℋ₀)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ] (hπθ_supp : πθ Θᶜ = 0)
    (πη : Measure ℋ) [IsProbabilityMeasure πη] (hπη_supp : πη ℋ₀ᶜ = 0)
    (lik : EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (hlik_meas : Measurable (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦ lik q.1 q.2))
    (hlik_pos : ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, 0 < lik θ η) :
    0 < ∫⁻ q, ENNReal.ofReal (lik q.1 q.2) ∂(πθ.prod πη) := by
  have hΘ_one : πθ Θ = 1 := by
    have h := measure_add_measure_compl hΘ (μ := πθ); rwa [hπθ_supp, add_zero, measure_univ] at h
  have hℋ₀_one : πη ℋ₀ = 1 := by
    have h := measure_add_measure_compl hℋ₀ (μ := πη); rwa [hπη_supp, add_zero, measure_univ] at h
  have hsub : Θ ×ˢ ℋ₀ ⊆ Function.support (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
      ENNReal.ofReal (lik q.1 q.2)) ∩ (Θ ×ˢ ℋ₀) := fun q hq ↦
    ⟨by rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hlik_pos q.1 hq.1 q.2 hq.2, hq⟩
  refine lt_of_lt_of_le ((setLIntegral_pos_iff (ENNReal.measurable_ofReal.comp hlik_meas)).mpr
    (lt_of_lt_of_le ?_ (measure_mono hsub))) (setLIntegral_le_lintegral _ _)
  rw [Measure.prod_prod, hΘ_one, hℋ₀_one, one_mul]; exact zero_lt_one

private theorem tvDistHalf_marginalThetaPosterior_le_of_good {r : ℕ} [NeZero r] {ℋ : Type*}
    [MeasurableSpace ℋ] {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ)
    {ℋ₀ : Set ℋ} (hℋ₀ : MeasurableSet ℋ₀) (θ₀ : EuclideanSpace ℝ (Fin r))
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ] (hπθ_supp : πθ Θᶜ = 0)
    (πη : Measure ℋ) [IsProbabilityMeasure πη] (hπη_supp : πη ℋ₀ᶜ = 0)
    (lik : EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (hlik_meas : Measurable (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦ lik q.1 q.2))
    (hlik_nonneg : ∀ θ η, 0 ≤ lik θ η) (hlik_pos : ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, 0 < lik θ η)
    {H : Set ℋ} (hH_meas : MeasurableSet H) (hH_sub : H ⊆ ℋ₀)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef)
    (g_z : EuclideanSpace ℝ (Fin r)) (R : EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin r))} {g : EuclideanSpace ℝ (Fin r) → ℝ}
    (hθ₀_U : θ₀ ∈ U) (hU_sub : U ⊆ Θ) (hg_cont : ContinuousOn g U) (hg_pos : ∀ θ ∈ U, 0 < g θ)
    (hπθ_eq : πθ.restrict U = (volume.restrict U).withDensity (fun θ ↦ ENNReal.ofReal (g θ)))
    (h_lan : ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, Real.log (lik θ η / lik θ₀ η) =
      ⟪θ - θ₀, (CFC.sqrt S).toEuclideanLin g_z⟫ -
        (1 / 2 : ℝ) * ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ + R θ η)
    {K ρ η_g δ_rem δ_conc : ℝ} (hg_z : ‖g_z‖ ≤ K) (hball_U : Metric.closedBall θ₀ ρ ⊆ U)
    (hρ_le : Real.sqrt ((Real.sqrt hS.isHermitian.minEigenvalue)⁻¹) ≤ ρ)
    (hg_var : ∀ θ ∈ Metric.closedBall θ₀ ρ, (1 - η_g) * g θ₀ ≤ g θ ∧ g θ ≤ (1 + η_g) * g θ₀)
    (hη_g0 : 0 ≤ η_g) (hη_g1 : η_g ≤ 1 / 2) (hδ0 : 0 ≤ δ_rem) (hδ1 : δ_rem ≤ 1 / 8)
    (hR_bound : ∀ θ ∈ thetaConcSet Θ θ₀ S hS.isHermitian, ∀ η ∈ H,
      |R θ η| ≤ δ_rem * (1 + ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫))
    (h_conc : |(densityPosterior (πθ.prod πη) (fun q ↦ lik q.1 q.2)).real
        (thetaConcSet Θ θ₀ S hS.isHermitian ×ˢ H) - 1| ≤ δ_conc)
    (hδ_conc1 : δ_conc < 1 / 2) :
    let R_n : ℝ := Real.sqrt (Real.sqrt hS.isHermitian.minEigenvalue)
    let Zv : ℝ := (2 * Real.pi) ^ ((r : ℝ) / 2)
    let Itail : ℝ := ∫ h : EuclideanSpace ℝ (Fin r), Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) ∂volume
    tvDistHalf (marginalThetaPosterior πθ πη lik)
        (ProbabilityTheory.multivariateGaussian
          (θ₀ + ((CFC.sqrt S)⁻¹).toEuclideanLin g_z) S⁻¹) ≤
      δ_conc + η_g + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * (Itail / Zv) +
        Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * (Itail / Zv) := by
  classical
  intro R_n Zv Itail
  set Θ_n := thetaConcSet Θ θ₀ S hS.isHermitian; set A_n := Θ_n ×ˢ H
  set Q := densityPosterior (πθ.prod πη) (fun q ↦ lik q.1 q.2)
  set Z := ∫⁻ q, ENNReal.ofReal (lik q.1 q.2) ∂(πθ.prod πη)
  have hQ_def : Q = Z⁻¹ • (πθ.prod πη).withDensity (fun q ↦ ENNReal.ofReal (lik q.1 q.2)) :=
    densityPosterior_def _ _
  have hΘn_meas : MeasurableSet Θ_n := measurableSet_thetaConcSet hΘ θ₀ S hS.isHermitian
  have hAn_meas : MeasurableSet A_n := hΘn_meas.prod hH_meas
  have hQ_real_gt : 1 / 2 < Q.real A_n := by linarith [(abs_le.mp h_conc).1]
  have hZ_pos : 0 < Z :=
    lintegral_lik_pos_of_support hΘ hℋ₀ πθ hπθ_supp πη hπη_supp lik hlik_meas hlik_pos
  have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ by
    have hQ0 : Q = 0 := by rw [hQ_def, htop, ENNReal.inv_top, zero_smul]
    linarith [show Q.real A_n = 0 by simp [hQ0, measureReal_def]]
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [hQ_def, smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne_top⟩
  have hQA_ne_zero : Q A_n ≠ 0 := fun h0 ↦
    by linarith [show Q.real A_n = 0 by simp [measureReal_def, h0]]
  have h_cond_tv : tvDistHalf (marginalThetaPosterior πθ πη lik) ((Q[|A_n]).fst) ≤ δ_conc := by
    rw [marginalThetaPosterior_def, tvDistHalf_apply, Measure.fst, Measure.fst]
    have hmap_le := tvDist_map_le measurable_fst Q (Q[|A_n])
    have hcond_eq : tvDist Q (Q[|A_n]) = 2 * (1 - Q.real A_n) := by
      rw [tvDist_comm, Q.tvDist_cond_self hQA_ne_zero]
    linarith [(abs_le.mp h_conc).1]
  set D := ∫⁻ q in A_n, ENNReal.ofReal (lik q.1 q.2) ∂(πθ.prod πη)
  have hQA_eq : Q A_n = Z⁻¹ * D := by
    rw [hQ_def, smul_apply, smul_eq_mul, withDensity_apply _ hAn_meas]
  have hD_ne_zero : D ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hQA_eq; exact hQA_ne_zero hQA_eq
  have hD_ne_top : D ≠ ⊤ := ne_top_of_le_ne_top hZ_ne_top (setLIntegral_le_lintegral _ _)
  have hΘn_ball : Θ_n ⊆ Metric.closedBall θ₀ ρ :=
    (thetaConcSet_subset_closedBall Θ θ₀ hS).trans (Metric.closedBall_subset_closedBall hρ_le)
  have hΘn_U : Θ_n ⊆ U := hΘn_ball.trans hball_U
  set w : EuclideanSpace ℝ (Fin r) → ℝ≥0∞ := fun θ ↦ ∫⁻ η in H, ENNReal.ofReal (lik θ η) ∂πη
  have hw_meas : Measurable w := Measurable.lintegral_prod_right (ν := πη.restrict H)
    (ENNReal.measurable_ofReal.comp hlik_meas)
  have hD_eq : D = ∫⁻ θ in Θ_n, w θ ∂πθ := setLIntegral_prod
    (fun q ↦ ENNReal.ofReal (lik q.1 q.2)) (ENNReal.measurable_ofReal.comp hlik_meas).aemeasurable
  set Wη : ℝ≥0∞ := w θ₀
  set q_quad : EuclideanSpace ℝ (Fin r) → ℝ := fun θ ↦
    ⟪θ - θ₀, (CFC.sqrt S).toEuclideanLin g_z⟫ - (1 / 2 : ℝ) * ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫
  set err : EuclideanSpace ℝ (Fin r) → ℝ :=
    fun θ ↦ δ_rem * (1 + ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫)
  have hlik_factor : ∀ θ ∈ Θ_n, ∀ η ∈ H, lik θ η = lik θ₀ η * Real.exp (q_quad θ + R θ η) := by
    intro θ hθ η hη
    have hexp := congrArg Real.exp (h_lan θ (hU_sub (hΘn_U hθ)) η (hH_sub hη))
    rw [Real.exp_log (div_pos (hlik_pos θ (hU_sub (hΘn_U hθ)) η (hH_sub hη))
          (hlik_pos θ₀ (hU_sub hθ₀_U) η (hH_sub hη))),
      div_eq_iff (hlik_pos θ₀ (hU_sub hθ₀_U) η (hH_sub hη)).ne'] at hexp
    rw [hexp, mul_comm]
  have hw_bounds_enn : ∀ θ ∈ Θ_n, Wη * ENNReal.ofReal (Real.exp (q_quad θ - err θ)) ≤ w θ ∧
      w θ ≤ Wη * ENNReal.ofReal (Real.exp (q_quad θ + err θ)) := by
    intro θ hθ
    have hlik0_meas : Measurable (fun η : ℋ ↦ ENNReal.ofReal (lik θ₀ η)) :=
      ENNReal.measurable_ofReal.comp (hlik_meas.comp (measurable_const.prodMk measurable_id))
    refine ⟨(lintegral_mul_const _ hlik0_meas).symm.trans_le (setLIntegral_mono' hH_meas
      fun η hη ↦ ?_), (setLIntegral_mono' hH_meas fun η hη ↦ ?_).trans_eq
      (lintegral_mul_const _ hlik0_meas)⟩ <;>
    · rw [← ENNReal.ofReal_mul (hlik_nonneg θ₀ η), hlik_factor θ hθ η hη]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR_bound θ hθ η hη)).1,
          (abs_le.mp (hR_bound θ hθ η hη)).2])) (hlik_nonneg θ₀ η))
  have hWη_ne_zero : Wη ≠ 0 := fun h0 ↦ hD_ne_zero (hD_eq ▸
    (setLIntegral_eq_zero_iff' hΘn_meas hw_meas.aemeasurable).mpr
      (Eventually.of_forall fun θ hθ ↦ by
        have hup := (hw_bounds_enn θ hθ).2; rw [h0, zero_mul, le_zero_iff] at hup; exact hup))
  set A_S := (CFC.sqrt S).toEuclideanCLE (posDef_sqrt_det_ne_zero hS)
  set h_T_homeo := A_S.toHomeomorph.trans (Homeomorph.addLeft (-A_S θ₀))
  set e_T := h_T_homeo.toMeasurableEquiv
  have he_T_apply : ∀ θ, e_T θ = (-A_S θ₀) + A_S θ := fun _ ↦ rfl
  have he_T_symm : ∀ h, e_T.symm h = θ₀ + A_S.symm h := fun h ↦ by
    change A_S.symm (-(-A_S θ₀) + h) = θ₀ + A_S.symm h; simp [map_add]
  have he_T_eq : ∀ θ, e_T θ = (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀) :=
    fun θ ↦ by simp [he_T_apply, A_S, add_comm]
  have hΘn_pre : Θ_n = e_T ⁻¹' Metric.closedBall 0 R_n := by
    rw [show (e_T : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) =
        fun θ ↦ (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀) from
      funext he_T_eq]
    exact thetaConcSet_eq_preimage_closedBall hS (hball_U.trans hU_sub) hρ_le
  have hR_n_pos : 0 < R_n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS.minEigenvalue_pos)
  have hg_ind_meas : Measurable (Θ_n.indicator g) := by
    rw [show Θ_n.indicator g = Θ_n.piecewise g (0 : EuclideanSpace ℝ (Fin r) → ℝ) from
      funext fun θ ↦ by by_cases hθ : θ ∈ Θ_n <;> simp [hθ]]
    exact ContinuousOn.measurable_piecewise (hg_cont.mono hΘn_U) continuous_zero.continuousOn
      hΘn_meas
  have hπθ_Θn_eq : πθ.restrict Θ_n =
      (volume.restrict Θ_n).withDensity (fun θ ↦ ENNReal.ofReal (Θ_n.indicator g θ)) := by
    rw [show πθ.restrict Θ_n = (πθ.restrict U).restrict Θ_n by
        rw [Measure.restrict_restrict hΘn_meas, Set.inter_eq_left.mpr hΘn_U],
      hπθ_eq, restrict_withDensity hΘn_meas, Measure.restrict_restrict hΘn_meas,
      Set.inter_eq_left.mpr hΘn_U]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hΘn_meas] with θ hθ
    rw [Set.indicator_of_mem hθ]
  have hπθ_Θn_pos : 0 < πθ Θ_n := by
    set V := h_T_homeo ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R_n
    have hV_sub : V ⊆ Function.support (fun θ ↦ ENNReal.ofReal (Θ_n.indicator g θ)) ∩ Θ_n :=
      fun θ hθ ↦ by
        have hθ_Θn : θ ∈ Θ_n := (hΘn_pre ▸ Set.preimage_mono Metric.ball_subset_closedBall) hθ
        exact ⟨by rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
          Set.indicator_of_mem hθ_Θn]; exact hg_pos θ (hΘn_U hθ_Θn), hθ_Θn⟩
    rw [← Measure.restrict_apply_univ Θ_n, hπθ_Θn_eq, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (setLIntegral_pos_iff (ENNReal.measurable_ofReal.comp hg_ind_meas)).mpr
      (lt_of_lt_of_le ((Metric.isOpen_ball.preimage h_T_homeo.continuous).measure_pos volume
        ⟨θ₀, by change dist (-A_S θ₀ + A_S θ₀) 0 < R_n; simp [hR_n_pos]⟩)
        (measure_mono hV_sub))
  have hWη_ne_top : Wη ≠ ⊤ := by
    set M_lo : ℝ := R_n * ‖g_z‖ + (1 / 2 : ℝ) * R_n ^ 2 + δ_rem * (1 + R_n ^ 2)
    have hlo_all : ∀ θ ∈ Θ_n, Wη * ENNReal.ofReal (Real.exp (-M_lo)) ≤ w θ := fun θ hθ ↦ by
      have hT_norm : ‖A_S (θ - θ₀)‖ ≤ R_n := by
        have hmem : e_T θ ∈ Metric.closedBall 0 R_n := by rw [hΘn_pre] at hθ; exact hθ
        rw [Metric.mem_closedBall, dist_zero_right, he_T_eq, ← sub_eq_add_neg, ← map_sub] at hmem
        simpa [A_S] using hmem
      have hinner_gz : -(R_n * ‖g_z‖) ≤ ⟪θ - θ₀, (CFC.sqrt S).toEuclideanLin g_z⟫ := by
        rw [inner_toEuclideanLin_sqrt_eq]
        exact (abs_le.mp ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (by simpa [A_S] using hT_norm) (norm_nonneg _)))).1
      have hquad_S : ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ R_n ^ 2 := by
        rw [← inner_sqrt_toEuclideanLin_self hS]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [A_S] using hT_norm) 2
      have hquad_S_nn : 0 ≤ ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ := by
        rw [← inner_sqrt_toEuclideanLin_self hS]; positivity
      have harg_ge : -M_lo ≤ q_quad θ - err θ := by
        have h1 : err θ ≤ δ_rem * (1 + R_n ^ 2) := by dsimp only [err]; gcongr
        dsimp only [q_quad, M_lo]; linarith
      exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg_ge)) Wη).trans
        (hw_bounds_enn θ hθ).1
    have hD_ge : πθ Θ_n * (Wη * ENNReal.ofReal (Real.exp (-M_lo))) ≤ D := by
      rw [hD_eq]
      exact (show πθ Θ_n * (Wη * ENNReal.ofReal (Real.exp (-M_lo))) =
          ∫⁻ _ in Θ_n, (Wη * ENNReal.ofReal (Real.exp (-M_lo))) ∂πθ by
        rw [setLIntegral_const]; simp [mul_comm]).trans_le (setLIntegral_mono' hΘn_meas hlo_all)
    intro htop
    rw [htop, ENNReal.top_mul (by positivity), ENNReal.mul_top hπθ_Θn_pos.ne'] at hD_ge
    exact hD_ne_top (top_le_iff.mp hD_ge)
  set W₀ := Wη.toReal; have hW₀_pos : 0 < W₀ := ENNReal.toReal_pos hWη_ne_zero hWη_ne_top
  set w_real : EuclideanSpace ℝ (Fin r) → ℝ := fun θ ↦ (w θ).toReal
  have hw_real_nn : ∀ θ, 0 ≤ w_real θ := fun _ ↦ ENNReal.toReal_nonneg
  have hw_eq_ofReal_on : ∀ θ ∈ Θ_n, w θ = ENNReal.ofReal (w_real θ) := fun θ hθ ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hWη_ne_top ENNReal.ofReal_ne_top) (hw_bounds_enn θ hθ).2)).symm
  have hw_real_bounds : ∀ θ ∈ Θ_n, W₀ * Real.exp (q_quad θ - err θ) ≤ w_real θ ∧
      w_real θ ≤ W₀ * Real.exp (q_quad θ + err θ) := fun θ hθ ↦ by
    obtain ⟨hlo, hup⟩ := hw_bounds_enn θ hθ
    rw [(ENNReal.ofReal_toReal hWη_ne_top).symm, ← ENNReal.ofReal_mul hW₀_pos.le,
      hw_eq_ofReal_on θ hθ] at hlo hup
    exact ⟨(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlo,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW₀_pos.le (Real.exp_pos _).le)).mp hup⟩
  set C_scale : ℝ := g θ₀ * W₀ * Real.exp ((1 / 2 : ℝ) * ‖g_z‖ ^ 2)
  have hg_θ₀_pos : 0 < g θ₀ := hg_pos θ₀ hθ₀_U; have hC_scale_pos : 0 < C_scale := by positivity
  set B_n := Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R_n
  have hBn_meas : MeasurableSet B_n := Metric.isClosed_closedBall.measurableSet
  set u : EuclideanSpace ℝ (Fin r) → ℝ := fun h ↦
    B_n.indicator (fun h ↦ C_scale⁻¹ * (Θ_n.indicator g (e_T.symm h) * w_real (e_T.symm h))) h
  have hu_meas : Measurable u := (measurable_const.mul ((hg_ind_meas.comp e_T.symm.measurable).mul
    (hw_meas.ennreal_toReal.comp e_T.symm.measurable))).indicator hBn_meas
  have hu_nn : ∀ h, 0 ≤ u h := fun h ↦ by
    dsimp only [u]; by_cases hh : h ∈ B_n
    · have hθ : e_T.symm h ∈ Θ_n := hΘn_pre ▸ (by simpa [Set.mem_preimage] using hh)
      rw [Set.indicator_of_mem hh, Set.indicator_of_mem hθ]
      exact mul_nonneg (inv_nonneg.mpr hC_scale_pos.le)
        (mul_nonneg (hg_pos _ (hΘn_U hθ)).le (hw_real_nn _))
    · rw [Set.indicator_of_notMem hh]
  set φ_up : EuclideanSpace ℝ (Fin r) → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal (Θ_n.indicator (fun θ ↦ g θ * w_real θ) θ)
  have hQ_cond_map : ((Q[|A_n]).fst.map e_T) = (D⁻¹ * ENNReal.ofReal |(LinearMap.det
      (A_S : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)))⁻¹| *
        ENNReal.ofReal C_scale) • volume.withDensity (fun h ↦ ENNReal.ofReal (u h)) := by
    ext s hs
    have hmap_lhs : ((Q[|A_n]).fst.map e_T) s = D⁻¹ * (volume.withDensity φ_up) (e_T ⁻¹' s) := by
      have hset_eq : A_n ∩ Prod.fst ⁻¹' (⇑e_T ⁻¹' s) = (Θ_n ∩ e_T ⁻¹' s) ×ˢ H := by
        ext ⟨θ, η⟩; simp only [A_n, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]; tauto
      rw [Measure.map_apply e_T.measurable hs, Measure.fst_apply (e_T.measurable hs),
        ProbabilityTheory.cond_apply hAn_meas, hQA_eq, hset_eq,
        show Q ((Θ_n ∩ e_T ⁻¹' s) ×ˢ H) = Z⁻¹ * ∫⁻ θ in Θ_n ∩ e_T ⁻¹' s, w θ ∂πθ by
          rw [hQ_def, smul_apply, smul_eq_mul,
            withDensity_apply _ ((hΘn_meas.inter (e_T.measurable hs)).prod hH_meas),
            setLIntegral_prod (fun q ↦ ENNReal.ofReal (lik q.1 q.2))
              (ENNReal.measurable_ofReal.comp hlik_meas).aemeasurable],
        ENNReal.mul_inv (Or.inr hD_ne_top) (Or.inr hD_ne_zero), inv_inv, mul_assoc,
        mul_left_comm Z D⁻¹ _, ← mul_assoc Z Z⁻¹ _,
        ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top, one_mul]
      congr 1
      rw [show ∫⁻ θ in Θ_n ∩ e_T ⁻¹' s, w θ ∂πθ = ∫⁻ θ in e_T ⁻¹' s, w θ ∂(πθ.restrict Θ_n) by
          rw [Measure.restrict_restrict (e_T.measurable hs), Set.inter_comm],
        hπθ_Θn_eq, restrict_withDensity (e_T.measurable hs),
        lintegral_withDensity_eq_lintegral_mul _ hg_ind_meas.ennreal_ofReal hw_meas,
        Measure.restrict_restrict (e_T.measurable hs), Set.inter_comm,
        show ∫⁻ θ in Θ_n ∩ e_T ⁻¹' s, ((fun θ ↦ ENNReal.ofReal (Θ_n.indicator g θ)) * w) θ
            ∂volume = ∫⁻ θ in Θ_n ∩ e_T ⁻¹' s, φ_up θ ∂volume from
          setLIntegral_congr_fun (hΘn_meas.inter (e_T.measurable hs)) fun θ hθ ↦ by
            have hg_nn : 0 ≤ Θ_n.indicator g θ := by
              rw [Set.indicator_of_mem hθ.1]; exact (hg_pos θ (hΘn_U hθ.1)).le
            dsimp only [Pi.mul_apply, φ_up]
            rw [hw_eq_ofReal_on θ hθ.1, ← ENNReal.ofReal_mul hg_nn,
              Set.indicator_of_mem hθ.1, Set.indicator_of_mem hθ.1],
        show ∫⁻ θ in Θ_n ∩ e_T ⁻¹' s, φ_up θ ∂volume = ∫⁻ θ in e_T ⁻¹' s, φ_up θ ∂volume by
          rw [← lintegral_indicator (hΘn_meas.inter (e_T.measurable hs)),
            ← lintegral_indicator (e_T.measurable hs)]
          congr 1; ext θ
          by_cases hθ : θ ∈ Θ_n <;> by_cases hsθ : θ ∈ e_T ⁻¹' s <;> simp [φ_up, hθ, hsθ],
        ← withDensity_apply _ (e_T.measurable hs)]
    have hmap_rhs := Measure.map_affine_withDensity (volume : Measure (EuclideanSpace ℝ (Fin r)))
      A_S (-A_S θ₀) φ_up
    have hsym_apply : ∀ h, A_S.symm (h - -A_S θ₀) = e_T.symm h := fun h ↦ by
      rw [he_T_symm]; simp [sub_neg_eq_add, add_comm]
    rw [show (fun x ↦ -A_S θ₀ + A_S x) = e_T from funext fun θ ↦ (he_T_apply θ).symm] at hmap_rhs
    have h_with : (volume.withDensity φ_up).map e_T =
        ENNReal.ofReal |(LinearMap.det (A_S : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin r)))⁻¹| •
          volume.withDensity (fun h ↦ ENNReal.ofReal (C_scale * u h)) := by
      rw [hmap_rhs, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      refine withDensity_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only; rw [Pi.smul_apply, smul_eq_mul, hsym_apply h]; congr 1
      dsimp only [φ_up, u]; by_cases hh : h ∈ B_n
      · have hθ : e_T.symm h ∈ Θ_n := hΘn_pre ▸ (by simpa [Set.mem_preimage] using hh)
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hh, Set.indicator_of_mem hθ,
          ← mul_assoc, mul_inv_cancel₀ hC_scale_pos.ne', one_mul]
      · have hθ : e_T.symm h ∉ Θ_n := hΘn_pre ▸ (by simpa [Set.mem_preimage] using hh)
        rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hh, mul_zero]
    have h_with2 : volume.withDensity (fun h ↦ ENNReal.ofReal (C_scale * u h)) =
        ENNReal.ofReal C_scale • volume.withDensity (fun h ↦ ENNReal.ofReal (u h)) := by
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      exact withDensity_congr_ae (ae_of_all _ fun h ↦ by
        rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hC_scale_pos.le])
    rw [hmap_lhs, ← Measure.map_apply e_T.measurable hs, h_with, h_with2]
    simp only [smul_apply, smul_eq_mul, mul_assoc]
  set α_scale := D⁻¹ * ENNReal.ofReal |(LinearMap.det (A_S : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin r)))⁻¹| * ENNReal.ofReal C_scale
  have hprob_map : IsProbabilityMeasure ((Q[|A_n]).fst.map e_T) := ⟨by
    rw [Measure.map_apply e_T.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.fst_apply MeasurableSet.univ, ProbabilityTheory.cond_apply hAn_meas,
      Set.preimage_univ, Set.inter_univ,
      ENNReal.inv_mul_cancel hQA_ne_zero (measure_ne_top Q A_n)]⟩
  have hI_eq_one : α_scale * ∫⁻ h, ENNReal.ofReal (u h) ∂volume = 1 := by
    have hu := hprob_map.measure_univ
    rwa [hQ_cond_map, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  have hI_ne_zero : (∫⁻ h, ENNReal.ofReal (u h) ∂volume) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hI_eq_one; exact zero_ne_one hI_eq_one
  have hI_ne_top : (∫⁻ h, ENNReal.ofReal (u h) ∂volume) ≠ ⊤ := fun htop ↦ by
    have hα_ne_zero : α_scale ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hI_eq_one; exact zero_ne_one hI_eq_one
    rw [htop, ENNReal.mul_top hα_ne_zero] at hI_eq_one; exact ENNReal.top_ne_one hI_eq_one
  have hu_int : Integrable u volume := ⟨hu_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun h ↦ ‖u h‖ₑ) = fun h ↦ ENNReal.ofReal (u h) from
      funext fun h ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn h)]]
    exact lt_top_iff_ne_top.mpr hI_ne_top⟩
  have hu_int_pos : 0 < ∫ h, u h ∂volume := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nn)
    by_contra hle; push Not at hle
    rw [le_antisymm hle (integral_nonneg hu_nn), ENNReal.ofReal_zero] at h1
    exact hI_ne_zero h1.symm
  have hα_eq : α_scale = ENNReal.ofReal (∫ y, u y ∂volume)⁻¹ := by
    have h1 : α_scale * ENNReal.ofReal (∫ y, u y ∂volume) = 1 := by
      rwa [ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nn)]
    have h2 : ENNReal.ofReal (∫ y, u y ∂volume) ≠ 0 := (ENNReal.ofReal_pos.mpr hu_int_pos).ne'
    calc α_scale = (α_scale * ENNReal.ofReal (∫ y, u y ∂volume)) *
          (ENNReal.ofReal (∫ y, u y ∂volume))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel h2 ENNReal.ofReal_ne_top, mul_one]
      _ = ENNReal.ofReal (∫ y, u y ∂volume)⁻¹ := by
          rw [h1, one_mul, ENNReal.ofReal_inv_of_pos hu_int_pos]
  have hQ_cond_map_norm : ((Q[|A_n]).fst.map e_T) =
      volume.withDensity (fun h ↦ ENNReal.ofReal ((∫ y, u y ∂volume)⁻¹ * u h)) := by
    rw [hQ_cond_map, hα_eq, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    exact withDensity_congr_ae (ae_of_all _ fun h ↦ by
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hu_int_pos.le)])
  have hu_zero : ∀ h, R_n < ‖h‖ → u h = 0 := fun h hh ↦
    Set.indicator_of_notMem (by simpa [B_n, Metric.mem_closedBall, dist_zero_right] using hh) _
  have hu_bounds : ∀ h, ‖h‖ ≤ R_n →
      (1 - η_g) * Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) *
          Real.exp (-(δ_rem * (1 + ‖h‖ ^ 2))) ≤ u h ∧
        u h ≤ (1 + η_g) * Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) *
          Real.exp (δ_rem * (1 + ‖h‖ ^ 2)) := fun h hh ↦ by
    have hh_mem : h ∈ B_n := by simpa [B_n, Metric.mem_closedBall, dist_zero_right] using hh
    set θ := e_T.symm h
    have hθ_mem : θ ∈ Θ_n := by
      rw [hΘn_pre, Set.mem_preimage, e_T.apply_symm_apply]; exact hh_mem
    have hA_diff : (CFC.sqrt S).toEuclideanLin (θ - θ₀) = h := by
      have h1 : e_T θ = h := e_T.apply_symm_apply h
      rwa [he_T_eq, ← sub_eq_add_neg, ← map_sub] at h1
    have hi2 : ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ = ‖h‖ ^ 2 := by
      rw [← inner_sqrt_toEuclideanLin_self hS, hA_diff]
    have hq_eq : q_quad θ = -(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2 + (1 / 2 : ℝ) * ‖g_z‖ ^ 2 := by
      have hi1 : ⟪θ - θ₀, (CFC.sqrt S).toEuclideanLin g_z⟫ = ⟪h, g_z⟫ := by
        rw [inner_toEuclideanLin_sqrt_eq, hA_diff]
      dsimp only [q_quad]; rw [hi1, hi2, norm_sub_sq_real]; ring
    have herr_eq : err θ = δ_rem * (1 + ‖h‖ ^ 2) := by dsimp only [err]; rw [hi2]
    obtain ⟨hg_lo, hg_up⟩ := hg_var θ (hΘn_ball hθ_mem)
    obtain ⟨hw_lo, hw_up⟩ := hw_real_bounds θ hθ_mem
    have hcomb : ∀ c, Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) * Real.exp c *
        (W₀ * Real.exp ((1 / 2 : ℝ) * ‖g_z‖ ^ 2)) = W₀ * Real.exp (q_quad θ + c) := fun c ↦ by
      rw [hq_eq, mul_left_comm (Real.exp _ * Real.exp _) W₀ _, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have hw_div_lo : Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) *
          Real.exp (-(δ_rem * (1 + ‖h‖ ^ 2))) ≤
        w_real θ / (W₀ * Real.exp ((1 / 2 : ℝ) * ‖g_z‖ ^ 2)) := by
      rw [le_div_iff₀ (by positivity), hcomb, ← herr_eq, ← sub_eq_add_neg]; exact hw_lo
    have hw_div_up : w_real θ / (W₀ * Real.exp ((1 / 2 : ℝ) * ‖g_z‖ ^ 2)) ≤
        Real.exp (-(1 / 2 : ℝ) * ‖h - g_z‖ ^ 2) * Real.exp (δ_rem * (1 + ‖h‖ ^ 2)) := by
      rw [div_le_iff₀ (by positivity), hcomb, ← herr_eq]; exact hw_up
    rw [show u h = (g θ / g θ₀) * (w_real θ / (W₀ * Real.exp ((1 / 2 : ℝ) * ‖g_z‖ ^ 2))) by
      dsimp only [u, C_scale]
      rw [Set.indicator_of_mem hh_mem, Set.indicator_of_mem hθ_mem]; ring]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]; exact mul_le_mul ((le_div_iff₀ hg_θ₀_pos).mpr hg_lo) hw_div_lo
        (by positivity) (div_nonneg (hg_pos θ (hΘn_U hθ_mem)).le hg_θ₀_pos.le)
    · rw [mul_assoc]; exact mul_le_mul ((div_le_iff₀ hg_θ₀_pos).mpr hg_up) hw_div_up
        (div_nonneg (hw_real_nn θ) (by positivity)) (by linarith)
  have huv := tvDistHalf_uv_bound g_z hg_z hη_g0 hη_g1 hδ0 hδ1 hR_n_pos.le hu_meas hu_nn
    hu_int hu_int_pos hu_zero hu_bounds
  have hcond_N_tv : tvDistHalf ((Q[|A_n]).fst)
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt S)⁻¹).toEuclideanLin g_z) S⁻¹) ≤
      η_g + 12 * δ_rem * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * (Itail / Zv) +
        Real.exp ((1 / 2 : ℝ) * K ^ 2) * Real.exp (-(1 / 8 : ℝ) * R_n ^ 2) * (Itail / Zv) := by
    have hmap_tv : tvDist ((Q[|A_n]).fst)
          (ProbabilityTheory.multivariateGaussian
            (θ₀ + ((CFC.sqrt S)⁻¹).toEuclideanLin g_z) S⁻¹) =
        tvDist (((Q[|A_n]).fst).map e_T) (ProbabilityTheory.multivariateGaussian g_z 1) := by
      rw [← map_affine_multivariateGaussian_sqrt hS θ₀ g_z,
        ← show (e_T : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) =
          fun θ ↦ (CFC.sqrt S).toEuclideanLin θ + (-(CFC.sqrt S).toEuclideanLin θ₀) from
          funext he_T_eq,
        tvDist_map_eq_of_measurableEquiv e_T]
    rw [tvDistHalf_apply]; dsimp only [Zv, Itail]
    rw [hmap_tv, hQ_cond_map_norm, ← tvDistHalf_apply]; exact huv
  have htri := tvDist_triangle (marginalThetaPosterior πθ πη lik) ((Q[|A_n]).fst)
    (ProbabilityTheory.multivariateGaussian (θ₀ + ((CFC.sqrt S)⁻¹).toEuclideanLin g_z) S⁻¹)
  rw [tvDistHalf_apply] at h_cond_tv hcond_N_tv ⊢; linarith

/-! ### General Semiparametric Bernstein–von Mises Theorems -/

/-- Under `IsThetaPriorAssump πθ θ₀`, the prior `πθ` admits an open neighborhood `U` of `θ₀`
(`U ⊆ Set.univ`) on which `πθ.restrict U` has a continuous, strictly positive Lebesgue density. -/
theorem IsThetaPriorAssump.exists_open_withDensity {r : ℕ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hπ : IsThetaPriorAssump πθ θ₀) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin r))) (g : EuclideanSpace ℝ (Fin r) → ℝ),
      IsOpen U ∧ θ₀ ∈ U ∧ U ⊆ Set.univ ∧ ContinuousOn g U ∧ (∀ θ ∈ U, 0 < g θ) ∧
        πθ.restrict U = (volume.restrict U).withDensity (fun θ ↦ ENNReal.ofReal (g θ)) := by
  rw [isThetaPriorAssump_def] at hπ
  rcases hπ with ⟨_, _, g, _, U, _, _, _, hπθ_eq, hU_open, hθ₀_U, hg_cont, hg_pos⟩
  refine ⟨U, g, hU_open, hθ₀_U, Set.subset_univ U, hg_cont, hg_pos, ?_⟩
  rw [hπθ_eq, restrict_withDensity hU_open.measurableSet]

/-- General semiparametric Bernstein–von Mises theorem (`th:bvmMultiGeneral` +
`rem_BvM_misspecified`, `BvM.tex` L620–685) in misspecified form using the non-totalized
existential LAN remainder convergence event. -/
theorem tendsto_tvDistHalf_marginalThetaPosterior_misspecified_of_exists
    {r : ℕ} [NeZero r] {𝓧 : ℕ → Type*} [∀ n, MeasurableSpace (𝓧 n)]
    {ℋ : Type*} [MeasurableSpace ℋ] (P₀ : (n : ℕ) → Measure (𝓧 n))
    [∀ n, IsProbabilityMeasure (P₀ n)] {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ)
    {ℋ₀ : Set ℋ} (hℋ₀ : MeasurableSet ℋ₀) (θ₀ : EuclideanSpace ℝ (Fin r))
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ] (hπθ_supp : πθ Θᶜ = 0)
    (πη : Measure ℋ) [IsProbabilityMeasure πη] (hπη_supp : πη ℋ₀ᶜ = 0)
    (lik : (n : ℕ) → EuclideanSpace ℝ (Fin r) → ℋ → 𝓧 n → ℝ)
    (hlik_meas : ∀ n z, Measurable (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦ lik n q.1 q.2 z))
    (hlik_nonneg : ∀ n θ η z, 0 ≤ lik n θ η z)
    (hlik_pos : ∀ n z, ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, 0 < lik n θ η z)
    (H : (n : ℕ) → Set ℋ) (hH_meas : ∀ n, MeasurableSet (H n)) (hH_sub : ∀ n, H n ⊆ ℋ₀)
    (S : (n : ℕ) → Matrix (Fin r) (Fin r) ℝ) (hS : ∀ n, (S n).PosDef)
    (hS_min : Tendsto (fun n ↦ (hS n).isHermitian.minEigenvalue) atTop atTop)
    (G : (n : ℕ) → 𝓧 n → EuclideanSpace ℝ (Fin r)) (hG_meas : ∀ n, Measurable (G n))
    (hG_tight : IsTightMeasureSet (Set.range fun n : ℕ ↦ (P₀ n).map (G n)))
    (R : (n : ℕ) → 𝓧 n → EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (h_prior : ∃ (U : Set (EuclideanSpace ℝ (Fin r))) (g : EuclideanSpace ℝ (Fin r) → ℝ),
      IsOpen U ∧ θ₀ ∈ U ∧ U ⊆ Θ ∧ ContinuousOn g U ∧ (∀ θ ∈ U, 0 < g θ) ∧
        πθ.restrict U = (volume.restrict U).withDensity (fun θ ↦ ENNReal.ofReal (g θ)))
    (h_lan : ∀ n z, ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, Real.log (lik n θ η z / lik n θ₀ η z) =
      ⟪θ - θ₀, (CFC.sqrt (S n)).toEuclideanLin (G n z)⟫ -
        (1 / 2 : ℝ) * ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫ + R n z θ η)
    (hR_conv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (P₀ n).real
      {z | ∃ θ ∈ thetaConcSet Θ θ₀ (S n) (hS n).isHermitian, ∃ η ∈ H n,
        δ < |R n z θ η| / (1 + ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫)}) atTop (𝓝 0))
    (h_conc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
      (P₀ n).real {z | δ ≤ |(densityPosterior (πθ.prod πη) (fun q ↦ lik n q.1 q.2 z)).real
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n) - 1|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P₀ n).real {z | ε ≤ tvDistHalf
      (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹)}) atTop (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_atTop]; intro γ hγ
  rcases h_prior with ⟨U, g, hU_open, hθ₀_U, hU_sub, hg_cont, hg_pos, hπθ_eq⟩
  have hg_θ₀_pos := hg_pos θ₀ hθ₀_U
  set η_g := min (1 / 2) (ε / 5)
  have hη_g_pos : 0 < η_g := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hU_open θ₀ hθ₀_U
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_var⟩ := Metric.continuousAt_iff.mp
    ((hg_cont θ₀ hθ₀_U).continuousAt (hU_open.mem_nhds hθ₀_U))
    (η_g * g θ₀) (mul_pos hη_g_pos hg_θ₀_pos)
  set ρ := min (ρ₁ / 2) (ρ₂ / 2); have hρ_pos : 0 < ρ := by positivity
  have hball_U : Metric.closedBall θ₀ ρ ⊆ U := fun θ hθ ↦ hρ₁_sub (by
    rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hθ, min_le_left (ρ₁ / 2) (ρ₂ / 2)])
  have hg_var : ∀ θ ∈ Metric.closedBall θ₀ ρ,
      (1 - η_g) * g θ₀ ≤ g θ ∧ g θ ≤ (1 + η_g) * g θ₀ := fun θ hθ ↦ by
    have hdiff :=
      hρ₂_var (by linarith [Metric.mem_closedBall.mp hθ, min_le_right (ρ₁ / 2) (ρ₂ / 2)])
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff; constructor <;> linarith
  have hγ4_pos : (0 : ℝ) < γ / 4 := by positivity
  rcases MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      hG_tight (ENNReal.ofReal (γ / 4)) (ENNReal.ofReal_pos.mpr hγ4_pos) with
    ⟨K_comp, hK_comp, hK_bound⟩
  obtain ⟨K, _, hK_sub⟩ :=
    hK_comp.isBounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin r))
  set Zv : ℝ := (2 * Real.pi) ^ ((r : ℝ) / 2)
  set Itail : ℝ := ∫ h : EuclideanSpace ℝ (Fin r), Real.exp (-(1 / 8 : ℝ) * ‖h‖ ^ 2) ∂volume
  have hZv_pos : 0 < Zv := by positivity
  have hItail_pos : 0 < Itail := by
    simpa only [sub_zero] using
      (exp_neg_mul_norm_sq_integrable_and_integral r 0 (by norm_num : (0 : ℝ) < 1 / 8)).2.1
  set c_rem : ℝ := 12 * Real.exp ((3 / 2 : ℝ) * K ^ 2 + 1 / 8) * (Itail / Zv)
  have hc_rem_pos : 0 < c_rem := by positivity
  set δ_rem := min (1 / 8) (ε / (5 * c_rem))
  have hδ_rem_pos : 0 < δ_rem := lt_min (by norm_num) (by positivity)
  have hδ_rem_eps : δ_rem * c_rem ≤ ε / 5 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hc_rem_pos.le).trans_eq
      (by field_simp [hc_rem_pos.ne'])
  set δ_conc := min (1 / 4) (ε / 5)
  have hδ_conc_pos : 0 < δ_conc := lt_min (by norm_num) (by positivity)
  have hsqrt_min : Tendsto (fun n : ℕ ↦ Real.sqrt (hS n).isHermitian.minEigenvalue) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hS_min (max 0 b ^ 2)
      exact ⟨N, fun n hn ↦ (le_max_right 0 b).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
  have hR_tail_tendsto : Tendsto (fun n : ℕ ↦ Real.exp ((1 / 2 : ℝ) * K ^ 2) *
      Real.exp (-(1 / 8 : ℝ) * (Real.sqrt (Real.sqrt (hS n).isHermitian.minEigenvalue)) ^ 2) *
      (Itail / Zv)) atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp
        (-(1 / 8 : ℝ) * (Real.sqrt (Real.sqrt (hS n).isHermitian.minEigenvalue)) ^ 2))
        atTop (𝓝 0) := by
      simp_rw [fun n ↦ Real.sq_sqrt (Real.sqrt_nonneg (hS n).isHermitian.minEigenvalue)]
      refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atTop_atBot.mpr fun b ↦ ?_)
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hsqrt_min (-8 * b)
      exact ⟨N, fun n hn ↦ by linarith [hN n hn]⟩
    simpa [mul_zero, zero_mul] using (tendsto_const_nhds.mul hexp_tend).mul tendsto_const_nhds
  have hρ_tendsto : Tendsto (fun n : ℕ ↦
      Real.sqrt ((Real.sqrt (hS n).isHermitian.minEigenvalue)⁻¹)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using (tendsto_inv_atTop_zero.comp hsqrt_min).sqrt
  obtain ⟨N_ρ, hN_ρ⟩ := (Metric.tendsto_atTop.mp hρ_tendsto) ρ hρ_pos
  obtain ⟨N_tail, hN_tail⟩ := (Metric.tendsto_atTop.mp hR_tail_tendsto) (ε / 5) (by positivity)
  obtain ⟨N_rem, hN_rem⟩ := (Metric.tendsto_atTop.mp (hR_conv δ_rem hδ_rem_pos)) (γ / 4) hγ4_pos
  obtain ⟨N_conc, hN_conc⟩ :=
    (Metric.tendsto_atTop.mp (h_conc δ_conc hδ_conc_pos)) (γ / 4) hγ4_pos
  refine ⟨max (max N_ρ N_tail) (max N_rem N_conc), fun n hn ↦ ?_⟩
  have hρ_le : Real.sqrt ((Real.sqrt (hS n).isHermitian.minEigenvalue)⁻¹) ≤ ρ := by
    have hd := hN_ρ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd; exact hd.le
  have hbad_sub : {z | ε ≤ tvDistHalf (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹)} ⊆
      {z | K < ‖G n z‖} ∪ {z | ∃ θ ∈ thetaConcSet Θ θ₀ (S n) (hS n).isHermitian,
        ∃ η ∈ H n, δ_rem < |R n z θ η| / (1 + ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫)} ∪
      {z | δ_conc ≤ |(densityPosterior (πθ.prod πη) (fun q ↦ lik n q.1 q.2 z)).real
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n) - 1|} := by
    intro z hz; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_exists,
      not_and] at hnot
    have hR_z : ∀ θ ∈ thetaConcSet Θ θ₀ (S n) (hS n).isHermitian, ∀ η ∈ H n,
        |R n z θ η| ≤ δ_rem * (1 + ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫) := fun θ hθ η hη ↦ by
      have hnn : 0 ≤ ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫ := by
        rw [← inner_sqrt_toEuclideanLin_self (hS n)]; positivity
      exact (div_le_iff₀ (by linarith)).mp (hnot.1.2 θ hθ η hη)
    have hbound : tvDistHalf (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
        (ProbabilityTheory.multivariateGaussian
          (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹) ≤
        δ_conc + η_g + δ_rem * c_rem + Real.exp ((1 / 2 : ℝ) * K ^ 2) *
          Real.exp (-(1 / 8 : ℝ) * (Real.sqrt (Real.sqrt (hS n).isHermitian.minEigenvalue)) ^ 2) *
          (Itail / Zv) := by
      have hb := tvDistHalf_marginalThetaPosterior_le_of_good hΘ hℋ₀ θ₀ πθ hπθ_supp πη
        hπη_supp (fun θ η ↦ lik n θ η z) (hlik_meas n z) (fun θ η ↦ hlik_nonneg n θ η z)
        (hlik_pos n z) (hH_meas n) (hH_sub n) (hS n) (G n z) (R n z) hθ₀_U hU_sub hg_cont
        hg_pos hπθ_eq (h_lan n z) hnot.1.1 hball_U hρ_le hg_var hη_g_pos.le (min_le_left _ _)
        hδ_rem_pos.le (min_le_left _ _) hR_z hnot.2.le (lt_of_le_of_lt (min_le_left _ _)
          (by norm_num))
      dsimp only at hb; convert hb using 1; dsimp only [c_rem]; ring
    have h4 : Real.exp ((1 / 2 : ℝ) * K ^ 2) *
        Real.exp (-(1 / 8 : ℝ) * (Real.sqrt (Real.sqrt (hS n).isHermitian.minEigenvalue)) ^ 2) *
        (Itail / Zv) < ε / 5 := by
      have hd := hN_tail n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hge : ε ≤ _ := hz
    linarith [min_le_right (1 / 4 : ℝ) (ε / 5), min_le_right (1 / 2 : ℝ) (ε / 5)]
  have hP_G : (P₀ n).real {z | K < ‖G n z‖} ≤ γ / 4 := by
    have hsub1 : {z | K < ‖G n z‖} ⊆ G n ⁻¹' K_compᶜ := fun z hz hmem ↦
      not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hmem) hz
    have hle : (P₀ n) {z | K < ‖G n z‖} ≤ ENNReal.ofReal (γ / 4) :=
      (measure_mono hsub1).trans ((Measure.map_apply (hG_meas n)
        hK_comp.measurableSet.compl).symm ▸ hK_bound ((P₀ n).map (G n)) ⟨n, rfl⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal hγ4_pos.le)
  have hP_rem : (P₀ n).real {z | ∃ θ ∈ thetaConcSet Θ θ₀ (S n) (hS n).isHermitian,
      ∃ η ∈ H n, δ_rem < |R n z θ η| / (1 + ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫)} <
      γ / 4 := by
    have hd := hN_rem n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have hP_conc : (P₀ n).real {z | δ_conc ≤ |(densityPosterior (πθ.prod πη)
      (fun q ↦ lik n q.1 q.2 z)).real
      (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n) - 1|} < γ / 4 := by
    have hd := hN_conc n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have hP_bad : (P₀ n).real {z | ε ≤ tvDistHalf
      (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹)} < γ :=
    calc _ ≤ (P₀ n).real (_ ∪ _) := measureReal_mono hbad_sub (measure_ne_top (P₀ n) _)
      _ ≤ _ + _ := measureReal_union_le _ _
      _ ≤ _ + _ + _ := add_le_add (measureReal_union_le _ _) le_rfl
      _ < γ := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hP_bad

/-- General semiparametric Bernstein–von Mises theorem under potentially misspecified working
likelihoods (`rem_BvM_misspecified`, `BvM.tex` L681–685) using `lanRemSup` with explicit pointwise
`BddAbove` guard preventing Mathlib `sSup` default values on unbounded remainder sets. -/
theorem tendsto_tvDistHalf_marginalThetaPosterior_misspecified
    {r : ℕ} [NeZero r] {𝓧 : ℕ → Type*} [∀ n, MeasurableSpace (𝓧 n)]
    {ℋ : Type*} [MeasurableSpace ℋ] (P₀ : (n : ℕ) → Measure (𝓧 n))
    [∀ n, IsProbabilityMeasure (P₀ n)] {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ)
    {ℋ₀ : Set ℋ} (hℋ₀ : MeasurableSet ℋ₀) (θ₀ : EuclideanSpace ℝ (Fin r))
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ] (hπθ_supp : πθ Θᶜ = 0)
    (πη : Measure ℋ) [IsProbabilityMeasure πη] (hπη_supp : πη ℋ₀ᶜ = 0)
    (lik : (n : ℕ) → EuclideanSpace ℝ (Fin r) → ℋ → 𝓧 n → ℝ)
    (hlik_meas : ∀ n z, Measurable (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦ lik n q.1 q.2 z))
    (hlik_nonneg : ∀ n θ η z, 0 ≤ lik n θ η z)
    (hlik_pos : ∀ n z, ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, 0 < lik n θ η z)
    (H : (n : ℕ) → Set ℋ) (hH_meas : ∀ n, MeasurableSet (H n)) (hH_sub : ∀ n, H n ⊆ ℋ₀)
    (S : (n : ℕ) → Matrix (Fin r) (Fin r) ℝ) (hS : ∀ n, (S n).PosDef)
    (hS_min : Tendsto (fun n ↦ (hS n).isHermitian.minEigenvalue) atTop atTop)
    (G : (n : ℕ) → 𝓧 n → EuclideanSpace ℝ (Fin r)) (hG_meas : ∀ n, Measurable (G n))
    (hG_tight : IsTightMeasureSet (Set.range fun n : ℕ ↦ (P₀ n).map (G n)))
    (R : (n : ℕ) → 𝓧 n → EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (h_prior : ∃ (U : Set (EuclideanSpace ℝ (Fin r))) (g : EuclideanSpace ℝ (Fin r) → ℝ),
      IsOpen U ∧ θ₀ ∈ U ∧ U ⊆ Θ ∧ ContinuousOn g U ∧ (∀ θ ∈ U, 0 < g θ) ∧
        πθ.restrict U = (volume.restrict U).withDensity (fun θ ↦ ENNReal.ofReal (g θ)))
    (h_lan : ∀ n z, ∀ θ ∈ Θ, ∀ η ∈ ℋ₀, Real.log (lik n θ η z / lik n θ₀ η z) =
      ⟪θ - θ₀, (CFC.sqrt (S n)).toEuclideanLin (G n z)⟫ -
        (1 / 2 : ℝ) * ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫ + R n z θ η)
    (hR_bdd : ∀ n z, BddAbove ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
      |R n z q.1 q.2| / (1 + ⟪q.1 - θ₀, (S n).toEuclideanLin (q.1 - θ₀)⟫)) ''
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n)))
    (hR_conv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
        (P₀ n).real {z | δ ≤ lanRemSup Θ θ₀ (S n) (hS n).isHermitian (H n) (R n) z})
      atTop (𝓝 0))
    (h_conc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
      (P₀ n).real {z | δ ≤ |(densityPosterior (πθ.prod πη) (fun q ↦ lik n q.1 q.2 z)).real
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n) - 1|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P₀ n).real {z | ε ≤ tvDistHalf
      (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹)}) atTop (𝓝 0) :=
  tendsto_tvDistHalf_marginalThetaPosterior_misspecified_of_exists P₀ hΘ hℋ₀ θ₀ πθ
    hπθ_supp πη hπη_supp lik hlik_meas hlik_nonneg hlik_pos H hH_meas hH_sub S hS hS_min G
    hG_meas hG_tight R h_prior h_lan (fun δ hδ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hR_conv δ hδ) (fun _ ↦ measureReal_nonneg) fun n ↦
        (measureReal_mono (fun z ↦ by
            rintro ⟨θ, hθ, η, hη, hlt⟩; exact ⟨θ, hθ, η, hη, hlt.le⟩)
          (measure_ne_top (P₀ n) _)).trans
          (measureReal_exists_le_lanRemSup (P₀ n) Θ θ₀ (S n) (hS n).isHermitian (H n) (R n)
            (hR_bdd n) δ)) h_conc

/-- Well-specified General Semiparametric Bernstein–von Mises Theorem (`th:bvmMultiGeneral`,
`BvM.tex` L620–679): specialization of `tendsto_tvDistHalf_marginalThetaPosterior_misspecified`
to Lebesgue likelihood densities `p^n(· | θ, η)` on `ℝ^n` with true data law
`P₀^n = volume.withDensity (ofReal ∘ p^n(· | θ₀, η₀))`. -/
theorem tendsto_tvDistHalf_marginalThetaPosterior
    {r : ℕ} [NeZero r] {ℋ : Type*} [MeasurableSpace ℋ]
    {Θ : Set (EuclideanSpace ℝ (Fin r))} (hΘ : MeasurableSet Θ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (η₀ : ℋ) (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ]
    (hπθ_supp : πθ Θᶜ = 0) (πη : Measure ℋ) [IsProbabilityMeasure πη]
    (lik : (n : ℕ) → EuclideanSpace ℝ (Fin r) → ℋ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hlik_meas : ∀ n z, Measurable (fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦ lik n q.1 q.2 z))
    (hlik_nonneg : ∀ n θ η z, 0 ≤ lik n θ η z)
    (hlik_pos : ∀ n z, ∀ θ ∈ Θ, ∀ η : ℋ, 0 < lik n θ η z)
    (P₀ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n)))
    (hP₀_def : ∀ n, P₀ n = volume.withDensity (fun z ↦ ENNReal.ofReal (lik n θ₀ η₀ z)))
    [∀ n, IsProbabilityMeasure (P₀ n)] (H : (n : ℕ) → Set ℋ)
    (hH_meas : ∀ n, MeasurableSet (H n)) (S : (n : ℕ) → Matrix (Fin r) (Fin r) ℝ)
    (hS : ∀ n, (S n).PosDef)
    (hS_min : Tendsto (fun n ↦ (hS n).isHermitian.minEigenvalue) atTop atTop)
    (G : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (hG_meas : ∀ n, Measurable (G n))
    (hG_tight : IsTightMeasureSet (Set.range fun n : ℕ ↦ (P₀ n).map (G n)))
    (R : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → ℋ → ℝ)
    (h_prior : ∃ (U : Set (EuclideanSpace ℝ (Fin r))) (g : EuclideanSpace ℝ (Fin r) → ℝ),
      IsOpen U ∧ θ₀ ∈ U ∧ U ⊆ Θ ∧ ContinuousOn g U ∧ (∀ θ ∈ U, 0 < g θ) ∧
        πθ.restrict U = (volume.restrict U).withDensity (fun θ ↦ ENNReal.ofReal (g θ)))
    (h_lan : ∀ n z, ∀ θ ∈ Θ, ∀ η : ℋ, Real.log (lik n θ η z / lik n θ₀ η z) =
      ⟪θ - θ₀, (CFC.sqrt (S n)).toEuclideanLin (G n z)⟫ -
        (1 / 2 : ℝ) * ⟪θ - θ₀, (S n).toEuclideanLin (θ - θ₀)⟫ + R n z θ η)
    (hR_bdd : ∀ n z, BddAbove ((fun q : EuclideanSpace ℝ (Fin r) × ℋ ↦
      |R n z q.1 q.2| / (1 + ⟪q.1 - θ₀, (S n).toEuclideanLin (q.1 - θ₀)⟫)) ''
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n)))
    (hR_conv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
        (P₀ n).real {z | δ ≤ lanRemSup Θ θ₀ (S n) (hS n).isHermitian (H n) (R n) z})
      atTop (𝓝 0))
    (h_conc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
      (P₀ n).real {z | δ ≤ |(densityPosterior (πθ.prod πη) (fun q ↦ lik n q.1 q.2 z)).real
        (thetaConcSet Θ θ₀ (S n) (hS n).isHermitian ×ˢ H n) - 1|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P₀ n).real {z | ε ≤ tvDistHalf
      (marginalThetaPosterior πθ πη (fun θ η ↦ lik n θ η z))
      (ProbabilityTheory.multivariateGaussian
        (θ₀ + ((CFC.sqrt (S n))⁻¹).toEuclideanLin (G n z)) (S n)⁻¹)}) atTop (𝓝 0) := by
  let P₀' : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun n ↦ volume.withDensity (fun z ↦ ENNReal.ofReal (lik n θ₀ η₀ z))
  have hP₀_eq : P₀ = P₀' := funext hP₀_def
  let _ : ∀ n, IsProbabilityMeasure (P₀' n) := fun n ↦ by
    dsimp only [P₀']; rw [← hP₀_def n]; infer_instance
  rw [hP₀_eq] at hG_tight hR_conv h_conc ⊢
  exact tendsto_tvDistHalf_marginalThetaPosterior_misspecified P₀' hΘ MeasurableSet.univ θ₀ πθ
    hπθ_supp πη (by simp) lik hlik_meas hlik_nonneg (fun n z θ hθ η _ ↦ hlik_pos n z θ hθ η)
    H hH_meas (fun _ ↦ Set.subset_univ _) S hS hS_min G hG_meas hG_tight R h_prior
    (fun n z θ hθ η _ ↦ h_lan n z θ hθ η) hR_bdd hR_conv h_conc

end Papers.arxiv_2409_16207
