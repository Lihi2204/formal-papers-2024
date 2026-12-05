module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.SimulationModels
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Simulation Models (`l:sim1`, `l:sim2`) and Orthogonal `χ = 1` Example (`eq:XY_1`)

Formalizes the remaining simulation models and analytical extremal-correlation examples of
`arXiv:2405.17318` (under standard Lean axioms):

1. Discrete-direction regular-variation lifting
   (`isRegularlyVaryingAlong_smul_discrete_of_indepFun`).
2. Lemma `l:sim1` (`eq:XY`, `eq:cnu`, `eq:sxy`–`eq:sy`, `ecc.tex:642-657, 1352-1434`) and a
   concrete `L^2([0, 1])` witness using `sinBasisLp`, `symmParetoMeasure`, and `gaussianReal`.
3. Lemma `l:sim2` (`ecc.tex:1446-1495`) with random Bernoulli weights (`0 < p_A, p_B ≤ 1`),
   establishing the exact corrected extremal variances and covariance and `ρ_XY = √(p_A p_B)`.
4. Orthogonal extreme-norm example (`eq:XY_1`, `ecc.tex:1752-1757`), proving `σ_XY = 0` and
   `ρ_XY = 0` while `χ(q) → 1` and `χ̄(q) → 1` as `q → 1⁻`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise InnerProductSpace
  RealInnerProductSpace Topology

namespace Papers.arxiv_2405_17318

/-! ### 1. Discrete-direction regular variation -/

section DiscreteRV

private lemma isProbabilityMeasure_map_of_ae {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, preimage_univ, measure_univ]⟩

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Q : Measure Ω'}
    {φ : Ω → Ω'} (hmp : MeasurePreserving φ P Q) {f : Ω' → α} {g : Ω' → β} (hf : Measurable f)
    (hg : Measurable g) (h : IndepFun f g Q) : IndepFun (f ∘ φ) (g ∘ φ) P :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    rw [preimage_comp, preimage_comp, ← preimage_inter,
      hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
      hmp.measure_preimage (hf hs).nullMeasurableSet,
      hmp.measure_preimage (hg ht).nullMeasurableSet,
      indepFun_iff_measure_inter_preimage_eq_mul.mp h s t hs ht]

private lemma integral_scaledTailMeasure_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {X : Ω → E} (hX : AEMeasurable X P) (n : ℕ) (b : ℝ) (f : E →ᵇ ℝ) (hf0 : VanishesNearZero f) :
    ∫ x, f x ∂(scaledTailMeasure P X (n : ℝ≥0∞) b) = (n : ℝ) * ∫ ω, f (b⁻¹ • X ω) ∂P := by
  obtain ⟨r, hr, hfr⟩ := hf0; rw [scaledTailMeasure_def, integral_smul_measure,
    ENNReal.toReal_natCast]; congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ (not_not.mp hx).symm ▸
    hfr 0 (by simpa using hr)).trans (integral_map (hX.const_smul b⁻¹)
      f.continuous.aestronglyMeasurable)

private lemma memLp_smul_const {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} {p : ℝ≥0∞} {f : Ω → ℝ} (hf : MemLp f p P) (v : H) :
    MemLp (fun ω ↦ f ω • v) p P := (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hf

private lemma memLp_prodMk {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} {p : ℝ≥0∞} {X Y : Ω → H} (hX : MemLp X p P)
    (hY : MemLp Y p P) : MemLp (fun ω ↦ (X ω, Y ω)) p P :=
  (show (fun ω ↦ (X ω, Y ω)) = ContinuousLinearMap.inl ℝ H H ∘ X +
      ContinuousLinearMap.inr ℝ H H ∘ Y from funext fun _ ↦ by simp) ▸
    ((ContinuousLinearMap.inl ℝ H H).comp_memLp' hX).add
      ((ContinuousLinearMap.inr ℝ H H).comp_memLp' hY)

private lemma normalize_polarLimitMeasure_rv {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {Y : Ω → E} {α w₀ csum : ℝ} (hα : 0 < α) (hw₀ : 0 < w₀) (hcsum : 0 ≤ csum)
    {Γ : Measure (Metric.sphere (0 : E) 1)} [IsProbabilityMeasure Γ]
    (h : IsRegularlyVaryingAlong P Y α (fun n : ℕ ↦ (csum * (n : ℝ)) ^ α⁻¹)
      (polarLimitMeasure α w₀ Γ)) :
    IsRegularlyVaryingAlong P Y α (fun n : ℕ ↦ (w₀ * csum * (n : ℝ)) ^ α⁻¹)
      (polarLimitMeasure α 1 Γ) := by
  have hnorm := h.normalize.1
  rw [Measure.real, polarLimitMeasure_norm_gt_one hα hw₀.le _, ENNReal.toReal_ofReal hw₀.le,
    smul_polarLimitMeasure (inv_pos.mpr hw₀).le, inv_mul_cancel₀ hw₀.ne'] at hnorm
  rwa [show (fun n : ℕ ↦ w₀ ^ α⁻¹ * (csum * (n : ℝ)) ^ α⁻¹) = fun n : ℕ ↦
    (w₀ * csum * (n : ℝ)) ^ α⁻¹ from funext fun n ↦ by
      rw [← Real.mul_rpow hw₀.le (by positivity), mul_assoc]] at hnorm

private lemma memLp_gaussian_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℝ} (α : ℝ) (hlaw : HasLaw N (gaussianReal 0 (1 / 2)) P) :
    MemLp N (ENNReal.ofReal (α + 1)) P :=
  let _ : IsGaussian (gaussianReal 0 (1 / 2)) := isGaussian_gaussianReal 0 (1 / 2)
  hlaw.hasGaussianLaw.memLp ENNReal.ofReal_ne_top

private lemma hasLaw_pi_snd_snd {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μA : Measure A) (μB : Measure B) {k : ℕ} (ν : Fin k → Measure C)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [∀ j, IsProbabilityMeasure (ν j)]
    (j : Fin k) :
    HasLaw (fun ω : A × B × (Fin k → C) ↦ ω.2.2 j) (ν j) (μA.prod (μB.prod (Measure.pi ν))) :=
  ⟨((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).aemeasurable,
    ((measurePreserving_eval _ j).comp (measurePreserving_snd.comp measurePreserving_snd)).map_eq⟩

/-- Lifting scalar regular variation by an independent discrete random vector `D` taking finitely
many nonzero values in `s` (plus possibly `0`). -/
theorem isRegularlyVaryingAlong_smul_discrete_of_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {D : Ω → E}
    (hZ_ae : AEMeasurable Z P) (hD_ae : AEMeasurable D P) (hIndep : IndepFun Z D P)
    {α : ℝ} {b : ℕ → ℝ} {μZ : Measure ℝ} (hZ : IsRegularlyVaryingAlong P Z α b μZ)
    (s : Finset E) (hs0 : ∀ c ∈ s, c ≠ 0) (hDs : ∀ ω, D ω = 0 ∨ D ω ∈ s)
    (hne : ∃ c ∈ s, P {ω | D ω = c} ≠ 0) :
    IsRegularlyVaryingAlong P (fun ω ↦ Z ω • D ω) α b
      (∑ c ∈ s, ENNReal.ofReal (P.real {ω | D ω = c}) • (μZ.map fun t : ℝ ↦ t • c)) := by
  classical
  let μc (c : E) := ENNReal.ofReal (P.real {ω | D ω = c}) • (μZ.map fun t : ℝ ↦ t • c)
  let μ : Measure E := ∑ c ∈ s, μc c
  have hc_rv (c : E) (hc : c ∈ s) := isRegularlyVaryingAlong_smul_const hZ (hs0 c hc)
  have hμc_fin (c : E) (hc : c ∈ s) : IsFiniteAwayFromZero (μc c) :=
    (hc_rv c hc).isFiniteAwayFromZero_limit.smul ENNReal.ofReal_ne_top
  have hμ_fin : IsFiniteAwayFromZero μ := Finset.sum_induction _ _ (fun _ _ a b ↦ a.add b)
    ⟨by simp, fun _ _ ↦ by simp⟩ hμc_fin
  have hμ_hom : IsHomogeneousAwayFromZero μ α := isHomogeneousAwayFromZero_iff.mpr
    fun t ht A hA h0A ↦ by
      rw [measure_finsetSum_apply, measure_finsetSum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c hc ↦
        ((hc_rv c hc).isHomogeneousAwayFromZero_limit.smul _).measure_smul_set ht hA h0A
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hcs, hcP⟩ := hne
    have hgt1 := (hc_rv c hcs).isHomogeneousAwayFromZero_limit.measure_gt_one_pos
      (hc_rv c hcs).limit_ne_zero (hc_rv c hcs).isFiniteAwayFromZero_limit
    have ht0 := Finset.sum_eq_zero_iff.mp
      ((measure_finsetSum_apply _ _ _).symm.trans (by simp [h0] : μ {x | 1 < ‖x‖} = 0)) c hcs
    simp only [μc, smul_apply, smul_eq_mul, mul_eq_zero] at ht0
    exact ht0.elim (ENNReal.ofReal_pos.mpr
      (ENNReal.toReal_pos hcP (measure_ne_top P _))).ne' hgt1.ne'
  refine isRegularlyVaryingAlong_iff.mpr ⟨hZ.alpha_pos, hμ_ne, hμ_fin, hμ_hom, hZ.tendsto_scale,
    hμ_fin, Eventually.of_forall fun n ↦
      isFiniteAwayFromZero_scaledTailMeasure P _ (ENNReal.natCast_ne_top n) (b n), fun f hf0 ↦ ?_⟩
  rw [integral_finsetSum_measure s fun c hc ↦
    hf0.integrable_of_isFiniteAwayFromZero (hμc_fin c hc)]
  simp_rw [μc, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal measureReal_nonneg]
  refine (tendsto_finsetSum s fun c hc ↦
    ((hc_rv c hc).tendstoM0.tendsto_integral_of_vanishesNearZero f.continuous f.isBounded_range
      hf0).const_mul _).congr fun n ↦ Eq.symm ?_
  rw [integral_scaledTailMeasure_eq (X := fun ω ↦ Z ω • D ω) (hZ_ae.smul hD_ae) n (b n) f hf0]
  let ind (c x : E) : ℝ := ({c} : Set E).indicator (fun _ ↦ (1 : ℝ)) x
  have hsplit : (fun ω ↦ f ((b n)⁻¹ • (Z ω • D ω))) =
      fun ω ↦ ∑ c ∈ s, ind c (D ω) * f ((b n)⁻¹ • (Z ω • c)) := by
    obtain ⟨r, hr, hfr⟩ := hf0; ext ω; rcases hDs ω with h0 | hm
    · rw [h0, smul_zero, smul_zero, hfr 0 (by simpa using hr)]
      exact (Finset.sum_eq_zero fun c hc ↦ by simp [ind, (hs0 c hc).symm]).symm
    · rw [Finset.sum_eq_single (D ω) (fun c _ h ↦ by simp [ind, h.symm]) (fun h ↦ absurd hm h)]
      simp [ind]
  have hm1 (c : E) : AEStronglyMeasurable (ind c) (P.map D) :=
    (measurable_const.indicator (measurableSet_singleton c)).aestronglyMeasurable
  have hm2 (c : E) : AEStronglyMeasurable (fun t : ℝ ↦ f ((b n)⁻¹ • (t • c))) (P.map Z) :=
    (f.continuous.comp ((continuous_const_smul (b n)⁻¹).comp
      (continuous_id.smul continuous_const))).measurable.aestronglyMeasurable
  have hint (c : E) : Integrable (fun ω ↦ ind c (D ω) * f ((b n)⁻¹ • (Z ω • c))) P :=
    Integrable.of_bound (((hm1 c).comp_aemeasurable hD_ae).mul ((hm2 c).comp_aemeasurable hZ_ae))
      ‖f‖ (ae_of_all P fun ω ↦ (norm_mul _ _).trans_le ((mul_le_mul (by
        simp [ind, Set.indicator_apply]; split_ifs <;> norm_num) (f.norm_coe_le_norm _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  rw [hsplit, integral_finsetSum s fun c _ ↦ hint c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show ∫ ω, ind c (D ω) * f ((b n)⁻¹ • (Z ω • c)) ∂P =
      P.real {ω | D ω = c} * ∫ ω, f ((b n)⁻¹ • (Z ω • c)) ∂P by
    rw [hIndep.symm.integral_fun_comp_mul_comp hD_ae hZ_ae (hm1 c) (hm2 c),
      ← integral_map hD_ae (hm1 c), integral_indicator (measurableSet_singleton c),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.map_apply_of_aemeasurable hD_ae (measurableSet_singleton c)]; rfl,
    integral_scaledTailMeasure_eq (hZ_ae.smul_const c) n (b n) f hf0]; ring

end DiscreteRV

/-! ### 2. Lemma `l:sim1`: coupled functional model (`ecc.tex:642-657, 1352-1434`) -/

section LemmaSim1

/-- First functional component `X` in `eq:XY` (`ecc.tex:643`). -/
def sim1X {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ φ₃ : H) (Z₁ N₁ N₂ : Ω → ℝ) (ω : Ω) : H :=
  Z₁ ω • φ₁ + N₁ ω • φ₂ + N₂ ω • φ₃

/-- Definitional unfolding of `sim1X`. -/
theorem sim1X_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H] (φ₁ φ₂ φ₃ : H) (Z₁ N₁ N₂ : Ω → ℝ) :
    sim1X φ₁ φ₂ φ₃ Z₁ N₁ N₂ = fun ω ↦ Z₁ ω • φ₁ + N₁ ω • φ₂ + N₂ ω • φ₃ := by rfl

/-- Pointwise evaluation of `sim1X`. -/
@[simp]
theorem sim1X_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ φ₃ : H) (Z₁ N₁ N₂ : Ω → ℝ) (ω : Ω) :
    sim1X φ₁ φ₂ φ₃ Z₁ N₁ N₂ ω = Z₁ ω • φ₁ + N₁ ω • φ₂ + N₂ ω • φ₃ := by rfl

/-- Second functional component `Y` in `eq:XY` (`ecc.tex:644`). -/
def sim1Y {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ φ₃ : H) (ρ : ℝ) (Z₁ Z₂ N₃ : Ω → ℝ) (ω : Ω) : H :=
  (ρ * Z₁ ω) • φ₁ + (√(1 - ρ ^ 2) * Z₂ ω) • φ₂ + N₃ ω • φ₃

/-- Definitional unfolding of `sim1Y`. -/
theorem sim1Y_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ φ₃ : H) (ρ : ℝ) (Z₁ Z₂ N₃ : Ω → ℝ) :
    sim1Y φ₁ φ₂ φ₃ ρ Z₁ Z₂ N₃ = fun ω ↦
      (ρ * Z₁ ω) • φ₁ + (√(1 - ρ ^ 2) * Z₂ ω) • φ₂ + N₃ ω • φ₃ := by rfl

/-- Pointwise evaluation of `sim1Y`. -/
@[simp]
theorem sim1Y_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ φ₃ : H) (ρ : ℝ) (Z₁ Z₂ N₃ : Ω → ℝ) (ω : Ω) :
    sim1Y φ₁ φ₂ φ₃ ρ Z₁ Z₂ N₃ ω =
      (ρ * Z₁ ω) • φ₁ + (√(1 - ρ ^ 2) * Z₂ ω) • φ₂ + N₃ ω • φ₃ := by rfl

/-- Product-space norm `|z₁| ∨ √(ρ^2 z₁^2 + (1 - ρ^2) z₂^2)` in the proof of Lemma `l:sim1`
(`ecc.tex:1365`). -/
def sim1Norm (ρ z₁ z₂ : ℝ) : ℝ :=
  max |z₁| √(ρ ^ 2 * z₁ ^ 2 + (1 - ρ ^ 2) * z₂ ^ 2)

/-- Definitional unfolding of `sim1Norm`. -/
theorem sim1Norm_def (ρ : ℝ) :
    sim1Norm ρ = fun z₁ z₂ ↦ max |z₁| √(ρ ^ 2 * z₁ ^ 2 + (1 - ρ ^ 2) * z₂ ^ 2) := by rfl

/-- Pointwise evaluation of `sim1Norm`. -/
@[simp]
theorem sim1Norm_apply (ρ z₁ z₂ : ℝ) :
    sim1Norm ρ z₁ z₂ = max |z₁| √(ρ ^ 2 * z₁ ^ 2 + (1 - ρ ^ 2) * z₂ ^ 2) := by rfl

private lemma norm_add_smul_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ₁ φ₂ : H} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    (hortho : ⟪φ₁, φ₂⟫_ℝ = 0) (a b : ℝ) : ‖a • φ₁ + b • φ₂‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  simp [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hortho, norm_smul, hφ₁,
    hφ₂, sq_abs]

/-- Product norm identity `‖(z₁ φ₁, ρ z₁ φ₁ + √(1 - ρ^2) z₂ φ₂)‖ = sim1Norm ρ z₁ z₂` when
`φ₁, φ₂` are orthonormal and `-1 ≤ ρ ≤ 1`. -/
theorem norm_sim1Pure_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₁ φ₂ : H} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (z₁ z₂ : ℝ) :
    ‖(z₁ • φ₁, (ρ * z₁) • φ₁ + (√(1 - ρ ^ 2) * z₂) • φ₂)‖ = sim1Norm ρ z₁ z₂ := by
  rw [Prod.norm_mk, norm_smul, Real.norm_eq_abs, hφ₁, mul_one, norm_add_smul_orthonormal hφ₁
    hφ₂ hortho, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hρ.1, hρ.2]), sim1Norm_apply]

/-- Threshold equivalence on the coordinate axes for `sim1Norm` (`ecc.tex:1367`). -/
theorem sim1Norm_gt_one_iff {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {z₁ z₂ : ℝ}
    (hz : z₁ = 0 ∨ z₂ = 0) :
    1 < sim1Norm ρ z₁ z₂ ↔ 1 < |z₁| ∨ (0 < 1 - ρ ^ 2 ∧ (√(1 - ρ ^ 2))⁻¹ < |z₂|) := by
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rcases hz with rfl | rfl
  · simp only [sim1Norm_apply, abs_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      Real.sqrt_mul h1m, Real.sqrt_sq_eq_abs, max_eq_right (mul_nonneg (Real.sqrt_nonneg _)
      (abs_nonneg _)), not_lt_of_ge zero_le_one, false_or]
    rcases eq_or_lt_of_le h1m with h0 | hp
    · simp [← h0, not_lt_of_ge zero_le_one]
    · simp only [hp, true_and, inv_lt_iff_one_lt_mul₀' (Real.sqrt_pos.mpr hp)]
  · simp [sim1Norm_apply, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq_eq_abs,
      max_eq_left (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hρ)),
      not_lt_of_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private def sim1Theta {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Fin 4 → Metric.sphere (0 : H × H) 1
  | 0 => ⟨(φ₁, ρ • φ₁), mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, norm_smul,
      Real.norm_eq_abs, hφ₁, mul_one, max_eq_left (abs_le.mpr hρ)])⟩
  | 1 => ⟨(-φ₁, -(ρ • φ₁)), mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, norm_neg,
      norm_neg, norm_smul, Real.norm_eq_abs, hφ₁, mul_one, max_eq_left (abs_le.mpr hρ)])⟩
  | 2 => ⟨(0, φ₂), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_mk, hφ₂])⟩
  | 3 => ⟨(0, -φ₂), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_mk, hφ₂])⟩

/-- Normalized angular probability measure `Γ` on `Metric.sphere (0 : H × H) 1` for Lemma
`l:sim1` (`ecc.tex:1430-1432`), valid for all `-1 ≤ ρ ≤ 1` and `0 ≤ cpos, cneg` with
`0 < cpos + cneg`. -/
def sim1AngularMeasure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (α cpos cneg : ℝ) : Measure (Metric.sphere (0 : H × H) 1) :=
  let ppos : ℝ := cpos / (cpos + cneg)
  let pneg : ℝ := cneg / (cpos + cneg)
  let c : ℝ := (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹
  let q : ℝ := c * (1 - ρ ^ 2) ^ (α / 2)
  ENNReal.ofReal (c * ppos) • Measure.dirac (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ 0) +
    ENNReal.ofReal (c * pneg) • Measure.dirac (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ 1) +
    ENNReal.ofReal (q * ppos) • Measure.dirac (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ 2) +
    ENNReal.ofReal (q * pneg) • Measure.dirac (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ 3)

/-- Definitional unfolding of `sim1AngularMeasure`. -/
theorem sim1AngularMeasure_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α cpos cneg : ℝ) :
    sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg =
      let ppos : ℝ := cpos / (cpos + cneg)
      let pneg : ℝ := cneg / (cpos + cneg)
      let c : ℝ := (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹
      let q : ℝ := c * (1 - ρ ^ 2) ^ (α / 2)
      ENNReal.ofReal (c * ppos) • Measure.dirac ⟨(φ₁, ρ • φ₁), mem_sphere_zero_iff_norm.mpr (by
          rw [Prod.norm_mk, norm_smul, Real.norm_eq_abs, hφ₁, mul_one,
            max_eq_left (abs_le.mpr hρ)])⟩ +
        ENNReal.ofReal (c * pneg) • Measure.dirac ⟨(-φ₁, -(ρ • φ₁)), mem_sphere_zero_iff_norm.mpr
          (by rw [Prod.norm_mk, norm_neg, norm_neg, norm_smul, Real.norm_eq_abs, hφ₁, mul_one,
            max_eq_left (abs_le.mpr hρ)])⟩ +
        ENNReal.ofReal (q * ppos) • Measure.dirac ⟨(0, φ₂), mem_sphere_zero_iff_norm.mpr (by
          rw [Prod.norm_mk, norm_zero, hφ₂, max_eq_right zero_le_one])⟩ +
        ENNReal.ofReal (q * pneg) • Measure.dirac ⟨(0, -φ₂), mem_sphere_zero_iff_norm.mpr (by
          rw [Prod.norm_mk, norm_zero, norm_neg, hφ₂, max_eq_right zero_le_one])⟩ := by rfl

private def sim1Weights (ρ α cpos cneg : ℝ) : Fin 4 → ℝ
  | 0 => (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹ * (cpos / (cpos + cneg))
  | 1 => (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹ * (cneg / (cpos + cneg))
  | 2 => ((1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹ * (1 - ρ ^ 2) ^ (α / 2)) * (cpos / (cpos + cneg))
  | 3 => ((1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹ * (1 - ρ ^ 2) ^ (α / 2)) * (cneg / (cpos + cneg))

private lemma sim1AngularMeasure_eq_finSum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α cpos cneg : ℝ) :
    sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg =
      ∑ i : Fin 4, ENNReal.ofReal (sim1Weights ρ α cpos cneg i) •
        Measure.dirac (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ i) := by
  rw [sim1AngularMeasure, Fin.sum_univ_four]; simp only [sim1Weights, sim1Theta, add_assoc]

private lemma sim1Weights_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {α cpos cneg : ℝ}
    (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) (i : Fin 4) :
    0 ≤ sim1Weights ρ α cpos cneg i := by
  have := Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2] : 0 ≤ 1 - ρ ^ 2) (α / 2)
  fin_cases i <;> dsimp [sim1Weights] <;> positivity

private lemma sim1Weights_sum {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {α cpos cneg : ℝ}
    (hcsum : 0 < cpos + cneg) : ∑ i : Fin 4, sim1Weights ρ α cpos cneg i = 1 := by
  have hden : 1 + (1 - ρ ^ 2) ^ (α / 2) ≠ 0 := by
    linarith [Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2] : 0 ≤ 1 - ρ ^ 2) (α / 2)]
  rw [Fin.sum_univ_four]; dsimp [sim1Weights]; field_simp [hden, hcsum.ne']; ring

/-- `sim1AngularMeasure` is a probability measure on `Metric.sphere (0 : H × H) 1`. -/
theorem isProbabilityMeasure_sim1AngularMeasure {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {α cpos cneg : ℝ} (hcpos : 0 ≤ cpos)
    (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) :
    IsProbabilityMeasure (sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) :=
  sim1AngularMeasure_eq_finSum φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg ▸
    isProbabilityMeasure_finsetSum_dirac Finset.univ
      (fun i _ ↦ sim1Weights_nonneg hρ hcpos hcneg hcsum i)
      (sim1Weights_sum hρ hcsum) (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ)

/-- Normalized bivariate exponent measure `μ` on `H × H` for Lemma `l:sim1`. -/
def sim1ExponentMeasure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (α cpos cneg : ℝ) : Measure (H × H) :=
  polarLimitMeasure α 1 (sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg)

/-- Definitional unfolding of `sim1ExponentMeasure`. -/
theorem sim1ExponentMeasure_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (α cpos cneg : ℝ) :
    sim1ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg =
      polarLimitMeasure α 1 (sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) := by rfl

/-- Bivariate regular variation of `(sim1X, sim1Y)` in `H × H` (`ecc.tex:648-657, 1352-1434`). -/
theorem sim1_isRegularlyVaryingAlong {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ₁ φ₂ φ₃ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {Z₁ Z₂ N₁ N₂ N₃ : Ω → ℝ}
    (hZ₁_ae : AEMeasurable Z₁ P) (hZ₂_ae : AEMeasurable Z₂ P) (hIndep : IndepFun Z₁ Z₂ P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg)
    (htend₁_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend₁_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    (htend₂_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₂ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend₂_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₂ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) (hN₃ : MemLp N₃ p P) :
    IsRegularlyVaryingAlong P
      (fun ω ↦ (sim1X φ₁ φ₂ φ₃ Z₁ N₁ N₂ ω, sim1Y φ₁ φ₂ φ₃ ρ Z₁ Z₂ N₃ ω)) α
      (fun n : ℕ ↦ ((1 + (1 - ρ ^ 2) ^ (α / 2)) * (cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (sim1ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) := by
  let θ := sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ; let v₁ : H × H := (φ₁, ρ • φ₁)
  have hv₁ : ‖v₁‖ = 1 := by
    rw [Prod.norm_mk, norm_smul, Real.norm_eq_abs, hφ₁, mul_one, max_eq_left (abs_le.mpr hρ)]
  have hZ₁_vec := isRegularlyVaryingAlong_signed_axis hZ₁_ae hα hcpos hcneg hcsum htend₁_pos
    htend₁_neg (fun h0 ↦ by simp [h0] at hv₁) hv₁ (θ 0) (θ 1)
    (by simp [θ, sim1Theta, v₁]) (by simp [θ, sim1Theta, v₁, Prod.neg_mk])
  rw [Real.one_rpow] at hZ₁_vec; have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let Γ₁ := ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac (θ 0) +
    ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac (θ 1)
  have hpure : IsRegularlyVaryingAlong P
      (fun ω ↦ Z₁ ω • v₁ + Z₂ ω • ((0 : H), √(1 - ρ ^ 2) • φ₂)) α
      (fun n : ℕ ↦ ((1 + (1 - ρ ^ 2) ^ (α / 2)) * (cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (sim1ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) := by
    rcases eq_or_lt_of_le h1m with h0 | hm_pos
    · exact (show (fun ω ↦ Z₁ ω • v₁ + Z₂ ω • ((0 : H), √(1 - ρ ^ 2) • φ₂)) = fun ω ↦ Z₁ ω • v₁
          from by ext ω <;> simp [← h0]) ▸ by
        simpa [← h0, Real.zero_rpow (by positivity : α / 2 ≠ 0), sim1ExponentMeasure_def,
          sim1AngularMeasure, Γ₁, θ] using hZ₁_vec
    · have hs_pos := Real.sqrt_pos.mpr hm_pos; let v₂ : H × H := (0, √(1 - ρ ^ 2) • φ₂)
      have hv₂ : ‖v₂‖ = √(1 - ρ ^ 2) := by rw [Prod.norm_mk, norm_zero, norm_smul,
        Real.norm_of_nonneg hs_pos.le, hφ₂, mul_one, max_eq_right hs_pos.le]
      have hZ₂_vec := isRegularlyVaryingAlong_signed_axis hZ₂_ae hα hcpos hcneg hcsum htend₂_pos
        htend₂_neg (fun h0' ↦ hs_pos.ne' (by simpa [h0'] using hv₂.symm)) hv₂ (θ 2) (θ 3)
        (by simp [θ, sim1Theta, v₂, smul_smul, inv_mul_cancel₀ hs_pos.ne'])
        (by simp [θ, sim1Theta, v₂, smul_smul, inv_mul_cancel₀ hs_pos.ne', Prod.neg_mk])
      rw [show (√(1 - ρ ^ 2)) ^ α = (1 - ρ ^ 2) ^ (α / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1m]; ring_nf] at hZ₂_vec
      have hadd := isRegularlyVaryingAlong_add_of_indepFun (hIndep.comp
        (continuous_id.smul continuous_const).measurable
        (continuous_id.smul continuous_const).measurable) hZ₁_vec hZ₂_vec
      let w₀ : ℝ := 1 + (1 - ρ ^ 2) ^ (α / 2); have hw₀ : 0 < w₀ := by dsimp [w₀]; positivity
      have := isProbabilityMeasure_sim1AngularMeasure (α := α) φ₁ φ₂ hφ₁ hφ₂ hρ hcpos hcneg
        hcsum
      rw [show polarLimitMeasure α 1 Γ₁ + polarLimitMeasure α ((1 - ρ ^ 2) ^ (α / 2))
          (ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac (θ 2) +
            ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac (θ 3)) =
          polarLimitMeasure α w₀ (sim1AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) by
        rw [← mul_one ((1 - ρ ^ 2) ^ (α / 2)), ← smul_polarLimitMeasure (Real.rpow_nonneg h1m _),
          ← polarLimitMeasure_smul_left hα, ← polarLimitMeasure_add hα, ← mul_one w₀,
          ← smul_polarLimitMeasure hw₀.le, ← polarLimitMeasure_smul_left hα]
        congr 1; dsimp only [w₀]
        simp only [sim1AngularMeasure, Γ₁, smul_add, smul_smul, mul_assoc,
          ← ENNReal.ofReal_mul (show 0 ≤ 1 + (1 - ρ ^ 2) ^ (α / 2) from hw₀.le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg h1m _), add_assoc,
          mul_inv_cancel_left₀ (show 1 + (1 - ρ ^ 2) ^ (α / 2) ≠ 0 from hw₀.ne'), θ]] at hadd
      exact normalize_polarLimitMeasure_rv hα hw₀ hcsum.le hadd
  have hW := memLp_prodMk ((memLp_smul_const hN₁ φ₂).add (memLp_smul_const hN₂ φ₃))
    (memLp_smul_const hN₃ φ₃)
  have hpa := aemeasurable_of_isRegularlyVaryingAlong hpure
  exact (show (fun ω ↦ (sim1X φ₁ φ₂ φ₃ Z₁ N₁ N₂ ω, sim1Y φ₁ φ₂ φ₃ ρ Z₁ Z₂ N₃ ω)) = fun ω ↦
      (Z₁ ω • v₁ + Z₂ ω • ((0 : H), √(1 - ρ ^ 2) • φ₂)) + (N₁ ω • φ₂ + N₂ ω • φ₃, N₃ ω • φ₃)
    by ext ω <;> simp [v₁, smul_smul, mul_comm, add_assoc]) ▸
    hpure.add_of_memLp hpa (hpa.add hW.aestronglyMeasurable.aemeasurable) hp_top hαp hW

/-- Exact extremal covariance and marginal extremal variances for Lemma `l:sim1`
(`eq:sxy`–`eq:sy`, `ecc.tex:1375-1379`). -/
theorem lemma_sim1_variances {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1)
    (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {α cpos cneg : ℝ} (hα : 2 < α)
    (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) :
    let c : ℝ := (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹
    let μ : Measure (H × H) := sim1ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg
    extremalCov μ = ρ * c * (α / (α - 2)) ∧
      extremalVarFst μ = c * (α / (α - 2)) ∧
      extremalVarSnd μ = (ρ ^ 2 + (1 - ρ ^ 2) ^ (α / 2)) * c * (α / (α - 2)) := by
  intro c μ
  have hm := extremalMoments_polarLimitMeasure_diracSum hα Finset.univ
    (w := sim1Weights ρ α cpos cneg) (fun i _ ↦ sim1Weights_nonneg hρ hcpos hcneg hcsum i)
    (sim1Weights_sum hρ hcsum) (sim1Theta φ₁ φ₂ hφ₁ hφ₂ hρ)
  dsimp only at hm; rw [← sim1AngularMeasure_eq_finSum, ← sim1ExponentMeasure_def] at hm
  have h1p : 1 + (1 - ρ ^ 2) ^ (α / 2) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _)).ne'
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hm.1]; rw [hm.2.1]; rw [hm.2.2]] <;>
    (rw [Fin.sum_univ_four]; simp only [sim1Weights, sim1Theta, real_inner_smul_right,
      inner_neg_left, inner_neg_right, neg_neg, neg_zero, real_inner_self_eq_norm_sq,
      inner_zero_left, norm_neg, norm_smul, Real.norm_eq_abs, hφ₁, hφ₂, sq_abs, one_pow, mul_one,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]; dsimp [c]
     field_simp [hcsum.ne', h1p])
  ring

/-- **Lemma `l:sim1` (`ecc.tex:648-657`)**: for every `-1 ≤ ρ ≤ 1` and `2 < α`, the extremal
correlation coefficient of `sim1ExponentMeasure` equals `ρ / √(ρ ^ 2 + (1 - ρ ^ 2) ^ (α / 2))`.
-/
theorem lemma_sim1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1)
    (hφ₂ : ‖φ₂‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {α cpos cneg : ℝ} (hα : 2 < α)
    (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) :
    extremalCorr (sim1ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ hρ α cpos cneg) =
      ρ / √(ρ ^ 2 + (1 - ρ ^ 2) ^ (α / 2)) := by
  obtain ⟨hcov, hfst, hsnd⟩ := lemma_sim1_variances φ₁ φ₂ hφ₁ hφ₂ hρ hα hcpos hcneg hcsum
  let k := (1 + (1 - ρ ^ 2) ^ (α / 2))⁻¹ * (α / (α - 2))
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hk : 0 < k := mul_pos (inv_pos.mpr (by linarith [Real.rpow_nonneg h1m (α / 2)]))
    (div_pos (by linarith) (sub_pos.mpr hα))
  have hden : 0 < ρ ^ 2 + (1 - ρ ^ 2) ^ (α / 2) := by
    by_cases hρ0 : ρ = 0 <;>
      [simp [hρ0]; exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hρ0) (Real.rpow_nonneg h1m _)]
  rw [extremalCorr_def, extremalStdFst_def, extremalStdSnd_def, hcov, hfst, hsnd, mul_assoc ρ,
    mul_assoc (ρ ^ 2 + _), Real.sqrt_mul hden.le, mul_left_comm (√k), Real.mul_self_sqrt hk.le]
  exact mul_div_mul_right _ _ hk.ne'

/-- Concrete `L^2([0, 1])` witness for Lemma `l:sim1` (`ecc.tex:641-657`) using
`sinBasisLp 0, 1, 2`, independent `Z₁, Z₂ ~ symmParetoMeasure α`, and independent
`N₁, N₂, N₃ ~ gaussianReal 0 (1 / 2)`. -/
theorem lemma_sim1_gaussian_witness {α : ℝ} (hα : 2 < α) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let P : Measure (ℝ × ℝ × (Fin 3 → ℝ)) :=
      (symmParetoMeasure α).prod
        ((symmParetoMeasure α).prod (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (1 / 2)))
    let φ₁ : H := sinBasisLp 0
    let φ₂ : H := sinBasisLp 1
    let φ₃ : H := sinBasisLp 2
    let X : ℝ × ℝ × (Fin 3 → ℝ) → H :=
      sim1X φ₁ φ₂ φ₃ Prod.fst (fun ω ↦ ω.2.2 0) (fun ω ↦ ω.2.2 1)
    let Y : ℝ × ℝ × (Fin 3 → ℝ) → H :=
      sim1Y φ₁ φ₂ φ₃ ρ Prod.fst (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2 2)
    BorelSpace H ∧
      (∀ j : Fin 3, HasLaw (fun ω : ℝ × ℝ × (Fin 3 → ℝ) ↦ ω.2.2 j) (gaussianReal 0 (1 / 2)) P) ∧
      IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α
        (fun n : ℕ ↦ ((1 + (1 - ρ ^ 2) ^ (α / 2)) * (n : ℝ)) ^ α⁻¹)
        (sim1ExponentMeasure φ₁ φ₂
          (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
          hρ α (1 / 2) (1 / 2)) ∧
      extremalCorr (sim1ExponentMeasure φ₁ φ₂
          (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
          hρ α (1 / 2) (1 / 2)) = ρ / √(ρ ^ 2 + (1 - ρ ^ 2) ^ (α / 2)) := by
  intro H _ P φ₁ φ₂ φ₃ X Y
  have h2_ne : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩; have hb : BorelSpace H := ⟨rfl⟩
  have hα_pos : 0 < α := (by linarith); have := isProbabilityMeasure_symmParetoMeasure hα_pos
  have hlaw_N := hasLaw_pi_snd_snd (symmParetoMeasure α) (symmParetoMeasure α)
    (fun _ : Fin 3 ↦ gaussianReal 0 (1 / 2))
  have hN (j : Fin 3) := memLp_gaussian_of_hasLaw α (hlaw_N j)
  have hmZ₁ := measurable_fst.aemeasurable (μ := P)
  have hmZ₂ := (measurable_fst.comp measurable_snd).aemeasurable (μ := P)
  have h0 := orthonormal_sinBasisLp.norm_eq_one 0; have h1 := orthonormal_sinBasisLp.norm_eq_one 1
  have hc : (0 : ℝ) ≤ 1 / 2 := (by norm_num); have hcs : (0 : ℝ) < 1 / 2 + 1 / 2 := (by norm_num)
  have hrv := sim1_isRegularlyVaryingAlong φ₁ φ₂ φ₃ h0 h1 hρ hmZ₁ hmZ₂
    ((indepFun_fst_snd_prod _ _).comp measurable_id measurable_fst) hα_pos hc hc hcs
    (tendsto_symmPareto_pos hα_pos hmZ₁ measurePreserving_fst.map_eq)
    (tendsto_symmPareto_neg hα_pos hmZ₁ measurePreserving_fst.map_eq)
    (tendsto_symmPareto_pos hα_pos hmZ₂ (measurePreserving_fst.comp measurePreserving_snd).map_eq)
    (tendsto_symmPareto_neg hα_pos hmZ₂ (measurePreserving_fst.comp measurePreserving_snd).map_eq)
    ENNReal.ofReal_ne_top ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    (hN 0) (hN 1) (hN 2)
  exact ⟨hb, hlaw_N, by rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one] at hrv,
    lemma_sim1 φ₁ φ₂ h0 h1 hρ hα hc hc hcs⟩

end LemmaSim1

/-! ### 3. Lemma `l:sim2`: random Bernoulli weights (`ecc.tex:1446-1495`) -/

section LemmaSim2

/-- First functional component `X` in Lemma `l:sim2` (`ecc.tex:1450`). -/
def sim2X {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ A₁ A₂ N₁ N₂ : Ω → ℝ) (ω : Ω) : H :=
  (Z₁ ω * A₁ ω + N₁ ω * (1 - A₁ ω)) • φ₁ + (Z₂ ω * A₂ ω + N₂ ω * (1 - A₂ ω)) • φ₂

/-- Definitional unfolding of `sim2X`. -/
theorem sim2X_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ A₁ A₂ N₁ N₂ : Ω → ℝ) :
    sim2X φ₁ φ₂ Z₁ Z₂ A₁ A₂ N₁ N₂ = fun ω ↦
      (Z₁ ω * A₁ ω + N₁ ω * (1 - A₁ ω)) • φ₁ + (Z₂ ω * A₂ ω + N₂ ω * (1 - A₂ ω)) • φ₂ := by rfl

/-- Pointwise evaluation of `sim2X`. -/
@[simp]
theorem sim2X_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ A₁ A₂ N₁ N₂ : Ω → ℝ) (ω : Ω) :
    sim2X φ₁ φ₂ Z₁ Z₂ A₁ A₂ N₁ N₂ ω =
      (Z₁ ω * A₁ ω + N₁ ω * (1 - A₁ ω)) • φ₁ + (Z₂ ω * A₂ ω + N₂ ω * (1 - A₂ ω)) • φ₂ := by rfl

/-- Second functional component `Y` in Lemma `l:sim2` (`ecc.tex:1451`). -/
def sim2Y {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ B₁ B₂ N₁ N₂ : Ω → ℝ) (ω : Ω) : H :=
  (Z₁ ω * B₁ ω + N₁ ω * (1 - B₁ ω)) • φ₁ + (Z₂ ω * B₂ ω + N₂ ω * (1 - B₂ ω)) • φ₂

/-- Definitional unfolding of `sim2Y`. -/
theorem sim2Y_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ B₁ B₂ N₁ N₂ : Ω → ℝ) :
    sim2Y φ₁ φ₂ Z₁ Z₂ B₁ B₂ N₁ N₂ = fun ω ↦
      (Z₁ ω * B₁ ω + N₁ ω * (1 - B₁ ω)) • φ₁ + (Z₂ ω * B₂ ω + N₂ ω * (1 - B₂ ω)) • φ₂ := by rfl

/-- Pointwise evaluation of `sim2Y`. -/
@[simp]
theorem sim2Y_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ Z₂ B₁ B₂ N₁ N₂ : Ω → ℝ) (ω : Ω) :
    sim2Y φ₁ φ₂ Z₁ Z₂ B₁ B₂ N₁ N₂ ω =
      (Z₁ ω * B₁ ω + N₁ ω * (1 - B₁ ω)) • φ₁ + (Z₂ ω * B₂ ω + N₂ ω * (1 - B₂ ω)) • φ₂ := by rfl

private def sim2PairWeight (pA pB : ℝ) : Fin 3 → ℝ
  | 0 => pA * (1 - pB) | 1 => (1 - pA) * pB | 2 => pA * pB

private def sim2SignWeight (cpos cneg : ℝ) : Fin 2 → ℝ
  | 0 => cpos / (cpos + cneg) | 1 => cneg / (cpos + cneg)

private def sim2CoordTheta {H : Type*} [NormedAddCommGroup H] (φ : H) (hφ : ‖φ‖ = 1) :
    Fin 3 × Fin 2 → Metric.sphere (0 : H × H) 1
  | (j, k) =>
    let v : H × H := match j, k with
      | 0, 0 => (φ, 0) | 0, 1 => (-φ, 0) | 1, 0 => (0, φ)
      | 1, 1 => (0, -φ) | 2, 0 => (φ, φ) | 2, 1 => (-φ, -φ)
    ⟨v, mem_sphere_zero_iff_norm.mpr
      (by fin_cases j <;> fin_cases k <;> simp [v, Prod.norm_mk, hφ])⟩

private def sim2Theta {H : Type*} [NormedAddCommGroup H] (φ₁ φ₂ : H)
    (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) : Fin 2 × Fin 3 × Fin 2 → Metric.sphere (0 : H × H) 1
  | (i, jk) => sim2CoordTheta (if i = 0 then φ₁ else φ₂) (by fin_cases i <;> simp [hφ₁, hφ₂]) jk

/-- Normalized angular probability measure `Γ` on `Metric.sphere (0 : H × H) 1` for Lemma
`l:sim2` (`ecc.tex:1446-1495`), supported on the 12 signed basis pairs `(±φ_i, 0), (0, ±φ_i),
(±φ_i, ±φ_i)`. -/
def sim2AngularMeasure {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (pA pB cpos cneg : ℝ) :
    Measure (Metric.sphere (0 : H × H) 1) :=
  let c : ℝ := (2 * (pA + pB - pA * pB))⁻¹
  ∑ idx : Fin 2 × Fin 3 × Fin 2,
    ENNReal.ofReal (c * sim2PairWeight pA pB idx.2.1 * sim2SignWeight cpos cneg idx.2.2) •
      Measure.dirac (sim2Theta φ₁ φ₂ hφ₁ hφ₂ idx)

/-- Definitional unfolding of `sim2AngularMeasure`. -/
theorem sim2AngularMeasure_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (pA pB cpos cneg : ℝ) :
    sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg =
      let c : ℝ := (2 * (pA + pB - pA * pB))⁻¹
      let pw : Fin 3 → ℝ := fun j ↦ match j with
        | 0 => pA * (1 - pB) | 1 => (1 - pA) * pB | 2 => pA * pB
      let sw : Fin 2 → ℝ := fun k ↦ match k with
        | 0 => cpos / (cpos + cneg) | 1 => cneg / (cpos + cneg)
      let θ : Fin 2 × Fin 3 × Fin 2 → Metric.sphere (0 : H × H) 1 := fun (i, j, k) ↦
        let φ : H := if i = 0 then φ₁ else φ₂
        let v : H × H := match j, k with
          | 0, 0 => (φ, 0) | 0, 1 => (-φ, 0) | 1, 0 => (0, φ)
          | 1, 1 => (0, -φ) | 2, 0 => (φ, φ) | 2, 1 => (-φ, -φ)
        ⟨v, mem_sphere_zero_iff_norm.mpr (by
          have hφ : ‖φ‖ = 1 := by fin_cases i <;> simp [φ, hφ₁, hφ₂]
          fin_cases j <;> fin_cases k <;> simp [v, Prod.norm_mk, hφ])⟩
      ∑ idx : Fin 2 × Fin 3 × Fin 2,
        ENNReal.ofReal (c * pw idx.2.1 * sw idx.2.2) • Measure.dirac (θ idx) := by rfl

private lemma sim2Weight_nonneg {pA pB cpos cneg : ℝ} (hpA0 : 0 < pA) (hpA1 : pA ≤ 1)
    (hpB0 : 0 < pB) (hpB1 : pB ≤ 1) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg) : ∀ idx : Fin 2 × Fin 3 × Fin 2,
    0 ≤ (2 * (pA + pB - pA * pB))⁻¹ *
      sim2PairWeight pA pB idx.2.1 * sim2SignWeight cpos cneg idx.2.2
  | (_, j, k) => mul_nonneg (mul_nonneg (inv_nonneg.mpr (by nlinarith))
      (by fin_cases j <;> dsimp [sim2PairWeight] <;> nlinarith))
      (by fin_cases k <;> dsimp [sim2SignWeight] <;> positivity)

private lemma sim2Weight_sum {pA pB cpos cneg : ℝ} (hpA0 : 0 < pA) (hpB0 : 0 < pB) (hpB1 : pB ≤ 1)
    (hcsum : 0 < cpos + cneg) :
    ∑ idx : Fin 2 × Fin 3 × Fin 2, (2 * (pA + pB - pA * pB))⁻¹ *
      sim2PairWeight pA pB idx.2.1 * sim2SignWeight cpos cneg idx.2.2 = 1 := by
  have hden' : pA + pB - pA * pB ≠ 0 := by nlinarith
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, sim2PairWeight,
    sim2SignWeight]; field_simp [hcsum.ne', hden']; ring

/-- `sim2AngularMeasure` is a probability measure on `Metric.sphere (0 : H × H) 1`. -/
theorem isProbabilityMeasure_sim2AngularMeasure {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    {pA pB cpos cneg : ℝ} (hpA0 : 0 < pA) (hpA1 : pA ≤ 1) (hpB0 : 0 < pB) (hpB1 : pB ≤ 1)
    (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) :
    IsProbabilityMeasure (sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg) := by
  rw [sim2AngularMeasure]; exact isProbabilityMeasure_finsetSum_dirac Finset.univ
    (fun idx _ ↦ sim2Weight_nonneg hpA0 hpA1 hpB0 hpB1 hcpos hcneg hcsum idx)
    (sim2Weight_sum hpA0 hpB0 hpB1 hcsum) (sim2Theta φ₁ φ₂ hφ₁ hφ₂)

/-- Normalized bivariate exponent measure `μ` on `H × H` for Lemma `l:sim2`. -/
def sim2ExponentMeasure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (pA pB cpos cneg α : ℝ) : Measure (H × H) :=
  polarLimitMeasure α 1 (sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg)

/-- Definitional unfolding of `sim2ExponentMeasure`. -/
theorem sim2ExponentMeasure_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (pA pB cpos cneg α : ℝ) :
    sim2ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg α =
      polarLimitMeasure α 1 (sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg) := by rfl

private lemma sim2_coord_isRegularlyVaryingAlong {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] (φ : H) (hφ : ‖φ‖ = 1)
    {Z A B : Ω → ℝ} (hZ_ae : AEMeasurable Z P) (hA_ae : AEMeasurable A P)
    (hB_ae : AEMeasurable B P) (hA01 : ∀ ω, A ω = 0 ∨ A ω = 1) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA ≤ 1) (hpB0 : 0 < pB) (hpB1 : pB ≤ 1)
    (hA_prob : P.real {ω | A ω = 1} = pA) (hB_prob : P.real {ω | B ω = 1} = pB)
    (hIndep_AB : IndepFun A B P) (hIndep_ZAB : IndepFun Z (fun ω ↦ (A ω, B ω)) P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z ω < -z} / z ^ (-α)) atTop (𝓝 cneg)) :
    IsRegularlyVaryingAlong P (fun ω ↦ ((Z ω * A ω) • φ, (Z ω * B ω) • φ)) α
      (fun n : ℕ ↦ ((cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (polarLimitMeasure α 1 (∑ jk : Fin 3 × Fin 2, ENNReal.ofReal
        (sim2PairWeight pA pB jk.1 * sim2SignWeight cpos cneg jk.2) •
        Measure.dirac (sim2CoordTheta φ hφ jk))) := by
  classical
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hφ
  let θ := sim2CoordTheta φ hφ; let v (j : Fin 3) : H × H := (θ (j, 0) : H × H)
  let s : Finset (H × H) := {v 0, v 1, v 2}; let D : Ω → H × H := fun ω ↦ (A ω • φ, B ω • φ)
  have hcompl {W : Ω → ℝ} {pW : ℝ} (hW : AEMeasurable W P) (h01 : ∀ ω, W ω = 0 ∨ W ω = 1)
      (hp : P.real {ω | W ω = 1} = pW) : P.real {ω | W ω = 0} = 1 - pW := by
    rw [show {ω | W ω = 0} = (W ⁻¹' {1})ᶜ from by ext ω; rcases h01 ω with h | h <;> simp [h],
      measureReal_compl₀ (hW.nullMeasurableSet_preimage (measurableSet_singleton 1)),
      probReal_univ, ← hp]; rfl
  have hp_eq (a b : ℝ) :
      P.real {ω | D ω = (a • φ, b • φ)} = P.real {ω | A ω = a} * P.real {ω | B ω = b} := by
    rw [show {ω | D ω = (a • φ, b • φ)} = A ⁻¹' {a} ∩ B ⁻¹' {b} from by
      ext ω; simp [D, smul_left_inj hφ_ne], Measure.real, hIndep_AB.measure_inter_preimage_eq_mul
        _ _ (measurableSet_singleton a) (measurableSet_singleton b), ENNReal.toReal_mul]; rfl
  have hp11 : P.real {ω | D ω = v 2} = pA * pB := by
    simpa [v, θ, sim2CoordTheta, hA_prob, hB_prob] using hp_eq 1 1
  have hsm := isRegularlyVaryingAlong_smul_discrete_of_indepFun hZ_ae
    ((hA_ae.smul_const φ).prodMk (hB_ae.smul_const φ)) (hIndep_ZAB.comp measurable_id
      ((measurable_fst.smul_const φ).prodMk (measurable_snd.smul_const φ)))
    (isRegularlyVaryingAlong_of_signed_tail hZ_ae hα hcpos hcneg hcsum htend_pos htend_neg) s
    (by simp [s, v, θ, sim2CoordTheta, hφ_ne])
    (fun ω ↦ by rcases hA01 ω with h | h <;> rcases hB01 ω with h' | h' <;>
      simp [s, v, θ, sim2CoordTheta, h, h'])
    ⟨v 2, by simp [s], fun h0 ↦ (mul_pos hpA0 hpB0).ne'
      (hp11.symm.trans (by simp [Measure.real, D, h0]))⟩
  rw [show (fun ω ↦ Z ω • D ω) = fun ω ↦ ((Z ω * A ω) • φ, (Z ω * B ω) • φ) by
    ext ω <;> simp [D, smul_smul]] at hsm
  let Γ0 : Measure (Metric.sphere (0 : ℝ) 1) :=
    ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac ⟨1, by simp⟩ +
      ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac ⟨-1, by simp⟩
  have hmap_eq (j : Fin 3) : ((polarLimitMeasure α 1 Γ0).map fun t : ℝ ↦ t • v j) =
      polarLimitMeasure α 1
        (ENNReal.ofReal (sim2SignWeight cpos cneg 0) • Measure.dirac (θ (j, 0)) +
          ENNReal.ofReal (sim2SignWeight cpos cneg 1) • Measure.dirac (θ (j, 1))) := by
    have hn : ‖v j‖ = 1 := mem_sphere_zero_iff_norm.mp (θ (j, 0)).2
    have hneg : (θ (j, 1) : H × H) = -v j := by fin_cases j <;> simp [v, θ, sim2CoordTheta]
    rw [show Γ0 = _ from rfl,
      polarLimitMeasure_signed_map_smul hα (fun h0 ↦ by simp [v, h0] at hn),
      show (⟨‖v j‖⁻¹ • v j, by simp [hn]⟩ : Metric.sphere (0 : H × H) 1) = θ (j, 0) from
        Subtype.ext (by simp [hn, v]),
      show (⟨-(‖v j‖⁻¹ • v j), by simp [hn]⟩ : Metric.sphere (0 : H × H) 1) = θ (j, 1) from
        Subtype.ext (by simp [hn, hneg]), hn, Real.one_rpow]; rfl
  rwa [show (∑ c ∈ s, ENNReal.ofReal (P.real {ω | (A ω • φ, B ω • φ) = c}) •
        ((polarLimitMeasure α 1 Γ0).map fun t : ℝ ↦ t • c)) =
      polarLimitMeasure α 1 (∑ jk : Fin 3 × Fin 2, ENNReal.ofReal
        (sim2PairWeight pA pB jk.1 * sim2SignWeight cpos cneg jk.2) • Measure.dirac (θ jk)) by
    dsimp only [s]; rw [Finset.sum_insert (by simp [v, θ, sim2CoordTheta, hφ_ne, hφ_ne.symm]),
      Finset.sum_insert (by simp [v, θ, sim2CoordTheta, hφ_ne.symm]), Finset.sum_singleton,
      show P.real {ω | (A ω • φ, B ω • φ) = v 0} = pA * (1 - pB) from by
        simpa [D, v, θ, sim2CoordTheta, hA_prob, hcompl hB_ae hB01 hB_prob] using hp_eq 1 0,
      show P.real {ω | (A ω • φ, B ω • φ) = v 1} = (1 - pA) * pB from by
        simpa [D, v, θ, sim2CoordTheta, hcompl hA_ae hA01 hA_prob, hB_prob] using hp_eq 0 1,
      show P.real {ω | (A ω • φ, B ω • φ) = v 2} = pA * pB from hp11, hmap_eq 0, hmap_eq 1,
      hmap_eq 2, ← polarLimitMeasure_smul_left hα, ← polarLimitMeasure_smul_left hα,
      ← polarLimitMeasure_smul_left hα, ← polarLimitMeasure_add hα, ← polarLimitMeasure_add hα]
    congr 1; simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      sim2PairWeight, smul_add, smul_smul, add_assoc,
      ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ pA * (1 - pB)),
      ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ (1 - pA) * pB),
      ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ pA * pB)]] at hsm

/-- Bivariate regular variation of `(sim2X, sim2Y)` in `H × H` (`ecc.tex:1446-1495`). -/
theorem sim2_isRegularlyVaryingAlong {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    {Z₁ Z₂ A₁ A₂ B₁ B₂ N₁ N₂ : Ω → ℝ}
    (hZ₁_ae : AEMeasurable Z₁ P) (hZ₂_ae : AEMeasurable Z₂ P)
    (hA₁_ae : AEMeasurable A₁ P) (hA₂_ae : AEMeasurable A₂ P)
    (hB₁_ae : AEMeasurable B₁ P) (hB₂_ae : AEMeasurable B₂ P)
    (hA₁_01 : ∀ ω, A₁ ω = 0 ∨ A₁ ω = 1) (hA₂_01 : ∀ ω, A₂ ω = 0 ∨ A₂ ω = 1)
    (hB₁_01 : ∀ ω, B₁ ω = 0 ∨ B₁ ω = 1) (hB₂_01 : ∀ ω, B₂ ω = 0 ∨ B₂ ω = 1)
    {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA ≤ 1) (hpB0 : 0 < pB) (hpB1 : pB ≤ 1)
    (hA₁_prob : P.real {ω | A₁ ω = 1} = pA) (hA₂_prob : P.real {ω | A₂ ω = 1} = pA)
    (hB₁_prob : P.real {ω | B₁ ω = 1} = pB) (hB₂_prob : P.real {ω | B₂ ω = 1} = pB)
    (hIndep_AB₁ : IndepFun A₁ B₁ P) (hIndep_AB₂ : IndepFun A₂ B₂ P)
    (hIndep_ZAB₁ : IndepFun Z₁ (fun ω ↦ (A₁ ω, B₁ ω)) P)
    (hIndep_ZAB₂ : IndepFun Z₂ (fun ω ↦ (A₂ ω, B₂ ω)) P)
    (hIndep_12 : IndepFun (fun ω ↦ (Z₁ ω, A₁ ω, B₁ ω)) (fun ω ↦ (Z₂ ω, A₂ ω, B₂ ω)) P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg)
    (htend₁_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend₁_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    (htend₂_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₂ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend₂_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₂ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) :
    IsRegularlyVaryingAlong P
      (fun ω ↦ (sim2X φ₁ φ₂ Z₁ Z₂ A₁ A₂ N₁ N₂ ω, sim2Y φ₁ φ₂ Z₁ Z₂ B₁ B₂ N₁ N₂ ω)) α
      (fun n : ℕ ↦ (2 * (pA + pB - pA * pB) * (cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (sim2ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg α) := by
  have hm (φ : H) : Measurable (fun t : ℝ × ℝ × ℝ ↦ ((t.1 * t.2.1) • φ, (t.1 * t.2.2) • φ)) :=
    ((measurable_fst.mul measurable_snd.fst).smul_const φ).prodMk
      ((measurable_fst.mul measurable_snd.snd).smul_const φ)
  have hadd := isRegularlyVaryingAlong_add_of_indepFun (hIndep_12.comp (hm φ₁) (hm φ₂))
    (sim2_coord_isRegularlyVaryingAlong φ₁ hφ₁ hZ₁_ae hA₁_ae hB₁_ae hA₁_01 hB₁_01 hpA0 hpA1 hpB0
      hpB1 hA₁_prob hB₁_prob hIndep_AB₁ hIndep_ZAB₁ hα hcpos hcneg hcsum htend₁_pos htend₁_neg)
    (sim2_coord_isRegularlyVaryingAlong φ₂ hφ₂ hZ₂_ae hA₂_ae hB₂_ae hA₂_01 hB₂_01 hpA0 hpA1 hpB0
      hpB1 hA₂_prob hB₂_prob hIndep_AB₂ hIndep_ZAB₂ hα hcpos hcneg hcsum htend₂_pos htend₂_neg)
  let w₀ : ℝ := 2 * (pA + pB - pA * pB); have hw₀ : 0 < w₀ := (by dsimp [w₀]; nlinarith)
  have := isProbabilityMeasure_sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ hpA0 hpA1 hpB0 hpB1 hcpos hcneg
    hcsum
  let Γc (φ : H) (hφ : ‖φ‖ = 1) := ∑ jk : Fin 3 × Fin 2, ENNReal.ofReal
    (sim2PairWeight pA pB jk.1 * sim2SignWeight cpos cneg jk.2) •
    Measure.dirac (sim2CoordTheta φ hφ jk)
  have hfin (φ : H) (hφ : ‖φ‖ = 1) : IsFiniteMeasure (Γc φ hφ) :=
    ⟨by rw [measure_finsetSum_apply]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  have := hfin φ₁ hφ₁; have := hfin φ₂ hφ₂
  rw [show polarLimitMeasure α 1 (Γc φ₁ hφ₁) + polarLimitMeasure α 1 (Γc φ₂ hφ₂) =
      polarLimitMeasure α w₀ (sim2AngularMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg) by
    rw [← polarLimitMeasure_add hα, ← mul_one w₀, ← smul_polarLimitMeasure hw₀.le,
      ← polarLimitMeasure_smul_left hα, sim2AngularMeasure, Finset.smul_sum,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Γc, smul_smul, ← ENNReal.ofReal_mul hw₀.le, sim2Theta, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) ↔ False from by decide, ite_false]
    congr 2 <;> refine Finset.sum_congr rfl fun jk _ ↦ ?_ <;>
      (congr 2; dsimp [w₀]; field_simp [(by nlinarith : pA + pB - pA * pB ≠ 0)])] at hadd
  have hpure := (sim2ExponentMeasure_def φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg α) ▸
    normalize_polarLimitMeasure_rv hα hw₀ hcsum.le hadd
  have hmul {N W : Ω → ℝ} (hN : MemLp N p P) (hW : AEMeasurable W P)
      (h01 : ∀ ω, W ω = 0 ∨ W ω = 1) : MemLp (fun ω ↦ N ω * (1 - W ω)) p P :=
    hN.mono (hN.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hW.aestronglyMeasurable))
      (ae_of_all P fun ω ↦ by rcases h01 ω with h | h <;> simp [h])
  have hW := memLp_prodMk ((memLp_smul_const (hmul hN₁ hA₁_ae hA₁_01) φ₁).add
      (memLp_smul_const (hmul hN₂ hA₂_ae hA₂_01) φ₂))
    ((memLp_smul_const (hmul hN₁ hB₁_ae hB₁_01) φ₁).add
      (memLp_smul_const (hmul hN₂ hB₂_ae hB₂_01) φ₂))
  have hpa := aemeasurable_of_isRegularlyVaryingAlong hpure
  exact (show (fun ω ↦ (sim2X φ₁ φ₂ Z₁ Z₂ A₁ A₂ N₁ N₂ ω, sim2Y φ₁ φ₂ Z₁ Z₂ B₁ B₂ N₁ N₂ ω)) =
      fun ω ↦ (((Z₁ ω * A₁ ω) • φ₁, (Z₁ ω * B₁ ω) • φ₁) + ((Z₂ ω * A₂ ω) • φ₂,
        (Z₂ ω * B₂ ω) • φ₂)) + ((N₁ ω * (1 - A₁ ω)) • φ₁ + (N₂ ω * (1 - A₂ ω)) • φ₂,
        (N₁ ω * (1 - B₁ ω)) • φ₁ + (N₂ ω * (1 - B₂ ω)) • φ₂) by
      ext ω <;> simp only [Prod.fst_add, Prod.snd_add, sim2X_apply, sim2Y_apply, add_smul] <;>
        abel) ▸
    hpure.add_of_memLp hpa (hpa.add hW.aestronglyMeasurable.aemeasurable) hp_top hαp hW

/-- Exact extremal covariance and marginal variances for Lemma `l:sim2` (`ecc.tex:1480-1493`),
including the corrected factor `2` with `c = (2 * (pA + pB - pA * pB))⁻¹`. -/
theorem lemma_sim2_variances {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1)
    (hφ₂ : ‖φ₂‖ = 1) {pA pB cpos cneg α : ℝ} (hα : 2 < α) (hpA0 : 0 < pA) (hpA1 : pA ≤ 1)
    (hpB0 : 0 < pB) (hpB1 : pB ≤ 1) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg) :
    let c : ℝ := (2 * (pA + pB - pA * pB))⁻¹
    let μ : Measure (H × H) := sim2ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg α
    extremalCov μ = 2 * c * (α / (α - 2)) * pA * pB ∧
      extremalVarFst μ = 2 * c * (α / (α - 2)) * pA ∧
      extremalVarSnd μ = 2 * c * (α / (α - 2)) * pB := by
  intro c μ
  have hm := extremalMoments_polarLimitMeasure_diracSum hα Finset.univ
    (w := fun idx : Fin 2 × Fin 3 × Fin 2 ↦
      c * sim2PairWeight pA pB idx.2.1 * sim2SignWeight cpos cneg idx.2.2)
    (fun idx _ ↦ sim2Weight_nonneg hpA0 hpA1 hpB0 hpB1 hcpos hcneg hcsum idx)
    (sim2Weight_sum hpA0 hpB0 hpB1 hcsum) (sim2Theta φ₁ φ₂ hφ₁ hφ₂)
  dsimp only at hm; rw [← sim2AngularMeasure, ← sim2ExponentMeasure_def] at hm
  have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hm.1]; rw [hm.2.1]; rw [hm.2.2]] <;>
    (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
      sim2Theta, sim2CoordTheta, sim2PairWeight, sim2SignWeight, h01, ite_true, ite_false,
      inner_zero_left, inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, neg_zero,
      real_inner_self_eq_norm_sq, norm_neg, norm_zero, zero_pow two_ne_zero, hφ₁, hφ₂, one_pow,
      mul_one, mul_zero, add_zero, zero_add]; field_simp [hcsum.ne']; ring)

/-- **Lemma `l:sim2` (`ecc.tex:1446-1456`)**: for `2 < α` and `0 < pA, pB ≤ 1`, the extremal
correlation coefficient of `sim2ExponentMeasure` equals `√(pA * pB)`. -/
theorem lemma_sim2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1)
    (hφ₂ : ‖φ₂‖ = 1) {pA pB cpos cneg α : ℝ} (hα : 2 < α) (hpA0 : 0 < pA) (hpA1 : pA ≤ 1)
    (hpB0 : 0 < pB) (hpB1 : pB ≤ 1) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg) :
    extremalCorr (sim2ExponentMeasure φ₁ φ₂ hφ₁ hφ₂ pA pB cpos cneg α) = √(pA * pB) := by
  obtain ⟨hcov, hfst, hsnd⟩ := lemma_sim2_variances φ₁ φ₂ hφ₁ hφ₂ hα hpA0 hpA1 hpB0 hpB1
    hcpos hcneg hcsum
  let k : ℝ := 2 * (2 * (pA + pB - pA * pB))⁻¹ * (α / (α - 2))
  have hk_pos : 0 < k := mul_pos (mul_pos two_pos (inv_pos.mpr (by nlinarith)))
    (div_pos (by linarith) (sub_pos.mpr hα))
  rw [extremalCorr_def, extremalStdFst_def, extremalStdSnd_def, hcov, hfst, hsnd,
    show 2 * (2 * (pA + pB - pA * pB))⁻¹ * (α / (α - 2)) = k from rfl, Real.sqrt_mul hk_pos.le,
    Real.sqrt_mul hk_pos.le, show √k * √pA * (√k * √pB) = (√k * √k) * (√pA * √pB) by ring,
    Real.mul_self_sqrt hk_pos.le, ← Real.sqrt_mul hpA0.le,
    show k * pA * pB = (k * √(pA * pB)) * √(pA * pB) by
      rw [mul_assoc k, mul_assoc k, Real.mul_self_sqrt (by positivity)],
    mul_div_cancel_left₀ _ (mul_ne_zero hk_pos.ne' (Real.sqrt_pos.mpr (mul_pos hpA0 hpB0)).ne')]

/-- Concrete `L^2([0, 1])` witness for Lemma `l:sim2` (`ecc.tex:1446-1495`) using
`sinBasisLp 0, 1`, `symmParetoMeasure α`, `bernoulliMeasure`, and `gaussianReal 0 (1 / 2)`. -/
theorem lemma_sim2_gaussian_witness {α pA pB : ℝ} (hα : 2 < α) (hpA0 : 0 < pA) (hpA1 : pA ≤ 1)
    (hpB0 : 0 < pB) (hpB1 : pB ≤ 1) :
    let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let uA : unitInterval := ⟨pA, hpA0.le, hpA1⟩
    let uB : unitInterval := ⟨pB, hpB0.le, hpB1⟩
    let P₁ : Measure (ℝ × Bool × Bool) :=
      (symmParetoMeasure α).prod
        ((bernoulliMeasure (true : Bool) false uA).prod (bernoulliMeasure (true : Bool) false uB))
    let P : Measure ((ℝ × Bool × Bool) × (ℝ × Bool × Bool) × (Fin 2 → ℝ)) :=
      P₁.prod (P₁.prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2)))
    let φ₁ : H := sinBasisLp 0
    let φ₂ : H := sinBasisLp 1
    let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
    let X := sim2X φ₁ φ₂ (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.1.1)
      (fun ω ↦ ind ω.1.2.1) (fun ω ↦ ind ω.2.1.2.1) (fun ω ↦ ω.2.2 0) (fun ω ↦ ω.2.2 1)
    let Y := sim2Y φ₁ φ₂ (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.1.1)
      (fun ω ↦ ind ω.1.2.2) (fun ω ↦ ind ω.2.1.2.2) (fun ω ↦ ω.2.2 0) (fun ω ↦ ω.2.2 1)
    BorelSpace H ∧
      (∀ j : Fin 2, HasLaw (fun ω ↦ ω.2.2 j) (gaussianReal 0 (1 / 2)) P) ∧
      IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α
        (fun n : ℕ ↦ (2 * (pA + pB - pA * pB) * (n : ℝ)) ^ α⁻¹)
        (sim2ExponentMeasure φ₁ φ₂
          (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
          pA pB (1 / 2) (1 / 2) α) ∧
      extremalCorr (sim2ExponentMeasure φ₁ φ₂
        (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
        pA pB (1 / 2) (1 / 2) α) = √(pA * pB) := by
  intro H _ uA uB P₁ P φ₁ φ₂ ind X Y
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩; have hb : BorelSpace H := ⟨rfl⟩
  have hα_pos : 0 < α := (by linarith); have := isProbabilityMeasure_symmParetoMeasure hα_pos
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hmp₂ : MeasurePreserving (fun ω ↦ ω.2.1) P P₁ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hmpB₁ := measurePreserving_snd.comp hmp₁; have hmpB₂ := measurePreserving_snd.comp hmp₂
  have hm_ind : Measurable ind := measurable_from_top
  have hm_pair := (hm_ind.comp measurable_fst).prodMk (hm_ind.comp measurable_snd)
  have hprob (u : unitInterval) {f : _ → Bool}
      (hmp : MeasurePreserving f P (bernoulliMeasure (true : Bool) false u)) :
      P.real {ω | ind (f ω) = 1} = u := by
    rw [show {ω | ind (f ω) = 1} = f ⁻¹' {true} from by ext ω; cases f ω <;> simp [ind],
      Measure.real, ← Measure.map_apply hmp.measurable (measurableSet_singleton true), hmp.map_eq,
      bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true) rfl (by simp)]; rfl
  have hIAB {f : _ → Bool × Bool} (hmp : MeasurePreserving f P ((bernoulliMeasure (true : Bool)
      false uA).prod (bernoulliMeasure (true : Bool) false uB))) :=
    (indepFun_comp_measurePreserving hmp measurable_fst measurable_snd
      (indepFun_fst_snd_prod _ _)).comp hm_ind hm_ind
  have hIZ {f : _ → ℝ × Bool × Bool} (hmp : MeasurePreserving f P P₁) :=
    (indepFun_comp_measurePreserving hmp measurable_fst measurable_snd
      (indepFun_fst_snd_prod _ _)).comp measurable_id hm_pair
  have hlaw_N := hasLaw_pi_snd_snd P₁ P₁ (fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2))
  have hmZ₁ := (measurable_fst.comp hmp₁.measurable).aemeasurable (μ := P)
  have hmZ₂ := (measurable_fst.comp hmp₂.measurable).aemeasurable (μ := P)
  have hmW {g : _ → Bool} (hg : Measurable g) := (hm_ind.comp hg).aemeasurable (μ := P)
  have h01 (b : Bool) : ind b = 0 ∨ ind b = 1 := by cases b <;> simp [ind]
  have hmapZ₁ := (measurePreserving_fst.comp hmp₁).map_eq
  have hmapZ₂ := (measurePreserving_fst.comp hmp₂).map_eq
  have h0 := orthonormal_sinBasisLp.norm_eq_one 0; have h1 := orthonormal_sinBasisLp.norm_eq_one 1
  have hc : (0 : ℝ) ≤ 1 / 2 := (by norm_num); have hcs : (0 : ℝ) < 1 / 2 + 1 / 2 := (by norm_num)
  have hrv := sim2_isRegularlyVaryingAlong φ₁ φ₂ h0 h1 hmZ₁ hmZ₂
    (hmW (measurable_fst.comp hmpB₁.measurable)) (hmW (measurable_fst.comp hmpB₂.measurable))
    (hmW (measurable_snd.comp hmpB₁.measurable)) (hmW (measurable_snd.comp hmpB₂.measurable))
    (fun _ ↦ h01 _) (fun _ ↦ h01 _) (fun _ ↦ h01 _) (fun _ ↦ h01 _) hpA0 hpA1 hpB0 hpB1
    (hprob uA (measurePreserving_fst.comp hmpB₁)) (hprob uA (measurePreserving_fst.comp hmpB₂))
    (hprob uB (measurePreserving_snd.comp hmpB₁)) (hprob uB (measurePreserving_snd.comp hmpB₂))
    (hIAB hmpB₁) (hIAB hmpB₂) (hIZ hmp₁) (hIZ hmp₂) (((indepFun_fst_snd_prod _ _).comp
      measurable_id measurable_fst).comp (measurable_fst.prodMk (hm_pair.comp measurable_snd))
      (measurable_fst.prodMk (hm_pair.comp measurable_snd)))
    hα_pos hc hc hcs (tendsto_symmPareto_pos hα_pos hmZ₁ hmapZ₁)
    (tendsto_symmPareto_neg hα_pos hmZ₁ hmapZ₁) (tendsto_symmPareto_pos hα_pos hmZ₂ hmapZ₂)
    (tendsto_symmPareto_neg hα_pos hmZ₂ hmapZ₂) ENNReal.ofReal_ne_top
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    (memLp_gaussian_of_hasLaw α (hlaw_N 0)) (memLp_gaussian_of_hasLaw α (hlaw_N 1))
  exact ⟨hb, hlaw_N, by rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one] at hrv,
    lemma_sim2 φ₁ φ₂ h0 h1 hα hpA0 hpA1 hpB0 hpB1 hc hc hcs⟩

/-- Discrepancy witness for the intermediate display at `ecc.tex:1463-1465` in the proof of Lemma
`l:sim2`: on `H = L^2([0, 1])` with `α > 2` and `0 < pA, pB ≤ 1`, the unit-ball normalized exponent
measure `μ` has `extremalVarFst μ = 2 * c * (α / (α - 2)) * pA` (matching `ecc.tex:1480`) rather
than `c * (α / (α - 2)) * pA` (`ecc.tex:1463`), and similarly for `extremalVarSnd` and
`extremalCov`, where `c = (2 * (pA + pB - pA * pB))⁻¹`. -/
theorem lemma_sim2_display_factor_two_discrepancy {α pA pB : ℝ} (hα : 2 < α) (hpA0 : 0 < pA)
    (hpA1 : pA ≤ 1) (hpB0 : 0 < pB) (hpB1 : pB ≤ 1) :
    let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let c : ℝ := (2 * (pA + pB - pA * pB))⁻¹
    let μ : Measure (H × H) := sim2ExponentMeasure (sinBasisLp 0) (sinBasisLp 1)
      (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
      pA pB (1 / 2) (1 / 2) α
    extremalCov μ ≠ c * (α / (α - 2)) * pA * pB ∧
      extremalVarFst μ ≠ c * (α / (α - 2)) * pA ∧
      extremalVarSnd μ ≠ c * (α / (α - 2)) * pB := by
  intro H _ c μ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩; have : BorelSpace H := ⟨rfl⟩
  obtain ⟨hcov, hfst, hsnd⟩ := lemma_sim2_variances (sinBasisLp 0) (sinBasisLp 1)
    (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1) hα hpA0 hpA1
    hpB0 hpB1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc_pos : 0 < c := inv_pos.mpr (by nlinarith)
  have hfac : 0 < c * (α / (α - 2)) := mul_pos hc_pos (div_pos (by linarith) (sub_pos.mpr hα))
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hcov]; rw [hfst]; rw [hsnd]]
  · exact ne_of_gt (by nlinarith [mul_pos hfac (mul_pos hpA0 hpB0)])
  · exact ne_of_gt (by nlinarith [mul_pos hfac hpA0])
  · exact ne_of_gt (by nlinarith [mul_pos hfac hpB0])

end LemmaSim2

/-! ### 4. Orthogonal extreme-norm example (`eq:XY_1`, `ecc.tex:1750-1757`) -/

section ChiOneOrthogonal

/-- First functional component `X` in `eq:XY_1` (`ecc.tex:1753`). -/
def chiOneOrthogonalX {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₁ : Ω → ℝ) (ω : Ω) : H :=
  Z₁ ω • φ₁ + N₁ ω • φ₂

/-- Definitional unfolding of `chiOneOrthogonalX`. -/
theorem chiOneOrthogonalX_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₁ : Ω → ℝ) :
    chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ = fun ω ↦ Z₁ ω • φ₁ + N₁ ω • φ₂ := by rfl

/-- Pointwise evaluation of `chiOneOrthogonalX`. -/
@[simp]
theorem chiOneOrthogonalX_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₁ : Ω → ℝ) (ω : Ω) :
    chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω = Z₁ ω • φ₁ + N₁ ω • φ₂ := by rfl

/-- Second functional component `Y` in `eq:XY_1` (`ecc.tex:1754`). -/
def chiOneOrthogonalY {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₂ : Ω → ℝ) (ω : Ω) : H :=
  Z₁ ω • φ₂ + N₂ ω • φ₁

/-- Definitional unfolding of `chiOneOrthogonalY`. -/
theorem chiOneOrthogonalY_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₂ : Ω → ℝ) :
    chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ = fun ω ↦ Z₁ ω • φ₂ + N₂ ω • φ₁ := by rfl

/-- Pointwise evaluation of `chiOneOrthogonalY`. -/
@[simp]
theorem chiOneOrthogonalY_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ₁ φ₂ : H) (Z₁ N₂ : Ω → ℝ) (ω : Ω) :
    chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω = Z₁ ω • φ₂ + N₂ ω • φ₁ := by rfl

/-- Angular probability measure `Γ` on `Metric.sphere (0 : H × H) 1` for `eq:XY_1`
(`ecc.tex:1752-1756`), supported on `±(φ₁, φ₂)`. -/
def chiOneOrthogonalAngularMeasure {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (cpos cneg : ℝ) :
    Measure (Metric.sphere (0 : H × H) 1) :=
  ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac ⟨(φ₁, φ₂),
      mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, hφ₁, hφ₂, max_self])⟩ +
    ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac ⟨(-φ₁, -φ₂),
      mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, norm_neg, norm_neg, hφ₁, hφ₂, max_self])⟩

/-- Definitional unfolding of `chiOneOrthogonalAngularMeasure`. -/
theorem chiOneOrthogonalAngularMeasure_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (cpos cneg : ℝ) :
    chiOneOrthogonalAngularMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg =
      ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac ⟨(φ₁, φ₂),
          mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, hφ₁, hφ₂, max_self])⟩ +
        ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac ⟨(-φ₁, -φ₂),
          mem_sphere_zero_iff_norm.mpr
            (by rw [Prod.norm_mk, norm_neg, norm_neg, hφ₁, hφ₂, max_self])⟩ := by rfl

/-- `chiOneOrthogonalAngularMeasure` is a probability measure on `Metric.sphere (0 : H × H) 1`. -/
theorem isProbabilityMeasure_chiOneOrthogonalAngularMeasure {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {cpos cneg : ℝ}
    (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg) :
    IsProbabilityMeasure (chiOneOrthogonalAngularMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg) :=
  ⟨by rw [chiOneOrthogonalAngularMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add
      (div_nonneg hcpos hcsum.le) (div_nonneg hcneg hcsum.le), ← add_div, div_self hcsum.ne',
    ENNReal.ofReal_one]⟩

/-- Normalized bivariate exponent measure `μ` on `H × H` for `eq:XY_1`. -/
def chiOneOrthogonalExponentMeasure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (cpos cneg α : ℝ) :
    Measure (H × H) :=
  polarLimitMeasure α 1 (chiOneOrthogonalAngularMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg)

/-- Definitional unfolding of `chiOneOrthogonalExponentMeasure`. -/
theorem chiOneOrthogonalExponentMeasure_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (cpos cneg α : ℝ) :
    chiOneOrthogonalExponentMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg α =
      polarLimitMeasure α 1 (chiOneOrthogonalAngularMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg) := by rfl

/-- Bivariate regular variation of `(chiOneOrthogonalX, chiOneOrthogonalY)` in `H × H`
(`ecc.tex:1752-1756`). -/
theorem chiOneOrthogonal_isRegularlyVaryingAlong {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] (φ₁ φ₂ : H)
    (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {Z₁ N₁ N₂ : Ω → ℝ} (hZ₁_ae : AEMeasurable Z₁ P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) :
    IsRegularlyVaryingAlong P
      (fun ω ↦ (chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω, chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω)) α
      (fun n : ℕ ↦ ((cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (chiOneOrthogonalExponentMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg α) := by
  have hv : ‖(φ₁, φ₂)‖ = 1 := by rw [Prod.norm_mk, hφ₁, hφ₂, max_self]
  have hZ₁_vec := isRegularlyVaryingAlong_signed_axis hZ₁_ae hα hcpos hcneg hcsum htend_pos
    htend_neg (fun h0 ↦ by simp [h0] at hv) hv ⟨(φ₁, φ₂), mem_sphere_zero_iff_norm.mpr hv⟩
    ⟨(-φ₁, -φ₂), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_mk, hφ₁, hφ₂])⟩
    (by simp) (by simp [Prod.neg_mk])
  rw [Real.one_rpow, ← chiOneOrthogonalAngularMeasure_def φ₁ φ₂ hφ₁ hφ₂,
    ← chiOneOrthogonalExponentMeasure_def] at hZ₁_vec
  have hW := memLp_prodMk (memLp_smul_const hN₁ φ₂) (memLp_smul_const hN₂ φ₁)
  have hpa := aemeasurable_of_isRegularlyVaryingAlong hZ₁_vec
  exact (show (fun ω ↦ (chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω, chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω)) =
      fun ω ↦ Z₁ ω • (φ₁, φ₂) + (N₁ ω • φ₂, N₂ ω • φ₁) by ext ω <;> simp [Prod.smul_mk]) ▸
    hZ₁_vec.add_of_memLp hpa (hpa.add hW.aestronglyMeasurable.aemeasurable) hp_top hαp hW

/-- Exact extremal covariance (`0`) and marginal extremal variances (`α / (α - 2)`) for `eq:XY_1`
(`ecc.tex:1752-1756`). -/
theorem chiOneOrthogonal_extremalMoments {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {cpos cneg α : ℝ} (hα : 2 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg) :
    let μ := chiOneOrthogonalExponentMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg α
    extremalCov μ = 0 ∧ extremalVarFst μ = α / (α - 2) ∧ extremalVarSnd μ = α / (α - 2) := by
  intro μ
  let w : Fin 2 → ℝ := fun k ↦ if k = 0 then cpos / (cpos + cneg) else cneg / (cpos + cneg)
  let θ : Fin 2 → Metric.sphere (0 : H × H) 1 := fun k ↦ if k = 0 then ⟨(φ₁, φ₂),
    mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_mk, hφ₁, hφ₂, max_self])⟩ else
    ⟨(-φ₁, -φ₂), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_mk, hφ₁, hφ₂])⟩
  have hm := extremalMoments_polarLimitMeasure_diracSum hα Finset.univ (w := w)
    (fun k _ ↦ by fin_cases k <;> simp [w, div_nonneg, hcpos, hcneg, hcsum.le])
    (by simp [Fin.sum_univ_two, w, ← add_div, div_self hcsum.ne']) θ
  dsimp only at hm; rw [show (∑ k : Fin 2, ENNReal.ofReal (w k) • Measure.dirac (θ k)) =
      chiOneOrthogonalAngularMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg from by
    rw [Fin.sum_univ_two, chiOneOrthogonalAngularMeasure_def]; simp [w, θ],
    ← chiOneOrthogonalExponentMeasure_def] at hm
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hm.1]; rw [hm.2.1]; rw [hm.2.2]] <;>
    (rw [Fin.sum_univ_two]; simp [w, θ, hortho, hφ₁, hφ₂, ← add_div, div_self hcsum.ne'])

/-- In the orthogonal shared-shock model `eq:XY_1`, `extremalCorr μ = 0` (`ecc.tex:1752-1756`). -/
theorem chiOneOrthogonal_extremalCorr_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {cpos cneg α : ℝ} (hα : 2 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg) :
    extremalCorr (chiOneOrthogonalExponentMeasure φ₁ φ₂ hφ₁ hφ₂ cpos cneg α) = 0 := by
  rw [extremalCorr_def,
    (chiOneOrthogonal_extremalMoments φ₁ φ₂ hφ₁ hφ₂ hortho hα hcpos hcneg hcsum).1, zero_div]

/-- Orthonormal decomposition norm `‖z • φ₁ + n • φ₂‖ = √(z ^ 2 + n ^ 2)` (`ecc.tex:1753-1754`).
-/
theorem norm_chiOneOrthogonal_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₁ φ₂ : H} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0) (z n : ℝ) :
    ‖z • φ₁ + n • φ₂‖ = √(z ^ 2 + n ^ 2) :=
  norm_add_smul_orthonormal hφ₁ hφ₂ hortho z n

private lemma aemeasurable_isProb_cont_cdf_sqrt_sq_add_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U Z N : Ω → ℝ}
    (hU_eq : U = fun ω ↦ √(Z ω ^ 2 + N ω ^ 2)) (hZ : AEMeasurable Z P) (hN : AEMeasurable N P)
    (hIndep : IndepFun Z N P) (hNoAtoms : NullSingletonClass (P.map Z)) :
    AEMeasurable U P ∧ IsProbabilityMeasure (P.map U) ∧ Continuous (cdf (P.map U)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ √(p.1 ^ 2 + p.2 ^ 2)
  have hf : Continuous f := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
    (continuous_snd.pow 2))
  have hU : AEMeasurable U P := hU_eq ▸ hf.measurable.comp_aemeasurable (hZ.prodMk hN)
  have := isProbabilityMeasure_map_of_ae hZ; have := isProbabilityMeasure_map_of_ae hN
  have hna : NullSingletonClass (P.map U) := ⟨fun t ↦ by
    have hS : MeasurableSet (f ⁻¹' {t}) := (isClosed_singleton.preimage hf).measurableSet
    rw [Measure.map_apply_of_aemeasurable hU (measurableSet_singleton t),
      show U ⁻¹' {t} = (fun ω ↦ (Z ω, N ω)) ⁻¹' (f ⁻¹' {t}) from by rw [hU_eq]; rfl,
      ← Measure.map_apply_of_aemeasurable (hZ.prodMk hN) hS,
      (indepFun_iff_map_prod_eq_prod_map_map hZ hN).mp hIndep, Measure.prod_apply_symm hS]
    simp [show ∀ y : ℝ, (P.map Z) ((fun x ↦ (x, y)) ⁻¹' (f ⁻¹' {t})) = 0 from fun y ↦
      nonpos_iff_eq_zero.mp ((measure_mono fun x hx ↦ by
        have h0 := congr_arg (· ^ 2) (hx : √(x ^ 2 + y ^ 2) = t)
        rw [Real.sq_sqrt (by positivity)] at h0; exact (abs_eq (Real.sqrt_nonneg _)).mp
          (by rw [← Real.sqrt_sq_eq_abs, show x ^ 2 = t ^ 2 - y ^ 2 by linarith])).trans
        ((measure_union_le {√(t ^ 2 - y ^ 2)} {-√(t ^ 2 - y ^ 2)}).trans (by simp)))]⟩
  exact ⟨hU, isProbabilityMeasure_map_of_ae hU, (show (cdf (P.map U) : ℝ → ℝ) = fun t ↦
    1 - survivalFun (P.map U) t from funext fun t ↦ by rw [survivalFun_def]; ring) ▸
    continuous_const.sub (continuous_survivalFun_of_noAtoms _)⟩

private lemma tendsto_abs_tail_of_signed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_ae : AEMeasurable Z P) {α cpos cneg : ℝ}
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z ω < -z} / z ^ (-α)) atTop (𝓝 cneg)) :
    Tendsto (fun z : ℝ ↦ P.real {ω | z < |Z ω|} / z ^ (-α)) atTop (𝓝 (cpos + cneg)) :=
  (htend_pos.add htend_neg).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z _ ↦ by
    dsimp only; rw [show {ω | z < |Z ω|} = {ω | z < Z ω} ∪ {ω | Z ω < -z} from by
      ext; simp [lt_abs, lt_neg], measureReal_union₀ (t := {ω | Z ω < -z})
      (hZ_ae.nullMeasurableSet_preimage measurableSet_Iio)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith).aedisjoint, add_div])

private lemma tendsto_measureReal_sqrt_sq_add_sq_gt_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z N : Ω → ℝ} {α c : ℝ} (hα : 0 < α)
    (htendZ : Tendsto (fun z : ℝ ↦ P.real {ω | z < |Z ω|} / z ^ (-α)) atTop (𝓝 c))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p) (hN : MemLp N p P) :
    Tendsto (fun z : ℝ ↦ P.real {ω | z < √(Z ω ^ 2 + N ω ^ 2)} / z ^ (-α)) atTop (𝓝 c) := by
  have hq_gt : α < p.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hα.le hp_top).mp hαp
  have hint := hN.integrable_norm_rpow (fun h0 ↦ by simp [h0] at hαp) hp_top
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ c * (1 - t ^ 2) ^ (-α / 2)) 0 :=
    continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow
      continuousAt_const (Or.inl (by norm_num)))
  obtain ⟨δ, hδ_lt, hδ0, _⟩ := ((hcont.continuousWithinAt.eventually (Iio_mem_nhds
    (by simp [hε] : c * (1 - 0 ^ 2) ^ (-α / 2) < c + ε / 2))).and
    (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  have h1m : 0 < 1 - δ ^ 2 := (by nlinarith)
  let s := √(1 - δ ^ 2); have hs_pos := Real.sqrt_pos.mpr h1m
  have hs_rpow : s ^ (-α) = (1 - δ ^ 2) ^ (-α / 2) := by
    dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1m.le]; congr 1; ring
  have htend_sZ : Tendsto (fun z : ℝ ↦ P.real {ω | s * z < |Z ω|} / z ^ (-α)) atTop
      (𝓝 (c * s ^ (-α))) := ((htendZ.comp ((tendsto_const_mul_atTop_of_pos hs_pos).mpr
    tendsto_id)).mul_const _).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
      dsimp; rw [Real.mul_rpow hs_pos.le hz.le, mul_comm (s ^ (-α)), div_mul_eq_div_div,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos _).ne'])
  have htend_N : Tendsto (fun z : ℝ ↦ (∫ ω, ‖N ω‖ ^ p.toReal ∂P) / δ ^ p.toReal *
      z ^ (-(p.toReal - α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq_gt)).const_mul _
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    htendZ.eventually (Ioi_mem_nhds (sub_lt_self c hε)),
    htend_sZ.eventually (Iio_mem_nhds (hs_rpow ▸ hδ_lt)),
    htend_N.eventually (Iio_mem_nhds (half_pos hε))] with z hz hlo hs_up hN_up
  have hz_pos := Real.rpow_pos_of_pos hz (-α); rw [Real.dist_eq, abs_lt]; refine ⟨?_, ?_⟩
  · linarith [hlo.trans_le (div_le_div_of_nonneg_right (measureReal_mono (show {ω | z < |Z ω|} ⊆
      {ω | z < √(Z ω ^ 2 + N ω ^ 2)} from fun ω hω ↦ (lt_of_lt_of_eq hω
        (Real.sqrt_sq_eq_abs _).symm).trans_le (Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (sq_nonneg _)))) (measure_ne_top P _)) hz_pos.le)]
  · have hsub : {ω | z < √(Z ω ^ 2 + N ω ^ 2)} ⊆ {ω | s * z < |Z ω|} ∪ {ω | δ * z ≤ |N ω|} :=
      fun ω hω ↦ by_contra fun hn ↦ by
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hn
        refine hω.not_ge ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hz.le))
        rw [← sq_abs (Z ω), ← sq_abs (N ω)]
        exact (add_le_add (sq_le_sq' (by linarith [abs_nonneg (Z ω)]) hn.1)
          (sq_le_sq' (by linarith [abs_nonneg (N ω)]) hn.2.le)).trans_eq
          (by rw [mul_pow, mul_pow, Real.sq_sqrt h1m.le]; ring)
    have hN_le : P.real {ω | δ * z ≤ |N ω|} / z ^ (-α) ≤
        (∫ ω, ‖N ω‖ ^ p.toReal ∂P) / δ ^ p.toReal * z ^ (-(p.toReal - α)) :=
      (div_le_div_of_nonneg_right ((le_div_iff₀' (Real.rpow_pos_of_pos (mul_pos hδ0 hz) _)).mpr
        ((show {ω | δ * z ≤ |N ω|} = {ω | (δ * z) ^ p.toReal ≤ ‖N ω‖ ^ p.toReal} from by
          ext ω; exact (Real.rpow_le_rpow_iff (mul_nonneg hδ0.le hz.le) (abs_nonneg _)
            (hα.trans hq_gt)).symm) ▸ mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) hint ((δ * z) ^ p.toReal))) hz_pos.le).trans_eq
        (by rw [Real.mul_rpow hδ0.le hz.le, Real.rpow_neg hz.le, neg_sub, Real.rpow_sub hz]
            field_simp [(Real.rpow_pos_of_pos hz α).ne', (Real.rpow_pos_of_pos hz p.toReal).ne',
              (Real.rpow_pos_of_pos hδ0 p.toReal).ne'])
    linarith [div_le_div_of_nonneg_right ((measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_union_le _ _)) hz_pos.le, add_div (P.real {ω | s * z < |Z ω|})
      (P.real {ω | δ * z ≤ |N ω|}) (z ^ (-α))]

private lemma cdf_quantile_Ioi_and_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) {α c : ℝ} (hc_pos : 0 < c)
    (htend : Tendsto (fun z : ℝ ↦ μ.real (Set.Ioi z) / z ^ (-α)) atTop (𝓝 c)) :
    (∀ {q : ℝ}, 0 < q → q < 1 → let s := sSup {x : ℝ | cdf μ x ≤ q}
      {x : ℝ | q < cdf μ x} = Set.Ioi s ∧ μ.real (Set.Ioi s) = 1 - q) ∧
    Tendsto (fun q : ℝ ↦ sSup {x : ℝ | cdf μ x ≤ q}) (𝓝[<] (1 : ℝ)) atTop := by
  have hcdf_lt (M : ℝ) : cdf μ M < 1 := by
    obtain ⟨z, hzM, hzpos, hz_gt⟩ := ((eventually_ge_atTop M).and ((eventually_gt_atTop 0).and
      (htend.eventually (Ioi_mem_nhds (half_lt_self hc_pos))))).exists
    exact ((cdf μ).mono hzM).trans_lt (sub_pos.mp (by
      rw [← survivalFun_def, survivalFun_eq_measureReal_Ioi]
      exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hzpos (-α))).mp
        ((half_pos hc_pos).trans hz_gt)))
  have hSne {q : ℝ} (hq0 : 0 < q) : ({x : ℝ | cdf μ x ≤ q}).Nonempty :=
    let ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hq0)).exists; ⟨x, hx.le⟩
  have hSbdd {q : ℝ} (hq1 : q < 1) : BddAbove {x : ℝ | cdf μ x ≤ q} :=
    let ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hq1))
    ⟨M, fun x hx ↦ not_lt.mp fun hlt ↦ (hM x hlt.le).not_ge hx⟩
  refine ⟨fun {q} hq0 hq1 ↦ ?_, tendsto_atTop.mpr fun M ↦ Eventually.mono
    (Ioo_mem_nhdsLT (max_lt zero_lt_one (hcdf_lt M)))
    fun q hq ↦ le_csSup (hSbdd hq.2) ((le_max_right 0 (cdf μ M)).trans hq.1.le)⟩
  have hset : {x : ℝ | q < cdf μ x} = Set.Ioi (sSup {x : ℝ | cdf μ x ≤ q}) := by
    ext x; simp only [mem_ofPred_eq, mem_Ioi]; refine ⟨fun hqx ↦ ?_, fun hx ↦
      not_le.mp fun hxS ↦ (le_csSup (hSbdd hq1) hxS).not_gt hx⟩
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hc).mem_nhds hqx)
    refine lt_of_le_of_lt (csSup_le (hSne hq0) fun y hy ↦ by_contra fun hlt ↦
      (lt_or_ge y (x + δ)).elim (fun hy2 ↦ (hδ (Metric.mem_ball.mpr (Real.dist_eq y x ▸
        abs_lt.mpr ⟨by linarith [not_le.mp hlt], by linarith⟩)) : q < cdf μ y).not_ge hy)
      (fun hy2 ↦ (hqx.trans_le ((cdf μ).mono (by linarith))).not_ge hy)) (sub_lt_self x hδ0)
  exact ⟨hset, hset ▸ measureReal_cdf_gt_eq_one_sub hc hq0 hq1⟩

private lemma sqrt_sq_add_sq_quantile_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z N W : Ω → ℝ} (hW_eq : W = fun ω ↦ √(Z ω ^ 2 + N ω ^ 2))
    (hZ : AEMeasurable Z P) (hNoAtoms : NullSingletonClass (P.map Z)) (hIndep : IndepFun Z N P)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htendZ : Tendsto (fun z : ℝ ↦ P.real {ω | z < |Z ω|} / z ^ (-α)) atTop (𝓝 c))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p) (hN : MemLp N p P) :
    let s : ℝ → ℝ := fun q ↦ sSup {x : ℝ | cdf (P.map W) x ≤ q}
    (∀ {q : ℝ}, 0 < q → q < 1 → {x : ℝ | q < cdf (P.map W) x} = Set.Ioi (s q) ∧
      P.real {ω | s q < W ω} = 1 - q) ∧ Tendsto s (𝓝[<] (1 : ℝ)) atTop ∧
    Tendsto (fun q : ℝ ↦ (s q) ^ (-α) / (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 c⁻¹) := by
  obtain ⟨hW_ae, _, hcW⟩ := aemeasurable_isProb_cont_cdf_sqrt_sq_add_sq hW_eq hZ
    hN.aestronglyMeasurable.aemeasurable hIndep hNoAtoms
  have hmap {t : ℝ} : P.real {ω | t < W ω} = (P.map W).real (Set.Ioi t) :=
    (congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hW_ae measurableSet_Ioi)).symm
  have hWt : Tendsto (fun z : ℝ ↦ P.real {ω | z < W ω} / z ^ (-α)) atTop (𝓝 c) :=
    hW_eq ▸ tendsto_measureReal_sqrt_sq_add_sq_gt_of_memLp hα htendZ hp_top hαp hN
  obtain ⟨hqW, hs_top⟩ := cdf_quantile_Ioi_and_tendsto hcW hc (hWt.congr fun z ↦ by rw [← hmap])
  refine ⟨fun h0 h1 ↦ ⟨(hqW h0 h1).1, hmap ▸ (hqW h0 h1).2⟩, hs_top,
    ((hWt.comp hs_top).inv₀ hc.ne').congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
      fun q ⟨hq0, hq1⟩ ↦ by dsimp only [comp_apply]; rw [hmap, (hqW hq0 hq1).2, inv_div])⟩

/-- Ratio of marginal norm survival functions `P(‖X‖ > z) / P(‖Y‖ > z) → 1` as `z → ∞` for
`eq:XY_1` (`ecc.tex:1752-1756`). -/
theorem chiOneOrthogonal_tendsto_survivalFun_ratio_one {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {Z₁ N₁ N₂ : Ω → ℝ} (hZ₁_ae : AEMeasurable Z₁ P) {α cpos cneg : ℝ} (hα : 0 < α)
    (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) :
    let U := fun ω ↦ ‖chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω‖
    let V := fun ω ↦ ‖chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω‖
    Tendsto (fun z : ℝ ↦ survivalFun (P.map U) z / survivalFun (P.map V) z) atTop (𝓝 1) := by
  intro U V; have hZ_abs := tendsto_abs_tail_of_signed hZ₁_ae htend_pos htend_neg
  have hU_eq : U = fun ω ↦ √(Z₁ ω ^ 2 + N₁ ω ^ 2) := funext fun _ ↦
    norm_chiOneOrthogonal_eq hφ₁ hφ₂ hortho _ _
  have hV_eq : V = fun ω ↦ √(Z₁ ω ^ 2 + N₂ ω ^ 2) := funext fun ω ↦
    norm_chiOneOrthogonal_eq hφ₂ hφ₁ (by rw [real_inner_comm, hortho]) _ _
  have h_ae {N W : Ω → ℝ} (hN : MemLp N p P) (hW : W = fun ω ↦ √(Z₁ ω ^ 2 + N ω ^ 2)) :
      AEMeasurable W P :=
    hW ▸ ((hZ₁_ae.pow_const 2).add (hN.aestronglyMeasurable.aemeasurable.pow_const 2)).sqrt
  refine (div_self hcsum.ne' ▸ (tendsto_measureReal_sqrt_sq_add_sq_gt_of_memLp hα hZ_abs hp_top
    hαp hN₁).div (tendsto_measureReal_sqrt_sq_add_sq_gt_of_memLp hα hZ_abs hp_top hαp hN₂)
    hcsum.ne').congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
  have hS {W : Ω → ℝ} (hW : AEMeasurable W P) : survivalFun (P.map W) z = P.real {ω | z < W ω} :=
    let _ := isProbabilityMeasure_map_of_ae hW; by rw [survivalFun_eq_measureReal_Ioi,
      Measure.real, Measure.map_apply_of_aemeasurable hW measurableSet_Ioi]; rfl
  dsimp only [Pi.div_apply]; rw [hS (h_ae hN₁ hU_eq), hS (h_ae hN₂ hV_eq), hU_eq, hV_eq,
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hz (-α)).ne']

/-- **Asymptotic tail dependence (`χ(q) → 1`) for `eq:XY_1` (`ecc.tex:1752-1756`)**. -/
theorem chiOneOrthogonal_tendsto_chiFun_one {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {Z₁ N₁ N₂ : Ω → ℝ} (hZ₁_ae : AEMeasurable Z₁ P)
    (hNoAtoms : NullSingletonClass (P.map Z₁)) (hIndep₁ : IndepFun Z₁ N₁ P)
    (hIndep₂ : IndepFun Z₁ N₂ P) {α cpos cneg : ℝ} (hα : 0 < α) (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) :
    Tendsto (chiFun P (fun ω ↦ ‖chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω‖)
      (fun ω ↦ ‖chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  let U := fun ω ↦ ‖chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω‖
  let V := fun ω ↦ ‖chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω‖
  have hU_eq : U = fun ω ↦ √(Z₁ ω ^ 2 + N₁ ω ^ 2) := funext fun _ ↦
    norm_chiOneOrthogonal_eq hφ₁ hφ₂ hortho _ _
  have hV_eq : V = fun ω ↦ √(Z₁ ω ^ 2 + N₂ ω ^ 2) := funext fun _ ↦
    norm_chiOneOrthogonal_eq hφ₂ hφ₁ (by rw [real_inner_comm, hortho]) _ _
  have hZ_abs := tendsto_abs_tail_of_signed hZ₁_ae htend_pos htend_neg
  obtain ⟨hqU, hsU_top, hUq⟩ := sqrt_sq_add_sq_quantile_props hU_eq hZ₁_ae hNoAtoms hIndep₁ hα
    hcsum hZ_abs hp_top hαp hN₁
  obtain ⟨hqV, hsV_top, hVq⟩ := sqrt_sq_add_sq_quantile_props hV_eq hZ₁_ae hNoAtoms hIndep₂ hα
    hcsum hZ_abs hp_top hαp hN₂
  let sU q := sSup {x : ℝ | cdf (P.map U) x ≤ q}; let sV q := sSup {x : ℝ | cdf (P.map V) x ≤ q}
  let m q := max (sU q) (sV q)
  have h1q : ∀ᶠ q in 𝓝[<] (1 : ℝ), (0 < q ∧ q < 1) ∧ 0 < sU q ∧ 0 < sV q := Filter.inter_mem
    (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) ((hsU_top.eventually (eventually_gt_atTop 0)).and
      (hsV_top.eventually (eventually_gt_atTop 0)))
  have hm_rpow : Tendsto (fun q : ℝ ↦ (m q) ^ (-α) / (1 - q)) (𝓝[<] (1 : ℝ))
      (𝓝 (cpos + cneg)⁻¹) := (min_self (cpos + cneg)⁻¹ ▸ (hUq.min hVq)).congr'
    (h1q.mono fun q ⟨⟨_, hq1⟩, hsUp, hsVp⟩ ↦ by
      rw [min_div_div_right (sub_pos.mpr hq1).le]; congr 1; dsimp only [m]
      rcases le_total (sU q) (sV q) with h | h
      · rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_nonpos hsUp h (by linarith))]
      · rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_nonpos hsVp h (by linarith))])
  have hlo : Tendsto (fun q : ℝ ↦ P.real {ω | m q < |Z₁ ω|} / (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    ((mul_inv_cancel₀ hcsum.ne') ▸ ((hZ_abs.comp (tendsto_atTop_mono
      (fun q ↦ le_max_left (sU q) (sV q)) hsU_top)).mul hm_rpow)).congr' (h1q.mono
        fun q ⟨_, hsUp, _⟩ ↦ by dsimp only [comp_apply]; rw [div_mul_div_cancel₀
          (Real.rpow_pos_of_pos (lt_of_lt_of_le hsUp (le_max_left _ _)) (-α)).ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (h1q.mono fun q ⟨⟨hq0, hq1⟩, _⟩ ↦ ?_) (Eventually.of_forall fun q ↦ chiFun_le_one P U V q)
  obtain ⟨hsetU, _⟩ := hqU hq0 hq1; obtain ⟨hsetV, hrealV⟩ := hqV hq0 hq1
  have hle {N W : Ω → ℝ} (hW : W = fun ω ↦ √(Z₁ ω ^ 2 + N ω ^ 2)) (ω) : |Z₁ ω| ≤ W ω :=
    hW ▸ Real.sqrt_sq_eq_abs (Z₁ ω) ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [chiFun_def]; dsimp only
  rw [show {ω | q < cdf (P.map V) (V ω)} = {ω | sV q < V ω} from congrArg (V ⁻¹' ·) hsetV, hrealV]
  exact div_le_div_of_nonneg_right (measureReal_mono (fun ω hω ↦
    ⟨(Set.ext_iff.mp hsetU (U ω)).mpr ((le_max_left _ _).trans_lt hω |>.trans_le (hle hU_eq ω)),
      (Set.ext_iff.mp hsetV (V ω)).mpr ((le_max_right _ _).trans_lt hω |>.trans_le
        (hle hV_eq ω))⟩) (measure_ne_top P _)) (sub_pos.mpr hq1).le

private lemma tendsto_chiBarFun_of_tendsto_chiFun_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    [IsProbabilityMeasure (P.map U)] [IsProbabilityMeasure (P.map V)]
    (hcU : Continuous (cdf (P.map U))) (hcV : Continuous (cdf (P.map V)))
    (hchi : Tendsto (chiFun P U V) (𝓝[<] (1 : ℝ)) (𝓝 1)) :
    Tendsto (chiBarFun P U V) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hlog_1m : Tendsto (fun q : ℝ ↦ Real.log (1 - q)) (𝓝[<] (1 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨sub_self (1 : ℝ) ▸
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ hq ↦ sub_pos.mpr hq⟩)
  have hlog_chi := Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto.comp hchi
  refine ((show (2 : ℝ) / (1 + 0) - 1 = 1 by norm_num) ▸ (((tendsto_const_nhds (x := (2 : ℝ))).div
    (tendsto_const_nhds.add (hlog_chi.div_atBot hlog_1m)) (by norm_num : (1 : ℝ) + 0 ≠ 0)).sub
    (tendsto_const_nhds (x := (1 : ℝ))))).congr' ?_
  filter_upwards [Filter.inter_mem (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))
    (hchi.eventually (Ioi_mem_nhds zero_lt_one))] with q ⟨⟨hq0, hq1⟩, hchi_pos⟩
  have h1q_pos := sub_pos.mpr hq1; have h1q_lt := sub_lt_self 1 hq0
  have hprob {W : Ω → ℝ} (hW : AEMeasurable W P) [IsProbabilityMeasure (P.map W)]
      (hcW : Continuous (cdf (P.map W))) : P.real {ω | q < cdf (P.map W) (W ω)} = 1 - q := by
    rw [show {ω | q < cdf (P.map W) (W ω)} = W ⁻¹' {x | q < cdf (P.map W) x} from rfl,
      Measure.real, ← Measure.map_apply_of_aemeasurable hW
        (measurableSet_lt measurable_const (cdf (P.map W)).mono.measurable), ← Measure.real]
    exact measureReal_cdf_gt_eq_one_sub hcW hq0 hq1
  rw [chiBarFun_def]; dsimp only
  rw [show P.real {ω | q < cdf (P.map U) (U ω) ∧ q < cdf (P.map V) (V ω)} =
      (1 - q) * chiFun P U V q by
    rw [chiFun_def]; dsimp only; rw [hprob hV hcV, mul_div_cancel₀ _ h1q_pos.ne'],
    hprob hU hcU, Real.log_mul h1q_pos.ne' hchi_pos.ne']
  have hden : Real.log (1 - q) + Real.log (chiFun P U V q) ≠ 0 := (add_neg_of_neg_of_nonpos
    (Real.log_neg h1q_pos h1q_lt) (Real.log_nonpos hchi_pos.le (chiFun_le_one P U V q))).ne
  simp only [Pi.div_apply, comp_apply]; field_simp [(Real.log_neg h1q_pos h1q_lt).ne, hden]

/-- **Complementary asymptotic tail dependence (`χ̄(q) → 1`) for `eq:XY_1`
(`ecc.tex:1752-1756`)**. -/
theorem chiOneOrthogonal_tendsto_chiBarFun_one {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ₁ φ₂ : H) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hortho : ⟪φ₁, φ₂⟫_ℝ = 0)
    {Z₁ N₁ N₂ : Ω → ℝ} (hZ₁_ae : AEMeasurable Z₁ P)
    (hNoAtoms : NullSingletonClass (P.map Z₁)) (hIndep₁ : IndepFun Z₁ N₁ P)
    (hIndep₂ : IndepFun Z₁ N₂ P) {α cpos cneg : ℝ} (hα : 0 < α) (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z₁ ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z₁ ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN₁ : MemLp N₁ p P) (hN₂ : MemLp N₂ p P) :
    Tendsto (chiBarFun P (fun ω ↦ ‖chiOneOrthogonalX φ₁ φ₂ Z₁ N₁ ω‖)
      (fun ω ↦ ‖chiOneOrthogonalY φ₁ φ₂ Z₁ N₂ ω‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  obtain ⟨hU_ae, _, hcU⟩ := aemeasurable_isProb_cont_cdf_sqrt_sq_add_sq
    (funext fun ω ↦ norm_chiOneOrthogonal_eq hφ₁ hφ₂ hortho (Z₁ ω) (N₁ ω))
    hZ₁_ae hN₁.aestronglyMeasurable.aemeasurable hIndep₁ hNoAtoms
  obtain ⟨hV_ae, _, hcV⟩ := aemeasurable_isProb_cont_cdf_sqrt_sq_add_sq
    (funext fun ω ↦ norm_chiOneOrthogonal_eq hφ₂ hφ₁ (by rw [real_inner_comm, hortho])
      (Z₁ ω) (N₂ ω)) hZ₁_ae hN₂.aestronglyMeasurable.aemeasurable hIndep₂ hNoAtoms
  exact tendsto_chiBarFun_of_tendsto_chiFun_one hU_ae hV_ae hcU hcV
    (chiOneOrthogonal_tendsto_chiFun_one φ₁ φ₂ hφ₁ hφ₂ hortho hZ₁_ae hNoAtoms hIndep₁ hIndep₂
      hα hcsum htend_pos htend_neg hp_top hαp hN₁ hN₂)

/-- Concrete `L^2([0, 1])` witness for `eq:XY_1` (`ecc.tex:1750-1757`), using `sinBasisLp 0, 1`,
`Z₁ ~ symmParetoMeasure α` (`2 < α`), and independent `N₁, N₂ ~ gaussianReal 0 (1 / 2)`. -/
theorem chiOneOrthogonal_concrete_L2_witness {α : ℝ} (hα : 2 < α) :
    let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let P : Measure (ℝ × (Fin 2 → ℝ)) :=
      (symmParetoMeasure α).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2))
    let φ₁ : H := sinBasisLp 0
    let φ₂ : H := sinBasisLp 1
    let X : ℝ × (Fin 2 → ℝ) → H := chiOneOrthogonalX φ₁ φ₂ Prod.fst (fun ω ↦ ω.2 0)
    let Y : ℝ × (Fin 2 → ℝ) → H := chiOneOrthogonalY φ₁ φ₂ Prod.fst (fun ω ↦ ω.2 1)
    BorelSpace H ∧
      (∀ j : Fin 2, HasLaw (fun ω : ℝ × (Fin 2 → ℝ) ↦ ω.2 j) (gaussianReal 0 (1 / 2)) P) ∧
      IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α (fun n : ℕ ↦ (n : ℝ) ^ α⁻¹)
        (chiOneOrthogonalExponentMeasure φ₁ φ₂
          (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
          (1 / 2) (1 / 2) α) ∧
      extremalCov (chiOneOrthogonalExponentMeasure φ₁ φ₂
        (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
        (1 / 2) (1 / 2) α) = 0 ∧
      extremalCorr (chiOneOrthogonalExponentMeasure φ₁ φ₂
        (orthonormal_sinBasisLp.norm_eq_one 0) (orthonormal_sinBasisLp.norm_eq_one 1)
        (1 / 2) (1 / 2) α) = 0 ∧
      Tendsto (fun z : ℝ ↦ survivalFun (P.map fun ω ↦ ‖X ω‖) z /
        survivalFun (P.map fun ω ↦ ‖Y ω‖) z) atTop (𝓝 1) ∧
      Tendsto (chiFun P (fun ω ↦ ‖X ω‖) (fun ω ↦ ‖Y ω‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) ∧
      Tendsto (chiBarFun P (fun ω ↦ ‖X ω‖) (fun ω ↦ ‖Y ω‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  intro H _ P φ₁ φ₂ X Y
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩; have hb : BorelSpace H := ⟨rfl⟩
  have hα_pos : 0 < α := (by linarith); have := isProbabilityMeasure_symmParetoMeasure hα_pos
  have hlaw_N (j : Fin 2) : HasLaw (fun ω : ℝ × (Fin 2 → ℝ) ↦ ω.2 j) (gaussianReal 0 (1 / 2)) P :=
    ⟨((measurable_pi_apply j).comp measurable_snd).aemeasurable,
      ((measurePreserving_eval _ j).comp measurePreserving_snd).map_eq⟩
  have hN := fun j ↦ memLp_gaussian_of_hasLaw α (hlaw_N j)
  have hind (j : Fin 2) : IndepFun (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ) (fun ω ↦ ω.2 j) P :=
    (indepFun_fst_snd_prod _ _).comp measurable_id (measurable_pi_apply j)
  have h0 := orthonormal_sinBasisLp.norm_eq_one 0; have h1 := orthonormal_sinBasisLp.norm_eq_one 1
  have hortho : ⟪φ₁, φ₂⟫_ℝ = 0 := orthonormal_sinBasisLp.inner_eq_zero (by decide)
  have hmZ := measurable_fst.aemeasurable (μ := P)
  have hmapZ : P.map Prod.fst = symmParetoMeasure α := measurePreserving_fst.map_eq
  have hZ₁_na := hmapZ.symm ▸ nullSingletonClass_symmParetoMeasure α
  have hpos := tendsto_symmPareto_pos hα_pos hmZ hmapZ
  have hneg := tendsto_symmPareto_neg hα_pos hmZ hmapZ
  have hp_lt : ENNReal.ofReal α < ENNReal.ofReal (α + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hc : (0 : ℝ) ≤ 1 / 2 := (by norm_num); have hcs : (0 : ℝ) < 1 / 2 + 1 / 2 := (by norm_num)
  have hrv := chiOneOrthogonal_isRegularlyVaryingAlong φ₁ φ₂ h0 h1 hmZ hα_pos hc hc hcs hpos
    hneg ENNReal.ofReal_ne_top hp_lt (hN 0) (hN 1)
  exact ⟨hb, hlaw_N, by simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] using hrv,
    (chiOneOrthogonal_extremalMoments φ₁ φ₂ h0 h1 hortho hα hc hc hcs).1,
    chiOneOrthogonal_extremalCorr_eq_zero φ₁ φ₂ h0 h1 hortho hα hc hc hcs,
    chiOneOrthogonal_tendsto_survivalFun_ratio_one φ₁ φ₂ h0 h1 hortho hmZ hα_pos hcs hpos hneg
      ENNReal.ofReal_ne_top hp_lt (hN 0) (hN 1),
    chiOneOrthogonal_tendsto_chiFun_one φ₁ φ₂ h0 h1 hortho hmZ hZ₁_na (hind 0) (hind 1) hα_pos
      hcs hpos hneg ENNReal.ofReal_ne_top hp_lt (hN 0) (hN 1),
    chiOneOrthogonal_tendsto_chiBarFun_one φ₁ φ₂ h0 h1 hortho hmZ hZ₁_na (hind 0) (hind 1)
      hα_pos hcs hpos hneg ENNReal.ofReal_ne_top hp_lt (hN 0) (hN 1)⟩

end ChiOneOrthogonal
end Papers.arxiv_2405_17318
end
end
