module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Convex
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2405_02625.Equilibrium
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Thermal Equilibrium Measure, Splitting Formula, and Next-Order Partition Bound

Formalizes Section 3 (Lemmas 3.2, 3.3, 3.5 and Corollary 3.4) of Padilla-Garza, Peilen, and Thoma
(`arXiv:2405.02625`):
- `refExpMeasure V α₀` and `thermalEnergy_eq_klDiv`: exponentially tilted reference measure
  `exp(-α₀ V(x)) dx` and identification of `thermalEnergy g V θ` with
  `InformationTheory.klDiv · (refExpMeasure V α₀)` for `θ ≥ α₀`;
- **Lemma 3.2** (`existsUnique_thermalEquilibriumMeasure`, `thermalEquilibriumMeasure`,
  `thermalNormalization`, `thermalDensity`, `thermal_euler_lagrange`,
  `thermalEquilibriumMeasure_eq_withDensity`): existence, uniqueness, strict positivity, and the
  Euler–Lagrange equation `μ_θ(x) = L_θ⁻¹ exp(-θ (2 h^{μ_θ}(x) + V(x)))`;
- **Lemma 3.3** (`thermalPotential`, `remainderFunctional`, `hamiltonian_splitting`): exact
  splitting of the `N`-particle Hamiltonian around `μ_θ`;
- **Corollary 3.4** (`nextOrderPartitionFunction`, `gibbsMeasure_eq_splitting`): rewriting of
  `gibbsMeasure g V N β` in terms of `μ_θ^{\otimes N}`, `remainderFunctional`, and `K_{N,β}^θ`;
- **Lemma 3.5** (`nextOrderPartitionFunction_gt_one`, `log_nextOrderPartitionFunction_pos`):
  positivity `log K_{N,β}^θ > 0` via relative entropy nonnegativity of `μ_θ^{\otimes N}` with
  respect to `gibbsMeasure g V N β`.

## Formalization notes

- In `main.tex` (`arXiv:2405.02625`), equation `(3.15)` places the
  closing parenthesis after `N \sum_{i=1}^N \zeta_\theta(x_i)` inside `N^2 (...)`, giving `N^3`
  instead of `N`. The consistent identity in Corollary 3.4 and Lemma 3.5 is
  `ℋ_N(X_N) = N^2 (ℰ_θ(μ_θ) + F_N(X_N, μ_θ)) + N ∑_{i=1}^N ζ_θ(x_i)` (`hamiltonian_splitting`).
- In the display equation after `(3.16)`, `main.tex` writes
  `K_{N,\beta}^\theta = Z_{N,\beta}^V / \exp(N^2 \beta \mathcal{E}_\theta(\mu_\theta))` without a
  minus sign in the denominator's exponent, whereas Corollary 3.4 and Lemma 3.5 use
  `K_{N,\beta}^\theta = Z_{N,\beta}^V / \exp(-N^2 \beta \mathcal{E}_\theta(\mu_\theta))`. We
  define `nextOrderPartitionFunction` with the consistent sign.
-/

@[expose] public section
noncomputable section

open Bornology Complex Filter Function InformationTheory MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Reference tilt measure and KL representation of `thermalEnergy` -/

section ReferenceMeasure
variable {d : ℕ}

private lemma withDensity_ofReal_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p q : α → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q) (hq_nonneg : ∀ x, 0 ≤ q x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (p x)).withDensity (fun x ↦ ENNReal.ofReal (q x)) =
      μ.withDensity fun x ↦ ENNReal.ofReal (q x * p x) := by
  rw [← withDensity_mul _ hp_meas.ennreal_ofReal hq_meas.ennreal_ofReal]
  congr 1 with x
  dsimp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hq_nonneg x), mul_comm]
private lemma volume_ac_withDensity_ofReal_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    μ ≪ μ.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hf_meas.ennreal_ofReal] at hπs
  have hae : ∀ᵐ x ∂μ.restrict s, False := by
    filter_upwards [hπs] with x hx; exact (ENNReal.ofReal_pos.mpr (hf_pos x)).ne' hx
  rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
private lemma withDensity_ofReal_pos_ball_pos {f : Space d → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) {r : ℝ} (hr : 0 < r) :
    0 < (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Metric.ball 0 r) := by
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
  refine (lintegral_pos_iff_support hf_meas.ennreal_ofReal).mpr ?_
  have hsupp : Function.support (fun x ↦ ENNReal.ofReal (f x)) = Set.univ := by
    ext x; simp [hf_pos x]
  rw [hsupp, Measure.restrict_apply_univ]; exact Metric.measure_ball_pos volume 0 hr
private lemma llr_withDensity_ofReal_pos {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (hμvol : μ ≪ volume) {f : Space d → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    llr μ (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ]
      fun x ↦ Real.log ((μ.rnDeriv volume x).toReal) - Real.log (f x) := by
  let R := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμR : μ ≪ R := hμvol.trans (volume_ac_withDensity_ofReal_pos hf_meas hf_pos)
  filter_upwards [hμvol.ae_le (Measure.rnDeriv_mul_rnDeriv (ν := R) hμR).symm,
    hμvol.ae_le (Measure.rnDeriv_withDensity₀ volume hf_meas.ennreal_ofReal.aemeasurable),
    Measure.rnDeriv_pos hμR, hμR.ae_le (Measure.rnDeriv_lt_top μ R)] with x h1 h2 hpos hlt
  have hprod : (μ.rnDeriv volume x).toReal = (μ.rnDeriv R x).toReal * f x := by
    rw [h1, Pi.mul_apply, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf_pos x).le]
  rw [llr_def, hprod, Real.log_mul (ENNReal.toReal_pos hpos.ne' hlt.ne).ne' (hf_pos x).ne']; ring
private lemma boltzmannEntropy_eq_coe_of_ac {μ : Measure (Space d)} (hμ : μ ≪ volume)
    (hlog : Integrable (fun x : Space d ↦
      (μ.rnDeriv volume x).toReal * Real.log ((μ.rnDeriv volume x).toReal)) volume) :
    boltzmannEntropy μ = ((∫ x : Space d,
      (μ.rnDeriv volume x).toReal * Real.log ((μ.rnDeriv volume x).toReal)) : ℝ) := by
  classical
  rw [boltzmannEntropy_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hμ, hlog⟩ h]

/-- Exponentially tilted reference measure `dR(x) = exp(-α₀ V(x)) dx`. -/
def refExpMeasure (V : Space d → ℝ) (α₀ : ℝ) : Measure (Space d) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))

/-- Definitional formula for `refExpMeasure`. -/
theorem refExpMeasure_def (V : Space d → ℝ) (α₀ : ℝ) :
    refExpMeasure V α₀ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-α₀ * V x)) :=
  rfl

/-- For an admissible confining potential `V` with threshold `α₀`, `refExpMeasure V α₀` is a
finite measure. -/
theorem isFiniteMeasure_refExpMeasure {V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) : IsFiniteMeasure (refExpMeasure V α₀) :=
  isFiniteMeasure_withDensity_ofReal hV.exp_integrable.hasFiniteIntegral

/-- The total mass `(refExpMeasure V α₀ Set.univ).toReal` is strictly positive. -/
theorem refExpMeasure_univ_pos {V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) : 0 < (refExpMeasure V α₀ Set.univ).toReal := by
  have hmeas : Measurable fun x : Space d ↦ Real.exp (-α₀ * V x) :=
    (measurable_const.mul hV.lsc.measurable).exp
  rw [refExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hmeas.aestronglyMeasurable]
  exact integral_exp_pos hV.exp_integrable
private lemma llr_refExpMeasure {V : Space d → ℝ} {α₀ : ℝ} (hV : IsAdmissiblePotential V α₀)
    {μ : Measure (Space d)} [IsProbabilityMeasure μ] (hμvol : μ ≪ volume) :
    llr μ (refExpMeasure V α₀) =ᵐ[μ] fun x ↦ Real.log ((μ.rnDeriv volume x).toReal) + α₀ * V x := by
  filter_upwards [llr_withDensity_ofReal_pos hμvol
    (measurable_const.mul hV.lsc.measurable).exp (fun _ ↦ Real.exp_pos _)] with x hx
  dsimp only [Pi.mul_apply] at hx; rw [refExpMeasure_def, hx, Real.log_exp]; ring
private lemma mul_log_add_mul_ge_sub_exp {γ c : ℝ} (hγ : 0 ≤ γ) :
    γ - Real.exp (-c) ≤ γ * Real.log γ + c * γ := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · simp [(Real.exp_pos (-c)).le]
  · have hkl : 0 ≤ klFun (γ * Real.exp c) := klFun_nonneg (by positivity)
    rw [klFun_apply, Real.log_mul hγpos.ne' (Real.exp_pos c).ne', Real.log_exp] at hkl
    have hmul := mul_nonneg (Real.exp_pos (-c)).le hkl
    have hrew : Real.exp (-c) * (γ * Real.exp c * (Real.log γ + c) + 1 - γ * Real.exp c) =
        (Real.exp (-c) * Real.exp c) * (γ * Real.log γ + c * γ - γ) + Real.exp (-c) := by ring
    rw [hrew, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul; linarith

/-- For a probability measure `μ` with `V ∈ L¹(μ)`, finiteness of `klDiv μ (refExpMeasure V α₀)`
is equivalent to finiteness of `boltzmannEntropy μ`. -/
theorem klDiv_refExpMeasure_ne_top_iff {V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) (μ : ProbabilityMeasure (Space d))
    (hVμ : Integrable V (μ : Measure (Space d))) :
    klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) ≠ ⊤ ↔
      boltzmannEntropy (μ : Measure (Space d)) ≠ ⊤ := by
  classical
  have hac_iff : (μ : Measure (Space d)) ≪ refExpMeasure V α₀ ↔ (μ : Measure (Space d)) ≪ volume :=
    ⟨fun h ↦ h.trans (withDensity_absolutelyContinuous _ _), fun h ↦ h.trans
      (volume_ac_withDensity_ofReal_pos (measurable_const.mul hV.lsc.measurable).exp
        fun _ ↦ Real.exp_pos _)⟩
  rw [klDiv_ne_top_iff, boltzmannEntropy_def]
  split_ifs with hbolt
  · simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, iff_true]
    refine ⟨hac_iff.mpr hbolt.1, ?_⟩
    rw [integrable_congr (llr_refExpMeasure hV hbolt.1)]
    exact ((integrable_toReal_rnDeriv_mul_iff hbolt.1).mp hbolt.2).add (hVμ.const_mul α₀)
  · simp only [ne_eq, not_true_eq_false, iff_false, not_and]
    intro hμR hllr
    have hμvol : (μ : Measure (Space d)) ≪ volume := hac_iff.mp hμR
    apply hbolt ⟨hμvol, (integrable_toReal_rnDeriv_mul_iff hμvol).mpr
      ((integrable_congr ((llr_refExpMeasure hV hμvol).mono fun x hx ↦ by
        rw [Pi.sub_apply]; dsimp only at hx ⊢; linarith)).mpr (hllr.sub (hVμ.const_mul α₀)))⟩

/-- Exact identification of `thermalEnergy g V θ μ` with relative entropy against
`refExpMeasure V α₀` for `θ ≥ α₀` and `V ∈ L¹(μ)`. -/
theorem thermalEnergy_eq_klDiv {g V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ ≤ θ)
    (μ : ProbabilityMeasure (Space d)) (hVμ : Integrable V (μ : Measure (Space d))) :
    thermalEnergy g V θ (μ : Measure (Space d)) = ((interactionEnergy g (μ : Measure (Space d)) +
        (1 - α₀ / θ) * ∫ x, V x ∂(μ : Measure (Space d)) -
        θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1) : ℝ) : EReal) +
      ((θ⁻¹ : ℝ) : EReal) *
        ((klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) : ℝ≥0∞) : EReal) := by
  classical
  have hθpos : 0 < θ := lt_of_lt_of_le hV.alpha_pos hθ
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθpos
  have _ : IsFiniteMeasure (refExpMeasure V α₀) := isFiniteMeasure_refExpMeasure hV
  let m : Measure (Space d) := μ
  have hm_prob : IsProbabilityMeasure m := μ.prop
  by_cases hbolt : boltzmannEntropy m = ⊤
  · rw [thermalEnergy_def, hbolt,
      by_contra fun hne ↦ ((klDiv_refExpMeasure_ne_top_iff hV μ hVμ).mp hne) hbolt,
      EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hθinv, EReal.coe_add_top, EReal.coe_add_top]
  · have hklne : klDiv m (refExpMeasure V α₀) ≠ ⊤ :=
      (klDiv_refExpMeasure_ne_top_iff hV μ hVμ).mpr hbolt
    have hbolt' := hbolt
    rw [boltzmannEntropy_def] at hbolt'
    split_ifs at hbolt' with hcond
    · obtain ⟨hμvol, hlog⟩ := hcond
      obtain ⟨hμR, hllr⟩ := klDiv_ne_top_iff.mp hklne
      have hkl_real : (klDiv m (refExpMeasure V α₀)).toReal =
          (∫ x, (m.rnDeriv volume x).toReal * Real.log ((m.rnDeriv volume x).toReal)) +
            α₀ * (∫ x, V x ∂m) + (refExpMeasure V α₀ Set.univ).toReal - 1 := by
        rw [toReal_klDiv hμR hllr, integral_congr_ae (llr_refExpMeasure hV hμvol),
          integral_add ((integrable_toReal_rnDeriv_mul_iff hμvol).mp hlog) (hVμ.const_mul α₀),
          integral_toReal_rnDeriv_mul hμvol, integral_const_mul, @probReal_univ _ _ m hm_prob]
        simp only [measureReal_def]
      rw [thermalEnergy_def, meanFieldEnergy_def, boltzmannEntropy_eq_coe_of_ac hμvol hlog,
        ← EReal.coe_ennreal_toReal hklne, ← EReal.coe_mul, ← EReal.coe_add, hkl_real]
      congr 1; field_simp [hθpos.ne']; ring
    · exact absurd rfl hbolt'

end ReferenceMeasure

/-! ### Lemma 3.2: Existence, uniqueness, and Euler–Lagrange equation for `μ_θ` -/

section ThermalEquilibrium

variable {d : ℕ}
private lemma integrable_kernel_prod {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ₁ μ₂ : Measure (Space d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Integrable (fun p : Space d × Space d ↦ g (p.1 - p.2)) (μ₁.prod μ₂) :=
  Integrable.of_bound (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (g 0) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
      exact hg.le_zero _)
private lemma integral_kernel_swap {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (m₁ m₂ : Measure (Space d)) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] :
    ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₂.prod m₁) =
      ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₁.prod m₂) := by
  rw [integral_prod _ (integrable_kernel_prod hg m₂ m₁),
    integral_prod _ (integrable_kernel_prod hg m₁ m₂),
    integral_integral_swap (integrable_kernel_prod hg m₂ m₁)]
  congr 1 with x; congr 1 with y; rw [← neg_sub, hg.even]
private lemma integral_potentialField_eq {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (m₁ m₂ : Measure (Space d)) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] :
    ∫ x : Space d, potentialField g m₁ x ∂m₂ =
      ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₁.prod m₂) := by
  rw [integral_prod _ (integrable_kernel_prod hg m₁ m₂),
    integral_integral_swap (integrable_kernel_prod hg m₁ m₂)]
  congr 1 with y; rw [potentialField_def]; congr 1 with x; rw [← neg_sub, hg.even]
private lemma continuous_potentialField {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] : Continuous (potentialField g μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ g 0)
    (fun x ↦ (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ ?_) (integrable_const (g 0))
    (ae_of_all _ fun y ↦ hg.continuous.comp (continuous_id.sub continuous_const))
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _

private lemma potentialField_nonneg {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) (x : Space d) : 0 ≤ potentialField g μ x :=
  integral_nonneg fun y ↦ hg.nonneg (x - y)
private lemma potentialField_le_zero {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (x : Space d) :
    potentialField g μ x ≤ g 0 := by
  rw [potentialField_def]
  simpa [integral_const] using integral_mono_of_nonneg (ae_of_all _ fun y ↦ hg.nonneg (x - y))
    (integrable_const (μ := μ) (g 0)) (ae_of_all _ fun y ↦ hg.le_zero (x - y))
private lemma integrable_potentialField_of_prob {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (m ν : Measure (Space d)) [IsProbabilityMeasure m] [IsProbabilityMeasure ν] :
    Integrable (potentialField g m) ν :=
  Integrable.of_bound (continuous_potentialField hg m).aestronglyMeasurable (g 0)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (potentialField_nonneg hg m x)]
      exact potentialField_le_zero hg m x)
private lemma integrable_mul_potentialField_volume {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    {μ : Measure (Space d)} [IsProbabilityMeasure μ] {f : Space d → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun x : Space d ↦ f x * (2 * potentialField g μ x)) volume :=
  (hf.bdd_mul ((continuous_potentialField hg μ).measurable.const_mul 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (potentialField_nonneg hg μ x))]
      exact mul_le_mul_of_nonneg_left (potentialField_le_zero hg μ x) zero_le_two)).congr
    (ae_of_all _ fun x ↦ mul_comm _ _)
private def interactionBcf {g : Space d → ℝ} (hg : IsWeaklyInteracting g) :
    (Space d × Space d) →ᵇ ℝ :=
  .mkOfBound ⟨fun p : Space d × Space d ↦ g (p.1 - p.2),
      hg.continuous.comp (continuous_fst.sub continuous_snd)⟩
    (g 0) fun p q ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      exact abs_sub_le_iff.2 ⟨by linarith [hg.nonneg (q.1 - q.2), hg.le_zero (p.1 - p.2)],
        by linarith [hg.nonneg (p.1 - p.2), hg.le_zero (q.1 - q.2)]⟩
private lemma continuous_interactionEnergy {g : Space d → ℝ} (hg : IsWeaklyInteracting g) :
    Continuous fun μ : ProbabilityMeasure (Space d) ↦ interactionEnergy g (μ : Measure (Space d)) :=
  ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (interactionBcf hg)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))).congr
    fun μ ↦ by simp [interactionEnergy_def, interactionBcf]
private lemma interactionEnergy_convex_comb {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (m₁ m₂ : Measure (Space d)) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (a b : ℝ≥0) :
    interactionEnergy g (a • m₁ + b • m₂) =
      (a : ℝ) ^ 2 * interactionEnergy g m₁ + (b : ℝ) ^ 2 * interactionEnergy g m₂ +
        2 * (a : ℝ) * (b : ℝ) * ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₁.prod m₂) := by
  have h11 := (integrable_kernel_prod hg m₁ m₁).smul_measure_nnreal (c := a ^ 2)
  have h12 := (integrable_kernel_prod hg m₁ m₂).smul_measure_nnreal (c := a * b)
  have h21 := (integrable_kernel_prod hg m₂ m₁).smul_measure_nnreal (c := b * a)
  have h22 := (integrable_kernel_prod hg m₂ m₂).smul_measure_nnreal (c := b ^ 2)
  rw [interactionEnergy_def, show (a • m₁ + b • m₂).prod (a • m₁ + b • m₂) =
      (a ^ 2) • (m₁.prod m₁) + (a * b) • (m₁.prod m₂) +
        (b * a) • (m₂.prod m₁) + (b ^ 2) • (m₂.prod m₂) by
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.prod_prod, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, ENNReal.coe_mul]; ring,
    integral_add_measure ((h11.add_measure h12).add_measure h21) h22,
    integral_add_measure (h11.add_measure h12) h21, integral_add_measure h11 h12,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_kernel_swap hg m₁ m₂, ← interactionEnergy_def, ← interactionEnergy_def]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, NNReal.coe_mul]; ring
private lemma interactionEnergy_convex {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ₁ μ₂ : ProbabilityMeasure (Space d)) : interactionEnergy g
        ((2⁻¹ : ℝ≥0) • (μ₁ : Measure (Space d)) + (2⁻¹ : ℝ≥0) • (μ₂ : Measure (Space d))) ≤
      2⁻¹ * interactionEnergy g (μ₁ : Measure (Space d)) +
        2⁻¹ * interactionEnergy g (μ₂ : Measure (Space d)) := by
  have hexp := interactionEnergy_convex_comb hg (μ₁ : Measure (Space d))
    (μ₂ : Measure (Space d)) 2⁻¹ 2⁻¹
  simp only [NNReal.coe_inv, NNReal.coe_ofNat] at hexp
  rcases eq_or_ne μ₁ μ₂ with rfl | hne
  · rw [hexp, ← interactionEnergy_def]; linarith
  · have hpos := interactionEnergy_sub_pos_of_ne hg hne; linarith
private lemma exists_ball_probMeasure {V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) (g : Space d → ℝ) (θ : ℝ) (R : ℕ) :
    ∃ μ₀ : ProbabilityMeasure (Space d),
      Integrable V (μ₀ : Measure (Space d)) ∧ thermalEnergy g V θ (μ₀ : Measure (Space d)) < ⊤ := by
  classical
  let B : Set (Space d) := Metric.closedBall 0 (R + 1)
  have hBmeas : MeasurableSet B := measurableSet_closedBall
  have hBcomp : IsCompact B := isCompact_closedBall 0 (R + 1)
  have hBpos : 0 < volume B :=
    (Metric.measure_ball_pos volume (0 : Space d) (Nat.cast_add_one_pos R)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hBfin : volume B < ⊤ := hBcomp.measure_lt_top
  let c : ℝ := (volume.real B)⁻¹
  have hcpos : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hBpos.ne' hBfin.ne)
  let m₀ : Measure (Space d) := (volume B)⁻¹ • volume.restrict B
  obtain ⟨M, hM⟩ := hV.bddAbove_compact B hBcomp
  have hVμ₀ : Integrable V m₀ := by
    rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr hBfin.ne)
      (ENNReal.inv_ne_top.mpr hBpos.ne'), ← IntegrableOn]
    refine IntegrableOn.of_bound hBfin hV.lsc.measurable.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hV.nonneg x)]
    exact le_trans (hM (mem_image_of_mem V hx)) (le_max_left M 0)
  have hwithD : m₀ = volume.withDensity (B.indicator fun _ ↦ ENNReal.ofReal c) := by
    rw [withDensity_indicator hBmeas, withDensity_const]
    simp [m₀, c, measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hBpos.ne' hBfin.ne),
      ENNReal.ofReal_toReal hBfin.ne]
  have hrn : m₀.rnDeriv volume =ᵐ[volume] B.indicator fun _ ↦ ENNReal.ofReal c :=
    hwithD ▸ Measure.rnDeriv_withDensity₀ volume (measurable_const.indicator hBmeas).aemeasurable
  have hlog : Integrable (fun x : Space d ↦
      (m₀.rnDeriv volume x).toReal * Real.log ((m₀.rnDeriv volume x).toReal)) volume := by
    have hae : (fun x : Space d ↦ (m₀.rnDeriv volume x).toReal *
        Real.log ((m₀.rnDeriv volume x).toReal)) =ᵐ[volume] B.indicator fun _ ↦ c * Real.log c := by
      filter_upwards [hrn] with x hx
      rw [hx]; by_cases hxs : x ∈ B <;> simp [hxs, ENNReal.toReal_ofReal hcpos.le]
    rw [integrable_congr hae, integrable_indicator_iff hBmeas]; exact integrableOn_const hBfin.ne
  refine ⟨⟨m₀, ⟨by simp [m₀, ENNReal.inv_mul_cancel hBpos.ne' hBfin.ne]⟩⟩, hVμ₀, ?_⟩
  change thermalEnergy g V θ m₀ < ⊤
  rw [thermalEnergy_def, boltzmannEntropy_eq_coe_of_ac
    (hwithD ▸ withDensity_absolutelyContinuous _ _) hlog, ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_top _
private noncomputable def extendedThermalEnergy (g V : Space d → ℝ) (α₀ θ : ℝ)
    (μ : ProbabilityMeasure (Space d)) : EReal :=
  ((interactionEnergy g (μ : Measure (Space d)) -
      θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1) : ℝ) : EReal) +
    (((ENNReal.ofReal (1 - α₀ / θ) * ∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure (Space d))) +
      ENNReal.ofReal θ⁻¹ * klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) : ℝ≥0∞) : EReal)
private lemma extendedThermalEnergy_eq_of_integrable {g V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ ≤ θ)
    (μ : ProbabilityMeasure (Space d)) (hVμ : Integrable V (μ : Measure (Space d))) :
    extendedThermalEnergy g V α₀ θ μ = thermalEnergy g V θ (μ : Measure (Space d)) := by
  have hθpos : 0 < θ := lt_of_lt_of_le hV.alpha_pos hθ
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθpos
  have hγ : 0 ≤ 1 - α₀ / θ := sub_nonneg.mpr ((div_le_one hθpos).mpr hθ)
  have hfinV : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure (Space d))) ≠ ⊤ := by
    have heq : (fun x : Space d ↦ ENNReal.ofReal (V x)) = fun x ↦ ‖V x‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV.nonneg x)]
    rw [heq]; exact hVμ.hasFiniteIntegral.ne
  rw [extendedThermalEnergy, thermalEnergy_eq_klDiv hV hθ μ hVμ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV.nonneg)
      hV.lsc.measurable.aestronglyMeasurable,
    EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left hγ, EReal.coe_ennreal_ofReal, max_eq_left hθinv.le,
    ← EReal.coe_ennreal_toReal hfinV, ← EReal.coe_mul, ← add_assoc, ← EReal.coe_add]
  congr 2; ring
private lemma lowerSemicontinuous_coe_add_ennreal {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) {g : α → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun x ↦ (f x : EReal) + (g x : EReal) := by
  intro x y hy
  cases y using EReal.rec with
  | bot => exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr fun hbot ↦
      EReal.coe_ne_bot (f z) (le_bot_iff.mp (by
        simpa [hbot] using add_le_add_right (EReal.coe_ennreal_nonneg (g z)) (f z : EReal)))
  | top => exact absurd hy not_top_lt
  | coe y =>
    have hex : ∃ r : ℝ, y < f x + r ∧ ∀ᶠ z in 𝓝 x, (r : EReal) ≤ (g z : EReal) := by
      rcases eq_or_ne (g x) ⊤ with hgx | hgx
      · refine ⟨y - f x + 1, by linarith, ?_⟩
        filter_upwards [hg x _ (hgx ▸ ENNReal.ofReal_lt_top)] with z hgz
        rcases eq_or_ne (g z) ⊤ with hgztop | hgztop
        · rw [hgztop]; exact le_top
        · rw [← EReal.coe_ennreal_toReal hgztop, EReal.coe_le_coe_iff]
          by_cases hr0 : 0 ≤ y - f x + 1
          · exact ((ENNReal.ofReal_lt_iff_lt_toReal hr0 hgztop).mp hgz).le
          · push Not at hr0; exact hr0.le.trans ENNReal.toReal_nonneg
      · rcases eq_or_ne (g x) 0 with hgx0 | hgx0
        · refine ⟨0, ?_, Filter.Eventually.of_forall fun z ↦ EReal.coe_ennreal_nonneg (g z)⟩
          change ((y : ℝ) : EReal) < (f x : EReal) + (g x : EReal) at hy
          rw [hgx0, EReal.coe_ennreal_zero, add_zero, EReal.coe_lt_coe_iff] at hy; linarith
        · have hgxpos : 0 < (g x).toReal := ENNReal.toReal_pos hgx0 hgx
          have hlt : y < f x + (g x).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_add, EReal.coe_ennreal_toReal hgx]; exact hy
          let δ : ℝ := min ((g x).toReal / 2) ((f x + (g x).toReal - y) / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hδ1 : δ ≤ (g x).toReal / 2 := min_le_left _ _
          have hδ2 : δ ≤ (f x + (g x).toReal - y) / 2 := min_le_right _ _
          have hrpos : 0 < (g x).toReal - δ := by linarith
          refine ⟨(g x).toReal - δ, by linarith, ?_⟩
          filter_upwards [hg x _
            ((ENNReal.ofReal_lt_iff_lt_toReal hrpos.le hgx).mpr (by linarith))] with z hgz
          rcases eq_or_ne (g z) ⊤ with hgztop | hgztop
          · rw [hgztop]; exact le_top
          · rw [← EReal.coe_ennreal_toReal hgztop, EReal.coe_le_coe_iff]
            exact ((ENNReal.ofReal_lt_iff_lt_toReal hrpos.le hgztop).mp hgz).le
    obtain ⟨r, hyr, hrg⟩ := hex
    let ε : ℝ := (f x + r - y) / 2
    filter_upwards [(hf.tendsto x).eventually
      (Ioi_mem_nhds (show f x - ε < f x by dsimp only [ε]; linarith)), hrg] with z hfz hrz
    calc ((y : ℝ) : EReal) < ((f z + r : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by dsimp only [ε] at hfz; linarith)
      _ = (f z : EReal) + (r : EReal) := EReal.coe_add _ _
      _ ≤ (f z : EReal) + (g z : EReal) := add_le_add_right hrz _
private lemma lowerSemicontinuous_extendedThermalEnergy {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ ≤ θ) :
    LowerSemicontinuous (extendedThermalEnergy g V α₀ θ) := by
  have hθpos : 0 < θ := lt_of_lt_of_le hV.alpha_pos hθ
  have h2 : LowerSemicontinuous fun μ : ProbabilityMeasure (Space d) ↦
      ENNReal.ofReal (1 - α₀ / θ) * ∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure (Space d)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
        (ENNReal.continuous_ofReal.comp_lowerSemicontinuous hV.lsc
          fun _ _ h ↦ ENNReal.ofReal_le_ofReal h))
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity))
  let Rfin : FiniteMeasure (Space d) := ⟨refExpMeasure V α₀, isFiniteMeasure_refExpMeasure hV⟩
  have h3 : LowerSemicontinuous fun μ : ProbabilityMeasure (Space d) ↦
      ENNReal.ofReal θ⁻¹ * klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (TauCeti.lowerSemicontinuous_klDiv_finiteMeasure.comp
        (ProbabilityMeasure.toFiniteMeasure_continuous.prodMk continuous_const :
          Continuous fun μ : ProbabilityMeasure (Space d) ↦ (μ.toFiniteMeasure, Rfin)))
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity))
  exact lowerSemicontinuous_coe_add_ennreal
    ((continuous_interactionEnergy hg).sub continuous_const) (h2.add h3)

/-- **Lemma 3.2 (Existence and uniqueness of the thermal equilibrium measure).**
For a weakly interacting pair kernel `g`, an admissible confining potential `V` with threshold `α₀`,
and `θ > α₀`, there is a unique probability measure `μ_θ` with `V ∈ L¹(μ_θ)` minimizing the
thermal free-energy functional `thermalEnergy g V θ`. -/
theorem existsUnique_thermalEquilibriumMeasure {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    ∃! μθ : ProbabilityMeasure (Space d), Integrable V (μθ : Measure (Space d)) ∧
        ∀ μ : ProbabilityMeasure (Space d), Integrable V (μ : Measure (Space d)) →
          thermalEnergy g V θ (μθ : Measure (Space d)) ≤
            thermalEnergy g V θ (μ : Measure (Space d)) := by
  classical
  have hθpos : 0 < θ := lt_trans hV.alpha_pos hθ
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθpos
  have hγ : 0 ≤ 1 - α₀ / θ := sub_nonneg.mpr ((div_le_one hθpos).mpr hθ.le)
  have _ : IsFiniteMeasure (refExpMeasure V α₀) := isFiniteMeasure_refExpMeasure hV
  obtain ⟨μ₀, hVμ₀, hEμ₀_lt⟩ := exists_ball_probMeasure hV g θ 0
  let C₀ : ℝ := (thermalEnergy g V θ (μ₀ : Measure (Space d))).toReal
  have hEμ₀_coe : thermalEnergy g V θ (μ₀ : Measure (Space d)) = (C₀ : EReal) := by
    refine (EReal.coe_toReal hEμ₀_lt.ne fun hbot ↦ ?_).symm
    rw [thermalEnergy_eq_klDiv hV hθ.le μ₀ hVμ₀] at hbot
    have hnonneg : (0 : EReal) ≤ ((θ⁻¹ : ℝ) : EReal) *
        ((klDiv (μ₀ : Measure (Space d)) (refExpMeasure V α₀) : ℝ≥0∞) : EReal) :=
      EReal.mul_nonneg (EReal.coe_nonneg.mpr hθinv.le) (EReal.coe_ennreal_nonneg _)
    exact EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ add_le_add_right hnonneg _))
  let S : Set (ProbabilityMeasure (Space d)) := {μ | Integrable V (μ : Measure (Space d)) ∧
      thermalEnergy g V θ (μ : Measure (Space d)) ≤ (C₀ : EReal)}
  have hμ₀S : μ₀ ∈ S := ⟨hVμ₀, hEμ₀_coe.le⟩
  let C_kl : ℝ := max 0 (θ * (C₀ + θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1)))
  have hkl_ne_top : ∀ μ : ProbabilityMeasure (Space d), Integrable V (μ : Measure (Space d)) →
      thermalEnergy g V θ (μ : Measure (Space d)) ≤ (C₀ : EReal) →
      klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) ≠ ⊤ := by
    intro μ hVμ hle htop
    rw [thermalEnergy_eq_klDiv hV hθ.le μ hVμ, htop, EReal.coe_ennreal_top,
      EReal.coe_mul_top_of_pos hθinv, EReal.coe_add_top] at hle
    exact absurd hle (by simp)
  have hkl_bound : ∀ μ ∈ S, klDiv (μ : Measure (Space d)) (refExpMeasure V α₀) ≤
      ENNReal.ofReal C_kl := by
    intro μ ⟨hVμ, hle⟩
    have hkl_ne := hkl_ne_top μ hVμ hle
    rw [thermalEnergy_eq_klDiv hV hθ.le μ hVμ, ← EReal.coe_ennreal_toReal hkl_ne,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hinter : 0 ≤ interactionEnergy g (μ : Measure (Space d)) :=
      integral_nonneg fun p ↦ hg.nonneg (p.1 - p.2)
    have hpot : 0 ≤ (1 - α₀ / θ) * ∫ x, V x ∂(μ : Measure (Space d)) :=
      mul_nonneg hγ (integral_nonneg hV.nonneg)
    have h2 := mul_le_mul_of_nonneg_left (show θ⁻¹ *
      (klDiv (μ : Measure (Space d)) (refExpMeasure V α₀)).toReal ≤
        C₀ + θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1) by linarith) hθpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hθpos.ne', one_mul] at h2
    rw [← ENNReal.ofReal_toReal hkl_ne]
    exact ENNReal.ofReal_le_ofReal (h2.trans (le_max_right _ _))
  obtain ⟨μθ, _, hmin_cl⟩ :=
    ((lowerSemicontinuous_extendedThermalEnergy hg hV hθ.le).lowerSemicontinuousOn
      (closure S)).exists_isMinOn ⟨μ₀, subset_closure hμ₀S⟩
      (isCompact_closure_of_isTightMeasureSet (IsTightMeasureSet.subset
        (TauCeti.isTightMeasureSet_setOf_klDiv_le
          (isTightMeasureSet_singleton (μ := refExpMeasure V α₀)) ENNReal.ofReal_ne_top)
        (by rintro _ ⟨μ, hμS, rfl⟩; exact ⟨inferInstance, hkl_bound μ hμS⟩)))
  have hμθ_le_μ₀ : extendedThermalEnergy g V α₀ θ μθ ≤ (C₀ : EReal) := by
    have h1 := hmin_cl (subset_closure hμ₀S); dsimp only [Set.mem_ofPred_eq] at h1
    rwa [extendedThermalEnergy_eq_of_integrable hV hθ.le μ₀ hVμ₀, hEμ₀_coe] at h1
  have hVμθ : Integrable V (μθ : Measure (Space d)) := by
    by_contra hnot
    have htopV : (∫⁻ x, ENNReal.ofReal (V x) ∂(μθ : Measure (Space d))) = ⊤ := by
      have heq : (fun x : Space d ↦ ENNReal.ofReal (V x)) = fun x ↦ ‖V x‖ₑ := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV.nonneg x)]
      rw [Integrable, and_iff_right hV.lsc.measurable.aestronglyMeasurable, HasFiniteIntegral,
        ← heq, lt_top_iff_ne_top, Classical.not_not] at hnot; exact hnot
    dsimp only [extendedThermalEnergy] at hμθ_le_μ₀
    rw [htopV, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr
        ((div_lt_one hθpos).mpr hθ))).ne', top_add, EReal.coe_ennreal_top,
      EReal.coe_add_top] at hμθ_le_μ₀
    exact absurd hμθ_le_μ₀ (by simp)
  have hμθ_le_C₀ : thermalEnergy g V θ (μθ : Measure (Space d)) ≤ (C₀ : EReal) := by
    rwa [extendedThermalEnergy_eq_of_integrable hV hθ.le μθ hVμθ] at hμθ_le_μ₀
  have hμθ_min : ∀ μ : ProbabilityMeasure (Space d), Integrable V (μ : Measure (Space d)) →
      thermalEnergy g V θ (μθ : Measure (Space d)) ≤
        thermalEnergy g V θ (μ : Measure (Space d)) := fun μ hVμ ↦ by
    by_cases hμS : μ ∈ S
    · have h1 := hmin_cl (subset_closure hμS); dsimp only [Set.mem_ofPred_eq] at h1
      rwa [extendedThermalEnergy_eq_of_integrable hV hθ.le μθ hVμθ,
        extendedThermalEnergy_eq_of_integrable hV hθ.le μ hVμ] at h1
    · simp only [S, Set.mem_ofPred_eq, hVμ, true_and, not_le] at hμS
      exact hμθ_le_C₀.trans hμS.le
  refine ⟨μθ, ⟨hVμθ, hμθ_min⟩, fun μ₁ ⟨hVμ₁, hμ₁_min⟩ ↦ ?_⟩
  by_contra hne_μ
  let m₁ : Measure (Space d) := μ₁
  let mθ : Measure (Space d) := μθ
  let m_mid : Measure (Space d) := (2⁻¹ : ℝ≥0) • m₁ + (2⁻¹ : ℝ≥0) • mθ
  let μ_mid : ProbabilityMeasure (Space d) := ⟨m_mid, ⟨by simp [m_mid,
    ENNReal.inv_two_add_inv_two]⟩⟩
  have hV_mid : Integrable V m_mid :=
    (hVμ₁.smul_measure ENNReal.coe_ne_top).add_measure (hVμθ.smul_measure ENNReal.coe_ne_top)
  have hE_eq : thermalEnergy g V θ m₁ = thermalEnergy g V θ mθ :=
    le_antisymm (hμ₁_min μθ hVμθ) (hμθ_min μ₁ hVμ₁)
  have hkl_θ_ne := hkl_ne_top μθ hVμθ hμθ_le_C₀
  have hkl_1_ne := hkl_ne_top μ₁ hVμ₁ (hE_eq ▸ hμθ_le_C₀)
  have hkl_strict := TauCeti.klDiv_smul_add_smul_lt (μ := m₁) (ν := mθ) (ρ := refExpMeasure V α₀)
    (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num) hkl_1_ne hkl_θ_ne
    (fun h ↦ hne_μ (Subtype.ext h))
  have hne_1 := ENNReal.mul_ne_top (a := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top hkl_1_ne
  have hne_θ := ENNReal.mul_ne_top (a := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top hkl_θ_ne
  have hkl_strict_real : (klDiv m_mid (refExpMeasure V α₀)).toReal <
      2⁻¹ * (klDiv m₁ (refExpMeasure V α₀)).toReal + 2⁻¹ * (klDiv mθ (refExpMeasure V α₀)).toReal
        := by
    have h := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨hne_1, hne_θ⟩) hkl_strict
    rwa [ENNReal.toReal_add hne_1 hne_θ, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hV_mid_int : ∫ x, V x ∂m_mid = 2⁻¹ * ∫ x, V x ∂m₁ + 2⁻¹ * ∫ x, V x ∂mθ := by
    have h1 := integral_add_measure
      (hVμ₁.smul_measure (c := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top)
      (hVμθ.smul_measure (c := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top)
    rw [integral_smul_measure, integral_smul_measure] at h1; dsimp only [m_mid, m₁, mθ]
    convert h1 using 2 <;> simp [ENNReal.toReal_inv]
  have hinter_mid := interactionEnergy_convex hg μ₁ μθ
  have hE_real : ∀ (ν : ProbabilityMeasure (Space d)) (hVν : Integrable V (ν : Measure (Space d)))
      (hkl : klDiv (ν : Measure (Space d)) (refExpMeasure V α₀) ≠ ⊤),
      thermalEnergy g V θ (ν : Measure (Space d)) = (((interactionEnergy g (ν : Measure (Space d)) +
          (1 - α₀ / θ) * ∫ x, V x ∂(ν : Measure (Space d)) -
          θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1) +
          θ⁻¹ * (klDiv (ν : Measure (Space d)) (refExpMeasure V α₀)).toReal) : ℝ) : EReal) :=
    fun ν hVν hkl ↦ by
      rw [thermalEnergy_eq_klDiv hV hθ.le ν hVν, ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_mul,
        ← EReal.coe_add]
  have hE1_coe := hE_real μ₁ hVμ₁ hkl_1_ne; have hEθ_coe := hE_real μθ hVμθ hkl_θ_ne
  rw [hE1_coe, hEθ_coe, EReal.coe_eq_coe_iff] at hE_eq
  have hle_mid := hμθ_min μ_mid hV_mid
  rw [hEθ_coe, hE_real μ_mid hV_mid (ne_top_of_lt (lt_trans hkl_strict
      (ENNReal.add_ne_top.mpr ⟨hne_1, hne_θ⟩).lt_top)), EReal.coe_le_coe_iff] at hle_mid
  change _ ≤ interactionEnergy g m_mid + (1 - α₀ / θ) * ∫ x, V x ∂m_mid -
    θ⁻¹ * ((refExpMeasure V α₀ Set.univ).toReal - 1) +
    θ⁻¹ * (klDiv m_mid (refExpMeasure V α₀)).toReal at hle_mid
  rw [hV_mid_int] at hle_mid
  have hkl_mul := mul_lt_mul_of_pos_left hkl_strict_real hθinv
  dsimp only [m_mid, m₁, mθ] at hle_mid hkl_mul; linarith

/-- The unique thermal equilibrium probability measure `μ_θ` minimizing `thermalEnergy g V θ`. -/
def thermalEquilibriumMeasure {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    ProbabilityMeasure (Space d) :=
  (existsUnique_thermalEquilibriumMeasure hg hV hθ).choose

/-- The confining potential `V` is integrable with respect to `thermalEquilibriumMeasure`. -/
theorem thermalEquilibriumMeasure_integrable_potential {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Integrable V (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) :=
  (existsUnique_thermalEquilibriumMeasure hg hV hθ).choose_spec.1.1

/-- `thermalEquilibriumMeasure` minimizes `thermalEnergy g V θ` over all probability measures
integrating `V`. -/
theorem thermalEquilibriumMeasure_isMin {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (μ : ProbabilityMeasure (Space d)) (hVμ : Integrable V (μ : Measure (Space d))) :
    thermalEnergy g V θ (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) ≤
      thermalEnergy g V θ (μ : Measure (Space d)) :=
  (existsUnique_thermalEquilibriumMeasure hg hV hθ).choose_spec.1.2 μ hVμ

/-- Uniqueness of `thermalEquilibriumMeasure` among minimizers integrating `V`. -/
theorem thermalEquilibriumMeasure_unique {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    {μ : ProbabilityMeasure (Space d)} (hVμ : Integrable V (μ : Measure (Space d)))
    (hmin : ∀ ν : ProbabilityMeasure (Space d), Integrable V (ν : Measure (Space d)) →
      thermalEnergy g V θ (μ : Measure (Space d)) ≤ thermalEnergy g V θ (ν : Measure (Space d))) :
    μ = thermalEquilibriumMeasure hg hV hθ :=
  (existsUnique_thermalEquilibriumMeasure hg hV hθ).choose_spec.2 μ ⟨hVμ, hmin⟩

/-- Normalization constant `L_θ = ∫ exp(-θ (2 h^{μ_θ}(x) + V(x))) dx`. -/
def thermalNormalization {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) : ℝ :=
  ∫ x : Space d, Real.exp
    (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x))

/-- Definitional formula for `thermalNormalization`. -/
theorem thermalNormalization_def {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    thermalNormalization hg hV hθ = ∫ x : Space d, Real.exp
      (-θ *
        (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x)) :=
  rfl

/-- Thermal equilibrium Lebesgue density
`μ_θ(x) = L_θ⁻¹ exp(-θ (2 h^{μ_θ}(x) + V(x)))`. -/
def thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) : ℝ :=
  (thermalNormalization hg hV hθ)⁻¹ * Real.exp
    (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x))

/-- **Euler–Lagrange equation** for the thermal equilibrium density (equation `\label{foc}`). -/
theorem thermal_euler_lagrange {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) : thermalDensity hg hV hθ x = (thermalNormalization hg hV hθ)⁻¹ * Real.exp
        (-θ * (2 * potentialField g
          (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x)) :=
  rfl

private lemma integrable_exp_thermal {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Integrable (fun x : Space d ↦ Real.exp (-θ *
      (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x)))
      volume := by
  have hθpos : 0 < θ := lt_trans hV.alpha_pos hθ
  let mθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
  refine hV.exp_integrable.mono' ((measurable_const.mul
    (((continuous_potentialField hg mθ).measurable.const_mul 2).add
      hV.lsc.measurable)).exp).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [potentialField_nonneg hg mθ x, hV.nonneg x]

/-- Positivity of the normalization constant `L_θ`. -/
theorem thermalNormalization_pos {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    0 < thermalNormalization hg hV hθ :=
  integral_exp_pos (integrable_exp_thermal hg hV hθ)

/-- Strict positivity of the thermal equilibrium density everywhere on `Space d`. -/
theorem thermalDensity_pos {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) : 0 < thermalDensity hg hV hθ x :=
  mul_pos (inv_pos.mpr (thermalNormalization_pos hg hV hθ)) (Real.exp_pos _)

private lemma integrable_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Integrable (thermalDensity hg hV hθ) volume :=
  (integrable_exp_thermal hg hV hθ).const_mul _

private lemma measurable_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    Measurable (thermalDensity hg hV hθ) :=
  measurable_const.mul ((measurable_const.mul
    (((continuous_potentialField hg _).measurable.const_mul 2).add hV.lsc.measurable)).exp)

private lemma integral_thermalDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    ∫ x : Space d, thermalDensity hg hV hθ x ∂volume = 1 := by
  simp only [thermalDensity, integral_const_mul]
  rw [← thermalNormalization]
  exact inv_mul_cancel₀ (thermalNormalization_pos hg hV hθ).ne'

/-- **Lemma 3.2 (Measure-density characterization).**
The thermal equilibrium measure `μ_θ` is absolutely continuous with respect to Lebesgue measure
with strictly positive density `thermalDensity hg hV hθ`. -/
theorem thermalEquilibriumMeasure_eq_withDensity {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ) :
    (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (thermalDensity hg hV hθ x) := by
  classical
  have hθpos : 0 < θ := lt_trans hV.alpha_pos hθ
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθpos
  let mθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
  let pθ : Space d → ℝ := thermalDensity hg hV hθ
  let Lθ : ℝ := thermalNormalization hg hV hθ
  have hLpos : 0 < Lθ := thermalNormalization_pos hg hV hθ
  have hpθ_pos : ∀ x, 0 < pθ x := thermalDensity_pos hg hV hθ
  have hpθ_meas : Measurable pθ := measurable_thermalDensity hg hV hθ
  let πθ : Measure (Space d) := volume.withDensity fun x ↦ ENNReal.ofReal (pθ x)
  have hπθ_prob : IsProbabilityMeasure πθ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ENNReal.ofReal_one,
      ← integral_thermalDensity hg hV hθ, ofReal_integral_eq_lintegral_ofReal
        (integrable_thermalDensity hg hV hθ) (ae_of_all _ fun x ↦ (hpθ_pos x).le)]⟩
  have hlog_pθ : ∀ x : Space d,
      Real.log (pθ x) = -Real.log Lθ - θ * (2 * potentialField g mθ x + V x) := fun x ↦ by
    simp only [pθ, thermalDensity, Lθ]
    rw [Real.log_mul (inv_ne_zero hLpos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  have hVμθ : Integrable V mθ := thermalEquilibriumMeasure_integrable_potential hg hV hθ
  obtain ⟨μ₀, hVμ₀, hEμ₀_lt⟩ := exists_ball_probMeasure hV g θ 0
  have hbolt_ne : boltzmannEntropy mθ ≠ ⊤ := fun htop ↦ by
    have hEθ_lt := lt_of_le_of_lt (thermalEquilibriumMeasure_isMin hg hV hθ μ₀ hVμ₀) hEμ₀_lt
    rw [thermalEnergy_def, htop, EReal.coe_mul_top_of_pos hθinv, EReal.coe_add_top] at hEθ_lt
    exact lt_irrefl _ hEθ_lt
  rw [boltzmannEntropy_def] at hbolt_ne
  split_ifs at hbolt_ne with hcond
  · obtain ⟨hmθ_ac, hρθ_log⟩ := hcond
    have hkl_piθ : ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], ν ≪ volume →
        Integrable V ν → Integrable (fun x : Space d ↦
          (ν.rnDeriv volume x).toReal * Real.log ((ν.rnDeriv volume x).toReal)) volume →
        klDiv ν πθ ≠ ⊤ ∧ (thermalEnergy g V θ ν).toReal = interactionEnergy g ν -
          2 * ∫ x, potentialField g mθ x ∂ν - θ⁻¹ * Real.log Lθ + θ⁻¹ * (klDiv ν πθ).toReal := by
      intro ν _ hν_ac hVν hν_log
      have hν_π : ν ≪ πθ := hν_ac.trans (volume_ac_withDensity_ofReal_pos hpθ_meas hpθ_pos)
      have hllr_ae : llr ν πθ =ᵐ[ν] fun x ↦ Real.log ((ν.rnDeriv volume x).toReal) + Real.log Lθ +
            θ * (2 * potentialField g mθ x + V x) := by
        filter_upwards [llr_withDensity_ofReal_pos hν_ac hpθ_meas hpθ_pos] with x hx
        rw [hx, hlog_pθ x]; ring
      have h_int1' : Integrable (fun x : Space d ↦
          Real.log ((ν.rnDeriv volume x).toReal) + Real.log Lθ) ν :=
        ((integrable_toReal_rnDeriv_mul_iff hν_ac).mp hν_log).add (integrable_const _)
      have h_int2' : Integrable (fun x : Space d ↦ θ * (2 * potentialField g mθ x + V x)) ν :=
        (((integrable_potentialField_of_prob hg mθ ν).const_mul 2).add hVν).const_mul θ
      have hllr_int := (integrable_congr hllr_ae).mpr (h_int1'.add h_int2')
      refine ⟨klDiv_ne_top_iff.mpr ⟨hν_π, hllr_int⟩, ?_⟩
      have hkl_val : (klDiv ν πθ).toReal =
          (∫ x, (ν.rnDeriv volume x).toReal * Real.log ((ν.rnDeriv volume x).toReal)) +
            Real.log Lθ + θ * (2 * ∫ x, potentialField g mθ x ∂ν + ∫ x, V x ∂ν) := by
        rw [toReal_klDiv hν_π hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
          integral_congr_ae hllr_ae, integral_add h_int1' h_int2',
          integral_add ((integrable_toReal_rnDeriv_mul_iff hν_ac).mp hν_log) (integrable_const _),
          integral_toReal_rnDeriv_mul hν_ac, integral_const, probReal_univ, one_smul,
          integral_const_mul,
          integral_add ((integrable_potentialField_of_prob hg mθ ν).const_mul 2) hVν,
          integral_const_mul]
      rw [thermalEnergy_def, meanFieldEnergy_def, boltzmannEntropy_eq_coe_of_ac hν_ac hν_log,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe, hkl_val]
      field_simp [hθpos.ne']; ring
    obtain ⟨hkl_mθ_ne, hEmθ_raw⟩ := hkl_piθ mθ hmθ_ac hVμθ hρθ_log
    have hpot_self : ∫ x, potentialField g mθ x ∂mθ = interactionEnergy g mθ :=
      (integral_potentialField_eq hg mθ mθ).trans (interactionEnergy_def g mθ).symm
    have hEmθ_eq : (thermalEnergy g V θ mθ).toReal =
        -interactionEnergy g mθ - θ⁻¹ * Real.log Lθ + θ⁻¹ * (klDiv mθ πθ).toReal := by
      rw [hEmθ_raw, hpot_self]; ring
    let B : ℕ → Set (Space d) := fun M ↦ Metric.closedBall 0 (M + 1)
    have hBmeas : ∀ M, MeasurableSet (B M) := fun _ ↦ measurableSet_closedBall
    have hBcomp : ∀ M, IsCompact (B M) := fun M ↦ isCompact_closedBall 0 (M + 1)
    have hkl_le_ball : ∀ M : ℕ, (klDiv mθ πθ).toReal ≤ -Real.log (πθ.real (B M)) := fun M ↦ by
      let Z_M : ℝ := πθ.real (B M)
      have hZM_pos : 0 < Z_M := ENNReal.toReal_pos
        ((withDensity_ofReal_pos_ball_pos hpθ_meas hpθ_pos (Nat.cast_add_one_pos M)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne' (measure_ne_top πθ (B M))
      have hπM_ne0 : πθ (B M) ≠ 0 := fun h0 ↦ by simp [Z_M, measureReal_def, h0] at hZM_pos
      have hπM_netop : πθ (B M) ≠ ⊤ := measure_ne_top πθ (B M)
      let ν_M : Measure (Space d) := (πθ (B M))⁻¹ • πθ.restrict (B M)
      have hνM_prob : IsProbabilityMeasure ν_M :=
        ⟨by simp [ν_M, ENNReal.inv_mul_cancel hπM_ne0 hπM_netop]⟩
      have hνM_withDensity : ν_M = πθ.withDensity ((B M).indicator fun _ ↦ (πθ (B M))⁻¹) := by
        refine Measure.ext fun s hs ↦ ?_
        rw [withDensity_apply _ hs, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply hs,
          smul_eq_mul, setLIntegral_indicator (hBmeas M) _, setLIntegral_const, Set.inter_comm]
      have hrn_νM_π : ν_M.rnDeriv πθ =ᵐ[πθ] (B M).indicator fun _ ↦ (πθ (B M))⁻¹ :=
        hνM_withDensity ▸ Measure.rnDeriv_withDensity₀ πθ
          (measurable_const.indicator (hBmeas M)).aemeasurable
      have hνM_π : ν_M ≪ πθ := hνM_withDensity ▸ withDensity_absolutelyContinuous _ _
      have hνM_ac : ν_M ≪ volume := hνM_π.trans (withDensity_absolutelyContinuous _ _)
      obtain ⟨Vmax, hVmax⟩ := hV.bddAbove_compact (B M) (hBcomp M)
      have hV_νM : Integrable V ν_M := by
        rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr hπM_netop)
          (ENNReal.inv_ne_top.mpr hπM_ne0), ← IntegrableOn]
        refine IntegrableOn.of_bound hπM_netop.lt_top hV.lsc.measurable.aestronglyMeasurable
          (max Vmax 0) ?_
        filter_upwards [ae_restrict_mem (hBmeas M)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hV.nonneg x)]
        exact le_trans (hVmax (mem_image_of_mem V hx)) (le_max_left Vmax 0)
      have hrn_νM_vol : ν_M.rnDeriv volume =ᵐ[volume]
          (B M).indicator fun x ↦ ENNReal.ofReal (Z_M⁻¹ * pθ x) := by
        filter_upwards [Measure.rnDeriv_mul_rnDeriv (ν := πθ) hνM_π,
          (volume_ac_withDensity_ofReal_pos hpθ_meas hpθ_pos).ae_le hrn_νM_π,
          Measure.rnDeriv_withDensity₀ volume hpθ_meas.ennreal_ofReal.aemeasurable] with x h1 h2 h3
        rw [← h1, Pi.mul_apply, h2, h3]
        by_cases hx : x ∈ B M
        · simp only [hx, Set.indicator_of_mem, Z_M, Measure.real]
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
            ENNReal.ofReal_inv_of_pos (x := (πθ (B M)).toReal) hZM_pos,
            ENNReal.ofReal_toReal hπM_netop]
        · simp [hx]
      have hνM_log : Integrable (fun x : Space d ↦ (ν_M.rnDeriv volume x).toReal *
          Real.log ((ν_M.rnDeriv volume x).toReal)) volume := by
        have hae : (fun x : Space d ↦ (ν_M.rnDeriv volume x).toReal *
            Real.log ((ν_M.rnDeriv volume x).toReal)) =ᵐ[volume]
            (B M).indicator fun x ↦ Z_M⁻¹ * pθ x * Real.log (Z_M⁻¹ * pθ x) := by
          filter_upwards [hrn_νM_vol] with x hx
          rw [hx]; by_cases hxB : x ∈ B M
          · simp [hxB,
              ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZM_pos.le) (hpθ_pos x).le)]
          · simp [hxB]
        rw [integrable_congr hae, integrable_indicator_iff (hBmeas M)]
        refine IntegrableOn.of_bound (hBcomp M).measure_lt_top ((measurable_const.mul hpθ_meas).mul
            (measurable_const.mul hpθ_meas).log).aestronglyMeasurable
          ((Z_M⁻¹ * Lθ⁻¹) * (|Real.log Z_M| + |Real.log Lθ| + θ * (2 * g 0 + max Vmax 0))) ?_
        filter_upwards [ae_restrict_mem (hBmeas M)] with x hx
        have hp_le : pθ x ≤ Lθ⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hLpos.le)
          (Real.exp_le_one_iff.mpr (by nlinarith [potentialField_nonneg hg mθ x, hV.nonneg x]))
        have hlog_abs : |Real.log (Z_M⁻¹ * pθ x)| ≤
            |Real.log Z_M| + |Real.log Lθ| + θ * (2 * g 0 + max Vmax 0) := by
          rw [Real.log_mul (inv_ne_zero hZM_pos.ne') (hpθ_pos x).ne', Real.log_inv, hlog_pθ x]
          have habsV : |2 * potentialField g mθ x + V x| ≤ 2 * g 0 + max Vmax 0 := by
            rw [abs_of_nonneg (by linarith [potentialField_nonneg hg mθ x, hV.nonneg x])]
            linarith [potentialField_le_zero hg mθ x, hVmax (mem_image_of_mem V hx),
              le_max_left Vmax 0]
          have htri1 := abs_add_le (-Real.log Z_M)
            (-Real.log Lθ - θ * (2 * potentialField g mθ x + V x))
          have htri2 := abs_sub (-Real.log Lθ) (θ * (2 * potentialField g mθ x + V x))
          rw [abs_neg] at htri1; rw [abs_neg, abs_mul, abs_of_pos hθpos] at htri2
          linarith [mul_le_mul_of_nonneg_left habsV hθpos.le]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZM_pos) (hpθ_pos x))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le (inv_nonneg.mpr hZM_pos.le))
          hlog_abs (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hZM_pos.le) (inv_nonneg.mpr hLpos.le))
      have hkl_νM_val : (klDiv ν_M πθ).toReal = -Real.log Z_M := by
        have hllr_νM : llr ν_M πθ =ᵐ[ν_M] fun _ ↦ -Real.log Z_M := by
          filter_upwards [hνM_π.ae_le hrn_νM_π,
            (ae_iff.mpr (by change ν_M (B M)ᶜ = 0; simp [ν_M,
              Measure.restrict_apply (hBmeas M).compl]) : ∀ᵐ x ∂ν_M, x ∈ B M)] with x h1 hxB
          change Real.log (ν_M.rnDeriv πθ x).toReal = -Real.log Z_M
          rw [h1, Set.indicator_of_mem hxB, ENNReal.toReal_inv, Real.log_inv]; rfl
        rw [toReal_klDiv hνM_π ((integrable_congr hllr_νM).mpr (integrable_const (μ := ν_M) _)),
          probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr_νM,
          integral_const, probReal_univ, one_smul]
      let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 2 : ℝ)
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
      have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦
        (div_lt_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have ht_zero : Tendsto t atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [t, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have hstep : ∀ n : ℕ, 0 ≤ t n * (interactionEnergy g ν_M -
          2 * ∫ x, potentialField g mθ x ∂ν_M + interactionEnergy g mθ) +
          θ⁻¹ * ((klDiv ν_M πθ).toReal - (klDiv mθ πθ).toReal) := fun n ↦ by
        let a : ℝ≥0 := ⟨1 - t n, sub_nonneg.mpr (ht_lt1 n).le⟩
        let b : ℝ≥0 := ⟨t n, (ht_pos n).le⟩
        have hab : a + b = 1 := NNReal.eq (sub_add_cancel 1 (t n))
        let m_n : Measure (Space d) := a • mθ + b • ν_M
        have hm_n_prob : IsProbabilityMeasure m_n := ⟨by simp [m_n, ← ENNReal.coe_add, hab]⟩
        have hm_n_ac : m_n ≪ volume := (hmθ_ac.smul_left a).add_left (hνM_ac.smul_left b)
        have hV_n : Integrable V m_n :=
          (hVμθ.smul_measure ENNReal.coe_ne_top).add_measure (hV_νM.smul_measure ENNReal.coe_ne_top)
        let u : Space d → ℝ := fun x ↦
          (1 - t n) * (mθ.rnDeriv volume x).toReal + t n * (ν_M.rnDeriv volume x).toReal
        have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦
          add_nonneg (mul_nonneg (sub_nonneg.mpr (ht_lt1 n).le) ENNReal.toReal_nonneg)
            (mul_nonneg (ht_pos n).le ENNReal.toReal_nonneg)
        have hrn_n : m_n.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (u x) := by
          filter_upwards [Measure.rnDeriv_add' (a • mθ) (b • ν_M) volume,
            Measure.rnDeriv_smul_left' mθ volume a, Measure.rnDeriv_smul_left' ν_M volume b,
            Measure.rnDeriv_lt_top mθ volume, Measure.rnDeriv_lt_top ν_M volume] with
            x hadd ha hb hθtop hMtop
          rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply,
            ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
            ← ENNReal.ofReal_toReal hθtop.ne, ← ENNReal.ofReal_toReal hMtop.ne,
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
              (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg)]; rfl
        have hmn_log : Integrable (fun x : Space d ↦ (m_n.rnDeriv volume x).toReal *
            Real.log ((m_n.rnDeriv volume x).toReal)) volume := by
          refine (integrable_of_le_of_le (((measurable_id.mul measurable_id.log).comp
              ((measurable_const.mul (Measure.measurable_rnDeriv mθ volume).ennreal_toReal).add
                (measurable_const.mul
                  (Measure.measurable_rnDeriv ν_M volume).ennreal_toReal))).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              change u x - Real.exp (-α₀ * V x) - α₀ * V x * u x ≤ u x * Real.log (u x)
              have h := mul_log_add_mul_ge_sub_exp (γ := u x) (c := α₀ * V x) (hu_nonneg x)
              rw [← neg_mul] at h; linarith)
            (ae_of_all _ fun x ↦ by
              change u x * Real.log (u x) ≤ (1 - t n) *
                ((mθ.rnDeriv volume x).toReal * Real.log ((mθ.rnDeriv volume x).toReal)) +
                t n * ((ν_M.rnDeriv volume x).toReal * Real.log ((ν_M.rnDeriv volume x).toReal))
              simpa only [smul_eq_mul, u] using Real.convexOn_mul_log.2
                (ENNReal.toReal_nonneg : 0 ≤ (mθ.rnDeriv volume x).toReal)
                (ENNReal.toReal_nonneg : 0 ≤ (ν_M.rnDeriv volume x).toReal)
                (sub_nonneg.mpr (ht_lt1 n).le) (ht_pos n).le (sub_add_cancel 1 (t n)))
            ((((Measure.integrable_toReal_rnDeriv (μ := mθ) (ν := volume)).const_mul (1 - t n)).add
              ((Measure.integrable_toReal_rnDeriv (μ := ν_M) (ν := volume)).const_mul
                (t n))).sub hV.exp_integrable |>.sub
              ((((((integrable_toReal_rnDeriv_mul_iff hmθ_ac).mpr hVμθ).const_mul (1 - t n)).add
                (((integrable_toReal_rnDeriv_mul_iff hνM_ac).mpr hV_νM).const_mul (t n))).const_mul
                α₀).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, u]; ring)))
            ((hρθ_log.const_mul (1 - t n)).add (hνM_log.const_mul (t n)))).congr ?_
          filter_upwards [hrn_n] with x hx
          change u x * Real.log (u x) = _; rw [hx, ENNReal.toReal_ofReal (hu_nonneg x)]
        obtain ⟨_, hEmn_eq⟩ := hkl_piθ m_n hm_n_ac hV_n hmn_log
        obtain ⟨hkl_νM_ne, _⟩ := hkl_piθ ν_M hνM_ac hV_νM hνM_log
        have hE_real_le : (thermalEnergy g V θ mθ).toReal ≤ (thermalEnergy g V θ m_n).toReal :=
          EReal.toReal_le_toReal (thermalEquilibriumMeasure_isMin hg hV hθ ⟨m_n, hm_n_prob⟩ hV_n)
            (by rw [thermalEnergy_def, boltzmannEntropy_eq_coe_of_ac hmθ_ac hρθ_log,
              ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
            (by rw [thermalEnergy_def, boltzmannEntropy_eq_coe_of_ac hm_n_ac hmn_log,
              ← EReal.coe_mul, ← EReal.coe_add]; exact (EReal.coe_lt_top _).ne)
        have hkl_conv : (klDiv m_n πθ).toReal ≤
            (1 - t n) * (klDiv mθ πθ).toReal + t n * (klDiv ν_M πθ).toReal := by
          have ha_top := ENNReal.mul_ne_top (a := (a : ℝ≥0∞)) ENNReal.coe_ne_top hkl_mθ_ne
          have hb_top := ENNReal.mul_ne_top (a := (b : ℝ≥0∞)) ENNReal.coe_ne_top hkl_νM_ne
          have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha_top, hb_top⟩)
            (TauCeti.klDiv_smul_add_smul_le (μ := mθ) (ν := ν_M) (ρ := πθ) hab)
          rwa [ENNReal.toReal_add ha_top hb_top, ENNReal.toReal_mul, ENNReal.toReal_mul] at hto
        have hinter_n : interactionEnergy g m_n = (1 - t n) ^ 2 * interactionEnergy g mθ +
            2 * (1 - t n) * t n * ∫ x, potentialField g mθ x ∂ν_M +
            (t n) ^ 2 * interactionEnergy g ν_M := by
          have h1 := interactionEnergy_convex_comb hg mθ ν_M a b
          rw [← integral_potentialField_eq hg mθ ν_M] at h1; dsimp only [m_n]; rw [h1]
          change (1 - t n) ^ 2 * _ + (t n) ^ 2 * _ + 2 * (1 - t n) * t n * _ = _; ring
        have hpot_n : ∫ x, potentialField g mθ x ∂m_n =
            (1 - t n) * interactionEnergy g mθ + t n * ∫ x, potentialField g mθ x ∂ν_M := by
          dsimp only [m_n]
          rw [integral_add_measure (integrable_potentialField_of_prob hg mθ mθ).smul_measure_nnreal
              (integrable_potentialField_of_prob hg mθ ν_M).smul_measure_nnreal,
            integral_smul_nnreal_measure, integral_smul_nnreal_measure, hpot_self]
          change (1 - t n) * _ + (t n) * _ = _; ring
        rw [hEmθ_eq, hEmn_eq, hinter_n, hpot_n] at hE_real_le
        have hkl_mul := mul_le_mul_of_nonneg_left hkl_conv hθinv.le
        exact nonneg_of_mul_nonneg_right (by linarith) (ht_pos n)
      have hlim_nonneg := ge_of_tendsto'
        (by simpa [zero_mul, zero_add] using (ht_zero.mul_const _).add tendsto_const_nhds) hstep
      have hdiff_nonneg := nonneg_of_mul_nonneg_right hlim_nonneg hθinv
      rw [hkl_νM_val] at hdiff_nonneg; linarith
    have hZ_tend : Tendsto (fun M : ℕ ↦ πθ.real (B M)) atTop (𝓝 1) := by
      have hmono : Monotone B := fun m n hmn x hx ↦ by
        change x ∈ Metric.closedBall 0 ((m : ℝ) + 1) at hx
        change x ∈ Metric.closedBall 0 ((n : ℝ) + 1)
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        exact hx.trans (by have := Nat.cast_le (α := ℝ).mpr hmn; linarith)
      have hmeas_tend := tendsto_measure_iUnion_atTop (μ := πθ) hmono
      have hunionB : (⋃ M : ℕ, B M) = Set.univ := by
        ext x; simp only [B, mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
        obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖; exact ⟨M, hM.trans (by linarith)⟩
      rw [hunionB, measure_univ] at hmeas_tend
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmeas_tend
    have hto0 : (klDiv mθ πθ).toReal = 0 := le_antisymm
      (ge_of_tendsto' (by simpa [Function.comp_def] using
        ((Real.continuousAt_log one_ne_zero).tendsto.neg).comp hZ_tend) hkl_le_ball)
      ENNReal.toReal_nonneg
    exact InformationTheory.klDiv_eq_zero_iff.mp
      (by rwa [ENNReal.toReal_eq_zero_iff, or_iff_left hkl_mθ_ne] at hto0)
  · exact absurd rfl hbolt_ne

end ThermalEquilibrium

/-! ### Lemma 3.3 and Corollary 3.4: Splitting formula and Gibbs measure rewrite -/

section Splitting

variable {d : ℕ}

/-- Thermal single-particle effective potential `ζ_θ(x) = -θ⁻¹ log μ_θ(x)`. -/
def thermalPotential {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) : ℝ :=
  -θ⁻¹ * Real.log (thermalDensity hg hV hθ x)

/-- Definitional formula for `thermalPotential`. -/
theorem thermalPotential_def {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) :
    thermalPotential hg hV hθ x = -θ⁻¹ * Real.log (thermalDensity hg hV hθ x) := rfl

/-- Fluctuation / remainder functional
`F_N(X_N, μ) = N⁻² ∑_{i ≠ j} g(x_i - x_j) + ℰ(μ) - 2 N⁻¹ ∑_{i=1}^N h^μ(x_i)`. -/
def remainderFunctional (g : Space d → ℝ) (μ : Measure (Space d)) {N : ℕ}
    (X : Fin N → Space d) : ℝ :=
  (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
    interactionEnergy g μ - 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, potentialField g μ (X i)

/-- Definitional formula for `remainderFunctional`. -/
theorem remainderFunctional_def (g : Space d → ℝ) (μ : Measure (Space d)) {N : ℕ}
    (X : Fin N → Space d) : remainderFunctional g μ X =
      (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
        interactionEnergy g μ - 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, potentialField g μ (X i) := rfl

/-- Next-order partition function
`K_{N,β}^θ = Z_{N,β}^V / exp(-N^2 β E_θ) = Z_{N,β}^V exp(N^2 β E_θ)`. -/
def nextOrderPartitionFunction (g V : Space d → ℝ) (N : ℕ) (β : ℝ) (Eθ : ℝ) : ℝ :=
  partitionFunction g V N β / Real.exp (-((N : ℝ) ^ 2 * β * Eθ))

/-- Definitional formula for `nextOrderPartitionFunction`. -/
theorem nextOrderPartitionFunction_def (g V : Space d → ℝ) (N : ℕ) (β : ℝ) (Eθ : ℝ) :
    nextOrderPartitionFunction g V N β Eθ =
      partitionFunction g V N β / Real.exp (-((N : ℝ) ^ 2 * β * Eθ)) := rfl

private lemma thermalPotential_eq_euler_lagrange {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    (x : Space d) :
    let μθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
    let Eθ : ℝ := (thermalEnergy g V θ μθ).toReal
    thermalPotential hg hV hθ x =
      2 * potentialField g μθ x + V x - interactionEnergy g μθ - Eθ := by
  classical
  have hθne : θ ≠ 0 := (lt_trans hV.alpha_pos hθ).ne'
  let μθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
  let Lθ : ℝ := thermalNormalization hg hV hθ
  have hLpos : 0 < Lθ := thermalNormalization_pos hg hV hθ
  have hlog_p : ∀ y : Space d, Real.log (thermalDensity hg hV hθ y) =
      -Real.log Lθ - θ * (2 * potentialField g μθ y + V y) := fun y ↦ by
    rw [thermal_euler_lagrange, Real.log_mul (inv_ne_zero hLpos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]; ring
  have hdens_eq : μθ = volume.withDensity fun y ↦ ENNReal.ofReal (thermalDensity hg hV hθ y) :=
    thermalEquilibriumMeasure_eq_withDensity hg hV hθ
  have hmθ_ac : μθ ≪ volume := hdens_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn : μθ.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (thermalDensity hg hV hθ y) :=
    hdens_eq ▸ Measure.rnDeriv_withDensity₀ volume
      (measurable_thermalDensity hg hV hθ).ennreal_ofReal.aemeasurable
  have hp_int := integrable_thermalDensity hg hV hθ
  have hpotV_int : Integrable (fun y ↦
      thermalDensity hg hV hθ y * (2 * potentialField g μθ y + V y)) volume :=
    ((integrable_mul_potentialField_volume hg (μ := μθ) hp_int).add
      (((integrable_toReal_rnDeriv_mul_iff hmθ_ac).mpr
        (thermalEquilibriumMeasure_integrable_potential hg hV hθ)).congr (by
          filter_upwards [hrn] with y hy
          rw [hy, ENNReal.toReal_ofReal (thermalDensity_pos hg hV hθ y).le]))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
  have hlog_fn : (fun y : Space d ↦
      thermalDensity hg hV hθ y * Real.log (thermalDensity hg hV hθ y)) =
      fun y ↦ (-Real.log Lθ) * thermalDensity hg hV hθ y -
        θ * (thermalDensity hg hV hθ y * (2 * potentialField g μθ y + V y)) := by
    ext y; rw [hlog_p y]; ring
  have hae_rn : (fun y : Space d ↦
      (μθ.rnDeriv volume y).toReal * Real.log ((μθ.rnDeriv volume y).toReal)) =ᵐ[volume]
      fun y ↦ thermalDensity hg hV hθ y * Real.log (thermalDensity hg hV hθ y) := by
    filter_upwards [hrn] with y hy
    rw [hy, ENNReal.toReal_ofReal (thermalDensity_pos hg hV hθ y).le]
  have hmu_eq : ∫ y : Space d,
      thermalDensity hg hV hθ y * (2 * potentialField g μθ y + V y) ∂volume =
      2 * interactionEnergy g μθ + ∫ y, V y ∂μθ := by
    let q : Space d → ℝ≥0 := fun y ↦ ⟨thermalDensity hg hV hθ y, (thermalDensity_pos hg hV hθ y).le⟩
    have h1 := integral_withDensity_eq_integral_smul (μ := volume) (f := q)
      (measurable_thermalDensity hg hV hθ).subtype_mk (fun y ↦ 2 * potentialField g μθ y + V y)
    rw [← show μθ = volume.withDensity fun y ↦ (q y : ℝ≥0∞) by
      rw [hdens_eq]; congr 1 with y; exact ENNReal.ofReal_eq_coe_nnreal (q y).2] at h1
    change ∫ x, 2 * potentialField g μθ x + V x ∂μθ =
      ∫ x, thermalDensity hg hV hθ x * (2 * potentialField g μθ x + V x) ∂volume at h1
    rw [← h1, integral_add ((integrable_potentialField_of_prob hg μθ μθ).const_mul 2)
      (thermalEquilibriumMeasure_integrable_potential hg hV hθ), integral_const_mul,
      (integral_potentialField_eq hg μθ μθ).trans (interactionEnergy_def g μθ).symm]
  have hEθ : (thermalEnergy g V θ μθ).toReal = interactionEnergy g μθ + ∫ y, V y ∂μθ +
      θ⁻¹ * (-Real.log Lθ - θ * (2 * interactionEnergy g μθ + ∫ y, V y ∂μθ)) := by
    rw [thermalEnergy_def, meanFieldEnergy_def, boltzmannEntropy_eq_coe_of_ac hmθ_ac
        ((integrable_congr hae_rn).mpr
          (hlog_fn ▸ (hp_int.const_mul _).sub (hpotV_int.const_mul θ))),
      ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe, integral_congr_ae hae_rn, hlog_fn,
      integral_sub (hp_int.const_mul _) (hpotV_int.const_mul θ),
      integral_const_mul, integral_const_mul, integral_thermalDensity hg hV hθ, mul_one, hmu_eq]
  dsimp only; rw [hEθ, thermalPotential_def, hlog_p x]; field_simp [hθne]; ring

/-- **Lemma 3.3 (Thermal splitting formula).**
For `1 ≤ N` and `α₀ < θ`, writing `μ_θ := thermalEquilibriumMeasure hg hV hθ` and
`E_θ := (thermalEnergy g V θ (μ_θ : Measure (Space d))).toReal`, the `N`-particle Hamiltonian
splits around `μ_θ` as
`ℋ_N(X_N) = N^2 (ℰ_θ(μ_θ) + F_N(X_N, μ_θ)) + N ∑_{i=1}^N ζ_θ(x_i)`. -/
theorem hamiltonian_splitting {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) {θ : ℝ} (hθ : α₀ < θ)
    {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Space d) :
    let μθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
    let Eθ : ℝ := (thermalEnergy g V θ μθ).toReal
    hamiltonian g V X = (N : ℝ) ^ 2 * (Eθ + remainderFunctional g μθ X) +
        (N : ℝ) * ∑ i : Fin N, thermalPotential hg hV hθ (X i) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [hamiltonian_def, remainderFunctional_def]
  simp_rw [fun i ↦ show V (X i) = thermalPotential hg hV hθ (X i) -
      2 * potentialField g (thermalEquilibriumMeasure hg hV hθ) (X i) +
      interactionEnergy g (thermalEquilibriumMeasure hg hV hθ) +
      (thermalEnergy g V θ (thermalEquilibriumMeasure hg hV hθ)).toReal by
    have h1 := thermalPotential_eq_euler_lagrange hg hV hθ (X i); dsimp only at h1; linarith,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]; ring

/-- **Corollary 3.4 (Gibbs measure rewrite).**
For `1 ≤ N`, `0 < β`, and `α₀ < (N : ℝ) * β`, setting `θ := (N : ℝ) * β`,
`μ_θ := thermalEquilibriumMeasure hg hV hθ`, and `E_θ := (thermalEnergy g V θ μ_θ).toReal`,
the canonical Gibbs measure has density
`(K_{N,β}^θ)⁻¹ exp(-N^2 β F_N(X_N, μ_θ)) ∏_{i=1}^N μ_θ(x_i)`
with respect to Lebesgue measure on `(ℝ^d)^N`. -/
theorem gibbsMeasure_eq_splitting {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β) :
    let μθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
    let Eθ : ℝ := (thermalEnergy g V ((N : ℝ) * β) μθ).toReal
    gibbsMeasure g V N β =
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
        ENNReal.ofReal ((nextOrderPartitionFunction g V N β Eθ)⁻¹ *
          Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X) *
          ∏ i : Fin N, thermalDensity hg hV hθ (X i)) := by
  have hθne : ((N : ℝ) * β) ≠ 0 := (lt_trans hV.alpha_pos hθ).ne'
  rw [gibbsMeasure_def]; congr 1 with X; congr 1
  have hsplit := hamiltonian_splitting hg hV hθ hN X; dsimp only at hsplit ⊢
  rw [hsplit, nextOrderPartitionFunction_def, inv_div, div_eq_mul_inv,
    show -β * ((N : ℝ) ^ 2 *
        ((thermalEnergy g V ((N : ℝ) * β) (thermalEquilibriumMeasure hg hV hθ)).toReal +
          remainderFunctional g (thermalEquilibriumMeasure hg hV hθ) X) +
        (N : ℝ) * ∑ i : Fin N, thermalPotential hg hV hθ (X i)) =
      (-((N : ℝ) ^ 2 * β *
        (thermalEnergy g V ((N : ℝ) * β) (thermalEquilibriumMeasure hg hV hθ)).toReal)) +
      (-(N : ℝ) ^ 2 * β * remainderFunctional g (thermalEquilibriumMeasure hg hV hθ) X) +
      ∑ i : Fin N, Real.log (thermalDensity hg hV hθ (X i)) by
      simp_rw [thermalPotential_def, ← Finset.mul_sum]; field_simp [hθne]; ring,
    Real.exp_add, Real.exp_add, Real.exp_sum,
    Finset.prod_congr rfl fun i _ ↦ Real.exp_log (thermalDensity_pos hg hV hθ (X i))]; ring

end Splitting

/-! ### Lemma 3.5: Positivity of `log K_{N,β}^θ` -/

section NextOrderPartition

variable {d : ℕ}

private lemma measurable_hamiltonian {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) (N : ℕ) :
    Measurable (hamiltonian g V : (Fin N → Space d) → ℝ) := by
  rw [funext (hamiltonian_def g V)]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    hg.continuous.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hV.lsc.measurable.comp (measurable_pi_apply i)))

private lemma integrable_pi_volume_prod {N : ℕ} {f : Space d → ℝ} (hf : Integrable f volume) :
    Integrable (fun X : Fin N → Space d ↦ ∏ i : Fin N, f (X i))
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))) := by
  induction N with
  | zero => exact integrable_const 1
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Space d) 0
    rw [show (fun X : Fin (N + 1) → Space d ↦ ∏ i : Fin (N + 1), f (X i)) =
        (fun p : Space d × (Fin N → Space d) ↦ f p.1 * ∏ j : Fin N, f (p.2 j)) ∘ e by
      ext X; dsimp only [Function.comp_apply]; rw [Fin.prod_univ_succ]; rfl]
    exact ((measurePreserving_piFinSuccAbove
      (μ := fun _ : Fin (N + 1) ↦ (volume : Measure (Space d))) 0).integrable_comp_emb
      e.measurableEmbedding).mpr (hf.mul_prod ih)

/-- Strict positivity of the partition function `Z_{N,β}^V` whenever `α₀ ≤ N β`. -/
theorem partitionFunction_pos {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} {β : ℝ} (hβ : 0 < β) (hθ : α₀ ≤ (N : ℝ) * β) : 0 < partitionFunction g V N β := by
  rw [partitionFunction_def]
  refine integral_exp_pos ((integrable_pi_volume_prod (N := N) hV.exp_integrable).mono'
    ((measurable_const.mul (measurable_hamiltonian hg hV N)).exp.aestronglyMeasurable) ?_)
  filter_upwards with X
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, Real.exp_le_exp,
    hamiltonian_def]
  have hg_sum : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg.nonneg _
  calc -β * ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
        (N : ℝ) * ∑ i : Fin N, V (X i))
      ≤ -β * ((N : ℝ) * ∑ i : Fin N, V (X i)) := by nlinarith
    _ = ∑ i : Fin N, -((N : ℝ) * β) * V (X i) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin N, -α₀ * V (X i) := Finset.sum_le_sum fun i _ ↦ by nlinarith [hV.nonneg (X i)]

/-- The canonical Gibbs measure `gibbsMeasure g V N β` is a probability measure whenever
`α₀ ≤ N β`. -/
theorem isProbabilityMeasure_gibbsMeasure {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} {β : ℝ} (hβ : 0 < β) (hθ : α₀ ≤ (N : ℝ) * β) :
    IsProbabilityMeasure (gibbsMeasure g V N β) := by
  have hZpos := partitionFunction_pos hg hV hβ hθ
  refine ⟨?_⟩
  rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint1 : ∫ X : Fin N → Space d,
      Real.exp (-β * hamiltonian g V X) / partitionFunction g V N β ∂Measure.pi (fun _ ↦ volume) =
      1 := by rw [integral_div, ← partitionFunction_def, div_self hZpos.ne']
  rw [← ENNReal.ofReal_one, ← hint1,
    ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hint1)
      (ae_of_all _ fun X ↦ div_nonneg (Real.exp_pos _).le hZpos.le)]

private lemma pi_withDensity_eq {N : ℕ} {f : Space d → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) :
    Measure.pi (fun _ : Fin N ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
        ENNReal.ofReal (∏ i : Fin N, f (X i)) := by
  have _ : SigmaFinite (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hpi : ∀ (M : ℕ) (s : Fin M → Set (Space d)), (∀ i, MeasurableSet (s i)) →
      (Measure.pi (fun _ : Fin M ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
        (Set.univ.pi s) =
      ((Measure.pi (fun _ : Fin M ↦ (volume : Measure (Space d)))).withDensity fun X ↦
        ∏ i : Fin M, ENNReal.ofReal (f (X i))) (Set.univ.pi s) := by
    intro M; induction M with
    | zero => intro s _; simp
    | succ M ih =>
      intro s hs
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
        ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Space d) 0
      let g_prod : Space d × (Fin M → Space d) → ℝ≥0∞ := fun p ↦
        ((s 0).indicator (fun x ↦ ENNReal.ofReal (f x)) p.1) *
          ((Set.univ.pi (fun j : Fin M ↦ s j.succ)).indicator
            (fun Y ↦ ∏ j : Fin M, ENNReal.ofReal (f (Y j))) p.2)
      have hcomp_fn : ∀ X : Fin (M + 1) → Space d, (Set.univ.pi s).indicator
            (fun X : Fin (M + 1) → Space d ↦ ∏ i : Fin (M + 1), ENNReal.ofReal (f (X i))) X =
          g_prod (e X) := fun X ↦ by
        dsimp only [g_prod]; change (Set.univ.pi s).indicator _ X =
          (s 0).indicator (fun x ↦ ENNReal.ofReal (f x)) (X 0) *
            (Set.univ.pi (fun j : Fin M ↦ s j.succ)).indicator
              (fun Y ↦ ∏ j : Fin M, ENNReal.ofReal (f (Y j))) (fun j : Fin M ↦ X j.succ)
        by_cases hx0 : X 0 ∈ s 0
        · by_cases hxrest : (fun j : Fin M ↦ X j.succ) ∈ Set.univ.pi (fun j ↦ s j.succ)
          · have hxall : X ∈ Set.univ.pi s := fun i _ ↦ Fin.cases hx0 (fun j ↦ hxrest j trivial) i
            rw [Set.indicator_of_mem hxall, Set.indicator_of_mem hx0, Set.indicator_of_mem hxrest,
              Fin.prod_univ_succ]
          · have hxall : X ∉ Set.univ.pi s := fun h ↦ hxrest fun j _ ↦ h j.succ trivial
            rw [Set.indicator_of_notMem hxall, Set.indicator_of_notMem hxrest, mul_zero]
        · have hxall : X ∉ Set.univ.pi s := fun h ↦ hx0 (h 0 trivial)
          rw [Set.indicator_of_notMem hxall, Set.indicator_of_notMem hx0, zero_mul]
      have hmeas_rest :
          Measurable fun Y : Fin M → Space d ↦ ∏ j : Fin M, ENNReal.ofReal (f (Y j)) :=
        Finset.measurable_prod _ fun j _ ↦ hf_meas.ennreal_ofReal.comp (measurable_pi_apply j)
      rw [lintegral_congr hcomp_fn, (measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (M + 1) ↦ (volume : Measure (Space d))) 0).lintegral_comp_emb
        e.measurableEmbedding]
      dsimp only [g_prod]
      rw [lintegral_prod_mul (hf_meas.ennreal_ofReal.indicator (hs 0)).aemeasurable
        (hmeas_rest.indicator (MeasurableSet.univ_pi fun j : Fin M ↦ hs j.succ)).aemeasurable,
        lintegral_indicator (hs 0),
        lintegral_indicator (MeasurableSet.univ_pi fun j : Fin M ↦ hs j.succ),
        ← withDensity_apply _ (hs 0),
        ← withDensity_apply _ (MeasurableSet.univ_pi fun j : Fin M ↦ hs j.succ),
        ← ih (fun j : Fin M ↦ s j.succ) (fun j : Fin M ↦ hs j.succ),
        Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_succ]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [← Measure.pi_pi (fun _ : Fin N ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) s,
    show ((Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
      ENNReal.ofReal (∏ i : Fin N, f (X i))) (Set.univ.pi s) =
      ((Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
        ∏ i : Fin N, ENNReal.ofReal (f (X i))) (Set.univ.pi s) by
      congr 2 with X; exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hf_pos (X i)).le]
  exact (hpi N s hs).symm

private lemma map_pi_eval {N : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] (i : Fin N) :
    (Measure.pi (fun _ : Fin N ↦ μ)).map (fun X : Fin N → Space d ↦ X i) = μ := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  have hpre : (fun X : Fin N → Space d ↦ X i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ : Fin N ↦ Set.univ) i s) := by
    ext X; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h k ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hki : k = i
    · subst hki; simpa using h
    · simp [hki]
  rw [Measure.map_apply (measurable_pi_apply i) hs, hpre,
    Measure.pi_pi (fun _ : Fin N ↦ μ) (Function.update (fun _ : Fin N ↦ Set.univ) i s),
    Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma integrable_and_integral_comp_of_map_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {Q : Measure β} {f : α → β} (hf : Measurable f)
    (hmap : P.map f = Q) {ψ : β → ℝ} (hψ : Integrable ψ Q) :
    Integrable (fun x ↦ ψ (f x)) P ∧ ∫ x, ψ (f x) ∂P = ∫ y, ψ y ∂Q := by
  have haes : AEStronglyMeasurable ψ (P.map f) := hmap ▸ hψ.aestronglyMeasurable
  exact ⟨(integrable_map_measure haes hf.aemeasurable).mp (hmap ▸ hψ),
    by rw [← integral_map hf.aemeasurable haes, hmap]⟩

private lemma integral_pi_eval {N : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (i : Fin N) {φ : Space d → ℝ} (hφ : Integrable φ μ) :
    Integrable (fun X : Fin N → Space d ↦ φ (X i)) (Measure.pi (fun _ : Fin N ↦ μ)) ∧
    ∫ X : Fin N → Space d, φ (X i) ∂Measure.pi (fun _ : Fin N ↦ μ) = ∫ x, φ x ∂μ :=
  integrable_and_integral_comp_of_map_eq (measurable_pi_apply i) (map_pi_eval μ i) hφ

private lemma integral_pi_pair {N : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {i j : Fin N} (hij : i ≠ j) {ψ : Space d × Space d → ℝ} (hψ : Integrable ψ (μ.prod μ)) :
    Integrable (fun X : Fin N → Space d ↦ ψ (X i, X j)) (Measure.pi (fun _ : Fin N ↦ μ)) ∧
    ∫ X : Fin N → Space d, ψ (X i, X j) ∂Measure.pi (fun _ : Fin N ↦ μ) = ∫ q, ψ q ∂(μ.prod μ) := by
  rcases N with _ | M
  · exact Fin.elim0 i
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Space d) i
    have hmap_pair : (Measure.pi (fun _ : Fin (M + 1) ↦ μ)).map
        (fun X : Fin (M + 1) → Space d ↦ (X i, X (i.succAbove j'))) = μ.prod μ := by
      have hcomp : (fun X : Fin (M + 1) → Space d ↦ (X i, X (i.succAbove j'))) =
          Prod.map id (fun Y : Fin M → Space d ↦ Y j') ∘ e := rfl
      rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply j')) e.measurable,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) i).map_eq,
        ← Measure.map_prod_map (μa := μ) (μc := Measure.pi fun _ : Fin M ↦ μ)
          measurable_id (measurable_pi_apply j'), Measure.map_id, map_pi_eval μ j']
    exact integrable_and_integral_comp_of_map_eq
      ((measurable_pi_apply i).prodMk (measurable_pi_apply _)) hmap_pair hψ

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hfs_int,
      (integral_add (hf a (Finset.mem_insert_self a s)) hfs_int).trans (by rw [hfs_eq])⟩

private lemma integral_remainderFunctional_pi {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) :
    let P_N : Measure (Fin N → Space d) := Measure.pi (fun _ : Fin N ↦ μ)
    Integrable (remainderFunctional g μ : (Fin N → Space d) → ℝ) P_N ∧
      ∫ X : Fin N → Space d, remainderFunctional g μ X ∂P_N =
        -(N : ℝ)⁻¹ * interactionEnergy g μ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P_N : Measure (Fin N → Space d) := Measure.pi (fun _ : Fin N ↦ μ)
  have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      Integrable (fun X : Fin N → Space d ↦ g (X i - X j)) P_N ∧
      ∫ X : Fin N → Space d, g (X i - X j) ∂P_N = interactionEnergy g μ := fun i j hj ↦ by
    simpa [interactionEnergy_def] using
      integral_pi_pair (N := N) μ (Finset.ne_of_mem_erase hj).symm (integrable_kernel_prod hg μ μ)
  have heval : ∀ i : Fin N, Integrable (fun X : Fin N → Space d ↦ potentialField g μ (X i)) P_N ∧
      ∫ X : Fin N → Space d, potentialField g μ (X i) ∂P_N = interactionEnergy g μ := fun i ↦ by
    have h1 := integral_pi_eval (N := N) μ i (integrable_potentialField_of_prob hg μ μ)
    exact ⟨h1.1,
      h1.2.trans ((integral_potentialField_eq hg μ μ).trans (interactionEnergy_def g μ).symm)⟩
  have h_inner : ∀ i : Fin N,
      Integrable (fun X : Fin N → Space d ↦ ∑ j ∈ Finset.univ.erase i, g (X i - X j)) P_N ∧
      ∫ X : Fin N → Space d, (∑ j ∈ Finset.univ.erase i, g (X i - X j)) ∂P_N =
        ((N : ℝ) - 1) * interactionEnergy g μ := fun i ↦ by
    obtain ⟨hint_i, heq_i⟩ := integrable_and_integral_finset_sum P_N (Finset.univ.erase i)
      (fun j X ↦ g (X i - X j)) fun j hj ↦ (hpair i j hj).1
    refine ⟨hint_i, heq_i.trans ?_⟩
    rw [Finset.sum_congr rfl fun j hj ↦ (hpair i j hj).2, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  obtain ⟨hsum1_int, hsum1_eq⟩ := integrable_and_integral_finset_sum P_N Finset.univ
    (fun i X ↦ ∑ j ∈ Finset.univ.erase i, g (X i - X j)) fun i _ ↦ (h_inner i).1
  obtain ⟨hsum2_int, hsum2_eq⟩ := integrable_and_integral_finset_sum P_N Finset.univ
    (fun i X ↦ potentialField g μ (X i)) fun i _ ↦ (heval i).1
  refine ⟨((hsum1_int.const_mul ((N : ℝ)⁻¹ ^ 2)).add
    (integrable_const (μ := P_N) (interactionEnergy g μ))).sub
    (hsum2_int.const_mul (2 * (N : ℝ)⁻¹)), ?_⟩
  have hsub := integral_sub
    ((hsum1_int.const_mul ((N : ℝ)⁻¹ ^ 2)).add
      (integrable_const (μ := P_N) (interactionEnergy g μ)))
    (hsum2_int.const_mul (2 * (N : ℝ)⁻¹))
  have hadd := integral_add
    (hsum1_int.const_mul ((N : ℝ)⁻¹ ^ 2)) (integrable_const (μ := P_N) (interactionEnergy g μ))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  change ∫ X : Fin N → Space d, ((N : ℝ)⁻¹ ^ 2 *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
    interactionEnergy g μ - 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, potentialField g μ (X i)) ∂P_N = _
  rw [hsub, hadd, integral_const_mul, integral_const_mul, hsum1_eq, hsum2_eq,
    Finset.sum_congr rfl fun i _ ↦ (h_inner i).2, Finset.sum_congr rfl fun i _ ↦ (heval i).2,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, integral_const, probReal_univ, one_smul]
  field_simp [hNne]; ring

private lemma interactionEnergy_pos_of_withDensity_pos {g : Space d → ℝ}
    (hg : IsWeaklyInteracting g) {p : Space d → ℝ} (hp_meas : Measurable p)
    (hp_pos : ∀ x, 0 < p x)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))] :
    0 < interactionEnergy g (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let μ : Measure (Space d) := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  let U : Set (Space d × Space d) := {q | g 0 / 2 < g (q.1 - q.2)}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (hg.continuous.comp (continuous_fst.sub continuous_snd))
  have hU_nhds : U ∈ 𝓝 ((0 : Space d), (0 : Space d)) :=
    hU_open.mem_nhds (by simp only [U, Set.mem_ofPred_eq, sub_zero]; linarith [hg.zero_pos])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hsubU⟩ := hU_nhds
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
  have hB_prod : Metric.ball 0 (min r₁ r₂) ×ˢ Metric.ball 0 (min r₁ r₂) ⊆ U := fun q hq ↦
    hsubU ⟨hball₁ (Metric.ball_subset_ball (min_le_left _ _) hq.1),
      hball₂ (Metric.ball_subset_ball (min_le_right _ _) hq.2)⟩
  have hμB_pos : 0 < μ (Metric.ball 0 (min r₁ r₂)) :=
    withDensity_ofReal_pos_ball_pos hp_meas hp_pos (lt_min hr₁ hr₂)
  have hprod_pos : 0 < (μ.prod μ) U :=
    lt_of_lt_of_le (by rw [Measure.prod_prod]; exact ENNReal.mul_pos hμB_pos.ne' hμB_pos.ne')
      (measure_mono hB_prod)
  have hmono := integral_mono ((integrable_const (g 0 / 2)).indicator hU_open.measurableSet)
    (integrable_kernel_prod hg μ μ) fun q ↦ by
      by_cases hq : q ∈ U
      · simp only [Set.indicator_of_mem hq]; exact (show g 0 / 2 < g (q.1 - q.2) from hq).le
      · simp only [Set.indicator_of_notMem hq]; exact hg.nonneg (q.1 - q.2)
  rw [integral_indicator hU_open.measurableSet, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, ← interactionEnergy_def] at hmono
  linarith [mul_pos (ENNReal.toReal_pos hprod_pos.ne' (measure_ne_top (μ.prod μ) U))
    (half_pos hg.zero_pos)]

/-- **Lemma 3.5 (Positivity of the next-order partition function).**
For `1 ≤ N`, `0 < β`, and `α₀ < (N : ℝ) * β`, the next-order partition function satisfies
`1 < K_{N,β}^θ`. -/
theorem nextOrderPartitionFunction_gt_one {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β) :
    let μθ : Measure (Space d) := thermalEquilibriumMeasure hg hV hθ
    let Eθ : ℝ := (thermalEnergy g V ((N : ℝ) * β) μθ).toReal
    1 < nextOrderPartitionFunction g V N β Eθ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  dsimp only
  set μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
  set Eθ : ℝ := (thermalEnergy g V ((N : ℝ) * β) μθ).toReal
  set K : ℝ := nextOrderPartitionFunction g V N β Eθ
  have hKpos : 0 < K := div_pos (partitionFunction_pos hg hV hβ hθ.le) (Real.exp_pos _)
  set P_N : Measure (Fin N → Space d) := Measure.pi (fun _ : Fin N ↦ μθ)
  set G_N : Measure (Fin N → Space d) := gibbsMeasure g V N β
  have _ : IsProbabilityMeasure G_N := isProbabilityMeasure_gibbsMeasure hg hV hβ hθ.le
  have hpθ_meas : Measurable (thermalDensity hg hV hθ) := measurable_thermalDensity hg hV hθ
  have hdens_μθ : μθ = volume.withDensity fun x ↦ ENNReal.ofReal (thermalDensity hg hV hθ x) :=
    thermalEquilibriumMeasure_eq_withDensity hg hV hθ
  have hPN_eq : P_N = (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
      fun X ↦ ENNReal.ofReal (∏ i : Fin N, thermalDensity hg hV hθ (X i)) := by
    rw [show P_N = Measure.pi (fun _ : Fin N ↦ μθ) from rfl, hdens_μθ]
    exact pi_withDensity_eq hpθ_meas (thermalDensity_pos hg hV hθ)
  set w : (Fin N → Space d) → ℝ := fun X ↦
    K⁻¹ * Real.exp (-(N : ℝ) ^ 2 * β * remainderFunctional g μθ X)
  have hw_pos : ∀ X, 0 < w X := fun X ↦ mul_pos (inv_pos.mpr hKpos) (Real.exp_pos _)
  have hw_meas : Measurable w := measurable_const.mul ((measurable_const.mul (by
    rw [funext (remainderFunctional_def g μθ)]
    exact ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _
      fun j _ ↦ hg.continuous.measurable.comp ((measurable_pi_apply i).sub
        (measurable_pi_apply j)))).add measurable_const).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (continuous_potentialField hg μθ).measurable.comp (measurable_pi_apply i))))).exp)
  have hGN_withDensity : G_N = P_N.withDensity fun X ↦ ENNReal.ofReal (w X) := by
    have hsplit := gibbsMeasure_eq_splitting hg hV hN hβ hθ; dsimp only at hsplit
    have hp_prod :
        Measurable fun X : Fin N → Space d ↦ ∏ i : Fin N, thermalDensity hg hV hθ (X i) :=
      Finset.measurable_prod _ fun i _ ↦ hpθ_meas.comp (measurable_pi_apply i)
    rw [hPN_eq, withDensity_ofReal_mul _ hp_prod hw_meas (fun X ↦ (hw_pos X).le), ← hsplit]
  have hPN_ac_GN : P_N ≪ G_N := hGN_withDensity ▸ volume_ac_withDensity_ofReal_pos hw_meas hw_pos
  have hllr_PN : llr P_N G_N =ᵐ[P_N]
      fun X ↦ Real.log K + (N : ℝ) ^ 2 * β * remainderFunctional g μθ X := by
    filter_upwards [Measure.inv_rnDeriv hPN_ac_GN,
      hGN_withDensity ▸ Measure.rnDeriv_withDensity₀ P_N hw_meas.ennreal_ofReal.aemeasurable]
      with X hinv hrn
    have hinv' : P_N.rnDeriv G_N X = (G_N.rnDeriv P_N X)⁻¹ := by rw [← hinv, Pi.inv_apply, inv_inv]
    rw [llr_def]; dsimp only [w] at hrn ⊢
    rw [hinv', hrn, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hw_pos X).le, Real.log_inv,
      Real.log_mul (inv_ne_zero hKpos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  obtain ⟨hrem_int, hrem_exp⟩ := integral_remainderFunctional_pi hg μθ hN
  have hkl_nonneg : 0 ≤ Real.log K - (N : ℝ) * β * interactionEnergy g μθ := by
    have h1 : 0 ≤ (klDiv P_N G_N).toReal := ENNReal.toReal_nonneg
    rw [toReal_klDiv hPN_ac_GN ((integrable_congr hllr_PN).mpr
        ((integrable_const _).add (hrem_int.const_mul _))), probReal_univ, probReal_univ,
      add_sub_cancel_right, integral_congr_ae hllr_PN,
      integral_add (integrable_const _) (hrem_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hrem_exp] at h1
    have h2 : Real.log K + (N : ℝ) ^ 2 * β * (-(N : ℝ)⁻¹ * interactionEnergy g μθ) =
        Real.log K - (N : ℝ) * β * interactionEnergy g μθ := by field_simp [hNne]; ring
    linarith
  have hinter_pos : 0 < interactionEnergy g μθ := by
    have _ : IsProbabilityMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (thermalDensity hg hV hθ x)) :=
      hdens_μθ ▸ (inferInstance : IsProbabilityMeasure μθ)
    rw [hdens_μθ]
    exact interactionEnergy_pos_of_withDensity_pos hg hpθ_meas (thermalDensity_pos hg hV hθ)
  exact (Real.log_pos_iff hKpos.le).mp (by linarith [mul_pos (mul_pos hNpos hβ) hinter_pos])

/-- **Lemma 3.5 (Positivity of `log K_{N,β}^θ`).**
For `1 ≤ N`, `0 < β`, and `α₀ < (N : ℝ) * β`,
`0 < Real.log (nextOrderPartitionFunction g V N β Eθ)`. -/
theorem log_nextOrderPartitionFunction_pos {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β) :
    0 < Real.log (nextOrderPartitionFunction g V N β
      (thermalEnergy g V ((N : ℝ) * β) (thermalEquilibriumMeasure hg hV hθ)).toReal) :=
  Real.log_pos (nextOrderPartitionFunction_gt_one hg hV hN hβ hθ)

end NextOrderPartition
end Papers.arxiv_2405_02625
