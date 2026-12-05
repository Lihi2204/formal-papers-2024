module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Itô Product Rule, Separable Sums, Increment Formula, and Wiener Integration by Parts

This module develops the one-dimensional stochastic calculus combinators, product rules,
increment formulas, and deterministic-integrand integration by parts used in Section 3 of
`arXiv:2403.19959v1` on canonical `ProbabilityTheory.IsItoProcess` and
`TauCeti.Probability.IsFilteredPreBrownianReal` carriers:

1. **Linear closure, bounded-multiplier integrability, and `[t₀, t]` increments
   (`isItoProcess_smul`, `isItoProcess_sub`, `isItoProcess_congr`,
   `isItoProcess_increment_ae_eq`)**:
   scalar multiplication, subtraction, congruence, bounded predictable multipliers on
   `BrownianIntegrable` / `LocallyBrownianIntegrable`, and pathwise increment evaluation on any
   interval `[t₀, t]` (`t₀ ≤ t`).
2. **Time and deterministic `C¹` processes (`isItoProcess_time`, `isItoProcess_det`)**:
   the deterministic clock `t ↦ (t : ℝ)` and any `C¹` function `t ↦ R (t : ℝ)` are continuous
   Brownian Itô processes with zero diffusion.
3. **Itô product rule, deterministic `C¹` factor rule, and separable finite sums
   (`isItoProcess_mul`, `isItoProcess_det_mul`, `isItoProcess_separable_sum`)**:
   proved by polarizing `x ↦ x ^ 2` via `IsItoProcess.comp_contDiff`, yielding the product-rule
   expansions used in Lemma 3(2) (`\eqref{du}`, `\eqref{dL}`), Proposition 1 (`\eqref{dE}`), and
   the separable Bernstein step of the space-time `C²` Itô formula.
4. **Space-time `C²` partial-derivative regularity and support bounds (`contDiff_partials_two`,
   `abs_partial_snd_le_of_supp`)**:
   joint continuity and `C¹` regularity of `∂_t F`, `∂_x F`, and `∂_{xx} F` for `ContDiff ℝ 2 F`.
5. **Deterministic-integrand Wiener integration by parts (`itoIntegral_deterministic_ibp`)**:
   `∫_a^b f(s) dW_s = f(b) W_b - f(a) W_a - ∫_a^b f'(s) W_s ds` for `ContDiff ℝ 1 f` (`a ≤ b`,
   Section 3, line 546).

## Main declarations

* `Papers.arxiv_2403_19959.isItoProcess_smul`
* `Papers.arxiv_2403_19959.isItoProcess_sub`
* `Papers.arxiv_2403_19959.isItoProcess_congr`
* `Papers.arxiv_2403_19959.isItoProcess_increment_ae_eq`
* `Papers.arxiv_2403_19959.isItoProcess_time`
* `Papers.arxiv_2403_19959.isItoProcess_det`
* `Papers.arxiv_2403_19959.isItoProcess_mul`
* `Papers.arxiv_2403_19959.isItoProcess_det_mul`
* `Papers.arxiv_2403_19959.isItoProcess_separable_sum`
* `Papers.arxiv_2403_19959.contDiff_partials_two`
* `Papers.arxiv_2403_19959.itoIntegral_deterministic_ibp`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2403_19959

/-! ### 1. Basic `IsItoProcess` closure, `[t₀, t]` increments, and deterministic `C¹` processes -/

section BasicRules

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- Scalar multiplication of a continuous Brownian Itô process by a real constant `c` scales
both its drift and its diffusion by `c`. -/
theorem isItoProcess_smul (c : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, stronglyMeasurable_const.mul hX.isStronglyPredictable_X,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    stronglyMeasurable_const.mul hX.stronglyPredictable_drift,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    ⟨stronglyMeasurable_const.mul hX.locallyBrownianIntegrable_diff.isStronglyPredictable, ?_⟩, ?_⟩
  · filter_upwards [hX.locallyBrownianIntegrable_diff.ae_memLp] with ω hm T
    exact (hm T).const_mul c
  · filter_upwards [hX.eq_indist,
      hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
        hX.locallyBrownianIntegrable_diff] with ω hω hmul t
    rw [hω t, integral_const_mul, hmul t]; ring

/-- The pointwise difference of two continuous Brownian Itô processes driven by `(ℱ, W, P)` is a
continuous Brownian Itô process with subtracted drift and subtracted diffusion. -/
theorem isItoProcess_sub {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω - X₂ t ω) (fun t ω ↦ μ₁ t ω - μ₂ t ω)
      (fun t ω ↦ σ₁ t ω - σ₂ t ω) := by
  convert h₁.add (isItoProcess_smul (-1) h₂) using 1 <;> ext t ω <;> simp [sub_eq_add_neg]

/-- Congruence of `IsItoProcess` under equality of the process, drift, and diffusion. -/
theorem isItoProcess_congr {X' μ' σ' : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (hX' : X' = X) (hμ' : μ' = μ) (hσ' : σ' = σ) :
    IsItoProcess ℱ W P X' μ' σ' := by
  subst hX' hμ' hσ'; exact hX

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (u : ℝ) v) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Ioc (u : ℝ) v) = Ioc u v := by
    ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset
      (fun _ (hx : _ ∈ Ioc (u : ℝ) v) ↦ u.coe_nonneg.trans hx.1.le)]

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ s in Ioc a b, g (s : ℝ) ∂nnvolume = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← map_coe_nnvolume_Ioc a b,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

/-- Any strongly predictable process that is uniformly bounded on every finite time horizon is
`BrownianIntegrable` under a finite measure `P`. -/
theorem brownianIntegrable_of_bdd [IsFiniteMeasure P] {g : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ T₀ : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T₀, ∀ ω, |g s ω| ≤ M) :
    BrownianIntegrable ℱ P g := by
  refine ⟨hg, fun T₀ ↦ ?_⟩
  obtain ⟨M, hM, hgb⟩ := hg_bdd T₀
  have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T₀).prod P), p.1 ∈ Ioc 0 T₀ := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine (memLp_const M).mono (hg.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (hmem.mono fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
  exact hgb p.1 hp.2 p.2

/-- Multiplying a `BrownianIntegrable` integrand on the left by a strongly predictable process
uniformly bounded on each finite time horizon preserves `BrownianIntegrable`. -/
theorem brownianIntegrable_mul_of_bdd {g S : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ T₀ : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T₀, ∀ ω, |g s ω| ≤ M)
    (hS : BrownianIntegrable ℱ P S) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s ω * S s ω) := by
  refine ⟨hg.mul hS.isStronglyPredictable, fun T₀ ↦ ?_⟩
  obtain ⟨M, hM, hgb⟩ := hg_bdd T₀
  have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T₀).prod P), p.1 ∈ Ioc 0 T₀ := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc] at hmem
  refine ((hS.memLp T₀).const_mul M).mono
    ((hg.mul hS.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
    (hmem.mono fun p hp ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hgb p.1 hp.2 p.2) (abs_nonneg _)

/-- Multiplying a `LocallyBrownianIntegrable` integrand on the right by a strongly predictable
process uniformly bounded on each finite time horizon preserves `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_mul_of_bdd {g S : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ T₀ : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T₀, ∀ ω, |g s ω| ≤ M)
    (hS : LocallyBrownianIntegrable ℱ P S) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ S s ω * g s ω) := by
  refine ⟨hS.isStronglyPredictable.mul hg, ?_⟩
  filter_upwards [hS.ae_memLp] with ω hm T₀
  obtain ⟨M, hM0, hM⟩ := hg_bdd T₀
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ S s ω) 2 (nnvolume.restrict (Ioc 0 T₀)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T₀
  refine (hm'.const_mul M).mono
    ((((hS.isStronglyPredictable.mul hg).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0,
    mul_comm |S s ω| |g s ω|]
  exact mul_le_mul_of_nonneg_right (hM s hs.2 ω) (abs_nonneg _)

/-- **Increment identity for continuous Brownian Itô processes**: for any
`hX : IsItoProcess ℱ W P X μ σ` and any `t₀ ≤ t` (`t₀ t : ℝ≥0`), the path increment
`X t ω - X t₀ ω` equals `∫ s in (t₀ : ℝ)..(t : ℝ), μ s.toNNReal ω` plus the local Itô integral
increment `localItoIntegral σ t ω - localItoIntegral σ t₀ ω` `P`-almost surely. -/
theorem isItoProcess_increment_ae_eq (hX : IsItoProcess ℱ W P X μ σ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (fun ω ↦ X t ω - X t₀ ω) =ᵐ[P] fun ω ↦
      (∫ s in (t₀ : ℝ)..(t : ℝ), μ s.toNNReal ω) +
        (hX.isFilteredPreBrownian.localItoIntegral σ t ω -
          hX.isFilteredPreBrownian.localItoIntegral σ t₀ ω) := by
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift] with ω hω hi
  have ht_eq := hω t
  have ht0_eq := hω t₀
  have hu := Ioc_union_Ioc_eq_Ioc (zero_le (a := t₀)) ht
  have hsplit : ∫ s in Ioc 0 t, μ s ω ∂nnvolume =
      (∫ s in Ioc 0 t₀, μ s ω ∂nnvolume) + ∫ s in Ioc t₀ t, μ s ω ∂nnvolume := by
    rw [← hu]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hi t).mono_set (Ioc_subset_Ioc_right ht))
      ((hi t).mono_set (Ioc_subset_Ioc_left (zero_le (a := t₀))))
  have hib : ∫ s in Ioc t₀ t, μ s ω ∂nnvolume =
      ∫ s in (t₀ : ℝ)..(t : ℝ), μ s.toNNReal ω := by
    simpa only [Real.toNNReal_coe] using
      integral_Ioc_nnvolume_eq_intervalIntegral ht (fun s ↦ μ s.toNNReal ω)
  rw [ht_eq, ht0_eq, hsplit, hib]; ring

/-- The deterministic time process `t ↦ (t : ℝ)` is a continuous Brownian Itô process with
unit drift `1` and zero diffusion `0`. -/
theorem isItoProcess_time (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (fun t _ ↦ (t : ℝ)) 1 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc,
    (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ NNReal.continuous_coe, stronglyMeasurable_const,
    .of_forall fun _ T ↦ integrableOn_const (by simp [nnvolume_Ioc]),
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t, Measure.real_def, nnvolume_Ioc]

/-- Any deterministic `C¹` function `t ↦ R (t : ℝ)` is a continuous Brownian Itô process with
drift `deriv R (t : ℝ)` and zero diffusion `0`. -/
theorem isItoProcess_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) :
    IsItoProcess ℱ W P (fun t _ ↦ R (t : ℝ)) (fun t _ ↦ deriv R (t : ℝ)) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hR' : Continuous (deriv R) := hR.continuous_deriv le_rfl
  refine ⟨hW, hc,
    ((hR.continuous.comp NNReal.continuous_coe).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hR.continuous.comp NNReal.continuous_coe,
    ((hR'.comp NNReal.continuous_coe).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ T ↦ (hR'.comp NNReal.continuous_coe).integrableOn_Ioc,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [NNReal.coe_zero]
  rw [h0 t, integral_Ioc_nnvolume_eq_intervalIntegral (zero_le (a := t)) (deriv R),
    NNReal.coe_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hR.differentiable one_ne_zero s).hasDerivAt) (hR'.intervalIntegrable 0 (t : ℝ))]
  simp

end BasicRules

/-! ### 2. Itô product rule, deterministic `C¹` factor rule, and separable finite sums -/

section ProductRules

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma contDiff_sq : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
  simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2

private lemma deriv_sq_eq : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
  ext x; simp [pow_one, mul_comm]

private lemma deriv_deriv_sq_eq : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  rw [deriv_sq_eq]; ext x; simp

/-- **Itô product rule**: for any two continuous Brownian Itô processes `X₁, X₂` driven by
`(ℱ, W, P)`, their pointwise product `X₁ * X₂` is a continuous Brownian Itô process with drift
`X₁ * μ₂ + X₂ * μ₁ + σ₁ * σ₂` and diffusion `X₁ * σ₂ + X₂ * σ₁`. -/
theorem isItoProcess_mul {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hpol := isItoProcess_smul (1 / 2) (isItoProcess_sub
    ((h₁.add h₂).comp_contDiff contDiff_sq)
    ((h₁.comp_contDiff contDiff_sq).add (h₂.comp_contDiff contDiff_sq)))
  refine isItoProcess_congr hpol (by ext t ω; dsimp only [Pi.add_apply]; ring)
    (by ext t ω; dsimp only [Pi.add_apply]; rw [deriv_deriv_sq_eq, deriv_sq_eq]; ring)
    (by ext t ω; dsimp only [Pi.add_apply]; rw [deriv_sq_eq]; ring)

/-- **Deterministic `C¹` factor product rule**: if `R : ℝ → ℝ` is `C¹` and `L` is a continuous
Brownian Itô process with drift `μL` and diffusion `σL`, then `(t, ω) ↦ R t * L t ω` is a
continuous Brownian Itô process with drift `R'(t) * L_t + R(t) * μL_t` and diffusion
`R(t) * σL_t`. -/
theorem isItoProcess_det_mul {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) {L μL σL : ℝ≥0 → Ω → ℝ}
    (hL : IsItoProcess ℱ W P L μL σL) :
    IsItoProcess ℱ W P (fun t ω ↦ R (t : ℝ) * L t ω)
      (fun t ω ↦ deriv R (t : ℝ) * L t ω + R (t : ℝ) * μL t ω)
      (fun t ω ↦ R (t : ℝ) * σL t ω) :=
  isItoProcess_congr
    (isItoProcess_mul (isItoProcess_det hL.isFilteredPreBrownian hL.ae_continuous_W hR) hL)
    rfl (by ext t ω; simp; ring) (by ext t ω; simp)

/-- **Separable finite-sum Itô formula**: for finite sums `∑ k ∈ s, a k (t : ℝ) * b k (X t ω)`
with `a k` `C¹` in time and `b k` `C²` in space, composition with `hX : IsItoProcess ℱ W P X μ σ`
is a continuous Brownian Itô process with the corresponding termwise space-time Itô drift and
diffusion. -/
theorem isItoProcess_separable_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ → ℝ}
    (ha : ∀ k ∈ s, ContDiff ℝ 1 (a k)) (hb : ∀ k ∈ s, ContDiff ℝ 2 (b k))
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ ∑ k ∈ s, a k (t : ℝ) * b k (X t ω))
      (fun t ω ↦
        (∑ k ∈ s, deriv (a k) (t : ℝ) * b k (X t ω)) +
        μ t ω * (∑ k ∈ s, a k (t : ℝ) * deriv (b k) (X t ω)) +
        (1 / 2) * (σ t ω) ^ 2 * (∑ k ∈ s, a k (t : ℝ) * deriv (deriv (b k)) (X t ω)))
      (fun t ω ↦ σ t ω * (∑ k ∈ s, a k (t : ℝ) * deriv (b k) (X t ω))) := by
  classical
  have hW := hX.isFilteredPreBrownian
  induction s using Finset.induction_on with
  | empty =>
    convert IsItoProcess.const hW hX.ae_continuous_W (stronglyMeasurable_const (b := (0 : ℝ)))
      using 1 <;> ext t ω <;> simp
  | @insert k s hk ih =>
    have hterm := isItoProcess_det_mul (ha k (Finset.mem_insert_self k s))
      (hX.comp_contDiff (hb k (Finset.mem_insert_self k s)))
    have hrest := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    refine isItoProcess_congr (hterm.add hrest) ?_ ?_ ?_ <;> ext t ω <;>
      simp only [Finset.sum_insert hk, Pi.add_apply] <;> ring

end ProductRules

/-! ### 3. Space-time `C²` partial-derivative regularity and support bounds -/

section SpaceTimePartials

/-- First-coordinate partial derivative of a `C¹` function on `ℝ × ℝ` via `fderiv`. -/
theorem deriv_fst_eq_fderiv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    deriv (fun s ↦ F (s, p.2)) p.1 = fderiv ℝ F p (1, 0) := by
  have hd := (hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  simpa [Function.comp_def] using hd.deriv

/-- Second-coordinate partial derivative of a `C¹` function on `ℝ × ℝ` via `fderiv`. -/
theorem deriv_snd_eq_fderiv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    deriv (fun y ↦ F (p.1, y)) p.2 = fderiv ℝ F p (0, 1) := by
  have hd := (hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simpa [Function.comp_def] using hd.deriv

/-- For any `F : ℝ × ℝ → ℝ` with `ContDiff ℝ 2 F`, `∂_t F` and `∂_{xx} F` are jointly continuous
on `ℝ × ℝ`, and `∂_x F` is `ContDiff ℝ 1` on `ℝ × ℝ`. -/
theorem contDiff_partials_two {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ F (p.1, z)) y) p.2) := by
  have hF1 := hF.of_le one_le_two
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0)) :=
    (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) := by
    simpa only [deriv_snd_eq_fderiv hF1] using
      (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h3 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ F (p.1, z)) y) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ F (p.1, z)) y) p.2) =
        fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (fun z ↦ F (q.1, z)) q.2) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv h2 p]
    exact ((h2.fderiv_right (m := 0) le_rfl).continuous).clm_apply continuous_const
  exact ⟨by simpa only [deriv_fst_eq_fderiv hF1] using h1.continuous, h2, h3⟩

/-- If `g : ℝ → ℝ` is `C¹` and vanishes for `R ≤ |x|`, then `deriv g x = 0` for `R ≤ |x|`. -/
theorem deriv_eq_zero_of_abs_ge {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ}
    (hg_supp : ∀ x, R ≤ |x| → g x = 0) {x : ℝ} (hx : R ≤ |x|) : deriv g x = 0 := by
  by_cases hgt : R < |x|
  · exact (show g =ᶠ[𝓝 x] fun _ ↦ 0 from
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
        fun y (hy : R < |y|) ↦ hg_supp y hy.le).deriv_eq.trans (by simp)
  · let dir : ℝ := if 0 ≤ x then 1 else -1
    have hlim : Tendsto (fun k : ℕ ↦ deriv g (x + dir / ((k : ℝ) + 1))) atTop (𝓝 (deriv g x)) := by
      refine ((hg.continuous_deriv le_rfl).tendsto x).comp ?_
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := dir)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hz (k : ℕ) : deriv g (x + dir / ((k : ℝ) + 1)) = 0 := by
      have hgt' : R < |x + dir / ((k : ℝ) + 1)| := by
        dsimp only [dir]; split_ifs with hx0
        · rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg (by positivity)]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        · push Not at hx0; rw [abs_of_neg hx0] at hx
          have : (-1 : ℝ) / ((k : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
          rw [abs_of_neg (by linarith)]; linarith
      exact (show g =ᶠ[𝓝 _] fun _ ↦ 0 from
        Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt')
          fun y (hy : R < |y|) ↦ hg_supp y hy.le).deriv_eq.trans (by simp)
    simp_rw [hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- If `F : ℝ × ℝ → ℝ` is `C²` and vanishes for `R ≤ |x|`, then `∂_x F` is uniformly bounded on
`[0, T₀] × ℝ` for every finite horizon `T₀ : ℝ≥0`. -/
theorem abs_partial_snd_le_of_supp {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ}
    (hF_supp : ∀ t x, R ≤ |x| → F (t, x) = 0) (T₀ : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T₀, ∀ x : ℝ, |deriv (fun y ↦ F ((s : ℝ), y)) x| ≤ M := by
  obtain ⟨_, hFx_cd, _⟩ := contDiff_partials_two hF
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T₀) |>.prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
      hFx_cd.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun s hs x ↦ ?_⟩
  by_cases hx : R ≤ |x|
  · have hg0 : deriv (fun y ↦ F ((s : ℝ), y)) x = 0 :=
      deriv_eq_zero_of_abs_ge ((hF.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id))
        (fun y hy ↦ hF_supp _ y hy) hx
    rw [hg0, abs_zero]
    exact le_max_right M₀ 0
  · push Not at hx
    have h1 : |deriv (fun y ↦ F ((s : ℝ), y)) x| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ ((s : ℝ), x)
        ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩,
         ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩
    exact h1.trans (le_max_left M₀ 0)

end SpaceTimePartials

/-! ### 4. Deterministic-integrand Wiener integration by parts -/

section DeterministicIBP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Deterministic-integrand Wiener integration by parts**: for `f : ℝ → ℝ` with
`ContDiff ℝ 1 f` and `a ≤ b` (`a b : ℝ≥0`),
`∫_a^b f(s) dW_s = f(b) W_b - f(a) W_a - ∫_a^b f'(s) W_s ds` `P`-almost surely. -/
theorem itoIntegral_deterministic_ibp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ≥0} (hab : a ≤ b) :
    hW.itoIntegral (fun s _ ↦ f (s : ℝ)) b - hW.itoIntegral (fun s _ ↦ f (s : ℝ)) a =ᵐ[P]
      fun ω ↦ f (b : ℝ) * W b ω - f (a : ℝ) * W a ω -
        ∫ s in (a : ℝ)..(b : ℝ), deriv f s * W s.toNNReal ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hfW := isItoProcess_det_mul hf (IsItoProcess.of_brownian hW hc hWp)
  have hf_bi : BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ f (s : ℝ)) :=
    brownianIntegrable_of_bdd
      (((hf.continuous.comp NNReal.continuous_coe).measurable.comp
        ℱ.measurable_fst_predictable).stronglyMeasurable)
      fun T ↦ by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
          hf.continuous.continuousOn
        refine ⟨max M 0, le_max_right M 0, fun s hs _ ↦ ?_⟩
        have hle : |f (s : ℝ)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
        exact hle.trans (le_max_left M 0)
  filter_upwards [hfW.eq_indist, hfW.ae_integrableOn_drift,
    hW.localItoIntegral_eq_itoIntegral_indist hc hf_bi] with ω hω hi hloc
  have hb := hω b; have ha := hω a
  simp only [Pi.zero_apply, Pi.one_apply, mul_zero, add_zero, mul_one] at hb ha
  rw [hloc b] at hb; rw [hloc a] at ha
  have hu := Ioc_union_Ioc_eq_Ioc (zero_le (a := a)) hab
  have hsplit : ∫ s in Ioc 0 b, deriv f (s : ℝ) * W s ω ∂nnvolume =
      (∫ s in Ioc 0 a, deriv f (s : ℝ) * W s ω ∂nnvolume) +
      ∫ s in Ioc a b, deriv f (s : ℝ) * W s ω ∂nnvolume := by
    rw [← hu]
    have hib_int : IntegrableOn (fun s : ℝ≥0 ↦ deriv f (s : ℝ) * W s ω) (Ioc 0 b) nnvolume := by
      simpa only [Pi.zero_apply, mul_zero, add_zero] using hi b
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hib_int.mono_set (Ioc_subset_Ioc_right hab))
      (hib_int.mono_set (Ioc_subset_Ioc_left (zero_le (a := a))))
  have hib : ∫ s in Ioc a b, deriv f (s : ℝ) * W s ω ∂nnvolume =
      ∫ s in (a : ℝ)..(b : ℝ), deriv f s * W s.toNNReal ω := by
    simpa [Real.toNNReal_coe] using
      integral_Ioc_nnvolume_eq_intervalIntegral hab (fun s ↦ deriv f s * W s.toNNReal ω)
  dsimp only [Pi.sub_apply]; rw [hsplit, hib] at hb; linarith

end DeterministicIBP

end Papers.arxiv_2403_19959

end
end
