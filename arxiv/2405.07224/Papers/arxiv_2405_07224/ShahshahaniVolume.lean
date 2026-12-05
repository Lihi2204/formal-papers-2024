module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2405_07224.Dynamics
public import Papers.arxiv_2405_07224.HarmonicEquivalence
public import Papers.arxiv_2405_07224.RiemannianLiouville
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Shahshahani Volume Preservation and Exact Finite Volume

This module formalizes Proposition `prop:preserve` (`Body/Results.tex:93-96`,
`Appendix/App-Incompressible.tex:236-244`) and the exact finite Shahshahani volume computation
(`eq:sha-volume-simplex`, `Appendix/App-Incompressible.tex:318-341`):

- `measurePreserving_effRepFlow` and `measurePreserving_effRepFlowDiffeomorph`: for every
  incompressible (equivalently harmonic) game, `effRepFlow u a₀ t` preserves
  `TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀))`.
- `shahVolumeFin`: exact formula $\pi^{(m+1)/2} / \Gamma((m+1)/2)$ via scaling and recursive
  Beta–Gamma integration on `openCornerScaled m ξ`, specialized to `m = 1, 2, 3` ($\pi$, $2\pi$,
  $\pi^2$).
- `riemannianVolume_effProdShah_univ_eq_prod` and `isFiniteMeasure_riemannianVolume_effProdShah`:
  exact finite product Shahshahani volume $\prod_i \pi^{|\mathcal{A}_i|/2} /
  \Gamma(|\mathcal{A}_i|/2)$ on `TauCeti.WithMetric (effProdShahMetric a₀)`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

section VolumePreservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]

omit [∀ i, Nonempty (A i)] in
private theorem contDiffOn_effProdShahMatrix' (a₀ : ∀ i, A i)
    (p q : Σ i, EffAction A a₀ i) :
    ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe p q)
      (openCornerWeights a₀) := by
  rcases p with ⟨i, μ⟩; rcases q with ⟨j, ν⟩
  by_cases hji : i = j
  · subst hji
    have heq : (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨i, ν⟩) =
        fun xe ↦ (if μ = ν then (xe i μ)⁻¹ else 0) + (1 - ∑ ρ, xe i ρ)⁻¹ := by
      ext xe; simp
    rw [heq]
    have h1 : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ if μ = ν then (xe i μ)⁻¹ else 0)
        (openCornerWeights a₀) := by
      by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true]
        have hproj : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ xe i μ)
            (openCornerWeights a₀) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.contDiffOn
        exact hproj.inv fun xe hxe ↦ ((hxe i).1 μ).ne'
      · simp only [hμν, ite_false]; exact contDiffOn_const
    have h2 : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ (1 - ∑ ρ, xe i ρ)⁻¹)
        (openCornerWeights a₀) := by
      have hden : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ 1 - ∑ ρ, xe i ρ)
          (openCornerWeights a₀) := by
        refine contDiffOn_const.sub (ContDiffOn.sum fun ρ _ ↦ ?_)
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ρ).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.contDiffOn
      exact hden.inv fun xe hxe ↦ (sub_pos.mpr (hxe i).2).ne'
    exact h1.add h2
  · have heq : (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨j, ν⟩) = fun _ ↦ 0 := by
      ext xe; exact effProdShahMatrix_apply_ne a₀ xe hji μ ν
    rw [heq]
    exact contDiffOn_const

/-- **Proposition `prop:preserve`** (`Body/Results.tex:93-96`, `App-Incompressible.tex:236-244`):
if a game `u` is incompressible (`IsIncompressibleGame u a₀`), every time-$t$ orbit map of the
effective replicator flow preserves the Shahshahani Riemannian volume on
`TauCeti.WithMetric (effProdShahMetric a₀)`. -/
theorem measurePreserving_effRepFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsIncompressibleGame u a₀) (t : ℝ) :
    MeasurePreserving (effRepFlow u a₀ t)
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀)))
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀))) := by
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  have hΦ_M : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EffWeights A a₀)) 𝓘(ℝ, EffWeights A a₀) 2
      (Function.uncurry (effRepFlow u a₀)) := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EffWeights A a₀)) 𝓘(ℝ, EffWeights A a₀) (2 : ℕ∞)
      (fun p : ℝ × TauCeti.WithMetric (effProdShahMetric a₀) ↦
        TauCeti.globalFlow (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀))
          ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
          (isCompleteVectorField_effRepField u a₀) p.1 p.2)
    exact TauCeti.contMDiff_globalFlow_uncurry (isCompleteVectorField_effRepField u a₀)
      (by norm_num : (1 : ℕ∞) ≤ 2) ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
  have hΦ_ode : ∀ z : TauCeti.WithMetric (effProdShahMetric a₀),
      IsMIntegralCurve (fun s ↦ effRepFlow u a₀ s z)
        (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) := fun z ↦
    TauCeti.isMIntegralCurve_globalFlow ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
      (isCompleteVectorField_effRepField u a₀) z
  have hdiv0 : ∀ xe ∈ openCornerWeights a₀,
      coordDivBasis (effWeightsBasis a₀) (effProdShahMatrix a₀) (effRepField u a₀) xe = 0 := by
    intro xe hxe
    let z : TauCeti.WithMetric (effProdShahMetric a₀) :=
      TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩
    have h1 : TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
        (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) z =
        coordDivBasis (effWeightsBasis a₀) (effProdShahMatrix a₀) (effRepField u a₀) xe := by
      refine tauCeti_divergence_eq_coordDivBasis (effWeightsBasis a₀) ?_
        (contDiffOn_effProdShahMatrix' a₀)
        (fun w hw ↦ (effProdShahMatrix_posDef a₀ hw).det_pos)
        (contDiff_effRepField u a₀).contDiffOn z
      intro w v w'
      rw [effProdShahMetric_inner_eq_blockMatrix a₀ w v w']
      dsimp only
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl
    have h2 : TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
        (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) z = 0 := by
      rw [tauCeti_divergence_effRepField_eq_shahDiv u a₀ z]
      exact hu xe hxe
    exact h1.symm.trans h2
  refine measurePreserving_of_coordDivBasis_eq_zero (effWeightsBasis a₀) ?_
    (contDiffOn_effProdShahMatrix' a₀) (fun w hw ↦ (effProdShahMatrix_posDef a₀ hw).det_pos)
    (effRepFlow u a₀) hΦ_M (contDiff_effRepField u a₀).contDiffOn hΦ_ode hdiv0 t
  intro w v w'
  rw [effProdShahMetric_inner_eq_blockMatrix a₀ w v w']
  dsimp only
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

theorem measurePreserving_effRepFlow_of_isHarmonicGame (u : ι → (∀ j, A j) → ℝ)
    (a₀ : ∀ i, A i) (hu : IsHarmonicGame u) (t : ℝ) :
    MeasurePreserving (effRepFlow u a₀ t)
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀)))
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀))) :=
  measurePreserving_effRepFlow u a₀ ((isHarmonicGame_iff_isIncompressibleGame u a₀).mp hu) t

theorem measurePreserving_effRepFlowDiffeomorph (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsIncompressibleGame u a₀) (t : ℝ) :
    MeasurePreserving (effRepFlowDiffeomorph u a₀ t)
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀)))
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀))) := by
  have heq : ⇑(effRepFlowDiffeomorph u a₀ t) = effRepFlow u a₀ t :=
    funext (effRepFlowDiffeomorph_apply u a₀ t)
  rw [heq]
  exact measurePreserving_effRepFlow u a₀ hu t

theorem riemannianVolume_effRepFlow_image (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (hu : IsIncompressibleGame u a₀) (t : ℝ) (s : Set (TauCeti.WithMetric (effProdShahMetric a₀))) :
    TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀))
        (effRepFlow u a₀ t '' s) =
      TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀))
        s := by
  have him : effRepFlow u a₀ t '' s = effRepFlow u a₀ (-t) ⁻¹' s := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨effRepFlow u a₀ (-t) z, hz, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      change effRepFlow u a₀ (-t) (effRepFlow u a₀ t w) ∈ s
      rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    · rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  rw [him]
  exact (measurePreserving_effRepFlow u a₀ hu (-t)).measure_preimage_emb
    ((effRepFlow u a₀).toHomeomorph (-t)).measurableEmbedding s

end VolumePreservation

section ExactSimplexVolume

/-- Scaled open corner of cube $\{x \in \mathbb{R}_{>0}^m \mid \sum_i x_i < \xi\}$. -/
def openCornerScaled (m : ℕ) (ξ : ℝ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < ξ}

/-- Shahshahani volume density $((\xi - \sum_i x_i) \prod_i x_i)^{-1/2}$ on `openCornerScaled`. -/
noncomputable def shahDensityScaled (m : ℕ) (ξ : ℝ) (x : Fin m → ℝ) : ℝ :=
  ((ξ - ∑ i, x i) * ∏ i, x i) ^ (-(1 / 2 : ℝ))

/-- Exact Shahshahani volume formula (`eq:sha-volume-simplex`, `App-Incompressible.tex:320`):
$V_m = \pi^{(m+1)/2} / \Gamma((m+1)/2)$. -/
noncomputable def shahVolumeFin (m : ℕ) : ℝ :=
  Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)

theorem shahVolumeFin_pos (m : ℕ) : 0 < shahVolumeFin m := by
  have h1 : 0 < Real.pi ^ (((m : ℝ) + 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos h1 h2

theorem shahVolumeFin_zero : shahVolumeFin 0 = 1 := by
  rw [shahVolumeFin, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem shahVolumeFin_one : shahVolumeFin 1 = Real.pi := by
  rw [shahVolumeFin, Nat.cast_one]
  norm_num [Real.Gamma_one]

theorem shahVolumeFin_two : shahVolumeFin 2 = 2 * Real.pi := by
  rw [shahVolumeFin, Nat.cast_ofNat]
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hgam : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((1 / 2 : ℝ) + 1) = Real.sqrt Real.pi * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h32, hgam, hpi]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

theorem shahVolumeFin_three : shahVolumeFin 3 = Real.pi ^ 2 := by
  rw [shahVolumeFin, Nat.cast_ofNat]
  have h2 : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
  have hgam : Real.Gamma 2 = 1 := by
    simp
  rw [h2, hgam, div_one, Real.rpow_two]

private theorem measurableSet_openCornerScaled (m : ℕ) (ξ : ℝ) :
    MeasurableSet (openCornerScaled m ξ) := by
  have heq : openCornerScaled m ξ =
      (⋂ i : Fin m, {x : Fin m → ℝ | 0 < x i}) ∩ {x : Fin m → ℝ | ∑ i, x i < ξ} := by
    ext x; simp [openCornerScaled]
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).measurableSet).inter
    (isOpen_lt (by fun_prop) continuous_const).measurableSet

private theorem measurable_shahDensityScaled (m : ℕ) (ξ : ℝ) :
    Measurable (shahDensityScaled m ξ) := by
  unfold shahDensityScaled
  have h1 : Measurable fun x : Fin m → ℝ ↦ ξ - ∑ i, x i := by fun_prop
  have h2 : Measurable fun x : Fin m → ℝ ↦ ∏ i, x i := by fun_prop
  exact (h1.mul h2).pow_const _

private theorem shahDensityScaled_nonneg (m : ℕ) {ξ : ℝ} {x : Fin m → ℝ}
    (hx : x ∈ openCornerScaled m ξ) : 0 ≤ shahDensityScaled m ξ x := by
  have h1 : 0 < ξ - ∑ i, x i := sub_pos.mpr hx.2
  have h2 : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx.1 i
  exact Real.rpow_nonneg (mul_pos h1 h2).le _

private theorem shahDensityScaled_smul (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {u : Fin m → ℝ}
    (hu : u ∈ openCornerScaled m 1) :
    shahDensityScaled m ξ (ξ • u) =
      ξ ^ (-(((m : ℝ) + 1) / 2)) * shahDensityScaled m 1 u := by
  unfold shahDensityScaled
  have hsum : ξ - ∑ i : Fin m, (ξ • u) i = ξ * (1 - ∑ i : Fin m, u i) := by
    change ξ - ∑ i : Fin m, ξ * u i = ξ * (1 - ∑ i : Fin m, u i)
    rw [← Finset.mul_sum]
    ring
  have hprod : ∏ i : Fin m, (ξ • u) i = ξ ^ m * ∏ i : Fin m, u i := by
    change ∏ i : Fin m, ξ * u i = ξ ^ m * ∏ i : Fin m, u i
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase : (ξ - ∑ i, (ξ • u) i) * ∏ i, (ξ • u) i =
      ξ ^ (m + 1) * ((1 - ∑ i, u i) * ∏ i, u i) := by
    rw [hsum, hprod, pow_succ']
    ring
  have hpow_pos : 0 ≤ ξ ^ (m + 1) := by positivity
  have hu_pos : 0 ≤ (1 - ∑ i, u i) * ∏ i, u i :=
    mul_nonneg (sub_pos.mpr hu.2).le (Finset.prod_pos fun i _ ↦ hu.1 i).le
  rw [hbase, Real.mul_rpow hpow_pos hu_pos, ← Real.rpow_natCast ξ (m + 1),
    ← Real.rpow_mul hξ.le]
  congr 2
  push_cast
  ring

private theorem lintegral_openCornerScaled_scale (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∫⁻ x in openCornerScaled m ξ, ENNReal.ofReal (shahDensityScaled m ξ x) ∂volume) =
      ENNReal.ofReal (ξ ^ (((m : ℝ) - 1) / 2)) *
        (∫⁻ u in openCornerScaled m 1, ENNReal.ofReal (shahDensityScaled m 1 u) ∂volume) := by
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun u ↦ ξ • u
  have he : MeasurableEmbedding f :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hξ.ne').unit).measurableEmbedding
  have him : f '' openCornerScaled m 1 = openCornerScaled m ξ := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨fun i ↦ mul_pos hξ (hu1 i), ?_⟩
      change ∑ i : Fin m, ξ * u i < ξ
      rw [← Finset.mul_sum]
      exact mul_lt_of_lt_one_right hξ hu2
    · intro ⟨hx1, hx2⟩
      refine ⟨ξ⁻¹ • x, ⟨fun i ↦ mul_pos (inv_pos.mpr hξ) (hx1 i), ?_⟩, ?_⟩
      · change ∑ i : Fin m, ξ⁻¹ * x i < 1
        rw [← Finset.mul_sum]
        calc ξ⁻¹ * ∑ i, x i < ξ⁻¹ * ξ := mul_lt_mul_of_pos_left hx2 (inv_pos.mpr hξ)
          _ = 1 := inv_mul_cancel₀ hξ.ne'
      · simp [f, smul_smul, mul_inv_cancel₀ hξ.ne']
  have hmap : Measure.map f (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal (ξ ^ m)⁻¹ • (volume : Measure (Fin m → ℝ)) := by
    have hm := Measure.map_addHaar_smul (volume : Measure (Fin m → ℝ)) hξ.ne'
    rw [Module.finrank_fin_fun ℝ, abs_of_pos (inv_pos.mpr (pow_pos hξ m))] at hm
    exact hm
  have hrest :
      (Measure.map f (volume : Measure (Fin m → ℝ))).restrict (openCornerScaled m ξ) =
        Measure.map f ((volume : Measure (Fin m → ℝ)).restrict (openCornerScaled m 1)) := by
    rw [← him, he.restrict_map, he.injective.preimage_image]
  have hlin_map :
      (∫⁻ x in openCornerScaled m ξ, ENNReal.ofReal (shahDensityScaled m ξ x)
          ∂Measure.map f volume) =
        ∫⁻ u in openCornerScaled m 1, ENNReal.ofReal (shahDensityScaled m ξ (f u)) ∂volume := by
    rw [hrest, he.lintegral_map]
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure] at hlin_map
  have hmul := congrArg (ENNReal.ofReal (ξ ^ m) * ·) hlin_map
  have hcancel : ENNReal.ofReal (ξ ^ m) * ENNReal.ofReal (ξ ^ m)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hξ.le m), mul_inv_cancel₀ (pow_ne_zero m hξ.ne'),
      ENNReal.ofReal_one]
  rw [smul_eq_mul, ← mul_assoc, hcancel, one_mul] at hmul
  rw [hmul]
  have hcongr :
      (∫⁻ u in openCornerScaled m 1, ENNReal.ofReal (shahDensityScaled m ξ (f u)) ∂volume) =
        ∫⁻ u in openCornerScaled m 1,
          ENNReal.ofReal (ξ ^ (-(((m : ℝ) + 1) / 2))) *
            ENNReal.ofReal (shahDensityScaled m 1 u) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_openCornerScaled m 1) fun u hu ↦ ?_
    rw [shahDensityScaled_smul m hξ hu, ENNReal.ofReal_mul (by positivity)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc ξ ^ m * ξ ^ (-(((m : ℝ) + 1) / 2))
      = ξ ^ (m : ℝ) * ξ ^ (-(((m : ℝ) + 1) / 2)) := by rw [Real.rpow_natCast]
    _ = ξ ^ ((m : ℝ) + -(((m : ℝ) + 1) / 2)) := (Real.rpow_add hξ _ _).symm
    _ = ξ ^ (((m : ℝ) - 1) / 2) := by congr 1; ring

private theorem beta_one_half_lintegral (m : ℕ) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((m : ℝ) - 1) / 2)) ∂volume) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + 2) / 2)) := by
  let u : ℂ := ((1 / 2 : ℝ) : ℂ)
  let v : ℂ := ((((m : ℝ) + 1) / 2 : ℝ) : ℂ)
  let gC : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)
  let gR : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((m : ℝ) - 1) / 2)
  have hu : 0 < u.re := by norm_num [u]
  have hv : 0 < v.re := by
    change 0 < (((m : ℝ) + 1) / 2)
    positivity
  have hconv : IntervalIntegrable gC volume 0 1 := Complex.betaIntegral_convergent hu hv
  have hint_Ioc : IntegrableOn gC (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hconv
  have hint_Ioo : IntegrableOn gC (Ioo 0 1) volume := hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hmatch : ∀ t ∈ Ioo (0 : ℝ) 1, gC t = (gR t : ℂ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hu1 : u - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
      simp only [u]; push_cast; norm_num
    have hv1 : v - 1 = ((((m : ℝ) - 1) / 2 : ℝ) : ℂ) := by
      simp only [v]; push_cast; ring
    have h1 : (t : ℂ) ^ (u - 1) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [hu1, ← Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ (v - 1) = (((1 - t) ^ (((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      rw [hv1, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht1]
    change (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) = (gR t : ℂ)
    rw [h1, h2, ← Complex.ofReal_mul]
  have hint_R : IntegrableOn gR (Ioo 0 1) volume := by
    refine (Complex.reCLM.integrable_comp hint_Ioo).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    simp [hmatch t ht]
  have hIoo_eq : (∫ t in Ioo (0 : ℝ) 1, gR t ∂volume) = (Complex.betaIntegral u v).re := by
    have hre1 : (∫ t in Ioo (0 : ℝ) 1, gR t ∂volume) =
        ∫ t in Ioo (0 : ℝ) 1, Complex.reCLM (gC t) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [hmatch t ht]
    have hre2 : (∫ t in Ioo (0 : ℝ) 1, Complex.reCLM (gC t) ∂volume) =
        Complex.reCLM (∫ t in Ioo (0 : ℝ) 1, gC t ∂volume) :=
      (Complex.reCLM.integral_comp_comm hint_Ioo)
    have hre3 : (∫ t in Ioo (0 : ℝ) 1, gC t ∂volume) = Complex.betaIntegral u v := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      rfl
    rw [hre1, hre2, hre3]
    rfl
  have hbeta_val :
      (Complex.betaIntegral u v).re =
        Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2) := by
    have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    have huv : u + v = ((((m : ℝ) + 2) / 2 : ℝ) : ℂ) := by
      simp only [u, v]; push_cast; ring
    have hgam_uv_pos : 0 < Real.Gamma (((m : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgam_uv_ne : Complex.Gamma (u + v) ≠ 0 := by
      rw [huv, Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr hgam_uv_pos.ne'
    have hbetaC :
        Complex.betaIntegral u v = Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) :=
      eq_div_of_mul_eq hgam_uv_ne (by simpa [mul_comm] using hgam.symm)
    have hre_num : Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) =
        (((Real.Gamma (1 / 2) * Real.Gamma (((m : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + 2) / 2)) : ℝ) : ℂ) := by
      rw [huv, show u = ((1 / 2 : ℝ) : ℂ) from rfl,
        show v = ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) from rfl,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast; rfl
    rw [hbetaC, hre_num, Complex.ofReal_re, Real.Gamma_one_half_eq]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] gR := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_R hnn]
  change ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, gR t ∂volume) = _
  rw [hIoo_eq, hbeta_val]

/-- Exact finite Shahshahani integral over `openCornerScaled m 1` equals
`shahVolumeFin m = π^{(m+1)/2} / Γ((m+1)/2)`. -/
theorem lintegral_openCornerScaled_one_eq (m : ℕ) :
    (∫⁻ x in openCornerScaled m 1, ENNReal.ofReal (shahDensityScaled m 1 x) ∂volume) =
      ENNReal.ofReal (shahVolumeFin m) := by
  induction m with
  | zero =>
    have huniv : openCornerScaled 0 1 = Set.univ := by
      ext x
      simp [openCornerScaled]
    have hval : ∀ x : Fin 0 → ℝ, ENNReal.ofReal (shahDensityScaled 0 1 x) = 1 := by
      intro x
      simp [shahDensityScaled]
    rw [huniv, Measure.restrict_univ]
    simp_rw [hval]
    rw [lintegral_one]
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_empty_univ, shahVolumeFin_zero, ENNReal.ofReal_one]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
      (openCornerScaled (m + 1) 1).indicator
        (fun x ↦ ENNReal.ofReal (shahDensityScaled (m + 1) 1 x))
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp (measurable_shahDensityScaled (m + 1) 1)).indicator
        (measurableSet_openCornerScaled (m + 1) 1)
    have hstep1 :
        (∫⁻ x in openCornerScaled (m + 1) 1,
            ENNReal.ofReal (shahDensityScaled (m + 1) 1 x) ∂volume) =
          ∫⁻ x, F x ∂volume :=
      (lintegral_indicator (measurableSet_openCornerScaled (m + 1) 1) _).symm
    have hstep2 : (∫⁻ x, F x ∂volume) = ∫⁻ p : ℝ × (Fin m → ℝ), F (e.symm p) ∂volume := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding F]
      rfl
    have hmem_equiv (t : ℝ) (u : Fin m → ℝ) :
        e.symm (t, u) ∈ openCornerScaled (m + 1) 1 ↔
          t ∈ Ioo (0 : ℝ) 1 ∧ u ∈ openCornerScaled m (1 - t) := by
      have he_eq : e.symm (t, u) = Fin.cons t u := by simp [e]
      rw [he_eq]
      constructor
      · intro ⟨h1, h2⟩
        have ht0 : 0 < t := by simpa using h1 0
        have hu_pos : ∀ j : Fin m, 0 < u j := fun j ↦ by simpa using h1 j.succ
        have hsum : t + ∑ j : Fin m, u j < 1 := by
          simpa [Fin.sum_univ_succ] using h2
        have hu_sum_nn : 0 ≤ ∑ j : Fin m, u j := Finset.sum_nonneg fun j _ ↦ (hu_pos j).le
        exact ⟨⟨ht0, by linarith⟩, ⟨hu_pos, by linarith⟩⟩
      · rintro ⟨⟨ht0, _⟩, ⟨hu_pos, hsum⟩⟩
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using ht0
          · simpa using hu_pos j
        · rw [Fin.sum_univ_succ]
          simpa using add_lt_of_lt_sub_left hsum
    have hdens_eq (t : ℝ) (u : Fin m → ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
        (hu : u ∈ openCornerScaled m (1 - t)) :
        shahDensityScaled (m + 1) 1 (e.symm (t, u)) =
          t ^ (-(1 / 2 : ℝ)) * shahDensityScaled m (1 - t) u := by
      have he_eq : e.symm (t, u) = Fin.cons t u := by simp [e]
      unfold shahDensityScaled
      rw [he_eq, Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have halg : (1 - (t + ∑ i : Fin m, u i)) * (t * ∏ i : Fin m, u i) =
          t * ((1 - t - ∑ i : Fin m, u i) * ∏ i : Fin m, u i) := by ring
      have ht_nn : 0 ≤ t := ht.1.le
      have hu_nn : 0 ≤ (1 - t - ∑ i : Fin m, u i) * ∏ i : Fin m, u i :=
        mul_nonneg (sub_pos.mpr hu.2).le (Finset.prod_pos fun i _ ↦ hu.1 i).le
      rw [halg, Real.mul_rpow ht_nn hu_nn]
    have hprod :
        (∫⁻ p : ℝ × (Fin m → ℝ), F (e.symm p) ∂volume) =
          ∫⁻ t, ∫⁻ u, F (e.symm (t, u)) ∂volume ∂volume :=
      lintegral_prod _ (hF_meas.comp e.symm.measurable).aemeasurable
    have houter :
        (∫⁻ t, ∫⁻ u, F (e.symm (t, u)) ∂volume ∂volume) =
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
              (∫⁻ u in openCornerScaled m (1 - t),
                ENNReal.ofReal (shahDensityScaled m (1 - t) u) ∂volume) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have hinner :
            (fun u : Fin m → ℝ ↦ F (e.symm (t, u))) =
              (openCornerScaled m (1 - t)).indicator
                (fun u ↦ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
                  ENNReal.ofReal (shahDensityScaled m (1 - t) u)) := by
          ext u
          by_cases hu : u ∈ openCornerScaled m (1 - t)
          · have hemem : e.symm (t, u) ∈ openCornerScaled (m + 1) 1 :=
              (hmem_equiv t u).mpr ⟨ht, hu⟩
            simp only [F, Set.indicator_of_mem hemem, Set.indicator_of_mem hu]
            rw [hdens_eq t u ht hu, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
          · have hemem : e.symm (t, u) ∉ openCornerScaled (m + 1) 1 := by
              rw [hmem_equiv]; exact fun h ↦ hu h.2
            simp only [F, Set.indicator_of_notMem hemem, Set.indicator_of_notMem hu]
        rw [hinner, lintegral_indicator (measurableSet_openCornerScaled m (1 - t)),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      · rw [Set.indicator_of_notMem ht]
        have hzero : ∀ u : Fin m → ℝ, F (e.symm (t, u)) = 0 := by
          intro u
          have hemem : e.symm (t, u) ∉ openCornerScaled (m + 1) 1 := by
            rw [hmem_equiv]; exact fun h ↦ ht h.1
          simp [F, Set.indicator_of_notMem hemem]
        simp_rw [hzero, lintegral_zero]
    have hinner_eval :
        (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
              (∫⁻ u in openCornerScaled m (1 - t),
                ENNReal.ofReal (shahDensityScaled m (1 - t) u) ∂volume) ∂volume) =
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((m : ℝ) - 1) / 2)) *
              ENNReal.ofReal (shahVolumeFin m) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [lintegral_openCornerScaled_scale m (sub_pos.mpr ht.2), ih, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    have hfin_step :
        (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((m : ℝ) - 1) / 2)) *
              ENNReal.ofReal (shahVolumeFin m) ∂volume) =
          ENNReal.ofReal (shahVolumeFin (m + 1)) := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, beta_one_half_lintegral m,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hgam_pos : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hpi_pow : Real.pi ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi =
          Real.pi ^ (((((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
        congr 1; push_cast; ring
      have hexp : ((m : ℝ) + 2) / 2 = ((((m + 1 : ℕ) : ℝ) + 1) / 2) := by
        push_cast; ring
      calc (Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)) *
            shahVolumeFin m
          = (Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 1) / 2) /
              Real.Gamma (((m : ℝ) + 2) / 2)) *
              (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) := rfl
        _ = (Real.pi ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi) /
              Real.Gamma (((m : ℝ) + 2) / 2) := by
            field_simp [hgam_pos.ne']
        _ = Real.pi ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) /
              Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / 2) := by
            rw [hpi_pow, hexp]
        _ = shahVolumeFin (m + 1) := rfl
    rw [hstep1, hstep2, hprod, houter, hinner_eval, hfin_step]

theorem integrableOn_shahDensityScaled_one (m : ℕ) :
    IntegrableOn (shahDensityScaled m 1) (openCornerScaled m 1) volume := by
  refine ⟨(measurable_shahDensityScaled m 1).aestronglyMeasurable, ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict (openCornerScaled m 1)] shahDensityScaled m 1 :=
    ae_restrict_of_forall_mem (measurableSet_openCornerScaled m 1) fun x hx ↦
      shahDensityScaled_nonneg m hx
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_openCornerScaled_one_eq m]
  exact ENNReal.ofReal_lt_top

theorem integral_openCornerScaled_one_eq (m : ℕ) :
    ∫ x in openCornerScaled m 1, shahDensityScaled m 1 x ∂volume = shahVolumeFin m := by
  have hnn : 0 ≤ᵐ[volume.restrict (openCornerScaled m 1)] shahDensityScaled m 1 :=
    ae_restrict_of_forall_mem (measurableSet_openCornerScaled m 1) fun x hx ↦
      shahDensityScaled_nonneg m hx
  have hof :
      ENNReal.ofReal (∫ x in openCornerScaled m 1, shahDensityScaled m 1 x ∂volume) =
        ENNReal.ofReal (shahVolumeFin m) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_shahDensityScaled_one m) hnn,
      lintegral_openCornerScaled_one_eq m]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (shahVolumeFin_pos m).le).mp hof

end ExactSimplexVolume

section ProductShahshahaniVolume

variable {ι : Type*} {A : ι → Type*}

private theorem measurePreserving_piCurry_symm [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun i (_ : EffAction A a₀ i) ↦ ℝ)).symm
      (Measure.pi fun i ↦ (volume : Measure (EffAction A a₀ i → ℝ)))
      (volume : Measure ((Σ i, EffAction A a₀ i) → ℝ)) := by
  let ψ := (MeasurableEquiv.piCurry (fun i (_ : EffAction A a₀ i) ↦ ℝ)).symm
  refine ⟨ψ.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : ψ ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : ι ↦ Set.univ.pi fun μ : EffAction A a₀ i ↦ s ⟨i, μ⟩ := by
    ext xe
    simp only [ψ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      MeasurableEquiv.coe_piCurry_symm]
    exact ⟨fun h i μ ↦ h ⟨i, μ⟩, fun h ⟨i, μ⟩ ↦ h i μ⟩
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
  change (∏ i : ι, (Measure.pi fun _ : EffAction A a₀ i ↦ (volume : Measure ℝ))
      (Set.univ.pi fun μ ↦ s ⟨i, μ⟩)) = _
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun p ↦ (volume : Measure ℝ) (s p))).symm

private noncomputable def effFactorShahIndicator [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (i : ι) (w : EffAction A a₀ i → ℝ) : ℝ :=
  (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)).indicator
    (fun v ↦ ((1 - ∑ ρ : EffAction A a₀ i, v ρ) *
      ∏ μ : EffAction A a₀ i, v μ) ^ (-(1 / 2 : ℝ))) w

private theorem effFactorShahIndicator_nonneg [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (i : ι) (w : EffAction A a₀ i → ℝ) :
    0 ≤ effFactorShahIndicator a₀ i w := by
  by_cases hw : w ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ))
  · simp only [effFactorShahIndicator, Set.indicator_of_mem hw]
    have h1 : 0 < 1 - ∑ ρ, w ρ := sub_pos.mpr hw.2
    have h2 : 0 < ∏ μ, w μ := Finset.prod_pos fun μ _ ↦ hw.1 μ
    exact Real.rpow_nonneg (mul_pos h1 h2).le _
  · simp [effFactorShahIndicator, Set.indicator_of_notMem hw]

private theorem integrable_effFactorShahIndicator [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (i : ι) :
    Integrable (effFactorShahIndicator a₀ i) volume := by
  let m := Fintype.card (EffAction A a₀ i)
  let e_i := Fintype.equivFin (EffAction A a₀ i)
  let ψ_i := MeasurableEquiv.piCongrLeft (fun _ : EffAction A a₀ i ↦ ℝ) e_i.symm
  have hmp : MeasurePreserving ψ_i volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : EffAction A a₀ i ↦ ℝ) e_i.symm
  have hψ_apply : ∀ (u : Fin m → ℝ) (μ : EffAction A a₀ i), ψ_i u μ = u (e_i μ) := fun u μ ↦ by
    change Equiv.piCongrLeft (fun _ ↦ ℝ) e_i.symm u μ = u (e_i μ)
    rw [Equiv.piCongrLeft_apply]
    simp
  have hint_sc : Integrable
      ((openCornerScaled m 1).indicator (shahDensityScaled m 1)) volume :=
    (integrableOn_shahDensityScaled_one m).integrable_indicator
      (measurableSet_openCornerScaled m 1)
  rw [← hmp.integrable_comp_emb ψ_i.measurableEmbedding]
  refine hint_sc.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  have hsum : ∑ μ : EffAction A a₀ i, ψ_i u μ = ∑ k : Fin m, u k := by
    simp_rw [hψ_apply]
    exact Fintype.sum_equiv e_i (fun μ ↦ u (e_i μ)) u fun _ ↦ rfl
  have hprod : ∏ μ : EffAction A a₀ i, ψ_i u μ = ∏ k : Fin m, u k := by
    simp_rw [hψ_apply]
    exact Fintype.prod_equiv e_i (fun μ ↦ u (e_i μ)) u fun _ ↦ rfl
  have hmem :
      ψ_i u ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) ↔
        u ∈ openCornerScaled m 1 := by
    have hpos : (∀ μ : EffAction A a₀ i, 0 < ψ_i u μ) ↔ ∀ k : Fin m, 0 < u k := by
      simp_rw [hψ_apply]
      exact ⟨fun h k ↦ by simpa using h (e_i.symm k), fun h μ ↦ h (e_i μ)⟩
    change ((∀ μ, 0 < ψ_i u μ) ∧ ∑ μ, ψ_i u μ < 1) ↔
      ((∀ k, 0 < u k) ∧ ∑ k, u k < 1)
    rw [hpos, hsum]
  by_cases hu : u ∈ openCornerScaled m 1
  · have hmem' :
        ψ_i u ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) :=
      hmem.mpr hu
    simp only [Function.comp_apply, effFactorShahIndicator, Set.indicator_of_mem hmem',
      Set.indicator_of_mem hu, shahDensityScaled]
    rw [hsum, hprod]
  · have hmem' :
        ψ_i u ∉ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) :=
      fun h ↦ hu (hmem.mp h)
    simp only [Function.comp_apply, effFactorShahIndicator, Set.indicator_of_notMem hmem',
      Set.indicator_of_notMem hu]

private theorem integral_effFactorShahIndicator [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (i : ι) :
    ∫ w, effFactorShahIndicator a₀ i w ∂volume =
      shahVolumeFin (Fintype.card (EffAction A a₀ i)) := by
  let m := Fintype.card (EffAction A a₀ i)
  let e_i := Fintype.equivFin (EffAction A a₀ i)
  let ψ_i := MeasurableEquiv.piCongrLeft (fun _ : EffAction A a₀ i ↦ ℝ) e_i.symm
  have hmp : MeasurePreserving ψ_i volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : EffAction A a₀ i ↦ ℝ) e_i.symm
  have hψ_apply : ∀ (u : Fin m → ℝ) (μ : EffAction A a₀ i), ψ_i u μ = u (e_i μ) := fun u μ ↦ by
    change Equiv.piCongrLeft (fun _ ↦ ℝ) e_i.symm u μ = u (e_i μ)
    rw [Equiv.piCongrLeft_apply]
    simp
  rw [← integral_openCornerScaled_one_eq m,
    ← integral_indicator (measurableSet_openCornerScaled m 1), ← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hsum : ∑ μ : EffAction A a₀ i, ψ_i u μ = ∑ k : Fin m, u k := by
    simp_rw [hψ_apply]
    exact Fintype.sum_equiv e_i (fun μ ↦ u (e_i μ)) u fun _ ↦ rfl
  have hprod : ∏ μ : EffAction A a₀ i, ψ_i u μ = ∏ k : Fin m, u k := by
    simp_rw [hψ_apply]
    exact Fintype.prod_equiv e_i (fun μ ↦ u (e_i μ)) u fun _ ↦ rfl
  have hmem :
      ψ_i u ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) ↔
        u ∈ openCornerScaled m 1 := by
    have hpos : (∀ μ : EffAction A a₀ i, 0 < ψ_i u μ) ↔ ∀ k : Fin m, 0 < u k := by
      simp_rw [hψ_apply]
      exact ⟨fun h k ↦ by simpa using h (e_i.symm k), fun h μ ↦ h (e_i μ)⟩
    change ((∀ μ, 0 < ψ_i u μ) ∧ ∑ μ, ψ_i u μ < 1) ↔
      ((∀ k, 0 < u k) ∧ ∑ k, u k < 1)
    rw [hpos, hsum]
  by_cases hu : u ∈ openCornerScaled m 1
  · have hmem' :
        ψ_i u ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) :=
      hmem.mpr hu
    simp only [effFactorShahIndicator, Set.indicator_of_mem hmem', Set.indicator_of_mem hu,
      shahDensityScaled]
    rw [hsum, hprod]
  · have hmem' :
        ψ_i u ∉ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) :=
      fun h ↦ hu (hmem.mp h)
    simp only [effFactorShahIndicator, Set.indicator_of_notMem hmem', Set.indicator_of_notMem hu]

private theorem card_effAction_add_one [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (i : ι) :
    Fintype.card (EffAction A a₀ i) + 1 = Fintype.card (A i) := by
  have _ : Nonempty (A i) := ⟨a₀ i⟩
  have h := Fintype.card_subtype_compl (fun a : A i ↦ a = a₀ i)
  have h1 : Fintype.card {a : A i // a = a₀ i} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card (A i) := Fintype.card_pos
  have heq : Fintype.card (EffAction A a₀ i) = Fintype.card {a : A i // ¬a = a₀ i} := rfl
  omega

/-- **Exact finite Shahshahani volume of the multi-player open corner of cube**
(`eq:sha-volume-simplex`, `App-Incompressible.tex:318-324`):
$\mathrm{vol}_{\mathrm{Sha}}(\mathcal{C}^\circ) =
\prod_i \pi^{|\mathcal{A}_i|/2} / \Gamma(|\mathcal{A}_i|/2) < \infty$. -/
theorem riemannianVolume_effProdShah_univ_eq_prod [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀))
        Set.univ =
      ENNReal.ofReal (∏ i : ι, Real.pi ^ ((Fintype.card (A i) : ℝ) / 2) /
        Real.Gamma ((Fintype.card (A i) : ℝ) / 2)) := by
  classical
  have hr := riemannianVolume_withMetric_eq_lintegral_equivFun (effWeightsBasis a₀)
    (fun w v w' ↦ by
      rw [effProdShahMetric_inner_eq_blockMatrix a₀ w v w']
      dsimp only
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl)
    MeasurableSet.univ
  rw [hr]
  let ψ := (MeasurableEquiv.piCurry (fun i (_ : EffAction A a₀ i) ↦ ℝ)).symm
  have hmp : MeasurePreserving ψ (Measure.pi fun i ↦ (volume : Measure (EffAction A a₀ i → ℝ)))
      (volume : Measure ((Σ i, EffAction A a₀ i) → ℝ)) :=
    measurePreserving_piCurry_symm a₀
  have he_eq : ∀ xe : EffWeights A a₀, (effWeightsBasis a₀).equivFun xe = ψ xe := by
    intro xe
    ext ⟨i, μ⟩
    change (effWeightsBasis a₀).repr xe ⟨i, μ⟩ = xe i μ
    exact effWeightsBasis_repr a₀ xe ⟨i, μ⟩
  have he_symm_eq : ∀ xe : EffWeights A a₀, (effWeightsBasis a₀).equivFun.symm (ψ xe) = xe := by
    intro xe
    rw [← he_eq xe]
    exact (effWeightsBasis a₀).equivFun.symm_apply_apply xe
  have him_eq :
      (fun z : TauCeti.WithMetric (effProdShahMetric a₀) ↦
          (effWeightsBasis a₀).equivFun z.ofWithMetric.1) '' Set.univ =
        ψ '' openCornerOfCube a₀ := by
    ext y
    constructor
    · rintro ⟨z, _, rfl⟩
      exact ⟨z.ofWithMetric.1, z.ofWithMetric.2, (he_eq z.ofWithMetric.1).symm⟩
    · rintro ⟨xe, hxe, rfl⟩
      exact ⟨TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩, Set.mem_univ _,
        by simp [he_eq]⟩
  rw [him_eq, ← lintegral_indicator (ψ.measurableEmbedding.measurableSet_image.mpr
      (isOpen_openCornerOfCube a₀).measurableSet),
    ← hmp.lintegral_comp_emb ψ.measurableEmbedding]
  have hprod_int : Integrable (fun xe : EffWeights A a₀ ↦ ∏ i, effFactorShahIndicator a₀ i (xe i))
      (Measure.pi fun i ↦ (volume : Measure (EffAction A a₀ i → ℝ))) :=
    Integrable.fintype_prod_dep (integrable_effFactorShahIndicator a₀)
  have hprod_nn : 0 ≤ᵐ[Measure.pi fun i ↦ (volume : Measure (EffAction A a₀ i → ℝ))]
      fun xe : EffWeights A a₀ ↦ ∏ i, effFactorShahIndicator a₀ i (xe i) :=
    Filter.Eventually.of_forall fun xe ↦ Finset.prod_nonneg fun i _ ↦
      effFactorShahIndicator_nonneg a₀ i (xe i)
  have hcongr :
      (fun xe : EffWeights A a₀ ↦
          (ψ '' openCornerOfCube a₀).indicator
            (fun y ↦ ENNReal.ofReal (Real.sqrt (effProdShahMatrix a₀
              ((effWeightsBasis a₀).equivFun.symm y)).det)) (ψ xe)) =
        fun xe : EffWeights A a₀ ↦ ENNReal.ofReal (∏ i, effFactorShahIndicator a₀ i (xe i)) := by
    ext xe
    by_cases hxe : xe ∈ openCornerOfCube a₀
    · have hψ_mem : ψ xe ∈ ψ '' openCornerOfCube a₀ := Set.mem_image_of_mem ψ hxe
      rw [Set.indicator_of_mem hψ_mem, he_symm_eq xe]
      have hx_ne : ∀ i μ, xe i μ ≠ 0 := fun i μ ↦ ((hxe i).1 μ).ne'
      have hx0 : ∀ i, 1 - ∑ ρ, xe i ρ ≠ 0 := fun i ↦ (sub_pos.mpr (hxe i).2).ne'
      rw [det_effProdShahMatrix a₀ hx_ne hx0]
      have hfac : ∀ i : ι, 0 ≤ ((1 - ∑ ρ, xe i ρ) * ∏ μ, xe i μ)⁻¹ := fun i ↦
        (inv_pos.mpr (mul_pos (sub_pos.mpr (hxe i).2)
          (Finset.prod_pos fun μ _ ↦ (hxe i).1 μ))).le
      have hsqrt_prod :
          Real.sqrt (∏ i : ι, ((1 - ∑ ρ, xe i ρ) * ∏ μ, xe i μ)⁻¹) =
            ∏ i : ι, effFactorShahIndicator a₀ i (xe i) := by
        rw [Real.sqrt_prod Finset.univ fun i _ ↦ hfac i]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmem_i : xe i ∈ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) :=
          hxe i
        simp only [effFactorShahIndicator, Set.indicator_of_mem hmem_i]
        have hpos_i : 0 ≤ (1 - ∑ ρ, xe i ρ) * ∏ μ, xe i μ :=
          mul_nonneg (sub_pos.mpr (hxe i).2).le (Finset.prod_pos fun μ _ ↦ (hxe i).1 μ).le
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hpos_i, ← Real.rpow_neg hpos_i]
      rw [hsqrt_prod]
    · have hψ_nmem : ψ xe ∉ ψ '' openCornerOfCube a₀ := fun ⟨w, hw, hweq⟩ ↦
        hxe ((ψ.injective hweq) ▸ hw)
      rw [Set.indicator_of_notMem hψ_nmem]
      obtain ⟨i₀, hi₀⟩ :
          ∃ i : ι, xe i ∉ (openCornerFactor (A i) (a₀ i) : Set (EffFactor (A i) (a₀ i) → ℝ)) := by
        by_contra hall
        push Not at hall
        exact hxe hall
      have hprod0 : (∏ i, effFactorShahIndicator a₀ i (xe i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [effFactorShahIndicator, Set.indicator_of_notMem hi₀])
      rw [hprod0, ENNReal.ofReal_zero]
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
    integral_fintype_prod_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_effFactorShahIndicator a₀ i, shahVolumeFin]
  have hcard : ((Fintype.card (EffAction A a₀ i) : ℝ) + 1) / 2 =
      (Fintype.card (A i) : ℝ) / 2 := by
    have hc := card_effAction_add_one a₀ i
    exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) / 2) hc
  rw [hcard]

/-- Total Shahshahani volume of `TauCeti.WithMetric (effProdShahMetric a₀)` is finite
(`IsFiniteMeasure`). -/
theorem isFiniteMeasure_riemannianVolume_effProdShah [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    IsFiniteMeasure
      (TauCeti.riemannianVolume 𝓘(ℝ, EffWeights A a₀)
        (TauCeti.WithMetric (effProdShahMetric a₀))) := by
  refine ⟨?_⟩
  rw [riemannianVolume_effProdShah_univ_eq_prod a₀]
  exact ENNReal.ofReal_lt_top

end ProductShahshahaniVolume

end Papers.arxiv_2405_07224

