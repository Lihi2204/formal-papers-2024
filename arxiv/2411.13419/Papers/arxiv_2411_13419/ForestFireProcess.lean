module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2411_13419.ForestFire
public import Papers.arxiv_2411_13419.ForestFireOccupancy

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Forest Fire Probabilistic Process Predicate and Canonical Sample Space

Probabilistic interface and canonical product measure witness for the forest fire process on `ℕ`
built on `Papers.arxiv-2411.13419.ForestFire` and `Papers.arxiv-2411.13419.ForestFireOccupancy`:

1. **`IsForestFireProcess`**: `Prop` structure asserting measurability of `ξ, θ, Δ`,
   a.s. positivity of `ξ`, a.s. nonnegativity of `θ, Δ`, and a.s. divergence of regrowth partial
   sums `∑ i < N, ξ · x i → ∞`.
2. **Almost-sure infinite site-burn theorem**
   (`ae_forall_strictMono_and_tendsto_siteFireTime`): almost surely every site
   burns infinitely often at positive, strictly increasing times diverging to `∞`, `siteOccupancy`
   is right-continuous everywhere, and `fireReach` is unbounded.
3. **Canonical sample space and product measure** (`ForestFireSample`,
   `forestFireMeasure`): independent `expMeasure r` regrowth times (`r > 0`) and
   arbitrary nonnegative burning-duration / spreading-delay laws `μθ, μΔ`, together with positive
   witness `isForestFireProcess_forestFireMeasure` and negative witness
   `not_isForestFireProcess_zero_xi`.

## Main declarations

* `IsForestFireProcess`
* `ae_forall_strictMono_and_tendsto_siteFireTime`
* `ForestFireSample`, `sampleXi`,
  `sampleTheta`, `sampleDelta`,
  `forestFireMeasure`
* `isForestFireProcess_forestFireMeasure`,
  `not_isForestFireProcess_zero_xi`

## Source correspondence

`revision1__1_.tex`:
* Independence / exponential-regrowth probability space setup (lines 76–90):
  `IsForestFireProcess`, `ForestFireSample`,
  `forestFireMeasure`,
  `isForestFireProcess_forestFireMeasure`.
* `\label{t:infirexists}` (lines 180–193):
  `ae_forall_strictMono_and_tendsto_siteFireTime`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

section ProcessAndSampleSpace

/-- Canonical `Prop` structure characterizing probabilistic forest fire driving data `(ξ, θ, Δ)` on
a probability space `(Ω, P)`:
* every coordinate `ξ · x i`, `θ · x i`, `Δ · x i` is measurable,
* regrowth times `ξ` are almost surely positive,
* burning durations `θ` and spreading delays `Δ` are almost surely nonnegative,
* at each site `x`, the regrowth sequence `(ξ · x i)_{i ≥ 0}` has diverging partial sums almost
  surely. -/
structure IsForestFireProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_xi : ∀ x i, Measurable fun ω ↦ ξ ω x i
  measurable_theta : ∀ x i, Measurable fun ω ↦ θ ω x i
  measurable_delta : ∀ x i, Measurable fun ω ↦ Δ ω x i
  ae_xi_pos : ∀ x i, ∀ᵐ ω ∂P, 0 < ξ ω x i
  ae_theta_nonneg : ∀ x i, ∀ᵐ ω ∂P, 0 ≤ θ ω x i
  ae_delta_nonneg : ∀ x i, ∀ᵐ ω ∂P, 0 ≤ Δ ω x i
  ae_tendsto_sum_xi : ∀ x, ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ξ ω x i) atTop atTop

/-- **Almost-sure infinite site-burn theorem** (`t:infirexists`): for any `IsForestFireProcess`,
almost surely every site burns infinitely often at positive, strictly increasing times diverging to
`∞`, `siteOccupancy` is right-continuous everywhere, and `fireReach` is unbounded. -/
theorem ae_forall_strictMono_and_tendsto_siteFireTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsForestFireProcess P ξ θ Δ) :
    ∀ᵐ ω ∂P, ∀ x : ℕ,
      (∀ i : ℕ, ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) x k = i ∧
        fireReaches (ξ ω) (θ ω) (Δ ω) x k) ∧
      StrictMono (siteFireTime (ξ ω) (θ ω) (Δ ω) x) ∧
      0 < siteFireTime (ξ ω) (θ ω) (Δ ω) x 0 ∧
      Tendsto (siteFireTime (ξ ω) (θ ω) (Δ ω) x) atTop atTop ∧
      (∀ t : ℝ, ContinuousWithinAt (siteOccupancy (ξ ω) (θ ω) (Δ ω) x) (Set.Ici t) t) ∧
      (∀ i : ℕ, ∃ k, i ≤ k ∧ (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) (Δ ω) k) := by
  have hξ : ∀ᵐ ω ∂P, ∀ x i, 0 < ξ ω x i :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ hff.ae_xi_pos x i
  have hθ : ∀ᵐ ω ∂P, ∀ x i, 0 ≤ θ ω x i :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ hff.ae_theta_nonneg x i
  have hΔ : ∀ᵐ ω ∂P, ∀ x i, 0 ≤ Δ ω x i :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ hff.ae_delta_nonneg x i
  have hdiv : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ξ ω x i) atTop atTop :=
    ae_all_iff.mpr hff.ae_tendsto_sum_xi
  filter_upwards [hξ, hθ, hΔ, hdiv] with ω hξω hθω hΔω hdivω x
  obtain ⟨hex, hmono, hpos, htend⟩ :=
    exists_fireReaches_and_strictMono_and_tendsto_siteFireTime hξω hθω hΔω hdivω x
  refine ⟨hex, hmono, hpos, htend, fun t ↦ ?_, fun i ↦ ?_⟩
  · exact continuousWithinAt_siteOccupancy_Ici (hξω x) (hθω x) hex htend t
  · exact exists_coe_le_fireReach hξω hθω hΔω hdivω x i

/-- Canonical sample space `((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)` carrying the product
measure of independent exponential regrowth waiting times, burning durations, and spreading
delays. -/
abbrev ForestFireSample : Type :=
  (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)

/-- Canonical regrowth coordinate projection on `ForestFireSample`. -/
def sampleXi (ω : ForestFireSample) (x i : ℕ) : ℝ := ω.1 (x, i)

@[simp, grind =]
theorem sampleXi_apply (ω : ForestFireSample) (x i : ℕ) :
    sampleXi ω x i = ω.1 (x, i) := by
  unfold sampleXi; rfl

/-- Canonical burning-duration coordinate projection on `ForestFireSample`. -/
def sampleTheta (ω : ForestFireSample) (x i : ℕ) : ℝ := ω.2.1 (x, i)

@[simp, grind =]
theorem sampleTheta_apply (ω : ForestFireSample) (x i : ℕ) :
    sampleTheta ω x i = ω.2.1 (x, i) := by
  unfold sampleTheta; rfl

/-- Canonical spreading-delay coordinate projection on `ForestFireSample`. -/
def sampleDelta (ω : ForestFireSample) (x i : ℕ) : ℝ := ω.2.2 (x, i)

@[simp, grind =]
theorem sampleDelta_apply (ω : ForestFireSample) (x i : ℕ) :
    sampleDelta ω x i = ω.2.2 (x, i) := by
  unfold sampleDelta; rfl

/-- Canonical product probability measure on `ForestFireSample`: independent `expMeasure r`
regrowth times (for `r > 0`) together with arbitrary nonnegative probability law families
`μθ, μΔ : ℕ → ℕ → Measure ℝ`. -/
noncomputable def forestFireMeasure (r : ℝ) (μθ μΔ : ℕ → ℕ → Measure ℝ) :
    Measure ForestFireSample :=
  (Measure.infinitePi fun (_ : ℕ × ℕ) ↦ expMeasure r).prod
    ((Measure.infinitePi fun p : ℕ × ℕ ↦ μθ p.1 p.2).prod
      (Measure.infinitePi fun p : ℕ × ℕ ↦ μΔ p.1 p.2))

/-- Definitional expansion of `forestFireMeasure`. -/
theorem forestFireMeasure_def (r : ℝ) (μθ μΔ : ℕ → ℕ → Measure ℝ) :
    forestFireMeasure r μθ μΔ =
      (Measure.infinitePi fun (_ : ℕ × ℕ) ↦ expMeasure r).prod
        ((Measure.infinitePi fun p : ℕ × ℕ ↦ μθ p.1 p.2).prod
          (Measure.infinitePi fun p : ℕ × ℕ ↦ μΔ p.1 p.2)) := by
  unfold forestFireMeasure; rfl

/-- **Positive witness**: for any rate `r > 0` and probability laws `μθ, μΔ` supported on
`[0, ∞)`, `(ForestFireSample, forestFireMeasure r μθ μΔ)` satisfies `IsForestFireProcess`. -/
theorem isForestFireProcess_forestFireMeasure {r : ℝ} (hr : 0 < r)
    (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)]
    (hθ : ∀ x i, ∀ᵐ t ∂(μθ x i), 0 ≤ t) (hΔ : ∀ x i, ∀ᵐ t ∂(μΔ x i), 0 ≤ t) :
    IsForestFireProcess (forestFireMeasure r μθ μΔ) sampleXi sampleTheta sampleDelta := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (Measure.infinitePi fun (_ : ℕ × ℕ) ↦ expMeasure r) :=
    inferInstance
  have : IsProbabilityMeasure (Measure.infinitePi fun p : ℕ × ℕ ↦ μθ p.1 p.2) :=
    inferInstance
  have : IsProbabilityMeasure (Measure.infinitePi fun p : ℕ × ℕ ↦ μΔ p.1 p.2) :=
    inferInstance
  have hP : IsProbabilityMeasure (forestFireMeasure r μθ μΔ) := by
    unfold forestFireMeasure
    infer_instance
  have h_xi_meas : ∀ x i, Measurable fun ω : ForestFireSample ↦ sampleXi ω x i :=
    fun x i ↦ (measurable_pi_apply (x, i)).comp measurable_fst
  have h_th_meas : ∀ x i, Measurable fun ω : ForestFireSample ↦ sampleTheta ω x i :=
    fun x i ↦ (measurable_pi_apply (x, i)).comp (measurable_fst.comp measurable_snd)
  have h_de_meas : ∀ x i, Measurable fun ω : ForestFireSample ↦ sampleDelta ω x i :=
    fun x i ↦ (measurable_pi_apply (x, i)).comp (measurable_snd.comp measurable_snd)
  have h_map1 : (forestFireMeasure r μθ μΔ).map Prod.fst =
      Measure.infinitePi fun (_ : ℕ × ℕ) ↦ expMeasure r := by
    unfold forestFireMeasure
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h_map2 : (forestFireMeasure r μθ μΔ).map (fun ω ↦ ω.2.1) =
      Measure.infinitePi fun p : ℕ × ℕ ↦ μθ p.1 p.2 := by
    unfold forestFireMeasure
    have hcomp : (fun ω : ForestFireSample ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have h_map3 : (forestFireMeasure r μθ μΔ).map (fun ω ↦ ω.2.2) =
      Measure.infinitePi fun p : ℕ × ℕ ↦ μΔ p.1 p.2 := by
    unfold forestFireMeasure
    have hcomp : (fun ω : ForestFireSample ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have h_ae_xi_pos : ∀ x i, ∀ᵐ ω ∂(forestFireMeasure r μθ μΔ), 0 < sampleXi ω x i := by
    intro x i
    have hlaw : (forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleXi ω x i) = expMeasure r := by
      have hcomp : (fun ω : ForestFireSample ↦ sampleXi ω x i) =
          (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (x, i)) measurable_fst, h_map1,
        Measure.infinitePi_map_eval]
    have hmp : ∀ᵐ t ∂((forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleXi ω x i)), 0 < t := by
      rw [hlaw]
      exact TauCeti.Probability.ae_pos_expMeasure r
    exact ae_of_ae_map (h_xi_meas x i).aemeasurable hmp
  have h_ae_th : ∀ x i, ∀ᵐ ω ∂(forestFireMeasure r μθ μΔ), 0 ≤ sampleTheta ω x i := by
    intro x i
    have hlaw : (forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleTheta ω x i) = μθ x i := by
      have hcomp : (fun ω : ForestFireSample ↦ sampleTheta ω x i) =
          (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) ∘ (Prod.fst ∘ Prod.snd) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (x, i))
          (measurable_fst.comp measurable_snd)]
      change ((forestFireMeasure r μθ μΔ).map (fun ω : ForestFireSample ↦ ω.2.1)).map
        (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) = μθ x i
      rw [h_map2, Measure.infinitePi_map_eval]
    have hmp : ∀ᵐ t ∂((forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleTheta ω x i)), 0 ≤ t := by
      rw [hlaw]
      exact hθ x i
    exact ae_of_ae_map (h_th_meas x i).aemeasurable hmp
  have h_ae_de : ∀ x i, ∀ᵐ ω ∂(forestFireMeasure r μθ μΔ), 0 ≤ sampleDelta ω x i := by
    intro x i
    have hlaw : (forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleDelta ω x i) = μΔ x i := by
      have hcomp : (fun ω : ForestFireSample ↦ sampleDelta ω x i) =
          (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) ∘ (Prod.snd ∘ Prod.snd) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (x, i))
          (measurable_snd.comp measurable_snd)]
      change ((forestFireMeasure r μθ μΔ).map (fun ω : ForestFireSample ↦ ω.2.2)).map
        (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) = μΔ x i
      rw [h_map3, Measure.infinitePi_map_eval]
    have hmp : ∀ᵐ t ∂((forestFireMeasure r μθ μΔ).map (fun ω ↦ sampleDelta ω x i)), 0 ≤ t := by
      rw [hlaw]
      exact hΔ x i
    exact ae_of_ae_map (h_de_meas x i).aemeasurable hmp
  have h_ae_div : ∀ x, ∀ᵐ ω ∂(forestFireMeasure r μθ μΔ),
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, sampleXi ω x i) atTop atTop := by
    intro x
    let X : ℕ → ForestFireSample → ℝ := fun i ω ↦ sampleXi ω x i
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦ h_xi_meas x i
    have hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) (forestFireMeasure r μθ μΔ)) := by
      have hind_all : iIndepFun (fun (p : ℕ × ℕ) (ω : ForestFireSample) ↦ sampleXi ω p.1 p.2)
          (forestFireMeasure r μθ μΔ) := by
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (p : ℕ × ℕ) ω ↦ sampleXi ω p.1 p.2)
          (fun p ↦ h_xi_meas p.1 p.2)]
        have heq_fun : (fun ω (p : ℕ × ℕ) ↦ sampleXi ω p.1 p.2) = Prod.fst := rfl
        rw [heq_fun, h_map1]
        congrm Measure.infinitePi fun p ↦ ?_
        have hcomp : (fun ω : ForestFireSample ↦ sampleXi ω p.1 p.2) =
            (fun f : ℕ × ℕ → ℝ ↦ f p) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply p) measurable_fst, h_map1,
          Measure.infinitePi_map_eval]
      intro i j hij
      have hne : (x, i) ≠ (x, j) := by simp [hij]
      exact hind_all.indepFun hne
    have hX_ident : ∀ i, IdentDistrib (X i) (X 0)
        (forestFireMeasure r μθ μΔ) (forestFireMeasure r μθ μΔ) := by
      intro i
      refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
      have hlaw : ∀ j, (forestFireMeasure r μθ μΔ).map (X j) = expMeasure r := by
        intro j
        have hcomp : X j = (fun f : ℕ × ℕ → ℝ ↦ f (x, j)) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply (x, j)) measurable_fst, h_map1,
          Measure.infinitePi_map_eval]
      rw [hlaw i, hlaw 0]
    have hX0_law : HasLaw (X 0) (expMeasure r) (forestFireMeasure r μθ μΔ) := by
      refine ⟨(hX_meas 0).aemeasurable, ?_⟩
      have hcomp : X 0 = (fun f : ℕ × ℕ → ℝ ↦ f (x, 0)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (x, 0)) measurable_fst, h_map1,
        Measure.infinitePi_map_eval]
    have hX0_int : Integrable (X 0) (forestFireMeasure r μθ μΔ) :=
      hX0_law.integrable ((TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two)
    have hslln := ProbabilityTheory.strong_law_ae_real X hX0_int hX_indep hX_ident
    have hmean_pos : 0 < ∫ ω, X 0 ω ∂(forestFireMeasure r μθ μΔ) := by
      rw [hX0_law.integral_eq, TauCeti.Probability.integral_id_expMeasure hr]
      exact inv_pos.mpr hr
    filter_upwards [hslln] with ω hω
    have hm : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((∑ i ∈ Finset.range N, X i ω) / (N : ℝ)))
        atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos hmean_pos hω
    refine hm.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
    rfl
  exact ⟨hP, h_xi_meas, h_th_meas, h_de_meas, h_ae_xi_pos, h_ae_th, h_ae_de, h_ae_div⟩

/-- **Negative witness**: the deterministic constant `ξ = 0` process on `PUnit` does not satisfy
`IsForestFireProcess` (its regrowth times are not positive). -/
theorem not_isForestFireProcess_zero_xi :
    ¬ IsForestFireProcess (Measure.dirac PUnit.unit)
      (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  intro hff
  have h := hff.ae_xi_pos 0 0
  simp at h

end ProcessAndSampleSpace

end Papers.arxiv_2411_13419
