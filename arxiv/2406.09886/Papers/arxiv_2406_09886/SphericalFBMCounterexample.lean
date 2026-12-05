module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_09886.RandomWalkBridge
public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Papers.arxiv_2406_09886.SphericalDetOriginCounterexample
public import Papers.arxiv_2406_09886.SphericalFBM
public import Papers.arxiv_2406_09886.SphericalFBMKernel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2406_09886.SphericalCyclicCounterexample
import Papers.arxiv_2406_09886.SphericalUniform
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples on Genuine Spherical FBM to `prop:sfbm_increments`

Compiling counterexamples on genuine `IsSphericalFBM` processes documenting the two source
discrepancies
in Proposition `prop:sfbm_increments` (lines 512–518 of `occupation_time.tex`):

1. **Failure of `Cyc(4)` cyclic exchangeability on `S¹` (`d = 2, m = 3`)**: even when cyclic-shift
   invariance holds (`sfbm_circle_detOrigin_increments_shiftInvariant`), for any genuine
   `IsSphericalFBM 2 (1/2) O X P` (`θ(O) = 0`) — and concretely for `circleWienerProcess` — the
   ordered increments `ξ_k = X_{U_{3:k+1}} - X_{U_{3:k}}` satisfy `E[ξ_0 ξ_1] = -π/8` while
   `E[ξ_1 ξ_3] = -3π/16`, violating invariance under the 4-cycle `σ = (0 1 3 2) ∈ Cyc(4)`.
2. **Failure of cyclic-shift invariance with deterministic pole on `S²` (`d = 3, m = 3`)**: for any
   genuine `IsSphericalFBM 3 (1/2) sphere3NorthPole X P` (non-vacuous via `exists_isSphericalFBM`),
   `E[ξ_0^2] = π/2 > E[ξ_1^2]`, so the consecutive increments are not even shift-invariant.

## Main declarations

* `Papers.«arxiv-2406.09886».counterexample_sfbm_d2_m3_not_cyclicallyExchangeable`: general `d = 2`
  `IsSphericalFBM` disproof of `IsCyclicallyExchangeable`.
* `Papers.«arxiv-2406.09886».counterexample_circleWiener_m3_not_cyclicallyExchangeable`: concrete
  instantiation on `circleWienerProcess`.
* `Papers.«arxiv-2406.09886».counterexample_sfbm_d3_m3_detOrigin_not_shiftInvariant`: general
  `d = 3, O = e₀` `IsSphericalFBM` disproof of cyclic-shift invariance.

## Source correspondence

* `occupation_time.tex`: Section 2.1, Proposition
  `prop:sfbm_increments`, lines 512–518.

## Formalization notes

* Proposition `prop:sfbm_increments` claims full `Cyc(m+1)` exchangeability of ordered increments
  anchored at deterministic `O` (`θ(O) = 0`); both theorems in this file exhibit counterexamples on
  genuine `IsSphericalFBM` processes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Shared `IsSphericalFBM` product-space increment covariance formula -/

section ProductMomentHelpers

private lemma integrable_sfbm_prod_sub {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {d : ℕ} {H : ℝ} (hH : 0 < H) {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM d H O X P) {ν : Measure β} [IsProbabilityMeasure ν]
    (s t : β → Sph d) (hs : AEMeasurable s ν) (ht : AEMeasurable t ν) :
    Integrable (fun q : Ω × β ↦ (X (s q.2) q.1 - X (t q.2) q.1) ^ 2) (P.prod ν) := by
  have := hX.isProbability
  let f : Ω × β → ℝ := fun q ↦ (X (s q.2) q.1 - X (t q.2) q.1) ^ 2
  have hsm : Measurable (fun p : Ω × Sph d ↦ X p.2 p.1) := hX.measurable_uncurry
  have h_s : AEMeasurable (fun q : Ω × β ↦ X (s q.2) q.1) (P.prod ν) :=
    hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have h_t : AEMeasurable (fun q : Ω × β ↦ X (t q.2) q.1) (P.prod ν) :=
    hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (ht.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hf_meas : AEStronglyMeasurable f (P.prod ν) :=
    ((h_s.sub h_t).pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff' hf_meas).mpr ⟨Filter.Eventually.of_forall fun b ↦ ?_, ?_⟩
  · have hmem : MemLp (fun ω ↦ X (s b) ω - X (t b) ω) 2 P :=
      (hX.memLp_two (s b)).sub (hX.memLp_two (t b))
    simpa [f, Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  · have hb_int : ∀ b : β, ∫ ω, ‖f (ω, b)‖ ∂P = sphereDist (s b) (t b) ^ (2 * H) :=
      fun b ↦ by
        simp_rw [f, Real.norm_of_nonneg (sq_nonneg _)]
        exact hX.increments_sq (s b) (t b)
    simp_rw [hb_int]
    refine Integrable.of_bound
      ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * H)).measurable.comp_aemeasurable
        (aemeasurable_sphereDist_pair hs ht)).aestronglyMeasurable
      (Real.pi ^ (2 * H)) (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sphereDist_nonneg _ _) _)]
    exact Real.rpow_le_rpow (sphereDist_nonneg _ _) (sphereDist_le_pi _ _)
      (by positivity)

private lemma integrable_sfbm_prod_mul {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {d : ℕ} {H : ℝ} (hH : 0 < H) {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM d H O X P) {ν : Measure β} [IsProbabilityMeasure ν]
    (s s' t t' : β → Sph d) (hs : AEMeasurable s ν) (hs' : AEMeasurable s' ν)
    (ht : AEMeasurable t ν) (ht' : AEMeasurable t' ν) :
    Integrable (fun q : Ω × β ↦
      (X (s' q.2) q.1 - X (s q.2) q.1) * (X (t' q.2) q.1 - X (t q.2) q.1)) (P.prod ν) := by
  have := hX.isProbability
  have h1 := integrable_sfbm_prod_sub hH hX s' s hs' hs
  have h2 := integrable_sfbm_prod_sub hH hX t' t ht' ht
  have hsm : Measurable (fun p : Ω × Sph d ↦ X p.2 p.1) := hX.measurable_uncurry
  have hL : AEMeasurable (fun q : Ω × β ↦ X (s' q.2) q.1 - X (s q.2) q.1) (P.prod ν) :=
    (hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (hs'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).sub
      (hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
        (hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  have hR : AEMeasurable (fun q : Ω × β ↦ X (t' q.2) q.1 - X (t q.2) q.1) (P.prod ν) :=
    (hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (ht'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).sub
      (hsm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
        (ht.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  refine ((h1.add h2).div_const 2).mono (hL.mul hR).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hbd := two_mul_le_add_sq |X (s' q.2) q.1 - X (s q.2) q.1|
    |X (t' q.2) q.1 - X (t q.2) q.1|
  rw [sq_abs, sq_abs] at hbd
  rw [Real.norm_eq_abs, abs_mul]
  calc |X (s' q.2) q.1 - X (s q.2) q.1| * |X (t' q.2) q.1 - X (t q.2) q.1|
      ≤ ((X (s' q.2) q.1 - X (s q.2) q.1) ^ 2 + (X (t' q.2) q.1 - X (t q.2) q.1) ^ 2) / 2 := by
        linarith
    _ ≤ ‖((X (s' q.2) q.1 - X (s q.2) q.1) ^ 2 + (X (t' q.2) q.1 - X (t q.2) q.1) ^ 2) / 2‖ :=
        Real.le_norm_self _

private lemma integral_sfbm_prod_mul {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {d : ℕ} {H : ℝ} (hH : 0 < H) {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM d H O X P) {ν : Measure β} [IsProbabilityMeasure ν]
    (s s' t t' : β → Sph d) (hs : AEMeasurable s ν) (hs' : AEMeasurable s' ν)
    (ht : AEMeasurable t ν) (ht' : AEMeasurable t' ν) :
    ∫ q : Ω × β, (X (s' q.2) q.1 - X (s q.2) q.1) * (X (t' q.2) q.1 - X (t q.2) q.1) ∂(P.prod ν) =
      (1 / 2 : ℝ) * ∫ b,
        (sphereDist (s' b) (t b) ^ (2 * H) +
          sphereDist (s b) (t' b) ^ (2 * H) -
          sphereDist (s' b) (t' b) ^ (2 * H) -
          sphereDist (s b) (t b) ^ (2 * H)) ∂ν := by
  have := hX.isProbability
  rw [integral_prod_symm _ (integrable_sfbm_prod_mul hH hX s s' t t' hs hs' ht ht')]
  simp_rw [hX.integral_sub_mul_sub]
  exact integral_const_mul _ _

private lemma measurable_sphereOrderStatWithEndpoints_two (O : Sph 2) (m : ℕ) (r : Fin (m + 2)) :
    Measurable (fun u : Fin m → Sph 2 ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u r) := by
  induction r using Fin.cases with
  | zero => simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_zero]; exact measurable_const
  | succ r =>
    induction r using Fin.lastCases with
    | last =>
      simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_succ, Fin.snoc_last]
      exact measurable_const
    | cast i =>
      have heq : (fun u : Fin m → Sph 2 ↦
            sphereOrderStatisticWithEndpoints 2 le_rfl O u i.castSucc.succ) =
          fun u ↦ u (Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) i) := by
        ext u
        simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_succ, Fin.snoc_castSucc,
          sphereOrderStatistic_def]
        have hperm : @Tuple.sort m _ (sphereLexLinearOrder 2 le_rfl) u =
            Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) := by
          let g : Fin m → ℝ := fun l ↦ sphericalTheta 2 le_rfl (u l : Euc 2)
          rw [@tuple_sort_eq_iff m _ (sphereLexLinearOrder 2 le_rfl) u _]
          intro a b hab
          rcases (tuple_sort_eq_iff g (Tuple.sort g)).mp rfl a b hab with hlt | ⟨hhe, hτ⟩
          · exact Or.inl ((sphereLexLT_iff_lt 2 le_rfl _ _).mp (Or.inl hlt))
          · refine Or.inr ⟨?_, hτ⟩
            exact (injective_sphereCoordsLex 2 le_rfl).eq_iff.mp (toLex.injective
              (Prod.ext hhe (toLex.injective (funext fun k ↦ absurd k.2 (by omega)))))
        rw [hperm]
      rw [heq]
      intro s hs
      rw [show (fun u : Fin m → Sph 2 ↦
            u (Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) i)) ⁻¹' s =
          ⋃ τ : Equiv.Perm (Fin m),
            {u | Tuple.sort (fun l ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) = τ} ∩
              {u | u (τ i) ∈ s} by ext u; simp]
      exact MeasurableSet.iUnion fun τ ↦
        (measurableSet_tupleSort_eq _ (measurable_theta_eval 2 le_rfl) τ).inter
          ((measurable_pi_apply (τ i)) hs)

end ProductMomentHelpers

/-! ### 2. `d = 2, m = 3` counterexample: failure of `Cyc(4)` cyclic exchangeability -/

section CircleCounterexample

private lemma circle_dist_origin_eq {O : Sph 2}
    (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0) (u : Sph 2) :
    sphereDist O u =
      min (sphericalTheta 2 le_rfl (u : Euc 2))
        (2 * Real.pi - sphericalTheta 2 le_rfl (u : Euc 2)) := by
  set θ := sphericalTheta 2 le_rfl (u : Euc 2)
  have hθ := sphericalTheta_mem_Ico 2 le_rfl (u : Euc 2)
  have hd : sphereDist O u = Real.arccos (Real.cos θ) := by
    rw [sphereDist_def, real_inner_comm, inner_eq_spherical_sum 2 le_rfl,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    simp [hO, θ]
  rw [hd]
  by_cases hle : θ ≤ Real.pi
  · rw [Real.arccos_cos hθ.1 hle, min_eq_left (by linarith)]
  · push Not at hle
    rw [← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [hθ.2]) (by linarith),
      min_eq_right (by linarith)]

private lemma circle_orderStat_beta_dist {O : Sph 2}
    (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0) (k : Fin 3) :
    ∫ u : Fin 3 → Sph 2,
        sphereDist O (sphereOrderStatistic 2 le_rfl u k)
        ∂(Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)) =
      2 * Real.pi * ∫ x, min x (1 - x) ∂betaMeasure ((k : ℝ) + 1) (3 - (k : ℝ)) := by
  let ρ := Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)
  let Xθ : (Fin 3 → Sph 2) → Fin 3 → ℝ := fun u j ↦
    sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)
  have hXθ_ind : iIndepFun (fun j (u : Fin 3 → Sph 2) ↦ Xθ u j) ρ :=
    (iIndepFun_pi (μ := fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)) fun _ ↦ aemeasurable_id).comp
      (fun _ u ↦ sphericalTheta 2 le_rfl (u : Euc 2) / (2 * Real.pi))
      (fun _ ↦ ((measurable_sphericalTheta 2 le_rfl).comp measurable_subtype_coe).div_const _)
  have hXθ_law (j : Fin 3) : HasLaw (fun u : Fin 3 → Sph 2 ↦ Xθ u j) (uniformMeasure 0 1) ρ :=
    (HasLaw.mk (by fun_prop) map_uniformMeasure_div_two_pi).fun_comp
      (hasLaw_sphericalTheta_uniformSphere 2 le_rfl
        (measurePreserving_eval (fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)) j).hasLaw)
  have hbeta : HasLaw (fun u : Fin 3 → Sph 2 ↦ orderStatistic k (Xθ u))
      (betaMeasure ((k : ℝ) + 1) (3 - (k : ℝ))) ρ := by
    simpa using hasLaw_orderStatistic_iid_uniformMeasure hXθ_ind hXθ_law k
  have hmono : @Monotone _ _ (sphereLexLinearOrder 2 le_rfl).toPreorder _
      (fun v : Sph 2 ↦ sphericalTheta 2 le_rfl v) := fun _ _ huv ↦ by
    rcases (Prod.Lex.le_iff).mp huv with hθ | ⟨hθ, _⟩ <;> exact hθ.le
  have hpt (u : Fin 3 → Sph 2) :
      sphereDist O (sphereOrderStatistic 2 le_rfl u k) =
        2 * Real.pi * min (orderStatistic k (Xθ u)) (1 - orderStatistic k (Xθ u)) := by
    have h1 : sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl u k : Euc 2) =
        orderStatistic k (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) := by
      simpa [sphereOrderStatistic_def, orderStatistic_def, Function.comp_def] using
        (@orderStatistic_comp_of_monotone _ (sphereLexLinearOrder 2 le_rfl) 3 ℝ _
          (fun v ↦ sphericalTheta 2 le_rfl (v : Euc 2)) hmono k u).symm
    have h2 : orderStatistic k (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) =
        2 * Real.pi * orderStatistic k (Xθ u) := by
      rw [show (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) =
            (fun t : ℝ ↦ 2 * Real.pi * t) ∘ Xθ u by
              ext j; simp [Xθ, mul_div_cancel₀ _ Real.two_pi_pos.ne'],
        orderStatistic_comp_of_monotone (fun t ↦ 2 * Real.pi * t)
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h Real.two_pi_pos.le)]
    rw [circle_dist_origin_eq hO, h1, h2, show 2 * Real.pi - 2 * Real.pi * orderStatistic k (Xθ u) =
        2 * Real.pi * (1 - orderStatistic k (Xθ u)) by ring,
      mul_min_of_nonneg _ _ Real.two_pi_pos.le]
  simp_rw [hpt, integral_const_mul]
  congr 1
  rw [← hbeta.map_eq, integral_map hbeta.aemeasurable (by fun_prop)]

private lemma integral_min_beta_one_three :
    ∫ x : ℝ, min x (1 - x) ∂betaMeasure 1 3 = 7 / 32 := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [integral_betaMeasure_eq_one_div_beta_smul h1 h3, ProbabilityTheory.beta_one_left h3,
    one_div_one_div, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hfun (x : ℝ) : (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((3 : ℝ) - 1)) * min x (1 - x) =
      (1 - x) ^ 2 * min x (1 - x) := by
    rw [sub_self, Real.rpow_zero, one_mul,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simp_rw [smul_eq_mul, hfun]
  have hc0 : Continuous fun x : ℝ ↦ (1 - x) ^ 2 * min x (1 - x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hc0.intervalIntegrable 0 (1 / 2)) (hc0.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ 2 * min x (1 - x) =
      ∫ x in (0 : ℝ)..(1 / 2), (x - 2 * x ^ 2 + x ^ 3) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_left (by linarith [hx.2])]; ring
  have hR : ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ 2 * min x (1 - x) =
      ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ 3 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_right (by linarith [hx.1])]; ring
  rw [hL, hR]
  have hdL (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 2 * t ^ 3 / 3 + t ^ 4 / 4) (x - 2 * x ^ 2 + x ^ 3) x :=
    ((((hasDerivAt_pow 2 x).div_const 2).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring)
  have hdR (x : ℝ) (_ : x ∈ Set.uIcc (1 / 2 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 4 / 4)) ((1 - x) ^ 3) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 4
    exact ((h.div_const 4).neg).congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      ((by fun_prop : Continuous fun x : ℝ ↦ x - 2 * x ^ 2 + x ^ 3).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 3).intervalIntegrable (1 / 2) 1)]
  norm_num

private lemma integral_min_beta_two_two :
    ∫ x : ℝ, min x (1 - x) ∂betaMeasure 2 2 = 5 / 16 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hbeta22 : ProbabilityTheory.beta 2 2 = 1 / 6 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ProbabilityTheory.beta_add_one_left one_ne_zero
      (by norm_num), ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  rw [integral_betaMeasure_eq_one_div_beta_smul h2 h2, hbeta22, one_div_one_div, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun (x : ℝ) : (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) * min x (1 - x) =
      (x * (1 - x)) * min x (1 - x) := by norm_num
  simp_rw [smul_eq_mul, hfun]
  have hc0 : Continuous fun x : ℝ ↦ (x * (1 - x)) * min x (1 - x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hc0.intervalIntegrable 0 (1 / 2)) (hc0.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ x in (0 : ℝ)..(1 / 2), (x * (1 - x)) * min x (1 - x) =
      ∫ x in (0 : ℝ)..(1 / 2), (x ^ 2 - x ^ 3) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_left (by linarith [hx.2])]; ring
  have hR : ∫ x in (1 / 2 : ℝ)..1, (x * (1 - x)) * min x (1 - x) =
      ∫ x in (1 / 2 : ℝ)..1, (x - 2 * x ^ 2 + x ^ 3) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_right (by linarith [hx.1])]; ring
  rw [hL, hR]
  have hdL (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - t ^ 4 / 4) (x ^ 2 - x ^ 3) x :=
    (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv
      (by ring)
  have hdR (x : ℝ) (_ : x ∈ Set.uIcc (1 / 2 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 2 * t ^ 3 / 3 + t ^ 4 / 4) (x - 2 * x ^ 2 + x ^ 3) x :=
    ((((hasDerivAt_pow 2 x).div_const 2).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - x ^ 3).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      ((by fun_prop : Continuous fun x : ℝ ↦ x - 2 * x ^ 2 + x ^ 3).intervalIntegrable (1 / 2) 1)]
  norm_num

/-- **Counterexample on `S¹` (`d = 2, m = 3`)**: for ANY `IsSphericalFBM 2 (1/2) O X P` with
deterministic `O` (`θ(O) = 0`) and `U : Fin 3 → Ω → Sph 2` i.i.d. uniform, the ordered increments
`(X_{U_{3:k+1}} - X_{U_{3:k}})_{k=0}^3` on the product space fail full `Cyc(4)` cyclic
exchangeability (under the 4-cycle `σ = (0 1 3 2)`, `E[ξ_0 ξ_1] = -π/8 ≠ -3π/16 = E[ξ_1 ξ_3]`). -/
theorem counterexample_sfbm_d2_m3_not_cyclicallyExchangeable {Ω : Type*} [MeasurableSpace Ω]
    {O : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hO : sphericalTheta 2 le_rfl (O : EuclideanSpace ℝ (Fin 2)) = 0)
    {X : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM 2 (1 / 2) O X P) :
    let Q := P.prod (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    let W := fun q : Ω × (Fin 3 → Sph 2) ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O q.2
    let ξ : Fin 4 → Ω × (Fin 3 → Sph 2) → ℝ :=
      fun k q ↦ X (W q ⟨k.1 + 1, by omega⟩) q.1 - X (W q k.castSucc) q.1
    ¬ IsCyclicallyExchangeable ξ Q := by
  have := hX.isProbability
  intro Q W ξ hcyc
  let ρ := Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)
  have hW_meas (r : Fin 5) : Measurable (fun u : Fin 3 → Sph 2 ↦
      sphereOrderStatisticWithEndpoints 2 le_rfl O u r) :=
    measurable_sphereOrderStatWithEndpoints_two O 3 r
  have hξ_meas (k : Fin 4) : Measurable (ξ k) :=
    (hX.measurable_uncurry.comp
      (measurable_fst.prodMk ((hW_meas ⟨k.1 + 1, by omega⟩).comp measurable_snd))).sub
      (hX.measurable_uncurry.comp
        (measurable_fst.prodMk ((hW_meas k.castSucc).comp measurable_snd)))
  have hshift (r : Fin 4) : Q.map (fun q k ↦ ξ (k + r) q) = Q.map (fun q k ↦ ξ k q) :=
    sfbm_circle_detOrigin_increments_shiftInvariant_prod hO hX 3 r
  have hmξ : Measurable (fun q k ↦ ξ k q) := Measurable.of_eval hξ_meas
  have hcov_shift (a b r : Fin 4) :
      ∫ q, ξ (a + r) q * ξ (b + r) q ∂Q = ∫ q, ξ a q * ξ b q ∂Q := by
    have h := congrArg (fun ν ↦ ∫ x : Fin 4 → ℝ, x a * x b ∂ν) (hshift r)
    have hm1 : Measurable (fun q k ↦ ξ (k + r) q) := Measurable.of_eval fun k ↦ hξ_meas (k + r)
    have hf_m : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x a * x b) (Q.map fun q k ↦ ξ k q) :=
      ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable
    have hf_m1 : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x a * x b)
        (Q.map fun q k ↦ ξ (k + r) q) :=
      ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable
    rwa [integral_map hm1.aemeasurable hf_m1, integral_map hmξ.aemeasurable hf_m] at h
  have hd0 : ∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 0) ∂ρ =
      7 * Real.pi / 16 := by
    rw [circle_orderStat_beta_dist hO 0]
    norm_num [integral_min_beta_one_three]; ring
  have hd1 : ∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 1) ∂ρ =
      5 * Real.pi / 8 := by
    rw [circle_orderStat_beta_dist hO 1]
    norm_num [integral_min_beta_two_two]; ring
  have hmul_int (i j : Fin 4) : Integrable (fun q ↦ ξ i q * ξ j q) Q :=
    integrable_sfbm_prod_mul (by positivity) hX
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u i.castSucc)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨i.1 + 1, by omega⟩)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u j.castSucc)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨j.1 + 1, by omega⟩)
      (hW_meas _).aemeasurable (hW_meas _).aemeasurable
      (hW_meas _).aemeasurable (hW_meas _).aemeasurable
  have hcov_eq (i j : Fin 4) :
      ∫ q, ξ i q * ξ j q ∂Q =
        (1 / 2 : ℝ) * ∫ u,
          (sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨i.1 + 1, by omega⟩)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u j.castSucc) +
            sphereDist (sphereOrderStatisticWithEndpoints 2 le_rfl O u i.castSucc)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨j.1 + 1, by omega⟩) -
            sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨i.1 + 1, by omega⟩)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨j.1 + 1, by omega⟩) -
            sphereDist (sphereOrderStatisticWithEndpoints 2 le_rfl O u i.castSucc)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u j.castSucc)) ∂ρ := by
    have h := integral_sfbm_prod_mul (by positivity : (0 : ℝ) < 1 / 2) hX
      (ν := ρ)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u i.castSucc)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨i.1 + 1, by omega⟩)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u j.castSucc)
      (fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨j.1 + 1, by omega⟩)
      (hW_meas _).aemeasurable (hW_meas _).aemeasurable
      (hW_meas _).aemeasurable (hW_meas _).aemeasurable
    simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using h
  have hE00 : ∫ q, ξ 0 q * ξ 0 q ∂Q = 7 * Real.pi / 16 := by
    rw [hcov_eq 0 0]
    simp only [Fin.val_zero, Fin.castSucc_zero, sphereOrderStatisticWithEndpoints_def,
      Fin.cons_zero, sphereDist_self, sphereDist_symm _ O]
    have hre : (fun u : Fin 3 → Sph 2 ↦
          sphereDist O (sphereOrderStatistic 2 le_rfl u 0) +
            sphereDist O (sphereOrderStatistic 2 le_rfl u 0) - 0 - 0) =
        fun u ↦ 2 * sphereDist O (sphereOrderStatistic 2 le_rfl u 0) := by
      ext u; ring
    change (1 / 2 : ℝ) * ∫ u : Fin 3 → Sph 2,
      (sphereDist O (sphereOrderStatistic 2 le_rfl u 0) +
        sphereDist O (sphereOrderStatistic 2 le_rfl u 0) - 0 - 0) ∂ρ = _
    rw [hre, integral_const_mul, hd0]; ring
  have hE01 : ∫ q, ξ 0 q * ξ 1 q ∂Q = -Real.pi / 8 := by
    rw [hcov_eq 0 1]
    have hmono : @Monotone _ _ (sphereLexLinearOrder 2 le_rfl).toPreorder _
        (fun v : Sph 2 ↦ sphericalTheta 2 le_rfl v) := fun _ _ huv ↦ by
      rcases (Prod.Lex.le_iff).mp huv with hθ | ⟨hθ, _⟩ <;> exact hθ.le
    have hθ_os (u : Fin 3 → Sph 2) (k : Fin 3) :
        sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl u k : Euc 2) =
          2 * Real.pi * orderStatistic k
            (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) := by
      have h1 : sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl u k : Euc 2) =
          orderStatistic k (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) := by
        simpa [sphereOrderStatistic_def, orderStatistic_def, Function.comp_def] using
          (@orderStatistic_comp_of_monotone _ (sphereLexLinearOrder 2 le_rfl) 3 ℝ _
            (fun v ↦ sphericalTheta 2 le_rfl (v : Euc 2)) hmono k u).symm
      rw [h1, show (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) =
          (fun t : ℝ ↦ 2 * Real.pi * t) ∘
            (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) by
              ext j; simp [mul_div_cancel₀ _ Real.two_pi_pos.ne'],
        orderStatistic_comp_of_monotone (fun t ↦ 2 * Real.pi * t)
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h Real.two_pi_pos.le)]
    have hXθ_ind : iIndepFun
        (fun j (u : Fin 3 → Sph 2) ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) ρ :=
      (iIndepFun_pi (μ := fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)) fun _ ↦
        aemeasurable_id).comp
        (fun _ u ↦ sphericalTheta 2 le_rfl (u : Euc 2) / (2 * Real.pi))
        (fun _ ↦ ((measurable_sphericalTheta 2 le_rfl).comp measurable_subtype_coe).div_const _)
    have hXθ_law (j : Fin 3) : HasLaw
        (fun u : Fin 3 → Sph 2 ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))
        (uniformMeasure 0 1) ρ :=
      (HasLaw.mk (by fun_prop) map_uniformMeasure_div_two_pi).fun_comp
        (hasLaw_sphericalTheta_uniformSphere 2 le_rfl
          (measurePreserving_eval (fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 2)) j).hasLaw)
    have hdist01 : ∫ u, sphereDist (sphereOrderStatistic 2 le_rfl u 0)
        (sphereOrderStatistic 2 le_rfl u 1) ∂ρ = 7 * Real.pi / 16 := by
      let s01 : (Fin 3 → Sph 2) → ℝ := fun u ↦
        orderStatistic 1 (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) -
        orderStatistic 0 (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))
      have hs01_pt (u : Fin 3 → Sph 2) :
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
              (sphereOrderStatistic 2 le_rfl u 1) =
            2 * Real.pi * min (s01 u) (1 - s01 u) := by
        have hcos : sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1) =
            Real.arccos (Real.cos (2 * Real.pi * s01 u)) := by
          rw [sphereDist_def, real_inner_comm, inner_eq_spherical_sum 2 le_rfl,
            norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
          simp only [Nat.reduceSub, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
            mul_one, zero_add, one_mul, hθ_os u 1, hθ_os u 0, s01, mul_sub]
        have hs_mem : s01 u ∈ Set.Icc (0 : ℝ) 1 := by
          have hmem (k : Fin 3) : sphericalTheta 2 le_rfl (u k : Euc 2) / (2 * Real.pi) ∈
              Set.Icc (0 : ℝ) 1 := by
            have hmem' := sphericalTheta_mem_Ico 2 le_rfl (u k : Euc 2)
            exact ⟨div_nonneg hmem'.1 Real.two_pi_pos.le,
              (div_le_one Real.two_pi_pos).mpr hmem'.2.le⟩
          have hle1 : orderStatistic 1
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) ≤ 1 := by
            rw [orderStatistic_def]
            exact (hmem _).2
          have h0ge : 0 ≤ orderStatistic 0
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) := by
            rw [orderStatistic_def]
            exact (hmem _).1
          have h01 : orderStatistic 0
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) ≤
              orderStatistic 1 (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) := by
            rw [orderStatistic_def, orderStatistic_def]
            exact Tuple.monotone_sort
              (fun j : Fin 3 ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))
              (by decide : (0 : Fin 3) ≤ 1)
          exact ⟨sub_nonneg.mpr h01, by linarith⟩
        rw [hcos]
        by_cases hle : 2 * Real.pi * s01 u ≤ Real.pi
        · rw [Real.arccos_cos (mul_nonneg Real.two_pi_pos.le hs_mem.1) hle,
            min_eq_left (by nlinarith [Real.pi_pos])]
        · push Not at hle
          rw [← Real.cos_two_pi_sub, Real.arccos_cos (by nlinarith [hs_mem.2, Real.pi_pos])
              (by linarith), min_eq_right (by nlinarith [Real.pi_pos])]
          ring
      have hG := hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hXθ_ind hXθ_law
      let ψ : Euc 4 → ℝ := fun x ↦ x 1
      have hs01_sp : s01 = fun u ↦ tupleSpacings 0 1 (fun i : Fin 3 ↦ orderStatistic i
          (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))) 1 := by
        ext u; dsimp only [s01]; rw [tupleSpacings_apply]
        rw [show (1 : Fin 4).succ = (1 : Fin 3).castSucc.succ from rfl,
          show (1 : Fin 4).castSucc = (0 : Fin 3).castSucc.succ from rfl,
          Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hm_p1 : Measurable ψ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.measurable
      have hψ_law : HasLaw s01 ((dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ))).map ψ) ρ := by
        rw [hs01_sp]; exact (HasLaw.mk hm_p1.aemeasurable rfl).fun_comp hG
      have hswap_dir : HasLaw (fun u ↦
            tupleSpacings 0 1 (fun i : Fin 3 ↦ orderStatistic i
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))) 0)
          ((dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ))).map ψ) ρ := by
        let σ01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
        let rot : Euc 4 → Euc 4 := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ01 k)
        have hrot : Measurable rot := (MeasurableEquiv.toLp 2 _).measurable.comp
          (Measurable.of_eval fun k ↦
            (EuclideanSpace.proj (𝕜 := ℝ) (σ01 k)).continuous.measurable)
        have hcomp : (dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ))).map ψ =
            (dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ))).map (ψ ∘ rot) := by
          conv_lhs => rw [← map_perm_dirichletMeasure_ones σ01, Measure.map_map hm_p1 hrot]
        rw [hcomp]
        have hm_p0 : Measurable (fun x : Euc 4 ↦ x 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.measurable
        exact (HasLaw.mk hm_p0.aemeasurable (by
          rw [show (fun x : Euc 4 ↦ x 0) = ψ ∘ rot by ext x; simp [ψ, rot, σ01]])).fun_comp hG
      have hs01_eq_beta : HasLaw s01 (betaMeasure 1 3) ρ := by
        have h0_beta : HasLaw (fun u ↦ orderStatistic 0 (fun j ↦
              sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))) (betaMeasure 1 3) ρ := by
          simpa using hasLaw_orderStatistic_iid_uniformMeasure hXθ_ind hXθ_law 0
        have h0_eq : (fun u : Fin 3 → Sph 2 ↦ tupleSpacings 0 1 (fun i : Fin 3 ↦ orderStatistic i
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi))) 0) =
            fun u ↦ orderStatistic 0
              (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)) := by
          ext u; simp [tupleSpacings_apply]
        rw [h0_eq] at hswap_dir
        exact (hswap_dir.map_eq.symm.trans h0_beta.map_eq) ▸ hψ_law
      simp_rw [hs01_pt, integral_const_mul]
      have hint_min : ∫ u : Fin 3 → Sph 2, min (s01 u) (1 - s01 u) ∂ρ =
          ∫ x : ℝ, min x (1 - x) ∂betaMeasure 1 3 := by
        rw [← hs01_eq_beta.map_eq]
        exact (integral_map hs01_eq_beta.aemeasurable
          (continuous_id.min (continuous_const.sub continuous_id)).aestronglyMeasurable).symm
      rw [hint_min, integral_min_beta_one_three]
      ring
    have hi_os (k : Fin 3) : Integrable (fun u : Fin 3 → Sph 2 ↦
        sphereDist O (sphereOrderStatistic 2 le_rfl u k)) ρ := by
      have hm : Measurable (fun u : Fin 3 → Sph 2 ↦ sphereOrderStatistic 2 le_rfl u k) := by
        have hk : (fun u : Fin 3 → Sph 2 ↦ sphereOrderStatistic 2 le_rfl u k) =
            fun u ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O u k.castSucc.succ := by
          ext u; simp [sphereOrderStatisticWithEndpoints_def]
        rw [hk]; exact hW_meas k.castSucc.succ
      exact Integrable.of_bound
        (aemeasurable_sphereDist_pair aemeasurable_const
          hm.aemeasurable).aestronglyMeasurable
        Real.pi (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (sphereDist_nonneg _ _)]
          exact sphereDist_le_pi _ _)
    have hi01 : Integrable (fun u : Fin 3 → Sph 2 ↦
        sphereDist (sphereOrderStatistic 2 le_rfl u 0)
          (sphereOrderStatistic 2 le_rfl u 1)) ρ :=
      Integrable.of_bound
        (aemeasurable_sphereDist_pair (hW_meas 1).aemeasurable
          (hW_meas 2).aemeasurable).aestronglyMeasurable
        Real.pi (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (sphereDist_nonneg _ _)]
          exact sphereDist_le_pi _ _)
    have hpt : (fun u : Fin 3 → Sph 2 ↦
          sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨(0 : Fin 4).1 + 1, by omega⟩)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u (1 : Fin 4).castSucc) +
            sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u (0 : Fin 4).castSucc)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨(1 : Fin 4).1 + 1, by omega⟩) -
            sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨(0 : Fin 4).1 + 1, by omega⟩)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨(1 : Fin 4).1 + 1, by omega⟩) -
            sphereDist
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u (0 : Fin 4).castSucc)
              (sphereOrderStatisticWithEndpoints 2 le_rfl O u (1 : Fin 4).castSucc)) =
        fun u ↦ sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist O (sphereOrderStatistic 2 le_rfl u 0) := by
      ext u
      simp only [sphereOrderStatisticWithEndpoints_def]
      change sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 0) +
          sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist O (sphereOrderStatistic 2 le_rfl u 0) = _
      rw [sphereDist_self, zero_add]
    have hs1 : (∫ u, (sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1)) -
          sphereDist O (sphereOrderStatistic 2 le_rfl u 0) ∂ρ) =
        (∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1) ∂ρ) -
        ∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 0) ∂ρ :=
      integral_sub
        (f := fun u ↦ sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1))
        (g := fun u ↦ sphereDist O (sphereOrderStatistic 2 le_rfl u 0))
        ((hi_os 1).sub hi01) (hi_os 0)
    have hs2 : (∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 1) -
          sphereDist (sphereOrderStatistic 2 le_rfl u 0)
            (sphereOrderStatistic 2 le_rfl u 1) ∂ρ) =
        (∫ u, sphereDist O (sphereOrderStatistic 2 le_rfl u 1) ∂ρ) -
        ∫ u, sphereDist (sphereOrderStatistic 2 le_rfl u 0)
          (sphereOrderStatistic 2 le_rfl u 1) ∂ρ :=
      integral_sub (hi_os 1) hi01
    rw [hpt, hs1, hs2, hd1, hdist01, hd0]
    ring
  have hsum_zero : ∀ q, ξ 0 q + ξ 1 q + ξ 2 q + ξ 3 q = 0 := fun q ↦ by
    dsimp only [ξ, W]
    have h0 : sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 (0 : Fin 4).castSucc = O := by
      simp [sphereOrderStatisticWithEndpoints_def]
    have h4 : sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 ⟨(3 : Fin 4).1 + 1, by omega⟩ =
        O := by
      rw [sphereOrderStatisticWithEndpoints_def,
        show (⟨(3 : Fin 4).1 + 1, by omega⟩ : Fin 5) = (Fin.last 3).succ from rfl,
        Fin.cons_succ, Fin.snoc_last]
    change (X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 1) q.1 -
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 0) q.1) +
      (X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 2) q.1 -
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 1) q.1) +
      (X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 3) q.1 -
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 2) q.1) +
      (X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 4) q.1 -
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 3) q.1) = 0
    rw [show sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 0 = O from h0,
      show sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 4 = O from h4]
    ring
  have hsq_sum : ∫ q, (ξ 0 q + ξ 1 q + ξ 2 q + ξ 3 q) ^ 2 ∂Q = 0 := by
    simp_rw [hsum_zero, zero_pow two_ne_zero, integral_zero]
  have hE11 : ∫ q, ξ 1 q * ξ 1 q ∂Q = 7 * Real.pi / 16 := by
    have hs := hcov_shift 0 0 1; rwa [show (0 : Fin 4) + 1 = 1 from rfl, hE00] at hs
  have hE22 : ∫ q, ξ 2 q * ξ 2 q ∂Q = 7 * Real.pi / 16 := by
    have hs := hcov_shift 0 0 2; rwa [show (0 : Fin 4) + 2 = 2 from rfl, hE00] at hs
  have hE33 : ∫ q, ξ 3 q * ξ 3 q ∂Q = 7 * Real.pi / 16 := by
    have hs := hcov_shift 0 0 3; rwa [show (0 : Fin 4) + 3 = 3 from rfl, hE00] at hs
  have hE12 : ∫ q, ξ 1 q * ξ 2 q ∂Q = -Real.pi / 8 := by
    have hs := hcov_shift 0 1 1
    rwa [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl, hE01] at hs
  have hE23 : ∫ q, ξ 2 q * ξ 3 q ∂Q = -Real.pi / 8 := by
    have hs := hcov_shift 0 1 2
    rwa [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl, hE01] at hs
  have hE30 : ∫ q, ξ 3 q * ξ 0 q ∂Q = -Real.pi / 8 := by
    have hs := hcov_shift 0 1 3
    rwa [show (0 : Fin 4) + 3 = 3 from rfl, show (1 : Fin 4) + 3 = 0 from rfl, hE01] at hs
  have hE02 : ∫ q, ξ 0 q * ξ 2 q ∂Q = ∫ q, ξ 1 q * ξ 3 q ∂Q := by
    have hs := hcov_shift 0 2 1
    rw [show (0 : Fin 4) + 1 = 1 from rfl, show (2 : Fin 4) + 1 = 3 from rfl] at hs
    exact hs.symm
  let fsum : (Ω × (Fin 3 → Sph 2)) → ℝ := fun q ↦
    ((ξ 0 q * ξ 0 q + ξ 1 q * ξ 1 q + ξ 2 q * ξ 2 q + ξ 3 q * ξ 3 q) +
      2 * (ξ 0 q * ξ 1 q + ξ 1 q * ξ 2 q + ξ 2 q * ξ 3 q + ξ 3 q * ξ 0 q)) +
      2 * (ξ 0 q * ξ 2 q + ξ 1 q * ξ 3 q)
  have hexp : (fun q ↦ (ξ 0 q + ξ 1 q + ξ 2 q + ξ 3 q) ^ 2) = fsum := by
    ext q; dsimp only [fsum]; ring
  have hA : Integrable (fun q ↦ ξ 0 q * ξ 0 q + ξ 1 q * ξ 1 q + ξ 2 q * ξ 2 q + ξ 3 q * ξ 3 q) Q :=
    (((hmul_int 0 0).add (hmul_int 1 1)).add (hmul_int 2 2)).add (hmul_int 3 3)
  have hB : Integrable
      (fun q ↦ 2 * (ξ 0 q * ξ 1 q + ξ 1 q * ξ 2 q + ξ 2 q * ξ 3 q + ξ 3 q * ξ 0 q)) Q :=
    ((((hmul_int 0 1).add (hmul_int 1 2)).add (hmul_int 2 3)).add (hmul_int 3 0)).const_mul 2
  have hC : Integrable (fun q ↦ 2 * (ξ 0 q * ξ 2 q + ξ 1 q * ξ 3 q)) Q :=
    ((hmul_int 0 2).add (hmul_int 1 3)).const_mul 2
  rw [hexp] at hsq_sum
  have hsplit : ∫ q, fsum q ∂Q =
      ((∫ q, ξ 0 q * ξ 0 q ∂Q + ∫ q, ξ 1 q * ξ 1 q ∂Q + ∫ q, ξ 2 q * ξ 2 q ∂Q +
          ∫ q, ξ 3 q * ξ 3 q ∂Q) +
        2 * (∫ q, ξ 0 q * ξ 1 q ∂Q + ∫ q, ξ 1 q * ξ 2 q ∂Q + ∫ q, ξ 2 q * ξ 3 q ∂Q +
          ∫ q, ξ 3 q * ξ 0 q ∂Q)) +
        2 * (∫ q, ξ 0 q * ξ 2 q ∂Q + ∫ q, ξ 1 q * ξ 3 q ∂Q) := by
    have h1 := integral_add (hA.add hB) hC
    have h2 := integral_add hA hB
    have hA1 := integral_add (((hmul_int 0 0).add (hmul_int 1 1)).add (hmul_int 2 2)) (hmul_int 3 3)
    have hA2 := integral_add ((hmul_int 0 0).add (hmul_int 1 1)) (hmul_int 2 2)
    have hA3 := integral_add (hmul_int 0 0) (hmul_int 1 1)
    have hB0 : ∫ q, 2 * (ξ 0 q * ξ 1 q + ξ 1 q * ξ 2 q + ξ 2 q * ξ 3 q + ξ 3 q * ξ 0 q) ∂Q =
        2 * ∫ q, ξ 0 q * ξ 1 q + ξ 1 q * ξ 2 q + ξ 2 q * ξ 3 q + ξ 3 q * ξ 0 q ∂Q :=
      integral_const_mul 2 _
    have hB1 := integral_add (((hmul_int 0 1).add (hmul_int 1 2)).add (hmul_int 2 3)) (hmul_int 3 0)
    have hB2 := integral_add ((hmul_int 0 1).add (hmul_int 1 2)) (hmul_int 2 3)
    have hB3 := integral_add (hmul_int 0 1) (hmul_int 1 2)
    have hC0 : ∫ q, 2 * (ξ 0 q * ξ 2 q + ξ 1 q * ξ 3 q) ∂Q =
        2 * ∫ q, ξ 0 q * ξ 2 q + ξ 1 q * ξ 3 q ∂Q := integral_const_mul 2 _
    have hC1 := integral_add (hmul_int 0 2) (hmul_int 1 3)
    change ∫ q, fsum q ∂Q = _
    dsimp only [fsum, Pi.add_apply] at h1 h2 hA1 hA2 hA3 hB1 hB2 hB3 hC1 ⊢
    linarith
  rw [hsplit, hE00, hE11, hE22, hE33, hE01, hE12, hE23, hE30, hE02] at hsq_sum
  have hE13 : ∫ q, ξ 1 q * ξ 3 q ∂Q = -3 * Real.pi / 16 := by linarith
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 3, 0, 2], invFun := ![2, 0, 3, 1],
      left_inv := fun x ↦ by fin_cases x <;> rfl,
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  have hcyc_σ : IsCyclicPerm σ := by
    refine Or.inr ⟨⟨0, by simp [σ], fun y _ ↦ ?_⟩, ?_⟩
    · fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
    · ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      fin_cases i <;> simp [σ]
  have hmap_σ := congrArg (fun ν ↦ ∫ x : Fin 4 → ℝ, x 0 * x 1 ∂ν) (hcyc.map_perm hcyc_σ)
  have hmσ : Measurable (fun q k ↦ ξ (σ k) q) := Measurable.of_eval fun k ↦ hξ_meas (σ k)
  have hf_m : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x 0 * x 1) (Q.map fun ω k ↦ ξ k ω) :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).aestronglyMeasurable
  have hf_mσ : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x 0 * x 1)
      (Q.map fun ω k ↦ ξ (σ k) ω) :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).aestronglyMeasurable
  rw [integral_map hmσ.aemeasurable hf_mσ, integral_map hmξ.aemeasurable hf_m] at hmap_σ
  simp only [show σ 0 = 1 from rfl, show σ 1 = 3 from rfl] at hmap_σ
  rw [hE13, hE01] at hmap_σ
  linarith [Real.pi_pos]

/-- **Concrete witness instantiation on `circleWienerProcess` (`d = 2, H = 1/2, m = 3`)**:
the ordered increments of Lévy's circle Brownian motion on `stdWienerInfinitePi` are not
cyclically exchangeable (`Cyc(4)`). -/
theorem counterexample_circleWiener_m3_not_cyclicallyExchangeable :
    let Q := stdWienerInfinitePi.prod
      (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    let W := fun q : (ℕ → C(unitInterval, ℝ)) × (Fin 3 → Sph 2) ↦
      sphereOrderStatisticWithEndpoints 2 le_rfl circleOrigin q.2
    let ξ : Fin 4 → (ℕ → C(unitInterval, ℝ)) × (Fin 3 → Sph 2) → ℝ :=
      fun k q ↦ circleWienerProcess (W q ⟨k.1 + 1, by omega⟩) q.1 -
        circleWienerProcess (W q k.castSucc) q.1
    ¬ IsCyclicallyExchangeable ξ Q :=
  counterexample_sfbm_d2_m3_not_cyclicallyExchangeable sphericalTheta_circleOrigin
    isSphericalFBM_circleWienerProcess

end CircleCounterexample

/-! ### 3. `d = 3, m = 3` deterministic-pole counterexample: failure of shift invariance -/

section Sphere3DetOriginCounterexample

private noncomputable def sphere3DistKern (z₀ z₁ c : ℝ) : ℝ :=
  Real.arccos (z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c)

private lemma continuous_sphere3DistKern {α : Type*} [TopologicalSpace α]
    {f g h : α → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a ↦ sphere3DistKern (f a) (g a) (h a) := by
  unfold sphere3DistKern
  exact Real.continuous_arccos.comp
    ((hf.mul hg).add ((((continuous_const.sub (hf.pow 2)).sqrt).mul
      ((continuous_const.sub (hg.pow 2)).sqrt)).mul hh))

private noncomputable def sphere3MeanDist (c : ℝ) : ℝ :=
  ∫ z₀ : ℝ, ∫ z₁ : ℝ, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 ∂uniformMeasure (-1) 1

private lemma inner_bound_of_mem_Icc {z₀ z₁ c : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsq0 : √(1 - z₀ ^ 2) ^ 2 = 1 - z₀ ^ 2 := Real.sq_sqrt (by nlinarith [hz₀.1, hz₀.2])
  have hsq1 : √(1 - z₁ ^ 2) ^ 2 = 1 - z₁ ^ 2 := Real.sq_sqrt (by nlinarith [hz₁.1, hz₁.2])
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have hcross : 2 * (z₀ * z₁) * (√(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ≤
      (z₀ * √(1 - z₁ ^ 2) * c) ^ 2 + (z₁ * √(1 - z₀ ^ 2)) ^ 2 := by
    have h0 := sq_nonneg (z₀ * √(1 - z₁ ^ 2) * c - z₁ * √(1 - z₀ ^ 2)); linarith
  have h1 : (z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ^ 2 ≤ 1 := by
    have hmul_sq : (√(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ^ 2 = (1 - z₀ ^ 2) * (1 - z₁ ^ 2) * c ^ 2 :=
      by linear_combination (√(1 - z₁ ^ 2) * c) ^ 2 * hsq0 + (1 - z₀ ^ 2) * c ^ 2 * hsq1
    have hsq_z0 : (z₀ * √(1 - z₁ ^ 2) * c) ^ 2 = z₀ ^ 2 * (1 - z₁ ^ 2) * c ^ 2 := by
      linear_combination (z₀ * c) ^ 2 * hsq1
    have hsq_z1 : (z₁ * √(1 - z₀ ^ 2)) ^ 2 = z₁ ^ 2 * (1 - z₀ ^ 2) := by
      linear_combination z₁ ^ 2 * hsq0
    nlinarith [sq_nonneg z₀, sq_nonneg z₁]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma continuous_integral_sphere3DistKern {α : Type*} [TopologicalSpace α]
    {s : α → ℝ} (hs : Continuous s) {c : α → ℝ} (hc : Continuous c) :
    Continuous fun a ↦ ∫ z₁ : ℝ, sphere3DistKern (s a) z₁ (c a) ∂uniformMeasure (-1) 1 := by
  have hc_int : Continuous fun a ↦ ∫ z₁ in (-1 : ℝ)..1, sphere3DistKern (s a) z₁ (c a) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a z₁ ↦ sphere3DistKern (s a) z₁ (c a))
      (continuous_sphere3DistKern (hs.comp continuous_fst) continuous_snd (hc.comp continuous_fst))
      (-1) 1
  have heq : (fun a ↦ ∫ z₁ : ℝ, sphere3DistKern (s a) z₁ (c a) ∂uniformMeasure (-1) 1) =
      fun a ↦ ((1 : ℝ) - (-1))⁻¹ * ∫ z₁ in (-1 : ℝ)..1, sphere3DistKern (s a) z₁ (c a) := by
    ext a; rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  rw [heq]; exact continuous_const.mul hc_int

private lemma sphere3MeanDist_bounds (c : ℝ) :
    0 ≤ sphere3MeanDist c ∧ sphere3MeanDist c ≤ Real.pi := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hinner (z₀ : ℝ) :
      0 ≤ ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 ∧
        ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 ≤ Real.pi := by
    refine ⟨integral_nonneg fun _ ↦ Real.arccos_nonneg _, ?_⟩
    have hc1 : Continuous fun z₁ ↦ sphere3DistKern z₀ z₁ c :=
      continuous_sphere3DistKern (f := fun _ ↦ z₀) continuous_const continuous_id
        (h := fun _ ↦ c) continuous_const
    have hi := integral_mono (cont_int_u hc1) (integrable_const Real.pi) fun _ ↦ Real.arccos_le_pi _
    simpa only [integral_const, probReal_univ, one_smul] using hi
  refine ⟨integral_nonneg fun z₀ ↦ (hinner z₀).1, ?_⟩
  have hco : Continuous fun z₀ ↦ ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 :=
    continuous_integral_sphere3DistKern continuous_id continuous_const
  have ho := integral_mono (cont_int_u hco) (integrable_const Real.pi) fun z₀ ↦ (hinner z₀).2
  change (∫ z₀, ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 ∂uniformMeasure (-1) 1) ≤ _
  simpa only [integral_const, probReal_univ, one_smul] using ho

private lemma sphere3MeanDist_continuous : Continuous sphere3MeanDist := by
  have hc_out : Continuous fun c : ℝ ↦
      ∫ z₀ in (-1 : ℝ)..1, ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun c z₀ ↦ ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1)
      (continuous_integral_sphere3DistKern continuous_snd continuous_fst) (-1) 1
  have heq : sphere3MeanDist =
      fun c ↦ ((1 : ℝ) - (-1))⁻¹ *
        ∫ z₀ in (-1 : ℝ)..1, ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 := by
    ext c; unfold sphere3MeanDist
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  rw [heq]; exact continuous_const.mul hc_out

private lemma integral_comp_neg_unit (f : ℝ → ℝ) :
    (∫ z in (-1 : ℝ)..1, f (-z)) = ∫ z in (-1 : ℝ)..1, f z := by
  have hc := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  rwa [neg_neg] at hc

private lemma sphere3MeanDist_neg (c : ℝ) :
    sphere3MeanDist (-c) = Real.pi - sphere3MeanDist c := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  unfold sphere3MeanDist
  have hinner (z₀ : ℝ) :
      (∫ z₁ : ℝ, sphere3DistKern z₀ z₁ (-c) ∂uniformMeasure (-1) 1) =
        Real.pi - ∫ z₁ : ℝ, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1 := by
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
      integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, smul_eq_mul,
      ← integral_comp_neg_unit (fun z₁ ↦ sphere3DistKern z₀ z₁ (-c))]
    have hpt (z₁ : ℝ) : sphere3DistKern z₀ (-z₁) (-c) = Real.pi - sphere3DistKern z₀ z₁ c := by
      simp only [sphere3DistKern, neg_sq]
      rw [show z₀ * -z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * -c =
          -(z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) by ring, Real.arccos_neg]
    have hc1 : Continuous fun z₁ ↦ sphere3DistKern z₀ z₁ c :=
      continuous_sphere3DistKern (f := fun _ ↦ z₀) continuous_const continuous_id
        (h := fun _ ↦ c) continuous_const
    rw [show (fun z₁ ↦ sphere3DistKern z₀ (-z₁) (-c)) =
        fun z₁ ↦ Real.pi - sphere3DistKern z₀ z₁ c from funext hpt,
      intervalIntegral.integral_sub intervalIntegrable_const (hc1.intervalIntegrable (-1) 1),
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [integral_sub (integrable_const _)
      (cont_int_u (continuous_integral_sphere3DistKern (s := fun z₀ : ℝ ↦ z₀) continuous_id
        (c := fun _ : ℝ ↦ c) continuous_const)),
    integral_const, probReal_univ, one_smul]

private lemma sphere3MeanDist_lt_half_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    sphere3MeanDist c < Real.pi / 2 := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hneg_eq : (∫ z₀ : ℝ, ∫ z₁ : ℝ, sphere3DistKern (-z₀) z₁ c ∂uniformMeasure (-1) 1
        ∂uniformMeasure (-1) 1) = sphere3MeanDist c := by
    unfold sphere3MeanDist
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
      integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, smul_eq_mul]
    congr 1
    exact integral_comp_neg_unit (fun z₀ ↦ ∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1)
  have hsum : 2 * sphere3MeanDist c =
      ∫ z₀ : ℝ, ∫ z₁ : ℝ, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c)
        ∂uniformMeasure (-1) 1 ∂uniformMeasure (-1) 1 := by
    have hadd_outer := integral_add
      (cont_int_u (continuous_integral_sphere3DistKern (s := fun z₀ : ℝ ↦ z₀) continuous_id
        (c := fun _ : ℝ ↦ c) continuous_const))
      (cont_int_u (continuous_integral_sphere3DistKern (s := fun z₀ : ℝ ↦ -z₀) continuous_neg
        (c := fun _ : ℝ ↦ c) continuous_const))
    have hadd_in (z₀ : ℝ) :
        (∫ z₁ : ℝ, sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c ∂uniformMeasure (-1) 1) =
          (∫ z₁ : ℝ, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1) +
          (∫ z₁ : ℝ, sphere3DistKern (-z₀) z₁ c ∂uniformMeasure (-1) 1) :=
      integral_add
        (cont_int_u (continuous_sphere3DistKern (f := fun _ ↦ z₀) continuous_const continuous_id
          (h := fun _ ↦ c) continuous_const))
        (cont_int_u (continuous_sphere3DistKern (f := fun _ ↦ -z₀) continuous_const continuous_id
          (h := fun _ ↦ c) continuous_const))
    simp_rw [hadd_in]
    rw [hadd_outer, hneg_eq]; unfold sphere3MeanDist; ring
  suffices hlt : ∫ z₀ : ℝ, ∫ z₁ : ℝ, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c)
      ∂uniformMeasure (-1) 1 ∂uniformMeasure (-1) 1 < Real.pi by linarith
  have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hle_pt (z₀ z₁ : ℝ) (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) :
      sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c ≤ Real.pi := by
    have h1 := inner_bound_of_mem_Icc hz₀ hz₁ hc_mem
    have h2 := inner_bound_of_mem_Icc (z₀ := -z₀)
      ⟨by linarith [hz₀.2], by linarith [hz₀.1]⟩ hz₁ hc_mem
    have hpos_r : -z₀ * z₁ + √(1 - (-z₀) ^ 2) * √(1 - z₁ ^ 2) * c ≥
        -(z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) := by
      rw [neg_sq]
      have hr : 0 ≤ √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc0.le
      linarith
    have hstep := Real.strictAntiOn_arccos.antitoneOn
      (show -(z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [h1.2], by linarith [h1.1]⟩)
      h2 hpos_r
    rw [Real.arccos_neg] at hstep; unfold sphere3DistKern; linarith
  have hcont_in (z₀ : ℝ) :
      Continuous fun z₁ ↦ sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c :=
    (continuous_sphere3DistKern (f := fun _ ↦ z₀) continuous_const continuous_id
      (h := fun _ ↦ c) continuous_const).add
      (continuous_sphere3DistKern (f := fun _ ↦ -z₀) continuous_const continuous_id
        (h := fun _ ↦ c) continuous_const)
  have hlt_inner (z₀ : ℝ) (hz₀ : z₀ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      ∫ z₁ : ℝ, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c) ∂uniformMeasure (-1) 1 <
        Real.pi := by
    have hz₀_cc : z₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
    have h0_lt : sphere3DistKern z₀ 0 c + sphere3DistKern (-z₀) 0 c < Real.pi := by
      have hz0_cc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have h1 := inner_bound_of_mem_Icc hz₀_cc hz0_cc hc_mem
      have h2 := inner_bound_of_mem_Icc (z₀ := -z₀)
        ⟨by linarith [hz₀.2], by linarith [hz₀.1]⟩ hz0_cc hc_mem
      have hr : 0 < √(1 - z₀ ^ 2) * √(1 - (0 : ℝ) ^ 2) * c := by
        have : 0 < 1 - z₀ ^ 2 := by nlinarith [hz₀.1, hz₀.2]
        positivity
      have hlt_s : -(z₀ * 0 + √(1 - z₀ ^ 2) * √(1 - (0 : ℝ) ^ 2) * c) <
          -z₀ * 0 + √(1 - (-z₀) ^ 2) * √(1 - (0 : ℝ) ^ 2) * c := by rw [neg_sq]; linarith
      have hstep := Real.strictAntiOn_arccos
        (show -(z₀ * 0 + √(1 - z₀ ^ 2) * √(1 - (0 : ℝ) ^ 2) * c) ∈ Set.Icc (-1 : ℝ) 1 from
          ⟨by linarith [h1.2], by linarith [h1.1]⟩)
        h2 hlt_s
      rw [Real.arccos_neg] at hstep; unfold sphere3DistKern; linarith
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
    have hI := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (-1 : ℝ)) (b := 1) (by norm_num) (hcont_in z₀).continuousOn continuousOn_const
      (fun z₁ hz₁ ↦ hle_pt z₀ z₁ hz₀_cc (Set.Ioc_subset_Icc_self hz₁)) ⟨0, by norm_num, h0_lt⟩
    rw [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul] at hI
    linarith
  have hle_outer (z₀ : ℝ) (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) :
      ∫ z₁ : ℝ, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c) ∂uniformMeasure (-1) 1 ≤
        Real.pi := by
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
    have hI := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((hcont_in z₀).intervalIntegrable (-1) 1) (intervalIntegrable_const (μ := volume))
      fun z₁ hz₁ ↦ hle_pt z₀ z₁ hz₀ hz₁
    rw [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul] at hI
    linarith
  have hcont_out : Continuous fun z₀ ↦
      ∫ z₁ : ℝ, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c) ∂uniformMeasure (-1) 1 := by
    have hadd_fn : (fun z₀ ↦ ∫ z₁, (sphere3DistKern z₀ z₁ c + sphere3DistKern (-z₀) z₁ c)
          ∂uniformMeasure (-1) 1) =
        fun z₀ ↦ (∫ z₁, sphere3DistKern z₀ z₁ c ∂uniformMeasure (-1) 1) +
          (∫ z₁, sphere3DistKern (-z₀) z₁ c ∂uniformMeasure (-1) 1) := funext fun z₀ ↦
      integral_add
        (cont_int_u (continuous_sphere3DistKern (f := fun _ ↦ z₀) continuous_const continuous_id
          (h := fun _ ↦ c) continuous_const))
        (cont_int_u (continuous_sphere3DistKern (f := fun _ ↦ -z₀) continuous_const continuous_id
          (h := fun _ ↦ c) continuous_const))
    rw [hadd_fn]
    exact (continuous_integral_sphere3DistKern (s := fun z₀ : ℝ ↦ z₀) continuous_id
        (c := fun _ : ℝ ↦ c) continuous_const).add
      (continuous_integral_sphere3DistKern (s := fun z₀ : ℝ ↦ -z₀) continuous_neg
        (c := fun _ : ℝ ↦ c) continuous_const)
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  have hI := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 : ℝ)) (b := 1) (by norm_num) hcont_out.continuousOn continuousOn_const
    (fun z₀ hz₀ ↦ hle_outer z₀ (Set.Ioc_subset_Icc_self hz₀))
    ⟨0, by norm_num, hlt_inner 0 (by norm_num)⟩
  rw [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul] at hI
  linarith

private lemma measurable_sphereOrderStatWithEndpoints_three (O : Sph 3) (m : ℕ) (r : Fin (m + 2)) :
    AEMeasurable (fun u : Fin m → Sph 3 ↦ sphereOrderStatisticWithEndpoints 3 (by decide) O u r)
      (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (Euc 3)) := by
  induction r using Fin.cases with
  | zero =>
    simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_zero]
    exact aemeasurable_const
  | succ r =>
    induction r using Fin.lastCases with
    | last =>
      simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_succ, Fin.snoc_last]
      exact aemeasurable_const
    | cast i =>
      rw [show (fun u : Fin m → Sph 3 ↦
            sphereOrderStatisticWithEndpoints 3 (by decide) O u i.castSucc.succ) =
          fun u ↦ sphereOrderStatistic 3 (by decide) u i by
        ext u; simp [sphereOrderStatisticWithEndpoints_def]]
      exact (measurable_pi_apply i).comp_aemeasurable (aemeasurable_sphere_os 3 (by decide) m)

/-- **Counterexample on `S²` (`d = 3, m = 3`, deterministic pole `O = e_0`)**: for ANY genuine
`IsSphericalFBM 3 (1/2) sphere3NorthPole X P` (non-vacuous via `exists_isSphericalFBM`), the
ordered increments `(X_{W_{k+1}} - X_{W_k})_{k=0}^3` on the product space fail even cyclic-shift
invariance, since `E[ξ_0^2] = π/2 > E[ξ_1^2]`. -/
theorem counterexample_sfbm_d3_m3_detOrigin_not_shiftInvariant {Ω : Type*} [MeasurableSpace Ω]
    {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM 3 (1 / 2) sphere3NorthPole X P) :
    let Q := P.prod (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
    let W := fun q : Ω × (Fin 3 → Sph 3) ↦
      sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2
    let ξ : Fin 4 → Ω × (Fin 3 → Sph 3) → ℝ :=
      fun k q ↦ X (W q ⟨k.1 + 1, by omega⟩) q.1 - X (W q k.castSucc) q.1
    Q.map (fun q k ↦ ξ (k + 1) q) ≠ Q.map (fun q k ↦ ξ k q) := by
  have := hX.isProbability
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  intro Q W ξ heq
  let ρ := Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)
  let μOS := (Measure.pi fun _ : Fin 3 ↦ uniformMeasure (0 : ℝ) 1).map fun x k ↦ orderStatistic k x
  have hmOS : Measurable (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ orderStatistic k x) := by fun_prop
  have : IsProbabilityMeasure μOS :=
    (Measure.isProbabilityMeasure_map_iff hmOS.aemeasurable).mpr inferInstance
  have hmW (r : Fin 5) : AEMeasurable (fun u : Fin 3 → Sph 3 ↦
      sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u r) ρ :=
    measurable_sphereOrderStatWithEndpoints_three sphere3NorthPole 3 r
  have hmξ_k (k : Fin 4) : AEMeasurable (ξ k) Q :=
    (hX.measurable_uncurry.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      ((hmW ⟨k.1 + 1, by omega⟩).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))).sub
      (hX.measurable_uncurry.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
        ((hmW k.castSucc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  have hmξ : AEMeasurable (fun q k ↦ ξ k q) Q := AEMeasurable.of_eval hmξ_k
  have hmξ1 : AEMeasurable (fun q k ↦ ξ (k + 1) q) Q := AEMeasurable.of_eval fun k ↦ hmξ_k (k + 1)
  have hE_eq : ∫ q, ξ 1 q * ξ 1 q ∂Q = ∫ q, ξ 0 q * ξ 0 q ∂Q := by
    have h := congrArg (fun ν ↦ ∫ x : Fin 4 → ℝ, x 0 * x 0 ∂ν) heq
    have hf0 : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x 0 * x 0)
        (Q.map fun q k ↦ ξ k q) :=
      ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).aestronglyMeasurable
    have hf1 : AEStronglyMeasurable (fun x : Fin 4 → ℝ ↦ x 0 * x 0)
        (Q.map fun q k ↦ ξ (k + 1) q) :=
      ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).aestronglyMeasurable
    rw [integral_map hmξ1 hf1, integral_map hmξ hf0] at h
    simpa only [zero_add] using h
  have hE0_val : ∫ q, ξ 0 q * ξ 0 q ∂Q = Real.pi / 2 := by
    have hcov := integral_sfbm_prod_mul (by positivity : (0 : ℝ) < 1 / 2) hX
      (ν := ρ)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 0)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 0)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
      (hmW 0) (hmW 1) (hmW 0) (hmW 1)
    simp only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      sphereDist_self, sub_zero] at hcov
    have hmul2 : (fun u : Fin 3 → Sph 3 ↦
          sphereDist
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 0) +
          sphereDist
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 0)
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)) =
        fun u ↦ 2 * Real.arccos ((sphereOrderStatistic 3 (by decide) u 0 : Euc 3) 0) := by
      ext u
      rw [sphereDist_symm (sphereOrderStatisticWithEndpoints 3 (by decide)
          sphere3NorthPole u 1), sphereDist_def]
      simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_zero, sphere3NorthPole_def,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      change Real.arccos ((sphereOrderStatistic 3 (by decide) u 0 : Euc 3) 0) +
          Real.arccos ((sphereOrderStatistic 3 (by decide) u 0 : Euc 3) 0) = _
      ring
    have hcov' : ∫ q : Ω × (Fin 3 → Sph 3), ξ 0 q * ξ 0 q ∂Q =
        (1 / 2 : ℝ) *
          ∫ u, (2 * Real.arccos ((sphereOrderStatistic 3 (by decide) u 0 : Euc 3) 0)) ∂ρ := by
      change ∫ q : Ω × (Fin 3 → Sph 3),
          (X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 1) q.1 -
            X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 0) q.1) *
          (X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 1) q.1 -
            X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 0) q.1)
          ∂(P.prod ρ) = _
      rw [hcov, hmul2]
    rw [hcov', integral_const_mul]
    have htr := integral_sphere3_os_eq (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)) i).hasLaw)
      (φ := fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ Real.arccos (p.1 0))
      (Real.continuous_arccos.measurable.comp ((measurable_pi_apply 0).comp measurable_fst))
    have htr' : ∫ u : Fin 3 → Sph 3,
          Real.arccos ((sphereOrderStatistic 3 (by decide) u 0 : Euc 3) 0) ∂ρ =
        ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), Real.arccos (p.1 0) ∂((Measure.pi fun _ : Fin 3 ↦
          uniformMeasure (-1) 1).prod μOS) := htr
    rw [htr']
    have hsplit : ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), Real.arccos (p.1 0) ∂((Measure.pi fun _ : Fin 3 ↦
          uniformMeasure (-1) 1).prod μOS) =
        (∫ z : Fin 3 → ℝ, Real.arccos (z 0) ∂(Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)) *
          ∫ _ : Fin 3 → ℝ, (1 : ℝ) ∂μOS := by
      simpa using integral_prod_mul (f := fun z : Fin 3 → ℝ ↦ Real.arccos (z 0))
        (g := fun _ : Fin 3 → ℝ ↦ (1 : ℝ))
        (μ := Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1) (ν := μOS)
    have hpi1 : ∫ z : Fin 3 → ℝ, Real.arccos (z 0)
          ∂(Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1) =
        ∫ x : ℝ, Real.arccos x ∂uniformMeasure (-1) 1 := by
      have hmp := measurePreserving_eval (fun _ : Fin 3 ↦ uniformMeasure (-1 : ℝ) 1) 0
      have hi := integral_map (μ := Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1 : ℝ) 1)
        hmp.measurable.aemeasurable Real.continuous_arccos.aestronglyMeasurable
      rw [hmp.map_eq] at hi; exact hi.symm
    have harc_int : ∫ x : ℝ, Real.arccos x ∂uniformMeasure (-1) 1 = Real.pi / 2 := by
      rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
      have hadd := (intervalIntegral.integral_add (μ := volume)
        (Real.continuous_arccos.intervalIntegrable (-1) 1)
        ((Real.continuous_arccos.comp continuous_neg).intervalIntegrable (-1) 1)).symm
      dsimp only [Function.comp_def] at hadd
      rw [integral_comp_neg_unit Real.arccos] at hadd
      simp_rw [Real.arccos_neg, add_sub_cancel, intervalIntegral.integral_const,
        sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul] at hadd
      linarith
    rw [hsplit, hpi1, harc_int, integral_const, probReal_univ, one_smul]; ring
  have hE1_lt : ∫ q, ξ 1 q * ξ 1 q ∂Q < Real.pi / 2 := by
    have hcov := integral_sfbm_prod_mul (by positivity : (0 : ℝ) < 1 / 2) hX
      (ν := ρ)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 2)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
      (fun u ↦ sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 2)
      (hmW 1) (hmW 2) (hmW 1) (hmW 2)
    simp only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      sphereDist_self, sub_zero] at hcov
    have hadd_u : (fun u : Fin 3 → Sph 3 ↦
          sphereDist
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 2)
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1) +
          sphereDist
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 1)
            (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u 2)) =
        fun u ↦ 2 * sphereDist
          (sphereOrderStatistic 3 (by decide) u 1) (sphereOrderStatistic 3 (by decide) u 0) := by
      ext u
      simp only [sphereOrderStatisticWithEndpoints_def]
      change sphereDist (sphereOrderStatistic 3 (by decide) u 1)
            (sphereOrderStatistic 3 (by decide) u 0) +
          sphereDist (sphereOrderStatistic 3 (by decide) u 0)
            (sphereOrderStatistic 3 (by decide) u 1) = _
      rw [sphereDist_symm (sphereOrderStatistic 3 (by decide) u 0)]; ring
    have hE1_eq_dist : ∫ q, ξ 1 q * ξ 1 q ∂Q =
        ∫ u, sphereDist (sphereOrderStatistic 3 (by decide) u 1)
          (sphereOrderStatistic 3 (by decide) u 0) ∂ρ := by
      change ∫ q : Ω × (Fin 3 → Sph 3),
          (X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 2) q.1 -
            X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 1) q.1) *
          (X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 2) q.1 -
            X (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole q.2 1) q.1)
          ∂(P.prod ρ) = _
      rw [hcov, hadd_u, integral_const_mul]; ring
    rw [hE1_eq_dist]
    let Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun p ↦
      sphere3DistKern (p.1 1) (p.1 0) (Real.cos (2 * Real.pi * (p.2 1 - p.2 0)))
    have hΦ_cont : Continuous Φ :=
      continuous_sphere3DistKern ((continuous_apply 1).comp continuous_fst)
        ((continuous_apply 0).comp continuous_fst)
        (Real.continuous_cos.comp (continuous_const.mul
          (((continuous_apply 1).comp continuous_snd).sub
            ((continuous_apply 0).comp continuous_snd))))
    have hΦ_meas : Measurable Φ := hΦ_cont.measurable
    have hae_d : (fun u : Fin 3 → Sph 3 ↦ sphereDist
          (sphereOrderStatistic 3 (by decide) u 1) (sphereOrderStatistic 3 (by decide) u 0)) =ᵐ[ρ]
        fun u ↦ Φ (fun k ↦ (sphereOrderStatistic 3 (by decide) u k : Euc 3) 0,
          fun k ↦ orderStatistic k
            (fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3) / (2 * Real.pi))) := by
      filter_upwards [ae_injective_theta_pi 3 (by decide) 3] with u hu
      rw [sphereDist_def, inner_sphere3_eq]
      have hθ (k : Fin 3) : sphericalTheta 3 (by decide)
          (sphereOrderStatistic 3 (by decide) u k : Euc 3) =
          2 * Real.pi * orderStatistic k
            (fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3) / (2 * Real.pi)) := by
        rw [sphereOrderStatistic_eq_sort_theta 3 (by decide) hu k, orderStatistic_def]
        have hsort := tuple_sort_comp_strictMono (f := fun x : ℝ ↦ x / (2 * Real.pi))
          (fun _ _ h ↦ div_lt_div_of_pos_right h Real.two_pi_pos)
          (fun j : Fin 3 ↦ sphericalTheta 3 (by decide) (u j : Euc 3))
        change _ = 2 * Real.pi * (sphericalTheta 3 (by decide)
          (u (Tuple.sort ((fun x : ℝ ↦ x / (2 * Real.pi)) ∘
            fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3)) k) : Euc 3) / (2 * Real.pi))
        rw [hsort]; field_simp [Real.two_pi_pos.ne']
      simp only [Φ, sphere3DistKern, hθ 1, hθ 0, mul_sub]
    have htr := integral_sphere3_os_eq (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)) i).hasLaw)
      hΦ_meas
    change ∫ ω, Φ (fun k ↦ (sphereOrderStatistic 3 (by decide) ω k : Euc 3) 0,
        fun k ↦ orderStatistic k
          (fun j ↦ sphericalTheta 3 (by decide) (ω j : Euc 3) / (2 * Real.pi))) ∂ρ = _ at htr
    rw [integral_congr_ae hae_d, htr]
    let ρZ := Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1 : ℝ) 1
    have hΦ_int : Integrable Φ (ρZ.prod μOS) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable Real.pi
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Φ, sphere3DistKern]
          rw [Real.norm_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _)
    have hinner_z (y : Fin 3 → ℝ) : (∫ z : Fin 3 → ℝ, Φ (z, y) ∂ρZ) =
        sphere3MeanDist (Real.cos (2 * Real.pi * (y 1 - y 0))) := by
      let ρ2 := (uniformMeasure (-1 : ℝ) 1).prod (uniformMeasure (-1 : ℝ) 1)
      let c := Real.cos (2 * Real.pi * (y 1 - y 0))
      have hproj : ρZ.map (fun z : Fin 3 → ℝ ↦ (z 1, z 0)) = ρ2 := by
        refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
        have hm : Measurable (fun z : Fin 3 → ℝ ↦ (z 1, z 0)) :=
          (measurable_pi_apply 1).prodMk (measurable_pi_apply 0)
        rw [Measure.map_apply hm (hA.prod hB),
          show (fun z : Fin 3 → ℝ ↦ (z 1, z 0)) ⁻¹' (A ×ˢ B) =
              Set.univ.pi ![B, A, Set.univ] by
            ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
              true_implies, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff]; tauto,
          Measure.pi_pi, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, measure_univ]; ring
      have hm_kern : Measurable (fun p : ℝ × ℝ ↦ sphere3DistKern p.1 p.2 c) :=
        (continuous_sphere3DistKern continuous_fst continuous_snd continuous_const).measurable
      have hm_kern_ae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sphere3DistKern p.1 p.2 c)
          (ρZ.map fun z : Fin 3 → ℝ ↦ (z 1, z 0)) := hm_kern.aestronglyMeasurable
      have him : (∫ z : Fin 3 → ℝ, sphere3DistKern (z 1) (z 0) c ∂ρZ) =
          ∫ p : ℝ × ℝ, sphere3DistKern p.1 p.2 c ∂ρ2 := by
        rw [← hproj, integral_map
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0)).aemeasurable hm_kern_ae]
      change (∫ z : Fin 3 → ℝ, sphere3DistKern (z 1) (z 0) c ∂ρZ) =
        sphere3MeanDist (Real.cos (2 * Real.pi * (y 1 - y 0)))
      rw [him]
      have hint2 : Integrable (fun p : ℝ × ℝ ↦ sphere3DistKern p.1 p.2 c) ρ2 :=
        Integrable.of_bound hm_kern.aestronglyMeasurable
          Real.pi (Filter.Eventually.of_forall fun p ↦ by
            dsimp only [sphere3DistKern]
            rw [Real.norm_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _)
      rw [integral_prod _ hint2]; rfl
    rw [integral_prod_symm _ hΦ_int]
    simp_rw [hinner_z]
    rw [integral_orderStat3_eq
      (g := fun x y ↦ sphere3MeanDist (Real.cos (2 * Real.pi * (y - x))))
      (sphere3MeanDist_continuous.comp (Real.continuous_cos.comp
        (continuous_const.mul (continuous_snd.sub continuous_fst))))
      ⟨Real.pi, fun x y ↦ by
        have hb := sphere3MeanDist_bounds (Real.cos (2 * Real.pi * (y - x)))
        rw [abs_of_nonneg hb.1]; exact hb.2⟩]
    let g : ℝ → ℝ := fun u ↦ sphere3MeanDist (Real.cos (2 * Real.pi * u))
    have hg_cont : Continuous g :=
      sphere3MeanDist_continuous.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hg_bd : ∀ u, |g u| ≤ Real.pi := fun u ↦ by
      have hb := sphere3MeanDist_bounds (Real.cos (2 * Real.pi * u))
      rw [abs_of_nonneg hb.1]; exact hb.2
    have hinner_diff : ∫ x in (0 : ℝ)..1,
        (∫ y in x..1, (1 - y) * g (y - x)) =
        ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 2 * g u := by
      have hswap : ∫ x in (0 : ℝ)..1, (∫ y in x..1, (1 - y) * g (y - x)) =
          ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(1 - x), (1 - x - u) * g u := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hch := intervalIntegral.integral_comp_add_right
          (fun t ↦ (1 - t) * g (t - x)) x (a := (0 : ℝ)) (b := 1 - x)
        have hcongr : ∫ t in (0 + x)..(1 - x + x), (1 - t) * g (t - x) =
            ∫ y in x..1, (1 - y) * g (y - x) := by
          rw [zero_add, sub_add_cancel]
        rw [← hcongr, ← hch]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have h1 : 1 - (u + x) = 1 - x - u := by ring
        have h2 : u + x - x = u := by ring
        rw [h1, h2]
      let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 + p.2 ≤ 1 then (1 - p.1 - p.2) * g p.2 else 0
      have hG_meas : Measurable G :=
        Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
          (((measurable_const.sub measurable_fst).sub measurable_snd).mul
            (hg_cont.measurable.comp measurable_snd))
          measurable_const
      have hG_int : IntegrableOn G (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
        have hvol : (volume : Measure (ℝ × ℝ)).restrict
              (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) =
            (volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
              (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]
        have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := ⟨by simp⟩
        rw [IntegrableOn, hvol]
        refine Integrable.of_bound hG_meas.aestronglyMeasurable (3 * Real.pi) ?_
        have h01 : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
        have hae1 : ∀ᵐ x ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), x ∈ Set.Ioc (0 : ℝ) 1 := by
          rw [h01]; exact ae_restrict_mem measurableSet_Ioc
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1,
          Measure.quasiMeasurePreserving_snd.ae hae1] with p hx hu
        dsimp only [G]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul]
          have hxu : |1 - p.1 - p.2| ≤ 3 :=
            abs_le.mpr ⟨by linarith [hx.2, hu.2], by linarith [hx.1, hu.1]⟩
          nlinarith [hg_bd p.2, abs_nonneg (g p.2), abs_nonneg (1 - p.1 - p.2)]
        · simp [Real.pi_pos.le]
      have hton := MeasureTheory.intervalIntegral_intervalIntegral_swap
        (F := fun x u ↦ G (x, u)) (a := (0 : ℝ)) (b := 1) (c := (0 : ℝ)) (d := 1) hG_int
      have hL_eq : ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(1 - x), (1 - x - u) * g u =
          ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, G (x, u) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [intervalIntegral.integral_of_le (by linarith [hx.2]),
          intervalIntegral.integral_of_le zero_le_one]
        have hind : ∫ u in Set.Ioc (0 : ℝ) (1 - x), (1 - x - u) * g u =
            ∫ u in Set.Ioc (0 : ℝ) 1, (Set.Ioc (0 : ℝ) (1 - x)).indicator
              (fun u ↦ (1 - x - u) * g u) u := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [hx.1]))]
        rw [hind]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        by_cases hle : u ≤ 1 - x
        · simp [G, (by linarith : x + u ≤ 1), hu.1, hle]
        · push Not at hle
          simp [G, (by linarith : ¬ x + u ≤ 1), show ¬ u ∈ Set.Ioc 0 (1 - x) from fun h ↦
            absurd h.2 (not_le.mpr hle)]
      have hR_eq : ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, G (x, u) =
          ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 2 * g u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hcut : ∫ x in (0 : ℝ)..1, G (x, u) =
            ∫ x in (0 : ℝ)..(1 - u), (1 - x - u) * g u := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le (by linarith [hu.2])]
          have hind : ∫ x in Set.Ioc (0 : ℝ) (1 - u), (1 - x - u) * g u =
              ∫ x in Set.Ioc (0 : ℝ) 1, (Set.Ioc (0 : ℝ) (1 - u)).indicator
                (fun x ↦ (1 - x - u) * g u) x := by
            rw [setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [hu.1]))]
          rw [hind]
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
          by_cases hle : x ≤ 1 - u
          · simp [G, show x + u ≤ 1 by linarith, hx.1, hle]
          · push Not at hle
            simp [G, show ¬ x + u ≤ 1 by linarith, show ¬ x ∈ Set.Ioc 0 (1 - u) from fun h ↦
              absurd h.2 (not_le.mpr hle)]
        rw [hcut, intervalIntegral.integral_mul_const]
        have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) (1 - u)) :
            HasDerivAt (fun t : ℝ ↦ -((1 - t - u) ^ 2 / 2)) (1 - x - u) x := by
          have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub_const u
          exact ((h.pow 2).div_const 2).neg.congr_deriv (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x - u).intervalIntegrable 0 (1 - u))]
        ring
      rw [hswap, hL_eq, hton, hR_eq]
    rw [hinner_diff]
    have hfold1 : ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 2 * g u =
        ∫ u in (0 : ℝ)..(1 / 2), ((1 - u) ^ 2 + u ^ 2) / 2 * g u := by
      have hi : Continuous fun u : ℝ ↦ (1 - u) ^ 2 / 2 * g u :=
        (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ 2 / 2).mul hg_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
        (hi.intervalIntegrable 0 (1 / 2)) (hi.intervalIntegrable (1 / 2) 1)]
      have hR : ∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ 2 / 2 * g u =
          ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 / 2 * g u := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t ↦ (1 - t) ^ 2 / 2 * g t) 1 (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        norm_num at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hcos : Real.cos (2 * Real.pi * (1 - u)) = Real.cos (2 * Real.pi * u) := by
          rw [mul_sub, mul_one, Real.cos_two_pi_sub]
        simp only [g, hcos]
      have hiR : Continuous fun u : ℝ ↦ u ^ 2 / 2 * g u :=
        (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2 / 2).mul hg_cont
      rw [hR, ← intervalIntegral.integral_add (μ := volume) (hi.intervalIntegrable 0 (1 / 2))
        (hiR.intervalIntegrable 0 (1 / 2))]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_; ring
    have hfold2 : ∫ u in (0 : ℝ)..(1 / 2), ((1 - u) ^ 2 + u ^ 2) / 2 * g u =
        (Real.pi / 12) - ∫ u in (0 : ℝ)..(1 / 4),
          (1 / 4 - u) * (Real.pi / 2 - g u) := by
      have hi1 : Continuous fun u : ℝ ↦ ((1 - u) ^ 2 + u ^ 2) / 2 * g u :=
        (by fun_prop : Continuous fun u : ℝ ↦ ((1 - u) ^ 2 + u ^ 2) / 2).mul hg_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 4 : ℝ))
        (hi1.intervalIntegrable 0 (1 / 4)) (hi1.intervalIntegrable (1 / 4) (1 / 2))]
      have hR : ∫ u in (1 / 4 : ℝ)..(1 / 2), ((1 - u) ^ 2 + u ^ 2) / 2 * g u =
          ∫ u in (0 : ℝ)..(1 / 4), ((1 / 2 + u) ^ 2 + (1 / 2 - u) ^ 2) / 2 * (Real.pi - g u) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t ↦ ((1 - t) ^ 2 + t ^ 2) / 2 * g t) (1 / 2 : ℝ)
          (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
        norm_num at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hcos : Real.cos (2 * Real.pi * (1 / 2 - u)) = -Real.cos (2 * Real.pi * u) := by
          rw [mul_sub, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi_sub]
        simp only [g, hcos, sphere3MeanDist_neg]; ring_nf
      have hi2 : Continuous fun u : ℝ ↦
          ((1 / 2 + u) ^ 2 + (1 / 2 - u) ^ 2) / 2 * (Real.pi - g u) :=
        (by fun_prop : Continuous fun u : ℝ ↦
          ((1 / 2 + u) ^ 2 + (1 / 2 - u) ^ 2) / 2).mul (continuous_const.sub hg_cont)
      rw [hR, ← intervalIntegral.integral_add (μ := volume) (hi1.intervalIntegrable 0 (1 / 4))
        (hi2.intervalIntegrable 0 (1 / 4))]
      have hpoly : ∫ u in (0 : ℝ)..(1 / 4),
          (3 / 8 - u / 2 + u ^ 2) * Real.pi = Real.pi / 12 := by
        have hd (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) (1 / 4)) :
            HasDerivAt (fun t : ℝ ↦ Real.pi * (3 * t / 8 - t ^ 2 / 4 + t ^ 3 / 3))
              ((3 / 8 - x / 2 + x ^ 2) * Real.pi) x := by
          have hd0 := (((hasDerivAt_id x).const_mul 3).div_const 8).sub
            ((hasDerivAt_pow 2 x).div_const 4) |>.add ((hasDerivAt_pow 3 x).div_const 3)
          exact (hd0.const_mul Real.pi).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun u : ℝ ↦
            (3 / 8 - u / 2 + u ^ 2) * Real.pi).intervalIntegrable 0 (1 / 4))]
        ring
      have hdiff : ∫ u in (0 : ℝ)..(1 / 4),
          (((1 - u) ^ 2 + u ^ 2) / 2 * g u +
            ((1 / 2 + u) ^ 2 + (1 / 2 - u) ^ 2) / 2 * (Real.pi - g u)) =
          (∫ u in (0 : ℝ)..(1 / 4), (3 / 8 - u / 2 + u ^ 2) * Real.pi) -
            ∫ u in (0 : ℝ)..(1 / 4), (1 / 4 - u) * (Real.pi / 2 - g u) := by
        have hcA : Continuous fun u : ℝ ↦ (3 / 8 - u / 2 + u ^ 2) * Real.pi := by
          fun_prop
        have hcB : Continuous fun u : ℝ ↦ (1 / 4 - u) * (Real.pi / 2 - g u) :=
          (by fun_prop : Continuous fun u : ℝ ↦ 1 / 4 - u).mul (continuous_const.sub hg_cont)
        rw [← intervalIntegral.integral_sub (μ := volume) (hcA.intervalIntegrable 0 (1 / 4))
          (hcB.intervalIntegrable 0 (1 / 4))]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_; ring
      rw [hdiff, hpoly]
    have hpos : 0 < ∫ u in (0 : ℝ)..(1 / 4), (1 / 4 - u) * (Real.pi / 2 - g u) := by
      have hc : Continuous fun u : ℝ ↦ (1 / 4 - u) * (Real.pi / 2 - g u) :=
        (by fun_prop : Continuous fun u : ℝ ↦ 1 / 4 - u).mul (continuous_const.sub hg_cont)
      refine intervalIntegral.integral_pos (by norm_num) hc.continuousOn (fun u hu ↦ ?_)
        ⟨1 / 8, by norm_num, ?_⟩
      · have h0 : 0 ≤ 1 / 4 - u := by linarith [hu.2]
        have hc_le : Real.cos (2 * Real.pi * u) ≤ 1 := Real.cos_le_one _
        have hge : 0 ≤ Real.pi / 2 - g u := by
          by_cases hc0 : 0 < Real.cos (2 * Real.pi * u)
          · exact sub_nonneg.mpr (sphere3MeanDist_lt_half_pi hc0 hc_le).le
          · have heq0 : Real.cos (2 * Real.pi * u) = 0 := by
              have harg : 2 * Real.pi * u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
                ⟨by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩
              exact le_antisymm (not_lt.mp hc0) (Real.cos_nonneg_of_mem_Icc harg)
            have h0v : sphere3MeanDist 0 = Real.pi / 2 := by
              have hneg := sphere3MeanDist_neg 0
              rw [neg_zero] at hneg
              linarith
            simp only [g, heq0, h0v, sub_self, le_refl]
        exact mul_nonneg h0 hge
      · have h1 : (0 : ℝ) < 1 / 4 - (1 / 8 : ℝ) := by norm_num
        have hcos_pos : 0 < Real.cos (2 * Real.pi * (1 / 8 : ℝ)) := by
          rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
          positivity
        have h2 : 0 < Real.pi / 2 - g (1 / 8 : ℝ) :=
          sub_pos.mpr (sphere3MeanDist_lt_half_pi hcos_pos (Real.cos_le_one _))
        exact mul_pos h1 h2
    rw [hfold1, hfold2]
    linarith
  rw [hE_eq, hE0_val] at hE1_lt
  exact lt_irrefl _ hE1_lt

end Sphere3DetOriginCounterexample

end Papers.arxiv_2406_09886

