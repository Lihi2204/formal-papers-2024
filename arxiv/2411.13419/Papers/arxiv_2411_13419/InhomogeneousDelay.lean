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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2411_13419.AnalyticEstimates
public import Papers.arxiv_2411_13419.IndependenceBridge

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2411_13419.InfiniteFireExistence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Spatially Inhomogeneous Spreading Delays with Instantaneous Burning

Formalization of the spatially inhomogeneous spreading-delay regime (`θ = 0`, site-dependent delay
distributions `Δ · x ·`) for the one-dimensional forest fire process on `ℕ`, under standard Lean
axioms:

1. **Subcritical regime (`c ≤ 1`, almost surely no infinite fire)**:
   * `ae_firstInfFire_eq_top_of_ae_tail_sum_bound` and
     `probReal_forall_fireReach_lt_top_eq_one_of_ae_firstInfFire_eq_top`: general logarithmic
     tail-sum criterion showing `firstInfFire = ⊤` a.s. (`P.real {∀ k, fireReach k < ⊤} = 1`).
   * `ae_firstInfFire_eq_top_of_eventually_delta_le_div`: asymptotic upper bound `Δ_x ≤ c / x`.
   * `ae_firstInfFire_eq_top_of_bdd_sum_mean_sub`, `ae_firstInfFire_eq_top_of_summable_variance`,
     and `ae_firstInfFire_eq_top_of_summable_variance_and_summable_mean_sub`: bounded delays with
     summable variances and bounded / convergent / absolutely summable harmonic mean deviations.
2. **Supercritical pointwise lower-bound regime (`1 < c`, almost surely an infinite fire)**:
   * `firstHitStopEvent`, `ae_firstInfFire_lt_top_of_ae_eventually_notMem_firstHitStopEvent`,
     `probReal_exists_fireReach_eq_top_eq_one_of_ae_firstInfFire_lt_top`,
     `ae_firstInfFire_lt_top_of_eventually_div_le_delta`, and
     `ae_firstInfFire_lt_top_of_eventually_div_lt_delta`.
3. **Genuine-carrier counterexample and sharp repaired supercritical expectation regime**:
   * `isIndepForestFire_forestFireMeasure_zero_theta` and `inhomog_part_d_counterexample`:
     explicit product-measure witness on `ForestFireSample` with
     `x * E[Δ_x] → 2 > 1` and `|Δ_x| * √x → 0` a.s., yet `firstInfFire = ⊤` a.s.
   * `measureReal_firstHit_inter_sum_delta_le` and
     `ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup`: sharp repair under deterministic
     essential upper bounds `Δ_x ≤ C_x` a.s. with `C_x * √x → 0`.

## Source correspondence

`revision1__1_.tex` (Section 3.2, lines 370–476):
* Subcritical parts (a) and (b) and infinite-product proof (lines 372–406):
  `ae_firstInfFire_eq_top_of_ae_tail_sum_bound`,
  `ae_firstInfFire_eq_top_of_eventually_delta_le_div`,
  `ae_firstInfFire_eq_top_of_summable_variance`.
* Supercritical part (c) (lines 380–385): `ae_firstInfFire_lt_top_of_eventually_div_le_delta`,
  `ae_firstInfFire_lt_top_of_eventually_div_lt_delta`.
* Supercritical part (d), Hoeffding bound, `\label{eqAn}`, and `\label{eqFin}`
  (lines 380–386, 408–476): `measureReal_firstHit_inter_sum_delta_le`,
  `ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup`.

## Formalization note

In `arXiv:2411.13419` (Section 3.2, line 383), part (d) states the tail condition as the
pathwise almost-sure limit $\mathbb{P}(\lim_{x \to \infty} |\Delta_x| \sqrt{x} = 0) = 1$, whereas
line 418 of the proof uses deterministic essential upper bounds $0 \le \Delta_x \le C_x$ a.s. with
$C_x = o(1 / \sqrt{x})$ to apply Hoeffding's inequality. The theorem
`inhomog_part_d_counterexample` exhibits a genuine forest fire process on `ForestFireSample` with
$x \mathbb{E}[\Delta_x] \to 2 > 1$ and $|\Delta_x| \sqrt{x} \to 0$ a.s. for which almost surely no
infinite fire occurs, and `ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup` proves the
sharp repaired statement under deterministic essential bounds $C_x \sqrt{x} \to 0$.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Subcritical General Criterion and Parts (a) and (b) (`c ≤ 1`) -/

private lemma sum_range_shift_eq_sum_Ico (f : ℕ → ℝ) (x₀ m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), f (x₀ + j) = ∑ y ∈ Finset.Ico x₀ (x₀ + 1 + m), f y := by
  have h := Finset.sum_Ico_eq_sum_range f x₀ (x₀ + 1 + m)
  rw [show x₀ + 1 + m - x₀ = m + 1 by omega] at h
  exact h.symm

private lemma siteFireCount_eq_zero_iff_forall_lt {ξ θ Δ : ℕ → ℕ → ℝ} {x k : ℕ} :
    siteFireCount ξ θ Δ x k = 0 ↔ ∀ r < k, ¬ fireReaches ξ θ Δ x r := by
  classical
  rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma fireArrivalTime_zero_theta_eq_originFireTime_add_sum {ξ Δ : ℕ → ℕ → ℝ} {n k : ℕ}
    (hr : fireReaches ξ 0 Δ n k) :
    fireArrivalTime ξ 0 Δ n k =
      originFireTime ξ 0 k + ∑ x ∈ Finset.range n, Δ x (siteFireCount ξ 0 Δ x k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrm := fireReaches_of_succ hr
    rw [fireArrivalTime_succ_zero_theta hr, ← fireArrivalTime_eq_siteFireTime hrm, ih hrm,
      Finset.sum_range_succ, add_assoc]

private lemma xi_succ_le_arrival_add_sum_of_forall_fireReaches {ξ Δ : ℕ → ℕ → ℝ} {x₀ k : ℕ}
    (hprev : ∀ r < k, ¬ fireReaches ξ 0 Δ x₀ r)
    (hall : ∀ m : ℕ, fireReaches ξ 0 Δ (x₀ + m) k) :
    fireReaches ξ 0 Δ x₀ k ∧ ∀ m : ℕ, ξ (x₀ + 1 + m) 0 ≤
      fireArrivalTime ξ 0 Δ x₀ k + ∑ j ∈ Finset.range (m + 1), Δ (x₀ + j) 0 := by
  have hcnt0 : ∀ m, siteFireCount ξ 0 Δ (x₀ + m) k = 0 := fun m ↦
    siteFireCount_eq_zero_iff_forall_lt.mpr fun r hr hreach ↦
      hprev r hr (fireReaches_mono_left (Nat.le_add_right x₀ m) hreach)
  have harr : ∀ m, fireArrivalTime ξ 0 Δ (x₀ + m) k =
      fireArrivalTime ξ 0 Δ x₀ k + ∑ j ∈ Finset.range m, Δ (x₀ + j) 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hr_succ : fireReaches ξ 0 Δ (x₀ + m + 1) k := by
        simpa [Nat.add_assoc] using hall (m + 1)
      have hstep := fireArrivalTime_succ_zero_theta hr_succ
      rw [← fireArrivalTime_eq_siteFireTime (hall m), hcnt0 m, ih] at hstep
      rwa [← Nat.add_assoc, Finset.sum_range_succ, ← add_assoc]
  refine ⟨by simpa using hall 0, fun m ↦ ?_⟩
  have hr_succ : fireReaches ξ 0 Δ (x₀ + m + 1) k := by simpa [Nat.add_assoc] using hall (m + 1)
  have hle := (fireReaches_succ_zero_theta_iff_of_siteFireCount_eq_zero (hcnt0 m) (hall m)).mp
    hr_succ
  rw [harr m] at hle
  rwa [← (show x₀ + m + 1 = x₀ + 1 + m by omega), Finset.sum_range_succ, ← add_assoc]

private lemma exists_ge_one_forall_lt_not_fireReaches {ξ θ Δ : ℕ → ℕ → ℝ} {k : ℕ}
    (hfin : ∀ r < k, fireReach ξ θ Δ r ≠ ⊤) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ r < k, ¬ fireReaches ξ θ Δ x₀ r := by
  induction k with
  | zero => exact ⟨1, le_rfl, fun _ hr ↦ by omega⟩
  | succ k ih =>
    obtain ⟨x₁, hx₁, hprev⟩ := ih fun r hr ↦ hfin r (Nat.lt_succ_of_lt hr)
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (hfin k (Nat.lt_succ_self k))
    have hNk := ((fireReach_eq_coe_iff ξ θ Δ k N).mp hN.symm).2
    refine ⟨max x₁ (N + 1), hx₁.trans (le_max_left _ _), fun r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact fun h ↦ hprev r hlt (fireReaches_mono_left (le_max_left _ _) h)
    · exact fun h ↦ hNk (fireReaches_mono_left (le_max_right _ _) h)

private lemma indepFun_xi_after_and_site_delta {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsIndepForestFire P ξ 0 Δ) {x₀ : ℕ} {W : Ω → γ}
    (hW : Measurable[siteSigma ξ (0 : Ω → ℕ → ℕ → ℝ) Δ x₀] W) :
    IndepFun (fun ω m ↦ ξ ω (x₀ + 1 + m) 0)
      (fun ω ↦ (W ω, fun j ↦ max 0 (Δ ω (x₀ + j) 0))) P := by
  let θ₀ : Ω → ℕ → ℕ → ℝ := 0
  let S : Set (Fin 3 × ℕ × ℕ) := {p | ∃ m : ℕ, p = (0, x₀ + 1 + m, 0)}
  let T : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x₀ ∨ ∃ j : ℕ, p = (2, x₀ + j, 0)}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨m, rfl⟩ (hle | ⟨j, hj⟩)
    · simp at hle; omega
    · simp at hj
  have h_ind := indepFun_driverCoord_set hff S T hST
  have hX_S : Measurable fun (u : S → ℝ) (m : ℕ) ↦ u (⟨(0, x₀ + 1 + m, 0), ⟨m, rfl⟩⟩ : S) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let proj : (T → ℝ) → ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x₀} → ℝ) :=
    fun u q ↦ u (⟨q.1, Or.inl q.2⟩ : T)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun q ↦
    measurable_pi_apply (⟨q.1, Or.inl q.2⟩ : T)
  have hle_T : siteSigma ξ θ₀ Δ x₀ ≤
      MeasurableSpace.comap (fun ω (q : T) ↦ driverCoord ξ θ₀ Δ q.1 ω) inferInstance := by
    have hcomp : prefixCoord ξ θ₀ Δ x₀ =
        proj ∘ (fun ω (q : T) ↦ driverCoord ξ θ₀ Δ q.1 ω) := by ext ω q; simp [proj]
    rw [siteSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  have hΔ_T : Measurable[MeasurableSpace.comap
      (fun ω (q : T) ↦ driverCoord ξ θ₀ Δ q.1 ω) inferInstance]
      (fun ω j ↦ max 0 (Δ ω (x₀ + j) 0)) := by
    have heq : (fun ω j ↦ max 0 (Δ ω (x₀ + j) 0)) =
        (fun (u : T → ℝ) (j : ℕ) ↦ max 0 (u (⟨(2, x₀ + j, 0), Or.inr ⟨j, rfl⟩⟩ : T))) ∘
          (fun ω (q : T) ↦ driverCoord ξ θ₀ Δ q.1 ω) := by ext ω j; simp [θ₀]
    rw [heq]
    exact (measurable_pi_iff.mpr fun _ ↦
      measurable_const.max (measurable_pi_apply _)).comp (comap_measurable _)
  have hpair_T := (hW.mono hle_T le_rfl).prodMk hΔ_T
  rw [IndepFun_iff] at h_ind ⊢
  intro t₁ t₂ ⟨s₁, hs₁, ht₁⟩ ⟨s₂, hs₂, ht₂⟩
  obtain ⟨u₂, hu₂, hpre₂⟩ := hpair_T hs₂
  have hpre₁ : (fun ω m ↦ ξ ω (x₀ + 1 + m) 0) ⁻¹' s₁ =
      (fun ω (p : S) ↦ driverCoord ξ θ₀ Δ p.1 ω) ⁻¹'
        ((fun (u : S → ℝ) (m : ℕ) ↦ u (⟨(0, x₀ + 1 + m, 0), ⟨m, rfl⟩⟩ : S)) ⁻¹' s₁) := by
    ext ω; simp [θ₀]
  rw [← ht₁, ← ht₂, hpre₁, ← hpre₂]
  exact h_ind _ _ ⟨_, hX_S hs₁, rfl⟩ ⟨u₂, hu₂, rfl⟩

/-- Equivalent probability-one formulation of `firstInfFire = ⊤`: every origin fire has finite
reach almost surely, and the event `{ω | ∀ k, fireReach k < ⊤}` has probability `1`. -/
theorem probReal_forall_fireReach_lt_top_eq_one_of_ae_firstInfFire_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsForestFireProcess P ξ θ Δ)
    (htop : ∀ᵐ ω ∂P, firstInfFire (ξ ω) (θ ω) (Δ ω) = ⊤) :
    (∀ᵐ ω ∂P, ∀ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k < ⊤) ∧
      P.real {ω | ∀ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k < ⊤} = 1 := by
  have := hff.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k < ⊤ :=
    htop.mono fun _ hω k ↦ lt_top_iff_ne_top.mpr ((firstInfFire_eq_top_iff _ _ _).mp hω k)
  exact ⟨hae, by rw [measureReal_def, measure_congr (ae_eq_univ.mpr hae), measure_univ,
    ENNReal.toReal_one]⟩

/-- **General subcritical tail-sum criterion** (`θ = 0`, `c ≤ 1`): if from every site `x₀ ≥ 1`
the partial sums `∑ j < m + 1, Δ ω (x₀ + j) 0` admit an almost-sure logarithmic upper bound
`M + c * log ((x₀ + 1 + m) / x₀)`, then almost surely no infinite fire occurs
(`firstInfFire = ⊤`). -/
theorem ae_firstInfFire_eq_top_of_ae_tail_sum_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c : ℝ}
    (hc : c ≤ 1)
    (hsum : ∀ x₀ : ℕ, 1 ≤ x₀ → ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), Δ ω (x₀ + j) 0 ≤
        M + c * Real.log (((x₀ + 1 + m : ℕ) : ℝ) / (x₀ : ℝ))) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) = ⊤ := by
  classical
  have := hff.isProbabilityMeasure
  let θ₀ : Ω → ℕ → ℕ → ℝ := 0
  have hcell_null : ∀ (k : ℕ) (x₀ : {x : ℕ // 1 ≤ x}),
      P {ω | (∀ r < k, ¬ fireReaches (ξ ω) 0 (Δ ω) x₀.1 r) ∧
        ∀ m : ℕ, fireReaches (ξ ω) 0 (Δ ω) (x₀.1 + m) k} = 0 := by
    intro k ⟨x₀, hx₀⟩
    let E : Set Ω := {ω | (∀ r < k, ¬ fireReaches (ξ ω) 0 (Δ ω) x₀ r) ∧
      fireReaches (ξ ω) 0 (Δ ω) x₀ k}
    have hE_sigma : MeasurableSet[siteSigma ξ θ₀ Δ x₀] E := by
      rw [show E = (⋂ r ∈ Finset.range k, {ω | fireReaches (ξ ω) (θ₀ ω) (Δ ω) x₀ r}ᶜ) ∩
          {ω | fireReaches (ξ ω) (θ₀ ω) (Δ ω) x₀ k} by ext ω; simp [E, θ₀]]
      exact (Finset.measurableSet_biInter _ fun r _ ↦
        (measurableSet_fireReaches_siteSigma ξ θ₀ Δ le_rfl r).compl).inter
        (measurableSet_fireReaches_siteSigma ξ θ₀ Δ le_rfl k)
    let W : Ω → Bool × ℝ := fun ω ↦
      (if ω ∈ E then true else false, max 0 (fireArrivalTime (ξ ω) (θ₀ ω) (Δ ω) x₀ k))
    have hW_sigma : Measurable[siteSigma ξ θ₀ Δ x₀] W :=
      (Measurable.ite hE_sigma measurable_const measurable_const).prodMk
        (measurable_const.max (measurable_fireArrivalTime_siteSigma ξ θ₀ Δ le_rfl k))
    let Z : Ω → (Bool × ℝ) × (ℕ → ℝ) := fun ω ↦ (W ω, fun j ↦ max 0 (Δ ω (x₀ + j) 0))
    have hZ_meas : Measurable Z :=
      (hW_sigma.mono (siteSigma_le hff.measurable_xi hff.measurable_theta
        hff.measurable_delta x₀) le_rfl).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_const.max (hff.measurable_delta (x₀ + j) 0))
    let X : ℕ → Ω → ℝ := fun m ω ↦ ξ ω (x₀ + 1 + m) 0
    let B : Set ((Bool × ℝ) × (ℕ → ℝ)) := {z | z.1.1 = true}
    have hB_meas : MeasurableSet B :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
    let σ : ((Bool × ℝ) × (ℕ → ℝ)) → ℕ → ℝ :=
      fun z m ↦ max 0 z.1.2 + ∑ j ∈ Finset.range (m + 1), max 0 (z.2 j)
    have hσ_meas : ∀ m, Measurable (fun z ↦ σ z m) := fun m ↦
      (measurable_const.max (measurable_snd.comp measurable_fst)).add
        (Finset.measurable_sum _ fun j _ ↦
          measurable_const.max ((measurable_pi_apply j).comp measurable_snd))
    have hσ_nn : ∀ z m, 0 ≤ σ z m := fun _ _ ↦
      add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    have hprob := measureReal_inter_forall_le_eq_setIntegral_seqProdProb
      (hff.iIndepFun_xi_first_from (x₀ + 1)) (fun m ↦ hff.hasLaw_xi (x₀ + 1 + m) 0) hZ_meas
      (indepFun_xi_after_and_site_delta hff hW_sigma) hB_meas hσ_meas hσ_nn
    have hΔ_nn : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 ≤ Δ ω (x₀ + j) 0 :=
      ae_all_iff.mpr fun j ↦ hff.ae_delta_nonneg (x₀ + j) 0
    have hint_zero : (fun ω ↦ seqProdProb (fun m ↦ 1 - Real.exp (-σ (Z ω) m))) =ᵐ[P] 0 := by
      filter_upwards [hΔ_nn, hsum x₀ hx₀] with ω hΔω ⟨M, hM⟩
      refine seqProdProb_one_sub_exp_neg_eq_zero_of_le_add_mul_log hc hx₀ (hσ_nn (Z ω))
        ⟨max 0 (fireArrivalTime (ξ ω) 0 (Δ ω) x₀ k) + M, fun m ↦ ?_⟩
      have hmax_sum : ∑ j ∈ Finset.range (m + 1), max 0 (max 0 (Δ ω (x₀ + j) 0)) =
          ∑ j ∈ Finset.range (m + 1), Δ ω (x₀ + j) 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [max_eq_right (le_max_left _ _), max_eq_right (hΔω j)]
      change max 0 (max 0 (fireArrivalTime (ξ ω) (θ₀ ω) (Δ ω) x₀ k)) +
          ∑ j ∈ Finset.range (m + 1), max 0 (max 0 (Δ ω (x₀ + j) 0)) ≤
        max 0 (fireArrivalTime (ξ ω) 0 (Δ ω) x₀ k) + M +
          c * Real.log (((x₀ + 1 + m : ℕ) : ℝ) / (x₀ : ℝ))
      rw [show θ₀ ω = 0 from rfl, max_eq_right (le_max_left _ _), hmax_sum]
      linarith [hM m]
    have htarget_null : P {ω | Z ω ∈ B ∧ ∀ m, X m ω ≤ σ (Z ω) m} = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp
        (hprob.trans (integral_eq_zero_of_ae (ae_restrict_of_ae hint_zero)))
    have hgood := hΔ_nn.and (ae_all_iff.mpr fun j ↦ hff.ae_xi_pos x₀ j)
    refine measure_mono_null (fun ω ⟨hprev, hall⟩ ↦ ?_)
      (measure_union_null htarget_null (ae_iff.mp hgood))
    by_cases hg : (∀ j : ℕ, 0 ≤ Δ ω (x₀ + j) 0) ∧ ∀ j : ℕ, 0 < ξ ω x₀ j
    · obtain ⟨hr0, hxi_le⟩ := xi_succ_le_arrival_add_sum_of_forall_fireReaches hprev hall
      have hmemE : ω ∈ E := ⟨hprev, hr0⟩
      have harr_nn : 0 ≤ fireArrivalTime (ξ ω) 0 (Δ ω) x₀ k := by
        rw [fireArrivalTime_eq_siteFireTime hr0]
        exact (Finset.sum_nonneg fun j _ ↦ (hg.2 j).le).trans
          (sum_range_le_siteFireTime (fun _ ↦ le_rfl) ⟨k, rfl, hr0⟩)
      refine Or.inl ⟨by simp [B, Z, W, hmemE], fun m ↦ ?_⟩
      have hσ_eq : σ (Z ω) m = fireArrivalTime (ξ ω) 0 (Δ ω) x₀ k +
          ∑ j ∈ Finset.range (m + 1), Δ ω (x₀ + j) 0 := by
        change max 0 (max 0 (fireArrivalTime (ξ ω) (θ₀ ω) (Δ ω) x₀ k)) +
            ∑ j ∈ Finset.range (m + 1), max 0 (max 0 (Δ ω (x₀ + j) 0)) = _
        rw [show θ₀ ω = 0 from rfl, max_eq_right (le_max_left _ _), max_eq_right harr_nn]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
          rw [max_eq_right (le_max_left _ _), max_eq_right (hg.1 j)])
      exact hσ_eq ▸ hxi_le m
    · exact Or.inr hg
  rw [ae_iff]
  refine measure_mono_null (fun ω hne ↦ ?_)
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun x₀ ↦ hcell_null k x₀)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨htop_k, hfin_lt⟩ := (firstInfFire_eq_coe_iff (ξ ω) 0 (Δ ω) k).mp hk.symm
  obtain ⟨x₀, hx₀, hprev⟩ := exists_ge_one_forall_lt_not_fireReaches hfin_lt
  exact Set.mem_iUnion₂.mpr ⟨k, ⟨x₀, hx₀⟩, hprev, fun m ↦
    (fireReach_eq_top_iff (ξ ω) 0 (Δ ω) k).mp htop_k (x₀ + m)⟩

/-- **Subcritical asymptotic pointwise bound (`c ≤ 1`)**: if `Δ ω x 0 ≤ c / x` a.s. for all
sufficiently large `x`, then almost surely no infinite fire occurs (`firstInfFire = ⊤`). -/
theorem ae_firstInfFire_eq_top_of_eventually_delta_le_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c : ℝ}
    (hc : c ≤ 1) (hΔ : ∀ᶠ x : ℕ in atTop, ∀ᵐ ω ∂P, Δ ω x 0 ≤ c / (x : ℝ)) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) = ⊤ := by
  set c' : ℝ := max c 0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hΔ
  have hae_bound : ∀ᵐ ω ∂P, ∀ x ≥ N₀, Δ ω x 0 ≤ c' / (x : ℝ) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ hN₀ (N₀ + k) (Nat.le_add_right N₀ k)] with ω hω x hx
    have h1 := hω (x - N₀)
    rw [Nat.add_sub_of_le hx] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg x))
  refine ae_firstInfFire_eq_top_of_ae_tail_sum_bound hff (max_le hc zero_le_one)
    fun x₀ hx₀ ↦ ?_
  filter_upwards [hae_bound] with ω hω
  refine ⟨(∑ y ∈ Finset.range (max N₀ x₀), |Δ ω y 0|) + c', fun m ↦ ?_⟩
  rw [sum_range_shift_eq_sum_Ico (fun y ↦ Δ ω y 0)]
  have hterm : ∀ y ∈ Finset.Ico x₀ (x₀ + 1 + m),
      Δ ω y 0 ≤ (if y < max N₀ x₀ then |Δ ω y 0| else 0) + c' * (1 / (y : ℝ)) := fun y _ ↦ by
    split_ifs with hlt
    · have : 0 ≤ c' * (1 / (y : ℝ)) := mul_nonneg (le_max_right c 0) (by positivity)
      linarith [le_abs_self (Δ ω y 0)]
    · simpa [div_eq_mul_inv] using hω y ((le_max_left N₀ x₀).trans (not_lt.mp hlt))
  have hsum_le := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
  have hprefix : ∑ y ∈ Finset.Ico x₀ (x₀ + 1 + m), (if y < max N₀ x₀ then |Δ ω y 0| else 0) ≤
      ∑ y ∈ Finset.range (max N₀ x₀), |Δ ω y 0| := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2) fun _ _ _ ↦ abs_nonneg _
  have hharm : ∑ y ∈ Finset.Ico x₀ (x₀ + 1 + m), c' * (1 / (y : ℝ)) ≤
      c' * (Real.log (((x₀ + 1 + m : ℕ) : ℝ) / (x₀ : ℝ)) + 1) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Ico_one_div_le_log_div_add_one hx₀ (by omega))
      (le_max_right c 0)
  linarith

/-- **Subcritical summable-variance criterion (`c ≤ 1`, bounded partial mean deviations)**: if
`|Δ ω x 0| ≤ C` a.s. for all `x`, `∑_x Var(Δ_x) < ∞`, and the partial sums
`∑_{1 ≤ x < N} (E[Δ_x] - c / x)` are bounded, then almost surely no infinite fire occurs. -/
theorem ae_firstInfFire_eq_top_of_bdd_sum_mean_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c C : ℝ}
    (hc : c ≤ 1) (hbdd : ∀ x : ℕ, ∀ᵐ ω ∂P, |Δ ω x 0| ≤ C)
    (hvar : Summable (fun x : ℕ ↦ variance (fun ω ↦ Δ ω x 0) P))
    (hmean : ∃ B : ℝ, ∀ N : ℕ, |∑ x ∈ Finset.Ico 1 N, (∫ ω, Δ ω x 0 ∂P - c / (x : ℝ))| ≤ B) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) = ⊤ := by
  have := hff.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hmean
  have hX_Lp : ∀ x : ℕ, MemLp (fun ω ↦ Δ ω x 0) 2 P := fun x ↦
    MemLp.of_bound (hff.measurable_delta x 0).aestronglyMeasurable C
      ((hbdd x).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  have hae_conv := ae_exists_tendsto_sum_sub_integral_of_summable_variance
    (by simpa using hff.iIndepFun_delta_first_from 0) hX_Lp hvar
  refine ae_firstInfFire_eq_top_of_ae_tail_sum_bound hff hc fun x₀ hx₀ ↦ ?_
  filter_upwards [hae_conv] with ω ⟨S, hS⟩
  obtain ⟨K, hK_mem⟩ := (tendsto_norm.comp hS).bddAbove_range
  have hK : ∀ N : ℕ, |∑ x ∈ Finset.range N, (Δ ω x 0 - ∫ u, Δ u x 0 ∂P)| ≤ K := fun N ↦ by
    simpa [Real.norm_eq_abs] using hK_mem ⟨N, rfl⟩
  refine ⟨2 * K + 2 * B + max c 0, fun m ↦ ?_⟩
  set n : ℕ := x₀ + 1 + m
  have hxn : x₀ ≤ n := by omega
  have hdecomp : ∑ x ∈ Finset.Ico x₀ n, Δ ω x 0 =
      (∑ x ∈ Finset.Ico x₀ n, (Δ ω x 0 - ∫ u, Δ u x 0 ∂P)) +
        (∑ x ∈ Finset.Ico x₀ n, (∫ u, Δ u x 0 ∂P - c / (x : ℝ))) +
        c * ∑ x ∈ Finset.Ico x₀ n, (1 / (x : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcent_le : ∑ x ∈ Finset.Ico x₀ n, (Δ ω x 0 - ∫ u, Δ u x 0 ∂P) ≤ 2 * K := by
    have := Finset.sum_range_add_sum_Ico (fun x ↦ Δ ω x 0 - ∫ u, Δ u x 0 ∂P) hxn
    linarith [le_abs_self (∑ x ∈ Finset.range n, (Δ ω x 0 - ∫ u, Δ u x 0 ∂P)),
      neg_le_abs (∑ x ∈ Finset.range x₀, (Δ ω x 0 - ∫ u, Δ u x 0 ∂P)), hK n, hK x₀]
  have hmean_le : ∑ x ∈ Finset.Ico x₀ n, (∫ u, Δ u x 0 ∂P - c / (x : ℝ)) ≤ 2 * B := by
    have := Finset.sum_Ico_consecutive (fun x ↦ ∫ u, Δ u x 0 ∂P - c / (x : ℝ)) hx₀ hxn
    linarith [le_abs_self (∑ x ∈ Finset.Ico 1 n, (∫ u, Δ u x 0 ∂P - c / (x : ℝ))),
      neg_le_abs (∑ x ∈ Finset.Ico 1 x₀, (∫ u, Δ u x 0 ∂P - c / (x : ℝ))), hB n, hB x₀]
  have hharm_le : c * ∑ x ∈ Finset.Ico x₀ n, (1 / (x : ℝ)) ≤
      max c 0 + c * Real.log ((n : ℝ) / (x₀ : ℝ)) := by
    rcases le_or_gt 0 c with hnn | hneg
    · rw [max_eq_left hnn]
      linarith [mul_le_mul_of_nonneg_left (sum_Ico_one_div_le_log_div_add_one hx₀ hxn) hnn]
    · rw [max_eq_right hneg.le]
      linarith [mul_le_mul_of_nonpos_left (log_div_le_sum_Ico_one_div hx₀ hxn) hneg.le]
  rw [sum_range_shift_eq_sum_Ico (fun x ↦ Δ ω x 0), hdecomp]; linarith

/-- **Subcritical summable-variance criterion (`c ≤ 1`, convergent improper mean series)**: if
`|Δ ω x 0| ≤ C` a.s. for all `x`, `∑_x Var(Δ_x) < ∞`, and `∑_{1 ≤ x < N} (E[Δ_x] - c / x)`
converges to a finite limit as `N → ∞`, then almost surely no infinite fire occurs. -/
theorem ae_firstInfFire_eq_top_of_summable_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c C : ℝ}
    (hc : c ≤ 1) (hbdd : ∀ x : ℕ, ∀ᵐ ω ∂P, |Δ ω x 0| ≤ C)
    (hvar : Summable (fun x : ℕ ↦ variance (fun ω ↦ Δ ω x 0) P))
    (hmean : ∃ L : ℝ, Tendsto (fun N : ℕ ↦
      ∑ x ∈ Finset.Ico 1 N, (∫ ω, Δ ω x 0 ∂P - c / (x : ℝ))) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) = ⊤ := by
  obtain ⟨L, hL⟩ := hmean
  obtain ⟨B, hB⟩ := (tendsto_norm.comp hL).bddAbove_range
  exact ae_firstInfFire_eq_top_of_bdd_sum_mean_sub hff hc hbdd hvar ⟨B, fun N ↦ by
    simpa [Real.norm_eq_abs] using hB ⟨N, rfl⟩⟩

/-- **Subcritical summable-variance criterion (`c ≤ 1`, `Summable` mean deviations)**:
specialization of `ae_firstInfFire_eq_top_of_summable_variance` when
`x ↦ E[Δ_{x+1}] - c / (x + 1)` is absolutely summable. -/
theorem ae_firstInfFire_eq_top_of_summable_variance_and_summable_mean_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsIndepForestFire P ξ 0 Δ) {c C : ℝ} (hc : c ≤ 1)
    (hbdd : ∀ x : ℕ, ∀ᵐ ω ∂P, |Δ ω x 0| ≤ C)
    (hvar : Summable (fun x : ℕ ↦ variance (fun ω ↦ Δ ω x 0) P))
    (hmean : Summable (fun x : ℕ ↦ ∫ ω, Δ ω (x + 1) 0 ∂P - c / ((x + 1 : ℕ) : ℝ))) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) = ⊤ := by
  refine ae_firstInfFire_eq_top_of_summable_variance hff hc hbdd hvar
    ⟨_, (tendsto_add_atTop_iff_nat 1).mp (hmean.hasSum.tendsto_sum_nat.congr fun N ↦ ?_)⟩
  have h1 := Finset.sum_Ico_eq_sum_range (fun x ↦ ∫ ω, Δ ω x 0 ∂P - c / (x : ℝ)) 1 (N + 1)
  rw [show N + 1 - 1 = N by omega] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Nat.add_comm]

/-! ### 2. First-Hit Stop Event and Supercritical Pointwise Bound (`1 < c`) -/

/-- Event that the first origin fire reaching site `n` fails to propagate across `n → n + 1`. -/
def firstHitStopEvent {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) n k = 0 ∧
    fireReaches (ξ ω) (θ ω) (Δ ω) n k ∧ ¬ fireReaches (ξ ω) (θ ω) (Δ ω) (n + 1) k}

/-- Definitional expansion of `firstHitStopEvent`. -/
theorem firstHitStopEvent_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (n : ℕ) :
    firstHitStopEvent ξ θ Δ n = {ω | ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) n k = 0 ∧
      fireReaches (ξ ω) (θ ω) (Δ ω) n k ∧ ¬ fireReaches (ξ ω) (θ ω) (Δ ω) (n + 1) k} := by
  unfold firstHitStopEvent; rfl

@[simp, grind =]
theorem mem_firstHitStopEvent_iff {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ firstHitStopEvent ξ θ Δ n ↔ ∃ k : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) n k = 0 ∧
      fireReaches (ξ ω) (θ ω) (Δ ω) n k ∧ ¬ fireReaches (ξ ω) (θ ω) (Δ ω) (n + 1) k := by
  unfold firstHitStopEvent; rfl

/-- Equivalent probability-one formulation of `firstInfFire < ⊤`: an infinite origin fire exists
almost surely, and the event `{ω | ∃ k, fireReach k = ⊤}` has probability `1`. -/
theorem probReal_exists_fireReach_eq_top_eq_one_of_ae_firstInfFire_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsForestFireProcess P ξ θ Δ)
    (hlt : ∀ᵐ ω ∂P, firstInfFire (ξ ω) (θ ω) (Δ ω) < ⊤) :
    (∀ᵐ ω ∂P, ∃ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤) ∧
      P.real {ω | ∃ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤} = 1 := by
  have := hff.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, ∃ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤ := hlt.mono fun _ hω ↦
    let ⟨k, hk⟩ := not_forall.mp ((firstInfFire_eq_top_iff _ _ _).not.mp hω.ne)
    ⟨k, not_not.mp hk⟩
  exact ⟨hae, by rw [measureReal_def, measure_congr (ae_eq_univ.mpr hae), measure_univ,
    ENNReal.toReal_one]⟩

/-- If `firstHitStopEvent ξ θ Δ n` occurs only finitely often almost surely in an
`IsForestFireProcess`, then almost surely an infinite fire occurs (`firstInfFire < ⊤`). -/
theorem ae_firstInfFire_lt_top_of_ae_eventually_notMem_firstHitStopEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsForestFireProcess P ξ θ Δ)
    (hev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ firstHitStopEvent ξ θ Δ n) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) (θ ω) (Δ ω) < ⊤ := by
  filter_upwards [ae_forall_strictMono_and_tendsto_siteFireTime hff, hev] with ω hburn hfin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
  obtain ⟨k₀, hcnt₀, hreach₀⟩ := (hburn N).1 0
  have hprop : ∀ m : ℕ, siteFireCount (ξ ω) (θ ω) (Δ ω) (N + m) k₀ = 0 ∧
      fireReaches (ξ ω) (θ ω) (Δ ω) (N + m) k₀ := fun m ↦ by
    induction m with
    | zero => simpa using ⟨hcnt₀, hreach₀⟩
    | succ m ih =>
      have hstep : siteFireCount (ξ ω) (θ ω) (Δ ω) (N + m + 1) k₀ = 0 ∧
          fireReaches (ξ ω) (θ ω) (Δ ω) (N + m + 1) k₀ :=
        ⟨siteFireCount_succ_eq_zero_of_eq_zero ih.1, by_contra fun hnr ↦
          hN (N + m) (Nat.le_add_right N m)
            ((mem_firstHitStopEvent_iff ξ θ Δ (N + m) ω).mpr ⟨k₀, ih.1, ih.2, hnr⟩)⟩
      simpa [Nat.add_assoc] using hstep
  refine lt_top_iff_ne_top.mpr fun htop ↦
    (firstInfFire_eq_top_iff (ξ ω) (θ ω) (Δ ω)).mp htop k₀
      ((fireReach_eq_top_iff (ξ ω) (θ ω) (Δ ω) k₀).mpr fun x ↦ ?_)
  by_cases hx : x ≤ N
  · exact fireReaches_mono_left hx hreach₀
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_ge hx)] using (hprop (x - N)).2

private lemma ae_eventually_notMem_of_eventually_measure_le_ofReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {g : ℕ → ℝ} {N₁ : ℕ}
    (hg_nn : ∀ n ≥ N₁, 0 ≤ g n) (hg_sum : Summable g)
    (hle : ∀ n ≥ N₁, P (A n) ≤ ENNReal.ofReal (g n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ A n := by
  let g' : ℕ → ℝ := fun n ↦ if n < N₁ then 1 else g n
  have hg'_nn : ∀ n, 0 ≤ g' n := fun n ↦ by
    dsimp only [g']; split_ifs with h; exacts [zero_le_one, hg_nn n (not_lt.mp h)]
  have hg'_sum : Summable g' := (summable_nat_add_iff N₁).mp
    (((summable_nat_add_iff N₁).mpr hg_sum).congr fun _ ↦
      (ite_eq_right_iff.mpr fun h ↦ by omega).symm)
  have hA_le : ∀ n, P (A n) ≤ ENNReal.ofReal (g' n) := fun n ↦ by
    dsimp only [g']; split_ifs with h
    · exact ENNReal.ofReal_one.symm ▸ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    · exact hle n (not_lt.mp h)
  exact ae_eventually_notMem (ne_top_of_le_ne_top (@ENNReal.ofReal_ne_top (∑' n, g' n))
    ((ENNReal.ofReal_tsum_of_nonneg hg'_nn hg'_sum).symm ▸ tsum_le_tsum hA_le))

private lemma exp_neg_mul_log_eq_one_div_rpow {b : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(b * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ b := by
  rw [Real.exp_neg, mul_comm b, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)), one_div]

private lemma measure_firstHitStopEvent_inter_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ)
    {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    P (firstHitStopEvent ξ 0 Δ n ∩ {ω | b * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0}) ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ b) := by
  have := hff.isProbabilityMeasure
  have hsub : firstHitStopEvent ξ 0 Δ n ∩
        {ω | b * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0} ⊆
      {ω | b * Real.log (n : ℝ) ≤ ξ ω (n + 1) 0} ∪ {ω | ¬ 0 ≤ Δ ω n 0} := by
    intro ω ⟨hmem, hge⟩
    obtain ⟨k, hc, hr, hnr⟩ := (mem_firstHitStopEvent_iff ξ 0 Δ n ω).mp hmem
    simp only [Pi.zero_apply] at hc hr hnr
    change b * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0 at hge
    by_cases hΔ0 : 0 ≤ Δ ω n 0
    · have hgt := not_le.mp
        ((fireReaches_succ_zero_theta_iff_of_siteFireCount_eq_zero hc hr).not.mp hnr)
      have harr := siteFireTime_eq_fireArrivalTime hc hr
      exact Or.inl (show b * Real.log (n : ℝ) ≤ ξ ω (n + 1) 0 by linarith)
    · exact Or.inr hΔ0
  have htail : P {ω | b * Real.log (n : ℝ) ≤ ξ ω (n + 1) 0} =
      ENNReal.ofReal (1 / (n : ℝ) ^ b) := by
    rw [← ofReal_measureReal (measure_ne_top P _),
      measureReal_ge_of_hasLaw_expMeasure_one (hff.hasLaw_xi (n + 1) 0)
        (mul_nonneg hb (Real.log_nonneg (by exact_mod_cast hn))),
      exp_neg_mul_log_eq_one_div_rpow hn]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
    (by rw [htail, ae_iff.mp (hff.ae_delta_nonneg n 0), add_zero])

/-- **Supercritical asymptotic pointwise lower bound (`1 < c`, weak inequality)**: if
`c / x ≤ Δ ω x i` a.s. for all `i` and all sufficiently large `x`, then almost surely an infinite
fire occurs (`firstInfFire < ⊤`). -/
theorem ae_firstInfFire_lt_top_of_eventually_div_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c : ℝ}
    (hc : 1 < c) (hΔ : ∀ᶠ x : ℕ in atTop, ∀ i : ℕ, ∀ᵐ ω ∂P, c / (x : ℝ) ≤ Δ ω x i) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) < ⊤ := by
  have := hff.isProbabilityMeasure
  set δ : ℝ := (c - 1) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hΔ
  set x₀ : ℕ := max N₀ 1
  have hx₀_ge : 1 ≤ x₀ := le_max_right N₀ 1
  have hae_low : ∀ᵐ ω ∂P, (∀ x i : ℕ, 0 < ξ ω x i) ∧ (∀ x i : ℕ, 0 ≤ Δ ω x i) ∧
      (∀ x ≥ x₀, ∀ i : ℕ, c / (x : ℝ) ≤ Δ ω x i) := by
    filter_upwards [ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ hff.ae_xi_pos x i,
      ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ hff.ae_delta_nonneg x i,
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦
        hN₀ (x₀ + m) ((le_max_left N₀ 1).trans (Nat.le_add_right x₀ m)) i] with ω hξω hΔω hlowω
    exact ⟨hξω, hΔω, fun x hx i ↦ by simpa [Nat.add_sub_of_le hx] using hlowω (x - x₀) i⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop x₀).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (c * Real.log (x₀ : ℝ) / δ)))
  refine ae_firstInfFire_lt_top_of_ae_eventually_notMem_firstHitStopEvent hff.toIsForestFireProcess
    (ae_eventually_notMem_of_eventually_measure_le_ofReal (N₁ := max N₁ 1)
      (g := fun n ↦ 1 / (n : ℝ) ^ (c - δ)) (fun _ _ ↦ by positivity)
      (Real.summable_one_div_nat_rpow.mpr (by dsimp only [δ]; linarith)) fun n hn ↦ ?_)
  obtain ⟨hn_x₀, hn_log⟩ := hN₁ n ((le_max_left N₁ 1).trans hn)
  dsimp only [Function.comp_apply] at hn_log
  have hsub : firstHitStopEvent ξ 0 Δ n ⊆
      (firstHitStopEvent ξ 0 Δ n ∩
        {ω | (c - δ) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0}) ∪
      {ω | ¬ ((∀ x i : ℕ, 0 < ξ ω x i) ∧ (∀ x i : ℕ, 0 ≤ Δ ω x i) ∧
        (∀ x ≥ x₀, ∀ i : ℕ, c / (x : ℝ) ≤ Δ ω x i))} := fun ω hA ↦ by
    by_cases hg : (∀ x i : ℕ, 0 < ξ ω x i) ∧ (∀ x i : ℕ, 0 ≤ Δ ω x i) ∧
        (∀ x ≥ x₀, ∀ i : ℕ, c / (x : ℝ) ≤ Δ ω x i)
    · refine Or.inl ⟨hA, ?_⟩
      obtain ⟨k, hc_k, hr_k, _⟩ := (mem_firstHitStopEvent_iff ξ 0 Δ n ω).mp hA
      simp only [Pi.zero_apply] at hc_k hr_k
      change (c - δ) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0
      rw [siteFireTime_eq_fireArrivalTime hc_k hr_k,
        fireArrivalTime_zero_theta_eq_originFireTime_add_sum hr_k,
        ← Finset.sum_range_add_sum_Ico _ hn_x₀]
      have horig_nn := (originFireTime_pos (θ := 0) (hg.1 0) (fun _ ↦ le_rfl) k).le
      have hpre_nn : 0 ≤ ∑ x ∈ Finset.range x₀, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) :=
        Finset.sum_nonneg fun x _ ↦ hg.2.1 x _
      have htail_ge : c * Real.log ((n : ℝ) / (x₀ : ℝ)) ≤
          ∑ x ∈ Finset.Ico x₀ n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) :=
        (mul_le_mul_of_nonneg_left (log_div_le_sum_Ico_one_div hx₀_ge hn_x₀) (by linarith)).trans
          (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x hx ↦
            (by ring : c * (1 / (x : ℝ)) = c / (x : ℝ)) ▸ hg.2.2 x (Finset.mem_Ico.mp hx).1 _)
      rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne'
        (Nat.cast_pos.mpr (by omega : 0 < x₀)).ne'] at htail_ge
      linarith [(div_le_iff₀ hδ_pos).mp hn_log]
    · exact Or.inr hg
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (by rw [ae_iff.mp hae_low, add_zero]
        exact measure_firstHitStopEvent_inter_ge_le hff ((le_max_right N₁ 1).trans hn)
          (by dsimp only [δ]; linarith))

/-- **Supercritical asymptotic pointwise lower bound (`1 < c`, strict inequality)**: if
`c / x < Δ ω x i` a.s. for all `i` and all sufficiently large `x`, then almost surely an infinite
fire occurs (`firstInfFire < ⊤`). -/
theorem ae_firstInfFire_lt_top_of_eventually_div_lt_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ) {c : ℝ}
    (hc : 1 < c) (hΔ : ∀ᶠ x : ℕ in atTop, ∀ i : ℕ, ∀ᵐ ω ∂P, c / (x : ℝ) < Δ ω x i) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) < ⊤ :=
  ae_firstInfFire_lt_top_of_eventually_div_le_delta hff hc
    (hΔ.mono fun _ hx i ↦ (hx i).mono fun _ hω ↦ hω.le)

/-! ### 3. Genuine-Carrier Counterexample and Repaired Supercritical Expectation Theorem -/

/-- Canonical instant-burning (`θ = 0`) independent forest fire witness on
`(ForestFireSample, forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) μΔ)` for any probability law
family `μΔ` supported on `[0, ∞)`. -/
theorem isIndepForestFire_forestFireMeasure_zero_theta
    (μΔ : ℕ → ℕ → Measure ℝ) [∀ x i, IsProbabilityMeasure (μΔ x i)]
    (hΔ : ∀ x i, ∀ᵐ t ∂(μΔ x i), 0 ≤ t) :
    IsIndepForestFire (forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) μΔ)
      sampleXi 0 sampleDelta := by
  let P₀ : Measure ForestFireSample := forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) μΔ
  let μ₁ : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun (_ : ℕ × ℕ) ↦ expMeasure 1
  let μ₂ : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun (_ : ℕ × ℕ) ↦ Measure.dirac (0 : ℝ)
  let μ₃ : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun p : ℕ × ℕ ↦ μΔ p.1 p.2
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hP₀_eq : P₀ = μ₁.prod (μ₂.prod μ₃) := forestFireMeasure_def 1 _ μΔ
  have h_xi_eq : ∀ x i, (fun ω : ForestFireSample ↦ sampleXi ω x i) =
      (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) ∘ Prod.fst := fun x i ↦ by ext ω; exact sampleXi_apply ω x i
  have h_de_eq : ∀ x i, (fun ω : ForestFireSample ↦ sampleDelta ω x i) =
      (fun f : ℕ × ℕ → ℝ ↦ f (x, i)) ∘ (Prod.snd ∘ Prod.snd) := fun x i ↦ by
    ext ω; exact sampleDelta_apply ω x i
  have h_xi_meas : ∀ x i, Measurable fun ω : ForestFireSample ↦ sampleXi ω x i := fun x i ↦ by
    rw [h_xi_eq x i]; exact (measurable_pi_apply (x, i)).comp measurable_fst
  have h_de_meas : ∀ x i, Measurable fun ω : ForestFireSample ↦ sampleDelta ω x i := fun x i ↦ by
    rw [h_de_eq x i]; exact (measurable_pi_apply (x, i)).comp (measurable_snd.comp measurable_snd)
  have h_map1 : P₀.map Prod.fst = μ₁ := by
    rw [hP₀_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have h_map3 : P₀.map (Prod.snd ∘ Prod.snd) = μ₃ := by
    rw [hP₀_eq, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hlaw_xi : ∀ x i, HasLaw (fun ω ↦ sampleXi ω x i) (expMeasure 1) P₀ := fun x i ↦
    ⟨(h_xi_meas x i).aemeasurable, by
      rw [h_xi_eq x i, ← Measure.map_map (measurable_pi_apply (x, i)) measurable_fst, h_map1,
        Measure.infinitePi_map_eval]⟩
  have hΔ_nn : ∀ x i, ∀ᵐ ω ∂P₀, 0 ≤ sampleDelta ω x i := fun x i ↦
    ae_of_ae_map (h_de_meas x i).aemeasurable
      (by rw [(hasLaw_sampleDelta_forestFireMeasure one_pos _ μΔ x i).map_eq]; exact hΔ x i)
  let θ₀ : ForestFireSample → ℕ → ℕ → ℝ := 0
  have hind : iIndepFun (driverCoord sampleXi θ₀ sampleDelta) P₀ := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases hbad : ∃ p ∈ S, p.1 = 1 ∧ (0 : ℝ) ∉ sets p
    · obtain ⟨p₀, hp_mem, hp_tag, hp_zero⟩ := hbad
      have hempty : driverCoord sampleXi θ₀ sampleDelta p₀ ⁻¹' sets p₀ = ∅ := by
        rcases p₀ with ⟨c, x, i⟩; dsimp only at hp_tag; subst hp_tag; ext ω; simp [θ₀, hp_zero]
      have hlhs : P₀ (⋂ p ∈ S, driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p) = 0 :=
        measure_mono_null ((Set.biInter_subset_of_mem hp_mem).trans_eq hempty) measure_empty
      have hrhs : (∏ p ∈ S, P₀ (driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p)) = 0 :=
        Finset.prod_eq_zero hp_mem (by rw [hempty, measure_empty])
      rw [hlhs, hrhs]
    · push Not at hbad
      have : IsProbabilityMeasure P₀ := by rw [hP₀_eq]; infer_instance
      let emb (c : Fin 3) : ℕ × ℕ ↪ Fin 3 × ℕ × ℕ :=
        ⟨fun q ↦ (c, q), fun _ _ h ↦ by simpa using h⟩
      let T (c : Fin 3) : Finset (ℕ × ℕ) := S.preimage (emb c) (emb c).injective.injOn
      have hdisj (a b : Fin 3) (hab : a ≠ b) : Disjoint ((T a).map (emb a)) ((T b).map (emb b)) :=
        Finset.disjoint_left.mpr fun _ ha hb ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hb
          exact hab (Prod.mk.inj heq).1.symm
      have hS_eq : S = (T 0).map (emb 0) ∪ ((T 1).map (emb 1) ∪ (T 2).map (emb 2)) := by
        ext ⟨⟨c, hc⟩, x, i⟩
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, T]
        refine ⟨fun hmem ↦ ?_, ?_⟩
        · rcases c with _ | _ | _
          · exact Or.inl ⟨(x, i), hmem, rfl⟩
          · exact Or.inr (Or.inl ⟨(x, i), hmem, rfl⟩)
          · rw [show (⟨_ + 2, hc⟩ : Fin 3) = 2 by ext; simp; omega] at hmem ⊢
            exact Or.inr (Or.inr ⟨(x, i), hmem, rfl⟩)
        · rintro (⟨_, hq, heq⟩ | ⟨_, hq, heq⟩ | ⟨_, hq, heq⟩) <;> rwa [← heq]
      let A₀ : Set (ℕ × ℕ → ℝ) := ⋂ q ∈ T 0, (fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (0, q)
      let A₂ : Set (ℕ × ℕ → ℝ) := ⋂ q ∈ T 2, (fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (2, q)
      have hInter_eq : (⋂ p ∈ S, driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p) =
          A₀ ×ˢ (Set.univ ×ˢ A₂) := by
        ext ⟨ω₁, ω₂₁, ω₂₂⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
          A₀, A₂, T, Finset.mem_preimage, emb]
        refine ⟨fun h ↦ ⟨fun ⟨x, i⟩ hq ↦ ?_, fun ⟨x, i⟩ hq ↦ ?_⟩, ?_⟩
        · have h0 := h (0, x, i) hq; rwa [driverCoord_zero, sampleXi_apply] at h0
        · have h2 := h (2, x, i) hq; rwa [driverCoord_two, sampleDelta_apply] at h2
        · rintro ⟨h₀, h₂⟩ ⟨⟨c, hc⟩, x, i⟩ hpS
          rcases c with _ | _ | _
          · rw [show (⟨0, hc⟩ : Fin 3) = 0 from rfl] at hpS ⊢
            rw [driverCoord_zero, sampleXi_apply]; exact h₀ (x, i) hpS
          · rw [show (⟨0 + 1, hc⟩ : Fin 3) = 1 from rfl] at hpS ⊢
            rw [driverCoord_one]; exact hbad (1, x, i) hpS rfl
          · rw [show (⟨_ + 2, hc⟩ : Fin 3) = 2 by ext; simp; omega] at hpS ⊢
            rw [driverCoord_two, sampleDelta_apply]; exact h₂ (x, i) hpS
      have hμ₁_prod : μ₁ A₀ = ∏ q ∈ T 0, μ₁ ((fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (0, q)) :=
        (iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ expMeasure 1) (X := fun _ x ↦ x)
          (fun _ ↦ measurable_id)).measure_inter_preimage_eq_mul (T 0)
          fun q hq ↦ hsets (0, q) (Finset.mem_preimage.mp hq)
      have hμ₃_prod : μ₃ A₂ = ∏ q ∈ T 2, μ₃ ((fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (2, q)) :=
        (iIndepFun_infinitePi (P := fun p : ℕ × ℕ ↦ μΔ p.1 p.2) (X := fun _ x ↦ x)
          (fun _ ↦ measurable_id)).measure_inter_preimage_eq_mul (T 2)
          fun q hq ↦ hsets (2, q) (Finset.mem_preimage.mp hq)
      have hprod₁ : (∏ p ∈ (T 1).map (emb 1),
          P₀ (driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p)) = 1 := by
        rw [Finset.prod_map]; refine Finset.prod_eq_one fun ⟨x, i⟩ hq ↦ ?_
        have h0 := hbad (1, x, i) (Finset.mem_preimage.mp hq) rfl
        have huniv : driverCoord sampleXi θ₀ sampleDelta (emb 1 (x, i)) ⁻¹'
            sets (emb 1 (x, i)) = Set.univ := by
          ext ω
          change driverCoord sampleXi θ₀ sampleDelta (1, x, i) ω ∈ sets (1, x, i) ↔ True
          rw [driverCoord_one]; exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
        rw [huniv, measure_univ]
      have hprod₀ : (∏ p ∈ (T 0).map (emb 0),
          P₀ (driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p)) =
          ∏ q ∈ T 0, μ₁ ((fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (0, q)) := by
        rw [Finset.prod_map]; refine Finset.prod_congr rfl fun ⟨x, i⟩ hq ↦ ?_
        rw [← h_map1, Measure.map_apply measurable_fst
          ((hsets (0, x, i) (Finset.mem_preimage.mp hq)).preimage (measurable_pi_apply (x, i)))]
        congr 1; ext ω
        change driverCoord sampleXi θ₀ sampleDelta (0, x, i) ω ∈ sets (0, x, i) ↔
          ω.1 (x, i) ∈ sets (0, x, i)
        rw [driverCoord_zero, sampleXi_apply]
      have hprod₂ : (∏ p ∈ (T 2).map (emb 2),
          P₀ (driverCoord sampleXi θ₀ sampleDelta p ⁻¹' sets p)) =
          ∏ q ∈ T 2, μ₃ ((fun f : ℕ × ℕ → ℝ ↦ f q) ⁻¹' sets (2, q)) := by
        rw [Finset.prod_map]; refine Finset.prod_congr rfl fun ⟨x, i⟩ hq ↦ ?_
        rw [← h_map3, Measure.map_apply (measurable_snd.comp measurable_snd)
          ((hsets (2, x, i) (Finset.mem_preimage.mp hq)).preimage (measurable_pi_apply (x, i)))]
        congr 1; ext ω
        change driverCoord sampleXi θ₀ sampleDelta (2, x, i) ω ∈ sets (2, x, i) ↔
          ω.2.2 (x, i) ∈ sets (2, x, i)
        rw [driverCoord_two, sampleDelta_apply]
      conv_rhs =>
        rw [hS_eq, Finset.prod_union (Finset.disjoint_union_right.mpr
          ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide)⟩),
          Finset.prod_union (hdisj 1 2 (by decide)), hprod₀, hprod₁, hprod₂, one_mul]
      rw [hInter_eq, hP₀_eq, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
        hμ₁_prod, hμ₃_prod]
  exact isIndepForestFire_of_iIndepFun h_xi_meas (fun _ _ ↦ measurable_const) h_de_meas
    hind hlaw_xi (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hΔ_nn

/-- **Genuine-carrier counterexample to the unamended almost-sure tail hypothesis**: on
`ForestFireSample` under `forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun x _ ↦
inhomogCounterLaw x)` with `(sampleXi, 0, sampleDelta)`, all standing independence and
i.i.d.-per-site assumptions hold, every delay is integrable with supercritical mean
`x * E[Δ_x] → 2 > 1`, and almost surely `|Δ_x| * √x → 0` as `x → ∞`, yet almost surely NO infinite
fire occurs (`firstInfFire = ⊤`). -/
theorem inhomog_part_d_counterexample :
    let P_ce : Measure ForestFireSample :=
      forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun x _ ↦ inhomogCounterLaw x)
    IsIndepForestFire P_ce sampleXi 0 sampleDelta ∧
      (∀ x i : ℕ, IdentDistrib (fun ω ↦ sampleDelta ω x i)
        (fun ω ↦ sampleDelta ω x 0) P_ce P_ce) ∧
      (∀ x : ℕ, Integrable (fun ω ↦ sampleDelta ω x 0) P_ce) ∧
      Tendsto (fun x : ℕ ↦ (x : ℝ) * ∫ ω, sampleDelta ω x 0 ∂P_ce) atTop (𝓝 2) ∧
      (∀ i : ℕ, ∀ᵐ ω ∂P_ce,
        Tendsto (fun x : ℕ ↦ |sampleDelta ω x i| * Real.sqrt (x : ℝ)) atTop (𝓝 0)) ∧
      ((∀ᵐ ω ∂P_ce, firstInfFire (sampleXi ω) 0 (sampleDelta ω) = ⊤) ∧
        ¬ (∀ᵐ ω ∂P_ce, firstInfFire (sampleXi ω) 0 (sampleDelta ω) < ⊤)) := by
  let P_ce : Measure ForestFireSample :=
    forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun x _ ↦ inhomogCounterLaw x)
  have hff : IsIndepForestFire P_ce sampleXi 0 sampleDelta :=
    isIndepForestFire_forestFireMeasure_zero_theta (fun x _ ↦ inhomogCounterLaw x)
      (fun x _ ↦ ae_nonneg_inhomogCounterLaw x)
  have hlaw : ∀ x i : ℕ, HasLaw (fun ω ↦ sampleDelta ω x i) (inhomogCounterLaw x) P_ce :=
    fun x i ↦ hasLaw_sampleDelta_forestFireMeasure one_pos _ (fun y _ ↦ inhomogCounterLaw y) x i
  have htop : ∀ᵐ ω ∂P_ce, firstInfFire (sampleXi ω) 0 (sampleDelta ω) = ⊤ := by
    refine ae_firstInfFire_eq_top_of_ae_tail_sum_bound hff (c := 0) zero_le_one
      fun x₀ _ ↦ ?_
    filter_upwards [ae_eventually_eq_zero_of_hasLaw_inhomogCounterLaw (fun x ↦ hlaw x 0)]
      with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine ⟨∑ y ∈ Finset.range N, |sampleDelta ω y 0|, fun m ↦ ?_⟩
    rw [zero_mul, add_zero, sum_range_shift_eq_sum_Ico (fun y ↦ sampleDelta ω y 0)]
    refine (Finset.sum_le_sum fun y _ ↦
      show sampleDelta ω y 0 ≤ if y < N then |sampleDelta ω y 0| else 0 by
        split_ifs with hlt; exacts [le_abs_self _, by rw [hN y (not_lt.mp hlt)]]).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2) fun _ _ _ ↦ abs_nonneg _
  refine ⟨hff, fun x i ↦ ⟨(hlaw x i).aemeasurable, (hlaw x 0).aemeasurable,
      by rw [(hlaw x i).map_eq, (hlaw x 0).map_eq]⟩,
    fun x ↦ (hlaw x 0).integrable (integrable_id_inhomogCounterLaw x),
    tendsto_mul_integral_id_inhomogCounterLaw.congr (fun x ↦ by rw [(hlaw x 0).integral_eq]),
    fun i ↦ ae_tendsto_abs_mul_sqrt_zero_of_hasLaw_inhomogCounterLaw (fun x ↦ hlaw x i),
    htop, fun hlt ↦ ?_⟩
  have : IsProbabilityMeasure P_ce := hff.isProbabilityMeasure
  obtain ⟨_, h1, h2⟩ := (htop.and hlt).exists
  exact lt_irrefl (⊤ : ℕ∞) (h1 ▸ h2)

private lemma measurableSet_preHitProfile {α : Type*} [MeasurableSpace α]
    {ξ Δ : α → ℕ → ℕ → ℝ} (hξ : ∀ x i, Measurable fun a ↦ ξ a x i)
    (hΔ : ∀ x i, Measurable fun a ↦ Δ a x i) (n k : ℕ) (idx : Fin n → Fin (k + 1)) :
    MeasurableSet {a | (∀ r < k, ¬ fireReaches (ξ a) 0 (Δ a) n r) ∧
      ∀ x : Fin n, siteFireCount (ξ a) 0 (Δ a) x.1 k = (idx x).1} := by
  let θ₀ : α → ℕ → ℕ → ℝ := 0
  have hθ : ∀ x i, Measurable fun a ↦ θ₀ a x i := fun _ _ ↦ measurable_const
  have h1 : MeasurableSet {a | ∀ r < k, ¬ fireReaches (ξ a) 0 (Δ a) n r} := by
    rw [show {a | ∀ r < k, ¬ fireReaches (ξ a) 0 (Δ a) n r} =
      ⋂ r ∈ Finset.range k, {a | fireReaches (ξ a) (θ₀ a) (Δ a) n r}ᶜ by ext; simp [θ₀]]
    exact Finset.measurableSet_biInter _ fun r _ ↦ (measurableSet_fireReaches hξ hθ hΔ n r).compl
  have h2 : MeasurableSet {a | ∀ x : Fin n, siteFireCount (ξ a) 0 (Δ a) x.1 k = (idx x).1} := by
    rw [show {a | ∀ x : Fin n, siteFireCount (ξ a) 0 (Δ a) x.1 k = (idx x).1} =
      ⋂ x : Fin n, {a | siteFireCount (ξ a) (θ₀ a) (Δ a) x.1 k = (idx x).1} by ext; simp [θ₀]]
    exact MeasurableSet.iInter fun x ↦
      measurableSet_eq_fun (measurable_siteFireCount hξ hθ hΔ x.1 k) measurable_const
  exact h1.inter h2

/-- **Positive-association / Bayes inequality for first-arrival delay sums**: for any `n k : ℕ`,
threshold `b : ℝ`, and upper bound `p : ℝ` on the lower-tail probabilities
`P.real {ω | ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ b}` across all count profiles
`idx : Fin n → Fin (k + 1)`, the joint probability that `k` is the first origin fire reaching site
`n` and its experienced spreading delays across `0, …, n - 1` sum to at most `b` satisfies
`P.real {siteFireCount n k = 0 ∧ fireReaches n k ∧ ∑_{x < n} Δ x (siteFireCount x k) ≤ b} ≤`
`P.real {siteFireCount n k = 0 ∧ fireReaches n k} * p`. -/
theorem measureReal_firstHit_inter_sum_delta_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsIndepForestFire P ξ 0 Δ)
    (n k : ℕ) (b p : ℝ)
    (hp : ∀ idx : Fin n → Fin (k + 1),
      P.real {ω | ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ b} ≤ p) :
    P.real {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k ∧
        ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b} ≤
      P.real {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k} * p := by
  have := hff.isProbabilityMeasure
  let θ₀ : Ω → ℕ → ℕ → ℝ := 0
  let cell : (Fin n → Fin (k + 1)) → Set Ω := fun idx ↦
    {ω | ((∀ r < k, ¬ fireReaches (ξ ω) 0 (Δ ω) n r) ∧
      ∀ x : Fin n, siteFireCount (ξ ω) 0 (Δ ω) x.1 k = (idx x).1) ∧
      fireReaches (ξ ω) 0 (Δ ω) n k}
  have hcell_meas : ∀ idx, MeasurableSet (cell idx) := fun idx ↦
    (measurableSet_preHitProfile hff.measurable_xi hff.measurable_delta n k idx).inter
      (measurableSet_fireReaches hff.measurable_xi hff.measurable_theta hff.measurable_delta n k)
  have hG_meas : MeasurableSet
      {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b} := by
    have heval : Measurable fun q : (ℕ → ℝ) × ℕ ↦ q.1 q.2 :=
      measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
    refine measurableSet_le (Finset.measurable_sum _ fun x _ ↦ ?_) measurable_const
    exact heval.comp ((measurable_pi_iff.mpr fun i ↦ hff.measurable_delta x i).prodMk
      (measurable_siteFireCount hff.measurable_xi hff.measurable_theta hff.measurable_delta x k))
  have hcell_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Fin (k + 1)))) cell :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (funext fun x ↦ Fin.ext ((h₁.1.2 x).symm.trans (h₂.1.2 x)))
  have hcell_union : (⋃ idx ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))), cell idx) =
      {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k} := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_ofPred_eq, cell,
      siteFireCount_eq_zero_iff_forall_lt]
    exact ⟨fun ⟨_, ⟨hnone, _⟩, hr⟩ ↦ ⟨hnone, hr⟩, fun ⟨hnone, hr⟩ ↦
      ⟨fun x ↦ ⟨_, Nat.lt_succ_of_le (siteFireCount_le_self _ _ _ x.1 k)⟩, ⟨hnone, fun _ ↦ rfl⟩,
        hr⟩⟩
  have hidx_bound : ∀ idx : Fin n → Fin (k + 1),
      P.real (cell idx ∩
        {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b}) ≤
      P.real (cell idx) * p := fun idx ↦ by
    let S_V : Set (Fin 3 × ℕ × ℕ) :=
      {q | (q.1 = 0 ∧ q.2.1 ≤ n) ∨ (q.1 = 2 ∧ ∃ h : q.2.1 < n, q.2.2 < (idx ⟨q.2.1, h⟩).1)}
    let S_U : Set (Fin 3 × ℕ × ℕ) := {q | ∃ x : Fin n, q = (2, x.1, (idx x).1)}
    have hdisj_VU : Disjoint S_V S_U := by
      refine Set.disjoint_left.mpr ?_
      rintro q hV ⟨x, rfl⟩
      rcases hV with ⟨h0, _⟩ | ⟨_, hlt, hidx⟩
      · simp at h0
      · exact Nat.lt_irrefl _ ((show (⟨x.1, hlt⟩ : Fin n) = x from Fin.ext rfl) ▸ hidx)
    let V : Ω → (S_V → ℝ) := fun ω q ↦ driverCoord ξ θ₀ Δ q.1 ω
    let U : Ω → (Fin n → ℝ) := fun ω x ↦ Δ ω x.1 (idx x).1
    have hV_meas : Measurable V := measurable_pi_iff.mpr fun q ↦ hff.measurable_driverCoord q.1
    have hU_meas : Measurable U :=
      measurable_pi_iff.mpr fun x ↦ hff.measurable_delta x.1 (idx x).1
    have hind_VU : IndepFun V U P := by
      let projU : (S_U → ℝ) → (Fin n → ℝ) :=
        fun w x ↦ w (⟨(2, x.1, (idx x).1), ⟨x, rfl⟩⟩ : S_U)
      have hU_eq : U = projU ∘ (fun ω (q : S_U) ↦ driverCoord ξ θ₀ Δ q.1 ω) := by
        ext ω x; simp [U, projU, θ₀]
      rw [hU_eq]
      exact (indepFun_driverCoord_set hff S_V S_U hdisj_VU).comp
        measurable_id (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    let ξ_rec : (S_V → ℝ) → ℕ → ℕ → ℝ := fun v y j ↦
      if hy : y ≤ n then v ⟨(0, y, j), Or.inl ⟨rfl, hy⟩⟩ else 0
    let Δ_rec : (S_V → ℝ) → (Fin n → ℝ) → ℕ → ℕ → ℝ := fun v u y j ↦
      if hy : y < n then
        if hj : j < (idx ⟨y, hy⟩).1 then v ⟨(2, y, j), Or.inr ⟨rfl, hy, hj⟩⟩
        else if j = (idx ⟨y, hy⟩).1 then u ⟨y, hy⟩ else 0
      else 0
    have hξ_rec_meas : ∀ y j, Measurable fun v : S_V → ℝ ↦ ξ_rec v y j := fun y j ↦ by
      by_cases hy : y ≤ n
      · rw [show (fun v : S_V → ℝ ↦ ξ_rec v y j) = fun v ↦ v ⟨(0, y, j), Or.inl ⟨rfl, hy⟩⟩
          by ext; simp [ξ_rec, hy]]; exact measurable_pi_apply _
      · rw [show (fun v : S_V → ℝ ↦ ξ_rec v y j) = fun _ ↦ 0 by ext; simp [ξ_rec, hy]]
        exact measurable_const
    have hΔ_rec_meas : ∀ y j,
        Measurable fun z : (S_V → ℝ) × (Fin n → ℝ) ↦ Δ_rec z.1 z.2 y j := fun y j ↦ by
      by_cases hy : y < n
      · by_cases hj : j < (idx ⟨y, hy⟩).1
        · rw [show (fun z : (S_V → ℝ) × (Fin n → ℝ) ↦ Δ_rec z.1 z.2 y j) =
            fun z ↦ z.1 ⟨(2, y, j), Or.inr ⟨rfl, hy, hj⟩⟩ by ext; simp [Δ_rec, hy, hj]]
          exact (measurable_pi_apply _).comp measurable_fst
        · by_cases hjeq : j = (idx ⟨y, hy⟩).1
          · rw [show (fun z : (S_V → ℝ) × (Fin n → ℝ) ↦ Δ_rec z.1 z.2 y j) =
              fun z ↦ z.2 ⟨y, hy⟩ by ext; simp [Δ_rec, hy, hjeq]]
            exact (measurable_pi_apply _).comp measurable_snd
          · rw [show (fun z : (S_V → ℝ) × (Fin n → ℝ) ↦ Δ_rec z.1 z.2 y j) =
              fun _ ↦ 0 by ext; simp [Δ_rec, hy, hj, hjeq]]; exact measurable_const
      · rw [show (fun z : (S_V → ℝ) × (Fin n → ℝ) ↦ Δ_rec z.1 z.2 y j) =
          fun _ ↦ 0 by ext; simp [Δ_rec, hy]]; exact measurable_const
    let B_V : Set (S_V → ℝ) := {v | (∀ r < k, ¬ fireReaches (ξ_rec v) 0 (Δ_rec v 0) n r) ∧
      ∀ x : Fin n, siteFireCount (ξ_rec v) 0 (Δ_rec v 0) x.1 k = (idx x).1}
    have hBV_meas : MeasurableSet B_V := measurableSet_preHitProfile hξ_rec_meas
      (fun y j ↦ (hΔ_rec_meas y j).comp (measurable_id.prodMk measurable_const)) n k idx
    let R_joint : Set ((S_V → ℝ) × (Fin n → ℝ)) :=
      {z | fireReaches (ξ_rec z.1) ((0 : ((S_V → ℝ) × (Fin n → ℝ)) → ℕ → ℕ → ℝ) z)
        (Δ_rec z.1 z.2) n k}
    have hR_joint_meas : MeasurableSet R_joint :=
      measurableSet_fireReaches (fun y j ↦ (hξ_rec_meas y j).comp measurable_fst)
        (fun _ _ ↦ measurable_const) hΔ_rec_meas n k
    let A_slice : (S_V → ℝ) → Set (Fin n → ℝ) := fun v ↦ Prod.mk v ⁻¹' R_joint
    let D_set : Set (Fin n → ℝ) := {u | ∑ x : Fin n, u x ≤ b}
    have hD_meas : MeasurableSet D_set :=
      measurableSet_le (Finset.measurable_sum _ fun x _ ↦ measurable_pi_apply x) measurable_const
    have h_swap_lt : ∀ (v : S_V → ℝ) (D₁ D₂ : ℕ → ℕ → ℝ),
        (∀ x : Fin n, siteFireCount (ξ_rec v) 0 D₁ x.1 k = (idx x).1) →
        (∀ (y : ℕ) (hy : y < n) (r : ℕ), r < (idx ⟨y, hy⟩).1 → D₁ y r = D₂ y r) →
        ((∀ r < k, ¬ fireReaches (ξ_rec v) 0 D₁ n r) →
          ∀ r < k, ¬ fireReaches (ξ_rec v) 0 D₂ n r) ∧
        ∀ x : Fin n, siteFireCount (ξ_rec v) 0 D₂ x.1 k = (idx x).1 := by
      intro v D₁ D₂ hcnt₁ heq
      obtain ⟨hr_eq, hc_eq⟩ := fireReaches_and_arrival_congr_lt_of_theta_zero
        (ξ := ξ_rec v) (Δ₁ := D₁) (Δ₂ := D₂) (n := n) (k := k)
        fun y hy r hr ↦ heq y hy r (hcnt₁ ⟨y, hy⟩ ▸ hr)
      exact ⟨fun hnone r hr ↦ by rw [← (hr_eq n le_rfl r hr).1]; exact hnone r hr,
        fun x ↦ (hc_eq x.1 x.2.le).symm.trans (hcnt₁ x)⟩
    have h_mono_reach : ∀ (v : S_V → ℝ) (D₁ D₂ : ℕ → ℕ → ℝ),
        (∀ x : Fin n, siteFireCount (ξ_rec v) 0 D₁ x.1 k = (idx x).1) →
        (∀ (y : ℕ) (hy : y < n) (r : ℕ), r < (idx ⟨y, hy⟩).1 → D₁ y r = D₂ y r) →
        (∀ x : Fin n, D₁ x.1 (idx x).1 ≤ D₂ x.1 (idx x).1) →
        fireReaches (ξ_rec v) 0 D₁ n k → fireReaches (ξ_rec v) 0 D₂ n k := by
      intro v D₁ D₂ hcnt₁ heq hle hr₁
      exact (fireReaches_and_arrival_mono_of_theta_zero
        (fun y hy r hr ↦ heq y hy r (hcnt₁ ⟨y, hy⟩ ▸ hr))
        (fun y hy ↦ by rw [hcnt₁ ⟨y, hy⟩]; exact hle ⟨y, hy⟩) hr₁).1
    have hA_slice_up : ∀ v ∈ B_V, ∀ u₁ u₂ : Fin n → ℝ, u₁ ≤ u₂ → u₁ ∈ A_slice v →
        u₂ ∈ A_slice v := fun v hv u₁ u₂ hle hu₁ ↦
      h_mono_reach v (Δ_rec v u₁) (Δ_rec v u₂)
        ((h_swap_lt v (Δ_rec v 0) (Δ_rec v u₁) hv.2 fun y hy r hr ↦ by simp [Δ_rec, hy, hr]).2)
        (fun y hy r hr ↦ by simp [Δ_rec, hy, hr])
        (fun x ↦ by simpa [Δ_rec, x.2] using hle x) hu₁
    have hcell_eq : cell idx = (fun ω ↦ (V ω, U ω)) ⁻¹' ((Prod.fst ⁻¹' B_V) ∩ R_joint) := by
      ext ω
      have hξ_tr : truncDriver (ξ ω) n = ξ_rec (V ω) := by
        ext y j; by_cases hy : y ≤ n <;> simp [ξ_rec, V, θ₀, hy]
      have hθ_tr : truncDriver (0 : ℕ → ℕ → ℝ) n = 0 := by ext; simp
      have hX_eq : ((∀ r < k, ¬ fireReaches (ξ ω) 0 (Δ ω) n r) ∧
          ∀ x : Fin n, siteFireCount (ξ ω) 0 (Δ ω) x.1 k = (idx x).1) ↔ V ω ∈ B_V := by
        constructor
        · rintro ⟨hnone, hcnt⟩
          have hcnt_tr : ∀ x : Fin n,
              siteFireCount (ξ_rec (V ω)) 0 (truncDriver (Δ ω) n) x.1 k = (idx x).1 := fun x ↦ by
            rw [← hξ_tr, ← hθ_tr, siteFireCount_truncDriver x.2.le]; exact hcnt x
          have hnone_tr : ∀ r < k, ¬ fireReaches (ξ_rec (V ω)) 0 (truncDriver (Δ ω) n) n r :=
            fun r hr ↦ by
              rw [← hξ_tr, ← hθ_tr, fireReaches_truncDriver_iff le_rfl]; exact hnone r hr
          have hsw := h_swap_lt (V ω) (truncDriver (Δ ω) n) (Δ_rec (V ω) 0) hcnt_tr
            fun y hy r hr ↦ by simp [Δ_rec, V, θ₀, hy, hy.le, hr]
          exact ⟨hsw.1 hnone_tr, hsw.2⟩
        · intro hv
          have hsw := h_swap_lt (V ω) (Δ_rec (V ω) 0) (truncDriver (Δ ω) n) hv.2
            fun y hy r hr ↦ by simp [Δ_rec, V, θ₀, hy, hy.le, hr]
          refine ⟨fun r hr ↦ ?_, fun x ↦ ?_⟩
          · rw [← fireReaches_truncDriver_iff (x := n) le_rfl, hξ_tr, hθ_tr]
            exact hsw.1 hv.1 r hr
          · rw [← siteFireCount_truncDriver (x := n) x.2.le, hξ_tr, hθ_tr]; exact hsw.2 x
      simp only [cell, Set.mem_preimage, Set.mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hpre, hr⟩ ↦ ?_, fun ⟨hv, hr_rec⟩ ↦ ?_⟩
      · have hv := hX_eq.mp hpre
        have hcnt_tr : ∀ x : Fin n,
            siteFireCount (ξ_rec (V ω)) 0 (truncDriver (Δ ω) n) x.1 k = (idx x).1 := fun x ↦ by
          rw [← hξ_tr, ← hθ_tr, siteFireCount_truncDriver x.2.le]; exact hpre.2 x
        refine ⟨hv, h_mono_reach (V ω) (truncDriver (Δ ω) n) (Δ_rec (V ω) (U ω)) hcnt_tr
          (fun y hy r hr ↦ by simp [Δ_rec, V, θ₀, hy, hy.le, hr])
          (fun x ↦ by simp [Δ_rec, U, x.2, x.2.le]) ?_⟩
        rwa [← hξ_tr, ← hθ_tr, fireReaches_truncDriver_iff le_rfl]
      · have hpre := hX_eq.mpr hv
        have hcnt_u := (h_swap_lt (V ω) (Δ_rec (V ω) 0) (Δ_rec (V ω) (U ω)) hv.2
          fun y hy r hr ↦ by simp [Δ_rec, hy, hr]).2
        have hr_tr := h_mono_reach (V ω) (Δ_rec (V ω) (U ω)) (truncDriver (Δ ω) n) hcnt_u
          (fun y hy r hr ↦ by simp [Δ_rec, V, θ₀, hy, hy.le, hr])
          (fun x ↦ by simp [Δ_rec, U, x.2, x.2.le]) hr_rec
        rw [← hξ_tr, ← hθ_tr, fireReaches_truncDriver_iff le_rfl] at hr_tr
        exact ⟨hpre, hr_tr⟩
    have hcell_G_eq : cell idx ∩
          {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b} =
        (fun ω ↦ (V ω, U ω)) ⁻¹' (((Prod.fst ⁻¹' B_V) ∩ R_joint) ∩ (Prod.snd ⁻¹' D_set)) := by
      ext ω
      change ω ∈ cell idx ∧ _ ↔
        ω ∈ (fun ω ↦ (V ω, U ω)) ⁻¹' ((Prod.fst ⁻¹' B_V) ∩ R_joint) ∧ U ω ∈ D_set
      rw [← hcell_eq]
      refine and_congr_right fun hcω ↦ ?_
      have hsum_eq : ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) =
          ∑ x : Fin n, Δ ω x.1 (idx x).1 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hcω.1.2 x]
      change _ ≤ b ↔ ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ b
      rw [hsum_eq]
    let μ_x : Fin n → Measure ℝ := fun x ↦ P.map (fun ω ↦ Δ ω x.1 (idx x).1)
    have : ∀ x : Fin n, IsProbabilityMeasure (μ_x x) := fun x ↦
      ⟨by rw [Measure.map_apply (hff.measurable_delta x.1 (idx x).1) MeasurableSet.univ]; simp⟩
    have hmap_U : P.map U = Measure.pi μ_x := by
      have hind_coord : iIndepFun (fun (x : Fin n) ω ↦ Δ ω x.1 (idx x).1) P := by
        simpa [θ₀] using hff.iIndepFun_precomp
          (g := fun x : Fin n ↦ ((2 : Fin 3), x.1, (idx x).1))
          (fun x y h ↦ Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
      exact (iIndepFun_iff_map_fun_eq_pi_map
        (fun x ↦ (hff.measurable_delta x.1 (idx x).1).aemeasurable)).mp hind_coord
    have : IsProbabilityMeasure (P.map V) :=
      ⟨by rw [Measure.map_apply hV_meas MeasurableSet.univ]; simp⟩
    have : IsProbabilityMeasure (P.map U) :=
      ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ]; simp⟩
    have hprod_law := hind_VU.map_prod_eq_prod_map_map hV_meas.aemeasurable hU_meas.aemeasurable
    let M₂ : Set ((S_V → ℝ) × (Fin n → ℝ)) := (Prod.fst ⁻¹' B_V) ∩ R_joint
    let M₁ : Set ((S_V → ℝ) × (Fin n → ℝ)) := M₂ ∩ (Prod.snd ⁻¹' D_set)
    have hM₂_meas : MeasurableSet M₂ := (hBV_meas.preimage measurable_fst).inter hR_joint_meas
    have hM₁_meas : MeasurableSet M₁ := hM₂_meas.inter (hD_meas.preimage measurable_snd)
    have hslice_le : ∀ v : S_V → ℝ, (P.map U) (Prod.mk v ⁻¹' M₁) ≤
        (P.map U) (Prod.mk v ⁻¹' M₂) * (P.map U) D_set := fun v ↦ by
      by_cases hv : v ∈ B_V
      · rw [show Prod.mk v ⁻¹' M₁ = A_slice v ∩ D_set by ext; simp [M₁, M₂, A_slice, hv],
          show Prod.mk v ⁻¹' M₂ = A_slice v by ext; simp [M₂, A_slice, hv]]
        have hreal := hmap_U ▸ measureReal_inter_le_mul_of_monotone_antitone_pi μ_x
          (hR_joint_meas.preimage measurable_prodMk_left) hD_meas (hA_slice_up v hv)
          (fun _ _ hle hu₂ ↦ (Finset.sum_le_sum fun x _ ↦ hle x).trans hu₂)
        rw [← ofReal_measureReal (measure_ne_top (P.map U) (A_slice v ∩ D_set)),
          ← ofReal_measureReal (measure_ne_top (P.map U) (A_slice v)),
          ← ofReal_measureReal (measure_ne_top (P.map U) D_set),
          ← ENNReal.ofReal_mul measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal hreal
      · simp [show Prod.mk v ⁻¹' M₁ = ∅ by ext; simp [M₁, M₂, hv],
          show Prod.mk v ⁻¹' M₂ = ∅ by ext; simp [M₂, hv]]
    have hmeas_enn : P (cell idx ∩
          {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b}) ≤
        P (cell idx) * P (U ⁻¹' D_set) := by
      rw [hcell_G_eq, ← Measure.map_apply (hV_meas.prodMk hU_meas) hM₁_meas, hprod_law,
        hcell_eq, ← Measure.map_apply (hV_meas.prodMk hU_meas) hM₂_meas, hprod_law,
        ← Measure.map_apply hU_meas hD_meas, Measure.prod_apply hM₁_meas,
        Measure.prod_apply hM₂_meas, ← lintegral_mul_const' _ _ (measure_ne_top (P.map U) D_set)]
      exact lintegral_mono hslice_le
    refine (show P.real (cell idx ∩ _) ≤ P.real (cell idx) * P.real (U ⁻¹' D_set) from ?_).trans
      (mul_le_mul_of_nonneg_left (hp idx) measureReal_nonneg)
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))
      hmeas_enn
  have hunion_G : {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k ∧
      ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b} =
      ⋃ idx ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))),
        (cell idx ∩ {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b}) := by
    ext ω; have hcu := Set.ext_iff.mp hcell_union ω
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff,
      mem_ofPred_eq] at hcu ⊢
    exact ⟨fun ⟨hc, hr, hs⟩ ↦ let ⟨idx, h⟩ := hcu.mpr ⟨hc, hr⟩; ⟨idx, h, hs⟩,
      fun ⟨idx, h, hs⟩ ↦ let ⟨hc, hr⟩ := hcu.mp ⟨idx, h⟩; ⟨hc, hr, hs⟩⟩
  have hdisj_G : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Fin (k + 1))))
      (fun idx ↦ cell idx ∩
        {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ b}) :=
    fun _ h₁ _ h₂ hne ↦ (hcell_disj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hunion_G, measureReal_biUnion_finset hdisj_G (fun idx _ ↦ (hcell_meas idx).inter hG_meas),
    ← hcell_union, measureReal_biUnion_finset hcell_disj (fun idx _ ↦ hcell_meas idx),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun idx _ ↦ hidx_bound idx

/-- **Repaired supercritical inhomogeneous expectation theorem (`1 < c`)**: if at each site `x`
the delays `(Δ · x i)_{i : ℕ}` are identically distributed and integrable with
`x * E[Δ_x] → c > 1`, and there exist deterministic essential upper bounds `Δ_x ≤ C_x` a.s.
satisfying `C_x * √x → 0` as `x → ∞`, then almost surely an infinite fire occurs
(`firstInfFire < ⊤`). -/
theorem ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ}
    (hff : IsIndepForestFire P ξ 0 Δ) {c : ℝ} (hc : 1 < c)
    (hident : ∀ x i : ℕ, IdentDistrib (fun ω ↦ Δ ω x i) (fun ω ↦ Δ ω x 0) P P)
    (hmean : Tendsto (fun x : ℕ ↦ (x : ℝ) * ∫ ω, Δ ω x 0 ∂P) atTop (𝓝 c))
    (hbdd : ∃ C : ℕ → ℝ, Tendsto (fun x : ℕ ↦ C x * Real.sqrt (x : ℝ)) atTop (𝓝 0) ∧
      ∀ x : ℕ, ∀ᵐ ω ∂P, Δ ω x 0 ≤ C x) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) < ⊤ := by
  have := hff.isProbabilityMeasure
  obtain ⟨C, hC_tendsto, hC_ae⟩ := hbdd
  set δ : ℝ := (c - 1) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hIcc_all : ∀ x i : ℕ, ∀ᵐ ω ∂P, Δ ω x i ∈ Set.Icc 0 (C x) := fun x i ↦ by
    rw [ae_iff, show {ω | ¬ Δ ω x i ∈ Set.Icc 0 (C x)} =
        (fun ω ↦ Δ ω x i) ⁻¹' (Set.Icc 0 (C x))ᶜ from rfl,
      (hident x i).measure_mem_eq measurableSet_Icc.compl]
    exact ae_iff.mp ((hff.ae_delta_nonneg x 0).and (hC_ae x))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((eventually_mul_log_le_sum_range_of_tendsto hmean hδ_pos).and
      (eventually_sum_range_sq_le_mul_log_of_tendsto_mul_sqrt hC_tendsto (sq_pos_of_pos hδ_pos))))
  have h_hoeff_idx : ∀ n ≥ N₀, ∀ (k : ℕ) (idx : Fin n → Fin (k + 1)),
      P.real {ω | ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ (c - 2 * δ) * Real.log (n : ℝ)} ≤
        1 / (n : ℝ) ^ 2 := fun n hn k idx ↦ by
    obtain ⟨hn2, hsum_mean, hsum_sq⟩ := hN₀ n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let idxNat : ℕ → ℕ := fun x ↦ if hx : x < n then (idx ⟨x, hx⟩).1 else 0
    let W : ℕ → Ω → ℝ := fun x ω ↦ Δ ω x (idxNat x)
    have hW_ind : iIndepFun W P := by
      simpa [W] using hff.iIndepFun_precomp (g := fun x : ℕ ↦ ((2 : Fin 3), x, idxNat x))
        (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1)
    have hsub_ev : {ω | ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ (c - 2 * δ) * Real.log (n : ℝ)} ⊆
        {ω | ∑ x ∈ Finset.range n, W x ω ≤
          (∑ x ∈ Finset.range n, ∫ u, W x u ∂P) - δ * Real.log (n : ℝ)} := fun ω hω ↦ by
      change ∑ x : Fin n, Δ ω x.1 (idx x).1 ≤ (c - 2 * δ) * Real.log (n : ℝ) at hω
      have hsum_W : ∑ x ∈ Finset.range n, W x ω = ∑ x : Fin n, Δ ω x.1 (idx x).1 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [W, idxNat, x.2]
      have hW_mean : ∑ x ∈ Finset.range n, ∫ u, W x u ∂P =
          ∑ x ∈ Finset.range n, ∫ u, Δ u x 0 ∂P :=
        Finset.sum_congr rfl fun x _ ↦ (hident x (idxNat x)).integral_eq
      change ∑ x ∈ Finset.range n, W x ω ≤ _
      rw [hsum_W, hW_mean]; linarith
    have hhoeff := measureReal_sum_lt_le_exp_of_sum_sq_le hW_ind
      (fun x _ ↦ (hff.measurable_delta x (idxNat x)).aemeasurable)
      (fun x _ ↦ hIcc_all x (idxNat x)) (mul_nonneg hδ_pos.le hlog_pos.le) hsum_sq
    have hexp_eq : Real.exp (-2 * (δ * Real.log (n : ℝ)) ^ 2 / (δ ^ 2 * Real.log (n : ℝ))) =
        1 / (n : ℝ) ^ 2 := by
      rw [show -2 * (δ * Real.log (n : ℝ)) ^ 2 / (δ ^ 2 * Real.log (n : ℝ)) =
          -((2 : ℝ) * Real.log (n : ℝ)) by field_simp [hδ_pos.ne', hlog_pos.ne'],
        exp_neg_mul_log_eq_one_div_rpow (by omega), Real.rpow_two]
    exact (measureReal_mono hsub_ev).trans (hhoeff.trans_eq hexp_eq)
  have hξ0_pos : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 < ξ ω 0 j := ae_all_iff.mpr fun j ↦ hff.ae_xi_pos 0 j
  refine ae_firstInfFire_lt_top_of_ae_eventually_notMem_firstHitStopEvent hff.toIsForestFireProcess
    (ae_eventually_notMem_of_eventually_measure_le_ofReal (N₁ := N₀)
      (g := fun n ↦ 1 / (n : ℝ) ^ (c - 2 * δ) + 1 / (n : ℝ) ^ 2) (fun _ _ ↦ by positivity)
      ((Real.summable_one_div_nat_rpow.mpr (by dsimp only [δ]; linarith)).add
        ((Real.summable_nat_pow_inv.mpr one_lt_two).congr fun _ ↦ by simp [one_div]))
      fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := by linarith [(hN₀ n hn).1]
  let F : ℕ → Set Ω := fun k ↦
    {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k}
  let G : ℕ → Set Ω := fun k ↦
    {ω | ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤
      (c - 2 * δ) * Real.log (n : ℝ)}
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
    (measurableSet_eq_fun (measurable_siteFireCount hff.measurable_xi hff.measurable_theta
      hff.measurable_delta n k) measurable_const).inter
      (measurableSet_fireReaches hff.measurable_xi hff.measurable_theta hff.measurable_delta n k)
  have hF_disj : Pairwise fun k₁ k₂ ↦ Disjoint (F k₁) (F k₂) := fun k₁ k₂ hne ↦ by
    have hlt_false : ∀ {a b} {ω}, a < b → ω ∈ F a → ω ∈ F b → False := fun hab ha hb ↦ by
      linarith [siteFireCount_lt_of_lt hab ha.2, hb.1]
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      rcases lt_trichotomy k₁ k₂ with h | rfl | h
      exacts [hlt_false h h₁ h₂, hne rfl, hlt_false h h₂ h₁]
  have hFG_le : ∀ k, P (F k ∩ G k) ≤ P (F k) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := fun k ↦ by
    have hreal := measureReal_firstHit_inter_sum_delta_le hff n k
      ((c - 2 * δ) * Real.log (n : ℝ)) (1 / (n : ℝ) ^ 2) (h_hoeff_idx n hn k)
    rw [show {ω | siteFireCount (ξ ω) 0 (Δ ω) n k = 0 ∧ fireReaches (ξ ω) 0 (Δ ω) n k ∧
        ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤
          (c - 2 * δ) * Real.log (n : ℝ)} = F k ∩ G k by ext; simp [F, G, and_assoc]] at hreal
    rw [← ofReal_measureReal (measure_ne_top P (F k ∩ G k)),
      ← ofReal_measureReal (measure_ne_top P (F k)), ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  have hunion_FG_le : P (⋃ k : ℕ, (F k ∩ G k)) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) :=
    (measure_iUnion_le _).trans <| (tsum_le_tsum hFG_le).trans <| by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hF_disj hF_meas]
      exact (mul_le_mul_of_nonneg_right ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        (zero_le : 0 ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2))).trans_eq (one_mul _)
  have hsub_An : firstHitStopEvent ξ 0 Δ n ⊆
      (firstHitStopEvent ξ 0 Δ n ∩
        {ω | (c - 2 * δ) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0}) ∪
      (⋃ k : ℕ, (F k ∩ G k)) ∪ {ω | ¬ ∀ j : ℕ, 0 < ξ ω 0 j} := fun ω hA ↦ by
    by_cases hξ0 : ∀ j : ℕ, 0 < ξ ω 0 j
    · by_cases hge : (c - 2 * δ) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) 0 (Δ ω) n 0
      · exact Or.inl (Or.inl ⟨hA, hge⟩)
      · obtain ⟨k, hc_k, hr_k, _⟩ := (mem_firstHitStopEvent_iff ξ 0 Δ n ω).mp hA
        simp only [Pi.zero_apply] at hc_k hr_k
        refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨hc_k, hr_k⟩, ?_⟩))
        have hsft := (siteFireTime_eq_fireArrivalTime hc_k hr_k).trans
          (fireArrivalTime_zero_theta_eq_originFireTime_add_sum hr_k)
        have horig_pos := originFireTime_pos (θ := 0) hξ0 (fun _ ↦ le_rfl) k
        exact show ∑ x ∈ Finset.range n, Δ ω x (siteFireCount (ξ ω) 0 (Δ ω) x k) ≤ _ by linarith
    · exact Or.inr hξ0
  refine ((measure_mono hsub_An).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))).trans ?_
  refine (add_le_add (add_le_add (measure_firstHitStopEvent_inter_ge_le hff hn1
    (by dsimp only [δ]; linarith)) hunion_FG_le) (le_of_eq (ae_iff.mp hξ0_pos))).trans_eq ?_
  rw [add_zero, ENNReal.ofReal_add (by positivity) (by positivity)]

end Papers.arxiv_2411_13419
