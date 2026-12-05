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

public import Papers.arxiv_2411_13419.AnalyticEstimates
public import Papers.arxiv_2411_13419.ForestFire
public import Papers.arxiv_2411_13419.ForestFireOccupancy
public import Papers.arxiv_2411_13419.ForestFireProcess
public import Papers.arxiv_2411_13419.IndependenceBridge
public import Papers.arxiv_2411_13419.ProbabilisticLemmas

import Papers.arxiv_2411_13419.InfiniteFireExistence
import Papers.arxiv_2411_13419.InstantSpread
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Instant Burning (`θ = 0`): Uniqueness of Infinite Fire, Coupling, and First-Fire Bounds

Formalization of Section 3 and Section 3.1 (`θ = 0`):
1. Uniqueness of the infinite fire under i.i.d. delays (`0 < E Δ < ∞`, `0 < Var(Δ)`).
2. Exact pathwise & distributional constant-delay coupling (`firstInfFireTime`, `shiftedRegrowth`,
   `siteOccupancy`, `IsIndepForestFire P (shiftedRegrowth · a) 0 0`), a.s. uniqueness (`a > 0`).
3. First-fire infinite-spread probability, bounds, large-`a` limit, and relative-error bounds
   `≤ 0.01` (`a ≥ 1/2`) and `≤ 0.07` (`1/3 ≤ a`) for `approxFirstInfProb`.

All declarations are proved under standard Lean axioms.

## Source correspondence (`revision1__1_.tex`, lines 214–369)

* `\label{t:no2infirexists}`: `ae_existsUnique_fireReach_eq_top_of_variance_pos`,
  `ae_firstInfFire_lt_top_of_variance_pos`.
* `\label{t:ed}`, Remark 3.2: `firstInfFireTime`, `shiftedRegrowth`,
  `fireArrivalTime_const_delay_firstInfFire`, `fireReaches_const_delay_add_iff`,
  `fireArrivalTime_const_delay_add`, `siteFireCount_const_delay_add`,
  `siteOccupancy_const_delay_add`, `isIndepForestFire_shiftedRegrowth`,
  `ae_existsUnique_fireReach_eq_top_const_delay`.
* Proposition 3.4, Remark 3.5: `probReal_firstInfFire_eq_zero_const_delay`,
  `probReal_firstInfFire_eq_zero_const_delay_bounds`,
  `tendsto_probReal_firstInfFire_eq_zero_const_delay_sub`, `approxFirstInfProb`,
  `abs_approxFirstInfProb_sub_div_le_of_half_le`,
  `abs_approxFirstInfProb_sub_div_le_of_one_third_le`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

/-! ### 1. Uniqueness of Infinite Fire under Positive Delay Variance -/

section VariancePosUniqueness

/-- Almost-sure existence and uniqueness of the infinite origin fire in the instant-burning
regime (`θ = 0`) when the spreading delays `(Δ · x i)` are i.i.d. with `0 < E Δ < ∞` and
`0 < Var(Δ)`. -/
theorem ae_existsUnique_fireReach_eq_top_of_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ 0 Δ)
    (hident : ∀ x i, IdentDistrib (fun ω ↦ Δ ω x i) (fun ω ↦ Δ ω 0 0) P P)
    (hint : Integrable (fun ω ↦ Δ ω 0 0) P) (hmean : 0 < ∫ ω, Δ ω 0 0 ∂P)
    (hvar : 0 < variance (fun ω ↦ Δ ω 0 0) P) :
    ∀ᵐ ω ∂P, ∃! k : ℕ, fireReach (ξ ω) 0 (Δ ω) k = ⊤ := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0} := by
    by_contra! h0
    have hle := integral_mono_ae hint (integrable_zero Ω ℝ P)
      (ae_iff.mpr (by simpa [not_le] using nonpos_iff_eq_zero.mp h0))
    simp only [Pi.zero_apply, integral_zero] at hle; linarith
  have hae_walk : ∀ᵐ ω ∂P, ∀ x₀ B, ∃ m ≥ 1,
      ∑ k ∈ range m, (Δ ω (x₀ + k) 1 - Δ ω (x₀ + k) 0) < -B := by
    rw [ae_all_iff]; intro x₀
    let g : ℕ ⊕ ℕ → Fin 3 × ℕ × ℕ := Sum.elim (fun k ↦ (2, x₀ + k, 0)) (fun k ↦ (2, x₀ + k, 1))
    have hind : iIndepFun (Sum.elim (fun k ω ↦ Δ ω (x₀ + k) 0)
        (fun k ω ↦ Δ ω (x₀ + k) 1)) P := by
      rw [show Sum.elim (fun k ω ↦ Δ ω (x₀ + k) 0) (fun k ω ↦ Δ ω (x₀ + k) 1) =
        fun u ω ↦ driverCoord ξ 0 Δ (g u) ω from by ext (k | k) ω <;> simp [g]]
      exact h.iIndepFun_precomp (by rintro (a | a) (b | b) h <;> simp [g] at h <;> simp [h])
    exact ae_forall_exists_diff_sum_lt_of_variance_pos hind
      (fun k ↦ (hident (x₀ + k) 0).trans (hident x₀ 0).symm)
      (fun k ↦ (hident (x₀ + k) 1).trans (hident x₀ 0).symm) ((hident x₀ 0).variance_eq ▸ hvar)
  filter_upwards [ae_exists_fireReach_eq_top h (fun x ↦ hident x 0) hΔ_pos,
    hae_walk, ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hex_inf hwalk hburn
  classical
  let k₁ := Nat.find hex_inf; have hk₁ := Nat.find_spec hex_inf
  refine ⟨k₁, hk₁, fun k hk ↦ ?_⟩; by_contra hne
  have hex₂ : ∃ r, k₁ < r ∧ fireReach (ξ ω) 0 (Δ ω) r = ⊤ :=
    ⟨k, lt_of_le_of_ne (Nat.find_min' hex_inf hk) (Ne.symm hne), hk⟩
  let k₂ := Nat.find hex₂; obtain ⟨hk₁₂, hk₂⟩ := Nat.find_spec hex₂
  let x₀ := 1 + ∑ r ∈ range k₂,
    if fireReach (ξ ω) 0 (Δ ω) r = ⊤ then 0 else (fireReach (ξ ω) 0 (Δ ω) r).toNat + 1
  have hnr : ∀ x ≥ x₀, ∀ r < k₂, r ≠ k₁ → ¬ fireReaches (ξ ω) 0 (Δ ω) x r :=
    fun x hx r hr hne1 hR ↦ by
      have hfin : fireReach (ξ ω) 0 (Δ ω) r ≠ ⊤ := (lt_or_gt_of_ne hne1).elim
        (Nat.find_min hex_inf) fun h ht ↦ Nat.find_min hex₂ hr ⟨h, ht⟩
      have ht := single_le_sum (f := fun q ↦ if fireReach (ξ ω) 0 (Δ ω) q = ⊤ then 0
        else (fireReach (ξ ω) 0 (Δ ω) q).toNat + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hr)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfin] at ht
      have := Nat.cast_le.mp ((ENat.natCast_toNat hfin) ▸
        (coe_le_fireReach_iff (ξ ω) 0 (Δ ω) x r).mpr hR)
      omega
  have hr₁ := (fireReach_eq_top_iff (ξ ω) 0 (Δ ω) k₁).mp hk₁
  have hc₁ : ∀ x ≥ x₀, siteFireCount (ξ ω) 0 (Δ ω) x k₁ = 0 := fun x hx ↦ by
    rw [siteFireCount_def, card_eq_zero, filter_eq_empty_iff]
    exact fun r hr ↦ hnr x hx r ((Finset.mem_range.mp hr).trans hk₁₂) (Finset.mem_range.mp hr).ne
  have hc₂ : ∀ x ≥ x₀, siteFireCount (ξ ω) 0 (Δ ω) x k₂ = 1 := fun x hx ↦ by
    rw [siteFireCount_def, card_eq_one]; refine ⟨k₁, ?_⟩; ext r
    simp only [mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hr, h⟩ ↦ by_contra fun h1 ↦ hnr x hx r hr h1 h, fun h ↦ h ▸ ⟨hk₁₂, hr₁ x⟩⟩
  have hstep : ∀ {k i : ℕ}, fireReach (ξ ω) 0 (Δ ω) k = ⊤ →
      (∀ x ≥ x₀, siteFireCount (ξ ω) 0 (Δ ω) x k = i) → ∀ x ≥ x₀,
      siteFireTime (ξ ω) 0 (Δ ω) (x + 1) i = siteFireTime (ξ ω) 0 (Δ ω) x i + Δ ω x i :=
    fun hk hc x hx ↦ by
      have hr := (fireReach_eq_top_iff (ξ ω) 0 (Δ ω) _).mp hk (x + 1)
      have hs := fireArrivalTime_succ_zero_theta hr
      rwa [fireArrivalTime_eq_siteFireTime hr, hc (x + 1) (by omega), hc x hx] at hs
  have hdiff : ∀ m : ℕ,
      siteFireTime (ξ ω) 0 (Δ ω) (x₀ + m) 1 - siteFireTime (ξ ω) 0 (Δ ω) (x₀ + m) 0 =
        (siteFireTime (ξ ω) 0 (Δ ω) x₀ 1 - siteFireTime (ξ ω) 0 (Δ ω) x₀ 0) +
          ∑ k ∈ range m, (Δ ω (x₀ + k) 1 - Δ ω (x₀ + k) 0) := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [← Nat.add_assoc, hstep hk₁ hc₁ (x₀ + m) (by omega),
        hstep hk₂ hc₂ (x₀ + m) (by omega), sum_range_succ]; linarith
  obtain ⟨m, _, _⟩ := hwalk x₀ (siteFireTime (ξ ω) 0 (Δ ω) x₀ 1 -
    siteFireTime (ξ ω) 0 (Δ ω) x₀ 0)
  have hlt : siteFireTime (ξ ω) 0 (Δ ω) (x₀ + m) 0 <
      siteFireTime (ξ ω) 0 (Δ ω) (x₀ + m) 1 := (hburn (x₀ + m)).2.1 zero_lt_one
  linarith [hdiff m]

/-- Almost-sure finiteness of `firstInfFire` under `θ = 0` and i.i.d. spreading delays with
`0 < E Δ < ∞` and `0 < Var(Δ)`. -/
theorem ae_firstInfFire_lt_top_of_variance_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ 0 Δ)
    (hident : ∀ x i, IdentDistrib (fun ω ↦ Δ ω x i) (fun ω ↦ Δ ω 0 0) P P)
    (hint : Integrable (fun ω ↦ Δ ω 0 0) P) (hmean : 0 < ∫ ω, Δ ω 0 0 ∂P)
    (hvar : 0 < variance (fun ω ↦ Δ ω 0 0) P) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 (Δ ω) < ⊤ :=
  (ae_existsUnique_fireReach_eq_top_of_variance_pos h hident hint hmean hvar).mono
    fun _ ⟨k, hk, _⟩ ↦ lt_top_iff_ne_top.mpr fun ht ↦ (firstInfFire_eq_top_iff _ _ _).mp ht k hk

/-- Concrete intended-domain witness for uniqueness under positive delay variance on
`ForestFireSample` with zero burning durations and independent `expMeasure 1` delays. -/
theorem ae_existsUnique_fireReach_eq_top_exp_sample :
    ∀ᵐ ω ∂(forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun _ _ ↦ expMeasure 1)),
      ∃! k : ℕ, fireReach (sampleXi ω) 0 (sampleDelta ω) k = ⊤ := by
  let P := forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun _ _ ↦ expMeasure 1)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 : IsIndepForestFire P sampleXi sampleTheta sampleDelta :=
    isIndepForestFire_forestFireMeasure _ _ (fun _ _ ↦ by simp) fun _ _ ↦
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have h2 : IsIndepForestFire P sampleXi 0 sampleDelta := isIndepForestFire_zero_theta h1
  have hl := hasLaw_sampleDelta_forestFireMeasure one_pos (fun _ _ ↦ Measure.dirac 0)
    (fun _ _ ↦ expMeasure 1)
  exact ae_existsUnique_fireReach_eq_top_of_variance_pos h2 (fun x i ↦ ⟨(hl x i).aemeasurable,
      (hl 0 0).aemeasurable, (hl x i).map_eq.trans (hl 0 0).map_eq.symm⟩)
    ((hl 0 0).integrable
      ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two))
    (by rw [(hl 0 0).integral_eq, TauCeti.Probability.integral_id_expMeasure one_pos]; norm_num)
    (by rw [(hl 0 0).variance_eq, TauCeti.Probability.variance_id_expMeasure one_pos]; norm_num)

end VariancePosUniqueness

/-! ### 2. Constant-Delay Coupling and Uniqueness -/

section ConstantDelayCoupling

/-- Start time of the first infinite origin fire under `θ = 0`, `Δ ≡ a`. -/
noncomputable def firstInfFireTime (ξ : ℕ → ℕ → ℝ) (a : ℝ) : ℝ :=
  originFireTime ξ 0 (firstInfFire ξ 0 (fun _ _ ↦ a)).toNat

/-- Definitional expansion of `firstInfFireTime`. -/
theorem firstInfFireTime_def (ξ : ℕ → ℕ → ℝ) (a : ℝ) :
    firstInfFireTime ξ a = originFireTime ξ 0 (firstInfFire ξ 0 (fun _ _ ↦ a)).toNat := by rfl

/-- Evaluation of `firstInfFireTime` when `firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)`. -/
theorem firstInfFireTime_eq_of_firstInfFire_eq_coe {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) :
    firstInfFireTime ξ a = originFireTime ξ 0 κ₀ := by
  rw [firstInfFireTime_def, hκ, ENat.toNat_natCast]

/-- Shifted regrowth array after the first infinite fire under `θ = 0`, `Δ ≡ a`. -/
noncomputable def shiftedRegrowth (ξ : ℕ → ℕ → ℝ) (a : ℝ) (x j : ℕ) : ℝ :=
  ξ x (siteFireCount ξ 0 (fun _ _ ↦ a) x (firstInfFire ξ 0 (fun _ _ ↦ a)).toNat + 1 + j)

/-- Definitional expansion of `shiftedRegrowth`. -/
theorem shiftedRegrowth_def (ξ : ℕ → ℕ → ℝ) (a : ℝ) :
    shiftedRegrowth ξ a = fun x j ↦
      ξ x (siteFireCount ξ 0 (fun _ _ ↦ a) x (firstInfFire ξ 0 (fun _ _ ↦ a)).toNat + 1 + j) := by
  rfl

@[simp, grind =]
theorem shiftedRegrowth_apply (ξ : ℕ → ℕ → ℝ) (a : ℝ) (x j : ℕ) :
    shiftedRegrowth ξ a x j =
      ξ x (siteFireCount ξ 0 (fun _ _ ↦ a) x (firstInfFire ξ 0 (fun _ _ ↦ a)).toNat + 1 + j) := by
  rfl

/-- Evaluation of `shiftedRegrowth` when `firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)`. -/
theorem shiftedRegrowth_eq_of_firstInfFire_eq_coe {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (x j : ℕ) :
    shiftedRegrowth ξ a x j = ξ x (siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + j) := by
  rw [shiftedRegrowth_apply, hκ, ENat.toNat_natCast]

private lemma measurable_natIdx {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → ℕ → α} (hf : ∀ k, Measurable fun ω ↦ f ω k) {g : Ω → ℕ} (hg : Measurable g) :
    Measurable fun ω ↦ f ω (g ω) := fun s hs ↦ by
  rw [show (fun ω ↦ f ω (g ω)) ⁻¹' s = ⋃ k, g ⁻¹' {k} ∩ (fun ω ↦ f ω k) ⁻¹' s by ext; simp]
  exact MeasurableSet.iUnion fun k ↦ (hg (measurableSet_singleton k)).inter (hf k hs)

private lemma measurable_toNat_firstInfFire {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (a : ℝ) :
    Measurable fun ω ↦ (firstInfFire (ξ ω) 0 (fun _ _ ↦ a)).toNat :=
  (measurable_of_countable ENat.toNat).comp (measurable_firstInfFire hξ
    (fun _ _ ↦ measurable_const (a := (0 : ℝ))) fun _ _ ↦ measurable_const)

/-- Joint measurability of `ω ↦ firstInfFireTime (ξ ω) a`. -/
theorem measurable_firstInfFireTime {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (a : ℝ) :
    Measurable fun ω ↦ firstInfFireTime (ξ ω) a := by
  simp_rw [firstInfFireTime_def]; exact measurable_natIdx
    (measurable_originFireTime hξ fun _ _ ↦ measurable_const) (measurable_toNat_firstInfFire hξ a)

/-- Joint measurability of `ω ↦ shiftedRegrowth (ξ ω) a x j`. -/
theorem measurable_shiftedRegrowth {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (a : ℝ) (x j : ℕ) :
    Measurable fun ω ↦ shiftedRegrowth (ξ ω) a x j := by
  simp_rw [shiftedRegrowth_apply]; exact measurable_natIdx (hξ x) (((measurable_natIdx (fun k ↦
    measurable_siteFireCount hξ (fun _ _ ↦ measurable_const (a := (0 : ℝ)))
      (fun _ _ ↦ measurable_const (a := a)) x k) (measurable_toNat_firstInfFire hξ a)).add
    measurable_const).add measurable_const)

private lemma fireArrivalTime_zero_zero {ξ : ℕ → ℕ → ℝ} {x k : ℕ}
    (hr : fireReaches ξ 0 0 x k) : fireArrivalTime ξ 0 0 x k = originFireTime ξ 0 k := by
  have h0 : (fun _ _ : ℕ ↦ (0 : ℝ)) = 0 := rfl
  have h := fireArrivalTime_const_delay (ξ := ξ) (a := 0) (x := x) (k := k) (h0 ▸ hr)
  rw [h0] at h; simpa using h

/-- Exact arrival time of the first infinite fire `κ₀` at site `x` under `θ = 0`, `Δ ≡ a`:
`fireArrivalTime ξ 0 (fun _ _ ↦ a) x κ₀ = firstInfFireTime ξ a + a * x`. -/
theorem fireArrivalTime_const_delay_firstInfFire {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (x : ℕ) :
    fireArrivalTime ξ 0 (fun _ _ ↦ a) x κ₀ = firstInfFireTime ξ a + a * (x : ℝ) := by
  have hr := (fireReach_eq_top_iff ξ 0 (fun _ _ ↦ a) κ₀).mp
    ((firstInfFire_eq_coe_iff ξ 0 (fun _ _ ↦ a) κ₀).mp hκ).1 x
  rw [fireArrivalTime_const_delay hr, firstInfFireTime_eq_of_firstInfFire_eq_coe hκ]

private lemma originFireTime_add_shiftedRegrowth {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (r : ℕ) :
    originFireTime ξ 0 (κ₀ + 1 + r) =
      firstInfFireTime ξ a + originFireTime (shiftedRegrowth ξ a) 0 r := by
  rw [originFireTime_zero_right, originFireTime_zero_right,
    firstInfFireTime_eq_of_firstInfFire_eq_coe hκ, originFireTime_zero_right,
    show κ₀ + 1 + r + 1 = (κ₀ + 1) + (r + 1) by omega, sum_range_add]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by
    rw [shiftedRegrowth_eq_of_firstInfFire_eq_coe hκ, siteFireCount_zero_left])

private lemma siteFireCount_add_of_reaches_iff {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (x r : ℕ)
    (hiff : ∀ q < r, fireReaches ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + q) ↔
      fireReaches (shiftedRegrowth ξ a) 0 0 x q) :
    siteFireCount ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + r) =
      siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + siteFireCount (shiftedRegrowth ξ a) 0 0 x r := by
  have hrκ := (fireReach_eq_top_iff ξ 0 (fun _ _ ↦ a) κ₀).mp
    ((firstInfFire_eq_coe_iff ξ 0 (fun _ _ ↦ a) κ₀).mp hκ).1 x
  induction r with | zero => simp [siteFireCount_succ_of_fireReaches hrκ] | succ r ih =>
    have hp := ih fun q hq ↦ hiff q (Nat.lt_succ_of_lt hq)
    rw [show κ₀ + 1 + (r + 1) = (κ₀ + 1 + r) + 1 by omega]
    by_cases hr1 : fireReaches ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + r)
    · rw [siteFireCount_succ_of_fireReaches hr1,
        siteFireCount_succ_of_fireReaches ((hiff r (Nat.lt_succ_self r)).mp hr1), hp]; omega
    · rw [siteFireCount_succ_of_not_fireReaches hr1, siteFireCount_succ_of_not_fireReaches
        fun h ↦ hr1 ((hiff r (Nat.lt_succ_self r)).mpr h), hp]

private lemma treeAppearanceTime_const_delay_add {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ x j : ℕ}
    (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞))
    (hsft : ∀ p, j = p + 1 →
      siteFireTime ξ 0 (fun _ _ ↦ a) x (siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + p) =
        firstInfFireTime ξ a + a * (x : ℝ) + siteFireTime (shiftedRegrowth ξ a) 0 0 x p) :
    treeAppearanceTime ξ 0 (fun _ _ ↦ a) x (siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + j) =
      firstInfFireTime ξ a + a * (x : ℝ) + treeAppearanceTime (shiftedRegrowth ξ a) 0 0 x j := by
  have hrκ := (fireReach_eq_top_iff ξ 0 (fun _ _ ↦ a) κ₀).mp
    ((firstInfFire_eq_coe_iff ξ 0 (fun _ _ ↦ a) κ₀).mp hκ).1 x
  cases j with
  | zero =>
    simp only [add_zero, treeAppearanceTime_succ, Pi.zero_apply]
    rw [← fireArrivalTime_eq_siteFireTime hrκ, fireArrivalTime_const_delay_firstInfFire hκ x,
      treeAppearanceTime_zero, ← Nat.add_zero (_ + 1),
      ← shiftedRegrowth_eq_of_firstInfFire_eq_coe hκ x 0]
  | succ p =>
    rw [← Nat.add_assoc, treeAppearanceTime_succ, treeAppearanceTime_succ,
      show (0 : ℕ → ℕ → ℝ) x _ = 0 from rfl, show (0 : ℕ → ℕ → ℝ) x p = 0 from rfl, add_zero,
      add_zero, hsft p rfl, Nat.add_assoc, ← shiftedRegrowth_eq_of_firstInfFire_eq_coe hκ x _]
    ring

/-- Exact pathwise propagation coupling after the first infinite fire: for `0 < ξ x j` and
`firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)`, origin fire `κ₀ + 1 + r` reaches site `x` iff
origin fire `r` reaches site `x` in `shiftedRegrowth ξ a`. -/
theorem fireReaches_const_delay_add_iff {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (x r : ℕ) :
    fireReaches ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + r) ↔ fireReaches (shiftedRegrowth ξ a) 0 0 x r := by
  have hξ'0 : ∀ j, 0 < shiftedRegrowth ξ a 0 j := fun j ↦ by
    rw [shiftedRegrowth_eq_of_firstInfFire_eq_coe hκ]; exact hξ 0 _
  induction x generalizing r with | zero => simp | succ x ihx =>
    induction r using Nat.strong_induction_on with | ind r ihr =>
    have htree := treeAppearanceTime_const_delay_add hκ (x := x + 1)
      (j := siteFireCount (shiftedRegrowth ξ a) 0 0 (x + 1) r) fun p hp ↦ by
      obtain ⟨q, hqr, hcq, hrq⟩ := exists_lt_siteFireCount_eq (by rw [hp]; exact Nat.lt_succ_self p)
      have hcq_o : siteFireCount ξ 0 (fun _ _ ↦ a) (x + 1) (κ₀ + 1 + q) =
          siteFireCount ξ 0 (fun _ _ ↦ a) (x + 1) κ₀ + 1 + p := by
        rw [siteFireCount_add_of_reaches_iff hκ (x + 1) q fun s hs ↦ ihr s (hs.trans hqr), hcq]
      rw [siteFireTime_eq_fireArrivalTime hcq_o ((ihr q hqr).mpr hrq),
        fireArrivalTime_const_delay ((ihr q hqr).mpr hrq), originFireTime_add_shiftedRegrowth hκ,
        siteFireTime_eq_fireArrivalTime hcq hrq, fireArrivalTime_zero_zero hrq]; ring
    have hs0 := fireReaches_succ_const_delay_iff (a := 0) hξ'0 x r
    have h0 : (fun _ _ : ℕ ↦ (0 : ℝ)) = 0 := rfl
    rw [h0] at hs0; simp only [zero_mul, add_zero] at hs0
    rw [fireReaches_succ_const_delay_iff (hξ 0), hs0, propext (ihx r),
      siteFireCount_add_of_reaches_iff hκ (x + 1) r ihr, htree,
      originFireTime_add_shiftedRegrowth hκ]
    exact and_congr_right' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact pathwise arrival-time coupling after the first infinite fire whenever origin fire `r`
reaches `x` in `shiftedRegrowth ξ a`. -/
theorem fireArrivalTime_const_delay_add {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) {x r : ℕ}
    (hr : fireReaches (shiftedRegrowth ξ a) 0 0 x r) :
    fireArrivalTime ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + r) =
      firstInfFireTime ξ a + a * (x : ℝ) + fireArrivalTime (shiftedRegrowth ξ a) 0 0 x r := by
  rw [fireArrivalTime_const_delay ((fireReaches_const_delay_add_iff hξ hκ x r).mpr hr),
    fireArrivalTime_zero_zero hr, originFireTime_add_shiftedRegrowth hκ r]; ring

/-- Exact pathwise site fire-count coupling after the first infinite fire. -/
theorem siteFireCount_const_delay_add {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) (x r : ℕ) :
    siteFireCount ξ 0 (fun _ _ ↦ a) x (κ₀ + 1 + r) =
      siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + siteFireCount (shiftedRegrowth ξ a) 0 0 x r :=
  siteFireCount_add_of_reaches_iff hκ x r fun q _ ↦ fireReaches_const_delay_add_iff hξ hκ x q

private lemma siteFireTime_const_delay_add_eq {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) {x j : ℕ}
    (hex : ∃ r, siteFireCount (shiftedRegrowth ξ a) 0 0 x r = j ∧
      fireReaches (shiftedRegrowth ξ a) 0 0 x r) :
    siteFireTime ξ 0 (fun _ _ ↦ a) x (siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ + 1 + j) =
      firstInfFireTime ξ a + a * (x : ℝ) + siteFireTime (shiftedRegrowth ξ a) 0 0 x j := by
  obtain ⟨r, hcr, hrr⟩ := hex
  rw [siteFireTime_eq_fireArrivalTime (by rw [siteFireCount_const_delay_add hξ hκ x r, hcr])
      ((fireReaches_const_delay_add_iff hξ hκ x r).mpr hrr),
    siteFireTime_eq_fireArrivalTime hcr hrr, fireArrivalTime_const_delay_add hξ hκ hrr]

private lemma siteFireTime_le_of_le_siteFireCount_const_delay {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)) {x i : ℕ}
    (hi : i ≤ siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀) :
    siteFireTime ξ 0 (fun _ _ ↦ a) x i ≤ firstInfFireTime ξ a + a * (x : ℝ) := by
  have hrκ := (fireReach_eq_top_iff ξ 0 (fun _ _ ↦ a) κ₀).mp
    ((firstInfFire_eq_coe_iff ξ 0 (fun _ _ ↦ a) κ₀).mp hκ).1 x
  rw [← fireArrivalTime_const_delay_firstInfFire hκ x, fireArrivalTime_eq_siteFireTime hrκ]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi; rw [hd]; clear hi
  induction d generalizing i with | zero => simp | succ d ih =>
    have hex : ∃ k, siteFireCount ξ 0 (fun _ _ ↦ a) x k = i + 1 ∧
        fireReaches ξ 0 (fun _ _ ↦ a) x k :=
      (eq_or_lt_of_le (show i + 1 ≤ siteFireCount ξ 0 (fun _ _ ↦ a) x κ₀ by omega)).elim
        (fun h ↦ ⟨κ₀, h.symm, hrκ⟩) fun hlt ↦
          let ⟨k, _, hck, hrk⟩ := exists_lt_siteFireCount_eq hlt; ⟨k, hck, hrk⟩
    have hsep := siteFireTime_add_lt_siteFireTime_succ (hξ x (i + 1)) hex
    rw [show (0 : ℕ → ℕ → ℝ) x i = 0 from rfl, add_zero] at hsep
    exact hsep.le.trans
      (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using ih (i := i + 1) (by omega))

/-- Exact pathwise occupancy coupling after the first infinite fire: for `0 < ξ x j`,
`firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞)`, and `0 ≤ t`,
`siteOccupancy ξ 0 (fun _ _ ↦ a) x (t + (firstInfFireTime ξ a + a * x)) =`
`siteOccupancy (shiftedRegrowth ξ a) 0 0 x t`. -/
theorem siteOccupancy_const_delay_add {ξ : ℕ → ℕ → ℝ} {a : ℝ} {κ₀ : ℕ}
    (hξ : ∀ x j, 0 < ξ x j) (hκ : firstInfFire ξ 0 (fun _ _ ↦ a) = (κ₀ : ℕ∞))
    (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    siteOccupancy ξ 0 (fun _ _ ↦ a) x (t + (firstInfFireTime ξ a + a * (x : ℝ))) =
      siteOccupancy (shiftedRegrowth ξ a) 0 0 x t := by
  let Δ : ℕ → ℕ → ℝ := fun _ _ ↦ a; let ξ' := shiftedRegrowth ξ a
  let m := siteFireCount ξ 0 Δ x κ₀; let Tx := firstInfFireTime ξ a + a * (x : ℝ)
  let E (j : ℕ) := ∃ k, siteFireCount ξ 0 Δ x k = j ∧ fireReaches ξ 0 Δ x k
  let E' (j' : ℕ) := ∃ r, siteFireCount ξ' 0 0 x r = j' ∧ fireReaches ξ' 0 0 x r
  have hrκ := (fireReach_eq_top_iff ξ 0 Δ κ₀).mp ((firstInfFire_eq_coe_iff ξ 0 Δ κ₀).mp hκ).1 x
  have hex_le : ∀ i ≤ m, E i := fun i hi ↦ (eq_or_lt_of_le hi).elim (fun h ↦ ⟨κ₀, h.symm, hrκ⟩)
    fun hlt ↦ let ⟨k, _, hck, hrk⟩ := exists_lt_siteFireCount_eq hlt; ⟨k, hck, hrk⟩
  have hex_sh : ∀ j', E (m + 1 + j') ↔ E' j' := fun j' ↦ ⟨fun ⟨k, hck, hrk⟩ ↦ by
    have hgt : κ₀ < k := by by_contra! hle; have := monotone_siteFireCount ξ 0 Δ x hle; omega
    have heq : k = κ₀ + 1 + (k - (κ₀ + 1)) := by omega
    have hcnt := siteFireCount_const_delay_add hξ hκ x (k - (κ₀ + 1))
    rw [← heq, hck] at hcnt; dsimp only [Δ, ξ', m] at hcnt ⊢
    exact ⟨k - (κ₀ + 1), by dsimp only [ξ']; omega,
      (fireReaches_const_delay_add_iff hξ hκ x _).mp (heq ▸ hrk)⟩,
    fun ⟨r, hcr, hrr⟩ ↦ ⟨κ₀ + 1 + r, by rw [siteFireCount_const_delay_add hξ hκ x r, hcr],
      (fireReaches_const_delay_add_iff hξ hκ x r).mpr hrr⟩⟩
  have h_disj : ∀ j', (¬ E (m + 1 + j') ∨ t + Tx < siteFireTime ξ 0 Δ x (m + 1 + j')) ↔
      (¬ E' j' ∨ t < siteFireTime ξ' 0 0 x j') := fun j' ↦ by
    by_cases hx' : E' j'
    · have hs := siteFireTime_const_delay_add_eq hξ hκ hx'; have hne := (hex_sh j').mpr hx'
      dsimp only [E, E', Δ, ξ', m, Tx] at hs hne hx' ⊢
      simp only [eq_true hne, eq_true hx', not_true_eq_false, false_or]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ Or.inl hx', fun _ ↦ Or.inl fun h ↦ hx' ((hex_sh j').mp h)⟩
  have hiff : (∃ j, (∀ i < j, E i) ∧ treeAppearanceTime ξ 0 Δ x j ≤ t + Tx ∧
        (¬ E j ∨ t + Tx < siteFireTime ξ 0 Δ x j)) ↔
      (∃ j', (∀ i' < j', E' i') ∧ treeAppearanceTime ξ' 0 0 x j' ≤ t ∧
        (¬ E' j' ∨ t < siteFireTime ξ' 0 0 x j')) := ⟨fun ⟨j, hp, hτ, hd⟩ ↦ by
    have hm1 : m + 1 ≤ j := by
      by_contra! hlt; rcases hd with hno | _
      · exact hno (hex_le j (Nat.le_of_lt_succ hlt))
      · linarith [siteFireTime_le_of_le_siteFireCount_const_delay hξ hκ (Nat.le_of_lt_succ hlt)]
    set j' := j - (m + 1); rw [show j = m + 1 + j' by omega] at hp hτ hd
    have hp' : ∀ i' < j', E' i' := fun i' hi' ↦ (hex_sh i').mp (hp (m + 1 + i') (by omega))
    have ht' := treeAppearanceTime_const_delay_add hκ (x := x) (j := j') fun p hp ↦
      siteFireTime_const_delay_add_eq hξ hκ (hp' p (by omega))
    exact ⟨j', hp', by linarith, (h_disj j').mp hd⟩, fun ⟨j', hp', hτ', hd'⟩ ↦ by
    have ht' := treeAppearanceTime_const_delay_add hκ (x := x) (j := j') fun p hp ↦
      siteFireTime_const_delay_add_eq hξ hκ (hp' p (by omega))
    exact ⟨m + 1 + j', fun i hi ↦ (le_or_gt i m).elim (hex_le i) fun _ ↦ by
      rw [show i = m + 1 + (i - (m + 1)) by omega]; exact (hex_sh _).mpr (hp' _ (by omega)),
      by linarith, (h_disj j').mpr hd'⟩⟩
  classical
  simp only [E, E', not_exists] at hiff; dsimp only [Δ, ξ', m, Tx] at hiff
  rw [siteOccupancy_def, siteOccupancy_def]; exact if_congr hiff rfl rfl

private lemma firstInfFire_and_siteFireCount_congr_of_le {ξ₁ ξ₂ Δ : ℕ → ℕ → ℝ} {k₀ : ℕ}
    (hξ : ∀ y, ∀ j ≤ siteFireCount ξ₁ 0 Δ y k₀, ξ₁ y j = ξ₂ y j) :
    (∀ y, ∀ r ≤ k₀, (fireReaches ξ₁ 0 Δ y r ↔ fireReaches ξ₂ 0 Δ y r) ∧
        fireArrivalTime ξ₁ 0 Δ y r = fireArrivalTime ξ₂ 0 Δ y r) ∧
      (∀ y, siteFireCount ξ₁ 0 Δ y k₀ = siteFireCount ξ₂ 0 Δ y k₀) ∧
      (firstInfFire ξ₁ 0 Δ = (k₀ : ℕ∞) → firstInfFire ξ₂ 0 Δ = (k₀ : ℕ∞)) := by
  have hcnt_fn : ∀ y m, (∀ r < m, fireReaches ξ₁ 0 Δ y r ↔ fireReaches ξ₂ 0 Δ y r) →
      siteFireCount ξ₁ 0 Δ y m = siteFireCount ξ₂ 0 Δ y m := fun y m h ↦ by
    classical
    simpa only [siteFireCount_def] using congrArg Finset.card
      (filter_congr fun q hq ↦ h q (Finset.mem_range.mp hq))
  have hmain : ∀ y r, r ≤ k₀ → (fireReaches ξ₁ 0 Δ y r ↔ fireReaches ξ₂ 0 Δ y r) ∧
      fireArrivalTime ξ₁ 0 Δ y r = fireArrivalTime ξ₂ 0 Δ y r := fun y ↦ by
    induction y with
    | zero =>
      intro r hr; refine ⟨by simp [fireReaches_zero], ?_⟩
      simpa only [fireArrivalTime_zero] using originFireTime_congr (fun j hj ↦ hξ 0 j
        ((siteFireCount_zero_left ξ₁ 0 Δ k₀).symm ▸ hj.trans hr)) fun _ _ ↦ rfl
    | succ y ihy =>
      have hcnt_y : ∀ r ≤ k₀, siteFireCount ξ₁ 0 Δ y r = siteFireCount ξ₂ 0 Δ y r :=
        fun r hr ↦ hcnt_fn y r fun q hq ↦ (ihy q (hq.le.trans hr)).1
      have hsft_y : ∀ r ≤ k₀, ∀ i < siteFireCount ξ₁ 0 Δ y r,
          siteFireTime ξ₁ 0 Δ y i = siteFireTime ξ₂ 0 Δ y i := fun r hr i hi ↦ by
        obtain ⟨q, hqr, hcq, hrq⟩ := exists_lt_siteFireCount_eq hi; have hqk := hqr.le.trans hr
        rw [siteFireTime_eq_fireArrivalTime hcq hrq, siteFireTime_eq_fireArrivalTime
          ((hcnt_y q hqk).symm.trans hcq) ((ihy q hqk).1.mp hrq), (ihy q hqk).2]
      intro r; induction r using Nat.strong_induction_on with | ind r ihr =>
      intro hrk
      have hlt_eq := fun q (hq : q < r) ↦ ihr q hq (hq.le.trans hrk)
      have hxi_dst : ∀ i ≤ siteFireCount ξ₁ 0 Δ (y + 1) r, ξ₁ (y + 1) i = ξ₂ (y + 1) i :=
        fun i hi ↦ hξ (y + 1) i (hi.trans (monotone_siteFireCount ξ₁ 0 Δ (y + 1) hrk))
      have htree_eq : treeAppearanceTime ξ₁ 0 Δ (y + 1) (siteFireCount ξ₁ 0 Δ (y + 1) r) =
          treeAppearanceTime ξ₂ 0 Δ (y + 1) (siteFireCount ξ₂ 0 Δ (y + 1) r) := by
        rw [← hcnt_fn (y + 1) r fun q hq ↦ (hlt_eq q hq).1]
        cases hj : siteFireCount ξ₁ 0 Δ (y + 1) r with
        | zero => simp only [treeAppearanceTime_zero]; exact hxi_dst 0 (by omega)
        | succ j =>
          obtain ⟨q, hqr, hcq, hrq⟩ :=
            exists_lt_siteFireCount_eq (by rw [hj]; exact Nat.lt_succ_self j)
          have hcq₂ := (hcnt_fn (y + 1) q fun p hp ↦ (hlt_eq p (hp.trans hqr)).1).symm.trans hcq
          simp only [treeAppearanceTime_succ, Pi.zero_apply, add_zero]
          rw [siteFireTime_eq_fireArrivalTime hcq hrq, siteFireTime_eq_fireArrivalTime hcq₂
            ((hlt_eq q hqr).1.mp hrq), (hlt_eq q hqr).2, hxi_dst (j + 1) (by omega)]
      by_cases hrx₁ : fireReaches ξ₁ 0 Δ y r
      · have hrx₂ := (ihy r hrk).1.mp hrx₁; have hci := hcnt_y r hrk
        have hsft_cur : siteFireTime ξ₁ 0 Δ y (siteFireCount ξ₁ 0 Δ y r) =
            siteFireTime ξ₂ 0 Δ y (siteFireCount ξ₁ 0 Δ y r) := by
          rw [← fireArrivalTime_eq_siteFireTime hrx₁, (ihy r hrk).2,
            fireArrivalTime_eq_siteFireTime hrx₂, ← hci]
        have h_iff : fireReaches ξ₁ 0 Δ (y + 1) r ↔ fireReaches ξ₂ 0 Δ (y + 1) r := by
          have hs1 := fireReaches_succ_zero_theta_iff hrx₁
          have hs2 := fireReaches_succ_zero_theta_iff hrx₂
          dsimp only at hs1 hs2; rw [hs1, hs2, ← hci, htree_eq, hsft_cur]
          exact and_congr_left' (forall_congr' fun q ↦
            imp_congr_right fun hqi ↦ by rw [hsft_y r hrk q hqi])
        refine ⟨h_iff, ?_⟩
        by_cases hr1 : fireReaches ξ₁ 0 Δ (y + 1) r
        · rw [fireArrivalTime_succ_zero_theta hr1, fireArrivalTime_succ_zero_theta (h_iff.mp hr1),
            ← hci, hsft_cur]
        · rw [fireArrivalTime_eq_zero_of_not_fireReaches hr1,
            fireArrivalTime_eq_zero_of_not_fireReaches fun h ↦ hr1 (h_iff.mpr h)]
      · have hnr₁ : ¬ fireReaches ξ₁ 0 Δ (y + 1) r := fun h ↦ hrx₁ (fireReaches_of_succ h)
        have hnr₂ : ¬ fireReaches ξ₂ 0 Δ (y + 1) r :=
          fun h ↦ hrx₁ ((ihy r hrk).1.mpr (fireReaches_of_succ h))
        simp [hnr₁, hnr₂, fireArrivalTime_eq_zero_of_not_fireReaches]
  refine ⟨hmain, fun y ↦ hcnt_fn y k₀ fun q hq ↦ (hmain y q hq.le).1, fun hκ ↦ ?_⟩
  obtain ⟨hk₀_top, hk₀_min⟩ := (firstInfFire_eq_coe_iff ξ₁ 0 Δ k₀).mp hκ
  refine (firstInfFire_eq_coe_iff ξ₂ 0 Δ k₀).mpr ⟨?_, fun r hr htop ↦ hk₀_min r hr ?_⟩
  · rw [fireReach_eq_top_iff] at hk₀_top ⊢; exact fun y ↦ (hmain y k₀ le_rfl).1.mp (hk₀_top y)
  · rw [fireReach_eq_top_iff] at htop ⊢; exact fun y ↦ (hmain y r hr.le).1.mpr (htop y)

private noncomputable def reconstructXi (S : Set (Fin 3 × ℕ × ℕ)) (z : S → ℝ) (x j : ℕ) : ℝ :=
  by classical exact if h : (0, x, j) ∈ S then z ⟨(0, x, j), h⟩ else 0

private lemma measurable_reconstructXi (S : Set (Fin 3 × ℕ × ℕ)) (x j : ℕ) :
    Measurable fun z : S → ℝ ↦ reconstructXi S z x j := by
  classical
  by_cases h : (0, x, j) ∈ S
  · simpa [reconstructXi, h] using measurable_pi_apply (⟨(0, x, j), h⟩ : S)
  · simp [reconstructXi, h]

private lemma measurableSet_firstInfFire_inter_siteFireCount {α : Type*} [MeasurableSpace α]
    {ζ : α → ℕ → ℕ → ℝ} (hζ : ∀ x j, Measurable fun z ↦ ζ z x j) (a : ℝ) (N k₀ : ℕ)
    (f : Fin N → Fin (k₀ + 1)) :
    MeasurableSet ({z | firstInfFire (ζ z) 0 (fun _ _ ↦ a) = (k₀ : ℕ∞)} ∩
      ⋂ x : Fin N, {z | siteFireCount (ζ z) 0 (fun _ _ ↦ a) x.1 k₀ = (f x).1}) :=
  (measurableSet_eq_fun (measurable_firstInfFire hζ (fun _ _ ↦ measurable_const)
    fun _ _ ↦ measurable_const) measurable_const).inter (MeasurableSet.iInter fun x : Fin N ↦
      measurableSet_eq_fun (measurable_siteFireCount hζ (fun _ _ ↦ measurable_const)
        (fun _ _ ↦ measurable_const) x.1 k₀) measurable_const)

private lemma measure_shiftedRegrowth_biInter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a)) (ha : 0 < a)
    (S : Finset (ℕ × ℕ)) {sets : ℕ × ℕ → Set ℝ} (hsets : ∀ q ∈ S, MeasurableSet (sets q)) :
    P (⋂ q ∈ S, (fun ω ↦ shiftedRegrowth (ξ ω) a q.1 q.2) ⁻¹' sets q) =
      ∏ q ∈ S, expMeasure 1 (sets q) := by
  have := h.isProbabilityMeasure
  let Δc : ℕ → ℕ → ℝ := fun _ _ ↦ a; let N : ℕ := S.sup Prod.fst + 1
  have hS_lt : ∀ q ∈ S, q.1 < N := fun q hq ↦ Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hq)
  let ι := Σ k₀ : ℕ, (Fin N → Fin (k₀ + 1))
  let fext : ι → ℕ → ℕ := fun p x ↦ if hx : x < N then (p.2 ⟨x, hx⟩).1 else 0
  let E : ι → Set Ω := fun p ↦ {ω | firstInfFire (ξ ω) 0 Δc = (p.1 : ℕ∞)} ∩
    ⋂ x : Fin N, {ω | siteFireCount (ξ ω) 0 Δc x.1 p.1 = (p.2 x).1}
  let G : ι → Set Ω := fun p ↦ ⋂ q ∈ S, (fun ω ↦ ξ ω q.1 (fext p q.1 + 1 + q.2)) ⁻¹' sets q
  have hE_meas : ∀ p, MeasurableSet (E p) :=
    fun p ↦ measurableSet_firstInfFire_inter_siteFireCount h.measurable_xi a N p.1 p.2
  have hG_meas : ∀ p, MeasurableSet (G p) := fun p ↦ Finset.measurableSet_biInter _
    fun q hq ↦ (hsets q hq).preimage (h.measurable_xi q.1 (fext p q.1 + 1 + q.2))
  have hE_disj : Pairwise (Disjoint on E) := by
    rintro ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ hne; refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    obtain rfl : k₁ = k₂ := Nat.cast_injective (h₁.1.symm.trans h₂.1); congr 1
    exact funext fun x ↦ Fin.ext (((mem_iInter.mp h₁.2 x).symm).trans (mem_iInter.mp h₂.2 x))
  have hPG : ∀ p : ι, P (G p) = ∏ q ∈ S, expMeasure 1 (sets q) := fun p ↦ by
    let idx : ℕ × ℕ → Fin 3 × ℕ × ℕ := fun q ↦ (0, q.1, fext p q.1 + 1 + q.2)
    have hidx : Function.Injective idx := by
      rintro ⟨x₁, j₁⟩ ⟨x₂, j₂⟩ e; simp only [idx, Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, hj⟩ := e; exact Prod.ext rfl (by omega)
    rw [show G p = ⋂ q ∈ S, (fun ω ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) (idx q) ω) ⁻¹' sets q
        from by ext ω; simp [G, idx],
      (h.iIndepFun_precomp hidx).meas_biInter fun q hq ↦ ⟨sets q, hsets q hq, rfl⟩]
    refine prod_congr rfl fun q hq ↦ ?_
    rw [show (fun ω ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) (idx q) ω) =
        fun ω ↦ ξ ω q.1 (fext p q.1 + 1 + q.2) from by ext ω; simp [idx],
      ← Measure.map_apply (h.measurable_xi q.1 _) (hsets q hq), (h.hasLaw_xi q.1 _).map_eq]
  have h_indep : ∀ p : ι, P (E p ∩ G p) = P (E p) * P (G p) := fun p ↦ by
    let T : Set (Fin 3 × ℕ × ℕ) := {r | ∃ q ∈ S, r = (0, q.1, fext p q.1 + 1 + q.2)}
    let U : Set (Fin 3 × ℕ × ℕ) := Tᶜ
    let EU : Set (U → ℝ) := {z | firstInfFire (reconstructXi U z) 0 Δc = (p.1 : ℕ∞)} ∩
      ⋂ x : Fin N, {z | siteFireCount (reconstructXi U z) 0 Δc x.1 p.1 = (p.2 x).1}
    have hE_pre : (fun ω (s : U) ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) s.1 ω) ⁻¹' EU = E p := by
      ext ω; let Uω : U → ℝ := fun s ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) s.1 ω
      have h_eq : ∀ y j, (y < N → j ≤ fext p y) → reconstructXi U Uω y j = ξ ω y j :=
        fun y j hxj ↦ by
          have hU : (0, y, j) ∈ U := by
            rintro ⟨q, hq, e⟩; rw [Prod.mk.injEq, Prod.mk.injEq] at e
            have := hxj (e.2.1 ▸ hS_lt q hq); rw [e.2.1] at this; omega
          simp [reconstructXi, hU, Uω]
      have h_step : ∀ ξ₁ ξ₂ : ℕ → ℕ → ℝ, (∀ y j, (y < N → j ≤ fext p y) → ξ₁ y j = ξ₂ y j) →
          firstInfFire ξ₁ 0 Δc = (p.1 : ℕ∞) ∧ (∀ x : Fin N, siteFireCount ξ₁ 0 Δc x.1 p.1 =
            (p.2 x).1) → firstInfFire ξ₂ 0 Δc = (p.1 : ℕ∞) ∧
            (∀ x : Fin N, siteFireCount ξ₂ 0 Δc x.1 p.1 = (p.2 x).1) := fun ξ₁ ξ₂ hxy ⟨hκ, hfc⟩ ↦
        let hc := firstInfFire_and_siteFireCount_congr_of_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) (Δ := Δc)
          (k₀ := p.1) fun y j hj ↦ hxy y j fun hy ↦ (by simpa [fext, hy] using hfc ⟨y, hy⟩ :
            siteFireCount ξ₁ 0 Δc y p.1 = fext p y) ▸ hj
        ⟨hc.2.2 hκ, fun x ↦ (hc.2.1 x.1).symm.trans (hfc x)⟩
      simp only [Set.mem_preimage, EU, E, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨h_step _ _ h_eq, h_step _ _ fun y j h ↦ (h_eq y j h).symm⟩
    let GT : Set (T → ℝ) := ⋂ (q : ℕ × ℕ) (hq : q ∈ S),
      {z : T → ℝ | z ⟨(0, q.1, fext p q.1 + 1 + q.2), ⟨q, hq, rfl⟩⟩ ∈ sets q}
    rw [← hE_pre, ← show (fun ω (t : T) ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) t.1 ω) ⁻¹' GT = G p
        from by ext ω; simp [GT, G]]
    exact (IndepFun_iff _ _ _).mp (indepFun_driverCoord_set h U T disjoint_compl_left) _ _
      ⟨EU, measurableSet_firstInfFire_inter_siteFireCount (measurable_reconstructXi U) a N p.1 p.2,
        rfl⟩
      ⟨GT, MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq ↦
        (hsets q hq).preimage (measurable_pi_apply _), rfl⟩
  have hae_lt : ∀ᵐ ω ∂P, firstInfFire (ξ ω) 0 Δc < ⊤ := ae_firstInfFire_lt_top h
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable) (by simp [Δc, ha, measure_univ])
  have hlt_one : P {ω | firstInfFire (ξ ω) 0 Δc < ⊤} = 1 :=
    (measure_congr (by filter_upwards [hae_lt] with ω hω; simp [hω])).trans measure_univ
  have hUnion_E : (⋃ p : ι, E p) = {ω | firstInfFire (ξ ω) 0 Δc < ⊤} := by
    ext ω; simp only [mem_iUnion, E, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨⟨k₀, _⟩, hκ, _⟩ ↦ hκ ▸ ENat.natCast_lt_top k₀, fun hlt ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact ⟨⟨k₀, fun x ↦ ⟨siteFireCount (ξ ω) 0 Δc x.1 k₀,
      Nat.lt_succ_of_le (siteFireCount_le_self _ _ _ _ _)⟩⟩, hk₀.symm, fun _ ↦ rfl⟩
  let Target : Set Ω := ⋂ q ∈ S, (fun ω ↦ shiftedRegrowth (ξ ω) a q.1 q.2) ⁻¹' sets q
  have hTarget_eq : {ω | firstInfFire (ξ ω) 0 Δc < ⊤} ∩ Target = ⋃ p : ι, E p ∩ G p := by
    rw [← hUnion_E]; ext ω; simp only [mem_inter_iff, mem_iUnion, Target, G, mem_iInter,
      Set.mem_preimage]
    have hq_eq : ∀ p : ι, (ω ∈ E p) → ∀ q ∈ S, shiftedRegrowth (ξ ω) a q.1 q.2 =
        ξ ω q.1 (fext p q.1 + 1 + q.2) := fun p hEp q hq ↦ by
      rw [shiftedRegrowth_eq_of_firstInfFire_eq_coe hEp.1,
        show fext p q.1 = siteFireCount (ξ ω) 0 (fun _ _ ↦ a) q.1 p.1 from by
          simpa [fext, hS_lt q hq] using (mem_iInter.mp hEp.2 ⟨q.1, hS_lt q hq⟩).symm]
    exact ⟨fun ⟨⟨p, hEp⟩, hT⟩ ↦ ⟨p, hEp, fun q hq ↦ hq_eq p hEp q hq ▸ hT q hq⟩,
      fun ⟨p, hEp, hGp⟩ ↦ ⟨⟨p, hEp⟩, fun q hq ↦ (hq_eq p hEp q hq).symm ▸ hGp q hq⟩⟩
  have hT_ae : Target =ᵐ[P] {ω | firstInfFire (ξ ω) 0 Δc < ⊤} ∩ Target :=
    hae_lt.mono fun _ hω ↦ ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
  rw [measure_congr hT_ae, hTarget_eq, measure_iUnion (fun _ _ hne ↦ (hE_disj hne).mono
    Set.inter_subset_left Set.inter_subset_left) fun p ↦ (hE_meas p).inter (hG_meas p)]
  simp_rw [h_indep, hPG, ENNReal.tsum_mul_right, ← measure_iUnion hE_disj hE_meas, hUnion_E,
    hlt_one, one_mul]

/-- Distributional coupling after the first infinite fire under `θ = 0`, `Δ ≡ a > 0`:
each shifted regrowth coordinate `shiftedRegrowth (ξ ω) a x j` has law `expMeasure 1`. -/
theorem hasLaw_shiftedRegrowth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a)) (ha : 0 < a)
    (x j : ℕ) :
    HasLaw (fun ω ↦ shiftedRegrowth (ξ ω) a x j) (expMeasure 1) P := by
  refine ⟨(measurable_shiftedRegrowth h.measurable_xi a x j).aemeasurable, ?_⟩
  ext s hs; rw [Measure.map_apply (measurable_shiftedRegrowth h.measurable_xi a x j) hs]
  simpa using measure_shiftedRegrowth_biInter h ha {(x, j)} (sets := fun _ ↦ s) fun _ _ ↦ hs

/-- Mutual independence of the shifted regrowth coordinates `(shiftedRegrowth · a x j)_{x, j}`. -/
theorem iIndepFun_shiftedRegrowth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a)) (ha : 0 < a) :
    iIndepFun (fun (p : ℕ × ℕ) ω ↦ shiftedRegrowth (ξ ω) a p.1 p.2) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  rw [measure_shiftedRegrowth_biInter h ha S hsets]; exact prod_congr rfl fun p hp ↦ by
    rw [← Measure.map_apply (measurable_shiftedRegrowth h.measurable_xi a p.1 p.2) (hsets p hp),
      (hasLaw_shiftedRegrowth h ha p.1 p.2).map_eq]

/-- Distributional coupling after the first infinite fire under `θ = 0`, `Δ ≡ a > 0`:
the shifted post-infinite-fire regrowth array `shiftedRegrowth (ξ ω) a` is an
`IsIndepForestFire` process with `θ = 0` and `Δ = 0`. -/
theorem isIndepForestFire_shiftedRegrowth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a)) (ha : 0 < a) :
    IsIndepForestFire P (fun ω ↦ shiftedRegrowth (ξ ω) a) 0 0 := by
  have := h.isProbabilityMeasure
  let ξ' := fun ω ↦ shiftedRegrowth (ξ ω) a
  have hind_drv : iIndepFun (driverCoord ξ' 0 0) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    classical
    have hval : ∀ p : Fin 3 × ℕ × ℕ, p.1 ≠ 0 → ∀ ω, driverCoord ξ' 0 0 p ω = 0 := by
      rintro ⟨i, x, j⟩ hne ω; fin_cases i <;> [exact False.elim (hne rfl);
        exact driverCoord_one _ _ _ _ _ _; exact driverCoord_two _ _ _ _ _ _]
    by_cases hall0 : ∀ p ∈ S, p.1 ≠ 0 → (0 : ℝ) ∈ sets p
    · let S₀ := (S.filter fun p : Fin 3 × ℕ × ℕ ↦ p.1 = 0).image Prod.snd
      have hinter : (⋂ p ∈ S, driverCoord ξ' 0 0 p ⁻¹' sets p) =
          ⋂ q ∈ S₀, (fun ω ↦ ξ' ω q.1 q.2) ⁻¹' sets (0, q) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
        refine ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; have h1 := h p (mem_filter.mp hp).1
          rwa [show p = (0, p.2) from Prod.ext (mem_filter.mp hp).2 rfl, driverCoord_zero] at h1
        · by_cases hp0 : p.1 = 0
          · rw [show p = (0, p.2) from Prod.ext hp0 rfl, driverCoord_zero]
            exact h p.2 (mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp0⟩, rfl⟩)
          · rw [hval p hp0 ω]; exact hall0 p hp hp0
      have hsub : S₀.image (fun q : ℕ × ℕ ↦ (0, q)) ⊆ S := by
        rintro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        obtain ⟨⟨i, x, j⟩, hr, rfl⟩ := mem_image.mp hq
        obtain ⟨hrS, rfl : i = 0⟩ := mem_filter.mp hr; exact hrS
      have hprod : (∏ p ∈ S, P (driverCoord ξ' 0 0 p ⁻¹' sets p)) =
          ∏ q ∈ S₀, P ((fun ω ↦ ξ' ω q.1 q.2) ⁻¹' sets (0, q)) := by
        rw [← prod_subset hsub fun p hp hnot ↦ by
            have hne : p.1 ≠ 0 := fun h0 ↦ hnot (mem_image.mpr ⟨p.2, mem_image.mpr
              ⟨p, Finset.mem_filter.mpr ⟨hp, h0⟩, rfl⟩, Prod.ext h0.symm rfl⟩)
            rw [show driverCoord ξ' 0 0 p ⁻¹' sets p = Set.univ from Set.eq_univ_of_forall fun ω ↦
              by change driverCoord ξ' 0 0 p ω ∈ sets p; rw [hval p hne ω]; exact hall0 p hp hne,
              measure_univ],
          prod_image fun _ _ _ _ e ↦ (Prod.mk.inj e).2]
        exact prod_congr rfl fun q _ ↦ by
          rw [show driverCoord ξ' 0 0 (0, q) = fun ω ↦ ξ' ω q.1 q.2 from by
            ext ω; exact driverCoord_zero _ _ _ _ _ ω]
      rw [hinter, hprod]; exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_shiftedRegrowth h ha) S₀ fun q hq ↦
          let ⟨p, hp, e⟩ := mem_image.mp hq
          e ▸ (show (0, p.2) = p from Prod.ext (mem_filter.mp hp).2.symm rfl) ▸
            hsets p (mem_filter.mp hp).1
    · push Not at hall0; obtain ⟨p₀, hp₀, hp₀_ne, hp₀_not⟩ := hall0
      have hpre0 : driverCoord ξ' 0 0 p₀ ⁻¹' sets p₀ = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hmem ↦ hp₀_not (hval p₀ hp₀_ne ω ▸ hmem)
      have hinter0 : (⋂ p ∈ S, driverCoord ξ' 0 0 p ⁻¹' sets p) = ∅ :=
        Set.eq_empty_of_subset_empty fun _ hω ↦ hpre0 ▸ Set.mem_iInter₂.mp hω p₀ hp₀
      rw [hinter0, measure_empty, prod_eq_zero hp₀ (by rw [hpre0, measure_empty])]
  exact isIndepForestFire_of_iIndepFun (fun x j ↦ measurable_shiftedRegrowth h.measurable_xi a x j)
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const) hind_drv
    (hasLaw_shiftedRegrowth h ha) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Almost-sure existence and uniqueness of the infinite origin fire in the instant-burning
constant-delay regime (`θ = 0`, `Δ ≡ a > 0`). -/
theorem ae_existsUnique_fireReach_eq_top_const_delay {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a))
    (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∃! k : ℕ, fireReach (ξ ω) 0 (fun _ _ ↦ a) k = ⊤ := by
  have := h.isProbabilityMeasure
  have hae_ex := ae_firstInfFire_lt_top h
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable) (by simp [ha, measure_univ])
  have hsh : IsIndepForestFire P (fun ω ↦ shiftedRegrowth (ξ ω) a) 0 0 :=
    isIndepForestFire_shiftedRegrowth h ha
  have hae_fin := ae_forall_fireReach_lt_top_zero_delta hsh
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable
  filter_upwards [hae_ex, hae_fin,
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos x j] with ω hlt hfin hξω
  obtain ⟨κ₀, hκ⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  obtain ⟨hk₀_top, hk₀_min⟩ := (firstInfFire_eq_coe_iff (ξ ω) 0 (fun _ _ ↦ a) κ₀).mp hκ.symm
  refine ⟨κ₀, hk₀_top, fun k hk ↦ ?_⟩
  rcases lt_trichotomy k κ₀ with hlt_k | rfl | hgt_k
  · exact False.elim (hk₀_min k hlt_k hk)
  · rfl
  · exact False.elim ((hfin (k - (κ₀ + 1))).ne ((fireReach_eq_top_iff _ _ _ _).mpr fun x ↦
      (fireReaches_const_delay_add_iff hξω hκ.symm x _).mp
        ((show k = κ₀ + 1 + (k - (κ₀ + 1)) by omega) ▸
          (fireReach_eq_top_iff (ξ ω) 0 (fun _ _ ↦ a) k).mp hk x)))

/-- Concrete intended-domain witness for constant-delay uniqueness on `ForestFireSample` with
`θ = 0` and constant positive spreading delay `a > 0`. -/
theorem ae_existsUnique_fireReach_eq_top_const_delay_sample {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂(forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun _ _ ↦ Measure.dirac a)),
      ∃! k : ℕ, fireReach (sampleXi ω) 0 (fun _ _ ↦ a) k = ⊤ := by
  let P := forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun _ _ ↦ Measure.dirac a)
  have h1 : IsIndepForestFire P sampleXi sampleTheta sampleDelta :=
    isIndepForestFire_forestFireMeasure _ _ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [ha.le])
  have h2 : IsIndepForestFire P sampleXi 0 sampleDelta := isIndepForestFire_zero_theta h1
  have h3 : IsIndepForestFire P sampleXi 0 (fun _ _ _ ↦ a) :=
    isIndepForestFire_const_delta h2 ha.le
  exact ae_existsUnique_fireReach_eq_top_const_delay h3 ha

end ConstantDelayCoupling

/-! ### 3. First-Fire Infinite-Spread Probability and Approximation -/

section FirstFireProbabilityAndApprox

/-- Exact integral formula for the probability that the first origin fire (`κ₀ = 0`) propagates to
infinity under `θ = 0`, `Δ ≡ a > 0`. -/
theorem probReal_firstInfFire_eq_zero_const_delay {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a))
    (ha : 0 < a) :
    P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} = constDelayFirstInfProb a := by
  have := h.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ ξ ω (k + 1) 0
  let S : ℕ → Ω → ℝ := fun k ω ↦ max 0 (ξ ω 0 0) + a * ((k + 1 : ℕ) : ℝ)
  let T₁ : Set (Fin 3 × ℕ × ℕ) := {p | ∃ k, p = (0, k + 1, 0)}
  let T₂ : Set (Fin 3 × ℕ × ℕ) := {(0, 0, 0)}
  have hind_X : iIndepFun X P := by
    rw [show X = fun k ω ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) (0, k + 1, 0) ω from by
      ext; rw [driverCoord_zero]]
    exact h.iIndepFun_precomp fun _ _ e ↦ by
      simp only [Prod.mk.injEq, true_and, and_true] at e; omega
  have hind_XS : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ S k ω) P := by
    rw [show (fun ω k ↦ X k ω) = (fun (z : T₁ → ℝ) k ↦ z ⟨(0, k + 1, 0), ⟨k, rfl⟩⟩) ∘
          fun ω (p : T₁) ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) p.1 ω from by ext; simp [X],
      show (fun ω k ↦ S k ω) = (fun (z : T₂ → ℝ) k ↦ max 0 (z ⟨(0, 0, 0), rfl⟩) +
          a * ((k + 1 : ℕ) : ℝ)) ∘ fun ω (p : T₂) ↦ driverCoord ξ 0 (fun _ _ _ ↦ a) p.1 ω
        from by ext; simp [S]]
    exact (indepFun_driverCoord_set h T₁ T₂
      (disjoint_left.mpr fun p ⟨k, hk⟩ h2 ↦ by
        rw [hk] at h2; simp only [T₂, mem_singleton_iff, Prod.mk.injEq] at h2; omega)).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (measurable_pi_iff.mpr fun _ ↦
        (measurable_const.max (measurable_pi_apply _)).add measurable_const)
  have hfub := measureReal_forall_le_eq_integral_seqProdProb (S := S) hind_X
    (fun k ↦ h.hasLaw_xi (k + 1) 0)
    (fun _ ↦ (measurable_const.max (h.measurable_xi 0 0)).add measurable_const)
    (fun _ _ ↦ add_nonneg (le_max_left 0 _) (mul_nonneg ha.le (Nat.cast_nonneg _))) hind_XS
  have hset_ae : ({ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} : Set Ω) =ᵐ[P]
      {ω | ∀ k : ℕ, X k ω ≤ S k ω} := (h.ae_xi_pos 0 0).mono fun ω hξ0 ↦ by
    simp only [mem_ofPred_eq, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, firstInfFire_eq_coe_iff,
      fireReach_eq_top_iff, forall_fireReaches_zero_const_delay_iff]
    simp [X, S, max_eq_right hξ0.le]
  rw [measureReal_congr hset_ae, hfub,
    show (fun ω ↦ seqProdProb (fun k ↦ 1 - Real.exp (-S k ω))) =
      fun ω ↦ seqProdProb (fun k ↦ 1 - Real.exp (-max 0 (ξ ω 0 0) - a * ((k + 1 : ℕ) : ℝ)))
      from by ext ω; congr 1; ext k; congr 2; dsimp only [S]; ring]
  exact integral_seqProdProb_max_zero_eq_constDelayFirstInfProb (h.hasLaw_xi 0 0) ha.le

/-- Two-sided bounds on `P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0}` for `a > 0`. -/
theorem probReal_firstInfFire_eq_zero_const_delay_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a))
    (ha : 0 < a) :
    1 - 1 / (2 * (Real.exp a - 1)) ≤ P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} ∧
      P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} ≤
        (Real.exp a - 1) * (1 - Real.exp (-1 / (Real.exp a - 1))) := by
  rw [probReal_firstInfFire_eq_zero_const_delay h ha]
  exact ⟨one_sub_one_div_two_mul_exp_sub_one_le_constDelayFirstInfProb ha,
    constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp ha⟩

/-- Large-`a` asymptotic limit: as `a → ∞`,
`P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} - (1 - 1 / (2 * (exp a - 1))) → 0`. -/
theorem tendsto_probReal_firstInfFire_eq_zero_const_delay_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) :
    Tendsto (fun a : ℝ ↦ P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} -
      (1 - 1 / (2 * (Real.exp a - 1)))) atTop (𝓝 0) := by
  have h0 : IsIndepForestFire P ξ 0 Δ := isIndepForestFire_zero_theta h
  refine tendsto_constDelayFirstInfProb_sub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha_ff : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a) := isIndepForestFire_const_delta h0 ha.le
  rw [probReal_firstInfFire_eq_zero_const_delay ha_ff ha]

/-- Analytic approximation `1 - (exp (-a) + exp (-2 * a)) / 2 - exp (-3 * a) / 6` for
`constDelayFirstInfProb a`. -/
noncomputable def approxFirstInfProb (a : ℝ) : ℝ :=
  1 - (Real.exp (-a) + Real.exp (-2 * a)) / 2 - Real.exp (-3 * a) / 6

/-- Definitional expansion of `approxFirstInfProb`. -/
theorem approxFirstInfProb_def (a : ℝ) :
    approxFirstInfProb a =
      1 - (Real.exp (-a) + Real.exp (-2 * a)) / 2 - Real.exp (-3 * a) / 6 := by rfl

private noncomputable def eulerCoeff (r : ℝ) : ℕ → ℝ
  | 0 => 1 | j + 1 => eulerCoeff r j * r ^ (j + 1) / (1 - r ^ (j + 1))
private noncomputable def eulerPoly (r : ℝ) (J : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * eulerCoeff r j * v ^ j
private noncomputable def eulerIntegral (r : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * eulerCoeff r j / ((j : ℝ) + 1)

private lemma eulerCoeff_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    0 ≤ eulerCoeff r j := by
  induction j with | zero => simp [eulerCoeff] | succ j ih =>
    exact div_nonneg (mul_nonneg ih (pow_nonneg hr0 _)) (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))

private lemma eulerPoly_step {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) (v : ℝ) :
    (1 - v * r) * eulerPoly r J (v * r) =
      eulerPoly r J v - (-1 : ℝ) ^ J * eulerCoeff r J * r ^ (J + 1) * v ^ (J + 1) := by
  induction J with | zero => simp [eulerPoly, eulerCoeff]; ring | succ J ih =>
    have hne : 1 - r ^ (J + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero J))).ne'
    have hc : (eulerCoeff r J + eulerCoeff r (J + 1)) * r ^ (J + 1) = eulerCoeff r (J + 1) := by
      dsimp only [eulerCoeff]; field_simp [hne]; ring
    have hsp : ∀ x, eulerPoly r (J + 1) x =
        eulerPoly r J x + (-1 : ℝ) ^ (J + 1) * eulerCoeff r (J + 1) * x ^ (J + 1) :=
      fun x ↦ by simp [eulerPoly, sum_range_succ]
    rw [hsp, hsp, mul_add, ih, show (v * r) ^ (J + 1) = r ^ (J + 1) * v ^ (J + 1) by
        rw [mul_pow]; ring, show (-1 : ℝ) ^ (J + 1) = -(-1 : ℝ) ^ J by rw [pow_succ']; ring]
    linear_combination (-(-1 : ℝ) ^ J * v ^ (J + 1)) * hc

private lemma eulerPoly_sandwich {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) :
    (Odd J → eulerPoly r J v ≤ seqProdProb (fun k ↦ 1 - v * r ^ (k + 1))) ∧
      (Even J → seqProdProb (fun k ↦ 1 - v * r ^ (k + 1)) ≤ eulerPoly r J v) := by
  let T : ℕ → (ℝ → ℝ) → ℝ → ℝ := fun n f w ↦
    (∏ k ∈ range n, (1 - w * r ^ (k + 1))) * f (w * r ^ n)
  have hT : ∀ n f w, T (n + 1) f w = (1 - w * r) * T n f (w * r) := fun n f w ↦ by
    have hp : ∏ k ∈ range n, (1 - w * r ^ (k + 1 + 1)) =
        ∏ k ∈ range n, (1 - (w * r) * r ^ (k + 1)) :=
      prod_congr rfl fun k _ ↦ by rw [show k + 1 + 1 = (k + 1) + 1 by ring, pow_succ']; ring
    dsimp only [T]; rw [prod_range_succ', hp, pow_one,
      show w * r ^ (n + 1) = (w * r) * r ^ n by rw [pow_succ']; ring]; ring
  have hlim : Tendsto (fun n ↦ T n (eulerPoly r J) v) atTop
      (𝓝 (seqProdProb (fun k ↦ 1 - v * r ^ (k + 1)))) := by
    have hp : ∀ k : ℕ, 1 - v * r ^ (k + 1) ∈ Set.Icc 0 1 := fun k ↦
      ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hv.2 (pow_nonneg hr0 _)).trans
        (by simpa using pow_le_one₀ hr0 hr1.le (n := k + 1))),
        sub_le_self 1 (mul_nonneg hv.1 (pow_nonneg hr0 _))⟩
    dsimp only [T]; rw [← mul_one (seqProdProb _)]
    refine (tendsto_prod_range_seqProdProb hp).mul ?_
    rw [← show eulerPoly r J 0 = 1 from by rw [eulerPoly, sum_range_succ']; simp [eulerCoeff]]
    exact ((continuous_finsetSum _ fun _ _ ↦ (continuous_pow _).const_mul _).tendsto 0).comp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul v)
  have hcJ := eulerCoeff_nonneg hr0 hr1 J
  have h_iter : ∀ s : ℝ, 0 ≤ s * (-1 : ℝ) ^ J * eulerCoeff r J → ∀ n : ℕ,
      ∀ w ∈ Set.Icc (0 : ℝ) 1, s * T n (eulerPoly r J) w ≤ s * eulerPoly r J w := fun s hs n ↦ by
    induction n with | zero => intro w _; simp [T] | succ n ih =>
      intro w hw
      have h1 := mul_le_mul_of_nonneg_left
        (ih (w * r) ⟨mul_nonneg hw.1 hr0, by nlinarith [hw.2]⟩)
        (sub_nonneg.mpr (show w * r ≤ 1 by nlinarith [hw.2]))
      have h2 : (1 - w * r) * (s * eulerPoly r J (w * r)) =
          s * eulerPoly r J w - s * ((-1 : ℝ) ^ J * eulerCoeff r J) *
            (r ^ (J + 1) * w ^ (J + 1)) := by
        rw [show (1 - w * r) * (s * eulerPoly r J (w * r)) =
          s * ((1 - w * r) * eulerPoly r J (w * r)) by ring, eulerPoly_step hr0 hr1 J w]; ring
      have h3 : 0 ≤ s * ((-1 : ℝ) ^ J * eulerCoeff r J) * (r ^ (J + 1) * w ^ (J + 1)) :=
        mul_nonneg (by simpa [mul_assoc] using hs)
          (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hw.1 _))
      linarith [show s * T (n + 1) (eulerPoly r J) w =
        (1 - w * r) * (s * T n (eulerPoly r J) (w * r)) from by rw [hT]; ring]
  refine ⟨fun ho ↦ ?_, fun he ↦ le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
      simpa using h_iter 1 (by rw [he.neg_one_pow]; linarith) n v hv)⟩
  have hle := le_of_tendsto (hlim.const_mul (-1))
    (Eventually.of_forall fun n ↦ h_iter (-1) (by rw [ho.neg_one_pow]; linarith) n v hv)
  linarith

private lemma eulerIntegral_sandwich {a : ℝ} (ha : 0 < a) (J : ℕ) :
    (Odd J → eulerIntegral (Real.exp (-a)) J ≤ constDelayFirstInfProb a) ∧
      (Even J → constDelayFirstInfProb a ≤ eulerIntegral (Real.exp (-a)) J) := by
  set r := Real.exp (-a); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have heq : ∀ j : ℕ, (fun u : ℝ ↦ (Real.exp (-u)) ^ j) = fun u ↦ Real.exp (-(j : ℝ) * u) :=
    fun j ↦ by ext u; rw [← Real.exp_nat_mul]; congr 1; ring
  have hint : ∀ j : ℕ, Integrable (fun u : ℝ ↦ (Real.exp (-u)) ^ j) (expMeasure 1) := fun j ↦
    (heq j).symm ▸ (TauCeti.Probability.integrable_exp_mul_expMeasure_iff
      (r := 1) (t := -(j : ℝ)) one_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hP_int : Integrable (fun u ↦ eulerPoly r J (Real.exp (-u))) (expMeasure 1) :=
    integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _
  have hP_eq : ∫ u, eulerPoly r J (Real.exp (-u)) ∂(expMeasure 1) = eulerIntegral r J := by
    simp only [eulerPoly, eulerIntegral]; rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
    refine sum_congr rfl fun j _ ↦ ?_
    have hm := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -(j : ℝ)) one_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [mgf, sub_neg_eq_add, add_comm 1 (j : ℝ)] at hm
    rw [integral_const_mul, heq j, show ∫ x, Real.exp (-(j : ℝ) * x) ∂(expMeasure 1) =
      1 / ((j : ℝ) + 1) from by simpa [id_eq] using hm, mul_one_div]
  let Fc : ℝ → ℝ := fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-max 0 u - a * ((k + 1 : ℕ) : ℝ)))
  have h0 : ∀ k u, 0 ≤ 1 - Real.exp (-max 0 u - a * ((k + 1 : ℕ) : ℝ)) := fun k u ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [le_max_left 0 u, mul_nonneg ha.le (Nat.cast_nonneg (k + 1))]))
  have hF_int : Integrable Fc (expMeasure 1) := Integrable.of_bound
    (measurable_seqProdProb (fun _ ↦ measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.max measurable_id).neg.sub measurable_const)))
      fun k u ↦ ⟨h0 k u, sub_le_self 1 (Real.exp_nonneg _)⟩).aestronglyMeasurable 1
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (seqProdProb_nonneg fun k ↦ h0 k u)]
      exact seqProdProb_le_one fun k ↦ h0 k u)
  have hF_ae : Fc =ᵐ[expMeasure 1]
      fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-u) * r ^ (k + 1)) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun u hu ↦ by
      dsimp only [Fc]; congr 1; ext k; congr 1
      rw [max_eq_right hu.le, show -u - a * ((k + 1 : ℕ) : ℝ) = (-u) + (k + 1 : ℕ) * (-a) by ring,
        Real.exp_add, Real.exp_nat_mul]
  have hc_eq : constDelayFirstInfProb a = ∫ u, Fc u ∂(expMeasure 1) := by
    rw [constDelayFirstInfProb_def]; exact integral_congr_ae
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun u hu ↦ by simp [Fc, max_eq_right hu.le])
  have h_ae : ∀ᵐ u ∂(expMeasure 1), Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hu ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  exact ⟨fun ho ↦ hc_eq ▸ hP_eq ▸ integral_mono_ae hP_int hF_int
      (hF_ae.mp (h_ae.mono fun _ hc hu ↦ hu ▸ (eulerPoly_sandwich hr0 hr1 J hc).1 ho)),
    fun he ↦ hc_eq ▸ hP_eq ▸ integral_mono_ae hF_int hP_int
      (hF_ae.mp (h_ae.mono fun _ hc hu ↦ hu ▸ (eulerPoly_sandwich hr0 hr1 J hc).2 he))⟩

private lemma eulerCoeff_mul_prod_range {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    eulerCoeff r j * ∏ k ∈ range j, (1 - r ^ (k + 1)) = r ^ (j * (j + 1) / 2) := by
  induction j with | zero => simp [eulerCoeff] | succ j ih =>
    have hne : 1 - r ^ (j + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j))).ne'
    have htri : j * (j + 1) / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
      apply Nat.eq_of_mul_eq_mul_left zero_lt_two
      rw [mul_add, Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd,
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (j + 1)).two_dvd]; ring
    rw [prod_range_succ, eulerCoeff, show (eulerCoeff r j * r ^ (j + 1) / (1 - r ^ (j + 1))) *
      ((∏ k ∈ range j, (1 - r ^ (k + 1))) * (1 - r ^ (j + 1))) =
      (eulerCoeff r j * ∏ k ∈ range j, (1 - r ^ (k + 1))) * r ^ (j + 1) by field_simp [hne],
      ih, ← pow_add, htri]

private def zpolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: zpolyAdd p q
private def zpolyScale (c : ℤ) : List ℤ → List ℤ
  | [] => [] | a :: p => (c * a) :: zpolyScale c p
private def zpolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p, q => zpolyAdd (zpolyScale a q) (0 :: zpolyMul p q)
private def zpolyPow (p : List ℤ) : ℕ → List ℤ | 0 => [1] | n + 1 => zpolyMul p (zpolyPow p n)
private noncomputable def zpolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0 | a :: p, x => (a : ℝ) + x * zpolyEval p x
private def zpolyMobius (num den : ℤ) : List ℤ → List ℤ
  | [] => [] | a :: r => zpolyAdd (zpolyScale a (zpolyPow [den, den] r.length))
      (zpolyMul [0, num] (zpolyMobius num den r))
private def zxPow : ℕ → List ℤ | 0 => [1] | n + 1 => 0 :: zxPow n
private def zOneSubXPow (k : ℕ) : List ℤ := zpolyAdd [1] (zpolyScale (-1) (zxPow k))
private def zProdFrom (a : ℕ) : ℕ → List ℤ
  | 0 => [1] | n + 1 => zpolyMul (zOneSubXPow (a + 1 + n)) (zProdFrom a n)

private lemma zpolyEval_add (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolyAdd p q) x = zpolyEval p x + zpolyEval q x := by
  induction p generalizing q with | nil => simp [zpolyAdd, zpolyEval] | cons _ _ ih =>
    cases q with | nil => simp [zpolyAdd, zpolyEval] | cons _ _ =>
      simp only [zpolyAdd, zpolyEval, ih, Int.cast_add]; ring
private lemma zpolyEval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    zpolyEval (zpolyScale c p) x = (c : ℝ) * zpolyEval p x := by
  induction p with | nil => simp [zpolyScale, zpolyEval] | cons _ _ ih =>
    simp only [zpolyScale, zpolyEval, ih, Int.cast_mul]; ring
private lemma zpolyEval_mul (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolyMul p q) x = zpolyEval p x * zpolyEval q x := by
  induction p with | nil => simp [zpolyMul, zpolyEval] | cons _ _ ih =>
    simp only [zpolyMul, zpolyEval, zpolyEval_add, zpolyEval_scale, ih, Int.cast_zero, zero_add]
    ring
private lemma zpolyEval_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    zpolyEval (zpolyPow p n) x = (zpolyEval p x) ^ n := by
  induction n with | zero => simp [zpolyPow, zpolyEval] | succ _ ih =>
    simp [zpolyPow, zpolyEval_mul, ih, pow_succ']
private lemma zpolyEval_zxPow (n : ℕ) (r : ℝ) : zpolyEval (zxPow n) r = r ^ n := by
  induction n with | zero => simp [zxPow, zpolyEval] | succ _ ih =>
    simp [zxPow, zpolyEval, ih, pow_succ']
private lemma zpolyEval_zProdFrom (a n : ℕ) (r : ℝ) :
    zpolyEval (zProdFrom a n) r = ∏ k ∈ range n, (1 - r ^ (a + 1 + k)) := by
  induction n with | zero => simp [zProdFrom, zpolyEval] | succ _ ih =>
    simp only [zProdFrom, zpolyEval_mul, zOneSubXPow, zpolyEval_add, zpolyEval_scale,
      zpolyEval_zxPow, zpolyEval, ih, prod_range_succ]; ring

private lemma zpolyEval_mobius (num den : ℤ) (p : List ℤ) {u : ℝ}
    (hd0 : (den : ℝ) * (1 + u) ≠ 0) :
    zpolyEval (zpolyMobius num den p) u = ((den : ℝ) * (1 + u)) ^ (p.length - 1) *
      zpolyEval p ((num : ℝ) * u / ((den : ℝ) * (1 + u))) := by
  induction p with | nil => simp [zpolyMobius, zpolyEval] | cons a rest ih =>
    have hd : zpolyEval [den, den] u = (den : ℝ) * (1 + u) := by simp [zpolyEval]; ring
    have hn : zpolyEval [0, num] u = (num : ℝ) * u := by simp [zpolyEval]; ring
    cases rest with
    | nil => simp [zpolyMobius, zpolyPow, zpolyScale, zpolyMul, zpolyAdd, zpolyEval]
    | cons b rest' =>
      rw [zpolyMobius, zpolyEval_add, zpolyEval_scale, zpolyEval_pow, zpolyEval_mul, hd, hn, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      set w := (den : ℝ) * (1 + u); set Z := zpolyEval (b :: rest') ((num : ℝ) * u / w)
      change _ = w ^ rest'.length * w * ((a : ℝ) + (num : ℝ) * u / w * Z)
      rw [pow_succ w, mul_add, show w ^ rest'.length * w * ((num : ℝ) * u / w * Z) =
        w ^ rest'.length * (w * ((num : ℝ) * u / w) * Z) by ring, mul_div_cancel₀ _ hd0]; ring

private lemma zpolyEval_nonneg_of_mobius {num den : ℤ} {p : List ℤ} (hnum : 0 < num)
    (hden : 0 < den) (hmob : (zpolyMobius num den p).all (0 ≤ ·) = true) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < (num : ℝ) / (den : ℝ)) : 0 ≤ zpolyEval p r := by
  have hall : ∀ (q : List ℤ) {x : ℝ}, q.all (0 ≤ ·) = true → 0 ≤ x → 0 ≤ zpolyEval q x := by
    intro q; induction q with | nil => intro _ _ _; simp [zpolyEval] | cons a s ih =>
      intro x hq hx; have hm := List.all_eq_true.mp hq
      exact add_nonneg (Int.cast_nonneg (of_decide_eq_true (hm a List.mem_cons_self)))
        (mul_nonneg hx (ih (List.all_eq_true.mpr fun b hb ↦ hm b (List.mem_cons_of_mem a hb)) hx))
  have hnumR : (0 : ℝ) < num := Int.cast_pos.mpr hnum
  have hdenR : (0 : ℝ) < den := Int.cast_pos.mpr hden
  have hRr : 0 < (num : ℝ) / (den : ℝ) - r := sub_pos.mpr hr1
  have hne : (num : ℝ) - r * (den : ℝ) ≠ 0 := by nlinarith [(lt_div_iff₀ hdenR).mp hr1]
  let u : ℝ := r / ((num : ℝ) / (den : ℝ) - r)
  have h1u : 1 + u = ((num : ℝ) / (den : ℝ)) / ((num : ℝ) / (den : ℝ) - r) := by
    dsimp only [u]; field_simp [hRr.ne']; ring
  have hW : 0 < (den : ℝ) * (1 + u) := by rw [h1u]; positivity
  have hr_eq : (num : ℝ) * u / ((den : ℝ) * (1 + u)) = r := by
    rw [h1u]; dsimp only [u]; field_simp [hnumR.ne', hdenR.ne', hRr.ne', hne]
  have hev := hall _ hmob (div_nonneg hr0 hRr.le)
  rw [zpolyEval_mobius num den p hW.ne', hr_eq] at hev
  exact nonneg_of_mul_nonneg_right hev (pow_pos hW _)

private def zEulerPolyAux (M J : ℕ) : ℕ → List ℤ
  | 0 => zpolyScale (M : ℤ) (zProdFrom 0 J)
  | j + 1 => zpolyAdd (zEulerPolyAux M J j)
      (zpolyScale ((-1 : ℤ) ^ (j + 1) * ((M : ℤ) / ((j : ℤ) + 2)))
        (zpolyMul (zxPow ((j + 1) * (j + 2) / 2)) (zProdFrom (j + 1) (J - (j + 1)))))

private lemma zpolyEval_zEulerPolyAux (M J m : ℕ) (hm : m ≤ J)
    (hdiv : ∀ j ≤ J, ((j : ℤ) + 1) ∣ (M : ℤ)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    zpolyEval (zEulerPolyAux M J m) r = (M : ℝ) * eulerIntegral r m *
      ∏ k ∈ range J, (1 - r ^ (k + 1)) := by
  simp only [eulerIntegral]; induction m with
  | zero =>
    simp only [zEulerPolyAux, zpolyEval_scale, zpolyEval_zProdFrom, zero_add, range_one,
      sum_singleton, pow_zero, CharP.cast_eq_zero, div_one, eulerCoeff, mul_one]
    simp_rw [Nat.add_comm 1 _]; push_cast; ring
  | succ j ih =>
    obtain ⟨q, hq⟩ := hdiv (j + 1) hm
    have hq' : (M : ℤ) = q * ((j : ℤ) + 2) := by
      rw [hq, show ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 by omega, mul_comm]
    have hq_r : (q : ℝ) = (M : ℝ) / ((j : ℝ) + 2) := by
      have := congrArg (Int.cast (R := ℝ)) hq'; push_cast at this ⊢
      exact (eq_div_iff (by positivity : (j : ℝ) + 2 ≠ 0)).mpr this.symm
    have hsplit : (∏ k ∈ range J, (1 - r ^ (k + 1))) = (∏ k ∈ range (j + 1), (1 - r ^ (k + 1))) *
        ∏ k ∈ range (J - (j + 1)), (1 - r ^ (j + 1 + 1 + k)) := by
      conv_lhs => rw [show J = (j + 1) + (J - (j + 1)) by omega, prod_range_add]
      congr 1; exact prod_congr rfl fun k _ ↦ by ring_nf
    rw [zEulerPolyAux, zpolyEval_add, ih (Nat.le_of_succ_le hm), zpolyEval_scale, zpolyEval_mul,
      zpolyEval_zxPow, zpolyEval_zProdFrom, hq',
      Int.mul_ediv_cancel _ (by omega : (j : ℤ) + 2 ≠ 0)]
    conv_rhs => rw [sum_range_succ, mul_add, add_mul]
    congr 1; push_cast; rw [hq_r, hsplit, show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring,
      show r ^ ((j + 1) * (j + 2) / 2) = eulerCoeff r (j + 1) *
          ∏ k ∈ range (j + 1), (1 - r ^ (k + 1)) by
        simpa [Nat.add_assoc] using (eulerCoeff_mul_prod_range hr0 hr1 (j + 1)).symm]; ring

private def zApprox : List ℤ := [6, -3, -3, -1]
private def zPUpper (c : ℤ) : List ℤ := zpolyAdd (zpolyScale (100 + c) (zEulerPolyAux 60 5 5))
  (zpolyScale (-1000) (zpolyMul zApprox (zProdFrom 0 5)))
private def zPLower (c : ℤ) : List ℤ :=
  zpolyAdd (zpolyScale (7 * c) (zpolyMul (zEulerPolyAux 60 5 5) (zOneSubXPow 6)))
    (zpolyAdd (zpolyScale 7000 (zpolyMul zApprox (zProdFrom 0 6)))
      (zpolyScale (-100) (zEulerPolyAux 420 6 6)))

private lemma zP_eval_ident {a : ℝ} (ha : 0 < a) (c : ℤ) :
    let r := Real.exp (-a); let D5 := ∏ k ∈ range 5, (1 - r ^ (k + 1))
    let D6 := ∏ k ∈ range 6, (1 - r ^ (k + 1))
    zpolyEval (zPUpper c) r =
        60 * ((100 + (c : ℝ)) * eulerIntegral r 5 - 100 * approxFirstInfProb a) * D5 ∧
      zpolyEval (zPLower c) r = 420 * ((c : ℝ) * eulerIntegral r 5 +
        100 * approxFirstInfProb a - 100 * eulerIntegral r 6) * D6 := by
  set r := Real.exp (-a); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE5 := zpolyEval_zEulerPolyAux 60 5 5 le_rfl
    (fun j _ ↦ by interval_cases j <;> decide) hr0 hr1
  have hE6 := zpolyEval_zEulerPolyAux 420 6 6 le_rfl
    (fun j _ ↦ by interval_cases j <;> decide) hr0 hr1
  have hApp : zpolyEval zApprox r = 6 * approxFirstInfProb a := by
    rw [approxFirstInfProb_def, show Real.exp (-2 * a) = r ^ 2 by
        rw [show r = Real.exp (-a) from rfl, ← Real.exp_nat_mul]; congr 1; ring,
      show Real.exp (-3 * a) = r ^ 3 by
        rw [show r = Real.exp (-a) from rfl, ← Real.exp_nat_mul]; congr 1; ring]
    simp only [zApprox, zpolyEval]; ring
  have hD6 : (∏ k ∈ range 5, (1 - r ^ (k + 1))) * (1 - r ^ 6) =
      ∏ k ∈ range 6, (1 - r ^ (k + 1)) := (prod_range_succ (fun k ↦ 1 - r ^ (k + 1)) 5).symm
  refine ⟨?_, ?_⟩
  · simp only [zPUpper, zpolyEval_add, zpolyEval_scale, zpolyEval_mul, hE5, hApp,
      zpolyEval_zProdFrom, zero_add]; simp_rw [Nat.add_comm 1 _]; push_cast; ring
  · simp only [zPLower, zpolyEval_add, zpolyEval_scale, zpolyEval_mul, hE5, hE6, hApp,
      zpolyEval_zProdFrom, zOneSubXPow, zpolyEval_zxPow, zpolyEval, zero_add]
    simp_rw [Nat.add_comm 1 _]; push_cast
    linear_combination (420 * (c : ℝ) * eulerIntegral r 5) * hD6

private lemma abs_approxFirstInfProb_sub_div_le_of_cert {a x lo : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hxa : x ≤ a) (hlo_pos : 0 < lo)
    (hlo : lo ≤ ∑ k ∈ range 4, x ^ k / (Nat.factorial k : ℝ)) {num den c : ℤ}
    (hc : 0 ≤ c) (hnum : 0 < num) (hden : 0 < den) (hb : lo⁻¹ < (num : ℝ) / (den : ℝ))
    (hup : (zpolyMobius num den (zPUpper c)).all (0 ≤ ·) = true)
    (hlo_p : (zpolyMobius num den (zPLower c)).all (0 ≤ ·) = true) :
    |approxFirstInfProb a - constDelayFirstInfProb a| / constDelayFirstInfProb a ≤
      (c : ℝ) / 100 := by
  have hI_pos := (constDelayFirstInfProb_mem_Ioo ha).1; set r := Real.exp (-a)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_lt : r < (num : ℝ) / (den : ℝ) := by
    have hle := Real.exp_le_exp.mpr (neg_le_neg hxa)
    rw [Real.exp_neg, Real.exp_neg] at hle; dsimp only [r]; rw [Real.exp_neg]
    exact hle.trans_lt
      ((inv_anti₀ hlo_pos (hlo.trans (Real.sum_le_exp_of_nonneg hx 4))).trans_lt hb)
  have h_sand5 := (eulerIntegral_sandwich ha 5).1 ⟨2, rfl⟩
  have h_sand6 := (eulerIntegral_sandwich ha 6).2 ⟨3, rfl⟩
  obtain ⟨hz1, hz2⟩ := zP_eval_ident ha c
  have hDpos : ∀ J, 0 < ∏ k ∈ range J, (1 - r ^ (k + 1)) := fun J ↦
    prod_pos fun k _ ↦ sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k))
  have hp1 := nonneg_of_mul_nonneg_left (hz1 ▸ zpolyEval_nonneg_of_mobius hnum hden hup hr0 hr_lt)
    (hDpos 5)
  have hp2 := nonneg_of_mul_nonneg_left
    (hz2 ▸ zpolyEval_nonneg_of_mobius hnum hden hlo_p hr0 hr_lt) (hDpos 6)
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Int.cast_nonneg hc
  have h_up := mul_le_mul_of_nonneg_left h_sand5 (by linarith : (0 : ℝ) ≤ 100 + c)
  have h_lo := mul_le_mul_of_nonneg_left h_sand5 hcR; rw [add_mul] at h_up
  exact (div_le_iff₀ hI_pos).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Relative error of `approxFirstInfProb a` vs `constDelayFirstInfProb a` is `≤ 0.01`
for `a ≥ 1 / 2`. -/
theorem abs_approxFirstInfProb_sub_div_le_of_half_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    |approxFirstInfProb a - constDelayFirstInfProb a| / constDelayFirstInfProb a ≤ 1 / 100 := by
  simpa using abs_approxFirstInfProb_sub_div_le_of_cert (by linarith) (by norm_num) ha
    (by norm_num : (0 : ℝ) < 79 / 48) (by simp [sum_range_succ, Nat.factorial]; norm_num)
    (c := 1) (by decide) (by decide) (by decide)
    (by norm_num : ((79 / 48 : ℝ))⁻¹ < ((61 : ℤ) : ℝ) / ((100 : ℤ) : ℝ)) (by decide) (by decide)

/-- Relative error of `approxFirstInfProb a` vs `constDelayFirstInfProb a` is `≤ 0.07`
for `a ≥ 1 / 3`. -/
theorem abs_approxFirstInfProb_sub_div_le_of_one_third_le {a : ℝ} (ha : 1 / 3 ≤ a) :
    |approxFirstInfProb a - constDelayFirstInfProb a| / constDelayFirstInfProb a ≤ 7 / 100 := by
  simpa using abs_approxFirstInfProb_sub_div_le_of_cert (by linarith) (by norm_num) ha
    (by norm_num : (0 : ℝ) < 113 / 81) (by simp [sum_range_succ, Nat.factorial]; norm_num)
    (c := 7) (by decide) (by decide) (by decide)
    (by norm_num : ((113 / 81 : ℝ))⁻¹ < ((18 : ℤ) : ℝ) / ((25 : ℤ) : ℝ)) (by decide) (by decide)

/-- Process-level relative error bound (`≤ 0.01` for `a ≥ 1 / 2`) for
`P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0}`. -/
theorem probReal_firstInfFire_eq_zero_approx_rel_err_of_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ} (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a))
    (ha : 1 / 2 ≤ a) :
    |approxFirstInfProb a - P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0}| /
        P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} ≤ 1 / 100 := by
  rw [probReal_firstInfFire_eq_zero_const_delay h (by linarith)]
  exact abs_approxFirstInfProb_sub_div_le_of_half_le ha

/-- Process-level relative error bound (`≤ 0.07` for `1 / 3 ≤ a`) for
`P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0}`. -/
theorem probReal_firstInfFire_eq_zero_approx_rel_err_of_one_third_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {a : ℝ}
    (h : IsIndepForestFire P ξ 0 (fun _ _ _ ↦ a)) (ha : 1 / 3 ≤ a) :
    |approxFirstInfProb a - P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0}| /
        P.real {ω | firstInfFire (ξ ω) 0 (fun _ _ ↦ a) = 0} ≤ 7 / 100 := by
  rw [probReal_firstInfFire_eq_zero_const_delay h (by linarith)]
  exact abs_approxFirstInfProb_sub_div_le_of_one_third_le ha

end FirstFireProbabilityAndApprox

end Papers.arxiv_2411_13419
