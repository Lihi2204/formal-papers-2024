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

public import Papers.arxiv_2411_13419.ForestFire
public import Papers.arxiv_2411_13419.ForestFireOccupancy
public import Papers.arxiv_2411_13419.IndependenceBridge

import Papers.arxiv_2411_13419.AnalyticEstimates
import Papers.arxiv_2411_13419.ForestFireProcess
import Papers.arxiv_2411_13419.InfiniteFireExistence
import Papers.arxiv_2411_13419.InstantSpread
import Papers.arxiv_2411_13419.ProbabilisticLemmas
import Papers.arxiv_2411_13419.RecordPreFiltration
import Papers.arxiv_2411_13419.StoppedFiltration

/-!
# Super-Polynomial Growth of Record Maxima (`Δ = 0`, constant `θ₀ > 0`)

Formalization of Section 4 Lemma 4.6(a) (`\label{lem_mlam}`) for the instantaneous-spread forest
fire model (`Δ = 0`, constant `θ = θ₀ > 0`) on `ℕ`:

1. Pathwise stretch lower bound `recordMax_succ_ge_of_stop_interval`: whenever `recordMax · i = m`
   and all sites `m + 2 + u` (`u < L`) have initial regrowth time `ξ · (m + 2 + u) 0` at most
   `siteFireTime · m₀ 0` (`m₀ ≤ m + 1`), the next record reaches at least `m + 1 + L`.
2. Super-polynomial growth `ae_eventually_rpow_le_recordMax`: for every `r : ℝ`, almost surely
   `i ^ r ≤ (recordMax · i).toNat` for all sufficiently large record indices `i`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `recordMax_succ_ge_of_stop_interval`
* `ae_eventually_rpow_le_recordMax`

## Source correspondence

`revision1__1_.tex` (Section 4, lines 549–636):
* `\label{lem_mlam}` part (a) (lines 552, 557–636): `ae_eventually_rpow_le_recordMax`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

section SuperPolynomialGrowth

private lemma strictMono_toNat_of_lt_top {f : ℕ → ℕ∞} (hm : StrictMono f) (hf : ∀ i, f i < ⊤) :
    StrictMono fun i ↦ (f i).toNat := fun a b hab ↦ by
  have hlt := hm hab
  rw [← ENat.natCast_toNat (hf a).ne, ← ENat.natCast_toNat (hf b).ne] at hlt
  exact Nat.cast_lt.mp hlt

private lemma exp_neg_three_le_pow_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-3) ≤ (1 - x) ^ ⌈1 / x⌉₊ := by
  have hexp_le : Real.exp (-2 * x) ≤ 1 - x := by
    have hle : (1 + 2 * x)⁻¹ ≤ 1 - x := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith)
    have hinv : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * x)])
    rw [← Real.exp_neg] at hinv; simpa [neg_mul] using hinv.trans hle
  have hpow : Real.exp (-2 * x * (⌈1 / x⌉₊ : ℝ)) ≤ (1 - x) ^ ⌈1 / x⌉₊ := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le ⌈1 / x⌉₊
    rwa [← Real.exp_nat_mul, mul_comm (⌈1 / x⌉₊ : ℝ) (-2 * x)] at h1
  refine le_trans (Real.exp_le_exp.mpr ?_) hpow
  have hmul : 2 * x * (⌈1 / x⌉₊ : ℝ) ≤ 2 * x * (1 / x + 1) :=
    mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
  have heq : 2 * x * (1 / x + 1) = 2 + 2 * x := by field_simp [hx0.ne']
  linarith

/-- Pathwise stretch lower bound at a record maximum under `Δ = 0` and constant `θ₀ > 0`: if
`recordMax · i = m`, `m₀ ≤ m + 1`, and `ξ (m + 2 + u) 0 ≤ siteFireTime · m₀ 0` for all `u < L`,
then `m + 1 + L ≤ recordMax · (i + 1)`. -/
theorem recordMax_succ_ge_of_stop_interval {ξ : ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hξ : ∀ z j, 0 < ξ z j) (hfin : ∀ k, fireReach ξ (fun _ _ ↦ θ₀) 0 k ≠ ⊤)
    (hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach ξ (fun _ _ ↦ θ₀) 0 k) {i m m₀ L : ℕ}
    (hm₀ : m₀ ≤ m + 1) (hrec_eq : recordMax ξ (fun _ _ ↦ θ₀) 0 i = (m : ℕ∞))
    (htail : ∀ u ∈ Finset.range L, ξ (m + 2 + u) 0 ≤ siteFireTime ξ (fun _ _ ↦ θ₀) 0 m₀ 0) :
    ((m + 1 + L : ℕ) : ℕ∞) ≤ recordMax ξ (fun _ _ ↦ θ₀) 0 (i + 1) := by
  let θ : ℕ → ℕ → ℝ := fun _ _ ↦ θ₀
  set k₁ := recordFireIdx ξ θ 0 (i + 1)
  obtain ⟨hc_k₁, hr_k₁⟩ := recordFireIdx_succ_first_at_succ hfin hunb hrec_eq
  have hθ_nn : ∀ z j, 0 ≤ θ z j := fun _ _ ↦ hθ₀.le
  have hcnt_u : ∀ u : ℕ, siteFireCount ξ θ 0 (m + 1 + u) k₁ = 0 := fun u ↦ by
    induction u with
    | zero => exact hc_k₁
    | succ u ihu =>
      rw [show m + 1 + (u + 1) = (m + 1 + u) + 1 by omega]
      exact siteFireCount_succ_eq_zero_of_eq_zero ihu
  have hr_u : ∀ u ≤ L, fireReaches ξ θ 0 (m + 1 + u) k₁ := fun u hu ↦ by
    induction u with
    | zero => exact hr_k₁
    | succ u ih =>
      have hru := ih (Nat.le_of_succ_le hu)
      have hcu : siteFireCount ξ θ 0 (m + 1 + u) k₁ = 0 := hcnt_u u
      have hξu : ξ (m + 2 + u) 0 ≤ siteFireTime ξ θ 0 (m + 1 + u) 0 :=
        (htail u (Finset.mem_range.mpr (by omega))).trans
          (siteFireTime_mono_left_zero_delta hξ hθ_nn (by omega : m₀ ≤ m + 1 + u) ⟨k₁, hcu, hru⟩)
      rw [show m + 1 + (u + 1) = (m + 1 + u) + 1 by omega,
        fireReaches_succ_iff_of_siteFireCount_eq_zero hcu hru]
      refine Or.inr ⟨hθ₀, ?_⟩
      simp only [θ, Pi.zero_apply, add_zero, show m + 1 + u + 1 = m + 2 + u by omega]
      exact hξu.trans_lt (lt_add_of_pos_right _ hθ₀)
  rw [recordMax_def]
  exact (coe_le_fireReach_iff ξ θ 0 (m + 1 + L) k₁).mpr (hr_u L le_rfl)

private def rpowStepEvent {Ω : Type*} (ξ : Ω → ℕ → ℕ → ℝ) (θ₀ ε M₀ : ℝ) (i : ℕ) : Set Ω :=
  {ω | M₀ ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ∧
    ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) +
      ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ (1 - ε) ≤
      ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1)).toNat : ℝ) ∧
    recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1) < ⊤}

private def rpowGoodEvent {Ω : Type*} (ξ : Ω → ℕ → ℕ → ℝ) (θ₀ ε M₀ : ℝ) (i : ℕ) : Set Ω :=
  {ω | recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i < ⊤ ∧
    M₀ ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ∧
    (1 - ε) * Real.log ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ≤
      siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 (recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat 0}

private lemma rpow_step_events {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ ε M₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) (hε : 0 < ε) (hε1 : ε < 1)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_pow : ∀ m : ℝ, M₀ ≤ m → (2 : ℝ) ≤ m ^ (1 - ε)) (i : ℕ) :
    MeasurableSet[recordPreFiltration ξ (fun _ _ _ ↦ θ₀) (i + 1)]
        (rpowStepEvent ξ θ₀ ε M₀ i) ∧
      ∀ᵐ ω ∂P, ω ∈ rpowGoodEvent ξ θ₀ ε M₀ i →
        Real.exp (-3) ≤
          P[(rpowStepEvent ξ θ₀ ε M₀ i).indicator (1 : Ω → ℝ) |
            recordPreFiltration ξ (fun _ _ _ ↦ θ₀) i] ω := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  let ℱ := recordPreFiltration ξ θ
  let A := rpowStepEvent ξ θ₀ ε M₀ i
  let G := rpowGoodEvent ξ θ₀ ε M₀ i
  have hrec_meas : ∀ j, Measurable fun ω ↦ recordMax (ξ ω) (θ ω) 0 j := fun j ↦
    measurable_recordMax h.measurable_xi h.measurable_theta h.measurable_delta j
  have htoNat_meas : ∀ j, Measurable fun ω ↦ ((recordMax (ξ ω) (θ ω) 0 j).toNat : ℝ) :=
    fun j ↦ (Measurable.of_discrete (f := fun x : ℕ∞ ↦ (x.toNat : ℝ))).comp (hrec_meas j)
  have hrec_lt : MeasurableSet {ω | recordMax (ξ ω) (θ ω) 0 (i + 1) < ⊤} := by
    rw [show {ω | recordMax (ξ ω) (θ ω) 0 (i + 1) < ⊤} =
        {ω | recordMax (ξ ω) (θ ω) 0 (i + 1) = (⊤ : ℕ∞)}ᶜ by ext ω; simp [lt_top_iff_ne_top]]
    exact (measurableSet_eq_fun (hrec_meas (i + 1)) measurable_const).compl
  have hA_mΩ : MeasurableSet[mΩ] A :=
    (measurableSet_le measurable_const (htoNat_meas i)).inter
      ((measurableSet_le ((htoNat_meas i).add ((htoNat_meas i).pow_const (1 - ε)))
        (htoNat_meas (i + 1))).inter hrec_lt)
  have hA_ℱ : MeasurableSet[ℱ (i + 1)] A := by
    rw [measurableSet_recordPreFiltration_iff]; refine ⟨hA_mΩ, fun m' ↦ ?_⟩
    by_cases hm'_ge : M₀ ≤ (m' : ℝ)
    · refine ⟨⋃ k ∈ Finset.range m', {ω | recordMax (ξ ω) (θ ω) 0 i = (k : ℕ∞)} ∩
          {_ω | M₀ ≤ (k : ℝ) ∧ (k : ℝ) + (k : ℝ) ^ (1 - ε) ≤ (m' : ℝ)},
        Finset.measurableSet_biUnion (Finset.range m') fun k hk ↦
          (recordSpatialSigma_le_preNextSpatialSigma_of_lt ξ θ (Finset.mem_range.mp hk) _
            (measurableSet_recordMax_eq_coe_recordSpatialSigma ξ θ 0 i k)).inter
            (@MeasurableSet.const Ω (preNextSpatialSigma ξ θ m') _), ?_⟩
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, A, rpowStepEvent, mem_iUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨hM₀, hstep, _⟩, hm'⟩
        have hle := hm' ▸ recordMax_le_succ (ξ ω) (θ ω) 0 i
        obtain ⟨k, hk⟩ :=
          ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top m') hle)
        have htk : (recordMax (ξ ω) (θ ω) 0 i).toNat = k := by rw [← hk]; simp
        have htm : (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat = m' := by rw [hm']; simp
        rw [htk] at hM₀; rw [htk, htm] at hstep
        rcases lt_or_eq_of_le (Nat.cast_le.mp (hk ▸ hle)) with hlt | rfl
        · exact ⟨⟨k, hlt, hk.symm, hM₀, hstep⟩, hm'⟩
        · have hpos : 0 < (k : ℝ) ^ (1 - ε) :=
            Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hM₀_ge1.trans hM₀)) _
          exact False.elim (not_lt_of_ge hstep (lt_add_of_pos_right _ hpos))
      · rintro ⟨⟨k, _, hk_eq, hM₀, hstep⟩, hm'⟩
        have htk : (recordMax (ξ ω) (θ ω) 0 i).toNat = k := by rw [hk_eq]; simp
        have htm : (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat = m' := by rw [hm']; simp
        exact ⟨⟨htk ▸ hM₀, htk ▸ htm ▸ hstep, hm' ▸ ENat.natCast_lt_top m'⟩, hm'⟩
    · refine ⟨∅, @MeasurableSet.empty _ (preNextSpatialSigma ξ θ m'), ?_⟩
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, A, rpowStepEvent, mem_empty_iff_false,
        false_and, iff_false, not_and]
      intro ⟨hM₀, _, _⟩ hm'
      have hle := hm' ▸ recordMax_le_succ (ξ ω) (θ ω) 0 i
      obtain ⟨k, hk⟩ :=
        ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top m') hle)
      have htk : (recordMax (ξ ω) (θ ω) 0 i).toNat = k := by rw [← hk]; simp
      exact hm'_ge ((hM₀.trans_eq (by rw [htk])).trans
        (Nat.cast_le.mpr (Nat.cast_le.mp (hk ▸ hle))))
  refine ⟨hA_ℱ, ?_⟩
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  let E : ℕ → Set Ω := fun m ↦ G ∩ {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)}
  have hE_meas : ∀ m, MeasurableSet[ℱ i] (E m) := fun m ↦ by
    by_cases hm : M₀ ≤ (m : ℝ)
    · have heq : E m = {ω | (1 - ε) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 m 0} ∩
          {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} := by
        ext ω; simp only [E, G, rpowGoodEvent, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun ⟨⟨_, _, hlog⟩, hm_eq⟩ ↦ ?_, fun ⟨hlog, hm_eq⟩ ↦ ?_⟩
        · have ht : (recordMax (ξ ω) (θ ω) 0 i).toNat = m := by rw [hm_eq]; simp
          exact ⟨ht ▸ hlog, hm_eq⟩
        · have ht : (recordMax (ξ ω) (θ ω) 0 i).toNat = m := by rw [hm_eq]; simp
          exact ⟨⟨hm_eq ▸ ENat.natCast_lt_top m, ht ▸ hm, ht ▸ hlog⟩, hm_eq⟩
      rw [heq]
      refine measurableSet_inter_recordMax_eq_coe_recordPreFiltration ξ θ h.toIsForestFireProcess ?_
      let _ : MeasurableSpace Ω := preNextSpatialSigma ξ θ m
      exact measurableSet_le measurable_const
        (measurable_siteFireTime_zero_preNextSpatialSigma ξ θ m)
    · have hemp : E m = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨⟨_, hM₀, _⟩, hm_eq⟩ ↦ by
        have ht : (recordMax (ξ ω) (θ ω) 0 i).toNat = m := by rw [hm_eq]; simp
        exact hm (ht ▸ hM₀)
      rw [hemp]; exact @MeasurableSet.empty _ (ℱ i)
  have hE_disj : Pairwise (Disjoint on E) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Nat.cast_injective (h₁.2.symm.trans h₂.2))
  have hG_eq : G = ⋃ m : ℕ, E m := by
    ext ω; simp only [E, G, rpowGoodEvent, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hω ↦ let ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hω.1.ne; ⟨m, hω, hm.symm⟩,
      fun ⟨_, hω, _⟩ ↦ hω⟩
  change ∀ᵐ ω ∂P, ω ∈ G → Real.exp (-3) ≤ P[A.indicator (1 : Ω → ℝ) | ℱ i] ω
  rw [hG_eq]
  refine condExp_indicator_ae_ge_of_countable_partition (ℱ.le i) hE_meas hE_disj hA_mΩ
    fun m S hS_ℱ hS_sub ↦ ?_
  by_cases hm : M₀ ≤ (m : ℝ)
  · have hm_ge1 : 1 ≤ m := by exact_mod_cast hM₀_ge1.trans hm
    obtain ⟨B, hB_pre, hSB_eq⟩ := ((measurableSet_recordPreFiltration_iff ξ θ i S).mp hS_ℱ).2 m
    have hS_rec : MeasurableSet[recordSpatialSigma ξ θ 0 m] S := by
      rw [← inter_eq_left.mpr fun ω hω ↦ (hS_sub hω).2, hSB_eq]
      exact (preNextSpatialSigma_le_recordSpatialSigma ξ θ m _ hB_pre).inter
        (measurableSet_recordMax_eq_coe_recordSpatialSigma ξ θ 0 i m)
    let L : ℕ := ⌈(m : ℝ) ^ (1 - ε)⌉₊
    let USet : Set (ℕ → ℝ) := ⋂ u ∈ Finset.range L, {z | z u ≤ (1 - ε) * Real.log (m : ℝ)}
    have hUSet : MeasurableSet USet := Finset.measurableSet_biInter (Finset.range L)
      fun u _ ↦ measurableSet_le (measurable_pi_apply u) measurable_const
    let Tail : Set Ω := (fun ω k ↦ ξ ω (m + 2 + k) 0) ⁻¹' USet
    have hTail_sub : ∀ᵐ ω ∂P, ω ∈ S ∩ Tail → ω ∈ A ∩ S := by
      filter_upwards [ae_strictMono_recordMax_zero_delta h hident,
        ae_forall_fireReach_lt_top_zero_delta h hident,
        ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess,
        ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j]
        with ω ⟨_, hfin_rec, _⟩ hfin_reach hsite hξω ⟨hωS, htail⟩
      have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
        obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
      have hωE := hS_sub hωS
      have hrec_eq : recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) := hωE.2
      have htoNat_i : (recordMax (ξ ω) (θ ω) 0 i).toNat = m := by rw [hrec_eq]; simp
      have hlog : (1 - ε) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 m 0 :=
        htoNat_i ▸ hωE.1.2.2
      have htail' : ∀ u ∈ Finset.range L, ξ ω (m + 2 + u) 0 ≤ (1 - ε) * Real.log (m : ℝ) := by
        simpa [Tail, USet] using htail
      have hsucc_ge := recordMax_succ_ge_of_stop_interval hθ₀ hξω (fun k ↦ (hfin_reach k).ne)
        hunb (by omega : m ≤ m + 1) hrec_eq fun u hu ↦ (htail' u hu).trans hlog
      have hm1_toNat : m + 1 + L ≤ (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat := by
        rw [← ENat.natCast_toNat (hfin_rec (i + 1)).ne] at hsucc_ge
        exact Nat.cast_le.mp hsucc_ge
      have hmL_real : (m : ℝ) + (m : ℝ) ^ (1 - ε) ≤ (m + 1 + L : ℕ) := by
        have hceil : (m : ℝ) ^ (1 - ε) ≤ (L : ℝ) := Nat.le_ceil _
        push_cast; linarith
      exact ⟨⟨htoNat_i ▸ hωE.1.2.1, htoNat_i ▸ hmL_real.trans (by exact_mod_cast hm1_toNat),
        hfin_rec (i + 1)⟩, hωS⟩
    have hTail_prob : Real.exp (-3) ≤ P.real Tail := by
      have ht_nn : 0 ≤ (1 - ε) * Real.log (m : ℝ) :=
        mul_nonneg (sub_pos.mpr hε1).le (Real.log_nonneg (by exact_mod_cast hm_ge1))
      have hm_comap : ∀ u ∈ Finset.range L,
          MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (fun ω ↦ ξ ω (m + 2 + u) 0)]
            {ω | ξ ω (m + 2 + u) 0 ≤ (1 - ε) * Real.log (m : ℝ)} :=
        fun _ _ ↦ ⟨Set.Iic _, measurableSet_Iic, rfl⟩
      have hTail_val : P.real Tail = (1 - Real.exp (-((1 - ε) * Real.log (m : ℝ)))) ^ L := by
        rw [measureReal_def, show Tail = ⋂ u ∈ Finset.range L,
            {ω | ξ ω (m + 2 + u) 0 ≤ (1 - ε) * Real.log (m : ℝ)} by ext ω; simp [Tail, USet],
          (h.iIndepFun_xi_first_from (m + 2)).meas_biInter hm_comap, ENNReal.toReal_prod]
        trans (∏ _u ∈ Finset.range L, (1 - Real.exp (-((1 - ε) * Real.log (m : ℝ)))))
        · refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [← measureReal_def]
          exact measureReal_le_of_hasLaw_expMeasure_one (h.hasLaw_xi (m + 2 + u) 0) ht_nn
        · simp
      have hx_eq : Real.exp (-((1 - ε) * Real.log (m : ℝ))) = ((m : ℝ) ^ (1 - ε))⁻¹ := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hm_ge1
        rw [← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]; congr 1; ring
      have hinv_le : ((m : ℝ) ^ (1 - ε))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (hM₀_pow (m : ℝ) hm)
      rw [hTail_val, hx_eq, show L = ⌈1 / ((m : ℝ) ^ (1 - ε))⁻¹⌉₊ by simp [L]]
      exact exp_neg_three_le_pow_one_sub (by positivity) hinv_le
    calc Real.exp (-3) * P.real S
        = P.real S * Real.exp (-3) := mul_comm _ _
      _ ≤ P.real S * P.real Tail := mul_le_mul_of_nonneg_left hTail_prob measureReal_nonneg
      _ = P.real (S ∩ Tail) := (measureReal_inter_eq_mul_of_recordSpatialSigma h hS_rec hUSet).symm
      _ ≤ P.real (A ∩ S) :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hTail_sub)
  · have hemp : S = ∅ := Set.eq_empty_of_forall_notMem fun ω hωS ↦ by
      have hωE := hS_sub hωS
      have ht : (recordMax (ξ ω) (θ ω) 0 i).toNat = m := by rw [hωE.2]; simp
      exact hm (ht ▸ hωE.1.2.1)
    rw [hemp]; simp

private noncomputable def lastFinRecordMax (ξ : ℕ → ℕ → ℝ) (θ₀ : ℝ) (i : ℕ) : ℕ :=
  (Finset.range (i + 1)).sup fun j ↦
    if recordMax ξ (fun _ _ ↦ θ₀) 0 j < ⊤ then (recordMax ξ (fun _ _ ↦ θ₀) 0 j).toNat else 0

private noncomputable def rpowStepDriftVal (ξ : ℕ → ℕ → ℝ) (θ₀ ε : ℝ) (i : ℕ) : ℝ :=
  (lastFinRecordMax ξ θ₀ i : ℝ) ^ ε

private lemma rpowStepDriftVal_eq_of_lt_top {ξ : ℕ → ℕ → ℝ} {θ₀ ε : ℝ} {i : ℕ}
    (hfin : recordMax ξ (fun _ _ ↦ θ₀) 0 i < ⊤) :
    rpowStepDriftVal ξ θ₀ ε i = ((recordMax ξ (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ ε := by
  have hmono : Monotone fun k ↦ recordMax ξ (fun _ _ ↦ θ₀) 0 k :=
    monotone_nat_of_le_succ fun k ↦ recordMax_le_succ ξ (fun _ _ ↦ θ₀) 0 k
  have hsup_eq : lastFinRecordMax ξ θ₀ i = (recordMax ξ (fun _ _ ↦ θ₀) 0 i).toNat := by
    unfold lastFinRecordMax
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
    · split_ifs with hj_fin
      · have hle : recordMax ξ (fun _ _ ↦ θ₀) 0 j ≤ recordMax ξ (fun _ _ ↦ θ₀) 0 i :=
          hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        rw [← ENat.natCast_toNat hj_fin.ne, ← ENat.natCast_toNat hfin.ne] at hle
        exact Nat.cast_le.mp hle
      · exact Nat.zero_le _
    · have hle := Finset.le_sup (f := fun j ↦ if recordMax ξ (fun _ _ ↦ θ₀) 0 j < ⊤ then
          (recordMax ξ (fun _ _ ↦ θ₀) 0 j).toNat else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
      simpa [hfin] using hle
  rw [rpowStepDriftVal, hsup_eq]

private lemma rpowStepDriftVal_mono {ξ : ℕ → ℕ → ℝ} {θ₀ ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    rpowStepDriftVal ξ θ₀ ε i ≤ rpowStepDriftVal ξ θ₀ ε (i + 1) := by
  unfold rpowStepDriftVal lastFinRecordMax
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.sup_mono (Finset.range_mono (Nat.le_succ (i + 1))))) hε.le

/-- Super-polynomial growth of record maxima: under `Δ = 0` and constant `θ₀ > 0`, for every
`r : ℝ`, almost surely `i ^ r ≤ (recordMax · i).toNat` for all sufficiently large record indices
`i`. -/
theorem ae_eventually_rpow_le_recordMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      (i : ℝ) ^ r ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  set ε : ℝ := 1 / (max r 1 + 1)
  have hε : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have hm1 : 1 ≤ max r 1 := le_max_right r 1
    dsimp [ε]; rw [one_div]; exact inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hrε1 : r * ε < 1 := by
    have hpos : 0 < max r 1 + 1 := by linarith [le_max_right r 1]
    calc r * ε = r / (max r 1 + 1) := by dsimp [ε]; ring
      _ ≤ max r 1 / (max r 1 + 1) := div_le_div_of_nonneg_right (le_max_left r 1) hpos.le
      _ < 1 := (div_lt_one hpos).mpr (by linarith)
  obtain ⟨M₀', hM₀'_ge1, hM₀'_step⟩ := exists_le_rpow_add_rpow_sub_rpow hε
  set M₁ : ℝ := Real.rpow 2 (1 - ε)⁻¹
  set M₀ : ℝ := max M₀' M₁
  have hM₀_ge1 : 1 ≤ M₀ := hM₀'_ge1.trans (le_max_left M₀' M₁)
  have hM₀_pow : ∀ m : ℝ, M₀ ≤ m → (2 : ℝ) ≤ m ^ (1 - ε) := fun m hm ↦ by
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    calc (2 : ℝ) = M₁ ^ (1 - ε) := by
          dsimp [M₁]; rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1ε.ne', Real.rpow_one]
      _ ≤ m ^ (1 - ε) := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
          ((le_max_right M₀' M₁).trans hm) h1ε.le
  have hev (i : ℕ) :
      MeasurableSet[recordPreFiltration ξ (fun _ _ _ ↦ θ₀) (i + 1)]
          (rpowStepEvent ξ θ₀ ε M₀ i) ∧
        ∀ᵐ ω ∂P, ω ∈ rpowGoodEvent ξ θ₀ ε M₀ i →
          Real.exp (-3) ≤
            P[(rpowStepEvent ξ θ₀ ε M₀ i).indicator (1 : Ω → ℝ) |
              recordPreFiltration ξ (fun _ _ _ ↦ θ₀) i] ω :=
    rpow_step_events hθ₀ h hε hε1 hM₀_ge1 hM₀_pow i
  have hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ rpowGoodEvent ξ θ₀ ε M₀ i := by
    filter_upwards [ae_strictMono_recordMax_zero_delta h hident,
      ae_eventually_one_sub_mul_log_le_siteFireTime_recordMax h hident hε]
      with ω ⟨hmono, hfin_rec, _⟩ hev_log
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (((strictMono_toNat_of_lt_top hmono hfin_rec).tendsto_atTop.eventually
        (eventually_ge_atTop (Nat.ceil M₀))).and hev_log)
    exact eventually_atTop.mpr ⟨N₀, fun i hi ↦
      ⟨hfin_rec i, (Nat.le_ceil M₀).trans (by exact_mod_cast (hN₀ i hi).1), (hN₀ i hi).2⟩⟩
  have hstep_A : ∀ i ω, ω ∈ rpowStepEvent ξ θ₀ ε M₀ i →
      ε / 2 ≤ rpowStepDriftVal (ξ ω) θ₀ ε (i + 1) - rpowStepDriftVal (ξ ω) θ₀ ε i :=
    fun i ω ⟨hM₀, hstep, hfin1⟩ ↦ by
      have hfin0 : recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i < ⊤ :=
        (recordMax_le_succ (ξ ω) (fun _ _ ↦ θ₀) 0 i).trans_lt hfin1
      rw [rpowStepDriftVal_eq_of_lt_top hfin0, rpowStepDriftVal_eq_of_lt_top hfin1]
      have hpow_le : (((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) +
          ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ (1 - ε)) ^ ε ≤
          ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1)).toNat : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hstep hε.le
      linarith [hM₀'_step _ ((le_max_left M₀' M₁).trans hM₀)]
  have hU0 : ∀ ω, 0 ≤ rpowStepDriftVal (ξ ω) θ₀ ε 0 := fun ω ↦ by
    unfold rpowStepDriftVal
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdrift := ae_eventually_mul_le_of_le_condExp_indicator
    (ℱ := recordPreFiltration ξ (fun _ _ _ ↦ θ₀))
    (A := rpowStepEvent ξ θ₀ ε M₀)
    (G := rpowGoodEvent ξ θ₀ ε M₀)
    (U := fun i ω ↦ rpowStepDriftVal (ξ ω) θ₀ ε i)
    (fun i ↦ (hev i).1) hG_ev
    (Real.exp_pos (-3)) (fun i ↦ (hev i).2) hU0
    (fun i ω ↦ rpowStepDriftVal_mono hε i) (step := ε / 2) (by positivity) hstep_A
  filter_upwards [hdrift, ae_strictMono_recordMax_zero_delta h hident]
    with ω hU ⟨_, hfin_rec, _⟩
  set c : ℝ := Real.exp (-3) * (ε / 2) / 2
  have hc_pos : 0 < c := by positivity
  have h_inv_pow : Tendsto (fun i : ℕ ↦ ((i : ℝ) ^ (r * ε - 1)) / c) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ (-(1 - r * ε))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hrε1)).comp tendsto_natCast_atTop_atTop
    simpa [show ∀ i : ℕ, (i : ℝ) ^ (r * ε - 1) / c = (i : ℝ) ^ (-(1 - r * ε)) / c from
      fun i ↦ by ring_nf] using h0.div_const c
  filter_upwards [hU, eventually_ge_atTop 1, h_inv_pow.eventually (eventually_le_nhds one_pos)]
    with i hi hi1 hratio
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rpowStepDriftVal_eq_of_lt_top (hfin_rec i)] at hi
  have h_base : (i : ℝ) ^ (r * ε) ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ ε := by
    have h1 : (i : ℝ) ^ (r * ε) = ((i : ℝ) ^ (r * ε - 1) / c) * (c * (i : ℝ)) := by
      have hsplit : (i : ℝ) ^ (r * ε) = (i : ℝ) ^ (r * ε - 1) * (i : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add hi_pos]; congr 1; ring
      rw [hsplit, Real.rpow_one]; field_simp [hc_pos.ne']
    calc (i : ℝ) ^ (r * ε)
        = ((i : ℝ) ^ (r * ε - 1) / c) * (c * (i : ℝ)) := h1
      _ ≤ 1 * (c * (i : ℝ)) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ ε := by linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hi_pos.le _) h_base (inv_pos.mpr hε).le
  rw [← Real.rpow_mul hi_pos.le, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one] at hpow
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hε.ne', Real.rpow_one] at hpow

end SuperPolynomialGrowth

end Papers.arxiv_2411_13419
