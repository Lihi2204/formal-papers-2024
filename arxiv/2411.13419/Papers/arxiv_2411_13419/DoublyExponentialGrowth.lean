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
public import Papers.arxiv_2411_13419.ForestFireProcess
public import Papers.arxiv_2411_13419.IndependenceBridge

import Mathlib.Analysis.PSeries
import Papers.arxiv_2411_13419.AnalyticEstimates
import Papers.arxiv_2411_13419.InfiniteFireExistence
import Papers.arxiv_2411_13419.InstantSpread
import Papers.arxiv_2411_13419.ProbabilisticLemmas
import Papers.arxiv_2411_13419.RecordPreFiltration
import Papers.arxiv_2411_13419.SuperPolynomialGrowth

/-!
# Unconditional Doubly Exponential Growth (`Δ = 0`, constant `θ₀ > 0`)

Formalization of Section 4 Theorem 4.7, Remark 4.8 (`\label{eqcomplim}`), and their supporting
estimates for the instantaneous-spread forest fire model (`Δ = 0`, constant `θ = θ₀ > 0`) on `ℕ`:

1. Unconditional second-burn lower bound (`ae_eventually_two_sub_mul_log_le_siteFireTime_one`):
   for every `ε > 0`, almost surely `(2 - ε) * log n ≤ siteFireTime · n 1` eventually.
2. Second-fire capture at record maxima
   (`ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add`):
   almost surely the second fire at `m_i` ignites `m_i + 1`.
3. Polynomial step amplification (`ae_eventually_recordMax_rpow_le_recordMax_succ`): for every
   `ε'' < 1`, almost surely `m_i ^ (1 + ε'') ≤ m_{i + 1}` eventually.
4. Doubly exponential growth (`ae_exists_pos_eventually_exp_exp_le_recordMax` and concrete sample
   witness `ae_exists_pos_eventually_exp_exp_le_recordMax_sample`): there exists `α > 0` such that
   almost surely `exp (exp (α * i)) ≤ m_i` eventually.

All declarations are proved under standard Lean axioms.

## Main declarations

* `ae_eventually_two_sub_mul_log_le_siteFireTime_one`
* `ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add`
* `ae_eventually_recordMax_rpow_le_recordMax_succ`
* `ae_exists_pos_eventually_exp_exp_le_recordMax`
* `ae_exists_pos_eventually_exp_exp_le_recordMax_sample`

## Source correspondence

`revision1__1_.tex` (Section 4, lines 708–799):
* Doubly exponential growth (Theorem 4.7, lines 709–796):
  `ae_eventually_two_sub_mul_log_le_siteFireTime_one`,
  `ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add`,
  `ae_exists_pos_eventually_exp_exp_le_recordMax`.
* Remark 4.8 / `\label{eqcomplim}` (lines 797–799):
  `ae_eventually_recordMax_rpow_le_recordMax_succ`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

section UnconditionalDoublyExponentialGrowth

private lemma strictMono_toNat_of_lt_top {f : ℕ → ℕ∞} (hm : StrictMono f) (hf : ∀ i, f i < ⊤) :
    StrictMono fun i ↦ (f i).toNat := fun a b hab ↦ by
  have hlt := hm hab
  rw [← ENat.natCast_toNat (hf a).ne, ← ENat.natCast_toNat (hf b).ne] at hlt
  exact Nat.cast_lt.mp hlt

private lemma measureReal_iUnion_disjoint_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hd : Pairwise (Disjoint on E)) (hm : ∀ m, MeasurableSet (E m)) :
    Summable (fun m ↦ P.real (E m)) ∧ (∑' m : ℕ, P.real (E m)) ≤ 1 := by
  have hne : (∑' m, P (E m)) ≠ ⊤ := by rw [← measure_iUnion hd hm]; exact measure_ne_top P _
  refine ⟨by simpa only [measureReal_def] using ENNReal.summable_toReal hne, ?_⟩
  have hle : P.real (⋃ m, E m) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rwa [measureReal_def, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P (E m)] at hle

private lemma measureReal_iUnion_le_tsum_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {b : ℕ → ℝ} (hb : Summable b)
    (hle : ∀ m, P.real (E m) ≤ b m) : P.real (⋃ m : ℕ, E m) ≤ ∑' m : ℕ, b m := by
  have hsumE : Summable fun m ↦ P.real (E m) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle hb
  have htsum_le : (∑' m, P (E m)) ≤ ENNReal.ofReal (∑' m, b m) := by
    have heq : (fun m ↦ P (E m)) = fun m ↦ ENNReal.ofReal (P.real (E m)) :=
      funext fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumE]
    exact ENNReal.ofReal_le_ofReal (hsumE.tsum_le_tsum hle hb)
  exact ENNReal.toReal_le_of_le_ofReal
    (tsum_nonneg fun m ↦ measureReal_nonneg.trans (hle m)) ((measure_iUnion_le E).trans htsum_le)

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (hle : ∀ᶠ n in atTop, P.real (s n) ≤ b n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  have hsum_shift : Summable fun k ↦ P.real (s (k + N₀)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) ((summable_nat_add_iff N₀).mpr hb)
  have htsum_ne : (∑' k, P (s (k + N₀))) ≠ ⊤ := by
    have heq : (fun k ↦ P (s (k + N₀))) = fun k ↦ ENNReal.ofReal (P.real (s (k + N₀))) :=
      funext fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_shift]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨K + N₀, fun n hn ↦ by
    simpa [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hK (n - N₀) (by omega)⟩

private lemma measureReal_inter_preNext_xi_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0)
    {k : ℕ} {G : Set Ω} (hG : MeasurableSet[preNextSpatialSigma ξ (fun _ _ _ ↦ θ₀) k] G)
    {B : ℝ} (hB : 0 ≤ B) :
    P.real (G ∩ {ω | ξ ω k 1 ≤ B}) = (1 - Real.exp (-B)) * P.real G := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hdisj : Disjoint (preNextSpatialSet k) {(0, k, 1)} := by
    refine Set.disjoint_left.mpr ?_; rintro p hp rfl
    rcases (mem_preNextSpatialSet_iff k (0, k, 1)).mp hp with hlt | heq <;> simp at *
  have hΞ : Measurable[MeasurableSpace.comap
      (fun ω (q : ({(0, k, 1)} : Set (Fin 3 × ℕ × ℕ))) ↦ driverCoord ξ θ 0 q.1 ω)
      inferInstance] (fun ω ↦ ξ ω k 1) := by
    have heq : (fun ω ↦ ξ ω k 1) =
        (fun u : ({(0, k, 1)} : Set (Fin 3 × ℕ × ℕ)) → ℝ ↦ u ⟨(0, k, 1), rfl⟩) ∘
          fun ω q ↦ driverCoord ξ θ 0 q.1 ω := by ext ω; simp [driverCoord_zero]
    rw [heq]; exact (measurable_pi_apply _).comp (comap_measurable _)
  have hind := indepFun_of_measurable_preNextSpatialSigma h hdisj
    (let _ : MeasurableSpace Ω := preNextSpatialSigma ξ θ k
     measurable_const (a := (1 : ℝ)) |>.indicator hG) hΞ
  have hm := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) {(1 : ℝ)} (Set.Iic B)
    (measurableSet_singleton 1) measurableSet_Iic
  have hpreG : (G.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {(1 : ℝ)} = G := by
    ext ω; by_cases hω : ω ∈ G <;> simp [hω]
  have hpreX : (fun ω ↦ ξ ω k 1) ⁻¹' Set.Iic B = {ω | ξ ω k 1 ≤ B} := rfl
  rw [hpreG, hpreX] at hm
  rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    measureReal_le_of_hasLaw_expMeasure_one (h.hasLaw_xi k 1) hB, mul_comm]

/-- Unconditional asymptotic lower bound on second-burn times (`Δ = 0`, constant `θ₀ > 0`):
for every `ε > 0`, almost surely `(2 - ε) * log n ≤ siteFireTime · n 1` for all sufficiently
large sites `n`. -/
theorem ae_eventually_two_sub_mul_log_le_siteFireTime_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (2 - ε) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 n 1 := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  set ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  suffices hsub : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (2 - ε') * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 n 1 by
    filter_upwards [hsub] with ω hω
    filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    exact (mul_le_mul_of_nonneg_right (by linarith) hlog).trans hn
  set δ : ℝ := min (ε' / 4) ((1 - ε') / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_1 : δ < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hγ_pos : 0 < ε' - 2 * δ := by linarith [min_le_left (ε' / 4) ((1 - ε') / 4)]
  have h1ε2δ_pos : 0 < 1 - ε' + 2 * δ := by linarith [min_le_right (ε' / 4) ((1 - ε') / 4)]
  have h_ratio_tendsto :
      Tendsto (fun n : ℕ ↦ (Real.exp θ₀ * (2 : ℝ) ^ (1 - δ)) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop).const_mul _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 4).and
      (h_ratio_tendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))))
  let G : ℕ → ℕ → Set Ω := fun n k ↦ ⋂ x ∈ Finset.Ico ((n + 1) / 2) k,
    {ω | (1 - δ) * Real.log (x : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 x 0 ∧
      siteFireTime (ξ ω) (θ ω) 0 x 0 + θ₀ + ξ ω x 1 ≤ (2 - ε') * Real.log (n : ℝ)}
  have hG_meas : ∀ n k, MeasurableSet[preNextSpatialSigma ξ θ k] (G n k) := fun n k ↦
    Finset.measurableSet_biInter _ fun x hx ↦ by
      have hxk : x < k := (Finset.mem_Ico.mp hx).2
      let _ : MeasurableSpace Ω := preNextSpatialSigma ξ θ k
      have hsft : Measurable fun ω ↦ siteFireTime (ξ ω) (θ ω) 0 x 0 :=
        (measurable_siteFireTime_zero_preNextSpatialSigma ξ θ x).mono
          (preNextSpatialSigma_mono ξ θ hxk.le) le_rfl
      exact (measurableSet_le measurable_const hsft).inter
        (measurableSet_le ((hsft.add measurable_const).add
          (measurable_xi_of_lt_preNextSpatialSigma ξ θ hxk 1)) measurable_const)
  have hstep : ∀ n ≥ N₁, ∀ k ∈ Finset.Ico ((n + 1) / 2) (n + 1),
      P.real (G n (k + 1)) ≤ (1 - (n : ℝ) ^ (-(1 - ε' + 2 * δ))) * P.real (G n k) := by
    intro n hn k hk
    obtain ⟨hk_lo, _⟩ := Finset.mem_Ico.mp hk
    have hn4 : 4 ≤ n := (hN₁ n hn).1
    have hratio_n : Real.exp θ₀ * (2 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (-δ) ≤ 1 := (hN₁ n hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_ge_half : (n : ℝ) / 2 ≤ (k : ℝ) := by
      have hreal : (n : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2)).trans (Nat.mul_le_mul_left 2 hk_lo)
      linarith
    have hB_eq : (2 - ε') * Real.log (n : ℝ) - ((1 - δ) * Real.log (k : ℝ) + θ₀) ≤
        (1 - ε' + 2 * δ) * Real.log (n : ℝ) := by
      have hlog_k := Real.log_le_log (by positivity) hk_ge_half
      rw [Real.log_div hn_pos.ne' two_ne_zero] at hlog_k
      have hexp_le : Real.log (Real.exp θ₀ * (2 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (-δ)) ≤ 0 :=
        Real.log_nonpos (by positivity) hratio_n
      have hlog_id : Real.log (Real.exp θ₀ * (2 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (-δ)) =
          θ₀ + (1 - δ) * Real.log 2 - δ * Real.log (n : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
          Real.log_rpow zero_lt_two, Real.log_rpow hn_pos]; ring
      have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_lt_1.le
      nlinarith [hlog_id ▸ hexp_le]
    let B_n : ℝ := (1 - ε' + 2 * δ) * Real.log (n : ℝ)
    let H : Set Ω := G n k ∩ {ω | (1 - δ) * Real.log (k : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 k 0}
    have hH_pre : MeasurableSet[preNextSpatialSigma ξ θ k] H := by
      let _ : MeasurableSpace Ω := preNextSpatialSigma ξ θ k
      exact (hG_meas n k).inter
        (measurableSet_le measurable_const
          (measurable_siteFireTime_zero_preNextSpatialSigma ξ θ k))
    have hB_nn : 0 ≤ B_n :=
      mul_nonneg h1ε2δ_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have hG1_sub : G n (k + 1) ⊆ H ∩ {ω | ξ ω k 1 ≤ B_n} := fun ω hω ↦ by
      have hmem_k := Set.mem_iInter₂.mp hω k (Finset.mem_Ico.mpr ⟨hk_lo, Nat.lt_succ_self k⟩)
      have hGk : ω ∈ G n k := Set.mem_iInter₂.mpr fun x hx ↦
        Set.mem_iInter₂.mp hω x (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hx).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hx).2⟩)
      refine ⟨⟨hGk, hmem_k.1⟩, ?_⟩
      change ξ ω k 1 ≤ B_n; dsimp [B_n]; linarith [hmem_k.1, hmem_k.2, hB_eq]
    have hexp_Bn : Real.exp (-B_n) = (n : ℝ) ^ (-(1 - ε' + 2 * δ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [B_n]; ring
    have hpow_le_1 : (n : ℝ) ^ (-(1 - ε' + 2 * δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc P.real (G n (k + 1))
        ≤ P.real (H ∩ {ω | ξ ω k 1 ≤ B_n}) := measureReal_mono hG1_sub
      _ = (1 - (n : ℝ) ^ (-(1 - ε' + 2 * δ))) * P.real H := by
          rw [measureReal_inter_preNext_xi_one_le h hH_pre hB_nn, hexp_Bn]
      _ ≤ (1 - (n : ℝ) ^ (-(1 - ε' + 2 * δ))) * P.real (G n k) :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (by linarith)
  have hprob_G : ∀ᶠ n : ℕ in atTop,
      P.real (G n (n + 1)) ≤ Real.exp (-((n : ℝ) ^ (ε' - 2 * δ) / 2)) := by
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := (hN₁ n hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let a : ℕ := (n + 1) / 2
    let q : ℝ := 1 - (n : ℝ) ^ (-(1 - ε' + 2 * δ))
    have hq_nn : 0 ≤ q := by
      have h1 : (n : ℝ) ^ (-(1 - ε' + 2 * δ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      dsimp [q]; linarith
    have h_iter : ∀ j ≤ n + 1 - a, P.real (G n (a + j)) ≤ q ^ j := fun j hj ↦ by
      induction j with
      | zero =>
        rw [show G n (a + 0) = Set.univ by ext ω; simp [G, a], probReal_univ, pow_zero]
      | succ j ih =>
        calc P.real (G n (a + (j + 1)))
            ≤ q * P.real (G n (a + j)) :=
              hstep n hn (a + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          _ ≤ q * q ^ j := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hq_nn
          _ = q ^ (j + 1) := by ring
    have hGn1 : P.real (G n (n + 1)) ≤ q ^ (n + 1 - a) := by
      simpa [Nat.add_sub_of_le (by omega : a ≤ n + 1)] using h_iter (n + 1 - a) le_rfl
    have h_pow_exp : q ^ (n + 1 - a) ≤ Real.exp (-(((n + 1 - a : ℕ) : ℝ) *
        (n : ℝ) ^ (-(1 - ε' + 2 * δ)))) := by
      have hq_exp : q ≤ Real.exp (-((n : ℝ) ^ (-(1 - ε' + 2 * δ)))) :=
        (Real.add_one_le_exp _).trans_eq' (by dsimp [q]; ring)
      have h1 := pow_le_pow_left₀ hq_nn hq_exp (n + 1 - a)
      rw [← Real.exp_nat_mul, mul_neg] at h1; exact h1
    refine (hGn1.trans h_pow_exp).trans (Real.exp_le_exp.mpr ?_)
    have h_half_le : (n : ℝ) / 2 ≤ ((n + 1 - a : ℕ) : ℝ) := by
      have hnat : (n : ℝ) ≤ 2 * ((n + 1 - a : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n + 1 - a))
      linarith
    have hmul_le : ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 - ε' + 2 * δ)) ≤
        ((n + 1 - a : ℕ) : ℝ) * (n : ℝ) ^ (-(1 - ε' + 2 * δ)) :=
      mul_le_mul_of_nonneg_right h_half_le (by positivity)
    have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 - ε' + 2 * δ)) = (n : ℝ) ^ (ε' - 2 * δ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    linarith
  have hsum_exp : Summable fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (ε' - 2 * δ) / 2)) := by
    set γ : ℝ := (ε' - 2 * δ) / 2
    have hγ : 0 < γ := by positivity
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
      ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    rw [← summable_nat_add_iff N₂]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff N₂).mpr (summable_exp_neg_rpow hγ))
    set n : ℕ := k + N₂
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ γ := hN₂ n (Nat.le_add_left N₂ k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra hle
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le_of_not_gt hle)
      rw [hn0, Nat.cast_zero, Real.zero_rpow hγ.ne'] at h2_le; linarith
    have hsq : (n : ℝ) ^ (ε' - 2 * δ) = (n : ℝ) ^ γ * (n : ℝ) ^ γ := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [γ]; ring
    exact Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hn_pos.le γ])
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum_exp hprob_G,
    ae_eventually_one_sub_mul_log_le_siteFireTime h hδ_pos,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_theta_nonneg z j,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hev_G hev_low hξω hθω hsite
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_G
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hev_low
  refine eventually_atTop.mpr ⟨max N₂ (2 * N₃), fun n hn ↦ ?_⟩
  have hnot_G : ω ∉ G n (n + 1) := hN₂ n (le_trans (le_max_left _ _) hn)
  simp only [G, Set.mem_iInter, Finset.mem_Ico, Set.mem_ofPred_eq, not_forall, not_and,
    not_le] at hnot_G
  obtain ⟨x, ⟨hx_lo, _⟩, hlt_sum⟩ := hnot_G
  have hlt_sft : (2 - ε') * Real.log (n : ℝ) <
      siteFireTime (ξ ω) (θ ω) 0 x 0 + θ₀ + ξ ω x 1 :=
    hlt_sum (hN₃ x (by have := le_trans (le_max_right N₂ (2 * N₃)) hn; omega))
  have htree1 : siteFireTime (ξ ω) (θ ω) 0 x 0 + θ₀ + ξ ω x 1 =
      treeAppearanceTime (ξ ω) (θ ω) 0 x 1 := by simp [treeAppearanceTime_succ, θ]
  have hle_x1 : treeAppearanceTime (ξ ω) (θ ω) 0 x 1 ≤ siteFireTime (ξ ω) (θ ω) 0 x 1 :=
    treeAppearanceTime_le_siteFireTime ((hsite x).1 1)
  have hle_n1 : siteFireTime (ξ ω) (θ ω) 0 x 1 ≤ siteFireTime (ξ ω) (θ ω) 0 n 1 :=
    siteFireTime_mono_left_zero_delta hξω hθω (by omega : x ≤ n) ((hsite n).1 1)
  exact (hlt_sft.trans_le ((htree1 ▸ hle_x1).trans hle_n1)).le

/-- Second-fire capture at record maxima (`Δ = 0`, constant `θ₀ > 0`): almost surely for all
sufficiently large record indices `i`, setting `m = (recordMax · i).toNat`, the second origin fire
reaching `m` ignites `m + 1`, so `siteFireTime · m 1 ≤ siteFireTime · (m + 1) 0` and
`siteFireTime · (m + 1) 0 ≤ siteFireTime · m 1 + θ₀`. -/
theorem ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      let m := (recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat
      siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 m 1 ≤ siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 (m + 1) 0 ∧
        siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 (m + 1) 0 ≤
          siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 m 1 + θ₀ := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  let B : ℕ → Set Ω := fun m ↦ {ω | (7 / 4 : ℝ) * Real.log (m : ℝ) + θ₀ ≤ ξ ω (m + 1) 0}
  have hsum : Summable fun m : ℕ ↦ ((m : ℝ) ^ (7 / 4 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hB_le : ∀ᶠ m : ℕ in atTop, P.real (B m) ≤ ((m : ℝ) ^ (7 / 4 : ℝ))⁻¹ :=
    eventually_atTop.mpr ⟨1, fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have ht_nn : 0 ≤ (7 / 4 : ℝ) * Real.log (m : ℝ) + θ₀ :=
        add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hm))) hθ₀.le
      have hprob := measureReal_ge_of_hasLaw_expMeasure_one (h.hasLaw_xi (m + 1) 0) ht_nn
      have hexp : Real.exp (-((7 / 4 : ℝ) * Real.log (m : ℝ) + θ₀)) ≤
          ((m : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hprob.le.trans hexp⟩
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum hB_le,
    ae_eventually_two_sub_mul_log_le_siteFireTime_one hθ₀ h (show (0 : ℝ) < 1 / 4 by norm_num),
    ae_strictMono_recordMax_zero_delta h hident,
    ae_forall_fireReach_lt_top_zero_delta h hident,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hev_xi hev_two ⟨hmono, hfin_rec, _⟩ hfin_reach hξω hsite
  have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
  have hev_m : ∀ᶠ m : ℕ in atTop,
      ξ ω (m + 1) 0 < (7 / 4 : ℝ) * Real.log (m : ℝ) + θ₀ ∧
      (7 / 4 : ℝ) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 m 1 := by
    filter_upwards [hev_xi, hev_two] with m hm_xi hm_two
    exact ⟨not_le.mp hm_xi, by linarith⟩
  filter_upwards [(strictMono_toNat_of_lt_top hmono hfin_rec).tendsto_atTop.eventually hev_m]
    with i ⟨hm_xi, hm_two⟩
  set m := (recordMax (ξ ω) (θ ω) 0 i).toNat
  have hrec_eq : recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) := (ENat.natCast_toNat (hfin_rec i).ne).symm
  obtain ⟨hc_rec, hr_rec, hnr_rec⟩ :=
    recordFireIdx_first_at_recordMax (fun k ↦ (hfin_reach k).ne) hunb hrec_eq
  have hθ_nn : ∀ z j, 0 ≤ θ ω z j := fun _ _ ↦ hθ₀.le
  obtain ⟨hc_k₁, hr_k₁⟩ :=
    recordFireIdx_succ_first_at_succ (fun k ↦ (hfin_reach k).ne) hunb hrec_eq
  obtain ⟨r₂, hcr₂, hrr₂⟩ := (hsite m).1 1
  have hr₂_reach_m1 : fireReaches (ξ ω) (θ ω) 0 (m + 1) r₂ := by
    have hiff := fireReaches_succ_zero_delta_iff (hξω m) (hθ_nn m) hrr₂
    dsimp only at hiff
    have hcr₂' : siteFireCount (ξ ω) (θ ω) 0 m r₂ = 1 := hcr₂
    rw [hcr₂'] at hiff
    have hc_m1_r₂ : siteFireCount (ξ ω) (θ ω) 0 (m + 1) r₂ = 0 := by
      classical
      rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hq hrq
      have hqm : fireReaches (ξ ω) (θ ω) 0 m q := fireReaches_of_succ hrq
      have hlt_q := hcr₂' ▸ siteFireCount_lt_of_lt (Finset.mem_range.mp hq) hqm
      have hcq0 : siteFireCount (ξ ω) (θ ω) 0 m q = 0 := by omega
      have hq_eq : q = recordFireIdx (ξ ω) (θ ω) 0 i := by
        rcases lt_trichotomy q (recordFireIdx (ξ ω) (θ ω) 0 i) with h1 | h1 | h1
        · exact absurd (hcq0.trans hc_rec.symm) (siteFireCount_lt_of_lt h1 hqm).ne
        · exact h1
        · exact absurd (hc_rec.trans hcq0.symm) (siteFireCount_lt_of_lt h1 hr_rec).ne
      exact hnr_rec (hq_eq ▸ hrq)
    rw [hc_m1_r₂, treeAppearanceTime_zero] at hiff
    exact hiff.mpr (Or.inr ⟨hθ₀, by dsimp [θ]; linarith⟩)
  have hk₁_le_r₂ : recordFireIdx (ξ ω) (θ ω) 0 (i + 1) ≤ r₂ := by
    by_contra! hgt
    have := siteFireCount_lt_of_lt hgt hr₂_reach_m1; rw [hc_k₁] at this; omega
  have hk₁_eq_r₂ : recordFireIdx (ξ ω) (θ ω) 0 (i + 1) = r₂ := by
    rcases lt_or_eq_of_le hk₁_le_r₂ with hlt | heq
    · exfalso
      have hcr₂' : siteFireCount (ξ ω) (θ ω) 0 m r₂ = 1 := hcr₂
      have hcm_k₁_lt := hcr₂' ▸ siteFireCount_lt_of_lt hlt (fireReaches_of_succ hr_k₁)
      have hcm_k₁ : siteFireCount (ξ ω) (θ ω) 0 m (recordFireIdx (ξ ω) (θ ω) 0 (i + 1)) = 0 :=
        Nat.lt_one_iff.mp hcm_k₁_lt
      have h_gt : recordFireIdx (ξ ω) (θ ω) 0 i < recordFireIdx (ξ ω) (θ ω) 0 (i + 1) :=
        (strictMono_recordFireIdx_and_recordMax (fun k ↦ (hfin_reach k).ne) hunb).1
          (Nat.lt_succ_self i)
      exact absurd (hc_rec.trans hcm_k₁.symm) (siteFireCount_lt_of_lt h_gt hr_rec).ne
    · exact heq
  have harr_eq := fireArrivalTime_succ_zero_delta (hξω m) (hθ_nn m) hr_k₁
  rw [hk₁_eq_r₂, show siteFireCount (ξ ω) (θ ω) 0 m r₂ = 1 from hcr₂, ← hk₁_eq_r₂, hc_k₁,
    treeAppearanceTime_zero] at harr_eq
  change siteFireTime (ξ ω) (θ ω) 0 m 1 ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ∧
    siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ siteFireTime (ξ ω) (θ ω) 0 m 1 + θ₀
  rw [siteFireTime_eq_fireArrivalTime hc_k₁ hr_k₁, harr_eq]
  exact ⟨le_max_right _ _, max_le (by linarith) (le_add_of_nonneg_right hθ₀.le)⟩

/-- Polynomial step amplification at record maxima: under `Δ = 0` and constant `θ₀ > 0`, for
every `ε'' < 1`, almost surely `(recordMax · i).toNat ^ (1 + ε'') ≤ (recordMax · (i + 1)).toNat`
for all sufficiently large `i`. -/
theorem ae_eventually_recordMax_rpow_le_recordMax_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) {ε'' : ℝ} (hε'' : ε'' < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ (1 + ε'') ≤
        ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1)).toNat : ℝ) := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  set α : ℝ := max (3 / 2) (1 + ε'')
  have hα_lt_2 : α < 2 := max_lt (by norm_num) (by linarith)
  set η : ℝ := (2 - α) / 2
  have hη_pos : 0 < η := by positivity
  have h2η_pos : 0 < 2 - η := by
    have : 3 / 2 ≤ α := le_max_left _ _; dsimp [η]; linarith
  set γ : ℝ := 2 - η - α
  have hγ_pos : 0 < γ := by dsimp [γ, η]; linarith
  set r : ℝ := 2 / γ
  let Bad : ℕ → Set Ω := fun i ↦
    {ω | ∃ m : ℕ, recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m ∧
      (2 - η) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ∧
      ∃ u ∈ Finset.range ⌈(m : ℝ) ^ α⌉₊, (2 - η) * Real.log (m : ℝ) < ξ ω (m + 2 + u) 0}
  have hsum_bad : Summable fun i : ℕ ↦ (2 : ℝ) * ((i : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  have hBad_le : ∀ᶠ i : ℕ in atTop, P.real (Bad i) ≤ (2 : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
    let S₁ : ℕ → Set Ω := fun m ↦
      {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m ∧
        (2 - η) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0}
    let E : ℕ → Set Ω := fun m ↦ S₁ m ∩
      (fun ω k ↦ ξ ω (m + 2 + k) 0) ⁻¹'
        {z | ∃ u ∈ Finset.range ⌈(m : ℝ) ^ α⌉₊, (2 - η) * Real.log (m : ℝ) < z u}
    have hBad_eq : Bad i = ⋃ m : ℕ, E m := by
      ext ω; simp only [Bad, E, S₁, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq]; tauto
    have hFib_disj :
        Pairwise (Disjoint on fun m : ℕ ↦ {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne (Nat.cast_injective (h₁.symm.trans h₂))
    have hFib_meas : ∀ m : ℕ, MeasurableSet {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} := fun m ↦
      measurableSet_eq_fun (measurable_recordMax h.measurable_xi h.measurable_theta
        h.measurable_delta i) measurable_const
    obtain ⟨hsumm_fib, hsum_fib⟩ := measureReal_iUnion_disjoint_le_one (P := P) hFib_disj hFib_meas
    have hE_bound : ∀ m, P.real (E m) ≤
        ((2 : ℝ) * ((i : ℝ) ^ 2)⁻¹) * P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
      fun m ↦ by
      by_cases hm_cond : (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m
      · set L : ℕ := ⌈(m : ℝ) ^ α⌉₊
        have hS₁_rec : MeasurableSet[recordSpatialSigma ξ θ 0 m] (S₁ m) := by
          rw [show S₁ m = {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} ∩
              {ω | (2 - η) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0} by
            ext ω; simp [S₁, hm_cond.1, hm_cond.2]]
          let _ : MeasurableSpace Ω := recordSpatialSigma ξ θ 0 m
          exact (measurableSet_recordMax_eq_coe_recordSpatialSigma ξ θ 0 i m).inter
            (measurableSet_le measurable_const
              (measurable_siteFireTime_succ_zero_recordSpatialSigma ξ θ 0 m))
        let TSet : Set (ℕ → ℝ) := {z | ∃ u ∈ Finset.range L, (2 - η) * Real.log (m : ℝ) < z u}
        have hTSet : MeasurableSet TSet := by
          rw [show TSet = ⋃ u ∈ Finset.range L, {z : ℕ → ℝ | (2 - η) * Real.log (m : ℝ) < z u} by
            ext z; simp [TSet]]
          exact Finset.measurableSet_biUnion _ fun u _ ↦
            measurableSet_lt measurable_const (measurable_pi_apply u)
        have hE_eq := measureReal_inter_eq_mul_of_recordSpatialSigma h hS₁_rec hTSet
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_cond.2
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have ht_nn : 0 ≤ (2 - η) * Real.log (m : ℝ) :=
          mul_nonneg h2η_pos.le (Real.log_nonneg (by linarith))
        have hU_prob :
            P.real ((fun ω k ↦ ξ ω (m + 2 + k) 0) ⁻¹' TSet) ≤ (L : ℝ) * (m : ℝ) ^ (-(2 - η)) := by
          rw [show (fun ω k ↦ ξ ω (m + 2 + k) 0) ⁻¹' TSet =
              ⋃ u ∈ Finset.range L, {ω | (2 - η) * Real.log (m : ℝ) < ξ ω (m + 2 + u) 0} by
            ext ω; simp [TSet]]
          refine (measureReal_biUnion_finset_le (μ := P) _ _).trans ?_
          have hterm : ∀ u ∈ Finset.range L,
              P.real {ω | (2 - η) * Real.log (m : ℝ) < ξ ω (m + 2 + u) 0} =
                (m : ℝ) ^ (-(2 - η)) := fun u _ ↦ by
            rw [measureReal_gt_of_hasLaw_expMeasure_one (h.hasLaw_xi (m + 2 + u) 0) ht_nn,
              Real.rpow_def_of_pos hm_pos]; congr 1; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hL_le : (L : ℝ) ≤ 2 * (m : ℝ) ^ α := by
          have h1 : (L : ℝ) < (m : ℝ) ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by linarith) (by positivity)
          linarith
        have h_pow_le : (2 : ℝ) * (m : ℝ) ^ α * (m : ℝ) ^ (-(2 - η)) ≤ 2 * ((i : ℝ) ^ 2)⁻¹ := by
          have heq1 : (m : ℝ) ^ α * (m : ℝ) ^ (-(2 - η)) = (m : ℝ) ^ (-γ) := by
            rw [← Real.rpow_add hm_pos]; congr 1; dsimp [γ]; ring
          have heq2 : ((i : ℝ) ^ r) ^ (-γ) = ((i : ℝ) ^ 2)⁻¹ := by
            have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
            rw [← Real.rpow_mul hi_pos.le, show r * -γ = -2 by dsimp [r]; field_simp [hγ_pos.ne'],
              Real.rpow_neg hi_pos.le, Real.rpow_two]
          rw [mul_assoc, heq1, ← heq2]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hm_cond.1 (by linarith)) zero_le_two
        calc P.real (E m)
            = P.real (S₁ m) * P.real ((fun ω k ↦ ξ ω (m + 2 + k) 0) ⁻¹' TSet) := hE_eq
          _ ≤ P.real (S₁ m) * ((L : ℝ) * (m : ℝ) ^ (-(2 - η))) :=
              mul_le_mul_of_nonneg_left hU_prob measureReal_nonneg
          _ ≤ P.real (S₁ m) * ((2 * (m : ℝ) ^ α) * (m : ℝ) ^ (-(2 - η))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hL_le (by positivity)) measureReal_nonneg
          _ ≤ P.real (S₁ m) * (2 * ((i : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left h_pow_le measureReal_nonneg
          _ = (2 * ((i : ℝ) ^ 2)⁻¹) * P.real (S₁ m) := mul_comm _ _
          _ ≤ (2 * ((i : ℝ) ^ 2)⁻¹) * P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
              mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω ↦ hω.1) (by positivity)
      · have hemp : E m = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨⟨_, h1, h2, _⟩, _⟩ ↦
          hm_cond ⟨h1, h2⟩
        rw [hemp, measureReal_empty]; positivity
    rw [hBad_eq]
    calc P.real (⋃ m : ℕ, E m)
        ≤ ∑' m : ℕ, (2 * ((i : ℝ) ^ 2)⁻¹) *
            P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
          measureReal_iUnion_le_tsum_of_le (hsumm_fib.mul_left _) hE_bound
      _ = (2 * ((i : ℝ) ^ 2)⁻¹) * ∑' m : ℕ, P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
          tsum_mul_left
      _ ≤ (2 * ((i : ℝ) ^ 2)⁻¹) * 1 := mul_le_mul_of_nonneg_left hsum_fib (by positivity)
      _ = 2 * ((i : ℝ) ^ 2)⁻¹ := mul_one _
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum_bad hBad_le,
    ae_eventually_rpow_le_recordMax hθ₀ h r,
    ae_eventually_two_sub_mul_log_le_siteFireTime_one hθ₀ h hη_pos,
    ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add hθ₀ h,
    ae_strictMono_recordMax_zero_delta h hident,
    ae_forall_fireReach_lt_top_zero_delta h hident,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hev_bad hev_r hev_two hev_cap ⟨hmono, hfin_rec, _⟩ hfin_reach hξω hsite
  have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
  filter_upwards [hev_bad, hev_r, hev_cap,
    (strictMono_toNat_of_lt_top hmono hfin_rec).tendsto_atTop.eventually
      ((eventually_ge_atTop 2).and hev_two)]
    with i hnot_bad hir hcap ⟨hm2, htwo⟩
  set m := (recordMax (ξ ω) (θ ω) 0 i).toNat
  have hrec_eq : recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) := (ENat.natCast_toNat (hfin_rec i).ne).symm
  have hsft_m1 : (2 - η) * Real.log (m : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 :=
    htwo.trans hcap.1
  have htail_bad : ¬ ∃ u ∈ Finset.range ⌈(m : ℝ) ^ α⌉₊,
      (2 - η) * Real.log (m : ℝ) < ξ ω (m + 2 + u) 0 := fun hex ↦
    hnot_bad ⟨m, hrec_eq, hir, hm2, hsft_m1, hex⟩
  push Not at htail_bad
  have hreach_L := recordMax_succ_ge_of_stop_interval hθ₀ hξω (fun k ↦ (hfin_reach k).ne) hunb
    (m₀ := m + 1) le_rfl hrec_eq fun u hu ↦ (htail_bad u hu).trans hsft_m1
  have hm1_toNat : m + 1 + ⌈(m : ℝ) ^ α⌉₊ ≤ (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat := by
    rw [← ENat.natCast_toNat (hfin_rec (i + 1)).ne] at hreach_L
    exact Nat.cast_le.mp hreach_L
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hpow_le : (m : ℝ) ^ (1 + ε'') ≤ (m : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (le_max_right _ _)
  have hceil : (m : ℝ) ^ α ≤ (⌈(m : ℝ) ^ α⌉₊ : ℝ) := Nat.le_ceil _
  have h_all : (m : ℝ) ^ (1 + ε'') ≤ ((m + 1 + ⌈(m : ℝ) ^ α⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact h_all.trans (by exact_mod_cast hm1_toNat)

/-- Doubly exponential growth of record maxima (`Δ = 0`, constant `θ₀ > 0`): there exists
`α > 0` such that almost surely `exp (exp (α * i)) ≤ (recordMax · i).toNat` for all sufficiently
large record indices `i`. -/
theorem ae_exists_pos_eventually_exp_exp_le_recordMax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) :
    ∃ α > 0, ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      Real.exp (Real.exp (α * (i : ℝ))) ≤ ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) := by
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  refine ⟨Real.log (3 / 2) / 2, div_pos (Real.log_pos (by norm_num)) zero_lt_two, ?_⟩
  filter_upwards [ae_eventually_recordMax_rpow_le_recordMax_succ hθ₀ h
      (show (1 / 2 : ℝ) < 1 by norm_num),
    ae_strictMono_recordMax_zero_delta h (fun _ ↦ IdentDistrib.refl aemeasurable_const)]
    with ω hstep ⟨hmono, hfin, _⟩
  obtain ⟨κ, hκ⟩ := eventually_atTop.mp
    ((hstep.and ((strictMono_toNat_of_lt_top hmono hfin).tendsto_atTop.eventually
      (eventually_ge_atTop 2))).and (eventually_ge_atTop 1))
  have h_pow_ind : ∀ k : ℕ, ((2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)) ≤
      ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (κ + k)).toNat : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, Real.rpow_one, add_zero]
      exact_mod_cast (hκ κ le_rfl).1.2
    | succ k ih =>
      have hk := (hκ (κ + k) (by omega)).1.1
      have h1 : (2 : ℝ) ^ ((3 / 2 : ℝ) ^ (k + 1)) = ((2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)) ^ (3 / 2 : ℝ) :=
        by rw [← Real.rpow_mul (by norm_num), pow_succ, mul_comm ((3 / 2 : ℝ) ^ k) (3 / 2)]
      rw [h1, ← Nat.add_assoc κ k 1]
      refine (Real.rpow_le_rpow (by positivity) ih (by norm_num)).trans ?_
      simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using hk
  set α : ℝ := Real.log (3 / 2) / 2
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have htend : Tendsto (fun i : ℕ ↦
      Real.exp (Real.log (3 / 2) * (i : ℝ) / 2 - Real.log (3 / 2) * (κ : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_natCast_atTop_atTop.const_mul_atTop hlog32).atTop_div_const
        zero_lt_two).atTop_add tendsto_const_nhds)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually (eventually_ge_atTop (1 / Real.log 2)))
  refine eventually_atTop.mpr ⟨max κ N₀, fun i hi ↦ ?_⟩
  have hik : κ ≤ i := le_trans (le_max_left _ _) hi
  have hbase := h_pow_ind (i - κ)
  rw [Nat.add_sub_of_le hik] at hbase
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_exp_eq : (2 : ℝ) ^ ((3 / 2 : ℝ) ^ (i - κ)) =
      Real.exp (Real.log 2 * Real.exp ((i - κ : ℕ) * Real.log (3 / 2))) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1
    rw [← Real.rpow_natCast (3 / 2 : ℝ) (i - κ), Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h_arg_ge : Real.exp (α * (i : ℝ)) ≤
      Real.log 2 * Real.exp ((i - κ : ℕ) * Real.log (3 / 2)) := by
    have hmul : (i - κ : ℕ) * Real.log (3 / 2) =
        α * (i : ℝ) + (Real.log (3 / 2) * (i : ℝ) / 2 - Real.log (3 / 2) * (κ : ℝ)) := by
      rw [Nat.cast_sub hik]; dsimp [α]; ring
    rw [hmul, Real.exp_add]
    have h1 := (div_le_iff₀' hlog2).mp (hN₀ i (le_trans (le_max_right _ _) hi))
    nlinarith [Real.exp_pos (α * (i : ℝ))]
  exact ((Real.exp_le_exp.mpr h_arg_ge).trans_eq h_exp_eq.symm).trans hbase

/-- Concrete intended-domain witness for doubly exponential record-maximum growth on
`ForestFireSample` with unit-rate exponential regrowth, constant burning duration `θ₀ > 0`, and
zero spreading delays. -/
theorem ae_exists_pos_eventually_exp_exp_le_recordMax_sample {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ α > 0, ∀ᵐ ω ∂(forestFireMeasure 1 (fun _ _ ↦ Measure.dirac θ₀)
        (fun _ _ ↦ Measure.dirac 0)),
      ∀ᶠ i : ℕ in atTop,
        Real.exp (Real.exp (α * (i : ℝ))) ≤
          ((recordMax (sampleXi ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) := by
  let P := forestFireMeasure 1 (fun _ _ ↦ Measure.dirac θ₀) (fun _ _ ↦ Measure.dirac 0)
  have h1 : IsIndepForestFire P sampleXi sampleTheta sampleDelta :=
    isIndepForestFire_forestFireMeasure _ _ (fun _ _ ↦ by simp [hθ₀.le]) (fun _ _ ↦ by simp)
  have h2 : IsIndepForestFire P sampleXi (fun _ _ _ ↦ θ₀) sampleDelta :=
    isIndepForestFire_const_theta h1 hθ₀.le
  have h3 : IsIndepForestFire P sampleXi (fun _ _ _ ↦ θ₀) 0 := isIndepForestFire_zero_delta h2
  exact ae_exists_pos_eventually_exp_exp_le_recordMax hθ₀ h3

end UnconditionalDoublyExponentialGrowth

end Papers.arxiv_2411_13419
