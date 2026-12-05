module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.UsualMixing

import Mathlib.MeasureTheory.Covering.LiminfLimsup

/-!
# Recurrence and Topological Transitivity from Ergodic Subsequences

Formalizes Section 7 (`\label{sec:rec}`) of *Mixing and ergodicity of compositions of inner
functions* (`arXiv:2405.06411`):

- **Theorem 1.6(i) (`\label{prop:rec}`)**: if `{T_n}_{n ≥ 1}` is a sequence of measurable,
  measure-preserving transformations of a probability space `(X, μ)` admitting an ergodic
  subsequence, then `{T_n}` is recurrent (`isRecurrentSeq_of_exists_ergodic_subseq`).
- **Theorem 1.6(ii) (`\label{prop:rec}`)**: if, furthermore, `supp(μ) = X`
  (`Measure.IsOpenPosMeasure μ`) and `X` is a second-countable topological space, then `μ`-almost
  every point `x ∈ X` has a dense forward orbit `{T_n(x) : n ≥ 1}`
  (`ae_denseRange_of_exists_ergodic_subseq`).

## Main declarations

- `Papers.«arxiv-2405.06411».isRecurrentSeq_of_exists_ergodic_subseq`
- `Papers.«arxiv-2405.06411».ae_denseRange_of_exists_ergodic_subseq`
- `Papers.«arxiv-2405.06411».isRecurrentSeq_and_ae_denseRange_of_exists_ergodic_subseq`

## Source correspondence

- `\label{prop:rec}` (part (i)): `isRecurrentSeq_of_exists_ergodic_subseq`.
- `\label{prop:rec}` (part (ii)): `ae_denseRange_of_exists_ergodic_subseq`.
- `\label{prop:rec}` (combined): `isRecurrentSeq_and_ae_denseRange_of_exists_ergodic_subseq`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

section Recurrence

private lemma ae_frequently_mem_of_exists_ergodic_subseq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, 1 ≤ n → MeasurePreserving (T n) μ μ)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) (hsub1 : ∀ k, 1 ≤ sub k)
    (herg : IsErgodicSeq μ (fun k ↦ T (sub (k - 1))))
    {A : Set X} (hA : MeasurableSet A) (hA_pos : μ A ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T (n + 1) x ∈ A := by
  let S : ℕ → X → X := fun k ↦ T (sub (k - 1))
  let φ : X → ℂ := A.indicator 1
  have hφ_mem : MemLp φ 2 μ :=
    MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [φ, hx])
  have hint_φ : ∫ y, φ y ∂μ = ((μ A).toReal : ℂ) := by
    change ∫ y, A.indicator (fun _ ↦ (1 : ℂ)) y ∂μ = _
    rw [integral_indicator_const 1 hA]
    simp [Measure.real]
  let avg : ℕ → X → ℂ := fun N x ↦ (N : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, φ (S k x)
  let err : ℕ → ℝ := fun N ↦ ∫ x, ‖avg N x - ((μ A).toReal : ℂ)‖ ^ 2 ∂μ
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h0 := herg φ hφ_mem
    simp_rw [hint_φ] at h0
    exact h0
  have hex_K : ∀ m : ℕ, ∃ K : ℕ, ∀ N ≥ K, err N < (1 / 8 : ℝ) ^ (m + 1) := by
    intro m
    have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ (m + 1) := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp herr_tend ((1 / 8 : ℝ) ^ (m + 1)) hpos
    refine ⟨K, fun N hN ↦ ?_⟩
    have hd := hK N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd
    exact hd
  let K : ℕ → ℕ := fun m ↦ (hex_K m).choose
  have hK_spec : ∀ m : ℕ, ∀ N ≥ K m, err N < (1 / 8 : ℝ) ^ (m + 1) :=
    fun m ↦ (hex_K m).choose_spec
  let M : ℕ → ℕ := Nat.rec (K 0) fun m prev ↦ max (prev + 1) (K (m + 1))
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [M]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ m : ℕ, K m ≤ M m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have herr_M : ∀ m : ℕ, err (M m) < (1 / 8 : ℝ) ^ (m + 1) :=
    fun m ↦ hK_spec m (M m) (hM_ge m)
  let E : ℕ → Set X := fun m ↦
    {x : X | (1 / 2 : ℝ) ^ (m + 1) ≤ ‖avg (M m) x - ((μ A).toReal : ℂ)‖}
  have havg_meas : ∀ N : ℕ, Measurable (avg N) := by
    intro N
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact (measurable_const.indicator hA).comp (hT (sub (k - 1)) (hsub1 (k - 1))).measurable
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦
    measurableSet_le measurable_const ((havg_meas (M m)).sub measurable_const).norm
  have hE_le : ∀ m : ℕ, μ (E m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
    intro m
    let r : ℝ := (1 / 2 : ℝ) ^ (m + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hint_err : Integrable (fun x ↦ ‖avg (M m) x - ((μ A).toReal : ℂ)‖ ^ 2) μ := by
      have hm : MemLp (fun x ↦ avg (M m) x - ((μ A).toReal : ℂ)) 2 μ := by
        have hsum : MemLp (fun x ↦ ∑ k ∈ Finset.Icc 1 (M m), φ (S k x)) 2 μ := by
          induction Finset.Icc 1 (M m) using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            have hterm : MemLp (fun x ↦ φ (S k x)) 2 μ :=
              hφ_mem.comp_measurePreserving (hT (sub (k - 1)) (hsub1 (k - 1)))
            have hadd : MemLp (fun x ↦ φ (S k x) + ∑ j ∈ s, φ (S j x)) 2 μ := hterm.add ih
            simpa only [Finset.sum_insert hk] using hadd
        exact (hsum.const_mul _).sub (memLp_const _)
      exact (hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have hmarkov : r ^ 2 * (μ (E m)).toReal ≤ err (M m) := by
      calc r ^ 2 * (μ (E m)).toReal
          = ∫ _x in E m, r ^ 2 ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ x in E m, ‖avg (M m) x - ((μ A).toReal : ℂ)‖ ^ 2 ∂μ := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ (E m)))
                hint_err.integrableOn (hE_meas m) fun x hx ↦ ?_
              exact pow_le_pow_left₀ hr_pos.le hx 2
        _ ≤ err (M m) :=
              setIntegral_le_integral hint_err (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have htoReal_le : (μ (E m)).toReal ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      have h1 : r ^ 2 * (μ (E m)).toReal < (1 / 8 : ℝ) ^ (m + 1) :=
        hmarkov.trans_lt (herr_M m)
      have hdiv : (μ (E m)).toReal < (1 / 8 : ℝ) ^ (m + 1) / r ^ 2 :=
        (lt_div_iff₀' hsq_pos).mpr h1
      have hrat : (1 / 8 : ℝ) ^ (m + 1) / r ^ 2 = (1 / 2 : ℝ) ^ (m + 1) := by
        dsimp [r]
        rw [← pow_mul, div_pow, one_pow, div_pow, one_pow, div_div_div_eq, mul_one, one_mul]
        have hpow : (2 : ℝ) ^ (3 * (m + 1)) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have h8 : (8 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (3 * (m + 1)) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
        rw [h8, hpow, div_pow, one_pow, show (m + 1) * 2 = 2 * (m + 1) by omega, one_div]
        exact div_mul_cancel_right₀ (by positivity : (2 : ℝ) ^ (2 * (m + 1)) ≠ 0) _
      linarith
    calc μ (E m) = ENNReal.ofReal (μ (E m)).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top μ (E m))).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := ENNReal.ofReal_le_ofReal htoReal_le
  have hsum_ne_top : ∑' m : ℕ, μ (E m) ≠ ⊤ := by
    have hsum_geom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        (add_left_injective 1)
    have htop : ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (tsum_le_tsum hE_le)
  have hbc : μ (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae_not_limsup : ∀ᵐ x ∂μ, x ∉ limsup E atTop :=
    ae_iff.mpr (by simpa using hbc)
  filter_upwards [hae_not_limsup] with x hx
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hx
  have hlim_x : Tendsto (fun m : ℕ ↦ avg (M m) x) atTop (𝓝 ((μ A).toReal : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgeom : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hx] with m hm
    dsimp [E] at hm
    push Not at hm
    exact hm.le
  by_contra hnot_freq
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
  obtain ⟨N₀, hN₀⟩ := hnot_freq
  have hconst_sum : ∀ N ≥ N₀ + 1,
      ∑ k ∈ Finset.Icc 1 N, φ (S k x) = ∑ k ∈ Finset.Icc 1 (N₀ + 1), φ (S k x) := by
    intro N hN
    have hIcc : Finset.Icc 1 N = Finset.Icc 1 (N₀ + 1) ∪ Finset.Icc (N₀ + 2) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N₀ + 1)) (Finset.Icc (N₀ + 2) N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hIcc, Finset.sum_union hdisj, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ge : N₀ + 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub_ge : N₀ + 1 ≤ sub (k - 1) := by
      have hid : k - 1 ≤ sub (k - 1) := hsub.id_le (k - 1)
      omega
    have hnotA : T (sub (k - 1)) x ∉ A := by
      have h1 := hN₀ (sub (k - 1) - 1) (by omega)
      have hidx : sub (k - 1) - 1 + 1 = sub (k - 1) := by
        have := hsub1 (k - 1); omega
      rwa [hidx] at h1
    simp [S, φ, hnotA]
  let C₀ : ℂ := ∑ k ∈ Finset.Icc 1 (N₀ + 1), φ (S k x)
  have hlim_zero : Tendsto (fun m : ℕ ↦ avg (M m) x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (Nat.cast (M m) : ℂ)⁻¹ * C₀) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ ↦ (Nat.cast (M m) : ℂ)⁻¹) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hM_mono.tendsto_atTop))).congr
          fun m ↦ by simp
      simpa using hinv.mul_const C₀
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with m hm
    have hMm : N₀ + 1 ≤ M m := hm.trans (hM_mono.id_le m)
    dsimp [avg]
    rw [hconst_sum (M m) hMm]
  have heq0 : ((μ A).toReal : ℂ) = 0 := tendsto_nhds_unique hlim_x hlim_zero
  have htoReal0 : (μ A).toReal = 0 := Complex.ofReal_eq_zero.mp heq0
  rcases (ENNReal.toReal_eq_zero_iff (μ A)).mp htoReal0 with hzero | htop
  · exact hA_pos hzero
  · exact measure_ne_top μ A htop

/-- **Theorem 1.6(i) (`\label{prop:rec}`)**: if `{T_n}_{n ≥ 1}` is a sequence of measurable,
measure-preserving transformations of a probability space `(X, μ)` admitting an ergodic
subsequence, then `{T_n}` is recurrent. -/
theorem isRecurrentSeq_of_exists_ergodic_subseq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, 1 ≤ n → MeasurePreserving (T n) μ μ)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) (hsub1 : ∀ k, 1 ≤ sub k)
    (herg : IsErgodicSeq μ (fun k ↦ T (sub (k - 1)))) :
    IsRecurrentSeq μ T := by
  intro A hA
  by_cases hA0 : μ A = 0
  · have hae_not : ∀ᵐ x ∂μ, x ∉ A := ae_iff.mpr (by simpa using hA0)
    filter_upwards [hae_not] with x hx hxA
    exact False.elim (hx hxA)
  · filter_upwards [ae_frequently_mem_of_exists_ergodic_subseq hT hsub hsub1 herg hA hA0]
      with x hx _
    rw [Filter.frequently_atTop] at hx ⊢
    intro N
    obtain ⟨n, hn, hmem⟩ := hx N
    exact ⟨n + 1, by omega, hmem⟩

/-- **Theorem 1.6(ii) (`\label{prop:rec}`)**: if, in addition to admitting an ergodic
subsequence, `X` is a second-countable topological space and `supp(μ) = X`
(`Measure.IsOpenPosMeasure μ`), then `μ`-almost every `x ∈ X` has a dense forward orbit
`{T_n(x) : n ≥ 1}`. -/
theorem ae_denseRange_of_exists_ergodic_subseq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, 1 ≤ n → MeasurePreserving (T n) μ μ)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) (hsub1 : ∀ k, 1 ≤ sub k)
    (herg : IsErgodicSeq μ (fun k ↦ T (sub (k - 1)))) :
    ∀ᵐ x ∂μ, DenseRange (fun n : ℕ ↦ T (n + 1) x) := by
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis X
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  let B_pos : Set (Set X) := {U ∈ B | U.Nonempty}
  have hB_pos_count : B_pos.Countable := hB_count.mono fun _ h ↦ h.1
  let bad : Set X → Set X := fun U ↦ {x : X | ¬ ∃ᶠ n in atTop, T (n + 1) x ∈ U}
  have hbad_null : ∀ U ∈ B_pos, μ (bad U) = 0 := by
    rintro U ⟨hUB, hUne⟩
    have hU_open : IsOpen U := hB_basis.isOpen hUB
    have hU_pos : μ U ≠ 0 := (hU_open.measure_pos μ hUne).ne'
    have hae := ae_frequently_mem_of_exists_ergodic_subseq hT hsub hsub1 herg hU_open.measurableSet
      hU_pos
    simpa [bad, ae_iff] using hae
  have hunion_null : μ (⋃ U ∈ B_pos, bad U) = 0 :=
    (measure_biUnion_null_iff hB_pos_count).mpr hbad_null
  have hae_good : ∀ᵐ x ∂μ, x ∉ ⋃ U ∈ B_pos, bad U := by
    rw [ae_iff]
    convert hunion_null using 2
    ext x
    simp
  filter_upwards [hae_good] with x hx
  rw [DenseRange, hB_basis.dense_iff]
  intro U hUB hUne
  have hxU : ∃ᶠ n in atTop, T (n + 1) x ∈ U := by
    by_contra hnot
    exact hx (mem_biUnion ⟨hUB, hUne⟩ hnot)
  obtain ⟨n, hn⟩ := hxU.exists
  exact ⟨T (n + 1) x, hn, ⟨n, rfl⟩⟩

/-- **Theorem 1.6 (`\label{prop:rec}`)**: combined recurrence and almost-sure dense-orbit
statement for sequences admitting an ergodic subsequence. -/
theorem isRecurrentSeq_and_ae_denseRange_of_exists_ergodic_subseq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, 1 ≤ n → MeasurePreserving (T n) μ μ)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) (hsub1 : ∀ k, 1 ≤ sub k)
    (herg : IsErgodicSeq μ (fun k ↦ T (sub (k - 1)))) :
    IsRecurrentSeq μ T ∧ ∀ᵐ x ∂μ, DenseRange (fun n : ℕ ↦ T (n + 1) x) :=
  ⟨isRecurrentSeq_of_exists_ergodic_subseq hT hsub hsub1 herg,
    ae_denseRange_of_exists_ergodic_subseq hT hsub hsub1 herg⟩

end Recurrence

end Papers.arxiv_2405_06411
