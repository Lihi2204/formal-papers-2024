module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MoranGluing

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational

/-!
# Stage-Sequence Existence and Moran-Like Tree Horizons and Words

This module builds on `MoranGluing` to establish under standard Lean axioms:
1. Dyadic potential oscillation convergence (`tendsto_potentialOsc_dyadic_zero`).
2. Concrete `0`-indexed stage-sequence existence theorems satisfying all conclusions of
   `\label{lem 3.8}` with `- 4 * γ` exponent for every `k : ℕ`, for both Romagnoli small-diameter
   open-cover entropy (`exists_moran_stage_seq_romagnoli`, arbitrary continuous `f`) and
   small-diameter partition entropy (`exists_moran_stage_seq_homeomorph`, homeomorphisms).
3. Lookahead repetition counts (`moranRepCount`), cluster horizons (`moranClusterTime`), tree level
   horizons (`moranTreeTime`), cluster/tree word spaces (`MoranClusterWord`, `MoranTreeWord`),
   prefix truncation (`moranWordTrunc`), and subword start times (`moranSubwordStart`),
   together with growth and asymptotic ratio estimates.

## Main declarations

- `Papers.arxiv_2407_15027.tendsto_potentialOsc_dyadic_zero`,
  `Papers.arxiv_2407_15027.exists_moran_stage_seq_romagnoli`,
  `Papers.arxiv_2407_15027.exists_moran_stage_seq_homeomorph`.
- `Papers.arxiv_2407_15027.moranRepCount`, `Papers.arxiv_2407_15027.moranRepCount_zero`,
  `Papers.arxiv_2407_15027.moranRepCount_succ`,
  `Papers.arxiv_2407_15027.one_le_moranRepCount`.
- `Papers.arxiv_2407_15027.moranClusterTime`, `Papers.arxiv_2407_15027.moranTreeTime`,
  `Papers.arxiv_2407_15027.MoranClusterWord`, `Papers.arxiv_2407_15027.MoranTreeWord`,
  `Papers.arxiv_2407_15027.moranWordTrunc`, `Papers.arxiv_2407_15027.moranSubwordStart`.
- `Papers.arxiv_2407_15027.tendsto_add_div_moranRepCount`,
  `Papers.arxiv_2407_15027.tendsto_moranTreeTime_add_div_moranRepCount_succ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §3, lines 740–792
and lines 803–808:
- Stage-sequence extraction for `\label{lem 3.8}` (`main.tex` lines 740–779).
- Lookahead repetition counts `{N_k}` and cluster/tree horizons `c_k, t_k` (`main.tex`
  lines 780–808).

## Formalization Notes

- In `main.tex` line 781, the denominator index in the second lookahead condition prints
  `N_k (n_{k+1} + m_{k+1})` instead of `N_i (n_i + m_i)`; `moranRepCount` dominates both
  `n_{k+2} + m_{k+2} + 1` and `∑_{i=0}^k N_i (n_i + m_i + n_{i+1} + m_{i+1} + 1)`, yielding clean
  `0`-limits for both `(n_{k+1} + m_{k+1}) / N_k` and `(t_k + m_{k+1}) / N_{k+1}`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Section 1: Stage-Sequence Existence -/

section StageSequences

private lemma exists_small_diam_ball_cover {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ 𝒰 : Finset (Set X),
      Dynamics.IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
      (∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < 5 * ε₀) ∧
      (∀ x : X, ∃ U ∈ (𝒰 : Set (Set X)), Metric.ball x (5 * ε₀ / 4) ⊆ U) := by
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (5 * ε₀ / 8)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
  let 𝒰 : Finset (Set X) := F.image fun z ↦ Metric.ball z (15 * ε₀ / 8)
  have hopen : ∀ U ∈ (𝒰 : Set (Set X)), IsOpen U := by
    intro U hU
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    exact Metric.isOpen_ball
  have hleb : ∀ x : X, ∃ U ∈ (𝒰 : Set (Set X)), Metric.ball x (5 * ε₀ / 4) ⊆ U := fun x ↦ by
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x))
    refine ⟨Metric.ball z (15 * ε₀ / 8),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzF), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hxz hy ⊢
    linarith [dist_triangle y x z]
  have hcov : Dynamics.IsSetCover Set.univ (𝒰 : Set (Set X)) := by
    rw [Dynamics.isSetCover_iff]
    intro x _
    obtain ⟨U, hU, hxU⟩ := hleb x
    exact mem_sUnion.mpr ⟨U, hU, hxU (Metric.mem_ball_self (by positivity))⟩
  have hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < 5 * ε₀ := by
    intro U hU
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨Metric.isBounded_ball, ?_⟩
    have hle := Metric.diam_ball (x := z) (r := 15 * ε₀ / 8) (by positivity)
    linarith
  exact ⟨𝒰, Dynamics.isOpenCover_iff.mpr ⟨hopen, hcov⟩, hdiam, hleb⟩

/-- Dyadic oscillation `potentialOsc ψ (ε₀ / 2 ^ (k + s))` tends to `0` as `k → ∞` for any
continuous function `ψ` on a compact pseudometric space. -/
theorem tendsto_potentialOsc_dyadic_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (s : ℕ) :
    Tendsto (fun k : ℕ ↦ potentialOsc ψ (ε₀ / 2 ^ (k + s))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ε₀ / (2 : ℝ) ^ (k + s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (ε₀ / (2 : ℝ) ^ s) * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ε₀ / (2 : ℝ) ^ s)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    refine h1.congr fun k ↦ ?_
    rw [pow_add, one_div, inv_pow, ← div_eq_mul_inv, div_div,
      mul_comm ((2 : ℝ) ^ s) ((2 : ℝ) ^ k)]
  have hnhdsGT : Tendsto (fun k : ℕ ↦ ε₀ / (2 : ℝ) ^ (k + s)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpow, Eventually.of_forall fun _ ↦ div_pos hε₀ (by positivity)⟩
  exact (tendsto_potentialOsc_zero hψ).comp hnhdsGT

private lemma exists_moran_stage_seq_of_cover_ent
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {α ε₀ γ C_rate : ℝ} (hε₀ : 0 < ε₀) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invMeasureLevelSet f φ α)
    (ent : Measure X → ℝ)
    (hC : C_rate ≤ ent (μ : Measure X) + Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X))
    (hconv : ∀ {δ : ℝ}, 0 < δ →
      ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure X),
        ((∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic f (ν i : Measure X))) ∧
        ent (μ : Measure X) + Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X) ≤
          ∑ i : Fin j, w i *
            (ent (ν i : Measure X) + Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(ν i : Measure X)) ∧
        |(∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X)) - ∫ x, φ x ∂(μ : Measure X)| < δ)
    (hkatok : ∀ {τ : Measure X} [IsProbabilityMeasure τ], Ergodic f τ →
      ENNReal.ofReal (ent τ) ≤
        MeasureTheory.katokLowerScaleEntropy τ f (5 * ε₀ / 4) (ENNReal.ofReal (γ / 4))) :
    ∃ (n m : ℕ → ℕ) (S : ℕ → Finset X),
      (∀ k, 1 ≤ n k ∧ (S k).Nonempty ∧ IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) ∧
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y) ∧
      (∀ k, ∀ x ∈ S k,
        |birkhoffAverage ℝ f φ (n k) x - α| <
          potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      (∀ k, Real.exp ((n k : ℝ) * (C_rate - 4 * γ)) ≤
        moranStagePartSum f ψ ε₀ (n k) (S k)) := by
  have hspec' := hasSpecification_iff_exists_isSpecGap.mp hspec
  choose m_raw hm_raw using fun k : ℕ ↦ hspec' (ε₀ / 2 ^ (2 * k + 7)) (by positivity)
  have hraw : ∀ k : ℕ, ∃ (n_k : ℕ) (S_k : Finset X),
      1 ≤ n_k ∧ S_k.Nonempty ∧
      (m_raw k : ℝ) / (n_k : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
      (∀ x ∈ S_k, ∀ y ∈ S_k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f n_k x y) ∧
      (∀ x ∈ S_k,
        |birkhoffAverage ℝ f φ n_k x - α| <
          potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      Real.exp ((n_k : ℝ) *
          (C_rate - 3 * γ -
            potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|)) ≤
        moranStagePartSum f ψ ε₀ n_k S_k := fun k ↦ by
    let δ_k : ℝ := min (γ / 8) (1 / (8 * ((k : ℝ) + 1)))
    have hδ_pos : 0 < δ_k := lt_min (by linarith [hγ.1]) (by positivity)
    have hδ_lt : δ_k < γ / 4 := (min_le_left _ _).trans_lt (by linarith [hγ.1])
    obtain ⟨j, w, ν, ⟨hw_pos, hw_sum, hErg⟩, hent_le, hφ_int⟩ := hconv hδ_pos
    rw [(mem_invMeasureLevelSet.mp hμ).2] at hφ_int
    have hj_pos : 0 < j := by
      by_contra hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq; simp at hw_sum
    let k' : ℕ := 2 * k + 1
    have hgap_k' : IsSpecGap f (ε₀ / 2 ^ (k' + 6)) (m_raw k) := hm_raw k
    let N_min : ℕ := (m_raw k) * (k + 1) + j + 1
    have hh : ∀ i, ENNReal.ofReal (ent (ν i : Measure X)) ≤
        MeasureTheory.katokLowerScaleEntropy (ν i : Measure X) f (5 * ε₀ / 4)
          (ENNReal.ofReal (γ / 4)) := fun i ↦ hkatok (hErg i)
    have hC_sum : C_rate ≤
        (∑ i, w i * (ent (ν i : Measure X) +
          Real.log (1 / (5 * ε₀)) * ∫ y, ψ y ∂(ν i : Measure X))) + δ_k := by
      linarith [hC, hent_le, hδ_pos]
    obtain ⟨nHat, -, S_k, ⟨hnHat_ge, hnk_pos, hSk_ne, -⟩, hSk_sep, -, hSk_birk, -, hSk_sum, -⟩ :=
      exists_moran_stage_glued_finset hf hφ hψ hε₀ hγ hδ_pos hδ_lt k' (m_raw k) hgap_k' w ν
        hw_pos hw_sum hErg hφ_int (fun i ↦ ent (ν i : Measure X)) hh hC_sum N_min
    let len : Fin j → ℕ := fun i ↦ ⌊w i * (nHat : ℝ)⌋₊
    let n_k : ℕ := moranStageLen len (m_raw k)
    have hsum_len_gt : (nHat : ℝ) - (j : ℝ) < ∑ i : Fin j, (len i : ℝ) := by
      have hlt : ∀ i : Fin j, w i * (nHat : ℝ) - 1 < (len i : ℝ) := fun i ↦ by
        linarith [Nat.lt_floor_add_one (w i * (nHat : ℝ))]
      calc (nHat : ℝ) - (j : ℝ)
          = (∑ i : Fin j, w i) * (nHat : ℝ) - ∑ _i : Fin j, (1 : ℝ) := by simp [hw_sum]
        _ = ∑ i : Fin j, (w i * (nHat : ℝ) - 1) := by rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ < ∑ i : Fin j, (len i : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hj_pos⟩⟩)
              fun i _ ↦ hlt i
    have hnk_gt : (m_raw k : ℝ) * ((k : ℝ) + 1) ≤ (n_k : ℝ) := by
      have hcast_nk : (n_k : ℝ) = (∑ i : Fin j, (len i : ℝ)) + (((j - 1) * m_raw k : ℕ) : ℝ) := by
        simp [n_k, moranStageLen_apply]
      have hnat_j : m_raw k * (k + 1) + j ≤ nHat := by dsimp only [N_min] at hnHat_ge; omega
      have hN_le : (m_raw k : ℝ) * ((k : ℝ) + 1) + (j : ℝ) ≤ (nHat : ℝ) := by
        exact_mod_cast hnat_j
      linarith [Nat.cast_nonneg (α := ℝ) ((j - 1) * m_raw k)]
    have hratio : (m_raw k : ℝ) / (n_k : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      have hnk_rpos : (0 : ℝ) < (n_k : ℝ) := Nat.cast_pos.mpr hnk_pos
      rw [div_le_div_iff₀ hnk_rpos (by positivity)]
      linarith
    have hosc_φ_le : potentialOsc φ (ε₀ / 2 ^ (k' + 6)) ≤ potentialOsc φ (ε₀ / 2 ^ (k + 6)) :=
      potentialOsc_mono hφ (div_le_div_of_nonneg_left hε₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by dsimp [k']; omega)))
    have hosc_ψ_le : potentialOsc ψ (ε₀ / 2 ^ (k' + 6)) ≤ potentialOsc ψ (ε₀ / 2 ^ (k + 6)) :=
      potentialOsc_mono hψ (div_le_div_of_nonneg_left hε₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by dsimp [k']; omega)))
    have hδ_bound : 2 * δ_k + 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      have hδk_le : δ_k ≤ 1 / (8 * ((k : ℝ) + 1)) := min_le_right _ _
      have hk'_eq : (k' : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by simp [k']; ring
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2_le : 1 / ((k' : ℝ) + 1) = 1 / (2 * ((k : ℝ) + 1)) := by rw [hk'_eq]
      have hfrac : 2 * (1 / (8 * ((k : ℝ) + 1))) + 1 / (2 * ((k : ℝ) + 1)) ≤
          1 / ((k : ℝ) + 1) := by
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
        have heq1 : 2 * (1 / (8 * ((k : ℝ) + 1))) + 1 / (2 * ((k : ℝ) + 1)) =
            (3 / 4) * (1 / ((k : ℝ) + 1)) := by
          field_simp [hk1_ne]; ring
        rw [heq1]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      linarith
    have hSk_birk' : ∀ x ∈ S_k,
        |birkhoffAverage ℝ f φ n_k x - α| <
          potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1) := fun x hx ↦
      (hSk_birk x hx).trans_le (by linarith)
    have hSk_sum' : Real.exp ((n_k : ℝ) *
          (C_rate - 3 * γ -
            potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|)) ≤
        moranStagePartSum f ψ ε₀ n_k S_k := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
        (Nat.cast_nonneg n_k))).trans hSk_sum
      have hmul := mul_le_mul_of_nonneg_right hosc_ψ_le (abs_nonneg (Real.log (1 / (5 * ε₀))))
      linarith
    exact ⟨n_k, S_k, hnk_pos, hSk_ne, hratio, hSk_sep, hSk_birk', hSk_sum'⟩
  let P_raw (k : ℕ) (n_k : ℕ) (S_k : Finset X) : Prop :=
    1 ≤ n_k ∧ S_k.Nonempty ∧
    (m_raw k : ℝ) / (n_k : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
    (∀ x ∈ S_k, ∀ y ∈ S_k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f n_k x y) ∧
    (∀ x ∈ S_k,
      |birkhoffAverage ℝ f φ n_k x - α| <
        potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
    Real.exp ((n_k : ℝ) *
        (C_rate - 3 * γ -
          potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|)) ≤
      moranStagePartSum f ψ ε₀ n_k S_k
  let n_raw : ℕ → ℕ := fun k ↦ (hraw k).choose
  let S_raw : ℕ → Finset X := fun k ↦ (hraw k).choose_spec.choose
  have hraw_spec : ∀ k, P_raw k (n_raw k) (S_raw k) := fun k ↦ (hraw k).choose_spec.choose_spec
  have hlim_ψ : Tendsto (fun k : ℕ ↦
      potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|) atTop (𝓝 0) := by
    simpa using (tendsto_potentialOsc_dyadic_zero hψ hε₀ 6).mul tendsto_const_nhds
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim_ψ γ hγ.1)
  have hK₀_le : ∀ k ≥ K₀,
      potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))| ≤ γ := fun k hk ↦ by
    have := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (potentialOsc_nonneg _ _) (abs_nonneg _))] at this
    exact this.le
  refine ⟨fun k ↦ n_raw (k + K₀), fun k ↦ m_raw (k + K₀), fun k ↦ S_raw (k + K₀),
    fun k ↦ ⟨(hraw_spec (k + K₀)).1, (hraw_spec (k + K₀)).2.1, (hm_raw (k + K₀)).mono_eps
      (div_le_div_of_nonneg_left hε₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))⟩,
    ?_, fun k ↦ (hraw_spec (k + K₀)).2.2.2.1, fun k x hx ↦ ?_, fun k ↦ ?_⟩
  · have hcomp : Tendsto (fun k : ℕ ↦ 1 / (((k + K₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat K₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun k ↦ (hraw_spec (k + K₀)).2.2.1)
  · refine ((hraw_spec (k + K₀)).2.2.2.2.1 x hx).trans_le (add_le_add ?_ ?_)
    · exact potentialOsc_mono hφ (div_le_div_of_nonneg_left hε₀.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    · exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
  · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg (n_raw (k + K₀))))).trans (hraw_spec (k + K₀)).2.2.2.2.2
    linarith [hK₀_le (k + K₀) (Nat.le_add_left K₀ k)]

/-- **Concrete Stage-Sequence Existence (Romagnoli Open-Cover Entropy)**: for any continuous
`f : X → X` with `Dynamics.HasSpecification f`, invariant measure `μ ∈ invMeasureLevelSet f φ α`,
and `C_rate` below `romagnoliSmallDiamEntropy f μ (5 * ε₀) + log(1 / (5 * ε₀)) * ∫ ψ dμ`, there
exist `0`-indexed sequences `(n, m, S)` satisfying all properties of `\label{lem 3.8}` with
`- 4 * γ` exponent for every `k : ℕ`, with zero callback binders. -/
theorem exists_moran_stage_seq_romagnoli
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {α ε₀ γ C_rate : ℝ} (hε₀ : 0 < ε₀) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invMeasureLevelSet f φ α)
    (hC : (C_rate : EReal) ≤
      (romagnoliSmallDiamEntropy f (μ : Measure X) (5 * ε₀) : EReal) +
        ((Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) :
    ∃ (n m : ℕ → ℕ) (S : ℕ → Finset X),
      (∀ k, 1 ≤ n k ∧ (S k).Nonempty ∧ IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) ∧
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y) ∧
      (∀ k, ∀ x ∈ S k,
        |birkhoffAverage ℝ f φ (n k) x - α| <
          potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      (∀ k, Real.exp ((n k : ℝ) * (C_rate - 4 * γ)) ≤
        moranStagePartSum f ψ ε₀ (n k) (S k)) := by
  have : IsProbabilityMeasure (μ : Measure X) := μ.prop
  obtain ⟨𝒰, h𝒰_open, h𝒰_diam, h𝒰_leb⟩ := exists_small_diam_ball_cover (X := X) hε₀
  have hrom_le : romagnoliSmallDiamEntropy f (μ : Measure X) (5 * ε₀) ≤
      ENNReal.ofReal
        (MeasureTheory.romagnoliOpenCoverEntropy f (μ : Measure X) (𝒰 : Set (Set X))) :=
    romagnoliSmallDiamEntropy_le_of_openCover f (μ : Measure X) h𝒰_open h𝒰_diam
  have hC_real : C_rate ≤
      MeasureTheory.romagnoliOpenCoverEntropy f (μ : Measure X) (𝒰 : Set (Set X)) +
        Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X) := by
    have hnn := MeasureTheory.romagnoliOpenCoverEntropy_nonneg f (μ : Measure X) (𝒰 : Set (Set X))
    have h1 := hC.trans (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrom_le) le_rfl)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  refine exists_moran_stage_seq_of_cover_ent hf hspec hφ hψ hε₀ hγ hμ
    (fun τ ↦ MeasureTheory.romagnoliOpenCoverEntropy f τ (𝒰 : Set (Set X))) hC_real
    (fun {δ} hδ ↦ exists_ergodic_convex_comb_romagnoli_pot (mem_invMeasureLevelSet.mp hμ).1
      𝒰.finite_toSet h𝒰_open hφ hψ (Real.log (1 / (5 * ε₀))) hδ)
    (fun {τ} _ hErg ↦ ?_)
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  exact romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy hErg 𝒰.finite_toSet h𝒰_meas
    h𝒰_open.isSetCover h𝒰_leb ⟨ENNReal.ofReal_pos.mpr (by linarith [hγ.1]), by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; linarith [hγ.2]⟩

/-- **Concrete Stage-Sequence Existence (Homeomorphism Small-Diam Partition Entropy)**: for any
homeomorphism `e : X ≃ₜ X` with `Dynamics.HasSpecification ⇑e`, invariant measure
`μ ∈ invMeasureLevelSet ⇑e φ α`, and `C_rate` below
`Dynamics.smallDiamPartitionEntropy ⇑e μ (5 * ε₀) + log(1 / (5 * ε₀)) * ∫ ψ dμ`, there exist
`0`-indexed sequences `(n, m, S)` satisfying all properties of `\label{lem 3.8}` with `- 4 * γ`
exponent for every `k : ℕ`, with zero callback binders. -/
theorem exists_moran_stage_seq_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {α ε₀ γ C_rate : ℝ} (hε₀ : 0 < ε₀) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invMeasureLevelSet (e : X → X) φ α)
    (hC : (C_rate : EReal) ≤
      (Dynamics.smallDiamPartitionEntropy (e : X → X) (μ : Measure X) (5 * ε₀) : EReal) +
        ((Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) :
    ∃ (n m : ℕ → ℕ) (S : ℕ → Finset X),
      (∀ k, 1 ≤ n k ∧ (S k).Nonempty ∧ IsSpecGap (e : X → X) (ε₀ / 2 ^ (k + 7)) (m k)) ∧
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y →
        9 * ε₀ / 8 < Dynamics.bowenDist (e : X → X) (n k) x y) ∧
      (∀ k, ∀ x ∈ S k,
        |birkhoffAverage ℝ (e : X → X) φ (n k) x - α| <
          potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      (∀ k, Real.exp ((n k : ℝ) * (C_rate - 4 * γ)) ≤
        moranStagePartSum (e : X → X) ψ ε₀ (n k) (S k)) := by
  have : IsProbabilityMeasure (μ : Measure X) := μ.prop
  obtain ⟨𝒰, h𝒰_open, h𝒰_diam, h𝒰_leb⟩ := exists_small_diam_ball_cover (X := X) hε₀
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  have hpart_le : Dynamics.smallDiamPartitionEntropy (e : X → X) (μ : Measure X) (5 * ε₀) ≤
      ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy (e : X → X) (μ : Measure X)
        (𝒰 : Set (Set X))) :=
    Dynamics.smallDiamPartitionEntropy_le_openCoverMeasureEntropy (e : X → X) (μ : Measure X)
      𝒰.finite_toSet h𝒰_meas h𝒰_open.isSetCover h𝒰_diam
  have hC_real : C_rate ≤
      MeasureTheory.openCoverMeasureEntropy (e : X → X) (μ : Measure X) (𝒰 : Set (Set X)) +
        Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure X) := by
    have hnn := MeasureTheory.openCoverMeasureEntropy_nonneg (e : X → X) (μ : Measure X)
      (𝒰 : Set (Set X))
    have h1 := hC.trans (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpart_le) le_rfl)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  refine exists_moran_stage_seq_of_cover_ent e.continuous hspec hφ hψ hε₀ hγ hμ
    (fun τ ↦ MeasureTheory.openCoverMeasureEntropy (e : X → X) τ (𝒰 : Set (Set X))) hC_real
    (fun {δ} hδ ↦ exists_ergodic_convex_comb_openCover_pot (mem_invMeasureLevelSet.mp hμ).1
      𝒰.finite_toSet h𝒰_open hφ hψ (Real.log (1 / (5 * ε₀))) hδ)
    (fun {τ} _ hErg ↦ ?_)
  exact openCoverMeasureEntropy_le_katokLowerScaleEntropy_homeomorph e hErg 𝒰.finite_toSet h𝒰_open
    h𝒰_leb
    (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; linarith [hγ.2])

end StageSequences

/-! ## Section 2: Lookahead Repetition Counts, Cluster/Tree Horizons, and Word Spaces -/

section TreeHorizonsAndWords

/-- Lookahead repetition counts $N_k$ with $N_0 = 1$ and recursive step large enough to dominate
both $(k + 2)(n_{k+2} + m_{k+2} + 1)$ and
$(k + 2)\sum_{i=0}^k N_i (n_i + m_i + n_{i+1} + m_{i+1} + 1)$. -/
def moranRepCount (n m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    (k + 2) * (n (k + 2) + m (k + 2) + 1 +
      ∑ i : Fin (k + 1), moranRepCount n m i.1 * (n i.1 + m i.1 + n (i.1 + 1) + m (i.1 + 1) + 1))

/-- Base value `moranRepCount n m 0 = 1`. -/
theorem moranRepCount_zero (n m : ℕ → ℕ) : moranRepCount n m 0 = 1 := by
  unfold moranRepCount; rfl

/-- Recursive value `moranRepCount n m (k + 1)`. -/
theorem moranRepCount_succ (n m : ℕ → ℕ) (k : ℕ) :
    moranRepCount n m (k + 1) =
      (k + 2) * (n (k + 2) + m (k + 2) + 1 +
        ∑ i ∈ Finset.range (k + 1),
          moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1)) := by
  conv_lhs => unfold moranRepCount
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1)) (k + 1)]

/-- `1 ≤ moranRepCount n m k` for every `k : ℕ`. -/
theorem one_le_moranRepCount (n m : ℕ → ℕ) (k : ℕ) : 1 ≤ moranRepCount n m k := by
  cases k with
  | zero => rw [moranRepCount_zero]
  | succ k' =>
    rw [moranRepCount_succ]
    have h1 : 1 ≤ n (k' + 2) + m (k' + 2) + 1 +
        ∑ i ∈ Finset.range (k' + 1),
          moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1) := by omega
    exact Nat.mul_pos (by omega) h1

/-- Cluster horizon $c_k = N_k n_k + (N_k - 1) m_k$ for the `k`-th intermediate set
$\mathcal{C}_k$. -/
def moranClusterTime (n m N : ℕ → ℕ) (k : ℕ) : ℕ :=
  N k * n k + (N k - 1) * m k

lemma moranClusterTime_def (n m N : ℕ → ℕ) :
    moranClusterTime n m N = fun k ↦ N k * n k + (N k - 1) * m k := by
  funext k; unfold moranClusterTime; rfl

/-- Evaluation of `moranClusterTime`. -/
@[simp] theorem moranClusterTime_apply (n m N : ℕ → ℕ) (k : ℕ) :
    moranClusterTime n m N k = N k * n k + (N k - 1) * m k := by
  unfold moranClusterTime; rfl

/-- Tree level horizon $t_k$ defined recursively by $t_0 = c_0$ and
$t_{k+1} = t_k + m_{k+1} + c_{k+1}$. -/
def moranTreeTime (n m N : ℕ → ℕ) : ℕ → ℕ
  | 0 => moranClusterTime n m N 0
  | k + 1 => moranTreeTime n m N k + m (k + 1) + moranClusterTime n m N (k + 1)

/-- Base value `moranTreeTime n m N 0 = moranClusterTime n m N 0`. -/
@[simp] theorem moranTreeTime_zero (n m N : ℕ → ℕ) :
    moranTreeTime n m N 0 = moranClusterTime n m N 0 := by
  unfold moranTreeTime; rfl

/-- Recursive value `moranTreeTime n m N (k + 1)`. -/
@[simp] theorem moranTreeTime_succ (n m N : ℕ → ℕ) (k : ℕ) :
    moranTreeTime n m N (k + 1) =
      moranTreeTime n m N k + m (k + 1) + moranClusterTime n m N (k + 1) := by
  conv_lhs => unfold moranTreeTime

/-- `1 ≤ moranClusterTime n m N k` whenever `1 ≤ n k` and `1 ≤ N k`. -/
theorem one_le_moranClusterTime {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (k : ℕ) : 1 ≤ moranClusterTime n m N k := by
  have h1 : 1 ≤ N k * n k := Nat.mul_pos (hN k) (hn k)
  rw [moranClusterTime_apply]; omega

/-- `1 ≤ moranTreeTime n m N k` whenever `∀ k, 1 ≤ n k` and `∀ k, 1 ≤ N k`. -/
theorem one_le_moranTreeTime {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k) (k : ℕ) :
    1 ≤ moranTreeTime n m N k := by
  induction k with
  | zero => exact one_le_moranClusterTime hn hN 0
  | succ k _ =>
    rw [moranTreeTime_succ]
    have hck : 1 ≤ moranClusterTime n m N (k + 1) := one_le_moranClusterTime hn hN (k + 1)
    omega

/-- Strict monotonicity of `moranTreeTime n m N` when `1 ≤ n k` and `1 ≤ N k` for all `k`. -/
theorem moranTreeTime_strictMono {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k) :
    StrictMono (moranTreeTime n m N) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hck : 1 ≤ moranClusterTime n m N (k + 1) := one_le_moranClusterTime hn hN (k + 1)
    rw [moranTreeTime_succ]; omega

/-- Monotonicity of `moranTreeTime n m N` (derived from `StrictMono`). -/
theorem moranTreeTime_mono {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k) :
    Monotone (moranTreeTime n m N) :=
  (moranTreeTime_strictMono hn hN).monotone

/-- `moranTreeTime n m N (k + 1) = moranTreeTime n m N k + N (k + 1) * (n (k + 1) + m (k + 1))`
whenever `1 ≤ N (k + 1)`. -/
theorem moranTreeTime_succ_eq_add_mul {n m N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) (k : ℕ) :
    moranTreeTime n m N (k + 1) =
      moranTreeTime n m N k + N (k + 1) * (n (k + 1) + m (k + 1)) := by
  rw [moranTreeTime_succ, moranClusterTime_apply]
  have hNk : 1 ≤ N (k + 1) := hN (k + 1)
  have hsub : 1 + (N (k + 1) - 1) = N (k + 1) := by omega
  calc moranTreeTime n m N k + m (k + 1) +
        (N (k + 1) * n (k + 1) + (N (k + 1) - 1) * m (k + 1))
      = moranTreeTime n m N k +
          (N (k + 1) * n (k + 1) + (1 + (N (k + 1) - 1)) * m (k + 1)) := by ring
    _ = moranTreeTime n m N k + (N (k + 1) * n (k + 1) + N (k + 1) * m (k + 1)) := by rw [hsub]
    _ = moranTreeTime n m N k + N (k + 1) * (n (k + 1) + m (k + 1)) := by ring

/-- Upper bound `moranTreeTime n m N k ≤ ∑ i ∈ Finset.range (k + 1), N i * (n i + m i)`. -/
theorem moranTreeTime_le_sum_mul_add {n m N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) (k : ℕ) :
    moranTreeTime n m N k ≤ ∑ i ∈ Finset.range (k + 1), N i * (n i + m i) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, moranTreeTime_zero, moranClusterTime_apply]
    have hmul : (N 0 - 1) * m 0 ≤ N 0 * m 0 := Nat.mul_le_mul_right (m 0) (Nat.sub_le (N 0) 1)
    calc N 0 * n 0 + (N 0 - 1) * m 0 ≤ N 0 * n 0 + N 0 * m 0 := Nat.add_le_add_left hmul _
      _ = N 0 * (n 0 + m 0) := by ring
  | succ k ih =>
    rw [moranTreeTime_succ_eq_add_mul hN k, Finset.sum_range_succ]
    omega

/-- `∑ i ∈ Finset.range (k + 1), N i * n i ≤ moranTreeTime n m N k`. -/
theorem sum_mul_le_moranTreeTime (n m N : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), N i * n i ≤ moranTreeTime n m N k := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, moranTreeTime_zero, moranClusterTime_apply]
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, moranTreeTime_succ, moranClusterTime_apply]
    omega

/-- `N k ≤ moranTreeTime n m N k` whenever `∀ k, 1 ≤ n k`. -/
theorem repCount_le_moranTreeTime {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (k : ℕ) :
    N k ≤ moranTreeTime n m N k := by
  have h1 : N k ≤ N k * n k := Nat.le_mul_of_pos_right (N k) (hn k)
  have h2 : N k * n k ≤ moranClusterTime n m N k := by rw [moranClusterTime_apply]; omega
  cases k with
  | zero => exact h1.trans (by rw [moranTreeTime_zero]; exact h2)
  | succ k' => exact h1.trans (h2.trans (by rw [moranTreeTime_succ]; omega))

/-- Lookahead convergence `((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / moranRepCount n m k → 0`. -/
theorem tendsto_add_div_moranRepCount (n m : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ ((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / (moranRepCount n m k : ℝ))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ k : ℕ in atTop,
      ((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / (moranRepCount n m k : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hN_ge : (k' + 2) * (n (k' + 2) + m (k' + 2) + 1) ≤ moranRepCount n m (k' + 1) := by
      rw [moranRepCount_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hpos_N : (0 : ℝ) < (moranRepCount n m (k' + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_moranRepCount n m (k' + 1))
    have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hpos_N hk_pos]
    have hN_r : ((k' + 2 : ℕ) : ℝ) * ((n (k' + 2) : ℝ) + (m (k' + 2) : ℝ) + 1) ≤
        (moranRepCount n m (k' + 1) : ℝ) := by
      exact_mod_cast hN_ge
    have hk_eq : ((k' + 1 : ℕ) : ℝ) + 1 = ((k' + 2 : ℕ) : ℝ) := by norm_cast
    rw [hk_eq, one_mul]
    linarith [show 0 ≤ ((k' + 2 : ℕ) : ℝ) by positivity]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun k ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)) hev

/-- Lookahead convergence `((t_k : ℝ) + (m (k + 1) : ℝ)) / moranRepCount n m (k + 1) → 0`. -/
theorem tendsto_moranTreeTime_add_div_moranRepCount_succ (n m : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦
        ((moranTreeTime n m (moranRepCount n m) k : ℝ) + (m (k + 1) : ℝ)) /
          (moranRepCount n m (k + 1) : ℝ))
      atTop (𝓝 0) := by
  have hev : ∀ k : ℕ,
      ((moranTreeTime n m (moranRepCount n m) k : ℝ) + (m (k + 1) : ℝ)) /
        (moranRepCount n m (k + 1) : ℝ) ≤ 1 / ((k : ℝ) + 2) := fun k ↦ by
    have htree_le := moranTreeTime_le_sum_mul_add (n := n) (m := m) (one_le_moranRepCount n m) k
    have hsum_le : (∑ i ∈ Finset.range (k + 1), moranRepCount n m i * (n i + m i)) + m (k + 1) ≤
        ∑ i ∈ Finset.range (k + 1),
          moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1) := by
      have h1 : 1 ≤ moranRepCount n m k := one_le_moranRepCount n m k
      have hsplit : ∑ i ∈ Finset.range (k + 1),
            moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1) =
          (∑ i ∈ Finset.range k, moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1)) +
            moranRepCount n m k * (n k + m k + n (k + 1) + m (k + 1) + 1) :=
        Finset.sum_range_succ _ k
      have hsplit2 : ∑ i ∈ Finset.range (k + 1), moranRepCount n m i * (n i + m i) =
          (∑ i ∈ Finset.range k, moranRepCount n m i * (n i + m i)) +
            moranRepCount n m k * (n k + m k) :=
        Finset.sum_range_succ _ k
      have hrk : ∑ i ∈ Finset.range k, moranRepCount n m i * (n i + m i) ≤
          ∑ i ∈ Finset.range k, moranRepCount n m i * (n i + m i + n (i + 1) + m (i + 1) + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (by omega)
      have hlast : moranRepCount n m k * (n k + m k) + m (k + 1) ≤
          moranRepCount n m k * (n k + m k + n (k + 1) + m (k + 1) + 1) := by
        have : moranRepCount n m k * (n k + m k) + moranRepCount n m k * m (k + 1) ≤
            moranRepCount n m k * (n k + m k + n (k + 1) + m (k + 1) + 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        have hmk : m (k + 1) ≤ moranRepCount n m k * m (k + 1) :=
          Nat.le_mul_of_pos_left _ h1
        omega
      omega
    have hN_ge : (k + 2) * (moranTreeTime n m (moranRepCount n m) k + m (k + 1)) ≤
        moranRepCount n m (k + 1) := by
      rw [moranRepCount_succ]
      exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_add_left _ _))
    have hpos_N : (0 : ℝ) < (moranRepCount n m (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_moranRepCount n m (k + 1))
    rw [div_le_div_iff₀ hpos_N (by positivity)]
    have hN_r : ((k : ℝ) + 2) * ((moranTreeTime n m (moranRepCount n m) k : ℝ) + (m (k + 1) : ℝ)) ≤
        (moranRepCount n m (k + 1) : ℝ) := by
      exact_mod_cast hN_ge
    linarith
  have hcomp : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [one_div]; push_cast; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
    (fun k ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)) hev

/-- Word type indexing choices of `N k` stage-`k` points in `S k`. -/
abbrev MoranClusterWord {X : Type*} (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) : Type _ :=
  Fin (N k) → S k

/-- Word type indexing choices of stage-`i` cluster words across levels `0 ≤ i ≤ k`. -/
abbrev MoranTreeWord {X : Type*} (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) : Type _ :=
  ∀ i : Fin (k + 1), Fin (N i) → S i

/-- Prefix truncation of a level-`k` tree word to level `i ≤ k`. -/
def moranWordTrunc {X : Type*} {S : ℕ → Finset X} {N : ℕ → ℕ} {i k : ℕ} (hik : i ≤ k)
    (w : MoranTreeWord S N k) : MoranTreeWord S N i :=
  fun r ↦ w (r.castLE (Nat.add_le_add_right hik 1))

lemma moranWordTrunc_def {X : Type*} {S : ℕ → Finset X} {N : ℕ → ℕ} {i k : ℕ} (hik : i ≤ k) :
    moranWordTrunc (S := S) (N := N) hik =
      fun w r ↦ w (r.castLE (Nat.add_le_add_right hik 1)) := by
  funext w r; unfold moranWordTrunc; rfl

/-- Evaluation of `moranWordTrunc`. -/
@[simp] theorem moranWordTrunc_apply {X : Type*} {S : ℕ → Finset X} {N : ℕ → ℕ} {i k : ℕ}
    (hik : i ≤ k) (w : MoranTreeWord S N k) (r : Fin (i + 1)) :
    moranWordTrunc hik w r = w (r.castLE (Nat.add_le_add_right hik 1)) := by
  unfold moranWordTrunc; rfl

/-- Self-truncation is the identity. -/
@[simp] theorem moranWordTrunc_self {X : Type*} {S : ℕ → Finset X} {N : ℕ → ℕ} (k : ℕ)
    (w : MoranTreeWord S N k) : moranWordTrunc le_rfl w = w := by
  funext r; rw [moranWordTrunc_apply]; rfl

/-- Transitivity of word truncation. -/
theorem moranWordTrunc_trans {X : Type*} {S : ℕ → Finset X} {N : ℕ → ℕ} {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (w : MoranTreeWord S N k) :
    moranWordTrunc hij (moranWordTrunc hjk w) = moranWordTrunc (hij.trans hjk) w := by
  funext r; rw [moranWordTrunc_apply, moranWordTrunc_apply, moranWordTrunc_apply]; rfl

/-- Start time in `[0, t_k)` of the `(i, l)`-th stage-`i` subword inside a level-`k` tree orbit.
-/
def moranSubwordStart (n m N : ℕ → ℕ) (i : ℕ) (l : ℕ) : ℕ :=
  (match i with
  | 0 => 0
  | i' + 1 => moranTreeTime n m N i' + m (i' + 1)) + l * (n i + m i)

/-- Level-0 subword start time. -/
@[simp] theorem moranSubwordStart_zero (n m N : ℕ → ℕ) (l : ℕ) :
    moranSubwordStart n m N 0 l = l * (n 0 + m 0) := by
  unfold moranSubwordStart; simp

/-- Successor-level subword start time. -/
@[simp] theorem moranSubwordStart_succ (n m N : ℕ → ℕ) (i l : ℕ) :
    moranSubwordStart n m N (i + 1) l =
      moranTreeTime n m N i + m (i + 1) + l * (n (i + 1) + m (i + 1)) := by
  unfold moranSubwordStart; rfl

/-- Every stage-`i` subword `l < N i` finishes within `moranTreeTime n m N k` whenever `i ≤ k`. -/
theorem moranSubwordStart_add_le_moranTreeTime (n m N : ℕ → ℕ) {i k : ℕ} (hik : i ≤ k)
    {l : ℕ} (hl : l < N i) :
    moranSubwordStart n m N i l + n i ≤ moranTreeTime n m N k := by
  have hcluster_le : ∀ r (hr : l < N r), l * (n r + m r) + n r ≤ moranClusterTime n m N r := by
    intro r hr
    rw [moranClusterTime_apply]
    have hmul1 : l + 1 ≤ N r := hr
    have hmul2 : l ≤ N r - 1 := by omega
    have h1 : (l + 1) * n r ≤ N r * n r := Nat.mul_le_mul_right (n r) hmul1
    have h2 : l * m r ≤ (N r - 1) * m r := Nat.mul_le_mul_right (m r) hmul2
    have hrew : l * (n r + m r) + n r = (l + 1) * n r + l * m r := by ring
    omega
  have htree_mono : ∀ {a b : ℕ}, a ≤ b → moranTreeTime n m N a ≤ moranTreeTime n m N b := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega)).trans (by rw [moranTreeTime_succ]; omega)
  have hi_le : moranSubwordStart n m N i l + n i ≤ moranTreeTime n m N i := by
    cases i with
    | zero =>
      rw [moranSubwordStart_zero, moranTreeTime_zero]
      exact hcluster_le 0 hl
    | succ i' =>
      rw [moranSubwordStart_succ, moranTreeTime_succ]
      have hc := hcluster_le (i' + 1) hl
      omega
  exact hi_le.trans (htree_mono hik)

end TreeHorizonsAndWords

end Papers.arxiv_2407_15027
