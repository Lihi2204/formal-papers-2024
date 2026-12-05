module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2408_08240.Defs
public import Papers.arxiv_2408_08240.GaussianInequalities.BorellConcentration
public import Papers.arxiv_2408_08240.GaussianInequalities.SlepianComparison
public import Papers.arxiv_2408_08240.GaussianInequalities.SudakovDudley

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Fractional Brownian Motion Covering Entropy and Supremum Upper Bounds

This module formalizes the Appendix fractional Brownian motion `L²` metric, covering-number,
entropy-integral, Dębicki–Tomanek (`\eqref{est_Debicki}`), and repaired `1 / √H` supremum upper
bounds of `main.tex` (arXiv:2408.08240v1) in Lean with standard
axioms:

1. **Appendix fBM `L²` metric, covering numbers, and entropy integral**: evaluates
   `processL2Dist` and `σ_T^2` for fractional Brownian motion, proves
   `diamCoveringNumber_Icc_fbm_le`, refutes `N(ε) = T^H / ε` at `H = 1 / 2, T = 1, ε = 1 / 2`,
   verifies `intervalIntegrable_sqrt_log_diamCoveringNumber_fbm` and `sudakov_dudley_fbm_Icc`,
   and computes `∫ x in 0..1, √(log (1 / x)) = √π / 2`.
2. **Dębicki–Tomanek specialization (`\eqref{est_Debicki}`) and `1 / √H`-repaired fBM bounds**:
   proves the symmetry relation `E[sup_{t ∈ [0, T]} |X_t|] ≤ 2 * E[sup_{t ∈ [0, T]} X_t]`,
   applies `debicki_tomanek_superadditive` for `H ∈ [1 / 2, 1]`, and proves the `1 / √H`-repaired
   fBM running-maximum (`(8 / √H) * T^H`) and absolute-running-maximum (`(16 / √H) * T^H`)
   bounds for all `H ∈ (0, 1]`.

## Main declarations

* `Papers.«arxiv-2408.08240».processL2Dist_fbm`, `Papers.«arxiv-2408.08240».integral_sq_fbm`,
  `Papers.«arxiv-2408.08240».sSup_integral_sq_fbm`,
  `Papers.«arxiv-2408.08240».diamCoveringNumber_Icc_fbm_le`,
  `Papers.«arxiv-2408.08240».diamCoveringNumber_Icc_fbm_half_eq_four`,
  `Papers.«arxiv-2408.08240».sudakov_dudley_fbm_Icc`,
  `Papers.«arxiv-2408.08240».integral_sqrt_log_inv_zero_one`.
* `Papers.«arxiv-2408.08240».integral_processAbsRunningMax_le_two_mul_of_symmetric`,
  `Papers.«arxiv-2408.08240».integral_processRunningMax_fbm_le_of_half_le`,
  `Papers.«arxiv-2408.08240».integral_processAbsRunningMax_fbm_le_of_half_le`,
  `Papers.«arxiv-2408.08240».integral_processRunningMax_fbm_le`,
  `Papers.«arxiv-2408.08240».integral_processAbsRunningMax_fbm_le`.

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * Appendix fBM metric, covering numbers, and `\eqref{est_Debicki}` (lines 609–651):
    `processL2Dist_fbm`, `integral_sq_fbm`, `sSup_integral_sq_fbm`,
    `diamCoveringNumber_Icc_fbm_le`, `diamCoveringNumber_Icc_fbm_half_eq_four`,
    `intervalIntegrable_sqrt_log_diamCoveringNumber_fbm`, `sudakov_dudley_fbm_Icc`,
    `integral_sqrt_log_inv_zero_one`, `integral_processRunningMax_fbm_le_of_half_le`,
    `integral_processAbsRunningMax_fbm_le_of_half_le`,
    `integral_processRunningMax_fbm_le`, `integral_processAbsRunningMax_fbm_le`.

-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Appendix fBM `L²` Metric, Covering Numbers, and Entropy Integral -/

section FbmMetricAndEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

private lemma memLp_two_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    MemLp X 2 P := by
  have hmv := hX.isGaussian_map.map_eq_gaussianReal (.id ℝ ℝ)
  change Measure.map id (Measure.map X P) = _ at hmv
  rw [Measure.map_id] at hmv
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp
    (by rw [hmv]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma integrable_of_hasGaussianLaw {X : Ω → ℝ} [IsFiniteMeasure P]
    (hX : HasGaussianLaw X P) :
    Integrable X P :=
  (memLp_two_of_hasGaussianLaw hX).integrable one_le_two

/-- Exact `L²` increment pseudometric of fractional Brownian motion: for `0 < H ≤ 1`,
`processL2Dist B P s t = |t - s| ^ H`. -/
theorem processL2Dist_fbm (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1)
    (s t : ℝ≥0) :
    processL2Dist B P s t = |(t : ℝ) - (s : ℝ)| ^ H := by
  rw [processL2Dist_def, hB.integral_sub_sq hH.1.ne' s t,
    show |(t : ℝ) - (s : ℝ)| ^ (2 * H) = (|(t : ℝ) - (s : ℝ)| ^ H) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]; ring_nf,
    Real.sqrt_sq (Real.rpow_nonneg (abs_nonneg _) H)]

/-- Exact marginal second moment of fractional Brownian motion: for `0 < H ≤ 1`,
`∫ ω, (B t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H)`. -/
theorem integral_sq_fbm (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1)
    (t : ℝ≥0) :
    ∫ ω, (B t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := by
  have := hB.isProbabilityMeasure
  have hvar := hB.variance_eval hH.1.ne' t
  rw [variance_eq_sub (memLp_two_of_hasGaussianLaw (hB.isGaussianProcess.hasGaussianLaw_eval t)),
    hB.integral_eval t] at hvar
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] using hvar

/-- Exact supremum of marginal variances of fractional Brownian motion on `[0, T]`:
`sSup ((fun t ↦ ∫ ω, (B t ω) ^ 2 ∂P) '' Icc 0 T) = (T : ℝ) ^ (2 * H)`. -/
theorem sSup_integral_sq_fbm (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1)
    (T : ℝ≥0) :
    sSup ((fun t : ℝ≥0 ↦ ∫ ω, (B t ω) ^ 2 ∂P) '' Icc 0 T) = (T : ℝ) ^ (2 * H) := by
  have heq : (fun t : ℝ≥0 ↦ ∫ ω, (B t ω) ^ 2 ∂P) = fun t : ℝ≥0 ↦ (t : ℝ) ^ (2 * H) :=
    funext (integral_sq_fbm hB hH)
  rw [heq]
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) ?_)
    (le_csSup ⟨(T : ℝ) ^ (2 * H), ?_⟩ ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2) (by linarith [hH.1])
  · rintro _ ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2) (by linarith [hH.1])

private lemma isDiamCover_Icc_fbm_ceil (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) :
    let n : ℕ := ⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊
    ∃ C : Fin n → Set ℝ≥0, IsDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε C := by
  intro n
  have hHpos : 0 < H := hH.1
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos hTpos H) hε0) (1 / H))
  have hn_real : ((T : ℝ) ^ H / ε) ^ (1 / H) ≤ n := Nat.le_ceil _
  have hn_pow : (T : ℝ) ^ H / ε ≤ (n : ℝ) ^ H := by
    calc (T : ℝ) ^ H / ε = (((T : ℝ) ^ H / ε) ^ (1 / H)) ^ H := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hHpos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ H := Real.rpow_le_rpow (by positivity) hn_real hHpos.le
  have hstep_le : ((T : ℝ) / n) ^ H ≤ ε := by
    have h1 : (T : ℝ) ^ H / (n : ℝ) ^ H ≤ ε :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) H)).mpr
        ((div_le_iff₀ hε0).mp hn_pow |>.trans_eq (mul_comm _ _))
    calc ((T : ℝ) / n) ^ H = (T : ℝ) ^ H / (n : ℝ) ^ H :=
          Real.div_rpow hTpos.le (Nat.cast_nonneg n) H
      _ ≤ ε := h1
  let C : Fin n → Set ℝ≥0 := fun i ↦
    {t : ℝ≥0 | (i : ℝ) * (T : ℝ) / n ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((i : ℝ) + 1) * (T : ℝ) / n}
  refine ⟨C, fun t ht ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · let k : ℕ := min (n - 1) ⌊(t : ℝ) / (T : ℝ) * n⌋₊
    have hk_lt : k < n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn_pos Nat.one_pos)
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    change ((k : ℝ) * (T : ℝ) / n ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) * (T : ℝ) / n)
    have hlo : (k : ℝ) * (T : ℝ) / n ≤ (t : ℝ) := by
      have hk1 : (k : ℝ) ≤ ⌊(t : ℝ) / (T : ℝ) * n⌋₊ := by exact_mod_cast min_le_right _ _
      have hk2 : (⌊(t : ℝ) / (T : ℝ) * n⌋₊ : ℝ) ≤ (t : ℝ) / (T : ℝ) * n :=
        Nat.floor_le (by positivity)
      have h1 : (k : ℝ) ≤ (t : ℝ) / (T : ℝ) * n := hk1.trans hk2
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have h2 := mul_le_mul_of_nonneg_right h1 hTpos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTpos.ne'] at h2
      linarith
    have hhi : (t : ℝ) ≤ ((k : ℝ) + 1) * (T : ℝ) / n := by
      rcases le_or_gt (n - 1) ⌊(t : ℝ) / (T : ℝ) * n⌋₊ with hge | hlt
      · have hkeq : k = n - 1 := min_eq_left hge
        have hk1 : (k : ℝ) + 1 = (n : ℝ) := by rw [hkeq, Nat.cast_sub hn_pos]; ring
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [hk1, mul_div_cancel_left₀ _ hne]
        exact NNReal.coe_le_coe.mpr ht.2
      · have hkeq : k = ⌊(t : ℝ) / (T : ℝ) * n⌋₊ := min_eq_right hlt.le
        have hk_lt_real : (t : ℝ) / (T : ℝ) * n < (k : ℝ) + 1 := by
          rw [hkeq]; exact Nat.lt_floor_add_one _
        rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
        have h2 := mul_le_mul_of_nonneg_right hk_lt_real.le hTpos.le
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTpos.ne'] at h2
        linarith
    exact ⟨hlo, hhi⟩
  · rw [processL2Dist_fbm hB hH x y]
    have hxC := hx.1
    have hyC := hy.1
    have hdiff : |(y : ℝ) - (x : ℝ)| ≤ (T : ℝ) / n := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hxC.1, hxC.2, hyC.1, hyC.2,
        show ((i : ℝ) + 1) * (T : ℝ) / n - (i : ℝ) * (T : ℝ) / n = (T : ℝ) / n by ring]
    exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hHpos.le).trans hstep_le

/-- Covering-number upper bound for fractional Brownian motion on `[0, T]`: for `0 < T` and
`0 < ε ≤ T^H`, `N(ε) ≤ ⌈(T^H / ε)^(1 / H)⌉₊`. -/
theorem diamCoveringNumber_Icc_fbm_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε)
    (_hεT : ε ≤ (T : ℝ) ^ H) :
    diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε ≤
      ⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ := by
  obtain ⟨C, hC⟩ := isDiamCover_Icc_fbm_ceil hB hH hT hε0
  exact diamCoveringNumber_le_of_isDiamCover hC

/-- When `ε ≥ T^H`, a single set covers `[0, T]`, so `N(ε) = 1`. -/
theorem diamCoveringNumber_Icc_fbm_eq_one (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) {ε : ℝ} (hε : (T : ℝ) ^ H ≤ ε) :
    diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε = 1 := by
  have hcov : IsDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε (fun _ : Fin 1 ↦ Set.univ) := by
    refine ⟨fun _ _ ↦ mem_iUnion.mpr ⟨0, mem_univ _⟩, fun _ x hx y hy ↦ ?_⟩
    rw [processL2Dist_fbm hB hH x y]
    have hdiff : |(y : ℝ) - (x : ℝ)| ≤ (T : ℝ) := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [x.coe_nonneg, y.coe_nonneg,
        NNReal.coe_le_coe.mpr hx.2.2, NNReal.coe_le_coe.mpr hy.2.2]
    exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hH.1.le).trans hε
  exact le_antisymm (diamCoveringNumber_le_of_isDiamCover hcov)
    (one_le_diamCoveringNumber (Set.nonempty_Icc.mpr zero_le) ⟨1, fun _ ↦ Set.univ, hcov⟩)

/-- **Counterexample to line 619 (`N(ε) = T^H / ε`)**: for standard Brownian motion (`H = 1 / 2`) on
`[0, 1]` at `ε = 1 / 2`, the exact covering number is `diamCoveringNumber (Icc 0 1) d (1 / 2) = 4`,
refuting the paper's formula `T^H / ε = 1^(1/2) / (1/2) = 2`. -/
theorem diamCoveringNumber_Icc_fbm_half_eq_four
    (hB : IsFractionalBrownianMotion (1 / 2 : ℝ) B P) :
    diamCoveringNumber (Icc (0 : ℝ≥0) 1) (processL2Dist B P) (1 / 2) = 4 := by
  have hH : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle : diamCoveringNumber (Icc (0 : ℝ≥0) 1) (processL2Dist B P) (1 / 2) ≤ 4 := by
    have h := diamCoveringNumber_Icc_fbm_le hB hH zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hceil : ⌈(((1 : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))⌉₊ = 4 := by
      norm_num
    exact hceil ▸ h
  have hge : 4 ≤ diamCoveringNumber (Icc (0 : ℝ≥0) 1) (processL2Dist B P) (1 / 2) := by
    by_contra! hlt
    have hfin : HasFiniteDiamCover (Icc (0 : ℝ≥0) 1) (processL2Dist B P) (1 / 2) :=
      ⟨_, (isDiamCover_Icc_fbm_ceil hB hH zero_lt_one (by norm_num)).choose,
        (isDiamCover_Icc_fbm_ceil hB hH zero_lt_one (by norm_num)).choose_spec⟩
    obtain ⟨C, hcov, hdiam⟩ := diamCoveringNumber_spec hfin
    let n := diamCoveringNumber (Icc (0 : ℝ≥0) 1) (processL2Dist B P) (1 / 2)
    have hn_lt : Fintype.card (Fin n) < Fintype.card (Fin 4) := by
      simp only [Fintype.card_fin]; exact hlt
    let x : Fin 4 → ℝ≥0 := fun i ↦ ⟨(i : ℝ) / 3, by positivity⟩
    have hx_mem (i : Fin 4) : x i ∈ Icc (0 : ℝ≥0) 1 := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      have hi : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      change (i : ℝ) / 3 ≤ (1 : ℝ)
      linarith
    have hidx (i : Fin 4) : ∃ k : Fin n, x i ∈ C k := mem_iUnion.mp (hcov (hx_mem i))
    choose f hf using hidx
    obtain ⟨i, j, hij, hfk⟩ := Fintype.exists_ne_map_eq_of_card_lt f hn_lt
    have hd_le : processL2Dist B P (x i) (x j) ≤ 1 / 2 :=
      hdiam (f i) (x i) ⟨hf i, hx_mem i⟩ (x j) ⟨hfk ▸ hf j, hx_mem j⟩
    rw [processL2Dist_fbm hB hH] at hd_le
    have hnat : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt' | heq | hgt'
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt'
        rw [abs_of_nonneg (by linarith)]; linarith
      · exact False.elim (hij (Fin.ext heq))
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt'
        rw [abs_of_nonpos (by linarith)]; linarith
    have hdiff : (1 / 3 : ℝ) ≤ |((j : ℝ) / 3) - ((i : ℝ) / 3)| := by
      have heq : ((j : ℝ) / 3) - ((i : ℝ) / 3) = ((j : ℝ) - (i : ℝ)) / 3 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hlt_base : (1 / 4 : ℝ) < |((j : ℝ) / 3) - ((i : ℝ) / 3)| := by linarith
    have hsqrt : (1 / 2 : ℝ) < |((j : ℝ) / 3) - ((i : ℝ) / 3)| ^ (1 / 2 : ℝ) := by
      have h14 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      conv_lhs => rw [h14]
      exact Real.rpow_lt_rpow (by norm_num) hlt_base (by norm_num : (0 : ℝ) < 1 / 2)
    change |((j : ℝ) / 3) - ((i : ℝ) / 3)| ^ (1 / 2 : ℝ) ≤ 1 / 2 at hd_le
    linarith
  exact le_antisymm hle hge

/-- Exact evaluation of the Appendix entropy integral `\eqref{est_Pisier}`:
`∫ x in 0..1, √(Real.log (1 / x)) = √π / 2`. -/
theorem integral_sqrt_log_inv_zero_one :
    ∫ x in (0 : ℝ)..1, √(Real.log (1 / x)) = √Real.pi / 2 := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * u * Real.exp (-u ^ 2)) (Ioi 0) u :=
    fun u _ ↦ (((hasDerivAt_pow 2 u).neg.exp).congr_deriv (by dsimp; ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Ioi 0) := by
    intro u hu v hv h
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have hsq : u ^ 2 = v ^ 2 := neg_inj.mp (Real.exp_injective h)
    nlinarith [sq_nonneg (u - v)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun u : ℝ ↦ Real.exp (-u ^ 2))
    (f' := fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2))
    measurableSet_Ioi hderiv hinj (fun x : ℝ ↦ √(Real.log (1 / x)))
  have himg : (fun u : ℝ ↦ Real.exp (-u ^ 2)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨√(-Real.log x), Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hx0 hx1)), ?_⟩
      rw [Real.sq_sqrt (neg_nonneg.mpr (Real.log_le_log hx0 hx1.le |>.trans_eq Real.log_one)),
        neg_neg, Real.exp_log hx0]
  rw [himg] at hchg
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, hchg]
  have heq : ∫ u in Ioi (0 : ℝ),
        |-2 * u * Real.exp (-u ^ 2)| • √(Real.log (1 / Real.exp (-u ^ 2))) =
      2 * ∫ u in Ioi (0 : ℝ), u ^ (2 : ℝ) * Real.exp (-u ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    rw [abs_of_neg (by have := Real.exp_pos (-u ^ 2); nlinarith),
      smul_eq_mul, one_div, Real.exp_neg, inv_inv, Real.log_exp, Real.sqrt_sq hu0.le,
      Real.rpow_two, Real.exp_neg]
    ring
  have hgam : ∫ u in Ioi (0 : ℝ), u ^ (2 : ℝ) * Real.exp (-u ^ (2 : ℝ)) = √Real.pi / 4 := by
    rw [integral_rpow_mul_exp_neg_rpow zero_lt_two (by norm_num : (-1 : ℝ) < 2),
      show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [heq, hgam]
  ring

private lemma integrableOn_sqrt_log_inv_Ioc (a : ℝ) (_ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ √(Real.log (1 / x))) (Ioc 0 a) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * u * Real.exp (-u ^ 2)) (Ioi 0) u :=
    fun u _ ↦ (((hasDerivAt_pow 2 u).neg.exp).congr_deriv (by dsimp; ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Ioi 0) := by
    intro u hu v hv h
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have hsq : u ^ 2 = v ^ 2 := neg_inj.mp (Real.exp_injective h)
    nlinarith [sq_nonneg (u - v)]
  have hchg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun u : ℝ ↦ Real.exp (-u ^ 2))
    (f' := fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2))
    measurableSet_Ioi hderiv hinj (fun x : ℝ ↦ √(Real.log (1 / x)))
  have himg : (fun u : ℝ ↦ Real.exp (-u ^ 2)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨√(-Real.log x), Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hx0 hx1)), ?_⟩
      rw [Real.sq_sqrt (neg_nonneg.mpr (Real.log_le_log hx0 hx1.le |>.trans_eq Real.log_one)),
        neg_neg, Real.exp_log hx0]
  rw [himg] at hchg
  have h01 : IntegrableOn (fun x : ℝ ↦ √(Real.log (1 / x))) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, hchg]
    have hgam : IntegrableOn (fun u : ℝ ↦ u ^ (2 : ℝ) * Real.exp (-u ^ 2)) (Ioi 0) := by
      have hg := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := 2) (by norm_num)
      simpa using hg
    have hgam2 : IntegrableOn (fun u : ℝ ↦ 2 * (u ^ (2 : ℝ) * Real.exp (-u ^ 2))) (Ioi 0) :=
      hgam.const_mul 2
    refine hgam2.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    rw [abs_of_neg (by have := Real.exp_pos (-u ^ 2); nlinarith),
      smul_eq_mul, one_div, Real.exp_neg, inv_inv, Real.log_exp, Real.sqrt_sq hu0.le]
    dsimp only
    rw [Real.exp_neg]
    simp only [Real.rpow_two]
    ring
  rcases le_or_gt a 1 with ha1 | ha1
  · exact h01.mono_set (Ioc_subset_Ioc_right ha1)
  · have hunion : Set.Ioc (0 : ℝ) a = Set.Ioc 0 1 ∪ Set.Ioc 1 a :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le_one ha1.le).symm
    rw [hunion]
    refine h01.union ((integrableOn_const (C := (0 : ℝ)) (hs := by simp)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc)
    have hx_gt : 1 < x := hx.1
    have hlog_neg : Real.log (1 / x) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (zero_lt_one.trans hx_gt)).mpr hx_gt.le)
    exact (Real.sqrt_eq_zero_of_nonpos hlog_neg).symm

/-- Interval integrability of the Sudakov–Dudley entropy integrand for fractional Brownian
motion on `[0, T]`. -/
theorem intervalIntegrable_sqrt_log_diamCoveringNumber_fbm
    (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    IntervalIntegrable
      (fun ε : ℝ ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)))
      volume 0 ((T : ℝ) ^ H / 2) := by
  rcases eq_zero_or_pos T with rfl | hT
  · simp [Real.zero_rpow hH.1.ne']
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hTH_pos : 0 < (T : ℝ) ^ H := Real.rpow_pos_of_pos hTpos H
  have hhalf_pos : 0 < (T : ℝ) ^ H / 2 := half_pos hTH_pos
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf_pos.le]
  have hint1 : IntegrableOn (fun x : ℝ ↦ √(Real.log (1 / x))) (Ioc 0 (1 / 2)) :=
    integrableOn_sqrt_log_inv_Ioc (1 / 2) (by norm_num)
  have hchg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioc (0 : ℝ) (1 / 2))
    (f := fun x : ℝ ↦ (T : ℝ) ^ H * x) (f' := fun _ : ℝ ↦ (T : ℝ) ^ H)
    measurableSet_Ioc
    (fun x _ ↦ ((hasDerivAt_id x).const_mul ((T : ℝ) ^ H)).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x _ y _ h ↦ mul_left_cancel₀ hTH_pos.ne' h)
    (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
  have himg : (fun x : ℝ ↦ (T : ℝ) ^ H * x) '' Ioc (0 : ℝ) (1 / 2) =
      Ioc 0 ((T : ℝ) ^ H / 2) := by
    ext ε; simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_pos hTH_pos hx.1, by linarith [mul_le_mul_of_nonneg_left hx.2 hTH_pos.le]⟩
    · intro hε
      refine ⟨ε / (T : ℝ) ^ H, ⟨div_pos hε.1 hTH_pos, (div_le_iff₀ hTH_pos).mpr (by linarith)⟩,
        mul_div_cancel₀ _ hTH_pos.ne'⟩
  rw [himg] at hchg
  have hcomp : IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
      (Ioc 0 ((T : ℝ) ^ H / 2)) := by
    rw [hchg]
    have hmul : IntegrableOn (fun x : ℝ ↦ ((T : ℝ) ^ H) * √(Real.log (1 / x)))
        (Ioc 0 (1 / 2)) := hint1.const_mul ((T : ℝ) ^ H)
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [abs_of_pos hTH_pos, smul_eq_mul, mul_div_cancel_left₀ _ hTH_pos.ne']
  have hdom : IntegrableOn
      (fun ε : ℝ ↦ √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2))
      (Ioc 0 ((T : ℝ) ^ H / 2)) := by
    have hmul : IntegrableOn (fun ε : ℝ ↦ √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H))))
        (Ioc 0 ((T : ℝ) ^ H / 2)) := hcomp.const_mul √(1 / H)
    have h1 : IntegrableOn (fun ε : ℝ ↦ √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))))
        (Ioc 0 ((T : ℝ) ^ H / 2)) :=
      hmul.congr_fun (fun ε _ ↦ (Real.sqrt_mul (div_nonneg zero_le_one hH.1.le) _).symm)
        measurableSet_Ioc
    exact h1.add (integrableOn_const (hs := by simp))
  have hanti : AntitoneOn
      (fun ε : ℝ ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)))
      (Ioc 0 ((T : ℝ) ^ H / 2)) :=
    antitoneOn_sqrt_log_diamCoveringNumber fun ε hε ↦
      hasFiniteDiamCover_Icc_of_ae_continuousOn hB.isGaussianProcess
        (fun t _ ↦ hB.integral_eval t)
        (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn) hε.1
  have haes : AEStronglyMeasurable
      (fun ε : ℝ ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)))
      (volume.restrict (Ioc 0 ((T : ℝ) ^ H / 2))) := by
    rw [← map_comap_subtype_coe measurableSet_Ioc,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).aestronglyMeasurable_map_iff]
    refine Measurable.aestronglyMeasurable (measurable_of_Ioi fun c ↦ ?_)
    let f := fun ε : ℝ ↦
      √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ))
    let b := (T : ℝ) ^ H / 2
    change MeasurableSet {x : Ioc 0 b | c < f x.1}
    rcases Set.eq_empty_or_nonempty {ε ∈ Ioc 0 b | c < f ε} with hemp | hne
    · have : {x : Ioc 0 b | c < f x.1} = ∅ := by
        ext ⟨ε, hε⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hc
        have : ε ∈ {ε ∈ Ioc 0 b | c < f ε} := ⟨hε, hc⟩
        rw [hemp] at this
        exact this
      rw [this]; exact MeasurableSet.empty
    · let s := sSup {ε ∈ Ioc 0 b | c < f ε}
      have hbdd : BddAbove {ε ∈ Ioc 0 b | c < f ε} := ⟨b, fun _ hx ↦ hx.1.2⟩
      have hsub1 : {x : Ioc 0 b | x.1 < s} ⊆ {x : Ioc 0 b | c < f x.1} := by
        rintro ⟨ε, hε⟩ hlt
        obtain ⟨y, hy, hεy⟩ := exists_lt_of_lt_csSup hne hlt
        exact hy.2.trans_le (hanti hε hy.1 hεy.le)
      have hsub2 : {x : Ioc 0 b | c < f x.1} ⊆ {x : Ioc 0 b | x.1 ≤ s} :=
        fun ⟨_, _⟩ hc ↦ le_csSup hbdd ⟨‹_›, hc⟩
      by_cases hs : ∃ x : Ioc 0 b, x.1 = s ∧ c < f x.1
      · have heq : {x : Ioc 0 b | c < f x.1} = {x : Ioc 0 b | x.1 ≤ s} := by
          refine Set.Subset.antisymm hsub2 ?_
          rintro ⟨ε, hε⟩ hle
          rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hle) with hlt | rfl
          · exact hsub1 hlt
          · obtain ⟨⟨_, hε'⟩, rfl, hc⟩ := hs
            exact hc
        rw [heq]; exact measurableSet_le measurable_subtype_coe measurable_const
      · push Not at hs
        have heq : {x : Ioc 0 b | c < f x.1} = {x : Ioc 0 b | x.1 < s} := by
          refine Set.Subset.antisymm ?_ hsub1
          rintro ⟨ε, hε⟩ hc
          rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp (hsub2 hc)) with hlt | heq'
          · exact hlt
          · exact absurd hc (not_lt.mpr (hs ⟨ε, hε⟩ heq'))
        rw [heq]; exact measurableSet_lt measurable_subtype_coe measurable_const
  refine hdom.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
  have hε0 : 0 < ε := hε.1
  have hεT : ε ≤ (T : ℝ) ^ H := hε.2.trans (half_le_self hTH_pos.le)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcov_le := diamCoveringNumber_Icc_fbm_le hB hH hT hε0 hεT
  have hdiv_ge : 1 ≤ (T : ℝ) ^ H / ε := (one_le_div hε0).mpr hεT
  have hceil_le : (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) ≤ 2 * ((T : ℝ) ^ H / ε) ^ (1 / H) := by
    have hx_ge : 1 ≤ ((T : ℝ) ^ H / ε) ^ (1 / H) :=
      Real.one_le_rpow hdiv_ge (div_nonneg zero_le_one hH.1.le)
    have hlt : (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) < ((T : ℝ) ^ H / ε) ^ (1 / H) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (div_nonneg hTH_pos.le hε0.le) _)
    linarith
  have hcov_pos : (0 : ℝ) < diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε := by
    have hfin : HasFiniteDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε :=
      ⟨_, (isDiamCover_Icc_fbm_ceil hB hH hT hε0).choose,
        (isDiamCover_Icc_fbm_ceil hB hH hT hε0).choose_spec⟩
    exact_mod_cast one_le_diamCoveringNumber (Set.nonempty_Icc.mpr zero_le) hfin
  have hlog_le : Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ) ≤
      1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2 := by
    calc Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)
        ≤ Real.log (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) :=
          Real.log_le_log hcov_pos (by exact_mod_cast hcov_le)
      _ ≤ Real.log (2 * ((T : ℝ) ^ H / ε) ^ (1 / H)) := Real.log_le_log (by positivity) hceil_le
      _ = Real.log 2 + Real.log (((T : ℝ) ^ H / ε) ^ (1 / H)) :=
          Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (div_pos hTH_pos hε0) _).ne'
      _ = Real.log 2 + 1 / H * Real.log ((T : ℝ) ^ H / ε) := by
          rw [Real.log_rpow (div_pos hTH_pos hε0)]
      _ = 1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2 := by
          rw [one_div_div]; ring
  have ha_nn : 0 ≤ 1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) :=
    mul_nonneg (div_nonneg zero_le_one hH.1.le)
      (Real.log_nonneg ((one_le_div (div_pos hε0 hTH_pos)).mpr ((div_le_one hTH_pos).mpr hεT)))
  have hb_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hsqrt_add : √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2) ≤
      √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    nlinarith [Real.sqrt_nonneg (1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))),
      Real.sqrt_nonneg (Real.log 2)]
  exact (Real.sqrt_le_sqrt hlog_le).trans hsqrt_add

/-- **Sudakov–Dudley entropy bound for fractional Brownian motion on `[0, T]`**:
`E[sup_{t ∈ [0, T]} B_t] ≤ 4 * √2 * ∫ ε in 0..(T^H / 2), √(log N(ε))`. -/
theorem sudakov_dudley_fbm_Icc (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    Integrable (ProbabilityTheory.processRunningMax B T) P ∧
      ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
          √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hvar : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (B t ω) ^ 2 ∂P ≤ ((T : ℝ) ^ H) ^ 2 := by
    intro t ht
    rw [integral_sq_fbm hB hH t, ← Real.rpow_natCast, ← Real.rpow_mul T.coe_nonneg,
      show H * ((2 : ℕ) : ℝ) = 2 * H by norm_num; ring]
    exact Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2) (by linarith [hH.1])
  exact sudakov_dudley_Icc hB.isGaussianProcess (fun t _ ↦ hB.integral_eval t)
    (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn) (Real.rpow_nonneg T.coe_nonneg H) hvar
    (intervalIntegrable_sqrt_log_diamCoveringNumber_fbm hB hH T)

end FbmMetricAndEntropy

/-! ### 2. Dębicki–Tomanek Specialization (`\eqref{est_Debicki}`) and Repaired fBM Bounds -/

section FbmSupremumBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- Symmetry bound relating `processAbsRunningMax` and `processRunningMax` for any centered a.s.
continuous Gaussian process with `X 0 =ᵐ 0`:
`∫ ω, processAbsRunningMax X T ω ∂P ≤ 2 * ∫ ω, processRunningMax X T ω ∂P`. -/
theorem integral_processAbsRunningMax_le_two_mul_of_symmetric
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) :
    ∫ ω, processAbsRunningMax X T ω ∂P ≤ 2 * ∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P := by
  have := hX.isProbabilityMeasure
  have hM_int : Integrable (ProbabilityTheory.processRunningMax X T) P :=
    integrable_processRunningMax_of_isGaussianProcess hX hmean hcont
  have hnegX : IsGaussianProcess (-X) P := by
    refine hX.of_isGaussianProcess fun t ↦
      ⟨{t}, -ContinuousLinearMap.proj ⟨t, mem_singleton_self t⟩,
        fun ω ↦ by simp [Finset.restrict_def]⟩
  have hneg_mean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (-X) t ω ∂P = 0 := fun t ht ↦ by
    change ∫ ω, -(X t ω) ∂P = 0; rw [integral_neg, hmean t ht, neg_zero]
  have hneg_cont : ∀ᵐ ω ∂P, ContinuousOn ((-X) · ω) (Icc (0 : ℝ≥0) T) :=
    hcont.mono fun _ hω ↦ hω.neg
  have hneg_int : Integrable (ProbabilityTheory.processRunningMax (-X) T) P :=
    integrable_processRunningMax_of_isGaussianProcess hnegX hneg_mean hneg_cont
  have hneg_eq : ∫ ω, ProbabilityTheory.processRunningMax (-X) T ω ∂P =
      ∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P := by
    have hstat (n : ℕ) :
        ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω) ∂P =
          ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) ∂P := by
      have hdiag : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, ((-X) t ω) ^ 2 ∂P = ∫ ω, (X t ω) ^ 2 ∂P :=
        fun t _ ↦ by refine integral_congr_ae (.of_forall fun ω ↦ by change (-X t ω) ^ 2 = _; ring)
      have hinc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
          ∫ ω, ((-X) s ω - (-X) t ω) ^ 2 ∂P = ∫ ω, (X s ω - X t ω) ^ 2 ∂P :=
        fun s _ t _ ↦ by
          refine integral_congr_ae (.of_forall fun ω ↦ by change (-X s ω - -X t ω) ^ 2 = _; ring)
      have htail1 (lam : ℝ) :
          P.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω)} ≤
            P.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)} :=
        slepian_finset hnegX hX (dyadicGrid_nonempty T n)
          (fun t ht ↦ hneg_mean t (dyadicGrid_subset_Icc n ht))
          (fun t ht ↦ hmean t (dyadicGrid_subset_Icc n ht))
          (fun t ht ↦ hdiag t (dyadicGrid_subset_Icc n ht))
          (fun s hs t ht ↦ (hinc s (dyadicGrid_subset_Icc n hs) t (dyadicGrid_subset_Icc n ht)).le)
          lam
      have htail2 (lam : ℝ) :
          P.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)} ≤
            P.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω)} :=
        slepian_finset hX hnegX (dyadicGrid_nonempty T n)
          (fun t ht ↦ hmean t (dyadicGrid_subset_Icc n ht))
          (fun t ht ↦ hneg_mean t (dyadicGrid_subset_Icc n ht))
          (fun t ht ↦ (hdiag t (dyadicGrid_subset_Icc n ht)).symm)
          (fun s hs t ht ↦ (hinc s (dyadicGrid_subset_Icc n hs) t (dyadicGrid_subset_Icc n ht)).ge)
          lam
      have hnn1 : ∀ᵐ ω ∂P,
          0 ≤ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω) :=
        h0.mono fun ω h0ω ↦ by
          simp only [Pi.zero_apply] at h0ω
          exact le_trans (by change 0 ≤ -(X 0 ω); rw [h0ω, neg_zero])
            (Finset.le_sup' (fun t ↦ (-X) t ω) (zero_mem_dyadicGrid T n))
      have hnn2 : ∀ᵐ ω ∂P,
          0 ≤ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) :=
        h0.mono fun ω h0ω ↦ by
          simp only [Pi.zero_apply] at h0ω
          exact le_trans (by rw [h0ω])
            (Finset.le_sup' (fun t ↦ X t ω) (zero_mem_dyadicGrid T n))
      have hint1 : Integrable
          (fun ω ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω)) P :=
        integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
          fun t _ ↦ integrable_of_hasGaussianLaw (hnegX.hasGaussianLaw_eval t)
      have hint2 : Integrable
          (fun ω ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)) P :=
        integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
          fun t _ ↦ integrable_of_hasGaussianLaw (hX.hasGaussianLaw_eval t)
      have hcmp1 :
          ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω) ∂P ≤
            ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) ∂P := by
        rw [integral_eq_lintegral_of_nonneg_ae hnn1 hint1.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae hnn2 hint2.aestronglyMeasurable]
        refine ENNReal.toReal_mono ?_ ?_
        · rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2]; exact ENNReal.ofReal_lt_top.ne
        · rw [lintegral_eq_lintegral_meas_lt P hnn1 hint1.aemeasurable,
            lintegral_eq_lintegral_meas_lt P hnn2 hint2.aemeasurable]
          refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u _ ↦ ?_)
          rw [← ofReal_measureReal (measure_ne_top P _), ← ofReal_measureReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (htail1 u)
      have hcmp2 :
          ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) ∂P ≤
            ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω) ∂P := by
        rw [integral_eq_lintegral_of_nonneg_ae hnn2 hint2.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae hnn1 hint1.aestronglyMeasurable]
        refine ENNReal.toReal_mono ?_ ?_
        · rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn1]; exact ENNReal.ofReal_lt_top.ne
        · rw [lintegral_eq_lintegral_meas_lt P hnn2 hint2.aemeasurable,
            lintegral_eq_lintegral_meas_lt P hnn1 hint1.aemeasurable]
          refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u _ ↦ ?_)
          rw [← ofReal_measureReal (measure_ne_top P _), ← ofReal_measureReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (htail2 u)
      exact le_antisymm hcmp1 hcmp2
    have ht1 : Tendsto
        (fun n ↦ ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ (-X) t ω) ∂P)
        atTop (𝓝 (∫ ω, ProbabilityTheory.processRunningMax (-X) T ω ∂P)) :=
      integral_tendsto_of_tendsto_of_monotone
        (fun n ↦ integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
          fun t _ ↦ integrable_of_hasGaussianLaw (hnegX.hasGaussianLaw_eval t))
        hneg_int
        (.of_forall fun ω _ _ hmn ↦
          Finset.sup'_mono (fun t ↦ (-X) t ω) (dyadicGrid_mono hmn) _)
        (hneg_cont.mono fun _ hω ↦ tendsto_sup'_dyadicGrid_processRunningMax hω)
    have ht2 : Tendsto
        (fun n ↦ ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) ∂P)
        atTop (𝓝 (∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P)) :=
      integral_tendsto_of_tendsto_of_monotone
        (fun n ↦ integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
          fun t _ ↦ integrable_of_hasGaussianLaw (hX.hasGaussianLaw_eval t))
        hM_int
        (.of_forall fun ω _ _ hmn ↦
          Finset.sup'_mono (fun t ↦ X t ω) (dyadicGrid_mono hmn) _)
        (hcont.mono fun _ hω ↦ tendsto_sup'_dyadicGrid_processRunningMax hω)
    simp_rw [hstat] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hpt : ∀ᵐ ω ∂P, processAbsRunningMax X T ω ≤
      ProbabilityTheory.processRunningMax X T ω + ProbabilityTheory.processRunningMax (-X) T ω := by
    filter_upwards [hcont, h0] with ω hω h0ω
    simp only [Pi.zero_apply] at h0ω
    have hM1_nn : 0 ≤ ProbabilityTheory.processRunningMax X T ω := by
      have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
      exact h0ω.symm.trans_le (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hM2_nn : 0 ≤ ProbabilityTheory.processRunningMax (-X) T ω := by
      have hK : IsCompact ((fun t ↦ (-X) t ω) '' Icc 0 T) :=
        isCompact_Icc.image_of_continuousOn hω.neg
      have h0neg : (0 : ℝ) ≤ -(X 0 ω) := by linarith
      exact h0neg.trans (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [processAbsRunningMax_def, ProbabilityTheory.processRunningMax_def]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hK1 : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
    have hK2 : IsCompact ((fun s ↦ (-X) s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hω.neg
    have h1 : X t ω ≤ ProbabilityTheory.processRunningMax X T ω :=
      le_csSup hK1.bddAbove ⟨t, ht, rfl⟩
    have h2 : -X t ω ≤ ProbabilityTheory.processRunningMax (-X) T ω :=
      le_csSup hK2.bddAbove ⟨t, ht, rfl⟩
    rcases abs_cases (X t ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hAbs_tend : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ |X t ω|)) atTop
      (𝓝 (processAbsRunningMax X T ω)) := by
    filter_upwards [hcont] with ω hω
    rw [processAbsRunningMax_def]
    exact tendsto_sup'_dyadicGrid_processRunningMax hω.abs
  have hAbs_aem : AEMeasurable (processAbsRunningMax X T) P :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t _ ↦
        continuous_abs.measurable.comp_aemeasurable (hX.hasGaussianLaw_eval t).aemeasurable)
      hAbs_tend
  have hAbs_nn : ∀ᵐ ω ∂P, 0 ≤ processAbsRunningMax X T ω :=
    hcont.mono fun _ hω ↦ by
      rw [processAbsRunningMax_def, ProbabilityTheory.processRunningMax_def]
      exact le_trans (abs_nonneg _)
        (le_csSup (isCompact_Icc.image_of_continuousOn hω.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hAbs_int : Integrable (processAbsRunningMax X T) P :=
    (hM_int.add hneg_int).mono' hAbs_aem.aestronglyMeasurable (by
      filter_upwards [hAbs_nn, hpt] with ω hnn hle
      rw [Real.norm_of_nonneg hnn]
      exact hle)
  calc ∫ ω, processAbsRunningMax X T ω ∂P
      ≤ ∫ ω, (ProbabilityTheory.processRunningMax X T ω +
          ProbabilityTheory.processRunningMax (-X) T ω) ∂P :=
        integral_mono_ae hAbs_int (hM_int.add hneg_int) hpt
    _ = ∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P +
          ∫ ω, ProbabilityTheory.processRunningMax (-X) T ω ∂P :=
        integral_add hM_int hneg_int
    _ = 2 * ∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P := by rw [hneg_eq]; ring

/-- **Dębicki–Tomanek specialization (`\eqref{est_Debicki}`) for fractional Brownian motion when
`1 / 2 ≤ H ≤ 1`**: `E[sup_{t ∈ [0, T]} B_t] ≤ T^H * √(2 / π)`. -/
theorem integral_processRunningMax_fbm_le_of_half_le (hB : IsFractionalBrownianMotion H B P)
    (hH_lo : 1 / 2 ≤ H) (hH_hi : H ≤ 1) (T : ℝ≥0) :
    ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤ (T : ℝ) ^ H * √(2 / Real.pi) := by
  have hH : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hH_hi⟩
  have h0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  let σSq : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) ^ (2 * H)
  have hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith [hH.1]))).continuousOn.comp
      NNReal.continuous_coe.continuousOn (mapsTo_univ _ _)
  have hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T) := fun a _ b _ hab ↦
    Real.rpow_le_rpow a.coe_nonneg (NNReal.coe_le_coe.mpr hab) (by linarith [hH.1])
  have hσ_0 : σSq 0 = 0 := by simp [σSq, Real.zero_rpow (by linarith [hH.1] : 2 * H ≠ 0)]
  have hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (B t ω - B s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
    intro s _ t _
    rw [hB.integral_sub_sq hH.1.ne' s t]
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst]
      dsimp only [σSq]
      rw [NNReal.coe_sub hst, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0, Real.zero_rpow (by linarith [hH.1] : 2 * H ≠ 0)]
      · rw [ite_eq_right (not_le.mpr hlt)]
        dsimp only [σSq]
        rw [NNReal.coe_sub hts, abs_sub_comm (t : ℝ) (s : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
  have hsupadd : ∀ s t : ℝ≥0, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t := by
    intro s t _ hst _
    rcases eq_zero_or_pos t with rfl | ht_pos
    · have hs0 : s = 0 := le_antisymm hst zero_le
      subst hs0; simp [hσ_0]
    · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
      have hs_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      have h1 : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
      have h2H_ge : 1 ≤ 2 * H := by linarith
      have ha : ((t : ℝ) - (s : ℝ)) / (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs_coe) htR.le,
          (div_le_one htR).mpr (by linarith [s.coe_nonneg])⟩
      have hb : (s : ℝ) / (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg s.coe_nonneg htR.le, (div_le_one htR).mpr hs_coe⟩
      have ha_pow : (((t : ℝ) - (s : ℝ)) / (t : ℝ)) ^ (2 * H) ≤ ((t : ℝ) - (s : ℝ)) / (t : ℝ) :=
        Real.rpow_le_self_of_le_one ha.1 ha.2 h2H_ge
      have hb_pow : ((s : ℝ) / (t : ℝ)) ^ (2 * H) ≤ (s : ℝ) / (t : ℝ) :=
        Real.rpow_le_self_of_le_one hb.1 hb.2 h2H_ge
      have hsum_eq : ((t : ℝ) - (s : ℝ)) / (t : ℝ) + (s : ℝ) / (t : ℝ) = 1 := by
        field_simp [htR.ne']; ring
      have hsum_le : (((t : ℝ) - (s : ℝ)) / (t : ℝ)) ^ (2 * H) +
          ((s : ℝ) / (t : ℝ)) ^ (2 * H) ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg htR.le (2 * H))
      rw [one_mul, add_mul, ← Real.mul_rpow ha.1 htR.le, ← Real.mul_rpow hb.1 htR.le,
        div_mul_cancel₀ _ htR.ne', div_mul_cancel₀ _ htR.ne'] at hmul
      simpa only [σSq, h1] using hmul
  have hdt := debicki_tomanek_superadditive hB.isGaussianProcess (fun t _ ↦ hB.integral_eval t)
    (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn) h0 σSq hσ_cont hσ_mono hσ_0 hvar_inc
    hsupadd zero_le_one
  simp only [Real.rpow_one, one_div] at hdt
  have hpow : (σSq T) ^ (2⁻¹ : ℝ) = (T : ℝ) ^ H := by
    dsimp only [σSq]
    rw [← Real.rpow_mul T.coe_nonneg, show 2 * H * (2⁻¹ : ℝ) = H by ring]
  have hconst : (√Real.pi)⁻¹ * (2 : ℝ) ^ (2⁻¹ : ℝ) * Real.Gamma ((1 + 1) / 2) =
      √(2 / Real.pi) := by
    rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      show (2 : ℝ) ^ (2⁻¹ : ℝ) = √2 by rw [Real.sqrt_eq_rpow, one_div],
      Real.sqrt_div zero_le_two]
    ring
  have hrhs : (σSq T) ^ (2⁻¹ : ℝ) * (√Real.pi)⁻¹ * (2 : ℝ) ^ (2⁻¹ : ℝ) *
      Real.Gamma ((1 + 1) / 2) = (T : ℝ) ^ H * √(2 / Real.pi) := by
    rw [hpow, mul_assoc ((T : ℝ) ^ H), mul_assoc ((T : ℝ) ^ H), hconst]
  exact hdt.trans_eq hrhs

/-- **Dębicki–Tomanek specialization for `processAbsRunningMax`** when `1 / 2 ≤ H ≤ 1`:
`E[sup_{t ∈ [0, T]} |B_t|] ≤ 2 * √(2 / π) * T^H`. -/
theorem integral_processAbsRunningMax_fbm_le_of_half_le (hB : IsFractionalBrownianMotion H B P)
    (hH_lo : 1 / 2 ≤ H) (hH_hi : H ≤ 1) (T : ℝ≥0) :
    ∫ ω, processAbsRunningMax B T ω ∂P ≤ 2 * √(2 / Real.pi) * (T : ℝ) ^ H := by
  have hH : 0 < H := by linarith
  have hsym := integral_processAbsRunningMax_le_two_mul_of_symmetric (T := T) hB.isGaussianProcess
    (fun t _ ↦ hB.integral_eval t) (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn)
    (hB.eval_zero_ae_eq_zero hH)
  have hdt := integral_processRunningMax_fbm_le_of_half_le hB hH_lo hH_hi T
  linarith

private lemma integral_processRunningMax_fbm_le_general
    (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤
      (4 * √2 * (√Real.pi / 2 + √(Real.log 2) / 2)) / √H * (T : ℝ) ^ H := by
  have := hB.isProbabilityMeasure
  rcases eq_zero_or_pos T with rfl | hT
  · have h0 := hB.eval_zero_ae_eq_zero hH.1
    have hM0 : ProbabilityTheory.processRunningMax B 0 =ᵐ[P] 0 := by
      filter_upwards [hB.ae_continuous, h0] with ω _ h0ω
      simp only [Pi.zero_apply] at h0ω ⊢
      rw [ProbabilityTheory.processRunningMax_zero, h0ω]
    rw [integral_congr_ae hM0]
    simp [Real.zero_rpow hH.1.ne']
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hTH_pos : 0 < (T : ℝ) ^ H := Real.rpow_pos_of_pos hTpos H
  have hsd := (sudakov_dudley_fbm_Icc hB hH T).2
  have hint_sd := intervalIntegrable_sqrt_log_diamCoveringNumber_fbm hB hH T
  have hdom_int : IntervalIntegrable
      (fun ε : ℝ ↦ √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2))
      volume 0 ((T : ℝ) ^ H / 2) := by
    have hint1 : IntegrableOn (fun x : ℝ ↦ √(Real.log (1 / x))) (Ioc 0 (1 / 2)) :=
      integrableOn_sqrt_log_inv_Ioc (1 / 2) (by norm_num)
    have hchg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioc (0 : ℝ) (1 / 2))
      (f := fun x : ℝ ↦ (T : ℝ) ^ H * x) (f' := fun _ : ℝ ↦ (T : ℝ) ^ H)
      measurableSet_Ioc
      (fun x _ ↦ ((hasDerivAt_id x).const_mul ((T : ℝ) ^ H)).hasDerivWithinAt.congr_deriv
        (by simp))
      (fun x _ y _ h ↦ mul_left_cancel₀ hTH_pos.ne' h)
      (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
    have himg : (fun x : ℝ ↦ (T : ℝ) ^ H * x) '' Ioc (0 : ℝ) (1 / 2) =
        Ioc 0 ((T : ℝ) ^ H / 2) := by
      ext ε; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mul_pos hTH_pos hx.1, by linarith [mul_le_mul_of_nonneg_left hx.2 hTH_pos.le]⟩
      · intro hε
        refine ⟨ε / (T : ℝ) ^ H, ⟨div_pos hε.1 hTH_pos, (div_le_iff₀ hTH_pos).mpr (by linarith)⟩,
          mul_div_cancel₀ _ hTH_pos.ne'⟩
    rw [himg] at hchg
    have hcomp : IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
        (Ioc 0 ((T : ℝ) ^ H / 2)) := by
      rw [hchg]
      have hmul : IntegrableOn (fun x : ℝ ↦ ((T : ℝ) ^ H) * √(Real.log (1 / x)))
          (Ioc 0 (1 / 2)) := hint1.const_mul ((T : ℝ) ^ H)
      refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [abs_of_pos hTH_pos, smul_eq_mul, mul_div_cancel_left₀ _ hTH_pos.ne']
    have hfinal : IntegrableOn (fun ε : ℝ ↦ √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))))
        (Ioc 0 ((T : ℝ) ^ H / 2)) := by
      have hmul : IntegrableOn (fun ε : ℝ ↦ √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H))))
          (Ioc 0 ((T : ℝ) ^ H / 2)) := hcomp.const_mul √(1 / H)
      exact hmul.congr_fun (fun ε _ ↦ (Real.sqrt_mul (div_nonneg zero_le_one hH.1.le) _).symm)
        measurableSet_Ioc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hTH_pos).le]
    exact hfinal.add (integrableOn_const (hs := by simp))
  have hint_le : ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
        √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)) ≤
      ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
        (√(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2)) := by
    rw [intervalIntegral.integral_of_le (half_pos hTH_pos).le,
      intervalIntegral.integral_of_le (half_pos hTH_pos).le]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hTH_pos).le).mp hint_sd)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hTH_pos).le).mp hdom_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεT : ε ≤ (T : ℝ) ^ H := hε.2.trans (half_le_self hTH_pos.le)
    have hcov_le := diamCoveringNumber_Icc_fbm_le hB hH hT hε0 hεT
    have hdiv_ge : 1 ≤ (T : ℝ) ^ H / ε := (one_le_div hε0).mpr hεT
    have hceil_le : (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) ≤ 2 * ((T : ℝ) ^ H / ε) ^ (1 / H) := by
      have hx_ge : 1 ≤ ((T : ℝ) ^ H / ε) ^ (1 / H) :=
        Real.one_le_rpow hdiv_ge (div_nonneg zero_le_one hH.1.le)
      have hlt : (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) < ((T : ℝ) ^ H / ε) ^ (1 / H) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg (div_nonneg hTH_pos.le hε0.le) _)
      linarith
    have hcov_pos : (0 : ℝ) < diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε := by
      have hfin : HasFiniteDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε :=
        ⟨_, (isDiamCover_Icc_fbm_ceil hB hH hT hε0).choose,
          (isDiamCover_Icc_fbm_ceil hB hH hT hε0).choose_spec⟩
      exact_mod_cast one_le_diamCoveringNumber (Set.nonempty_Icc.mpr zero_le) hfin
    have hlog_le : Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ) ≤
        1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2 := by
      calc Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)
          ≤ Real.log (⌈((T : ℝ) ^ H / ε) ^ (1 / H)⌉₊ : ℝ) :=
            Real.log_le_log hcov_pos (by exact_mod_cast hcov_le)
        _ ≤ Real.log (2 * ((T : ℝ) ^ H / ε) ^ (1 / H)) := Real.log_le_log (by positivity) hceil_le
        _ = Real.log 2 + Real.log (((T : ℝ) ^ H / ε) ^ (1 / H)) :=
            Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (div_pos hTH_pos hε0) _).ne'
        _ = Real.log 2 + 1 / H * Real.log ((T : ℝ) ^ H / ε) := by
            rw [Real.log_rpow (div_pos hTH_pos hε0)]
        _ = 1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2 := by
            rw [one_div_div]; ring
    have ha_nn : 0 ≤ 1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) :=
      mul_nonneg (div_nonneg zero_le_one hH.1.le)
        (Real.log_nonneg ((one_le_div (div_pos hε0 hTH_pos)).mpr ((div_le_one hTH_pos).mpr hεT)))
    have hb_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hsqrt_add : √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H)) + Real.log 2) ≤
        √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2) := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      nlinarith [Real.sqrt_nonneg (1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))),
        Real.sqrt_nonneg (Real.log 2)]
    exact (Real.sqrt_le_sqrt hlog_le).trans hsqrt_add
  have hint_eval : ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
        (√(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2)) ≤
      (√Real.pi / 2 + √(Real.log 2) / 2) / √H * (T : ℝ) ^ H := by
    have hsplit : ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
        (√(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2)) =
        (∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2), √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H)))) +
          ∫ _ε in (0 : ℝ)..((T : ℝ) ^ H / 2), √(Real.log 2) := by
      have h1 : IntervalIntegrable (fun ε : ℝ ↦ √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H))))
          volume 0 ((T : ℝ) ^ H / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hTH_pos).le]
        have hint1 := integrableOn_sqrt_log_inv_Ioc (1 / 2) (by norm_num)
        have hchg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          (s := Ioc (0 : ℝ) (1 / 2))
          (f := fun x : ℝ ↦ (T : ℝ) ^ H * x) (f' := fun _ : ℝ ↦ (T : ℝ) ^ H)
          measurableSet_Ioc
          (fun x _ ↦ ((hasDerivAt_id x).const_mul ((T : ℝ) ^ H)).hasDerivWithinAt.congr_deriv
            (by simp))
          (fun x _ y _ h ↦ mul_left_cancel₀ hTH_pos.ne' h)
          (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
        have himg : (fun x : ℝ ↦ (T : ℝ) ^ H * x) '' Ioc (0 : ℝ) (1 / 2) =
            Ioc 0 ((T : ℝ) ^ H / 2) := by
          ext ε; simp only [Set.mem_image, Set.mem_Ioc]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨mul_pos hTH_pos hx.1, by linarith [mul_le_mul_of_nonneg_left hx.2 hTH_pos.le]⟩
          · intro hε
            refine ⟨ε / (T : ℝ) ^ H,
              ⟨div_pos hε.1 hTH_pos, (div_le_iff₀ hTH_pos).mpr (by linarith)⟩,
              mul_div_cancel₀ _ hTH_pos.ne'⟩
        rw [himg] at hchg
        have hcomp : IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
            (Ioc 0 ((T : ℝ) ^ H / 2)) := by
          rw [hchg]
          have hmul : IntegrableOn (fun x : ℝ ↦ ((T : ℝ) ^ H) * √(Real.log (1 / x)))
              (Ioc 0 (1 / 2)) := hint1.const_mul ((T : ℝ) ^ H)
          refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
          dsimp only
          rw [abs_of_pos hTH_pos, smul_eq_mul, mul_div_cancel_left₀ _ hTH_pos.ne']
        exact hcomp.const_mul √(1 / H)
      have heq : (fun ε : ℝ ↦ √(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2)) =
          fun ε : ℝ ↦ √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2) :=
        funext fun ε ↦ by rw [Real.sqrt_mul (div_nonneg zero_le_one hH.1.le)]
      rw [heq, intervalIntegral.integral_add h1 intervalIntegrable_const]
    have hfirst : ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
        √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H))) ≤
        √(1 / H) * ((T : ℝ) ^ H * (√Real.pi / 2)) := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioc (0 : ℝ) (1 / 2))
        (f := fun x : ℝ ↦ (T : ℝ) ^ H * x) (f' := fun _ : ℝ ↦ (T : ℝ) ^ H)
        measurableSet_Ioc
        (fun x _ ↦ ((hasDerivAt_id x).const_mul ((T : ℝ) ^ H)).hasDerivWithinAt.congr_deriv
          (by simp))
        (fun x _ y _ h ↦ mul_left_cancel₀ hTH_pos.ne' h)
        (fun ε : ℝ ↦ √(Real.log (1 / (ε / (T : ℝ) ^ H))))
      have himg : (fun x : ℝ ↦ (T : ℝ) ^ H * x) '' Ioc (0 : ℝ) (1 / 2) =
          Ioc 0 ((T : ℝ) ^ H / 2) := by
        ext ε; simp only [Set.mem_image, Set.mem_Ioc]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨mul_pos hTH_pos hx.1, by linarith [mul_le_mul_of_nonneg_left hx.2 hTH_pos.le]⟩
        · intro hε
          refine ⟨ε / (T : ℝ) ^ H, ⟨div_pos hε.1 hTH_pos, (div_le_iff₀ hTH_pos).mpr (by linarith)⟩,
            mul_div_cancel₀ _ hTH_pos.ne'⟩
      rw [himg] at hchg
      rw [intervalIntegral.integral_of_le (half_pos hTH_pos).le, hchg]
      have heq : ∫ x in Ioc (0 : ℝ) (1 / 2),
            |(T : ℝ) ^ H| • √(Real.log (1 / (((T : ℝ) ^ H * x) / (T : ℝ) ^ H))) =
          (T : ℝ) ^ H * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), √(Real.log (1 / x)) := by
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        rw [abs_of_pos hTH_pos, smul_eq_mul, mul_div_cancel_left₀ _ hTH_pos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ hTH_pos.le
      have h01 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), √(Real.log (1 / x)) ≤
          ∫ x in (0 : ℝ)..1, √(Real.log (1 / x)) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          (integrableOn_sqrt_log_inv_Ioc 1 one_pos)
          (.of_forall fun _ ↦ Real.sqrt_nonneg _)
          (Filter.Eventually.of_forall fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩)
      exact h01.trans_eq integral_sqrt_log_inv_zero_one
    have hsecond : ∫ _ε in (0 : ℝ)..((T : ℝ) ^ H / 2), √(Real.log 2) ≤
        (√(Real.log 2) / 2) / √H * (T : ℝ) ^ H := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hH_le_one : √H ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH.2
      have h1_le : (1 : ℝ) ≤ 1 / √H := (one_le_div (Real.sqrt_pos.mpr hH.1)).mpr hH_le_one
      calc (T : ℝ) ^ H / 2 * √(Real.log 2)
          = (1 : ℝ) * (√(Real.log 2) / 2 * (T : ℝ) ^ H) := by ring
        _ ≤ (1 / √H) * (√(Real.log 2) / 2 * (T : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = (√(Real.log 2) / 2) / √H * (T : ℝ) ^ H := by ring
    have hsqrt_inv : √(1 / H) = 1 / √H := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hsplit]
    calc (∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2), √(1 / H) * √(Real.log (1 / (ε / (T : ℝ) ^ H)))) +
          ∫ _ε in (0 : ℝ)..((T : ℝ) ^ H / 2), √(Real.log 2)
        ≤ √(1 / H) * ((T : ℝ) ^ H * (√Real.pi / 2)) + (√(Real.log 2) / 2) / √H * (T : ℝ) ^ H :=
          add_le_add hfirst hsecond
      _ = (√Real.pi / 2 + √(Real.log 2) / 2) / √H * (T : ℝ) ^ H := by
          rw [hsqrt_inv]; ring
  calc ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P
      ≤ 4 * √2 * ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
          √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist B P) ε : ℝ)) := hsd
    _ ≤ 4 * √2 * ∫ ε in (0 : ℝ)..((T : ℝ) ^ H / 2),
          (√(1 / H * Real.log (1 / (ε / (T : ℝ) ^ H))) + √(Real.log 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ 4 * √2 * ((√Real.pi / 2 + √(Real.log 2) / 2) / √H * (T : ℝ) ^ H) :=
        mul_le_mul_of_nonneg_left hint_eval (by positivity)
    _ = (4 * √2 * (√Real.pi / 2 + √(Real.log 2) / 2)) / √H * (T : ℝ) ^ H := by ring

/-- **Repaired fBM running-maximum bound for all `H ∈ (0, 1]`**:
`E[sup_{t ∈ [0, T]} B_t] ≤ (8 / √H) * T^H` for every fractional Brownian motion with `0 < H ≤ 1`.
Note that when `1 / 2 ≤ H ≤ 1`, Dębicki–Tomanek even gives `√(2 / π) * T^H` without `1 / √H`, while
for small `H > 0` the `1 / √H` scaling is sharp (`exists_small_H_pisier_fbm_counterexample`). -/
theorem integral_processRunningMax_fbm_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤ (8 / √H) * (T : ℝ) ^ H := by
  have h1 := integral_processRunningMax_fbm_le_general hB hH T
  have hconst_le8 : 4 * √2 * (√Real.pi / 2 + √(Real.log 2) / 2) ≤ 8 := by
    have hlog2' : Real.log 2 ≤ 3 / 4 := by
      have h2exp : (2 : ℝ) < Real.exp (3 / 4) := by
        have hexp : (2 : ℝ) ^ 4 < (Real.exp (3 / 4)) ^ 4 := by
          rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (3 / 4) = 3 by norm_num]
          have he3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
            pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at he3
          have h16 : (2 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ 3 := by norm_num
          exact h16.trans he3
        exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hexp
      exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2exp |>.le
    have hsqrt_log2 : √(Real.log 2) ≤ 9 / 10 := by
      have h1 : √(Real.log 2) ≤ √(3 / 4 : ℝ) := Real.sqrt_le_sqrt hlog2'
      have h2 : √(3 / 4 : ℝ) ≤ 9 / 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans h2
    have hsqrt2' : √2 ≤ 142 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrtpi' : √Real.pi ≤ 178 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 178 / 100)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d4])
    have hsum : √Real.pi / 2 + √(Real.log 2) / 2 ≤ 134 / 100 := by linarith
    have hp_sum : 0 ≤ √Real.pi / 2 + √(Real.log 2) / 2 := by positivity
    have hmul1 : √2 * (√Real.pi / 2 + √(Real.log 2) / 2) ≤ (142 / 100) * (134 / 100) :=
      mul_le_mul hsqrt2' hsum hp_sum (by norm_num)
    have h4 : 4 * (√2 * (√Real.pi / 2 + √(Real.log 2) / 2)) ≤ 4 * ((142 / 100) * (134 / 100)) :=
      mul_le_mul_of_nonneg_left hmul1 zero_le_four
    calc 4 * √2 * (√Real.pi / 2 + √(Real.log 2) / 2)
        = 4 * (√2 * (√Real.pi / 2 + √(Real.log 2) / 2)) := by ring
      _ ≤ 4 * ((142 / 100) * (134 / 100)) := h4
      _ ≤ 8 := by norm_num
  have hTH_nn : 0 ≤ (T : ℝ) ^ H := Real.rpow_nonneg T.coe_nonneg H
  have hsqrtH_pos : 0 < √H := Real.sqrt_pos.mpr hH.1
  have hdiv : (4 * √2 * (√Real.pi / 2 + √(Real.log 2) / 2)) / √H ≤ 8 / √H :=
    div_le_div_of_nonneg_right hconst_le8 hsqrtH_pos.le
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv hTH_nn)

/-- **Repaired fBM absolute-running-maximum bound for all `H ∈ (0, 1]`**:
`E[sup_{t ∈ [0, T]} |B_t|] ≤ (16 / √H) * T^H`. -/
theorem integral_processAbsRunningMax_fbm_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    ∫ ω, processAbsRunningMax B T ω ∂P ≤ (16 / √H) * (T : ℝ) ^ H := by
  have hsym := integral_processAbsRunningMax_le_two_mul_of_symmetric (T := T) hB.isGaussianProcess
    (fun t _ ↦ hB.integral_eval t) (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn)
    (hB.eval_zero_ae_eq_zero hH.1)
  have hmax := integral_processRunningMax_fbm_le hB hH T
  have h1 : 2 * ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤ 2 * ((8 / √H) * (T : ℝ) ^ H) :=
    mul_le_mul_of_nonneg_left hmax zero_le_two
  linarith [hsym, h1, show 2 * ((8 / √H) * (T : ℝ) ^ H) = (16 / √H) * (T : ℝ) ^ H by ring]

end FbmSupremumBounds

end Papers.arxiv_2408_08240
