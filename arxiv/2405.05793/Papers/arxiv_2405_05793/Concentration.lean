module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Conditioning

import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2405_05793.QuenchedConcentration
import Papers.arxiv_2405_05793.Tightness

/-!
# Annealed $L^2$ Concentration of the Renewal Covering Around $\sum_{k=1}^n \lambda_k^{-1}$

This module formalizes the filtered step-observable infrastructure and the annealed $L^2$ /
Chebyshev concentration theorem (Lemma 6) of Section 5 in `arXiv:2405.05793v1` for a renewal
covering process $(P_n)_{n \ge 1}$ around the predictable compensator $\sum_{k=1}^n \lambda_k^{-1}$:

1. **Filtered step-observable helpers and logarithmic gap tail bounds**: measurability of the
   uniform concentration events, almost-sure step-gap decomposition
   $P_n - \sum_{k=1}^n \lambda_k^{-1} = \sum_{k=1}^{n-1} ((P_{k+1} - P_k) - \lambda_k^{-1}) +
   (2 - \lambda_n^{-1})$, step-observable `StronglyMeasurable` wrt `prefixFiltration`, and
   unconditional probability bound $\mathbb{P}(P_{k+1} - P_k > \beta \lambda_k^{-1} \ln k) \le
   e k^{-\beta}$.
2. **Annealed $L^2$ / Chebyshev concentration** (Lemma 6): we construct
   the predictable-variance-stopped martingale partial sum `varStoppedGapSum` with respect to
   $\mathcal{F}_m = \sigma(P_1, \dots, P_{m+1})$, prove the orthogonal $L^2$ variance bound
   $\mathbb{E}[(\mathrm{varStoppedGapSum}_m)^2] \le V$ and Chebyshev inequality
   (`measureReal_abs_varStoppedGapSum_ge_le`), and combine them with the inverse-square Karamata
   tightness bounds of Corollary 2 to prove
   $\lim_{n \to \infty} \mathbb{P}(|P_n - \sum_{k=1}^n \lambda_k^{-1}| > \sqrt{n^\alpha}) = 0$
   for every $\alpha > 1$ (`tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero`).

## Main declarations

* `stronglyMeasurable_step_observable`, `P_sub_sum_inv_lamReal_eq_ae`
* `measurableSet_forall_abs_P_sub_sum_inv_lamReal_lt`,
  `measurableSet_forall_abs_P_sub_sum_inv_lamReal_le`
* `measure_gap_gt_log_le`, `measureReal_gap_gt_log_le`
* `varStoppedGapSum`, `varStoppedGapSum_def`, `varStoppedGapSum_apply`,
  `integral_varStoppedGapSum_sq_le`, `measureReal_abs_varStoppedGapSum_ge_le`
* `tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero`,
  `tendsto_probReal_abs_P_sub_sum_inv_lamReal_ge_zero`

## Source correspondence

* `arXiv:2405.05793v1`, Lemma 6 and Equation (28) (`main.tex`, lines 452–502): `varStoppedGapSum`,
  `integral_varStoppedGapSum_sq_le`, `measureReal_abs_varStoppedGapSum_ge_le`,
  `tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero`, and
  `tendsto_probReal_abs_P_sub_sum_inv_lamReal_ge_zero`.
* `arXiv:2405.05793v1`, Proposition 5 (`main.tex`, lines 565–582, step
  bound Equation (29)): `measure_gap_gt_log_le` and `measureReal_gap_gt_log_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Filtered Step Observables, Gap Decomposition, and Event Measurability -/

section StepHelpers

private lemma lamPrefix_extendPrefix_of_le {Ω : Type*} (P : ℕ → Ω → ℕ) {j k : ℕ}
    (hjk : j ≤ k) (ω : Ω) :
    lamPrefix j (extendPrefix (prefixVec P k ω)) = lam P j ω := by
  rw [lam_def]
  refine lamPrefix_congr fun i hi ↦ ?_
  obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
  have hik : i ≤ k := hij.trans hjk
  have hidx : (i - 1) + 1 = i := by omega
  rw [extendPrefix_apply _ hi1 hik, prefixVec_apply, hidx]

/-- Any measurable function of the prefix `(P_1, …, P_{m+1})` and step increment
`P_{m+2} - P_{m+1}` is strongly measurable with respect to `prefixFiltration hP (m + 1)`. -/
theorem stronglyMeasurable_step_observable {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (m : ℕ) (F : (Fin (m + 1) → ℕ) → ℕ → ℝ) :
    StronglyMeasurable[prefixFiltration hP (m + 1)]
      (fun ω ↦ F (prefixVec P (m + 1) ω) (P (m + 2) ω - P (m + 1) ω)) := by
  let G : (Fin (m + 2) → ℕ) → ℝ := fun w ↦
    F (fun i : Fin (m + 1) ↦ w ⟨i.1, by omega⟩)
      (w ⟨m + 1, by omega⟩ - w ⟨m, by omega⟩)
  have heq : (fun ω ↦ F (prefixVec P (m + 1) ω) (P (m + 2) ω - P (m + 1) ω)) =
      fun ω ↦ G (prefixVec P (m + 2) ω) := by
    ext ω
    have hv : (fun i : Fin (m + 1) ↦ prefixVec P (m + 2) ω ⟨i.1, by omega⟩) =
        prefixVec P (m + 1) ω := by
      ext i
      simp [prefixVec_apply]
    dsimp only [G]
    rw [hv, prefixVec_apply, prefixVec_apply]
  rw [heq]
  exact stronglyMeasurable_prefixFiltration_prefix hP (m + 1) G

/-- Almost-sure telescopic identity decomposing `P_n - ∑_{k=1}^n 1/λ_k` into the `n - 1`
centered step increments `((P_{k+1} - P_k) - 1/λ_k)` plus `2 - 1/λ_n`. -/
theorem P_sub_sum_inv_lamReal_eq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n ≥ 1,
      (P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω =
        (∑ k ∈ Finset.Icc 1 (n - 1),
          (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω)) +
          (2 - 1 / lamReal P n ω) := by
  filter_upwards [hP.eq_two_add_sum_gaps_ae] with ω hω n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hPm : (P (m + 1) ω : ℝ) =
      2 + ∑ k ∈ Finset.Icc 1 m, ((P (k + 1) ω - P k ω : ℕ) : ℝ) := by
    exact_mod_cast hω m
  rw [Nat.add_sub_cancel, hPm, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
    Finset.sum_sub_distrib]
  ring

private lemma sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) :
    ∑ i ∈ Finset.range m, g (i + 1) = ∑ k ∈ Finset.Icc 1 m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int.1, (integral_add ha_int hs_int.1).trans (by rw [hs_int.2])⟩

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Set Ω} (hD : MeasurableSet D) :
    μ.real Dᶜ = 1 - μ.real D := by
  have hsum : μ.real D + μ.real Dᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hD.compl, union_compl_self, probReal_univ]
  linarith

private lemma ofReal_measureReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Set α) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma measurable_abs_P_sub_sum_inv_lamReal {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun ω ↦ |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω|) := by
  have hPn : Measurable (fun ω ↦ (P n ω : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hP.measurable n hn)
  have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.div (hP.measurable_lamReal k)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hPn.sub hsum).norm

/-- Measurability of the uniform strict concentration event
`{ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| < √(n^α)}`. -/
theorem measurableSet_forall_abs_P_sub_sum_inv_lamReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (α : ℝ) (n₀ : ℕ) :
    MeasurableSet {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| < Real.sqrt ((n : ℝ) ^ α)} := by
  have heq : {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| < Real.sqrt ((n : ℝ) ^ α)} =
      ⋂ n : ℕ, ⋂ (_ : n₀ < n),
        {ω | |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| <
          Real.sqrt ((n : ℝ) ^ α)} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
    measurableSet_lt (measurable_abs_P_sub_sum_inv_lamReal hP (by omega)) measurable_const

/-- Measurability of the uniform non-strict concentration event
`{ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| ≤ √(n^α)}`. -/
theorem measurableSet_forall_abs_P_sub_sum_inv_lamReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (α : ℝ) (n₀ : ℕ) :
    MeasurableSet {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤ Real.sqrt ((n : ℝ) ^ α)} := by
  have heq : {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤ Real.sqrt ((n : ℝ) ^ α)} =
      ⋂ n : ℕ, ⋂ (_ : n₀ < n),
        {ω | |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
          Real.sqrt ((n : ℝ) ^ α)} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
    measurableSet_le (measurable_abs_P_sub_sum_inv_lamReal hP (by omega)) measurable_const

/-- Annealed logarithmic upper-tail bound for a single renewal gap: for `β ≥ 0` and `k ≥ 1`,
`μ {ω | β / λ_k(ω) * log k < P_{k+1}(ω) - P_k(ω)} ≤ ENNReal.ofReal (exp 1 * k ^ (-β))`. -/
theorem measure_gap_gt_log_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    μ {ω | β / lamReal P k ω * Real.log (k : ℝ) < ((P (k + 1) ω - P k ω : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp 1 * (k : ℝ) ^ (-β)) := by
  have := hP.isProbabilityMeasure
  let S : Set Ω :=
    {ω | β / lamReal P k ω * Real.log (k : ℝ) < ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt
      ((measurable_const.div (hP.measurable_lamReal k)).mul_const (Real.log (k : ℝ))) ?_
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((hP.measurable (k + 1) (by omega)).sub (hP.measurable k hk))
  let F : (Fin k → ℕ) → ℕ → ℝ≥0∞ := fun v m ↦
    if β / (lamPrefix k (extendPrefix v) : ℝ) * Real.log (k : ℝ) < (m : ℝ) then 1 else 0
  have hS_ind : S.indicator (1 : Ω → ℝ≥0∞) =
      fun ω ↦ F (prefixVec P k ω) (P (k + 1) ω - P k ω) := by
    ext ω
    simp only [S, F, indicator_apply, mem_ofPred_eq, Pi.one_apply, lamPrefix_extendPrefix,
      lamReal_def]
  have hinner_eq : ∀ ω : Ω,
      ∫⁻ m : ℕ, F (prefixVec P k ω) m ∂shiftedGeometricMeasure (lam P k ω) =
        shiftedGeometricMeasure (lam P k ω)
          {m : ℕ | β / lamReal P k ω * Real.log (k : ℝ) < (m : ℝ)} := fun ω ↦ by
    have hFω : F (prefixVec P k ω) =
        {m : ℕ | β / lamReal P k ω * Real.log (k : ℝ) < (m : ℝ)}.indicator 1 := by
      ext m
      simp only [F, indicator_apply, mem_ofPred_eq, Pi.one_apply, lamPrefix_extendPrefix,
        lamReal_def]
    rw [hFω, lintegral_indicator_one MeasurableSet.of_discrete]
  rw [show {ω | β / lamReal P k ω * Real.log (k : ℝ) < ((P (k + 1) ω - P k ω : ℕ) : ℝ)} = S
    from rfl, ← lintegral_indicator_one hS_meas, hS_ind, lintegral_prefix_gap_eq hP hk F]
  simp_rw [hinner_eq]
  have hae : ∀ᵐ ω ∂μ,
      shiftedGeometricMeasure (lam P k ω)
        {m : ℕ | β / lamReal P k ω * Real.log (k : ℝ) < (m : ℝ)} ≤
        ENNReal.ofReal (Real.exp 1 * (k : ℝ) ^ (-β)) := by
    filter_upwards [hP.lam_ne_zero_ae] with ω hω
    rw [← ofReal_measureReal, lamReal_def]
    exact ENNReal.ofReal_le_ofReal
      (shiftedGeometricMeasure_real_Ioi_log_le (hω k) hβ hk)
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Real-valued measure version of `measure_gap_gt_log_le`. -/
theorem measureReal_gap_gt_log_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    μ.real {ω | β / lamReal P k ω * Real.log (k : ℝ) < ((P (k + 1) ω - P k ω : ℕ) : ℝ)} ≤
      Real.exp 1 * (k : ℝ) ^ (-β) := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (measure_gap_gt_log_le hP hβ hk)

end StepHelpers

/-! ### 2. Predictable-Variance-Stopped Martingale Chebyshev Concentration -/

section FirstConcentration

/-- Predictable-variance-stopped centered gap sum up to index `m`, accumulating centered renewal
gaps `(P_{k+1} - P_k) - 1 / λ_k` while the cumulative inverse-square parameter sum
`∑_{j=1}^k 1 / λ_j^2` remains at most `V`. -/
noncomputable def varStoppedGapSum {Ω : Type*} (P : ℕ → Ω → ℕ) (V : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) *
      (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω)

/-- Definitional unfolding of `varStoppedGapSum`. -/
theorem varStoppedGapSum_def {Ω : Type*} (P : ℕ → Ω → ℕ) (V : ℝ) (m : ℕ) :
    varStoppedGapSum P V m = fun ω ↦
      ∑ k ∈ Finset.Icc 1 m,
        (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) *
          (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω) := by
  rfl

/-- Pointwise evaluation of `varStoppedGapSum`. -/
@[simp, grind =]
theorem varStoppedGapSum_apply {Ω : Type*} (P : ℕ → Ω → ℕ) (V : ℝ) (m : ℕ) (ω : Ω) :
    varStoppedGapSum P V m ω =
      ∑ k ∈ Finset.Icc 1 m,
        (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) *
          (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω) := by
  rfl

private noncomputable def varStopTerm {Ω : Type*} (P : ℕ → Ω → ℕ) (V : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) *
    (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω)

private lemma integral_cast_shiftedGeometric {p : unitInterval} (hp : p ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂shiftedGeometricMeasure p = 1 / (p : ℝ) := by
  have h := integral_id_map_cast_shiftedGeometricMeasure hp
  rwa [integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    (by fun_prop)] at h

private lemma integral_sub_mean_sq_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ j : ℕ, ((j : ℝ) - 1 / (p : ℝ)) ^ 2 ∂shiftedGeometricMeasure p =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hvar := variance_eq_integral (μ := shiftedGeometricMeasure p)
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  rwa [variance_cast_shiftedGeometricMeasure hp,
    integral_cast_shiftedGeometric hp, eq_comm] at hvar

private lemma lintegral_sub_mean_sq_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫⁻ j : ℕ, ENNReal.ofReal (((j : ℝ) - 1 / (p : ℝ)) ^ 2) ∂shiftedGeometricMeasure p =
      ENNReal.ofReal ((1 - (p : ℝ)) / (p : ℝ) ^ 2) := by
  have hmem : MemLp (fun j : ℕ ↦ (j : ℝ) - 1 / (p : ℝ)) 2 (shiftedGeometricMeasure p) :=
    (memLp_cast_shiftedGeometricMeasure p).sub (memLp_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_sub_mean_sq_shiftedGeometricMeasure hp]

private lemma varStopTerm_props {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {V : ℝ} (hV : 0 ≤ V) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[prefixFiltration hP k] (varStopTerm P V k) ∧
      MemLp (varStopTerm P V k) 2 μ ∧
      μ[varStopTerm P V k | prefixFiltration hP (k - 1)] =ᵐ[μ] 0 ∧
      ∫ ω, (varStopTerm P V k ω) ^ 2 ∂μ ≤
        ∫ ω, (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) /
          (lamReal P k ω) ^ 2 ∂μ := by
  have := hP.isProbabilityMeasure
  let h_pref : (Fin k → ℕ) → ℝ := fun v ↦
    if ∑ j ∈ Finset.Icc 1 k, 1 / (lamPrefix j (extendPrefix v) : ℝ) ^ 2 ≤ V then 1 else 0
  have hh_eq : ∀ ω : Ω, h_pref (prefixVec P k ω) =
      if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0 := fun ω ↦ by
    have hsum : (∑ j ∈ Finset.Icc 1 k,
        1 / (lamPrefix j (extendPrefix (prefixVec P k ω)) : ℝ) ^ 2) =
        ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [lamPrefix_extendPrefix_of_le P (Finset.mem_Icc.mp hj).2 ω, lamReal_def]
    simp only [h_pref, hsum]
  let F : (Fin k → ℕ) → ℕ → ℝ := fun v g ↦
    h_pref v * ((g : ℝ) - 1 / (lamPrefix k (extendPrefix v) : ℝ))
  have hF_eq : ∀ ω : Ω, F (prefixVec P k ω) (P (k + 1) ω - P k ω) = varStopTerm P V k ω :=
    fun ω ↦ by simp only [F, varStopTerm, hh_eq ω, lamPrefix_extendPrefix, lamReal_def]
  have hsm : StronglyMeasurable[prefixFiltration hP k] (varStopTerm P V k) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hfun : varStopTerm P V (m + 1) =
        fun ω ↦ F (prefixVec P (m + 1) ω) (P (m + 2) ω - P (m + 1) ω) :=
      funext fun ω ↦ (hF_eq ω).symm
    rw [hfun]
    exact stronglyMeasurable_step_observable hP m F
  have haesm : AEStronglyMeasurable (varStopTerm P V k) μ :=
    (hsm.mono ((prefixFiltration hP).le k)).aestronglyMeasurable
  have hsq_lt : ∫⁻ ω, ‖(varStopTerm P V k ω) ^ 2‖ₑ ∂μ < ⊤ := by
    let F_sq : (Fin k → ℕ) → ℕ → ℝ≥0∞ := fun v g ↦
      ENNReal.ofReal (((g : ℝ) - 1 / (lamPrefix k (extendPrefix v) : ℝ)) ^ 2)
    have hle_pt : ∀ ω : Ω, ‖(varStopTerm P V k ω) ^ 2‖ₑ ≤
        F_sq (prefixVec P k ω) (P (k + 1) ω - P k ω) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [varStopTerm, lamPrefix_extendPrefix, lamReal_def]
      split_ifs <;> simp [sq_nonneg]
    refine (lintegral_mono hle_pt).trans_lt ?_
    rw [lintegral_prefix_gap_eq hP hk F_sq]
    have hae_bound : ∀ᵐ ω ∂μ,
        ∫⁻ g : ℕ, F_sq (prefixVec P k ω) g ∂shiftedGeometricMeasure (lam P k ω) ≤
          ENNReal.ofReal ((4 : ℝ) ^ k) := by
      filter_upwards [hP.lam_ne_zero_ae, hP.two_pow_neg_le_lamReal_ae] with ω hne hpow
      have hFω : F_sq (prefixVec P k ω) =
          fun g : ℕ ↦ ENNReal.ofReal (((g : ℝ) - 1 / (lam P k ω : ℝ)) ^ 2) := by
        ext g
        simp [F_sq, lamPrefix_extendPrefix]
      rw [hFω, lintegral_sub_mean_sq_shiftedGeometricMeasure (hne k)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos two_pos _
      have hinv : 1 / lamReal P k ω ≤ (2 : ℝ) ^ k := by
        have h1 := one_div_le_one_div_of_le hpos2 (hpow k)
        rwa [one_div ((2 : ℝ) ^ (-(k : ℤ))), ← zpow_neg, neg_neg, zpow_natCast] at h1
      have hlam_pos : 0 < lamReal P k ω := hpos2.trans_le (hpow k)
      have hsq_le : 1 / (lamReal P k ω) ^ 2 ≤ (4 : ℝ) ^ k := by
        calc 1 / (lamReal P k ω) ^ 2
            = (1 / lamReal P k ω) ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
          _ = (4 : ℝ) ^ k := by
              rw [← pow_mul, mul_comm, pow_mul]
              norm_num
      calc (1 - (lam P k ω : ℝ)) / (lam P k ω : ℝ) ^ 2
          ≤ 1 / (lamReal P k ω) ^ 2 := by
            rw [← lamReal_def]
            exact div_le_div_of_nonneg_right (sub_le_self 1 (lamReal_nonneg P k ω)) (sq_nonneg _)
        _ ≤ (4 : ℝ) ^ k := hsq_le
    refine (lintegral_mono_ae hae_bound).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hmem2 : MemLp (varStopTerm P V k) 2 μ :=
    (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hsq_lt⟩
  have hint1 : Integrable (varStopTerm P V k) μ := hmem2.integrable one_le_two
  have hint1_F : Integrable (fun ω ↦ F (prefixVec P k ω) (P (k + 1) ω - P k ω)) μ :=
    hint1.congr (Eventually.of_forall fun ω ↦ (hF_eq ω).symm)
  have hce : μ[varStopTerm P V k | prefixFiltration hP (k - 1)] =ᵐ[μ] 0 := by
    have hfun : varStopTerm P V k = fun ω ↦ F (prefixVec P k ω) (P (k + 1) ω - P k ω) :=
      funext fun ω ↦ (hF_eq ω).symm
    rw [hfun]
    filter_upwards [condExp_prefix_gap_ae_eq hP hk F hint1_F, hP.lam_ne_zero_ae] with ω hω hne
    rw [hω]
    simp only [F, Pi.zero_apply, lamPrefix_extendPrefix]
    rw [integral_const_mul,
      integral_sub (integrable_cast_shiftedGeometricMeasure _) (integrable_const _),
      integral_cast_shiftedGeometric (hne k), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self, mul_zero]
  have hsq_le : ∫ ω, (varStopTerm P V k ω) ^ 2 ∂μ ≤
      ∫ ω, (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) /
        (lamReal P k ω) ^ 2 ∂μ := by
    let G_sq : (Fin k → ℕ) → ℕ → ℝ := fun v g ↦ (F v g) ^ 2
    have hG_eq : (fun ω ↦ (varStopTerm P V k ω) ^ 2) =
        fun ω ↦ G_sq (prefixVec P k ω) (P (k + 1) ω - P k ω) := by
      ext ω
      simp [G_sq, hF_eq ω]
    have hG_int : Integrable (fun ω ↦ G_sq (prefixVec P k ω) (P (k + 1) ω - P k ω)) μ := by
      rw [← hG_eq]
      exact hmem2.integrable_sq
    rw [hG_eq, (integral_prefix_gap_eq hP hk G_sq hG_int).2.2]
    have hinner_int := (integral_prefix_gap_eq hP hk G_sq hG_int).2.1
    let rhs : Ω → ℝ := fun ω ↦
      (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) /
        (lamReal P k ω) ^ 2
    have hrhs_meas : Measurable rhs := by
      let rhs_pref : (Fin k → ℕ) → ℝ := fun v ↦
        h_pref v / (lamPrefix k (extendPrefix v) : ℝ) ^ 2
      have hrhs_eq : rhs = fun ω ↦ rhs_pref (prefixVec P k ω) := by
        ext ω
        simp [rhs, rhs_pref, hh_eq ω, lamPrefix_extendPrefix, lamReal_def]
      rw [hrhs_eq]
      exact (measurable_of_countable rhs_pref).comp (hP.measurable_prefixVec k)
    have hrhs_int : Integrable rhs μ := by
      refine Integrable.of_bound hrhs_meas.aestronglyMeasurable V (ae_of_all _ fun ω ↦ ?_)
      simp only [rhs]
      split_ifs with hsum_le
      · have hnonneg : 0 ≤ 1 / (lamReal P k ω) ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact (Finset.single_le_sum (fun j _ ↦ by positivity)
          (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans hsum_le
      · simp [hV]
    refine integral_mono_ae hinner_int hrhs_int ?_
    filter_upwards [hP.lam_ne_zero_ae] with ω hne
    have hGω : ∀ g : ℕ, G_sq (prefixVec P k ω) g =
        (h_pref (prefixVec P k ω)) ^ 2 * ((g : ℝ) - 1 / (lam P k ω : ℝ)) ^ 2 := fun g ↦ by
      simp only [G_sq, F, lamPrefix_extendPrefix]
      ring
    simp_rw [hGω]
    rw [integral_const_mul, integral_sub_mean_sq_shiftedGeometricMeasure (hne k), hh_eq ω]
    simp only [← lamReal_def]
    split_ifs with hsum_le
    · simp only [one_pow, one_mul]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (lamReal_nonneg P k ω)) (sq_nonneg _)
    · simp
  exact ⟨hsm, hmem2, hce, hsq_le⟩

private lemma stopped_prefix_sum_le_min {a : ℕ → ℝ} {V : ℝ} (hV : 0 ≤ V) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m,
      (if ∑ j ∈ Finset.Icc 1 k, a j ≤ V then (1 : ℝ) else 0) * a k) ≤
      min (∑ j ∈ Finset.Icc 1 m, a j) V := by
  induction m with
  | zero => simp [hV]
  | succ m ih =>
    have htop : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [Finset.sum_Icc_succ_top htop, Finset.sum_Icc_succ_top htop]
    split_ifs with hle
    · rw [one_mul, min_eq_left hle]
      linarith [ih.trans (min_le_left _ _)]
    · rw [zero_mul, add_zero, min_eq_right (le_of_not_ge hle)]
      exact ih.trans (min_le_right _ _)

private lemma varStoppedGapSum_l2_induction {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {V : ℝ} (hV : 0 ≤ V) (m : ℕ) :
    StronglyMeasurable[prefixFiltration hP m] (varStoppedGapSum P V m) ∧
      MemLp (varStoppedGapSum P V m) 2 μ ∧
      ∫ ω, (varStoppedGapSum P V m ω) ^ 2 ∂μ ≤
        ∑ k ∈ Finset.Icc 1 m,
          ∫ ω, (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) /
            (lamReal P k ω) ^ 2 ∂μ := by
  have := hP.isProbabilityMeasure
  induction m with
  | zero =>
    have h0 : varStoppedGapSum P V 0 = 0 := by
      ext ω
      simp
    rw [h0]
    exact ⟨stronglyMeasurable_zero, MemLp.zero, by simp⟩
  | succ m ih =>
    obtain ⟨hsm_m, hmem_m, hsq_m⟩ := ih
    obtain ⟨hsm_step, hmem_step, hce_step, hsq_step⟩ :=
      varStopTerm_props hP hV (by omega : 1 ≤ m + 1)
    have hdecomp : varStoppedGapSum P V (m + 1) =
        fun ω ↦ varStoppedGapSum P V m ω + varStopTerm P V (m + 1) ω := by
      ext ω
      rw [varStoppedGapSum_apply, varStoppedGapSum_apply,
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), varStopTerm]
    have hsm_succ : StronglyMeasurable[prefixFiltration hP (m + 1)]
        (varStoppedGapSum P V (m + 1)) := by
      rw [hdecomp]
      exact (hsm_m.mono ((prefixFiltration hP).mono (Nat.le_succ m))).add hsm_step
    have hmem_succ : MemLp (varStoppedGapSum P V (m + 1)) 2 μ := by
      have hfun : varStoppedGapSum P V (m + 1) =
          varStoppedGapSum P V m + varStopTerm P V (m + 1) := hdecomp
      rw [hfun]
      exact hmem_m.add hmem_step
    have hcross_int : Integrable
        (varStoppedGapSum P V m * varStopTerm P V (m + 1)) μ :=
      hmem_m.integrable_mul hmem_step
    have hcross_int' : Integrable
        (fun ω ↦ varStoppedGapSum P V m ω * varStopTerm P V (m + 1) ω) μ := hcross_int
    have hstep_int : Integrable (varStopTerm P V (m + 1)) μ :=
      hmem_step.integrable one_le_two
    have hce_prod : μ[varStoppedGapSum P V m * varStopTerm P V (m + 1) |
        prefixFiltration hP m] =ᵐ[μ] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left hsm_m hcross_int hstep_int
      rw [Nat.add_sub_cancel] at hce_step
      filter_upwards [hp, hce_step] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, mul_zero]
    have hcross_zero :
        ∫ ω, varStoppedGapSum P V m ω * varStopTerm P V (m + 1) ω ∂μ = 0 := by
      change ∫ ω, (varStoppedGapSum P V m * varStopTerm P V (m + 1)) ω ∂μ = 0
      rw [← integral_condExp ((prefixFiltration hP).le m), integral_congr_ae hce_prod]
      simp
    have hexpand : ∀ ω : Ω, (varStoppedGapSum P V (m + 1) ω) ^ 2 =
        ((varStoppedGapSum P V m ω) ^ 2 + (varStopTerm P V (m + 1) ω) ^ 2) +
          2 * (varStoppedGapSum P V m ω * varStopTerm P V (m + 1) ω) := fun ω ↦ by
      rw [hdecomp]
      ring
    have hint_sq_m : Integrable (fun ω ↦ (varStoppedGapSum P V m ω) ^ 2) μ := hmem_m.integrable_sq
    have hint_sq_s : Integrable (fun ω ↦ (varStopTerm P V (m + 1) ω) ^ 2) μ :=
      hmem_step.integrable_sq
    have hsq_eq : ∫ ω, (varStoppedGapSum P V (m + 1) ω) ^ 2 ∂μ =
        ∫ ω, (varStoppedGapSum P V m ω) ^ 2 ∂μ +
          ∫ ω, (varStopTerm P V (m + 1) ω) ^ 2 ∂μ := by
      have hadd1 : Integrable
          (fun ω ↦ (varStoppedGapSum P V m ω) ^ 2 + (varStopTerm P V (m + 1) ω) ^ 2) μ :=
        hint_sq_m.add hint_sq_s
      simp_rw [hexpand]
      rw [integral_add hadd1 (hcross_int'.const_mul 2),
        integral_add hint_sq_m hint_sq_s, integral_const_mul, hcross_zero, mul_zero, add_zero]
    refine ⟨hsm_succ, hmem_succ, ?_⟩
    rw [hsq_eq, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    exact add_le_add hsq_m hsq_step

/-- Orthogonal $L^2$ second-moment bound for the predictable-variance-stopped martingale
`varStoppedGapSum`: for `0 ≤ V` and every `m : ℕ`,
`∫ ω, (varStoppedGapSum P V m ω) ^ 2 ∂μ ≤ V`. -/
theorem integral_varStoppedGapSum_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {V : ℝ} (hV : 0 ≤ V) (m : ℕ) :
    ∫ ω, (varStoppedGapSum P V m ω) ^ 2 ∂μ ≤ V := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, _, hsq⟩ := varStoppedGapSum_l2_induction hP hV m
  let term : ℕ → Ω → ℝ := fun k ω ↦
    (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) /
      (lamReal P k ω) ^ 2
  have hterm_int : ∀ k ∈ Finset.Icc 1 m, Integrable (term k) μ := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmeas : Measurable (term k) := by
      have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2) :=
        Finset.measurable_sum _ fun j _ ↦
          measurable_const.div ((hP.measurable_lamReal j).pow_const 2)
      exact (Measurable.ite (measurableSet_le hsum_meas measurable_const) measurable_const
        measurable_const).div ((hP.measurable_lamReal k).pow_const 2)
    refine Integrable.of_bound hmeas.aestronglyMeasurable V (ae_of_all _ fun ω ↦ ?_)
    simp only [term]
    split_ifs with hle
    · have hnonneg : 0 ≤ 1 / (lamReal P k ω) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).trans hle
    · simp [hV]
  obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_fun (Finset.Icc 1 m) hterm_int
  refine hsq.trans ?_
  rw [← hsum_eq]
  have hpt : ∀ ω : Ω, ∑ k ∈ Finset.Icc 1 m, term k ω ≤ V := fun ω ↦ by
    have hrewrite : ∀ k, term k ω =
        (if ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V then (1 : ℝ) else 0) *
          (1 / (lamReal P k ω) ^ 2) := fun k ↦ by
      simp only [term, div_eq_mul_inv, one_mul]
    simp_rw [hrewrite]
    exact (stopped_prefix_sum_le_min (a := fun j ↦ 1 / (lamReal P j ω) ^ 2) hV m).trans
      (min_le_right _ _)
  refine (integral_mono hsum_int (integrable_const V) hpt).trans_eq ?_
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Chebyshev tail inequality for the predictable-variance-stopped martingale `varStoppedGapSum`:
for `0 ≤ V`, `0 < c`, and `m : ℕ`, `μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} ≤ V / c ^ 2`. -/
theorem measureReal_abs_varStoppedGapSum_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {V c : ℝ} (hV : 0 ≤ V) (hc : 0 < c) (m : ℕ) :
    μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} ≤ V / c ^ 2 := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, hmem, _⟩ := varStoppedGapSum_l2_induction hP hV m
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω ↦ sq_nonneg (varStoppedGapSum P V m ω)) hmem.integrable_sq (c ^ 2)
  have hset : {ω | c ≤ |varStoppedGapSum P V m ω|} =
      {ω | c ^ 2 ≤ (varStoppedGapSum P V m ω) ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sq_abs (varStoppedGapSum P V m ω)]
    exact ⟨fun h ↦ pow_le_pow_left₀ hc.le h 2,
      fun h ↦ le_of_pow_le_pow_left₀ (by omega) (abs_nonneg _) h⟩
  rw [hset, le_div_iff₀ (sq_pos_of_pos hc), mul_comm]
  exact hmarkov.trans (integral_varStoppedGapSum_sq_le hP hV m)

/-- **Annealed Chebyshev concentration in probability**: for every renewal covering process
`(P_n)_{n ≥ 1}` and every `α > 1`,
`μ.real {ω | √(n^α) < |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)|} → 0` as `n → ∞`, proved via the
predictable-variance-stopped martingale Chebyshev inequality and inverse-square Karamata
tightness. -/
theorem tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
      Real.sqrt ((n : ℝ) ^ α) <
        |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω|})
      atTop (𝓝 0) := by
  have := hP.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  let η : ℝ := min (ε / 32) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_eps : 8 * η ≤ ε / 4 := by
    have h1 : η ≤ ε / 32 := min_le_left _ _
    linarith
  have hη_sixteen : η ≤ 1 / 16 := min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := tightness_karamata_inv_sq_lamReal_nat hP hε₁ one_pos
  obtain ⟨n₂, hn₂⟩ := tightness_rpow_neg_inv_sq_lamReal_nat hP hε₁ (sub_pos.mpr hα) hη
  let G₁ : Set Ω := {ω | ∀ m > n₁,
    1 - (1 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2) /
        ((m : ℝ) / (lamReal P m ω) ^ 2) ∧
      (∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2) /
        ((m : ℝ) / (lamReal P m ω) ^ 2) ≤ 1 + 1}
  let G₂ : Set Ω := {ω | ∀ m > n₂, (m : ℝ) ^ (-(α - 1)) * (1 / (lamReal P m ω) ^ 2) ≤ η}
  have hG₁_meas : MeasurableSet G₁ := by
    have heq : G₁ = ⋂ m : ℕ, ⋂ (_ : n₁ < m), {ω |
        1 - (1 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2) /
            ((m : ℝ) / (lamReal P m ω) ^ 2) ∧
          (∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2) /
            ((m : ℝ) / (lamReal P m ω) ^ 2) ≤ 1 + 1} := by ext ω; simp [G₁]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hnum : Measurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦
        measurable_const.div ((hP.measurable_lamReal k).pow_const 2)
    have hden : Measurable (fun ω ↦ (m : ℝ) / (lamReal P m ω) ^ 2) :=
      measurable_const.div ((hP.measurable_lamReal m).pow_const 2)
    exact (measurableSet_le measurable_const (hnum.div hden)).inter
      (measurableSet_le (hnum.div hden) measurable_const)
  have hG₂_meas : MeasurableSet G₂ := by
    have heq : G₂ = ⋂ m : ℕ, ⋂ (_ : n₂ < m),
        {ω | (m : ℝ) ^ (-(α - 1)) * (1 / (lamReal P m ω) ^ 2) ≤ η} := by ext ω; simp [G₂]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le
      (measurable_const.mul (measurable_const.div ((hP.measurable_lamReal m).pow_const 2)))
      measurable_const
  have hG₁c : μ.real G₁ᶜ < ε / 4 := by
    dsimp only [ε₁] at hn₁
    change 1 - ε / 4 < μ.real G₁ at hn₁
    rw [measureReal_compl_eq_one_sub hG₁_meas]
    linarith [hn₁]
  have hG₂c : μ.real G₂ᶜ < ε / 4 := by
    dsimp only [ε₁] at hn₂
    change 1 - ε / 4 < μ.real G₂ at hn₂
    rw [measureReal_compl_eq_one_sub hG₂_meas]
    linarith [hn₂]
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ α)) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_rpow_atTop (zero_lt_one.trans hα))).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp (hsqrt_top.eventually_ge_atTop 8)
  let W : Set Ω := {ω | (∀ k : ℕ, 0 < lamReal P k ω) ∧
    ∀ r ≥ 1, (P r ω : ℝ) - ∑ k ∈ Finset.Icc 1 r, 1 / lamReal P k ω =
      (∑ k ∈ Finset.Icc 1 (r - 1),
        (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω)) +
        (2 - 1 / lamReal P r ω)}
  have hWc_null : μ Wᶜ = 0 :=
    ae_iff.mp (hP.lamReal_pos_ae.and (P_sub_sum_inv_lamReal_eq_ae hP))
  have hWc_real : μ.real Wᶜ = 0 := by simp [measureReal_def, hWc_null]
  refine ⟨max (max n₁ n₂ + 2) (max n₃ 2), fun n hn ↦ ?_⟩
  have hn_a : max n₁ n₂ + 2 ≤ n := (le_max_left _ _).trans hn
  have hn_b : max n₃ 2 ≤ n := (le_max_right _ _).trans hn
  have hn₃_le : n₃ ≤ n := (le_max_left _ _).trans hn_b
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn_b
  have hn1 : 1 ≤ n := by omega
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmn₁ : n₁ < m := by
    have : n₁ ≤ max n₁ n₂ := le_max_left _ _
    omega
  have hmn₂ : n₂ < m := by
    have : n₂ ≤ max n₁ n₂ := le_max_right _ _
    omega
  have hnn₂ : n₂ < n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_rpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hsqrt_ge8 : 8 ≤ Real.sqrt ((n : ℝ) ^ α) := hn₃ n hn₃_le
  let V : ℝ := 2 * η * (n : ℝ) ^ α
  have hV_nonneg : 0 ≤ V := by positivity
  let c : ℝ := Real.sqrt ((n : ℝ) ^ α) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let B_ev : Set Ω := {ω | Real.sqrt ((n : ℝ) ^ α) <
    |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω|}
  have hpoly_aux : ∀ {r : ℕ} {ω : Ω}, 1 ≤ r →
      (r : ℝ) ^ (-(α - 1)) * (1 / (lamReal P r ω) ^ 2) ≤ η →
      (r : ℝ) / (lamReal P r ω) ^ 2 ≤ η * (r : ℝ) ^ α := by
    intro r ω hr1 hle
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le α)
    have hcancel : (r : ℝ) ^ α * ((r : ℝ) ^ (-(α - 1)) * (1 / (lamReal P r ω) ^ 2)) =
        (r : ℝ) / (lamReal P r ω) ^ 2 := by
      calc (r : ℝ) ^ α * ((r : ℝ) ^ (-(α - 1)) * (1 / (lamReal P r ω) ^ 2))
          = ((r : ℝ) ^ α * (r : ℝ) ^ (-(α - 1))) * (1 / (lamReal P r ω) ^ 2) := by ring
        _ = (r : ℝ) ^ (1 : ℝ) * (1 / (lamReal P r ω) ^ 2) := by
            rw [← Real.rpow_add hr_pos]
            congr 2
            ring
        _ = (r : ℝ) / (lamReal P r ω) ^ 2 := by
            rw [Real.rpow_one]
            ring
    linarith
  have hsub : B_ev ⊆ Wᶜ ∪ G₁ᶜ ∪ G₂ᶜ ∪ {ω | c ≤ |varStoppedGapSum P V m ω|} := by
    intro ω hωB
    by_cases hW : ω ∈ W
    · by_cases h1 : ω ∈ G₁
      · by_cases h2 : ω ∈ G₂
        · right
          obtain ⟨hposω, hdecompω⟩ := hW
          have hm_div : (m : ℝ) / (lamReal P m ω) ^ 2 ≤ η * (n : ℝ) ^ α := by
            refine (hpoly_aux hm1 (h2 m hmn₂)).trans ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.sub_le n 1)
                (zero_lt_one.trans hα).le) hη.le
          have hm_den_pos : 0 < (m : ℝ) / (lamReal P m ω) ^ 2 :=
            div_pos (by exact_mod_cast hm1) (sq_pos_of_pos (hposω m))
          have hsum_le_V : ∑ k ∈ Finset.Icc 1 m, 1 / (lamReal P k ω) ^ 2 ≤ V := by
            have hkara := (div_le_iff₀ hm_den_pos).mp (h1 m hmn₁).2
            dsimp only [V]
            linarith
          have hstop_eq : varStoppedGapSum P V m ω =
              ∑ k ∈ Finset.Icc 1 m,
                (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω) := by
            rw [varStoppedGapSum_apply]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsub_k : Finset.Icc 1 k ⊆ Finset.Icc 1 m :=
              Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk).2
            have hk_le_V : ∑ j ∈ Finset.Icc 1 k, 1 / (lamReal P j ω) ^ 2 ≤ V :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ ↦ by positivity).trans
                hsum_le_V
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hk_le_V hnot), one_mul]
          have hn_inv_sq : (1 / lamReal P n ω) ^ 2 ≤ (Real.sqrt ((n : ℝ) ^ α) / 4) ^ 2 := by
            have hn_div := hpoly_aux hn1 (h2 n hnn₂)
            have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have h1_le_n : 1 / (lamReal P n ω) ^ 2 ≤ (n : ℝ) / (lamReal P n ω) ^ 2 :=
              div_le_div_of_nonneg_right hn_ge1 (sq_nonneg _)
            calc (1 / lamReal P n ω) ^ 2
                = 1 / (lamReal P n ω) ^ 2 := by ring
              _ ≤ η * (n : ℝ) ^ α := h1_le_n.trans hn_div
              _ ≤ (1 / 16) * (n : ℝ) ^ α :=
                  mul_le_mul_of_nonneg_right hη_sixteen hn_rpow_pos.le
              _ = (Real.sqrt ((n : ℝ) ^ α) / 4) ^ 2 := by
                  rw [div_pow, Real.sq_sqrt hn_rpow_pos.le]
                  ring
          have hn_inv_le : 1 / lamReal P n ω ≤ Real.sqrt ((n : ℝ) ^ α) / 4 :=
            le_of_pow_le_pow_left₀ (by omega) (by positivity) hn_inv_sq
          have hrem_le : |2 - 1 / lamReal P n ω| ≤ c := by
            have hinv_nonneg : 0 ≤ 1 / lamReal P n ω := (one_div_pos.mpr (hposω n)).le
            have habs : |2 - 1 / lamReal P n ω| ≤ 2 + 1 / lamReal P n ω := by
              rw [abs_le]
              constructor <;> linarith
            dsimp only [c]
            linarith
          have htri : Real.sqrt ((n : ℝ) ^ α) <
              |varStoppedGapSum P V m ω| + |2 - 1 / lamReal P n ω| := by
            have hd := hdecompω n hn1
            change Real.sqrt ((n : ℝ) ^ α) < _ at hωB
            rw [hd, ← hstop_eq] at hωB
            exact hωB.trans_le (abs_add_le _ _)
          simp only [mem_ofPred_eq]
          dsimp only [c] at hrem_le ⊢
          linarith
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inl (Or.inl hW))
  have hcheb : μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} ≤ ε / 4 := by
    refine (measureReal_abs_varStoppedGapSum_ge_le hP hV_nonneg hc_pos m).trans ?_
    have hratio : V / c ^ 2 = 8 * η := by
      dsimp only [V, c]
      rw [div_pow, Real.sq_sqrt hn_rpow_pos.le]
      field_simp [hn_rpow_pos.ne']
      ring
    rw [hratio]
    exact hη_eps
  have hunion : μ.real B_ev ≤
      μ.real Wᶜ + μ.real G₁ᶜ + μ.real G₂ᶜ + μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} := by
    calc μ.real B_ev
        ≤ μ.real (Wᶜ ∪ G₁ᶜ ∪ G₂ᶜ ∪ {ω | c ≤ |varStoppedGapSum P V m ω|}) :=
          measureReal_mono hsub
      _ ≤ μ.real (Wᶜ ∪ G₁ᶜ ∪ G₂ᶜ) + μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} :=
          measureReal_union_le _ _
      _ ≤ (μ.real (Wᶜ ∪ G₁ᶜ) + μ.real G₂ᶜ) + μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((μ.real Wᶜ + μ.real G₁ᶜ) + μ.real G₂ᶜ) +
            μ.real {ω | c ≤ |varStoppedGapSum P V m ω|} :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Non-strict threshold variant of `tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero`: for
every `α > 1`, `μ.real {ω | √(n^α) ≤ |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)|} → 0` as `n → ∞`. -/
theorem tendsto_probReal_abs_P_sub_sum_inv_lamReal_ge_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
      Real.sqrt ((n : ℝ) ^ α) ≤
        |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω|})
      atTop (𝓝 0) := by
  have := hP.isProbabilityMeasure
  let α' : ℝ := (1 + α) / 2
  have hα'1 : 1 < α' := by dsimp [α']; linarith
  have hα'_lt : α' < α := by dsimp [α']; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero hP hα'1)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hrpow_lt : (n : ℝ) ^ α' < (n : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_lt hn1 hα'_lt
  exact (Real.sqrt_lt_sqrt (Real.rpow_nonneg (by positivity) α') hrpow_lt).trans_le hω

end FirstConcentration

end Papers.arxiv_2405_05793
