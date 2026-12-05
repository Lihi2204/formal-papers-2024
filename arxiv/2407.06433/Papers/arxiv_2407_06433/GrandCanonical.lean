module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.CanonicalEnsemble
public import Papers.arxiv_2407_06433.PadicHaar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The Mean Grand Canonical Partition Function

Formalizes Section 6.1 (`randomtree.tex:438–497`) of C. D. Sinclair, "Electrostatics on branching
processes" (`arXiv:2407.06433`):
1. Random and mean generating functions $F_q(\beta, t)$, $\overline F_q(\beta, t)$, and
   $\overline Z(\beta, t) = \overline F_1(\beta, t)$, exponential bounds, and integral
   identifications against `gwTreeMeasure`.
2. Theorem `thm:1` (`meanGrandCanonicalPartition_eq_tsum_pow`,
   `meanGrandCanonicalPartition_eq_integral_gw_law`, `meanGrandCanonicalPartition_eq_cond_tsum`,
   `meanGrandCanonicalPartition_eq_cond_integral`) and formal power-series coefficient identities.
3. Exact specialization at $\beta = 0$.
4. Asymptotic limits as $\beta \to +\infty$, including the two-point specialization agreeing with
   the regular $q$-ary ensemble.

The operator $\Xi$ on $\mathbb{C}[[t]]$, fixed-point uniqueness for $\overline Z(\beta, t)$, and
the off-fixed-point discrepancy at `randomtree.tex:499–515` are formalized in
`GrandCanonicalOperator.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat PowerSeries

namespace Papers.arxiv_2407_06433

/-! ### 1. Random and mean generating functions, bounds, and integrals -/

section GeneratingFunctions

private lemma tsum_measureReal_singleton_and_summable (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun q : ℕ ↦ μ.real {q}) ∧ ∑' q : ℕ, μ.real {q} = 1 := by
  have hU : ∑' q : ℕ, μ {q} = μ Set.univ := by
    rw [← measure_iUnion (fun a b hab ↦ by simp [Function.onFun, hab])
      (fun _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  refine ⟨ENNReal.summable_toReal (by rw [hU]; exact measure_ne_top μ _), ?_⟩
  simp only [Measure.real]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), hU, measure_univ, ENNReal.toReal_one]

private lemma gwTreeMeasure_rootCountFiber (μ : Measure ℕ) [IsProbabilityMeasure μ] (q : ℕ) :
    gwTreeMeasure μ {ω : List ℕ → ℕ | ω [] = q} = μ {q} := by
  rw [show {ω : List ℕ → ℕ | ω [] = q} = (fun ω ↦ ω []) ⁻¹' {q} from rfl,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton q),
    gwTreeMeasure_map_eval]

private lemma rpow_neg_mul_choose_bounds (q N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) ∧ (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) ≤ 1 := by
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg q) _, ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · by_cases he : -(β * (N.choose 2 : ℝ)) = 0
    · simp [he]
    · simp only [Nat.cast_zero, neg_mul]
      rw [Real.zero_rpow he]
      exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.pos_of_ne_zero hq0)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg _))

private lemma pow_sum_fin {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

/-- Random grand canonical partition function $Z(\beta, t)(\omega)$ (`randomtree.tex:430, 445`),
defined as $\sum_{N=0}^\infty Z_N(\beta)(\omega) t^N$ (vanishing outside `{ω | ∀ u, 0 < ω u}`). -/
def randomGrandCanonicalPartition (ω : List ℕ → ℕ) (t β : ℝ) : ℝ :=
  ∑' N : ℕ, randomCanonicalPartition ω N β * t ^ N

theorem randomGrandCanonicalPartition_of_pos {ω : List ℕ → ℕ} (hpos : ∀ u : List ℕ, 0 < ω u)
    (t β : ℝ) :
    randomGrandCanonicalPartition ω t β =
      grandCanonicalPartition (isTree_aliveTreeGraph ω) (aliveRoot ω)
        (ulamHarris_children_nonempty ω hpos) t β := by
  rw [randomGrandCanonicalPartition, grandCanonicalPartition_def]
  refine tsum_congr fun N ↦ ?_
  rw [randomCanonicalPartition_of_pos hpos]

theorem randomGrandCanonicalPartition_eq_tsum (ω : List ℕ → ℕ) (t β : ℝ) :
    randomGrandCanonicalPartition ω t β =
      ∑' N : ℕ, randomCanonicalPartition ω N β * t ^ N := by
  rw [randomGrandCanonicalPartition]

theorem randomGrandCanonicalPartition_nonneg (ω : List ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t) (β : ℝ) :
    0 ≤ randomGrandCanonicalPartition ω t β := by
  rw [randomGrandCanonicalPartition_eq_tsum]
  exact tsum_nonneg fun N ↦ mul_nonneg (randomCanonicalPartition_nonneg ω N β) (pow_nonneg ht N)

/-- Random generating function
$F_q(\beta, t)(\omega) = \sum_{N=0}^\infty Z_N(\beta)(\omega) q^{-\beta \binom{N}{2}} t^N$
(`randomtree.tex:443`). -/
def randomFq (ω : List ℕ → ℕ) (q : ℕ) (t β : ℝ) : ℝ :=
  ∑' N : ℕ, randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N

theorem randomFq_def (ω : List ℕ → ℕ) (q : ℕ) (t β : ℝ) :
    randomFq ω q t β =
      ∑' N : ℕ, randomCanonicalPartition ω N β *
        (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N := by
  rw [randomFq]

@[simp]
theorem randomFq_one (ω : List ℕ → ℕ) (t β : ℝ) :
    randomFq ω 1 t β = randomGrandCanonicalPartition ω t β := by
  rw [randomFq_def, randomGrandCanonicalPartition_eq_tsum]
  simp

private lemma randomFq_term_norm_le (ω : List ℕ → ℕ) (q N : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ ≤
      |t| ^ N / (N ! : ℝ) := by
  have hz := randomCanonicalPartition_nonneg ω N β
  have hq := rpow_neg_mul_choose_bounds q N hβ
  have h1 : randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) ≤
      (N ! : ℝ)⁻¹ :=
    (mul_le_of_le_one_right hz hq.2).trans (randomCanonicalPartition_le_inv_factorial ω N hβ)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hz, Real.norm_of_nonneg hq.1,
    Real.norm_eq_abs, div_eq_mul_inv, mul_comm (|t| ^ N)]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg t) N)

private lemma summable_norm_randomFq (ω : List ℕ → ℕ) (q : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable fun N : ℕ ↦
      ‖randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun N ↦ randomFq_term_norm_le ω q N t hβ) (Real.summable_pow_div_factorial |t|)

theorem summable_randomFq (ω : List ℕ → ℕ) (q : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable fun N : ℕ ↦
      randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N :=
  (summable_norm_randomFq ω q t hβ).of_norm

theorem abs_randomFq_le_exp (ω : List ℕ → ℕ) (q : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |randomFq ω q t β| ≤ Real.exp |t| := by
  rw [randomFq_def, ← Real.norm_eq_abs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    ‖∑' N : ℕ, randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖
        ≤ ∑' N : ℕ, ‖randomCanonicalPartition ω N β *
            (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ :=
      norm_tsum_le_tsum_norm (summable_norm_randomFq ω q t hβ)
    _ ≤ ∑' N : ℕ, |t| ^ N / (N ! : ℝ) :=
      (summable_norm_randomFq ω q t hβ).tsum_le_tsum
        (fun N ↦ randomFq_term_norm_le ω q N t hβ) (Real.summable_pow_div_factorial |t|)

theorem abs_randomGrandCanonicalPartition_le_exp (ω : List ℕ → ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |randomGrandCanonicalPartition ω t β| ≤ Real.exp |t| := by
  rw [← randomFq_one]
  exact abs_randomFq_le_exp ω 1 t hβ

theorem aestronglyMeasurable_randomFq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (q : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun ω ↦ randomFq ω q t β) (gwTreeMeasure μ) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun M ω ↦ ∑ N ∈ Finset.range M,
      randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N)
    (fun M ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun N _ ↦
      ((aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 N hβ).mul_const _).mul_const _)
    (ae_of_all _ fun ω ↦ (summable_randomFq ω q t hβ).hasSum.tendsto_sum_nat)

theorem integrable_randomFq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (q : ℕ) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω ↦ randomFq ω q t β) (gwTreeMeasure μ) :=
  Integrable.of_bound (aestronglyMeasurable_randomFq μ h0 hp1 q t hβ) (Real.exp |t|)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_randomFq_le_exp ω q t hβ)

theorem aestronglyMeasurable_randomGrandCanonicalPartition (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun ω ↦ randomGrandCanonicalPartition ω t β) (gwTreeMeasure μ) := by
  simpa only [randomFq_one] using aestronglyMeasurable_randomFq μ h0 hp1 1 t hβ

theorem integrable_randomGrandCanonicalPartition (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω ↦ randomGrandCanonicalPartition ω t β) (gwTreeMeasure μ) := by
  simpa only [randomFq_one] using integrable_randomFq μ h0 hp1 1 t hβ

/-- Mean generating function
$\overline F_q(\beta, t) = \sum_{N=0}^\infty \overline Z_N(\beta) q^{-\beta \binom{N}{2}} t^N$
(`randomtree.tex:447`). -/
def meanFq (μ : Measure ℕ) (q : ℕ) (β t : ℝ) : ℝ :=
  ∑' N : ℕ, meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N

theorem meanFq_def (μ : Measure ℕ) (q : ℕ) (β t : ℝ) :
    meanFq μ q β t =
      ∑' N : ℕ, meanCanonicalPartition μ N β *
        (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N := by
  rw [meanFq]

/-- Mean grand canonical partition function $\overline Z(\beta, t) = \overline F_1(\beta, t)$
(`randomtree.tex:449`). -/
def meanGrandCanonicalPartition (μ : Measure ℕ) (β t : ℝ) : ℝ :=
  meanFq μ 1 β t

theorem meanGrandCanonicalPartition_def (μ : Measure ℕ) (β t : ℝ) :
    meanGrandCanonicalPartition μ β t = meanFq μ 1 β t := by
  rw [meanGrandCanonicalPartition]

@[simp]
theorem meanFq_one (μ : Measure ℕ) (β t : ℝ) :
    meanFq μ 1 β t = meanGrandCanonicalPartition μ β t := by
  rw [meanGrandCanonicalPartition_def]

theorem meanGrandCanonicalPartition_eq_tsum (μ : Measure ℕ) (β t : ℝ) :
    meanGrandCanonicalPartition μ β t = ∑' N : ℕ, meanCanonicalPartition μ N β * t ^ N := by
  rw [meanGrandCanonicalPartition_def, meanFq_def]
  simp

private lemma meanFq_term_norm_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    ‖meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ ≤
      |t| ^ N / (N ! : ℝ) := by
  have hz := meanCanonicalPartition_nonneg μ N β
  have hq := rpow_neg_mul_choose_bounds q N hβ
  have h1 : meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) ≤ (N ! : ℝ)⁻¹ :=
    (mul_le_of_le_one_right hz hq.2).trans (meanCanonicalPartition_le_inv_factorial μ N hβ)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hz, Real.norm_of_nonneg hq.1,
    Real.norm_eq_abs, div_eq_mul_inv, mul_comm (|t| ^ N)]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg t) N)

private lemma summable_norm_meanFq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Summable fun N : ℕ ↦
      ‖meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun N ↦ meanFq_term_norm_le μ q N hβ t) (Real.summable_pow_div_factorial |t|)

theorem summable_meanFq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Summable fun N : ℕ ↦
      meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N :=
  (summable_norm_meanFq μ q hβ t).of_norm

theorem abs_meanFq_le_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    |meanFq μ q β t| ≤ Real.exp |t| := by
  rw [meanFq_def, ← Real.norm_eq_abs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    ‖∑' N : ℕ, meanCanonicalPartition μ N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖
        ≤ ∑' N : ℕ, ‖meanCanonicalPartition μ N β *
            (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N‖ :=
      norm_tsum_le_tsum_norm (summable_norm_meanFq μ q hβ t)
    _ ≤ ∑' N : ℕ, |t| ^ N / (N ! : ℝ) :=
      (summable_norm_meanFq μ q hβ t).tsum_le_tsum
        (fun N ↦ meanFq_term_norm_le μ q N hβ t) (Real.summable_pow_div_factorial |t|)

theorem abs_meanFq_div_pow_le_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    |(meanFq μ q β (t / q)) ^ q| ≤ Real.exp |t| := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
    rw [abs_pow]
    calc
      |meanFq μ q β (t / q)| ^ q
          ≤ (Real.exp |t / q|) ^ q :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_meanFq_le_exp μ q hβ (t / q)) q
      _ = Real.exp ((q : ℝ) * (|t| / (q : ℝ))) := by
        rw [← Real.exp_nat_mul, abs_div, Nat.abs_cast]
      _ = Real.exp |t| := by rw [mul_div_cancel₀ _ hq_pos.ne']

theorem meanFq_eq_integral_gw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanFq μ q β t = ∫ ω, randomFq ω q t β ∂(gwTreeMeasure μ) := by
  let f : ℕ → (List ℕ → ℕ) → ℝ := fun N ω ↦
    randomCanonicalPartition ω N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * t ^ N
  have hf_meas : ∀ N : ℕ, AEStronglyMeasurable (f N) (gwTreeMeasure μ) := fun N ↦
    ((aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 N hβ).mul_const _).mul_const _
  have hf_bound : ∀ N ω, ‖f N ω‖ₑ ≤ ENNReal.ofReal (|t| ^ N / N !) := fun N ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (randomFq_term_norm_le ω q N t hβ)
  have hf_int_ne_top : (∑' N : ℕ, ∫⁻ ω, ‖f N ω‖ₑ ∂(gwTreeMeasure μ)) ≠ ∞ := by
    have hle : (∑' N : ℕ, ∫⁻ ω, ‖f N ω‖ₑ ∂(gwTreeMeasure μ)) ≤
        ∑' N : ℕ, ENNReal.ofReal (|t| ^ N / N !) := by
      refine tsum_le_tsum fun N ↦ ?_
      calc
        ∫⁻ ω, ‖f N ω‖ₑ ∂(gwTreeMeasure μ)
            ≤ ∫⁻ _, ENNReal.ofReal (|t| ^ N / N !) ∂(gwTreeMeasure μ) :=
          lintegral_mono (hf_bound N)
        _ = ENNReal.ofReal (|t| ^ N / N !) := by simp
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
      (Real.summable_pow_div_factorial |t|)]
    exact ENNReal.ofReal_ne_top
  simp_rw [randomFq_def]
  change meanFq μ q β t = ∫ ω, (∑' N : ℕ, f N ω) ∂(gwTreeMeasure μ)
  rw [integral_tsum hf_meas hf_int_ne_top, meanFq_def]
  refine tsum_congr fun N ↦ ?_
  simp only [f, integral_mul_const, meanCanonicalPartition_def]

theorem meanGrandCanonicalPartition_eq_integral_gw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanGrandCanonicalPartition μ β t =
      ∫ ω, randomGrandCanonicalPartition ω t β ∂(gwTreeMeasure μ) := by
  simpa only [meanFq_one, randomFq_one] using meanFq_eq_integral_gw μ h0 hp1 1 hβ t

end GeneratingFunctions

/-! ### 2. Theorem `thm:1`: power-law expectation identity and conditional forms -/

section TheoremOne

/-- All-`N` composition expansion of $\overline Z_N(\beta)$ (`randomtree.tex:461`). -/
theorem meanCanonicalPartition_eq_tsum_compositions (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition μ N β =
      ∑' q : ℕ, μ.real {q} * ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β := by
  classical
  let F : ℕ → Set (List ℕ → ℕ) := fun q ↦ {ω | ω [] = q}
  have hF_cover : (⋃ q : ℕ, F q) = Set.univ := by ext ω; simp [F]
  have hdisint : meanCanonicalPartition μ N β =
      ∑' q : ℕ, ∫ ω in F q, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) := by
    rw [meanCanonicalPartition_def, ← setIntegral_univ, ← hF_cover, integral_iUnion (s := F)
      (fun q ↦ (measurableSet_singleton q).preimage (measurable_pi_apply []))
      (fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2))
      (by rw [hF_cover]; exact (integrable_randomCanonicalPartition μ h0 hp1 N hβ).integrableOn)]
  rw [hdisint]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : μ {q} = 0
  · rw [setIntegral_measure_zero _ (by rw [gwTreeMeasure_rootCountFiber]; exact hq),
      show μ.real {q} = 0 by simp [Measure.real, hq], zero_mul]
  · have hmq_ne : μ.real {q} ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hq, measure_ne_top μ {q}⟩
    have hcond : ∫ ω in F q, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) =
        μ.real {q} * ∫ ω, randomCanonicalPartition ω N β ∂((gwTreeMeasure μ)[|F q]) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
        show (gwTreeMeasure μ).real (F q) = μ.real {q} by
          rw [Measure.real, Measure.real, gwTreeMeasure_rootCountFiber],
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hmq_ne, one_mul]
    rw [hcond, cond_mean_canonicalPartition_eq μ h0 hp1 hq N hβ]
    congr 1
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦
      cond_mean_childSectorPartition_eq μ h0 hp1 hq k.2 (ν k) hβ

private lemma sum_compositions_inv_factorial_mul_div_pow {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (u : ℝ) :
    ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q, ((ν k)! : ℝ)⁻¹ * (u / q) ^ (ν k) =
      u ^ N / (N ! : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (∑ _k ∈ (Finset.univ : Finset (Fin q)), (u / q : ℝ)) ^ N = u ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hq_ne]
  rw [Finset.sum_pow_eq_sum_piAntidiag] at hpow
  have hN_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [eq_div_iff hN_ne, Finset.sum_mul, ← hpow]
  refine Finset.sum_bij (fun ν _ ↦ ν)
    (fun ν hν ↦ Finset.mem_piAntidiag.mpr ⟨mem_compositions.mp hν, fun i _ ↦ Finset.mem_univ i⟩)
    (fun _ _ _ _ h ↦ h)
    (fun ν hν ↦ ⟨ν, mem_compositions.mpr (Finset.mem_piAntidiag.mp hν).1, rfl⟩)
    fun ν hν ↦ ?_
  have hsum : ∑ k : Fin q, ν k = N := mem_compositions.mp hν
  have hspec : (∏ k : Fin q, ((ν k)! : ℝ)) * (Nat.multinomial Finset.univ ν : ℝ) = (N ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ ν).trans (congrArg Nat.factorial hsum)
  have hprod_ne : (∏ k : Fin q, ((ν k)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ν k))
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_assoc,
    inv_mul_eq_iff_eq_mul₀ hprod_ne, ← mul_assoc, hspec, mul_comm]

private lemma coeff_mk_pow_eq_sum_compositions {R : Type*} [CommSemiring R]
    (f : ℕ → R) (q N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.mk f) ^ q) =
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q, f (ν k) := by
  have hprod : (PowerSeries.mk f) ^ q = ∏ _l : Fin q, PowerSeries.mk f := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, PowerSeries.coeff_prod]
  symm
  refine Finset.sum_bij (fun ν _ ↦ Finsupp.equivFunOnFinite.symm ν)
    (fun ν hν ↦ Finset.mem_finsuppAntidiag.mpr
      ⟨by simpa using mem_compositions.mp hν, Finset.subset_univ _⟩)
    (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
    (fun l hl ↦ ⟨l, mem_compositions.mpr (by simpa using (Finset.mem_finsuppAntidiag.mp hl).1),
      by ext i; rfl⟩)
    fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦ by
      change f (ν k) = PowerSeries.coeff (ν k) (PowerSeries.mk f)
      rw [PowerSeries.coeff_mk]

private lemma tsum_coeff_pow_eq_tsum_pow (f : ℕ → ℝ) (hf : Summable fun n ↦ ‖f n‖) (k : ℕ) :
    (Summable fun n ↦ ‖PowerSeries.coeff n ((PowerSeries.mk f) ^ k)‖) ∧
      (∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) = (∑' n : ℕ, f n) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn], ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [PowerSeries.coeff_one, hn])]; simp
  | succ k ih =>
    have hc (n : ℕ) : PowerSeries.coeff n ((PowerSeries.mk f) ^ (k + 1)) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 ((PowerSeries.mk f) ^ k) * f p.2 := by
      rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [PowerSeries.coeff_mk]
    simp_rw [hc]
    exact ⟨@summable_norm_sum_mul_antidiagonal_of_summable_norm ℝ _
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) f ih.1 hf,
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun n ↦ PowerSeries.coeff n ((PowerSeries.mk f) ^ k)) (g := f)
        ih.1 hf).symm.trans (by rw [ih.2, pow_succ])⟩

private lemma sum_compositions_mean_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) :
    (∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
      (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β) *
        |u| ^ N ≤ |u| ^ N / (N ! : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun ν hν ↦ ?_).trans_eq
    (sum_compositions_inv_factorial_mul_div_pow hq N |u|)
  have hsum : ∑ k : Fin q, ν k = N := mem_compositions.mp hν
  rw [← hsum, pow_sum_fin, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _))
    (pow_nonneg (abs_nonneg u) (ν k))) fun k _ ↦ ?_
  have hrpow_eq : (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) =
      (q : ℝ)⁻¹ ^ (ν k) * (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le,
      Real.rpow_natCast, inv_pow, neg_mul]
  have hle_part : (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β ≤
      ((ν k)! : ℝ)⁻¹ :=
    ((mul_le_mul_of_nonneg_right (rpow_neg_mul_choose_bounds q (ν k) hβ).2
      (meanCanonicalPartition_nonneg _ _ _)).trans_eq (one_mul _)).trans
      (meanCanonicalPartition_le_inv_factorial μ (ν k) hβ)
  calc
    ((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β) *
        |u| ^ (ν k)
        = ((q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β) *
          ((q : ℝ)⁻¹ ^ (ν k) * |u| ^ (ν k)) := by rw [hrpow_eq]; ring
    _ ≤ ((ν k)! : ℝ)⁻¹ * ((q : ℝ)⁻¹ ^ (ν k) * |u| ^ (ν k)) :=
      mul_le_mul_of_nonneg_right hle_part (by positivity)
    _ = ((ν k)! : ℝ)⁻¹ * (|u| / q) ^ (ν k) := by rw [div_eq_mul_inv, mul_pow]; ring

/-- **Theorem `thm:1` (tsum form, `randomtree.tex:454`)**:
$\overline Z(\beta, t) = \sum_{q=0}^\infty p_q \overline F_q(\beta, t / q)^q$. -/
theorem meanGrandCanonicalPartition_eq_tsum_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanGrandCanonicalPartition μ β t = ∑' q : ℕ, μ.real {q} * (meanFq μ q β (t / q)) ^ q := by
  let g : ℕ → ℕ → ℝ := fun N q ↦
    μ.real {q} * t ^ N * ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
      (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β
  have h0r : μ.real {0} = 0 := by simp [Measure.real, h0]
  have hs_bound : Summable fun p : ℕ × ℕ ↦ (|t| ^ p.1 / (p.1 ! : ℝ)) * μ.real {p.2} :=
    (Real.summable_pow_div_factorial |t|).mul_of_nonneg
      (tsum_measureReal_singleton_and_summable μ).1
      (fun _ ↦ by positivity) (fun _ ↦ measureReal_nonneg)
  have hg_norm : ∀ p : ℕ × ℕ, ‖g p.1 p.2‖ ≤ (|t| ^ p.1 / (p.1 ! : ℝ)) * μ.real {p.2} := by
    rintro ⟨N, q⟩
    dsimp only [g]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [h0r]
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hsum_nn : 0 ≤ ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β :=
      Finset.sum_nonneg fun ν _ ↦ Finset.prod_nonneg fun k _ ↦ mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg hsum_nn, mul_assoc, mul_comm (|t| ^ N), mul_comm (μ.real {q})]
    exact mul_le_mul_of_nonneg_right (sum_compositions_mean_le μ hq1 N hβ t) measureReal_nonneg
  have hs_g : Summable (Function.uncurry g) := hs_bound.of_norm_bounded hg_norm
  have hcomm : ∑' N : ℕ, ∑' q : ℕ, g N q = ∑' q : ℕ, ∑' N : ℕ, g N q := hs_g.tsum_comm.symm
  have hlhs : ∑' N : ℕ, ∑' q : ℕ, g N q = meanGrandCanonicalPartition μ β t := by
    rw [meanGrandCanonicalPartition_eq_tsum]
    refine tsum_congr fun N ↦ ?_
    have hN := meanCanonicalPartition_eq_tsum_compositions μ h0 hp1 N hβ
    have hsum_N : Summable fun q : ℕ ↦ μ.real {q} * ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β := by
      refine (tsum_measureReal_singleton_and_summable μ).1.mul_left 1 |>.of_norm_bounded
        fun q ↦ ?_
      rw [one_mul]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [h0r]
      have hsum_le : ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
            (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β ≤
          1 := by
        have hle := sum_compositions_mean_le μ (Nat.pos_of_ne_zero hq0) N hβ 1
        simp only [abs_one, one_pow, mul_one, one_div] at hle
        exact hle.trans (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos N))
      have hnn : 0 ≤ ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
          (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β :=
        Finset.sum_nonneg fun ν _ ↦ Finset.prod_nonneg fun k _ ↦ mul_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _)
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right measureReal_nonneg hsum_le
    have hg_eq : ∀ q : ℕ, g N q = t ^ N * (μ.real {q} * ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          meanCanonicalPartition μ (ν k) β) := fun q ↦ by
      dsimp only [g]; ring
    simp_rw [hg_eq]
    rw [hsum_N.tsum_mul_left, ← hN, mul_comm]
  have hrhs : ∑' q : ℕ, ∑' N : ℕ, g N q = ∑' q : ℕ, μ.real {q} * (meanFq μ q β (t / q)) ^ q := by
    refine tsum_congr fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [g, h0r]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
    let f : ℕ → ℝ := fun n ↦
      meanCanonicalPartition μ n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) * (t / q) ^ n
    have hpow_tsum := (tsum_coeff_pow_eq_tsum_pow f (summable_norm_meanFq μ q hβ (t / q)) q).2
    have hinner : ∀ N : ℕ, g N q = μ.real {q} * PowerSeries.coeff N ((PowerSeries.mk f) ^ q) := by
      intro N
      rw [coeff_mk_pow_eq_sum_compositions]
      dsimp only [g, f]
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hsum : ∑ k : Fin q, ν k = N := mem_compositions.mp hν
      rw [← hsum, pow_sum_fin, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le,
        Real.rpow_natCast, div_eq_mul_inv, mul_pow]
      ring
    simp_rw [hinner]
    rw [tsum_mul_left, hpow_tsum, meanFq_def]
  exact hlhs.symm.trans (hcomm.trans hrhs)

/-- **Theorem `thm:1` (expectation form, `randomtree.tex:454`)**:
$\overline Z(\beta, t) = \mathbb{E}[\overline F_Q(\beta, t / Q)^Q]$. -/
theorem meanGrandCanonicalPartition_eq_integral_gw_law (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanGrandCanonicalPartition μ β t = ∫ q : ℕ, (meanFq μ q β (t / q)) ^ q ∂μ := by
  have hint : Integrable (fun q : ℕ ↦ (meanFq μ q β (t / q)) ^ q) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp |t|)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact abs_meanFq_div_pow_le_exp μ q hβ t)
  rw [integral_countable hint]
  simpa [smul_eq_mul] using meanGrandCanonicalPartition_eq_tsum_pow μ h0 hp1 hβ t

private lemma measureReal_gt_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0) :
    μ.real {q : ℕ | 1 < q} = 1 - μ.real {1} := by
  let s : Set ℕ := {q : ℕ | 1 < q}
  have huniv : ({0} : Set ℕ) ∪ {1} ∪ s = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true, s]; omega
  have hd01 : Disjoint ({0} : Set ℕ) {1} := by simp
  have hd01s : Disjoint (({0} : Set ℕ) ∪ {1}) s := by
    rw [Set.disjoint_left]; rintro q (rfl | rfl) hq <;> simp [s] at hq
  have hadd : μ {0} + μ {1} + μ s = 1 := by
    rw [← measure_union hd01 (measurableSet_singleton 1),
      ← measure_union hd01s MeasurableSet.of_discrete, huniv, measure_univ]
  rw [h0, zero_add] at hadd
  have hr : μ.real {1} + μ.real s = 1 := by
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top μ {1}) (measure_ne_top μ s)] using
      congrArg ENNReal.toReal hadd
  linarith

private lemma one_sub_measureReal_one_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp1 : μ {1} ≠ 1) : 0 < 1 - μ.real {1} := by
  have hp1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  linarith

private lemma cond_integral_gt_one_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ q : ℕ, |f q| ≤ C) :
    ∫ q : ℕ, f q ∂(μ[|{q : ℕ | 1 < q}]) =
      (1 - μ.real {1})⁻¹ * ∑' q : ℕ, (if 1 < q then μ.real {q} * f q else 0) := by
  let s : Set ℕ := {q : ℕ | 1 < q}
  have hs_real : μ.real s = 1 - μ.real {1} := measureReal_gt_one μ h0
  have hint_ind : Integrable (s.indicator f) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs]
        by_cases hq : q ∈ s
        · rw [Set.indicator_of_mem hq]; exact (hf q).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hq, abs_zero]; exact le_max_right _ _)
  change ∫ q : ℕ, f q ∂(μ[|s]) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hs_real,
    smul_eq_mul, ← integral_indicator MeasurableSet.of_discrete, integral_countable hint_ind]
  congr 1
  refine tsum_congr fun q ↦ ?_
  by_cases hq : 1 < q
  · have hqs : q ∈ s := hq
    simp [hqs, hq, smul_eq_mul]
  · have hqs : q ∉ s := hq
    simp [hqs, hq]

/-- **Theorem `thm:1` (conditioned tsum form, `randomtree.tex:455`)**:
$\overline Z(\beta, t) = (1 - p_1)^{-1} \sum_{q > 1} p_q \overline F_q(\beta, t / q)^q$. -/
theorem meanGrandCanonicalPartition_eq_cond_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanGrandCanonicalPartition μ β t =
      (1 - μ.real {1})⁻¹ *
        ∑' q : ℕ, (if 1 < q then μ.real {q} * (meanFq μ q β (t / q)) ^ q else 0) := by
  let a : ℕ → ℝ := fun q ↦ μ.real {q} * (meanFq μ q β (t / q)) ^ q
  have hs_norm : Summable fun q : ℕ ↦ ‖a q‖ := by
    refine (tsum_measureReal_singleton_and_summable μ).1.mul_right (Real.exp |t|) |>.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun q ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_meanFq_div_pow_le_exp μ q hβ t) measureReal_nonneg
  have hs : Summable a := hs_norm.of_norm
  have hsum_gt : (∑' q : ℕ, if 1 < q then a q else 0) = ∑' k : ℕ, a (k + 2) := by
    have hs_if : Summable fun q : ℕ ↦ if 1 < q then a q else 0 := by
      refine hs_norm.of_norm_bounded fun q ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg (a q)
    rw [hs_if.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_if).tsum_eq_zero_add]
    simp [add_assoc]
  have hsp : ∑' q : ℕ, a q = a 0 + a 1 + ∑' k : ℕ, a (k + 2) := by
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    simp [add_assoc, Nat.add_comm 1]
  have ha0 : a 0 = 0 := by simp [a, Measure.real, h0]
  have ha1 : a 1 = μ.real {1} * meanGrandCanonicalPartition μ β t := by simp [a]
  have hmain := meanGrandCanonicalPartition_eq_tsum_pow μ h0 hp1 hβ t
  change meanGrandCanonicalPartition μ β t = ∑' q : ℕ, a q at hmain
  rw [hsp, ha0, zero_add, ha1, ← hsum_gt] at hmain
  have hne : 1 - μ.real {1} ≠ 0 := (one_sub_measureReal_one_pos μ hp1).ne'
  have hdiff : (1 - μ.real {1}) * meanGrandCanonicalPartition μ β t =
      ∑' q : ℕ, (if 1 < q then a q else 0) := by linarith
  rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Theorem `thm:1` (conditioned expectation form, `randomtree.tex:455`)**:
$\overline Z(\beta, t) = \mathbb{E}[\overline F_Q(\beta, t / Q)^Q \mid Q > 1]$. -/
theorem meanGrandCanonicalPartition_eq_cond_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    meanGrandCanonicalPartition μ β t =
      ∫ q : ℕ, (meanFq μ q β (t / q)) ^ q ∂(μ[|{q : ℕ | 1 < q}]) := by
  rw [meanGrandCanonicalPartition_eq_cond_tsum μ h0 hp1 hβ t]
  exact (cond_integral_gt_one_eq_tsum μ h0 (fun q ↦ (meanFq μ q β (t / q)) ^ q)
    (Real.exp |t|) (fun q ↦ abs_meanFq_div_pow_le_exp μ q hβ t)).symm

end TheoremOne

/-! ### 3. Exact specialization at $\beta = 0$ -/

section BetaZeroExample

/-- At $\beta = 0$, $\overline F_q(0, t) = e^t$ (`randomtree.tex:468`). -/
theorem meanFq_beta_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (q : ℕ) (t : ℝ) :
    meanFq μ q 0 t = Real.exp t := by
  rw [meanFq_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun N ↦ ?_
  rw [meanCanonicalPartition_beta_zero μ h0 N, neg_zero, zero_mul, Real.rpow_zero, mul_one,
    mul_comm, div_eq_mul_inv]

/-- At $\beta = 0$, $\overline Z(0, t) = e^t$ (`randomtree.tex:470`). -/
theorem meanGrandCanonicalPartition_beta_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (t : ℝ) :
    meanGrandCanonicalPartition μ 0 t = Real.exp t := by
  rw [meanGrandCanonicalPartition_def, meanFq_beta_zero μ h0 1 t]

/-- Explicit verification $\sum_q p_q (e^{t/q})^q = e^t$ (`randomtree.tex:470`). -/
theorem tsum_prob_exp_div_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (t : ℝ) :
    ∑' q : ℕ, μ.real {q} * (Real.exp (t / q)) ^ q = Real.exp t := by
  have hterm : ∀ q : ℕ, μ.real {q} * (Real.exp (t / q)) ^ q = μ.real {q} * Real.exp t := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [Measure.real, h0]
    · have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hq_ne]
  simp_rw [hterm]
  rw [tsum_mul_right, (tsum_measureReal_singleton_and_summable μ).2, one_mul]

end BetaZeroExample

/-! ### 4. Asymptotic limits as $\beta \to +\infty$ -/

section BetaToInfty

private lemma tendsto_rpow_neg_atTop_of_one_lt {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun β : ℝ ↦ (q : ℝ) ^ (-β)) atTop (𝓝 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hbot : Tendsto (fun β : ℝ ↦ Real.log (q : ℝ) * (-β)) atTop atBot := by
    have ht : Tendsto (fun β : ℝ ↦ -(Real.log (q : ℝ) * β)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlog)
    simpa [mul_neg] using ht
  have hexp := Real.tendsto_exp_atBot.comp hbot
  exact hexp.congr fun β ↦ (Real.rpow_def_of_pos hq_pos (-β)).symm

private lemma tendsto_canonicalTsum_atTop (Z : ℕ → ℝ → ℝ)
    (hZ0 : ∀ β : ℝ, Z 0 β = 1) (hZ1 : ∀ β : ℝ, Z 1 β = 1)
    (hZnn : ∀ N β, 0 ≤ Z N β) (hZle : ∀ N {β : ℝ}, 0 ≤ β → Z N β ≤ (N ! : ℝ)⁻¹)
    {q : ℕ} (hq : 2 ≤ q) (u : ℝ) :
    Tendsto (fun β : ℝ ↦ ∑' N : ℕ, Z N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * u ^ N)
      atTop (𝓝 (1 + u)) := by
  let f : ℝ → ℕ → ℝ := fun β N ↦ Z N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) * u ^ N
  let g : ℕ → ℝ := fun N ↦ if N = 0 then 1 else if N = 1 then u else 0
  let bound : ℕ → ℝ := fun N ↦ |u| ^ N / (N ! : ℝ)
  have hsum_bound : Summable bound := Real.summable_pow_div_factorial |u|
  have hbound : ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, ‖f β N‖ ≤ bound N := by
    refine eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ N ↦ ?_
    have hq_b := rpow_neg_mul_choose_bounds q N hβ
    have h1 : Z N β * (q : ℝ) ^ (-β * (N.choose 2 : ℝ)) ≤ (N ! : ℝ)⁻¹ :=
      (mul_le_of_le_one_right (hZnn N β) hq_b.2).trans (hZle N hβ)
    dsimp only [f, bound]
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (hZnn N β),
      Real.norm_of_nonneg hq_b.1, Real.norm_eq_abs, div_eq_mul_inv, mul_comm (|u| ^ N)]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg u) N)
  have hlim : ∀ N : ℕ, Tendsto (fun β ↦ f β N) atTop (𝓝 (g N)) := by
    intro N
    rcases N with _ | _ | N
    · have h0_eq : ∀ β : ℝ, f β 0 = g 0 := fun β ↦ by simp [f, g, hZ0]
      simp_rw [h0_eq]
      exact tendsto_const_nhds
    · have h1_eq : ∀ β : ℝ, f β (0 + 1) = g (0 + 1) := fun β ↦ by simp [f, g, hZ1]
      simp_rw [h1_eq]
      exact tendsto_const_nhds
    · have hchoose : 1 ≤ (N + 2).choose 2 := Nat.choose_pos (by omega)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hupper : Tendsto (fun β : ℝ ↦ (q : ℝ) ^ (-β) * (|u| ^ (N + 2) / ((N + 2)! : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop_of_one_lt hq).mul_const
          (|u| ^ (N + 2) / ((N + 2)! : ℝ))
      have h_le : ∀ᶠ β : ℝ in atTop,
          ‖f β (N + 2)‖ ≤ (q : ℝ) ^ (-β) * (|u| ^ (N + 2) / ((N + 2)! : ℝ)) := by
        refine eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ ↦ ?_
        have hq_b := rpow_neg_mul_choose_bounds q (N + 2) hβ
        have hexp : -β * ((N + 2).choose 2 : ℝ) ≤ -β := by
          have hc : (1 : ℝ) ≤ ((N + 2).choose 2 : ℝ) := by exact_mod_cast hchoose
          nlinarith
        have hrpow : (q : ℝ) ^ (-β * ((N + 2).choose 2 : ℝ)) ≤ (q : ℝ) ^ (-β) :=
          Real.rpow_le_rpow_of_exponent_le hq1 hexp
        dsimp only [f]
        rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (hZnn (N + 2) β),
          Real.norm_of_nonneg hq_b.1, Real.norm_eq_abs]
        calc
          Z (N + 2) β * (q : ℝ) ^ (-β * ((N + 2).choose 2 : ℝ)) * |u| ^ (N + 2)
              ≤ (((N + 2)! : ℝ)⁻¹ * (q : ℝ) ^ (-β)) * |u| ^ (N + 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hZle (N + 2) hβ) hrpow hq_b.1 (by positivity))
              (pow_nonneg (abs_nonneg u) (N + 2))
          _ = (q : ℝ) ^ (-β) * (|u| ^ (N + 2) / ((N + 2)! : ℝ)) := by
            rw [div_eq_mul_inv]; ring
      have hg0 : g (N + 2) = 0 := by simp [g]
      rw [hg0]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun _ ↦ norm_nonneg _) h_le)
  have hg_sum : ∑' N : ℕ, g N = 1 + u := by
    rw [tsum_eq_sum (s := {0, 1}) fun N hN ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hN
      simp [g, hN.1, hN.2]]
    rw [Finset.sum_pair (by decide)]
    simp [g]
  rw [← hg_sum]
  exact tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound

/-- For $q \ge 2$, $\lim_{\beta \to +\infty} \overline F_q(\beta, t / q) = 1 + t / q$
(`randomtree.tex:486`). -/
theorem tendsto_meanFq_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    Tendsto (fun β : ℝ ↦ meanFq μ q β (t / q)) atTop (𝓝 (1 + t / q)) := by
  simp_rw [meanFq_def]
  exact tendsto_canonicalTsum_atTop (fun N β ↦ meanCanonicalPartition μ N β)
    (meanCanonicalPartition_zero μ h0) (meanCanonicalPartition_one μ h0)
    (meanCanonicalPartition_nonneg μ) (fun N _ hβ ↦ meanCanonicalPartition_le_inv_factorial μ N hβ)
    hq (t / q)

private lemma abs_one_add_div_pow_le_exp (q : ℕ) (t : ℝ) :
    |(1 + t / q) ^ q| ≤ Real.exp |t| := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have h1 : |1 + t / q| ≤ Real.exp (|t| / q) := by
    calc
      |1 + t / q| ≤ |1| + |t / q| := abs_add_le 1 (t / q)
      _ = |t| / q + 1 := by rw [abs_one, abs_div, Nat.abs_cast, add_comm]
      _ ≤ Real.exp (|t| / q) := Real.add_one_le_exp _
  rw [abs_pow]
  calc
    |1 + t / q| ^ q ≤ (Real.exp (|t| / q)) ^ q := pow_le_pow_left₀ (abs_nonneg _) h1 q
    _ = Real.exp ((q : ℝ) * (|t| / q)) := (Real.exp_nat_mul _ q).symm
    _ = Real.exp |t| := by rw [mul_div_cancel₀ _ hq_pos.ne']

/-- **$\beta \to +\infty$ limit, tsum form (`randomtree.tex:490`)**:
$\lim_{\beta \to +\infty} \overline Z(\beta, t) =
(1 - p_1)^{-1} \sum_{q > 1} p_q (1 + t / q)^q$. -/
theorem tendsto_meanGrandCanonicalPartition_atTop_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (t : ℝ) :
    Tendsto (fun β : ℝ ↦ meanGrandCanonicalPartition μ β t) atTop
      (𝓝 ((1 - μ.real {1})⁻¹ *
        ∑' q : ℕ, (if 1 < q then μ.real {q} * (1 + t / q) ^ q else 0))) := by
  let f : ℝ → ℕ → ℝ := fun β q ↦
    if 1 < q then μ.real {q} * (meanFq μ q β (t / q)) ^ q else 0
  let g : ℕ → ℝ := fun q ↦ if 1 < q then μ.real {q} * (1 + t / q) ^ q else 0
  let bound : ℕ → ℝ := fun q ↦ μ.real {q} * Real.exp |t|
  have hsum_bound : Summable bound :=
    (tsum_measureReal_singleton_and_summable μ).1.mul_right (Real.exp |t|)
  have hbound : ∀ᶠ β : ℝ in atTop, ∀ q : ℕ, ‖f β q‖ ≤ bound q := by
    refine eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ q ↦ ?_
    dsimp only [f, bound]
    split_ifs
    · rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_meanFq_div_pow_le_exp μ q hβ t) measureReal_nonneg
    · rw [norm_zero]
      exact mul_nonneg measureReal_nonneg (Real.exp_nonneg _)
  have hlim : ∀ q : ℕ, Tendsto (fun β ↦ f β q) atTop (𝓝 (g q)) := fun q ↦ by
    dsimp only [f, g]
    split_ifs with hq
    · exact tendsto_const_nhds.mul ((tendsto_meanFq_atTop μ h0 hq t).pow q)
    · exact tendsto_const_nhds
  have htsum : Tendsto (fun β : ℝ ↦ ∑' q : ℕ, f β q) atTop (𝓝 (∑' q : ℕ, g q)) :=
    tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound
  refine (tendsto_const_nhds.mul htsum).congr' ?_
  refine eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ ↦ ?_
  exact (meanGrandCanonicalPartition_eq_cond_tsum μ h0 hp1 hβ t).symm

/-- **$\beta \to +\infty$ limit, conditional expectation form (`randomtree.tex:490`)**:
$\lim_{\beta \to +\infty} \overline Z(\beta, t) =
\mathbb{E}[(1 + t / Q)^Q \mid Q > 1]$. -/
theorem tendsto_meanGrandCanonicalPartition_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (t : ℝ) :
    Tendsto (fun β : ℝ ↦ meanGrandCanonicalPartition μ β t) atTop
      (𝓝 (∫ q : ℕ, (1 + t / q) ^ q ∂(μ[|{q : ℕ | 1 < q}]))) := by
  rw [cond_integral_gt_one_eq_tsum μ h0 (fun q ↦ (1 + t / q) ^ q) (Real.exp |t|)
    (fun q ↦ abs_one_add_div_pow_le_exp q t)]
  exact tendsto_meanGrandCanonicalPartition_atTop_tsum μ h0 hp1 t

/-- Regular $q$-ary grand canonical limit (`randomtree.tex:494–496`):
for $q \ge 2$, $\lim_{\beta \to +\infty} Z_q(t, \beta) = (1 + t / q)^q$. -/
theorem tendsto_regGrandCanonicalPartition_atTop (q : ℕ) (hq : 2 ≤ q) (t : ℝ) :
    Tendsto (fun β : ℝ ↦ regGrandCanonicalPartition q (by omega) t β) atTop
      (𝓝 ((1 + t / q) ^ q)) := by
  have hfq : Tendsto (fun β : ℝ ↦ regFqReal q (by omega) β (t / q)) atTop (𝓝 (1 + t / q)) := by
    simp_rw [regFqReal_def]
    exact tendsto_canonicalTsum_atTop (fun N β ↦ regCanonicalPartition q (by omega) N β)
      (regCanonicalPartition_zero q (by omega)) (regCanonicalPartition_one q (by omega))
      (regCanonicalPartition_nonneg q (by omega))
      (fun N _ hβ ↦ regCanonicalPartition_le_inv_factorial q (by omega) N hβ) hq (t / q)
  refine (hfq.pow q).congr' ?_
  refine eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ ↦ ?_
  exact (regGrandCanonicalPartition_eq_pow q (by omega) t hβ).symm

/-- Two-point specialization (`randomtree.tex:492–496`): when $\mathbb{P}(Q = 1) = 1 - p$ and
$\mathbb{P}(Q = q) = p$ ($q \ge 2$, $0 < p \le 1$),
$\lim_{\beta \to +\infty} \overline Z(\beta, t) = (1 + t / q)^q$. -/
theorem tendsto_meanGrandCanonicalPartition_twoPoint_atTop (q : ℕ) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    let μ : Measure ℕ :=
      ENNReal.ofReal (1 - p) • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac q
    Tendsto (fun β : ℝ ↦ meanGrandCanonicalPartition μ β t) atTop (𝓝 ((1 + t / q) ^ q)) := by
  intro μ
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add h1p hp0.le]
    simp⟩
  have h0 : μ {0} = 0 := by
    have h0q : (0 : ℕ) ≠ q := by omega
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _), h0q]
  have hq1 : (1 : ℕ) ≠ q := by omega
  have hmu1 : μ {1} = ENNReal.ofReal (1 - p) := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _), hq1]
  have hp1_ne : μ {1} ≠ 1 := by
    rw [hmu1]
    intro heq
    have h1 := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal h1p, ENNReal.toReal_one] at h1
    linarith
  have hlim := tendsto_meanGrandCanonicalPartition_atTop_tsum μ h0 hp1_ne t
  have hr1 : μ.real {1} = 1 - p := by
    rw [Measure.real, hmu1, ENNReal.toReal_ofReal h1p]
  have hrq : μ.real {q} = p := by
    rw [Measure.real]
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _), hq1.symm, hp0.le]
  have hsum : (∑' k : ℕ, if 1 < k then μ.real {k} * (1 + t / k) ^ k else 0) =
      p * (1 + t / q) ^ q := by
    rw [tsum_eq_single q]
    · have h1q : 1 < q := by omega
      simp [h1q, hrq]
    · intro k hkq
      have hk_zero : μ.real {k} = 0 ∨ ¬ (1 < k) := by
        by_cases hk1 : k = 1
        · subst hk1; exact Or.inr (by decide)
        · left
          rw [Measure.real]
          have h1k : k ≠ 1 := hk1
          simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _), h1k, hkq]
      rcases hk_zero with hz | hk_le
      · split_ifs <;> simp [hz]
      · simp [hk_le]
  rw [hsum, hr1, show 1 - (1 - p) = p by ring, inv_mul_cancel_left₀ hp0.ne'] at hlim
  exact hlim

end BetaToInfty

end Papers.arxiv_2407_06433
