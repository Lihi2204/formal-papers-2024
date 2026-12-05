module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.StrongConvexRecurrence

import Papers.arxiv_2401_10616.ProximalDescent
import Papers.arxiv_2401_10616.StochasticReformulation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

/-!
# Strong-Convexity Ergodic Convergence Rates and Mini-Batch Specializations (Theorem 4.6)

Faithful formalization of Theorem 4.6, its general-`q ≥ 1` Hölderian repair, and the Section 4.2
mini-batch specializations of *Mini-batch stochastic subgradient for functional constrained
optimization* (`arXiv:2401.10616v1`, lines 692–761) under standard Lean axioms.

## Main declarations

- `strongErgodicWeightSum_ge`, `strongFeasAvg_mem`: cubic lower bound on
  `S_k = ∑_{t = k_0 + 1}^k (t + 1)^2` and feasibility of `strongFeasAvg`.
- `strong_convex_convergence` (Theorem 4.6, `q = 1`): explicit `O(1 / (k + 1))` optimality-distance
  and `O(1 / (k + 1)^2)` squared feasibility-violation bounds for `strongErgodicAvg`.
- `strong_convex_convergence_holderian`: general-`q ≥ 1` Hölderian convergence rates via Young's
  inequality with conjugate exponents `(2q, 2q / (2q - 1))`, yielding optimality rate
  `O((k + 1)^(-1 / (2q - 1)))` and feasibility rate `O((k + 1)^(-2 / (2q - 1)))`.
- `constrStepsizeConst_one`, `strong_convex_minibatch_specialization`,
  `strong_convex_minibatch_large_c`: `β = 1` specialization for uniform partition and
  `(τ₁, τ₂)`-nice mini-batch samplings, together with the single-term pure-product dominant-constant
  bound under `1 ≤ cbar * m * B_h_max^2 / τ₂`.

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4.2, lines 692–761
  (Theorem 4.6, and mini-batch rate specializations).

## Formalization Notes

- Theorem 4.6's `(k + 1)^(-1)` and `(k + 1)^(-2 / q)` scaling holds at `q = 1`
  (`strong_convex_convergence`); for general `q ≥ 1`, balancing the `O(1 / (k + 1))` gradient-lag
  cross-term against `C dist^{2q}(x_k, X)` yields the sharp `O((k + 1)^(-1 / (2q - 1)))` and
  `O((k + 1)^(-2 / (2q - 1)))` rates proved in `strong_convex_convergence_holderian`. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

public section

/-! ### 1. Averaging Weight Bounds and Jensen Helper -/

private lemma rpow_integral_le {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω}
    [IsProbabilityMeasure M] {φ : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hnn : ∀ ω, 0 ≤ φ ω)
    (hφ : Integrable φ M) (hφp : Integrable (fun ω ↦ (φ ω) ^ p) M) :
    (∫ ω, φ ω ∂M) ^ p ≤ ∫ ω, (φ ω) ^ p ∂M :=
  ConvexOn.map_integral_le (convexOn_rpow hp)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    isClosed_Ici (Filter.Eventually.of_forall hnn) hφ hφp

private lemma telescope_Icc {a b c : ℕ → ℝ} {k₀ : ℕ}
    (hstep : ∀ t : ℕ, k₀ < t → a t + b t ≤ a (t - 1) + c t) :
    ∀ n : ℕ, k₀ ≤ n →
      a n + ∑ t ∈ Finset.Icc (k₀ + 1) n, b t ≤ a k₀ + ∑ t ∈ Finset.Icc (k₀ + 1) n, c t := by
  intro n; induction n with
  | zero => intro h0; rcases Nat.eq_zero_of_le_zero h0 with rfl; simp
  | succ n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · have hIcc : Finset.Icc (k₀ + 1) (n + 1) = insert (n + 1) (Finset.Icc (k₀ + 1) n) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc (k₀ + 1) n := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hs := hstep (n + 1) (by omega); simp only [Nat.add_sub_cancel] at hs
      linarith [ih (by omega)]

/-- Exact cubic lower bound on the strong-convexity ergodic weight sum
`S_k = ∑_{t = k₀ + 1}^k (t + 1)^2`: `((k - k₀) * (k + 1)^2) / 3 ≤ S_k` and `0 < S_k` for
`k > k₀`. -/
theorem strongErgodicWeightSum_ge {k₀ k : ℕ} (hk : k₀ < k) :
    0 < strongErgodicWeightSum k₀ k ∧
      (((k : ℝ) - (k₀ : ℝ)) * ((k : ℝ) + 1) ^ 2) / 3 ≤ strongErgodicWeightSum k₀ k := by
  have hpos : 0 < strongErgodicWeightSum k₀ k := by
    rw [strongErgodicWeightSum_def]
    exact Finset.sum_pos (fun _ _ ↦ by positivity) ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩
  refine ⟨hpos, ?_⟩
  have h3S : ∀ n : ℕ, ((n : ℝ) - (k₀ : ℝ)) * ((n : ℝ) + 1) ^ 2 ≤
      3 * strongErgodicWeightSum k₀ n := by
    intro n; induction n with
    | zero => rw [strongErgodicWeightSum_def]; simp
    | succ n ih =>
      by_cases hn : k₀ ≤ n
      · have hIcc : Finset.Icc (k₀ + 1) (n + 1) = insert (n + 1) (Finset.Icc (k₀ + 1) n) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [strongErgodicWeightSum_def, hIcc, Finset.sum_insert (by simp),
          ← strongErgodicWeightSum_def]
        have hkn : (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith [ih]
      · have hkn : ((n + 1 : ℕ) : ℝ) - (k₀ : ℝ) ≤ 0 := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k₀)
          linarith
        have hnn : 0 ≤ strongErgodicWeightSum k₀ (n + 1) := by
          rw [strongErgodicWeightSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) + 1)]
  linarith [h3S k]

/-- For nonempty closed convex `X` and `k > k₀`, `strongFeasAvg X k₀ x k ∈ X`. -/
theorem strongFeasAvg_mem {n : ℕ} {X : Set (Vec n)}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {k₀ k : ℕ} (hk : k₀ < k) (x : ℕ → Vec n) : strongFeasAvg X k₀ x k ∈ X := by
  have hS_pos := (strongErgodicWeightSum_ge hk).1
  rw [strongFeasAvg_def, Finset.smul_sum]
  have hsum1 :
      ∑ t ∈ Finset.Icc (k₀ + 1) k, (strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2 = 1 := by
    rw [← Finset.mul_sum, ← strongErgodicWeightSum_def, inv_mul_cancel₀ hS_pos.ne']
  simpa only [mul_smul] using hconv.sum_mem (t := Finset.Icc (k₀ + 1) k)
    (w := fun t ↦ (strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2)
    (z := fun t ↦ Optimization.metricProj X (x t))
    (fun _ _ ↦ by positivity) hsum1 (fun _ _ ↦ Optimization.metricProj_mem hne hclosed hconv _)

private lemma ergodic_jensen_aux {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ) (α : ℕ → ℝ) (β : ℝ)
    (x₀ : Vec n) {xStar : Vec n} (hxStar : xStar ∈ feasibleSet Y h) {k₀ k : ℕ} (hk : k₀ < k)
    {p : ℝ} (hp : 1 ≤ p) :
    let X := feasibleSet Y h; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
    ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤ (strongErgodicWeightSum k₀ k)⁻¹ *
        ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M ∧
      ∫ ω, (Metric.infDist (xHat ω) X) ^ p ∂M ≤ (strongErgodicWeightSum k₀ k)⁻¹ *
        ∑ t ∈ Finset.Icc (k₀ + 1) k,
          ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ p ∂M := by
  intro X M x xHat
  have hS_pos := (strongErgodicWeightSum_ge hk).1
  have hX_closed := isClosed_feasibleSet hY_closed hh
  have hX_conv := convex_feasibleSet hY_conv hh
  have hconv_pow : ∀ r : ℝ, 1 ≤ r → ConvexOn ℝ Set.univ (fun z : Vec n ↦ ‖z‖ ^ r) :=
    fun r hr ↦ ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ by
      have h1 : ‖a • u + b • w‖ ≤ a * ‖u‖ + b * ‖w‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)).trans
        (@(convexOn_rpow hr).2 ‖u‖ (norm_nonneg _) ‖w‖ (norm_nonneg _) a b ha hb hab)⟩
  have hsum1 : ∑ t ∈ Finset.Icc (k₀ + 1) k,
      (strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2 = 1 := by
    rw [← Finset.mul_sum, ← strongErgodicWeightSum_def, inv_mul_cancel₀ hS_pos.ne']
  have hcongr_hat : ∀ ω ω', (∀ j < k + 1, ω j = ω' j) → xHat ω = xHat ω' := fun ω ω' hω ↦ by
    dsimp only [xHat]; rw [strongErgodicAvg_def, strongErgodicAvg_def]; congr 1
    exact Finset.sum_congr rfl fun t ht ↦ by
      dsimp only [x]
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun j hj ↦
        hω j (Nat.lt_succ_of_le (le_trans hj.le (Finset.mem_Icc.mp ht).2))]
  have hint_x : ∀ t ∈ Finset.Icc (k₀ + 1) k,
      Integrable (fun ω ↦ ((t : ℝ) + 1) ^ 2 * ‖x ω t - xStar‖ ^ 2) M := fun t ht ↦
    (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun _ _ hω ↦ by
      dsimp only [x]
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun j hj ↦
        hω j (Nat.lt_succ_of_le (le_trans hj.le (Finset.mem_Icc.mp ht).2))]).const_mul _
  have hint_d : ∀ t ∈ Finset.Icc (k₀ + 1) k,
      Integrable (fun ω ↦ ((t : ℝ) + 1) ^ 2 * (Metric.infDist (x ω t) X) ^ p) M := fun t ht ↦
    (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun _ _ hω ↦ by
      dsimp only [x]
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun j hj ↦
        hω j (Nat.lt_succ_of_le (le_trans hj.le (Finset.mem_Icc.mp ht).2))]).const_mul _
  constructor
  · have hpt : ∀ ω, ‖xHat ω - xStar‖ ^ 2 ≤ (strongErgodicWeightSum k₀ k)⁻¹ *
        ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 * ‖x ω t - xStar‖ ^ 2 := fun ω ↦ by
      have hdiff : xHat ω - xStar = ∑ t ∈ Finset.Icc (k₀ + 1) k,
          ((strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2) • (x ω t - xStar) := by
        symm; dsimp only [xHat]; rw [strongErgodicAvg_def, Finset.smul_sum]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
        simp_rw [mul_smul]
      have hmap := (hconv_pow 2 (by norm_num)).map_sum_le (t := Finset.Icc (k₀ + 1) k)
        (w := fun t ↦ (strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2)
        (p := fun t ↦ x ω t - xStar) (fun _ _ ↦ by positivity) hsum1 (fun _ _ ↦ trivial)
      simpa only [← hdiff, Real.rpow_two, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using hmap
    have hi := integral_mono (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun ω ω' hω ↦ by
      rw [hcongr_hat ω ω' hω]) ((integrable_finsetSum _ hint_x).const_mul _) hpt
    rw [integral_const_mul, integral_finsetSum _ hint_x] at hi
    simpa only [integral_const_mul] using hi
  · have hpt : ∀ ω, (Metric.infDist (xHat ω) X) ^ p ≤ (strongErgodicWeightSum k₀ k)⁻¹ *
        ∑ t ∈ Finset.Icc (k₀ + 1) k,
          ((t : ℝ) + 1) ^ 2 * (Metric.infDist (x ω t) X) ^ p := fun ω ↦ by
      have hwX := strongFeasAvg_mem ⟨xStar, hxStar⟩ hX_closed hX_conv hk (x ω)
      have hle : (Metric.infDist (xHat ω) X) ^ p ≤ ‖xHat ω - strongFeasAvg X k₀ (x ω) k‖ ^ p :=
        Real.rpow_le_rpow Metric.infDist_nonneg
          (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hwX) (by linarith)
      have hdiff : xHat ω - strongFeasAvg X k₀ (x ω) k = ∑ t ∈ Finset.Icc (k₀ + 1) k,
          ((strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2) •
            (x ω t - Optimization.metricProj X (x ω t)) := by
        dsimp only [xHat]; rw [strongErgodicAvg_def, strongFeasAvg_def, Finset.smul_sum,
          Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul, smul_sub, smul_sub]
      have hmap := (hconv_pow p hp).map_sum_le (t := Finset.Icc (k₀ + 1) k)
        (w := fun t ↦ (strongErgodicWeightSum k₀ k)⁻¹ * ((t : ℝ) + 1) ^ 2)
        (p := fun t ↦ x ω t - Optimization.metricProj X (x ω t))
        (fun _ _ ↦ by positivity) hsum1 (fun _ _ ↦ trivial)
      simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hmap
      have hrw : ∀ t, ‖x ω t - Optimization.metricProj X (x ω t)‖ = Metric.infDist (x ω t) X :=
        fun t ↦ (infDist_eq_norm_sub_metricProj ⟨xStar, hxStar⟩ hX_closed hX_conv (x ω t)).symm
      simp_rw [hrw] at hmap; exact hle.trans (hdiff ▸ hmap)
    have hi := integral_mono (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun ω ω' hω ↦ by
      rw [hcongr_hat ω ω' hω]) ((integrable_finsetSum _ hint_d).const_mul _) hpt
    rw [integral_const_mul, integral_finsetSum _ hint_d] at hi
    simpa only [integral_const_mul] using hi

private lemma ergodic_rate_from_sum {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ) (α : ℕ → ℝ) (β : ℝ)
    (x₀ : Vec n) {xStar : Vec n} (hxStar : xStar ∈ feasibleSet Y h) {k₀ k : ℕ} (hk : k₀ < k)
    {C p RHS : ℝ} (hC : 0 < C) (hp : 1 ≤ p)
    (hsum : ∑ t ∈ Finset.Icc (k₀ + 1) k,
        (2 * ((t : ℝ) + 1) * ∫ ω, ‖sspIter Y f g h zeta xi α β x₀ ω t - xStar‖ ^ 2
            ∂trajMeasure P₁ P₂ +
          (1 / 6) * C * ((t : ℝ) + 1) ^ 2 *
            ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) (feasibleSet Y h)) ^ p
              ∂trajMeasure P₁ P₂) ≤ RHS) :
    ∫ ω, ‖strongErgodicAvg k₀ (sspIter Y f g h zeta xi α β x₀ ω) k - xStar‖ ^ 2
        ∂trajMeasure P₁ P₂ ≤
      RHS / ((2 / 3) * ((k : ℝ) - k₀) * ((k : ℝ) + 1)) ∧
    ∫ ω, (Metric.infDist (strongErgodicAvg k₀ (sspIter Y f g h zeta xi α β x₀ ω) k)
        (feasibleSet Y h)) ^ p ∂trajMeasure P₁ P₂ ≤
      RHS / ((1 / 18) * C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2) := by
  let X := feasibleSet Y h; let M := trajMeasure P₁ P₂
  let x := sspIter Y f g h zeta xi α β x₀; let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
  rw [Finset.sum_add_distrib] at hsum
  have hS := strongErgodicWeightSum_ge hk
  have hS_pos : 0 < strongErgodicWeightSum k₀ k := hS.1
  have hjens := ergodic_jensen_aux P₁ P₂ hY_closed hY_conv f g hh zeta xi α β x₀ hxStar hk hp
  have hk_diff_pos : (0 : ℝ) < (k : ℝ) - (k₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnn_x : 0 ≤ ∑ t ∈ Finset.Icc (k₀ + 1) k, 2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hnn_d : 0 ≤ ∑ t ∈ Finset.Icc (k₀ + 1) k,
      (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ p ∂M :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)
  constructor
  · have hsum_opt :
        (2 / ((k : ℝ) + 1)) * strongErgodicWeightSum k₀ k * ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤
          ∑ t ∈ Finset.Icc (k₀ + 1) k, 2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M := by
      have hmul := mul_le_mul_of_nonneg_left hjens.1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / ((k : ℝ) + 1)) hS_pos.le)
      have hc : (2 / ((k : ℝ) + 1)) * strongErgodicWeightSum k₀ k *
          ((strongErgodicWeightSum k₀ k)⁻¹ *
            ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M) =
          ∑ t ∈ Finset.Icc (k₀ + 1) k, (2 * ((t : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)) *
            ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M := by
        rw [mul_assoc, ← mul_assoc (strongErgodicWeightSum k₀ k), mul_inv_cancel₀ hS_pos.ne',
          one_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hc] at hmul
      refine hmul.trans (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right ?_
        (integral_nonneg fun _ ↦ sq_nonneg _))
      rw [div_le_iff₀ hk1_pos, sq, ← mul_assoc]
      have htk : (t : ℝ) + 1 ≤ (k : ℝ) + 1 :=
        by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp ht).2
      exact mul_le_mul_of_nonneg_left htk (by positivity)
    have hden : (2 / 3) * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ≤
        (2 / ((k : ℝ) + 1)) * strongErgodicWeightSum k₀ k := by
      have := mul_le_mul_of_nonneg_left hS.2 (by positivity : 0 ≤ 2 / ((k : ℝ) + 1))
      refine le_trans ?_ this; field_simp [hk1_pos.ne']; linarith
    have hlow := (mul_le_mul_of_nonneg_right hden (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (by linarith :
        (2 / ((k : ℝ) + 1)) * strongErgodicWeightSum k₀ k * ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤ RHS)
    rwa [← le_div_iff₀' (by positivity : 0 < (2 / 3) * ((k : ℝ) - k₀) * ((k : ℝ) + 1))] at hlow
  · have hsum_feas : (1 / 6) * C * strongErgodicWeightSum k₀ k *
        ∫ ω, (Metric.infDist (xHat ω) X) ^ p ∂M ≤
        ∑ t ∈ Finset.Icc (k₀ + 1) k,
          (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ p ∂M := by
      refine (mul_le_mul_of_nonneg_left hjens.2
        (by positivity : 0 ≤ (1 / 6) * C * strongErgodicWeightSum k₀ k)).trans_eq ?_
      rw [mul_assoc, ← mul_assoc (strongErgodicWeightSum k₀ k), mul_inv_cancel₀ hS_pos.ne',
        one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hden : (1 / 18) * C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2 ≤
        (1 / 6) * C * strongErgodicWeightSum k₀ k := by
      linarith [mul_le_mul_of_nonneg_left hS.2 (by positivity : 0 ≤ (1 / 6) * C)]
    have hlow := (mul_le_mul_of_nonneg_right hden
      (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)).trans
      (by linarith :
        (1 / 6) * C * strongErgodicWeightSum k₀ k * ∫ ω, (Metric.infDist (xHat ω) X) ^ p ∂M ≤ RHS)
    rwa [← le_div_iff₀'
      (by positivity : 0 < (1 / 18) * C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)] at hlow

/-! ### 2. Theorem 4.6 (`q = 1`) and General-`q ≥ 1` Hölderian Convergence Rate -/

/-- Weighted ergodic convergence bounds under `μ`-strong convexity and `q = 1` linear
regularity with switching stepsize `α_k = min (1 / L_cal) (8 / (μ * (k + 1)))`: explicit
non-asymptotic bounds of order `O(B_cal^2 / (μ^2 * C * (k + 1)))` in optimality distance and
`O(B_cal^2 / (μ^2 * C^2 * (k + 1)^2))` in squared feasibility violation for all `k > k_0`. -/
theorem strong_convex_convergence {n N m : ℕ} [NeZero N] [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar 1)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ xStar : Vec n}
    (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L))
    {k : ℕ} (hk : (strongSwitchIndex
      (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L) μ).toNat < k) :
    let X := feasibleSet Y h; let ρ := (1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁
    let B_cal := Real.sqrt ρ * B; let L_cal := ρ * L
    let B_h_cal := xiBar * ⨆ j : Fin m, B_h j
    let c := cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂
    let C := constrStepsizeConst β c B_h_cal; let k₀ : ℕ := (strongSwitchIndex L_cal μ).toNat
    let α := strongStepsize L_cal μ; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
    let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
    let R₀ := ((k₀ : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M
    ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤
      (3 / (2 * ((k : ℝ) - k₀) * ((k : ℝ) + 1))) * R₀ +
        (96 * (1 + 6 / C) * B_cal ^ 2) / (μ ^ 2 * ((k : ℝ) + 1)) ∧
    ∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M ≤
      (18 / (C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)) * R₀ +
        (1152 * (1 + 6 / C) * B_cal ^ 2) / (μ ^ 2 * C * ((k : ℝ) + 1) ^ 2) := by
  intro X ρ B_cal L_cal B_h_cal c C k₀ α M x v xHat R₀
  have hxStar_feas : xStar ∈ feasibleSet Y h :=
    (isOptimalSol_iff.mp (mem_optimalSet_iff.mp hxStar)).1
  have hrec := strong_convex_recurrence P₁ P₂ hY_closed hY_conv hf hg hh hbdd hμ hsc hBh hhg
    hzeta hxi hβ₀ hβ₂ hx₀ hxStar hμL
  have hC_pos : 0 < C := hrec.1
  have htel := telescope_Icc (a := fun t ↦ ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M)
    (b := fun t ↦ 2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M +
      (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ 2 ∂M)
    (c := fun _ ↦ (1 + 6 / C) * (64 / μ ^ 2) * B_cal ^ 2) (k₀ := k₀) (fun t ht ↦ by
      have h1 := hrec.2.2.2 t ht
      rw [strongGamma_def, ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr ht hc).elim] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((t : ℝ) + 1))
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have hcast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
      rw [hcast]
      have hlhs : ((t : ℝ) + 1) ^ 2 * (∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M +
          2 / ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M +
          (1 / 6) * C * ∫ ω, (Metric.infDist (x ω t) X) ^ 2 ∂M) =
          ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M +
          (2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M +
          (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ 2 ∂M) := by
        field_simp [ht1]; ring
      have hr1 : ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) ≤ (t : ℝ) ^ 2 := by
        have : ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) = (t : ℝ) ^ 2 - 1 := by
          field_simp [ht1]; ring
        linarith
      have hr2 :
          ((t : ℝ) + 1) ^ 2 *
              ((1 + 6 / C) * (16 / μ ^ 2) * (2 / ((t : ℝ) + 1)) ^ 2 * B_cal ^ 2) =
            (1 + 6 / C) * (64 / μ ^ 2) * B_cal ^ 2 := by field_simp [ht1]; ring
      have hv_nn : 0 ≤ ∫ ω, ‖v ω (t - 1) - xStar‖ ^ 2 ∂M := integral_nonneg fun _ ↦ sq_nonneg _
      have hrhs_m : ((t : ℝ) + 1) ^ 2 *
          ((1 - 2 / ((t : ℝ) + 1)) * ∫ ω, ‖v ω (t - 1) - xStar‖ ^ 2 ∂M +
            (1 + 6 / C) * (16 / μ ^ 2) * (2 / ((t : ℝ) + 1)) ^ 2 * B_cal ^ 2) =
          ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) * ∫ ω, ‖v ω (t - 1) - xStar‖ ^ 2 ∂M +
            (1 + 6 / C) * (64 / μ ^ 2) * B_cal ^ 2 := by rw [mul_add, ← mul_assoc, hr2]
      rw [hlhs, hrhs_m] at hmul
      linarith [mul_le_mul_of_nonneg_right hr1 hv_nn]) k hk.le
  have hk' : k₀ < k := hk
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show k + 1 - (k₀ + 1) = k - k₀ by omega, Nat.cast_sub hk'.le] at htel
  have hnn_v : 0 ≤ ((k : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum : ∑ t ∈ Finset.Icc (k₀ + 1) k,
      (2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M +
        (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ (2 : ℝ) ∂M) ≤
      R₀ + ((k : ℝ) - k₀) * ((1 + 6 / C) * (64 / μ ^ 2) * B_cal ^ 2) := by
    simp_rw [Real.rpow_two]; exact (le_add_of_nonneg_left hnn_v).trans htel
  have hrate := ergodic_rate_from_sum P₁ P₂ hY_closed hY_conv f g hh zeta xi α β x₀ hxStar_feas hk'
    hC_pos (by norm_num : (1 : ℝ) ≤ 2) hsum
  have hk_diff_pos : (0 : ℝ) < (k : ℝ) - (k₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hk')
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨hrate.1.trans_eq ?_, ?_⟩
  · field_simp [hk_diff_pos.ne', hk1_pos.ne', hμ.ne', hC_pos.ne']; ring
  · have h2 : ∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M ≤
        (R₀ + ((k : ℝ) - k₀) * ((1 + 6 / C) * (64 / μ ^ 2) * B_cal ^ 2)) /
          ((1 / 18) * C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2) := by
      simpa only [Real.rpow_two] using hrate.2
    exact h2.trans_eq (by field_simp [hk_diff_pos.ne', hk1_pos.ne', hμ.ne', hC_pos.ne']; ring)

private lemma strong_convex_step_holderian {n N m : ℕ} [NeZero N] [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar q)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ xStar : Vec n}
    (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L)) :
    let B_cal := Real.sqrt ((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * B
    let L_cal := ((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L
    let C := constrStepsizeConst β (cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂)
      (xiBar * ⨆ j : Fin m, B_h j)
    let K_q := (64 / μ ^ 2) * B_cal ^ 2 +
      ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
        (16 * B_cal / μ) ^ (2 * q / (2 * q - 1))
    0 < C ∧ ∀ t : ℕ, (strongSwitchIndex L_cal μ).toNat < t →
      ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖sspV Y f g h zeta xi (strongStepsize L_cal μ) β x₀ ω t - xStar‖ ^ 2
          ∂trajMeasure P₁ P₂ +
        (2 * ((t : ℝ) + 1) *
            ∫ ω, ‖sspIter Y f g h zeta xi (strongStepsize L_cal μ) β x₀ ω t - xStar‖ ^ 2
              ∂trajMeasure P₁ P₂ +
          (1 / 6) * C * ((t : ℝ) + 1) ^ 2 *
            ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi (strongStepsize L_cal μ) β x₀ ω t)
              (feasibleSet Y h)) ^ (2 * q) ∂trajMeasure P₁ P₂) ≤
      (((t - 1 : ℕ) : ℝ) + 1) ^ 2 *
          ∫ ω, ‖sspV Y f g h zeta xi (strongStepsize L_cal μ) β x₀ ω (t - 1) - xStar‖ ^ 2
            ∂trajMeasure P₁ P₂ +
        K_q * ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) := by
  intro B_cal L_cal C K_q
  let α := strongStepsize L_cal μ
  let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
  let X := feasibleSet Y h; let M := trajMeasure P₁ P₂
  let ρ := (1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁
  have hxStar_feas : xStar ∈ feasibleSet Y h :=
    (isOptimalSol_iff.mp (mem_optimalSet_iff.mp hxStar)).1
  have hbdd_raw := hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd
  have hhg_raw := hasHolderianGrowth_def Y h cbar q ▸ hhg
  have hL_pos : 0 < L_cal := by linarith
  have hρ_ge1 : 1 ≤ ρ := stochGradSqFactor_ge_one hzeta
  have hB_le : B ≤ B_cal := by
    have h1 : 1 ≤ Real.sqrt ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ_ge1
    linarith [mul_le_mul_of_nonneg_right h1 hbdd_raw.1]
  have hq1 : 1 ≤ q := hhg_raw.2.1
  have hq_pos : 0 < q := by linarith
  have h2q : 0 < 2 * q := by linarith
  have h2qm1 : 0 < 2 * q - 1 := by linarith
  have hC_pos : 0 < C :=
    (polyak_contraction_aux P₁ P₂ hY_closed hY_conv f g hh hBh hhg zeta hxi α hβ₀ hβ₂ hx₀
      hxStar_feas 0).1
  have hB_nn : 0 ≤ B_cal := mul_nonneg (Real.sqrt_nonneg _) hbdd_raw.1
  have hα_pos : ∀ t, 0 < α t := fun t ↦ by
    dsimp only [α]; rw [strongStepsize_eq_min hμ hμL t]
    exact lt_min (by positivity) (by positivity)
  have hαL_le1 : ∀ t, α t * L_cal ≤ 1 := fun t ↦ by
    dsimp only [α]; rw [strongStepsize_eq_min hμ hμL t]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le).trans_eq
      (one_div_mul_cancel hL_pos.ne')
  have hexp_nn : 0 ≤ 2 - 2 * q / (2 * q - 1) := by rw [sub_nonneg, div_le_iff₀ h2qm1]; linarith
  have hKq_nn : 0 ≤ K_q := by dsimp only [K_q]; positivity
  refine ⟨hC_pos, fun t ht ↦ ?_⟩
  have ht_pos : 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  have hcast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by rw [Nat.cast_sub ht_pos, Nat.cast_one]; ring
  rw [hcast]
  have hp := (polyak_contraction_aux P₁ P₂ hY_closed hY_conv f g hh hBh hhg zeta hxi α hβ₀ hβ₂
    hx₀ hxStar_feas (t - 1)).2
  rw [Nat.sub_add_cancel ht_pos] at hp
  let Vt := ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M; let Vp := ∫ ω, ‖v ω (t - 1) - xStar‖ ^ 2 ∂M
  let Xt := ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M; let D := ∫ ω, Metric.infDist (x ω t) X ∂M
  let D2q := ∫ ω, (Metric.infDist (x ω t) X) ^ (2 * q) ∂M
  change Xt ≤ Vp - C * D2q at hp
  change ((t : ℝ) + 1) ^ 2 * Vt + (2 * ((t : ℝ) + 1) * Xt + (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * D2q) ≤
    (t : ℝ) ^ 2 * Vp + K_q * ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1))
  have hVp_nn : 0 ≤ Vp := integral_nonneg fun _ ↦ sq_nonneg _
  have hD2q_nn : 0 ≤ D2q := integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _
  rcases eq_or_lt_of_le ht_pos with rfl | ht2
  · have hk0_nn : (0 : ℤ) ≤ strongSwitchIndex L_cal μ := by
      rw [strongSwitchIndex_def, Int.floor_nonneg, sub_nonneg, one_le_div hμ]; exact hμL
    have hlt : strongSwitchIndex L_cal μ < 1 := by omega
    rw [strongSwitchIndex_def] at hlt
    have h2 : 8 * L_cal / μ - 1 < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℤ) ≤ ⌊8 * L_cal / μ - 1⌋ := Int.le_floor.mpr (by exact_mod_cast hge)
      omega
    have h4L : 4 * L_cal < μ :=
      by linarith [(div_lt_iff₀ hμ).mp (by linarith : 8 * L_cal / μ < 2)]
    have hLμ : L ≤ μ := by
      linarith [mul_le_mul_of_nonneg_right hρ_ge1 hbdd_raw.2.1, show ρ * L = L_cal from rfl]
    have hrad : ∀ j, ∫ ω, ‖v ω j - xStar‖ ^ 2 ∂M ≤ 4 * B_cal ^ 2 / μ ^ 2 := fun j ↦ by
      have hpt : ∀ ω, ‖v ω j - xStar‖ ^ 2 ≤ 4 * B_cal ^ 2 / μ ^ 2 := fun ω ↦
        (domain_radius_bound_of_strongConvex hμ hLμ hf hg hbdd hsc hxStar
          (sspV_mem ⟨x₀, hx₀⟩ hY_closed hY_conv f g h zeta xi α β x₀ ω j)).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbdd_raw.1 hB_le 2) (by norm_num))
            (sq_nonneg μ))
      have hi := integral_mono
        (integrable_trajMeasure_of_prefix P₁ P₂ (j + 1) fun _ _ hω ↦ by
          dsimp only [v]
          rw [sspV_congr_prefix Y f g h zeta xi α β x₀ j
            (fun r hr ↦ hω r (Nat.lt_succ_of_le hr))]) (integrable_const _) hpt
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
    have hv1 : Vt ≤ 4 * B_cal ^ 2 / μ ^ 2 := hrad 1
    have hv0 : Vp ≤ 4 * B_cal ^ 2 / μ ^ 2 := hrad 0
    have h1pow : (1 : ℝ) ≤ ((1 : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) :=
      Real.one_le_rpow (by norm_num) hexp_nn
    have hK_ge : (64 / μ ^ 2) * B_cal ^ 2 ≤ K_q := by
      dsimp only [K_q]
      linarith [show 0 ≤ ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
        (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) by positivity]
    have h32 : 8 * (4 * B_cal ^ 2 / μ ^ 2) ≤ (64 / μ ^ 2) * B_cal ^ 2 := by
      rw [show 8 * (4 * B_cal ^ 2 / μ ^ 2) = 32 * (B_cal ^ 2 / μ ^ 2) by ring,
        show (64 / μ ^ 2) * B_cal ^ 2 = 64 * (B_cal ^ 2 / μ ^ 2) by ring]
      linarith [show 0 ≤ B_cal ^ 2 / μ ^ 2 by positivity]
    have hCD_nn : 0 ≤ C * D2q := mul_nonneg hC_pos.le hD2q_nn
    have hK_m : K_q ≤ K_q * ((1 : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) :=
      le_mul_of_one_le_right hKq_nn h1pow
    have hlhs1 : ((1 : ℝ) + 1) ^ 2 * Vt +
        (2 * ((1 : ℝ) + 1) * Xt + (1 / 6) * C * ((1 : ℝ) + 1) ^ 2 * D2q) =
        4 * Vt + 4 * Xt + (2 / 3) * (C * D2q) := by ring
    rw [Nat.cast_one, hlhs1, one_pow, one_mul]; linarith
  · have ht2_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hαt : α t = (4 / μ) * (2 / ((t : ℝ) + 1)) := by
      dsimp only [α]; rw [strongStepsize_def, strongGamma_def,
        ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr ht hc).elim]
    have hs : Vt ≤ (1 - (μ / 2) * α t * (2 - α t * L_cal)) * Xt +
        α t * (2 - α t * L_cal) * B_cal * D + (α t) ^ 2 * B_cal ^ 2 :=
      spg_one_step_strong P₁ P₂ hY_closed hY_conv hf hg hh hbdd hsc hzeta xi β hx₀ hxStar
        t (hα_pos t) (hαL_le1 t)
    have hD_jens : D ^ (2 * q) ≤ D2q := by
      have hcd : ∀ ω ω', (∀ j < t, ω j = ω' j) →
          Metric.infDist (x ω t) X = Metric.infDist (x ω' t) X :=
        fun _ _ hω ↦ by dsimp only [x]; rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t hω]
      exact rpow_integral_le (by linarith) (fun _ ↦ Metric.infDist_nonneg)
        (integrable_trajMeasure_of_prefix P₁ P₂ t hcd)
        (integrable_trajMeasure_of_prefix P₁ P₂ t fun ω ω' hω ↦ by rw [hcd ω ω' hω])
    have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ Metric.infDist_nonneg
    have h1mγ_ge : (1 / 3 : ℝ) ≤ 1 - 2 / ((t : ℝ) + 1) := by
      have : 2 / ((t : ℝ) + 1) ≤ 2 / 3 := by rw [div_le_div_iff₀ ht1_pos (by norm_num)]; linarith
      linarith
    have hyoung : (16 * B_cal / (μ * ((t : ℝ) + 1))) * D ≤ (1 / 6) * C * D ^ (2 * q) +
        ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
          (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) *
          ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1))) := by
      set a := (16 * B_cal / μ) / ((t : ℝ) + 1); set lam := (q * C / 3) ^ (1 / (2 * q))
      have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
      have ha_nn : 0 ≤ a := by positivity
      have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (2 * q))
        (w₂ := (2 * q - 1) / (2 * q)) (p₁ := (lam * D) ^ (2 * q))
        (p₂ := (a / lam) ^ (2 * q / (2 * q - 1))) (by positivity) (by positivity)
        (Real.rpow_nonneg (mul_nonneg hlam_pos.le hD_nn) _)
        (Real.rpow_nonneg (div_nonneg ha_nn hlam_pos.le) _) (by field_simp [h2q.ne']; ring)
      rw [← Real.rpow_mul (mul_nonneg hlam_pos.le hD_nn),
        ← Real.rpow_mul (div_nonneg ha_nn hlam_pos.le), mul_one_div_cancel h2q.ne',
        Real.rpow_one, show (2 * q / (2 * q - 1)) * ((2 * q - 1) / (2 * q)) = 1 by
          field_simp [h2q.ne', h2qm1.ne'], Real.rpow_one] at hy
      have hlhs : lam * D * (a / lam) = (16 * B_cal / (μ * ((t : ℝ) + 1))) * D := by
        dsimp only [a]; field_simp [hlam_pos.ne', hμ.ne', ht1_pos.ne']
      have ht1 : (1 / (2 * q)) * (lam * D) ^ (2 * q) = (1 / 6) * C * D ^ (2 * q) := by
        rw [Real.mul_rpow hlam_pos.le hD_nn]; dsimp only [lam]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2q.ne', Real.rpow_one]
        field_simp [hq_pos.ne']; ring
      have ht2' : (a / lam) ^ (2 * q / (2 * q - 1)) = (3 / (q * C)) ^ (1 / (2 * q - 1)) *
          (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) *
          ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1))) := by
        rw [Real.div_rpow ha_nn hlam_pos.le, show a = (16 * B_cal / μ) / ((t : ℝ) + 1) from rfl,
          Real.div_rpow (by positivity) ht1_pos.le]
        have hlamp : lam ^ (2 * q / (2 * q - 1)) = ((3 / (q * C)) ^ (1 / (2 * q - 1)))⁻¹ := by
          dsimp only [lam]; rw [← Real.rpow_mul (by positivity),
            show 1 / (2 * q) * (2 * q / (2 * q - 1)) = 1 / (2 * q - 1) by field_simp [h2q.ne'],
            ← Real.inv_rpow (by positivity), inv_div]
        rw [hlamp, div_inv_eq_mul, div_eq_mul_inv, ← Real.rpow_neg ht1_pos.le]; ring
      rw [hlhs, ht1, ht2'] at hy; linarith
    have hX_nn : 0 ≤ Xt := integral_nonneg fun _ ↦ sq_nonneg _
    have h1m_le : 1 - (μ / 2) * α t * (2 - α t * L_cal) ≤ 1 - 4 / ((t : ℝ) + 1) := by
      have hEq : (μ / 2) * α t = 4 / ((t : ℝ) + 1) := by rw [hαt]; field_simp [hμ.ne', ht1_pos.ne']
      have h2m_ge1 : 1 ≤ 2 - α t * L_cal := by linarith [hαL_le1 t]
      rw [hEq]
      linarith [mul_le_mul_of_nonneg_left h2m_ge1 (by positivity : (0 : ℝ) ≤ 4 / ((t : ℝ) + 1))]
    have hBt : α t * (2 - α t * L_cal) * B_cal * D ≤ (16 * B_cal / (μ * ((t : ℝ) + 1))) * D := by
      have hEq : α t * 2 * B_cal = 16 * B_cal / (μ * ((t : ℝ) + 1)) := by
        rw [hαt]; field_simp [hμ.ne', ht1_pos.ne']; ring
      have h2m : 2 - α t * L_cal ≤ 2 := by linarith [mul_nonneg (hα_pos t).le hL_pos.le]
      have h1 : α t * (2 - α t * L_cal) * B_cal ≤ 16 * B_cal / (μ * ((t : ℝ) + 1)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m (hα_pos t).le) hB_nn).trans_eq
          hEq
      exact mul_le_mul_of_nonneg_right h1 hD_nn
    have hα_sq : (α t) ^ 2 * B_cal ^ 2 = (64 / μ ^ 2) * B_cal ^ 2 / ((t : ℝ) + 1) ^ 2 := by
      rw [hαt]; field_simp [hμ.ne', ht1_pos.ne']; ring
    have hrec_t : Vt + (2 / ((t : ℝ) + 1)) * Xt + (1 / 6) * C * D2q ≤
        (1 - 2 / ((t : ℝ) + 1)) * Vp + (64 / μ ^ 2) * B_cal ^ 2 / ((t : ℝ) + 1) ^ 2 +
          ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
            (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) *
            ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1))) := by
      have hmul_p := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 - 2 / ((t : ℝ) + 1))
      have h1m_m := mul_le_mul_of_nonneg_right h1m_le hX_nn
      have hD_m := mul_le_mul_of_nonneg_left hD_jens (by positivity : 0 ≤ (1 / 6) * C)
      have hC_m := mul_le_mul_of_nonneg_right h1mγ_ge (mul_nonneg hC_pos.le hD2q_nn)
      have hrw_x : (1 - 4 / ((t : ℝ) + 1)) * Xt =
          (1 - 2 / ((t : ℝ) + 1)) * Xt - (2 / ((t : ℝ) + 1)) * Xt := by ring
      have hrw_p : (1 - 2 / ((t : ℝ) + 1)) * (Vp - C * D2q) =
          (1 - 2 / ((t : ℝ) + 1)) * Vp - (1 - 2 / ((t : ℝ) + 1)) * (C * D2q) := by ring
      have hrw_c : (1 / 3) * (C * D2q) = (1 / 6) * C * D2q + (1 / 6) * C * D2q := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrec_t (sq_nonneg ((t : ℝ) + 1))
    have hlhs : ((t : ℝ) + 1) ^ 2 * (Vt + 2 / ((t : ℝ) + 1) * Xt + (1 / 6) * C * D2q) =
        ((t : ℝ) + 1) ^ 2 * Vt +
          (2 * ((t : ℝ) + 1) * Xt + (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * D2q) := by
      field_simp [ht1_pos.ne']; ring
    have hr1 : ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) ≤ (t : ℝ) ^ 2 := by
      have : ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) = (t : ℝ) ^ 2 - 1 := by
        field_simp [ht1_pos.ne']; ring
      linarith
    have hpow : ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1))) =
        ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) := by
      rw [← Real.rpow_natCast ((t : ℝ) + 1) 2, ← Real.rpow_add ht1_pos, Nat.cast_ofNat,
        ← sub_eq_add_neg]
    have hcan : ((t : ℝ) + 1) ^ 2 * ((64 / μ ^ 2) * B_cal ^ 2 / ((t : ℝ) + 1) ^ 2) =
        (64 / μ ^ 2) * B_cal ^ 2 := by field_simp [ht1_pos.ne']
    have h1p : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) :=
      Real.one_le_rpow (by linarith) hexp_nn
    have hA : ((t : ℝ) + 1) ^ 2 *
        (((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
          (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) *
          ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1)))) =
        (((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
          (16 * B_cal / μ) ^ (2 * q / (2 * q - 1))) *
          ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) := by rw [← hpow]; ring
    have hrhs_m : ((t : ℝ) + 1) ^ 2 *
        ((1 - 2 / ((t : ℝ) + 1)) * Vp + (64 / μ ^ 2) * B_cal ^ 2 / ((t : ℝ) + 1) ^ 2 +
          ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
            (16 * B_cal / μ) ^ (2 * q / (2 * q - 1)) *
            ((t : ℝ) + 1) ^ (-(2 * q / (2 * q - 1)))) =
        ((t : ℝ) + 1) ^ 2 * (1 - 2 / ((t : ℝ) + 1)) * Vp + (64 / μ ^ 2) * B_cal ^ 2 +
          (((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
            (16 * B_cal / μ) ^ (2 * q / (2 * q - 1))) *
            ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) := by
      rw [mul_add, mul_add, ← mul_assoc, hcan, hA]
    have hK_exp : K_q * ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) =
        (64 / μ ^ 2) * B_cal ^ 2 * ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) +
          (((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
            (16 * B_cal / μ) ^ (2 * q / (2 * q - 1))) *
            ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) := by dsimp only [K_q]; ring
    rw [hlhs, hrhs_m] at hmul; rw [hK_exp]
    linarith [mul_le_mul_of_nonneg_right hr1 hVp_nn,
      mul_le_mul_of_nonneg_left h1p (by positivity : 0 ≤ (64 / μ ^ 2) * B_cal ^ 2)]

/-- General-`q ≥ 1` Hölderian convergence rate via Young's inequality with conjugate exponents
`(2q, 2q/(2q - 1))`: for every `q ≥ 1` and `k > k₀`, the weighted ergodic average satisfies
explicit non-asymptotic bounds of order `O((k + 1)^(-1 / (2q - 1)))` in optimality distance and
`O((k + 1)^(-2 / (2q - 1)))` in squared feasibility violation (recovering the `O((k+1)^(-1))` and
`O((k+1)^(-2))` rates at `q = 1`). -/
theorem strong_convex_convergence_holderian {n N m : ℕ} [NeZero N] [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar q)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ xStar : Vec n}
    (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L))
    {k : ℕ} (hk : (strongSwitchIndex
      (((1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁) * L) μ).toNat < k) :
    let X := feasibleSet Y h; let ρ := (1 / (N : ℝ)) * ∫ ω₁, ∑ i : Fin N, (zeta ω₁ i) ^ 2 ∂P₁
    let B_cal := Real.sqrt ρ * B; let L_cal := ρ * L
    let B_h_cal := xiBar * ⨆ j : Fin m, B_h j
    let c := cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂
    let C := constrStepsizeConst β c B_h_cal; let k₀ : ℕ := (strongSwitchIndex L_cal μ).toNat
    let α := strongStepsize L_cal μ; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α β x₀; let v := sspV Y f g h zeta xi α β x₀
    let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
    let R₀ := ((k₀ : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M
    let K_q := (64 / μ ^ 2) * B_cal ^ 2 +
      ((2 * q - 1) / (2 * q)) * (3 / (q * C)) ^ (1 / (2 * q - 1)) *
        (16 * B_cal / μ) ^ (2 * q / (2 * q - 1))
    ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤
      (3 / (2 * ((k : ℝ) - k₀) * ((k : ℝ) + 1))) * R₀ +
        (3 / 2) * K_q * ((k : ℝ) + 1) ^ (-1 / (2 * q - 1)) ∧
    ∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M ≤
      ((18 / (C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)) * R₀) ^ (1 / q) +
        ((18 / C) * K_q) ^ (1 / q) * ((k : ℝ) + 1) ^ (-2 / (2 * q - 1)) := by
  intro X ρ B_cal L_cal B_h_cal c C k₀ α M x v xHat R₀ K_q
  have hxStar_feas : xStar ∈ feasibleSet Y h :=
    (isOptimalSol_iff.mp (mem_optimalSet_iff.mp hxStar)).1
  have hhg_raw := hasHolderianGrowth_def Y h cbar q ▸ hhg
  have hq1 : 1 ≤ q := hhg_raw.2.1
  have hq_pos : 0 < q := by linarith
  have h2qm1 : 0 < 2 * q - 1 := by linarith
  have hexp_nn : 0 ≤ 2 - 2 * q / (2 * q - 1) := by rw [sub_nonneg, div_le_iff₀ h2qm1]; linarith
  have hst := strong_convex_step_holderian P₁ P₂ hY_closed hY_conv hf hg hh hbdd hμ hsc hBh hhg
    hzeta hxi hβ₀ hβ₂ hx₀ hxStar hμL
  have hC_pos : 0 < C := hst.1
  have hB_nn : 0 ≤ B_cal := mul_nonneg (Real.sqrt_nonneg _)
    (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).1
  have hKq_nn : 0 ≤ K_q := by dsimp only [K_q]; positivity
  have hk' : k₀ < k := hk
  have htel := telescope_Icc (a := fun t ↦ ((t : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω t - xStar‖ ^ 2 ∂M)
    (b := fun t ↦ 2 * ((t : ℝ) + 1) * ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂M +
      (1 / 6) * C * ((t : ℝ) + 1) ^ 2 * ∫ ω, (Metric.infDist (x ω t) X) ^ (2 * q) ∂M)
    (c := fun t ↦ K_q * ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1))) (k₀ := k₀) hst.2 k hk'.le
  rw [← Finset.mul_sum] at htel
  have hpow_sum : ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) ≤
      ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) :=
    (Finset.sum_le_sum (s := Finset.Icc (k₀ + 1) k) fun t ht ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp ht).2 : (t : ℝ) + 1 ≤ (k : ℝ) + 1)
      hexp_nn).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show k + 1 - (k₀ + 1) = k - k₀ by omega, Nat.cast_sub hk'.le])
  have hk_diff_pos : (0 : ℝ) < (k : ℝ) - (k₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hk')
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnn_v : 0 ≤ ((k : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k - xStar‖ ^ 2 ∂M :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hRHS := mul_le_mul_of_nonneg_left hpow_sum hKq_nn
  have hrate := ergodic_rate_from_sum P₁ P₂ hY_closed hY_conv f g hh zeta xi α β x₀ hxStar_feas hk'
    hC_pos (p := 2 * q) (by linarith)
    (RHS := R₀ + K_q * (((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1))))
    ((le_add_of_nonneg_left hnn_v).trans (htel.trans (add_le_add le_rfl hRHS)))
  constructor
  · refine hrate.1.trans_eq ?_
    have hpd : ((k : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) / ((k : ℝ) + 1) =
        ((k : ℝ) + 1) ^ (-1 / (2 * q - 1)) := by
      nth_rw 2 [← Real.rpow_one ((k : ℝ) + 1)]
      rw [← Real.rpow_sub hk1_pos]; congr 1; field_simp [h2qm1.ne']; ring
    rw [← hpd]; field_simp [hk_diff_pos.ne', hk1_pos.ne']
  · have hcongr_hat : ∀ ω ω', (∀ j < k + 1, ω j = ω' j) → xHat ω = xHat ω' := fun ω ω' hω ↦ by
      dsimp only [xHat]; rw [strongErgodicAvg_def, strongErgodicAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by
        dsimp only [x]
        rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun j hj ↦
          hω j (Nat.lt_succ_of_le (le_trans hj.le (Finset.mem_Icc.mp ht).2))]
    have hpow_j : (∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M) ^ q ≤
        ∫ ω, (Metric.infDist (xHat ω) X) ^ (2 * q) ∂M := by
      have hrw : (fun ω ↦ ((Metric.infDist (xHat ω) X) ^ 2) ^ q) =
          fun ω ↦ (Metric.infDist (xHat ω) X) ^ (2 * q) := funext fun ω ↦ by
        rw [← Real.rpow_natCast (Metric.infDist (xHat ω) X) 2,
          ← Real.rpow_mul Metric.infDist_nonneg, Nat.cast_ofNat]
      rw [← hrw]
      exact rpow_integral_le hq1 (fun _ ↦ sq_nonneg _)
        (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun ω ω' hω ↦ by rw [hcongr_hat ω ω' hω])
        (integrable_trajMeasure_of_prefix P₁ P₂ (k + 1) fun ω ω' hω ↦ by rw [hcongr_hat ω ω' hω])
    have hbq : (∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M) ^ q ≤
        (18 / (C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)) * R₀ +
          (18 / C) * K_q * ((k : ℝ) + 1) ^ (-(2 * q) / (2 * q - 1)) := by
      refine hpow_j.trans (hrate.2.trans_eq ?_)
      have hpd : ((k : ℝ) + 1) ^ (2 - 2 * q / (2 * q - 1)) / ((k : ℝ) + 1) ^ 2 =
          ((k : ℝ) + 1) ^ (-(2 * q) / (2 * q - 1)) := by
        rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub hk1_pos, Nat.cast_ofNat]
        congr 1; field_simp [h2qm1.ne']; ring
      rw [← hpd]; field_simp [hC_pos.ne', hk_diff_pos.ne', hk1_pos.ne']
    have hE2_nn : 0 ≤ ∫ ω, (Metric.infDist (xHat ω) X) ^ 2 ∂M :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1q := Real.rpow_le_rpow (Real.rpow_nonneg hE2_nn q) hbq (by positivity : 0 ≤ 1 / q)
    rw [← Real.rpow_mul hE2_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1q
    have hR0_nn : 0 ≤ R₀ := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hpow2 : ((18 / C) * K_q * ((k : ℝ) + 1) ^ (-(2 * q) / (2 * q - 1))) ^ (1 / q) =
        ((18 / C) * K_q) ^ (1 / q) * ((k : ℝ) + 1) ^ (-2 / (2 * q - 1)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk1_pos.le _),
        ← Real.rpow_mul hk1_pos.le]
      congr 2; field_simp [hq_pos.ne', h2qm1.ne']
    refine (h1q.trans (Real.rpow_add_le_add_rpow ?_ ?_ (by positivity)
      ((div_le_one hq_pos).mpr hq1))).trans_eq (by rw [hpow2])
    · positivity
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hk1_pos.le _)

/-! ### 3. Mini-Batch Rate Specializations (`β = 1`, Partition and `τ`-Nice Sampling) -/

/-- Specialization of `constrStepsizeConst` at `β = 1`:
`constrStepsizeConst 1 c B_h_cal = 1 / (c * B_h_cal ^ 2)`. -/
@[simp, grind =] theorem constrStepsizeConst_one (c B_h_cal : ℝ) :
    constrStepsizeConst 1 c B_h_cal = 1 / (c * B_h_cal ^ 2) := by
  rw [constrStepsizeConst_def]; ring

/-- Strongly convex mini-batch rate specialization at `β = 1` for both uniform `Finpartition`
sampling (equal part sizes `τ₁, τ₂`) and `(τ₁, τ₂)`-nice sampling, with
`C = τ₂ / (cbar * m * B_h_max^2)`, `B_cal^2 = (N / τ₁) * B^2`, and `L_cal = (N / τ₁) * L`. -/
theorem strong_convex_minibatch_specialization {n N m τ₁ τ₂ : ℕ} [NeZero N] [NeZero m]
    {P₁ : Measure (Finset (Fin N))} {P₂ : Measure (Finset (Fin m))}
    (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)),
        (∀ I ∈ P.parts, I.card = τ₁) ∧ P₁ = partitionSamplingMeasure P) ∨
      (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        (∀ J ∈ P.parts, J.card = τ₂) ∧ P₂ = partitionSamplingMeasure P) ∨
      (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar 1)
    {x₀ xStar : Vec n} (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((N : ℝ) / (τ₁ : ℝ)) * L))
    {k : ℕ} (hk : (strongSwitchIndex (((N : ℝ) / (τ₁ : ℝ)) * L) μ).toNat < k) :
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec (m := m)
    let B_h_max := ⨆ j : Fin m, B_h j; let L_cal := ((N : ℝ) / (τ₁ : ℝ)) * L
    let C := (τ₂ : ℝ) / (cbar * (m : ℝ) * B_h_max ^ 2)
    let k₀ : ℕ := (strongSwitchIndex L_cal μ).toNat
    let α := strongStepsize L_cal μ; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α 1 x₀; let v := sspV Y f g h zeta xi α 1 x₀
    let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
    let R₀ := ((k₀ : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤
        (3 / (2 * ((k : ℝ) - k₀) * ((k : ℝ) + 1))) * R₀ +
          (96 * (1 + 6 * cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ)) *
            ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2) / (μ ^ 2 * ((k : ℝ) + 1)) ∧
      ∫ ω, (Metric.infDist (xHat ω) (feasibleSet Y h)) ^ 2 ∂M ≤
        (18 / (C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)) * R₀ +
          (1152 * (1 + 6 * cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ)) *
            (cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ)) * ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2) /
            (μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  intro zeta xi B_h_max L_cal C k₀ α M x v xHat R₀
  have hBh_raw := hBh; rw [hasBoundedConstrSubgrad_def] at hBh_raw
  have hhg_raw := hhg; rw [hasHolderianGrowth_def] at hhg_raw
  have hP₁ : IsProbabilityMeasure P₁ ∧ ∀ i : Fin N, subsetInclusionProb P₁ i = τ₁ / N := by
    rcases hS₁ with ⟨P, hcard, rfl⟩ | ⟨hτ₁N, rfl⟩
    · exact ⟨isProbabilityMeasure_partitionSamplingMeasure P,
        subsetInclusionProb_partitionSamplingMeasure P hτ₁ hcard⟩
    · exact ⟨isProbabilityMeasure_niceSamplingMeasure hτ₁N,
        subsetInclusionProb_niceSamplingMeasure hτ₁ hτ₁N⟩
  have hP₂ : IsProbabilityMeasure P₂ ∧ ∀ j : Fin m, subsetInclusionProb P₂ j = τ₂ / m := by
    rcases hS₂ with ⟨P, hcard, rfl⟩ | ⟨hτ₂m, rfl⟩
    · exact ⟨isProbabilityMeasure_partitionSamplingMeasure P,
        subsetInclusionProb_partitionSamplingMeasure P hτ₂ hcard⟩
    · exact ⟨isProbabilityMeasure_niceSamplingMeasure hτ₂m,
        subsetInclusionProb_niceSamplingMeasure hτ₂ hτ₂m⟩
  have hprob₁ : IsProbabilityMeasure P₁ := hP₁.1
  have hprob₂ : IsProbabilityMeasure P₂ := hP₂.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  have hp₁ : ∀ i : Fin N, 0 < subsetInclusionProb P₁ i := fun i ↦ by rw [hP₁.2 i]; positivity
  have hp₂ : ∀ j : Fin m, 0 < subsetInclusionProb P₂ j := fun j ↦ by rw [hP₂.2 j]; positivity
  have hρ_eq :
      (1 / (N : ℝ)) * ∫ I, ∑ i : Fin N, (objSamplingVec P₁ I i) ^ 2 ∂P₁ = (N : ℝ) / (τ₁ : ℝ) := by
    rw [integral_sum_sq_objSamplingVec hp₁, Finset.sum_congr rfl fun i _ ↦ by rw [hP₁.2 i],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hτ₁_pos.ne']
  have hc_eq :
      cbar / ⨅ j : Fin m, ∫ J, (constrSamplingVec (m := m) J j) ^ 2 ∂P₂ =
        cbar * (m : ℝ) / (τ₂ : ℝ) := by
    have hi : ∀ j : Fin m, ∫ J, (constrSamplingVec (m := m) J j) ^ 2 ∂P₂ = (τ₂ : ℝ) / (m : ℝ) :=
      fun j ↦ by simp_rw [constrSamplingVec_sq]; rw [integral_constrSamplingVec, hP₂.2 j]
    simp only [hi, ciInf_const]; field_simp [hm_pos.ne', hτ₂_pos.ne']
  have hBh_pos : 0 < B_h_max :=
    lt_of_lt_of_le (hBh_raw 0).1 (le_ciSup (Finite.bddAbove_range B_h) 0)
  have hC_eq :
      constrStepsizeConst 1 (cbar / ⨅ j : Fin m, ∫ J, (constrSamplingVec (m := m) J j) ^ 2 ∂P₂)
        (1 * B_h_max) = C := by
    rw [constrStepsizeConst_one, hc_eq, one_mul]; dsimp only [C]
    field_simp [hhg_raw.1.ne', hm_pos.ne', hτ₂_pos.ne', hBh_pos.ne']
  have hmain := strong_convex_convergence P₁ P₂ hY_closed hY_conv hf hg hh hbdd hμ hsc hBh hhg
    (isUnbiasedObjSample_objSamplingVec hp₁) (isPositiveConstrSample_constrSamplingVec hp₂)
    zero_lt_one (by norm_num : (1 : ℝ) < 2) hx₀ hxStar (hρ_eq ▸ hμL) (hρ_eq ▸ hk)
  refine ⟨hP₁.1, hP₂.1, ?_, ?_⟩
  · have h1 := hmain.1
    dsimp only [B_h_max] at hC_eq
    rw [hC_eq, hρ_eq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ) / (τ₁ : ℝ))] at h1
    refine h1.trans_eq ?_
    dsimp only [zeta, xi, B_h_max, L_cal, C, k₀, α, M, x, v, xHat, R₀]
    congr 1
    field_simp [hhg_raw.1.ne', hm_pos.ne', hτ₂_pos.ne', hBh_pos.ne', hμ.ne', hτ₁_pos.ne']
  · have h2 := hmain.2
    dsimp only [B_h_max] at hC_eq
    rw [hC_eq, hρ_eq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ) / (τ₁ : ℝ))] at h2
    refine h2.trans_eq ?_
    dsimp only [zeta, xi, B_h_max, L_cal, C, k₀, α, M, x, v, xHat, R₀]
    congr 1
    field_simp [hhg_raw.1.ne', hm_pos.ne', hτ₂_pos.ne', hBh_pos.ne', hμ.ne', hτ₁_pos.ne']

/-- Dominant-constant strongly convex mini-batch convergence rate under
`1 ≤ cbar * m * B_h_max^2 / τ₂`, absorbing `1 + 6 * (c * B_h^2) ≤ 7 * (c * B_h^2)` into clean
pure-product steady-state constants `672 * (m / τ₂) * (N / τ₁) * B^2 * cbar * B_h_max^2 /
(μ^2 * (k + 1))` and `8064 * (m / τ₂)^2 * (N / τ₁) * B^2 * cbar^2 * B_h_max^4 /
(μ^2 * (k + 1)^2)`. -/
theorem strong_convex_minibatch_large_c {n N m τ₁ τ₂ : ℕ} [NeZero N] [NeZero m]
    {P₁ : Measure (Finset (Fin N))} {P₂ : Measure (Finset (Fin m))}
    (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)),
        (∀ I ∈ P.parts, I.card = τ₁) ∧ P₁ = partitionSamplingMeasure P) ∨
      (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        (∀ J ∈ P.parts, J.card = τ₂) ∧ P₂ = partitionSamplingMeasure P) ∨
      (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L μ cbar : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hμ : 0 < μ)
    (hsc : HasStrongConvexSubgradOn Y μ (objFun f g))
    (hBh : HasBoundedConstrSubgrad Y h B_h) (hhg : HasHolderianGrowth Y h cbar 1)
    (hc : 1 ≤ cbar * (m : ℝ) * (⨆ j : Fin m, B_h j) ^ 2 / (τ₂ : ℝ))
    {x₀ xStar : Vec n} (hx₀ : x₀ ∈ Y) (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hμL : μ ≤ 8 * (((N : ℝ) / (τ₁ : ℝ)) * L))
    {k : ℕ} (hk : (strongSwitchIndex (((N : ℝ) / (τ₁ : ℝ)) * L) μ).toNat < k) :
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec (m := m)
    let B_h_max := ⨆ j : Fin m, B_h j; let L_cal := ((N : ℝ) / (τ₁ : ℝ)) * L
    let C := (τ₂ : ℝ) / (cbar * (m : ℝ) * B_h_max ^ 2)
    let k₀ : ℕ := (strongSwitchIndex L_cal μ).toNat
    let α := strongStepsize L_cal μ; let M := trajMeasure P₁ P₂
    let x := sspIter Y f g h zeta xi α 1 x₀; let v := sspV Y f g h zeta xi α 1 x₀
    let xHat := fun ω ↦ strongErgodicAvg k₀ (x ω) k
    let R₀ := ((k₀ : ℝ) + 1) ^ 2 * ∫ ω, ‖v ω k₀ - xStar‖ ^ 2 ∂M
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      ∫ ω, ‖xHat ω - xStar‖ ^ 2 ∂M ≤
        (3 / (2 * ((k : ℝ) - k₀) * ((k : ℝ) + 1))) * R₀ +
          (672 * ((m : ℝ) / (τ₂ : ℝ)) * ((N : ℝ) / (τ₁ : ℝ)) *
            B ^ 2 * cbar * B_h_max ^ 2) / (μ ^ 2 * ((k : ℝ) + 1)) ∧
      ∫ ω, (Metric.infDist (xHat ω) (feasibleSet Y h)) ^ 2 ∂M ≤
        (18 / (C * ((k : ℝ) - k₀) * ((k : ℝ) + 1) ^ 2)) * R₀ +
          (8064 * ((m : ℝ) / (τ₂ : ℝ)) ^ 2 * ((N : ℝ) / (τ₁ : ℝ)) *
            B ^ 2 * cbar ^ 2 * B_h_max ^ 4) / (μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  intro zeta xi B_h_max L_cal C k₀ α M x v xHat R₀
  obtain ⟨hP₁, hP₂, hopt, hfeas⟩ := strong_convex_minibatch_specialization hτ₁ hτ₂ hS₁ hS₂
    hY_closed hY_conv hf hg hh hbdd hμ hsc hBh hhg hx₀ hxStar hμL hk
  have hc' : 1 ≤ cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ) := hc
  have h1p6 : 1 + 6 * cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ) ≤
      7 * (cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ)) := by
    have heq : 6 * cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ) =
        6 * (cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ)) := by ring
    linarith
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  refine ⟨hP₁, hP₂, hopt.trans ?_, hfeas.trans ?_⟩
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1p6 (by norm_num : (0 : ℝ) ≤ 96))
      (by positivity : 0 ≤ ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2)
    refine le_trans (by dsimp only [B_h_max]; ring_nf; rfl) (hmul.trans_eq ?_)
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne']; ring
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
    have hγ_nn : 0 ≤ cbar * (m : ℝ) * B_h_max ^ 2 / (τ₂ : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1p6 (by norm_num : (0 : ℝ) ≤ 1152))
      (mul_nonneg hγ_nn (by positivity : 0 ≤ ((N : ℝ) / (τ₁ : ℝ)) * B ^ 2))
    refine le_trans (by dsimp only [B_h_max]; ring_nf; rfl) (hmul.trans_eq ?_)
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne']; ring

end

end Papers.arxiv_2401_10616
