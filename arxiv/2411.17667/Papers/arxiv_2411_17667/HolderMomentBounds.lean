module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.HolderVarianceMoments

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Factorial Root Bound and Prior `2ℓ`-th Moment Estimate (Lemma 5)

Formalizes the factorial ratio estimate `((2ℓ)! / ℓ!)^(1/ℓ) ≤ 4 ℓ / √e` and **Lemma 5
(`\label{prior_moments_lemma}`, Section 4.4 eq. 651 & Appendix Section 7.3 lines 1118--1169)**
of `arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`).

## Main declarations

- `Papers.«arxiv-2411.17667».factorial_ratio_rpow_le`: `((2ℓ)! / ℓ!)^(1/ℓ) ≤ 4 ℓ / √e`.
- `Papers.«arxiv-2411.17667».prior_moment_dataLinearMap_le`: **Lemma 5** bounding
  `(E_{P₀}[⟪u, X w⟫^(2ℓ)])^(1/ℓ) ≤ 4 ℓ N / (√e d)` for unit vectors `u ∈ ℝ^{NK}`.

## Source correspondence

- Lemma 5 (`\label{prior_moments_lemma}`, eqs. 648--652 & lines 1118--1169).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2411_17667

/-! ### 3. Factorial Root Bound and Lemma 5 (`\label{prior_moments_lemma}`) -/

private lemma exp_half_mul_factorial_ratio_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp ((ℓ : ℝ) / 2) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ≤ (4 * (ℓ : ℝ)) ^ ℓ := by
  have hsqrt_e_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
    linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hbern : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
      have hk_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      have hb_gen : ∀ n : ℕ, 1 + (n : ℝ) * (1 / (k : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hn_nn : (0 : ℝ) ≤ 1 + (n : ℝ) * (1 / (k : ℝ)) := by positivity
          calc 1 + ((n + 1 : ℕ) : ℝ) * (1 / (k : ℝ))
              ≤ (1 + (n : ℝ) * (1 / (k : ℝ))) * (1 + 1 / (k : ℝ)) := by
                push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (1 / (k : ℝ)))]
            _ ≤ (1 + 1 / (k : ℝ)) ^ n * (1 + 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right ihn (by positivity)
            _ = (1 + 1 / (k : ℝ)) ^ (n + 1) := by rw [pow_succ]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_ne
      linarith [hb_gen k]
    have hstep_fac : (((2 * (k + 1))! : ℝ) / ((k + 1)! : ℝ)) =
        2 * (2 * (k : ℝ) + 1) * (((2 * k)! : ℝ) / (k ! : ℝ)) := by
      have hnum : ((2 * (k + 1))! : ℝ) =
          (2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * ((2 * k)! : ℝ)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hden : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hnum, hden]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
      have hkf_ne : (k ! : ℝ) ≠ 0 := by positivity
      field_simp [hk1_ne, hkf_ne]
    have hexp_split : Real.exp (((k + 1 : ℕ) : ℝ) / 2) =
        Real.exp (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    have hrhs_split : (4 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) =
        (4 * ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k) * (4 * (k : ℝ)) ^ k := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hbase : 4 * ((k + 1 : ℕ) : ℝ) = 4 * (k : ℝ) * (1 + 1 / (k : ℝ)) := by
        push_cast; field_simp [hk_ne]
      push_cast at hbase ⊢
      rw [pow_succ, hbase, mul_pow]
      ring
    have hratio : Real.exp (1 / 2 : ℝ) * (2 * (2 * (k : ℝ) + 1)) ≤
        4 * ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k := by
      have h1 : Real.exp (1 / 2 : ℝ) * (2 * (2 * (k : ℝ) + 1)) ≤ 2 * (2 * (2 * (k : ℝ) + 1)) := by
        gcongr
      have h2 : 2 * (2 * (2 * (k : ℝ) + 1)) ≤ 4 * ((k : ℝ) + 1) * 2 := by linarith
      have h3 : 4 * ((k : ℝ) + 1) * 2 ≤ 4 * ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k := by
        gcongr
      linarith
    rw [hexp_split, hstep_fac, hrhs_split]
    calc Real.exp (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 2) *
          (2 * (2 * (k : ℝ) + 1) * (((2 * k)! : ℝ) / (k ! : ℝ)))
        = (Real.exp (1 / 2 : ℝ) * (2 * (2 * (k : ℝ) + 1))) *
            (Real.exp ((k : ℝ) / 2) * (((2 * k)! : ℝ) / (k ! : ℝ))) := by ring
      _ ≤ (4 * ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k) * (4 * (k : ℝ)) ^ k :=
          mul_le_mul hratio ih (by positivity) (by positivity)

/-- Stirling-free bound `((2ℓ)! / ℓ!)^(1/ℓ) ≤ 4ℓ / √e` for all `ℓ ≥ 1` (`eq. 1167`). -/
theorem factorial_ratio_rpow_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤ 4 * (ℓ : ℝ) / √(Real.exp 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  have hmain := exp_half_mul_factorial_ratio_le ℓ hℓ
  have hsqrt_e : √(Real.exp 1) = Real.exp (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
    norm_num
  have hpow_e : √(Real.exp 1) ^ ℓ = Real.exp ((ℓ : ℝ) / 2) := by
    rw [hsqrt_e, ← Real.exp_nat_mul]
    congr 1; ring
  have hbound : (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ≤ (4 * (ℓ : ℝ) / √(Real.exp 1)) ^ ℓ := by
    rw [div_pow, hpow_e, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmain
  calc (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ))
      ≤ ((4 * (ℓ : ℝ) / √(Real.exp 1)) ^ ℓ) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbound (by positivity)
    _ = ((4 * (ℓ : ℝ) / √(Real.exp 1)) ^ (ℓ : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
        rw [Real.rpow_natCast]
    _ = 4 * (ℓ : ℝ) / √(Real.exp 1) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hℓ_ne, Real.rpow_one]

private lemma ae_mem_unitLpBall_uniformBodyMeasure (d : ℕ) :
    ∀ᵐ z ∂Convex.uniformBodyMeasure (unitLpBall d 1), z ∈ unitLpBall d 1 := by
  have : IsProbabilityMeasure (Convex.uniformBodyMeasure (unitLpBall d 1)) :=
    isProbabilityMeasure_uniformBodyMeasure_unitLpBall d
  have hm : MeasurableSet (unitLpBall d 1) := (isClosed_unitLpBall d zero_le_one).measurableSet
  rw [ae_iff]
  change Convex.uniformBodyMeasure (unitLpBall d 1) (unitLpBall d 1)ᶜ = 0
  rw [prob_compl_eq_zero_iff hm, Convex.uniformBodyMeasure_def, smul_apply,
    Measure.restrict_apply hm, Set.inter_self, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_pos_unitLpBall_one d).ne'
    (volume_unitLpBall_lt_top d zero_lt_one).ne

private lemma norm_le_one_of_mem_unitLpBall {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ unitLpBall d 1) : ‖z‖ ≤ 1 := by
  rw [mem_unitLpBall_one_iff] at hz
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  calc ∑ j : Fin d, ‖z j‖ ^ 2
      ≤ ∑ j : Fin d, |z j| := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]
        have hle : |z j| ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hz
        nlinarith [abs_nonneg (z j)]
    _ ≤ 1 := hz

/-- **Lemma 5 (`\label{prior_moments_lemma}`, eq. 651)**: For any unit vector `u ∈ ℝ^{NK}` and
integer `ℓ ≥ 1`, `(E_{P₀}[⟪u, X w⟫^(2ℓ)])^(1/ℓ) ≤ 4 ℓ N / (√e d)`. -/
theorem prior_moment_dataLinearMap_le {N K d ℓ : ℕ} (hN : 1 ≤ N) (h₁ : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {u : EuclideanSpace ℝ (Fin N × Fin K)} (hu : ‖u‖ = 1) :
    (∫ w, ⟪u, dataLinearMap x w⟫ ^ (2 * ℓ) ∂continuousPriorMeasure K d) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
      4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by
  let P₀ := continuousPriorMeasure K d
  let μ_ball := Convex.uniformBodyMeasure (unitLpBall d 1)
  have hprob_ball : IsProbabilityMeasure μ_ball :=
    isProbabilityMeasure_uniformBodyMeasure_unitLpBall d
  let v (k : Fin K) : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, u (i, k) • x i
  have hinner_split (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      ⟪u, dataLinearMap x w⟫ = ∑ k : Fin K, ⟪v k, neuronBlock k w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, dataLinearMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, sum_inner, real_inner_smul_left, real_inner_comm (x _)]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hexpand (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      ⟪u, dataLinearMap x w⟫ ^ (2 * ℓ) =
        ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (2 * ℓ),
          (Nat.multinomial Finset.univ r : ℝ) * ∏ k : Fin K, ⟪v k, neuronBlock k w⟫ ^ r k := by
    rw [hinner_split, Finset.sum_pow_eq_sum_piAntidiag]
  have hint_prod (r : Fin K → ℕ) :
      (∫ w, ∏ k : Fin K, ⟪v k, neuronBlock k w⟫ ^ r k ∂continuousPriorMeasure K d) =
        ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ r k ∂μ_ball := by
    let Φ : (Fin K → EuclideanSpace ℝ (Fin d)) → ℝ := fun f ↦ ∏ k : Fin K, ⟪v k, f k⟫ ^ r k
    have hΦ_meas : Measurable Φ := by
      dsimp only [Φ]; fun_prop
    have hmap_meas : Measurable (fun w : EuclideanSpace ℝ (Fin K × Fin d) ↦
        fun k : Fin K ↦ neuronBlock k w) :=
      Measurable.of_eval fun k ↦ (neuronBlock k).continuous.measurable
    change (∫ w, Φ (fun k ↦ neuronBlock k w) ∂continuousPriorMeasure K d) = _
    rw [← integral_map hmap_meas.aemeasurable hΦ_meas.aestronglyMeasurable,
      continuousPriorMeasure_map_neuronBlock K d]
    exact integral_fintype_prod_eq_prod (fun k z ↦ ⟪v k, z⟫ ^ r k)
  -- Odd single-neuron moments vanish by symmetry `z ↦ -z` of `unitLpBall d 1`
  have hodd_vanish {k : Fin K} {m : ℕ} (hm : Odd m) :
      (∫ z, ⟪v k, z⟫ ^ m ∂μ_ball) = 0 := by
    rw [Convex.integral_uniformBodyMeasure_eq, smul_eq_mul]
    have hneg_eq : (∫ z in unitLpBall d 1, ⟪v k, z⟫ ^ m) =
        ∫ z in unitLpBall d 1, ⟪v k, -z⟫ ^ m := by
      have hset : (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' (unitLpBall d 1) =
          unitLpBall d 1 := by
        ext z; simp [mem_unitLpBall_iff]
      have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) volume volume :=
        Measure.measurePreserving_neg volume
      conv_lhs =>
        rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
          (fun z ↦ ⟪v k, z⟫ ^ m) (unitLpBall d 1)]
      rw [hset]
    have hodd_fn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v k, -z⟫ ^ m) =
        fun z ↦ -(⟪v k, z⟫ ^ m) := by
      ext z; rw [inner_neg_right, hm.neg_pow]
    rw [hodd_fn, integral_neg] at hneg_eq
    have hzero : (∫ z in unitLpBall d 1, ⟪v k, z⟫ ^ m) = 0 := by linarith
    rw [hzero, mul_zero]
  -- Even single-neuron moment bound via convexity + Appendix Lemma 7
  let u1 (k : Fin K) : ℝ := ∑ i : Fin N, |u (i, k)|
  have heven_neuron (k : Fin K) (m : ℕ) :
      (∫ z, ⟪v k, z⟫ ^ (2 * m) ∂μ_ball) ≤
        u1 k ^ (2 * m) * ((1 / (d : ℝ) ^ m) * (((2 * m)! : ℝ) / (m ! : ℝ))) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [integral_const]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hu1_nn : 0 ≤ u1 k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rcases hu1_nn.eq_or_lt with hu0 | hu_pos
    · have hv0 : v k = 0 := by
        dsimp only [v]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi0 : |u (i, k)| = 0 :=
          le_antisymm ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
            hu0.symm.le) (abs_nonneg _)
        rw [abs_eq_zero.mp hi0, zero_smul]
      rw [hv0, ← hu0]
      simp [hm0]
    · let α (i : Fin N) : ℝ := |u (i, k)| / u1 k
      let s (i : Fin N) : ℝ := if 0 ≤ u (i, k) then 1 else -1
      have hα_nn (i : Fin N) : 0 ≤ α i := div_nonneg (abs_nonneg _) hu_pos.le
      have hα_sum : ∑ i : Fin N, α i = 1 := by
        dsimp only [α, u1]
        rw [← Finset.sum_div, div_self hu_pos.ne']
      have hcomb (z : EuclideanSpace ℝ (Fin d)) :
          ⟪v k, z⟫ = u1 k * ∑ i : Fin N, α i * ⟪s i • x i, z⟫ := by
        dsimp only [v, α]
        rw [sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_left]
        have hs_eq : |u (i, k)| * s i = u (i, k) := by
          dsimp only [s]; split_ifs with h
          · rw [abs_of_nonneg h, mul_one]
          · rw [abs_of_neg (not_le.mp h)]; ring
        have hu1_ne : u1 k ≠ 0 := hu_pos.ne'
        calc u (i, k) * ⟪x i, z⟫ = |u (i, k)| * s i * ⟪x i, z⟫ := by rw [hs_eq]
          _ = u1 k * (|u (i, k)| / u1 k * (s i * ⟪x i, z⟫)) := by
              field_simp [hu1_ne]
      have hpt (z : EuclideanSpace ℝ (Fin d)) :
          ⟪v k, z⟫ ^ (2 * m) ≤ u1 k ^ (2 * m) * ∑ i : Fin N, α i * ⟪s i • x i, z⟫ ^ (2 * m) := by
        rw [hcomb z, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu_pos.le _)
        have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ (2 * m)) :=
          (even_two_mul m).convexOn_pow
        simpa only [smul_eq_mul] using
          hconv.map_sum_le (fun i _ ↦ hα_nn i) hα_sum (fun i _ ↦ Set.mem_univ _)
      have hint_z : Integrable (fun z ↦ ⟪v k, z⟫ ^ (2 * m)) μ_ball :=
        Integrable.of_bound ((innerSL ℝ (v k)).continuous.pow (2 * m)).aestronglyMeasurable
          (‖v k‖ ^ (2 * m)) (by
            filter_upwards [ae_mem_unitLpBall_uniformBodyMeasure d] with z hz
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_real_inner_le_norm _ _).trans (by
                simpa using mul_le_mul_of_nonneg_left
                  (norm_le_one_of_mem_unitLpBall hz) (norm_nonneg (v k)))) _)
      have hint_i0 (i : Fin N) :
          Integrable (fun z ↦ ⟪s i • x i, z⟫ ^ (2 * m)) μ_ball :=
        Integrable.of_bound
          ((innerSL ℝ (s i • x i)).continuous.pow (2 * m)).aestronglyMeasurable
          (‖s i • x i‖ ^ (2 * m)) (by
            filter_upwards [ae_mem_unitLpBall_uniformBodyMeasure d] with z hz
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_real_inner_le_norm _ _).trans (by
                simpa using mul_le_mul_of_nonneg_left
                  (norm_le_one_of_mem_unitLpBall hz) (norm_nonneg (s i • x i)))) _)
      have hint_i (i : Fin N) :
          Integrable (fun z ↦ α i * ⟪s i • x i, z⟫ ^ (2 * m)) μ_ball :=
        (hint_i0 i).const_mul _
      have hint_rhs : Integrable
          (fun z ↦ u1 k ^ (2 * m) * ∑ i : Fin N, α i * ⟪s i • x i, z⟫ ^ (2 * m)) μ_ball :=
        (integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul _
      calc ∫ z, ⟪v k, z⟫ ^ (2 * m) ∂μ_ball
          ≤ ∫ z, u1 k ^ (2 * m) * ∑ i : Fin N, α i * ⟪s i • x i, z⟫ ^ (2 * m) ∂μ_ball :=
            integral_mono hint_z hint_rhs hpt
        _ = u1 k ^ (2 * m) * ∑ i : Fin N, α i * ∫ z, ⟪s i • x i, z⟫ ^ (2 * m) ∂μ_ball := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
            simp_rw [integral_const_mul]
        _ ≤ u1 k ^ (2 * m) * ∑ i : Fin N, α i *
              ((1 / (d : ℝ) ^ m) * (((2 * m)! : ℝ) / (m ! : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (pow_nonneg hu_pos.le _)
            refine mul_le_mul_of_nonneg_left (moment_inner_uniformUnitLpBall_le h₁ hm1 fun j ↦ ?_)
              (hα_nn i)
            simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
            have hs_abs : |s i| = 1 := by dsimp only [s]; split_ifs <;> norm_num
            rw [hs_abs, one_mul]
            exact hx i j
        _ = u1 k ^ (2 * m) * ((1 / (d : ℝ) ^ m) * (((2 * m)! : ℝ) / (m ! : ℝ))) := by
            rw [← Finset.sum_mul, hα_sum, one_mul]
  -- Combine across `k : Fin K`
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun r _ ↦ by
    refine Integrable.const_mul ?_ _
    obtain ⟨M_r, hM_r⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (by fun_prop : Continuous fun w ↦ ∏ k : Fin K, ⟪v k, neuronBlock k w⟫ ^ r k).continuousOn
    refine Integrable.of_mem_Icc (-M_r) M_r
      (by fun_prop : Continuous fun w ↦ ∏ k : Fin K, ⟪v k, neuronBlock k w⟫ ^ r
        k).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM_r w hw)]
  simp_rw [integral_const_mul, hint_prod]
  let S_even_K : Finset (Fin K → ℕ) :=
    (Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ).map
      ⟨(2 • ·), nsmul_right_injective two_ne_zero⟩
  have hS_sub_K : S_even_K ⊆ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (2 * ℓ) := by
    intro r hr
    rw [Finset.mem_map] at hr
    rcases hr with ⟨m, hm, rfl⟩
    rw [Finset.mem_piAntidiag] at hm ⊢
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ k : Fin K, 2 * m k = 2 * ℓ
    rw [← Finset.mul_sum, show ∑ k : Fin K, m k = ℓ from hm.1]
  have hsum_even_K :
      (∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (2 * ℓ),
        (Nat.multinomial Finset.univ r : ℝ) * ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ r k ∂μ_ball) =
      ∑ r ∈ S_even_K,
        (Nat.multinomial Finset.univ r : ℝ) * ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ r k ∂μ_ball := by
    symm
    refine Finset.sum_subset hS_sub_K fun r hr hnot ↦ ?_
    have hnot_all_even : ¬ ∀ k : Fin K, Even (r k) := by
      intro hall
      apply hnot
      rw [Finset.mem_map]
      refine ⟨fun k ↦ r k / 2, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · have hsum : 2 * ∑ k : Fin K, r k / 2 = 2 * ℓ := by
          rw [Finset.mul_sum, ← (Finset.mem_piAntidiag.mp hr).1]
          exact Finset.sum_congr rfl fun k _ ↦ by obtain ⟨a, ha⟩ := hall k; omega
        omega
      · ext k; obtain ⟨a, ha⟩ := hall k; simp [ha]; omega
    push Not at hnot_all_even
    rcases hnot_all_even with ⟨k, hk⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (hodd_vanish hk), mul_zero]
  rw [hsum_even_K, Finset.sum_map]
  have hmoment_le :
      (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
        (Nat.multinomial Finset.univ (2 • m) : ℝ) *
          ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball) ≤
      (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) * (∑ k : Fin K, u1 k ^ 2) ^ ℓ := by
    have hterm_K (m : Fin K → ℕ)
        (hm : m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ) :
        (Nat.multinomial Finset.univ (2 • m) : ℝ) *
          ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball ≤
        (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) *
          ((Nat.multinomial Finset.univ m : ℝ) * ∏ k : Fin K, (u1 k ^ 2) ^ m k) := by
      rw [Finset.mem_piAntidiag] at hm
      have hprod_le : (∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball) ≤
          ∏ k : Fin K, (u1 k ^ (2 * m k) *
            ((1 / (d : ℝ) ^ m k) * (((2 * m k)! : ℝ) / ((m k)! : ℝ)))) := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
        · refine integral_nonneg fun z ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, pow_mul]
          exact pow_nonneg (sq_nonneg _) _
        · simpa only [Pi.smul_apply, smul_eq_mul] using heven_neuron k (m k)
      have hmult_2m : (Nat.multinomial Finset.univ (2 • m) : ℝ) *
          (∏ k : Fin K, (((2 * m k)! : ℝ))) = ((2 * ℓ)! : ℝ) := by
        have hnat := Nat.multinomial_spec Finset.univ (2 • m)
        have hsum2 : ∑ k : Fin K, (2 • m) k = 2 * ℓ := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, show ∑ k : Fin K, m k = ℓ from hm.1]
        rw [hsum2, mul_comm] at hnat
        exact_mod_cast hnat
      have hmult_m : (Nat.multinomial Finset.univ m : ℝ) *
          (∏ k : Fin K, ((m k)! : ℝ)) = (ℓ ! : ℝ) := by
        have hnat := Nat.multinomial_spec Finset.univ m
        rw [hm.1, mul_comm] at hnat
        exact_mod_cast hnat
      have hprod_split : (∏ k : Fin K, (u1 k ^ (2 * m k) *
            ((1 / (d : ℝ) ^ m k) * (((2 * m k)! : ℝ) / ((m k)! : ℝ))))) =
          (∏ k : Fin K, (u1 k ^ 2) ^ m k) * (1 / (d : ℝ) ^ ℓ) *
            ((∏ k : Fin K, (((2 * m k)! : ℝ))) / (∏ k : Fin K, ((m k)! : ℝ))) := by
        simp_rw [pow_mul, Finset.prod_mul_distrib, Finset.prod_div_distrib,
          Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, show ∑ k : Fin K, m k = ℓ from hm.1]
        ring
      calc (Nat.multinomial Finset.univ (2 • m) : ℝ) *
            ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball
          ≤ (Nat.multinomial Finset.univ (2 • m) : ℝ) *
              ∏ k : Fin K, (u1 k ^ (2 * m k) *
                ((1 / (d : ℝ) ^ m k) * (((2 * m k)! : ℝ) / ((m k)! : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (1 / (d : ℝ) ^ ℓ) *
              (((Nat.multinomial Finset.univ (2 • m) : ℝ) *
                  ∏ k : Fin K, (((2 * m k)! : ℝ))) /
                (∏ k : Fin K, ((m k)! : ℝ))) *
              ∏ k : Fin K, (u1 k ^ 2) ^ m k := by
            rw [hprod_split]; ring
        _ = (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) /
              ((Nat.multinomial Finset.univ m : ℝ)⁻¹ * (ℓ ! : ℝ))) *
              ∏ k : Fin K, (u1 k ^ 2) ^ m k := by
            have hmn_ne : (Nat.multinomial Finset.univ m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
            have hprod_ne : (∏ k : Fin K, ((m k)! : ℝ)) ≠ 0 := by positivity
            rw [hmult_2m, ← hmult_m]
            field_simp [hmn_ne, hprod_ne]
        _ = (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) *
              ((Nat.multinomial Finset.univ m : ℝ) * ∏ k : Fin K, (u1 k ^ 2) ^ m k) := by
            have hmn_ne : (Nat.multinomial Finset.univ m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
            field_simp [hmn_ne]
    calc ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
          (Nat.multinomial Finset.univ (2 • m) : ℝ) *
            ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball
        ≤ ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
            (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) *
              ((Nat.multinomial Finset.univ m : ℝ) * ∏ k : Fin K, (u1 k ^ 2) ^ m k) :=
          Finset.sum_le_sum hterm_K
      _ = (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) *
            ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
              (Nat.multinomial Finset.univ m : ℝ) * ∏ k : Fin K, (u1 k ^ 2) ^ m k := by
          rw [← Finset.mul_sum]
      _ = (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) * (∑ k : Fin K, u1 k ^ 2) ^ ℓ := by
          rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hu1_sq_le : ∑ k : Fin K, u1 k ^ 2 ≤ (N : ℝ) := by
    have hcs (k : Fin K) : u1 k ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, u (i, k) ^ 2 := by
      dsimp only [u1]
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ |u (i, k)|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
      exact hsq
    calc ∑ k : Fin K, u1 k ^ 2 ≤ ∑ k : Fin K, (N : ℝ) * ∑ i : Fin N, u (i, k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcs k
      _ = (N : ℝ) * ∑ k : Fin K, ∑ i : Fin N, u (i, k) ^ 2 := by rw [← Finset.mul_sum]
      _ = (N : ℝ) * ‖u‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      _ = (N : ℝ) := by rw [hu, one_pow, mul_one]
  have h_tot :
      (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
        (Nat.multinomial Finset.univ (2 • m) : ℝ) *
          ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball) ≤
      ((N : ℝ) / (d : ℝ)) ^ ℓ * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) := by
    refine hmoment_le.trans ?_
    rw [div_pow]
    have hpow_le : (∑ k : Fin K, u1 k ^ 2) ^ ℓ ≤ (N : ℝ) ^ ℓ :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu1_sq_le ℓ
    calc (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) * (∑ k : Fin K, u1 k ^ 2) ^ ℓ
        ≤ (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) * (N : ℝ) ^ ℓ := by gcongr
      _ = (N : ℝ) ^ ℓ / (d : ℝ) ^ ℓ * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) := by ring
  have h_int_nn : 0 ≤ ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
      (Nat.multinomial Finset.univ (2 • m) : ℝ) *
        ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball := by
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ integral_nonneg fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  calc (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) ℓ,
        (Nat.multinomial Finset.univ (2 • m) : ℝ) *
          ∏ k : Fin K, ∫ z, ⟪v k, z⟫ ^ ((2 • m) k) ∂μ_ball) ^ ((1 : ℝ) / (ℓ : ℝ))
      ≤ (((N : ℝ) / (d : ℝ)) ^ ℓ * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ))) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
        Real.rpow_le_rpow h_int_nn h_tot (by positivity)
    _ = (((N : ℝ) / (d : ℝ)) ^ (ℓ : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) *
          (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
    _ = ((N : ℝ) / (d : ℝ)) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hℓ_ne, Real.rpow_one]
    _ ≤ ((N : ℝ) / (d : ℝ)) * (4 * (ℓ : ℝ) / √(Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (factorial_ratio_rpow_le hℓ) (by positivity)
    _ = 4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by ring

end Papers.arxiv_2411_17667

end
