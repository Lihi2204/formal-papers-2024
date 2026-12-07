module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v3), https://arxiv.org/abs/2404.01436v3.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2404_01436.Integrability
import Mathlib.Tactic

/-!
# Recursive Second-Moment Bounds (Lemma 3 / Appendix C and Logarithmic/Square-Root Bounds)

This module formalizes Stage II (Lemma 3, Appendix C `\label{proof:lemma2}`)
and the companion square-root and logarithmic second-moment expectation bounds (Equations (25),
(26), (46), and Appendix G) of Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for
RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*,
arXiv:2404.01436 (v3).

The main recursive Jensen inequality holds identically for both RMSProp (`β₁ = 0`) and Adam
(`0 < β₁ < √β₂ < 1`), since the update of `v_t` depends only on `β₂` and `g_t`.

## Main declarations

* `Papers.arxiv_2404_01436.rmspropAdamConst`: The Stage II constant
  `c = √ζ + d √(D₀ + ‖v₀‖)` (Section 3, Appendix C, Appendix D, Appendix H).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_sqrt_mul_secondMoment_add_le`:
  General recursive Jensen bound on `𝔼[√(a v_{k,i} + b)]` for any `a, b ≥ 0`.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_sqrt_beta2_secondMoment_le`:
  Coordinate bound on `𝔼[√(β₂ v_{t-1,i})]` (Equation (25)).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_sqrt_secondMoment_le` and
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_log_secondMoment_le`:
  Unscaled bounds on `𝔼[√(v_{T,i})]` and `𝔼[log(v_{T,i})]` (Equation (46)).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.sum_expect_sqrt_secondMoment_prev_le`:
  Time-summed bound on `∑_{t=1}^T 𝔼[√(v_{t-1,i})]` used in Appendix G (Equation (49)).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.avg_expect_sqrt_secondMoment_le`:
  Lemma 3 (`\label{lemma:2}`, Appendix C `\label{proof:lemma2}`):
  `(1 / T) ∑_{t=1}^T 𝔼[√(β₂ ‖v_{t-1}‖ + ζ)] ≤ c + (2 √(d D₁) / √(1 - β₂)) *`
  `((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])`.

## Source correspondence

* Constant `c` (Section 3) ↔ `Papers.arxiv_2404_01436.rmspropAdamConst`
* Equation (25) ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_sqrt_beta2_secondMoment_le`
* Lemma 3 (`\label{lemma:2}`, Appendix C `\label{proof:lemma2}`, Equation (26)
  `\label{eq:3recursive2}`) ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.avg_expect_sqrt_secondMoment_le`
* Equation (46) ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_log_secondMoment_le`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-- Constant `c = √ζ + d √(D₀ + ‖v₀‖)` bounding the noise-and-initialization contribution to the
expected square-root second moment. -/
noncomputable def rmspropAdamConst (d : ℕ) (ζ D₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ζ + (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖)

theorem rmspropAdamConst_def (d : ℕ) (ζ D₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    rmspropAdamConst d ζ D₀ v₀ = Real.sqrt ζ + (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) := rfl

theorem rmspropAdamConst_nonneg (d : ℕ) (ζ D₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rmspropAdamConst d ζ D₀ v₀ := by
  unfold rmspropAdamConst
  positivity

/-- A finite sum of integrable real-valued functions is integrable. -/
theorem integrable_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (fun ω => ∑ i ∈ s, F i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω ℝ ν
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Bochner integral over finite sums of integrable real-valued functions. -/
theorem integral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    ∫ ω, (∑ i ∈ s, F i ω) ∂ν = ∑ i ∈ s, ∫ ω, F i ω ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | @insert a s ha ih =>
    have ha_int : Integrable (F a) ν := hF a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω => ∑ i ∈ s, F i ω) ν :=
      integrable_finset_sum_fn s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hx' : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hy' : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    Real.sqrt (∑ i ∈ s, u i) ≤ ∑ i ∈ s, Real.sqrt (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    exact le_trans (sqrt_add_le_sqrt_add_sqrt ha0 (Finset.sum_nonneg hs0))
      (add_le_add_right (ih hs0) (Real.sqrt (u a)))

private lemma sum_range_sqrt_beta2_pow_le {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j) ≤ 2 / (1 - β₂) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set r := Real.sqrt β₂
  have hr0 : 0 ≤ r := Real.sqrt_nonneg β₂
  have hr1 : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hβ₂0 hβ₂1
  have hr_sq : r ^ 2 = β₂ := Real.sq_sqrt hβ₂0
  have htele : (1 - r) * ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j) = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hrpow : Real.sqrt (β₂ ^ n) = r ^ n := by
        have h1 : β₂ ^ n = (r ^ n) ^ 2 := by
          rw [← hr_sq, ← pow_mul, mul_comm 2, pow_mul]
        rw [h1, Real.sqrt_sq (pow_nonneg hr0 _)]
      rw [hrpow, pow_succ]
      ring
  have hgeom : (1 - r) * ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j) ≤ 1 := by
    have : 0 ≤ r ^ K := pow_nonneg hr0 K
    linarith
  have hmul : (1 + r) * ((1 - r) * ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j)) ≤ (1 + r) * 1 :=
    mul_le_mul_of_nonneg_left hgeom (by linarith)
  have hprod : (1 + r) * ((1 - r) * ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j)) =
      (1 - β₂) * ∑ j ∈ Finset.range K, Real.sqrt (β₂ ^ j) := by
    nlinarith [hr_sq]
  rw [le_div_iff₀ h1β₂, mul_comm]
  linarith

private lemma sum_Icc_convolution_zero_le_mul_sum (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ t, 0 ≤ a t) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range (t - 1), w j * a (t - 1 - j) ≤
      (∑ j ∈ Finset.range T, w j) * (∑ s ∈ Finset.Icc 1 T, a s) := by
  have hexact : ∀ m : ℕ,
      ∑ t ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (t - 1), w j * a (t - 1 - j) =
        ∑ s ∈ Finset.Icc 1 m, a s * (∑ j ∈ Finset.range (m - s), w j) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_insert hnot]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero,
        zero_add]
      have hsplit : ∑ s ∈ Finset.Icc 1 k, a s * ∑ j ∈ Finset.range (k + 1 - s), w j =
          ∑ s ∈ Finset.Icc 1 k, a s * w (k - s) +
            ∑ s ∈ Finset.Icc 1 k, a s * ∑ j ∈ Finset.range (k - s), w j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
        have hsub : k + 1 - s = (k - s) + 1 := by omega
        rw [hsub, Finset.sum_range_succ, mul_add, add_comm]
      rw [hsplit]
      congr 1
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < k := Finset.mem_range.mp hj₁
        have h2 : j₂ < k := Finset.mem_range.mp hj₂
        omega
      · intro s hs
        have hs1 := (Finset.mem_Icc.mp hs).1
        have hsk := (Finset.mem_Icc.mp hs).2
        exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hsub : k - (k - j) = j := by omega
        rw [hsub, mul_comm]
  rw [hexact T, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [mul_comm (∑ j ∈ Finset.range T, w j) (a s)]
  refine mul_le_mul_of_nonneg_left ?_ (ha s)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw j)
  intro j hj
  have hj' : j < T - s := Finset.mem_range.mp hj
  exact Finset.mem_range.mpr (by omega)

namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- General recursive Jensen inequality for `𝔼[√(a v_{k,i} + b)]`: for any `a, b ≥ 0`, `k : ℕ`,
and `i : Fin d`,
`𝔼[√(a v_{k,i} + b)] ≤ √(a β₂^k v_{0,i} + b + a (1 - β₂^k) D₀) +`
`∑_{j=0}^{k-1} √(a β₂^j (1 - β₂) D₁) 𝔼[|∂_i f(x_{k-j})|]`. -/
theorem expect_sqrt_mul_secondMoment_add_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 ≤ v₀ j)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (i : Fin d) (k : ℕ) :
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ∫ ω, Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b) ∂μ ≤
        Real.sqrt (a * β₂ ^ k * v₀ i + b + a * (1 - β₂ ^ k) * D₀) +
          ∑ j ∈ Finset.range k,
            Real.sqrt (a * β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k - j)) i| ∂μ := by
  induction k with
  | zero =>
    intro a b _ _
    simp only [adamSecondMoment_zero, pow_zero, mul_one, sub_self, mul_zero, zero_mul, add_zero,
      Finset.range_zero, Finset.sum_empty, integral_const, probReal_univ, one_smul, le_refl]
  | succ k ih =>
    intro a b ha hb
    have h1β₂ : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
    have hZ_int : Integrable
        (fun ω => Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) (k + 1) i + b)) μ :=
      h.integrable_sqrt_mul_secondMoment_add (k + 1) (fun hs _ => h.integrable_sq hs)
        hv₀ hβ₂ hβ₂1 ha hb i
    have hZ_cond : ∀ ω, Integrable
        (fun ω' => Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + b))
        (κ (k + 1) ω) := fun ω => by
      have := h.isProb (Nat.succ_pos k) ω
      exact h.integrable_sqrt_mul_secondMoment_add (k + 1)
        (fun hs hst => h.integrable_sq_cond_of_le hs hst ω) hv₀ hβ₂ hβ₂1 ha hb i
    set a' : ℝ := a * β₂
    set b' : ℝ := b + a * (1 - β₂) * D₀
    have ha' : 0 ≤ a' := mul_nonneg ha hβ₂
    have hb' : 0 ≤ b' := by positivity
    have hW1_int : Integrable
        (fun ω => Real.sqrt (a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b')) μ :=
      h.integrable_sqrt_mul_secondMoment_add k (fun hs _ => h.integrable_sq hs)
        hv₀ hβ₂ hβ₂1 ha' hb' i
    have hW2_int : Integrable
        (fun ω => |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i|) μ :=
      h.integrable_abs_grad_apply (Nat.succ_pos k) i
    have hcond_step : ∀ ω,
        ∫ ω', Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + b)
            ∂(κ (k + 1) ω) ≤
          Real.sqrt (a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b') +
            Real.sqrt (a * (1 - β₂) * D₁) *
              |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i| := by
      intro ω
      have := h.isProb (Nat.succ_pos k) ω
      have hvk_nonneg : 0 ≤ adamSecondMoment β₂ v₀ (fun s => g s ω) k i :=
        adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂ hβ₂1 k i
      let U : Ω → ℝ := fun ω' =>
        a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b +
          a * (1 - β₂) * (g (k + 1) ω' i) ^ 2
      have hU_nonneg : ∀ ω', 0 ≤ U ω' := fun ω' => by
        dsimp only [U]
        positivity
      have hU_int : Integrable U (κ (k + 1) ω) :=
        (integrable_const _).add ((h.integrable_sq_cond (Nat.succ_pos k) ω i).const_mul _)
      have hae_eq : ∀ᵐ ω' ∂(κ (k + 1) ω),
          Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + b) =
            Real.sqrt (U ω') := by
        filter_upwards [h.ae_past_trajectories_eq (Nat.succ_pos k) ω] with ω' hω'
        have hvk_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k i =
            adamSecondMoment β₂ v₀ (fun s => g s ω) k i := by
          have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
              adamSecondMoment β₂ v₀ (fun s => g s ω) k := hω'.2.1
          rw [hv_eq]
        rw [adamSecondMoment_succ_apply, hvk_eq]
        congr 1
        dsimp only [U, a']
        ring
      have hsqrtU_int : Integrable (fun ω' => Real.sqrt (U ω')) (κ (k + 1) ω) :=
        (hZ_cond ω).congr hae_eq
      rw [integral_congr_ae hae_eq]
      have hjensen := integral_sqrt_le_sqrt_integral (κ (k + 1) ω) hU_nonneg hU_int hsqrtU_int
      have hU_eval : ∫ ω', U ω' ∂(κ (k + 1) ω) =
          a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b +
            a * (1 - β₂) * ∫ ω', (g (k + 1) ω' i) ^ 2 ∂(κ (k + 1) ω) := by
        dsimp only [U]
        rw [integral_add (integrable_const _)
            ((h.integrable_sq_cond (Nat.succ_pos k) ω i).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      have hvar := h.affine_variance (Nat.succ_pos k) ω i
      have hU_le : ∫ ω', U ω' ∂(κ (k + 1) ω) ≤
          (a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b') +
            a * (1 - β₂) * D₁ *
              (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 := by
        rw [hU_eval]
        have hmul := mul_le_mul_of_nonneg_left hvar (mul_nonneg ha h1β₂)
        dsimp only [b']
        linarith
      have hsqrt_mono : Real.sqrt (∫ ω', U ω' ∂(κ (k + 1) ω)) ≤
          Real.sqrt ((a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b') +
            a * (1 - β₂) * D₁ *
              (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2) :=
        Real.sqrt_le_sqrt hU_le
      have hsplit := sqrt_add_le_sqrt_add_sqrt
        (show 0 ≤ a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b' by positivity)
        (show 0 ≤ a * (1 - β₂) * D₁ *
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 by positivity)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs] at hsplit
      exact le_trans (le_trans hjensen hsqrt_mono) hsplit
    have hW_int : Integrable (fun ω =>
        Real.sqrt (a' * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + b') +
          Real.sqrt (a * (1 - β₂) * D₁) *
            |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i|) μ :=
      hW1_int.add (hW2_int.const_mul _)
    have houter := h.expect_le_of_cond_le (Nat.succ_pos k) hZ_int hZ_cond hW_int hcond_step
    rw [integral_add hW1_int (hW2_int.const_mul _), integral_const_mul] at houter
    have hih := ih ha' hb'
    have hconst_eq : a' * β₂ ^ k * v₀ i + b' + a' * (1 - β₂ ^ k) * D₀ =
        a * β₂ ^ (k + 1) * v₀ i + b + a * (1 - β₂ ^ (k + 1)) * D₀ := by
      dsimp only [a', b']
      rw [pow_succ']
      ring
    rw [hconst_eq] at hih
    have hsum_eq :
        ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (a * β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1 - j)) i| ∂μ =
          (∑ j ∈ Finset.range k,
            Real.sqrt (a' * β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k - j)) i| ∂μ) +
          Real.sqrt (a * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i| ∂μ := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : a * β₂ ^ (j + 1) * (1 - β₂) * D₁ = a' * β₂ ^ j * (1 - β₂) * D₁ := by
        dsimp only [a']
        rw [pow_succ']
        ring
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hpow, hsub]
    linarith

/-- Recursive coordinate bound on `𝔼[√(β₂ v_{t-1,i})]` in terms of `√(D₀ + ‖v₀‖)` and past expected
coordinate gradient magnitudes. -/
theorem expect_sqrt_beta2_secondMoment_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 ≤ v₀ j)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (t : ℕ) (i : Fin d) :
    ∫ ω, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ ≤
      Real.sqrt (D₀ + ‖v₀‖) +
        ∑ j ∈ Finset.Icc 1 (t - 1),
          Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ := by
  have hgen := h.expect_sqrt_mul_secondMoment_add_le hD₀ hD₁ hv₀ hβ₂ hβ₂1 i (t - 1) hβ₂ le_rfl
  simp only [add_zero] at hgen
  have hconst_le : Real.sqrt (β₂ * β₂ ^ (t - 1) * v₀ i + β₂ * (1 - β₂ ^ (t - 1)) * D₀) ≤
      Real.sqrt (D₀ + ‖v₀‖) := by
    apply Real.sqrt_le_sqrt
    have hpow_le : β₂ ^ (t - 1) ≤ 1 := pow_le_one₀ hβ₂ hβ₂1
    have hpow_nonneg : 0 ≤ β₂ ^ (t - 1) := pow_nonneg hβ₂ _
    have h1 : β₂ * β₂ ^ (t - 1) ≤ 1 := by nlinarith
    have h2 : β₂ * (1 - β₂ ^ (t - 1)) ≤ 1 := by nlinarith
    have h3 : β₂ * β₂ ^ (t - 1) * v₀ i ≤ ‖v₀‖ :=
      le_trans (mul_le_of_le_one_left (hv₀ i) h1) (apply_le_norm v₀ i)
    have h4 : β₂ * (1 - β₂ ^ (t - 1)) * D₀ ≤ D₀ := mul_le_of_le_one_left hD₀ h2
    linarith
  have hsum_eq :
      ∑ j ∈ Finset.range (t - 1),
          Real.sqrt (β₂ * β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1 - j)) i| ∂μ =
        ∑ j ∈ Finset.Icc 1 (t - 1),
          Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj2 := (Finset.mem_Icc.mp hj).2
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have hpow : β₂ * β₂ ^ j = β₂ ^ (j + 1) := by rw [pow_succ']
      have hsub : t - 1 - j = t - (j + 1) := by omega
      rw [hpow, hsub]
  linarith

/-- Unscaled coordinate bound on `𝔼[√(v_{T,i})]`:
`𝔼[√(v_{T,i})] ≤ √(D₀ + v_{0,i}) + ∑_{t=1}^T √((1 - β₂) D₁) 𝔼[|∂_i f(x_t)|]`. -/
theorem expect_sqrt_secondMoment_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 ≤ v₀ j)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (T : ℕ) (i : Fin d) :
    ∫ ω, Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) ∂μ ≤
      Real.sqrt (D₀ + v₀ i) +
        ∑ t ∈ Finset.Icc 1 T,
          Real.sqrt ((1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
  have hgen := h.expect_sqrt_mul_secondMoment_add_le hD₀ hD₁ hv₀ hβ₂ hβ₂1 i T zero_le_one le_rfl
  simp only [one_mul, add_zero] at hgen
  have hconst_le : Real.sqrt (β₂ ^ T * v₀ i + (1 - β₂ ^ T) * D₀) ≤ Real.sqrt (D₀ + v₀ i) := by
    apply Real.sqrt_le_sqrt
    have hpow_le : β₂ ^ T ≤ 1 := pow_le_one₀ hβ₂ hβ₂1
    have hpow_nonneg : 0 ≤ β₂ ^ T := pow_nonneg hβ₂ _
    have h1 : β₂ ^ T * v₀ i ≤ v₀ i := mul_le_of_le_one_left (hv₀ i) hpow_le
    have h2 : (1 - β₂ ^ T) * D₀ ≤ D₀ := mul_le_of_le_one_left hD₀ (by linarith)
    linarith
  have hsum_le :
      ∑ j ∈ Finset.range T,
          Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (T - j)) i| ∂μ ≤
        ∑ t ∈ Finset.Icc 1 T,
          Real.sqrt ((1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
    have hterm :
        ∑ j ∈ Finset.range T,
            Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (T - j)) i| ∂μ ≤
          ∑ j ∈ Finset.range T,
            Real.sqrt ((1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (T - j)) i| ∂μ := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => abs_nonneg _)
      apply Real.sqrt_le_sqrt
      have hpow_le : β₂ ^ j ≤ 1 := pow_le_one₀ hβ₂ hβ₂1
      have h1β₂ : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1
      have hprod : 0 ≤ (1 - β₂) * D₁ := mul_nonneg h1β₂ hD₁
      calc β₂ ^ j * (1 - β₂) * D₁ = β₂ ^ j * ((1 - β₂) * D₁) := by ring
        _ ≤ 1 * ((1 - β₂) * D₁) := mul_le_mul_of_nonneg_right hpow_le hprod
        _ = (1 - β₂) * D₁ := one_mul _
    refine le_trans hterm (le_of_eq ?_)
    refine Finset.sum_bij (fun j _ => T - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro t ht
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht2 := (Finset.mem_Icc.mp ht).2
      exact ⟨T - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  linarith

/-- Logarithmic second-moment expectation bound:
`𝔼[log(v_{T,i})] ≤ 2 √(D₀ + v_{0,i}) + ∑_{t=1}^T 2 √((1 - β₂) D₁) 𝔼[|∂_i f(x_t)|]`. -/
theorem expect_log_secondMoment_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 < v₀ j)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (T : ℕ) (i : Fin d) :
    ∫ ω, Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) ∂μ ≤
      2 * Real.sqrt (D₀ + v₀ i) +
        ∑ t ∈ Finset.Icc 1 T,
          2 * Real.sqrt ((1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
  have hlog_int : Integrable (fun ω => Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i)) μ :=
    h.integrable_log_secondMoment T (fun hs _ => h.integrable_sq hs) hv₀ hβ₂ hβ₂1 i
  have hsqrt_int :
      Integrable (fun ω => Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i)) μ := by
    simpa only [one_mul, add_zero] using
      h.integrable_sqrt_mul_secondMoment_add T (fun hs _ => h.integrable_sq hs)
        (fun j => (hv₀ j).le) hβ₂.le hβ₂1 zero_le_one le_rfl i
  have hpt : ∀ ω, Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) ≤
      2 * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) := fun ω =>
    log_le_two_mul_sqrt (adamSecondMoment_pos (fun s => g s ω) hv₀ hβ₂ hβ₂1 T i)
  have hmono := integral_mono hlog_int (hsqrt_int.const_mul 2) hpt
  rw [integral_const_mul] at hmono
  have hsqrt_le := h.expect_sqrt_secondMoment_le hD₀ hD₁ (fun j => (hv₀ j).le) hβ₂.le hβ₂1 T i
  have hsum_mul : 2 * ∑ t ∈ Finset.Icc 1 T,
      Real.sqrt ((1 - β₂) * D₁) *
        ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ =
      ∑ t ∈ Finset.Icc 1 T,
        2 * Real.sqrt ((1 - β₂) * D₁) *
          ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- Time-summed unscaled coordinate second-moment bound:
`∑_{t=1}^T 𝔼[√(v_{t-1,i})] ≤ T √(D₀ + v_{0,i}) + (2 √D₁ / √(1 - β₂)) ∑_{t=1}^T 𝔼[|∂_i f(x_t)|]`. -/
theorem sum_expect_sqrt_secondMoment_prev_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 ≤ v₀ j)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (T : ℕ) (i : Fin d) :
    ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ ≤
      (T : ℝ) * Real.sqrt (D₀ + v₀ i) +
        (2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) *
          ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ ≤
        Real.sqrt (D₀ + v₀ i) +
          ∑ j ∈ Finset.range (t - 1),
            Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1 - j)) i| ∂μ := by
    intro t _
    have hgen := h.expect_sqrt_mul_secondMoment_add_le hD₀ hD₁ hv₀ hβ₂ hβ₂1.le i (t - 1)
      zero_le_one le_rfl
    simp only [one_mul, add_zero] at hgen
    have hconst_le : Real.sqrt (β₂ ^ (t - 1) * v₀ i + (1 - β₂ ^ (t - 1)) * D₀) ≤
        Real.sqrt (D₀ + v₀ i) := by
      apply Real.sqrt_le_sqrt
      have hpow_le : β₂ ^ (t - 1) ≤ 1 := pow_le_one₀ hβ₂ hβ₂1.le
      have hpow_nonneg : 0 ≤ β₂ ^ (t - 1) := pow_nonneg hβ₂ _
      have h1 : β₂ ^ (t - 1) * v₀ i ≤ v₀ i := mul_le_of_le_one_left (hv₀ i) hpow_le
      have h2 : (1 - β₂ ^ (t - 1)) * D₀ ≤ D₀ := mul_le_of_le_one_left hD₀ (by linarith)
      linarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hconv := sum_Icc_convolution_zero_le_mul_sum
    (fun j => Real.sqrt (β₂ ^ j * (1 - β₂) * D₁))
    (fun t => ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ)
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => integral_nonneg fun ω => abs_nonneg _) T
  have hfactor : ∑ j ∈ Finset.range T, Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) =
      Real.sqrt ((1 - β₂) * D₁) * ∑ j ∈ Finset.range T, Real.sqrt (β₂ ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg h1β₂.le hD₁),
      show β₂ ^ j * (1 - β₂) * D₁ = (1 - β₂) * D₁ * β₂ ^ j by ring]
  have hgeom := sum_range_sqrt_beta2_pow_le hβ₂ hβ₂1 T
  have hcoeff_le : ∑ j ∈ Finset.range T, Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) ≤
      2 * Real.sqrt D₁ / Real.sqrt (1 - β₂) := by
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg ((1 - β₂) * D₁))
    have hrhs : Real.sqrt ((1 - β₂) * D₁) * (2 / (1 - β₂)) =
        2 * Real.sqrt D₁ / Real.sqrt (1 - β₂) := by
      rw [Real.sqrt_mul h1β₂.le]
      have hsq : Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂) = 1 - β₂ := Real.mul_self_sqrt h1β₂.le
      have hs_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β₂
      rw [eq_div_iff hs_pos.ne']
      calc Real.sqrt (1 - β₂) * Real.sqrt D₁ * (2 / (1 - β₂)) * Real.sqrt (1 - β₂)
          = 2 * Real.sqrt D₁ * ((Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂)) / (1 - β₂)) := by ring
        _ = 2 * Real.sqrt D₁ := by rw [hsq, div_self h1β₂.ne', mul_one]
    rwa [hrhs] at hmul
  have hconv_le := le_trans hconv (mul_le_mul_of_nonneg_right hcoeff_le
    (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => abs_nonneg _))
  linarith

/-- Time-averaged growth bound on the square-root second moment under coordinate-wise affine noise
variance alone (valid identically for RMSProp and Adam):
`(1 / T) ∑_{t=1}^T 𝔼[√(β₂ ‖v_{t-1}‖ + ζ)] ≤`
`c + (2 √(d D₁) / √(1 - β₂)) * ((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])`,
where `c = √ζ + d √(D₀ + ‖v₀‖)`. -/
theorem avg_expect_sqrt_secondMoment_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 ≤ ζ)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      rmspropAdamConst d ζ D₀ v₀ +
        (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hstep1 : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
        Real.sqrt ζ + ∑ i : Fin d,
          ∫ ω, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ := by
    intro t _
    have hpt : ∀ ω,
        Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ≤
          Real.sqrt ζ + ∑ i : Fin d,
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) := fun ω => by
      have hnorm : ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ ≤
          ∑ i : Fin d, adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i := by
        calc ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖
            ≤ ∑ i : Fin d, |adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i| :=
              norm_le_sum_abs _
          _ = ∑ i : Fin d, adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i :=
              Finset.sum_congr rfl fun i _ =>
                abs_of_nonneg (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂ hβ₂1.le (t - 1) i)
      have hmul_sum : β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ ≤
          ∑ i : Fin d, β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hnorm hβ₂
      have hsum_nonneg : 0 ≤ ∑ i : Fin d, β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg hβ₂ (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂ hβ₂1.le (t - 1) i)
      calc Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ)
          ≤ Real.sqrt ((∑ i : Fin d, β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) + ζ) :=
            Real.sqrt_le_sqrt (by linarith)
        _ ≤ Real.sqrt (∑ i : Fin d, β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) +
              Real.sqrt ζ := sqrt_add_le_sqrt_add_sqrt hsum_nonneg hζ
        _ ≤ (∑ i : Fin d, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i)) +
              Real.sqrt ζ :=
            add_le_add_left (sqrt_finset_sum_le Finset.univ _ fun i _ =>
              mul_nonneg hβ₂
                (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂ hβ₂1.le (t - 1) i)) _
        _ = Real.sqrt ζ +
              ∑ i : Fin d, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) :=
            add_comm _ _
    have hint_lhs := h.integrable_sqrt_norm_secondMoment_add (t - 1)
      (fun hs _ => h.integrable_sq hs) hv₀ hβ₂ hβ₂1.le hζ
    have hint_coord : ∀ i : Fin d,
        Integrable (fun ω => Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i))
          μ := fun i => by
      simpa only [add_zero] using
        h.integrable_sqrt_mul_secondMoment_add (t - 1) (fun hs _ => h.integrable_sq hs)
          hv₀ hβ₂ hβ₂1.le hβ₂ le_rfl i
    have hint_sum : Integrable
        (fun ω => ∑ i : Fin d,
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i)) μ :=
      integrable_finset_sum_fn Finset.univ fun i _ => hint_coord i
    have hint_rhs : Integrable (fun ω => Real.sqrt ζ +
        ∑ i : Fin d, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i)) μ :=
      (integrable_const (Real.sqrt ζ)).add hint_sum
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
      integral_finset_sum_fn Finset.univ (fun i _ => hint_coord i)] at hmono
    exact hmono
  have hsum1 : ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      (T : ℝ) * rmspropAdamConst d ζ D₀ v₀ +
        ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 (t - 1),
          Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ := by
    have hle1 := Finset.sum_le_sum hstep1
    have hle2 : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          ∫ ω, Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (Real.sqrt (D₀ + ‖v₀‖) +
            ∑ j ∈ Finset.Icc 1 (t - 1),
              Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
                ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
        h.expect_sqrt_beta2_secondMoment_le hD₀ hD₁ hv₀ hβ₂ hβ₂1.le t i
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show T + 1 - 1 = T by omega, nsmul_eq_mul] at hle1
    have hsplit : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        (Real.sqrt (D₀ + ‖v₀‖) +
          ∑ j ∈ Finset.Icc 1 (t - 1),
            Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ) =
        (T : ℝ) * ((d : ℝ) * Real.sqrt (D₀ + ‖v₀‖)) +
          ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 (t - 1),
            Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      rw [Finset.sum_comm]
    rw [rmspropAdamConst_def]
    linarith
  have hconv : ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 (t - 1),
        Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
          ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ ≤
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) *
        ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ := by
    have hper_i : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 (t - 1),
          Real.sqrt (β₂ ^ j * (1 - β₂) * D₁) *
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - j)) i| ∂μ ≤
        (2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) *
          ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := fun i =>
      sum_Icc_convolution_sqrt_beta2_le hβ₂ hβ₂1 hD₁
        (fun t => ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ)
        (fun _ => integral_nonneg fun ω => abs_nonneg _) T
    have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun i _ => hper_i i
    rw [← Finset.mul_sum] at hsum_i
    have hgrad_sum_le : ∀ t ∈ Finset.Icc 1 T,
        ∑ i : Fin d, ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ ≤
          Real.sqrt (d : ℝ) *
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ := by
      intro t ht_mem
      have ht : 1 ≤ t := (Finset.mem_Icc.mp ht_mem).1
      have hint_i : ∀ i : Fin d, Integrable
          (fun ω => |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ := fun i =>
        h.integrable_abs_grad_apply ht i
      have hint_n : Integrable
          (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) μ :=
        h.integrable_norm_grad ht
      have hint_s : Integrable
          (fun ω => ∑ i : Fin d, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ :=
        integrable_finset_sum_fn Finset.univ fun i _ => hint_i i
      have hmono := integral_mono hint_s (hint_n.const_mul (Real.sqrt (d : ℝ)))
        (fun ω => sum_abs_le_sqrt_d_mul_norm _)
      rw [integral_finset_sum_fn Finset.univ (fun i _ => hint_i i), integral_const_mul] at hmono
      exact hmono
    have hsum_t := Finset.sum_le_sum hgrad_sum_le
    rw [← Finset.mul_sum, Finset.sum_comm] at hsum_t
    have hcoeff_nonneg : 0 ≤ 2 * Real.sqrt D₁ / Real.sqrt (1 - β₂) := by positivity
    have hcomb := le_trans hsum_i (mul_le_mul_of_nonneg_left hsum_t hcoeff_nonneg)
    have hcoeff_eq : (2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * Real.sqrt (d : ℝ) =
        2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d)]
      ring
    rwa [← mul_assoc, hcoeff_eq] at hcomb
  have htotal : ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      (T : ℝ) * rmspropAdamConst d ζ D₀ v₀ +
        (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) *
          ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left htotal (one_div_nonneg.mpr hT_pos.le)
  have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * rmspropAdamConst d ζ D₀ v₀) =
      rmspropAdamConst d ζ D₀ v₀ := by
    field_simp [hT_pos.ne']
  rw [mul_add, hcancel] at hdiv
  linarith

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
