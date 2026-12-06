module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19359.Defs
public import TauCeti.Probability.Renewal.Exponential.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Measure Normalization, Poisson-Difference CDFs, and Alternating Renewal Correspondence

Exact normalization (`IsProbabilityMeasure`) of `transitMeasureAA`, `transitMeasureAB`, and
`transitMeasureA`, exact CDF formulas on `[0, s]`, and `ProbabilityTheory.HasLaw` correspondences
for the alternating exponential renewal / telegraph process starting in `A` (`transitMeasureAA`),
starting in `B` (`transitMeasureAB`), and starting in `A` with probability `ω` and `B` with
probability `1 - ω` (`transitMeasureA`), from `arXiv:2412.19359v1` (Sections 2.1 & 2.5.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open TauCeti.Probability (arrival arrival_def arrival_zero arrival_succ monotone_arrival
  aemeasurable_arrival arrival_congr_ae renewalCountNat renewalCountNat_def renewalCount_def
  le_renewalCountNat_iff lt_arrival_renewalCountNat_succ arrival_renewalCountNat_le
  measurable_renewalCountNat renewalCountNat_comp ae_tendsto_arrival_atTop_of_expMeasure
  hasLaw_arrival_gammaMeasure hasLaw_renewalCountNat_poissonMeasure pos_of_hasLaw_expMeasure
  ae_pos_expMeasure nnrealExpMeasure nnrealExpMeasure_def isProbabilityMeasure_nnrealExpMeasure)
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2412_19359

/-! ### Poisson weights, partial sums, and Poisson-difference CDFs -/

private def pW (r : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.exp (-r * x) * (r * x) ^ k / (k ! : ℝ)
private def pP (r : ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), pW r j x
private lemma pW_nn {r x : ℝ} (h : 0 ≤ r * x) (k : ℕ) : 0 ≤ pW r k x := by rw [pW]; positivity
private lemma pP_nn {r x : ℝ} (h : 0 ≤ r * x) (k : ℕ) : 0 ≤ pP r k x :=
  Finset.sum_nonneg fun _ _ ↦ pW_nn h _
private lemma pP_le_one {r x : ℝ} (h : 0 ≤ r * x) (k : ℕ) : pP r k x ≤ 1 := by
  rw [show pP r k x = Real.exp (-(r * x)) * ∑ j ∈ Finset.range (k + 1), (r * x) ^ j / (j ! : ℝ)
    by simp only [pP, pW, Finset.mul_sum, neg_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg h _) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

private lemma pW_norm_le {r x R : ℝ} (hx : |x| ≤ R) (k : ℕ) :
    ‖pW r k x‖ ≤ Real.exp (|r| * R) * (|r| * R) ^ k / (k ! : ℝ) := by
  have hrx : |r * x| ≤ |r| * R := (abs_mul r x).symm ▸ mul_le_mul_of_nonneg_left hx (abs_nonneg r)
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  rw [Real.norm_eq_abs, pW, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by simpa [abs_neg, neg_mul] using hrx))) (pow_le_pow_left₀ (abs_nonneg _) hrx k)
    (by positivity) (Real.exp_nonneg _)) (by positivity)
private lemma pP_norm_le {r x R : ℝ} (hx : |x| ≤ R) (k : ℕ) :
    ‖pP r k x‖ ≤ Real.exp (2 * (|r| * R)) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  calc ‖pP r k x‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖pW r j x‖ := norm_sum_le _ _
    _ ≤ Real.exp (|r| * R) * ∑ j ∈ Finset.range (k + 1), (|r| * R) ^ j / (j ! : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by simpa [mul_div_assoc] using pW_norm_le hx j
    _ ≤ Real.exp (2 * (|r| * R)) := by
        rw [two_mul, Real.exp_add]; exact mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg (by positivity) _) (Real.exp_nonneg _)
private lemma hasDerivAt_pW (r : ℝ) (k : ℕ) (t : ℝ) : HasDerivAt (fun x ↦ pW r k x)
    (r * ((if k = 0 then 0 else pW r (k - 1) t) - pW r k t)) t := by
  cases k with
  | zero =>
    rw [show (fun x ↦ pW r 0 x) = fun x ↦ Real.exp (-r * x) by ext x; simp [pW]]
    exact ((hasDerivAt_id t).const_mul (-r)).exp.congr_deriv (by simp [pW]; ring)
  | succ m =>
    have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
      simpa [neg_mul] using ((hasDerivAt_id t).const_mul (-r)).exp
    have hpow : HasDerivAt (fun x ↦ (r * x) ^ (m + 1) / ((m + 1)! : ℝ))
        (((m + 1 : ℕ) : ℝ) * (r * t) ^ m * r / ((m + 1)! : ℝ)) t := by
      simpa using (((hasDerivAt_id t).const_mul r).pow (m + 1)).div_const ((m + 1)! : ℝ)
    rw [show (fun x ↦ pW r (m + 1) x) = fun x ↦ Real.exp (-r * x) *
        ((r * x) ^ (m + 1) / ((m + 1)! : ℝ)) by ext x; simp [pW, mul_div_assoc]]
    refine (hexp.mul hpow).congr_deriv ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, pW,
      Nat.factorial_succ]; push_cast
    have hm : (m ! : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
private lemma hasDerivAt_pP_sub (β s : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ pP β k (s - x)) (β * pW β k (s - t)) t := by
  have hsub : HasDerivAt (fun x ↦ s - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub s
  induction k with
  | zero => exact (((hasDerivAt_pW β 0 (s - t)).comp t hsub).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [pP])).congr_deriv (by simp)
  | succ k ih => exact ((ih.add ((hasDerivAt_pW β (k + 1) (s - t)).comp t hsub
      )).congr_of_eventuallyEq (.of_forall fun x ↦ by
      simp [pP, Finset.sum_range_succ])).congr_deriv (by simp; ring)
private lemma telescope_diff_partial (a : ℕ → ℝ) (β y : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (a k - a (k + 1)) * pP β k y =
      (∑ k ∈ Finset.range (N + 1), a k * pW β k y) - a (N + 1) * pP β N y := by
  induction N with
  | zero => simp [pP, sub_mul]
  | succ n ih =>
    have hp : pP β (n + 1) y = pP β n y + pW β (n + 1) y := by simp [pP, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih, hp]
    conv_rhs => rw [Finset.sum_range_succ]
    ring

/-- Cumulative Poisson-difference CDF starting in `A`: `P(N_B(s - u) < N_A(u))`. -/
@[expose] def poissonDiffCdfAA (α β u s : ℝ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-α * u) * (α * u) ^ (k + 1) / ((k + 1)! : ℝ)) *
    (∑ j ∈ Finset.range (k + 1), Real.exp (-β * (s - u)) * (β * (s - u)) ^ j / (j ! : ℝ))
theorem poissonDiffCdfAA_def (α β u s : ℝ) : poissonDiffCdfAA α β u s =
    ∑' k : ℕ, (Real.exp (-α * u) * (α * u) ^ (k + 1) / ((k + 1)! : ℝ)) *
      (∑ j ∈ Finset.range (k + 1), Real.exp (-β * (s - u)) * (β * (s - u)) ^ j / (j ! : ℝ)) := rfl
/-- Cumulative Poisson-difference CDF starting in `B`: `P(N_B(s - u) ≤ N_A(u))`. -/
@[expose] def poissonDiffCdfAB (α β u s : ℝ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-α * u) * (α * u) ^ k / (k ! : ℝ)) *
    (∑ j ∈ Finset.range (k + 1), Real.exp (-β * (s - u)) * (β * (s - u)) ^ j / (j ! : ℝ))
theorem poissonDiffCdfAB_def (α β u s : ℝ) : poissonDiffCdfAB α β u s =
    ∑' k : ℕ, (Real.exp (-α * u) * (α * u) ^ k / (k ! : ℝ)) *
      (∑ j ∈ Finset.range (k + 1), Real.exp (-β * (s - u)) * (β * (s - u)) ^ j / (j ! : ℝ)) := rfl
@[simp] theorem poissonDiffCdfAA_zero_left (α β s : ℝ) : poissonDiffCdfAA α β 0 s = 0 := by
  simp [poissonDiffCdfAA_def]
private lemma hasSum_pW_one (r x : ℝ) : HasSum (fun k : ℕ ↦ pW r k x) 1 := by
  have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (r * x)).mul_left
    (Real.exp (-r * x))
  rw [show (fun k : ℕ ↦ Real.exp (-r * x) * ((r * x) ^ k / (k ! : ℝ))) = fun k ↦ pW r k x from
    funext fun k ↦ by simp [pW, mul_div_assoc], ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero] at hexp; exact hexp
@[simp] theorem poissonDiffCdfAA_self (α β s : ℝ) :
    poissonDiffCdfAA α β s s = 1 - Real.exp (-α * s) := by
  have hp0 : ∀ k, pP β k 0 = 1 := fun k ↦ by
    simp [pP, fun j ↦ show pW β j 0 = if j = 0 then 1 else 0 by cases j <;> simp [pW]]
  change ∑' k : ℕ, pW α (k + 1) s * pP β k (s - s) = _
  simp only [sub_self, hp0, mul_one]
  have hshift := (hasSum_nat_add_iff' 1).2 (hasSum_pW_one α s)
  rw [Finset.sum_range_one, pW, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one] at hshift; exact hshift.tsum_eq
private lemma summable_pW_bound (r R : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (|r| * R) * (|r| * R) ^ k / (k ! : ℝ)) := by
  convert (Real.summable_pow_div_factorial (|r| * R)).mul_left (Real.exp (|r| * R)) using 1
  ext; ring
private lemma summable_pW_mul_pP (r₁ r₂ x y : ℝ) (j : ℕ) :
    Summable (fun k : ℕ ↦ pW r₁ (k + j) x * pP r₂ k y) :=
  (((summable_pW_bound r₁ |x|).comp_injective (add_left_injective j)).mul_right
    (Real.exp (2 * (|r₂| * |y|)))).of_norm_bounded fun k ↦
    (norm_mul _ _).trans_le (mul_le_mul (pW_norm_le le_rfl (k + j)) (pP_norm_le le_rfl k)
      (norm_nonneg _) ((norm_nonneg _).trans (pW_norm_le le_rfl (k + j))))
private lemma sum_poisson_complement (α β u y : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), pW α k u * pP β k y) +
      (∑ j ∈ Finset.range N, pW β (j + 1) y * pP α j u) = pP α N u * pP β N y := by
  induction N with
  | zero => simp [pP]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦ pW β (j + 1) y * pP α j u),
      show pP α (n + 1) u = pP α n u + pW α (n + 1) u by simp [pP, Finset.sum_range_succ],
      show pP β (n + 1) y = pP β n y + pW β (n + 1) y by simp [pP, Finset.sum_range_succ]]
    linarith [ih]
private lemma poissonDiffCdfAB_add_AA_eq_one (α β u s : ℝ) :
    poissonDiffCdfAB α β u s + poissonDiffCdfAA β α (s - u) s = 1 := by
  have hlhs : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), pW α k u * pP β k (s - u)) +
      (∑ j ∈ Finset.range N, pW β (j + 1) (s - u) * pP α j u)) atTop
      (𝓝 (poissonDiffCdfAB α β u s + poissonDiffCdfAA β α (s - u) s)) := by
    change Tendsto _ _ (𝓝 ((∑' k, pW α k u * pP β k (s - u)) +
      (∑' k, pW β (k + 1) (s - u) * pP α k (s - (s - u)))))
    rw [show s - (s - u) = u by ring]
    exact ((summable_pW_mul_pP α β u (s - u) 0).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).add (summable_pW_mul_pP β α (s - u) u 1).hasSum.tendsto_sum_nat
  have hrhs : Tendsto (fun N : ℕ ↦ pP α N u * pP β N (s - u)) atTop (𝓝 1) := by
    simpa [pP] using ((hasSum_pW_one α u).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul
      ((hasSum_pW_one β (s - u)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  simp_rw [sum_poisson_complement] at hlhs; exact tendsto_nhds_unique hlhs hrhs
@[simp] theorem poissonDiffCdfAB_zero_left (α β s : ℝ) :
    poissonDiffCdfAB α β 0 s = Real.exp (-β * s) := by
  have h := poissonDiffCdfAB_add_AA_eq_one α β 0 s; rw [sub_zero, poissonDiffCdfAA_self] at h
  linarith
@[simp] theorem poissonDiffCdfAB_self (α β s : ℝ) : poissonDiffCdfAB α β s s = 1 := by
  have h := poissonDiffCdfAB_add_AA_eq_one α β s s; rw [sub_self, poissonDiffCdfAA_zero_left] at h
  linarith
theorem continuous_poissonDiffCdfAA (α β s : ℝ) :
    Continuous fun u ↦ poissonDiffCdfAA α β u s := by
  rw [continuous_iff_continuousAt]; intro x; let R : ℝ := |x| + 1
  have hcW : ∀ r j, Continuous (pW r j) := fun r j ↦ by unfold pW; fun_prop
  change ContinuousAt (fun u ↦ ∑' k, pW α (k + 1) u * pP β k (s - u)) x
  refine (continuousOn_tsum (s := Ioo (x - 1) (x + 1)) (fun k ↦ Continuous.continuousOn
    ((hcW α (k + 1)).mul ((continuous_finsetSum (Finset.range (k + 1))
      fun j _ ↦ hcW β j).comp (continuous_const.sub continuous_id))))
    (((summable_pW_bound α R).comp_injective Nat.succ_injective).mul_right
      (Real.exp (2 * (|β| * (|s| + R))))) fun k u hu ↦ ?_).continuousAt
    (Ioo_mem_nhds (by linarith) (by linarith))
  have huR : |u| ≤ R :=
    abs_le.2 ⟨by linarith [hu.1, neg_abs_le x], by linarith [hu.2, le_abs_self x]⟩
  exact (norm_mul _ _).trans_le (mul_le_mul (pW_norm_le huR (k + 1))
    (pP_norm_le ((abs_sub s u).trans (add_le_add le_rfl huR)) k) (norm_nonneg _)
    ((norm_nonneg _).trans (pW_norm_le huR (k + 1))))
theorem continuous_poissonDiffCdfAB (α β s : ℝ) :
    Continuous fun u ↦ poissonDiffCdfAB α β u s := by
  rw [show (fun u ↦ poissonDiffCdfAB α β u s) = fun u ↦ 1 - poissonDiffCdfAA β α (s - u) s from
    funext fun u ↦ eq_sub_of_add_eq (poissonDiffCdfAB_add_AA_eq_one α β u s)]
  exact continuous_const.sub
    ((continuous_poissonDiffCdfAA β α s).comp (continuous_const.sub continuous_id))
theorem tendsto_poissonDiffCdfAA_nhdsLT (α β s : ℝ) :
    Tendsto (fun u ↦ poissonDiffCdfAA α β u s) (𝓝[<] s) (𝓝 (1 - Real.exp (-α * s))) :=
  ((continuous_poissonDiffCdfAA α β s).continuousAt (x := s)).tendsto.mono_left
    nhdsWithin_le_nhds |>.trans_eq (congrArg 𝓝 (poissonDiffCdfAA_self α β s))
theorem tendsto_poissonDiffCdfAB_nhdsLT (α β s : ℝ) :
    Tendsto (fun u ↦ poissonDiffCdfAB α β u s) (𝓝[<] s) (𝓝 1) :=
  ((continuous_poissonDiffCdfAB α β s).continuousAt (x := s)).tendsto.mono_left
    nhdsWithin_le_nhds |>.trans_eq (congrArg 𝓝 (poissonDiffCdfAB_self α β s))

/-! ### Termwise differentiation to `transitDensityAA` and `transitDensityAB` -/

private lemma hasSum_besselI_terms {α β u s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : u ∈ Ioo 0 s) :
    HasSum (fun k : ℕ ↦ α * pW α k u * pW β k (s - u))
      (Real.exp (-α * u - β * (s - u)) * (α * Real.besselI 0 (2 * √(α * β * u * (s - u))))) ∧
    HasSum (fun k : ℕ ↦ β * pW α (k + 1) u * pW β k (s - u))
      (Real.exp (-α * u - β * (s - u)) *
        (√(α * β * u / (s - u)) * Real.besselI 1 (2 * √(α * β * u * (s - u))))) := by
  have hsu : 0 < s - u := sub_pos.2 hu.2; have hc : 0 ≤ α * β * u := by positivity [hu.1.le]
  have harg : √(α * β * u * (s - u)) ^ 2 = α * β * u * (s - u) :=
    Real.sq_sqrt (by positivity [hu.1.le, hsu.le])
  have hpow : ∀ k : ℕ, (2 * √(α * β * u * (s - u)) / 2) ^ (2 * k) =
      (α * u) ^ k * (β * (s - u)) ^ k := fun k ↦ by
    rw [mul_div_cancel_left₀ _ two_ne_zero, pow_mul, harg, ← mul_pow]; congr 1; ring
  have hexp : Real.exp (-α * u - β * (s - u)) =
      Real.exp (-α * u) * (Real.exp (β * (s - u)))⁻¹ := by rw [Real.exp_sub, div_eq_mul_inv]
  have hsq : √(α * β * u / (s - u)) * √(α * β * u * (s - u)) = α * β * u := by
    rw [← Real.sqrt_mul (div_nonneg hc hsu.le), mul_comm (α * β * u) (s - u), ← mul_assoc,
      div_mul_cancel₀ _ hsu.ne', ← sq, Real.sqrt_sq hc]
  refine ⟨?_, ?_⟩
  · have h0 := (Real.hasSum_besselI_natCast 0 (2 * √(α * β * u * (s - u)))).mul_left
      (Real.exp (-α * u - β * (s - u)) * α)
    simp only [Nat.cast_zero, add_zero] at h0; convert h0 using 1
    · ext k; rw [hpow k, pW, pW, hexp, show (-β * (s - u) : ℝ) = -(β * (s - u)) by ring,
        Real.exp_neg]; simp_rw [div_eq_mul_inv, mul_inv]; ring
    · ring
  · have h1 := (Real.hasSum_besselI_natCast 1 (2 * √(α * β * u * (s - u)))).mul_left
      (Real.exp (-α * u - β * (s - u)) * √(α * β * u / (s - u)))
    simp only [Nat.cast_one] at h1; convert h1 using 1
    · ext k; rw [pow_add, pow_one, hpow k, mul_div_cancel_left₀ _ two_ne_zero, pW, pW, hexp,
        show (-β * (s - u) : ℝ) = -(β * (s - u)) by ring, Real.exp_neg, pow_succ]
      calc β * (Real.exp (-α * u) * ((α * u) ^ k * (α * u)) / ((k + 1)! : ℝ)) *
            ((Real.exp (β * (s - u)))⁻¹ * (β * (s - u)) ^ k / (k ! : ℝ))
          = Real.exp (-α * u) * (Real.exp (β * (s - u)))⁻¹ * (α * β * u) *
              ((α * u) ^ k * (β * (s - u)) ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ))) := by ring
        _ = Real.exp (-α * u) * (Real.exp (β * (s - u)))⁻¹ *
              (√(α * β * u / (s - u)) * √(α * β * u * (s - u))) *
              ((α * u) ^ k * (β * (s - u)) ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ))) := by rw [hsq]
        _ = _ := by ring
    · ring
private lemma pW_le_of_Ioo {r t s : ℝ} (hr : 0 ≤ r) (ht : t ∈ Ioo 0 s) (k : ℕ) :
    pW r k t ≤ (r * s) ^ k / (k ! : ℝ) := by
  have hrt : 0 ≤ r * t := mul_nonneg hr ht.1.le
  rw [pW]; exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (pow_nonneg hrt k)
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans
    (pow_le_pow_left₀ hrt (mul_le_mul_of_nonneg_left ht.2.le hr) k)) (by positivity)
theorem hasDerivAt_poissonDiffCdfAA {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : u ∈ Ioo 0 s) :
    HasDerivAt (fun t ↦ poissonDiffCdfAA α β t s) (transitDensityAA α β u s) u := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ pW α (k + 1) t * pP β k (s - t)
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    α * (pW α k t - pW α (k + 1) t) * pP β k (s - t) + β * pW α (k + 1) t * pW β k (s - t)
  let M : ℕ → ℝ := fun k ↦ α * ((α * s) ^ k / (k ! : ℝ) +
    (α * s) ^ (k + 1) / ((k + 1)! : ℝ)) + β * ((α * s) ^ (k + 1) / ((k + 1)! : ℝ))
  have h0 := Real.summable_pow_div_factorial (α * s)
  have hM : Summable M := ((h0.add (h0.comp_injective Nat.succ_injective)).mul_left α).add
    ((h0.comp_injective Nat.succ_injective).mul_left β)
  have hg : ∀ k y, y ∈ Ioo 0 s → HasDerivAt (g k) (g' k y) y := fun k y _ ↦
    ((hasDerivAt_pW α (k + 1) y).mul (hasDerivAt_pP_sub β s k y)).congr_deriv (by simp; ring)
  have hg' : ∀ k y, y ∈ Ioo 0 s → ‖g' k y‖ ≤ M k := fun k y hy ↦ by
    have hby : 0 ≤ β * (s - y) := mul_nonneg hβ (sub_nonneg.2 hy.2.le)
    have hay : ∀ j, 0 ≤ pW α j y := fun j ↦ pW_nn (mul_nonneg hα hy.1.le) j
    have hP1 := pP_le_one hby k; rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (pP_nn hby k)]
      exact (mul_le_of_le_one_right (by positivity) hP1).trans (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add ((abs_of_nonneg (hay k)).symm ▸ pW_le_of_Ioo hα hy k)
          ((abs_of_nonneg (hay (k + 1))).symm ▸ pW_le_of_Ioo hα hy (k + 1)))) hα)
    · rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (hay (k + 1)),
        abs_of_nonneg (pW_nn hby k)]
      exact (mul_le_of_le_one_right (mul_nonneg hβ (hay (k + 1))) ((Finset.single_le_sum
        (fun j _ ↦ pW_nn hby j) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hP1)).trans
        (mul_le_mul_of_nonneg_left (pW_le_of_Ioo hα hy (k + 1)) hβ)
  have hbu : 0 ≤ β * (s - u) := mul_nonneg hβ (sub_nonneg.2 hu.2.le)
  have hau : 0 ≤ α * u := mul_nonneg hα hu.1.le
  have hg0 : Summable fun k ↦ g k u := (h0.comp_injective Nat.succ_injective).of_nonneg_of_le
    (fun k ↦ mul_nonneg (pW_nn hau (k + 1)) (pP_nn hbu k)) fun k ↦ (mul_le_of_le_one_right
      (pW_nn hau (k + 1)) (pP_le_one hbu k)).trans (pW_le_of_Ioo hα hu (k + 1))
  have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), g' k u) atTop
      (𝓝 (transitDensityAA α β u s)) := by
    have ht : Tendsto (fun k : ℕ ↦ pW α (k + 1) u) atTop (𝓝 0) :=
      ((h0.of_nonneg_of_le (pW_nn hau) (pW_le_of_Ioo hα hu)).tendsto_atTop_zero).comp
        (tendsto_add_atTop_nat 1)
    have hbdry : Tendsto (fun N : ℕ ↦ α * pW α (N + 1) u * pP β N (s - u)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_) (by simpa using ht.const_mul α))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hα,
        abs_of_nonneg (pW_nn hau (N + 1)), abs_of_nonneg (pP_nn hbu N)]
      exact mul_le_of_le_one_right (mul_nonneg hα (pW_nn hau (N + 1))) (pP_le_one hbu N)
    rw [show (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), g' k u) = fun N : ℕ ↦
        ((∑ k ∈ Finset.range (N + 1), α * pW α k u * pW β k (s - u)) -
          α * pW α (N + 1) u * pP β N (s - u)) +
        (∑ k ∈ Finset.range (N + 1), β * pW α (k + 1) u * pW β k (s - u)) from by
      ext N; simp only [g', Finset.sum_add_distrib]
      simpa [mul_sub, sub_mul, mul_assoc] using congrArg
        (· + ∑ k ∈ Finset.range (N + 1), β * pW α (k + 1) u * pW β k (s - u))
        (telescope_diff_partial (fun k ↦ α * pW α k u) β (s - u) N),
      transitDensityAA_of_mem hu, mul_add]
    obtain ⟨hsum0, hsum1⟩ := hasSum_besselI_terms hα hβ hu
    simpa [sub_zero] using (((hsum0.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      hbdry).add (hsum1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  rw [← tendsto_nhds_unique ((hM.of_norm_bounded fun k ↦ hg' k u hu).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) htend_rhs]
  exact hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hg hg' hu hg0 hu
theorem hasDerivAt_poissonDiffCdfAB {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : u ∈ Ioo 0 s) :
    HasDerivAt (fun t ↦ poissonDiffCdfAB α β t s) (transitDensityAB α β u s) u := by
  have hsu : s - u ∈ Ioo 0 s := ⟨sub_pos.2 hu.2, sub_lt_self s hu.1⟩
  have hsub : HasDerivAt (fun t ↦ s - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub s
  refine (((hasDerivAt_poissonDiffCdfAA hβ hα hsu).comp u hsub).const_sub 1
    |>.congr_of_eventuallyEq (.of_forall fun t ↦
      eq_sub_of_add_eq (poissonDiffCdfAB_add_AA_eq_one α β t s))).congr_deriv ?_
  rw [transitDensityAA_of_mem hsu, transitDensityAB_of_mem hu,
    show s - (s - u) = u by ring, show -β * (s - u) - α * u = -α * u - β * (s - u) by ring,
    show β * α * (s - u) * u = α * β * u * (s - u) by ring,
    show β * α * (s - u) / u = α * β * (s - u) / u by ring]; ring

/-! ### FTC normalization, `IsProbabilityMeasure`, `transitProbaA`, and exact CDFs -/

private lemma intOn_and_eq_Ioo {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : Continuous F)
    (hf_nn : ∀ t, 0 ≤ f t) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) :
    IntegrableOn f (Ioo a b) ∧ ∫ ℓ in Ioo a b, f ℓ = F b - F a := by
  have hint : IntervalIntegrable f volume a b :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg hF.continuousOn
      (fun x hx ↦ hderiv x (by simpa [min_eq_left hab, max_eq_right hab] using hx))
      (fun _ _ ↦ hf_nn _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF.continuousOn hderiv hint]
private lemma int_AA {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    IntegrableOn (fun ℓ ↦ transitDensityAA α β ℓ s) (Ioo 0 s) ∧
      ∫ ℓ in Ioo 0 s, transitDensityAA α β ℓ s = 1 - Real.exp (-α * s) := by
  simpa [poissonDiffCdfAA_self, poissonDiffCdfAA_zero_left] using intOn_and_eq_Ioo hs
    (continuous_poissonDiffCdfAA α β s) (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s)
    (fun _ ht ↦ hasDerivAt_poissonDiffCdfAA hα hβ ht)
private lemma int_AB {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    IntegrableOn (fun ℓ ↦ transitDensityAB α β ℓ s) (Ioo 0 s) ∧
      ∫ ℓ in Ioo 0 s, transitDensityAB α β ℓ s = 1 - Real.exp (-β * s) := by
  simpa [poissonDiffCdfAB_self, poissonDiffCdfAB_zero_left] using intOn_and_eq_Ioo hs
    (continuous_poissonDiffCdfAB α β s) (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s)
    (fun _ ht ↦ hasDerivAt_poissonDiffCdfAB hα hβ ht)
theorem integrableOn_transitDensityAA {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    IntegrableOn (fun ℓ ↦ transitDensityAA α β ℓ s) (Ioo 0 s) := (int_AA hα hβ hs).1
theorem integral_Ioo_transitDensityAA {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    ∫ ℓ in Ioo 0 s, transitDensityAA α β ℓ s = 1 - Real.exp (-α * s) := (int_AA hα hβ hs).2
theorem integrableOn_transitDensityAB {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    IntegrableOn (fun ℓ ↦ transitDensityAB α β ℓ s) (Ioo 0 s) := (int_AB hα hβ hs).1
theorem integral_Ioo_transitDensityAB {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    ∫ ℓ in Ioo 0 s, transitDensityAB α β ℓ s = 1 - Real.exp (-β * s) := (int_AB hα hβ hs).2
private lemma isProb_dirac_wd {r x s : ℝ} {f : ℝ → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hnn : ∀ ℓ, 0 ≤ f ℓ) (hsupp : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0) (hint : IntegrableOn f (Ioo 0 s))
    (hval : ∫ ℓ in Ioo 0 s, f ℓ = 1 - Real.exp (-r * s)) :
    IsProbabilityMeasure (ENNReal.ofReal (Real.exp (-r * s)) • Measure.dirac x +
      volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ x), mul_one,
    withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.integrable_of_forall_notMem_eq_zero hsupp)
      (ae_of_all _ hnn), ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, hval,
    ← ENNReal.ofReal_add (Real.exp_pos _).le
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith)))]; simp
theorem isProbabilityMeasure_transitMeasureAA {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) : IsProbabilityMeasure (transitMeasureAA α β s) :=
  transitMeasureAA_def α β s ▸ isProb_dirac_wd hα hs (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s)
    (fun _ hℓ ↦ transitDensityAA_of_notMem hℓ) (integrableOn_transitDensityAA hα hβ hs)
    (integral_Ioo_transitDensityAA hα hβ hs)
theorem isProbabilityMeasure_transitMeasureAB {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) : IsProbabilityMeasure (transitMeasureAB α β s) :=
  transitMeasureAB_def α β s ▸ isProb_dirac_wd hβ hs (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s)
    (fun _ hℓ ↦ transitDensityAB_of_notMem hℓ) (integrableOn_transitDensityAB hα hβ hs)
    (integral_Ioo_transitDensityAB hα hβ hs)
theorem isProbabilityMeasure_transitMeasureA {α β ω s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hs : 0 ≤ s) :
    IsProbabilityMeasure (transitMeasureA α β ω s) := by
  have hAA := isProbabilityMeasure_transitMeasureAA hα hβ hs
  have hAB := isProbabilityMeasure_transitMeasureAB hα hβ hs
  refine ⟨?_⟩
  rw [transitMeasureA_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hω0 (sub_nonneg.2 hω1)]
  simp
/-- Bundled `ProbabilityMeasure ℝ` for the exact mixed transit-length distribution `f_A`. -/
@[expose] def transitProbaA (α β ω s : ℝ) (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨transitMeasureA α β ω s, isProbabilityMeasure_transitMeasureA hα.le hβ.le hω0 hω1 hs.le⟩
@[simp] theorem coe_transitProbaA (α β ω s : ℝ) (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (transitProbaA α β ω s hα hβ hs hω0 hω1 : Measure ℝ) = transitMeasureA α β ω s := rfl
private lemma dirac_wd_Iic {c x s u : ℝ} {f F : ℝ → ℝ} (hF : Continuous F) (hf_nn : ∀ t, 0 ≤ f t)
    (hsupp : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0) (hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt F (f t) t)
    (hF0_nn : 0 ≤ F 0)
    (hx_eq : ENNReal.ofReal c * (Measure.dirac x) (Iic u) = ENNReal.ofReal (F 0))
    (hu : u ∈ Ico 0 s) :
    (ENNReal.ofReal c • Measure.dirac x +
      volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)).real (Iic u) = F u := by
  obtain ⟨hint, hint_eq⟩ := intOn_and_eq_Ioo hu.1 hF hf_nn
    fun _ ht ↦ hderiv _ (Ioo_subset_Ioo le_rfl hu.2.le ht)
  have hwd : (volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)) (Iic u) =
      ENNReal.ofReal (F u - F 0) := by
    rw [withDensity_apply _ measurableSet_Iic, ← hint_eq,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)]
    have hzero : EqOn (fun ℓ ↦ ENNReal.ofReal (f ℓ)) 0 (Iic 0) := fun ℓ hℓ ↦ by
      simp [hsupp ℓ (fun h ↦ (h.1.trans_le hℓ).false)]
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0, Ioo_self, Measure.restrict_empty, lintegral_zero_measure,
        setLIntegral_eq_zero measurableSet_Iic hzero]
    · rw [(Iic_union_Ioc_eq_Iic hu0.le).symm, Measure.restrict_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc, lintegral_add_measure, setLIntegral_eq_zero measurableSet_Iic hzero,
        zero_add, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub_nn : 0 ≤ F u - F 0 :=
    hint_eq ▸ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hf_nn _
  rw [measureReal_def, add_apply, smul_apply, smul_eq_mul, hx_eq, hwd,
    ← ENNReal.ofReal_add hF0_nn hsub_nn, ENNReal.toReal_ofReal (add_nonneg hF0_nn hsub_nn)]; ring
private lemma dirac_wd_Iic_le {c x s u : ℝ} {f : ℝ → ℝ} (hsupp : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0)
    (hxs : x ≤ s) (hsu : s ≤ u) (hprob : IsProbabilityMeasure
      (ENNReal.ofReal c • Measure.dirac x + volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ))) :
    (ENNReal.ofReal c • Measure.dirac x +
      volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)).real (Iic u) = 1 := by
  have hcompl : (ENNReal.ofReal c • Measure.dirac x +
      volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)) (Iic u)ᶜ = 0 := by
    rw [compl_Iic, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' x measurableSet_Ioi,
      indicator_of_notMem (not_lt.2 (hxs.trans hsu)), mul_zero, zero_add,
      withDensity_apply _ measurableSet_Ioi, setLIntegral_eq_zero measurableSet_Ioi fun ℓ hℓ ↦ by
        simp [hsupp ℓ (fun h ↦ (h.2.trans_le (hsu.trans_lt hℓ).le).false)]]
  rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 hcompl, ENNReal.toReal_one]
private lemma dirac_wd_Iic_neg {c x s u : ℝ} {f : ℝ → ℝ} (hsupp : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0)
    (hx0 : 0 ≤ x) (hu : u < 0) :
    (ENNReal.ofReal c • Measure.dirac x +
      volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)).real (Iic u) = 0 := by
  rw [measureReal_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' x measurableSet_Iic, indicator_of_notMem (not_le.2 (hu.trans_le hx0)),
    mul_zero, zero_add, withDensity_apply _ measurableSet_Iic, setLIntegral_eq_zero
      measurableSet_Iic fun ℓ hℓ ↦ by
        simp [hsupp ℓ (fun h ↦ (h.1.trans_le (hℓ.trans hu.le)).false)], ENNReal.toReal_zero]
theorem transitMeasureAA_real_Iic_of_mem_Ico {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : u ∈ Ico 0 s) : (transitMeasureAA α β s).real (Iic u) = poissonDiffCdfAA α β u s := by
  rw [transitMeasureAA_def]
  exact dirac_wd_Iic (continuous_poissonDiffCdfAA α β s)
    (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s) (fun _ hℓ ↦ transitDensityAA_of_notMem hℓ)
    (fun _ ht ↦ hasDerivAt_poissonDiffCdfAA hα hβ ht) (by simp)
    (by rw [Measure.dirac_apply' s measurableSet_Iic, indicator_of_notMem (not_le.2 hu.2),
      mul_zero, poissonDiffCdfAA_zero_left, ENNReal.ofReal_zero]) hu
theorem transitMeasureAA_real_Iic_of_le {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hsu : s ≤ u) : (transitMeasureAA α β s).real (Iic u) = 1 := by
  have hprob := isProbabilityMeasure_transitMeasureAA hα hβ hs
  rw [transitMeasureAA_def] at hprob ⊢
  exact dirac_wd_Iic_le (fun _ hℓ ↦ transitDensityAA_of_notMem hℓ) le_rfl hsu hprob
theorem transitMeasureAA_real_Iic_of_neg {α β s u : ℝ} (hs : 0 ≤ s) (hu : u < 0) :
    (transitMeasureAA α β s).real (Iic u) = 0 :=
  transitMeasureAA_def α β s ▸ dirac_wd_Iic_neg (fun _ hℓ ↦ transitDensityAA_of_notMem hℓ) hs hu
theorem transitMeasureAB_real_Iic_of_mem_Ico {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : u ∈ Ico 0 s) : (transitMeasureAB α β s).real (Iic u) = poissonDiffCdfAB α β u s := by
  rw [transitMeasureAB_def]
  exact dirac_wd_Iic (continuous_poissonDiffCdfAB α β s)
    (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s) (fun _ hℓ ↦ transitDensityAB_of_notMem hℓ)
    (fun _ ht ↦ hasDerivAt_poissonDiffCdfAB hα hβ ht)
    (by rw [poissonDiffCdfAB_zero_left]; exact Real.exp_nonneg _)
    (by rw [Measure.dirac_apply_of_mem hu.1, mul_one, poissonDiffCdfAB_zero_left]) hu
theorem transitMeasureAB_real_Iic_of_le {α β s u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hsu : s ≤ u) : (transitMeasureAB α β s).real (Iic u) = 1 := by
  have hprob := isProbabilityMeasure_transitMeasureAB hα hβ hs
  rw [transitMeasureAB_def] at hprob ⊢
  exact dirac_wd_Iic_le (fun _ hℓ ↦ transitDensityAB_of_notMem hℓ) hs hsu hprob
theorem transitMeasureAB_real_Iic_of_neg {α β s u : ℝ} (hu : u < 0) :
    (transitMeasureAB α β s).real (Iic u) = 0 :=
  transitMeasureAB_def α β s ▸
    dirac_wd_Iic_neg (fun _ hℓ ↦ transitDensityAB_of_notMem hℓ) le_rfl hu

/-! ### Alternating exponential renewal / telegraph process correspondence -/

/-- Total distance spent in material `A` up to total path length `s : ℝ≥0` by an alternating
renewal process starting in `A` with sojourn sequence `T_A` in `A` and `T_B` in `B`. -/
@[expose] def alternatingOccupationA {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n : ℕ, ((min (T_A n ω) (s - arrival T_A n ω - arrival T_B n ω) : ℝ≥0) : ℝ)
theorem alternatingOccupationA_def {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupationA T_A T_B s ω =
      ∑' n : ℕ, ((min (T_A n ω) (s - arrival T_A n ω - arrival T_B n ω) : ℝ≥0) : ℝ) := rfl
private def occTerm {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) (n : ℕ) : ℝ≥0 :=
  min (T_A n ω) (s - arrival T_A n ω - arrival T_B n ω)
private lemma sum_range_occTerm_le_bound {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0)
    (ω : Ω) (N k : ℕ) {u : ℝ≥0} (hus : u ≤ s) (hk : arrival T_A k ω ≤ u)
    (hB : ∀ m, k ≤ m → s - u ≤ arrival T_B m ω) :
    ∑ n ∈ Finset.range N, occTerm T_A T_B s ω n ≤ u := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun n ↦ k ≤ n ∧ occTerm T_A T_B s ω n ≠ 0)
  by_cases hS : S.Nonempty
  · let m := S.max' hS; have hm := Finset.mem_filter.1 (Finset.max'_mem S hS)
    have hsplit : ∑ n ∈ Finset.range N, occTerm T_A T_B s ω n =
        ∑ n ∈ Finset.range (m + 1), occTerm T_A T_B s ω n := by
      rw [← Finset.sum_subset (Finset.range_mono (Finset.mem_range.1 hm.1))]
      intro n hn hnot; by_contra hne
      have hmn : m < n := Nat.lt_of_not_le fun _ ↦ hnot (Finset.mem_range.2 (by omega))
      exact (Finset.le_max' S n (Finset.mem_filter.2 ⟨hn, hm.2.1.trans hmn.le, hne⟩)).not_gt hmn
    have hle : occTerm T_A T_B s ω m ≤ s - (arrival T_A m ω + arrival T_B m ω) := by
      dsimp [occTerm]; rw [← tsub_tsub]; exact min_le_right _ _
    have hsum_ab : arrival T_A m ω + arrival T_B m ω ≤ s :=
      (tsub_pos_iff_lt.1 (lt_of_lt_of_le (pos_iff_ne_zero.2 hm.2.2) hle)).le
    rw [hsplit, Finset.sum_range_succ]
    refine (add_le_add ((Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq
      (arrival_def T_A m ω).symm) hle).trans ?_
    rw [tsub_add_eq_tsub_tsub_swap, add_tsub_cancel_of_le
      (le_tsub_of_add_le_right (add_comm (arrival T_A m ω) _ ▸ hsum_ab))]
    exact (tsub_le_tsub_left (hB m hm.2.1) s).trans_eq (tsub_tsub_cancel_of_le hus)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n < k), occTerm T_A T_B s ω n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by_contra fun hne ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hn
        exact Finset.notMem_empty n
          (hS ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hn.1, hn.2, hne⟩)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < k), hzero, add_zero]
    exact (Finset.sum_le_sum_of_subset fun _ hn ↦ Finset.mem_range.2 (Finset.mem_filter.1 hn).2
      ).trans ((Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans (arrival_def T_A k ω ▸ hk))
private lemma sum_range_occTerm_le {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω)
    (N : ℕ) : ∑ n ∈ Finset.range N, occTerm T_A T_B s ω n ≤ s :=
  sum_range_occTerm_le_bound T_A T_B s ω N 0 le_rfl (by simp [arrival_zero]) (fun _ _ ↦ by simp)
private lemma summable_occTerm_real {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    Summable (fun n : ℕ ↦ (occTerm T_A T_B s ω n : ℝ)) :=
  summable_of_sum_range_le (c := (s : ℝ)) (fun n ↦ (occTerm T_A T_B s ω n).coe_nonneg)
    fun N ↦ by exact_mod_cast sum_range_occTerm_le T_A T_B s ω N
theorem alternatingOccupationA_nonneg {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    0 ≤ alternatingOccupationA T_A T_B s ω :=
  tsum_nonneg fun n ↦ (occTerm T_A T_B s ω n).coe_nonneg
theorem alternatingOccupationA_le {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupationA T_A T_B s ω ≤ (s : ℝ) :=
  le_of_tendsto (summable_occTerm_real T_A T_B s ω).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ by exact_mod_cast sum_range_occTerm_le T_A T_B s ω N)
private lemma aemeasurable_nnreal_of_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0} (hf : AEMeasurable (fun ω ↦ (f ω : ℝ)) P) : AEMeasurable f P := by
  simpa only [Function.comp_def, Real.toNNReal_coe] using
    measurable_real_toNNReal.comp_aemeasurable hf
theorem aemeasurable_alternatingOccupationA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_A T_B : ℕ → Ω → ℝ≥0} (hA : ∀ n, AEMeasurable (T_A n) P)
    (hB : ∀ n, AEMeasurable (T_B n) P) (s : ℝ≥0) :
    AEMeasurable (alternatingOccupationA T_A T_B s) P :=
  aemeasurable_of_tendsto_metrizable_ae'
    (f := fun N ω ↦ ∑ n ∈ Finset.range N, (occTerm T_A T_B s ω n : ℝ))
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ measurable_coe_nnreal_real.comp_aemeasurable
      ((hA n).min ((aemeasurable_const.sub (aemeasurable_arrival hA n)).sub
        (aemeasurable_arrival hB n))))
    (ae_of_all P fun ω ↦ (summable_occTerm_real T_A T_B s ω).hasSum.tendsto_sum_nat)
private lemma occA_le_not_lt_arrival {Ω : Type*} {T_A T_B : ℕ → Ω → ℝ≥0} {s u : ℝ≥0} {ω : Ω}
    (hA : Tendsto (fun n ↦ arrival T_A n ω) atTop atTop)
    (hB : Tendsto (fun n ↦ arrival T_B n ω) atTop atTop) (hus : u < s)
    (hocc : alternatingOccupationA T_A T_B s ω ≤ (u : ℝ))
    (hnlt : ¬ renewalCountNat T_B (s - u) ω < renewalCountNat T_A u ω) :
    ∃ m : ℕ, m ≠ 0 ∧ arrival T_B m ω = s - u := by
  let m := renewalCountNat T_A u ω; have ham := arrival_renewalCountNat_le hA u
  have hbm := (le_renewalCountNat_iff hB).1 (not_lt.1 hnlt)
  have hprefix : ∀ n ∈ Finset.range m, occTerm T_A T_B s ω n = T_A n ω := fun n hn ↦ by
    have hn_lt : n < m := Finset.mem_range.1 hn
    have hsum : arrival T_A n ω + T_A n ω + arrival T_B n ω ≤ s := by
      rw [← arrival_succ]; exact (add_le_add ((monotone_arrival T_A ω hn_lt).trans ham)
        ((monotone_arrival T_B ω hn_lt.le).trans hbm)).trans_eq (add_tsub_cancel_of_le hus.le)
    rw [occTerm, min_eq_left]; rw [tsub_tsub]; refine le_tsub_of_add_le_right ?_
    calc T_A n ω + (arrival T_A n ω + arrival T_B n ω)
        = arrival T_A n ω + T_A n ω + arrival T_B n ω := by abel
      _ ≤ s := hsum
  have hsum_le : arrival T_A m ω + occTerm T_A T_B s ω m ≤ u := by
    rw [arrival_def, ← Finset.sum_congr rfl hprefix, ← Finset.sum_range_succ]
    refine NNReal.coe_le_coe.1 (by
      rw [NNReal.coe_sum]; exact ((summable_occTerm_real T_A T_B s ω).sum_le_tsum
        (Finset.range (m + 1)) fun n _ ↦ (occTerm T_A T_B s ω n).coe_nonneg).trans hocc)
  have hTm_gt : u - arrival T_A m ω < T_A m ω :=
    (tsub_lt_iff_left ham).2 (arrival_succ T_A m ω ▸ lt_arrival_renewalCountNat_succ hA u)
  have hm_eq : occTerm T_A T_B s ω m = u - arrival T_A m ω := by
    refine le_antisymm (le_tsub_of_add_le_left hsum_le) (le_min hTm_gt.le ?_)
    rw [tsub_tsub]; refine le_tsub_of_add_le_right ?_; rw [← add_assoc, tsub_add_cancel_of_le ham]
    exact (add_le_add le_rfl hbm).trans_eq (add_tsub_cancel_of_le hus.le)
  have hsub_eq : s - (arrival T_A m ω + arrival T_B m ω) = u - arrival T_A m ω := by
    rcases min_cases (T_A m ω) (s - arrival T_A m ω - arrival T_B m ω) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact False.elim (hTm_gt.ne' (hmin.symm.trans hm_eq))
    · rwa [occTerm, hmin, tsub_tsub] at hm_eq
  have hbm_eq : arrival T_B m ω = s - u := by
    have hs := (tsub_add_cancel_of_le ((add_le_add ham hbm).trans_eq
      (add_tsub_cancel_of_le hus.le))).symm
    rw [hsub_eq, ← add_assoc, tsub_add_cancel_of_le ham] at hs
    exact eq_tsub_of_add_eq (add_comm u _ ▸ hs.symm)
  exact ⟨m, fun hm0 ↦ (tsub_pos_of_lt hus).ne'
    (by rwa [hm0, arrival_zero, eq_comm] at hbm_eq), hbm_eq⟩
theorem alternatingOccupationA_le_ae_iff_renewalCountNat_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_A T_B : ℕ → Ω → ℝ≥0} {α β : ℝ}
    (hindepA : iIndepFun T_A P) (hindepB : iIndepFun T_B P)
    (hA : ∀ n, HasLaw (fun ω ↦ (T_A n ω : ℝ)) (expMeasure α) P)
    (hB : ∀ n, HasLaw (fun ω ↦ (T_B n ω : ℝ)) (expMeasure β) P) {s u : ℝ≥0} (hus : u < s) :
    {ω | alternatingOccupationA T_A T_B s ω ≤ (u : ℝ)} =ᵐ[P]
      {ω | renewalCountNat T_B (s - u) ω < renewalCountNat T_A u ω} := by
  have hprob : IsProbabilityMeasure P := hindepA.isProbabilityMeasure
  let α₀ : ℝ≥0 := ⟨α, (pos_of_hasLaw_expMeasure (hA 0)).le⟩
  let β₀ : ℝ≥0 := ⟨β, (pos_of_hasLaw_expMeasure (hB 0)).le⟩
  have hnull : ∀ᵐ ω ∂P, ∀ m : ℕ, m ≠ 0 → arrival T_B m ω ≠ s - u := by
    rw [ae_all_iff]; intro m; by_cases hm : m = 0
    · exact .of_forall fun _ h ↦ absurd hm h
    · rw [ae_iff]; have hsing := (hasLaw_arrival_gammaMeasure (r := β₀) hindepB hB hm).measure_eq
        (p := fun y : ℝ ↦ y = ((s - u : ℝ≥0) : ℝ)) (measurableSet_singleton _)
      rw [Set.ofPred_eq_eq_singleton, measure_singleton] at hsing
      rwa [show {ω | ¬ (m ≠ 0 → arrival T_B m ω ≠ s - u)} =
        {ω | (arrival T_B m ω : ℝ) = ((s - u : ℝ≥0) : ℝ)} by ext ω; simp [hm, NNReal.coe_inj]]
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure (r := α₀) hindepA hA,
    ae_tendsto_arrival_atTop_of_expMeasure (r := β₀) hindepB hB, hnull] with ω hωA hωB hω_neq
  refine ⟨fun hocc ↦ by_contra fun hnlt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨m, hm, heq⟩ := occA_le_not_lt_arrival hωA hωB hus hocc hnlt; exact hω_neq m hm heq
  · have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, occTerm T_A T_B s ω n ≤ u := fun N ↦
      sum_range_occTerm_le_bound T_A T_B s ω N (renewalCountNat T_B (s - u) ω + 1) hus.le
        ((le_renewalCountNat_iff hωA).1 hlt) fun m hkm ↦
          (lt_arrival_renewalCountNat_succ hωB (s - u)).le.trans (monotone_arrival T_B ω hkm)
    exact le_of_tendsto (summable_occTerm_real T_A T_B s ω).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ by exact_mod_cast hsum_le N)
private lemma hasLaw_renewalCountNat_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    HasLaw (renewalCountNat T t) (poissonMeasure (r * t)) P :=
  hasLaw_renewalCountNat_poissonMeasure hindep hlaw t
private lemma prod_poissonMeasure_lt (lam1 lam2 : ℝ≥0) :
    ((poissonMeasure lam1).prod (poissonMeasure lam2)) {p : ℕ × ℕ | p.2 < p.1} =
      ENNReal.ofReal (∑' k : ℕ, pW (lam1 : ℝ) (k + 1) 1 * pP (lam2 : ℝ) k 1) := by
  rw [Measure.prod_apply .of_discrete, lintegral_countable']
  have hterm : ∀ k : ℕ, poissonMeasure lam2 {j : ℕ | j < k} * poissonMeasure lam1 {k} =
      if k = 0 then 0 else ENNReal.ofReal (pW (lam1 : ℝ) k 1 * pP (lam2 : ℝ) (k - 1) 1) := by
    intro k; cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [show {j : ℕ | j < m + 1} = (Finset.range (m + 1) : Set ℕ) by ext j; simp,
        ← MeasureTheory.sum_measure_singleton]; simp_rw [poissonMeasure_singleton]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity), mul_comm,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [pW, pP, mul_one]
  simp_rw [preimage, mem_ofPred_eq, hterm]; rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  have hnn : ∀ m : ℕ, 0 ≤ pW (lam1 : ℝ) (m + 1) 1 * pP (lam2 : ℝ) m 1 := fun m ↦
    mul_nonneg (pW_nn (by positivity) (m + 1)) (pP_nn (by positivity) m)
  refine (ENNReal.ofReal_tsum_of_nonneg hnn
    (((Real.summable_pow_div_factorial (lam1 : ℝ)).comp_injective Nat.succ_injective
      ).of_nonneg_of_le hnn fun m ↦ (mul_le_of_le_one_right (pW_nn (by positivity) (m + 1))
      (pP_le_one (by positivity) m)).trans ?_)).symm
  simp only [pW, mul_one, Function.comp_apply]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith [lam1.coe_nonneg]))) (by positivity)
theorem measure_alternatingOccupationA_le_eq_poissonDiffCdfAA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_A T_B : ℕ → Ω → ℝ≥0} {α β : ℝ}
    (hAB : IndepFun (fun ω n ↦ T_A n ω) (fun ω n ↦ T_B n ω) P)
    (hindepA : iIndepFun T_A P) (hindepB : iIndepFun T_B P)
    (hA : ∀ n, HasLaw (fun ω ↦ (T_A n ω : ℝ)) (expMeasure α) P)
    (hB : ∀ n, HasLaw (fun ω ↦ (T_B n ω : ℝ)) (expMeasure β) P) {s u : ℝ≥0} (hus : u < s) :
    P {ω | alternatingOccupationA T_A T_B s ω ≤ (u : ℝ)} =
      ENNReal.ofReal (poissonDiffCdfAA α β (u : ℝ) (s : ℝ)) := by
  have hprob : IsProbabilityMeasure P := hindepA.isProbabilityMeasure
  let α₀ : ℝ≥0 := ⟨α, (pos_of_hasLaw_expMeasure (hA 0)).le⟩
  let β₀ : ℝ≥0 := ⟨β, (pos_of_hasLaw_expMeasure (hB 0)).le⟩
  rw [measure_congr
    (alternatingOccupationA_le_ae_iff_renewalCountNat_lt hindepA hindepB hA hB hus)]
  have hc (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) : renewalCountNat T t =
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) t ∘ (fun ω n ↦ T n ω) :=
    funext fun ω ↦ renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) (fun ω n ↦ T n ω) t ω
  have hcomp : IndepFun (renewalCountNat T_A u) (renewalCountNat T_B (s - u)) P := by
    rw [hc T_A u, hc T_B (s - u)]
    exact hAB.comp₀ (aemeasurable_pi_iff.2 fun n ↦ aemeasurable_nnreal_of_coe (hA n).aemeasurable)
      (aemeasurable_pi_iff.2 fun n ↦ aemeasurable_nnreal_of_coe (hB n).aemeasurable)
      (measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) u).aemeasurable
      (measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) (s - u)).aemeasurable
  have hprod := hcomp.hasLaw_prod (hasLaw_renewalCountNat_poisson (r := α₀) hindepA hA u)
    (hasLaw_renewalCountNat_poisson (r := β₀) hindepB hB (s - u))
  rw [hprod.measure_eq (p := fun p : ℕ × ℕ ↦ p.2 < p.1) .of_discrete, prod_poissonMeasure_lt]
  change _ = ENNReal.ofReal (∑' k : ℕ, pW α (k + 1) (u : ℝ) * pP β k ((s : ℝ) - (u : ℝ)))
  congr 1; refine tsum_congr fun k ↦ ?_
  have h2 : ((β₀ * (s - u) : ℝ≥0) : ℝ) = β * ((s : ℝ) - (u : ℝ)) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hus.le]; rfl
  simp only [pW, pP, mul_one, show ((α₀ * u : ℝ≥0) : ℝ) = α * (u : ℝ) from rfl, h2, neg_mul]
theorem hasLaw_alternatingOccupationA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_A T_B : ℕ → Ω → ℝ≥0} {α β : ℝ}
    (hAB : IndepFun (fun ω n ↦ T_A n ω) (fun ω n ↦ T_B n ω) P)
    (hindepA : iIndepFun T_A P) (hindepB : iIndepFun T_B P)
    (hA : ∀ n, HasLaw (fun ω ↦ (T_A n ω : ℝ)) (expMeasure α) P)
    (hB : ∀ n, HasLaw (fun ω ↦ (T_B n ω : ℝ)) (expMeasure β) P) (s : ℝ≥0) :
    HasLaw (alternatingOccupationA T_A T_B s) (transitMeasureAA α β (s : ℝ)) P := by
  have hprob : IsProbabilityMeasure P := hindepA.isProbabilityMeasure
  have hα := pos_of_hasLaw_expMeasure (hA 0); have hβ := pos_of_hasLaw_expMeasure (hB 0)
  have hprobAA := isProbabilityMeasure_transitMeasureAA hα.le hβ.le s.coe_nonneg
  have hae := aemeasurable_alternatingOccupationA
    (fun n ↦ aemeasurable_nnreal_of_coe (hA n).aemeasurable)
    (fun n ↦ aemeasurable_nnreal_of_coe (hB n).aemeasurable) s
  refine ⟨hae, ?_⟩
  have hmap := (Measure.isProbabilityMeasure_map_iff hae).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic]
  rcases lt_or_ge u 0 with hu0 | hu0
  · rw [eq_empty_of_forall_notMem (s := alternatingOccupationA T_A T_B s ⁻¹' Iic u)
        fun ω hω ↦ not_le.2 hu0 ((alternatingOccupationA_nonneg T_A T_B s ω).trans hω),
      measure_empty, ← MeasureTheory.ofReal_measureReal,
      transitMeasureAA_real_Iic_of_neg s.coe_nonneg hu0, ENNReal.ofReal_zero]
  · rcases lt_or_ge u (s : ℝ) with hus | hsu
    · change P {ω | alternatingOccupationA T_A T_B s ω ≤ ((⟨u, hu0⟩ : ℝ≥0) : ℝ)} = _
      refine (measure_alternatingOccupationA_le_eq_poissonDiffCdfAA hAB hindepA hindepB hA hB
        (show (⟨u, hu0⟩ : ℝ≥0) < s from hus)).trans ?_
      rw [← MeasureTheory.ofReal_measureReal,
        transitMeasureAA_real_Iic_of_mem_Ico hα.le hβ.le ⟨hu0, hus⟩]; rfl
    · rw [eq_univ_of_forall (s := alternatingOccupationA T_A T_B s ⁻¹' Iic u)
          fun ω ↦ (alternatingOccupationA_le T_A T_B s ω).trans hsu,
        measure_univ, ← MeasureTheory.ofReal_measureReal,
        transitMeasureAA_real_Iic_of_le hα.le hβ.le s.coe_nonneg hsu, ENNReal.ofReal_one]

/-- Canonical product probability measure for independent exponential sojourn sequences. -/
@[expose] def canonAlternatingMeasure (α β : ℝ) : Measure ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) :=
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure α).prod
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure β)
theorem canonAlternatingMeasure_def (α β : ℝ) : canonAlternatingMeasure α β =
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure α).prod
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure β) := rfl
theorem isProbabilityMeasure_canonAlternatingMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (canonAlternatingMeasure α β) := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure hα
  have h2 := isProbabilityMeasure_nnrealExpMeasure hβ
  rw [canonAlternatingMeasure_def]; infer_instance

private lemma hasLaw_coe_nnrealExpMeasure (r : ℝ) :
    HasLaw (fun x : ℝ≥0 ↦ (x : ℝ)) (expMeasure r) (nnrealExpMeasure r) := by
  refine ⟨measurable_coe_nnreal_real.aemeasurable, ?_⟩
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [ae_pos_expMeasure r] with x hx; exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]
private lemma iIndepFun_and_hasLaw_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {proj : Ω → ℕ → ℝ≥0}
    (hproj : HasLaw proj (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r) P) :
    iIndepFun (fun n ω ↦ proj ω n) P ∧ ∀ n, HasLaw (fun ω ↦ (proj ω n : ℝ)) (expMeasure r) P := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hev : ∀ n, HasLaw (fun ω ↦ proj ω n) (nnrealExpMeasure r) P := fun n ↦
    HasLaw.comp ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩ hproj
  exact ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hev hproj.aemeasurable).2 hproj,
    fun n ↦ (hasLaw_coe_nnrealExpMeasure r).comp (hev n)⟩
private lemma canon_sojourn_data {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IndepFun (fun (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) n ↦ ω.1 n) (fun ω n ↦ ω.2 n)
      (canonAlternatingMeasure α β) ∧
    iIndepFun (fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.1 n) (canonAlternatingMeasure α β) ∧
    iIndepFun (fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.2 n) (canonAlternatingMeasure α β) ∧
    (∀ n, HasLaw (fun (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ (ω.1 n : ℝ)) (expMeasure α)
      (canonAlternatingMeasure α β)) ∧
    (∀ n, HasLaw (fun (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ (ω.2 n : ℝ)) (expMeasure β)
      (canonAlternatingMeasure α β)) := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure hα
  have h2 := isProbabilityMeasure_nnrealExpMeasure hβ
  have hP := isProbabilityMeasure_canonAlternatingMeasure hα hβ
  obtain ⟨hIA, hA⟩ := iIndepFun_and_hasLaw_infinitePi (P := canonAlternatingMeasure α β) hα
    (proj := Prod.fst) ⟨measurable_fst.aemeasurable, by
      rw [canonAlternatingMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  obtain ⟨hIB, hB⟩ := iIndepFun_and_hasLaw_infinitePi (P := canonAlternatingMeasure α β) hβ
    (proj := Prod.snd) ⟨measurable_snd.aemeasurable, by
      rw [canonAlternatingMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact ⟨by rw [canonAlternatingMeasure_def]; exact indepFun_prod measurable_id measurable_id,
    hIA, hIB, hA, hB⟩
theorem hasLaw_alternatingOccupationA_canon {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ≥0) :
    HasLaw (alternatingOccupationA (fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.1 n)
      (fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.2 n) s) (transitMeasureAA α β (s : ℝ))
      (canonAlternatingMeasure α β) := by
  obtain ⟨hAB, hIA, hIB, hA, hB⟩ := canon_sojourn_data hα hβ
  exact hasLaw_alternatingOccupationA hAB hIA hIB hA hB s
/-- Existence of a canonical probability space carrying independent exponential sojourn sequences
whose alternating occupation time has exact law `transitMeasureAA α β s`. -/
theorem exists_alternatingExponentialRenewal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T_A T_B : ℕ → Ω → ℝ≥0),
      IsProbabilityMeasure P ∧ IndepFun (fun ω n ↦ T_A n ω) (fun ω n ↦ T_B n ω) P ∧
      iIndepFun T_A P ∧ iIndepFun T_B P ∧
      (∀ n, HasLaw (fun ω ↦ (T_A n ω : ℝ)) (expMeasure α) P) ∧
      (∀ n, HasLaw (fun ω ↦ (T_B n ω : ℝ)) (expMeasure β) P) ∧
      HasLaw (alternatingOccupationA T_A T_B s) (transitMeasureAA α β (s : ℝ)) P := by
  obtain ⟨hAB, hIA, hIB, hA, hB⟩ := canon_sojourn_data hα hβ
  exact ⟨(ℕ → ℝ≥0) × (ℕ → ℝ≥0), inferInstance, canonAlternatingMeasure α β,
    (fun n ω ↦ ω.1 n), (fun n ω ↦ ω.2 n), isProbabilityMeasure_canonAlternatingMeasure hα hβ,
    hAB, hIA, hIB, hA, hB, hasLaw_alternatingOccupationA hAB hIA hIB hA hB s⟩

/-! ### Start-in-`B` and mixed-start alternating exponential renewal correspondence -/

/-- Total distance spent in material `A` up to total path length `s : ℝ≥0` by an alternating
renewal process starting in `B` with sojourn sequence `T_A` in `A` and `T_B` in `B`. -/
@[expose] def alternatingOccupationB {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑' n : ℕ, ((min (T_A n ω) (s - arrival T_A n ω - arrival T_B (n + 1) ω) : ℝ≥0) : ℝ)

theorem alternatingOccupationB_def {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupationB T_A T_B s ω =
      ∑' n : ℕ, ((min (T_A n ω) (s - arrival T_A n ω - arrival T_B (n + 1) ω) : ℝ≥0) : ℝ) := rfl

private def occTermB {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) (n : ℕ) : ℝ≥0 :=
  min (T_A n ω) (s - arrival T_A n ω - arrival T_B (n + 1) ω)

private lemma min_add_sub_min_eq (s a t : ℝ≥0) :
    min s (a + t) - min s a = min t (s - a) := by
  rcases le_total s a with hsa | has
  · simp [min_eq_left hsa, min_eq_left (hsa.trans le_self_add), tsub_eq_zero_of_le hsa]
  · rw [min_eq_right has]
    rcases le_total (a + t) s with hats | hsat
    · rw [min_eq_right hats, add_tsub_cancel_left, min_eq_left (le_tsub_of_add_le_left hats)]
    · rw [min_eq_left hsat, min_eq_right (tsub_le_iff_left.mpr hsat)]

private lemma sum_range_occTerm_add_occTermB {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0)
    (s : ℝ≥0) (ω : Ω) (N : ℕ) :
    ∑ n ∈ Finset.range N, (occTerm T_B T_A s ω n + occTermB T_A T_B s ω n) =
      min s (arrival T_B N ω + arrival T_A N ω) := by
  induction N with
  | zero => simp [arrival_zero]
  | succ n ih =>
    let xA : ℕ → ℝ≥0 := fun k ↦ min s (arrival T_B k ω + arrival T_A k ω)
    let xB := min s (arrival T_B (n + 1) ω + arrival T_A n ω)
    have hle1 : xA n ≤ xB := min_le_min_left s (add_le_add
      (monotone_arrival T_B ω (Nat.le_succ n)) le_rfl)
    have hle2 : xB ≤ xA (n + 1) := min_le_min_left s (add_le_add le_rfl
      (monotone_arrival T_A ω (Nat.le_succ n)))
    have h1 : occTerm T_B T_A s ω n = xB - xA n := by
      dsimp [occTerm, xA, xB]
      rw [arrival_succ T_B n ω, add_right_comm (arrival T_B n ω) (T_B n ω),
        min_add_sub_min_eq, tsub_tsub]
    have h2 : occTermB T_A T_B s ω n = xA (n + 1) - xB := by
      dsimp [occTermB, xA, xB]
      rw [arrival_succ T_A n ω, ← add_assoc,
        add_comm (arrival T_B (n + 1) ω) (arrival T_A n ω), min_add_sub_min_eq, tsub_tsub]
    rw [Finset.sum_range_succ, ih, h1, h2]
    change xA n + ((xB - xA n) + (xA (n + 1) - xB)) = xA (n + 1)
    rw [← add_assoc, add_tsub_cancel_of_le hle1, add_tsub_cancel_of_le hle2]

private lemma sum_range_occTermB_le {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω)
    (N : ℕ) : ∑ n ∈ Finset.range N, occTermB T_A T_B s ω n ≤ s :=
  (Finset.sum_le_sum fun _ _ ↦ le_add_self).trans
    ((sum_range_occTerm_add_occTermB T_A T_B s ω N).le.trans (min_le_left _ _))

private lemma summable_occTermB_real {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    Summable (fun n : ℕ ↦ (occTermB T_A T_B s ω n : ℝ)) :=
  summable_of_sum_range_le (c := (s : ℝ)) (fun n ↦ (occTermB T_A T_B s ω n).coe_nonneg)
    fun N ↦ by exact_mod_cast sum_range_occTermB_le T_A T_B s ω N

theorem alternatingOccupationB_nonneg {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    0 ≤ alternatingOccupationB T_A T_B s ω :=
  tsum_nonneg fun n ↦ (occTermB T_A T_B s ω n).coe_nonneg

theorem alternatingOccupationB_le {Ω : Type*} (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupationB T_A T_B s ω ≤ (s : ℝ) :=
  le_of_tendsto (summable_occTermB_real T_A T_B s ω).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ by exact_mod_cast sum_range_occTermB_le T_A T_B s ω N)

theorem aemeasurable_alternatingOccupationB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_A T_B : ℕ → Ω → ℝ≥0} (hA : ∀ n, AEMeasurable (T_A n) P)
    (hB : ∀ n, AEMeasurable (T_B n) P) (s : ℝ≥0) :
    AEMeasurable (alternatingOccupationB T_A T_B s) P :=
  aemeasurable_of_tendsto_metrizable_ae'
    (f := fun N ω ↦ ∑ n ∈ Finset.range N, (occTermB T_A T_B s ω n : ℝ))
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ measurable_coe_nnreal_real.comp_aemeasurable
      ((hA n).min ((aemeasurable_const.sub (aemeasurable_arrival hA n)).sub
        (aemeasurable_arrival hB (n + 1)))))
    (ae_of_all P fun ω ↦ (summable_occTermB_real T_A T_B s ω).hasSum.tendsto_sum_nat)

private lemma alternatingOccupationB_eq_sub_of_tendsto {Ω : Type*} {T_A T_B : ℕ → Ω → ℝ≥0}
    {s : ℝ≥0} {ω : Ω} (hA : Tendsto (fun n ↦ arrival T_A n ω) atTop atTop) :
    alternatingOccupationB T_A T_B s ω = (s : ℝ) - alternatingOccupationA T_B T_A s ω := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((occTerm T_B T_A s ω n : ℝ) + (occTermB T_A T_B s ω n : ℝ))) atTop
      (𝓝 (alternatingOccupationA T_B T_A s ω + alternatingOccupationB T_A T_B s ω)) := by
    simp_rw [Finset.sum_add_distrib]
    exact (summable_occTerm_real T_B T_A s ω).hasSum.tendsto_sum_nat.add
      (summable_occTermB_real T_A T_B s ω).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ ↦
      ((min s (arrival T_B N ω + arrival T_A N ω) : ℝ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.1 hA s] with N hN
    rw [min_eq_left (hN.trans le_add_self)]
  have hcast : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((occTerm T_B T_A s ω n : ℝ) + (occTermB T_A T_B s ω n : ℝ))) =
      fun N : ℕ ↦ ((min s (arrival T_B N ω + arrival T_A N ω) : ℝ≥0) : ℝ) := by
    ext N
    have h := congrArg NNReal.toReal (sum_range_occTerm_add_occTermB T_A T_B s ω N)
    simpa [NNReal.coe_sum] using h
  rw [hcast] at hsum
  linarith [tendsto_nhds_unique hsum hlim]

private lemma transitMeasureAA_map_sub_eq_transitMeasureAB {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    (transitMeasureAA β α s).map (fun t ↦ s - t) = transitMeasureAB α β s := by
  have hprobAA := isProbabilityMeasure_transitMeasureAA hβ hα hs
  have hprobAB := isProbabilityMeasure_transitMeasureAB hα hβ hs
  have hmeas : Measurable (fun t : ℝ ↦ s - t) := measurable_const.sub measurable_id
  have hmap_prob : IsProbabilityMeasure ((transitMeasureAA β α s).map (fun t ↦ s - t)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 hprobAA
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic,
    show (fun t : ℝ ↦ s - t) ⁻¹' Iic u = Ici (s - u) by ext t; simp]
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hzero : (transitMeasureAA β α s) (Ici (s - u)) = 0 := by
      rw [transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' s measurableSet_Ici,
        indicator_of_notMem (not_le.2 (by linarith)), mul_zero, zero_add,
        withDensity_apply _ measurableSet_Ici, setLIntegral_eq_zero measurableSet_Ici
          fun t ht ↦ by
            rw [transitDensityAA_of_notMem (fun h ↦ by linarith [h.2, ht.out]),
              ENNReal.ofReal_zero]; rfl]
    rw [hzero, ← MeasureTheory.ofReal_measureReal,
      transitMeasureAB_real_Iic_of_neg hu0, ENNReal.ofReal_zero]
  · rcases le_or_gt s u with hsu | hus
    · have hone : (transitMeasureAA β α s) (Ici (s - u)) = 1 := by
        rw [← prob_compl_eq_zero_iff measurableSet_Ici, compl_Ici,
          transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' s measurableSet_Iio,
          indicator_of_notMem (not_lt.2 (by linarith)), mul_zero, zero_add,
          withDensity_apply _ measurableSet_Iio, setLIntegral_eq_zero measurableSet_Iio
            fun t ht ↦ by
              rw [transitDensityAA_of_notMem (fun h ↦ by linarith [h.1, ht.out]),
                ENNReal.ofReal_zero]; rfl]
      rw [hone, ← MeasureTheory.ofReal_measureReal,
        transitMeasureAB_real_Iic_of_le hα hβ hs hsu, ENNReal.ofReal_one]
    · rcases hu0.eq_or_lt with hu_eq | hu_pos
      · subst hu_eq
        rw [sub_zero]
        have hIic_s : (transitMeasureAA β α s) (Iic s) = 1 := by
          rw [← MeasureTheory.ofReal_measureReal,
            transitMeasureAA_real_Iic_of_le hβ hα hs le_rfl, ENNReal.ofReal_one]
        have hIio_s : (transitMeasureAA β α s) (Iio s) +
            (transitMeasureAA β α s) {s} = (transitMeasureAA β α s) (Iic s) := by
          rw [← measure_union (by simp) (measurableSet_singleton s),
            show Iio s ∪ {s} = Iic s by ext t; simp [le_iff_lt_or_eq]]
        have hsing : (transitMeasureAA β α s) {s} = ENNReal.ofReal (Real.exp (-β * s)) := by
          rw [transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (mem_singleton s), mul_one,
            withDensity_apply _ (measurableSet_singleton s), Measure.restrict_singleton,
            volume_singleton, zero_smul, lintegral_zero_measure, add_zero]
        have hpart : (transitMeasureAA β α s) (Ici s) +
            (transitMeasureAA β α s) (Iio s) = 1 := by
          rw [← measure_union (Set.disjoint_left.2 fun a ha hb ↦ not_le.2 hb ha)
            measurableSet_Iio, Ici_union_Iio, measure_univ]
        have hreal : (transitMeasureAA β α s).real (Ici s) = Real.exp (-β * s) := by
          have hr1 := congrArg ENNReal.toReal hpart
          have hr2 := congrArg ENNReal.toReal hIio_s
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.toReal_one] at hr1
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            hIic_s, hsing, ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hr2
          change (transitMeasureAA β α s).real (Ici s) +
            (transitMeasureAA β α s).real (Iio s) = 1 at hr1
          change (transitMeasureAA β α s).real (Iio s) + Real.exp (-β * s) = 1 at hr2
          linarith
        rw [← MeasureTheory.ofReal_measureReal, hreal, ← MeasureTheory.ofReal_measureReal,
          transitMeasureAB_real_Iic_of_mem_Ico hα hβ ⟨le_rfl, hus⟩, poissonDiffCdfAB_zero_left]
      · have hmem : s - u ∈ Ico 0 s := ⟨sub_nonneg.2 hus.le, sub_lt_self s hu_pos⟩
        have hsing : (transitMeasureAA β α s) {s - u} = 0 := by
          rw [transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' s (measurableSet_singleton _),
            indicator_of_notMem (fun h ↦ hu_pos.ne' (by linarith [mem_singleton_iff.1 h])),
            mul_zero, zero_add, withDensity_apply _ (measurableSet_singleton _),
            Measure.restrict_singleton, volume_singleton, zero_smul, lintegral_zero_measure]
        have hIio : (transitMeasureAA β α s) (Iio (s - u)) +
            (transitMeasureAA β α s) {s - u} = (transitMeasureAA β α s) (Iic (s - u)) := by
          rw [← measure_union (by simp) (measurableSet_singleton _),
            show Iio (s - u) ∪ {s - u} = Iic (s - u) by ext t; simp [le_iff_lt_or_eq]]
        have hpart : (transitMeasureAA β α s) (Ici (s - u)) +
            (transitMeasureAA β α s) (Iio (s - u)) = 1 := by
          rw [← measure_union (Set.disjoint_left.2 fun a ha hb ↦ not_le.2 hb ha)
            measurableSet_Iio, Ici_union_Iio, measure_univ]
        have hreal : (transitMeasureAA β α s).real (Ici (s - u)) =
            1 - poissonDiffCdfAA β α (s - u) s := by
          have hr1 := congrArg ENNReal.toReal hpart
          have hr2 := congrArg ENNReal.toReal hIio
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.toReal_one] at hr1
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsing,
            ENNReal.toReal_zero, add_zero] at hr2
          change (transitMeasureAA β α s).real (Ici (s - u)) +
            (transitMeasureAA β α s).real (Iio (s - u)) = 1 at hr1
          change (transitMeasureAA β α s).real (Iio (s - u)) =
            (transitMeasureAA β α s).real (Iic (s - u)) at hr2
          rw [transitMeasureAA_real_Iic_of_mem_Ico hβ hα hmem] at hr2
          linarith
        rw [← MeasureTheory.ofReal_measureReal, hreal, ← MeasureTheory.ofReal_measureReal,
          transitMeasureAB_real_Iic_of_mem_Ico hα hβ ⟨hu0, hus⟩]
        congr 1; linarith [poissonDiffCdfAB_add_AA_eq_one α β u s]

/-- Exact `HasLaw` correspondence for the alternating exponential renewal process starting in
material `B`: the `A`-occupation time has law `transitMeasureAB α β s`. -/
theorem hasLaw_alternatingOccupationB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_A T_B : ℕ → Ω → ℝ≥0} {α β : ℝ}
    (hAB : IndepFun (fun ω n ↦ T_A n ω) (fun ω n ↦ T_B n ω) P)
    (hindepA : iIndepFun T_A P) (hindepB : iIndepFun T_B P)
    (hA : ∀ n, HasLaw (fun ω ↦ (T_A n ω : ℝ)) (expMeasure α) P)
    (hB : ∀ n, HasLaw (fun ω ↦ (T_B n ω : ℝ)) (expMeasure β) P) (s : ℝ≥0) :
    HasLaw (alternatingOccupationB T_A T_B s) (transitMeasureAB α β (s : ℝ)) P := by
  have hprob : IsProbabilityMeasure P := hindepA.isProbabilityMeasure
  have hα := pos_of_hasLaw_expMeasure (hA 0)
  have hβ := pos_of_hasLaw_expMeasure (hB 0)
  let α₀ : ℝ≥0 := ⟨α, hα.le⟩
  have hBA : IndepFun (fun ω n ↦ T_B n ω) (fun ω n ↦ T_A n ω) P := hAB.symm
  have hlawA := hasLaw_alternatingOccupationA hBA hindepB hindepA hB hA s
  have hsub_law : HasLaw (fun ω ↦ (s : ℝ) - alternatingOccupationA T_B T_A s ω)
      ((transitMeasureAA β α (s : ℝ)).map (fun t ↦ (s : ℝ) - t)) P :=
    HasLaw.comp ⟨(measurable_const.sub measurable_id).aemeasurable, rfl⟩ hlawA
  rw [transitMeasureAA_map_sub_eq_transitMeasureAB hα.le hβ.le s.coe_nonneg] at hsub_law
  refine hsub_law.congr ?_
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure (r := α₀) hindepA hA] with ω hω
  exact alternatingOccupationB_eq_sub_of_tendsto hω

/-- Initial-material Bernoulli distribution on `Bool`: `true` (start in `A`) with probability `ω`
and `false` (start in `B`) with probability `1 - ω`. -/
@[expose] def initMaterialMeasure (ω : ℝ) : Measure Bool :=
  ENNReal.ofReal ω • Measure.dirac true + ENNReal.ofReal (1 - ω) • Measure.dirac false

theorem initMaterialMeasure_def (ω : ℝ) : initMaterialMeasure ω =
    ENNReal.ofReal ω • Measure.dirac true + ENNReal.ofReal (1 - ω) • Measure.dirac false := rfl

theorem isProbabilityMeasure_initMaterialMeasure {ω : ℝ} (hω : ω ∈ Icc 0 1) :
    IsProbabilityMeasure (initMaterialMeasure ω) := by
  refine ⟨?_⟩
  rw [initMaterialMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hω.1 (sub_nonneg.2 hω.2)]
  simp

/-- Total distance spent in material `A` up to total path length `s : ℝ≥0` by the Section 2.5.1
alternating exponential renewal process starting in `A` when `startA ω = true` and in `B` when
`startA ω = false`. -/
@[expose] def alternatingOccupation {Ω : Type*} (startA : Ω → Bool)
    (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if startA ω then alternatingOccupationA T_A T_B s ω else alternatingOccupationB T_A T_B s ω

theorem alternatingOccupation_def {Ω : Type*} (startA : Ω → Bool)
    (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupation startA T_A T_B s ω =
      if startA ω then alternatingOccupationA T_A T_B s ω
      else alternatingOccupationB T_A T_B s ω := rfl

theorem alternatingOccupation_nonneg {Ω : Type*} (startA : Ω → Bool)
    (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    0 ≤ alternatingOccupation startA T_A T_B s ω := by
  rw [alternatingOccupation_def]
  split_ifs <;> [exact alternatingOccupationA_nonneg T_A T_B s ω;
    exact alternatingOccupationB_nonneg T_A T_B s ω]

theorem alternatingOccupation_le {Ω : Type*} (startA : Ω → Bool)
    (T_A T_B : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    alternatingOccupation startA T_A T_B s ω ≤ (s : ℝ) := by
  rw [alternatingOccupation_def]
  split_ifs <;> [exact alternatingOccupationA_le T_A T_B s ω;
    exact alternatingOccupationB_le T_A T_B s ω]

private lemma measurable_arrival_fst (k : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ arrival (fun n q ↦ q.1 n) k p) := by
  have heq : (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ arrival (fun n q ↦ q.1 n) k p) =
      fun p ↦ ∑ i ∈ Finset.range k, p.1 i :=
    funext fun p ↦ arrival_def (fun n q ↦ q.1 n) k p
  rw [heq]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst

private lemma measurable_arrival_snd (k : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ arrival (fun n q ↦ q.2 n) k p) := by
  have heq : (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ arrival (fun n q ↦ q.2 n) k p) =
      fun p ↦ ∑ i ∈ Finset.range k, p.2 i :=
    funext fun p ↦ arrival_def (fun n q ↦ q.2 n) k p
  rw [heq]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd

private lemma measurable_alternatingOccupationA_pair (s : ℝ≥0) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      alternatingOccupationA (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p) := by
  have hm : ∀ N, Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      ∑ n ∈ Finset.range N, (occTerm (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p n : ℝ)) :=
    fun _ ↦ Finset.measurable_fun_sum _ fun n _ ↦ measurable_coe_nnreal_real.comp
      (((measurable_pi_apply n).comp measurable_fst).min
        ((measurable_const.sub (measurable_arrival_fst n)).sub (measurable_arrival_snd n)))
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.2 fun p ↦ (summable_occTerm_real _ _ s p).hasSum.tendsto_sum_nat)

private lemma measurable_alternatingOccupationB_pair (s : ℝ≥0) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      alternatingOccupationB (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p) := by
  have hm : ∀ N, Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      ∑ n ∈ Finset.range N, (occTermB (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p n : ℝ)) :=
    fun _ ↦ Finset.measurable_fun_sum _ fun n _ ↦ measurable_coe_nnreal_real.comp
      (((measurable_pi_apply n).comp measurable_fst).min
        ((measurable_const.sub (measurable_arrival_fst n)).sub (measurable_arrival_snd (n + 1))))
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.2 fun p ↦ (summable_occTermB_real _ _ s p).hasSum.tendsto_sum_nat)

theorem aemeasurable_alternatingOccupation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {startA : Ω → Bool} (hstart : AEMeasurable startA P)
    {T_A T_B : ℕ → Ω → ℝ≥0} (hA : ∀ n, AEMeasurable (T_A n) P)
    (hB : ∀ n, AEMeasurable (T_B n) P) (s : ℝ≥0) :
    AEMeasurable (alternatingOccupation startA T_A T_B s) P := by
  have hm : Measurable (fun p : Bool × (ℝ × ℝ) ↦ if p.1 then p.2.1 else p.2.2) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact hm.comp_aemeasurable
    (hstart.prodMk ((aemeasurable_alternatingOccupationA hA hB s).prodMk
      (aemeasurable_alternatingOccupationB hA hB s)))

/-- Exact `HasLaw` correspondence for the Section 2.5.1 alternating exponential renewal process
starting in material `A` with probability `ω` and material `B` with probability `1 - ω`:
the `A`-occupation time has law `transitMeasureA α β ω s`. -/
theorem hasLaw_alternatingOccupation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {startA : Ω → Bool} {T_A T_B : ℕ → Ω → ℝ≥0} {α β ω : ℝ}
    (hω : ω ∈ Icc 0 1)
    (hstart_indep : IndepFun startA (fun x ↦ (fun n ↦ T_A n x, fun n ↦ T_B n x)) P)
    (hstart : HasLaw startA (initMaterialMeasure ω) P)
    (hAB : IndepFun (fun x n ↦ T_A n x) (fun x n ↦ T_B n x) P)
    (hindepA : iIndepFun T_A P) (hindepB : iIndepFun T_B P)
    (hA : ∀ n, HasLaw (fun x ↦ (T_A n x : ℝ)) (expMeasure α) P)
    (hB : ∀ n, HasLaw (fun x ↦ (T_B n x : ℝ)) (expMeasure β) P) (s : ℝ≥0) :
    HasLaw (alternatingOccupation startA T_A T_B s) (transitMeasureA α β ω (s : ℝ)) P := by
  have hprob : IsProbabilityMeasure P := hindepA.isProbabilityMeasure
  have hα := pos_of_hasLaw_expMeasure (hA 0)
  have hβ := pos_of_hasLaw_expMeasure (hB 0)
  have hAm : ∀ n, AEMeasurable (T_A n) P := fun n ↦ aemeasurable_nnreal_of_coe (hA n).aemeasurable
  have hBm : ∀ n, AEMeasurable (T_B n) P := fun n ↦ aemeasurable_nnreal_of_coe (hB n).aemeasurable
  have hae := aemeasurable_alternatingOccupation hstart.aemeasurable hAm hBm s
  refine ⟨hae, ?_⟩
  have hlawA := hasLaw_alternatingOccupationA hAB hindepA hindepB hA hB s
  have hlawB := hasLaw_alternatingOccupationB hAB hindepA hindepB hA hB s
  have hindepA_occ : IndepFun startA (alternatingOccupationA T_A T_B s) P := by
    have hcomp : alternatingOccupationA T_A T_B s =
        (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
          alternatingOccupationA (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p) ∘
          (fun x ↦ (fun n ↦ T_A n x, fun n ↦ T_B n x)) := by
      ext x; simp [alternatingOccupationA_def, arrival_def]
    rw [hcomp]
    exact hstart_indep.comp measurable_id (measurable_alternatingOccupationA_pair s)
  have hindepB_occ : IndepFun startA (alternatingOccupationB T_A T_B s) P := by
    have hcomp : alternatingOccupationB T_A T_B s =
        (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
          alternatingOccupationB (fun n q ↦ q.1 n) (fun n q ↦ q.2 n) s p) ∘
          (fun x ↦ (fun n ↦ T_A n x, fun n ↦ T_B n x)) := by
      ext x; simp [alternatingOccupationB_def, arrival_def]
    rw [hcomp]
    exact hstart_indep.comp measurable_id (measurable_alternatingOccupationB_pair s)
  have hprodA := hindepA_occ.hasLaw_prod hstart hlawA
  have hprodB := hindepB_occ.hasLaw_prod hstart hlawB
  ext E hE
  rw [Measure.map_apply_of_aemeasurable hae hE]
  have hmB : NullMeasurableSet (startA ⁻¹' {false} ∩ alternatingOccupationB T_A T_B s ⁻¹' E) P :=
    (measurableSet_singleton false |>.prod hE).preimage hprodB.aemeasurable.nullMeasurable
  have hpre : alternatingOccupation startA T_A T_B s ⁻¹' E =
      (startA ⁻¹' {true} ∩ alternatingOccupationA T_A T_B s ⁻¹' E) ∪
      (startA ⁻¹' {false} ∩ alternatingOccupationB T_A T_B s ⁻¹' E) := by
    ext x
    cases hx : startA x <;> simp [alternatingOccupation_def, hx]
  have hdisj : Disjoint (startA ⁻¹' {true} ∩ alternatingOccupationA T_A T_B s ⁻¹' E)
      (startA ⁻¹' {false} ∩ alternatingOccupationB T_A T_B s ⁻¹' E) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have ht : startA x = true := hx1.1
    have hf : startA x = false := hx2.1
    simp [ht] at hf
  have h_true_E : P (startA ⁻¹' {true} ∩ alternatingOccupationA T_A T_B s ⁻¹' E) =
      ENNReal.ofReal ω * transitMeasureAA α β (s : ℝ) E := by
    have hset : startA ⁻¹' {true} ∩ alternatingOccupationA T_A T_B s ⁻¹' E =
        (fun x ↦ (startA x, alternatingOccupationA T_A T_B s x)) ⁻¹' ({true} ×ˢ E) := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable hprodA.aemeasurable
        ((measurableSet_singleton true).prod hE), hprodA.map_eq]
    have hinit := isProbabilityMeasure_initMaterialMeasure hω
    have hAA := isProbabilityMeasure_transitMeasureAA hα.le hβ.le s.coe_nonneg
    rw [Measure.prod_prod]
    simp [initMaterialMeasure_def]
  have h_false_E : P (startA ⁻¹' {false} ∩ alternatingOccupationB T_A T_B s ⁻¹' E) =
      ENNReal.ofReal (1 - ω) * transitMeasureAB α β (s : ℝ) E := by
    have hset : startA ⁻¹' {false} ∩ alternatingOccupationB T_A T_B s ⁻¹' E =
        (fun x ↦ (startA x, alternatingOccupationB T_A T_B s x)) ⁻¹' ({false} ×ˢ E) := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable hprodB.aemeasurable
        ((measurableSet_singleton false).prod hE), hprodB.map_eq]
    have hinit := isProbabilityMeasure_initMaterialMeasure hω
    have hAB' := isProbabilityMeasure_transitMeasureAB hα.le hβ.le s.coe_nonneg
    rw [Measure.prod_prod]
    simp [initMaterialMeasure_def]
  rw [hpre, measure_union₀ hmB hdisj.aedisjoint, h_true_E, h_false_E, transitMeasureA_def]
  simp [add_apply, smul_apply, smul_eq_mul]

/-- Canonical product probability measure for the Section 2.5.1 mixed-start alternating
exponential renewal process: `initMaterialMeasure ω` for the starting material paired with
`canonAlternatingMeasure α β` for independent exponential sojourn sequences. -/
@[expose] def canonMixedAlternatingMeasure (α β ω : ℝ) :
    Measure (Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) :=
  (initMaterialMeasure ω).prod (canonAlternatingMeasure α β)

theorem canonMixedAlternatingMeasure_def (α β ω : ℝ) :
    canonMixedAlternatingMeasure α β ω =
      (initMaterialMeasure ω).prod (canonAlternatingMeasure α β) := rfl

theorem isProbabilityMeasure_canonMixedAlternatingMeasure {α β ω : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hω : ω ∈ Icc 0 1) :
    IsProbabilityMeasure (canonMixedAlternatingMeasure α β ω) := by
  have hinit := isProbabilityMeasure_initMaterialMeasure hω
  have hcan := isProbabilityMeasure_canonAlternatingMeasure hα hβ
  rw [canonMixedAlternatingMeasure_def]
  infer_instance

private lemma canonMixedAlternatingMeasure_law_data {α β ω : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hω : ω ∈ Icc 0 1) :
    IsProbabilityMeasure (canonMixedAlternatingMeasure α β ω) ∧
    IndepFun (Prod.fst : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → Bool) Prod.snd
      (canonMixedAlternatingMeasure α β ω) ∧
    HasLaw (Prod.fst : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → Bool)
      (initMaterialMeasure ω) (canonMixedAlternatingMeasure α β ω) ∧
    IndepFun (fun (p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) n ↦ p.2.1 n)
      (fun p n ↦ p.2.2 n) (canonMixedAlternatingMeasure α β ω) ∧
    iIndepFun (fun n (p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) ↦ p.2.1 n)
      (canonMixedAlternatingMeasure α β ω) ∧
    iIndepFun (fun n (p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) ↦ p.2.2 n)
      (canonMixedAlternatingMeasure α β ω) ∧
    (∀ n, HasLaw (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ (p.2.1 n : ℝ))
      (expMeasure α) (canonMixedAlternatingMeasure α β ω)) ∧
    (∀ n, HasLaw (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ (p.2.2 n : ℝ))
      (expMeasure β) (canonMixedAlternatingMeasure α β ω)) := by
  have hinit := isProbabilityMeasure_initMaterialMeasure hω
  have hcan := isProbabilityMeasure_canonAlternatingMeasure hα hβ
  have hmix := isProbabilityMeasure_canonMixedAlternatingMeasure hα hβ hω
  have h1 := isProbabilityMeasure_nnrealExpMeasure hα
  have h2 := isProbabilityMeasure_nnrealExpMeasure hβ
  have hSnd : HasLaw (Prod.snd : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → (ℕ → ℝ≥0) × (ℕ → ℝ≥0))
      (canonAlternatingMeasure α β) (canonMixedAlternatingMeasure α β ω) :=
    ⟨measurable_snd.aemeasurable, by
      rw [canonMixedAlternatingMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hFst : HasLaw (Prod.fst : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → Bool)
      (initMaterialMeasure ω) (canonMixedAlternatingMeasure α β ω) :=
    ⟨measurable_fst.aemeasurable, by
      rw [canonMixedAlternatingMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hInd : IndepFun (Prod.fst : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → Bool) Prod.snd
      (canonMixedAlternatingMeasure α β ω) := by
    rw [canonMixedAlternatingMeasure_def]
    exact indepFun_prod measurable_id measurable_id
  have hFstSnd : HasLaw (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ p.2.1)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure α)
      (canonMixedAlternatingMeasure α β ω) :=
    ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
      rw [← Function.comp_def Prod.fst Prod.snd,
        ← Measure.map_map measurable_fst measurable_snd, hSnd.map_eq,
        canonAlternatingMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hSndSnd : HasLaw (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ p.2.2)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure β)
      (canonMixedAlternatingMeasure α β ω) :=
    ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
      rw [← Function.comp_def Prod.snd Prod.snd,
        ← Measure.map_map measurable_snd measurable_snd, hSnd.map_eq,
        canonAlternatingMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hAB' : IndepFun (fun (p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) n ↦ p.2.1 n)
      (fun p n ↦ p.2.2 n) (canonMixedAlternatingMeasure α β ω) := by
    change IndepFun (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)
      (canonMixedAlternatingMeasure α β ω)
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp measurable_snd).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable]
    change Measure.map Prod.snd (canonMixedAlternatingMeasure α β ω) =
        (Measure.map (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ p.2.1)
          (canonMixedAlternatingMeasure α β ω)).prod
          (Measure.map (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ p.2.2)
            (canonMixedAlternatingMeasure α β ω))
    rw [hFstSnd.map_eq, hSndSnd.map_eq, ← canonAlternatingMeasure_def]
    exact hSnd.map_eq
  obtain ⟨hIA', hA'⟩ := iIndepFun_and_hasLaw_infinitePi hα hFstSnd
  obtain ⟨hIB', hB'⟩ := iIndepFun_and_hasLaw_infinitePi hβ hSndSnd
  exact ⟨hmix, hInd, hFst, hAB', hIA', hIB', hA', hB'⟩

theorem hasLaw_alternatingOccupation_canon {α β ω : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hω : ω ∈ Icc 0 1) (s : ℝ≥0) :
    HasLaw (alternatingOccupation (fun p : Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ p.1)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n) s) (transitMeasureA α β ω (s : ℝ))
      (canonMixedAlternatingMeasure α β ω) := by
  obtain ⟨_, hInd, hFst, hAB', hIA', hIB', hA', hB'⟩ :=
    canonMixedAlternatingMeasure_law_data hα hβ hω
  exact hasLaw_alternatingOccupation hω hInd hFst hAB' hIA' hIB' hA' hB' s

/-- Existence of a canonical probability space carrying a Bernoulli(`ω`) initial-material indicator
`startA` and independent exponential sojourn sequences `(T_A, T_B)` whose mixed-start alternating
occupation time (Section 2.5.1) has exact law `transitMeasureA α β ω s`. -/
theorem exists_alternatingExponentialRenewal_mixed {α β ω : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hω : ω ∈ Icc 0 1) (s : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (startA : Ω → Bool)
      (T_A T_B : ℕ → Ω → ℝ≥0),
      IsProbabilityMeasure P ∧
      IndepFun startA (fun x ↦ (fun n ↦ T_A n x, fun n ↦ T_B n x)) P ∧
      HasLaw startA (initMaterialMeasure ω) P ∧
      IndepFun (fun x n ↦ T_A n x) (fun x n ↦ T_B n x) P ∧
      iIndepFun T_A P ∧ iIndepFun T_B P ∧
      (∀ n, HasLaw (fun x ↦ (T_A n x : ℝ)) (expMeasure α) P) ∧
      (∀ n, HasLaw (fun x ↦ (T_B n x : ℝ)) (expMeasure β) P) ∧
      HasLaw (alternatingOccupation startA T_A T_B s) (transitMeasureA α β ω (s : ℝ)) P := by
  obtain ⟨hmix, hInd, hFst, hAB', hIA', hIB', hA', hB'⟩ :=
    canonMixedAlternatingMeasure_law_data hα hβ hω
  exact ⟨Bool × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)), inferInstance, canonMixedAlternatingMeasure α β ω,
    Prod.fst, (fun n p ↦ p.2.1 n), (fun n p ↦ p.2.2 n), hmix, hInd, hFst, hAB',
    hIA', hIB', hA', hB', hasLaw_alternatingOccupation_canon hα hβ hω s⟩

end Papers.arxiv_2412_19359

end
