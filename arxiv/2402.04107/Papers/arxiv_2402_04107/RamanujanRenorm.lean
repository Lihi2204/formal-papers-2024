module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Papers.arxiv_2402_04107.DivSummand

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ramanujan Renormalization via Euler–Maclaurin Summation

This module formalizes Section 6 of J. S. Dowker, *"Casimir energy of hyperbolic elements"*,
`arXiv:2402.04107v1`, under standard Lean axioms:

1. **Euler–Maclaurin Ramanujan constant (`(ramc)`)**: defines `ramanujanConstant f J M`, proves
   the asymptotic limit characterization `∑_{n=J+1}^K f(n) - ∫_{J+1}^K f → ramanujanConstant f J M`,
   establishes truncation-order `M`-independence for smooth rapidly decaying functions and
   specifically for `divSummand σ` (`2 ≤ J`).
2. **Convexity of `divSummand 2` and sharp `σ = 2` Casimir bound**: proves convexity of
   `divSummand 2` on `[3, ∞)` and monotonicity of `deriv (divSummand 2)` on `[51, ∞)`, deduces
   nonnegativity of the `M = 0` periodic Bernoulli remainder integral, proves
   `divSummand 2 51 / 2 ≤ ramanujanConstant (divSummand 2) 50 M`, and establishes
   `-(1 / π) * ramanujanConstant (divSummand 2) 50 M < -(1 / 500 : ℝ)`, refuting the value
   `-0.0000304036` claimed in Section 6.
-/

public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Set Topology
open scoped ContDiff

private lemma exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

/-! ### 1. Euler–Maclaurin Ramanujan Constant and `M`-Independence -/

/-- Ramanujan constant `C_f(J, M)` defined via the rearranged Euler–Maclaurin remainder of
order `M` starting at `J + 1` (Section 6, `(ramc)`). -/
noncomputable def ramanujanConstant (f : ℝ → ℝ) (J M : ℕ) : ℝ :=
  f ((J : ℝ) + 1) / 2 -
    (∑ k ∈ Finset.Icc 1 M,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)) +
    ∫ x in Set.Ioi ((J : ℝ) + 1),
      (Asymptotics.periodicBernoulli (2 * M + 1) x / ((2 * M + 1).factorial : ℝ)) *
        iteratedDeriv (2 * M + 1) f x

/-- Unapplied definitional equality for `ramanujanConstant`. -/
theorem ramanujanConstant_def :
    ramanujanConstant = fun (f : ℝ → ℝ) (J M : ℕ) ↦
      f ((J : ℝ) + 1) / 2 -
        (∑ k ∈ Finset.Icc 1 M,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)) +
        ∫ x in Set.Ioi ((J : ℝ) + 1),
          (Asymptotics.periodicBernoulli (2 * M + 1) x / ((2 * M + 1).factorial : ℝ)) *
            iteratedDeriv (2 * M + 1) f x := by
  ext f J M
  rw [ramanujanConstant]

/-- Pointwise evaluation of `ramanujanConstant`. -/
@[simp]
theorem ramanujanConstant_apply (f : ℝ → ℝ) (J M : ℕ) :
    ramanujanConstant f J M =
      f ((J : ℝ) + 1) / 2 -
        (∑ k ∈ Finset.Icc 1 M,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)) +
        ∫ x in Set.Ioi ((J : ℝ) + 1),
          (Asymptotics.periodicBernoulli (2 * M + 1) x / ((2 * M + 1).factorial : ℝ)) *
            iteratedDeriv (2 * M + 1) f x := by
  rw [ramanujanConstant]

private lemma sum_Icc_eq_add_sum_Ioc_int (f : ℝ → ℝ) {J K : ℕ} (hJK : J + 1 ≤ K) :
    ∑ n ∈ Finset.Icc (J + 1) K, f (n : ℝ) =
      f ((J : ℝ) + 1) + ∑ n ∈ Finset.Ioc ((J + 1 : ℕ) : ℤ) (K : ℤ), f (n : ℝ) := by
  have hsplit : Finset.Icc (J + 1) K = insert (J + 1) (Finset.Ioc (J + 1) K) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · push_cast; rfl
  · refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) (fun _ hn ↦ by
        simp only [Finset.mem_Ioc] at hn ⊢; exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)
      (fun _ _ _ _ hab ↦ Int.ofNat.inj hab) (fun m hm ↦ by
        simp only [Finset.coe_Ioc, Set.mem_Ioc] at hm
        exact ⟨m.toNat, by simp only [Finset.coe_Ioc, Set.mem_Ioc]; omega,
          Int.toNat_of_nonneg (by omega)⟩) (fun _ _ ↦ by simp)

private lemma sum_Icc_euler_bernoulli_even (f : ℝ → ℝ) (J M K : ℕ) :
    ∑ r ∈ Finset.Icc 2 (2 * M + 1),
      ((-1 : ℝ) ^ r * (_root_.bernoulli r : ℝ) / (r.factorial : ℝ)) *
        (iteratedDeriv (r - 1) f (K : ℝ) - iteratedDeriv (r - 1) f ((J : ℝ) + 1)) =
      ∑ k ∈ Finset.Icc 1 M,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (iteratedDeriv (2 * k - 1) f (K : ℝ) - iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplitL : Finset.Icc 2 (2 * (M + 1) + 1) =
        insert (2 * M + 3) (insert (2 * M + 2) (Finset.Icc 2 (2 * M + 1))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplitR : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hodd : _root_.bernoulli (2 * M + 3) = 0 :=
      bernoulli_eq_zero_of_odd ⟨M + 1, by omega⟩ (by omega)
    have heven : (-1 : ℝ) ^ (2 * M + 2) = 1 := by
      rw [show 2 * M + 2 = 2 * (M + 1) by omega]; exact (even_two_mul (M + 1)).neg_one_pow
    rw [hsplitL, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hodd, Rat.cast_zero,
      mul_zero, zero_div, zero_mul, zero_add, ih, hsplitR, Finset.sum_insert (by simp),
      show 2 * (M + 1) = 2 * M + 2 by omega, heven, one_mul]

private lemma integrableOn_periodicBernoulli_mul (f : ℝ → ℝ) (m : ℕ) {a : ℝ}
    (hint : IntegrableOn (iteratedDeriv m f) (Set.Ioi a)) :
    IntegrableOn
      (fun x ↦ (Asymptotics.periodicBernoulli m x / (m.factorial : ℝ)) * iteratedDeriv m f x)
      (Set.Ioi a) := by
  refine (hint.norm.const_mul (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ))).mono'
    (((Asymptotics.measurable_periodicBernoulli m).div_const _).aestronglyMeasurable.mul
      hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m x)
      (Nat.cast_nonneg _)) (abs_nonneg _)

/-- **Euler–Maclaurin limit characterization of `ramanujanConstant`**: for any `f` whose derivatives
up to order `2 * M` vanish at `∞` and whose `(2 * M + 1)`-th derivative is integrable on
`(J + 1, ∞)`, the truncated difference `∑_{n=J+1}^K f(n) - ∫_{J+1}^K f` converges to
`ramanujanConstant f J M` as `K → ∞`. -/
theorem tendsto_sum_sub_integral_eq_ramanujanConstant (f : ℝ → ℝ) (J M : ℕ)
    (hf_deriv : ∀ r < 2 * M + 1, ∀ x : ℝ, (J : ℝ) + 1 ≤ x →
      HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x)
    (hf_cont : ContinuousOn (iteratedDeriv (2 * M + 1) f) (Set.Ici ((J : ℝ) + 1)))
    (hf_lim : ∀ r ≤ 2 * M, Tendsto (iteratedDeriv r f) atTop (𝓝 0))
    (hf_int : IntegrableOn (iteratedDeriv (2 * M + 1) f) (Set.Ioi ((J : ℝ) + 1))) :
    Tendsto
      (fun K : ℕ ↦ (∑ n ∈ Finset.Icc (J + 1) K, f (n : ℝ)) -
        ∫ x in ((J : ℝ) + 1)..(K : ℝ), f x)
      atTop (𝓝 (ramanujanConstant f J M)) := by
  let c0 : ℝ := f ((J : ℝ) + 1) / 2 -
    ∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
      iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)
  let S : ℕ → ℝ := fun K ↦ c0 + (f (K : ℝ) / 2 +
      ∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k - 1) f (K : ℝ)) +
      ∫ x in ((J : ℝ) + 1)..(K : ℝ),
        (Asymptotics.periodicBernoulli (2 * M + 1) x / ((2 * M + 1).factorial : ℝ)) *
          iteratedDeriv (2 * M + 1) f x
  have hlim_tail : Tendsto
      (fun K : ℕ ↦ f (K : ℝ) / 2 +
        ∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          iteratedDeriv (2 * k - 1) f (K : ℝ)) atTop (𝓝 0) := by
    have hf0 : Tendsto (fun K : ℕ ↦ f (K : ℝ) / 2) atTop (𝓝 0) := by
      have h0 : Tendsto f atTop (𝓝 0) := by
        simpa only [iteratedDeriv_zero] using hf_lim 0 (by omega)
      simpa using (h0.comp tendsto_natCast_atTop_atTop).div_const 2
    have hsum0 : Tendsto
        (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 M,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k - 1) f (K : ℝ)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 M, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hkM : 2 * k - 1 ≤ 2 * M := by have := (Finset.mem_Icc.mp hk).2; omega
      simpa using ((hf_lim (2 * k - 1) hkM).comp tendsto_natCast_atTop_atTop).const_mul
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ))
    simpa using hf0.add hsum0
  have hlim_int := intervalIntegral_tendsto_integral_Ioi ((J : ℝ) + 1)
    (integrableOn_periodicBernoulli_mul f (2 * M + 1) hf_int) tendsto_natCast_atTop_atTop
  have hS_lim : Tendsto S atTop (𝓝 (ramanujanConstant f J M)) := by
    simpa [S, c0, ramanujanConstant_apply, add_zero] using
      ((tendsto_const_nhds (x := c0)).add hlim_tail).add hlim_int
  refine hS_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (J + 1)] with K hJK
  have ha_cast : (((J + 1 : ℕ) : ℤ) : ℝ) = (J : ℝ) + 1 := by push_cast; rfl
  have hb_cast : ((K : ℤ) : ℝ) = (K : ℝ) := by push_cast; rfl
  have hem := Asymptotics.sum_Ioc_euler_maclaurin_derivChain
    (D := fun r ↦ iteratedDeriv r f) (m := 2 * M + 1) (by omega)
    (by exact_mod_cast hJK : ((J + 1 : ℕ) : ℤ) ≤ (K : ℤ))
    (fun r hr x hx ↦ hf_deriv r hr x (by rw [ha_cast] at hx; exact hx.1))
    (hf_cont.mono fun x hx ↦ by rw [ha_cast] at hx; exact hx.1)
  rw [ha_cast, hb_cast] at hem
  simp only [iteratedDeriv_zero] at hem
  have hodd_pow : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega]; exact (even_two_mul (M + 1)).neg_one_pow
  rw [sum_Icc_eq_add_sum_Ioc_int f hJK, hem, sum_Icc_euler_bernoulli_even, hodd_pow]
  have hint_mul :
      (1 / ((2 * M + 1).factorial : ℝ)) *
        (∫ x in ((J : ℝ) + 1)..(K : ℝ),
          Asymptotics.periodicBernoulli (2 * M + 1) x * iteratedDeriv (2 * M + 1) f x) =
      ∫ x in ((J : ℝ) + 1)..(K : ℝ),
        (Asymptotics.periodicBernoulli (2 * M + 1) x / ((2 * M + 1).factorial : ℝ)) *
          iteratedDeriv (2 * M + 1) f x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        (iteratedDeriv (2 * k - 1) f (K : ℝ) - iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1))) =
      (∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k - 1) f (K : ℝ)) -
      (∑ k ∈ Finset.Icc 1 M, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k - 1) f ((J : ℝ) + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hint_mul, hsum_split]
  dsimp only [S, c0]; ring

/-- **`M`-independence of the Ramanujan constant**: if `f` satisfies the Euler–Maclaurin decay
hypotheses at orders `M₁` and `M₂`, then `ramanujanConstant f J M₁ = ramanujanConstant f J M₂`. -/
theorem ramanujanConstant_indep (f : ℝ → ℝ) (J M₁ M₂ : ℕ)
    (hf_deriv : ∀ r < 2 * max M₁ M₂ + 1, ∀ x : ℝ, (J : ℝ) + 1 ≤ x →
      HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x)
    (hf_cont₁ : ContinuousOn (iteratedDeriv (2 * M₁ + 1) f) (Set.Ici ((J : ℝ) + 1)))
    (hf_cont₂ : ContinuousOn (iteratedDeriv (2 * M₂ + 1) f) (Set.Ici ((J : ℝ) + 1)))
    (hf_lim : ∀ r ≤ 2 * max M₁ M₂, Tendsto (iteratedDeriv r f) atTop (𝓝 0))
    (hf_int₁ : IntegrableOn (iteratedDeriv (2 * M₁ + 1) f) (Set.Ioi ((J : ℝ) + 1)))
    (hf_int₂ : IntegrableOn (iteratedDeriv (2 * M₂ + 1) f) (Set.Ioi ((J : ℝ) + 1))) :
    ramanujanConstant f J M₁ = ramanujanConstant f J M₂ :=
  tendsto_nhds_unique
    (tendsto_sum_sub_integral_eq_ramanujanConstant f J M₁
      (fun r hr x hx ↦ hf_deriv r (lt_of_lt_of_le hr (by omega)) x hx) hf_cont₁
      (fun r hr ↦ hf_lim r (le_trans hr (by omega))) hf_int₁)
    (tendsto_sum_sub_integral_eq_ramanujanConstant f J M₂
      (fun r hr x hx ↦ hf_deriv r (lt_of_lt_of_le hr (by omega)) x hx) hf_cont₂
      (fun r hr ↦ hf_lim r (le_trans hr (by omega))) hf_int₂)

/-- Asymptotic Euler–Maclaurin limit characterization of `ramanujanConstant (divSummand σ) J M`
for every `σ : ℝ`, `2 ≤ J`, and `M : ℕ`. -/
theorem tendsto_sum_sub_integral_divSummand (σ : ℝ) {J : ℕ} (hJ : 2 ≤ J) (M : ℕ) :
    Tendsto
      (fun K : ℕ ↦ (∑ n ∈ Finset.Icc (J + 1) K, divSummand σ (n : ℝ)) -
        ∫ x in ((J : ℝ) + 1)..(K : ℝ), divSummand σ x)
      atTop (𝓝 (ramanujanConstant (divSummand σ) J M)) := by
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJ
  have hcd := contDiffOn_divSummand σ
  refine tendsto_sum_sub_integral_eq_ramanujanConstant (divSummand σ) J M
    (fun r _ x hx ↦ ?_) ?_ (fun r _ ↦ tendsto_iteratedDeriv_divSummand_atTop σ r)
    (integrableOn_iteratedDeriv_divSummand σ (by omega) hJ3)
  · have hx_mem : x ∈ Set.Ioi (Real.exp 1) := exp_one_lt_three.trans_le (hJ3.trans hx)
    have hr_lt : ((r : ℕ) : ℕ∞ω) < (∞ : ℕ∞ω) := by
      rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)
    have hdiff_w := hcd.differentiableOn_iteratedDerivWithin hr_lt isOpen_Ioi.uniqueDiffOn x hx_mem
    have hdiff := (hdiff_w.differentiableAt (isOpen_Ioi.mem_nhds hx_mem)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx_mem) fun y hy ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm)
    rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt
  · have hsub : Set.Ici ((J : ℝ) + 1) ⊆ Set.Ioi (Real.exp 1) := fun x hx ↦
      exp_one_lt_three.trans_le (hJ3.trans hx)
    have hm_le : ((2 * M + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
      rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
    exact ((hcd.continuousOn_iteratedDerivWithin hm_le isOpen_Ioi.uniqueDiffOn).mono hsub).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi (hsub hx)).symm

/-- For every `σ : ℝ` and `2 ≤ J`, `ramanujanConstant (divSummand σ) J M` is independent of the
Euler–Maclaurin truncation order `M`. -/
theorem ramanujanConstant_divSummand_indep (σ : ℝ) {J : ℕ} (hJ : 2 ≤ J) (M₁ M₂ : ℕ) :
    ramanujanConstant (divSummand σ) J M₁ = ramanujanConstant (divSummand σ) J M₂ :=
  tendsto_nhds_unique
    (tendsto_sum_sub_integral_divSummand σ hJ M₁)
    (tendsto_sum_sub_integral_divSummand σ hJ M₂)

/-! ### 2. Convexity of `divSummand 2` and Sharp `σ = 2` Casimir Bound -/

private lemma convexOn_inv_mul_exp_neg_comp_asymptoticLength {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici (3 : ℝ))
      (fun x : ℝ ↦ (asymptoticLength x)⁻¹ * Real.exp (-c * asymptoticLength x)) := by
  let L := asymptoticLength
  let L' : ℝ → ℝ := fun x ↦ (1 + (Real.log x)⁻¹) * x⁻¹
  let L'' : ℝ → ℝ := fun x ↦ -((1 + (Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2) * (x ^ 2)⁻¹)
  let φ : ℝ → ℝ := fun t ↦ t⁻¹ * Real.exp (-c * t)
  let φ' : ℝ → ℝ := fun t ↦ -(t⁻¹ ^ 2 + c * t⁻¹) * Real.exp (-c * t)
  let φ'' : ℝ → ℝ := fun t ↦ (2 * t⁻¹ ^ 3 + 2 * c * t⁻¹ ^ 2 + c ^ 2 * t⁻¹) * Real.exp (-c * t)
  have hL_cont : ContinuousOn L (Set.Ici (3 : ℝ)) :=
    contDiffOn_asymptoticLength.continuousOn.mono fun _ hx ↦ exp_one_lt_three.trans_le hx
  have hf_cont : ContinuousOn (fun x : ℝ ↦ φ (L x)) (Set.Ici (3 : ℝ)) :=
    (hL_cont.inv₀ fun x hx ↦ (asymptoticLength_pos (by linarith [Set.mem_Ici.mp hx])).ne').mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hL_cont))
  have hL_d : ∀ x ∈ interior (Set.Ici (3 : ℝ)), HasDerivAt L (L' x) x := fun x hx ↦ by
    have hx3 : 3 < x := by rwa [interior_Ici] at hx
    have hd := (Real.hasDerivAt_log (by linarith)).fun_add
      ((Real.hasDerivAt_log (Real.log_pos (by linarith)).ne').comp x
        (Real.hasDerivAt_log (by linarith)))
    exact (hd.congr_deriv (by dsimp only [L']; ring)).congr_of_eventuallyEq
      (Eventually.of_forall asymptoticLength_apply)
  have hL'_d : ∀ x ∈ interior (Set.Ici (3 : ℝ)), HasDerivAt L' (L'' x) x := fun x hx ↦ by
    have hx3 : 3 < x := by rwa [interior_Ici] at hx
    have hx0 : x ≠ 0 := by linarith
    have hd1 := (hasDerivAt_const x (1 : ℝ)).add
      ((Real.hasDerivAt_log hx0).inv (Real.log_pos (by linarith)).ne')
    have hd2 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id x).inv hx0
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [L'', Pi.add_apply, Pi.inv_apply]
    field_simp; ring
  have hφ : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt φ (φ' t) t := fun {t} ht ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-1 / t ^ 2) t := (hasDerivAt_id t).inv ht
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * t) * (-c * 1)) t :=
      (Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c))
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [φ']; field_simp; ring
  have hφ' : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt φ' (φ'' t) t := fun {t} ht ↦ by
    have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-1 / t ^ 2) t := (hasDerivAt_id t).inv ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(u⁻¹ ^ 2 + c * u⁻¹))
        (-((2 : ℝ) * t⁻¹ ^ (2 - 1) * (-1 / t ^ 2) + c * (-1 / t ^ 2))) t :=
      ((hinv.pow 2).add (hinv.const_mul c)).neg
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * t) * (-c * 1)) t :=
      (Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c))
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [φ'']; simp only [Nat.reduceSub, pow_one]; field_simp; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (3 : ℝ)) hf_cont
    (f' := fun x ↦ φ' (L x) * L' x)
    (f'' := fun x ↦ φ'' (L x) * L' x ^ 2 + φ' (L x) * L'' x) ?_ ?_ ?_
  · intro x hx
    have hx3 : 3 < x := by rwa [interior_Ici] at hx
    exact ((hφ (asymptoticLength_pos (by linarith)).ne').comp x (hL_d x hx)).hasDerivWithinAt
  · intro x hx
    have hx3 : 3 < x := by rwa [interior_Ici] at hx
    have h1 := ((hφ' (asymptoticLength_pos (by linarith)).ne').comp x (hL_d x hx)).mul (hL'_d x hx)
    exact (h1.congr_deriv (by dsimp only [Function.comp_def]; ring)).hasDerivWithinAt
  · intro x hx
    have hx3 : 3 < x := by rwa [interior_Ici] at hx
    have hLpos : 0 < L x := asymptoticLength_pos (by linarith)
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : 0 ≤ φ'' (L x) * L' x ^ 2 := by dsimp only [φ'']; positivity
    have hφ'_neg : φ' (L x) ≤ 0 := by
      dsimp only [φ']
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
    have hL''_neg : L'' x ≤ 0 := by dsimp only [L'']; exact neg_nonpos.mpr (by positivity)
    exact add_nonneg h1 (mul_nonneg_of_nonpos_of_nonpos hφ'_neg hL''_neg)

private lemma divSummand_two_term_eq {x : ℝ} (hx : 3 ≤ x) (n : ℕ) :
    asymptoticLength x ^ (1 - (2 : ℝ)) *
        ((1 / Real.sqrt (x * Real.log x)) ^ (n + 1) / (n + 1 : ℝ) ^ (2 : ℝ)) =
      (n + 1 : ℝ) ^ (-2 : ℝ) *
        ((asymptoticLength x)⁻¹ * Real.exp (-(((n : ℝ) + 1) / 2) * asymptoticLength x)) := by
  have hw : 1 / Real.sqrt (x * Real.log x) = Real.exp (-asymptoticLength x * (1 / 2)) := by
    rw [exp_neg_asymptoticLength_mul (by linarith), Real.sqrt_eq_rpow]
  rw [hw, ← Real.exp_nat_mul, show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), show ((2 : ℝ)) = (2 : ℕ) by norm_num,
    Real.rpow_natCast]
  have hexp_arg : ((n + 1 : ℕ) : ℝ) * (-asymptoticLength x * (1 / 2)) =
      -(((n : ℝ) + 1) / 2) * asymptoticLength x := by
    push_cast; ring
  norm_num only at hexp_arg ⊢
  rw [hexp_arg]; ring

private lemma summable_divSummand_two_convex {x : ℝ} (hx : 3 ≤ x) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-2 : ℝ) *
      ((asymptoticLength x)⁻¹ * Real.exp (-(((n : ℝ) + 1) / 2) * asymptoticLength x)) := by
  have hw1 : |1 / Real.sqrt (x * Real.log x)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact one_div_sqrt_mul_log_lt_one (by linarith)
  exact ((summable_real_polylog_term 2 hw1).mul_left (asymptoticLength x ^ (1 - (2 : ℝ)))).congr
    fun n ↦ divSummand_two_term_eq hx n

/-- `divSummand 2` is convex on `[3, ∞)`. -/
theorem convexOn_divSummand_two : ConvexOn ℝ (Set.Ici (3 : ℝ)) (divSummand 2) := by
  refine ⟨convex_Ici (3 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ Set.Ici (3 : ℝ) := (convex_Ici (3 : ℝ)) hx hy ha hb hab
  have h_eq : ∀ z : ℝ, 3 ≤ z → divSummand 2 z = ∑' n : ℕ, (n + 1 : ℝ) ^ (-2 : ℝ) *
      ((asymptoticLength z)⁻¹ * Real.exp (-(((n : ℝ) + 1) / 2) * asymptoticLength z)) :=
    fun z hz ↦ (divSummand_eq_tsum 2 (by linarith)).trans
      (tsum_congr fun n ↦ divSummand_two_term_eq hz n)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, h_eq _ hxy, h_eq _ hx, h_eq _ hy]
  have hsum_x := (summable_divSummand_two_convex hx).mul_left a
  have hsum_y := (summable_divSummand_two_convex hy).mul_left b
  have hle := (summable_divSummand_two_convex hxy).tsum_le_tsum (fun n ↦ by
    have hc := ((convexOn_inv_mul_exp_neg_comp_asymptoticLength
      (by positivity : 0 ≤ (((n : ℝ) + 1) / 2))).smul
      (by positivity : 0 ≤ (n + 1 : ℝ) ^ (-2 : ℝ))).2 hx hy ha hb hab
    simpa only [smul_eq_mul] using hc) (hsum_x.add hsum_y)
  rwa [hsum_x.tsum_add hsum_y, tsum_mul_left, tsum_mul_left] at hle

/-- `deriv (divSummand 2)` is monotone nondecreasing on `[51, ∞)`. -/
theorem monotoneOn_deriv_divSummand_two :
    MonotoneOn (deriv (divSummand 2)) (Set.Ici (51 : ℝ)) := by
  have hmono : MonotoneOn (deriv (divSummand 2)) (Set.Ici (3 : ℝ)) :=
    convexOn_divSummand_two.monotoneOn_deriv fun x hx ↦
      ((contDiffOn_divSummand 2).differentiableOn (by simp) x
        (exp_one_lt_three.trans_le hx)).differentiableAt
        (isOpen_Ioi.mem_nhds (exp_one_lt_three.trans_le hx))
  exact hmono.mono (Set.Ici_subset_Ici.mpr (by norm_num))

private lemma unit_integral_periodicBernoulli_one_mul_deriv_nonneg {k : ℕ} (hk : 51 ≤ k) :
    0 ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      Asymptotics.periodicBernoulli 1 x * deriv (divSummand 2) x := by
  have hcont : ContinuousOn (deriv (divSummand 2)) (Set.Ioi (Real.exp 1)) :=
    ((contDiffOn_divSummand 2).continuousOn_iteratedDerivWithin
      (m := 1) (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
      isOpen_Ioi.uniqueDiffOn).congr fun x hx ↦ by
        rw [← iteratedDeriv_one, iteratedDerivWithin_of_isOpen isOpen_Ioi hx]
  have hcont_k : ContinuousOn (deriv (divSummand 2)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    hcont.mono fun x hx ↦
      exp_one_lt_three.trans_le (le_trans (by exact_mod_cast le_trans (by norm_num) hk) hx.1)
  rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
  have heq_Ioo : (Set.uIoo (k : ℝ) ((k : ℝ) + 1)).EqOn
      (fun x ↦ Asymptotics.periodicBernoulli 1 x * deriv (divSummand 2) x)
      (fun x ↦ (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x) := fun x hx ↦ by
    rw [Set.uIoo_of_lt (by linarith)] at hx
    have hx' : x ∈ Set.Ioo ((k : ℤ) : ℝ) ((k : ℤ) + 1) := by simpa using hx
    dsimp only
    rw [Asymptotics.periodicBernoulli_eq_of_mem_Ioo 1 hx', bernoulliFun_one]
    simp only [Int.cast_natCast]
  rw [intervalIntegral.integral_congr_uIoo heq_Ioo]
  have hmul_cont : ContinuousOn (fun x ↦ (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x)
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    ((continuousOn_id.sub continuousOn_const).sub continuousOn_const).mul hcont_k
  have hint1 := (hmul_cont.mono (Set.Icc_subset_Icc_right
    (by linarith : (k : ℝ) + 1 / 2 ≤ (k : ℝ) + 1))).intervalIntegrable_of_Icc
    (μ := volume) (by linarith)
  have hint2 := (hmul_cont.mono (Set.Icc_subset_Icc_left
    (by linarith : (k : ℝ) ≤ (k : ℝ) + 1 / 2))).intervalIntegrable_of_Icc
    (μ := volume) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in (k : ℝ)..((k : ℝ) + 1 / 2),
      (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (t - 1 / 2) * deriv (divSummand 2) (t + (k : ℝ)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun x ↦ (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x) (k : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [zero_add, add_comm (1 / 2 : ℝ) (k : ℝ)] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by ring)
  have hright : ∫ x in ((k : ℝ) + 1 / 2)..((k : ℝ) + 1),
      (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 / 2 - t) * deriv (divSummand 2) ((k : ℝ) + 1 - t) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun x ↦ (x - (k : ℝ) - 1 / 2) * deriv (divSummand 2) x) ((k : ℝ) + 1)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    rw [sub_zero, show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by ring)
  rw [hleft, hright]
  have hint_l : IntervalIntegrable
      (fun t ↦ (t - 1 / 2) * deriv (divSummand 2) (t + (k : ℝ))) volume 0 (1 / 2) :=
    ((continuous_id.sub continuous_const).continuousOn.mul
      (hcont_k.comp (by fun_prop : ContinuousOn (fun t : ℝ ↦ t + (k : ℝ)) (Set.Icc 0 (1 / 2)))
        fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable_of_Icc
      (by norm_num)
  have hint_r : IntervalIntegrable
      (fun t ↦ (1 / 2 - t) * deriv (divSummand 2) ((k : ℝ) + 1 - t)) volume 0 (1 / 2) :=
    ((continuous_const.sub continuous_id).continuousOn.mul
      (hcont_k.comp (continuous_sub_left ((k : ℝ) + 1)).continuousOn fun _ ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_add hint_l hint_r]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
  have hk_real : (51 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hder : deriv (divSummand 2) (t + (k : ℝ)) ≤ deriv (divSummand 2) ((k : ℝ) + 1 - t) :=
    monotoneOn_deriv_divSummand_two (Set.mem_Ici.mpr (by linarith [ht.1]))
      (Set.mem_Ici.mpr (by linarith [ht.2])) (by linarith [ht.2])
  have hmul : 0 ≤ (t - 1 / 2) * (deriv (divSummand 2) (t + (k : ℝ)) -
      deriv (divSummand 2) ((k : ℝ) + 1 - t)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (sub_nonpos.mpr hder)
  linarith

private lemma integral_Ioi_periodicBernoulli_one_mul_deriv_nonneg :
    0 ≤ ∫ x in Set.Ioi (51 : ℝ),
      Asymptotics.periodicBernoulli 1 x * deriv (divSummand 2) x := by
  let g : ℝ → ℝ := fun x ↦ Asymptotics.periodicBernoulli 1 x * deriv (divSummand 2) x
  have hint : IntegrableOn g (Set.Ioi (51 : ℝ)) := by
    have h := integrableOn_periodicBernoulli_mul (divSummand 2) 1
      (integrableOn_iteratedDeriv_divSummand 2 le_rfl (by norm_num : (3 : ℝ) ≤ 51))
    simpa [g, iteratedDeriv_one] using h
  have hadd : Tendsto (fun N : ℕ ↦ 51 + N) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat 51
  have hlim : Tendsto (fun N : ℕ ↦ ∫ x in (51 : ℝ)..((51 + N : ℕ) : ℝ), g x)
      atTop (𝓝 (∫ x in Set.Ioi (51 : ℝ), g x)) :=
    intervalIntegral_tendsto_integral_Ioi (51 : ℝ) hint (tendsto_natCast_atTop_atTop.comp hadd)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hpiece : ∀ m < N, IntervalIntegrable g volume
      ((51 + m : ℕ) : ℝ) ((51 + (m + 1) : ℕ) : ℝ) := fun m _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ (51 + m))]
    exact hint.mono_set (Set.Ioc_subset_Ioi_self.trans
      (Set.Ioi_subset_Ioi (by exact_mod_cast Nat.le_add_right 51 m)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hpiece
  simp only [add_zero, Nat.cast_ofNat] at hsum
  rw [← hsum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have hm := unit_integral_periodicBernoulli_one_mul_deriv_nonneg (Nat.le_add_right 51 m)
  rwa [Nat.add_assoc] at hm

/-- Sharp lower bound `divSummand 2 51 / 2 ≤ ramanujanConstant (divSummand 2) 50 M` for every
Euler–Maclaurin truncation order `M : ℕ`. -/
theorem half_divSummand_two_51_le_ramanujanConstant (M : ℕ) :
    divSummand 2 51 / 2 ≤ ramanujanConstant (divSummand 2) 50 M := by
  rw [ramanujanConstant_divSummand_indep 2 (by norm_num : 2 ≤ 50) M 0, ramanujanConstant_apply]
  have hIcc : Finset.Icc 1 0 = ∅ := by simp
  norm_num [hIcc, iteratedDeriv_one]
  exact integral_Ioi_periodicBernoulli_one_mul_deriv_nonneg

/-- **Refutation of Section 6's claimed `-0.0000304036`**: for every truncation order `M : ℕ`,
`-(1 / π) * ramanujanConstant (divSummand 2) 50 M < -(1 / 500 : ℝ)`. -/
theorem neg_div_pi_mul_ramanujanConstant_divSummand_lt (M : ℕ) :
    -(1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M < -(1 / 500 : ℝ) ∧
      -(1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M ≠ -(0.0000304036 : ℝ) := by
  have hlog51 : Real.log 51 < 4 := by
    have hpow : (2.718 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at hpow
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (lt_trans (by norm_num) hpow)
  have hlog51_pos : 0 < Real.log 51 := Real.log_pos (by norm_num)
  have hloglog51 : Real.log (Real.log 51) < 1.3864 := by
    have h1 := Real.log_lt_log hlog51_pos (by linarith : Real.log 51 < 2 ^ 2)
    rw [Real.log_pow] at h1; norm_num at h1; linarith [Real.log_two_lt_d9]
  have hL51_lt : asymptoticLength 51 < 5.3864 := by rw [asymptoticLength_apply]; linarith
  have hsqrt_lt : Real.sqrt (51 * Real.log 51) < 14.29 := by
    have hsq := Real.sqrt_lt_sqrt (by positivity) (by linarith : 51 * Real.log 51 < 14.29 ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  have hw1 : |1 / Real.sqrt (51 * Real.log 51)| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact one_div_sqrt_mul_log_lt_one (by norm_num)
  have hli_ge : 1 / Real.sqrt (51 * Real.log 51) ≤
      (Complex.polylog (((2 : ℝ) : ℂ)) ((1 / Real.sqrt (51 * Real.log 51) : ℝ) : ℂ)).re := by
    rw [polylog_ofReal_re_eq_tsum]
    simpa using (summable_real_polylog_term 2 hw1).le_tsum 0 (fun _ _ ↦ by positivity)
  have hdiv_gt : (1 / 77 : ℝ) < divSummand 2 51 := by
    rw [divSummand_apply, show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hinvL : (1 / 5.3864 : ℝ) < (asymptoticLength 51)⁻¹ :=
      one_div (asymptoticLength 51) ▸
        one_div_lt_one_div_of_lt (asymptoticLength_pos (by norm_num)) hL51_lt
    have hinvS : (1 / 14.29 : ℝ) < 1 / Real.sqrt (51 * Real.log 51) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (mul_pos (by norm_num) hlog51_pos)) hsqrt_lt
    exact lt_trans (by norm_num)
      (mul_lt_mul'' hinvL (hinvS.trans_le hli_ge) (by positivity) (by positivity))
  have hC_gt : (1 / 154 : ℝ) < ramanujanConstant (divSummand 2) 50 M :=
    lt_of_lt_of_le (by linarith) (half_divSummand_two_51_le_ramanujanConstant M)
  have hpi_gt : (1 / 3.1416 : ℝ) < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d4
  have hlt : -(1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M < -(1 / 500 : ℝ) := by
    have h1 : (1 / 500 : ℝ) < (1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M :=
      lt_trans (by norm_num) (mul_lt_mul'' hpi_gt hC_gt (by positivity) (by positivity))
    linarith
  exact ⟨hlt, ne_of_lt (lt_trans hlt (by norm_num))⟩

end Papers.arxiv_2402_04107
