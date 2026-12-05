module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Zaba, "Killing versus
   branching: Unexplored facets of diffusive relaxation", arXiv:2403.07164 (v1),
   https://arxiv.org/abs/2403.07164v1, DOI: https://doi.org/10.1103/PhysRevE.110.014127. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absorbing-Interval Dirichlet Feynman-Kac Kernel

This module formalizes the spectral expansion, boundary value problem, spatial integration, and
large-time quasi-stationary relaxation of the one-dimensional diffusion propagator on `(-1, 1)`
with absorbing endpoints and shifted infinite-well potential `V(x) = -π^2 / 8` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_07164

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private analytic helpers -/

private lemma geom_weight_lt_one {c : ℝ} (hc : 0 < c) : Real.exp (-c) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

private lemma summable_exp_neg_mul_nat_succ {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n + 1 : ℝ))) := by
  have h1 : Summable (fun n : ℕ ↦ Real.exp (-c) * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) (geom_weight_lt_one hc)).mul_left _
  refine h1.congr fun n ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

private lemma pow_nat_succ_mul_exp_le {c : ℝ} (hc : 0 < c) (k n : ℕ) :
    (n + 1 : ℝ) ^ k * Real.exp (-c * (n + 1 : ℝ)) ≤
      ((2 * (k + 1 : ℝ)) / c) ^ k * Real.exp (-(c / 2) * (n + 1 : ℝ)) := by
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have ha : 0 < c / (2 * (k + 1 : ℝ)) := by positivity
  have hlin : (c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ) ≤
      Real.exp ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ)) := by
    linarith [Real.add_one_le_exp ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ))]
  have hpow : ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ)) ^ k ≤
      Real.exp ((c / 2) * (n + 1 : ℝ)) := by
    calc
      ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ)) ^ k
          ≤ (Real.exp ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) hlin k
      _ = Real.exp ((k : ℝ) * ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ))) := by
            rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((c / 2) * (n + 1 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hne : (2 * (k + 1 : ℝ)) ≠ 0 := by positivity
            calc
              (k : ℝ) * ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ))
                  = ((k : ℝ) / (k + 1 : ℝ)) * ((c / 2) * (n + 1 : ℝ)) := by field_simp [hne]
              _ ≤ 1 * ((c / 2) * (n + 1 : ℝ)) := by
                  gcongr; rw [div_le_one (by positivity)]; linarith
              _ = (c / 2) * (n + 1 : ℝ) := one_mul _
  have hrew : (n + 1 : ℝ) ^ k =
      ((2 * (k + 1 : ℝ)) / c) ^ k * ((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ)) ^ k := by
    rw [← mul_pow]; congr 1
    have hc0 : c ≠ 0 := hc.ne'
    have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hc0, hk0]
  calc
    (n + 1 : ℝ) ^ k * Real.exp (-c * (n + 1 : ℝ))
        = ((2 * (k + 1 : ℝ)) / c) ^ k *
            (((c / (2 * (k + 1 : ℝ))) * (n + 1 : ℝ)) ^ k * Real.exp (-c * (n + 1 : ℝ))) := by
          rw [hrew, mul_assoc]
    _ ≤ ((2 * (k + 1 : ℝ)) / c) ^ k *
          (Real.exp ((c / 2) * (n + 1 : ℝ)) * Real.exp (-c * (n + 1 : ℝ))) := by gcongr
    _ = ((2 * (k + 1 : ℝ)) / c) ^ k * Real.exp (-(c / 2) * (n + 1 : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma summable_pow_nat_succ_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ k * Real.exp (-c * (n + 1 : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (pow_nat_succ_mul_exp_le hc k) ?_
  exact (summable_exp_neg_mul_nat_succ (by positivity : 0 < c / 2)).mul_left _

private lemma exp_dirichlet_le_exp_linear {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (n : ℕ) :
    Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) ≤
      Real.exp (-(Real.pi ^ 2 * t₀ / 8) * (n + 1 : ℝ)) := by
  refine Real.exp_le_exp.mpr ?_
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnsq : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  have h1 : (n + 1 : ℝ) * t₀ ≤ (n + 1 : ℝ) ^ 2 * t := by nlinarith
  nlinarith

private lemma abs_untamedTerm_le (y x t₀ t : ℝ) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (n : ℕ) :
    ‖Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)‖ ≤
      Real.exp (-(Real.pi ^ 2 * t₀ / 8) * (n + 1 : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
        |Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
        |Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)|
        ≤ Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
    _ = Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) := by ring
    _ ≤ Real.exp (-(Real.pi ^ 2 * t₀ / 8) * (n + 1 : ℝ)) :=
          exp_dirichlet_le_exp_linear ht₀ ht n

private lemma sum_range_two_mul {f : ℕ → ℝ} (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), f n = ∑ l ∈ Finset.range N, (f (2 * l) + f (2 * l + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = (2 * N + 1) + 1 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma tsum_eq_tsum_even_of_odd_eq_zero {f : ℕ → ℝ} (hf : Summable f)
    (hodd : ∀ l : ℕ, f (2 * l + 1) = 0) :
    ∑' n : ℕ, f n = ∑' l : ℕ, f (2 * l) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp h2N
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), f n) =
      (fun N : ℕ ↦ ∑ l ∈ Finset.range N, f (2 * l)) := by
    ext N; rw [sum_range_two_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hodd l, add_zero]
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1
    (hf.comp_injective fun _ _ h ↦ by omega).hasSum.tendsto_sum_nat

private lemma sin_nat_succ_pi_div_two_even (l : ℕ) :
    Real.sin (((2 * l : ℕ) + 1 : ℝ) * Real.pi * (0 + 1 : ℝ) / 2) = (-1 : ℝ) ^ l := by
  have harg : (((2 * l : ℕ) + 1 : ℝ) * Real.pi * (0 + 1 : ℝ) / 2) =
      (l : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private lemma sin_nat_succ_pi_div_two_odd (l : ℕ) :
    Real.sin (((2 * l + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1 : ℝ) / 2) = 0 := by
  have harg : (((2 * l + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1 : ℝ) / 2) =
      ((l + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [harg, Real.sin_nat_mul_pi]

private noncomputable def oddModeWeight (t : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2)

private noncomputable def leibnizMassCoeff (l : ℕ) : ℝ :=
  4 * (-1 : ℝ) ^ l / ((2 * l + 1 : ℝ) * Real.pi)

private lemma abs_leibnizMassCoeff_le (l : ℕ) : |leibnizMassCoeff l| ≤ 4 / Real.pi := by
  simp only [leibnizMassCoeff]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_pos (by positivity : 0 < (2 * l + 1 : ℝ) * Real.pi)]
  have hden : (1 : ℝ) ≤ 2 * (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  gcongr; nlinarith [Real.pi_pos]

private lemma oddModeWeight_bound {t : ℝ} (ht : 0 < t) (l : ℕ) :
    oddModeWeight t l ≤ (Real.exp (-(Real.pi ^ 2 * t))) ^ l := by
  simp only [oddModeWeight]
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hpit : 0 < Real.pi ^ 2 * t := by positivity
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hquad : (l : ℝ) ≤ (l : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp
    · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
      nlinarith
  have h2 : 2 * (l : ℝ) ≤ (l : ℝ) ^ 2 + (l : ℝ) := by linarith
  nlinarith

private lemma summable_oddModeWeight {t : ℝ} (ht : 0 < t) : Summable (oddModeWeight t) := by
  have hc : 0 < Real.pi ^ 2 * t := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (oddModeWeight_bound ht)
    (summable_geometric_of_lt_one (Real.exp_nonneg _) (geom_weight_lt_one hc))

private lemma oddModeWeight_tail_tsum_le {t : ℝ} (ht : 0 < t) :
    (∑' l : ℕ, oddModeWeight t (l + 1)) ≤
      Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t))) := by
  have hc : 0 < Real.pi ^ 2 * t := by positivity
  have hr0 : 0 ≤ Real.exp (-(Real.pi ^ 2 * t)) := Real.exp_nonneg _
  have hr1 : Real.exp (-(Real.pi ^ 2 * t)) < 1 := geom_weight_lt_one hc
  have hgeom : Summable (fun l : ℕ ↦
      Real.exp (-(Real.pi ^ 2 * t)) * (Real.exp (-(Real.pi ^ 2 * t))) ^ l) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc
    (∑' l : ℕ, oddModeWeight t (l + 1))
        ≤ ∑' l : ℕ, Real.exp (-(Real.pi ^ 2 * t)) * (Real.exp (-(Real.pi ^ 2 * t))) ^ l := by
          refine Summable.tsum_le_tsum (fun l ↦ ?_)
            ((summable_oddModeWeight ht).comp_injective fun _ _ h ↦ by omega) hgeom
          simpa [pow_succ', mul_comm] using oddModeWeight_bound ht (l + 1)
    _ = Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma tendsto_geom_tail_bound_atTop :
    Tendsto (fun t : ℝ ↦
      Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t)))) atTop (𝓝 0) := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlin : Tendsto (fun t : ℝ ↦ (-(Real.pi ^ 2)) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith : -(Real.pi ^ 2) < 0) tendsto_id
  have hrew : (fun t : ℝ ↦ Real.exp (-(Real.pi ^ 2 * t))) =
      (fun t : ℝ ↦ Real.exp ((-(Real.pi ^ 2)) * t)) := by
    ext t; ring_nf
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(Real.pi ^ 2 * t))) atTop (𝓝 0) := by
    rw [hrew]; exact Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(Real.pi ^ 2 * t))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  have hdiv := h0.div hden (by norm_num : (1 - 0 : ℝ) ≠ 0)
  rwa [zero_div] at hdiv

private lemma coeff_exp_trig_le {A E E' S₁ S₂ : ℝ} (hA : 0 ≤ A) (hE0 : 0 ≤ E)
    (hEE' : E ≤ E') (hS1_0 : 0 ≤ S₁) (hS1 : S₁ ≤ 1) (hS2_0 : 0 ≤ S₂) (hS2 : S₂ ≤ 1) :
    A * E * S₁ * S₂ ≤ A * E' * 1 * 1 :=
  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hEE' hA) hS1 hS1_0
    (mul_nonneg hA (le_trans hE0 hEE'))) hS2 hS2_0
    (mul_nonneg (mul_nonneg hA (le_trans hE0 hEE')) zero_le_one)

/-! ### Dirichlet heat kernels on the absorbing interval `(-1, 1)` -/

/-- Untamed Dirichlet heat kernel `k_0^{int}(y, x, t)` on the interval `(-1, 1)` with diffusion
coefficient `1 / 2` and absorbing endpoints `±1`. -/
noncomputable def untamedIntervalKernel (y x t : ℝ) : ℝ :=
  ∑' n : ℕ,
    Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)

/-- Unfolding identity for `untamedIntervalKernel`. -/
theorem untamedIntervalKernel_def (y x t : ℝ) :
    untamedIntervalKernel y x t =
      ∑' n : ℕ,
        Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
  unfold untamedIntervalKernel; rfl

/-- Tamed Feynman-Kac kernel `k^{int}(y, x, t) = exp(π^2 t / 8) k_0^{int}(y, x, t)` associated with
the shifted infinite-well potential `V(x) = -π^2 / 8` on `(-1, 1)`. -/
noncomputable def tamedIntervalKernel (y x t : ℝ) : ℝ :=
  Real.exp (Real.pi ^ 2 * t / 8) * untamedIntervalKernel y x t

/-- Unfolding identity for `tamedIntervalKernel`. -/
theorem tamedIntervalKernel_def (y x t : ℝ) :
    tamedIntervalKernel y x t =
      Real.exp (Real.pi ^ 2 * t / 8) * untamedIntervalKernel y x t := by
  unfold tamedIntervalKernel; rfl

/-- For every `t > 0` and all `y, x : ℝ`, the eigenfunction series defining `untamedIntervalKernel`
is summable. -/
theorem summable_untamedIntervalKernel (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
  have hc : 0 < Real.pi ^ 2 * t / 8 := by positivity
  exact Summable.of_norm_bounded (summable_exp_neg_mul_nat_succ hc)
    fun n ↦ abs_untamedTerm_le y x t t ht le_rfl n

/-- Spatial symmetry `k_0^{int}(y, x, t) = k_0^{int}(x, y, t)`. -/
theorem untamedIntervalKernel_comm (y x t : ℝ) :
    untamedIntervalKernel y x t = untamedIntervalKernel x y t := by
  simp only [untamedIntervalKernel_def]
  exact tsum_congr fun _ ↦ by ring

/-- Spatial symmetry `k^{int}(y, x, t) = k^{int}(x, y, t)`. -/
theorem tamedIntervalKernel_comm (y x t : ℝ) :
    tamedIntervalKernel y x t = tamedIntervalKernel x y t := by
  simp only [tamedIntervalKernel_def, untamedIntervalKernel_comm]

/-- Left absorbing boundary condition `k_0^{int}(y, -1, t) = 0`. -/
theorem untamedIntervalKernel_boundary_left (y t : ℝ) :
    untamedIntervalKernel y (-1) t = 0 := by
  simp [untamedIntervalKernel_def]

/-- Right absorbing boundary condition `k_0^{int}(y, 1, t) = 0`. -/
theorem untamedIntervalKernel_boundary_right (y t : ℝ) :
    untamedIntervalKernel y 1 t = 0 := by
  simp only [untamedIntervalKernel_def]
  have hzero : ∀ n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * (1 + 1 : ℝ) / 2) = 0 := by
    intro n
    have harg : (n + 1 : ℝ) * Real.pi * (1 + 1 : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_nat_mul_pi]
  simp [hzero]

/-- Left absorbing boundary condition `k^{int}(y, -1, t) = 0`. -/
theorem tamedIntervalKernel_boundary_left (y t : ℝ) :
    tamedIntervalKernel y (-1) t = 0 := by
  simp [tamedIntervalKernel_def, untamedIntervalKernel_boundary_left]

/-- Right absorbing boundary condition `k^{int}(y, 1, t) = 0`. -/
theorem tamedIntervalKernel_boundary_right (y t : ℝ) :
    tamedIntervalKernel y 1 t = 0 := by
  simp [tamedIntervalKernel_def, untamedIntervalKernel_boundary_right]

/-! ### Heat and Feynman-Kac PDEs for `t > 0` -/

private lemma hasDerivAt_untamedIntervalKernel_t (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ untamedIntervalKernel y x s)
      (∑' n : ℕ,
        -(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8) *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) t := by
  simp only [untamedIntervalKernel_def]
  set t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  have hc : 0 < Real.pi ^ 2 * t₀ / 8 := by positivity
  set u : ℕ → ℝ := fun n ↦
    (Real.pi ^ 2 / 8) * ((n + 1 : ℝ) ^ 2 * Real.exp (-(Real.pi ^ 2 * t₀ / 8) * (n + 1 : ℝ)))
  have hu : Summable u := (summable_pow_nat_succ_mul_exp hc 2).mul_left _
  let g : ℕ → ℝ → ℝ := fun n s ↦
    Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * s / 8)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    -(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8) *
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * s / 8)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  have ht_mem : t ∈ Ioi t₀ := mem_Ioi.mpr (by dsimp only [t₀]; linarith)
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu
    (isOpen_Ioi : IsOpen (Ioi t₀)) (isPreconnected_Ioi : IsPreconnected (Ioi t₀))
    (fun n s _ ↦ ?_) (fun n s hs ↦ ?_) (y₀ := t) ht_mem
    (summable_untamedIntervalKernel y x ht) ht_mem
  · have hlin : HasDerivAt (fun r : ℝ ↦ -(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * r / 8))
        (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8)) s := by
      convert (hasDerivAt_id s).const_mul (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8)) using 1
      · ext r; simp only [id_eq]; ring
      · ring
    have hexp := (Real.hasDerivAt_exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * s / 8))).comp s hlin
    have hmul := hexp.mul_const (Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
    convert hmul using 1
    · ext r; dsimp only [g, Function.comp]; ring
    · dsimp only [g']; ring
  · have hs_ge : t₀ ≤ s := le_of_lt (mem_Ioi.mp hs)
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8),
      abs_of_pos (Real.exp_pos _)]
    calc
      ((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8 *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * s / 8)) *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ ((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8 *
              Real.exp (-(Real.pi ^ 2 * t₀ / 8) * (n + 1 : ℝ)) * 1 * 1 :=
            coeff_exp_trig_le (by positivity) (Real.exp_nonneg _)
              (exp_dirichlet_le_exp_linear ht₀ hs_ge n)
              (abs_nonneg _) (Real.abs_sin_le_one _)
              (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = u n := by simp only [u]; ring

private lemma hasDerivAt_untamedIntervalKernel_x (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun v ↦ untamedIntervalKernel y v t)
      (∑' n : ℕ,
        ((n + 1 : ℝ) * Real.pi / 2) *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) x := by
  simp only [untamedIntervalKernel_def]
  have hc : 0 < Real.pi ^ 2 * t / 8 := by positivity
  set u : ℕ → ℝ := fun n ↦
    (Real.pi / 2) * ((n + 1 : ℝ) ^ 1 * Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ)))
  have hu : Summable u := (summable_pow_nat_succ_mul_exp hc 1).mul_left _
  let g : ℕ → ℝ → ℝ := fun n v ↦
    Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (v + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  let g' : ℕ → ℝ → ℝ := fun n v ↦
    ((n + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
      Real.cos ((n + 1 : ℝ) * Real.pi * (v + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  refine hasDerivAt_tsum (g := g) (g' := g') hu (fun n v ↦ ?_) (fun n v ↦ ?_)
    (summable_untamedIntervalKernel y x ht) x
  · have hlin : HasDerivAt (fun r : ℝ ↦ (n + 1 : ℝ) * Real.pi * (r + 1) / 2)
        ((n + 1 : ℝ) * Real.pi / 2) v := by
      convert ((hasDerivAt_id v).add_const 1).const_mul ((n + 1 : ℝ) * Real.pi / 2) using 1
      · ext r; simp only [id_eq]; ring
      · ring
    have hsin := (Real.hasDerivAt_sin ((n + 1 : ℝ) * Real.pi * (v + 1) / 2)).comp v hlin
    have hmul := (hsin.const_mul (Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)))).mul_const
      (Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
    refine hmul.congr_deriv ?_
    dsimp only [g']; ring
  · dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / 2),
      abs_of_pos (Real.exp_pos _)]
    calc
      (n + 1 : ℝ) * Real.pi / 2 *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          |Real.cos ((n + 1 : ℝ) * Real.pi * (v + 1) / 2)| *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ (n + 1 : ℝ) * Real.pi / 2 *
              Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ)) * 1 * 1 :=
            coeff_exp_trig_le (by positivity) (Real.exp_nonneg _)
              (exp_dirichlet_le_exp_linear ht le_rfl n)
              (abs_nonneg _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = u n := by simp only [u, pow_one]; ring

private lemma hasDerivAt_deriv_untamedIntervalKernel_x (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun v ↦ deriv (fun w ↦ untamedIntervalKernel y w t) v)
      (∑' n : ℕ,
        -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) x := by
  have heq : (fun v ↦ deriv (fun w ↦ untamedIntervalKernel y w t) v) =
      (fun v ↦ ∑' n : ℕ,
        ((n + 1 : ℝ) * Real.pi / 2) *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (v + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
    ext v; exact (hasDerivAt_untamedIntervalKernel_x y v ht).deriv
  rw [heq]
  have hc : 0 < Real.pi ^ 2 * t / 8 := by positivity
  set u : ℕ → ℝ := fun n ↦
    ((Real.pi / 2) ^ 2) * ((n + 1 : ℝ) ^ 2 * Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ)))
  have hu : Summable u := (summable_pow_nat_succ_mul_exp hc 2).mul_left _
  let g : ℕ → ℝ → ℝ := fun n v ↦
    ((n + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
      Real.cos ((n + 1 : ℝ) * Real.pi * (v + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  let g' : ℕ → ℝ → ℝ := fun n v ↦
    -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) *
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (v + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)
  have hg0 : Summable fun n ↦ g n x := by
    refine Summable.of_norm_bounded
      ((summable_pow_nat_succ_mul_exp hc 1).mul_left (Real.pi / 2)) fun n ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / 2),
      abs_of_pos (Real.exp_pos _)]
    calc
      (n + 1 : ℝ) * Real.pi / 2 *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          |Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ (n + 1 : ℝ) * Real.pi / 2 *
              Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ)) * 1 * 1 :=
            coeff_exp_trig_le (by positivity) (Real.exp_nonneg _)
              (exp_dirichlet_le_exp_linear ht le_rfl n)
              (abs_nonneg _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = (Real.pi / 2) * ((n + 1 : ℝ) ^ 1 * Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ))) := by
            rw [pow_one]; ring
  refine hasDerivAt_tsum (g := g) (g' := g') hu (fun n v ↦ ?_) (fun n v ↦ ?_) hg0 x
  · have hlin : HasDerivAt (fun r : ℝ ↦ (n + 1 : ℝ) * Real.pi * (r + 1) / 2)
        ((n + 1 : ℝ) * Real.pi / 2) v := by
      convert ((hasDerivAt_id v).add_const 1).const_mul ((n + 1 : ℝ) * Real.pi / 2) using 1
      · ext r; simp only [id_eq]; ring
      · ring
    have hcos := (Real.hasDerivAt_cos ((n + 1 : ℝ) * Real.pi * (v + 1) / 2)).comp v hlin
    have hmul := (hcos.const_mul (((n + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)))).mul_const
      (Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
    refine hmul.congr_deriv ?_
    dsimp only [g']; ring
  · dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc
      ((n + 1 : ℝ) * Real.pi / 2) ^ 2 *
          Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (v + 1) / 2)| *
          |Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ ((n + 1 : ℝ) * Real.pi / 2) ^ 2 *
              Real.exp (-(Real.pi ^ 2 * t / 8) * (n + 1 : ℝ)) * 1 * 1 :=
            coeff_exp_trig_le (sq_nonneg _) (Real.exp_nonneg _)
              (exp_dirichlet_le_exp_linear ht le_rfl n)
              (abs_nonneg _) (Real.abs_sin_le_one _)
              (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = u n := by simp only [u]; ring

/-- Diffusion heat equation `∂_t k_0^{int}(y, x, t) = (1 / 2) ∂_x^2 k_0^{int}(y, x, t)` for
`t > 0`. -/
theorem untamedIntervalKernel_pde (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ untamedIntervalKernel y x s) t =
      (1 / 2 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ untamedIntervalKernel y w t) v) x := by
  rw [(hasDerivAt_untamedIntervalKernel_t y x ht).deriv,
    (hasDerivAt_deriv_untamedIntervalKernel_x y x ht).deriv, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Tamed Feynman-Kac PDE
`∂_t k^{int}(y, x, t) = (1 / 2) ∂_x^2 k^{int}(y, x, t) + (π^2 / 8) k^{int}(y, x, t)` for
`t > 0`. -/
theorem tamedIntervalKernel_pde (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ tamedIntervalKernel y x s) t =
      (1 / 2 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ tamedIntervalKernel y w t) v) x +
        (Real.pi ^ 2 / 8) * tamedIntervalKernel y x t := by
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.pi ^ 2 * s / 8))
      ((Real.pi ^ 2 / 8) * Real.exp (Real.pi ^ 2 * t / 8)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi ^ 2 * s / 8) (Real.pi ^ 2 / 8) t := by
      convert (hasDerivAt_id t).const_mul (Real.pi ^ 2 / 8) using 1
      · ext s; simp only [id_eq]; ring
      · ring
    exact ((Real.hasDerivAt_exp (Real.pi ^ 2 * t / 8)).comp t hlin).congr_deriv (mul_comm _ _)
  have hprod : HasDerivAt (fun s : ℝ ↦ tamedIntervalKernel y x s)
      (((Real.pi ^ 2 / 8) * Real.exp (Real.pi ^ 2 * t / 8)) * untamedIntervalKernel y x t +
        Real.exp (Real.pi ^ 2 * t / 8) *
          ∑' n : ℕ,
            -(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 / 8) *
              Real.exp (-(((n + 1 : ℝ) ^ 2) * Real.pi ^ 2 * t / 8)) *
              Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
              Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) t := by
    have hm := hexp_d.mul (hasDerivAt_untamedIntervalKernel_t y x ht)
    convert hm using 1
    ext s; simp [tamedIntervalKernel_def]
  have hx1 : (fun v ↦ deriv (fun w ↦ tamedIntervalKernel y w t) v) =
      (fun v ↦ Real.exp (Real.pi ^ 2 * t / 8) * deriv (fun w ↦ untamedIntervalKernel y w t) v) := by
    ext v
    have hfun : (fun w ↦ tamedIntervalKernel y w t) =
        (fun w ↦ Real.exp (Real.pi ^ 2 * t / 8) * untamedIntervalKernel y w t) := by
      ext w; exact tamedIntervalKernel_def y w t
    rw [hfun]
    exact deriv_const_mul _ (hasDerivAt_untamedIntervalKernel_x y v ht).differentiableAt
  have hx2 : deriv (fun v ↦ deriv (fun w ↦ tamedIntervalKernel y w t) v) x =
      Real.exp (Real.pi ^ 2 * t / 8) *
        deriv (fun v ↦ deriv (fun w ↦ untamedIntervalKernel y w t) v) x := by
    rw [hx1]
    exact deriv_const_mul _ (hasDerivAt_deriv_untamedIntervalKernel_x y x ht).differentiableAt
  rw [hprod.deriv, ← (hasDerivAt_untamedIntervalKernel_t y x ht).deriv,
    hx2, untamedIntervalKernel_pde y x ht, tamedIntervalKernel_def]
  ring

/-! ### Origin-released kernel `k^{int}(0, x, t)` and asymptotic profile `K^{int}(x)` -/

/-- Tamed absorbing-interval kernel `k^{int}(x, t) = k^{int}(0, x, t)` for paths released at the
midpoint `y = 0` at `t = 0`. -/
noncomputable def intervalOriginKernel (x t : ℝ) : ℝ :=
  tamedIntervalKernel 0 x t

/-- Unfolding identity for `intervalOriginKernel`. -/
theorem intervalOriginKernel_def (x t : ℝ) :
    intervalOriginKernel x t = tamedIntervalKernel 0 x t := by
  unfold intervalOriginKernel; rfl

/-- Large-time asymptotic profile `K^{int}(x) = cos(π x / 2)` on `(-1, 1)`. -/
noncomputable def intervalAsymptoticProfile (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x / 2)

/-- Unfolding identity for `intervalAsymptoticProfile`. -/
theorem intervalAsymptoticProfile_def (x : ℝ) :
    intervalAsymptoticProfile x = Real.cos (Real.pi * x / 2) := by
  unfold intervalAsymptoticProfile; rfl

/-- Trigonometric identity `cos(π x / 2) = sin(π (x + 1) / 2)`. -/
theorem intervalAsymptoticProfile_eq_sin (x : ℝ) :
    intervalAsymptoticProfile x = Real.sin (Real.pi * (x + 1) / 2) := by
  have harg : Real.pi * (x + 1) / 2 = Real.pi * x / 2 + Real.pi / 2 := by ring
  rw [intervalAsymptoticProfile_def]
  rw [harg, Real.sin_add_pi_div_two]

/-- Odd-harmonic series expansion of `k^{int}(0, x, t)` for `t > 0`:
`k^{int}(0, x, t) = ∑_{l=0}^∞ (-1)^l exp(-(l^2 + l) π^2 t / 2) sin((2l + 1) π (x + 1) / 2)`. -/
theorem intervalOriginKernel_eq_odd_tsum (x : ℝ) {t : ℝ} (ht : 0 < t) :
    intervalOriginKernel x t =
      ∑' l : ℕ,
        (-1 : ℝ) ^ l *
          Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2) *
          Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2) := by
  rw [intervalOriginKernel_def, tamedIntervalKernel_def, untamedIntervalKernel_def]
  rw [tsum_eq_tsum_even_of_odd_eq_zero (summable_untamedIntervalKernel 0 x ht)]
  · rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [sin_nat_succ_pi_div_two_even l]
    have hcast : ((2 * l : ℕ) + 1 : ℝ) = 2 * (l : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hexp : Real.exp (Real.pi ^ 2 * t / 8) *
        Real.exp (-(((2 * (l : ℝ) + 1) ^ 2) * Real.pi ^ 2 * t / 8)) =
        Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (Real.pi ^ 2 * t / 8) *
          (Real.exp (-(((2 * (l : ℝ) + 1) ^ 2) * Real.pi ^ 2 * t / 8)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x + 1) / 2) * (-1 : ℝ) ^ l)
          = (-1 : ℝ) ^ l *
              (Real.exp (Real.pi ^ 2 * t / 8) *
                Real.exp (-(((2 * (l : ℝ) + 1) ^ 2) * Real.pi ^ 2 * t / 8))) *
              Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x + 1) / 2) := by ring
      _ = (-1 : ℝ) ^ l *
            Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x + 1) / 2) := by rw [hexp]
  · intro l; rw [sin_nat_succ_pi_div_two_odd l, mul_zero]

/-- Uniform-in-`x` large-time error bound between `k^{int}(0, x, t)` and `cos(π x / 2)` for
`t > 0`. -/
theorem abs_intervalOriginKernel_sub_profile_le (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |intervalOriginKernel x t - intervalAsymptoticProfile x| ≤
      Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t))) := by
  have hsumm : Summable fun l : ℕ ↦
      (-1 : ℝ) ^ l * oddModeWeight t l *
        Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2) := by
    refine Summable.of_norm_bounded (summable_oddModeWeight ht) fun l ↦ ?_
    dsimp only [oddModeWeight]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
  rw [intervalOriginKernel_eq_odd_tsum x ht]
  change |∑' l : ℕ, (-1 : ℝ) ^ l * oddModeWeight t l *
      Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2) - intervalAsymptoticProfile x| ≤ _
  rw [← hsumm.sum_add_tsum_nat_add 1]
  have h0 : (∑ i ∈ Finset.range 1,
      (-1 : ℝ) ^ i * oddModeWeight t i *
        Real.sin ((2 * i + 1 : ℝ) * Real.pi * (x + 1) / 2)) =
      intervalAsymptoticProfile x := by
    simp [oddModeWeight, intervalAsymptoticProfile_eq_sin]
  rw [h0, add_sub_cancel_left]
  calc
    |∑' l : ℕ, (-1 : ℝ) ^ (l + 1) * oddModeWeight t (l + 1) *
        Real.sin ((2 * ((l + 1 : ℕ) : ℝ) + 1) * Real.pi * (x + 1) / 2)|
        ≤ ∑' l : ℕ, ‖(-1 : ℝ) ^ (l + 1) * oddModeWeight t (l + 1) *
            Real.sin ((2 * ((l + 1 : ℕ) : ℝ) + 1) * Real.pi * (x + 1) / 2)‖ :=
          norm_tsum_le_tsum_norm (hsumm.norm.comp_injective fun _ _ h ↦ by omega)
    _ ≤ ∑' l : ℕ, oddModeWeight t (l + 1) := by
          refine Summable.tsum_le_tsum (fun l ↦ ?_)
            (hsumm.norm.comp_injective fun _ _ h ↦ by omega)
            ((summable_oddModeWeight ht).comp_injective fun _ _ h ↦ by omega)
          dsimp only [oddModeWeight]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
    _ ≤ Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t))) :=
          oddModeWeight_tail_tsum_le ht

theorem tendsto_intervalOriginKernel_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦ intervalOriginKernel x t) atTop (𝓝 (intervalAsymptoticProfile x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ tendsto_geom_tail_bound_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_norm, Real.norm_eq_abs]
  exact abs_intervalOriginKernel_sub_profile_le x ht

/-! ### Odd-mode spatial integrals and total mass `K^{int}(t)` -/

/-- Exact integral of the `l`-th odd Dirichlet sine mode over `[-1, 1]`:
`∫ x in (-1)..1, sin((2l + 1) π (x + 1) / 2) = 4 / ((2l + 1) π)`. -/
theorem integral_odd_sine_mode (l : ℕ) :
    ∫ x in (-1 : ℝ)..1, Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2) =
      4 / ((2 * l + 1 : ℝ) * Real.pi) := by
  set c : ℝ := (2 * l + 1 : ℝ) * Real.pi / 2
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -c⁻¹ * Real.cos (c * (u + 1)))
        (Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2)) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ ↦ c * (u + 1)) c x := by
      simpa using (((hasDerivAt_id x).add_const 1).const_mul c)
    have hcos := (Real.hasDerivAt_cos (c * (x + 1))).comp x hlin
    have hmul : HasDerivAt (fun u : ℝ ↦ -c⁻¹ * Real.cos (c * (u + 1)))
        (-c⁻¹ * (-Real.sin (c * (x + 1)) * c)) x := by
      simpa [Function.comp] using hcos.const_mul (-c⁻¹)
    have hval : -c⁻¹ * (-Real.sin (c * (x + 1)) * c) =
        Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2) := by
      have h1 : -c⁻¹ * (-Real.sin (c * (x + 1)) * c) = Real.sin (c * (x + 1)) := by
        field_simp [hc]
      rw [h1]; simp only [c]; ring_nf
    rwa [hval] at hmul
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : c * (1 + 1 : ℝ) = ((2 * l + 1 : ℕ) : ℝ) * Real.pi := by
    simp only [c]; push_cast; ring
  have hm1 : c * (-1 + 1 : ℝ) = 0 := by ring
  rw [h1, hm1, Real.cos_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (2 * l + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [Real.cos_zero, hpow]
  simp only [c]
  have hne : (2 * (l : ℝ) + 1) * Real.pi ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Total mass `K^{int}(t) = ∫_{-1}^1 k^{int}(0, x, t) dx` of the tamed absorbing-interval
process at time `t`. -/
noncomputable def intervalTotalMass (t : ℝ) : ℝ :=
  ∑' l : ℕ,
    (4 * (-1 : ℝ) ^ l / ((2 * l + 1 : ℝ) * Real.pi)) *
      Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2)

/-- Unfolding identity for `intervalTotalMass`. -/
theorem intervalTotalMass_def (t : ℝ) :
    intervalTotalMass t =
      ∑' l : ℕ,
        (4 * (-1 : ℝ) ^ l / ((2 * l + 1 : ℝ) * Real.pi)) *
          Real.exp (-((l : ℝ) ^ 2 + l) * Real.pi ^ 2 * t / 2) := by
  unfold intervalTotalMass; rfl

/-- Spatial integral identity `∫ x in (-1)..1, k^{int}(0, x, t) = K^{int}(t)` for `t > 0`. -/
theorem integral_intervalOriginKernel_eq {t : ℝ} (ht : 0 < t) :
    ∫ x in (-1 : ℝ)..1, intervalOriginKernel x t = intervalTotalMass t := by
  have heq : (fun x : ℝ ↦ intervalOriginKernel x t) =
      (fun x : ℝ ↦ ∑' l : ℕ,
        (-1 : ℝ) ^ l * oddModeWeight t l *
          Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2)) := by
    ext x; exact intervalOriginKernel_eq_odd_tsum x ht
  rw [heq]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  set μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  set F : ℕ → ℝ → ℝ := fun l x ↦
    (-1 : ℝ) ^ l * oddModeWeight t l *
      Real.sin ((2 * l + 1 : ℝ) * Real.pi * (x + 1) / 2)
  have hF_int : ∀ l : ℕ, Integrable (F l) μ := fun l ↦
    (by dsimp [F]; fun_prop : Continuous (F l)).integrableOn_Ioc
  have hF_norm_le : ∀ l : ℕ, ∫ x, ‖F l x‖ ∂μ ≤ 2 * oddModeWeight t l := by
    intro l
    calc
      ∫ x, ‖F l x‖ ∂μ ≤ ∫ _x, oddModeWeight t l ∂μ := by
        refine integral_mono (hF_int l).norm (integrableOn_const (hs := by simp)) fun x ↦ ?_
        dsimp [F, oddModeWeight]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
      _ = 2 * oddModeWeight t l := by simp [μ]; norm_num
  have hF_sum : Summable fun l : ℕ ↦ ∫ x, ‖F l x‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
      ((summable_oddModeWeight ht).mul_left 2)
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, intervalTotalMass_def]
  refine tsum_congr fun l ↦ ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  dsimp [F, oddModeWeight]
  rw [intervalIntegral.integral_const_mul, integral_odd_sine_mode l]
  ring

/-- Large-time total mass limit `lim_{t → ∞} K^{int}(t) = 4 / π`. -/
theorem tendsto_intervalTotalMass_atTop :
    Tendsto intervalTotalMass atTop (𝓝 (4 / Real.pi)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦ (4 / Real.pi) *
      (Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t))))) atTop (𝓝 0) := by
    simpa using tendsto_geom_tail_bound_atTop.const_mul (4 / Real.pi)
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_norm, Real.norm_eq_abs]
  have hsumm : Summable fun l : ℕ ↦ leibnizMassCoeff l * oddModeWeight t l := by
    refine Summable.of_norm_bounded ((summable_oddModeWeight ht).mul_left (4 / Real.pi)) fun l ↦ ?_
    dsimp only [oddModeWeight]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_leibnizMassCoeff_le l) (Real.exp_nonneg _)
  change |∑' l : ℕ, leibnizMassCoeff l * oddModeWeight t l - 4 / Real.pi| ≤ _
  rw [← hsumm.sum_add_tsum_nat_add 1]
  have h0 : (∑ i ∈ Finset.range 1, leibnizMassCoeff i * oddModeWeight t i) = 4 / Real.pi := by
    simp [leibnizMassCoeff, oddModeWeight]
  rw [h0, add_sub_cancel_left]
  calc
    |∑' l : ℕ, leibnizMassCoeff (l + 1) * oddModeWeight t (l + 1)|
        ≤ ∑' l : ℕ, ‖leibnizMassCoeff (l + 1) * oddModeWeight t (l + 1)‖ :=
          norm_tsum_le_tsum_norm (hsumm.norm.comp_injective fun _ _ h ↦ by omega)
    _ ≤ ∑' l : ℕ, (4 / Real.pi) * oddModeWeight t (l + 1) := by
          refine Summable.tsum_le_tsum (fun l ↦ ?_)
            (hsumm.norm.comp_injective fun _ _ h ↦ by omega)
            (((summable_oddModeWeight ht).comp_injective fun _ _ h ↦ by omega).mul_left _)
          dsimp only [oddModeWeight]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (abs_leibnizMassCoeff_le (l + 1)) (Real.exp_nonneg _)
    _ = (4 / Real.pi) * ∑' l : ℕ, oddModeWeight t (l + 1) := tsum_mul_left
    _ ≤ (4 / Real.pi) *
          (Real.exp (-(Real.pi ^ 2 * t)) / (1 - Real.exp (-(Real.pi ^ 2 * t)))) := by
          gcongr; exact oddModeWeight_tail_tsum_le ht

/-! ### Initial total mass `lim_{t → 0^+} K^{int}(t) = 1` via Abel summation -/

private noncomputable def leibnizMassPartialSum (N : ℕ) : ℝ :=
  ∑ l ∈ Finset.range N, leibnizMassCoeff l

private lemma tendsto_leibnizMassPartialSum_atTop :
    Tendsto leibnizMassPartialSum atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (4 / Real.pi) * ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (2 * i + 1))
      atTop (𝓝 ((4 / Real.pi) * (Real.pi / 4))) :=
    Real.tendsto_sum_pi_div_four.const_mul (4 / Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : (4 / Real.pi) * (Real.pi / 4) = 1 := by field_simp [hpi]
  rw [hval] at h1
  refine h1.congr fun N ↦ ?_
  simp only [leibnizMassPartialSum, leibnizMassCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi, hne]

private lemma abel_sum_by_parts (w : ℕ → ℝ) (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1), leibnizMassCoeff l * w l =
      leibnizMassPartialSum (N + 1) * w N +
        ∑ m ∈ Finset.range N, leibnizMassPartialSum (m + 1) * (w m - w (m + 1)) := by
  induction N with
  | zero => simp [leibnizMassPartialSum]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hdiff : leibnizMassCoeff (N + 1) =
        leibnizMassPartialSum (N + 2) - leibnizMassPartialSum (N + 1) := by
      simp [leibnizMassPartialSum, Finset.sum_range_succ]
    rw [hdiff]; ring

private lemma oddModeWeight_antitone {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    oddModeWeight t (m + 1) ≤ oddModeWeight t m := by
  simp only [oddModeWeight]
  refine Real.exp_le_exp.mpr ?_
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
  rw [hcast]
  have hpos : 0 ≤ (2 * (m : ℝ) + 2) * Real.pi ^ 2 * t := by positivity
  linarith

private lemma tsum_oddModeWeight_diff_eq_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ oddModeWeight t m - oddModeWeight t (m + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ sub_nonneg.mpr (oddModeWeight_antitone ht.le m))]
  have hsum : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (oddModeWeight t m - oddModeWeight t (m + 1))) =
      (fun N : ℕ ↦ 1 - oddModeWeight t N) := by
    ext N
    induction N with
    | zero => simp [oddModeWeight]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum]
  simpa using (tendsto_const_nhds.sub (summable_oddModeWeight ht).tendsto_atTop_zero)

private lemma intervalTotalMass_sub_one_eq_tsum {t : ℝ} (ht : 0 < t) :
    intervalTotalMass t - 1 =
      ∑' m : ℕ, (leibnizMassPartialSum (m + 1) - 1) *
        (oddModeWeight t m - oddModeWeight t (m + 1)) := by
  have hsumm_lhs : Summable fun l : ℕ ↦ leibnizMassCoeff l * oddModeWeight t l := by
    refine Summable.of_norm_bounded ((summable_oddModeWeight ht).mul_left (4 / Real.pi)) fun l ↦ ?_
    dsimp only [oddModeWeight]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_leibnizMassCoeff_le l) (Real.exp_nonneg _)
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp
    tendsto_leibnizMassPartialSum_atTop.cauchySeq.isBounded_range
  have hbound : ∀ m : ℕ, |leibnizMassPartialSum (m + 1)| ≤ B + |leibnizMassPartialSum 0| := by
    intro m
    have hdist := hB (m + 1) 0
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (leibnizMassPartialSum (m + 1)) (leibnizMassPartialSum 0)]
  have hsumm_diff : Summable fun m : ℕ ↦ oddModeWeight t m - oddModeWeight t (m + 1) :=
    (tsum_oddModeWeight_diff_eq_one ht).summable
  have hsumm_rhs : Summable fun m : ℕ ↦
      leibnizMassPartialSum (m + 1) * (oddModeWeight t m - oddModeWeight t (m + 1)) := by
    refine Summable.of_norm_bounded (hsumm_diff.mul_left (B + |leibnizMassPartialSum 0|)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (oddModeWeight_antitone ht.le m))]
    exact mul_le_mul_of_nonneg_right (hbound m) (sub_nonneg.mpr (oddModeWeight_antitone ht.le m))
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range (N + 1),
      leibnizMassCoeff l * oddModeWeight t l) atTop (𝓝 (intervalTotalMass t)) :=
    hsumm_lhs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      leibnizMassPartialSum (N + 1) * oddModeWeight t N +
        ∑ m ∈ Finset.range N, leibnizMassPartialSum (m + 1) *
          (oddModeWeight t m - oddModeWeight t (m + 1))) atTop
      (𝓝 (1 * 0 + ∑' m : ℕ, leibnizMassPartialSum (m + 1) *
        (oddModeWeight t m - oddModeWeight t (m + 1)))) :=
    ((tendsto_leibnizMassPartialSum_atTop.comp (tendsto_add_atTop_nat 1)).mul
      (summable_oddModeWeight ht).tendsto_atTop_zero).add hsumm_rhs.hasSum.tendsto_sum_nat
  have hab : (fun N : ℕ ↦ ∑ l ∈ Finset.range (N + 1), leibnizMassCoeff l * oddModeWeight t l) =
      (fun N : ℕ ↦ leibnizMassPartialSum (N + 1) * oddModeWeight t N +
        ∑ m ∈ Finset.range N, leibnizMassPartialSum (m + 1) *
          (oddModeWeight t m - oddModeWeight t (m + 1))) := by
    ext N; exact abel_sum_by_parts (oddModeWeight t) N
  rw [hab] at hlim_lhs
  have hmass : intervalTotalMass t =
      ∑' m : ℕ, leibnizMassPartialSum (m + 1) * (oddModeWeight t m - oddModeWeight t (m + 1)) := by
    simpa using tendsto_nhds_unique hlim_lhs hlim_rhs
  have hrew : (fun m : ℕ ↦ (leibnizMassPartialSum (m + 1) - 1) *
      (oddModeWeight t m - oddModeWeight t (m + 1))) =
      (fun m : ℕ ↦ leibnizMassPartialSum (m + 1) * (oddModeWeight t m - oddModeWeight t (m + 1)) -
        (oddModeWeight t m - oddModeWeight t (m + 1))) := by ext m; ring
  conv_lhs => rw [hmass, ← (tsum_oddModeWeight_diff_eq_one ht).tsum_eq]
  rw [hrew, hsumm_rhs.tsum_sub hsumm_diff]

/-- Short-time initial normalization `lim_{t → 0^+} K^{int}(t) = 1` via Abel summation by parts
and the Leibniz series for `π / 4`. -/
theorem tendsto_intervalTotalMass_nhdsGT_zero :
    Tendsto intervalTotalMass (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hS : ∀ᶠ m : ℕ in atTop, |leibnizMassPartialSum (m + 1) - 1| < ε / 2 := by
    have hlim := tendsto_leibnizMassPartialSum_atTop.comp (tendsto_add_atTop_nat 1)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    exact Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ by simpa [Real.dist_eq] using hM m hm⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hS
  have hhead_tendsto : Tendsto (fun t : ℝ ↦
      ∑ m ∈ Finset.range M, |leibnizMassPartialSum (m + 1) - 1| *
        |oddModeWeight t m - oddModeWeight t (m + 1)|) (𝓝[>] 0) (𝓝 0) := by
    clear hM
    induction M with
    | zero => simp
    | succ M ih =>
      have hterm : Tendsto (fun t : ℝ ↦ |leibnizMassPartialSum (M + 1) - 1| *
          |oddModeWeight t M - oddModeWeight t (M + 1)|) (𝓝[>] 0) (𝓝 0) := by
        have hw_m : Tendsto (fun t : ℝ ↦ oddModeWeight t M) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ ↦ oddModeWeight t M) := by dsimp [oddModeWeight]; fun_prop
          have h0 : oddModeWeight 0 M = 1 := by simp [oddModeWeight]
          rw [← h0]
          exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hw_m1 : Tendsto (fun t : ℝ ↦ oddModeWeight t (M + 1)) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ ↦ oddModeWeight t (M + 1)) := by
            dsimp [oddModeWeight]; fun_prop
          have h0 : oddModeWeight 0 (M + 1) = 1 := by simp [oddModeWeight]
          rw [← h0]
          exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using ((hw_m.sub hw_m1).abs).const_mul |leibnizMassPartialSum (M + 1) - 1|
      have hsum_eq : (fun t : ℝ ↦ ∑ m ∈ Finset.range (M + 1),
          |leibnizMassPartialSum (m + 1) - 1| * |oddModeWeight t m - oddModeWeight t (m + 1)|) =
          (fun t : ℝ ↦ (∑ m ∈ Finset.range M,
            |leibnizMassPartialSum (m + 1) - 1| *
              |oddModeWeight t m - oddModeWeight t (m + 1)|) +
            |leibnizMassPartialSum (M + 1) - 1| *
              |oddModeWeight t M - oddModeWeight t (M + 1)|) := by
        ext t; exact Finset.sum_range_succ _ M
      rw [hsum_eq]
      simpa using ih.add hterm
  obtain ⟨δ, hδ, hhead⟩ := Metric.tendsto_nhdsWithin_nhds.mp hhead_tendsto (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht : 0 < t := mem_Ioi.mp ht_mem
  rw [Real.dist_eq, intervalTotalMass_sub_one_eq_tsum ht]
  have hsumm_all : Summable fun m : ℕ ↦
      (leibnizMassPartialSum (m + 1) - 1) * (oddModeWeight t m - oddModeWeight t (m + 1)) := by
    set C : ℝ := ε / 2 + Finset.sup' (Finset.range (M + 1)) Finset.nonempty_range_add_one
      (fun k ↦ |leibnizMassPartialSum (k + 1) - 1|)
    refine Summable.of_norm_bounded ((tsum_oddModeWeight_diff_eq_one ht).summable.mul_left C)
      fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (oddModeWeight_antitone ht.le m))]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (oddModeWeight_antitone ht.le m))
    dsimp only [C]
    have hsup0 : 0 ≤ (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |leibnizMassPartialSum (k + 1) - 1|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |leibnizMassPartialSum (k + 1) - 1|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ M)))
    by_cases hm : M ≤ m
    · linarith [hM m hm]
    · push Not at hm
      linarith [Finset.le_sup' (fun k ↦ |leibnizMassPartialSum (k + 1) - 1|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hm))]
  rw [← hsumm_all.sum_add_tsum_nat_add M]
  have hhead_bound : |∑ m ∈ Finset.range M,
      (leibnizMassPartialSum (m + 1) - 1) * (oddModeWeight t m - oddModeWeight t (m + 1))| <
      ε / 2 := by
    calc
      |∑ m ∈ Finset.range M,
          (leibnizMassPartialSum (m + 1) - 1) * (oddModeWeight t m - oddModeWeight t (m + 1))|
          ≤ ∑ m ∈ Finset.range M, |leibnizMassPartialSum (m + 1) - 1| *
              |oddModeWeight t m - oddModeWeight t (m + 1)| := by
            simpa [abs_mul] using
              (Finset.abs_sum_le_sum_abs (fun m ↦ (leibnizMassPartialSum (m + 1) - 1) *
                (oddModeWeight t m - oddModeWeight t (m + 1))) (Finset.range M))
      _ < ε / 2 := by
            have hh := hhead ht_mem ht_dist
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
              at hh
            exact hh
  have htail_hasSum : HasSum (fun k : ℕ ↦
      oddModeWeight t (k + M) - oddModeWeight t (k + M + 1)) (oddModeWeight t M) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ sub_nonneg.mpr (oddModeWeight_antitone ht.le (k + M)))]
    have htel : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))) =
        (fun N : ℕ ↦ oddModeWeight t M - oddModeWeight t (N + M)) := by
      ext N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hidx : N + 1 + M = N + M + 1 := by ring
        rw [hidx]; ring
    rw [htel]
    simpa using (tendsto_const_nhds.sub
      ((summable_oddModeWeight ht).tendsto_atTop_zero.comp (tendsto_add_atTop_nat M)))
  have htail_bound : |∑' k : ℕ,
      (leibnizMassPartialSum (k + M + 1) - 1) *
        (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))| ≤ ε / 2 := by
    calc
      |∑' k : ℕ, (leibnizMassPartialSum (k + M + 1) - 1) *
          (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))|
          ≤ ∑' k : ℕ, ‖(leibnizMassPartialSum (k + M + 1) - 1) *
              (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))‖ :=
            norm_tsum_le_tsum_norm (hsumm_all.norm.comp_injective fun _ _ h ↦ by omega)
      _ ≤ ∑' k : ℕ, (ε / 2) * (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1)) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_)
              (hsumm_all.norm.comp_injective fun _ _ h ↦ by omega)
              (htail_hasSum.summable.mul_left (ε / 2))
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (sub_nonneg.mpr (oddModeWeight_antitone ht.le (k + M)))]
            exact mul_le_mul_of_nonneg_right (hM (k + M) (Nat.le_add_left M k)).le
              (sub_nonneg.mpr (oddModeWeight_antitone ht.le (k + M)))
      _ = (ε / 2) * oddModeWeight t M := by rw [tsum_mul_left, htail_hasSum.tsum_eq]
      _ ≤ (ε / 2) * 1 := by
            gcongr; simp only [oddModeWeight]
            exact Real.exp_le_one_iff.mpr (by
              have hnonneg : 0 ≤ ((M : ℝ) ^ 2 + M) * Real.pi ^ 2 * t := by positivity
              linarith)
      _ = ε / 2 := mul_one _
  calc
    |(∑ m ∈ Finset.range M,
        (leibnizMassPartialSum (m + 1) - 1) * (oddModeWeight t m - oddModeWeight t (m + 1))) +
      ∑' k : ℕ, (leibnizMassPartialSum (k + M + 1) - 1) *
        (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))|
        ≤ |∑ m ∈ Finset.range M,
            (leibnizMassPartialSum (m + 1) - 1) * (oddModeWeight t m - oddModeWeight t (m + 1))| +
          |∑' k : ℕ, (leibnizMassPartialSum (k + M + 1) - 1) *
            (oddModeWeight t (k + M) - oddModeWeight t (k + M + 1))| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_bound htail_bound
    _ = ε := add_halves ε

/-- Exponential large-time decay of the untamed survival probability
`K_0^{int}(t) = exp(-π^2 t / 8) K^{int}(t) → 0` as `t → ∞`. -/
theorem tendsto_untamedIntervalSurvivalProb_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-Real.pi ^ 2 * t / 8) * intervalTotalMass t) atTop (𝓝 0) := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-Real.pi ^ 2 * t / 8)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-(Real.pi ^ 2 / 8)) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(Real.pi ^ 2 / 8) < 0) tendsto_id
    have hrew : (fun t : ℝ ↦ Real.exp (-Real.pi ^ 2 * t / 8)) =
        (fun t : ℝ ↦ Real.exp ((-(Real.pi ^ 2 / 8)) * t)) := by
      ext t; ring_nf
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.mul tendsto_intervalTotalMass_atTop

/-! ### Quasi-stationary density `ρ_*^{int}(x) = (π / 4) cos(π x / 2)` -/

/-- Quasi-stationary probability density `ρ_*^{int}(x) = (π / 4) cos(π x / 2)` on `(-1, 1)`. -/
noncomputable def intervalQuasiStationaryDensity (x : ℝ) : ℝ :=
  (Real.pi / 4) * Real.cos (Real.pi * x / 2)

/-- Unfolding identity for `intervalQuasiStationaryDensity`. -/
theorem intervalQuasiStationaryDensity_def (x : ℝ) :
    intervalQuasiStationaryDensity x = (Real.pi / 4) * Real.cos (Real.pi * x / 2) := by
  unfold intervalQuasiStationaryDensity; rfl

/-- Unit normalization `∫_{-1}^1 ρ_*^{int}(x) dx = 1`. -/
theorem integral_intervalQuasiStationaryDensity_eq_one :
    ∫ x in (-1 : ℝ)..1, intervalQuasiStationaryDensity x = 1 := by
  have heq : (fun x : ℝ ↦ intervalQuasiStationaryDensity x) =
      (fun x : ℝ ↦ (Real.pi / 4) * Real.sin ((2 * (0 : ℕ) + 1 : ℝ) * Real.pi * (x + 1) / 2)) := by
    ext x
    rw [intervalQuasiStationaryDensity_def, ← intervalAsymptoticProfile_def,
      intervalAsymptoticProfile_eq_sin]
    ring_nf
  rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_odd_sine_mode 0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  simp

/-- Yaglom-type quasi-stationary convergence
`k^{int}(0, x, t) / K^{int}(t) → ρ_*^{int}(x)` as `t → ∞` (valid for all `x ∈ ℝ`, and in
particular on `(-1, 1)`, Eq. 39). -/
theorem tendsto_intervalNormalizedDensity_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦ intervalOriginKernel x t / intervalTotalMass t) atTop
      (𝓝 (intervalQuasiStationaryDensity x)) := by
  have hne : (4 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have hdiv := (tendsto_intervalOriginKernel_atTop x).div tendsto_intervalTotalMass_atTop hne
  have hval : intervalAsymptoticProfile x / (4 / Real.pi) = intervalQuasiStationaryDensity x := by
    rw [intervalAsymptoticProfile_def, intervalQuasiStationaryDensity_def]
    field_simp [Real.pi_ne_zero]
  rwa [hval] at hdiv

end Papers.arxiv_2403_07164
