module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_14488.Algorithm
public import Papers.arxiv_2412_14488.Schedules

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Papers.arxiv_2412_14488.Parameters

/-!
# Double-Extrapolated Momentum Convergence and Complexity (`p = 3`)

This module formalizes the variance-reduction recurrence, potential-function descent, and
`Otilde(ε^(-10/3))` complexity rate for the double-extrapolated momentum method (`q = 2`, `p = 3`)
of `arXiv:2412.14488` (Sections 3.1 and 5.2).

## Main declarations

- `Papers.«arxiv-2412.14488».rec3_condExp_sq_le`
- `Papers.«arxiv-2412.14488».integral_rec3_sq_le`
- `Papers.«arxiv-2412.14488».pot3`, `Papers.«arxiv-2412.14488».pot3_def`,
  `Papers.«arxiv-2412.14488».pot3_apply`
- `Papers.«arxiv-2412.14488».integrable_pot3`
- `Papers.«arxiv-2412.14488».pot3_condExp_descent`
- `Papers.«arxiv-2412.14488».pot3_integral_descent`
- `Papers.«arxiv-2412.14488».rate3Const`, `Papers.«arxiv-2412.14488».rate3Const_def`
- `Papers.«arxiv-2412.14488».rate3_avg_grad_norm_le`
- `Papers.«arxiv-2412.14488».rate3_prod_uniform_le`
- `Papers.«arxiv-2412.14488».rate3_stopping_le`
- `Papers.«arxiv-2412.14488».rate3_complexity_le`
- `Papers.«arxiv-2412.14488».rate3_prod_complexity_le`

## Source correspondence

- `\label{lem:3rd-rec}` (`\label{rec:3rd-m}`): `rec3_condExp_sq_le`, `integral_rec3_sq_le`.
- `\label{thm:3rd-conv}` (`\label{def:3rd-Pk}`, `\label{3rd-stat-upbd}`): `pot3`,
  `pot3_condExp_descent`, `pot3_integral_descent`.
- `\label{cor:rate-3}` (`\label{M3}`, `\label{upbd-expec-gradfs}`, `\label{expect-kappa-3}`):
  `rate3Const`, `rate3_avg_grad_norm_le`, `rate3_prod_uniform_le`, `rate3_stopping_le`,
  `rate3_complexity_le`, `rate3_prod_complexity_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_14488

/-! ### Section 1: Homogeneity of `iteratedGrad` and Elementary Norm Bounds -/

section Helpers

private lemma iteratedGrad_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (r : ℕ) (x : E) (c : ℝ) (h : E) :
    iteratedGrad f r x (c • h) = (c ^ (r - 1)) • iteratedGrad f r x h := by
  cases r with
  | zero => simp [iteratedGrad_zero]
  | succ m =>
    apply ext_inner_right ℝ
    intro u
    rw [inner_iteratedGrad f (Nat.succ_pos m) x (c • h) u,
      inner_smul_left, RCLike.conj_to_real,
      inner_iteratedGrad f (Nat.succ_pos m) x h u, Nat.add_sub_cancel]
    let α : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 else c
    let v : Fin (m + 1) → E := Function.update (fun _ : Fin (m + 1) ↦ h) 0 u
    have harg : Function.update (fun _ : Fin (m + 1) ↦ c • h) ⟨0, Nat.succ_pos m⟩ u =
        fun i ↦ α i • v i := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [α, v]
      · simp [α, v, hi]
    have hprod : ∏ i : Fin (m + 1), α i = c ^ m := by
      rw [Fin.prod_univ_succ]
      simp [α, Fin.succ_ne_zero]
    rw [harg, (iteratedFDeriv ℝ (m + 1) f x).map_smul_univ α v, hprod, smul_eq_mul]
    rfl

private lemma norm_add_sq_le_weighted {E : Type*} [NormedAddCommGroup E] (u v : E)
    {a : ℝ} (ha : 0 < a) :
    ‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ a⁻¹ * (a * ‖u‖ - ‖v‖) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)
  have hid : a⁻¹ * (a * ‖u‖ - ‖v‖) ^ 2 =
      (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 := by
    field_simp [ha.ne']
    ring
  linarith

private lemma norm_add3_sq_le {E : Type*} [NormedAddCommGroup E] (b0 b1 b2 : E) :
    ‖b0 + b1 + b2‖ ^ 2 ≤ 3 * (‖b0‖ ^ 2 + ‖b1‖ ^ 2 + ‖b2‖ ^ 2) := by
  have htri : ‖b0 + b1 + b2‖ ≤ ‖b0‖ + ‖b1‖ + ‖b2‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq : ‖b0 + b1 + b2‖ ^ 2 ≤ (‖b0‖ + ‖b1‖ + ‖b2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖b0‖ - ‖b1‖), sq_nonneg (‖b1‖ - ‖b2‖), sq_nonneg (‖b2‖ - ‖b0‖)]

private lemma young_two_mul_le {a η d : ℝ} (ha : 0 < a) :
    2 * η * d ≤ (a / 2) * d ^ 2 + 2 * η ^ 2 / a := by
  have hsq : 0 ≤ (2 * a)⁻¹ * (a * d - 2 * η) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
  have hid : (2 * a)⁻¹ * (a * d - 2 * η) ^ 2 = (a / 2) * d ^ 2 + 2 * η ^ 2 / a - 2 * η * d := by
    field_simp [ha.ne']
    ring
  linarith

private lemma rec3_det_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L_3 η_k γ0 γ1 θ0 θ1 : ℝ} (hγ0 : γ0 ≠ 0) (hγ1 : γ1 ≠ 0)
    (hθ_sum : θ0 + θ1 ∈ Set.Ioo 0 1)
    {d_err rx rz0 rz1 : E}
    (hrx : ‖rx‖ ≤ (L_3 / 6) * η_k ^ 3)
    (hrz0 : ‖rz0‖ ≤ (L_3 / 6) * (η_k / γ0) ^ 3)
    (hrz1 : ‖rz1‖ ≤ (L_3 / 6) * (η_k / γ1) ^ 3) :
    ‖(1 - θ0 - θ1) • d_err - rx + (θ0 • rz0 + θ1 • rz1)‖ ^ 2 ≤
      (1 - θ0 - θ1) * ‖d_err‖ ^ 2 +
        (L_3 ^ 2 * η_k ^ 6 * θ0 ^ 2) / (12 * γ0 ^ 6 * (θ0 + θ1)) +
        (L_3 ^ 2 * η_k ^ 6 * θ1 ^ 2) / (12 * γ1 ^ 6 * (θ0 + θ1)) +
        (L_3 ^ 2 * η_k ^ 6) / (12 * (θ0 + θ1)) := by
  set s : ℝ := θ0 + θ1
  have hs0 : 0 < s := hθ_sum.1
  have hs1 : s < 1 := hθ_sum.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let a : ℝ := s / (1 - s)
  have ha : 0 < a := div_pos hs0 h1s
  let u : E := (1 - θ0 - θ1) • d_err
  let v : E := -rx + θ0 • rz0 + θ1 • rz1
  have h_uv : (1 - θ0 - θ1) • d_err - rx + (θ0 • rz0 + θ1 • rz1) = u + v := by
    simp only [u, v]
    abel
  have hwt := norm_add_sq_le_weighted u v ha
  rw [← h_uv] at hwt
  have hu_sq : (1 + a) * ‖u‖ ^ 2 = (1 - θ0 - θ1) * ‖d_err‖ ^ 2 := by
    have h1a : 1 + a = (1 - s)⁻¹ := by
      dsimp only [a]
      field_simp [h1s.ne']
      ring
    have h1s_eq : 1 - θ0 - θ1 = 1 - s := by dsimp only [s]; ring
    rw [h1a, h1s_eq]
    simp only [u, h1s_eq, norm_smul, Real.norm_of_nonneg h1s.le, mul_pow]
    field_simp [h1s.ne']
  have hv_sq : (1 + a⁻¹) * ‖v‖ ^ 2 ≤
      (L_3 ^ 2 * η_k ^ 6 * θ0 ^ 2) / (12 * γ0 ^ 6 * (θ0 + θ1)) +
        (L_3 ^ 2 * η_k ^ 6 * θ1 ^ 2) / (12 * γ1 ^ 6 * (θ0 + θ1)) +
        (L_3 ^ 2 * η_k ^ 6) / (12 * (θ0 + θ1)) := by
    have h1ainv : 1 + a⁻¹ = s⁻¹ := by
      dsimp only [a]
      field_simp [hs0.ne', h1s.ne']
      ring
    have hv_tri := norm_add3_sq_le (-rx) (θ0 • rz0) (θ1 • rz1)
    change ‖v‖ ^ 2 ≤ _ at hv_tri
    have hb0 : ‖-rx‖ ^ 2 ≤ ((L_3 / 6) * η_k ^ 3) ^ 2 := by
      rw [norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) hrx 2
    have hb1 : ‖θ0 • rz0‖ ^ 2 ≤ θ0 ^ 2 * ((L_3 / 6) * (η_k / γ0) ^ 3) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrz0 2) (sq_nonneg _)
    have hb2 : ‖θ1 • rz1‖ ^ 2 ≤ θ1 ^ 2 * ((L_3 / 6) * (η_k / γ1) ^ 3) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrz1 2) (sq_nonneg _)
    have hv_bd : ‖v‖ ^ 2 ≤
        3 * (((L_3 / 6) * η_k ^ 3) ^ 2 +
          θ0 ^ 2 * ((L_3 / 6) * (η_k / γ0) ^ 3) ^ 2 +
          θ1 ^ 2 * ((L_3 / 6) * (η_k / γ1) ^ 3) ^ 2) :=
      hv_tri.trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb0 hb1) hb2) (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left hv_bd (by positivity : 0 ≤ 1 + a⁻¹)
    rw [h1ainv] at hmul ⊢
    refine hmul.trans_eq ?_
    dsimp only [s]
    field_simp [hs0.ne', hγ0, hγ1]
    ring
  linarith

end Helpers

/-! ### Section 2: Conditional Variance Recurrence (`lem:3rd-rec`) -/

private lemma continuous_taylor3Rem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf) (hcd3 : ContDiff ℝ 3 f) :
    Continuous (fun p : E × E ↦
      gradf p.2 - gradf p.1 - iteratedGrad f 2 p.1 (p.2 - p.1) -
        (1 / 2 : ℝ) • iteratedGrad f 3 p.1 (p.2 - p.1)) := by
  have hcd2 : ContDiff ℝ (2 : ℕ) f := hcd3.of_le (by decide)
  have hcd3' : ContDiff ℝ (3 : ℕ) f := hcd3
  have hg2 : Continuous (fun p : E × E ↦ iteratedGrad f 2 p.1 (p.2 - p.1)) :=
    (continuous_iteratedGrad (r := 2) (by decide) hcd2).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
  have hg3 : Continuous (fun p : E × E ↦ iteratedGrad f 3 p.1 (p.2 - p.1)) :=
    (continuous_iteratedGrad (r := 3) (by decide) hcd3').comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
  exact (((hf1.continuous_grad.comp continuous_snd).sub
    (hf1.continuous_grad.comp continuous_fst)).sub hg2).sub (hg3.const_smul (1 / 2 : ℝ))

private noncomputable def taylor3Rem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (gradf : E → E) (x y : E) : E :=
  gradf y - gradf x - iteratedGrad f 2 x (y - x) - (1 / 2 : ℝ) • iteratedGrad f 3 x (y - x)

private lemma stronglyMeasurable_taylor3Rem
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf) (hcd3 : ContDiff ℝ 3 f)
    {m : MeasurableSpace Ω} {u v : Ω → E}
    (hu : StronglyMeasurable[m] u) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ taylor3Rem f gradf (u ω) (v ω)) :=
  (continuous_taylor3Rem hf1 hcd3).comp_stronglyMeasurable (hu.prodMk hv)

section Recurrence3

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma rec3_decomp_eq {f : E → ℝ} {gradf : E → E}
    {G : E → Ξ → E} {x0 : E} {η : ℕ → ℝ} {γ θ : ℕ → Fin 2 → ℝ} {ξ : ℕ → Ω → Ξ}
    {k : ℕ} (hγk : ∀ t : Fin 2, γ k t ≠ 0)
    (hθ_lss : θ k 0 / γ k 0 + θ k 1 / γ k 1 = 1 ∧
      θ k 0 / (γ k 0) ^ 2 + θ k 1 / (γ k 1) ^ 2 = 1)
    (ω : Ω) :
    sfomM G x0 2 η γ θ ξ (k + 1) ω - gradf (sfomX G x0 2 η γ θ ξ (k + 1) ω) =
      ((1 - θ k 0 - θ k 1) • (sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)) -
        taylor3Rem f gradf (sfomX G x0 2 η γ θ ξ k ω) (sfomX G x0 2 η γ θ ξ (k + 1) ω) +
        ∑ t : Fin 2, θ k t •
          taylor3Rem f gradf (sfomX G x0 2 η γ θ ξ k ω) (sfomZ G x0 2 η γ θ ξ (k + 1) t ω)) +
      ∑ t : Fin 2, θ k t •
        (G (sfomZ G x0 2 η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω) -
          gradf (sfomZ G x0 2 η γ θ ξ (k + 1) t ω)) := by
  set xk := sfomX G x0 2 η γ θ ξ k ω
  set xk1 := sfomX G x0 2 η γ θ ξ (k + 1) ω
  set mk := sfomM G x0 2 η γ θ ξ k ω
  set z0 := sfomZ G x0 2 η γ θ ξ (k + 1) 0 ω
  set z1 := sfomZ G x0 2 η γ θ ξ (k + 1) 1 ω
  set g2 := iteratedGrad f 2 xk (xk1 - xk)
  set g3 := iteratedGrad f 3 xk (xk1 - xk)
  have hz0_sub : z0 - xk = (γ k 0)⁻¹ • (xk1 - xk) := sfomZ_succ_sub_eq k (hγk 0) ω
  have hz1_sub : z1 - xk = (γ k 1)⁻¹ • (xk1 - xk) := sfomZ_succ_sub_eq k (hγk 1) ω
  have hg2_0 : iteratedGrad f 2 xk (z0 - xk) = (γ k 0)⁻¹ • g2 := by
    rw [hz0_sub, iteratedGrad_smul]; simp [g2]
  have hg2_1 : iteratedGrad f 2 xk (z1 - xk) = (γ k 1)⁻¹ • g2 := by
    rw [hz1_sub, iteratedGrad_smul]; simp [g2]
  have hg3_0 : iteratedGrad f 3 xk (z0 - xk) = ((γ k 0)⁻¹ ^ 2) • g3 := by
    rw [hz0_sub, iteratedGrad_smul]
  have hg3_1 : iteratedGrad f 3 xk (z1 - xk) = ((γ k 1)⁻¹ ^ 2) • g3 := by
    rw [hz1_sub, iteratedGrad_smul]
  have hlss1 : θ k 0 • ((γ k 0)⁻¹ • g2) + θ k 1 • ((γ k 1)⁻¹ • g2) = g2 := by
    rw [smul_smul, smul_smul, ← add_smul, ← div_eq_mul_inv, ← div_eq_mul_inv, hθ_lss.1, one_smul]
  have hlss2 : θ k 0 • ((1 / 2 : ℝ) • (((γ k 0)⁻¹ ^ 2) • g3)) +
      θ k 1 • ((1 / 2 : ℝ) • (((γ k 1)⁻¹ ^ 2) • g3)) = (1 / 2 : ℝ) • g3 := by
    rw [smul_comm (θ k 0) (1 / 2 : ℝ), smul_comm (θ k 1) (1 / 2 : ℝ), ← smul_add,
      smul_smul, smul_smul, ← add_smul]
    simp only [inv_pow, ← div_eq_mul_inv, hθ_lss.2, one_smul]
  have hm_succ : sfomM G x0 2 η γ θ ξ (k + 1) ω =
      (1 - θ k 0 - θ k 1) • mk +
        (θ k 0 • G z0 (ξ (k + 1) ω) + θ k 1 • G z1 (ξ (k + 1) ω)) := by
    rw [sfomM_succ, Fin.sum_univ_two, Fin.sum_univ_two, sub_sub]
  rw [hm_succ]
  simp only [Fin.sum_univ_two, taylor3Rem]
  change (1 - θ k 0 - θ k 1) • mk +
      (θ k 0 • G z0 (ξ (k + 1) ω) + θ k 1 • G z1 (ξ (k + 1) ω)) - gradf xk1 =
    ((1 - θ k 0 - θ k 1) • (mk - gradf xk) -
      (gradf xk1 - gradf xk - g2 - (1 / 2 : ℝ) • g3) +
      (θ k 0 • (gradf z0 - gradf xk - iteratedGrad f 2 xk (z0 - xk) -
          (1 / 2 : ℝ) • iteratedGrad f 3 xk (z0 - xk)) +
        θ k 1 • (gradf z1 - gradf xk - iteratedGrad f 2 xk (z1 - xk) -
          (1 / 2 : ℝ) • iteratedGrad f 3 xk (z1 - xk)))) +
    (θ k 0 • (G z0 (ξ (k + 1) ω) - gradf z0) + θ k 1 • (G z1 (ξ (k + 1) ω) - gradf z1))
  rw [hg2_0, hg2_1, hg3_0, hg3_1]
  have hid :
      ((1 - θ k 0 - θ k 1) • mk +
        (θ k 0 • G z0 (ξ (k + 1) ω) + θ k 1 • G z1 (ξ (k + 1) ω)) - gradf xk1) -
      (((1 - θ k 0 - θ k 1) • (mk - gradf xk) -
        (gradf xk1 - gradf xk - g2 - (1 / 2 : ℝ) • g3) +
        (θ k 0 • (gradf z0 - gradf xk - (γ k 0)⁻¹ • g2 -
            (1 / 2 : ℝ) • (((γ k 0)⁻¹ ^ 2) • g3)) +
          θ k 1 • (gradf z1 - gradf xk - (γ k 1)⁻¹ • g2 -
            (1 / 2 : ℝ) • (((γ k 1)⁻¹ ^ 2) • g3)))) +
        (θ k 0 • (G z0 (ξ (k + 1) ω) - gradf z0) +
          θ k 1 • (G z1 (ξ (k + 1) ω) - gradf z1))) =
      ((θ k 0 • ((γ k 0)⁻¹ • g2) + θ k 1 • ((γ k 1)⁻¹ • g2)) - g2) +
        ((θ k 0 • ((1 / 2 : ℝ) • (((γ k 0)⁻¹ ^ 2) • g3)) +
          θ k 1 • ((1 / 2 : ℝ) • (((γ k 1)⁻¹ ^ 2) • g3))) - (1 / 2 : ℝ) • g3) := by
    module
  rw [hlss1, hlss2, sub_self, sub_self, add_zero] at hid
  exact sub_eq_zero.mp hid

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma rec3_noise_condExp_zero
    {gradf : E → E} (hgrad_meas : Measurable gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {σ : ℝ} (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    {k : ℕ} (zt : Fin 2 → Ω → E)
    (hzt_meas : ∀ t : Fin 2, Measurable[sfomFiltration ξ hξ_meas k] (zt t))
    (hgradZ_L2 : ∀ t : Fin 2, MemLp (fun ω ↦ gradf (zt t ω)) 2 μ)
    (hnoise_L2 : ∀ t : Fin 2, MemLp (fun ω ↦ G (zt t ω) (ξ (k + 1) ω) - gradf (zt t ω)) 2 μ)
    (θ : ℕ → Fin 2 → ℝ) :
    μ[fun ω ↦ ∑ t : Fin 2, θ k t • (G (zt t ω) (ξ (k + 1) ω) - gradf (zt t ω)) |
        sfomFiltration ξ hξ_meas k] =ᵐ[μ] 0 := by
  let ℱ := sfomFiltration ξ hξ_meas
  have h0 := condExp_oracle_sub_grad_ae_eq hG hG_meas hgrad_meas hξ_meas hξ_law hξ_ind
    (hzt_meas 0) (hgradZ_L2 0)
  have h1 := condExp_oracle_sub_grad_ae_eq hG hG_meas hgrad_meas hξ_meas hξ_law hξ_ind
    (hzt_meas 1) (hgradZ_L2 1)
  have hY_eq : (fun ω ↦ ∑ t : Fin 2, θ k t • (G (zt t ω) (ξ (k + 1) ω) - gradf (zt t ω))) =
      (θ k 0) • (fun ω ↦ G (zt 0 ω) (ξ (k + 1) ω) - gradf (zt 0 ω)) +
        (θ k 1) • (fun ω ↦ G (zt 1 ω) (ξ (k + 1) ω) - gradf (zt 1 ω)) := by
    ext ω
    simp [Fin.sum_univ_two]
  have hi0 : Integrable ((θ k 0) • fun ω ↦ G (zt 0 ω) (ξ (k + 1) ω) - gradf (zt 0 ω)) μ :=
    ((hnoise_L2 0).const_smul (θ k 0)).integrable one_le_two
  have hi1 : Integrable ((θ k 1) • fun ω ↦ G (zt 1 ω) (ξ (k + 1) ω) - gradf (zt 1 ω)) μ :=
    ((hnoise_L2 1).const_smul (θ k 1)).integrable one_le_two
  rw [hY_eq]
  filter_upwards [condExp_add hi0 hi1 (ℱ k),
    condExp_smul (θ k 0) (fun ω ↦ G (zt 0 ω) (ξ (k + 1) ω) - gradf (zt 0 ω)) (ℱ k),
    condExp_smul (θ k 1) (fun ω ↦ G (zt 1 ω) (ξ (k + 1) ω) - gradf (zt 1 ω)) (ℱ k),
    h0, h1] with ω hadd hs0 hs1 hz0 hz1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hadd hs0 hs1 hz0 hz1 ⊢
  rw [hadd, hs0, hs1, hz0, hz1, smul_zero, smul_zero, add_zero]

/-- Conditional expectation variance-reduction recurrence for double-extrapolated momentum
(`q = 2`, `p = 3`). -/
theorem rec3_condExp_sq_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → Fin 2 → ℝ} (hγ : ∀ k t, 0 < γ k t)
    (hθ_lss : ∀ k, θ k 0 / γ k 0 + θ k 1 / γ k 1 = 1 ∧
      θ k 0 / (γ k 0) ^ 2 + θ k 1 / (γ k 1) ^ 2 = 1)
    (hθ_sum : ∀ k, θ k 0 + θ k 1 ∈ Set.Ioo 0 1) (k : ℕ) :
    μ[fun ω ↦ ‖sfomM G x0 2 η γ θ ξ (k + 1) ω -
          gradf (sfomX G x0 2 η γ θ ξ (k + 1) ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ (1 - θ k 0 - θ k 1) *
          ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2 +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2 := by
  let ℱ := sfomFiltration ξ hξ_meas
  let mk : Ω → E := sfomM G x0 2 η γ θ ξ k
  let xk : Ω → E := sfomX G x0 2 η γ θ ξ k
  let xk1 : Ω → E := sfomX G x0 2 η γ θ ξ (k + 1)
  let zt : Fin 2 → Ω → E := fun t ↦ sfomZ G x0 2 η γ θ ξ (k + 1) t
  let rx : Ω → E := fun ω ↦ taylor3Rem f gradf (xk ω) (xk1 ω)
  let rz : Fin 2 → Ω → E := fun t ω ↦ taylor3Rem f gradf (xk ω) (zt t ω)
  let X : Ω → E := fun ω ↦
    (1 - θ k 0 - θ k 1) • (mk ω - gradf (xk ω)) - rx ω + ∑ t : Fin 2, θ k t • rz t ω
  let Y : Ω → E := fun ω ↦
    ∑ t : Fin 2, θ k t • (G (zt t ω) (ξ (k + 1) ω) - gradf (zt t ω))
  let Z : Ω → E := fun ω ↦
    sfomM G x0 2 η γ θ ξ (k + 1) ω - gradf (sfomX G x0 2 η γ θ ξ (k + 1) ω)
  have hmk_sm : StronglyMeasurable[ℱ k] mk :=
    stronglyMeasurable_sfomM hG_meas x0 2 η γ θ hξ_meas k
  have hxk_sm : StronglyMeasurable[ℱ k] xk :=
    (measurable_sfomX hG_meas x0 2 η γ θ hξ_meas k).stronglyMeasurable
  have hxk1_sm : StronglyMeasurable[ℱ k] xk1 :=
    (measurable_sfomX_succ hG_meas x0 2 η γ θ hξ_meas k).stronglyMeasurable
  have hzt_sm : ∀ t : Fin 2, StronglyMeasurable[ℱ k] (zt t) := fun t ↦
    (measurable_sfomZ_succ hG_meas x0 2 η γ θ hξ_meas k t).stronglyMeasurable
  have hgxk_sm : StronglyMeasurable[ℱ k] (fun ω ↦ gradf (xk ω)) :=
    hf1.continuous_grad.comp_stronglyMeasurable hxk_sm
  have hrx_sm : StronglyMeasurable[ℱ k] rx :=
    stronglyMeasurable_taylor3Rem hf1 hcd3 hxk_sm hxk1_sm
  have hrz_sm : ∀ t : Fin 2, StronglyMeasurable[ℱ k] (rz t) := fun t ↦
    stronglyMeasurable_taylor3Rem hf1 hcd3 hxk_sm (hzt_sm t)
  have hX_sm : StronglyMeasurable[ℱ k] X := by
    refine ((hmk_sm.sub hgxk_sm).const_smul (1 - θ k 0 - θ k 1)).sub hrx_sm |>.add ?_
    exact Finset.stronglyMeasurable_sum Finset.univ fun t _ ↦ (hrz_sm t).const_smul (θ k t)
  have hrx_bd : ∀ ω, ‖rx ω‖ ≤ (L_3 / 6) * (η k) ^ 3 := fun ω ↦ by
    have ht := norm_grad_sub_taylor3_le hcd3 hlip3 hf1.hasFDerivAt (xk ω) (xk1 ω)
    have hstep := norm_sfomX_succ_sub_le G x0 2 hη γ θ ξ k ω
    have hpow : ‖xk1 ω - xk ω‖ ^ 3 ≤ (η k) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hstep 3
    exact ht.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hlip3.nonneg (by norm_num)))
  have hrz_bd : ∀ t : Fin 2, ∀ ω, ‖rz t ω‖ ≤ (L_3 / 6) * (η k / γ k t) ^ 3 := fun t ω ↦ by
    have ht := norm_grad_sub_taylor3_le hcd3 hlip3 hf1.hasFDerivAt (xk ω) (zt t ω)
    have hstep := norm_sfomZ_succ_sub_le G x0 2 hη hγ θ ξ k t ω
    have hpow : ‖zt t ω - xk ω‖ ^ 3 ≤ (η k / γ k t) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hstep 3
    exact ht.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hlip3.nonneg (by norm_num)))
  have hrx_L2 : MemLp rx 2 μ :=
    MemLp.of_bound (hrx_sm.mono (ℱ.le k)).aestronglyMeasurable ((L_3 / 6) * (η k) ^ 3)
      (ae_of_all _ hrx_bd)
  have hrz_L2 : ∀ t : Fin 2, MemLp (rz t) 2 μ := fun t ↦
    MemLp.of_bound ((hrz_sm t).mono (ℱ.le k)).aestronglyMeasurable
      ((L_3 / 6) * (η k / γ k t) ^ 3) (ae_of_all _ (hrz_bd t))
  have hX_L2 : MemLp X 2 μ := by
    have h1 :=
      (memLp_sfomM_sub_gradf hf1 hG hG_meas x0 2 hη hγ θ hξ_meas hξ_law hξ_ind k).const_smul
        (1 - θ k 0 - θ k 1)
    exact (h1.sub hrx_L2).add (memLp_finsetSum Finset.univ fun t _ ↦ (hrz_L2 t).const_smul (θ k t))
  have hgrad_meas : Measurable gradf := hf1.continuous_grad.measurable
  have hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν := fun x ↦
    ((hG.memLp x).sub (memLp_const (gradf x))).integrable_norm_pow (by norm_num)
  have hzt_meas : ∀ t : Fin 2, Measurable[ℱ k] (zt t) := fun t ↦
    measurable_sfomZ_succ hG_meas x0 2 η γ θ hξ_meas k t
  have hgradZ_L2 : ∀ t : Fin 2, MemLp (fun ω ↦ gradf (zt t ω)) 2 μ := fun t ↦
    memLp_gradf_sfomZ_succ hf1 G hG_meas x0 2 hη hγ θ hξ_meas k t
  have hnoise_L2 : ∀ t : Fin 2, MemLp (fun ω ↦ G (zt t ω) (ξ (k + 1) ω) - gradf (zt t ω)) 2 μ :=
    fun t ↦
      (memLp_comp_indep (ℱ.le k) (hzt_meas t) (hξ_meas (k + 1)) (hξ_law (k + 1))
        (indep_sfomFiltration_next hξ_meas hξ_ind k) hG_meas hG.variance_le hgrad_meas hG_int2
        (hgradZ_L2 t)).sub (hgradZ_L2 t)
  have hY_L2 : MemLp Y 2 μ :=
    memLp_finsetSum Finset.univ fun t _ ↦ (hnoise_L2 t).const_smul (θ k t)
  have hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0 :=
    rec3_noise_condExp_zero hgrad_meas hG hG_meas hξ_meas hξ_law hξ_ind zt hzt_meas hgradZ_L2
      hnoise_L2 θ
  have hZ : Z =ᵐ[μ] X + Y := ae_of_all _ fun ω ↦
    rec3_decomp_eq (fun t ↦ (hγ k t).ne') (hθ_lss k) ω
  have hC : μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] ≤ᵐ[μ]
      fun _ ↦ 2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2 := by
    have hvar := condExp_weighted_oracle_noise_sq_ae_le hG hG_meas hgrad_meas hξ_meas hξ_law
      hξ_ind zt hzt_meas hgradZ_L2 (θ k)
    refine hvar.trans (ae_of_all _ fun ω ↦ ?_)
    rw [Fin.sum_univ_two]
    exact le_of_eq (by ring)
  have hrec := condExp_norm_add_sq_ae_le_of_condExp_zero hX_sm hX_L2 hY_L2 hY_zero hZ hC
  refine hrec.trans (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  have hdet := rec3_det_sq_le (hγ k 0).ne' (hγ k 1).ne' (hθ_sum k)
    (d_err := mk ω - gradf (xk ω)) (hrx_bd ω) (hrz_bd 0 ω) (hrz_bd 1 ω)
  have hX_eq : X ω = (1 - θ k 0 - θ k 1) • (mk ω - gradf (xk ω)) - rx ω +
      (θ k 0 • rz 0 ω + θ k 1 • rz 1 ω) := by
    simp only [X, Fin.sum_univ_two]
  rw [hX_eq]
  linarith

/-- Unconditional expectation version of `rec3_condExp_sq_le`. -/
theorem integral_rec3_sq_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → Fin 2 → ℝ} (hγ : ∀ k t, 0 < γ k t)
    (hθ_lss : ∀ k, θ k 0 / γ k 0 + θ k 1 / γ k 1 = 1 ∧
      θ k 0 / (γ k 0) ^ 2 + θ k 1 / (γ k 1) ^ 2 = 1)
    (hθ_sum : ∀ k, θ k 0 + θ k 1 ∈ Set.Ioo 0 1) (k : ℕ) :
    ∫ ω, ‖sfomM G x0 2 η γ θ ξ (k + 1) ω -
          gradf (sfomX G x0 2 η γ θ ξ (k + 1) ω)‖ ^ 2 ∂μ ≤
      (1 - θ k 0 - θ k 1) *
          ∫ ω, ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2 ∂μ +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2 := by
  have hcond := rec3_condExp_sq_le hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hη hγ
    hθ_lss hθ_sum k
  have hint_err : Integrable (fun ω ↦
      ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2) μ :=
    integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 2 hη hγ θ hξ_meas hξ_law hξ_ind k
  let c : ℝ :=
    (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6) / (12 * (θ k 0 + θ k 1)) +
      2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2
  have hrew : (fun ω ↦ (1 - θ k 0 - θ k 1) *
        ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2 +
      (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6) / (12 * (θ k 0 + θ k 1)) +
      2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2) =
      (fun ω ↦ (1 - θ k 0 - θ k 1) *
        ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2) + fun _ ↦ c := by
    ext ω; dsimp only [c, Pi.add_apply]; ring
  rw [hrew] at hcond
  have hint := integral_mono_ae integrable_condExp
    ((hint_err.const_mul (1 - θ k 0 - θ k 1)).add (integrable_const c)) hcond
  simp only [Pi.add_apply] at hint
  rw [integral_condExp ((sfomFiltration ξ hξ_meas).le k),
    integral_add (hint_err.const_mul _) (integrable_const c),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  refine hint.trans_eq ?_
  dsimp only [c]; ring

end Recurrence3

/-! ### Section 3: Potential Function Descent (`thm:3rd-conv`) -/

section PotentialDef3

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lyapunov potential `P_k = f(x^k) + p_k * ‖m^k - ∇ f(x^k)‖ ^ 2` for double-extrapolated
momentum (`q = 2`, `p = 3`). -/
noncomputable def pot3 (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin 2 → ℝ) (ξ : ℕ → Ω → Ξ) (p : ℕ → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  f (sfomX G x0 2 η γ θ ξ k ω) +
    p k * ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2

/-- Definitional equality for `pot3`. -/
theorem pot3_def (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin 2 → ℝ) (ξ : ℕ → Ω → Ξ) (p : ℕ → ℝ)
    (k : ℕ) (ω : Ω) :
    pot3 f gradf G x0 η γ θ ξ p k ω =
      f (sfomX G x0 2 η γ θ ξ k ω) +
        p k * ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2 := rfl

@[simp, grind =]
theorem pot3_apply (f : E → ℝ) (gradf : E → E) (G : E → Ξ → E) (x0 : E)
    (η : ℕ → ℝ) (γ θ : ℕ → Fin 2 → ℝ) (ξ : ℕ → Ω → Ξ) (p : ℕ → ℝ)
    (k : ℕ) (ω : Ω) :
    pot3 f gradf G x0 η γ θ ξ p k ω =
      f (sfomX G x0 2 η γ θ ξ k ω) +
        p k * ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ^ 2 := rfl

end PotentialDef3

section PotentialDescent3

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

omit [CompleteSpace E] in
/-- Integrability of the `p = 3` Lyapunov potential `pot3` at iteration `k`. -/
lemma integrable_pot3
    {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin 2 → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin 2 → ℝ)
    (p : ℕ → ℝ) (k : ℕ) :
    Integrable (pot3 f gradf G x0 η γ θ ξ p k) μ :=
  (integrable_f_sfomX hf1 G hG_meas x0 2 hη γ θ hξ_meas k).add
    ((integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 2 hη hγ θ hξ_meas hξ_law hξ_ind k).const_mul
      (p k))

/-- Conditional expectation descent inequality for the potential `pot3`. -/
theorem pot3_condExp_descent
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → Fin 2 → ℝ} (hγ : ∀ k t, 0 < γ k t)
    (hθ_lss : ∀ k, θ k 0 / γ k 0 + θ k 1 / γ k 1 = 1 ∧
      θ k 0 / (γ k 0) ^ 2 + θ k 1 / (γ k 1) ^ 2 = 1)
    (hθ_sum : ∀ k, θ k 0 + θ k 1 ∈ Set.Ioo 0 1)
    {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_rec : ∀ k, (1 - θ k 0 - θ k 1) * p (k + 1) ≤ (1 - (θ k 0 + θ k 1) / 2) * p k)
    (k : ℕ) :
    μ[pot3 f gradf G x0 η γ θ ξ p (k + 1) | sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun ω ↦ pot3 f gradf G x0 η γ θ ξ p k ω -
        η k * ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖ +
        (L_1 / 2) * (η k) ^ 2 +
        2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2 * p (k + 1)) /
          (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2 * p (k + 1)) /
          (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * p (k + 1)) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * p (k + 1) * σ ^ 2 := by
  let ℱ := sfomFiltration ξ hξ_meas
  let fx1 : Ω → ℝ := fun ω ↦ f (sfomX G x0 2 η γ θ ξ (k + 1) ω)
  let e1 : Ω → ℝ := fun ω ↦
    ‖sfomM G x0 2 η γ θ ξ (k + 1) ω - gradf (sfomX G x0 2 η γ θ ξ (k + 1) ω)‖ ^ 2
  have hfx1_sm : StronglyMeasurable[ℱ k] fx1 :=
    hf1.continuous.comp_stronglyMeasurable
      (measurable_sfomX_succ hG_meas x0 2 η γ θ hξ_meas k).stronglyMeasurable
  have hfx1_int : Integrable fx1 μ :=
    integrable_f_sfomX hf1 G hG_meas x0 2 hη γ θ hξ_meas (k + 1)
  have he1_int : Integrable e1 μ :=
    integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 2 hη hγ θ hξ_meas hξ_law hξ_ind (k + 1)
  have hce_fx1 : μ[fx1 | ℱ k] = fx1 := condExp_of_stronglyMeasurable (ℱ.le k) hfx1_sm hfx1_int
  have hpot_eq : pot3 f gradf G x0 η γ θ ξ p (k + 1) = fx1 + (p (k + 1)) • e1 := by
    ext ω; simp [fx1, e1, smul_eq_mul]
  have hadd := condExp_add hfx1_int (he1_int.smul (p (k + 1))) (ℱ k)
  have hsmul := condExp_smul (μ := μ) (p (k + 1)) e1 (ℱ k)
  have hrec := rec3_condExp_sq_le hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hη hγ
    hθ_lss hθ_sum k
  filter_upwards [hadd, hsmul, hrec] with ω ha hs hr
  rw [hpot_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
  rw [ha, hs, hce_fx1]
  have hdesc := sfom_descent_step hf1 G x0 2 hη γ θ ξ k ω
  have hpk1_nn : 0 ≤ p (k + 1) := (hp_pos (k + 1)).le
  have hmul_rec := mul_le_mul_of_nonneg_left hr hpk1_nn
  set d : ℝ := ‖sfomM G x0 2 η γ θ ξ k ω - gradf (sfomX G x0 2 η γ θ ξ k ω)‖
  have hd_rev : ‖gradf (sfomX G x0 2 η γ θ ξ k ω) - sfomM G x0 2 η γ θ ξ k ω‖ = d :=
    norm_sub_rev _ _
  rw [hd_rev] at hdesc
  have hyoung := young_two_mul_le (η := η k) (d := d)
    (mul_pos (hθ_sum k).1 (hp_pos k))
  have hprec : (1 - θ k 0 - θ k 1) * p (k + 1) * d ^ 2 ≤
      (1 - (θ k 0 + θ k 1) / 2) * p k * d ^ 2 :=
    mul_le_mul_of_nonneg_right (hp_rec k) (sq_nonneg d)
  simp only [fx1, e1, pot3_def] at hdesc hmul_rec ⊢
  have hdiv_rew : (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) ≠ 0 →
      (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) ≠ 0 →
      (12 * (θ k 0 + θ k 1)) ≠ 0 →
      p (k + 1) * ((1 - θ k 0 - θ k 1) * d ^ 2 +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * σ ^ 2) =
      (1 - θ k 0 - θ k 1) * p (k + 1) * d ^ 2 +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2 * p (k + 1)) / (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2 * p (k + 1)) / (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * p (k + 1)) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * p (k + 1) * σ ^ 2 := fun h0 h1 h2 ↦ by
    field_simp [h0, h1, h2]
  rw [hdiv_rew (by positivity [hγ k 0, (hθ_sum k).1]) (by positivity [hγ k 1, (hθ_sum k).1])
    (by positivity [(hθ_sum k).1])] at hmul_rec
  have hy_rew : ((θ k 0 + θ k 1) * p k / 2) * d ^ 2 +
      2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) =
      ((θ k 0 + θ k 1) / 2) * p k * d ^ 2 + 2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) := by
    ring
  rw [hy_rew] at hyoung
  linarith

/-- Expectation descent inequality for the potential `pot3`. -/
theorem pot3_integral_descent
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ θ : ℕ → Fin 2 → ℝ} (hγ : ∀ k t, 0 < γ k t)
    (hθ_lss : ∀ k, θ k 0 / γ k 0 + θ k 1 / γ k 1 = 1 ∧
      θ k 0 / (γ k 0) ^ 2 + θ k 1 / (γ k 1) ^ 2 = 1)
    (hθ_sum : ∀ k, θ k 0 + θ k 1 ∈ Set.Ioo 0 1)
    {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_rec : ∀ k, (1 - θ k 0 - θ k 1) * p (k + 1) ≤ (1 - (θ k 0 + θ k 1) / 2) * p k)
    (k : ℕ) :
    ∫ ω, pot3 f gradf G x0 η γ θ ξ p (k + 1) ω ∂μ ≤
      ∫ ω, pot3 f gradf G x0 η γ θ ξ p k ω ∂μ -
        η k * ∫ ω, ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖ ∂μ +
        (L_1 / 2) * (η k) ^ 2 +
        2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2 * p (k + 1)) /
          (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2 * p (k + 1)) /
          (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * p (k + 1)) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * p (k + 1) * σ ^ 2 := by
  have hcond := pot3_condExp_descent hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hη hγ
    hθ_lss hθ_sum hp_pos hp_rec k
  have hpot_int : Integrable (pot3 f gradf G x0 η γ θ ξ p k) μ :=
    integrable_pot3 hf1 hG hG_meas hξ_meas hξ_law hξ_ind x0 hη hγ θ p k
  have hgrad_int : Integrable (fun ω ↦ ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖) μ :=
    integrable_gradf_sfomX_norm hf1 G hG_meas x0 2 hη γ θ hξ_meas k
  let c : ℝ :=
    (L_1 / 2) * (η k) ^ 2 +
      2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) +
      (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2 * p (k + 1)) /
        (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2 * p (k + 1)) /
        (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
      (L_3 ^ 2 * (η k) ^ 6 * p (k + 1)) / (12 * (θ k 0 + θ k 1)) +
      2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * p (k + 1) * σ ^ 2
  have hrew : (fun ω ↦ pot3 f gradf G x0 η γ θ ξ p k ω -
        η k * ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖ +
        (L_1 / 2) * (η k) ^ 2 +
        2 * (η k) ^ 2 / ((θ k 0 + θ k 1) * p k) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 0) ^ 2 * p (k + 1)) /
          (12 * (γ k 0) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * (θ k 1) ^ 2 * p (k + 1)) /
          (12 * (γ k 1) ^ 6 * (θ k 0 + θ k 1)) +
        (L_3 ^ 2 * (η k) ^ 6 * p (k + 1)) / (12 * (θ k 0 + θ k 1)) +
        2 * ((θ k 0) ^ 2 + (θ k 1) ^ 2) * p (k + 1) * σ ^ 2) =
      (fun ω ↦ pot3 f gradf G x0 η γ θ ξ p k ω -
        η k * ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖) + fun _ ↦ c := by
    ext ω; dsimp only [c, Pi.add_apply]; ring
  rw [hrew] at hcond
  have hsub_int : Integrable (fun ω ↦
      pot3 f gradf G x0 η γ θ ξ p k ω - η k * ‖gradf (sfomX G x0 2 η γ θ ξ k ω)‖) μ :=
    hpot_int.sub (hgrad_int.const_mul (η k))
  have hint := integral_mono_ae integrable_condExp (hsub_int.add (integrable_const c)) hcond
  simp only [Pi.add_apply] at hint
  rw [integral_condExp ((sfomFiltration ξ hξ_meas).le k),
    integral_add hsub_int (integrable_const c),
    integral_sub hpot_int (hgrad_int.const_mul (η k)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint
  refine hint.trans_eq ?_
  dsimp only [c]; ring

end PotentialDescent3

/-! ### Section 4: Convergence Rate and Complexity (`cor:rate-3`) -/

section Rate3Const

/-- Leading complexity constant `M_3` for double-extrapolated momentum (`p = 3`). -/
def rate3Const {E : Type*} (f : E → ℝ) (x0 : E) (f_low σ L_1 L_3 : ℝ) : ℝ :=
  4 * (f x0 - f_low + 19 * σ ^ 2 + L_1 + 4 * L_3 ^ 2 + 2)

/-- Definitional equality for `rate3Const`. -/
theorem rate3Const_def {E : Type*} (f : E → ℝ) (x0 : E) (f_low σ L_1 L_3 : ℝ) :
    rate3Const f x0 f_low σ L_1 L_3 =
      4 * (f x0 - f_low + 19 * σ ^ 2 + L_1 + 4 * L_3 ^ 2 + 2) := rfl

private lemma rate3Const_ge_eight {E : Type*} {f : E → ℝ} {x0 : E} {f_low σ L_1 L_3 : ℝ}
    (hflow : f_low ≤ f x0) (hL1 : 0 ≤ L_1) :
    8 ≤ rate3Const f x0 f_low σ L_1 L_3 := by
  rw [rate3Const_def]
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hl3 : 0 ≤ L_3 ^ 2 := sq_nonneg L_3
  linarith

end Rate3Const

section Rate3

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma potCoeff3_zero_le_two : potCoeff3 0 ≤ 2 := by
  simp only [potCoeff3_def, Nat.cast_zero, zero_add]
  have hpow : ((3 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

private lemma eta3_sq_eq (k : ℕ) :
    (eta3 k) ^ 2 = ((k : ℝ) + 3) ^ (-(7 : ℝ) / 5) := by
  have ht : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
  simp only [eta3_def, ← Real.rpow_natCast]
  rw [← Real.rpow_mul ht]
  congr 1; norm_num

private lemma eta3_pow6_eq (k : ℕ) :
    (eta3 k) ^ 6 = ((k : ℝ) + 3) ^ (-(21 : ℝ) / 5) := by
  have ht : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
  simp only [eta3_def, ← Real.rpow_natCast]
  rw [← Real.rpow_mul ht]
  congr 1; norm_num

private lemma gamma3_zero_pow6_eq (k : ℕ) :
    (gamma3 k 0) ^ 6 = ((k : ℝ) + 3) ^ (-(18 : ℝ) / 5) := by
  have ht : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
  simp only [gamma3_zero, ← Real.rpow_natCast]
  rw [← Real.rpow_mul ht]
  congr 1; norm_num

private lemma gamma3_one_pow6_eq (k : ℕ) :
    (gamma3 k 1) ^ 6 = (1 / 64 : ℝ) * ((k : ℝ) + 3) ^ (-(18 : ℝ) / 5) := by
  have ht : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
  simp only [gamma3_one, mul_pow, ← Real.rpow_natCast]
  rw [← Real.rpow_mul ht]
  norm_num

private lemma rate3_step_t3_le (L_3 : ℝ) (k : ℕ) :
    (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1)) ≤
      (2 / 3 : ℝ) * L_3 ^ 2 * ((k : ℝ) + 3)⁻¹ := by
  let t : ℝ := (k : ℝ) + 3
  have ht_pos : 0 < t := by positivity
  have hsum_low : t ^ (-(3 : ℝ) / 5) < theta3 k 0 + theta3 k 1 := (theta3_sum_mem k).1
  have hθ0_sq' : (theta3 k 0) ^ 2 ≤ 4 * t ^ (-(6 : ℝ) / 5) := by
    refine (theta3_sq_le k).1.trans_eq ?_
    rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by ring, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
  have hp_bd : potCoeff3 (k + 1) ≤ 2 * potCoeff3 k := potCoeff3_succ_le_two_mul k
  have hp_pos : 0 < potCoeff3 k := potCoeff3_pos k
  have hnum_le : L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1) ≤
      L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * (4 * t ^ (-(6 : ℝ) / 5)) * (2 * potCoeff3 k) := by
    rw [eta3_pow6_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hθ0_sq' (by positivity)) hp_bd
      (potCoeff3_pos (k + 1)).le (by positivity)
  have hden_le : 12 * t ^ (-(18 : ℝ) / 5) * t ^ (-(3 : ℝ) / 5) ≤
      12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1) := by
    rw [gamma3_zero_pow6_eq]
    exact mul_le_mul_of_nonneg_left hsum_low.le (by positivity)
  have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
  refine h1.trans_eq ?_
  simp only [potCoeff3_def]
  have hexp : -(21 : ℝ) / 5 + -(6 : ℝ) / 5 + 1 / 5 - (-(18 : ℝ) / 5 + -(3 : ℝ) / 5) = -1 := by
    norm_num
  have hpow_mul : ∀ a b : ℝ, t ^ a * t ^ b = t ^ (a + b) := fun a b ↦
    (Real.rpow_add ht_pos a b).symm
  rw [show L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * (4 * t ^ (-(6 : ℝ) / 5)) *
        (2 * t ^ ((1 : ℝ) / 5)) =
      (8 * L_3 ^ 2) * (t ^ (-(21 : ℝ) / 5) * t ^ (-(6 : ℝ) / 5) * t ^ ((1 : ℝ) / 5)) by ring,
    show 12 * t ^ (-(18 : ℝ) / 5) * t ^ (-(3 : ℝ) / 5) =
      12 * (t ^ (-(18 : ℝ) / 5) * t ^ (-(3 : ℝ) / 5)) by ring,
    hpow_mul, hpow_mul, hpow_mul, mul_div_mul_comm, ← Real.rpow_sub ht_pos, hexp,
    Real.rpow_neg_one]
  ring

private lemma rate3_step_t4_le (L_3 : ℝ) (k : ℕ) :
    (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1)) ≤
      (8 / 3 : ℝ) * L_3 ^ 2 * ((k : ℝ) + 3)⁻¹ := by
  let t : ℝ := (k : ℝ) + 3
  have ht_pos : 0 < t := by positivity
  have hsum_low : t ^ (-(3 : ℝ) / 5) < theta3 k 0 + theta3 k 1 := (theta3_sum_mem k).1
  have hθ1_sq' : (theta3 k 1) ^ 2 ≤ (1 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5) := by
    refine (theta3_sq_le k).2.trans_eq ?_
    rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by ring, Real.rpow_neg ht_pos.le]
    ring
  have hp_bd : potCoeff3 (k + 1) ≤ 2 * potCoeff3 k := potCoeff3_succ_le_two_mul k
  have hp_pos : 0 < potCoeff3 k := potCoeff3_pos k
  have hnum_le : L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1) ≤
      L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * ((1 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5)) * (2 * potCoeff3 k) := by
    rw [eta3_pow6_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hθ1_sq' (by positivity)) hp_bd
      (potCoeff3_pos (k + 1)).le (by positivity)
  have hden_le : 12 * ((1 / 64 : ℝ) * t ^ (-(18 : ℝ) / 5)) * t ^ (-(3 : ℝ) / 5) ≤
      12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1) := by
    rw [gamma3_one_pow6_eq]
    exact mul_le_mul_of_nonneg_left hsum_low.le (by positivity)
  have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
  refine h1.trans_eq ?_
  simp only [potCoeff3_def]
  have hexp : -(21 : ℝ) / 5 + -(6 : ℝ) / 5 + 1 / 5 - (-(18 : ℝ) / 5 + -(3 : ℝ) / 5) = -1 := by
    norm_num
  have hpow_mul : ∀ a b : ℝ, t ^ a * t ^ b = t ^ (a + b) := fun a b ↦
    (Real.rpow_add ht_pos a b).symm
  rw [show L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * ((1 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5)) *
        (2 * t ^ ((1 : ℝ) / 5)) =
      ((1 / 2 : ℝ) * L_3 ^ 2) *
        (t ^ (-(21 : ℝ) / 5) * t ^ (-(6 : ℝ) / 5) * t ^ ((1 : ℝ) / 5)) by ring,
    show 12 * ((1 / 64 : ℝ) * t ^ (-(18 : ℝ) / 5)) * t ^ (-(3 : ℝ) / 5) =
      (3 / 16 : ℝ) * (t ^ (-(18 : ℝ) / 5) * t ^ (-(3 : ℝ) / 5)) by ring,
    hpow_mul, hpow_mul, hpow_mul, mul_div_mul_comm, ← Real.rpow_sub ht_pos, hexp,
    Real.rpow_neg_one]
  ring

private lemma rate3_step_bound {L_1 L_3 σ : ℝ} (k : ℕ) :
    (L_1 / 2) * (eta3 k) ^ 2 +
      2 * (eta3 k) ^ 2 / ((theta3 k 0 + theta3 k 1) * potCoeff3 k) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1)) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1)) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1)) / (12 * (theta3 k 0 + theta3 k 1)) +
      2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2 ≤
    (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * ((k : ℝ) + 3)⁻¹ +
      (L_1 / 2) * ((k : ℝ) + 3) ^ (-(7 : ℝ) / 5) +
      (L_3 ^ 2 / 6) * ((k : ℝ) + 3) ^ (-(17 : ℝ) / 5) := by
  let t : ℝ := (k : ℝ) + 3
  have ht_pos : 0 < t := by positivity
  have hη2 : (eta3 k) ^ 2 = t ^ (-(7 : ℝ) / 5) := eta3_sq_eq k
  have hη6 : (eta3 k) ^ 6 = t ^ (-(21 : ℝ) / 5) := eta3_pow6_eq k
  have hsum_low : t ^ (-(3 : ℝ) / 5) < theta3 k 0 + theta3 k 1 := (theta3_sum_mem k).1
  have hsum_pos : 0 < theta3 k 0 + theta3 k 1 := (theta3_sum_mem k).2.2.1
  obtain ⟨hθ0_sq, hθ1_sq⟩ := theta3_sq_le k
  have hθ0_sq' : (theta3 k 0) ^ 2 ≤ 4 * t ^ (-(6 : ℝ) / 5) := by
    refine hθ0_sq.trans_eq ?_
    rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by ring, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
  have hθ1_sq' : (theta3 k 1) ^ 2 ≤ (1 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5) := by
    refine hθ1_sq.trans_eq ?_
    rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by ring, Real.rpow_neg ht_pos.le]
    ring
  have hp_bd : potCoeff3 (k + 1) ≤ 2 * potCoeff3 k := potCoeff3_succ_le_two_mul k
  have hp_pos : 0 < potCoeff3 k := potCoeff3_pos k
  have hpow_mul : ∀ a b : ℝ, t ^ a * t ^ b = t ^ (a + b) := fun a b ↦
    (Real.rpow_add ht_pos a b).symm
  have hpow_div : ∀ a b : ℝ, t ^ a / t ^ b = t ^ (a - b) := fun a b ↦
    (Real.rpow_sub ht_pos a b).symm
  have hpow_neg1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
  have ht1 : (L_1 / 2) * (eta3 k) ^ 2 = (L_1 / 2) * t ^ (-(7 : ℝ) / 5) := by rw [hη2]
  have ht2 : 2 * (eta3 k) ^ 2 / ((theta3 k 0 + theta3 k 1) * potCoeff3 k) ≤ 2 * t⁻¹ := by
    rw [hη2]
    have hden_le : t ^ (-(3 : ℝ) / 5) * potCoeff3 k ≤ (theta3 k 0 + theta3 k 1) * potCoeff3 k :=
      mul_le_mul_of_nonneg_right hsum_low.le hp_pos.le
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * t ^ (-(7 : ℝ) / 5))
      (by positivity) hden_le
    refine h1.trans_eq ?_
    simp only [potCoeff3_def]
    have hexp : -(7 : ℝ) / 5 - (-(3 : ℝ) / 5 + 1 / 5) = -1 := by norm_num
    rw [mul_div_assoc, hpow_mul, hpow_div, hexp, hpow_neg1]
  have ht3 := rate3_step_t3_le L_3 k
  have ht4 := rate3_step_t4_le L_3 k
  have ht5 : (L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1)) / (12 * (theta3 k 0 + theta3 k 1)) ≤
      (L_3 ^ 2 / 6) * t ^ (-(17 : ℝ) / 5) := by
    have hnum_le : L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1) ≤
        L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * (2 * potCoeff3 k) := by
      rw [hη6]; exact mul_le_mul_of_nonneg_left hp_bd (by positivity)
    have hden_le : 12 * t ^ (-(3 : ℝ) / 5) ≤ 12 * (theta3 k 0 + theta3 k 1) :=
      mul_le_mul_of_nonneg_left hsum_low.le (by norm_num)
    have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
    refine h1.trans_eq ?_
    simp only [potCoeff3_def]
    have hexp : -(21 : ℝ) / 5 + 1 / 5 - -(3 : ℝ) / 5 = -(17 : ℝ) / 5 := by norm_num
    rw [show L_3 ^ 2 * t ^ (-(21 : ℝ) / 5) * (2 * t ^ ((1 : ℝ) / 5)) =
        (2 * L_3 ^ 2) * (t ^ (-(21 : ℝ) / 5) * t ^ ((1 : ℝ) / 5)) by ring,
      hpow_mul, mul_div_mul_comm, hpow_div, hexp]
    ring
  have ht6 : 2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2 ≤
      17 * σ ^ 2 * t⁻¹ := by
    have hsum_sq : (theta3 k 0) ^ 2 + (theta3 k 1) ^ 2 ≤ (17 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5) := by
      linarith
    have h1 : 2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2 ≤
        2 * ((17 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5)) * (2 * potCoeff3 k) * σ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_sq (by norm_num)) hp_bd
        (potCoeff3_pos (k + 1)).le (by positivity)
    refine h1.trans_eq ?_
    simp only [potCoeff3_def]
    have hexp : -(6 : ℝ) / 5 + 1 / 5 = -1 := by norm_num
    rw [show 2 * ((17 / 4 : ℝ) * t ^ (-(6 : ℝ) / 5)) * (2 * t ^ ((1 : ℝ) / 5)) * σ ^ 2 =
        17 * σ ^ 2 * (t ^ (-(6 : ℝ) / 5) * t ^ ((1 : ℝ) / 5)) by ring, hpow_mul, hexp, hpow_neg1]
  linarith

private lemma sum_range_add_three (K : ℕ) (g : ℝ → ℝ) :
    ∑ k ∈ Finset.range K, g ((k : ℝ) + 3) = ∑ m ∈ Finset.Icc 3 (K + 2), g (m : ℝ) := by
  refine Finset.sum_bij (fun k _ ↦ k + 3)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 3, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun k _ ↦ by push_cast; rfl)

private lemma sum_range_rpow_seven_fifths_lt (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 3) ^ (-(7 : ℝ) / 5) < 2 := by
  rw [sum_range_add_three K (fun τ : ℝ ↦ τ ^ (-(7 : ℝ) / 5))]
  have h1 := sum_Icc_rpow_neg_le_of_one_lt (a := 3) (b := K + 2) (by norm_num) (by omega)
    (α := (7 : ℝ) / 5) (by norm_num)
  push_cast at h1
  have hrew : (∑ m ∈ Finset.Icc 3 (K + 2), (m : ℝ) ^ (-(7 : ℝ) / 5)) =
      ∑ m ∈ Finset.Icc 3 (K + 2), (m : ℝ) ^ (-((7 : ℝ) / 5)) := by
    refine Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [hrew]
  refine h1.trans_lt ?_
  have hnum : ((3 : ℝ) - 1 / 2) ^ (1 - (7 : ℝ) / 5) / ((7 : ℝ) / 5 - 1) =
      (5 / 2 : ℝ) ^ ((3 : ℝ) / 5) := by
    have hinv : (5 / 2 : ℝ) ^ (-(2 : ℝ) / 5) / (2 / 5 : ℝ) = (5 / 2 : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [div_eq_mul_inv, show (2 / 5 : ℝ)⁻¹ = (5 / 2 : ℝ) ^ (1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num)]
      norm_num
    norm_num at hinv ⊢
    exact hinv
  rw [hnum]
  have hpow : ((5 / 2 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) < (2 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((5 / 2 : ℝ) ^ ((3 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow

private lemma sum_range_rpow_seventeen_fifths_lt (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 3) ^ (-(17 : ℝ) / 5) < 1 / 20 := by
  rw [sum_range_add_three K (fun τ : ℝ ↦ τ ^ (-(17 : ℝ) / 5))]
  have h1 := sum_Icc_rpow_neg_le_of_one_lt (a := 3) (b := K + 2) (by norm_num) (by omega)
    (α := (17 : ℝ) / 5) (by norm_num)
  push_cast at h1
  have hrew : (∑ m ∈ Finset.Icc 3 (K + 2), (m : ℝ) ^ (-(17 : ℝ) / 5)) =
      ∑ m ∈ Finset.Icc 3 (K + 2), (m : ℝ) ^ (-((17 : ℝ) / 5)) := by
    refine Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [hrew]
  refine h1.trans_lt ?_
  have hnum : ((3 : ℝ) - 1 / 2) ^ (1 - (17 : ℝ) / 5) / ((17 : ℝ) / 5 - 1) =
      (5 / 12 : ℝ) * (2 / 5 : ℝ) ^ ((12 : ℝ) / 5) := by
    have hinv : (5 / 2 : ℝ) ^ (-(12 : ℝ) / 5) = (2 / 5 : ℝ) ^ ((12 : ℝ) / 5) := by
      rw [show (-(12 : ℝ) / 5) = -((12 : ℝ) / 5) by ring, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num)]
      norm_num
    norm_num at hinv ⊢
    rw [hinv]; ring
  rw [hnum]
  have hpow : ((2 / 5 : ℝ) ^ ((12 : ℝ) / 5)) ^ (5 : ℕ) < (3 / 25 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 / 5 : ℝ) ^ ((12 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (2 / 5 : ℝ) ^ ((12 : ℝ) / 5) < 3 / 25 :=
    lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
  nlinarith

private lemma sum_range_inv_add_three_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 3)⁻¹ ≤ Real.log (2 * (K : ℝ) / 5 + 1) := by
  rw [sum_range_add_three K (fun τ : ℝ ↦ τ⁻¹)]
  have h1 := sum_Icc_inv_le (a := 3) (b := K + 2) (by norm_num) (by omega)
  refine h1.trans_eq ?_
  push_cast
  have harg1 : (K : ℝ) + 2 + 1 / 2 = (5 / 2 : ℝ) * (2 * (K : ℝ) / 5 + 1) := by ring
  have harg2 : (3 : ℝ) - 1 / 2 = 5 / 2 := by norm_num
  rw [harg1, harg2, Real.log_mul (by norm_num) (by positivity)]
  ring

omit [CompleteSpace E] in
private lemma rate3_pot0_le
    {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ}
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) (x0 : E) :
    ∫ ω, pot3 f gradf G x0 eta3 gamma3 theta3 ξ potCoeff3 0 ω ∂μ ≤ f x0 + 2 * σ ^ 2 := by
  have hpot0 : pot3 f gradf G x0 eta3 gamma3 theta3 ξ potCoeff3 0 =
      fun ω ↦ f x0 + potCoeff3 0 * ‖sfomM G x0 2 eta3 gamma3 theta3 ξ 0 ω - gradf x0‖ ^ 2 := by
    ext ω; simp only [pot3_def, sfomX_zero]
  have hint_err : Integrable (fun ω ↦
      ‖sfomM G x0 2 eta3 gamma3 theta3 ξ 0 ω - gradf x0‖ ^ 2) μ := by
    simpa only [sfomX_zero] using integrable_sfomM_sub_gradf_sq hf1 hG hG_meas x0 2 eta3_pos
      (fun j t ↦ (gamma3_mem_Ioo j t).1) theta3 hξ_meas hξ_law hξ_ind 0
  have hW0_eq : (∫ ω, pot3 f gradf G x0 eta3 gamma3 theta3 ξ potCoeff3 0 ω ∂μ) = f x0 +
      potCoeff3 0 * ∫ ω, ‖sfomM G x0 2 eta3 gamma3 theta3 ξ 0 ω - gradf x0‖ ^ 2 ∂μ := by
    rw [hpot0, integral_add (integrable_const (f x0)) (hint_err.const_mul (potCoeff3 0)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hvar0 := integral_sfomM_zero_sub_grad_sq_le hG hG_meas x0 (by norm_num : 0 < 2)
    eta3 gamma3 theta3 hξ_meas hξ_law
  have hp0_nonneg : 0 ≤ potCoeff3 0 := (potCoeff3_pos 0).le
  have hmul1 : potCoeff3 0 *
      ∫ ω, ‖sfomM G x0 2 eta3 gamma3 theta3 ξ 0 ω - gradf x0‖ ^ 2 ∂μ ≤ potCoeff3 0 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hvar0 hp0_nonneg
  have hmul2 : potCoeff3 0 * σ ^ 2 ≤ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_right potCoeff3_zero_le_two (sq_nonneg σ)
  linarith

private lemma rate3_sum_C_le {L_1 L_3 σ : ℝ} (hL1 : 0 ≤ L_1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K,
      ((L_1 / 2) * (eta3 k) ^ 2 +
        2 * (eta3 k) ^ 2 / ((theta3 k 0 + theta3 k 1) * potCoeff3 k) +
        (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1)) /
          (12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1)) +
        (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1)) /
          (12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1)) +
        (L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1)) / (12 * (theta3 k 0 + theta3 k 1)) +
        2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2) ≤
      (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
        L_1 + L_3 ^ 2 / 120 := by
  have h1 := mul_le_mul_of_nonneg_left (sum_range_inv_add_three_le K hK)
    (by positivity : 0 ≤ 2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (sum_range_rpow_seven_fifths_lt K hK).le
    (div_nonneg hL1 (by norm_num : (0 : ℝ) ≤ 2))
  have h3 := mul_le_mul_of_nonneg_left (sum_range_rpow_seventeen_fifths_lt K hK).le
    (by positivity : 0 ≤ L_3 ^ 2 / 6)
  calc ∑ k ∈ Finset.range K,
        ((L_1 / 2) * (eta3 k) ^ 2 +
          2 * (eta3 k) ^ 2 / ((theta3 k 0 + theta3 k 1) * potCoeff3 k) +
          (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1)) /
            (12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1)) +
          (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1)) /
            (12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1)) +
          (L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1)) / (12 * (theta3 k 0 + theta3 k 1)) +
          2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2)
      ≤ ∑ k ∈ Finset.range K,
          ((2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * ((k : ℝ) + 3)⁻¹ +
            (L_1 / 2) * ((k : ℝ) + 3) ^ (-(7 : ℝ) / 5) +
            (L_3 ^ 2 / 6) * ((k : ℝ) + 3) ^ (-(17 : ℝ) / 5)) :=
        Finset.sum_le_sum fun k _ ↦ rate3_step_bound k
    _ = (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 3)⁻¹ +
          (L_1 / 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 3) ^ (-(7 : ℝ) / 5) +
          (L_3 ^ 2 / 6) * ∑ k ∈ Finset.range K, ((k : ℝ) + 3) ^ (-(17 : ℝ) / 5) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
          L_1 + L_3 ^ 2 / 120 := by
        linarith

private lemma rate3_inv_K_eta_lt {K : ℕ} (hK : 5 ≤ K) :
    ((K : ℝ) * eta3 (K - 1))⁻¹ < 2 * (K : ℝ) ^ (-(3 : ℝ) / 10) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hη_eq : eta3 (K - 1) = ((K : ℝ) + 2) ^ (-(7 : ℝ) / 10) := by
    simp only [eta3_def, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    congr 1; ring
  have hinv_rew : ((K : ℝ) * eta3 (K - 1))⁻¹ = ((K : ℝ) + 2) ^ ((7 : ℝ) / 10) / (K : ℝ) := by
    rw [hη_eq, mul_inv, show (-(7 : ℝ) / 10) = -((7 : ℝ) / 10) by ring,
      Real.rpow_neg (by positivity), inv_inv, mul_comm, ← div_eq_mul_inv]
  rw [hinv_rew]
  have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hk2_lt : (K : ℝ) + 2 < 2 * (K : ℝ) := by linarith
  have hp1 : ((K : ℝ) + 2) ^ ((7 : ℝ) / 10) < (2 * (K : ℝ)) ^ ((7 : ℝ) / 10) :=
    Real.rpow_lt_rpow (by positivity) hk2_lt (by norm_num)
  have h2lt : (2 : ℝ) ^ ((7 : ℝ) / 10) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (7 : ℝ) / 10 < 1)
  rw [Real.mul_rpow (by norm_num) hK_pos.le] at hp1
  have hp2 : (2 : ℝ) ^ ((7 : ℝ) / 10) * (K : ℝ) ^ ((7 : ℝ) / 10) <
      2 * (K : ℝ) ^ ((7 : ℝ) / 10) :=
    mul_lt_mul_of_pos_right h2lt (Real.rpow_pos_of_pos hK_pos _)
  have hp3 : ((K : ℝ) + 2) ^ ((7 : ℝ) / 10) / (K : ℝ) <
      2 * (K : ℝ) ^ ((7 : ℝ) / 10) / (K : ℝ) :=
    div_lt_div_of_pos_right (hp1.trans hp2) hK_pos
  refine hp3.trans_eq ?_
  have hexp : (K : ℝ) ^ ((7 : ℝ) / 10) / (K : ℝ) = (K : ℝ) ^ (-(3 : ℝ) / 10) := by
    nth_rw 2 [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]
    congr 1; norm_num
  rw [mul_div_assoc, hexp]

private lemma rate3_final_bound {fx0 f_low L_1 L_3 σ S_G : ℝ} {K : ℕ}
    (hK : 5 ≤ K) (hflow0 : f_low ≤ fx0) (hL1 : 0 ≤ L_1)
    (htel : eta3 (K - 1) * S_G ≤
      fx0 + 2 * σ ^ 2 - f_low +
        ((2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
          L_1 + L_3 ^ 2 / 120)) :
    (K : ℝ)⁻¹ * S_G ≤
      4 * (fx0 - f_low + 19 * σ ^ 2 + L_1 + 4 * L_3 ^ 2 + 2) *
        (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < eta3 (K - 1) := eta3_pos (K - 1)
  have hdiv := div_le_div_of_nonneg_right htel (mul_pos hK_pos hη_pos).le
  have hLHS_rew : (eta3 (K - 1) * S_G) / ((K : ℝ) * eta3 (K - 1)) = (K : ℝ)⁻¹ * S_G := by
    field_simp [hK_pos.ne', hη_pos.ne']
  have hpow_bd := rate3_inv_K_eta_lt hK
  have hlog_low : 1 < Real.log (2 * (K : ℝ) / 5 + 1) := by
    have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have he1 : Real.exp 1 < 2 * (K : ℝ) / 5 + 1 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hlog_high : Real.log (2 * (K : ℝ) / 5 + 1) < 2 * Real.log (K : ℝ) := by
    have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have harg : 2 * (K : ℝ) / 5 + 1 < (K : ℝ) := by linarith
    have hlog1 : Real.log (2 * (K : ℝ) / 5 + 1) < Real.log (K : ℝ) :=
      Real.log_lt_log (by positivity) harg
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
    linarith
  have hconst_nn : 0 ≤ fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120 := by
    have : 0 ≤ fx0 - f_low := sub_nonneg.mpr hflow0
    positivity
  have hC_nn : 0 ≤ (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) := by positivity
  have htot_nonneg : 0 ≤ (fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) +
      (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) := by
    have : 0 ≤ Real.log (2 * (K : ℝ) / 5 + 1) := by linarith
    positivity
  have hnum_le :
      (fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) +
        (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) ≤
      (fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) * (2 * Real.log (K : ℝ)) +
        (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * (2 * Real.log (K : ℝ)) := by
    have h1 : fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120 ≤
        (fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) * (2 * Real.log (K : ℝ)) := by
      have : 1 ≤ 2 * Real.log (K : ℝ) := by linarith
      nlinarith
    have h2 : (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) ≤
        (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * (2 * Real.log (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_high.le hC_nn
    linarith
  have hcoeff_le :
      4 * ((fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) +
        (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2)) ≤
      4 * (fx0 - f_low + 19 * σ ^ 2 + L_1 + 4 * L_3 ^ 2 + 2) := by
    linarith [sq_nonneg L_3, sq_nonneg σ]
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  rw [hLHS_rew] at hdiv
  refine hdiv.trans ?_
  rw [div_eq_mul_inv]
  calc (fx0 + 2 * σ ^ 2 - f_low +
          ((2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
            L_1 + L_3 ^ 2 / 120)) * ((K : ℝ) * eta3 (K - 1))⁻¹
      ≤ ((fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) +
          (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1)) *
          (2 * (K : ℝ) ^ (-(3 : ℝ) / 10)) := by
        refine mul_le_mul (by linarith) hpow_bd.le (by positivity) htot_nonneg
    _ ≤ ((fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) * (2 * Real.log (K : ℝ)) +
          (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * (2 * Real.log (K : ℝ))) *
          (2 * (K : ℝ) ^ (-(3 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
    _ = (4 * ((fx0 - f_low + 2 * σ ^ 2 + L_1 + L_3 ^ 2 / 120) +
          (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2))) *
          (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by ring
    _ ≤ 4 * (fx0 - f_low + 19 * σ ^ 2 + L_1 + 4 * L_3 ^ 2 + 2) *
          (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hK_pos.le _)) hlogK_pos.le

/-- Non-asymptotic `Otilde(K^(-3/10))` expected stationarity bound for double-extrapolated
momentum (`q = 2`, `p = 3`) over `K ≥ 5` iterations. -/
theorem rate3_avg_grad_norm_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 f_low σ : ℝ}
    (hflow : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {K : ℕ} (hK : 5 ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖ ∂μ ≤
      rate3Const f x0 f_low σ L_1 L_3 * (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by
  let W : ℕ → ℝ := fun k ↦ ∫ ω, pot3 f gradf G x0 eta3 gamma3 theta3 ξ potCoeff3 k ω ∂μ
  let Gnorm : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖ ∂μ
  let C : ℕ → ℝ := fun k ↦
    (L_1 / 2) * (eta3 k) ^ 2 +
      2 * (eta3 k) ^ 2 / ((theta3 k 0 + theta3 k 1) * potCoeff3 k) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 0) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 0) ^ 6 * (theta3 k 0 + theta3 k 1)) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * (theta3 k 1) ^ 2 * potCoeff3 (k + 1)) /
        (12 * (gamma3 k 1) ^ 6 * (theta3 k 0 + theta3 k 1)) +
      (L_3 ^ 2 * (eta3 k) ^ 6 * potCoeff3 (k + 1)) / (12 * (theta3 k 0 + theta3 k 1)) +
      2 * ((theta3 k 0) ^ 2 + (theta3 k 1) ^ 2) * potCoeff3 (k + 1) * σ ^ 2
  have hstep : ∀ k, eta3 k * Gnorm k ≤ W k - W (k + 1) + C k := fun k ↦ by
    have hd := pot3_integral_descent hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0
      eta3_pos (fun j t ↦ (gamma3_mem_Ioo j t).1) theta3_lss
      (fun j ↦ (theta3_sum_mem j).2.2) potCoeff3_pos potCoeff3_recurrence k
    dsimp only [W, Gnorm, C]
    linarith
  have hsum_tel : ∑ k ∈ Finset.range K, eta3 k * Gnorm k ≤
      W 0 - W K + ∑ k ∈ Finset.range K, C k := by
    calc ∑ k ∈ Finset.range K, eta3 k * Gnorm k
        ≤ ∑ k ∈ Finset.range K, (W k - W (k + 1) + C k) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (∑ k ∈ Finset.range K, (W k - W (k + 1))) + ∑ k ∈ Finset.range K, C k :=
          Finset.sum_add_distrib
      _ = W 0 - W K + ∑ k ∈ Finset.range K, C k := by
          rw [Finset.sum_range_sub' W K]
  have hW0 : W 0 ≤ f x0 + 2 * σ ^ 2 :=
    rate3_pot0_le hf1 hG hG_meas hξ_meas hξ_law hξ_ind x0
  have hWK : f_low ≤ W K := by
    have hint_K := integrable_pot3 hf1 hG hG_meas hξ_meas hξ_law hξ_ind x0 eta3_pos
      (fun j t ↦ (gamma3_mem_Ioo j t).1) theta3 potCoeff3 K
    have hpt : ∀ ω, f_low ≤ pot3 f gradf G x0 eta3 gamma3 theta3 ξ potCoeff3 K ω := fun ω ↦ by
      rw [pot3_def]
      have h1 := hflow (sfomX G x0 2 eta3 gamma3 theta3 ξ K ω)
      have h2 : 0 ≤ potCoeff3 K * ‖sfomM G x0 2 eta3 gamma3 theta3 ξ K ω -
          gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ K ω)‖ ^ 2 :=
        mul_nonneg (potCoeff3_pos K).le (sq_nonneg _)
      linarith
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const f_low) hint_K hpt
  have hG_nn : ∀ k, 0 ≤ Gnorm k := fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hLHS_ge : eta3 (K - 1) * ∑ k ∈ Finset.range K, Gnorm k ≤
      ∑ k ∈ Finset.range K, eta3 k * Gnorm k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact mul_le_mul_of_nonneg_right (eta3_antitone (by omega)) (hG_nn k)
  have hC_sum : ∑ k ∈ Finset.range K, C k ≤
      (2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
        L_1 + L_3 ^ 2 / 120 :=
    rate3_sum_C_le hf1.nonneg (by omega)
  have htel_bd : eta3 (K - 1) * ∑ k ∈ Finset.range K, Gnorm k ≤
      f x0 + 2 * σ ^ 2 - f_low +
        ((2 + 10 * L_3 ^ 2 / 3 + 17 * σ ^ 2) * Real.log (2 * (K : ℝ) / 5 + 1) +
          L_1 + L_3 ^ 2 / 120) := by
    linarith
  rw [rate3Const_def]
  exact rate3_final_bound hK (hflow x0) hf1.nonneg htel_bd

/-- Product-measure form of `rate3_avg_grad_norm_le` over `μ.prod (uniformFinMeasure K _)`. -/
theorem rate3_prod_uniform_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 f_low σ : ℝ}
    (hflow : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {K : ℕ} (hK : 5 ≤ K) :
    ∫ p : Ω × Fin K, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ p.2 p.1)‖ ∂
        (μ.prod (uniformFinMeasure K (by omega))) ≤
      rate3Const f x0 f_low σ L_1 L_3 * (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by
  have hV : ∀ k < K, Integrable (fun ω ↦ ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖) μ :=
    fun k _ ↦ integrable_gradf_sfomX_norm hf1 G hG_meas x0 2 eta3_pos gamma3 theta3 hξ_meas k
  rw [integral_prod_uniformFinMeasure (by omega : 1 ≤ K) hV]
  exact rate3_avg_grad_norm_le hflow hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hK

/-- Randomized-stopping form of `rate3_avg_grad_norm_le` for a uniform stopping index
`ι : Ω → Fin K` independent of the iterate gradient norms (`upbd-expec-kappa-gradfs`). -/
theorem rate3_stopping_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 f_low σ : ℝ}
    (hflow : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {K : ℕ} (hK : 5 ≤ K)
    {ι : Ω → Fin K} (hι_meas : Measurable ι)
    (hι_unif : ∀ k : Fin K, μ {ω | ι ω = k} = (K : ℝ≥0∞)⁻¹)
    (hι_ind : ∀ k : Fin K,
      IndepFun ι (fun ω ↦ ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖) μ) :
    ∫ ω, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ (ι ω) ω)‖ ∂μ ≤
      rate3Const f x0 f_low σ L_1 L_3 * (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hι_law : ∀ k : Fin K, μ {ω | ι ω = k} = ENNReal.ofReal ((K : ℝ)⁻¹) := fun k ↦ by
    rw [hι_unif k, ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast]
  have hV : ∀ k < K, Integrable (fun ω ↦ ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖) μ :=
    fun k _ ↦ integrable_gradf_sfomX_norm hf1 G hG_meas x0 2 eta3_pos gamma3 theta3 hξ_meas k
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun k ω ↦ ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖)
    (p := fun _ ↦ (K : ℝ)⁻¹) hι_meas (fun _ _ ↦ by positivity) hι_law hV hι_ind
  rw [hstop, ← Finset.mul_sum]
  exact rate3_avg_grad_norm_le hflow hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hK

private lemma rate3_log_inversion {M_3 ε : ℝ} {K : ℕ}
    (hM3 : 8 ≤ M_3) (hε : ε ∈ Set.Ioo 0 1)
    (hK : max (((20 * M_3 / (3 * ε)) * Real.log (20 * M_3 / (3 * ε))) ^ ((10 : ℝ) / 3)) 5 ≤
      (K : ℝ)) :
    M_3 * (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) ≤ ε := by
  have hM3_pos : 0 < M_3 := by linarith
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2
  let u : ℝ := 3 * ε / (20 * M_3)
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < Real.exp (-1) := by
    have hu_small : u < 1 / 3 := by
      dsimp only [u]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have he1 : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp
    rw [Real.exp_neg]
    exact hu_small.trans he1
  have hu_inv : u⁻¹ = 20 * M_3 / (3 * ε) := by
    dsimp only [u]; rw [inv_div]
  have hK_low : (u⁻¹ * Real.log u⁻¹) ^ ((3 : ℝ) / 10)⁻¹ ≤ (K : ℝ) := by
    rw [hu_inv, show ((3 : ℝ) / 10)⁻¹ = (10 : ℝ) / 3 by norm_num]
    exact (le_max_left _ 5).trans hK
  have hinv := rpow_neg_mul_log_le (α := (3 : ℝ) / 10) (u := u) (v := (K : ℝ))
    (by norm_num) (by norm_num) hu_pos hu_lt hK_low
  have hrhs : 2 * u / ((3 : ℝ) / 10) = ε / M_3 := by
    dsimp only [u]; field_simp [hM3_pos.ne']; norm_num
  rw [hrhs] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hM3_pos.le
  rw [mul_div_cancel₀ _ hM3_pos.ne', ← mul_assoc] at hmul
  rw [← neg_div] at hmul
  exact hmul

/-- `Otilde(ε^(-10/3))` sample and iteration complexity bound for double-extrapolated momentum
(`q = 2`, `p = 3`) with an independent uniform randomized stopping index `ι : Ω → Fin K`. -/
theorem rate3_complexity_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 f_low σ : ℝ}
    (hflow : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {K : ℕ}
    (hK : max (((20 * rate3Const f x0 f_low σ L_1 L_3 / (3 * ε)) *
          Real.log (20 * rate3Const f x0 f_low σ L_1 L_3 / (3 * ε))) ^ ((10 : ℝ) / 3)) 5 ≤
        (K : ℝ))
    {ι : Ω → Fin K} (hι_meas : Measurable ι)
    (hι_unif : ∀ k : Fin K, μ {ω | ι ω = k} = (K : ℝ≥0∞)⁻¹)
    (hι_ind : ∀ k : Fin K,
      IndepFun ι (fun ω ↦ ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ k ω)‖) μ) :
    ∫ ω, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ (ι ω) ω)‖ ∂μ ≤ ε := by
  have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ 5).trans hK
  have hstop := rate3_stopping_le hflow hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hK5
    hι_meas hι_unif hι_ind
  exact hstop.trans (rate3_log_inversion (rate3Const_ge_eight (hflow x0) hf1.nonneg) hε hK)

/-- Product-measure form of `rate3_complexity_le` over `μ.prod (uniformFinMeasure K _)`. -/
theorem rate3_prod_complexity_le
    {f : E → ℝ} {gradf : E → E} {L_1 L_3 f_low σ : ℝ}
    (hflow : ∀ x, f_low ≤ f x)
    (hf1 : TauCeti.HasLipschitzGrad L_1 f gradf)
    (hcd3 : ContDiff ℝ 3 f) (hlip3 : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ)
    (x0 : E) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {K : ℕ}
    (hK : max (((20 * rate3Const f x0 f_low σ L_1 L_3 / (3 * ε)) *
          Real.log (20 * rate3Const f x0 f_low σ L_1 L_3 / (3 * ε))) ^ ((10 : ℝ) / 3)) 5 ≤
        (K : ℝ)) :
    ∫ p : Ω × Fin K, ‖gradf (sfomX G x0 2 eta3 gamma3 theta3 ξ p.2 p.1)‖ ∂
        (μ.prod (uniformFinMeasure K (by
          have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ 5).trans hK
          omega))) ≤ ε :=
  have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ 5).trans hK
  (rate3_prod_uniform_le hflow hf1 hcd3 hlip3 hG hG_meas hξ_meas hξ_law hξ_ind x0 hK5).trans
    (rate3_log_inversion (rate3Const_ge_eight (hflow x0) hf1.nonneg) hε hK)

end Rate3

end Papers.arxiv_2412_14488
