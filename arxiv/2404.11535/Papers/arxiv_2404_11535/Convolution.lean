module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.Setup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Space Graph Convolution and Iterated Convolution Bounds on $L^p(\theta)$

This module formalizes the time-space convolution $(F_1 * F_2)(x, y; t)$ on weighted graphs,
proves the Beta-integral Hölder convolution estimate (Lemma 2), and establishes inductive
$L^1(\theta)$, pointwise, and time-continuity bounds for the iterated convolutions $(f)^{*\ell}$.

## Main declarations

- **Time-space convolution**: `graphConv`, `graphConv_def`, `integral_sub_pow_mul_pow`,
  and `abs_graphConv_le` (Hölder convolution bound).
- **Iterated convolutions**: `iterConv`, `iterConv_zero`, `iterConv_succ`, `iterConv_bounds`,
  `inLpTheta_one_iterConv`, `lpThetaNorm_one_iterConv_le`, `abs_iterConv_le`, and
  `continuousOn_iterConv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 3 (`\label{sec: conv on a graph}`): Definition 1 (`\label{def. conv}`,
  `\label{def: convolution}`), Lemma 2 (`\label{lem:convolution bounds}`), and the inductive
  estimates in Lemma 3 (`\label{lem:convergence of the series}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-! ### 1. Time-Space Graph Convolution and Hölder Convolution Bound -/

section GraphConv

/-- The time-space convolution $(F_1 * F_2)(x, y; t) =
\int_0^t \langle F_1(x, \cdot; t - r), F_2(\cdot, y; r) \rangle_\theta \, dr$ of two space-time
kernels on $(V, \theta)$. -/
noncomputable def graphConv {V : Type*} (θ : V → ℝ)
    (F₁ F₂ : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, thetaInner θ (fun z ↦ F₁ x z (t - r)) (fun z ↦ F₂ z y r)

lemma graphConv_def {V : Type*} (θ : V → ℝ) (F₁ F₂ : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    graphConv θ F₁ F₂ x y t =
      ∫ r in (0 : ℝ)..t, thetaInner θ (fun z ↦ F₁ x z (t - r)) (fun z ↦ F₂ z y r) := rfl

@[simp, grind =]
lemma graphConv_zero_time {V : Type*} (θ : V → ℝ) (F₁ F₂ : V → V → ℝ → ℝ) (x y : V) :
    graphConv θ F₁ F₂ x y 0 = 0 := by
  simp [graphConv_def]

@[simp, grind =]
lemma graphConv_zero_left {V : Type*} (θ : V → ℝ) (F₂ : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    graphConv θ 0 F₂ x y t = 0 := by
  simp [graphConv_def, thetaInner_def]

@[simp, grind =]
lemma graphConv_zero_right {V : Type*} (θ : V → ℝ) (F₁ : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    graphConv θ F₁ 0 x y t = 0 := by
  simp [graphConv_def, thetaInner_def]

private lemma integral_pow_zero_to (l : ℕ) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, r ^ l) = t ^ (l + 1) / ((l : ℝ) + 1) := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ s ^ (l + 1) / ((l : ℝ) + 1)) (r ^ l) r := fun r _ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * r ^ l) r := by
      simpa using hasDerivAt_pow (l + 1) r
    refine (HasDerivAt.mul_const hp ((l : ℝ) + 1)⁻¹).congr_deriv ?_
    push_cast
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ l) MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    zero_pow (Nat.succ_ne_zero l), zero_div, sub_zero]

/-- Exact Euler Beta polynomial integral
$\int_0^t (t - r)^k r^\ell \, dr = \frac{k!\,\ell!}{(k + \ell + 1)!} t^{k + \ell + 1}$ for
$k, \ell \in \mathbb{N}$ and $t \ge 0$. -/
theorem integral_sub_pow_mul_pow (k l : ℕ) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, (t - r) ^ k * r ^ l) =
      ((k.factorial * l.factorial : ℝ) / ((k + l + 1).factorial : ℝ)) * t ^ (k + l + 1) := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      integral_pow_zero_to, Nat.factorial_succ]
    push_cast
    field_simp
  | succ k ih =>
    let g : ℝ → ℝ := fun r ↦ -((t - r) ^ (k + 1) * r ^ (l + 1))
    let g' : ℝ → ℝ := fun r ↦
      ((k + 1 : ℝ) * ((t - r) ^ k * r ^ (l + 1))) -
        ((l + 1 : ℝ) * ((t - r) ^ (k + 1) * r ^ l))
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' r) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (t - s) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (t - r) ^ k * (-1)) r := by
        have hc := (hasDerivAt_pow (k + 1) (t - r)).comp r
          ((hasDerivAt_const r t).sub (hasDerivAt_id r))
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * r ^ l) r := by
        simpa using hasDerivAt_pow (l + 1) r
      refine ((HasDerivAt.mul h1 h2).neg).congr_deriv ?_
      dsimp only [g']
      push_cast
      ring
    have hint : IntervalIntegrable g' MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hg0 : g 0 = 0 := by simp [g]
    have hgt : g t = 0 := by simp [g]
    rw [hgt, hg0, sub_zero] at hftc
    have hint1 : IntervalIntegrable (fun r : ℝ ↦ (k + 1 : ℝ) * ((t - r) ^ k * r ^ (l + 1)))
        MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ (l + 1 : ℝ) * ((t - r) ^ (k + 1) * r ^ l))
        MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
    have heq : (l + 1 : ℝ) * (∫ r in (0 : ℝ)..t, (t - r) ^ (k + 1) * r ^ l) =
        (k + 1 : ℝ) * (∫ r in (0 : ℝ)..t, (t - r) ^ k * r ^ (l + 1)) := by
      have h0 : (k + 1 : ℝ) * (∫ r in (0 : ℝ)..t, (t - r) ^ k * r ^ (l + 1)) -
          (l + 1 : ℝ) * (∫ r in (0 : ℝ)..t, (t - r) ^ (k + 1) * r ^ l) = 0 := by
        rw [← hsub]
        exact hftc
      linarith
    have hl1 : (l + 1 : ℝ) ≠ 0 := by positivity
    rw [ih (l + 1)] at heq
    have hres : (∫ r in (0 : ℝ)..t, (t - r) ^ (k + 1) * r ^ l) =
        ((k + 1 : ℝ) / (l + 1 : ℝ)) *
          (((k.factorial * (l + 1).factorial : ℝ) / ((k + (l + 1) + 1).factorial : ℝ)) *
            t ^ (k + (l + 1) + 1)) := by
      calc ∫ r in (0 : ℝ)..t, (t - r) ^ (k + 1) * r ^ l
          = ((l + 1 : ℝ) * ∫ r in (0 : ℝ)..t, (t - r) ^ (k + 1) * r ^ l) / (l + 1 : ℝ) := by
              field_simp
        _ = ((k + 1 : ℝ) * (((k.factorial * (l + 1).factorial : ℝ) /
              ((k + (l + 1) + 1).factorial : ℝ)) * t ^ (k + (l + 1) + 1))) / (l + 1 : ℝ) := by
              rw [heq]
        _ = _ := by ring
    rw [hres, Nat.factorial_succ k, Nat.factorial_succ l,
      show k + (l + 1) + 1 = k + 1 + l + 1 by omega]
    push_cast
    field_simp

/-- **Hölder convolution bound**: if $\|F_1(x, \cdot; s)\|_{p, \theta} \le C_1 s^k$ and
$\|F_2(\cdot, y; s)\|_{q, \theta} \le C_2 s^\ell$ for $s \in (0, t_0)$, then
$|(F_1 * F_2)(x, y; t)| \le C_1 C_2 \frac{k!\,\ell!}{(k + \ell + 1)!} t^{k + \ell + 1}$ for
$0 < t < t_0$. -/
theorem abs_graphConv_le {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 ≤ θ x)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {F₁ F₂ : V → V → ℝ → ℝ} {t₀ C₁ C₂ : ℝ} {k l : ℕ}
    (hF₁_lp : ∀ x : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ p (fun z ↦ F₁ x z s))
    (hF₂_lp : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ q (fun z ↦ F₂ z y s))
    (hF₁_bd : ∀ x : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ p (fun z ↦ F₁ x z s) ≤ C₁ * s ^ k)
    (hF₂_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ q (fun z ↦ F₂ z y s) ≤ C₂ * s ^ l)
    {x y : V} {t : ℝ} (ht0 : 0 < t) (htt₀ : t < t₀) :
    |graphConv θ F₁ F₂ x y t| ≤
      C₁ * C₂ * ((k.factorial * l.factorial : ℝ) / ((k + l + 1).factorial : ℝ)) *
        t ^ (k + l + 1) := by
  have hC₁ : 0 ≤ C₁ := by
    have hnorm := lpThetaNorm_nonneg θ p (fun z ↦ F₁ x z (t / 2))
    have hle := hF₁_bd x (t / 2) ⟨by linarith, by linarith⟩
    have hpow : 0 < (t / 2) ^ k := pow_pos (by linarith) k
    nlinarith
  have hC₂ : 0 ≤ C₂ := by
    have hnorm := lpThetaNorm_nonneg θ q (fun z ↦ F₂ z y (t / 2))
    have hle := hF₂_bd y (t / 2) ⟨by linarith, by linarith⟩
    have hpow : 0 < (t / 2) ^ l := pow_pos (by linarith) l
    nlinarith
  have hdom : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      ‖thetaInner θ (fun z ↦ F₁ x z (t - r)) (fun z ↦ F₂ z y r)‖ ≤
        (C₁ * C₂) * ((t - r) ^ k * r ^ l) := by
    rintro r ⟨hr0, hrt⟩
    rw [Real.norm_eq_abs, thetaInner_def]
    have hs1 : t - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by linarith⟩
    have hs2 : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr0, hrt.trans htt₀⟩
    calc |∑' z : V, F₁ x z (t - r) * F₂ z y r * θ z|
        ≤ lpThetaNorm θ p (fun z ↦ F₁ x z (t - r)) * lpThetaNorm θ q (fun z ↦ F₂ z y r) :=
          abs_tsum_mul_theta_le hθ (hF₁_lp x (t - r) hs1) (hF₂_lp y r hs2)
      _ ≤ (C₁ * (t - r) ^ k) * (C₂ * r ^ l) :=
          mul_le_mul (hF₁_bd x (t - r) hs1) (hF₂_bd y r hs2) (lpThetaNorm_nonneg _ _ _)
            (mul_nonneg hC₁ (pow_nonneg (by linarith) k))
      _ = (C₁ * C₂) * ((t - r) ^ k * r ^ l) := by ring
  have hae : ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
      ‖thetaInner θ (fun z ↦ F₁ x z (t - r)) (fun z ↦ F₂ z y r)‖ ≤
        (C₁ * C₂) * ((t - r) ^ k * r ^ l) := by
    have hne : ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc 0 t), r ≠ t :=
      MeasureTheory.ae_iff.mpr (by simp)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hne ⊢
    refine hne.mono fun r hrt hr_ioc ↦ ?_
    exact hdom r ⟨hr_ioc.1, lt_of_le_of_ne hr_ioc.2 (hrt hr_ioc)⟩
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ (C₁ * C₂) * ((t - r) ^ k * r ^ l))
      MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [graphConv_def, intervalIntegral.integral_of_le ht0.le, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le hint_rhs.1 hae).trans ?_
  rw [← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_const_mul,
    integral_sub_pow_mul_pow k l t]
  linarith [show (C₁ * C₂) * (((k.factorial * l.factorial : ℝ) / ((k + l + 1).factorial : ℝ)) *
      t ^ (k + l + 1)) =
      C₁ * C₂ * ((k.factorial * l.factorial : ℝ) / ((k + l + 1).factorial : ℝ)) *
        t ^ (k + l + 1) by ring]

end GraphConv

/-! ### 2. Iterated Convolutions and Inductive Bounds -/

section IteratedConv

/-- The $(n + 1)$-fold time-space convolution $(f)^{*(n+1)}$, defined by `iterConv θ f 0 = f` and
`iterConv θ f (n + 1) = graphConv θ f (iterConv θ f n)`. -/
noncomputable def iterConv {V : Type*} (θ : V → ℝ) (f : V → V → ℝ → ℝ) :
    ℕ → V → V → ℝ → ℝ
  | 0 => f
  | n + 1 => graphConv θ f (iterConv θ f n)

@[simp, grind =]
lemma iterConv_zero {V : Type*} (θ : V → ℝ) (f : V → V → ℝ → ℝ) :
    iterConv θ f 0 = f := rfl

@[simp, grind =]
lemma iterConv_succ {V : Type*} (θ : V → ℝ) (f : V → V → ℝ → ℝ) (n : ℕ) :
    iterConv θ f (n + 1) = graphConv θ f (iterConv θ f n) := rfl

private lemma tendsto_tsum_of_dominated {V : Type*} {α : Type*} {l : Filter α}
    {u : α → V → ℝ} {v : V → ℝ} {w : V → ℝ}
    (hw : Summable w) (hu_lim : ∀ z : V, Filter.Tendsto (fun a ↦ u a z) l (𝓝 (v z)))
    (hu_bound : ∀ᶠ a in l, ∀ z : V, ‖u a z‖ ≤ w z) :
    Filter.Tendsto (fun a ↦ ∑' z : V, u a z) l (𝓝 (∑' z : V, v z)) := by
  classical
  by_cases hl : l = ⊥
  · subst hl; simp
  have : l.NeBot := ⟨hl⟩
  have hv_bound : ∀ z : V, ‖v z‖ ≤ w z := fun z ↦
    le_of_tendsto ((hu_lim z).norm) (hu_bound.mono fun a ha ↦ ha z)
  have hw_nn : ∀ z : V, 0 ≤ w z := fun z ↦ (norm_nonneg (v z)).trans (hv_bound z)
  have hv_summ : Summable v := Summable.of_norm_bounded hw hv_bound
  have hv_norm_summ : Summable (fun z : V ↦ ‖v z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_bound hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_fin_lim :
      ∀ s : Finset V, Filter.Tendsto (fun a ↦ ∑ z ∈ s, u a z) l (𝓝 (∑ z ∈ s, v z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert z s' hzs ih =>
      simp only [Finset.sum_insert hzs]
      exact (hu_lim z).add ih
  have h_tail : ∃ s : Finset V, (∑' z : V, w z) - (∑ z ∈ s, w z) < ε / 4 := by
    have ht := Metric.tendsto_nhds.mp hw.hasSum (ε / 4) (by linarith)
    rcases ht.exists with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hw.sum_le_tsum s (fun z _ ↦ hw_nn z)))] at hs
    exact hs
  rcases h_tail with ⟨s, hs⟩
  have h_fin : ∀ᶠ a in l, dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) < ε / 2 :=
    Metric.tendsto_nhds.mp (h_fin_lim s) (ε / 2) (by linarith)
  refine (hu_bound.and h_fin).mono fun a ⟨ha_bd, ha_fin⟩ ↦ ?_
  have hu_summ : Summable (u a) := Summable.of_norm_bounded hw ha_bd
  have hu_norm_summ : Summable (fun z : V ↦ ‖u a z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_bd hw
  let Sc : Set V := (↑s : Set V)ᶜ
  have h_tail_le : ∀ (φ : V → ℝ), Summable φ → Summable (fun z : V ↦ ‖φ z‖) →
      (∀ z : V, ‖φ z‖ ≤ w z) →
      dist (∑' z : V, φ z) (∑ z ∈ s, φ z) ≤ (∑' z : V, w z) - (∑ z ∈ s, w z) := by
    intro φ hφ hφn hφw
    have hsplit : (∑' z : V, φ z) - (∑ z ∈ s, φ z) = ∑' z : Sc, φ z := by
      rw [← hφ.sum_add_tsum_compl (s := s), add_sub_cancel_left]
    have hsplit_w : (∑' z : V, w z) - (∑ z ∈ s, w z) = ∑' z : Sc, w z := by
      rw [← hw.sum_add_tsum_compl (s := s), add_sub_cancel_left]
    rw [Real.dist_eq, hsplit, hsplit_w]
    refine (norm_tsum_le_tsum_norm (hφn.subtype (fun z ↦ z ∈ Sc))).trans ?_
    exact (hφn.subtype (fun z ↦ z ∈ Sc)).tsum_le_tsum (fun z ↦ hφw z.1)
      (hw.subtype (fun z ↦ z ∈ Sc))
  have h1 := h_tail_le (u a) hu_summ hu_norm_summ ha_bd
  have h2 := h_tail_le v hv_summ hv_norm_summ hv_bound
  calc dist (∑' z : V, u a z) (∑' z : V, v z)
      ≤ dist (∑' z : V, u a z) (∑ z ∈ s, u a z) + dist (∑ z ∈ s, u a z) (∑' z : V, v z) :=
        dist_triangle _ _ _
    _ ≤ dist (∑' z : V, u a z) (∑ z ∈ s, u a z) +
          (dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) + dist (∑ z ∈ s, v z) (∑' z : V, v z)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ = dist (∑' z : V, u a z) (∑ z ∈ s, u a z) +
          dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) + dist (∑' z : V, v z) (∑ z ∈ s, v z) := by
        rw [dist_comm (∑ z ∈ s, v z)]; ring
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

private lemma continuousOn_graphConv_of_bounds {V : Type*} [Countable V] {θ : V → ℝ}
    (hθ : ∀ x, 0 ≤ θ x) {f g : V → V → ℝ → ℝ} {t₀ C B : ℝ} {k : ℕ}
    (hf_pt : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (hg_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ g z y s))
    (hg_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ g z y s) ≤ B)
    (hg_cont : ∀ x y : V, ContinuousOn (fun s ↦ g x y s) (Set.Ioo 0 t₀))
    (x y : V) : ContinuousOn (fun s ↦ graphConv θ f g x y s) (Set.Ioo 0 t₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨s₁, hs₁_mem⟩ ↦ ?_
  rcases hs₁_mem with ⟨hs₁_pos, hs₁_lt⟩
  let a : ℝ := s₁ / 2
  let b : ℝ := (s₁ + t₀) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have has₁ : a < s₁ := by dsimp [a]; linarith
  have hs₁b : s₁ < b := by dsimp [b]; linarith
  have hbt₀ : b < t₀ := by dsimp [b]; linarith
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (f x y a)).trans (hf_pt x y a ⟨ha0, has₁.trans hs₁_lt⟩)
    have hpow : 0 < a ^ k := pow_pos ha0 k
    nlinarith
  have hB : 0 ≤ B :=
    (lpThetaNorm_nonneg θ 1 (fun z ↦ g z y a)).trans (hg_l1_bd y a ⟨ha0, has₁.trans hs₁_lt⟩)
  let μb : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 b)
  have hμb_fin : MeasureTheory.IsFiniteMeasure μb := ⟨by simp [μb, Real.volume_Ioc]⟩
  let Φ : ℝ → ℝ → ℝ := fun s r ↦
    (Set.Ioc 0 s).indicator (fun u ↦ thetaInner θ (fun z ↦ f x z (s - u)) (fun z ↦ g z y u)) r
  have h_eq : ∀ s : Set.Ioo (0 : ℝ) t₀, s.1 ∈ Set.Ioo a b →
      graphConv θ f g x y s.1 = ∫ r : ℝ, Φ s.1 r ∂μb := fun s hs_ab ↦ by
    have hs0 : 0 < s.1 := s.2.1
    have hsb : s.1 ≤ b := hs_ab.2.le
    rw [graphConv_def, intervalIntegral.integral_of_le hs0.le]
    dsimp only [Φ, μb]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hsb)]
  let s₀ : Set.Ioo (0 : ℝ) t₀ := ⟨s₁, ⟨hs₁_pos, hs₁_lt⟩⟩
  have h_sub_nhds : ∀ {u v : ℝ}, u < s₁ → s₁ < v →
      ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀, s.1 ∈ Set.Ioo u v := fun hu hv ↦
    (continuous_subtype_val.continuousAt (x := s₀)).preimage_mem_nhds (Ioo_mem_nhds hu hv)
  have h_meas : ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀,
      MeasureTheory.AEStronglyMeasurable (Φ s.1) μb := by
    refine (h_sub_nhds has₁ hs₁b).mono fun s hs_ab ↦ ?_
    have hst₀ : s.1 < t₀ := s.2.2
    have h_ind_ae : Φ s.1 =ᵐ[μb]
        (Set.Ioo 0 s.1).indicator
          (fun u ↦ thetaInner θ (fun z ↦ f x z (s.1 - u)) (fun z ↦ g z y u)) := by
      have hne : ∀ᵐ r ∂μb, r ≠ s.1 := MeasureTheory.ae_iff.mpr (by simp [μb])
      refine hne.mono fun r hr ↦ ?_
      by_cases hr0 : 0 < r
      · by_cases hrs : r < s.1
        · simp [Φ, Set.mem_Ioc.mpr ⟨hr0, hrs.le⟩, Set.mem_Ioo.mpr ⟨hr0, hrs⟩]
        · have hnot : ¬ r ≤ s.1 := fun hle ↦ hrs (lt_of_le_of_ne hle hr)
          simp [Φ, hnot, hrs]
      · simp [Φ, hr0]
    refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ?_).congr
      h_ind_ae.symm
    have hrest : μb.restrict (Set.Ioo 0 s.1) = MeasureTheory.volume.restrict (Set.Ioo 0 s.1) := by
      dsimp only [μb]
      rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs_ab.2.le))]
    rw [hrest]
    refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
    have hcf : ContinuousOn (fun r : ℝ ↦ f x z (s.1 - r)) (Set.Ioo 0 s.1) :=
      (hf_cont x z).comp (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hcg : ContinuousOn (fun r : ℝ ↦ g z y r) (Set.Ioo 0 s.1) :=
      (hg_cont z y).mono fun r hr ↦ ⟨hr.1, hr.2.trans hst₀⟩
    exact (((hcf.mul hcg).mul continuousOn_const).aestronglyMeasurable
      measurableSet_Ioo).aemeasurable
  have h_bound : ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀,
      ∀ᵐ r ∂μb, ‖Φ s.1 r‖ ≤ C * b ^ k * B := by
    refine (h_sub_nhds has₁ hs₁b).mono fun s hs_ab ↦ ?_
    have hst₀ : s.1 < t₀ := s.2.2
    have hsb : s.1 ≤ b := hs_ab.2.le
    have hne : ∀ᵐ r ∂μb, r ≠ s.1 := MeasureTheory.ae_iff.mpr (by simp [μb])
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hne ⊢
    refine hne.mono fun r hr_ne hr_b ↦ ?_
    have hr_ne' : r ≠ s.1 := hr_ne hr_b
    rcases hr_b with ⟨hr_b1, hr_b2⟩
    dsimp only [Φ]
    by_cases hr_s : r ∈ Set.Ioc 0 s.1
    · rw [Set.indicator_of_mem hr_s, Real.norm_eq_abs]
      have hrs : r < s.1 := lt_of_le_of_ne hr_s.2 hr_ne'
      have hs1_mem' : s.1 - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by linarith⟩
      have hr_mem' : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr_b1, hrs.trans hst₀⟩
      have hsumm_g : Summable (fun z : V ↦ |g z y r| * θ z) := by
        simpa [Real.norm_eq_abs] using
          (inLpTheta_one_iff hθ (fun z ↦ g z y r)).mp (hg_l1 y r hr_mem')
      have hsumm_fg : Summable (fun z : V ↦ ‖f x z (s.1 - r) * g z y r * θ z‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
          (hsumm_g.mul_left (C * b ^ k))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ z)]
        have hfb : |f x z (s.1 - r)| ≤ C * b ^ k :=
          (hf_pt x z (s.1 - r) hs1_mem').trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hC)
        calc |f x z (s.1 - r)| * |g z y r| * θ z
            ≤ (C * b ^ k) * |g z y r| * θ z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)) (hθ z)
          _ = C * b ^ k * (|g z y r| * θ z) := by ring
      rw [thetaInner_def, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hsumm_fg).trans ?_
      have hts_le : (∑' z : V, ‖f x z (s.1 - r) * g z y r * θ z‖) ≤
          ∑' z : V, C * b ^ k * (|g z y r| * θ z) := by
        refine hsumm_fg.tsum_le_tsum (fun z ↦ ?_) (hsumm_g.mul_left (C * b ^ k))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ z)]
        have hfb : |f x z (s.1 - r)| ≤ C * b ^ k :=
          (hf_pt x z (s.1 - r) hs1_mem').trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hC)
        calc |f x z (s.1 - r)| * |g z y r| * θ z
            ≤ (C * b ^ k) * |g z y r| * θ z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)) (hθ z)
          _ = C * b ^ k * (|g z y r| * θ z) := by ring
      refine hts_le.trans ?_
      rw [tsum_mul_left]
      have h_norm_g : (∑' z : V, |g z y r| * θ z) = lpThetaNorm θ 1 (fun z ↦ g z y r) := by
        rw [lpThetaNorm_one_eq_tsum hθ]
        exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
      rw [h_norm_g]
      exact mul_le_mul_of_nonneg_left (hg_l1_bd y r hr_mem')
        (mul_nonneg hC (pow_nonneg (by linarith : 0 ≤ b) k))
    · rw [Set.indicator_of_notMem hr_s, norm_zero]
      exact mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith : 0 ≤ b) k)) hB
  have h_lim : ∀ᵐ r ∂μb, Filter.Tendsto (fun s : Set.Ioo (0 : ℝ) t₀ ↦ Φ s.1 r)
      (𝓝 s₀) (𝓝 (Φ s₁ r)) := by
    have hne : ∀ᵐ r ∂μb, r ≠ s₁ := MeasureTheory.ae_iff.mpr (by simp [μb])
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hne ⊢
    refine hne.mono fun r hr_ne hr_b ↦ ?_
    have hr_ne' : r ≠ s₁ := hr_ne hr_b
    rcases hr_b with ⟨hr_b1, hr_b2⟩
    rcases lt_trichotomy r s₁ with hrs | rfl | hsr
    · have h_ev : ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀,
          Φ s.1 r = thetaInner θ (fun z ↦ f x z (s.1 - r)) (fun z ↦ g z y r) :=
        (h_sub_nhds hrs hs₁b).mono fun s hs_rb ↦ by
          rcases hs_rb with ⟨hr_lt_s, _⟩
          dsimp only [Φ]
          rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr_b1, hr_lt_s.le⟩)]
      have hΦs₁ : Φ s₁ r = thetaInner θ (fun z ↦ f x z (s₁ - r)) (fun z ↦ g z y r) := by
        dsimp only [Φ]
        rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr_b1, hrs.le⟩)]
      rw [hΦs₁]
      refine Filter.Tendsto.congr' (h_ev.mono fun _ h ↦ h.symm) ?_
      let d : ℝ := (s₁ - r) / 2
      have hd0 : 0 < d := by dsimp [d]; linarith
      have hr_mem' : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr_b1, hrs.trans hs₁_lt⟩
      have hsumm_g : Summable (fun z : V ↦ |g z y r| * θ z) := by
        simpa [Real.norm_eq_abs] using
          (inLpTheta_one_iff hθ (fun z ↦ g z y r)).mp (hg_l1 y r hr_mem')
      simp_rw [thetaInner_def]
      refine tendsto_tsum_of_dominated (hsumm_g.mul_left (C * b ^ k)) (fun z ↦ ?_) ?_
      · have hcont_z : ContinuousAt (fun s : Set.Ioo (0 : ℝ) t₀ ↦ f x z (s.1 - r)) s₀ :=
          ((hf_cont x z).continuousAt (Ioo_mem_nhds (by dsimp [s₀]; linarith)
            (by dsimp [s₀]; linarith))).comp
            ((continuous_subtype_val.continuousAt (x := s₀)).sub continuousAt_const)
        exact (hcont_z.mul continuousAt_const).mul continuousAt_const
      · refine (h_sub_nhds (by linarith : s₁ - d < s₁) hs₁b).mono fun s hs_nb z ↦ ?_
        rcases hs_nb with ⟨hs_nb1, hs_nb2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ z)]
        have hsr_pos : 0 < s.1 - r := by dsimp [d] at hs_nb1; linarith
        have hsr_le_b : s.1 - r ≤ b := by linarith
        have hsr_mem : s.1 - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hsr_pos, hsr_le_b.trans_lt hbt₀⟩
        have hfb : |f x z (s.1 - r)| ≤ C * b ^ k :=
          (hf_pt x z (s.1 - r) hsr_mem).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsr_pos.le hsr_le_b k) hC)
        calc |f x z (s.1 - r)| * |g z y r| * θ z
            ≤ (C * b ^ k) * |g z y r| * θ z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)) (hθ z)
          _ = C * b ^ k * (|g z y r| * θ z) := by ring
    · exact absurd rfl hr_ne'
    · have h_ev : ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀, Φ s.1 r = 0 :=
        (h_sub_nhds has₁ hsr).mono fun s hs_ar ↦ by
          rcases hs_ar with ⟨_, hs_lt_r⟩
          dsimp only [Φ]
          rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc 0 s.1) ↦ not_le.mpr hs_lt_r h.2)]
      have hΦs₁ : Φ s₁ r = 0 := by
        dsimp only [Φ]
        rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc 0 s₁) ↦ not_le.mpr hsr h.2)]
      rw [hΦs₁]
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hint_tendsto := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ C * b ^ k * B) h_meas h_bound (MeasureTheory.integrable_const _) h_lim
  have hev_eq : ∀ᶠ s : Set.Ioo (0 : ℝ) t₀ in 𝓝 s₀,
      ∫ r : ℝ, Φ s.1 r ∂μb = graphConv θ f g x y s.1 :=
    (h_sub_nhds has₁ hs₁b).mono fun s hs_ab ↦ (h_eq s hs_ab).symm
  change Filter.Tendsto (fun s : Set.Ioo (0 : ℝ) t₀ ↦ graphConv θ f g x y s.1)
    (𝓝 s₀) (𝓝 (graphConv θ f g x y s₀.1))
  rw [h_eq s₀ ⟨has₁, hs₁b⟩]
  exact hint_tendsto.congr' hev_eq

private lemma summable_nonneg_iff_tsum_ofReal_ne_top {V : Type*} {a : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) : Summable a ↔ (∑' x : V, ENNReal.ofReal (a x)) ≠ ⊤ := by
  let b : V → ℝ≥0 := fun x ↦ ⟨a x, ha x⟩
  have hb_ofReal : (fun x ↦ ENNReal.ofReal (a x)) = fun x ↦ (b x : ℝ≥0∞) :=
    funext fun x ↦ by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hb_ofReal, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact Iff.rfl

private lemma iterConv_l1_step {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f g : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k n : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (hg_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ g z y s))
    (hg_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun z ↦ g z y s) ≤ M₁ ^ (n + 1) * s ^ n / (n.factorial : ℝ))
    (hg_cont : ∀ x y : V, ContinuousOn (fun s ↦ g x y s) (Set.Ioo 0 t₀))
    (y : V) {t : ℝ} (ht0 : 0 < t) (htt₀ : t < t₀) :
    InLpTheta θ 1 (fun x ↦ graphConv θ f g x y t) ∧
      lpThetaNorm θ 1 (fun x ↦ graphConv θ f g x y t) ≤
        M₁ ^ (n + 2) * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hθ_nn : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ f z y (t / 2))).trans
    (hf_l1_bd y (t / 2) ⟨by linarith, by linarith⟩)
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 t)
  have hae_ioo : MeasureTheory.volume.restrict (Set.Ioo 0 t) = μI :=
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  let Ψ : V → V → ℝ → ℝ := fun x z r ↦ |f x z (t - r)| * |g z y r| * θ z
  have hΨ_nn : ∀ x z r, 0 ≤ Ψ x z r := fun x z r ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hθ_nn z)
  have hΨ_aemeas : ∀ x z, AEMeasurable (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r)) μI :=
    fun x z ↦ by
      refine ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul ?_)
      have hcf : ContinuousOn (fun r ↦ |f x z (t - r)|) (Set.Ioo 0 t) :=
        ContinuousOn.abs ((hf_cont x z).comp (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      have hcg : ContinuousOn (fun r ↦ |g z y r|) (Set.Ioo 0 t) :=
        ContinuousOn.abs ((hg_cont z y).mono fun r hr ↦ ⟨hr.1, hr.2.trans htt₀⟩)
      rw [← hae_ioo]
      exact ((hcf.mul hcg).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo |>.aemeasurable
  have h_inner_sum : ∀ z : V, ∀ r ∈ Set.Ioo (0 : ℝ) t,
      (∑' x : V, ENNReal.ofReal (θ x * Ψ x z r)) ≤
        ENNReal.ofReal (M₁ * (|g z y r| * θ z)) := fun z r ⟨hr0, hrt⟩ ↦ by
    have hsr_mem : t - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by linarith⟩
    have hfl1 := (inLpTheta_one_iff hθ_nn (fun x ↦ f x z (t - r))).mp (hf_l1 z (t - r) hsr_mem)
    have hfb : (∑' x : V, |f x z (t - r)| * θ x) ≤ M₁ := by
      have hb := hf_l1_bd z (t - r) hsr_mem
      rw [lpThetaNorm_one_eq_tsum hθ_nn] at hb
      simpa [Real.norm_eq_abs] using hb
    have hterm_eq : ∀ x : V,
        ENNReal.ofReal (θ x * Ψ x z r) =
          ENNReal.ofReal ((|f x z (t - r)| * θ x) * (|g z y r| * θ z)) := fun x ↦ by
      dsimp only [Ψ]; ring_nf
    simp_rw [hterm_eq]
    have hprod_sum : Summable (fun x : V ↦ (|f x z (t - r)| * θ x) * (|g z y r| * θ z)) :=
      (hfl1.congr fun x ↦ by simp [Real.norm_eq_abs]).mul_right _
    have hnn1 : ∀ x : V, 0 ≤ (|f x z (t - r)| * θ x) * (|g z y r| * θ z) := fun x ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn x)) (mul_nonneg (abs_nonneg _) (hθ_nn z))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn1 hprod_sum, tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hfb (mul_nonneg (abs_nonneg _) (hθ_nn z)))
  have h_middle_sum : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      (∑' z : V, ∑' x : V, ENNReal.ofReal (θ x * Ψ x z r)) ≤
        ENNReal.ofReal (M₁ * (M₁ ^ (n + 1) * r ^ n / (n.factorial : ℝ))) := fun r ⟨hr0, hrt⟩ ↦ by
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr0, hrt.trans htt₀⟩
    have hgl1 := (inLpTheta_one_iff hθ_nn (fun z ↦ g z y r)).mp (hg_l1 y r hr_mem)
    have hgb : (∑' z : V, |g z y r| * θ z) ≤ M₁ ^ (n + 1) * r ^ n / (n.factorial : ℝ) := by
      have hb := hg_l1_bd y r hr_mem
      rw [lpThetaNorm_one_eq_tsum hθ_nn] at hb
      simpa [Real.norm_eq_abs] using hb
    refine (tsum_le_tsum fun z ↦ h_inner_sum z r ⟨hr0, hrt⟩).trans ?_
    have hprod_sum : Summable (fun z : V ↦ M₁ * (|g z y r| * θ z)) :=
      (hgl1.congr fun z ↦ by simp [Real.norm_eq_abs]).mul_left _
    have hnn2 : ∀ z : V, 0 ≤ M₁ * (|g z y r| * θ z) := fun z ↦
      mul_nonneg hM₁ (mul_nonneg (abs_nonneg _) (hθ_nn z))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hprod_sum, tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgb hM₁)
  have h_double :
      (∑' x : V, ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r))) ≤
        ENNReal.ofReal (M₁ ^ (n + 2) * t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    calc (∑' x : V, ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r)))
        = ∑' x : V,
            MeasureTheory.lintegral μI (fun r ↦ ∑' z : V, ENNReal.ofReal (θ x * Ψ x z r)) := by
            refine tsum_congr fun x ↦ ?_
            rw [← MeasureTheory.lintegral_tsum (fun z ↦ hΨ_aemeas x z)]
      _ = MeasureTheory.lintegral μI
            (fun r ↦ ∑' x : V, ∑' z : V, ENNReal.ofReal (θ x * Ψ x z r)) := by
            rw [← MeasureTheory.lintegral_tsum
              (fun x ↦ AEMeasurable.tsum fun z ↦ hΨ_aemeas x z)]
      _ = MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioo 0 t))
            (fun r ↦ ∑' x : V, ∑' z : V, ENNReal.ofReal (θ x * Ψ x z r)) := by
            rw [hae_ioo]
      _ ≤ MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioo 0 t))
            (fun r ↦ ENNReal.ofReal (M₁ * (M₁ ^ (n + 1) * r ^ n / (n.factorial : ℝ)))) := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
            rw [tsum_comm]
            exact h_middle_sum r hr
      _ = ENNReal.ofReal (∫ r in (0 : ℝ)..t,
            M₁ * (M₁ ^ (n + 1) * r ^ n / (n.factorial : ℝ))) := by
            rw [hae_ioo, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              ((Continuous.intervalIntegrable (by fun_prop) 0 t).1)
              ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
                (Filter.Eventually.of_forall fun r hr ↦ by have := hr.1; positivity)),
              ← intervalIntegral.integral_of_le ht0.le]
      _ = ENNReal.ofReal (M₁ ^ (n + 2) * t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            congr 1
            have hconst : (fun r : ℝ ↦ M₁ * (M₁ ^ (n + 1) * r ^ n / (n.factorial : ℝ))) =
                fun r : ℝ ↦ (M₁ * M₁ ^ (n + 1) / (n.factorial : ℝ)) * r ^ n := by
              ext r; ring
            rw [hconst, intervalIntegral.integral_const_mul, integral_pow_zero_to,
              Nat.factorial_succ]
            push_cast
            have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            ring
  have h_pt_enn : ∀ x : V,
      ENNReal.ofReal (|graphConv θ f g x y t| * θ x) ≤
        ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r)) := fun x ↦ by
    have h_rhs_fin :
        MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (∑' z : V, Ψ x z r)) < ∞ := by
      have h_le :
          MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (∑' z : V, Ψ x z r)) ≤
          ENNReal.ofReal (θ x)⁻¹ *
            ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r)) := by
        rw [← MeasureTheory.lintegral_tsum (fun z ↦ hΨ_aemeas x z),
          ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono fun r ↦ ?_
        by_cases hsumm_Ψ : Summable (fun z : V ↦ Ψ x z r)
        · rw [ENNReal.ofReal_tsum_of_nonneg (hΨ_nn x · r) hsumm_Ψ, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hθ_nn x))]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by
            have hθx : θ x ≠ 0 := (hθ x).ne'
            calc Ψ x z r = (θ x)⁻¹ * (θ x * Ψ x z r) := by field_simp))
        · rw [tsum_eq_zero_of_not_summable hsumm_Ψ, ENNReal.ofReal_zero]
          exact zero_le
      have h_x_le := le_tsum
        (fun x' ↦ ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x' * Ψ x' z r))) x
      exact h_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((h_x_le.trans h_double).trans_lt ENNReal.ofReal_lt_top))
    have h_rhs_int : MeasureTheory.Integrable (fun r ↦ ∑' z : V, Ψ x z r) μI := by
      have h_rhs_meas : MeasureTheory.AEStronglyMeasurable (fun r ↦ ∑' z : V, Ψ x z r) μI := by
        rw [← hae_ioo]
        refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
        have hcf : ContinuousOn (fun r ↦ |f x z (t - r)|) (Set.Ioo 0 t) :=
          ContinuousOn.abs ((hf_cont x z).comp (continuous_const.sub continuous_id).continuousOn
            fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
        have hcg : ContinuousOn (fun r ↦ |g z y r|) (Set.Ioo 0 t) :=
          ContinuousOn.abs ((hg_cont z y).mono fun r hr ↦ ⟨hr.1, hr.2.trans htt₀⟩)
        exact (((hcf.mul hcg).mul continuousOn_const).aestronglyMeasurable
          measurableSet_Ioo).aemeasurable
      exact ⟨h_rhs_meas, MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun r ↦ tsum_nonneg (hΨ_nn x · r)) |>.mpr h_rhs_fin⟩
    rw [graphConv_def, intervalIntegral.integral_of_le ht0.le]
    have h_int_le :
        |MeasureTheory.integral μI
          (fun r ↦ thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ g z y r))| ≤
          MeasureTheory.integral μI (fun r ↦ ∑' z : V, Ψ x z r) := by
      rw [← Real.norm_eq_abs]
      have h_dom : ∀ᵐ r ∂μI,
          ‖thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ g z y r)‖ ≤ ∑' z : V, Ψ x z r := by
        have hne : ∀ᵐ r ∂μI, r ≠ t := MeasureTheory.ae_iff.mpr (by simp [μI])
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hne ⊢
        refine hne.mono fun r hr_ne hr_b ↦ ?_
        have hrs : r < t := lt_of_le_of_ne hr_b.2 (hr_ne hr_b)
        have hsr_mem : t - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by linarith [hr_b.1]⟩
        have hr_mem : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr_b.1, hrs.trans htt₀⟩
        have hC : 0 ≤ C := by
          have h0 := (abs_nonneg (f x x (t - r))).trans (hf_pt_bd x x (t - r) hsr_mem)
          have hpow : 0 < (t - r) ^ k := pow_pos (by linarith) k
          nlinarith
        have hsumm_Ψ : Summable (fun z : V ↦ Ψ x z r) := by
          have hgl1 := (inLpTheta_one_iff hθ_nn (fun z ↦ g z y r)).mp (hg_l1 y r hr_mem)
          refine Summable.of_nonneg_of_le (hΨ_nn x · r) (fun z ↦ ?_)
            ((hgl1.congr fun z ↦ by rw [Real.norm_eq_abs]).mul_left (C * t ^ k))
          dsimp only [Ψ]
          calc |f x z (t - r)| * |g z y r| * θ z
              ≤ (C * (t - r) ^ k) * |g z y r| * θ z :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hf_pt_bd x z (t - r) hsr_mem) (abs_nonneg _))
                  (hθ_nn z)
            _ ≤ (C * t ^ k) * |g z y r| * θ z := by
                gcongr
                · exact hθ_nn z
                · linarith [hr_b.1]
            _ = C * t ^ k * (|g z y r| * θ z) := by ring
        rw [thetaInner_def]
        refine (norm_tsum_le_tsum_norm (hsumm_Ψ.congr fun z ↦ by
          dsimp only [Ψ]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ_nn z)])).trans_eq ?_
        exact tsum_congr fun z ↦ by
          dsimp only [Ψ]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ_nn z)]
      exact MeasureTheory.norm_integral_le_of_norm_le h_rhs_int h_dom
    calc ENNReal.ofReal
          (|MeasureTheory.integral μI
            (fun r ↦ thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ g z y r))| * θ x)
        ≤ ENNReal.ofReal ((MeasureTheory.integral μI (fun r ↦ ∑' z : V, Ψ x z r)) * θ x) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h_int_le (hθ_nn x))
      _ = ENNReal.ofReal (θ x) *
            MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (∑' z : V, Ψ x z r)) := by
          rw [mul_comm _ (θ x), ENNReal.ofReal_mul (hθ_nn x),
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_rhs_int
              (Filter.Eventually.of_forall fun r ↦ tsum_nonneg (hΨ_nn x · r))]
      _ ≤ ∑' z : V, MeasureTheory.lintegral μI (fun r ↦ ENNReal.ofReal (θ x * Ψ x z r)) := by
          rw [← MeasureTheory.lintegral_tsum (fun z ↦ hΨ_aemeas x z),
            ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine MeasureTheory.lintegral_mono fun r ↦ ?_
          by_cases hsumm_Ψ : Summable (fun z : V ↦ Ψ x z r)
          · rw [ENNReal.ofReal_tsum_of_nonneg (hΨ_nn x · r) hsumm_Ψ, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun z ↦ ?_
            rw [← ENNReal.ofReal_mul (hθ_nn x)]
          · rw [tsum_eq_zero_of_not_summable hsumm_Ψ, ENNReal.ofReal_zero, mul_zero]
            exact zero_le
  have h_tsum_enn :
      (∑' x : V, ENNReal.ofReal (|graphConv θ f g x y t| * θ x)) ≤
        ENNReal.ofReal (M₁ ^ (n + 2) * t ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (tsum_le_tsum h_pt_enn).trans h_double
  have h_summ : Summable (fun x : V ↦ |graphConv θ f g x y t| * θ x) := by
    rw [summable_nonneg_iff_tsum_ofReal_ne_top (fun x ↦ mul_nonneg (abs_nonneg _) (hθ_nn x))]
    exact (h_tsum_enn.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(inLpTheta_one_iff hθ_nn (fun x ↦ graphConv θ f g x y t)).mpr
    (h_summ.congr fun x ↦ by rw [Real.norm_eq_abs]), ?_⟩
  rw [lpThetaNorm_one_eq_tsum hθ_nn]
  have h_eq_norm : (∑' x : V, ‖graphConv θ f g x y t‖ * θ x) =
      ∑' x : V, |graphConv θ f g x y t| * θ x :=
    tsum_congr fun x ↦ by simp [Real.norm_eq_abs]
  rw [h_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (abs_nonneg _) (hθ_nn x)) h_summ]
  exact h_tsum_enn

/-- Inductive $L^1(\theta)$, pointwise, and continuity bounds for $(f)^{*(n+1)}$:
$\|\mathrm{iterConv}\,\theta\,f\,n(\cdot, y; t)\|_{1, \theta} \le M_1^{n+1} t^n / n!$,
$|\mathrm{iterConv}\,\theta\,f\,n(x, y; t)| \le C M_1^n \frac{k!}{(k + n)!} t^{k + n}$, and
$t \mapsto \mathrm{iterConv}\,\theta\,f\,n(x, y; t)$ is continuous on $(0, t_0)$. -/
theorem iterConv_bounds {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀)) :
    ∀ (n : ℕ),
      (∀ y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun x ↦ iterConv θ f n x y t)) ∧
      (∀ y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        lpThetaNorm θ 1 (fun x ↦ iterConv θ f n x y t) ≤ M₁ ^ (n + 1) * t ^ n / (n.factorial : ℝ)) ∧
      (∀ x y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        |iterConv θ f n x y t| ≤
          C * M₁ ^ n * ((k.factorial : ℝ) / ((k + n).factorial : ℝ)) * t ^ (k + n)) ∧
      (∀ x y : V, ContinuousOn (fun s ↦ iterConv θ f n x y s) (Set.Ioo 0 t₀)) := by
  intro n
  have hθ_nn : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  induction n with
  | zero =>
    refine ⟨hf_l1, fun y t ht ↦ ?_, fun x y t ht ↦ ?_, hf_cont⟩
    · simpa using hf_l1_bd y t ht
    · simp only [iterConv_zero, pow_zero, mul_one, add_zero]
      rw [div_self (by positivity), mul_one]
      exact hf_pt_bd x y t ht
  | succ n ih =>
    obtain ⟨ih_l1, ih_l1_bd, ih_pt_bd, ih_cont⟩ := ih
    have hM₁_of_elem : ∀ (y : V) {t : ℝ}, 0 < t → t < t₀ → 0 ≤ M₁ := fun y {t} ht0 htt₀ ↦
      (lpThetaNorm_nonneg θ 1 _).trans (hf_l1_bd y (t / 2) ⟨by linarith, by linarith⟩)
    have hpt_step : ∀ x y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        |iterConv θ f (n + 1) x y t| ≤
          C * M₁ ^ (n + 1) * ((k.factorial : ℝ) / ((k + (n + 1)).factorial : ℝ)) *
            t ^ (k + (n + 1)) := by
      intro x y t ⟨ht0, htt₀⟩
      rw [iterConv_succ]
      have htop : ∀ x' : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ ∞ (fun z ↦ f x' z s) :=
        fun x' s hs ↦ inLpTheta_top_of_bdd hθ (fun z ↦ by
          rw [Real.norm_eq_abs]; exact hf_pt_bd x' z s hs)
      have htop_bd : ∀ x' : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
          lpThetaNorm θ ∞ (fun z ↦ f x' z s) ≤ C * s ^ k :=
        fun x' s ⟨hs0, hst₀⟩ ↦ lpThetaNorm_top_le hθ
          (by
            have h0 := (abs_nonneg (f x' x' s)).trans (hf_pt_bd x' x' s ⟨hs0, hst₀⟩)
            have hpow : 0 < s ^ k := pow_pos hs0 k
            nlinarith)
          (fun z ↦ by rw [Real.norm_eq_abs]; exact hf_pt_bd x' z s ⟨hs0, hst₀⟩)
      have hconv := abs_graphConv_le hθ_nn (p := ∞) (q := 1) htop ih_l1 htop_bd
        (fun y' s hs ↦ (ih_l1_bd y' s hs).trans_eq
          (show M₁ ^ (n + 1) * s ^ n / (n.factorial : ℝ) =
            (M₁ ^ (n + 1) / (n.factorial : ℝ)) * s ^ n by ring))
        (x := x) (y := y) ht0 htt₀
      refine hconv.trans_eq ?_
      rw [show k + (n + 1) = k + n + 1 by omega, pow_succ]
      have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    refine ⟨fun y t ⟨ht0, htt₀⟩ ↦ (iterConv_l1_step hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont
        ih_l1 ih_l1_bd ih_cont y ht0 htt₀).1,
      fun y t ⟨ht0, htt₀⟩ ↦ (iterConv_l1_step hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont
        ih_l1 ih_l1_bd ih_cont y ht0 htt₀).2,
      hpt_step, ?_⟩
    intro x y
    rw [iterConv_succ]
    refine continuousOn_graphConv_of_bounds (B := M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ))
      hθ_nn hf_pt_bd hf_cont ih_l1 (fun y' s hs ↦ ?_) ih_cont x y
    have hM₁ : 0 ≤ M₁ := hM₁_of_elem y' hs.1 hs.2
    refine (ih_l1_bd y' s hs).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le n) (pow_nonneg hM₁ (n + 1)))
      (by positivity)

/-- Membership of $(f)^{*(n+1)}(\cdot, y; t)$ in $L^1(\theta)$ for $t \in (0, t_0)$. -/
theorem inLpTheta_one_iterConv {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (n : ℕ) (y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    InLpTheta θ 1 (fun x ↦ iterConv θ f n x y t) :=
  (iterConv_bounds hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n).1 y t ht

/-- $L^1(\theta)$ norm bound $\|\mathrm{iterConv}\,\theta\,f\,n(\cdot, y; t)\|_{1, \theta} \le
M_1^{n+1} t^n / n!$ for $t \in (0, t_0)$. -/
theorem lpThetaNorm_one_iterConv_le {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (n : ℕ) (y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    lpThetaNorm θ 1 (fun x ↦ iterConv θ f n x y t) ≤ M₁ ^ (n + 1) * t ^ n / (n.factorial : ℝ) :=
  (iterConv_bounds hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n).2.1 y t ht

/-- Pointwise bound $|\mathrm{iterConv}\,\theta\,f\,n(x, y; t)| \le
C M_1^n \frac{k!}{(k + n)!} t^{k + n}$ for $t \in (0, t_0)$. -/
theorem abs_iterConv_le {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (n : ℕ) (x y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    |iterConv θ f n x y t| ≤
      C * M₁ ^ n * ((k.factorial : ℝ) / ((k + n).factorial : ℝ)) * t ^ (k + n) :=
  (iterConv_bounds hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n).2.2.1 x y t ht

/-- Continuity of $t \mapsto \mathrm{iterConv}\,\theta\,f\,n(x, y; t)$ on $(0, t_0)$. -/
theorem continuousOn_iterConv {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (n : ℕ) (x y : V) :
    ContinuousOn (fun s ↦ iterConv θ f n x y s) (Set.Ioo 0 t₀) :=
  (iterConv_bounds hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n).2.2.2 x y

end IteratedConv

end Papers.arxiv_2404_11535
