/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Carriers, Scalar ODE Representations, and Decomposition Identities

Core definitions (`movingAvg`, `IsNondecWeight`, `HasExactLimsup`, `IsScalarSol`,
`IsScalarUnitSol`), variation-of-constants representations, and moving-average decomposition
identities on $[0, \infty)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».movingAvg`, `Papers.«arxiv-2410.16421».IsNondecWeight`,
  `Papers.«arxiv-2410.16421».HasExactLimsup`, `Papers.«arxiv-2410.16421».IsScalarSol`,
  `Papers.«arxiv-2410.16421».IsScalarUnitSol`.
- `Papers.«arxiv-2410.16421».IsScalarSol.movingAvg_eq`,
  `Papers.«arxiv-2410.16421».IsScalarUnitSol.movingAvg_eq`.
- `Papers.«arxiv-2410.16421».decomposition_I_le`,
  `Papers.«arxiv-2410.16421».decomposition_I_ge`,
  `Papers.«arxiv-2410.16421».decomposition_y_rep_ave_general`,
  `Papers.«arxiv-2410.16421».decomposition_y_rep_ave`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{eq.y}`, `\label{eq.aveRepy}`: `IsScalarSol`, `IsScalarUnitSol`,
  `IsScalarUnitSol.movingAvg_eq`.
- `\label{lemma.yintermsofftheta}` (`\label{eq.I}`, `\label{eq.intdelta}`, `\label{eq.yrepave}`):
  `decomposition_I_le`, `decomposition_I_ge`, `decomposition_y_rep_ave_general`,
  `decomposition_y_rep_ave`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Moving-Average Functional, Non-Decreasing Weights, and Exact Limsup -/

/-- Finite-lag moving average $f_\theta(t) = \int_{(t - \theta)^+}^t f(s)\,ds$. -/
noncomputable def movingAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (θ t : ℝ) : E :=
  ∫ s in max (t - θ) 0..t, f s

/-- Definitional unfolding of `movingAvg`. -/
lemma movingAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (θ t : ℝ) :
    movingAvg f θ t = ∫ s in max (t - θ) 0..t, f s := rfl

@[simp]
lemma movingAvg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    movingAvg f 0 t = 0 := by
  simp [movingAvg_def, ht]

lemma movingAvg_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {θ t : ℝ} (hθt : θ ≤ t) :
    movingAvg f θ t = ∫ s in (t - θ)..t, f s := by
  rw [movingAvg_def, max_eq_left (sub_nonneg.mpr hθt)]

lemma movingAvg_eq_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {θ t : ℝ} (htθ : t ≤ θ) :
    movingAvg f θ t = ∫ s in (0 : ℝ)..t, f s := by
  rw [movingAvg_def, max_eq_right (sub_nonpos.mpr htθ)]

lemma intervalIntegrable_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono fun _ (hx : _ ∈ uIcc a b) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

lemma continuousOn_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht
  have hint := intervalIntegrable_of_continuousOn_Ici hf le_rfl (show (0 : ℝ) ≤ t + 1 by linarith)
  have hprim : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Icc 0 (t + 1)) := by
    rw [← uIcc_of_le (show (0 : ℝ) ≤ t + 1 by linarith)]
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hprim t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem

lemma continuousOn_movingAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg f p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  have hprim := continuousOn_primitive_Ici hf
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦
      (∫ s in (0 : ℝ)..p.2, f s) - ∫ s in (0 : ℝ)..max (p.2 - p.1) 0, f s)
      (Ici 0 ×ˢ Ici 0) := by
    refine (hprim.comp continuousOn_snd fun _ (hp : _ ∈ Ici 0 ×ˢ Ici 0) ↦ hp.2).sub
      (hprim.comp ((continuous_snd.sub continuous_fst).max continuous_const).continuousOn
        fun _ _ ↦ le_max_right _ _)
  refine hsub.congr fun p hp ↦ ?_
  have h0t : 0 ≤ p.2 := hp.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hf le_rfl (le_max_right (p.2 - p.1) 0))
    (intervalIntegrable_of_continuousOn_Ici hf (le_max_right (p.2 - p.1) 0) h0t)
  dsimp only
  rw [movingAvg_def, ← hadj, add_sub_cancel_left]

lemma continuousOn_movingAvg_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun θ ↦ movingAvg f θ t) (Ici 0) :=
  (continuousOn_movingAvg hf).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hθ ↦ ⟨hθ, ht⟩

lemma continuousOn_movingAvg_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ContinuousOn (fun t ↦ movingAvg f θ t) (Ici 0) :=
  (continuousOn_movingAvg hf).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ ht ↦ ⟨hθ, ht⟩

lemma movingAvg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {θ₁ θ₂ t : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (ht : θ₁ + θ₂ ≤ t) :
    movingAvg f (θ₁ + θ₂) t = movingAvg f θ₁ t + movingAvg f θ₂ (t - θ₁) := by
  rw [movingAvg_eq_sub f ht, movingAvg_eq_sub f (by linarith),
    movingAvg_eq_sub f (by linarith)]
  have h1 := intervalIntegrable_of_continuousOn_Ici hf (by linarith : 0 ≤ t - (θ₁ + θ₂))
    (by linarith : 0 ≤ t - θ₁)
  have h2 := intervalIntegrable_of_continuousOn_Ici hf (by linarith : 0 ≤ t - θ₁)
    (by linarith : 0 ≤ t)
  rw [show t - θ₁ - θ₂ = t - (θ₁ + θ₂) by ring, add_comm (∫ s in t - θ₁..t, f s)]
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- Positive non-decreasing weight functions on $[0, \infty)$. -/
def IsNondecWeight (γ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 < γ t) ∧ MonotoneOn γ (Ici 0)

lemma isNondecWeight_def (γ : ℝ → ℝ) :
    IsNondecWeight γ = ((∀ t ≥ 0, 0 < γ t) ∧ MonotoneOn γ (Ici 0)) := rfl

@[simp, grind =]
lemma isNondecWeight_iff {γ : ℝ → ℝ} :
    IsNondecWeight γ ↔ (∀ t ≥ 0, 0 < γ t) ∧ MonotoneOn γ (Ici 0) := Iff.rfl

namespace IsNondecWeight

lemma pos {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) {t : ℝ} (ht : 0 ≤ t) : 0 < γ t := hγ.1 t ht

lemma mono {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b) : γ a ≤ γ b := hγ.2 ha hb hab

lemma pos_zero {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) : 0 < γ 0 := hγ.pos le_rfl

lemma zero_le {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) {t : ℝ} (ht : 0 ≤ t) : γ 0 ≤ γ t :=
  hγ.mono le_rfl ht ht

lemma shift_add {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) {c : ℝ} (hc : 0 ≤ c) :
    IsNondecWeight (fun t ↦ γ (t + c)) :=
  ⟨fun t ht ↦ hγ.pos (by linarith), fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab ↦
    hγ.mono (by linarith) (by linarith) (by linarith)⟩

end IsNondecWeight

lemma isNondecWeight_const {c : ℝ} (hc : 0 < c) : IsNondecWeight (fun _ ↦ c) :=
  ⟨fun _ _ ↦ hc, monotoneOn_const⟩

lemma isNondecWeight_exp_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    IsNondecWeight (fun t ↦ Real.exp (a * t)) :=
  ⟨fun _ _ ↦ Real.exp_pos _, fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (by nlinarith)⟩

/-- Exact positive finite $\limsup$: $\limsup_{t \to \infty} u(t) \in (0, \infty)$. -/
def HasExactLimsup (u : ℝ → ℝ) : Prop :=
  Filter.IsBoundedUnder (· ≤ ·) atTop u ∧ 0 < Filter.limsup u atTop

lemma hasExactLimsup_def (u : ℝ → ℝ) :
    HasExactLimsup u = (Filter.IsBoundedUnder (· ≤ ·) atTop u ∧ 0 < Filter.limsup u atTop) := rfl

@[simp, grind =]
lemma hasExactLimsup_iff {u : ℝ → ℝ} :
    HasExactLimsup u ↔ Filter.IsBoundedUnder (· ≤ ·) atTop u ∧ 0 < Filter.limsup u atTop := Iff.rfl

lemma hasExactLimsup_of_bdd_not_tendsto_zero {u : ℝ → ℝ} (hnn : ∀ᶠ t in atTop, 0 ≤ u t)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop u) (hnt : ¬ Tendsto u atTop (𝓝 0)) :
    HasExactLimsup u := by
  refine ⟨hbdd, lt_of_le_of_ne ?_ ?_⟩
  · exact le_limsup_of_frequently_le hnn.frequently hbdd
  · intro h0
    have hle : Filter.limsup u atTop ≤ 0 := h0.symm.le
    refine hnt (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    have hlt := eventually_lt_of_limsup_lt (hle.trans_lt hε) hbdd
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hnn.and hlt)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hT t ht).1]
    exact (hT t ht).2

lemma not_tendsto_zero_of_pos_limsup {u : ℝ → ℝ} (hpos : 0 < Filter.limsup u atTop) :
    ¬ Tendsto u atTop (𝓝 0) := fun hlim ↦ by
  rw [hlim.limsup_eq] at hpos
  exact lt_irrefl 0 hpos

lemma hasExactLimsup_congr {u v : ℝ → ℝ} (h : u =ᶠ[atTop] v) :
    HasExactLimsup u ↔ HasExactLimsup v := by
  have h1 : Filter.IsBoundedUnder (· ≤ ·) atTop u ↔ Filter.IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, (h.symm.and hM).mono fun _ ⟨heq, hm⟩ ↦ heq ▸ hm⟩,
     fun ⟨M, hM⟩ ↦ ⟨M, (h.and hM).mono fun _ ⟨heq, hm⟩ ↦ heq.symm ▸ hm⟩⟩
  have h2 : Filter.limsup u atTop = Filter.limsup v atTop := Filter.limsup_congr h
  simp only [HasExactLimsup, h1, h2]

/-! ### 2. Scalar Linear ODE Solutions -/

/-- Scalar linear ODE $x'(t) = -\alpha x(t) + f(t)$ on $[0, \infty)$ using
`ODE.IsLinearCaratheodorySolFrom`. -/
def IsScalarSol (α : ℝ) (f x : ℝ → ℝ) : Prop :=
  ODE.IsLinearCaratheodorySolFrom (-(α • ContinuousLinearMap.id ℝ ℝ)) f 0 x

lemma isScalarSol_def (α : ℝ) (f x : ℝ → ℝ) :
    IsScalarSol α f x =
      ODE.IsLinearCaratheodorySolFrom (-(α • ContinuousLinearMap.id ℝ ℝ)) f 0 x := rfl

/-- Unit-damping zero-initial-value scalar equation $y'(t) = -y(t) + f(t)$, $y(0) = 0$. -/
def IsScalarUnitSol (f y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ IsScalarSol 1 f y

lemma isScalarUnitSol_def (f y : ℝ → ℝ) :
    IsScalarUnitSol f y = (y 0 = 0 ∧ IsScalarSol 1 f y) := rfl

lemma exp_smul_neg_smul_id_real (α t r : ℝ) :
    NormedSpace.exp (t • (-(α • ContinuousLinearMap.id ℝ ℝ))) r = Real.exp (-α * t) * r := by
  have hpow : ∀ n : ℕ, ((t • (-(α • ContinuousLinearMap.id ℝ ℝ))) ^ n) r =
      (-α * t) ^ n * r := fun n ↦ by
    have heq : t • (-(α • ContinuousLinearMap.id ℝ ℝ)) = (-α * t) • (1 : ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.ext fun x ↦ by simp [smul_eq_mul]; ring
    rw [heq, smul_pow, one_pow]
    simp [smul_eq_mul]
  have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
    (t • (-(α • ContinuousLinearMap.id ℝ ℝ)))).mapL (ContinuousLinearMap.apply ℝ ℝ r)
  have hexp : Real.exp (-α * t) = NormedSpace.exp (-α * t) := by rw [Real.exp_eq_exp_ℝ]
  have h2 := (hexp ▸ NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (-α * t)).mul_right r
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, NormedSpace.expSeries_apply_eq,
    smul_apply, hpow n, smul_eq_mul]
  ring

lemma IsScalarSol.eq_variationOfConstants {α : ℝ} {f x : ℝ → ℝ} (hx : IsScalarSol α f x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-α * t) * x 0 + ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * f s := by
  have hvoc := ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants hx ht
  rw [sub_zero, exp_smul_neg_smul_id_real] at hvoc
  refine hvoc.trans ?_
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ exp_smul_neg_smul_id_real α (t - s) (f s)

lemma IsScalarUnitSol.eq_variationOfConstants {f y : ℝ → ℝ} (hy : IsScalarUnitSol f y)
    {t : ℝ} (ht : 0 ≤ t) :
    y t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s := by
  have h := IsScalarSol.eq_variationOfConstants hy.2 ht
  rw [hy.1, mul_zero, zero_add] at h
  refine h.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  ring_nf

lemma IsScalarSol.exists_eq_variationOfConstants {α : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (ζ : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = ζ ∧ IsScalarSol α f x ∧
      ∀ t ≥ 0, x t = Real.exp (-α * t) * ζ + ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * f s := by
  let f₀ : ℝ → ℝ := fun s ↦ f (max s 0)
  have hf₀ : Continuous f₀ :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let x : ℝ → ℝ := fun t ↦
    Real.exp (-α * t) * ζ + ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * f₀ s
  have hx0 : x 0 = ζ := by simp [x]
  have h_eq : ∀ t ≥ 0, x t =
      Real.exp (-α * t) * ζ + ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * f s := by
    intro t ht
    dsimp only [x]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [f₀, max_eq_left hs.1]
  have hderiv : ∀ t : ℝ, HasDerivAt x (-α * x t + f₀ t) t := by
    intro t
    let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * f₀ s
    have hg : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf₀
    let G : ℝ → ℝ := fun t ↦ ζ + ∫ s in (0 : ℝ)..t, g s
    have hG_deriv : ∀ u : ℝ, HasDerivAt G (g u) u := fun u ↦
      (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add ζ
    have hx_eq : x = fun t ↦ Real.exp (-α * t) * G t := by
      ext t
      have hrw : (fun s ↦ Real.exp (-α * (t - s)) * f₀ s) =
          fun s ↦ Real.exp (-α * t) * g s := by
        ext s; dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      simp only [x, G, hrw, intervalIntegral.integral_const_mul, mul_add]
    rw [hx_eq]
    have de := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-α))
    refine (de.mul (hG_deriv t)).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq, g]
    have hexp : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-α * t) * (-α * 1) * G t + Real.exp (-α * t) * (Real.exp (α * t) * f₀ t)
      _ = -α * (Real.exp (-α * t) * G t) + (Real.exp (-α * t) * Real.exp (α * t)) * f₀ t := by
          ring
      _ = -α * (Real.exp (-α * t) * G t) + f₀ t := by rw [hexp, one_mul]
  refine ⟨x, hx0, ?_, h_eq⟩
  refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_) fun T hT ↦
    intervalIntegrable_of_continuousOn_Ici hf le_rfl hT.le
  refine (hderiv t).congr_deriv ?_
  simp [f₀, max_eq_left ht, smul_eq_mul]

lemma IsScalarSol.hasDerivAt_of_pos {α : ℝ} {f x : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hx : IsScalarSol α f x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (-α * x t + f t) t := by
  let f₀ : ℝ → ℝ := fun s ↦ f (max s 0)
  have hf₀ : Continuous f₀ :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let x₀ : ℝ → ℝ := fun r ↦
    Real.exp (-α * r) * x 0 + ∫ s in (0 : ℝ)..r, Real.exp (-α * (r - s)) * f₀ s
  have hx_eq : x =ᶠ[𝓝 t] x₀ := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [hx.eq_variationOfConstants hr.le]
    dsimp only [x₀]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.le] at hs
    simp [f₀, max_eq_left hs.1]
  have hd : HasDerivAt x₀ (-α * x₀ t + f₀ t) t := by
    let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * f₀ s
    have hg : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf₀
    let G : ℝ → ℝ := fun r ↦ x 0 + ∫ s in (0 : ℝ)..r, g s
    have hG_deriv : HasDerivAt G (g t) t :=
      (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)
    have hx₀_eq : x₀ = fun r ↦ Real.exp (-α * r) * G r := by
      ext r
      have hrw : (fun s ↦ Real.exp (-α * (r - s)) * f₀ s) =
          fun s ↦ Real.exp (-α * r) * g s := by
        ext s; dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      simp only [x₀, G, hrw, intervalIntegral.integral_const_mul, mul_add]
    rw [hx₀_eq]
    have de := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-α))
    refine (de.mul hG_deriv).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq, g]
    have hexp : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-α * t) * (-α * 1) * G t + Real.exp (-α * t) * (Real.exp (α * t) * f₀ t)
      _ = -α * (Real.exp (-α * t) * G t) + (Real.exp (-α * t) * Real.exp (α * t)) * f₀ t := by
          ring
      _ = -α * (Real.exp (-α * t) * G t) + f₀ t := by rw [hexp, one_mul]
  have hx₀t : x₀ t = x t := (hx_eq.eq_of_nhds).symm
  have hf₀t : f₀ t = f t := by simp [f₀, max_eq_left ht.le]
  rw [hx₀t, hf₀t] at hd
  exact hd.congr_of_eventuallyEq hx_eq

lemma IsScalarSol.movingAvg_eq {α : ℝ} {f x : ℝ → ℝ} (hx : IsScalarSol α f x)
    {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    movingAvg f θ t = x t - x (max (t - θ) 0) + α * ∫ s in max (t - θ) 0..t, x s := by
  have ha : 0 ≤ max (t - θ) 0 := le_max_right _ _
  have hat : max (t - θ) 0 ≤ t := max_le (sub_le_self t hθ) ht
  have hx_a := hx.eq_add_intervalIntegral ha
  have hx_t := hx.eq_add_intervalIntegral ht
  have hrhs_0a := hx.intervalIntegrable_rhs ha
  have hrhs_at : IntervalIntegrable (fun s ↦ (-(α • ContinuousLinearMap.id ℝ ℝ)) (x s) + f s)
      volume (max (t - θ) 0) t :=
    (hx.intervalIntegrable_rhs ht).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le ha hat) right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hrhs_0a hrhs_at
  have hsub : x t - x (max (t - θ) 0) =
      ∫ s in max (t - θ) 0..t, ((-(α • ContinuousLinearMap.id ℝ ℝ)) (x s) + f s) := by
    rw [hx_t, hx_a, ← hsplit]; ring
  have hAx_int : IntervalIntegrable (fun s ↦ -(α * x s)) volume (max (t - θ) 0) t :=
    ((continuousOn_const.mul (hx.continuousOn.mono fun _ (h : _ ∈ uIcc _ _) ↦
      ha.trans (uIcc_of_le hat ▸ h).1)).neg).intervalIntegrable
  have hf_int : IntervalIntegrable f volume (max (t - θ) 0) t :=
    (hx.intervalIntegrable ht).mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ha hat) right_mem_uIcc)
  have hfun : (fun s ↦ (-(α • ContinuousLinearMap.id ℝ ℝ)) (x s) + f s) =
      fun s ↦ -(α * x s) + f s := by ext s; simp [smul_eq_mul]
  rw [hfun, intervalIntegral.integral_add hAx_int hf_int, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hsub
  rw [movingAvg_def]
  linarith

lemma IsScalarUnitSol.movingAvg_eq {f y : ℝ → ℝ} (hy : IsScalarUnitSol f y)
    {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    movingAvg f θ t = y t - y (max (t - θ) 0) + ∫ s in max (t - θ) 0..t, y s := by
  simpa only [one_mul] using IsScalarSol.movingAvg_eq hy.2 hθ ht

/-! ### 3. Lemma `lemma.yintermsofftheta`: Moving-Average Decomposition -/

/-- Auxiliary continuous extension of $f$ to $\mathbb{R}$ agreeing with $f$ on $[0, \infty)$. -/
private noncomputable def zeroExt {E : Type*} (f : ℝ → E) (t : ℝ) : E :=
  f (max t 0)

private lemma continuous_zeroExt {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) : Continuous (zeroExt f) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private lemma eq_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ x : ℝ, HasDerivAt g 0 x)
    (a b : ℝ) : g a = g b := by
  have hbound := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun x _ ↦ (hg x).hasDerivWithinAt) (fun _ _ ↦ by simp) (mem_univ b) (mem_univ a)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

/-- Moving-average remainder integral identity for $t \in [0, \Delta]$:
$I(t) = \int_0^t f(s)\,ds - \Delta^{-1} \int_0^t \int_0^s f(u)\,du\,ds
  = f_\Delta(t) - \Delta^{-1} \int_0^t f_\Delta(s)\,ds$. -/
theorem decomposition_I_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {Δ t : ℝ}
    (hΔ : 0 < Δ) (ht0 : 0 ≤ t) (htΔ : t ≤ Δ) :
    let δ : ℝ → ℝ := fun s ↦ f s - movingAvg f Δ s / Δ
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, δ s
    I t = (∫ s in (0 : ℝ)..t, f s) - Δ⁻¹ * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, f u ∧
      I t = movingAvg f Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s := by
  intro δ I
  have hf_int : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici hf le_rfl ht0
  have havg_cont : ContinuousOn (fun s ↦ movingAvg f Δ s) (Ici 0) :=
    continuousOn_movingAvg_right hf hΔ.le
  have havg_int : IntervalIntegrable (fun s ↦ movingAvg f Δ s) volume 0 t :=
    (havg_cont.mono fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht0 ▸ h).1).intervalIntegrable
  have hsub : I t = (∫ s in (0 : ℝ)..t, f s) - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s := by
    have hrw : (fun s ↦ movingAvg f Δ s / Δ) = fun s ↦ Δ⁻¹ * movingAvg f Δ s := by
      ext s; ring
    dsimp only [I, δ]
    rw [intervalIntegral.integral_sub hf_int (havg_int.div_const Δ), hrw,
      intervalIntegral.integral_const_mul]
  have hcongr1 : movingAvg f Δ t = ∫ s in (0 : ℝ)..t, f s := movingAvg_eq_zero_left f htΔ
  have hcongr2 : ∫ s in (0 : ℝ)..t, movingAvg f Δ s =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, f u := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht0] at hs
    exact movingAvg_eq_zero_left f (hs.2.trans htΔ)
  exact ⟨hsub.trans (by rw [hcongr2]), hsub.trans (by rw [hcongr1])⟩

/-- Moving-average remainder integral identity for $t \ge \Delta$:
$I(t) = \Delta^{-1} \int_0^\Delta f_\theta(t)\,d\theta$. -/
theorem decomposition_I_ge {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {Δ t : ℝ}
    (hΔ : 0 < Δ) (htΔ : Δ ≤ t) :
    let δ : ℝ → ℝ := fun s ↦ f s - movingAvg f Δ s / Δ
    (∫ s in (0 : ℝ)..t, δ s) = Δ⁻¹ * ∫ θ in (0 : ℝ)..Δ, movingAvg f θ t := by
  intro δ
  let f₀ : ℝ → ℝ := zeroExt f
  have hf₀ : Continuous f₀ := continuous_zeroExt hf
  have hsf₀ : Continuous fun s ↦ s * f₀ s := continuous_id.mul hf₀
  have ht0 : 0 ≤ t := hΔ.le.trans htΔ
  have h_at_Δ : (∫ s in (0 : ℝ)..Δ, δ s) = Δ⁻¹ * ∫ s in (0 : ℝ)..Δ, s * f₀ s := by
    have h1 := (decomposition_I_le hf hΔ hΔ.le le_rfl).1
    dsimp only at h1
    rw [h1]
    have hdiff_rhs : ∀ x : ℝ, HasDerivAt
        (fun x ↦ x * (∫ s in (0 : ℝ)..x, f₀ s) - ∫ s in (0 : ℝ)..x, s * f₀ s)
        (∫ s in (0 : ℝ)..x, f₀ s) x := by
      intro x
      have d1 := (hasDerivAt_id x).mul (hf₀.integral_hasStrictDerivAt 0 x).hasDerivAt
      have d2 := (hsf₀.integral_hasStrictDerivAt 0 x).hasDerivAt
      refine (d1.fun_sub d2).congr_deriv ?_
      simp [id_eq]
    have heq_fubini : Δ * (∫ s in (0 : ℝ)..Δ, f₀ s) - ∫ s in (0 : ℝ)..Δ, ∫ u in (0 : ℝ)..s, f₀ u =
        ∫ s in (0 : ℝ)..Δ, s * f₀ s := by
      have hG : ∀ x : ℝ, HasDerivAt
          (fun x ↦ (∫ s in (0 : ℝ)..x, ∫ u in (0 : ℝ)..s, f₀ u) -
            (x * (∫ s in (0 : ℝ)..x, f₀ s) - ∫ s in (0 : ℝ)..x, s * f₀ s)) 0 x := fun x ↦ by
        have hprim_cont : Continuous fun s ↦ ∫ u in (0 : ℝ)..s, f₀ u :=
          continuous_iff_continuousAt.mpr fun s ↦
            (hf₀.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
        have d1 := (hprim_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
        have d2 := hdiff_rhs x
        simpa [sub_self] using d1.fun_sub d2
      have hc := eq_of_hasDerivAt_zero hG Δ 0
      simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at hc
      linarith
    have hc1 : ∫ s in (0 : ℝ)..Δ, f s = ∫ s in (0 : ℝ)..Δ, f₀ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hΔ.le] at hs; simp [f₀, zeroExt, max_eq_left hs.1]
    have hc2 : ∫ s in (0 : ℝ)..Δ, ∫ u in (0 : ℝ)..s, f u =
        ∫ s in (0 : ℝ)..Δ, ∫ u in (0 : ℝ)..s, f₀ u :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hΔ.le] at hs
        exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hs.1] at hu; simp [f₀, zeroExt, max_eq_left hu.1]
    rw [hc1, hc2]
    have hstep : Δ * ((∫ s in (0 : ℝ)..Δ, f₀ s) -
        Δ⁻¹ * ∫ s in (0 : ℝ)..Δ, ∫ u in (0 : ℝ)..s, f₀ u) =
        ∫ s in (0 : ℝ)..Δ, s * f₀ s := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul]; exact heq_fubini
    rw [← hstep, ← mul_assoc, inv_mul_cancel₀ hΔ.ne', one_mul]
  have h_avg_Δ : (∫ θ in (0 : ℝ)..Δ, movingAvg f θ t) =
      ∫ s in (t - Δ)..t, (s - (t - Δ)) * f₀ s := by
    let A : ℝ → ℝ := fun a ↦ ∫ θ in (0 : ℝ)..a, ∫ s in (t - θ)..t, f₀ s
    let B : ℝ → ℝ := fun a ↦ ∫ s in (t - a)..t, (s - (t - a)) * f₀ s
    have hcont_θ : Continuous fun θ ↦ ∫ s in (t - θ)..t, f₀ s := by
      have hp : Continuous fun u ↦ ∫ s in (0 : ℝ)..u, f₀ s :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hf₀.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
      have heq : (fun θ ↦ ∫ s in (t - θ)..t, f₀ s) =
          fun θ ↦ (∫ s in (0 : ℝ)..t, f₀ s) - ∫ s in (0 : ℝ)..(t - θ), f₀ s := by
        ext θ
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf₀.intervalIntegrable 0 (t - θ)) (hf₀.intervalIntegrable (t - θ) t)]
        ring
      rw [heq]
      exact continuous_const.sub (hp.comp (continuous_const.sub continuous_id))
    have hdA : ∀ a : ℝ, HasDerivAt A (∫ s in (t - a)..t, f₀ s) a := fun a ↦
      (hcont_θ.integral_hasStrictDerivAt 0 a).hasDerivAt
    have hdB : ∀ a : ℝ, HasDerivAt B (∫ s in (t - a)..t, f₀ s) a := by
      intro a
      have hB_eq : B = fun x ↦
          (x - t) * (∫ s in (t - x)..t, f₀ s) + ∫ s in (t - x)..t, s * f₀ s := by
        ext x
        have h1 := hf₀.intervalIntegrable (μ := volume) (t - x) t
        have h2 := hsf₀.intervalIntegrable (μ := volume) (t - x) t
        have heq : (fun s ↦ (s - (t - x)) * f₀ s) = fun s ↦ s * f₀ s + (x - t) * f₀ s := by
          ext s; ring
        dsimp only [B]
        rw [heq, intervalIntegral.integral_add h2 (h1.const_mul (x - t)),
          intervalIntegral.integral_const_mul]
        ring
      rw [hB_eq]
      have hd_int : HasDerivAt (fun x ↦ ∫ s in (t - x)..t, f₀ s) (f₀ (t - a)) a := by
        have hp : ∀ u, HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, f₀ s) (f₀ u) u := fun u ↦
          (hf₀.integral_hasStrictDerivAt 0 u).hasDerivAt
        have heq : (fun x ↦ ∫ s in (t - x)..t, f₀ s) =
            fun x ↦ (∫ s in (0 : ℝ)..t, f₀ s) - ∫ s in (0 : ℝ)..(t - x), f₀ s := by
          ext x
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf₀.intervalIntegrable 0 (t - x)) (hf₀.intervalIntegrable (t - x) t)]
          ring
        rw [heq]
        have dc := (hp (t - a)).comp a ((hasDerivAt_const a t).fun_sub (hasDerivAt_id a))
        refine ((hasDerivAt_const a _).fun_sub dc).congr_deriv ?_
        ring
      have hd_s : HasDerivAt (fun x ↦ ∫ s in (t - x)..t, s * f₀ s) ((t - a) * f₀ (t - a)) a := by
        have hp : ∀ u, HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, s * f₀ s) (u * f₀ u) u := fun u ↦
          (hsf₀.integral_hasStrictDerivAt 0 u).hasDerivAt
        have heq : (fun x ↦ ∫ s in (t - x)..t, s * f₀ s) =
            fun x ↦ (∫ s in (0 : ℝ)..t, s * f₀ s) - ∫ s in (0 : ℝ)..(t - x), s * f₀ s := by
          ext x
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hsf₀.intervalIntegrable 0 (t - x)) (hsf₀.intervalIntegrable (t - x) t)]
          ring
        rw [heq]
        have dc := (hp (t - a)).comp a ((hasDerivAt_const a t).fun_sub (hasDerivAt_id a))
        refine ((hasDerivAt_const a _).fun_sub dc).congr_deriv ?_
        ring
      have hd_lin : HasDerivAt (fun x : ℝ ↦ x - t) 1 a := (hasDerivAt_id a).sub_const t
      refine ((hd_lin.fun_mul hd_int).fun_add hd_s).congr_deriv ?_
      ring
    have hab : A Δ = B Δ := by
      have hc := eq_of_hasDerivAt_zero (fun a ↦ by simpa using (hdA a).fun_sub (hdB a)) Δ 0
      simp only [A, B, sub_zero, intervalIntegral.integral_same] at hc
      linarith
    have hcA : ∫ θ in (0 : ℝ)..Δ, movingAvg f θ t = A Δ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le hΔ.le] at hθ
        rw [movingAvg_eq_sub f (hθ.2.trans htΔ)]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by linarith [hθ.1])] at hs
          simp [f₀, zeroExt, max_eq_left (by linarith [hθ.2, htΔ, hs.1] : 0 ≤ s)]
    exact hcA.trans hab
  let L : ℝ → ℝ := fun r ↦
    (∫ s in (0 : ℝ)..Δ, δ s) + ∫ s in Δ..r, (f₀ s - (∫ u in (s - Δ)..s, f₀ u) / Δ)
  let R : ℝ → ℝ := fun r ↦ Δ⁻¹ * ∫ s in (r - Δ)..r, (s - (r - Δ)) * f₀ s
  have hcont_avg : Continuous fun s ↦ ∫ u in (s - Δ)..s, f₀ u := by
    have hp : Continuous fun u ↦ ∫ v in (0 : ℝ)..u, f₀ v :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hf₀.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    have heq : (fun s ↦ ∫ u in (s - Δ)..s, f₀ u) =
        fun s ↦ (∫ v in (0 : ℝ)..s, f₀ v) - ∫ v in (0 : ℝ)..(s - Δ), f₀ v := by
      ext s
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf₀.intervalIntegrable 0 (s - Δ)) (hf₀.intervalIntegrable (s - Δ) s)]
      ring
    rw [heq]
    exact hp.sub (hp.comp (continuous_id.sub continuous_const))
  have hdL : ∀ r : ℝ, HasDerivAt L (f₀ r - (∫ u in (r - Δ)..r, f₀ u) / Δ) r := fun r ↦
    ((hf₀.sub (hcont_avg.div_const Δ)).integral_hasStrictDerivAt Δ r).hasDerivAt.const_add _
  have hdR : ∀ r : ℝ, HasDerivAt R (f₀ r - (∫ u in (r - Δ)..r, f₀ u) / Δ) r := by
    intro r
    have hR_eq : R = fun x ↦
        Δ⁻¹ * ((∫ s in (x - Δ)..x, s * f₀ s) - (x - Δ) * (∫ s in (x - Δ)..x, f₀ s)) := by
      ext x
      have h1 := hsf₀.intervalIntegrable (μ := volume) (x - Δ) x
      have h2 := hf₀.intervalIntegrable (μ := volume) (x - Δ) x
      have heq : (fun s ↦ (s - (x - Δ)) * f₀ s) = fun s ↦ s * f₀ s - (x - Δ) * f₀ s := by
        ext s; ring
      dsimp only [R]
      rw [heq, intervalIntegral.integral_sub h1 (h2.const_mul (x - Δ)),
        intervalIntegral.integral_const_mul]
    rw [hR_eq]
    have hd_sf : HasDerivAt (fun x ↦ ∫ s in (x - Δ)..x, s * f₀ s)
        (r * f₀ r - (r - Δ) * f₀ (r - Δ)) r := by
      have hp : ∀ u, HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, s * f₀ s) (u * f₀ u) u := fun u ↦
        (hsf₀.integral_hasStrictDerivAt 0 u).hasDerivAt
      have heq : (fun x ↦ ∫ s in (x - Δ)..x, s * f₀ s) =
          fun x ↦ (∫ s in (0 : ℝ)..x, s * f₀ s) - ∫ s in (0 : ℝ)..(x - Δ), s * f₀ s := by
        ext x
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hsf₀.intervalIntegrable 0 (x - Δ)) (hsf₀.intervalIntegrable (x - Δ) x)]
        ring
      rw [heq]
      have d1 := hp r
      have d2 := (hp (r - Δ)).comp r ((hasDerivAt_id r).sub_const Δ)
      exact (d1.fun_sub d2).congr_deriv (by simp)
    have hd_f : HasDerivAt (fun x ↦ ∫ s in (x - Δ)..x, f₀ s) (f₀ r - f₀ (r - Δ)) r := by
      have hp : ∀ u, HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, f₀ s) (f₀ u) u := fun u ↦
        (hf₀.integral_hasStrictDerivAt 0 u).hasDerivAt
      have heq : (fun x ↦ ∫ s in (x - Δ)..x, f₀ s) =
          fun x ↦ (∫ s in (0 : ℝ)..x, f₀ s) - ∫ s in (0 : ℝ)..(x - Δ), f₀ s := by
        ext x
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf₀.intervalIntegrable 0 (x - Δ)) (hf₀.intervalIntegrable (x - Δ) x)]
        ring
      rw [heq]
      have d1 := hp r
      have d2 := (hp (r - Δ)).comp r ((hasDerivAt_id r).sub_const Δ)
      exact (d1.fun_sub d2).congr_deriv (by simp)
    have dlin : HasDerivAt (fun x : ℝ ↦ x - Δ) 1 r := (hasDerivAt_id r).sub_const Δ
    refine ((hd_sf.fun_sub (dlin.fun_mul hd_f)).const_mul Δ⁻¹).congr_deriv ?_
    calc Δ⁻¹ * (r * f₀ r - (r - Δ) * f₀ (r - Δ) -
          (1 * (∫ s in (r - Δ)..r, f₀ s) + (r - Δ) * (f₀ r - f₀ (r - Δ))))
      _ = Δ⁻¹ * (Δ * f₀ r - ∫ s in (r - Δ)..r, f₀ s) := by ring
      _ = f₀ r - (∫ s in (r - Δ)..r, f₀ s) / Δ := by field_simp [hΔ.ne']
  have hLR : L t - R t = L Δ - R Δ :=
    eq_of_hasDerivAt_zero (fun r ↦ by simpa using (hdL r).fun_sub (hdR r)) t Δ
  have hLΔ : L Δ = R Δ := by
    simp only [L, R, intervalIntegral.integral_same, add_zero, sub_self, sub_zero]
    exact h_at_Δ
  have hLt_eq : L t = ∫ s in (0 : ℝ)..t, δ s := by
    have hδ_cont : ContinuousOn δ (Ici 0) :=
      hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ)
    have h1 : IntervalIntegrable δ volume 0 Δ :=
      intervalIntegrable_of_continuousOn_Ici hδ_cont le_rfl hΔ.le
    have h2 : IntervalIntegrable δ volume Δ t :=
      intervalIntegrable_of_continuousOn_Ici hδ_cont hΔ.le ht0
    have hcongr : ∫ s in Δ..t, (f₀ s - (∫ u in (s - Δ)..s, f₀ u) / Δ) = ∫ s in Δ..t, δ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le htΔ] at hs
      have hs0 : 0 ≤ s := hΔ.le.trans hs.1
      have hf₀s : f₀ s = f s := by simp [f₀, zeroExt, max_eq_left hs0]
      have havg_s : (∫ u in (s - Δ)..s, f₀ u) = movingAvg f Δ s := by
        rw [movingAvg_eq_sub f hs.1]
        exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le (by linarith [hs.1])] at hu
          simp [f₀, zeroExt, max_eq_left (by linarith [hs.1, hu.1] : 0 ≤ u)]
      simp [δ, hf₀s, havg_s]
    dsimp only [L]
    rw [hcongr, intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [← hLt_eq, h_avg_Δ]
  dsimp only [R] at hLR hLΔ ⊢
  linarith

/-- Moving-average decomposition identity for solutions of $y'(t) = -y(t) + f(t)$ (general initial
condition $y(0)$, specializing when $y(0) = 0$):
$y(t) = y(0) e^{-t} + \Delta^{-1} \int_0^t e^{-(t - s)} f_\Delta(s)\,ds + I(t) -
  \int_0^t e^{-(t - s)} I(s)\,ds$. -/
theorem decomposition_y_rep_ave_general {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarSol 1 f y) {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (f s - movingAvg f Δ s / Δ)
    y t = y 0 * Real.exp (-t) +
      Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s := by
  intro I
  let δ : ℝ → ℝ := fun s ↦ f s - movingAvg f Δ s / Δ
  let δ₀ : ℝ → ℝ := zeroExt δ
  have hδ_cont : ContinuousOn δ (Ici 0) :=
    hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ)
  have hδ₀ : Continuous δ₀ := continuous_zeroExt hδ_cont
  let I₀ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, δ₀ u
  have hI₀_eq : ∀ s ∈ uIcc (0 : ℝ) t, I₀ s = I s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    simp [δ₀, zeroExt, δ, max_eq_left hu.1]
  have hI₀_deriv : ∀ s : ℝ, HasDerivAt I₀ (δ₀ s) s := fun s ↦
    (hδ₀.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hprod_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ Real.exp r * I₀ r) (Real.exp s * I₀ s + Real.exp s * δ₀ s) s := by
    intro s _
    exact ((Real.hasDerivAt_exp s).mul (hI₀_deriv s)).congr_deriv (by ring)
  have hprod_cont : Continuous fun s ↦ Real.exp s * I₀ s + Real.exp s * δ₀ s := by
    have hI₀_cont : Continuous I₀ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hI₀_deriv s).continuousAt
    exact (Real.continuous_exp.mul hI₀_cont).add (Real.continuous_exp.mul hδ₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    (hprod_cont.intervalIntegrable 0 t)
  simp only [Real.exp_zero, intervalIntegral.integral_same, mul_zero, sub_zero, I₀] at hftc
  have hI₀_int : IntervalIntegrable (fun s ↦ Real.exp s * I₀ s) volume 0 t :=
    (Real.continuous_exp.mul (continuous_iff_continuousAt.mpr fun s ↦
      (hI₀_deriv s).continuousAt)).intervalIntegrable 0 t
  have hδ₀_int : IntervalIntegrable (fun s ↦ Real.exp s * δ₀ s) volume 0 t :=
    (Real.continuous_exp.mul hδ₀).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hI₀_int hδ₀_int] at hftc
  have hc1 : ∫ s in (0 : ℝ)..t, Real.exp s * I₀ s = ∫ s in (0 : ℝ)..t, Real.exp s * I s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hI₀_eq s hs]
  have hc2 : ∫ s in (0 : ℝ)..t, Real.exp s * δ₀ s = ∫ s in (0 : ℝ)..t, Real.exp s * δ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp [δ₀, zeroExt, δ, max_eq_left hs.1]
  rw [hc1, hc2] at hftc
  have hδ_mul : ∫ s in (0 : ℝ)..t, Real.exp s * δ s =
      (∫ s in (0 : ℝ)..t, Real.exp s * f s) -
        Δ⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp s * movingAvg f Δ s := by
    have h1 : IntervalIntegrable (fun s ↦ Real.exp s * f s) volume 0 t :=
      ((Real.continuous_exp.continuousOn.mul hf).mono fun _ (h : _ ∈ uIcc 0 t) ↦
        (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ Real.exp s * movingAvg f Δ s / Δ) volume 0 t :=
      (((Real.continuous_exp.continuousOn.mul (continuousOn_movingAvg_right hf hΔ.le)).div_const
        Δ).mono fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have hfun : (fun s ↦ Real.exp s * δ s) =
        fun s ↦ Real.exp s * f s - Real.exp s * movingAvg f Δ s / Δ := by
      ext s; dsimp only [δ]; ring
    have hrw : (fun s ↦ Real.exp s * movingAvg f Δ s / Δ) =
        fun s ↦ Δ⁻¹ * (Real.exp s * movingAvg f Δ s) := by ext s; ring
    rw [hfun, intervalIntegral.integral_sub h1 h2, hrw, intervalIntegral.integral_const_mul]
  rw [hδ_mul] at hftc
  have hI₀t : ∫ u in (0 : ℝ)..t, δ₀ u = I t := hI₀_eq t (right_mem_uIcc)
  rw [hI₀t] at hftc
  have hy_eq := hy.eq_variationOfConstants ht
  have hexp_mul_y : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * f s =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_mul_fΔ : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * movingAvg f Δ s =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_mul_I : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * I s =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmul := congrArg (fun v ↦ Real.exp (-t) * v) hftc
  have hexp_inv : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_add, mul_sub] at hmul
  rw [← mul_assoc (Real.exp (-t)) (Real.exp t), hexp_inv, one_mul, hexp_mul_I, hexp_mul_y,
    mul_left_comm (Real.exp (-t)) Δ⁻¹, hexp_mul_fΔ] at hmul
  have hsol : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s =
      Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
        I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s := by
    have h1 := sub_eq_iff_eq_add.mp (eq_sub_of_add_eq' hmul)
    rw [h1]; ring
  calc y t = Real.exp (-1 * t) * y 0 + ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * f s := hy_eq
    _ = y 0 * Real.exp (-t) + ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s := by
        simp only [neg_one_mul, mul_comm (Real.exp (-t)) (y 0)]
    _ = y 0 * Real.exp (-t) +
          Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
          I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s := by
        rw [hsol]; ring

/-- Moving-average decomposition identity for unit-damping solutions with $y(0) = 0$:
$y(t) = \Delta^{-1} \int_0^t e^{-(t - s)} f_\Delta(s)\,ds + I(t)
  - \int_0^t e^{-(t - s)} I(s)\,ds$. -/
theorem decomposition_y_rep_ave {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (f s - movingAvg f Δ s / Δ)
    y t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s := by
  have h := decomposition_y_rep_ave_general hf hy.2 hΔ ht
  simpa [hy.1] using h

end Papers.arxiv_2410_16421
