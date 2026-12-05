module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_00458.Defs
public import TauCeti.Analysis.Convex.SchauderFixedPoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Section 3.2: Existence and Uniqueness of Positive Steady States

Formalizes Section 3.2 (`\eqref{steadyEqua}`, `\eqref{eqn:G}`--`\eqref{eqn:I_0}`, Lemma 3.2
`\label{lem:existstate}`, Lemma 3.3 `\label{lem:steadyuniq}`) and Appendices A.2--A.3 of Hu, Yang,
Johnson, and Li (`arXiv:2406.00458v1`):

* `IsSteadyStateBVP`: classical steady-state BVP (`\eqref{steadyEqua}`) on `[0, L]`.
* `steadyBoundaryI0`, `steadyIntegralI`, `steadyBoundaryG0`, `steadyIntegralOp`: repaired
  integrating-factor boundary values and fixed-point operators (`\eqref{eqn:I}`--`\eqref{eqn:I_0}`),
  with two-way BVP equivalence (`fixedPt_steadyIntegralOp_isSteadyStateBVP`,
  `isSteadyStateBVP_fixedPt`).
* `source_G0_formula_counterexample`, `source_I0_formula_counterexample`: counterexample witnesses
  for the printed denominators in `\eqref{eqn:G_0}` and `\eqref{eqn:I_0}`.
* `exists_positive_steadyState`: Lemma 3.2, existence of a positive
  steady state via `BoundedContinuousFunction.arzela_ascoli` and
  `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.
* `steadyContractionConst`, `unique_positive_steadyState_of_small_L`: Lemma 3.3, uniqueness for
  `L ≤ 1` and `L * steadyContractionConst p σMax < 1`.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Clamping extension and classical steady-state BVP -/

/-- Canonical continuous extension of `φ : Domain L → ℝ` to `ℝ` via projection onto `[0, L]`. -/
@[expose] noncomputable def extendDom (L : ℝ) (hL : 0 ≤ L) (φ : Domain L → ℝ) (x : ℝ) : ℝ :=
  φ (Set.projIcc 0 L hL x)

lemma extendDom_def (L : ℝ) (hL : 0 ≤ L) (φ : Domain L → ℝ) (x : ℝ) :
    extendDom L hL φ x = φ (Set.projIcc 0 L hL x) := rfl

private lemma continuous_extendDom {L : ℝ} (hL : 0 ≤ L) {φ : Domain L → ℝ} (hφ : Continuous φ) :
    Continuous (extendDom L hL φ) := hφ.comp continuous_projIcc

private lemma extendDom_of_mem {L : ℝ} (hL : 0 ≤ L) (φ : Domain L → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 L) : extendDom L hL φ x = φ ⟨x, hx⟩ := by
  simp [extendDom, Set.projIcc_of_mem hL hx]

private lemma sigmaMax_nonneg {L σMax : ℝ} (hL : 0 ≤ L) {σx : Domain L → ℝ}
    (h0 : ∀ y, 0 ≤ σx y) (hm : ∀ y, σx y ≤ σMax) : 0 ≤ σMax :=
  (h0 ⟨0, left_mem_Icc.mpr hL⟩).trans (hm ⟨0, left_mem_Icc.mpr hL⟩)

private lemma continuous_exp_neg_sub (d y : ℝ) : Continuous fun τ ↦ Real.exp (-d * (y - τ)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))

private lemma integral_pos_of_pos {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : Continuous f)
    (hpos : ∀ x, 0 < f x) : 0 < ∫ x in a..b, f x :=
  integral_pos hab hf.continuousOn (fun x _ ↦ (hpos x).le)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos _⟩

private lemma constOn_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) x) {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x = f 0 := by
  have hle := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) (left_mem_Icc.mpr hL) hx
  simpa [Real.norm_eq_abs, sub_eq_zero] using hle

private lemma boundary_ratio_id {S E α : ℝ} (hne : α - E ≠ 0) :
    (S / (α - E)) * E + S = α * (S / (α - E)) := by
  field_simp [hne]; ring

private lemma integral_exp_sub_eq {g f : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    (∫ τ in (0 : ℝ)..x, Real.exp (-∫ s in τ..x, g s) * f τ) =
      Real.exp (-∫ s in (0 : ℝ)..x, g s) *
        ∫ τ in (0 : ℝ)..x, Real.exp (∫ s in (0 : ℝ)..τ, g s) * f τ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 τ) (hg.intervalIntegrable (μ := volume) τ x)
  have hsub : (∫ s in τ..x, g s) = (∫ s in (0 : ℝ)..x, g s) - ∫ s in (0 : ℝ)..τ, g s := by
    linarith
  have hexp : Real.exp (-(∫ s in τ..x, g s)) =
      Real.exp (-∫ s in (0 : ℝ)..x, g s) * Real.exp (∫ s in (0 : ℝ)..τ, g s) := by
    rw [hsub, ← Real.exp_add]; congr 1; ring
  rw [hexp, mul_assoc]

/-- Classical steady-state boundary value problem (`\eqref{steadyEqua}`) on `[0, L]`:
`G' = G_in - a G I`, `I' = σ(x) G² / (b² + G²) - d_i I`, `G(L) = α₁ G(0)`, and
`I(L) = α₂ I(0)`. -/
@[expose] def IsSteadyStateBVP (p : Params) (σx G I : Domain p.L → ℝ) : Prop :=
  Continuous G ∧ Continuous I ∧
  (∀ x ∈ Icc (0 : ℝ) p.L, HasDerivWithinAt (extendDom p.L p.hL.le G)
    (p.gIn - p.a * extendDom p.L p.hL.le G x * extendDom p.L p.hL.le I x) (Icc 0 p.L) x) ∧
  (∀ x ∈ Icc (0 : ℝ) p.L, HasDerivWithinAt (extendDom p.L p.hL.le I)
    (extendDom p.L p.hL.le σx x * (extendDom p.L p.hL.le G x) ^ 2 /
      (p.b ^ 2 + (extendDom p.L p.hL.le G x) ^ 2) - p.dI * extendDom p.L p.hL.le I x)
    (Icc 0 p.L) x) ∧
  G ⟨p.L, right_mem_Icc.mpr p.hL.le⟩ = p.α₁ * G ⟨0, left_mem_Icc.mpr p.hL.le⟩ ∧
  I ⟨p.L, right_mem_Icc.mpr p.hL.le⟩ = p.α₂ * I ⟨0, left_mem_Icc.mpr p.hL.le⟩

lemma isSteadyStateBVP_def (p : Params) (σx G I : Domain p.L → ℝ) :
    IsSteadyStateBVP p σx G I = (Continuous G ∧ Continuous I ∧
      (∀ x ∈ Icc (0 : ℝ) p.L, HasDerivWithinAt (extendDom p.L p.hL.le G)
        (p.gIn - p.a * extendDom p.L p.hL.le G x * extendDom p.L p.hL.le I x) (Icc 0 p.L) x) ∧
      (∀ x ∈ Icc (0 : ℝ) p.L, HasDerivWithinAt (extendDom p.L p.hL.le I)
        (extendDom p.L p.hL.le σx x * (extendDom p.L p.hL.le G x) ^ 2 /
          (p.b ^ 2 + (extendDom p.L p.hL.le G x) ^ 2) - p.dI * extendDom p.L p.hL.le I x)
        (Icc 0 p.L) x) ∧
      G ⟨p.L, right_mem_Icc.mpr p.hL.le⟩ = p.α₁ * G ⟨0, left_mem_Icc.mpr p.hL.le⟩ ∧
      I ⟨p.L, right_mem_Icc.mpr p.hL.le⟩ = p.α₂ * I ⟨0, left_mem_Icc.mpr p.hL.le⟩) := rfl

/-! ### Repaired integral operators for insulin and glucose -/

/-- Spatially varying Hill-type insulin secretion term `σ(τ) G(τ)² / (b² + G(τ)²)` extended
continuously to `τ ∈ ℝ`. -/
noncomputable def secretionTerm (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (τ : ℝ) : ℝ :=
  extendDom p.L p.hL.le σx τ * (extendDom p.L p.hL.le G τ) ^ 2 /
    (p.b ^ 2 + (extendDom p.L p.hL.le G τ) ^ 2)

private lemma continuous_secretionTerm (p : Params) {σx : Domain p.L → ℝ} (hσ : Continuous σx)
    (G : SpaceX p.L) : Continuous (secretionTerm p σx G) :=
  ((continuous_extendDom p.hL.le hσ).mul ((continuous_extendDom p.hL.le G.continuous).pow 2)).div
    (continuous_const.add ((continuous_extendDom p.hL.le G.continuous).pow 2))
    fun _ ↦ (denom_hill_pos p _).ne'

private lemma secretionTerm_nonneg (p : Params) {σx : Domain p.L → ℝ} (hσ : ∀ y, 0 ≤ σx y)
    (G : SpaceX p.L) (τ : ℝ) : 0 ≤ secretionTerm p σx G τ :=
  div_nonneg (mul_nonneg (hσ _) (sq_nonneg _)) (denom_hill_pos p _).le

private lemma secretionTerm_pos (p : Params) {σx : Domain p.L → ℝ} (hσ : ∀ y, 0 < σx y)
    {G : SpaceX p.L} (hG : ∀ y, 0 < G y) (τ : ℝ) : 0 < secretionTerm p σx G τ :=
  div_pos (mul_pos (hσ _) (sq_pos_of_pos (hG _))) (denom_hill_pos p _)

private lemma secretionTerm_le (p : Params) {σx : Domain p.L → ℝ} {σMax : ℝ}
    (hσ_nn : ∀ y, 0 ≤ σx y) (hσ_max : ∀ y, σx y ≤ σMax) (G : SpaceX p.L) (τ : ℝ) :
    secretionTerm p σx G τ ≤ σMax := by
  unfold secretionTerm; rw [div_le_iff₀ (denom_hill_pos p _)]
  exact mul_le_mul (hσ_max _) (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    (sigmaMax_nonneg p.hL.le hσ_nn hσ_max)

private lemma abs_secretionTerm_sub_le (p : Params) {σx : Domain p.L → ℝ} {σMax : ℝ}
    (hσ_nn : ∀ y, 0 ≤ σx y) (hσ_max : ∀ y, σx y ≤ σMax) (G₁ G₂ : SpaceX p.L) (τ : ℝ) :
    |secretionTerm p σx G₁ τ - secretionTerm p σx G₂ τ| ≤ (σMax / p.b) * ‖G₁ - G₂‖ := by
  set g₁ := extendDom p.L p.hL.le G₁ τ
  set g₂ := extendDom p.L p.hL.le G₂ τ
  have hmul : |hillSecretion p g₁ - hillSecretion p g₂| =
      p.σ * |g₁ ^ 2 / (p.b ^ 2 + g₁ ^ 2) - g₂ ^ 2 / (p.b ^ 2 + g₂ ^ 2)| := by
    simp only [hillSecretion_def]; rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul,
      abs_of_pos p.hσ]
  have hlip := abs_hillSecretion_sub_le p g₁ g₂; rw [hmul] at hlip
  have hg_diff : |g₁ - g₂| ≤ ‖G₁ - G₂‖ := by
    simpa [g₁, g₂, extendDom, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (G₁ - G₂) (Set.projIcc 0 p.L p.hL.le τ)
  have hhill : |g₁ ^ 2 / (p.b ^ 2 + g₁ ^ 2) - g₂ ^ 2 / (p.b ^ 2 + g₂ ^ 2)| ≤
      (1 / p.b) * ‖G₁ - G₂‖ := by
    refine le_of_mul_le_mul_left ?_ p.hσ
    calc p.σ * |g₁ ^ 2 / (p.b ^ 2 + g₁ ^ 2) - g₂ ^ 2 / (p.b ^ 2 + g₂ ^ 2)|
        ≤ (p.σ / p.b) * |g₁ - g₂| := hlip
      _ ≤ (p.σ / p.b) * ‖G₁ - G₂‖ := mul_le_mul_of_nonneg_left hg_diff (div_nonneg p.hσ.le p.hb.le)
      _ = p.σ * ((1 / p.b) * ‖G₁ - G₂‖) := by ring
  have hfact : secretionTerm p σx G₁ τ - secretionTerm p σx G₂ τ =
      extendDom p.L p.hL.le σx τ *
        (g₁ ^ 2 / (p.b ^ 2 + g₁ ^ 2) - g₂ ^ 2 / (p.b ^ 2 + g₂ ^ 2)) := by
    simp only [secretionTerm, g₁, g₂]; ring
  have hσ_tau : 0 ≤ extendDom p.L p.hL.le σx τ := hσ_nn _
  rw [hfact, abs_mul, abs_of_nonneg hσ_tau]
  exact (mul_le_mul (hσ_max _) hhill (abs_nonneg _)
    (sigmaMax_nonneg p.hL.le hσ_nn hσ_max)).trans_eq (by ring)

private lemma integral_exp_mul_le {d y M : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ τ ∈ Icc 0 y, 0 ≤ f τ)
    (hf_le : ∀ τ ∈ Icc 0 y, f τ ≤ M) :
    (∫ τ in (0 : ℝ)..y, Real.exp (-d * (y - τ)) * f τ) ≤ M * y := by
  have hm := integral_mono_on hy (((continuous_exp_neg_sub d y).mul hf_cont).intervalIntegrable
    (μ := volume) 0 y) (intervalIntegrable_const (c := M)) fun τ hτ ↦ by
      have hexp : Real.exp (-d * (y - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])
      simpa using mul_le_mul hexp (hf_le τ hτ) (hf_nn τ hτ) zero_le_one
  simpa [mul_comm] using hm

private lemma abs_integral_exp_sub_le {d y C : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hdiff : ∀ τ ∈ Icc 0 y, |f₁ τ - f₂ τ| ≤ C) :
    |(∫ τ in (0 : ℝ)..y, Real.exp (-d * (y - τ)) * f₁ τ) -
      (∫ τ in (0 : ℝ)..y, Real.exp (-d * (y - τ)) * f₂ τ)| ≤ y * C := by
  have hc₁ : Continuous fun τ ↦ Real.exp (-d * (y - τ)) * f₁ τ :=
    (continuous_exp_neg_sub d y).mul hf₁
  have hc₂ : Continuous fun τ ↦ Real.exp (-d * (y - τ)) * f₂ τ :=
    (continuous_exp_neg_sub d y).mul hf₂
  rw [← intervalIntegral.integral_sub
    (hc₁.intervalIntegrable (μ := volume) 0 y) (hc₂.intervalIntegrable (μ := volume) 0 y)]
  have hmono := integral_mono_on hy ((hc₁.sub hc₂).abs.intervalIntegrable (μ := volume) 0 y)
    (intervalIntegrable_const (c := C)) fun τ hτ ↦ by
      dsimp only [Pi.sub_apply]
      have hfact : Real.exp (-d * (y - τ)) * f₁ τ - Real.exp (-d * (y - τ)) * f₂ τ =
          Real.exp (-d * (y - τ)) * (f₁ τ - f₂ τ) := by ring
      rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-d * (y - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])
      simpa using mul_le_mul hexp (hdiff τ hτ) (abs_nonneg _) zero_le_one
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs hy).trans hmono

/-- Repaired initial insulin value `I₀` (`\eqref{eqn:I_0}`) determined by `I(L) = α₂ I(0)`. -/
noncomputable def steadyBoundaryI0 (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) : ℝ :=
  (∫ τ in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - τ)) * secretionTerm p σx G τ) /
    (p.α₂ - Real.exp (-p.dI * p.L))

/-- Real-line extension of the insulin integral operator `I[G](x)` (`\eqref{eqn:I}`). -/
noncomputable def steadyIntegralIFun (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (x : ℝ) : ℝ :=
  steadyBoundaryI0 p σx G * Real.exp (-p.dI * x) +
    ∫ τ in (0 : ℝ)..x, Real.exp (-p.dI * (x - τ)) * secretionTerm p σx G τ

private lemma steadyIntegralIFun_eq_factor (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (x : ℝ) :
    steadyIntegralIFun p σx G x =
      Real.exp (-p.dI * x) * (steadyBoundaryI0 p σx G +
        ∫ τ in (0 : ℝ)..x, Real.exp (p.dI * τ) * secretionTerm p σx G τ) := by
  unfold steadyIntegralIFun
  have h := integral_exp_sub_eq (g := fun _ ↦ p.dI) (f := secretionTerm p σx G) continuous_const x
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ p.dI, sub_zero,
    ← neg_mul] at h
  rw [h]; ring

private lemma hasDerivAt_steadyIntegralIFun (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) (x : ℝ) :
    HasDerivAt (steadyIntegralIFun p σx G)
      (secretionTerm p σx G x - p.dI * steadyIntegralIFun p σx G x) x := by
  have hcont : Continuous fun τ ↦ Real.exp (p.dI * τ) * secretionTerm p σx G τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_secretionTerm p hσ G)
  have hint := (integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add
      (steadyBoundaryI0 p σx G)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-p.dI * t)) (-p.dI * Real.exp (-p.dI * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-p.dI)).exp
  have hfun : ((fun t ↦ Real.exp (-p.dI * t)) * fun t ↦ steadyBoundaryI0 p σx G +
      ∫ τ in (0 : ℝ)..t, Real.exp (p.dI * τ) * secretionTerm p σx G τ) =
      steadyIntegralIFun p σx G := by
    ext t; exact (steadyIntegralIFun_eq_factor p σx G t).symm
  have hprod := hexp.mul hint; rw [hfun] at hprod; convert hprod using 1
  rw [steadyIntegralIFun_eq_factor]
  set E := Real.exp (-p.dI * x)
  set F := steadyBoundaryI0 p σx G + ∫ τ in (0 : ℝ)..x, Real.exp (p.dI * τ) * secretionTerm p σx G τ
  have hexp_cancel : E * Real.exp (p.dI * x) = 1 := by simp only [E, ← Real.exp_add]; simp
  calc secretionTerm p σx G x - p.dI * (E * F)
      = (E * Real.exp (p.dI * x)) * secretionTerm p σx G x - p.dI * (E * F) := by
          rw [hexp_cancel, one_mul]
    _ = -p.dI * E * F + E * (Real.exp (p.dI * x) * secretionTerm p σx G x) := by ring
private lemma continuous_steadyIntegralIFun (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) : Continuous (steadyIntegralIFun p σx G) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_steadyIntegralIFun p hσ G x).continuousAt

/-- Insulin integral operator `I[G] : SpaceX p.L` (`\eqref{eqn:I}`). -/
noncomputable def steadyIntegralI (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) :
    SpaceX p.L := by
  classical
  exact if hσ : Continuous σx then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : Domain p.L ↦ steadyIntegralIFun p σx G y.1,
        (continuous_steadyIntegralIFun p hσ G).comp continuous_subtype_val⟩
  else 0

lemma steadyIntegralI_apply (p : Params) {σx : Domain p.L → ℝ} (hσ : Continuous σx)
    (G : SpaceX p.L) (y : Domain p.L) :
    steadyIntegralI p σx G y = steadyIntegralIFun p σx G y.1 := by
  classical simp [steadyIntegralI, hσ]

private lemma denomI_pos (p : Params) (hα₂ : 1 < p.α₂) :
    0 < p.α₂ - Real.exp (-p.dI * p.L) := by
  have : Real.exp (-p.dI * p.L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [p.hdI, p.hL])
  linarith
private lemma denomI_ge (p : Params) : p.α₂ - 1 ≤ p.α₂ - Real.exp (-p.dI * p.L) := by
  have : Real.exp (-p.dI * p.L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hdI, p.hL])
  linarith
private lemma steadyBoundaryI0_nonneg (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) : 0 ≤ steadyBoundaryI0 p σx G :=
  div_nonneg (integral_nonneg p.hL.le fun τ _ ↦
    mul_nonneg (Real.exp_nonneg _) (secretionTerm_nonneg p hσ G τ)) (denomI_pos p hα₂).le
private lemma steadyBoundaryI0_pos (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ_cont : Continuous σx) (hσ_pos : ∀ y, 0 < σx y) {G : SpaceX p.L} (hG_pos : ∀ y, 0 < G y) :
    0 < steadyBoundaryI0 p σx G :=
  div_pos (integral_pos_of_pos p.hL
    ((continuous_exp_neg_sub p.dI p.L).mul (continuous_secretionTerm p hσ_cont G))
    fun τ ↦ mul_pos (Real.exp_pos _) (secretionTerm_pos p hσ_pos hG_pos τ)) (denomI_pos p hα₂)
private lemma steadyIntegralIFun_nonneg (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ steadyIntegralIFun p σx G x :=
  add_nonneg (mul_nonneg (steadyBoundaryI0_nonneg p hα₂ hσ G) (Real.exp_nonneg _))
    (integral_nonneg hx fun τ _ ↦ mul_nonneg (Real.exp_nonneg _) (secretionTerm_nonneg p hσ G τ))
private lemma steadyIntegralIFun_pos (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ_cont : Continuous σx) (hσ_pos : ∀ y, 0 < σx y) {G : SpaceX p.L} (hG_pos : ∀ y, 0 < G y)
    {x : ℝ} (hx : 0 ≤ x) : 0 < steadyIntegralIFun p σx G x :=
  add_pos_of_pos_of_nonneg
    (mul_pos (steadyBoundaryI0_pos p hα₂ hσ_cont hσ_pos hG_pos) (Real.exp_pos _))
    (integral_nonneg hx fun τ _ ↦
      mul_nonneg (Real.exp_nonneg _) (secretionTerm_nonneg p (fun y ↦ (hσ_pos y).le) G τ))
private lemma steadyIntegralIFun_zero (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) :
    steadyIntegralIFun p σx G 0 = steadyBoundaryI0 p σx G := by simp [steadyIntegralIFun]
private lemma steadyIntegralIFun_length (p : Params) (hα₂ : 1 < p.α₂) (σx : Domain p.L → ℝ)
    (G : SpaceX p.L) : steadyIntegralIFun p σx G p.L = p.α₂ * steadyBoundaryI0 p σx G :=
  boundary_ratio_id (denomI_pos p hα₂).ne'

/-- Uniform upper bound `M_I` on `I[G](x)` across `[0, L]` and all `G : SpaceX p.L`. -/
noncomputable def steadyMaxI (p : Params) (σMax : ℝ) : ℝ :=
  σMax * p.L / (p.α₂ - Real.exp (-p.dI * p.L)) + σMax * p.L

private lemma steadyMaxI_nonneg (p : Params) (hα₂ : 1 < p.α₂) {σMax : ℝ} (hσMax : 0 ≤ σMax) :
    0 ≤ steadyMaxI p σMax :=
  add_nonneg (div_nonneg (mul_nonneg hσMax p.hL.le) (denomI_pos p hα₂).le)
    (mul_nonneg hσMax p.hL.le)
private lemma steadyIntegralIFun_le (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    {σMax : ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y) (hσ_max : ∀ y, σx y ≤ σMax)
    (G : SpaceX p.L) {x : ℝ} (hx : x ∈ Icc 0 p.L) :
    steadyIntegralIFun p σx G x ≤ steadyMaxI p σMax := by
  unfold steadyIntegralIFun steadyMaxI
  have hσMax_nn := sigmaMax_nonneg p.hL.le hσ_nn hσ_max
  have hI0_le : steadyBoundaryI0 p σx G ≤ σMax * p.L / (p.α₂ - Real.exp (-p.dI * p.L)) :=
    div_le_div_of_nonneg_right
      (integral_exp_mul_le p.hdI p.hL.le (continuous_secretionTerm p hσ_cont G)
        (fun τ _ ↦ secretionTerm_nonneg p hσ_nn G τ)
        (fun τ _ ↦ secretionTerm_le p hσ_nn hσ_max G τ)) (denomI_pos p hα₂).le
  have hI0_term : steadyBoundaryI0 p σx G * Real.exp (-p.dI * x) ≤
      σMax * p.L / (p.α₂ - Real.exp (-p.dI * p.L)) := by
    simpa using mul_le_mul hI0_le (Real.exp_le_one_iff.mpr (by nlinarith [p.hdI, hx.1]))
      (Real.exp_nonneg _) (div_nonneg (mul_nonneg hσMax_nn p.hL.le) (denomI_pos p hα₂).le)
  have hint := (integral_exp_mul_le p.hdI hx.1 (continuous_secretionTerm p hσ_cont G)
    (fun τ _ ↦ secretionTerm_nonneg p hσ_nn G τ)
    (fun τ _ ↦ secretionTerm_le p hσ_nn hσ_max G τ)).trans
      (mul_le_mul_of_nonneg_left hx.2 hσMax_nn)
  linarith

/-- Explicit `L`-independent Lipschitz kernel constant for `G ↦ I[G]`. -/
noncomputable def steadyKernelConstI (p : Params) (σMax : ℝ) : ℝ :=
  (σMax / p.b) * (1 / (p.α₂ - 1) + 1)

private lemma steadyKernelConstI_pos (p : Params) (hα₂ : 1 < p.α₂) {σMax : ℝ}
    (hσMax : 0 < σMax) : 0 < steadyKernelConstI p σMax := by
  have : 0 < p.α₂ - 1 := by linarith
  exact mul_pos (div_pos hσMax p.hb) (by positivity)
private lemma abs_steadyIntegralIFun_sub_le (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    {σMax : ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y) (hσ_max : ∀ y, σx y ≤ σMax)
    (G₁ G₂ : SpaceX p.L) {x : ℝ} (hx : x ∈ Icc 0 p.L) :
    |steadyIntegralIFun p σx G₁ x - steadyIntegralIFun p σx G₂ x| ≤
      p.L * steadyKernelConstI p σMax * ‖G₁ - G₂‖ := by
  have hσMax_nn := sigmaMax_nonneg p.hL.le hσ_nn hσ_max
  set C := (σMax / p.b) * ‖G₁ - G₂‖
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg hσMax_nn p.hb.le) (norm_nonneg _)
  have hI0_diff : |steadyBoundaryI0 p σx G₁ - steadyBoundaryI0 p σx G₂| ≤
      p.L * C / (p.α₂ - 1) := by
    unfold steadyBoundaryI0; rw [← sub_div, abs_div, abs_of_pos (denomI_pos p hα₂)]
    have hnum := abs_integral_exp_sub_le p.hdI p.hL.le
      (continuous_secretionTerm p hσ_cont G₁) (continuous_secretionTerm p hσ_cont G₂)
      fun τ _ ↦ abs_secretionTerm_sub_le p hσ_nn hσ_max G₁ G₂ τ
    exact (div_le_div_of_nonneg_right hnum (denomI_pos p hα₂).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg p.hL.le hC_nn) (by linarith) (denomI_ge p))
  have hint_diff := (abs_integral_exp_sub_le p.hdI hx.1
    (continuous_secretionTerm p hσ_cont G₁) (continuous_secretionTerm p hσ_cont G₂)
    fun τ _ ↦ abs_secretionTerm_sub_le p hσ_nn hσ_max G₁ G₂ τ).trans
      (mul_le_mul_of_nonneg_right hx.2 hC_nn)
  set A := steadyBoundaryI0 p σx G₁ - steadyBoundaryI0 p σx G₂
  set B := (∫ τ in (0 : ℝ)..x, Real.exp (-p.dI * (x - τ)) * secretionTerm p σx G₁ τ) -
    (∫ τ in (0 : ℝ)..x, Real.exp (-p.dI * (x - τ)) * secretionTerm p σx G₂ τ)
  have hsplit : steadyIntegralIFun p σx G₁ x - steadyIntegralIFun p σx G₂ x =
      A * Real.exp (-p.dI * x) + B := by simp only [steadyIntegralIFun, A, B]; ring
  have hexp_le : Real.exp (-p.dI * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hdI, hx.1])
  rw [hsplit]
  calc |A * Real.exp (-p.dI * x) + B|
      ≤ |A| * Real.exp (-p.dI * x) + |B| := by
        simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_add_le (A * Real.exp (-p.dI * x)) B
    _ ≤ (p.L * C / (p.α₂ - 1)) * 1 + p.L * C :=
        add_le_add (mul_le_mul hI0_diff hexp_le (Real.exp_nonneg _)
          (div_nonneg (mul_nonneg p.hL.le hC_nn) (by linarith))) hint_diff
    _ = p.L * steadyKernelConstI p σMax * ‖G₁ - G₂‖ := by simp only [steadyKernelConstI, C]; ring
private noncomputable abbrev intI (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (a b : ℝ) : ℝ := ∫ s in a..b, steadyIntegralIFun p σx G s
private noncomputable abbrev expNegI (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (τ x : ℝ) : ℝ := Real.exp (-p.a * intI p σx G τ x)

/-- Repaired initial glucose value `G₀` (`\eqref{eqn:G_0}`) determined by `G(L) = α₁ G(0)`. -/
noncomputable def steadyBoundaryG0 (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) : ℝ :=
  (p.gIn * ∫ τ in (0 : ℝ)..p.L,
    Real.exp (-p.a * ∫ s in τ..p.L, steadyIntegralIFun p σx G s)) /
    (p.α₁ - Real.exp (-p.a * ∫ s in (0 : ℝ)..p.L, steadyIntegralIFun p σx G s))

/-- Real-line extension of the glucose fixed-point operator `𝒯[G](x)` (`\eqref{eqn:G}`). -/
noncomputable def steadyIntegralOpFun (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L)
    (x : ℝ) : ℝ :=
  steadyBoundaryG0 p σx G *
      Real.exp (-p.a * ∫ s in (0 : ℝ)..x, steadyIntegralIFun p σx G s) +
    p.gIn * ∫ τ in (0 : ℝ)..x,
      Real.exp (-p.a * ∫ s in τ..x, steadyIntegralIFun p σx G s)

private lemma continuous_exp_neg_integral_I (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) (x : ℝ) :
    Continuous fun τ ↦ expNegI p σx G τ x := by
  have hIc := continuous_steadyIntegralIFun p hσ G
  have hJc : Continuous fun τ ↦ intI p σx G 0 τ :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (integral_hasDerivAt_right (hIc.intervalIntegrable 0 τ)
        (hIc.stronglyMeasurableAtFilter _ _) hIc.continuousAt).continuousAt
  have hcont : Continuous fun τ ↦ Real.exp (-p.a * (intI p σx G 0 x - intI p σx G 0 τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hJc))
  refine hcont.congr fun τ ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hIc.intervalIntegrable (μ := volume) 0 τ) (hIc.intervalIntegrable (μ := volume) τ x)
  have hsub : intI p σx G τ x = intI p σx G 0 x - intI p σx G 0 τ := by linarith
  dsimp only [expNegI]; rw [hsub]
private lemma steadyIntegralOpFun_eq_factor (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) (x : ℝ) :
    steadyIntegralOpFun p σx G x = expNegI p σx G 0 x *
      (steadyBoundaryG0 p σx G + p.gIn * ∫ τ in (0 : ℝ)..x, Real.exp (p.a * intI p σx G 0 τ)) := by
  unfold steadyIntegralOpFun
  have h := integral_exp_sub_eq
    (g := fun s ↦ p.a * steadyIntegralIFun p σx G s) (f := fun _ ↦ 1)
    (continuous_const.mul (continuous_steadyIntegralIFun p hσ G)) x
  simp only [mul_one, intervalIntegral.integral_const_mul, ← neg_mul] at h
  dsimp only [expNegI]; rw [h]; ring
private lemma hasDerivAt_steadyIntegralOpFun (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) (x : ℝ) :
    HasDerivAt (steadyIntegralOpFun p σx G)
      (p.gIn - p.a * steadyIntegralOpFun p σx G x * steadyIntegralIFun p σx G x) x := by
  have hIc := continuous_steadyIntegralIFun p hσ G
  have hJ : ∀ t : ℝ, HasDerivAt (fun s ↦ intI p σx G 0 s) (steadyIntegralIFun p σx G t) t :=
    fun t ↦ integral_hasDerivAt_right (hIc.intervalIntegrable 0 t)
      (hIc.stronglyMeasurableAtFilter _ _) hIc.continuousAt
  have hEJ : Continuous fun τ ↦ Real.exp (p.a * intI p σx G 0 τ) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt))
  have hint := ((integral_hasDerivAt_right (hEJ.intervalIntegrable 0 x)
    (hEJ.stronglyMeasurableAtFilter _ _) hEJ.continuousAt).const_mul p.gIn).const_add
      (steadyBoundaryG0 p σx G)
  have hexp := ((hJ x).const_mul (-p.a)).exp
  have hfun : ((fun t ↦ expNegI p σx G 0 t) * fun t ↦ steadyBoundaryG0 p σx G +
      p.gIn * ∫ τ in (0 : ℝ)..t, Real.exp (p.a * intI p σx G 0 τ)) =
      steadyIntegralOpFun p σx G := by
    ext t; exact (steadyIntegralOpFun_eq_factor p hσ G t).symm
  have hprod := hexp.mul hint; rw [hfun] at hprod; convert hprod using 1
  rw [steadyIntegralOpFun_eq_factor p hσ G x]
  set E := expNegI p σx G 0 x
  set F := steadyBoundaryG0 p σx G + p.gIn * ∫ τ in (0 : ℝ)..x, Real.exp (p.a * intI p σx G 0 τ)
  have hexp_cancel : E * Real.exp (p.a * intI p σx G 0 x) = 1 := by
    simp only [E, expNegI, ← Real.exp_add]; simp
  calc p.gIn - p.a * (E * F) * steadyIntegralIFun p σx G x
      = p.gIn * (E * Real.exp (p.a * intI p σx G 0 x)) -
          p.a * (E * F) * steadyIntegralIFun p σx G x := by rw [hexp_cancel, mul_one]
    _ = E * (-p.a * steadyIntegralIFun p σx G x) * F +
          E * (p.gIn * Real.exp (p.a * intI p σx G 0 x)) := by ring
private lemma continuous_steadyIntegralOpFun (p : Params) {σx : Domain p.L → ℝ}
    (hσ : Continuous σx) (G : SpaceX p.L) : Continuous (steadyIntegralOpFun p σx G) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_steadyIntegralOpFun p hσ G x).continuousAt

/-- Glucose fixed-point integral operator `𝒯[G] : SpaceX p.L` (`\eqref{eqn:G}`). -/
noncomputable def steadyIntegralOp (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) :
    SpaceX p.L := by
  classical
  exact if hσ : Continuous σx then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : Domain p.L ↦ steadyIntegralOpFun p σx G y.1,
        (continuous_steadyIntegralOpFun p hσ G).comp continuous_subtype_val⟩
  else 0

lemma steadyIntegralOp_apply (p : Params) {σx : Domain p.L → ℝ} (hσ : Continuous σx)
    (G : SpaceX p.L) (y : Domain p.L) :
    steadyIntegralOp p σx G y = steadyIntegralOpFun p σx G y.1 := by
  classical simp [steadyIntegralOp, hσ]

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s))
      (-Real.exp (-t)) (Ici (0 : ℝ)) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖-Real.exp (-t)‖ ≤ (1 : ℝ) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ t from ht])
  simpa [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv hu
private lemma denomG_ge (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) : p.α₁ - 1 ≤ p.α₁ - expNegI p σx G 0 p.L := by
  have hint_nn : 0 ≤ intI p σx G 0 p.L :=
    integral_nonneg p.hL.le fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ G hs.1
  have : expNegI p σx G 0 p.L ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.ha])
  linarith
private lemma denomG_pos (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) : 0 < p.α₁ - expNegI p σx G 0 p.L :=
  lt_of_lt_of_le (by linarith) (denomG_ge p hα₂ hσ G)
private lemma integral_exp_I_le (p : Params) (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ}
    (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) {x : ℝ}
    (hx : 0 ≤ x) : (∫ τ in (0 : ℝ)..x, expNegI p σx G τ x) ≤ x := by
  have hm := integral_mono_on hx
    ((continuous_exp_neg_integral_I p hσ_cont G x).intervalIntegrable (μ := volume) 0 x)
    (intervalIntegrable_const (c := (1 : ℝ))) fun τ hτ ↦ by
      have hinner : 0 ≤ intI p σx G τ x :=
        integral_nonneg hτ.2 fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ_nn G (hτ.1.trans hs.1)
      exact Real.exp_le_one_iff.mpr (by nlinarith [p.ha, hinner])
  simpa using hm
private lemma steadyBoundaryG0_pos (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (G : SpaceX p.L) : 0 < steadyBoundaryG0 p σx G :=
  div_pos (mul_pos p.hgIn (integral_pos_of_pos p.hL
    (continuous_exp_neg_integral_I p hσ_cont G p.L) fun _ ↦ Real.exp_pos _))
    (denomG_pos p hα₁ hα₂ hσ_nn G)
private lemma steadyBoundaryG0_le (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (G : SpaceX p.L) : steadyBoundaryG0 p σx G ≤ p.gIn * p.L / (p.α₁ - 1) :=
  (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_exp_I_le p hα₂ hσ_cont hσ_nn G p.hL.le) p.hgIn.le)
    (denomG_pos p hα₁ hα₂ hσ_nn G).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg p.hgIn.le p.hL.le) (by linarith)
      (denomG_ge p hα₂ hσ_nn G))

/-- Uniform upper bound `M_G` on `𝒯[G](x)` across `[0, L]` and all `G : SpaceX p.L`. -/
noncomputable def steadyMaxG (p : Params) : ℝ :=
  p.gIn * p.L / (p.α₁ - 1) + p.gIn * p.L

private lemma steadyMaxG_nonneg (p : Params) (hα₁ : 1 < p.α₁) : 0 ≤ steadyMaxG p :=
  add_nonneg (div_nonneg (mul_nonneg p.hgIn.le p.hL.le) (by linarith))
    (mul_nonneg p.hgIn.le p.hL.le)
private lemma steadyIntegralOpFun_pos (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (G : SpaceX p.L) {x : ℝ} (hx : 0 ≤ x) : 0 < steadyIntegralOpFun p σx G x :=
  add_pos_of_pos_of_nonneg
    (mul_pos (steadyBoundaryG0_pos p hα₁ hα₂ hσ_cont hσ_nn G) (Real.exp_pos _))
    (mul_nonneg p.hgIn.le (integral_nonneg hx fun _ _ ↦ Real.exp_nonneg _))
private lemma steadyIntegralOpFun_le_steadyMaxG (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (G : SpaceX p.L) {x : ℝ} (hx : x ∈ Icc 0 p.L) :
    steadyIntegralOpFun p σx G x ≤ steadyMaxG p := by
  unfold steadyIntegralOpFun steadyMaxG
  have hJ_nn : 0 ≤ intI p σx G 0 x :=
    integral_nonneg hx.1 fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ_nn G hs.1
  have hG0_term : steadyBoundaryG0 p σx G * expNegI p σx G 0 x ≤ p.gIn * p.L / (p.α₁ - 1) := by
    simpa using mul_le_mul (steadyBoundaryG0_le p hα₁ hα₂ hσ_cont hσ_nn G)
      (Real.exp_le_one_iff.mpr (by nlinarith [p.ha])) (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg p.hgIn.le p.hL.le) (by linarith))
  have hint_le := (integral_exp_I_le p hα₂ hσ_cont hσ_nn G hx.1).trans hx.2
  linarith [mul_le_mul_of_nonneg_left hint_le p.hgIn.le]
private lemma steadyIntegralOpFun_zero (p : Params) (σx : Domain p.L → ℝ) (G : SpaceX p.L) :
    steadyIntegralOpFun p σx G 0 = steadyBoundaryG0 p σx G := by simp [steadyIntegralOpFun]
private lemma steadyIntegralOpFun_length (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ : ∀ y, 0 ≤ σx y) (G : SpaceX p.L) :
    steadyIntegralOpFun p σx G p.L = p.α₁ * steadyBoundaryG0 p σx G :=
  boundary_ratio_id (denomG_pos p hα₁ hα₂ hσ G).ne'
private lemma abs_steadyIntegralOpFun_spatial_lip (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} {σMax : ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (hσ_max : ∀ y, σx y ≤ σMax) (G : SpaceX p.L) {x x' : ℝ} (hx : x ∈ Icc 0 p.L)
    (hx' : x' ∈ Icc 0 p.L) :
    |steadyIntegralOpFun p σx G x - steadyIntegralOpFun p σx G x'| ≤
      (p.gIn + p.a * steadyMaxG p * steadyMaxI p σMax) * |x - x'| := by
  have hbound : ∀ t ∈ Icc (0 : ℝ) p.L,
      ‖p.gIn - p.a * steadyIntegralOpFun p σx G t * steadyIntegralIFun p σx G t‖ ≤
        p.gIn + p.a * steadyMaxG p * steadyMaxI p σMax := fun t ht ↦ by
    have hG_nn := (steadyIntegralOpFun_pos p hα₁ hα₂ hσ_cont hσ_nn G ht.1).le
    have hG_le := steadyIntegralOpFun_le_steadyMaxG p hα₁ hα₂ hσ_cont hσ_nn G ht
    have hI_nn := steadyIntegralIFun_nonneg p hα₂ hσ_nn G ht.1
    have hI_le := steadyIntegralIFun_le p hα₂ hσ_cont hσ_nn hσ_max G ht
    have hprod : p.a * steadyIntegralOpFun p σx G t * steadyIntegralIFun p σx G t ≤
        p.a * steadyMaxG p * steadyMaxI p σMax :=
      mul_le_mul (mul_le_mul_of_nonneg_left hG_le p.ha.le) hI_le hI_nn
        (mul_nonneg p.ha.le (hG_nn.trans hG_le))
    have hprod_nn : 0 ≤ p.a * steadyIntegralOpFun p σx G t * steadyIntegralIFun p σx G t :=
      mul_nonneg (mul_nonneg p.ha.le hG_nn) hI_nn
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [p.hgIn]
  simpa [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) p.L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_steadyIntegralOpFun p hσ_cont G t).hasDerivWithinAt) hbound hx' hx

/-- Explicit `L`-independent contraction factor for `steadyIntegralOp` (`L ≤ 1`). -/
noncomputable def steadyContractionConst (p : Params) (σMax : ℝ) : ℝ :=
  p.gIn * p.a * steadyKernelConstI p σMax * (2 / (p.α₁ - 1) + 1 / (p.α₁ - 1) ^ 2 + 1)

lemma steadyContractionConst_pos (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂) {σMax : ℝ}
    (hσMax : 0 < σMax) : 0 < steadyContractionConst p σMax := by
  have : 0 < p.α₁ - 1 := by linarith
  exact mul_pos (mul_pos (mul_pos p.hgIn p.ha) (steadyKernelConstI_pos p hα₂ hσMax)) (by positivity)
private lemma norm_steadyIntegralOp_sub_le (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} {σMax : ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (hσ_max : ∀ y, σx y ≤ σMax) (G₁ G₂ : SpaceX p.L) :
    ‖steadyIntegralOp p σx G₁ - steadyIntegralOp p σx G₂‖ ≤
      (p.L ^ 3 * steadyContractionConst p σMax) * ‖G₁ - G₂‖ := by
  have hα₁_sub : 0 < p.α₁ - 1 := by linarith
  have hα₂_sub : 0 < p.α₂ - 1 := by linarith
  have hσMax_nn := sigmaMax_nonneg p.hL.le hσ_nn hσ_max
  have hKI_nn : 0 ≤ steadyKernelConstI p σMax := mul_nonneg (div_nonneg hσMax_nn p.hb.le)
    (add_nonneg (div_nonneg zero_le_one hα₂_sub.le) zero_le_one)
  set ΔI := p.L * steadyKernelConstI p σMax * ‖G₁ - G₂‖
  have hΔI_nn : 0 ≤ ΔI := mul_nonneg (mul_nonneg p.hL.le hKI_nn) (norm_nonneg _)
  have hnum_nn : 0 ≤ p.gIn * p.a * p.L ^ 2 * ΔI :=
    mul_nonneg (mul_nonneg (mul_nonneg p.hgIn.le p.ha.le) (sq_nonneg p.L)) hΔI_nn
  have hexp_diff : ∀ {τ x : ℝ}, 0 ≤ τ → τ ≤ x → x ≤ p.L →
      |expNegI p σx G₁ τ x - expNegI p σx G₂ τ x| ≤ p.a * p.L * ΔI := by
    intro τ x hτ hτx hxL
    have hu : 0 ≤ p.a * intI p σx G₁ τ x := mul_nonneg p.ha.le
      (integral_nonneg hτx fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ_nn G₁ (hτ.trans hs.1))
    have hv : 0 ≤ p.a * intI p σx G₂ τ x := mul_nonneg p.ha.le
      (integral_nonneg hτx fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ_nn G₂ (hτ.trans hs.1))
    have hstep := abs_exp_neg_sub_exp_neg_le hu hv
    have hfact : p.a * intI p σx G₁ τ x - p.a * intI p σx G₂ τ x =
        p.a * ∫ s in τ..x, (steadyIntegralIFun p σx G₁ s - steadyIntegralIFun p σx G₂ s) := by
      rw [← mul_sub, ← intervalIntegral.integral_sub
        ((continuous_steadyIntegralIFun p hσ_cont G₁).intervalIntegrable (μ := volume) τ x)
        ((continuous_steadyIntegralIFun p hσ_cont G₂).intervalIntegrable (μ := volume) τ x)]
    rw [hfact, abs_mul, abs_of_pos p.ha] at hstep
    have hmono := integral_mono_on hτx
      (((continuous_steadyIntegralIFun p hσ_cont G₁).sub
        (continuous_steadyIntegralIFun p hσ_cont G₂)).abs.intervalIntegrable (μ := volume) τ x)
      (intervalIntegrable_const (c := ΔI)) fun s hs ↦ abs_steadyIntegralIFun_sub_le p hα₂
        hσ_cont hσ_nn hσ_max G₁ G₂ ⟨hτ.trans hs.1, hs.2.trans hxL⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [expNegI]; rw [neg_mul, neg_mul]
    exact (hstep.trans (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
      hτx).trans (hmono.trans (mul_le_mul_of_nonneg_right (by linarith : x - τ ≤ p.L) hΔI_nn)))
      p.ha.le)).trans_eq (by ring)
  have hint_exp_diff : ∀ {x : ℝ}, x ∈ Icc 0 p.L →
      |(∫ τ in (0 : ℝ)..x, expNegI p σx G₁ τ x) - (∫ τ in (0 : ℝ)..x, expNegI p σx G₂ τ x)| ≤
        p.a * p.L ^ 2 * ΔI := by
    intro x hx
    rw [← intervalIntegral.integral_sub
      ((continuous_exp_neg_integral_I p hσ_cont G₁ x).intervalIntegrable (μ := volume) 0 x)
      ((continuous_exp_neg_integral_I p hσ_cont G₂ x).intervalIntegrable (μ := volume) 0 x)]
    have hmono := integral_mono_on hx.1
      (((continuous_exp_neg_integral_I p hσ_cont G₁ x).sub
        (continuous_exp_neg_integral_I p hσ_cont G₂ x)).abs.intervalIntegrable (μ := volume) 0 x)
      (intervalIntegrable_const (c := p.a * p.L * ΔI)) fun τ hτ ↦ hexp_diff hτ.1 hτ.2 hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc |∫ τ in (0 : ℝ)..x, (expNegI p σx G₁ τ x - expNegI p σx G₂ τ x)|
        ≤ x * (p.a * p.L * ΔI) := (intervalIntegral.abs_integral_le_integral_abs hx.1).trans hmono
      _ ≤ p.L * (p.a * p.L * ΔI) :=
          mul_le_mul_of_nonneg_right hx.2 (mul_nonneg (mul_nonneg p.ha.le p.hL.le) hΔI_nn)
      _ = p.a * p.L ^ 2 * ΔI := by ring
  set N₁ := p.gIn * ∫ τ in (0 : ℝ)..p.L, expNegI p σx G₁ τ p.L
  set N₂ := p.gIn * ∫ τ in (0 : ℝ)..p.L, expNegI p σx G₂ τ p.L
  set D₁ := p.α₁ - expNegI p σx G₁ 0 p.L; set D₂ := p.α₁ - expNegI p σx G₂ 0 p.L
  have hD₁_pos : 0 < D₁ := denomG_pos p hα₁ hα₂ hσ_nn G₁
  have hD₂_pos : 0 < D₂ := denomG_pos p hα₁ hα₂ hσ_nn G₂
  have hN₂_nn : 0 ≤ N₂ := mul_nonneg p.hgIn.le (integral_nonneg p.hL.le fun _ _ ↦ Real.exp_nonneg _)
  have hN₂_le : N₂ ≤ p.gIn * p.L :=
    mul_le_mul_of_nonneg_left (integral_exp_I_le p hα₂ hσ_cont hσ_nn G₂ p.hL.le) p.hgIn.le
  have hN_diff : |N₁ - N₂| ≤ p.gIn * p.a * p.L ^ 2 * ΔI := by
    dsimp only [N₁, N₂]; rw [← mul_sub, abs_mul, abs_of_pos p.hgIn]
    exact (mul_le_mul_of_nonneg_left (hint_exp_diff (right_mem_Icc.mpr p.hL.le))
      p.hgIn.le).trans_eq (by ring)
  have hD_diff : |D₂ - D₁| ≤ p.a * p.L * ΔI := by
    have hsub : D₂ - D₁ = expNegI p σx G₁ 0 p.L - expNegI p σx G₂ 0 p.L := by
      dsimp only [D₁, D₂]; ring
    rw [hsub]; exact hexp_diff le_rfl p.hL.le le_rfl
  have hG0_diff : |steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂| ≤
      p.gIn * p.a * p.L ^ 2 * ΔI * (1 / (p.α₁ - 1) + 1 / (p.α₁ - 1) ^ 2) := by
    have hid : steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂ =
        ((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)) / (D₁ * D₂) := by
      change N₁ / D₁ - N₂ / D₂ = ((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)) / (D₁ * D₂)
      field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    have htri : |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| ≤ |N₁ - N₂| * D₂ + N₂ * |D₂ - D₁| := by
      simpa [abs_mul, abs_of_pos hD₂_pos, abs_of_nonneg hN₂_nn] using
        abs_add_le ((N₁ - N₂) * D₂) (N₂ * (D₂ - D₁))
    have hdiv1 : |N₁ - N₂| * D₂ / (D₁ * D₂) ≤ p.gIn * p.a * p.L ^ 2 * ΔI / (p.α₁ - 1) := by
      rw [mul_div_mul_right _ _ hD₂_pos.ne']
      exact (div_le_div_of_nonneg_right hN_diff hD₁_pos.le).trans
        (div_le_div_of_nonneg_left hnum_nn hα₁_sub (denomG_ge p hα₂ hσ_nn G₁))
    have hden_ge : (p.α₁ - 1) ^ 2 ≤ D₁ * D₂ := by
      nlinarith [denomG_ge p hα₂ hσ_nn G₁, denomG_ge p hα₂ hσ_nn G₂]
    have hdiv2 : N₂ * |D₂ - D₁| / (D₁ * D₂) ≤ p.gIn * p.a * p.L ^ 2 * ΔI / (p.α₁ - 1) ^ 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul hN₂_le hD_diff (abs_nonneg _)
        (mul_nonneg p.hgIn.le p.hL.le)) (mul_pos hD₁_pos hD₂_pos).le).trans
        ((div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg p.hgIn.le p.hL.le)
          (mul_nonneg (mul_nonneg p.ha.le p.hL.le) hΔI_nn)) (sq_pos_of_pos hα₁_sub)
          hden_ge).trans_eq (by ring))
    calc |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| / (D₁ * D₂)
        ≤ (|N₁ - N₂| * D₂ + N₂ * |D₂ - D₁|) / (D₁ * D₂) :=
          div_le_div_of_nonneg_right htri (mul_pos hD₁_pos hD₂_pos).le
      _ = |N₁ - N₂| * D₂ / (D₁ * D₂) + N₂ * |D₂ - D₁| / (D₁ * D₂) := add_div _ _ _
      _ ≤ p.gIn * p.a * p.L ^ 2 * ΔI / (p.α₁ - 1) +
            p.gIn * p.a * p.L ^ 2 * ΔI / (p.α₁ - 1) ^ 2 := add_le_add hdiv1 hdiv2
      _ = p.gIn * p.a * p.L ^ 2 * ΔI * (1 / (p.α₁ - 1) + 1 / (p.α₁ - 1) ^ 2) := by ring
  have hKC_nn : 0 ≤ steadyContractionConst p σMax :=
    mul_nonneg (mul_nonneg (mul_nonneg p.hgIn.le p.ha.le) hKI_nn) (by positivity)
  rw [BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg (pow_nonneg p.hL.le 3) hKC_nn) (norm_nonneg _))]
  intro y
  rw [sub_apply, steadyIntegralOp_apply p hσ_cont G₁ y,
    steadyIntegralOp_apply p hσ_cont G₂ y, Real.norm_eq_abs]
  set x := y.1; have hx := y.2
  have hsplit : steadyIntegralOpFun p σx G₁ x - steadyIntegralOpFun p σx G₂ x =
      (steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂) * expNegI p σx G₁ 0 x +
      steadyBoundaryG0 p σx G₂ * (expNegI p σx G₁ 0 x - expNegI p σx G₂ 0 x) +
      p.gIn * ((∫ τ in (0 : ℝ)..x, expNegI p σx G₁ τ x) -
        (∫ τ in (0 : ℝ)..x, expNegI p σx G₂ τ x)) := by unfold steadyIntegralOpFun; ring
  have hexp1_le : expNegI p σx G₁ 0 x ≤ 1 := by
    have hnn : 0 ≤ intI p σx G₁ 0 x :=
      integral_nonneg hx.1 fun s hs ↦ steadyIntegralIFun_nonneg p hα₂ hσ_nn G₁ hs.1
    exact Real.exp_le_one_iff.mpr (by nlinarith [p.ha, hnn])
  rw [hsplit]
  have htri3 : |(steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂) * expNegI p σx G₁ 0 x +
      steadyBoundaryG0 p σx G₂ * (expNegI p σx G₁ 0 x - expNegI p σx G₂ 0 x) +
      p.gIn * ((∫ τ in (0 : ℝ)..x, expNegI p σx G₁ τ x) -
        (∫ τ in (0 : ℝ)..x, expNegI p σx G₂ τ x))| ≤
      |steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂| * expNegI p σx G₁ 0 x +
      steadyBoundaryG0 p σx G₂ * |expNegI p σx G₁ 0 x - expNegI p σx G₂ 0 x| +
      p.gIn * |(∫ τ in (0 : ℝ)..x, expNegI p σx G₁ τ x) -
        (∫ τ in (0 : ℝ)..x, expNegI p σx G₂ τ x)| := by
    have h1 := abs_add_le ((steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂) *
      expNegI p σx G₁ 0 x + steadyBoundaryG0 p σx G₂ * (expNegI p σx G₁ 0 x - expNegI p σx G₂ 0 x))
      (p.gIn * ((∫ τ in (0 : ℝ)..x, expNegI p σx G₁ τ x) -
        (∫ τ in (0 : ℝ)..x, expNegI p σx G₂ τ x)))
    have h2 := abs_add_le ((steadyBoundaryG0 p σx G₁ - steadyBoundaryG0 p σx G₂) *
      expNegI p σx G₁ 0 x) (steadyBoundaryG0 p σx G₂ * (expNegI p σx G₁ 0 x - expNegI p σx G₂ 0 x))
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (steadyBoundaryG0_pos p hα₁ hα₂ hσ_cont hσ_nn G₂)] at h2
    rw [abs_mul, abs_of_pos p.hgIn] at h1; linarith
  calc _ ≤ _ := htri3
    _ ≤ p.gIn * p.a * p.L ^ 2 * ΔI * (1 / (p.α₁ - 1) + 1 / (p.α₁ - 1) ^ 2) * 1 +
          (p.gIn * p.L / (p.α₁ - 1)) * (p.a * p.L * ΔI) + p.gIn * (p.a * p.L ^ 2 * ΔI) :=
        add_le_add (add_le_add (mul_le_mul hG0_diff hexp1_le (Real.exp_nonneg _)
          (mul_nonneg hnum_nn (by positivity)))
          (mul_le_mul (steadyBoundaryG0_le p hα₁ hα₂ hσ_cont hσ_nn G₂)
            (hexp_diff le_rfl hx.1 hx.2) (abs_nonneg _)
            (div_nonneg (mul_nonneg p.hgIn.le p.hL.le) hα₁_sub.le)))
          (mul_le_mul_of_nonneg_left (hint_exp_diff hx) p.hgIn.le)
    _ = (p.L ^ 3 * steadyContractionConst p σMax) * ‖G₁ - G₂‖ := by
        simp only [steadyContractionConst, ΔI]; ring

/-! ### Equivalence between steady-state BVP and fixed points of `steadyIntegralOp` -/

/-- Any fixed point `G` of `steadyIntegralOp p σx` yields a strictly positive classical
steady-state solution `(G, steadyIntegralI p σx G)` of `IsSteadyStateBVP`. -/
theorem fixedPt_steadyIntegralOp_isSteadyStateBVP (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) {σMin σMax : ℝ} (hσMin : 0 < σMin)
    (hσ_bd : ∀ y, σMin ≤ σx y ∧ σx y ≤ σMax) {G : SpaceX p.L}
    (hfix : steadyIntegralOp p σx G = G) :
    (∀ y, 0 < G y) ∧ (∀ y, 0 < steadyIntegralI p σx G y) ∧
      IsSteadyStateBVP p σx G (steadyIntegralI p σx G) := by
  have hσ_pos : ∀ y, 0 < σx y := fun y ↦ lt_of_lt_of_le hσMin (hσ_bd y).1
  have hσ_nn : ∀ y, 0 ≤ σx y := fun y ↦ (hσ_pos y).le
  have hG_eq : ∀ y : Domain p.L, G y = steadyIntegralOpFun p σx G y.1 := fun y ↦ by
    conv_lhs => rw [← hfix]; exact steadyIntegralOp_apply p hσ_cont G y
  have hG_pos : ∀ y : Domain p.L, 0 < G y := fun y ↦ by
    rw [hG_eq y]; exact steadyIntegralOpFun_pos p hα₁ hα₂ hσ_cont hσ_nn G y.2.1
  have hI_pos : ∀ y : Domain p.L, 0 < steadyIntegralI p σx G y := fun y ↦ by
    rw [steadyIntegralI_apply p hσ_cont G y]
    exact steadyIntegralIFun_pos p hα₂ hσ_cont hσ_pos hG_pos y.2.1
  have hG_ext : EqOn (extendDom p.L p.hL.le G) (steadyIntegralOpFun p σx G) (Icc 0 p.L) :=
    fun x hx ↦ by rw [extendDom_of_mem p.hL.le G hx, hG_eq ⟨x, hx⟩]
  have hI_ext : EqOn (extendDom p.L p.hL.le (steadyIntegralI p σx G))
      (steadyIntegralIFun p σx G) (Icc 0 p.L) :=
    fun x hx ↦ by rw [extendDom_of_mem p.hL.le _ hx, steadyIntegralI_apply p hσ_cont G ⟨x, hx⟩]
  refine ⟨hG_pos, hI_pos, G.continuous, (steadyIntegralI p σx G).continuous, ?_, ?_, ?_, ?_⟩
  · intro x hx; convert ((hasDerivAt_steadyIntegralOpFun p hσ_cont G x).hasDerivWithinAt
      (s := Icc (0 : ℝ) p.L)).congr hG_ext (hG_ext hx) using 1; rw [hG_ext hx, hI_ext hx]
  · intro x hx; convert ((hasDerivAt_steadyIntegralIFun p hσ_cont G x).hasDerivWithinAt
      (s := Icc (0 : ℝ) p.L)).congr hI_ext (hI_ext hx) using 1; rw [hI_ext hx]; rfl
  · rw [hG_eq ⟨p.L, right_mem_Icc.mpr p.hL.le⟩, hG_eq ⟨0, left_mem_Icc.mpr p.hL.le⟩,
      steadyIntegralOpFun_length p hα₁ hα₂ hσ_nn G, steadyIntegralOpFun_zero]
  · rw [steadyIntegralI_apply p hσ_cont G ⟨p.L, right_mem_Icc.mpr p.hL.le⟩,
      steadyIntegralI_apply p hσ_cont G ⟨0, left_mem_Icc.mpr p.hL.le⟩,
      steadyIntegralIFun_length p hα₂ σx G, steadyIntegralIFun_zero]

private lemma integrating_factor_variation {L : ℝ} (hL : 0 ≤ L) {g f u : ℝ → ℝ}
    (hg_cont : Continuous g) (hf_cont : Continuous f)
    (hu_deriv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivWithinAt u (f x - g x * u x) (Icc (0 : ℝ) L) x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) L) :
    u x = u 0 * Real.exp (-∫ s in (0 : ℝ)..x, g s) +
      ∫ τ in (0 : ℝ)..x, Real.exp (-∫ s in τ..x, g s) * f τ := by
  set J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hJ : ∀ t : ℝ, HasDerivAt J (g t) t := fun t ↦ integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hJ_cont := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  set ψ : ℝ → ℝ := fun t ↦ Real.exp (J t) * u t - ∫ τ in (0 : ℝ)..t, Real.exp (J τ) * f τ
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) L, HasDerivWithinAt ψ 0 (Icc (0 : ℝ) L) t := fun t ht ↦ by
    have hcont : Continuous fun τ ↦ Real.exp (J τ) * f τ :=
      (Real.continuous_exp.comp hJ_cont).mul hf_cont
    have hint := (integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).hasDerivWithinAt
        (s := Icc (0 : ℝ) L)
    convert (((hJ t).exp.hasDerivWithinAt).mul (hu_deriv t ht)).sub hint using 1; ring
  have hx_id : ψ x = u 0 :=
    (constOn_Icc_of_hasDerivWithinAt_zero hL hψ_deriv hx).trans (by simp [ψ, J])
  dsimp only [ψ] at hx_id
  have hexp_cancel : Real.exp (-J x) * Real.exp (J x) = 1 := by rw [← Real.exp_add]; simp
  rw [integral_exp_sub_eq hg_cont x]
  calc u x = Real.exp (-J x) * (Real.exp (J x) * u x) := by rw [← mul_assoc, hexp_cancel, one_mul]
    _ = Real.exp (-J x) * (u 0 + ∫ τ in (0 : ℝ)..x, Real.exp (J τ) * f τ) := by congr 1; linarith
    _ = _ := by dsimp only [J]; ring

/-- Converse equivalence: every classical solution `(G, I)` of `IsSteadyStateBVP` satisfies
`I = steadyIntegralI p σx G` and `steadyIntegralOp p σx G = G`. -/
theorem isSteadyStateBVP_fixedPt (p : Params) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) {G I : SpaceX p.L}
    (hbvp : IsSteadyStateBVP p σx G I) :
    I = steadyIntegralI p σx G ∧ steadyIntegralOp p σx G = G := by
  obtain ⟨_, _, hdG, hdI, hbcG, hbcI⟩ := hbvp
  set gExt := extendDom p.L p.hL.le G; set iExt := extendDom p.L p.hL.le I
  have hiExt_eq : ∀ x ∈ Icc (0 : ℝ) p.L, iExt x = iExt 0 * Real.exp (-p.dI * x) +
      ∫ τ in (0 : ℝ)..x, Real.exp (-p.dI * (x - τ)) * secretionTerm p σx G τ := fun x hx ↦ by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      integrating_factor_variation p.hL.le continuous_const
        (continuous_secretionTerm p hσ_cont G) hdI hx
  have hi0_eq : iExt 0 = steadyBoundaryI0 p σx G := by
    have hL_id := hiExt_eq p.L (right_mem_Icc.mpr p.hL.le)
    have hbc_ext : iExt p.L = p.α₂ * iExt 0 := by
      dsimp only [iExt]; rw [extendDom_of_mem, extendDom_of_mem]; exact hbcI
    rw [hbc_ext] at hL_id; unfold steadyBoundaryI0
    rw [eq_div_iff (denomI_pos p hα₂).ne']; linarith
  have hI_eq : I = steadyIntegralI p σx G := by
    ext y; rw [steadyIntegralI_apply p hσ_cont G y]
    have hy_id := hiExt_eq y.1 y.2; rw [hi0_eq] at hy_id
    have hy_lhs : iExt y.1 = I y := extendDom_of_mem p.hL.le I y.2
    rw [hy_lhs] at hy_id; exact hy_id
  have hgExt_op : ∀ x ∈ Icc (0 : ℝ) p.L, gExt x =
      gExt 0 * expNegI p σx G 0 x + p.gIn * ∫ τ in (0 : ℝ)..x, expNegI p σx G τ x := by
    intro x hx
    have hdG' : ∀ t ∈ Icc (0 : ℝ) p.L, HasDerivWithinAt gExt
        (p.gIn - (p.a * steadyIntegralIFun p σx G t) * gExt t) (Icc (0 : ℝ) p.L) t := fun t ht ↦ by
      have hi_val : iExt t = steadyIntegralIFun p σx G t := by
        dsimp only [iExt]
        rw [extendDom_of_mem p.hL.le I ht, hI_eq, steadyIntegralI_apply p hσ_cont G ⟨t, ht⟩]
      convert hdG t ht using 1; rw [hi_val]; ring
    simpa [expNegI, intervalIntegral.integral_const_mul, mul_comm p.gIn] using
      integrating_factor_variation p.hL.le
        (continuous_const.mul (continuous_steadyIntegralIFun p hσ_cont G)) continuous_const hdG' hx
  have hg0_eq : gExt 0 = steadyBoundaryG0 p σx G := by
    have hL_id := hgExt_op p.L (right_mem_Icc.mpr p.hL.le)
    have hbc_ext : gExt p.L = p.α₁ * gExt 0 := by
      dsimp only [gExt]; rw [extendDom_of_mem, extendDom_of_mem]; exact hbcG
    rw [hbc_ext] at hL_id; unfold steadyBoundaryG0
    have hne : p.α₁ - expNegI p σx G 0 p.L ≠ 0 := by
      intro hzero
      have hexp_eq : expNegI p σx G 0 p.L = p.α₁ := by linarith
      have hint_zero : p.gIn * ∫ τ in (0 : ℝ)..p.L, expNegI p σx G τ p.L = 0 := by
        rw [hexp_eq] at hL_id; linarith
      have hint_pos : 0 < p.gIn * ∫ τ in (0 : ℝ)..p.L, expNegI p σx G τ p.L :=
        mul_pos p.hgIn (integral_pos_of_pos p.hL
          (continuous_exp_neg_integral_I p hσ_cont G p.L) fun _ ↦ Real.exp_pos _)
      linarith
    rw [eq_div_iff hne]; linarith
  refine ⟨hI_eq, ?_⟩; ext y; rw [steadyIntegralOp_apply p hσ_cont G y]
  have hy_id := hgExt_op y.1 y.2; rw [hg0_eq] at hy_id
  have hy_lhs : gExt y.1 = G y := extendDom_of_mem p.hL.le G y.2
  rw [hy_lhs] at hy_id; exact hy_id.symm

/-! ### Source formula counterexamples (`\eqref{eqn:G_0}`, `\eqref{eqn:I_0}`) -/

/-- Erratum witness for `\eqref{eqn:G_0}`: for `unitParams` (`α₁ = 2, L = 1, G_in = 1, a = 1`) and
constant `I ≡ 1`, the source denominator `α₁ - exp(∫_0^1 1 ds) = 2 - e < 0` makes the printed
formula for `G₀` strictly negative (violating `G(0) > 0`), whereas the repaired denominator
`α₁ - exp(-a ∫_0^1 1 ds) = 2 - e⁻¹ > 0` yields `G₀ > 0` and satisfies `G(1) = α₁ G(0)`. -/
theorem source_G0_formula_counterexample :
    let p := unitParams
    let I_const : ℝ → ℝ := fun _ ↦ 1
    let sourceG0 := (p.gIn * ∫ τ in (0 : ℝ)..p.L, Real.exp (-(∫ s in τ..p.L, I_const s))) /
      (p.α₁ - Real.exp (∫ s in (0 : ℝ)..p.L, I_const s))
    let repairedG0 := (p.gIn * ∫ τ in (0 : ℝ)..p.L, Real.exp (-p.a * ∫ s in τ..p.L, I_const s)) /
      (p.α₁ - Real.exp (-p.a * ∫ s in (0 : ℝ)..p.L, I_const s))
    sourceG0 < 0 ∧ 0 < repairedG0 ∧
      repairedG0 * Real.exp (-p.a * ∫ s in (0 : ℝ)..p.L, I_const s) +
        p.gIn * ∫ τ in (0 : ℝ)..p.L, Real.exp (-p.a * ∫ s in τ..p.L, I_const s) =
        p.α₁ * repairedG0 := by
  dsimp only
  have hunit : unitParams.L = 1 ∧ unitParams.α₁ = 2 ∧ unitParams.gIn = 1 ∧ unitParams.a = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [hunit.1, hunit.2.1, hunit.2.2.1, hunit.2.2.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul, sub_zero]
  have hnum_pos : 0 < ∫ τ in (0 : ℝ)..(1 : ℝ), Real.exp (-(1 - τ)) :=
    integral_pos_of_pos zero_lt_one (by fun_prop) fun _ ↦ Real.exp_pos _
  have hnum_rep_pos : 0 < ∫ τ in (0 : ℝ)..(1 : ℝ), Real.exp (-(1 : ℝ) * (1 - τ)) :=
    integral_pos_of_pos zero_lt_one (by fun_prop) fun _ ↦ Real.exp_pos _
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_rep_pos : 0 < (2 : ℝ) - Real.exp (-1) := by linarith
  exact ⟨div_neg_of_pos_of_neg hnum_pos (by linarith), div_pos hnum_rep_pos hden_rep_pos,
    boundary_ratio_id hden_rep_pos.ne'⟩

/-- Erratum witness for `\eqref{eqn:I_0}`: for `α₁ = 3, α₂ = 2, L = 1, d_i = 1, b = 1, σ = 1` and
constant `σ(s) = 1, G(s) = 1, I(s) = 1`, evaluating `\eqref{eqn:I_0}` at `x = L` with the printed
denominator `α₁ - exp(-∫_0^L I)` gives a value strictly smaller than `steadyBoundaryI0` and fails
the boundary condition `I(L) = α₂ I(0)`, whereas `steadyIntegralIFun` satisfies `I(L) = α₂ I(0)`. -/
theorem source_I0_formula_counterexample :
    let p : Params := ⟨1, 1, 1, 1, 1, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let σx : Domain p.L → ℝ := fun _ ↦ 1
    let G : SpaceX p.L := BoundedContinuousFunction.const (Domain p.L) 1
    let sourceI0 := (∫ s in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s) /
      (p.α₁ - Real.exp (-∫ _ in (0 : ℝ)..p.L, (1 : ℝ)))
    sourceI0 ≠ steadyBoundaryI0 p σx G ∧
      sourceI0 * Real.exp (-p.dI * p.L) +
        (∫ s in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s) ≠
        p.α₂ * sourceI0 ∧
      steadyIntegralIFun p σx G p.L = p.α₂ * steadyIntegralIFun p σx G 0 := by
  dsimp only
  set p : Params := ⟨1, 1, 1, 1, 1, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  set σx : Domain p.L → ℝ := fun _ ↦ 1
  set G : SpaceX p.L := BoundedContinuousFunction.const (Domain p.L) 1
  have hnum_pos : 0 < ∫ s in (0 : ℝ)..p.L,
      Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s :=
    integral_pos_of_pos p.hL ((continuous_exp_neg_sub p.dI p.L).mul
      (continuous_secretionTerm p continuous_const G))
      fun _ ↦ mul_pos (Real.exp_pos _) (secretionTerm_pos p (fun _ ↦ zero_lt_one)
        (fun _ ↦ zero_lt_one) _)
  have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_src : (p.α₁ - Real.exp (-∫ _ in (0 : ℝ)..p.L, (1 : ℝ))) = 3 - Real.exp (-1) := by
    simp [p]
  have hden_rep : (p.α₂ - Real.exp (-p.dI * p.L)) = 2 - Real.exp (-1) := by simp [p]
  have hlt : (∫ s in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s) /
      (p.α₁ - Real.exp (-∫ _ in (0 : ℝ)..p.L, (1 : ℝ))) < steadyBoundaryI0 p σx G := by
    unfold steadyBoundaryI0; rw [hden_src, hden_rep]
    exact div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)
  refine ⟨hlt.ne, ?_, ?_⟩
  · intro heq
    have hbc_rep : steadyBoundaryI0 p σx G * Real.exp (-p.dI * p.L) +
        (∫ s in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s) =
        p.α₂ * steadyBoundaryI0 p σx G := by
      simpa [steadyIntegralIFun] using
        steadyIntegralIFun_length p (by norm_num : (1 : ℝ) < p.α₂) σx G
    have hdiff : (p.α₂ - Real.exp (-p.dI * p.L)) *
        ((∫ s in (0 : ℝ)..p.L, Real.exp (-p.dI * (p.L - s)) * secretionTerm p σx G s) /
          (p.α₁ - Real.exp (-∫ _ in (0 : ℝ)..p.L, (1 : ℝ))) - steadyBoundaryI0 p σx G) = 0 := by
      linear_combination hbc_rep - heq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rw [hden_rep] at h1; linarith
    · exact hlt.ne (sub_eq_zero.mp h2)
  · rw [steadyIntegralIFun_length p (by norm_num : (1 : ℝ) < p.α₂) σx G, steadyIntegralIFun_zero]

/-! ### Existence of positive steady states (Lemma 3.2) -/

/-- Closed, convex, bounded invariant subset `C = {G ∈ X | ∀ x, 0 ≤ G(x) ≤ M_G}`. -/
noncomputable def steadyInvariantSet (p : Params) : Set (SpaceX p.L) :=
  {G | ∀ x, 0 ≤ G x ∧ G x ≤ steadyMaxG p}

private lemma isClosed_steadyInvariantSet (p : Params) : IsClosed (steadyInvariantSet p) := by
  have heq : steadyInvariantSet p =
      ⋂ x : Domain p.L, {G : SpaceX p.L | 0 ≤ G x ∧ G x ≤ steadyMaxG p} := by
    ext G; simp [steadyInvariantSet]
  rw [heq]
  have heval : ∀ x : Domain p.L, Continuous fun G : SpaceX p.L ↦ G x := fun x ↦
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  exact isClosed_iInter fun x ↦ IsClosed.inter
    (isClosed_le continuous_const (heval x)) (isClosed_le (heval x) continuous_const)
private lemma convex_steadyInvariantSet (p : Params) : Convex ℝ (steadyInvariantSet p) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab x
  simp only [add_apply, smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hG₁ x).1) (mul_nonneg hb (hG₂ x).1), ?_⟩
  calc a * G₁ x + b * G₂ x ≤ a * steadyMaxG p + b * steadyMaxG p :=
        add_le_add (mul_le_mul_of_nonneg_left (hG₁ x).2 ha) (mul_le_mul_of_nonneg_left (hG₂ x).2 hb)
    _ = steadyMaxG p := by linear_combination steadyMaxG p * hab
private lemma nonempty_steadyInvariantSet (p : Params) (hα₁ : 1 < p.α₁) :
    (steadyInvariantSet p).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, by simpa using steadyMaxG_nonneg p hα₁⟩⟩
private lemma mapsTo_steadyIntegralOp (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y) :
    MapsTo (steadyIntegralOp p σx) (steadyInvariantSet p) (steadyInvariantSet p) := fun G _ y ↦ by
  rw [steadyIntegralOp_apply p hσ_cont G y]
  exact ⟨(steadyIntegralOpFun_pos p hα₁ hα₂ hσ_cont hσ_nn G y.2.1).le,
    steadyIntegralOpFun_le_steadyMaxG p hα₁ hα₂ hσ_cont hσ_nn G y.2⟩
private lemma continuousOn_steadyIntegralOp (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} {σMax : ℝ} (hσ_cont : Continuous σx) (hσ_nn : ∀ y, 0 ≤ σx y)
    (hσ_max : ∀ y, σx y ≤ σMax) :
    ContinuousOn (steadyIntegralOp p σx) (steadyInvariantSet p) := by
  have hα₁_sub : 0 < p.α₁ - 1 := by linarith
  have hα₂_sub : 0 < p.α₂ - 1 := by linarith
  have hσMax_nn := sigmaMax_nonneg p.hL.le hσ_nn hσ_max
  have hK_nn : 0 ≤ p.L ^ 3 * steadyContractionConst p σMax := by
    unfold steadyContractionConst steadyKernelConstI
    exact mul_nonneg (pow_nonneg p.hL.le 3) (mul_nonneg (mul_nonneg (mul_nonneg p.hgIn.le p.ha.le)
      (mul_nonneg (div_nonneg hσMax_nn p.hb.le)
        (add_nonneg (div_nonneg zero_le_one hα₂_sub.le) zero_le_one)))
      (add_nonneg (add_nonneg (div_nonneg zero_le_two hα₁_sub.le)
        (div_nonneg zero_le_one (sq_nonneg _))) zero_le_one))
  set K : ℝ≥0 := ⟨p.L ^ 3 * steadyContractionConst p σMax, hK_nn⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun G₁ G₂ ↦ ?_).continuous.continuousOn
  change dist (steadyIntegralOp p σx G₁) (steadyIntegralOp p σx G₂) ≤
    (p.L ^ 3 * steadyContractionConst p σMax) * dist G₁ G₂
  simpa [dist_eq_norm] using norm_steadyIntegralOp_sub_le p hα₁ hα₂ hσ_cont hσ_nn hσ_max G₁ G₂
private lemma isCompact_closure_steadyIntegralOp_image (p : Params) (hα₁ : 1 < p.α₁)
    (hα₂ : 1 < p.α₂) {σx : Domain p.L → ℝ} {σMax : ℝ} (hσ_cont : Continuous σx)
    (hσ_nn : ∀ y, 0 ≤ σx y) (hσ_max : ∀ y, σx y ≤ σMax) :
    IsCompact (closure (steadyIntegralOp p σx '' steadyInvariantSet p)) := by
  refine BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) (steadyMaxG p)) isCompact_Icc
    (steadyIntegralOp p σx '' steadyInvariantSet p) ?_ ?_
  · rintro f y ⟨G, hG, rfl⟩; exact mapsTo_steadyIntegralOp p hα₁ hα₂ hσ_cont hσ_nn hG y
  · intro y u hu
    obtain ⟨ε, hε, hball⟩ := Metric.mem_uniformity_dist.mp hu
    set L_lip := p.gIn + p.a * steadyMaxG p * steadyMaxI p σMax
    have hL_pos : 0 < L_lip := by
      have hMG := steadyMaxG_nonneg p hα₁
      have hMI := steadyMaxI_nonneg p hα₂ (sigmaMax_nonneg p.hL.le hσ_nn hσ_max)
      have : 0 ≤ p.a * steadyMaxG p * steadyMaxI p σMax := mul_nonneg (mul_nonneg p.ha.le hMG) hMI
      linarith [p.hgIn]
    filter_upwards [Metric.ball_mem_nhds y (div_pos hε hL_pos)] with y' hy' f
    obtain ⟨G, -, hfG⟩ := f.2; rw [← hfG]; refine hball ?_
    rw [Real.dist_eq, steadyIntegralOp_apply p hσ_cont G y, steadyIntegralOp_apply p hσ_cont G y']
    have hdist_sub : |y.1 - y'.1| < ε / L_lip := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hy'
    calc |steadyIntegralOpFun p σx G y.1 - steadyIntegralOpFun p σx G y'.1|
        ≤ L_lip * |y.1 - y'.1| :=
          abs_steadyIntegralOpFun_spatial_lip p hα₁ hα₂ hσ_cont hσ_nn hσ_max G y.2 y'.2
      _ < L_lip * (ε / L_lip) := mul_lt_mul_of_pos_left hdist_sub hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- **Lemma 3.2 (`\label{lem:existstate}`, Appendix A.2)**: Whenever `α₁ > 1`, `α₂ > 1`, and
`σ(x)` is continuous and strictly positive on `[0, L]`, the steady-state BVP `\eqref{steadyEqua}`
has at least one strictly positive solution `(G, I)`. -/
theorem exists_positive_steadyState (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) {σMin σMax : ℝ} (hσMin : 0 < σMin)
    (hσ_bd : ∀ y, σMin ≤ σx y ∧ σx y ≤ σMax) :
    ∃ G I : SpaceX p.L, (∀ y, 0 < G y) ∧ (∀ y, 0 < I y) ∧ IsSteadyStateBVP p σx G I := by
  have hσ_nn : ∀ y, 0 ≤ σx y := fun y ↦ le_trans hσMin.le (hσ_bd y).1
  have hσ_max : ∀ y, σx y ≤ σMax := fun y ↦ (hσ_bd y).2
  obtain ⟨G, -, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_steadyInvariantSet p) (convex_steadyInvariantSet p)
    (nonempty_steadyInvariantSet p hα₁)
    (continuousOn_steadyIntegralOp p hα₁ hα₂ hσ_cont hσ_nn hσ_max)
    (mapsTo_steadyIntegralOp p hα₁ hα₂ hσ_cont hσ_nn)
    (isCompact_closure_steadyIntegralOp_image p hα₁ hα₂ hσ_cont hσ_nn hσ_max)
  obtain ⟨hG_pos, hI_pos, hbvp⟩ :=
    fixedPt_steadyIntegralOp_isSteadyStateBVP p hα₁ hα₂ hσ_cont hσMin hσ_bd hfix
  exact ⟨G, steadyIntegralI p σx G, hG_pos, hI_pos, hbvp⟩

/-! ### Uniqueness of positive steady states for small `L` (Lemma 3.3) -/

/-- **Lemma 3.3 (`\label{lem:steadyuniq}`, Appendix A.3)**: Under the hypotheses of Lemma 3.2, if
`L ≤ 1` and `L * steadyContractionConst p σMax < 1`, then `\eqref{steadyEqua}` has at most one
positive steady-state solution `(G, I)`. -/
theorem unique_positive_steadyState_of_small_L (p : Params) (hα₁ : 1 < p.α₁) (hα₂ : 1 < p.α₂)
    {σx : Domain p.L → ℝ} (hσ_cont : Continuous σx) {σMin σMax : ℝ} (hσMin : 0 < σMin)
    (hσ_bd : ∀ y, σMin ≤ σx y ∧ σx y ≤ σMax) (hL_le : p.L ≤ 1)
    (hsmall : p.L * steadyContractionConst p σMax < 1)
    {G₁ I₁ G₂ I₂ : SpaceX p.L}
    (hbvp₁ : IsSteadyStateBVP p σx G₁ I₁) (hbvp₂ : IsSteadyStateBVP p σx G₂ I₂) :
    G₁ = G₂ ∧ I₁ = I₂ := by
  have hσ_nn : ∀ y, 0 ≤ σx y := fun y ↦ le_trans hσMin.le (hσ_bd y).1
  have hσ_max : ∀ y, σx y ≤ σMax := fun y ↦ (hσ_bd y).2
  have hσMax : 0 < σMax := lt_of_lt_of_le hσMin
    ((hσ_bd ⟨0, left_mem_Icc.mpr p.hL.le⟩).1.trans (hσ_bd ⟨0, left_mem_Icc.mpr p.hL.le⟩).2)
  obtain ⟨hI₁_eq, hG₁_fix⟩ := isSteadyStateBVP_fixedPt p hα₂ hσ_cont hbvp₁
  obtain ⟨hI₂_eq, hG₂_fix⟩ := isSteadyStateBVP_fixedPt p hα₂ hσ_cont hbvp₂
  have hK_pos := steadyContractionConst_pos p hα₁ hα₂ hσMax
  have hL3_le : p.L ^ 3 ≤ p.L := by nlinarith [p.hL, sq_nonneg p.L, sq_nonneg (1 - p.L)]
  have hq_lt : p.L ^ 3 * steadyContractionConst p σMax < 1 :=
    (mul_le_mul_of_nonneg_right hL3_le hK_pos.le).trans_lt hsmall
  have hnorm_le : ‖G₁ - G₂‖ ≤ (p.L ^ 3 * steadyContractionConst p σMax) * ‖G₁ - G₂‖ := by
    calc ‖G₁ - G₂‖ = ‖steadyIntegralOp p σx G₁ - steadyIntegralOp p σx G₂‖ := by
          rw [hG₁_fix, hG₂_fix]
      _ ≤ (p.L ^ 3 * steadyContractionConst p σMax) * ‖G₁ - G₂‖ :=
          norm_steadyIntegralOp_sub_le p hα₁ hα₂ hσ_cont hσ_nn hσ_max G₁ G₂
  have hG_eq : G₁ = G₂ := by rw [← sub_eq_zero, ← norm_eq_zero]; nlinarith [norm_nonneg (G₁ - G₂)]
  refine ⟨hG_eq, ?_⟩; rw [hI₁_eq, hI₂_eq, hG_eq]

/-- **Non-vacuity witness for Lemmas 3.2 and 3.3**: for concrete parameters (`α₁ = 2 > 1`,
`α₂ = 2 > 1`, `L = 1/100 ≤ 1`) and constant secretion rate `σ(x) ≡ 1` (`1/2 ≤ σ(x) ≤ 1`),
`L * steadyContractionConst p 1 < 1` holds and there exists a unique strictly positive steady
state `(G, I)` satisfying `IsSteadyStateBVP p σx G I`. -/
theorem steadyStateExistence_and_uniqueness_witness :
    let p : Params :=
      { L := 1 / 100, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 1, α₁ := 2, α₂ := 2,
        hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
        hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
        hα₁ := by norm_num, hα₂ := by norm_num }
    let σx : Domain p.L → ℝ := fun _ ↦ 1
    1 < p.α₁ ∧ 1 < p.α₂ ∧ p.L ≤ 1 ∧ p.L * steadyContractionConst p 1 < 1 ∧
      ∃ G I : SpaceX p.L,
        (∀ y, 0 < G y) ∧ (∀ y, 0 < I y) ∧ IsSteadyStateBVP p σx G I ∧
        ∀ G' I' : SpaceX p.L, IsSteadyStateBVP p σx G' I' → G' = G ∧ I' = I := by
  intro p σx
  have hα₁ : 1 < p.α₁ := by dsimp only [p]; norm_num
  have hα₂ : 1 < p.α₂ := by dsimp only [p]; norm_num
  have hL_le : p.L ≤ 1 := by dsimp only [p]; norm_num
  have hsmall : p.L * steadyContractionConst p 1 < 1 := by
    simp only [steadyContractionConst, steadyKernelConstI, p]
    norm_num
  have hσ_cont : Continuous σx := continuous_const
  have hσ_bd : ∀ y, (1 / 2 : ℝ) ≤ σx y ∧ σx y ≤ 1 := fun _ ↦ by dsimp only [σx]; norm_num
  obtain ⟨G, I, hG_pos, hI_pos, hbvp⟩ :=
    exists_positive_steadyState p hα₁ hα₂ hσ_cont (by norm_num) hσ_bd
  refine ⟨hα₁, hα₂, hL_le, hsmall, G, I, hG_pos, hI_pos, hbvp, fun G' I' hbvp' ↦ ?_⟩
  exact unique_positive_steadyState_of_small_L p hα₁ hα₂ hσ_cont (by norm_num) hσ_bd
    hL_le hsmall hbvp' hbvp

end Papers.arxiv_2406_00458
