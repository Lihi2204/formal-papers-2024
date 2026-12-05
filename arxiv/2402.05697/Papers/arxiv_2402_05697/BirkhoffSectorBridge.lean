module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.BirkhoffSectorSolutions
public import Papers.arxiv_2402_05697.SectorAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Construction of Birkhoff Sector Fundamental Systems `HasBirkhoffSectorFSS`

This module unconditionally constructs `canonicalBirkhoffSectorFSS L : HasBirkhoffSectorFSS L`
for any regular discontinuous Sturm–Liouville operator `L : JumpSturmLiouville`
(`[IsRegularJumpSL L]`) by combining the upper-half-plane Volterra–Fredholm contraction solution
`birkhoffBaseY` from `BirkhoffSectorSolutions` with spatial reversal `x ↦ c + d - x` and
sign flips `(ρ, a) ↦ (-ρ, ±a)`, following V. A. Yurko, *"Global Solution of the Inverse
Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `birkhoffLowerY`, `birkhoffLowerY'`: lower-half-plane normalized Birkhoff solution and spatial
  derivative on `[c, d]` for `Im(ρ a) ≤ 0` and `birkhoffRhoMin q a c d ≤ ‖ρ‖`.
* `birkhoffLower_isIntervalODESol`, `birkhoffLower_asymptotics`,
  `continuousOn_birkhoffLowerY_prod`, `continuousOn_birkhoffLowerY'_prod`,
  `differentiableOn_birkhoffLowerY`, `differentiableOn_birkhoffLowerY'`: ODE satisfaction,
  uniform `1 + O(1/ρ)` asymptotics, joint continuity, and holomorphicity of `birkhoffLowerY`.
* `birkhoffBranchY`, `birkhoffBranchY'`: unified two-branch (`k : Fin 2`, `±a`) and two-half-plane
  (`upper : Bool`) Birkhoff solution and derivative on `[c, d]`.
* `canonicalBirkhoffSectorFSS`, `exists_hasBirkhoffSectorFSS`: unconditional construction and
  existence theorem for `HasBirkhoffSectorFSS L`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 147–162: Birkhoff-type
  fundamental systems `{e_k(x, ρ)}` on `[0, b]` and `{E_k(x, ρ)}` on `[b, T]` on each sector
  `S_j`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Lower-Half-Plane Birkhoff Solution via Spatial Reversal -/

/-- Closed lower-half-plane domain `{ρ ∈ ℂ | Im(ρ a) ≤ 0 ∧ birkhoffRhoMin q a c d ≤ ‖ρ‖}`. -/
@[expose]
def birkhoffLowerDomain (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) : Set ℂ :=
  {ρ : ℂ | (ρ * a).im ≤ 0 ∧ birkhoffRhoMin q a c d ≤ ‖ρ‖}

/-- Open lower-half-plane domain `{ρ ∈ ℂ | Im(ρ a) < 0 ∧ birkhoffRhoMin q a c d < ‖ρ‖}`. -/
@[expose]
def birkhoffLowerOpenDomain (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) : Set ℂ :=
  {ρ : ℂ | (ρ * a).im < 0 ∧ birkhoffRhoMin q a c d < ‖ρ‖}

theorem birkhoffLowerOpenDomain_subset (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    birkhoffLowerOpenDomain q a c d ⊆ birkhoffLowerDomain q a c d :=
  fun _ h ↦ ⟨h.1.le, h.2.le⟩

private lemma neg_mem_birkhoffUpperDomain {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hρ : ρ ∈ birkhoffLowerDomain q a c d) :
    -ρ ∈ birkhoffUpperDomain (fun s ↦ q (c + d - s)) a c d := by
  refine ⟨?_, ?_⟩
  · rw [neg_mul, Complex.neg_im, neg_nonneg]; exact hρ.1
  · rw [birkhoffRhoMin_rev, norm_neg]; exact hρ.2

private lemma neg_mem_birkhoffUpperOpenDomain {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hρ : ρ ∈ birkhoffLowerOpenDomain q a c d) :
    -ρ ∈ birkhoffUpperOpenDomain (fun s ↦ q (c + d - s)) a c d := by
  refine ⟨?_, ?_⟩
  · rw [neg_mul, Complex.neg_im, neg_pos]; exact hρ.1
  · rw [birkhoffRhoMin_rev, norm_neg]; exact hρ.2

private lemma intervalIntegrable_rev {q : ℝ → ℂ} {c d : ℝ}
    (hq : IntervalIntegrable q volume c d) :
    IntervalIntegrable (fun s ↦ q (c + d - s)) volume c d := by
  simpa [add_sub_cancel_left, add_sub_cancel_right] using (hq.comp_sub_left (c + d)).symm

/-- Lower-half-plane normalized Birkhoff solution `y(ρ, x)` on `[c, d]` for `Im(ρ a) ≤ 0` and
`birkhoffRhoMin q a c d ≤ ‖ρ‖`. -/
@[expose]
def birkhoffLowerY (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
    birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x)

/-- Spatial derivative `y'(ρ, x)` of the lower-half-plane Birkhoff solution on `[c, d]`. -/
@[expose]
def birkhoffLowerY' (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  -Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
    birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x)

theorem birkhoffLowerY_def (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) :
    birkhoffLowerY q a c d ρ x =
      Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) := rfl

theorem birkhoffLowerY'_def (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) :
    birkhoffLowerY' q a c d ρ x =
      -Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) := rfl

private lemma isIntervalODESol_rev_scale {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    (hq : IntervalIntegrable q volume c d) (α : ℂ) {y y' : ℝ → ℂ}
    (hy : IsIntervalODESol (fun s ↦ q (c + d - s)) a lam c d y y') :
    IsIntervalODESol q a lam c d
      (fun x ↦ α * y (c + d - x)) (fun x ↦ -α * y' (c + d - x)) := by
  obtain ⟨hy_cont, hy'_cont, hy_deriv, hy_int⟩ := hy
  have hmap : MapsTo (fun x ↦ c + d - x) (Icc c d) (Icc c d) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨continuousOn_const.mul (hy_cont.comp (continuous_const.sub continuous_id).continuousOn
      hmap),
    continuousOn_const.mul (hy'_cont.comp (continuous_const.sub continuous_id).continuousOn
      hmap),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub_deriv : HasDerivWithinAt (fun u : ℝ ↦ c + d - u) (-1) (Icc c d) x := by
      simpa using (hasDerivWithinAt_id x (Icc c d)).const_sub (c + d)
    have hcomp := (hy_deriv (c + d - x) (hmap hx)).scomp x hsub_deriv hmap
    exact (hcomp.const_mul α).congr_deriv (by simp)
  · have hcd : c ≤ d := hx.1.trans hx.2
    have h_rev := hy_int (c + d - x) (hmap hx)
    have h_end := hy_int d (right_mem_Icc.mpr hcd)
    have hf_int : IntervalIntegrable (fun s ↦ (q (c + d - s) - lam * a ^ 2) * y s)
        volume c d := by
      have hy_u : ContinuousOn y (uIcc c d) := by rwa [uIcc_of_le hcd]
      exact ((intervalIntegrable_rev hq).sub intervalIntegrable_const).mul_continuousOn hy_u
    have h_comp : (∫ t in c..x, (q t - lam * a ^ 2) * (α * y (c + d - t))) =
        α * ∫ s in (c + d - x)..d, (q (c + d - s) - lam * a ^ 2) * y s := by
      have h_mul : (fun t ↦ (q t - lam * a ^ 2) * (α * y (c + d - t))) =
          fun t ↦ α * ((q t - lam * a ^ 2) * y (c + d - t)) := by
        ext t; ring
      rw [h_mul, intervalIntegral.integral_const_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s ↦ (q (c + d - s) - lam * a ^ 2) * y s) (c + d) (a := c) (b := x)
      simp only [add_sub_cancel_left, sub_sub_cancel] at hsub
      exact hsub
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le (hmap hx).1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl (hmap hx).2))
      (hf_int.mono_set (by
        rw [uIcc_of_le (hmap hx).2, uIcc_of_le hcd]; exact Icc_subset_Icc (hmap hx).1 le_rfl))
    rw [h_comp]
    simp only [add_sub_cancel_left]
    linear_combination α * (h_end - h_rev - h_adj)

/-- The lower-half-plane Birkhoff solution `(birkhoffLowerY, birkhoffLowerY')` solves
`-y'' + q(x) y = ρ^2 a^2 y` in Carathéodory integral form on `[c, d]`. -/
theorem birkhoffLower_isIntervalODESol {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (hρ : ρ ∈ birkhoffLowerDomain q a c d) :
    IsIntervalODESol q a (ρ ^ 2) c d
      (birkhoffLowerY q a c d ρ) (birkhoffLowerY' q a c d ρ) := by
  have hbase := birkhoffBase_isIntervalODESol hcd (intervalIntegrable_rev hq) ha
    (neg_mem_birkhoffUpperDomain hρ)
  rw [neg_sq] at hbase
  exact isIntervalODESol_rev_scale hq
    (Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ))) hbase

/-- Uniform `O(1 / ‖ρ‖)` asymptotics of `birkhoffLowerY` and `birkhoffLowerY'` on `[c, d]`. -/
theorem birkhoffLower_asymptotics {q : ℝ → ℂ} {a : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ∃ C ≥ 0, ∀ ρ ∈ birkhoffLowerDomain q a c d, ∀ x ∈ Icc c d,
      ‖birkhoffLowerY q a c d ρ x *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ ∧
      ‖birkhoffLowerY' q a c d ρ x / (Complex.I * ρ * a) *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨C, hC, hbase⟩ := birkhoffBase_asymptotics hcd (intervalIntegrable_rev hq) ha
  refine ⟨C, hC, fun ρ hρ x hx ↦ ?_⟩
  have hx_rev : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨h1, h2⟩ := hbase (-ρ) (neg_mem_birkhoffUpperDomain hρ) (c + d - x) hx_rev
  rw [norm_neg] at h1 h2
  have hexp_eq :
      Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (-ρ) * a * ((c + d - x - c : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have h_lhs :
        birkhoffLowerY q a c d ρ x * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1 =
        birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) *
          Complex.exp (-Complex.I * (-ρ) * a * ((c + d - x - c : ℝ) : ℂ)) - 1 := by
      rw [birkhoffLowerY_def]
      calc Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
              birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1
        = birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) *
            (Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) - 1 := by ring
        _ = _ := by rw [hexp_eq]
    rwa [h_lhs]
  · have h_lhs :
        birkhoffLowerY' q a c d ρ x / (Complex.I * ρ * a) *
            Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1 =
        birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) /
            (Complex.I * (-ρ) * a) *
            Complex.exp (-Complex.I * (-ρ) * a * ((c + d - x - c : ℝ) : ℂ)) - 1 := by
      rw [birkhoffLowerY'_def]
      have hneg_den : Complex.I * (-ρ) * a = -(Complex.I * ρ * a) := by ring
      rw [hneg_den, div_neg, neg_mul, neg_div]
      calc -(Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
              birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) /
              (Complex.I * ρ * a)) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1
        = -(birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) /
            (Complex.I * ρ * a)) *
            (Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) - 1 := by ring
        _ = _ := by rw [hexp_eq]
    rwa [h_lhs]

/-- Joint continuity of `(ρ, x) ↦ birkhoffLowerY q a c d ρ x` on
`birkhoffLowerDomain q a c d ×ˢ Icc c d`. -/
theorem continuousOn_birkhoffLowerY_prod {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ birkhoffLowerY q a c d p.1 p.2)
      (birkhoffLowerDomain q a c d ×ˢ Icc c d) := by
  have heq : (fun p : ℂ × ℝ ↦ birkhoffLowerY q a c d p.1 p.2) =
      fun p ↦ Complex.exp (Complex.I * p.1 * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-p.1) (c + d - p.2) := by
    ext p; exact birkhoffLowerY_def q a c d p.1 p.2
  rw [heq]
  have hexp : Continuous (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * p.1 * a * ((d - c : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_const).mul
      continuous_const)
  have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (-p.1, c + d - p.2))
      (birkhoffLowerDomain q a c d ×ˢ Icc c d)
      (birkhoffUpperDomain (fun s ↦ q (c + d - s)) a c d ×ˢ Icc c d) :=
    fun p hp ↦ ⟨neg_mem_birkhoffUpperDomain hp.1,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hcomp := (continuousOn_birkhoffBaseY_prod hcd (intervalIntegrable_rev hq) ha).comp
    (continuous_fst.neg.prodMk (continuous_const.sub continuous_snd)).continuousOn hmaps
  exact hexp.continuousOn.mul hcomp

/-- Joint continuity of `(ρ, x) ↦ birkhoffLowerY' q a c d ρ x` on
`birkhoffLowerDomain q a c d ×ˢ Icc c d`. -/
theorem continuousOn_birkhoffLowerY'_prod {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ birkhoffLowerY' q a c d p.1 p.2)
      (birkhoffLowerDomain q a c d ×ˢ Icc c d) := by
  have heq : (fun p : ℂ × ℝ ↦ birkhoffLowerY' q a c d p.1 p.2) =
      fun p ↦ -Complex.exp (Complex.I * p.1 * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-p.1) (c + d - p.2) := by
    ext p; exact birkhoffLowerY'_def q a c d p.1 p.2
  rw [heq]
  have hexp : Continuous (fun p : ℂ × ℝ ↦
      -Complex.exp (Complex.I * p.1 * a * ((d - c : ℝ) : ℂ))) :=
    (Complex.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_const).mul
      continuous_const)).neg
  have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (-p.1, c + d - p.2))
      (birkhoffLowerDomain q a c d ×ˢ Icc c d)
      (birkhoffUpperDomain (fun s ↦ q (c + d - s)) a c d ×ˢ Icc c d) :=
    fun p hp ↦ ⟨neg_mem_birkhoffUpperDomain hp.1,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hcomp := (continuousOn_birkhoffBaseY'_prod hcd (intervalIntegrable_rev hq) ha).comp
    (continuous_fst.neg.prodMk (continuous_const.sub continuous_snd)).continuousOn hmaps
  exact hexp.continuousOn.mul hcomp

/-- Holomorphicity of `ρ ↦ birkhoffLowerY q a c d ρ x` on `birkhoffLowerOpenDomain q a c d`. -/
theorem differentiableOn_birkhoffLowerY {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (x : ℝ) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffLowerY q a c d ρ x)
      (birkhoffLowerOpenDomain q a c d) := by
  have heq : (fun ρ ↦ birkhoffLowerY q a c d ρ x) =
      fun ρ ↦ Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) := by
    ext ρ; exact birkhoffLowerY_def q a c d ρ x
  rw [heq]
  have hexp : Differentiable ℂ
      (fun ρ ↦ Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ))) :=
    (((differentiable_id.const_mul Complex.I).mul_const a).mul_const
      ((d - c : ℝ) : ℂ)).cexp
  have hcomp : DifferentiableOn ℂ
      (fun ρ ↦ birkhoffBaseY (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x))
      (birkhoffLowerOpenDomain q a c d) :=
    (differentiableOn_birkhoffBaseY hcd (intervalIntegrable_rev hq) ha (c + d - x)).comp
      differentiable_neg.differentiableOn fun _ hρ ↦ neg_mem_birkhoffUpperOpenDomain hρ
  exact hexp.differentiableOn.mul hcomp

/-- Holomorphicity of `ρ ↦ birkhoffLowerY' q a c d ρ x` on `birkhoffLowerOpenDomain q a c d` for
`x ∈ Icc c d`. -/
theorem differentiableOn_birkhoffLowerY' {q : ℝ → ℂ} {a : ℂ} {c d x : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (hx : x ∈ Icc c d) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffLowerY' q a c d ρ x)
      (birkhoffLowerOpenDomain q a c d) := by
  have heq : (fun ρ ↦ birkhoffLowerY' q a c d ρ x) =
      fun ρ ↦ -Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ)) *
        birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x) := by
    ext ρ; exact birkhoffLowerY'_def q a c d ρ x
  rw [heq]
  have hexp : Differentiable ℂ
      (fun ρ ↦ -Complex.exp (Complex.I * ρ * a * ((d - c : ℝ) : ℂ))) :=
    (((differentiable_id.const_mul Complex.I).mul_const a).mul_const
      ((d - c : ℝ) : ℂ)).cexp.neg
  have hx_rev : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp : DifferentiableOn ℂ
      (fun ρ ↦ birkhoffBaseY' (fun s ↦ q (c + d - s)) a c d (-ρ) (c + d - x))
      (birkhoffLowerOpenDomain q a c d) :=
    (differentiableOn_birkhoffBaseY' hcd (intervalIntegrable_rev hq) ha hx_rev).comp
      differentiable_neg.differentiableOn fun _ hρ ↦ neg_mem_birkhoffUpperOpenDomain hρ
  exact hexp.differentiableOn.mul hcomp

/-! ### Part 2: Unified Sign-Flipped Birkhoff Branch on `[c, d]` -/

/-- Unified Birkhoff solution branch on `[c, d]` indexed by `upper : Bool` (`true` for
`Im(ρ a') ≥ 0`, `false` for `Im(ρ a') ≤ 0`) and `k : Fin 2` (`0` for `+a`, `1` for `-a`). -/
@[expose]
def birkhoffBranchY (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (upper : Bool) (k : Fin 2)
    (ρ : ℂ) (x : ℝ) : ℂ :=
  let a' : ℂ := (if k = 0 then (1 : ℂ) else -1) * a
  if upper then birkhoffBaseY q a' c d ρ x else birkhoffLowerY q a' c d ρ x

/-- Spatial derivative of `birkhoffBranchY` on `[c, d]`. -/
@[expose]
def birkhoffBranchY' (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (upper : Bool) (k : Fin 2)
    (ρ : ℂ) (x : ℝ) : ℂ :=
  let a' : ℂ := (if k = 0 then (1 : ℂ) else -1) * a
  if upper then birkhoffBaseY' q a' c d ρ x else birkhoffLowerY' q a' c d ρ x

private lemma isIntervalODESol_neg_a {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ} {y y' : ℝ → ℂ}
    (h : IsIntervalODESol q (-a) lam c d y y') :
    IsIntervalODESol q a lam c d y y' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ ?_⟩
  have hx' := h.2.2.2 x hx
  rwa [neg_sq] at hx'

private lemma birkhoffRhoMin_signed (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (k : Fin 2) :
    birkhoffRhoMin q ((if k = 0 then (1 : ℂ) else -1) * a) c d = birkhoffRhoMin q a c d := by
  fin_cases k <;> simp [birkhoffRhoMin_neg]

private lemma signed_a_ne_zero {a : ℂ} (ha : a ≠ 0) (k : Fin 2) :
    (if k = 0 then (1 : ℂ) else -1) * a ≠ 0 := by
  fin_cases k <;> simp [ha]

private lemma birkhoffBranch_isIntervalODESol {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (upper : Bool) (k : Fin 2)
    (him : if upper then 0 ≤ (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im
      else (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im ≤ 0)
    (hnorm : birkhoffRhoMin q a c d ≤ ‖ρ‖) :
    IsIntervalODESol q a (ρ ^ 2) c d
      (birkhoffBranchY q a c d upper k ρ) (birkhoffBranchY' q a c d upper k ρ) := by
  set a' : ℂ := (if k = 0 then (1 : ℂ) else -1) * a
  have ha' : a' ≠ 0 := signed_a_ne_zero ha k
  have hnorm' : birkhoffRhoMin q a' c d ≤ ‖ρ‖ := by rwa [birkhoffRhoMin_signed]
  have hsol' : IsIntervalODESol q a' (ρ ^ 2) c d
      (birkhoffBranchY q a c d upper k ρ) (birkhoffBranchY' q a c d upper k ρ) := by
    cases upper
    · exact birkhoffLower_isIntervalODESol hcd hq ha' ⟨him, hnorm'⟩
    · exact birkhoffBase_isIntervalODESol hcd hq ha' ⟨him, hnorm'⟩
  fin_cases k
  · simpa [a'] using hsol'
  · exact isIntervalODESol_neg_a (by simpa [a'] using hsol')

private lemma birkhoffBranch_asymptotics {q : ℝ → ℂ} {a : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ∃ C ≥ 0, ∀ (upper : Bool) (k : Fin 2) (ρ : ℂ),
      (if upper then 0 ≤ (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im
        else (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im ≤ 0) →
      birkhoffRhoMin q a c d ≤ ‖ρ‖ → ∀ x ∈ Icc c d,
        let sgn : ℂ := if k = 0 then 1 else -1
        ‖birkhoffBranchY q a c d upper k ρ x *
            Complex.exp (-sgn * Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ ∧
        ‖birkhoffBranchY' q a c d upper k ρ x / (sgn * Complex.I * ρ * a) *
            Complex.exp (-sgn * Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨Cbp, hCbp, hbp⟩ := birkhoffBase_asymptotics hcd hq ha
  obtain ⟨Cbn, hCbn, hbn⟩ := birkhoffBase_asymptotics hcd hq (neg_ne_zero.mpr ha)
  obtain ⟨Clp, hClp, hlp⟩ := birkhoffLower_asymptotics hcd hq ha
  obtain ⟨Cln, hCln, hln⟩ := birkhoffLower_asymptotics hcd hq (neg_ne_zero.mpr ha)
  refine ⟨max (max Cbp Cbn) (max Clp Cln),
    le_trans hCbp (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun upper k ρ him hnorm x hx ↦ ?_⟩
  intro sgn
  have hC_ge : ∀ C₀ : ℝ, C₀ ≤ max (max Cbp Cbn) (max Clp Cln) →
      C₀ / ‖ρ‖ ≤ max (max Cbp Cbn) (max Clp Cln) / ‖ρ‖ :=
    fun C₀ hC₀ ↦ div_le_div_of_nonneg_right hC₀ (norm_nonneg _)
  have hnorm' : birkhoffRhoMin q (sgn * a) c d ≤ ‖ρ‖ := by
    rw [birkhoffRhoMin_signed]; exact hnorm
  have hexp : -sgn * Complex.I * ρ * a * ((x - c : ℝ) : ℂ) =
      -Complex.I * ρ * (sgn * a) * ((x - c : ℝ) : ℂ) := by ring
  have hden : sgn * Complex.I * ρ * a = Complex.I * ρ * (sgn * a) := by ring
  rw [hexp, hden]
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have hs : sgn = 1 := rfl
    have ha' : sgn * a = a := by simp [hs]
    rw [ha'] at him hnorm' ⊢
    cases upper
    · obtain ⟨h1, h2⟩ := hlp ρ ⟨him, hnorm'⟩ x hx
      have h1' : ‖birkhoffBranchY q a c d false ⟨0, hk⟩ ρ x *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Clp / ‖ρ‖ := by
        simpa [birkhoffBranchY] using h1
      have h2' : ‖birkhoffBranchY' q a c d false ⟨0, hk⟩ ρ x / (Complex.I * ρ * a) *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Clp / ‖ρ‖ := by
        simpa [birkhoffBranchY'] using h2
      exact ⟨h1'.trans (hC_ge _ (le_trans (le_max_left _ _) (le_max_right _ _))),
        h2'.trans (hC_ge _ (le_trans (le_max_left _ _) (le_max_right _ _)))⟩
    · obtain ⟨h1, h2⟩ := hbp ρ ⟨him, hnorm'⟩ x hx
      have h1' : ‖birkhoffBranchY q a c d true ⟨0, hk⟩ ρ x *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cbp / ‖ρ‖ := by
        simpa [birkhoffBranchY] using h1
      have h2' : ‖birkhoffBranchY' q a c d true ⟨0, hk⟩ ρ x / (Complex.I * ρ * a) *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cbp / ‖ρ‖ := by
        simpa [birkhoffBranchY'] using h2
      exact ⟨h1'.trans (hC_ge _ (le_trans (le_max_left _ _) (le_max_left _ _))),
        h2'.trans (hC_ge _ (le_trans (le_max_left _ _) (le_max_left _ _)))⟩
  · have hs : sgn = -1 := rfl
    have ha' : sgn * a = -a := by simp [hs]
    rw [ha'] at him hnorm' ⊢
    cases upper
    · obtain ⟨h1, h2⟩ := hln ρ ⟨him, hnorm'⟩ x hx
      have h1' : ‖birkhoffBranchY q a c d false ⟨1, hk⟩ ρ x *
          Complex.exp (-Complex.I * ρ * (-a) * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cln / ‖ρ‖ := by
        simpa [birkhoffBranchY] using h1
      have h2' : ‖birkhoffBranchY' q a c d false ⟨1, hk⟩ ρ x / (Complex.I * ρ * (-a)) *
          Complex.exp (-Complex.I * ρ * (-a) * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cln / ‖ρ‖ := by
        simpa [birkhoffBranchY'] using h2
      exact ⟨h1'.trans (hC_ge _ (le_trans (le_max_right _ _) (le_max_right _ _))),
        h2'.trans (hC_ge _ (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    · obtain ⟨h1, h2⟩ := hbn ρ ⟨him, hnorm'⟩ x hx
      have h1' : ‖birkhoffBranchY q a c d true ⟨1, hk⟩ ρ x *
          Complex.exp (-Complex.I * ρ * (-a) * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cbn / ‖ρ‖ := by
        simpa [birkhoffBranchY] using h1
      have h2' : ‖birkhoffBranchY' q a c d true ⟨1, hk⟩ ρ x / (Complex.I * ρ * (-a)) *
          Complex.exp (-Complex.I * ρ * (-a) * ((x - c : ℝ) : ℂ)) - 1‖ ≤ Cbn / ‖ρ‖ := by
        simpa [birkhoffBranchY'] using h2
      exact ⟨h1'.trans (hC_ge _ (le_trans (le_max_right _ _) (le_max_left _ _))),
        h2'.trans (hC_ge _ (le_trans (le_max_right _ _) (le_max_left _ _)))⟩

private lemma birkhoffBranch_differentiableOn {q : ℝ → ℂ} {a : ℂ} {c d x : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (hx : x ∈ Icc c d)
    (S : Set ℂ) (rhoStar : ℝ) (hrho : birkhoffRhoMin q a c d ≤ rhoStar)
    (upper : Bool) (k : Fin 2)
    (hS : ∀ ρ ∈ S, if upper then 0 < (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im
      else (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im < 0) :
    DifferentiableOn ℂ (fun ρ ↦ birkhoffBranchY q a c d upper k ρ x)
      (S ∩ {ρ : ℂ | rhoStar < ‖ρ‖}) ∧
    DifferentiableOn ℂ (fun ρ ↦ birkhoffBranchY' q a c d upper k ρ x)
      (S ∩ {ρ : ℂ | rhoStar < ‖ρ‖}) := by
  set a' : ℂ := (if k = 0 then (1 : ℂ) else -1) * a
  have ha' : a' ≠ 0 := signed_a_ne_zero ha k
  have hrho' : birkhoffRhoMin q a' c d ≤ rhoStar := by rwa [birkhoffRhoMin_signed]
  cases upper
  · have hsub : S ∩ {ρ : ℂ | rhoStar < ‖ρ‖} ⊆ birkhoffLowerOpenDomain q a' c d := by
      rintro ρ ⟨hρS, hρn⟩
      have him := hS ρ hρS
      simp only [Bool.false_eq_true, ↓reduceIte] at him
      exact ⟨him, hrho'.trans_lt hρn⟩
    refine ⟨?_, ?_⟩
    · simpa [birkhoffBranchY, a'] using
        (differentiableOn_birkhoffLowerY hcd hq ha' x).mono hsub
    · simpa [birkhoffBranchY', a'] using
        (differentiableOn_birkhoffLowerY' hcd hq ha' hx).mono hsub
  · have hsub : S ∩ {ρ : ℂ | rhoStar < ‖ρ‖} ⊆ birkhoffUpperOpenDomain q a' c d := by
      rintro ρ ⟨hρS, hρn⟩
      have him := hS ρ hρS
      simp only [↓reduceIte] at him
      exact ⟨him, hrho'.trans_lt hρn⟩
    refine ⟨?_, ?_⟩
    · simpa [birkhoffBranchY, a'] using
        (differentiableOn_birkhoffBaseY hcd hq ha' x).mono hsub
    · simpa [birkhoffBranchY', a'] using
        (differentiableOn_birkhoffBaseY' hcd hq ha' hx).mono hsub

private lemma birkhoffBranch_continuousOn {q : ℝ → ℂ} {a : ℂ} {c d x : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (hx : x ∈ Icc c d)
    (S : Set ℂ) (rhoStar : ℝ) (hrho : birkhoffRhoMin q a c d ≤ rhoStar)
    (upper : Bool) (k : Fin 2)
    (hS : ∀ ρ ∈ S, if upper then 0 ≤ (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im
      else (ρ * ((if k = 0 then (1 : ℂ) else -1) * a)).im ≤ 0) :
    ContinuousOn (fun ρ ↦ birkhoffBranchY q a c d upper k ρ x)
      (S ∩ {ρ : ℂ | rhoStar ≤ ‖ρ‖}) ∧
    ContinuousOn (fun ρ ↦ birkhoffBranchY' q a c d upper k ρ x)
      (S ∩ {ρ : ℂ | rhoStar ≤ ‖ρ‖}) := by
  set a' : ℂ := (if k = 0 then (1 : ℂ) else -1) * a
  have ha' : a' ≠ 0 := signed_a_ne_zero ha k
  have hrho' : birkhoffRhoMin q a' c d ≤ rhoStar := by rwa [birkhoffRhoMin_signed]
  have h_pair : ContinuousOn (fun ρ : ℂ ↦ (ρ, x)) (S ∩ {ρ : ℂ | rhoStar ≤ ‖ρ‖}) :=
    (continuous_id.prodMk continuous_const).continuousOn
  cases upper
  · have hmaps : MapsTo (fun ρ : ℂ ↦ (ρ, x)) (S ∩ {ρ : ℂ | rhoStar ≤ ‖ρ‖})
        (birkhoffLowerDomain q a' c d ×ˢ Icc c d) := by
      rintro ρ ⟨hρS, hρn⟩
      have him := hS ρ hρS
      simp only [Bool.false_eq_true, ↓reduceIte] at him
      exact ⟨⟨him, hrho'.trans hρn⟩, hx⟩
    refine ⟨?_, ?_⟩
    · simpa [birkhoffBranchY, a', Function.comp_def] using
        (continuousOn_birkhoffLowerY_prod hcd hq ha').comp h_pair hmaps
    · simpa [birkhoffBranchY', a', Function.comp_def] using
        (continuousOn_birkhoffLowerY'_prod hcd hq ha').comp h_pair hmaps
  · have hmaps : MapsTo (fun ρ : ℂ ↦ (ρ, x)) (S ∩ {ρ : ℂ | rhoStar ≤ ‖ρ‖})
        (birkhoffUpperDomain q a' c d ×ˢ Icc c d) := by
      rintro ρ ⟨hρS, hρn⟩
      have him := hS ρ hρS
      simp only [↓reduceIte] at him
      exact ⟨⟨him, hrho'.trans hρn⟩, hx⟩
    refine ⟨?_, ?_⟩
    · simpa [birkhoffBranchY, a', Function.comp_def] using
        (continuousOn_birkhoffBaseY_prod hcd hq ha').comp h_pair hmaps
    · simpa [birkhoffBranchY', a', Function.comp_def] using
        (continuousOn_birkhoffBaseY'_prod hcd hq ha').comp h_pair hmaps

/-! ### Part 3: Sector Sign Constancy and Unconditional `HasBirkhoffSectorFSS` -/

private lemma isClosed_halfPlanePos_closure_subset (a : ℂ) :
    closure (halfPlanePos a) ⊆ {ρ : ℂ | 0 ≤ (ρ * a).im} :=
  (isClosed_le continuous_const (Complex.continuous_im.comp
    (continuous_id.mul continuous_const))).closure_subset_iff.mpr fun _ h ↦ h.le

private lemma isClosed_halfPlaneNeg_closure_subset (a : ℂ) :
    closure (halfPlaneNeg a) ⊆ {ρ : ℂ | (ρ * a).im ≤ 0} :=
  (isClosed_le (Complex.continuous_im.comp
    (continuous_id.mul continuous_const)) continuous_const).closure_subset_iff.mpr fun _ h ↦ h.le

private def sectorLeftUpper : Fin 4 → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true

private def sectorRightUpper : Fin 4 → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => false

private lemma xor_signed_nonneg {b : Bool} {z : ℂ}
    (hb : if b then 0 ≤ z.im else z.im ≤ 0) (k : Fin 2) :
    if Bool.xor b (k == 1) then 0 ≤ (z * (if k = 0 then (1 : ℂ) else -1)).im
    else (z * (if k = 0 then (1 : ℂ) else -1)).im ≤ 0 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · cases b <;> simpa using hb
  · cases b
    · simp only [Bool.false_xor, beq_self_eq_true, ↓reduceIte, Fin.mk_one, one_ne_zero,
        mul_neg, mul_one, Complex.neg_im, neg_nonneg]
      exact hb
    · simp only [Bool.true_xor, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Fin.mk_one, one_ne_zero, mul_neg, mul_one, Complex.neg_im, neg_nonpos]
      exact hb

private lemma xor_signed_pos {b : Bool} {z : ℂ}
    (hb : if b then 0 < z.im else z.im < 0) (k : Fin 2) :
    if Bool.xor b (k == 1) then 0 < (z * (if k = 0 then (1 : ℂ) else -1)).im
    else (z * (if k = 0 then (1 : ℂ) else -1)).im < 0 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · cases b <;> simpa using hb
  · cases b
    · simp only [Bool.false_xor, beq_self_eq_true, ↓reduceIte, Fin.mk_one, one_ne_zero,
        mul_neg, mul_one, Complex.neg_im, neg_pos]
      exact hb
    · simp only [Bool.true_xor, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Fin.mk_one, one_ne_zero, mul_neg, mul_one, Complex.neg_im, neg_lt_zero]
      exact hb

private lemma sectorLeftUpper_spec (a₁ a₂ : ℂ) (j : Fin 4) (k : Fin 2)
    {ρ : ℂ} (hρ : ρ ∈ closure (sectorS a₁ a₂ j)) :
    let upper := Bool.xor (sectorLeftUpper j) (k == 1)
    let a' := (if k = 0 then (1 : ℂ) else -1) * a₁
    if upper then 0 ≤ (ρ * a').im else (ρ * a').im ≤ 0 := by
  have hbase : if sectorLeftUpper j then 0 ≤ (ρ * a₁).im else (ρ * a₁).im ≤ 0 := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · change ρ ∈ closure (sectorS a₁ a₂ 0) at hρ
      rw [sectorS_zero] at hρ
      exact isClosed_halfPlanePos_closure_subset a₁ (closure_mono inter_subset_left hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 1) at hρ
      rw [sectorS_one] at hρ
      exact isClosed_halfPlaneNeg_closure_subset a₁ (closure_mono inter_subset_left hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 2) at hρ
      rw [sectorS_two] at hρ
      exact isClosed_halfPlaneNeg_closure_subset a₁ (closure_mono inter_subset_left hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 3) at hρ
      rw [sectorS_three] at hρ
      exact isClosed_halfPlanePos_closure_subset a₁ (closure_mono inter_subset_left hρ)
  simpa [mul_comm a₁] using xor_signed_nonneg hbase k

private lemma sectorRightUpper_spec (a₁ a₂ : ℂ) (j : Fin 4) (k : Fin 2)
    {ρ : ℂ} (hρ : ρ ∈ closure (sectorS a₁ a₂ j)) :
    let upper := Bool.xor (sectorRightUpper j) (k == 1)
    let a' := (if k = 0 then (1 : ℂ) else -1) * a₂
    if upper then 0 ≤ (ρ * a').im else (ρ * a').im ≤ 0 := by
  have hbase : if sectorRightUpper j then 0 ≤ (ρ * a₂).im else (ρ * a₂).im ≤ 0 := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · change ρ ∈ closure (sectorS a₁ a₂ 0) at hρ
      rw [sectorS_zero] at hρ
      exact isClosed_halfPlanePos_closure_subset a₂ (closure_mono inter_subset_right hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 1) at hρ
      rw [sectorS_one] at hρ
      exact isClosed_halfPlanePos_closure_subset a₂ (closure_mono inter_subset_right hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 2) at hρ
      rw [sectorS_two] at hρ
      exact isClosed_halfPlaneNeg_closure_subset a₂ (closure_mono inter_subset_right hρ)
    · change ρ ∈ closure (sectorS a₁ a₂ 3) at hρ
      rw [sectorS_three] at hρ
      exact isClosed_halfPlaneNeg_closure_subset a₂ (closure_mono inter_subset_right hρ)
  simpa [mul_comm a₂] using xor_signed_nonneg hbase k

private lemma sectorLeftUpper_open_spec (a₁ a₂ : ℂ) (j : Fin 4) (k : Fin 2)
    {ρ : ℂ} (hρ : ρ ∈ sectorS a₁ a₂ j) :
    let upper := Bool.xor (sectorLeftUpper j) (k == 1)
    let a' := (if k = 0 then (1 : ℂ) else -1) * a₁
    if upper then 0 < (ρ * a').im else (ρ * a').im < 0 := by
  have hbase : if sectorLeftUpper j then 0 < (ρ * a₁).im else (ρ * a₁).im < 0 := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · change ρ ∈ sectorS a₁ a₂ 0 at hρ
      rw [sectorS_zero, mem_inter_iff, mem_halfPlanePos] at hρ
      exact hρ.1
    · change ρ ∈ sectorS a₁ a₂ 1 at hρ
      rw [sectorS_one, mem_inter_iff, mem_halfPlaneNeg] at hρ
      exact hρ.1
    · change ρ ∈ sectorS a₁ a₂ 2 at hρ
      rw [sectorS_two, mem_inter_iff, mem_halfPlaneNeg] at hρ
      exact hρ.1
    · change ρ ∈ sectorS a₁ a₂ 3 at hρ
      rw [sectorS_three, mem_inter_iff, mem_halfPlanePos] at hρ
      exact hρ.1
  simpa [mul_comm a₁] using xor_signed_pos hbase k

private lemma sectorRightUpper_open_spec (a₁ a₂ : ℂ) (j : Fin 4) (k : Fin 2)
    {ρ : ℂ} (hρ : ρ ∈ sectorS a₁ a₂ j) :
    let upper := Bool.xor (sectorRightUpper j) (k == 1)
    let a' := (if k = 0 then (1 : ℂ) else -1) * a₂
    if upper then 0 < (ρ * a').im else (ρ * a').im < 0 := by
  have hbase : if sectorRightUpper j then 0 < (ρ * a₂).im else (ρ * a₂).im < 0 := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · change ρ ∈ sectorS a₁ a₂ 0 at hρ
      rw [sectorS_zero, mem_inter_iff, mem_halfPlanePos] at hρ
      exact hρ.2
    · change ρ ∈ sectorS a₁ a₂ 1 at hρ
      rw [sectorS_one, mem_inter_iff, mem_halfPlanePos] at hρ
      exact hρ.2
    · change ρ ∈ sectorS a₁ a₂ 2 at hρ
      rw [sectorS_two, mem_inter_iff, mem_halfPlaneNeg] at hρ
      exact hρ.2
    · change ρ ∈ sectorS a₁ a₂ 3 at hρ
      rw [sectorS_three, mem_inter_iff, mem_halfPlaneNeg] at hρ
      exact hρ.2
  simpa [mul_comm a₂] using xor_signed_pos hbase k

/-- Unconditional construction of the Birkhoff sector fundamental systems `{e₁, e₂}` on `[0, b]`
and `{E₁, E₂}` on `[b, T]` for any regular discontinuous Sturm–Liouville operator `L`. -/
def canonicalBirkhoffSectorFSS (L : JumpSturmLiouville) :
    HasBirkhoffSectorFSS L := by
  have hqL : IntervalIntegrable L.q volume 0 L.b := L.hq_int_left
  have hqR : IntervalIntegrable L.q volume L.b L.T := L.hq_int_right
  let rhoStar : ℝ := max (birkhoffRhoMin L.q L.a₁ 0 L.b) (birkhoffRhoMin L.q L.a₂ L.b L.T)
  have hrhoStar_pos : 0 < rhoStar :=
    lt_of_lt_of_le (birkhoffRhoMin_pos L.q L.a₁ L.hb_pos.le) (le_max_left _ _)
  let hAsympL := birkhoffBranch_asymptotics L.hb_pos.le hqL L.ha₁_ne
  let hAsympR := birkhoffBranch_asymptotics L.hb_lt.le hqR L.ha₂_ne
  let CL : ℝ := hAsympL.choose
  have hCL_spec := hAsympL.choose_spec
  let CR : ℝ := hAsympR.choose
  have hCR_spec := hAsympR.choose_spec
  let C_max : ℝ := max CL CR
  have hC_max_nonneg : 0 ≤ C_max := le_trans hCL_spec.1 (le_max_left _ _)
  refine
    { rhoMin := rhoStar
      rhoMin_pos := hrhoStar_pos
      eLeft := fun j k ρ x ↦
        birkhoffBranchY L.q L.a₁ 0 L.b (Bool.xor (sectorLeftUpper j) (k == 1)) k ρ x
      eDerivLeft := fun j k ρ x ↦
        birkhoffBranchY' L.q L.a₁ 0 L.b (Bool.xor (sectorLeftUpper j) (k == 1)) k ρ x
      eRight := fun j k ρ x ↦
        birkhoffBranchY L.q L.a₂ L.b L.T (Bool.xor (sectorRightUpper j) (k == 1)) k ρ x
      eDerivRight := fun j k ρ x ↦
        birkhoffBranchY' L.q L.a₂ L.b L.T (Bool.xor (sectorRightUpper j) (k == 1)) k ρ x
      asympConst := C_max
      asympConst_nonneg := hC_max_nonneg
      eLeft_sol := fun j k ρ hρ hnorm ↦ birkhoffBranch_isIntervalODESol L.hb_pos.le hqL L.ha₁_ne
        (Bool.xor (sectorLeftUpper j) (k == 1)) k (sectorLeftUpper_spec L.a₁ L.a₂ j k hρ)
        ((le_max_left _ _).trans hnorm)
      eRight_sol := fun j k ρ hρ hnorm ↦ birkhoffBranch_isIntervalODESol L.hb_lt.le hqR L.ha₂_ne
        (Bool.xor (sectorRightUpper j) (k == 1)) k (sectorRightUpper_spec L.a₁ L.a₂ j k hρ)
        ((le_max_right _ _).trans hnorm)
      eLeft_hol := fun j k x hx ↦ birkhoffBranch_differentiableOn L.hb_pos.le hqL L.ha₁_ne hx
        (sectorS L.a₁ L.a₂ j) rhoStar (le_max_left _ _)
        (Bool.xor (sectorLeftUpper j) (k == 1)) k
        (fun _ hρ ↦ sectorLeftUpper_open_spec L.a₁ L.a₂ j k hρ)
      eLeft_cont := fun j k x hx ↦ birkhoffBranch_continuousOn L.hb_pos.le hqL L.ha₁_ne hx
        (closure (sectorS L.a₁ L.a₂ j)) rhoStar (le_max_left _ _)
        (Bool.xor (sectorLeftUpper j) (k == 1)) k
        (fun _ hρ ↦ sectorLeftUpper_spec L.a₁ L.a₂ j k hρ)
      eRight_hol := fun j k x hx ↦ birkhoffBranch_differentiableOn L.hb_lt.le hqR L.ha₂_ne hx
        (sectorS L.a₁ L.a₂ j) rhoStar (le_max_right _ _)
        (Bool.xor (sectorRightUpper j) (k == 1)) k
        (fun _ hρ ↦ sectorRightUpper_open_spec L.a₁ L.a₂ j k hρ)
      eRight_cont := fun j k x hx ↦ birkhoffBranch_continuousOn L.hb_lt.le hqR L.ha₂_ne hx
        (closure (sectorS L.a₁ L.a₂ j)) rhoStar (le_max_right _ _)
        (Bool.xor (sectorRightUpper j) (k == 1)) k
        (fun _ hρ ↦ sectorRightUpper_spec L.a₁ L.a₂ j k hρ)
      eLeft_asymp := fun j k ρ hρ hnorm x hx ↦ ?_
      eRight_asymp := fun j k ρ hρ hnorm x hx ↦ ?_ }
  · obtain ⟨h1, h2⟩ := hCL_spec.2 (Bool.xor (sectorLeftUpper j) (k == 1)) k ρ
      (sectorLeftUpper_spec L.a₁ L.a₂ j k hρ) ((le_max_left _ _).trans hnorm) x hx
    rw [sub_zero] at h1 h2
    exact ⟨h1.trans (div_le_div_of_nonneg_right (le_max_left CL CR) (norm_nonneg _)),
      h2.trans (div_le_div_of_nonneg_right (le_max_left CL CR) (norm_nonneg _))⟩
  · obtain ⟨h1, h2⟩ := hCR_spec.2 (Bool.xor (sectorRightUpper j) (k == 1)) k ρ
      (sectorRightUpper_spec L.a₁ L.a₂ j k hρ) ((le_max_right _ _).trans hnorm) x hx
    exact ⟨h1.trans (div_le_div_of_nonneg_right (le_max_right CL CR) (norm_nonneg _)),
      h2.trans (div_le_div_of_nonneg_right (le_max_right CL CR) (norm_nonneg _))⟩

/-- Unconditional existence of Birkhoff sector fundamental systems `HasBirkhoffSectorFSS L` for
every regular discontinuous Sturm–Liouville operator `L`. -/
theorem exists_hasBirkhoffSectorFSS (L : JumpSturmLiouville) :
    Nonempty (HasBirkhoffSectorFSS L) :=
  ⟨canonicalBirkhoffSectorFSS L⟩

end Papers.arxiv_2402_05697
