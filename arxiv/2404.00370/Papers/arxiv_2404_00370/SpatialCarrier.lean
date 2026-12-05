module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "Inverse Optimal Cardano-Lyapunov Feedback for
   PDEs with Convection", arXiv:2404.00370 (v1), https://arxiv.org/abs/2404.00370. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InverseOptimality.Basic
public import PaperLib.Optimization.Control.InverseOptimality.Quadratic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Banach Spatial State Carrier $C^1([0, 1], \mathbb{R})$ with Right Dirichlet Condition

This module defines the infinite-dimensional Banach state space `C1RightZero` used for the
boundary-actuated convective PDE examples on $[0, 1]$ in Belhadjoudja, Krstić, Maghenem, and
Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection"*
(`arXiv:2404.00370v1`), together with its global $C^1(\mathbb{R}, \mathbb{R})$ extension,
continuity properties, Leibniz differentiation under $\int_0^1$, and spatial
integration-by-parts identities.

## Main declarations

- `Papers.«arxiv-2404.00370».c1RightZeroSubmodule`, `Papers.«arxiv-2404.00370».C1RightZero`:
  closed linear subspace of $C([0, 1], \mathbb{R}) \times C([0, 1], \mathbb{R})$ consisting of
  $C^1([0, 1], \mathbb{R})$ pairs $(w, w_x)$ satisfying $w(x) - w(0) = \int_0^x w_x(y)\,dy$ and
  the right-end Dirichlet condition $w(1) = 0$.
- `Papers.«arxiv-2404.00370».c1Extend`, `Papers.«arxiv-2404.00370».c1DerivExtend`,
  `Papers.«arxiv-2404.00370».mkC1RightZero`: global $C^1(\mathbb{R}, \mathbb{R})$ extension,
  spatial derivative extension, and constructor from classical $C^1$ data on $[0, 1]$.
- `Papers.«arxiv-2404.00370».weightedL2_pos_of_ne_zero`,
  `Papers.«arxiv-2404.00370».continuous_weightedL2`,
  `Papers.«arxiv-2404.00370».continuous_weightedDerivL2`,
  `Papers.«arxiv-2404.00370».continuous_weightedReaction`,
  `Papers.«arxiv-2404.00370».continuous_integral_val`,
  `Papers.«arxiv-2404.00370».continuous_deriv_zero_c1RightZero`,
  `Papers.«arxiv-2404.00370».continuous_mkC1RightZero_smul`: continuity and strict positivity of
  weighted $L^2$ functionals on `C1RightZero`.
- `Papers.«arxiv-2404.00370».hasDerivAt_weightedL2`,
  `Papers.«arxiv-2404.00370».integral_exp_mul_val_mul_uxx`,
  `Papers.«arxiv-2404.00370».integral_exp_mul_val_mul_ux`,
  `Papers.«arxiv-2404.00370».integral_val_sq_mul_ux`,
  `Papers.«arxiv-2404.00370».isCLFTrajectory_on_c1RightZero`: time differentiation under the
  spatial integral, spatial integration-by-parts identities, and CLF trajectory constructor.

## Source correspondence

- `inverse_opt_V2.tex` (`arXiv:2404.00370v1`),
  Section 1.1 (`\label{ex1}`, `\label{ex2}`) and Section 1.3 (`\label{ex3}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2404_00370

/-- Linear submodule of $C^1([0, 1], \mathbb{R})$ pairs $(w, w') \in C([0, 1], \mathbb{R}) \times
C([0, 1], \mathbb{R})$ satisfying $w(x) - w(0) = \int_0^x w'(y)\,dy$ on $[0, 1]$ and the
homogeneous right-end Dirichlet boundary condition $w(1) = 0$. -/
noncomputable def c1RightZeroSubmodule :
    Submodule ℝ (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) where
  carrier :=
    {p | (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        p.1 ⟨x, hx⟩ - p.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          ∫ y in (0 : ℝ)..x, p.2 (projIcc 0 1 zero_le_one y)) ∧
      p.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0}
  add_mem' {a b} ha hb := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hia : IntervalIntegrable
          (fun y ↦ a.2 (projIcc 0 1 zero_le_one y)) volume 0 x :=
        (a.2.continuous.comp continuous_projIcc).intervalIntegrable 0 x
      have hib : IntervalIntegrable
          (fun y ↦ b.2 (projIcc 0 1 zero_le_one y)) volume 0 x :=
        (b.2.continuous.comp continuous_projIcc).intervalIntegrable 0 x
      have hadd := intervalIntegral.integral_add hia hib
      have ha1 := ha.1 x hx
      have hb1 := hb.1 x hx
      change (a.1 ⟨x, hx⟩ + b.1 ⟨x, hx⟩) -
          (a.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ + b.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        ∫ y in (0 : ℝ)..x, a.2 (projIcc 0 1 zero_le_one y) + b.2 (projIcc 0 1 zero_le_one y)
      linarith
    · change a.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ +
        b.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0
      linarith [ha.2, hb.2]
  zero_mem' := ⟨fun x _ ↦ by simp, by simp⟩
  smul_mem' c {a} ha := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hsmul : ∫ y in (0 : ℝ)..x, c * a.2 (projIcc 0 1 zero_le_one y) =
          c * ∫ y in (0 : ℝ)..x, a.2 (projIcc 0 1 zero_le_one y) :=
        intervalIntegral.integral_const_mul c _
      have ha1 := congr_arg (c * ·) (ha.1 x hx)
      change c * a.1 ⟨x, hx⟩ - c * a.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
        ∫ y in (0 : ℝ)..x, c * a.2 (projIcc 0 1 zero_le_one y)
      linarith
    · change c * a.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0
      rw [ha.2, mul_zero]

/-- Banach space of $C^1([0, 1], \mathbb{R})$ functions vanishing at $x = 1$, equipped with the
induced supremum-of-value-and-derivative norm on $C([0, 1], \mathbb{R}) \times
C([0, 1], \mathbb{R})$. -/
abbrev C1RightZero : Type := c1RightZeroSubmodule

/-- Global $C^1(\mathbb{R}, \mathbb{R})$ extension of a state `w : C1RightZero`. -/
noncomputable def c1Extend (w : C1RightZero) (x : ℝ) : ℝ :=
  w.1.1 (projIcc 0 1 zero_le_one x) +
    w.1.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ * min x 0 +
    w.1.2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ * max (x - 1) 0

/-- Definitional unfolding of `c1Extend`. -/
theorem c1Extend_def (w : C1RightZero) (x : ℝ) :
    c1Extend w x =
      w.1.1 (projIcc 0 1 zero_le_one x) +
        w.1.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ * min x 0 +
        w.1.2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ * max (x - 1) 0 :=
  rfl

/-- Global continuous spatial derivative extension `w_x : ℝ → ℝ` of `w : C1RightZero`. -/
noncomputable def c1DerivExtend (w : C1RightZero) (x : ℝ) : ℝ :=
  w.1.2 (projIcc 0 1 zero_le_one x)

/-- Definitional unfolding of `c1DerivExtend`. -/
theorem c1DerivExtend_def (w : C1RightZero) (x : ℝ) :
    c1DerivExtend w x = w.1.2 (projIcc 0 1 zero_le_one x) :=
  rfl

private lemma c1Extend_eq_fst {w : C1RightZero} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c1Extend w x = w.1.1 ⟨x, hx⟩ := by
  have h1 : min x 0 = 0 := min_eq_right hx.1
  have h2 : max (x - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr hx.2)
  simp [c1Extend_def, projIcc_of_mem zero_le_one hx, h1, h2]

private lemma c1Extend_eq_projIcc (w : C1RightZero) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c1Extend w x = w.1.1 (projIcc 0 1 zero_le_one x) := by
  rw [c1Extend_eq_fst hx, projIcc_of_mem zero_le_one hx]

/-- Right-end Dirichlet boundary condition `c1Extend w 1 = 0` for `w : C1RightZero`. -/
@[simp]
theorem c1Extend_one (w : C1RightZero) : c1Extend w 1 = 0 := by
  rw [c1Extend_eq_fst (right_mem_Icc.mpr zero_le_one)]
  exact w.2.2

/-- Value extension of the zero state `0 : C1RightZero` vanishes identically. -/
@[simp]
theorem c1Extend_zero_state (x : ℝ) : c1Extend (0 : C1RightZero) x = 0 := by
  simp [c1Extend_def]

/-- Derivative extension of the zero state `0 : C1RightZero` vanishes identically. -/
@[simp]
theorem c1DerivExtend_zero_state (x : ℝ) : c1DerivExtend (0 : C1RightZero) x = 0 := by
  simp [c1DerivExtend_def]

/-- Global continuity of `c1Extend w : ℝ → ℝ`. -/
theorem continuous_c1Extend (w : C1RightZero) : Continuous (c1Extend w) := by
  have h1 : Continuous (fun x : ℝ ↦ w.1.1 (projIcc 0 1 zero_le_one x)) :=
    w.1.1.continuous.comp continuous_projIcc
  have h2 : Continuous (fun x : ℝ ↦
      w.1.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ * min x 0) :=
    continuous_const.mul (continuous_id.min continuous_const)
  have h3 : Continuous (fun x : ℝ ↦
      w.1.2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ * max (x - 1) 0) :=
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  exact (h1.add h2).add h3

/-- Global continuity of `c1DerivExtend w : ℝ → ℝ`. -/
theorem continuous_c1DerivExtend (w : C1RightZero) : Continuous (c1DerivExtend w) :=
  w.1.2.continuous.comp continuous_projIcc

/-- Every `w : C1RightZero` has global derivative `c1DerivExtend w x` at every `x : ℝ`. -/
theorem hasDerivAt_c1Extend (w : C1RightZero) (x : ℝ) :
    HasDerivAt (c1Extend w) (c1DerivExtend w x) x := by
  have hcont : Continuous (c1DerivExtend w) := continuous_c1DerivExtend w
  have hii : ∀ a b : ℝ, IntervalIntegrable (c1DerivExtend w) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hint_eq : ∀ y : ℝ, c1Extend w y =
      w.1.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ +
        ∫ t in (0 : ℝ)..y, c1DerivExtend w t := by
    intro y
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · have hmin : min y 0 = y := min_eq_left hy0.le
      have hmax : max (y - 1) 0 = 0 := max_eq_right (by linarith)
      have hcongr : ∫ t in (0 : ℝ)..y, c1DerivExtend w t =
          ∫ _ in (0 : ℝ)..y, w.1.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_ge hy0.le] at ht
        simp [c1DerivExtend_def, projIcc_of_le_left zero_le_one ht.2]
      rw [c1Extend_def, projIcc_of_le_left zero_le_one hy0.le, hmin, hmax, hcongr,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · simp [c1Extend_def]
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1⟩
        rw [c1Extend_eq_fst hy]
        have hftc := w.2.1 y hy
        dsimp only [c1DerivExtend_def]
        linarith
      · have hmin : min y 0 = 0 := min_eq_right (by linarith)
        have hmax : max (y - 1) 0 = y - 1 := max_eq_left (by linarith)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii 0 1) (hii 1 y)
        have h1 : w.1.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
            w.1.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
            ∫ t in (0 : ℝ)..1, c1DerivExtend w t :=
          w.2.1 1 (right_mem_Icc.mpr zero_le_one)
        have h2 : ∫ t in (1 : ℝ)..y, c1DerivExtend w t =
            ∫ _ in (1 : ℝ)..y, w.1.2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hy1.le] at ht
          simp [c1DerivExtend_def, projIcc_of_right_le zero_le_one ht.1]
        rw [h2, intervalIntegral.integral_const, smul_eq_mul] at hsplit
        rw [c1Extend_def, projIcc_of_right_le zero_le_one hy1.le, hmin, hmax]
        linarith
  have hd := intervalIntegral.integral_hasDerivAt_right (hii 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have heq : c1Extend w =
      fun y ↦ w.1.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ +
        ∫ t in (0 : ℝ)..y, c1DerivExtend w t :=
    funext hint_eq
  rw [heq]
  exact hd.const_add _

/-- Constructs an element of `C1RightZero` from a differentiable function `f : ℝ → ℝ` with
continuous derivative `f'` on `[0, 1]` and right boundary value `f 1 = 0`. -/
noncomputable def mkC1RightZero (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf'_cont : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x) (hf1 : f 1 = 0) :
    C1RightZero :=
  ⟨(⟨fun x ↦ f x.1, hf_cont.domRestrict⟩, ⟨fun x ↦ f' x.1, hf'_cont.domRestrict⟩), by
    refine ⟨fun x hx ↦ ?_, hf1⟩
    have hsub : uIcc (0 : ℝ) x ⊆ Icc 0 1 := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc_right hx.2
    have hii : IntervalIntegrable f' volume 0 x :=
      (hf'_cont.mono hsub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hderiv y (hsub hy)) hii
    have hcongr : ∫ y in (0 : ℝ)..x, f' (projIcc 0 1 zero_le_one y) =
        ∫ y in (0 : ℝ)..x, f' y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [projIcc_of_mem zero_le_one (hsub hy)]
    change f x - f 0 = ∫ y in (0 : ℝ)..x, f' (projIcc 0 1 zero_le_one y)
    linarith⟩

/-- Value coordinate of `mkC1RightZero f f'` on `[0, 1]`. -/
@[simp]
theorem mkC1RightZero_coe_fst {f f' : ℝ → ℝ}
    {hf_cont : ContinuousOn f (Icc 0 1)} {hf'_cont : ContinuousOn f' (Icc 0 1)}
    {hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x} {hf1 : f 1 = 0}
    (x : Icc (0 : ℝ) 1) :
    (mkC1RightZero f f' hf_cont hf'_cont hderiv hf1).1.1 x = f x.1 :=
  rfl

/-- Derivative coordinate of `mkC1RightZero f f'` on `[0, 1]`. -/
@[simp]
theorem mkC1RightZero_coe_snd {f f' : ℝ → ℝ}
    {hf_cont : ContinuousOn f (Icc 0 1)} {hf'_cont : ContinuousOn f' (Icc 0 1)}
    {hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x} {hf1 : f 1 = 0}
    (x : Icc (0 : ℝ) 1) :
    (mkC1RightZero f f' hf_cont hf'_cont hderiv hf1).1.2 x = f' x.1 :=
  rfl

/-- On `[0, 1]`, `c1Extend` of `mkC1RightZero f f'` agrees with `f`. -/
@[simp]
theorem mkC1RightZero_c1Extend {f f' : ℝ → ℝ}
    {hf_cont : ContinuousOn f (Icc 0 1)} {hf'_cont : ContinuousOn f' (Icc 0 1)}
    {hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x} {hf1 : f 1 = 0}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c1Extend (mkC1RightZero f f' hf_cont hf'_cont hderiv hf1) x = f x := by
  rw [c1Extend_eq_fst hx]
  rfl

/-- On `[0, 1]`, `c1DerivExtend` of `mkC1RightZero f f'` agrees with `f'`. -/
@[simp]
theorem mkC1RightZero_c1DerivExtend {f f' : ℝ → ℝ}
    {hf_cont : ContinuousOn f (Icc 0 1)} {hf'_cont : ContinuousOn f' (Icc 0 1)}
    {hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x} {hf1 : f 1 = 0}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c1DerivExtend (mkC1RightZero f f' hf_cont hf'_cont hderiv hf1) x = f' x := by
  rw [c1DerivExtend_def, projIcc_of_mem zero_le_one hx]
  rfl

private lemma exists_ne_zero_on_Icc_of_ne_zero {w : C1RightZero} (hw : w ≠ 0) :
    ∃ x ∈ Icc (0 : ℝ) 1, c1Extend w x ≠ 0 := by
  by_contra h
  push Not at h
  have hfst : w.1.1 = 0 := by
    ext ⟨x, hx⟩
    exact (c1Extend_eq_fst hx).symm.trans (h x hx)
  have hsnd : w.1.2 = 0 := by
    have hint_zero : ∀ y ∈ Icc (0 : ℝ) 1,
        ∫ t in (0 : ℝ)..y, c1DerivExtend w t = 0 := by
      intro y hy
      have h1 := w.2.1 y hy
      rw [hfst] at h1
      simpa [c1DerivExtend_def] using h1.symm
    have hioo : Ioo (0 : ℝ) 1 ⊆ {y : ℝ | c1DerivExtend w y = 0} := by
      intro y hy
      have hd1 := intervalIntegral.integral_hasDerivAt_right
        ((continuous_c1DerivExtend w).intervalIntegrable 0 y)
        ((continuous_c1DerivExtend w).stronglyMeasurableAtFilter volume (𝓝 y))
        (continuous_c1DerivExtend w).continuousAt
      have hd2 : HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..z, c1DerivExtend w t) 0 y :=
        (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
            hint_zero z (Ioo_subset_Icc_self hz))
      exact hd1.unique hd2
    have hclosed : IsClosed {y : ℝ | c1DerivExtend w y = 0} :=
      isClosed_singleton.preimage (continuous_c1DerivExtend w)
    have hicc : Icc (0 : ℝ) 1 ⊆ {y : ℝ | c1DerivExtend w y = 0} :=
      closure_Ioo (zero_ne_one' ℝ) ▸ hclosed.closure_subset_iff.mpr hioo
    ext ⟨x, hx⟩
    have hx0 := hicc hx
    simpa [c1DerivExtend_def, projIcc_of_mem zero_le_one hx] using hx0
  apply hw
  ext1
  exact Prod.ext hfst hsnd

/-- Strictly positive weighted $L^2([0, 1])$ norm for any nonzero state `w : C1RightZero`. -/
theorem weightedL2_pos_of_ne_zero (σ : ℝ) {w : C1RightZero} (hw : w ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x ^ 2 := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_ne_zero_on_Icc_of_ne_zero hw
  have hcont : Continuous (fun x ↦ Real.exp (σ * x) * c1Extend w x ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_c1Extend w).pow 2)
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x _ ↦ by positivity) ⟨x₀, hx₀, ?_⟩
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hx₀_ne)

private lemma continuous_fst_c1RightZero :
    Continuous (fun w : C1RightZero ↦ w.1.1) :=
  continuous_fst.comp continuous_subtype_val

private lemma continuous_snd_c1RightZero :
    Continuous (fun w : C1RightZero ↦ w.1.2) :=
  continuous_snd.comp continuous_subtype_val

/-- Continuity of the boundary derivative trace `w ↦ w_x(0)` on `C1RightZero`. -/
theorem continuous_deriv_zero_c1RightZero :
    Continuous (fun w : C1RightZero ↦ c1DerivExtend w 0) := by
  have heq : (fun w : C1RightZero ↦ c1DerivExtend w 0) =
      fun w : C1RightZero ↦ w.1.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    ext w
    simp [c1DerivExtend_def]
  rw [heq]
  exact continuous_eval.comp (continuous_snd_c1RightZero.prodMk continuous_const)

private lemma continuous_intervalIntegral_mul_continuousMap
    {E : Type*} [TopologicalSpace E] (g : ℝ → ℝ) (hg : Continuous g)
    (F : E → C(Icc (0 : ℝ) 1, ℝ)) (hF : Continuous F) :
    Continuous (fun u ↦ ∫ x in (0 : ℝ)..1, g x * F u (projIcc 0 1 zero_le_one x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (left_mem_Icc.mpr zero_le_one))
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hM1 : 0 < M + 1 := by linarith
  filter_upwards [(Metric.tendsto_nhds.mp hF.continuousAt) (ε / (M + 1)) (div_pos hε hM1)]
    with u hdist
  have hi1 : IntervalIntegrable (fun x ↦ g x * F u (projIcc 0 1 zero_le_one x)) volume 0 1 :=
    (hg.mul ((F u).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  have hi0 : IntervalIntegrable (fun x ↦ g x * F u₀ (projIcc 0 1 zero_le_one x)) volume 0 1 :=
    (hg.mul ((F u₀).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi0]
  have hbound : ∀ x ∈ uIoc (0 : ℝ) 1,
      ‖g x * F u (projIcc 0 1 zero_le_one x) - g x * F u₀ (projIcc 0 1 zero_le_one x)‖ ≤
        M * dist (F u) (F u₀) := by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, dist_eq_norm]
    exact mul_le_mul (hM x hx_icc)
      (ContinuousMap.norm_coe_le_norm (F u - F u₀) _) (norm_nonneg _) hM_nn
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  have hlt : M * dist (F u) (F u₀) ≤ M * (ε / (M + 1)) :=
    mul_le_mul_of_nonneg_left hdist.le hM_nn
  have hlt2 : M * (ε / (M + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hM1]
    nlinarith
  exact lt_of_le_of_lt hle (lt_of_le_of_lt hlt hlt2)

/-- Continuity of the weighted $L^2$ functional `w ↦ ∫ x in 0..1, exp (σ * x) * w(x) ^ 2` on
`C1RightZero`. -/
theorem continuous_weightedL2 (σ : ℝ) :
    Continuous (fun w : C1RightZero ↦
      ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x ^ 2) := by
  have heq :
      (fun w : C1RightZero ↦ ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x ^ 2) =
      fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * (w.1.1 ^ 2) (projIcc 0 1 zero_le_one x) := by
    ext w
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [c1Extend_eq_projIcc w hx]
  rw [heq]
  exact continuous_intervalIntegral_mul_continuousMap
    (fun x ↦ Real.exp (σ * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun w : C1RightZero ↦ w.1.1 ^ 2)
    (continuous_fst_c1RightZero.pow 2)

/-- Continuity of the weighted $H^1$ seminorm `w ↦ ∫ x in 0..1, exp (σ * x) * w_x(x) ^ 2` on
`C1RightZero`. -/
theorem continuous_weightedDerivL2 (σ : ℝ) :
    Continuous (fun w : C1RightZero ↦
      ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1DerivExtend w x ^ 2) := by
  have heq :
      (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1DerivExtend w x ^ 2) =
      fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * (w.1.2 ^ 2) (projIcc 0 1 zero_le_one x) := by
    ext w
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [c1DerivExtend_def]
  rw [heq]
  exact continuous_intervalIntegral_mul_continuousMap
    (fun x ↦ Real.exp (σ * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun w : C1RightZero ↦ w.1.2 ^ 2)
    (continuous_snd_c1RightZero.pow 2)

/-- Continuity of the weighted reaction pairing
`w ↦ ∫ x in 0..1, exp (σ * x) * w(x) * R w x` on `C1RightZero` for any continuous operator
`R : C1RightZero → C([0, 1], ℝ)`. -/
theorem continuous_weightedReaction
    (σ : ℝ) {R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)} (hR : Continuous R) :
    Continuous (fun w : C1RightZero ↦
      ∫ x in (0 : ℝ)..1,
        Real.exp (σ * x) * c1Extend w x * R w (projIcc 0 1 zero_le_one x)) := by
  have heq :
      (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1,
          Real.exp (σ * x) * c1Extend w x * R w (projIcc 0 1 zero_le_one x)) =
      fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * (w.1.1 * R w) (projIcc 0 1 zero_le_one x) := by
    ext w
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [c1Extend_eq_projIcc w hx, mul_assoc]
  rw [heq]
  exact continuous_intervalIntegral_mul_continuousMap
    (fun x ↦ Real.exp (σ * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun w : C1RightZero ↦ w.1.1 * R w)
    (continuous_fst_c1RightZero.mul hR)

/-- Continuity of the spatial mean functional `w ↦ ∫ x in 0..1, w(x)` on `C1RightZero`. -/
theorem continuous_integral_val :
    Continuous (fun w : C1RightZero ↦ ∫ x in (0 : ℝ)..1, c1Extend w x) := by
  have heq : (fun w : C1RightZero ↦ ∫ x in (0 : ℝ)..1, c1Extend w x) =
      fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, (1 : ℝ) * w.1.1 (projIcc 0 1 zero_le_one x) := by
    ext w
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [c1Extend_eq_projIcc w hx]
  rw [heq]
  exact continuous_intervalIntegral_mul_continuousMap
    (fun _ ↦ 1) continuous_const (fun w : C1RightZero ↦ w.1.1) continuous_fst_c1RightZero

/-- Leibniz rule under $\int_0^1 e^{\sigma x} u(t, x)^2\,dx$ along classical solutions
$u : \mathbb{R} \to \mathrm{C1RightZero}$. -/
theorem hasDerivAt_weightedL2
    (σ : ℝ) {u : ℝ → C1RightZero} {ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0))
    (hut : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t)
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioi (0 : ℝ)) :
    HasDerivAt
      (fun t ↦ ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t) x ^ 2)
      (2 * ∫ x in (0 : ℝ)..1,
        Real.exp (σ * x) * c1Extend (u t₀) x * ut t₀ x) t₀ := by
  let U : ℝ → ℝ → ℝ := fun t x ↦ (u t).1.1 (projIcc 0 1 zero_le_one x)
  have hu_fst : ContinuousOn (fun t ↦ (u t).1.1) (Ici 0) :=
    continuous_fst_c1RightZero.comp_continuousOn hu_cont
  have hut' : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ U s x) (ut t x) t := by
    intro t ht x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hcongr : (fun s ↦ U s x) = fun s ↦ c1Extend (u s) x := by
      ext s
      exact (c1Extend_eq_projIcc (u s) hx).symm
    rw [hcongr]
    exact hut t ht x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (σ * x) * U t x ^ 2
  let F' : ℝ → ℝ → ℝ := fun t x ↦ 2 * Real.exp (σ * x) * U t x * ut t x
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Ici 0 ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (u p.1).1.1) (Ici 0 ×ˢ univ) :=
      hu_fst.comp continuousOn_fst fun _ hp ↦ hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ projIcc 0 1 zero_le_one p.2) (Ici 0 ×ˢ univ) :=
      (continuous_projIcc.comp continuous_snd).continuousOn
    exact continuous_eval.comp_continuousOn (h1.prodMk h2)
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1) := by
    have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (σ * p.2)) (Ioi 0 ×ˢ uIcc 0 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    have hU_ioi : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1) :=
      hU_cont.mono (prod_mono Ioi_subset_Ici_self (subset_univ _))
    exact ((continuousOn_const.mul hexp).mul hU_ioi).mul hut_cont
  let s : Set ℝ := Ioo (t₀ / 2) (t₀ + 1)
  have hs_nhds : s ∈ 𝓝 t₀ := Ioo_mem_nhds (half_lt_self ht₀) (lt_add_one t₀)
  have hs_sub_icc : s ⊆ Icc (t₀ / 2) (t₀ + 1) := Ioo_subset_Icc_self
  have hicc_sub_ioi : Icc (t₀ / 2) (t₀ + 1) ⊆ Ioi 0 :=
    fun t ht ↦ lt_of_lt_of_le (half_pos ht₀) ht.1
  have hs_sub_ioi : s ⊆ Ioi 0 := hs_sub_icc.trans hicc_sub_ioi
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF'_cont.mono (prod_mono hicc_sub_ioi Subset.rfl))
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs_nhds] with t _
    have hct : Continuous (F t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((u t).1.1.continuous.comp continuous_projIcc).pow 2)
    exact hct.aestronglyMeasurable
  have hii0 : IntervalIntegrable (F t₀) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((u t₀).1.1.continuous.comp continuous_projIcc).pow 2)).intervalIntegrable 0 1
  have hmeas' : AEStronglyMeasurable (F' t₀) (volume.restrict (uIoc 0 1)) := by
    refine (hF'_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn ?_).aestronglyMeasurable
      measurableSet_uIoc
    intro x hx
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    exact ⟨ht₀, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self hx⟩
  have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → ∀ t ∈ s, ‖F' t x‖ ≤ M := by
    refine Eventually.of_forall fun x hx t ht ↦ ?_
    have hx' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hx
    exact hM (t, x) ⟨hs_sub_icc ht, hx'⟩
  have hderiv : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → ∀ t ∈ s,
      HasDerivAt (fun r ↦ F r x) (F' t x) t := by
    refine Eventually.of_forall fun x hx t ht ↦ ?_
    have hx' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hx
    have hd := (hut' t (hs_sub_ioi ht) x hx').pow 2
    convert hd.const_mul (Real.exp (σ * x)) using 1
    dsimp only [F']
    ring
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hmeas hii0 hmeas' hbound intervalIntegrable_const hderiv).2
  have hcongr1 :
      (fun t ↦ ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t) x ^ 2) =
      fun t ↦ ∫ x in (0 : ℝ)..1, F t x := by
    ext t
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [F, U, c1Extend_eq_projIcc (u t) hx]
  have hcongr2 :
      ∫ x in (0 : ℝ)..1, F' t₀ x =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t₀) x * ut t₀ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [F', U, c1Extend_eq_projIcc (u t₀) hx]
    ring
  rw [hcongr1, ← hcongr2]
  exact hres

/-- Spatial integration by parts for second-order diffusion $\int_0^1 e^{\sigma x} w w_{xx}\,dx$
on `C1RightZero` (using $w(1) = 0$). -/
theorem integral_exp_mul_val_mul_uxx
    (σ : ℝ) (w : C1RightZero) {uxx : ℝ → ℝ}
    (huxx : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (c1DerivExtend w) (uxx x) x)
    (huxx_cont : ContinuousOn uxx (uIcc 0 1)) :
    ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x * uxx x =
      -c1Extend w 0 * c1DerivExtend w 0 -
        (∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1DerivExtend w x ^ 2) -
        σ * ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (σ * x) * c1Extend w x
  let f' : ℝ → ℝ := fun x ↦
    σ * Real.exp (σ * x) * c1Extend w x + Real.exp (σ * x) * c1DerivExtend w x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hexp : HasDerivAt (fun y ↦ Real.exp (σ * y)) (σ * Real.exp (σ * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (σ * x)).comp x ((hasDerivAt_id x).const_mul σ)
    convert hexp.mul (hasDerivAt_c1Extend w x) using 1
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_c1Extend w)
  have hf'_cont : Continuous f' :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_c1Extend w)).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_c1DerivExtend w))
  let F : ℝ → ℝ := fun x ↦ f x * c1DerivExtend w x
  let F' : ℝ → ℝ := fun x ↦ f' x * c1DerivExtend w x + f x * uxx x
  have hF_cont : Continuous F := hf_cont.mul (continuous_c1DerivExtend w)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x :=
    fun x hx ↦ (hf_deriv x).mul (huxx x hx)
  have hi_fg : IntervalIntegrable (fun x ↦ f' x * c1DerivExtend w x) volume 0 1 :=
    (hf'_cont.mul (continuous_c1DerivExtend w)).intervalIntegrable 0 1
  have hfu_cont : ContinuousOn (fun x ↦ f x * uxx x) (uIcc 0 1) :=
    hf_cont.continuousOn.mul huxx_cont
  have hi_fg' : IntervalIntegrable (fun x ↦ f x * uxx x) volume 0 1 :=
    hfu_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hF_deriv (hi_fg.add hi_fg')
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hF1 : F 1 = 0 := by simp [F, f]
  have hF0 : F 0 = c1Extend w 0 * c1DerivExtend w 0 := by simp [F, f]
  have hi1 : IntervalIntegrable
      (fun x ↦ σ * Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x) volume 0 1 :=
    (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_c1Extend w)).mul (continuous_c1DerivExtend w)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x ↦ Real.exp (σ * x) * c1DerivExtend w x * c1DerivExtend w x) volume 0 1 :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_c1DerivExtend w)).mul (continuous_c1DerivExtend w)).intervalIntegrable 0 1
  have hsplit : ∫ x in (0 : ℝ)..1, f' x * c1DerivExtend w x =
      σ * (∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x) +
        ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1DerivExtend w x ^ 2 := by
    have hcongr : (fun x ↦ f' x * c1DerivExtend w x) =
        fun x ↦ (σ * Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x) +
          (Real.exp (σ * x) * c1DerivExtend w x * c1DerivExtend w x) := by
      ext x
      dsimp only [f']
      ring
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    have hmul : (fun x ↦ σ * Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x) =
        fun x ↦ σ * (Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x) := by
      ext x
      ring
    have hsq : (fun x ↦ Real.exp (σ * x) * c1DerivExtend w x * c1DerivExtend w x) =
        fun x ↦ Real.exp (σ * x) * c1DerivExtend w x ^ 2 := by
      ext x
      ring
    rw [hmul, intervalIntegral.integral_const_mul, hsq]
  have hadd : ∫ x in (0 : ℝ)..1, F' x =
      (∫ x in (0 : ℝ)..1, f' x * c1DerivExtend w x) +
        ∫ x in (0 : ℝ)..1, f x * uxx x :=
    intervalIntegral.integral_add hi_fg hi_fg'
  have hlhs : ∫ x in (0 : ℝ)..1, f x * uxx x =
      ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x * uxx x := rfl
  linarith

/-- Spatial integration by parts for linear convection $\int_0^1 e^{\sigma x} w w_x\,dx$ on
`C1RightZero` (using $w(1) = 0$). -/
theorem integral_exp_mul_val_mul_ux (σ : ℝ) (w : C1RightZero) :
    ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x =
      -(1 / 2 : ℝ) * c1Extend w 0 ^ 2 -
        (σ / 2) * ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend w x ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ Real.exp (σ * x) * c1Extend w x ^ 2
  let h' : ℝ → ℝ := fun x ↦
    σ * (Real.exp (σ * x) * c1Extend w x ^ 2) +
      2 * (Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x)
  have hh_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x _
    have hexp : HasDerivAt (fun y ↦ Real.exp (σ * y)) (σ * Real.exp (σ * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (σ * x)).comp x ((hasDerivAt_id x).const_mul σ)
    have hsq : HasDerivAt (fun y ↦ c1Extend w y ^ 2)
        (2 * c1Extend w x * c1DerivExtend w x) x := by
      convert (hasDerivAt_c1Extend w x).pow 2 using 1
      ring
    convert hexp.mul hsq using 1
    dsimp only [h']
    ring
  have hh'_cont : Continuous h' :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_c1Extend w).pow 2))).add
      (continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_c1Extend w)).mul (continuous_c1DerivExtend w)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv
    (hh'_cont.intervalIntegrable 0 1)
  have hi1 : IntervalIntegrable
      (fun x ↦ σ * (Real.exp (σ * x) * c1Extend w x ^ 2)) volume 0 1 :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_c1Extend w).pow 2))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x ↦ 2 * (Real.exp (σ * x) * c1Extend w x * c1DerivExtend w x)) volume 0 1 :=
    (continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_c1Extend w)).mul (continuous_c1DerivExtend w))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have h1 : h 1 = 0 := by simp [h]
  have h0 : h 0 = c1Extend w 0 ^ 2 := by simp [h]
  linarith

/-- Spatial integration by parts for quadratic Burgers convection $\int_0^1 w^2 w_x\,dx$ on
`C1RightZero` (using $w(1) = 0$). -/
theorem integral_val_sq_mul_ux (w : C1RightZero) :
    ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2 * c1DerivExtend w x =
      -(1 / 3 : ℝ) * c1Extend w 0 ^ 3 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ c1Extend w y ^ 3) (3 * (c1Extend w x ^ 2 * c1DerivExtend w x)) x := by
    intro x _
    convert (hasDerivAt_c1Extend w x).pow 3 using 1
    ring
  have hc : Continuous (fun x ↦ 3 * (c1Extend w x ^ 2 * c1DerivExtend w x)) :=
    continuous_const.mul (((continuous_c1Extend w).pow 2).mul (continuous_c1DerivExtend w))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [c1Extend_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    at hftc
  linarith

/-- Constructs a `Dynamics.IsCLFTrajectory` on `C1RightZero` from continuous state/input curves
and a pointwise time-derivative identity. -/
theorem isCLFTrajectory_on_c1RightZero
    (V φ : C1RightZero → ℝ) (p : C1RightZero → ℝ → ℝ)
    (hV_cont : Continuous V) (hφ_cont : Continuous φ)
    (hp_cont : Continuous (Function.uncurry p))
    {u : ℝ → C1RightZero} {v : ℝ → ℝ}
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ V (u s)) (φ (u t) + p (u t) (v t)) t) :
    Dynamics.IsCLFTrajectory V φ p u v := by
  refine ⟨hV_cont.comp_continuousOn hu_cont.continuousOn, hderiv, fun T _ ↦ ?_⟩
  exact ((hφ_cont.comp hu_cont).add (hp_cont.comp (hu_cont.prodMk hv_cont))).intervalIntegrable 0 T

/-- Continuity of scalar-amplitude curves `t ↦ a t • w₀` constructed via `mkC1RightZero`. -/
theorem continuous_mkC1RightZero_smul {a : ℝ → ℝ} (ha : Continuous a)
    (f f' : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc 0 1))
    (hf'_cont : ContinuousOn f' (Icc 0 1))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x) (hf1 : f 1 = 0) :
    Continuous (fun t ↦ mkC1RightZero (fun x ↦ a t * f x) (fun x ↦ a t * f' x)
      (continuousOn_const.mul hf_cont) (continuousOn_const.mul hf'_cont)
      (fun x hx ↦ (hderiv x hx).const_mul (a t)) (by simp [hf1])) := by
  let w0 : C1RightZero := mkC1RightZero f f' hf_cont hf'_cont hderiv hf1
  have heq : (fun t ↦ mkC1RightZero (fun x ↦ a t * f x) (fun x ↦ a t * f' x)
      (continuousOn_const.mul hf_cont) (continuousOn_const.mul hf'_cont)
      (fun x hx ↦ (hderiv x hx).const_mul (a t)) (by simp [hf1])) =
      fun t ↦ a t • w0 := by
    ext1 t
    ext1
    refine Prod.ext ?_ ?_ <;> ext ⟨x, _⟩ <;> rfl
  rw [heq]
  exact ha.smul continuous_const

end Papers.arxiv_2404_00370
