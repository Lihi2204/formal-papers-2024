module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Second-order sufficient
   optimality conditions in the calculus of variations", arXiv:2412.17166,
   https://arxiv.org/abs/2412.17166, DOI: https://doi.org/10.1007/s10957-025-02639-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Variational.EulerLagrange
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Banach Spaces `C¹([0, 1])`, `C₀¹([0, 1])`, Variational Objective, and Euler's Equation

Foundational Banach spaces `C¹([0, 1])` and `C₀¹([0, 1])` equipped with the `C¹` maximum norm,
strict local minimality, the calculus-of-variations objective functional `F`, partial derivatives
and second-order Taylor expansion with integral remainder, and first-order Euler stationarity for
William W. Hager, *Second-order sufficient optimality conditions in the calculus of variations*
(`arXiv:2412.17166`).

## Main declarations

* `Papers.«arxiv-2412.17166».c1Submodule`, `Papers.«arxiv-2412.17166».c1ZeroSubmodule`,
  `Papers.«arxiv-2412.17166».instCompleteSpaceC1Submodule`,
  `Papers.«arxiv-2412.17166».instCompleteSpaceC1ZeroSubmodule`,
  `Papers.«arxiv-2412.17166».c1Fun`, `Papers.«arxiv-2412.17166».c1DerivFun`,
  `Papers.«arxiv-2412.17166».c1ZeroToC1`, `Papers.«arxiv-2412.17166».c1ZeroFun`,
  `Papers.«arxiv-2412.17166».mkC1`, `Papers.«arxiv-2412.17166».mkC1Zero`,
  `Papers.«arxiv-2412.17166».norm_c1Zero_lt_iff`, `Papers.«arxiv-2412.17166».dist_mkC1Zero_lt_iff`,
  `Papers.«arxiv-2412.17166».IsStrictLocalMin`: Banach spaces `C¹([0, 1])` and `C₀¹([0, 1])`
  and strict local minimality.
* `Papers.«arxiv-2412.17166».variationalObjective`,
  `Papers.«arxiv-2412.17166».variationalObjectiveC1Zero`,
  `Papers.«arxiv-2412.17166».partialZ1`, `Papers.«arxiv-2412.17166».partialZ2`,
  `Papers.«arxiv-2412.17166».partialZ1Z1`, `Papers.«arxiv-2412.17166».partialZ2Z2`,
  `Papers.«arxiv-2412.17166».partialZ1Z2`,
  `Papers.«arxiv-2412.17166».deriv_partialZ2_eq_partialZ1Z2`,
  `Papers.«arxiv-2412.17166».line_taylor_two`, `Papers.«arxiv-2412.17166».IsEulerSol`,
  `Papers.«arxiv-2412.17166».isEulerSol_of_isLocalMin`,
  `Papers.«arxiv-2412.17166».isEulerSol_of_isStrictLocalMin`,
  `Papers.«arxiv-2412.17166».integral_firstVariation_eq_zero_of_isEulerSol`: variational
  objective, partial derivatives, integral Taylor formula, and Euler's equation.

## Source correspondence

Read against `main.tex` (`arXiv:2412.17166`):

* `\label{P}` (lines 119–124): `Papers.«arxiv-2412.17166».c1Submodule`,
  `Papers.«arxiv-2412.17166».c1ZeroSubmodule`, `Papers.«arxiv-2412.17166».IsStrictLocalMin`,
  `Papers.«arxiv-2412.17166».variationalObjective`,
  `Papers.«arxiv-2412.17166».variationalObjectiveC1Zero`.
* `\label{E}` (lines 125–132): `Papers.«arxiv-2412.17166».IsEulerSol`,
  `Papers.«arxiv-2412.17166».isEulerSol_of_isLocalMin`,
  `Papers.«arxiv-2412.17166».integral_firstVariation_eq_zero_of_isEulerSol`.
* `\label{Q}` and Corollary 3.1 Taylor expansion (lines 137–164, 497–505):
  `Papers.«arxiv-2412.17166».partialZ1`, `Papers.«arxiv-2412.17166».partialZ2`,
  `Papers.«arxiv-2412.17166».partialZ1Z1`, `Papers.«arxiv-2412.17166».partialZ2Z2`,
  `Papers.«arxiv-2412.17166».partialZ1Z2`, `Papers.«arxiv-2412.17166».line_taylor_two`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_17166

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

private theorem h01_le : (0 : ℝ) ≤ 1 := zero_le_one
private theorem h01_lt : (0 : ℝ) < 1 := zero_lt_one

/-! ### 1. Banach spaces `C¹([0, 1])` and `C₀¹([0, 1])` and strict local minima -/

/-- The Banach space `C¹([0, 1])` as a submodule of `C(Icc 0 1, ℝ) × C(Icc 0 1, ℝ)`. -/
def c1Submodule : Submodule ℝ (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) where
  carrier := { p | ∀ x : Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun s ↦ p.1 (projIcc 0 1 zero_le_one s)) (p.2 x) (Icc 0 1) x.val }
  zero_mem' x := by
    simpa only [Prod.fst_zero, ContinuousMap.zero_apply, Prod.snd_zero] using
      hasDerivWithinAt_const x.val (Icc (0 : ℝ) 1) (0 : ℝ)
  add_mem' {p q} hp hq x := by
    simpa only [Prod.fst_add, ContinuousMap.add_apply, Prod.snd_add] using (hp x).fun_add (hq x)
  smul_mem' c {p} hp x := by
    simpa only [Prod.smul_fst, ContinuousMap.smul_apply, Prod.smul_snd, smul_eq_mul] using
      (hp x).const_mul c

@[simp, grind =]
theorem mem_c1Submodule_iff {p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)} :
    p ∈ c1Submodule ↔ ∀ x : Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ p.1 (projIcc 0 1 zero_le_one s)) (p.2 x) (Icc 0 1) x.val := by rfl

/-- The Banach space `C₀¹([0, 1])` of `C¹` functions on `[0, 1]` vanishing at `0` and `1`. -/
def c1ZeroSubmodule : Submodule ℝ (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) where
  carrier := { p | p ∈ c1Submodule ∧
    p.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧ p.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 }
  zero_mem' := ⟨c1Submodule.zero_mem, rfl, rfl⟩
  add_mem' {p q} hp hq := ⟨c1Submodule.add_mem hp.1 hq.1,
    by rw [Prod.fst_add, ContinuousMap.add_apply, hp.2.1, hq.2.1, add_zero],
    by rw [Prod.fst_add, ContinuousMap.add_apply, hp.2.2, hq.2.2, add_zero]⟩
  smul_mem' c {p} hp := ⟨c1Submodule.smul_mem c hp.1,
    by rw [Prod.smul_fst, ContinuousMap.smul_apply, hp.2.1, smul_zero],
    by rw [Prod.smul_fst, ContinuousMap.smul_apply, hp.2.2, smul_zero]⟩

@[simp, grind =]
theorem mem_c1ZeroSubmodule_iff {p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)} :
    p ∈ c1ZeroSubmodule ↔ p ∈ c1Submodule ∧
      p.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      p.1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by rfl

private theorem mem_c1Submodule_iff_integral (p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :
    p ∈ c1Submodule ↔ ∀ x : Icc (0 : ℝ) 1,
      p.1 x - p.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
        ∫ s in (0 : ℝ)..x.val, p.2 (projIcc 0 1 zero_le_one s) := by
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let F : ℝ → ℝ := fun s ↦ p.1 (projIcc 0 1 zero_le_one s)
  let G : ℝ → ℝ := fun s ↦ p.2 (projIcc 0 1 zero_le_one s)
  have hF_cont : Continuous F := p.1.continuous.comp continuous_projIcc
  have hG_cont : Continuous G := p.2.continuous.comp continuous_projIcc
  refine ⟨fun hp x ↦ ?_, fun hint x ↦ ?_⟩
  · have hderiv : ∀ s ∈ Ioo (0 : ℝ) x.val, HasDerivAt F (G s) s := fun s hs ↦ by
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, (hs.2.trans_le x.2.2).le⟩
      simpa only [F, G, projIcc_of_mem h01_le hsIcc] using
        (hp ⟨s, hsIcc⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le x.2.2))
    have hftc := integral_eq_sub_of_hasDerivAt_of_le x.2.1 hF_cont.continuousOn hderiv
      (hG_cont.intervalIntegrable (μ := volume) 0 x.val)
    have hFx : F x.val = p.1 x := by simp only [F, projIcc_of_mem h01_le x.2, Subtype.coe_eta]
    have hF0 : F 0 = p.1 x0 := by simp only [F, x0, projIcc_of_mem h01_le x0.2]
    linarith
  · have hprim : ∀ s : ℝ, HasDerivAt (fun u ↦ p.1 x0 + ∫ t in (0 : ℝ)..u, G t) (G s) s :=
      fun s ↦ (integral_hasDerivAt_right (hG_cont.intervalIntegrable (μ := volume) 0 s)
        (hG_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hG_cont.continuousAt).const_add (p.1 x0)
    have heq : EqOn F (fun u ↦ p.1 x0 + ∫ t in (0 : ℝ)..u, G t) (Icc 0 1) := fun u hu ↦ by
      have hu' := hint ⟨u, hu⟩; simp only [F, projIcc_of_mem h01_le hu]; linarith
    have hGx : G x.val = p.2 x := by simp only [G, projIcc_of_mem h01_le x.2, Subtype.coe_eta]
    exact hGx ▸ ((hprim x.val).hasDerivWithinAt (s := Icc 0 1)).congr heq (heq x.2)

private theorem continuous_primitive_eval (x : Icc (0 : ℝ) 1) :
    Continuous (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦
      ∫ s in (0 : ℝ)..x.val, q (projIcc 0 1 zero_le_one s)) := by
  refine Metric.continuous_iff.mpr fun q ε hε ↦ ⟨ε, hε, fun r hdist ↦ ?_⟩
  have hq : IntervalIntegrable (fun s ↦ q (projIcc 0 1 zero_le_one s)) volume 0 x.val :=
    (q.continuous.comp continuous_projIcc).intervalIntegrable 0 x.val
  have hr : IntervalIntegrable (fun s ↦ r (projIcc 0 1 zero_le_one s)) volume 0 x.val :=
    (r.continuous.comp continuous_projIcc).intervalIntegrable 0 x.val
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hr hq]
  have hle : |∫ s in (0 : ℝ)..x.val,
      (r (projIcc 0 1 zero_le_one s) - q (projIcc 0 1 zero_le_one s))| ≤
      ∫ s in (0 : ℝ)..x.val, ‖r - q‖ := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm x.2.1).trans
        (intervalIntegral.integral_mono_on x.2.1 (hr.sub hq).norm intervalIntegrable_const
          fun s _ ↦ (r - q).norm_coe_le_norm (projIcc 0 1 zero_le_one s))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have hnorm_lt : ‖r - q‖ < ε := by simpa only [dist_eq_norm] using hdist
  have hmul : x.val * ‖r - q‖ ≤ 1 * ‖r - q‖ := mul_le_mul_of_nonneg_right x.2.2 (norm_nonneg _)
  linarith

/-- The submodule `c1Submodule` is closed in `C(Icc 0 1, ℝ) × C(Icc 0 1, ℝ)`. -/
theorem isClosed_c1Submodule :
    IsClosed (c1Submodule : Set (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) := by
  let A := C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have heq : (c1Submodule : Set A) =
      ⋂ x : Icc (0 : ℝ) 1, { p : A | p.1 x - p.1 x0 =
        ∫ s in (0 : ℝ)..x.val, p.2 (projIcc 0 1 zero_le_one s) } := by
    ext p; simp only [SetLike.mem_coe, mem_iInter]; exact mem_c1Submodule_iff_integral p
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_eq
    (((continuous_eval_const x).comp continuous_fst).sub
      ((continuous_eval_const x0).comp continuous_fst))
    ((continuous_primitive_eval x).comp continuous_snd)

/-- The zero-boundary submodule `c1ZeroSubmodule` is closed in `C(Icc 0 1, ℝ) × C(Icc 0 1, ℝ)`. -/
theorem isClosed_c1ZeroSubmodule :
    IsClosed (c1ZeroSubmodule : Set (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) := by
  let A := C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have heq : (c1ZeroSubmodule : Set A) =
      (c1Submodule : Set A) ∩ ({ p : A | p.1 x0 = 0 } ∩ { p : A | p.1 x1 = 0 }) := by ext p; rfl
  rw [heq]
  exact isClosed_c1Submodule.inter
    ((isClosed_eq ((continuous_eval_const x0).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_eval_const x1).comp continuous_fst) continuous_const))

/-- `C¹([0, 1])` is a complete normed space under the `C¹` maximum norm. -/
instance instCompleteSpaceC1Submodule : CompleteSpace ↥c1Submodule :=
  isClosed_c1Submodule.completeSpace_coe

/-- `C₀¹([0, 1])` is a complete normed space under the `C¹` maximum norm. -/
instance instCompleteSpaceC1ZeroSubmodule : CompleteSpace ↥c1ZeroSubmodule :=
  isClosed_c1ZeroSubmodule.completeSpace_coe

/-- The norm on `↥c1Submodule` is `max ‖y.1.1‖ ‖y.1.2‖`. -/
theorem norm_c1Submodule_eq (y : ↥c1Submodule) : ‖y‖ = max ‖y.1.1‖ ‖y.1.2‖ := by rfl
/-- The norm on `↥c1ZeroSubmodule` is `max ‖y.1.1‖ ‖y.1.2‖`. -/
theorem norm_c1ZeroSubmodule_eq (y : ↥c1ZeroSubmodule) : ‖y‖ = max ‖y.1.1‖ ‖y.1.2‖ := by rfl

/-- Evaluation of `y : ↥c1Submodule` as a function `ℝ → ℝ` via projection onto `[0, 1]`. -/
def c1Fun (y : ↥c1Submodule) (x : ℝ) : ℝ := y.1.1 (projIcc 0 1 zero_le_one x)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».c1Fun`. -/
theorem c1Fun_def (y : ↥c1Submodule) (x : ℝ) :
    c1Fun y x = y.1.1 (projIcc 0 1 zero_le_one x) := by rfl

/-- Evaluation of the derivative component of `y : ↥c1Submodule` via projection onto `[0, 1]`. -/
def c1DerivFun (y : ↥c1Submodule) (x : ℝ) : ℝ := y.1.2 (projIcc 0 1 zero_le_one x)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».c1DerivFun`. -/
theorem c1DerivFun_def (y : ↥c1Submodule) (x : ℝ) :
    c1DerivFun y x = y.1.2 (projIcc 0 1 zero_le_one x) := by rfl
/-- Inclusion of `↥c1ZeroSubmodule` into `↥c1Submodule`. -/
def c1ZeroToC1 (y : ↥c1ZeroSubmodule) : ↥c1Submodule := ⟨y.1, (mem_c1ZeroSubmodule_iff.mp y.2).1⟩
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».c1ZeroToC1`. -/
theorem c1ZeroToC1_def (y : ↥c1ZeroSubmodule) :
    c1ZeroToC1 y = ⟨y.1, (mem_c1ZeroSubmodule_iff.mp y.2).1⟩ := by rfl
/-- Evaluation of `y : ↥c1ZeroSubmodule` as a function `ℝ → ℝ` via projection onto `[0, 1]`. -/
def c1ZeroFun (y : ↥c1ZeroSubmodule) (x : ℝ) : ℝ := c1Fun (c1ZeroToC1 y) x
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».c1ZeroFun`. -/
theorem c1ZeroFun_def (y : ↥c1ZeroSubmodule) (x : ℝ) :
    c1ZeroFun y x = c1Fun (c1ZeroToC1 y) x := by rfl

/-- On `[0, 1]`, `derivWithin (c1Fun y) (Icc 0 1)` agrees with `c1DerivFun y`. -/
theorem derivWithin_c1Fun (y : ↥c1Submodule) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (c1Fun y) (Icc 0 1) x = c1DerivFun y x := by
  have hd : HasDerivWithinAt (c1Fun y) (y.1.2 ⟨x, hx⟩) (Icc 0 1) x := y.2 ⟨x, hx⟩
  rw [hd.derivWithin (uniqueDiffOn_Icc h01_lt x hx), c1DerivFun, projIcc_of_mem h01_le hx]

/-- Every element of `↥c1Submodule` defines a `C¹` function on `[0, 1]`. -/
theorem contDiffOn_c1Fun (y : ↥c1Submodule) : ContDiffOn ℝ 1 (c1Fun y) (Icc 0 1) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc h01_lt)).2
    ⟨fun x hx ↦ (y.2 ⟨x, hx⟩).differentiableWithinAt,
      ((y.1.2.continuous.comp continuous_projIcc).continuousOn).congr
        fun _ hx ↦ derivWithin_c1Fun y hx⟩

/-- Every element of `↥c1ZeroSubmodule` defines a `C¹` function on `[0, 1]`. -/
theorem contDiffOn_c1ZeroFun (y : ↥c1ZeroSubmodule) : ContDiffOn ℝ 1 (c1ZeroFun y) (Icc 0 1) :=
  contDiffOn_c1Fun (c1ZeroToC1 y)

/-- On `[0, 1]`, `derivWithin (c1ZeroFun y) (Icc 0 1)` agrees with `c1DerivFun (c1ZeroToC1 y)`. -/
theorem derivWithin_c1ZeroFun (y : ↥c1ZeroSubmodule) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (c1ZeroFun y) (Icc 0 1) x = c1DerivFun (c1ZeroToC1 y) x :=
  derivWithin_c1Fun (c1ZeroToC1 y) hx

@[simp] theorem c1ZeroFun_zero (y : ↥c1ZeroSubmodule) : c1ZeroFun y 0 = 0 := by
  simpa only [c1ZeroFun, c1Fun, c1ZeroToC1,
    projIcc_of_mem h01_le (left_mem_Icc.mpr h01_le)] using (mem_c1ZeroSubmodule_iff.mp y.2).2.1
@[simp] theorem c1ZeroFun_one (y : ↥c1ZeroSubmodule) : c1ZeroFun y 1 = 0 := by
  simpa only [c1ZeroFun, c1Fun, c1ZeroToC1,
    projIcc_of_mem h01_le (right_mem_Icc.mpr h01_le)] using (mem_c1ZeroSubmodule_iff.mp y.2).2.2
@[simp] theorem c1ZeroFun_zero_elem (x : ℝ) : c1ZeroFun 0 x = 0 := by
  rw [c1ZeroFun_def, c1Fun_def]; rfl
@[simp] theorem c1ZeroFun_add (y z : ↥c1ZeroSubmodule) (x : ℝ) :
    c1ZeroFun (y + z) x = c1ZeroFun y x + c1ZeroFun z x := by rfl
@[simp] theorem c1ZeroFun_sub (y z : ↥c1ZeroSubmodule) (x : ℝ) :
    c1ZeroFun (y - z) x = c1ZeroFun y x - c1ZeroFun z x := by rfl
@[simp] theorem c1ZeroFun_neg (y : ↥c1ZeroSubmodule) (x : ℝ) :
    c1ZeroFun (-y) x = -c1ZeroFun y x := by rfl
@[simp] theorem c1ZeroFun_smul (c : ℝ) (y : ↥c1ZeroSubmodule) (x : ℝ) :
    c1ZeroFun (c • y) x = c * c1ZeroFun y x := by rfl

/-- Constructor packaging a `C¹` function `y` on `[0, 1]` as an element of `↥c1Submodule`. -/
def mkC1 {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 1)) : ↥c1Submodule :=
  ⟨(⟨fun x ↦ y x.val, hy.continuousOn.domRestrict⟩,
    ⟨fun x ↦ derivWithin y (Icc 0 1) x.val,
      (hy.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl).domRestrict⟩),
    fun x ↦ (hy.differentiableOn one_ne_zero x.val x.2).hasDerivWithinAt.congr
      (fun s hs ↦ by dsimp only; rw [projIcc_of_mem h01_le hs]; rfl)
      (by dsimp only; rw [projIcc_of_mem h01_le x.2]; rfl)⟩

/-- Constructor packaging `y ∈ C¹([0, 1])` with `y 0 = 0` and `y 1 = 0` into `↥c1ZeroSubmodule`. -/
def mkC1Zero {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 1)) (h0 : y 0 = 0) (h1 : y 1 = 0) :
    ↥c1ZeroSubmodule := ⟨(mkC1 hy).1, (mkC1 hy).2, h0, h1⟩

/-- Evaluating `c1Fun (mkC1 hy)` on `[0, 1]` recovers `y`. -/
theorem c1Fun_mkC1_of_mem {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : c1Fun (mkC1 hy) x = y x := by
  rw [c1Fun, mkC1, projIcc_of_mem h01_le hx]; rfl

/-- Evaluating `c1ZeroFun (mkC1Zero hy h0 h1)` on `[0, 1]` recovers `y`. -/
theorem c1ZeroFun_mkC1Zero_of_mem {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 1))
    (h0 : y 0 = 0) (h1 : y 1 = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c1ZeroFun (mkC1Zero hy h0 h1) x = y x := c1Fun_mkC1_of_mem hy hx

/-- Two elements of `↥c1ZeroSubmodule` are equal iff their evaluations agree on `[0, 1]`. -/
theorem c1Zero_ext_iff {y z : ↥c1ZeroSubmodule} :
    y = z ↔ EqOn (c1ZeroFun y) (c1ZeroFun z) (Icc 0 1) := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
  · ext t; simpa only [c1ZeroFun, c1Fun, c1ZeroToC1, projIcc_of_mem h01_le t.2] using h t.2
  · ext t; have hd := derivWithin_congr h (h t.2)
    rw [derivWithin_c1ZeroFun y t.2, derivWithin_c1ZeroFun z t.2] at hd
    simpa only [c1DerivFun, c1ZeroToC1, projIcc_of_mem h01_le t.2] using hd

/-- Two packaged `C₀¹([0, 1])` elements are equal iff the underlying functions agree on `[0, 1]`. -/
theorem mkC1Zero_eq_iff {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 1)) (h0 : y 0 = 0) (h1 : y 1 = 0)
    (hz : ContDiffOn ℝ 1 z (Icc 0 1)) (hz0 : z 0 = 0) (hz1 : z 1 = 0) :
    mkC1Zero hy h0 h1 = mkC1Zero hz hz0 hz1 ↔ EqOn y z (Icc 0 1) := by
  rw [c1Zero_ext_iff]
  exact ⟨fun h x hx ↦ by simpa only [c1ZeroFun_mkC1Zero_of_mem hy h0 h1 hx,
      c1ZeroFun_mkC1Zero_of_mem hz hz0 hz1 hx] using h hx,
    fun h x hx ↦ by simp only [c1ZeroFun_mkC1Zero_of_mem hy h0 h1 hx,
      c1ZeroFun_mkC1Zero_of_mem hz hz0 hz1 hx, h hx]⟩

/-- Pointwise characterization of open balls around `0` in `↥c1ZeroSubmodule`. -/
theorem norm_c1Zero_lt_iff {h : ↥c1ZeroSubmodule} {δ : ℝ} (hδ : 0 < δ) :
    ‖h‖ < δ ↔ ∀ x ∈ Icc (0 : ℝ) 1,
      |c1ZeroFun h x| < δ ∧ |derivWithin (c1ZeroFun h) (Icc 0 1) x| < δ := by
  rw [norm_c1ZeroSubmodule_eq, max_lt_iff,
    ContinuousMap.norm_lt_iff (f := h.1.1) hδ, ContinuousMap.norm_lt_iff (f := h.1.2) hδ]
  refine ⟨fun ⟨h1, h2⟩ x hx ↦ ⟨?_, ?_⟩, fun hall ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · simpa only [Real.norm_eq_abs, c1ZeroFun, c1Fun, c1ZeroToC1,
      projIcc_of_mem h01_le hx] using h1 ⟨x, hx⟩
  · rw [derivWithin_c1ZeroFun h hx]
    simpa only [Real.norm_eq_abs, c1DerivFun, c1ZeroToC1,
      projIcc_of_mem h01_le hx] using h2 ⟨x, hx⟩
  · simpa only [Real.norm_eq_abs, c1ZeroFun, c1Fun, c1ZeroToC1,
      projIcc_of_mem h01_le t.2] using (hall t.val t.2).1
  · have ht := (hall t.val t.2).2; rw [derivWithin_c1ZeroFun h t.2] at ht
    simpa only [Real.norm_eq_abs, c1DerivFun, c1ZeroToC1, projIcc_of_mem h01_le t.2] using ht

/-- Pointwise characterization of the `C¹` distance between packaged elements of `C₀¹([0, 1])`. -/
theorem dist_mkC1Zero_lt_iff {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 1)) (hy0 : y 0 = 0) (hy1 : y 1 = 0)
    (hz : ContDiffOn ℝ 1 z (Icc 0 1)) (hz0 : z 0 = 0) (hz1 : z 1 = 0) {δ : ℝ} (hδ : 0 < δ) :
    dist (mkC1Zero hy hy0 hy1) (mkC1Zero hz hz0 hz1) < δ ↔
      ∀ x ∈ Icc (0 : ℝ) 1,
        |y x - z x| < δ ∧ |derivWithin y (Icc 0 1) x - derivWithin z (Icc 0 1) x| < δ := by
  rw [dist_eq_norm, norm_c1Zero_lt_iff (h := mkC1Zero hy hy0 hy1 - mkC1Zero hz hz0 hz1) hδ]
  refine forall₂_congr fun x hx ↦ ?_
  have hsub_eq : EqOn (c1ZeroFun (mkC1Zero hy hy0 hy1 - mkC1Zero hz hz0 hz1))
      (fun s ↦ y s - z s) (Icc 0 1) := fun s hs ↦ by
    simp only [c1ZeroFun_sub, c1ZeroFun_mkC1Zero_of_mem hy hy0 hy1 hs,
      c1ZeroFun_mkC1Zero_of_mem hz hz0 hz1 hs]
  have hderiv : derivWithin (c1ZeroFun (mkC1Zero hy hy0 hy1 - mkC1Zero hz hz0 hz1)) (Icc 0 1) x =
      derivWithin y (Icc 0 1) x - derivWithin z (Icc 0 1) x := by
    rw [derivWithin_congr hsub_eq (hsub_eq hx)]
    exact ((hy.differentiableOn one_ne_zero x hx).hasDerivWithinAt.fun_sub
      (hz.differentiableOn one_ne_zero x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc h01_lt x hx)
  rw [hsub_eq hx, hderiv]

/-- Strict local minimality of `F : X → β` at `x₀ : X`: `F x₀ < F x` on a punctured neighborhood. -/
def IsStrictLocalMin {X β : Type*} [TopologicalSpace X] [Preorder β] (F : X → β) (x₀ : X) :
    Prop := ∀ᶠ x in 𝓝[≠] x₀, F x₀ < F x
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».IsStrictLocalMin`. -/
theorem isStrictLocalMin_def {X β : Type*} [TopologicalSpace X] [Preorder β]
    (F : X → β) (x₀ : X) : IsStrictLocalMin F x₀ = (∀ᶠ x in 𝓝[≠] x₀, F x₀ < F x) := by rfl
@[grind =] theorem isStrictLocalMin_iff {X β : Type*} [TopologicalSpace X] [Preorder β]
    {F : X → β} {x₀ : X} : IsStrictLocalMin F x₀ ↔ ∀ᶠ x in 𝓝[≠] x₀, F x₀ < F x := by rfl

/-- Metric-space characterization of `Papers.«arxiv-2412.17166».IsStrictLocalMin` via an open
`δ`-ball. -/
theorem isStrictLocalMin_iff_metric {X β : Type*} [MetricSpace X] [Preorder β]
    {F : X → β} {x₀ : X} :
    IsStrictLocalMin F x₀ ↔ ∃ δ > 0, ∀ x, x ≠ x₀ → dist x x₀ < δ → F x₀ < F x := by
  rw [isStrictLocalMin_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hne hdist ↦ h hdist hne⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun {x} hdist hne ↦ h x hne hdist⟩⟩

/-- Every strict local minimizer is a local minimizer. -/
theorem IsStrictLocalMin.isLocalMin {X β : Type*} [TopologicalSpace X] [Preorder β]
    {F : X → β} {x₀ : X} (h : IsStrictLocalMin F x₀) : IsLocalMin F x₀ := by
  rw [isStrictLocalMin_iff, eventually_nhdsWithin_iff] at h
  exact h.mono fun x hx ↦ by by_cases hxeq : x = x₀; exacts [hxeq ▸ le_rfl, (hx hxeq).le]

/-! ### 2. Variational objective, partial derivatives, Taylor formula, and Euler's equation -/

/-- The variational objective functional `F(y) = ∫ x in 0..1, f ((y'(x), y(x)), x)`. -/
def variationalObjective (f : (ℝ × ℝ) × ℝ → ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f ((derivWithin y (Icc 0 1) x, y x), x)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».variationalObjective`. -/
theorem variationalObjective_def (f : (ℝ × ℝ) × ℝ → ℝ) (y : ℝ → ℝ) :
    variationalObjective f y = ∫ x in (0 : ℝ)..1, f ((derivWithin y (Icc 0 1) x, y x), x) := by
  rfl

/-- `Papers.«arxiv-2412.17166».variationalObjective` depends only on the values of `y` on
`[0, 1]`. -/
theorem variationalObjective_congr {f : (ℝ × ℝ) × ℝ → ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : EqOn y₁ y₂ (Icc 0 1)) : variationalObjective f y₁ = variationalObjective f y₂ := by
  rw [variationalObjective_def, variationalObjective_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le h01_le] at hx; rw [derivWithin_congr h (h hx), h hx]

/-- Restriction of the variational objective `F` to `↥c1ZeroSubmodule` (`C₀¹([0, 1])`). -/
def variationalObjectiveC1Zero (f : (ℝ × ℝ) × ℝ → ℝ) (y : ↥c1ZeroSubmodule) : ℝ :=
  variationalObjective f (c1ZeroFun y)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».variationalObjectiveC1Zero`. -/
theorem variationalObjectiveC1Zero_def (f : (ℝ × ℝ) × ℝ → ℝ) (y : ↥c1ZeroSubmodule) :
    variationalObjectiveC1Zero f y = variationalObjective f (c1ZeroFun y) := by rfl
@[simp] theorem variationalObjectiveC1Zero_mkC1Zero (f : (ℝ × ℝ) × ℝ → ℝ) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 1)) (h0 : y 0 = 0) (h1 : y 1 = 0) :
    variationalObjectiveC1Zero f (mkC1Zero hy h0 h1) = variationalObjective f y :=
  variationalObjective_congr fun _ hx ↦ c1ZeroFun_mkC1Zero_of_mem hy h0 h1 hx

/-- Partial derivative `∂f / ∂z₁` with respect to `z₁ = y'`. -/
def partialZ1 (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℝ := deriv (fun s ↦ f ((s, z.2), x)) z.1
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».partialZ1`. -/
theorem partialZ1_def (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :
    partialZ1 f z x = deriv (fun s ↦ f ((s, z.2), x)) z.1 := by rfl
/-- Partial derivative `∂f / ∂z₂` with respect to `z₂ = y`. -/
def partialZ2 (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℝ := deriv (fun s ↦ f ((z.1, s), x)) z.2
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».partialZ2`. -/
theorem partialZ2_def (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :
    partialZ2 f z x = deriv (fun s ↦ f ((z.1, s), x)) z.2 := by rfl
/-- Second partial derivative `∂²f / ∂z₁²`. -/
def partialZ1Z1 (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℝ :=
  deriv (fun s ↦ partialZ1 f (s, z.2) x) z.1
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».partialZ1Z1`. -/
theorem partialZ1Z1_def (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :
    partialZ1Z1 f z x = deriv (fun s ↦ partialZ1 f (s, z.2) x) z.1 := by rfl
/-- Second partial derivative `∂²f / ∂z₂²`. -/
def partialZ2Z2 (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℝ :=
  deriv (fun s ↦ partialZ2 f (z.1, s) x) z.2
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».partialZ2Z2`. -/
theorem partialZ2Z2_def (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :
    partialZ2Z2 f z x = deriv (fun s ↦ partialZ2 f (z.1, s) x) z.2 := by rfl
/-- Mixed second partial derivative `∂²f / (∂z₁ ∂z₂)`. -/
def partialZ1Z2 (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) : ℝ :=
  deriv (fun s ↦ partialZ1 f (z.1, s) x) z.2
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».partialZ1Z2`. -/
theorem partialZ1Z2_def (f : (ℝ × ℝ) × ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :
    partialZ1Z2 f z x = deriv (fun s ↦ partialZ1 f (z.1, s) x) z.2 := by rfl

private theorem hasDerivAt_slice_z1 {g : (ℝ × ℝ) × ℝ → ℝ} {z : ℝ × ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g (z, x)) :
    HasDerivAt (fun s ↦ g ((s, z.2), x)) (fderiv ℝ g (z, x) ((1, 0), 0)) z.1 :=
  ((rfl : ((z.1, z.2), x) = (z, x)) ▸ hg.hasFDerivAt).comp_hasDerivAt z.1
    (((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)).prodMk (hasDerivAt_const z.1 x))
private theorem hasDerivAt_slice_z2 {g : (ℝ × ℝ) × ℝ → ℝ} {z : ℝ × ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g (z, x)) :
    HasDerivAt (fun s ↦ g ((z.1, s), x)) (fderiv ℝ g (z, x) ((0, 1), 0)) z.2 :=
  ((rfl : ((z.1, z.2), x) = (z, x)) ▸ hg.hasFDerivAt).comp_hasDerivAt z.2
    (((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)).prodMk (hasDerivAt_const z.2 x))

private theorem partialZ1_eq_fderiv {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (z : ℝ × ℝ) (x : ℝ) : partialZ1 f z x = fderiv ℝ f (z, x) ((1, 0), 0) :=
  (hasDerivAt_slice_z1 (hf (z, x))).deriv
private theorem partialZ2_eq_fderiv {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (z : ℝ × ℝ) (x : ℝ) : partialZ2 f z x = fderiv ℝ f (z, x) ((0, 1), 0) :=
  (hasDerivAt_slice_z2 (hf (z, x))).deriv

/-- Joint continuity of `(z, x) ↦ partialZ1 f z x` for `C¹` integrands `f`. -/
theorem continuous_partialZ1 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1 f p.1 p.2) :=
  (show (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1 f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0), (0 : ℝ))) ∘ fderiv ℝ f from
    funext fun p ↦ partialZ1_eq_fderiv (hf.differentiable one_ne_zero) p.1 p.2) ▸
    (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- Joint continuity of `(z, x) ↦ partialZ2 f z x` for `C¹` integrands `f`. -/
theorem continuous_partialZ2 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2 f p.1 p.2) :=
  (show (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2 f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1), (0 : ℝ))) ∘ fderiv ℝ f from
    funext fun p ↦ partialZ2_eq_fderiv (hf.differentiable one_ne_zero) p.1 p.2) ▸
    (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem contDiff_one_partialZ1 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1 f p.1 p.2) :=
  (show (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1 f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0), (0 : ℝ))) ∘ fderiv ℝ f from
    funext fun p ↦ partialZ1_eq_fderiv ((hf.of_le one_le_two).differentiable one_ne_zero) p.1 p.2) ▸
    (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right (m := 1) le_rfl)

private theorem contDiff_one_partialZ2 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2 f p.1 p.2) :=
  (show (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2 f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1), (0 : ℝ))) ∘ fderiv ℝ f from
    funext fun p ↦ partialZ2_eq_fderiv ((hf.of_le one_le_two).differentiable one_ne_zero) p.1 p.2) ▸
    (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right (m := 1) le_rfl)

/-- Joint continuity of `(z, x) ↦ partialZ1Z1 f z x` for `C²` integrands `f`. -/
theorem continuous_partialZ1Z1 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1Z1 f p.1 p.2) := by
  simpa only [partialZ1Z1, partialZ1] using continuous_partialZ1 (contDiff_one_partialZ1 hf)
/-- Joint continuity of `(z, x) ↦ partialZ2Z2 f z x` for `C²` integrands `f`. -/
theorem continuous_partialZ2Z2 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2Z2 f p.1 p.2) := by
  simpa only [partialZ2Z2, partialZ2] using continuous_partialZ2 (contDiff_one_partialZ2 hf)
/-- Joint continuity of `(z, x) ↦ partialZ1Z2 f z x` for `C²` integrands `f`. -/
theorem continuous_partialZ1Z2 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1Z2 f p.1 p.2) := by
  simpa only [partialZ1Z2, partialZ2] using continuous_partialZ2 (contDiff_one_partialZ1 hf)

/-- Symmetry of mixed second partials `∂²f / (∂z₁ ∂z₂) = ∂²f / (∂z₂ ∂z₁)` for `C²` `f`. -/
theorem deriv_partialZ2_eq_partialZ1Z2 {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (z : ℝ × ℝ) (x : ℝ) : deriv (fun s ↦ partialZ2 f (s, z.2) x) z.1 = partialZ1Z2 f z x := by
  let e1 : (ℝ × ℝ) × ℝ := ((1, 0), 0); let e2 : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  let A1 := ContinuousLinearMap.apply ℝ ℝ e1; let A2 := ContinuousLinearMap.apply ℝ ℝ e2
  have hf1 := (hf.of_le one_le_two).differentiable one_ne_zero
  have hfd := (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hF1 : (fun p : (ℝ × ℝ) × ℝ ↦ partialZ1 f p.1 p.2) = A1 ∘ fderiv ℝ f :=
    funext fun p ↦ partialZ1_eq_fderiv hf1 p.1 p.2
  have hF2 : (fun p : (ℝ × ℝ) × ℝ ↦ partialZ2 f p.1 p.2) = A2 ∘ fderiv ℝ f :=
    funext fun p ↦ partialZ2_eq_fderiv hf1 p.1 p.2
  have hd2 : HasDerivAt (fun s ↦ partialZ2 f (s, z.2) x)
      (fderiv ℝ (fderiv ℝ f) (z, x) e1 e2) z.1 := by
    have hcomp := A2.hasFDerivAt.comp (z, x) (hfd (z, x)).hasFDerivAt
    have hsl := hasDerivAt_slice_z1 hcomp.differentiableAt; rw [hcomp.fderiv] at hsl
    simpa only [← hF2, A2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      using hsl
  have hd1 : HasDerivAt (fun s ↦ partialZ1 f (z.1, s) x)
      (fderiv ℝ (fderiv ℝ f) (z, x) e2 e1) z.2 := by
    have hcomp := A1.hasFDerivAt.comp (z, x) (hfd (z, x)).hasFDerivAt
    have hsl := hasDerivAt_slice_z2 hcomp.differentiableAt; rw [hcomp.fderiv] at hsl
    simpa only [← hF1, A1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      using hsl
  rw [hd2.deriv, partialZ1Z2_def, hd1.deriv]
  exact (hf.contDiffAt (x := (z, x))).isSymmSndFDerivAt (n := 2) (by simp) e1 e2

private theorem hasDerivAt_line_of_differentiable {g : (ℝ × ℝ) × ℝ → ℝ} (hg : Differentiable ℝ g)
    (z w : ℝ × ℝ) (x t : ℝ) : HasDerivAt (fun s ↦ g ((z.1 + s * w.1, z.2 + s * w.2), x))
      (partialZ1 g (z + t • w) x * w.1 + partialZ2 g (z + t • w) x * w.2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ z.1 + s * w.1) w.1 t :=
    ((hasDerivAt_const t z.1).fun_add ((hasDerivAt_id' t).mul_const w.1)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ z.2 + s * w.2) w.2 t :=
    ((hasDerivAt_const t z.2).fun_add ((hasDerivAt_id' t).mul_const w.2)).congr_deriv (by ring)
  have hcurve : HasDerivAt (fun s : ℝ ↦ ((z.1 + s * w.1, z.2 + s * w.2), x)) ((w.1, w.2), 0) t :=
    (h1.prodMk h2).prodMk (hasDerivAt_const t x)
  have hpt : ((z.1 + t * w.1, z.2 + t * w.2), x) = (z + t • w, x) := by rfl
  refine ((hpt ▸ (hg (z + t • w, x)).hasFDerivAt).comp_hasDerivAt t hcurve).congr_deriv ?_
  have hvec : ((w.1, w.2), (0 : ℝ)) = w.1 • ((1, 0), (0 : ℝ)) + w.2 • ((0, 1), (0 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    partialZ1_eq_fderiv hg, partialZ2_eq_fderiv hg]; ring

/-- First directional derivative of `t ↦ f ((z.1 + t * w.1, z.2 + t * w.2), x)` for `C¹` `f`. -/
theorem hasDerivAt_line_integrand {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (z w : ℝ × ℝ) (x t : ℝ) :
    HasDerivAt (fun s ↦ f ((z.1 + s * w.1, z.2 + s * w.2), x))
      (partialZ1 f (z + t • w) x * w.1 + partialZ2 f (z + t • w) x * w.2) t :=
  hasDerivAt_line_of_differentiable (hf.differentiable one_ne_zero) z w x t

/-- Second directional derivative along `t ↦ z + t • w` for `C²` integrands `f`. -/
theorem hasDerivAt_second_line_integrand {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (z w : ℝ × ℝ) (x t : ℝ) :
    HasDerivAt
      (fun s ↦ partialZ1 f (z + s • w) x * w.1 + partialZ2 f (z + s • w) x * w.2)
      (partialZ1Z1 f (z + t • w) x * w.1 ^ 2 +
        2 * partialZ1Z2 f (z + t • w) x * w.1 * w.2 +
        partialZ2Z2 f (z + t • w) x * w.2 ^ 2) t := by
  let F1 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ partialZ1 f p.1 p.2
  let F2 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ partialZ2 f p.1 p.2
  have hd1 := hasDerivAt_line_of_differentiable
    ((contDiff_one_partialZ1 hf).differentiable one_ne_zero) z w x t
  have hd2 := hasDerivAt_line_of_differentiable
    ((contDiff_one_partialZ2 hf).differentiable one_ne_zero) z w x t
  have hsymm : partialZ1 F2 (z + t • w) x = partialZ1Z2 f (z + t • w) x :=
    deriv_partialZ2_eq_partialZ1Z2 hf (z + t • w) x
  have h11 : partialZ1 F1 (z + t • w) x = partialZ1Z1 f (z + t • w) x := by rfl
  have h12 : partialZ2 F1 (z + t • w) x = partialZ1Z2 f (z + t • w) x := by rfl
  have h22 : partialZ2 F2 (z + t • w) x = partialZ2Z2 f (z + t • w) x := by rfl
  refine (show HasDerivAt (fun s ↦ F1 ((z.1 + s * w.1, z.2 + s * w.2), x) * w.1 +
      F2 ((z.1 + s * w.1, z.2 + s * w.2), x) * w.2) _ t from
    (hd1.mul_const w.1).fun_add (hd2.mul_const w.2)).congr_deriv ?_
  rw [h11, h12, hsymm, h22]; ring

/-- Second-order Taylor expansion with integral remainder along `z + s • w` for `C²` `f`. -/
theorem line_taylor_two {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z w : ℝ × ℝ) (x : ℝ) :
    f ((z.1 + w.1, z.2 + w.2), x) =
      f (z, x) + (partialZ1 f z x * w.1 + partialZ2 f z x * w.2) +
        ∫ s in (0 : ℝ)..1, (1 - s) *
          (partialZ1Z1 f (z.1 + s * w.1, z.2 + s * w.2) x * w.1 ^ 2 +
            2 * partialZ1Z2 f (z.1 + s * w.1, z.2 + s * w.2) x * w.1 * w.2 +
            partialZ2Z2 f (z.1 + s * w.1, z.2 + s * w.2) x * w.2 ^ 2) := by
  let φ : ℝ → ℝ := fun s ↦ f ((z.1 + s * w.1, z.2 + s * w.2), x)
  let φ1 : ℝ → ℝ := fun s ↦ partialZ1 f (z + s • w) x * w.1 + partialZ2 f (z + s • w) x * w.2
  let φ2 : ℝ → ℝ := fun s ↦ partialZ1Z1 f (z.1 + s * w.1, z.2 + s * w.2) x * w.1 ^ 2 +
    2 * partialZ1Z2 f (z.1 + s * w.1, z.2 + s * w.2) x * w.1 * w.2 +
    partialZ2Z2 f (z.1 + s * w.1, z.2 + s * w.2) x * w.2 ^ 2
  have hΨ_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ φ t + (1 - t) * φ1 t) ((1 - s) * φ2 s) s :=
    fun s ↦ by
      have hdφ : HasDerivAt φ (φ1 s) s := hasDerivAt_line_integrand (hf.of_le one_le_two) z w x s
      have hdφ1 : HasDerivAt φ1 (φ2 s) s := hasDerivAt_second_line_integrand hf z w x s
      exact (hdφ.fun_add (((hasDerivAt_const s (1 : ℝ)).fun_sub
        (hasDerivAt_id' s)).fun_mul hdφ1)).congr_deriv (by ring)
  have hpath : Continuous (fun s : ℝ ↦ ((z.1 + s * w.1, z.2 + s * w.2), x)) := by fun_prop
  have hφ2_cont : Continuous (fun s : ℝ ↦ (1 - s) * φ2 s) := by
    have hc11 := (continuous_partialZ1Z1 hf).comp hpath
    have hc12 := (continuous_partialZ1Z2 hf).comp hpath
    have hc22 := (continuous_partialZ2Z2 hf).comp hpath; fun_prop
  have hftc := integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΨ_deriv s)
    (hφ2_cont.intervalIntegrable (μ := volume) 0 1)
  have hφ0 : φ 0 = f (z, x) := by simp [φ]
  have hφ1_val : φ 1 = f ((z.1 + w.1, z.2 + w.2), x) := by simp [φ]
  linarith [show φ1 0 = partialZ1 f z x * w.1 + partialZ2 f z x * w.2 by simp [φ1]]

/-- A trajectory `yStar : ℝ → ℝ` solves **Euler's equation** on `[0, 1]` for `f`. -/
def IsEulerSol (f : (ℝ × ℝ) × ℝ → ℝ) (yStar : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ partialZ1 f (derivWithin yStar (Icc 0 1) t, yStar t) t)
      (partialZ2 f (derivWithin yStar (Icc 0 1) x, yStar x) x) (Icc 0 1) x
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».IsEulerSol`. -/
theorem isEulerSol_def (f : (ℝ × ℝ) × ℝ → ℝ) (yStar : ℝ → ℝ) :
    IsEulerSol f yStar =
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ partialZ1 f (derivWithin yStar (Icc 0 1) t, yStar t) t)
          (partialZ2 f (derivWithin yStar (Icc 0 1) x, yStar x) x) (Icc 0 1) x) := by rfl
@[grind =] theorem isEulerSol_iff {f : (ℝ × ℝ) × ℝ → ℝ} {yStar : ℝ → ℝ} :
    IsEulerSol f yStar ↔
      ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ partialZ1 f (derivWithin yStar (Icc 0 1) t, yStar t) t)
          (partialZ2 f (derivWithin yStar (Icc 0 1) x, yStar x) x) (Icc 0 1) x := by rfl

/-- `Papers.«arxiv-2412.17166».IsEulerSol` is invariant under equality of functions on `[0, 1]`. -/
theorem IsEulerSol.congr {f : (ℝ × ℝ) × ℝ → ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : IsEulerSol f y₁) (heq : EqOn y₁ y₂ (Icc 0 1)) : IsEulerSol f y₂ := by
  intro x hx
  have hmom : EqOn (fun t ↦ partialZ1 f (derivWithin y₂ (Icc 0 1) t, y₂ t) t)
      (fun t ↦ partialZ1 f (derivWithin y₁ (Icc 0 1) t, y₁ t) t) (Icc 0 1) := fun t ht ↦ by
    dsimp only; rw [derivWithin_congr heq (heq ht), heq ht]
  have hrhs : partialZ2 f (derivWithin y₁ (Icc 0 1) x, y₁ x) x =
      partialZ2 f (derivWithin y₂ (Icc 0 1) x, y₂ x) x := by
    rw [derivWithin_congr heq (heq hx), heq hx]
  exact ((h x hx).congr hmom (hmom hx)).congr_deriv hrhs

/-- **Necessary Euler optimality condition**: local minimizers of `variationalObjectiveC1Zero f`
in `C₀¹([0, 1])` solve Euler's equation on `[0, 1]`. -/
theorem isEulerSol_of_isLocalMin {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {yStar : ↥c1ZeroSubmodule} (hmin : IsLocalMin (variationalObjectiveC1Zero f) yStar) :
    IsEulerSol f (c1ZeroFun yStar) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun p ↦ f ((p.2.2, p.2.1), p.1)
  let Gq : ℝ × ℝ × ℝ → ℝ := fun p ↦ partialZ2 f (p.2.2, p.2.1) p.1
  let Gv : ℝ × ℝ × ℝ → ℝ := fun p ↦ partialZ1 f (p.2.2, p.2.1) p.1
  have hswap : Continuous (fun p : ℝ × ℝ × ℝ ↦ ((p.2.2, p.2.1), p.1)) := by fun_prop
  have hGq : Continuous Gq := (continuous_partialZ2 hf).comp hswap
  have hGv : Continuous Gv := (continuous_partialZ1 hf).comp hswap
  let S : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod 0
  have hL_fderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q v : ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v) := fun t _ q v ↦ by
    have haff : HasFDerivAt (fun p : ℝ × ℝ ↦ S p + ((0, 0), t)) S (q, v) :=
      (S.hasFDerivAt.add (hasFDerivAt_const (((0 : ℝ), (0 : ℝ)), t) (q, v))).congr_fderiv
        (add_zero S)
    have hpt : S (q, v) + ((0, 0), t) = ((v, q), t) := by ext <;> simp [S]
    have hcomp : HasFDerivAt (f ∘ fun p : ℝ × ℝ ↦ S p + ((0, 0), t))
        ((fderiv ℝ f (S (q, v) + ((0, 0), t))).comp S) (q, v) :=
      (hf.differentiable one_ne_zero (S (q, v) + ((0, 0), t))).hasFDerivAt.comp (q, v) haff
    rw [show (f ∘ fun p : ℝ × ℝ ↦ S p + ((0, 0), t)) = fun p : ℝ × ℝ ↦ L (t, p.1, p.2) from
      funext fun ⟨_, _⟩ ↦ by simp [L, S]] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dv⟩ ↦ ?_)
    have hvec : S (dq, dv) = dv • ((1, 0), (0 : ℝ)) + dq • ((0, 1), (0 : ℝ)) := by ext <;> simp [S]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial, hpt, hvec, map_add, map_smul,
      smul_eq_mul, Gq, Gv, partialZ1_eq_fderiv (hf.differentiable one_ne_zero),
      partialZ2_eq_fderiv (hf.differentiable one_ne_zero)]; ring
  have hu : ContDiffOn ℝ 1 (c1ZeroFun yStar) (Icc 0 1) := contDiffOn_c1ZeroFun yStar
  have hLint := TauCeti.intervalIntegrable_lagrangian_of_continuous h01_lt
    (hf.continuous.comp hswap) hu
  have hstat : ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      TauCeti.firstVariation Gq Gv (c1ZeroFun yStar) η 0 1 = 0 := fun η hη hη0 hη1 ↦ by
    let γ : ℝ → ↥c1ZeroSubmodule := fun s ↦ yStar + s • mkC1Zero hη hη0 hη1
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hmin_line := ((by simpa [γ] using hmin :
      IsLocalMin (variationalObjectiveC1Zero f) (γ 0))).comp_continuous hγ_cont.continuousAt
    have hact_eq : variationalObjectiveC1Zero f ∘ γ =
        fun s : ℝ ↦ TauCeti.intervalAction L (fun t ↦ c1ZeroFun yStar t + s • η t) 0 1 := by
      ext s; rw [Function.comp_apply, variationalObjectiveC1Zero_def, TauCeti.intervalAction_def]
      simpa only [variationalObjective_def, L] using variationalObjective_congr fun t ht ↦ by
        simp only [γ, c1ZeroFun_add, c1ZeroFun_smul,
          c1ZeroFun_mkC1Zero_of_mem hη hη0 hη1 ht, smul_eq_mul]
    rw [hact_eq] at hmin_line
    exact TauCeti.firstVariation_eq_zero_of_isLocalMin h01_lt hGq hGv hL_fderiv hu hη
      hLint hmin_line
  obtain ⟨hmom_c1, hEL⟩ := TauCeti.contDiffOn_momentum_and_eulerLagrange h01_lt hGq hGv hu hstat
  intro x hx; have hd := (hmom_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  rwa [hEL x hx] at hd

/-- Strict local minimizers of `variationalObjectiveC1Zero f` solve Euler's equation. -/
theorem isEulerSol_of_isStrictLocalMin {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {yStar : ↥c1ZeroSubmodule} (hmin : IsStrictLocalMin (variationalObjectiveC1Zero f) yStar) :
    IsEulerSol f (c1ZeroFun yStar) :=
  isEulerSol_of_isLocalMin hf hmin.isLocalMin

/-- Vanishing of the first variation along any `h ∈ C₀¹([0, 1])` at a solution of Euler's
equation. -/
theorem integral_firstVariation_eq_zero_of_isEulerSol {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {yStar : ℝ → ℝ} (hyStar : ContDiffOn ℝ 1 yStar (Icc 0 1))
    (hEuler : IsEulerSol f yStar) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1))
    (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    ∫ x in (0 : ℝ)..1,
      (partialZ1 f (derivWithin yStar (Icc 0 1) x, yStar x) x * derivWithin h (Icc 0 1) x +
        partialZ2 f (derivWithin yStar (Icc 0 1) x, yStar x) x * h x) = 0 := by
  let M : ℝ → ℝ := fun x ↦ partialZ1 f (derivWithin yStar (Icc 0 1) x, yStar x) x
  let N : ℝ → ℝ := fun x ↦ partialZ2 f (derivWithin yStar (Icc 0 1) x, yStar x) x
  have hjet : ContinuousOn (fun x ↦ ((derivWithin yStar (Icc 0 1) x, yStar x), x)) (Icc 0 1) :=
    ((hyStar.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl).prodMk
      hyStar.continuousOn).prodMk continuousOn_id
  have hM_cont : ContinuousOn M (Icc 0 1) := (continuous_partialZ1 hf).comp_continuousOn hjet
  have hN_cont : ContinuousOn N (Icc 0 1) := (continuous_partialZ2 hf).comp_continuousOn hjet
  have hh'_cont := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have hprod_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ M t * h t) (M x * derivWithin h (Icc 0 1) x + N x * h x) x :=
    fun x hx ↦ (((hEuler x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).fun_mul
      ((hh.differentiableOn one_ne_zero x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))).congr_deriv (by ring)
  have hint := ((hM_cont.mul hh'_cont).add
    (hN_cont.mul hh.continuousOn)).intervalIntegrable_of_Icc (μ := volume) h01_le
  simpa only [M, N, hh0, hh1, mul_zero, sub_self] using
    integral_eq_sub_of_hasDerivAt_of_le h01_le
      (show ContinuousOn (fun t ↦ M t * h t) (Icc 0 1) from hM_cont.mul hh.continuousOn)
      hprod_deriv hint

end Papers.arxiv_2412_17166

end
