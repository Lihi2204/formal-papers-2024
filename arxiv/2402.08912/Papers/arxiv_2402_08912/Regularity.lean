module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.ConvectionDiffusionBVP

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shishkin Regularity Decomposition for Singularly Perturbed Convection-Diffusion

This module formalizes the Shishkin solution decomposition `w = S + E` into a smooth outer part
`S` and an exponential boundary-layer part `E` concentrated near `x = 1` for the singularly
perturbed two-point boundary value problem in `arXiv:2402.08912v1`, proved unconditionally under
standard Lean axioms for any prescribed derivative order `q : ℕ`.

## Main declarations

- `Papers.arxiv_2402_08912.IsShishkinDecomposition`: smooth outer and boundary-layer
  decomposition predicate `w = S + E` on `[0, 1]` with `L S = f`, `L E = 0`, `|S^{(i)}(x)| ≤ C`,
  and `|E^{(i)}(x)| ≤ C ε^{-i} exp(-α (1 - x) / ε)` for `0 ≤ i ≤ q`.
- `Papers.arxiv_2402_08912.exists_shishkinDecomposition`: uniform `ε`-independent existence of a
  Shishkin decomposition of arbitrary order `q : ℕ` for smooth coercive data.
- `Papers.arxiv_2402_08912.exists_shishkinDecomposition_succ`: specialization to `q = k + 1`.
- `Papers.arxiv_2402_08912.exists_shishkinDecomposition_add_two`: specialization to `q = k + 2`
  used in the fine-mesh supercloseness analysis.
- `Papers.arxiv_2402_08912.exists_shishkinDecomposition_benchmark`: concrete non-vacuous
  instantiation on the benchmark convection-diffusion problem.

## Source correspondence

- Section 2.1 (`\label{Thm:regularity}`, `lines 223–240`): decomposition
  `w = S + E` with `L S = f`, `L E = 0`, and uniform derivative bounds on `S^{(i)}` and `E^{(i)}`
  up to order `k + 1` (and arbitrary smooth order `q` when `a, b, f ∈ C^∞`, `line 235`, including
  `q = k + 2` in Section 5 `\eqref{eq:chi E-LE}`, `line 849`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ### 1. Shishkin Solution Decomposition Predicate and API -/

/-- Shishkin smooth and boundary-layer decomposition of order `q` with constant `C` on `[0, 1]`:
`S, E ∈ C^∞(ℝ)`, `w = S + E` on `[0, 1]`, `L_ε S = f` and `L_ε E = 0` on `[0, 1]`, and for all
`0 ≤ i ≤ q` and `x ∈ [0, 1]`, `|S^{(i)}(x)| ≤ C` and
`|E^{(i)}(x)| ≤ C ε^{-i} exp(-α (1 - x) / ε)`. -/
def IsShishkinDecomposition (ε α : ℝ) (a b f w S E : ℝ → ℝ) (q : ℕ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ S ∧
  ContDiff ℝ ∞ E ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, w x = S x + E x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b S x = f x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) ∧
  (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i S x| ≤ C) ∧
  (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |iteratedDeriv i E x| ≤ C * ε ^ (-(i : ℝ)) * Real.exp (-α * (1 - x) / ε))

/-- Unfolded definition of `IsShishkinDecomposition`. -/
theorem isShishkinDecomposition_def (ε α : ℝ) (a b f w S E : ℝ → ℝ) (q : ℕ) (C : ℝ) :
    IsShishkinDecomposition ε α a b f w S E q C ↔
      ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ E ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, w x = S x + E x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b S x = f x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) ∧
        (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i S x| ≤ C) ∧
        (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDeriv i E x| ≤ C * ε ^ (-(i : ℝ)) * Real.exp (-α * (1 - x) / ε)) := by rfl

@[simp, grind =]
theorem isShishkinDecomposition_iff {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ} :
    IsShishkinDecomposition ε α a b f w S E q C ↔
      ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ E ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, w x = S x + E x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b S x = f x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) ∧
        (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i S x| ≤ C) ∧
        (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDeriv i E x| ≤ C * ε ^ (-(i : ℝ)) * Real.exp (-α * (1 - x) / ε)) := by rfl

/-- Smoothness `ContDiff ℝ ∞ S` of the smooth component. -/
theorem IsShishkinDecomposition.contDiff_smooth {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ}
    (h : IsShishkinDecomposition ε α a b f w S E q C) : ContDiff ℝ ∞ S := h.1

/-- Smoothness `ContDiff ℝ ∞ E` of the boundary-layer component. -/
theorem IsShishkinDecomposition.contDiff_layer {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ}
    (h : IsShishkinDecomposition ε α a b f w S E q C) : ContDiff ℝ ∞ E := h.2.1

/-- Pointwise decomposition `w x = S x + E x` on `[0, 1]`. -/
theorem IsShishkinDecomposition.eq_add_on_Icc {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ}
    (h : IsShishkinDecomposition ε α a b f w S E q C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    w x = S x + E x := h.2.2.1 x hx

/-- Inhomogeneous differential equation `L_ε S = f` on `[0, 1]`. -/
theorem IsShishkinDecomposition.convDiffOp_smooth {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ}
    (h : IsShishkinDecomposition ε α a b f w S E q C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    convDiffOp ε a b S x = f x := h.2.2.2.1 x hx

/-- Homogeneous differential equation `L_ε E = 0` on `[0, 1]`. -/
theorem IsShishkinDecomposition.convDiffOp_layer {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q : ℕ} {C : ℝ}
    (h : IsShishkinDecomposition ε α a b f w S E q C) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    convDiffOp ε a b E x = 0 := h.2.2.2.2.1 x hx

/-- Derivative bound `|S^{(i)}(x)| ≤ C` on `[0, 1]` for `i ≤ q`. -/
theorem IsShishkinDecomposition.abs_iteratedDeriv_smooth_le {ε α : ℝ} {a b f w S E : ℝ → ℝ}
    {q i : ℕ} {C : ℝ} (h : IsShishkinDecomposition ε α a b f w S E q C) (hi : i ≤ q)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |iteratedDeriv i S x| ≤ C :=
  h.2.2.2.2.2.1 i hi x hx

/-- Derivative bound `|E^{(i)}(x)| ≤ C ε^{-i} exp(-α (1 - x) / ε)` on `[0, 1]` for `i ≤ q`. -/
theorem IsShishkinDecomposition.abs_iteratedDeriv_layer_le {ε α : ℝ} {a b f w S E : ℝ → ℝ}
    {q i : ℕ} {C : ℝ} (h : IsShishkinDecomposition ε α a b f w S E q C) (hi : i ≤ q)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv i E x| ≤ C * ε ^ (-(i : ℝ)) * Real.exp (-α * (1 - x) / ε) :=
  h.2.2.2.2.2.2 i hi x hx

/-- Both `S` and `E` belong to `MemBrokenH P m` for every partition `P` and order `m`. -/
theorem IsShishkinDecomposition.memBrokenH_components {ε α : ℝ} {a b f w S E : ℝ → ℝ}
    {q : ℕ} {C : ℝ} (h : IsShishkinDecomposition ε α a b f w S E q C)
    {N : ℕ} (P : UnitPartition1D N) (m : ℕ) :
    MemBrokenH P m S ∧ MemBrokenH P m E :=
  ⟨memBrokenH_of_contDiff P m (h.contDiff_smooth.of_le (by simp)),
    memBrokenH_of_contDiff P m (h.contDiff_layer.of_le (by simp))⟩

/-- Monotonicity of `IsShishkinDecomposition` in both `q₁ ≤ q₂` and `C₁ ≤ C₂` (`0 < ε`). -/
theorem IsShishkinDecomposition.mono {ε α : ℝ} {a b f w S E : ℝ → ℝ} {q₁ q₂ : ℕ} {C₁ C₂ : ℝ}
    (hε : 0 < ε) (hq : q₁ ≤ q₂) (hC : C₁ ≤ C₂)
    (h : IsShishkinDecomposition ε α a b f w S E q₂ C₁) :
    IsShishkinDecomposition ε α a b f w S E q₁ C₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun i hi x hx ↦ (h.abs_iteratedDeriv_smooth_le (hi.trans hq) hx).trans hC,
    fun i hi x hx ↦ (h.abs_iteratedDeriv_layer_le (hi.trans hq) hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hε.le _)) (Real.exp_pos _).le

/-! ### 2. Smooth Positive Convection Extension and Outer Asymptotic Expansion -/

private lemma contDiff_infty_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (deriv u) :=
  contDiff_infty.mpr fun m ↦
    ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (hu.of_le (m := (m + 1 : ℕ)) (by simp))).2.2

private lemma contDiff_infty_iteratedDeriv (m : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (iteratedDeriv m u) := by
  induction m with
  | zero => simpa using hu
  | succ m ih => rw [iteratedDeriv_succ]; exact contDiff_infty_deriv ih

private lemma hasDerivAt_integral_zero {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private lemma contDiff_infty_integral_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    hasDerivAt_integral_zero hg.continuous
  have hdiff : Differentiable ℝ (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) :=
    fun x ↦ (hd x).differentiableAt
  have hderiv : deriv (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) = g := funext fun x ↦ (hd x).deriv
  refine contDiff_infty.mpr fun m ↦ ?_
  induction m with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m _ =>
    exact (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
      ⟨hdiff, by simp, by rw [hderiv]; exact hg.of_le (by simp)⟩

private noncomputable def posConvectionExt (α : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((a x - α / 2) / (α / 2)) * a x +
    (1 - Real.smoothTransition ((a x - α / 2) / (α / 2))) * α

private lemma contDiff_posConvectionExt (α : ℝ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (posConvectionExt α a) := by
  unfold posConvectionExt
  have hθ : ContDiff ℝ ∞ (fun x ↦ Real.smoothTransition ((a x - α / 2) / (α / 2))) :=
    Real.smoothTransition.contDiff.comp ((ha.sub contDiff_const).div_const _)
  exact (hθ.mul ha).add ((contDiff_const.sub hθ).mul contDiff_const)

private lemma posConvectionExt_eq_of_le {α : ℝ} (hα : 0 < α) {a : ℝ → ℝ} {x : ℝ}
    (hx : α ≤ a x) : posConvectionExt α a x = a x := by
  have h1 : 1 ≤ (a x - α / 2) / (α / 2) := by rw [le_div_iff₀ (half_pos hα)]; linarith
  simp [posConvectionExt, Real.smoothTransition.one_of_one_le h1]

private lemma half_le_posConvectionExt {α : ℝ} (hα : 0 < α) (a : ℝ → ℝ) (x : ℝ) :
    α / 2 ≤ posConvectionExt α a x := by
  let t : ℝ := (a x - α / 2) / (α / 2)
  let s : ℝ := Real.smoothTransition t
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg t
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one t
  change α / 2 ≤ s * a x + (1 - s) * α
  by_cases hle : a x ≤ α / 2
  · rw [show s = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hα).le)]; linarith
  · push Not at hle; nlinarith

private noncomputable def solveTransport (a_pos b rhs : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(∫ t in (0 : ℝ)..x, b t / a_pos t)) *
    ∫ t in (0 : ℝ)..x, Real.exp (∫ τ in (0 : ℝ)..t, b τ / a_pos τ) * (rhs t / a_pos t)

private lemma solveTransport_spec {a_pos b rhs : ℝ → ℝ} (ha : ContDiff ℝ ∞ a_pos)
    (ha_ne : ∀ x : ℝ, a_pos x ≠ 0) (hb : ContDiff ℝ ∞ b) (hrhs : ContDiff ℝ ∞ rhs) :
    ContDiff ℝ ∞ (solveTransport a_pos b rhs) ∧
      solveTransport a_pos b rhs 0 = 0 ∧
      ∀ x : ℝ, a_pos x * deriv (solveTransport a_pos b rhs) x +
        b x * solveTransport a_pos b rhs x = rhs x := by
  let qf : ℝ → ℝ := fun t ↦ b t / a_pos t
  have hqf_cd : ContDiff ℝ ∞ qf := hb.div ha ha_ne
  let A : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, qf t
  have hA_cd : ContDiff ℝ ∞ A := contDiff_infty_integral_zero hqf_cd
  let ig : ℝ → ℝ := fun t ↦ Real.exp (A t) * (rhs t / a_pos t)
  have hig_cd : ContDiff ℝ ∞ ig := (Real.contDiff_exp.comp hA_cd).mul (hrhs.div ha ha_ne)
  let K : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ig t
  have hK_cd : ContDiff ℝ ∞ K := contDiff_infty_integral_zero hig_cd
  have hS_eq : solveTransport a_pos b rhs = fun x ↦ Real.exp (-A x) * K x := rfl
  refine ⟨hS_eq ▸ (Real.contDiff_exp.comp hA_cd.neg).mul hK_cd, by simp [solveTransport],
    fun x ↦ ?_⟩
  have hA_d : HasDerivAt A (b x / a_pos x) x := hasDerivAt_integral_zero hqf_cd.continuous x
  have hK_d : HasDerivAt K (Real.exp (A x) * (rhs x / a_pos x)) x :=
    hasDerivAt_integral_zero hig_cd.continuous x
  have hexp_d : HasDerivAt (fun y ↦ Real.exp (-A y))
      (Real.exp (-A x) * -(b x / a_pos x)) x := by simpa [mul_comm] using hA_d.neg.exp
  have hprod_d : HasDerivAt (fun y ↦ Real.exp (-A y) * K y)
      ((Real.exp (-A x) * -(b x / a_pos x)) * K x +
        Real.exp (-A x) * (Real.exp (A x) * (rhs x / a_pos x))) x := hexp_d.mul hK_d
  rw [hS_eq, hprod_d.deriv]
  have hcancel : Real.exp (-A x) * Real.exp (A x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    a_pos x * ((Real.exp (-A x) * -(b x / a_pos x)) * K x +
          Real.exp (-A x) * (Real.exp (A x) * (rhs x / a_pos x))) +
        b x * (Real.exp (-A x) * K x)
        = -(b x * (a_pos x / a_pos x)) * (Real.exp (-A x) * K x) +
            (Real.exp (-A x) * Real.exp (A x)) * (rhs x * (a_pos x / a_pos x)) +
            b x * (Real.exp (-A x) * K x) := by ring
    _ = rhs x := by rw [div_self (ha_ne x), hcancel]; ring

private noncomputable def outerTerm (a_pos b f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => solveTransport a_pos b f
  | m + 1 => solveTransport a_pos b (deriv (deriv (outerTerm a_pos b f m)))

private lemma outerTerm_spec {a_pos b f : ℝ → ℝ} (ha : ContDiff ℝ ∞ a_pos)
    (ha_ne : ∀ x : ℝ, a_pos x ≠ 0) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (outerTerm a_pos b f m) ∧ outerTerm a_pos b f m 0 = 0 := by
  induction m with
  | zero => exact ⟨(solveTransport_spec ha ha_ne hb hf).1, (solveTransport_spec ha ha_ne hb hf).2.1⟩
  | succ m ih =>
    have h := solveTransport_spec ha ha_ne hb
      (contDiff_infty_deriv (contDiff_infty_deriv ih.1))
    exact ⟨h.1, h.2.1⟩

private noncomputable def outerAsymp (a_pos b f : ℝ → ℝ) (q : ℕ) (ε x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (q + 2), ε ^ m * outerTerm a_pos b f m x

private lemma outerAsymp_properties {α : ℝ} (hα : 0 < α) {a b f : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (ha_low : ∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) (q : ℕ) :
    let a_pos := posConvectionExt α a
    (∀ m, ContDiff ℝ ∞ (outerTerm a_pos b f m)) ∧
    (∃ C_asymp > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ContDiff ℝ ∞ (outerAsymp a_pos b f q ε) ∧
      outerAsymp a_pos b f q ε 0 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b (outerAsymp a_pos b f q ε) x =
        f x - ε ^ (q + 2) * deriv (deriv (outerTerm a_pos b f (q + 1))) x) ∧
      (∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv i (outerAsymp a_pos b f q ε) x| ≤ C_asymp)) := by
  intro a_pos
  have ha_pos_cd : ContDiff ℝ ∞ a_pos := contDiff_posConvectionExt α ha
  have ha_pos_ne : ∀ x : ℝ, a_pos x ≠ 0 := fun x ↦ by linarith [half_le_posConvectionExt hα a x]
  have hterm : ∀ m, ContDiff ℝ ∞ (outerTerm a_pos b f m) ∧ outerTerm a_pos b f m 0 = 0 :=
    outerTerm_spec ha_pos_cd ha_pos_ne hb hf
  refine ⟨fun m ↦ (hterm m).1, ?_⟩
  have hbnd : ∀ (m i : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i (outerTerm a_pos b f m) x| ≤ M := fun m i ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      (contDiff_infty_iteratedDeriv i (hterm m).1).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)⟩
  choose M_mi hM_nn hM_le using hbnd
  let C_asymp : ℝ := 1 + ∑ i ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q + 2), M_mi m i
  have hC_pos : 0 < C_asymp := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q + 2), M_mi m i :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ hM_nn m i
    linarith
  refine ⟨C_asymp, hC_pos, fun {ε} hε hε1 ↦ ?_⟩
  have hasymp_eq : outerAsymp a_pos b f q ε =
      ∑ m ∈ Finset.range (q + 2), (ε ^ m) • outerTerm a_pos b f m := by ext x; simp [outerAsymp]
  have hasymp_cd : ContDiff ℝ ∞ (outerAsymp a_pos b f q ε) := by
    unfold outerAsymp; exact ContDiff.sum fun m _ ↦ contDiff_const.mul (hterm m).1
  refine ⟨hasymp_cd, by simp [outerAsymp, fun m ↦ (hterm m).2], fun x hx ↦ ?_,
    fun i hi x hx ↦ ?_⟩
  · have hap_eq : a_pos x = a x := posConvectionExt_eq_of_le hα (ha_low x hx)
    have h0_ode : a x * deriv (outerTerm a_pos b f 0) x + b x * outerTerm a_pos b f 0 x = f x := by
      rw [← hap_eq]; exact (solveTransport_spec ha_pos_cd ha_pos_ne hb hf).2.2 x
    have hsucc_ode : ∀ m : ℕ, a x * deriv (outerTerm a_pos b f (m + 1)) x +
        b x * outerTerm a_pos b f (m + 1) x = deriv (deriv (outerTerm a_pos b f m)) x := fun m ↦ by
      rw [← hap_eq]
      exact (solveTransport_spec ha_pos_cd ha_pos_ne hb
        (contDiff_infty_deriv (contDiff_infty_deriv (hterm m).1))).2.2 x
    rw [hasymp_eq, convDiffOp_finset_sum (Finset.range (q + 2)) ε a b
      (fun m ↦ (ε ^ m) • outerTerm a_pos b f m)
      (fun m _ ↦ ((hterm m).1.const_smul (ε ^ m)).of_le (by simp)) x]
    have hterm_op : ∀ m : ℕ, convDiffOp ε a b ((ε ^ m) • outerTerm a_pos b f m) x =
        ε ^ m * (a x * deriv (outerTerm a_pos b f m) x + b x * outerTerm a_pos b f m x) -
          ε ^ (m + 1) * deriv (deriv (outerTerm a_pos b f m)) x := fun m ↦ by
      rw [convDiffOp_smul, convDiffOp_apply, pow_succ']; ring
    simp_rw [hterm_op, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' (fun m ↦ ε ^ m * (a x * deriv (outerTerm a_pos b f m) x +
      b x * outerTerm a_pos b f m x)) (q + 1)]
    simp only [pow_zero, one_mul, h0_ode, hsucc_ode]
    rw [Finset.sum_range_succ (fun m ↦ ε ^ (m + 1) * deriv (deriv (outerTerm a_pos b f m)) x)
      (q + 1)]
    ring
  · have hiter_sum : ∀ s : Finset ℕ,
        iteratedDeriv i (fun y ↦ ∑ m ∈ s, ε ^ m * outerTerm a_pos b f m y) x =
          ∑ m ∈ s, ε ^ m * iteratedDeriv i (outerTerm a_pos b f m) x := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp
      | insert m t hmt ih =>
        have hm_cd : ContDiffAt ℝ i (fun y ↦ ε ^ m * outerTerm a_pos b f m y) x :=
          (contDiff_const.mul ((hterm m).1.of_le (by simp))).contDiffAt
        have ht_cd : ContDiffAt ℝ i (fun y ↦ ∑ k ∈ t, ε ^ k * outerTerm a_pos b f k y) x :=
          (ContDiff.sum fun k _ ↦ contDiff_const.mul ((hterm k).1.of_le (by simp))).contDiffAt
        have heq_fn : (fun y ↦ ∑ k ∈ insert m t, ε ^ k * outerTerm a_pos b f k y) =
            (fun y ↦ ε ^ m * outerTerm a_pos b f m y) +
              (fun y ↦ ∑ k ∈ t, ε ^ k * outerTerm a_pos b f k y) := by
          ext y; simp [Finset.sum_insert hmt]
        rw [heq_fn, iteratedDeriv_add hm_cd ht_cd, iteratedDeriv_const_mul_field, ih,
          Finset.sum_insert hmt]
    change |iteratedDeriv i (fun y ↦ ∑ m ∈ Finset.range (q + 2),
      ε ^ m * outerTerm a_pos b f m y) x| ≤ C_asymp
    rw [hiter_sum]
    have hle1 : |∑ m ∈ Finset.range (q + 2), ε ^ m * iteratedDeriv i (outerTerm a_pos b f m) x| ≤
        ∑ m ∈ Finset.range (q + 2), M_mi m i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul, abs_of_pos (pow_pos hε m)]
      exact (mul_le_mul (pow_le_one₀ hε.le hε1) (hM_le m i x hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hle2 : ∑ m ∈ Finset.range (q + 2), M_mi m i ≤
        ∑ j ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q + 2), M_mi m j :=
      Finset.single_le_sum
        (fun j _ ↦ Finset.sum_nonneg fun m (_ : m ∈ Finset.range (q + 2)) ↦ hM_nn m j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    linarith

/-! ### 3. Rolle–Energy–Leibniz Bootstrap for Remainder and Large-`ε` Solutions -/

private lemma integral_abs_Icc_le_of_sq_integral_le {φ : ℝ → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hB : 0 < B) (hsq : (∫ t in (0 : ℝ)..1, (φ t) ^ 2) ≤ B ^ 2) :
    (∫ t in (0 : ℝ)..1, |φ t|) ≤ B := by
  have hint_abs : IntervalIntegrable (fun t ↦ |φ t|) volume 0 1 := hφ.abs.intervalIntegrable 0 1
  have hint_q : IntervalIntegrable (fun t ↦ (φ t) ^ 2 / (2 * B)) volume 0 1 :=
    ((hφ.pow 2).div_const (2 * B)).intervalIntegrable 0 1
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ B / 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..1, |φ t|) ≤ ∫ t in (0 : ℝ)..1, ((φ t) ^ 2 / (2 * B) + B / 2) :=
    intervalIntegral.integral_mono_on zero_le_one hint_abs (hint_q.add hint_c) fun t _ ↦ by
      have hnn : 0 ≤ (|φ t| - B) ^ 2 / (2 * B) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (φ t) ^ 2 / (2 * B) + B / 2 - |φ t| = (|φ t| - B) ^ 2 / (2 * B) := by
        have habs2 : |φ t| ^ 2 = (φ t) ^ 2 := sq_abs (φ t)
        field_simp [hB.ne']; nlinarith
      linarith
  have heval : (∫ t in (0 : ℝ)..1, ((φ t) ^ 2 / (2 * B) + B / 2)) =
      (∫ t in (0 : ℝ)..1, (φ t) ^ 2) / (2 * B) + B / 2 := by
    rw [intervalIntegral.integral_add hint_q hint_c, intervalIntegral.integral_div,
      intervalIntegral.integral_const]; simp
  have hdiv : (∫ t in (0 : ℝ)..1, (φ t) ^ 2) / (2 * B) ≤ B / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

private lemma abs_sub_intervalIntegral_le_integral_abs {φ : ℝ → ℝ} (hφ : Continuous φ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ t in x..y, φ t| ≤ ∫ t in (0 : ℝ)..1, |φ t| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [intervalIntegral.integral_symm, abs_neg]; exact this hy hx (le_of_not_ge hxy)
  have hnorm : |∫ t in x..y, φ t| ≤ ∫ t in x..y, |φ t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := φ) hxy
  refine hnorm.trans ?_
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set
    ((hφ.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun t ht ↦ ⟨lt_of_le_of_lt hx.1 ht.1, ht.2.trans hy.2⟩)

private lemma bvp_c1_bounds_of_energy {ε : ℝ} {a b g u : ℝ → ℝ} {B Ma Mb Mg : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |a x| ≤ Ma)
    (hb_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |b x| ≤ Mb) (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ Mg)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (ha_c : Continuous a) (hb_c : Continuous b) (hg_c : Continuous g)
    (hu : IsClassicalBVPSolution ε a b g u)
    (henergy : (∫ t in (0 : ℝ)..1, (deriv u t) ^ 2) ≤ B ^ 2) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv u x| ≤ ((Ma + Mb) * B + Mg) / ε) := by
  have hu_d : Differentiable ℝ u := hu.contDiff.differentiable (by decide)
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu.contDiff).2.2
  have hdu_d : Differentiable ℝ (deriv u) := hdu_c1.differentiable one_ne_zero
  have hddu_c : Continuous (deriv (deriv u)) := (contDiff_one_iff_deriv.mp hdu_c1).2
  have hl1 : (∫ t in (0 : ℝ)..1, |deriv u t|) ≤ B :=
    integral_abs_Icc_le_of_sq_integral_le hdu_d.continuous hB henergy
  have hu_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B := fun x hx ↦ by
    have hftc : (∫ t in (0 : ℝ)..x, deriv u t) = u x - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hu_d t).hasDerivAt)
        (hdu_d.continuous.intervalIntegrable 0 x)
    rw [hu.eval_zero, sub_zero] at hftc; rw [← hftc]
    exact (abs_sub_intervalIntegral_le_integral_abs hdu_d.continuous
      (Set.left_mem_Icc.mpr zero_le_one) hx).trans hl1
  refine ⟨hu_sup, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_deriv_eq_zero zero_lt_one hu_d.continuous.continuousOn
    (hu.eval_zero.trans hu.eval_one.symm)
  have hξ_icc : ξ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hξ_mem
  have hftc2 : (∫ t in ξ..x, deriv (deriv u) t) = deriv u x - deriv u ξ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hdu_d t).hasDerivAt)
      (hddu_c.intervalIntegrable ξ x)
  rw [hξ_zero, sub_zero] at hftc2
  have hcongr : (∫ t in ξ..x, deriv (deriv u) t) =
      ∫ t in ξ..x, (a t * deriv u t + b t * u t - g t) / ε :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have h := hu.eq_on_Icc (Set.uIcc_subset_Icc hξ_icc hx ht)
      rw [convDiffOp_apply] at h; field_simp [hε.ne']; linarith
  rw [← hftc2, hcongr, intervalIntegral.integral_div, abs_div, abs_of_pos hε]
  refine div_le_div_of_nonneg_right ?_ hε.le
  have hrhs_c : Continuous (fun t ↦ a t * deriv u t + b t * u t - g t) :=
    ((ha_c.mul hdu_d.continuous).add (hb_c.mul hu_d.continuous)).sub hg_c
  refine (abs_sub_intervalIntegral_le_integral_abs hrhs_c hξ_icc hx).trans ?_
  have hint_m : IntervalIntegrable (fun t ↦ Ma * |deriv u t|) volume 0 1 :=
    (hdu_d.continuous.abs.const_mul Ma).intervalIntegrable 0 1
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ Mb * B + Mg) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint_bound : (∫ t in (0 : ℝ)..1, |a t * deriv u t + b t * u t - g t|) ≤
      ∫ t in (0 : ℝ)..1, (Ma * |deriv u t| + (Mb * B + Mg)) :=
    intervalIntegral.integral_mono_on zero_le_one (hrhs_c.abs.intervalIntegrable 0 1)
      (hint_m.add hint_c) fun t ht ↦ by
        have h1 : |a t * deriv u t + b t * u t - g t| ≤
            |a t| * |deriv u t| + |b t| * |u t| + |g t| := by
          calc
            |a t * deriv u t + b t * u t - g t|
                ≤ |a t * deriv u t + b t * u t| + |g t| := abs_sub _ _
            _ ≤ |a t * deriv u t| + |b t * u t| + |g t| := add_le_add (abs_add_le _ _) le_rfl
            _ = |a t| * |deriv u t| + |b t| * |u t| + |g t| := by simp only [abs_mul]
        have h2 := mul_le_mul_of_nonneg_right (ha_bd t ht) (abs_nonneg (deriv u t))
        have h3 := mul_le_mul (hb_bd t ht) (hu_sup t ht) (abs_nonneg _) hMb
        linarith [hg_bd t ht]
  have heval2 : (∫ t in (0 : ℝ)..1, (Ma * |deriv u t| + (Mb * B + Mg))) =
      Ma * (∫ t in (0 : ℝ)..1, |deriv u t|) + (Mb * B + Mg) := by
    rw [intervalIntegral.integral_add hint_m hint_c, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]; simp
  linarith [mul_le_mul_of_nonneg_left hl1 hMa]

private lemma iteratedDeriv_two_add_convDiff_eqOn_Icc {ε : ℝ} (hε : 0 < ε)
    {a b g u : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u)
    (hode : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b u x = g x) (m : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv (m + 2) u x =
        ε⁻¹ * (iteratedDeriv m (a * deriv u) x +
          iteratedDeriv m (b * u) x - iteratedDeriv m g x) := by
  have hdd_ioo : Set.EqOn (deriv (deriv u))
      (fun y ↦ ε⁻¹ * (a y * deriv u y + b y * u y - g y)) (Set.Ioo 0 1) := fun y hy ↦ by
    have h := hode y (Set.Ioo_subset_Icc_self hy)
    rw [convDiffOp_apply] at h; field_simp [hε.ne']; linarith
  have hit_ioo := eqOn_iteratedDeriv_of_eqOn_Ioo m hdd_ioo
  have hlhs_c : Continuous (iteratedDeriv m (deriv (deriv u))) :=
    (contDiff_infty_iteratedDeriv m (contDiff_infty_deriv (contDiff_infty_deriv hu))).continuous
  have hrhs_fn_cd : ContDiff ℝ ∞ (fun y ↦ ε⁻¹ * (a y * deriv u y + b y * u y - g y)) :=
    contDiff_const.mul (((ha.mul (contDiff_infty_deriv hu)).add (hb.mul hu)).sub hg)
  have hit_icc : Set.EqOn (iteratedDeriv m (deriv (deriv u)))
      (iteratedDeriv m (fun y ↦ ε⁻¹ * (a y * deriv u y + b y * u y - g y))) (Set.Icc 0 1) := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact hit_ioo.closure hlhs_c (contDiff_infty_iteratedDeriv m hrhs_fn_cd).continuous
  intro x hx
  have hstep : iteratedDeriv (m + 2) u x = iteratedDeriv m (deriv (deriv u)) x := by
    rw [show m + 2 = (m + 1) + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ']
  rw [hstep, hit_icc hx, iteratedDeriv_const_mul_field]
  have h1_cd : ContDiffAt ℝ m (a * deriv u + b * u) x :=
    (((ha.mul (contDiff_infty_deriv hu)).add (hb.mul hu)).of_le (by simp)).contDiffAt
  have h2_cd : ContDiffAt ℝ m g x := (hg.of_le (by simp)).contDiffAt
  have h3_cd : ContDiffAt ℝ m (a * deriv u) x :=
    ((ha.mul (contDiff_infty_deriv hu)).of_le (by simp)).contDiffAt
  have h4_cd : ContDiffAt ℝ m (b * u) x := ((hb.mul hu).of_le (by simp)).contDiffAt
  have heq_fn : (fun y ↦ a y * deriv u y + b y * u y - g y) = (a * deriv u + b * u) - g := rfl
  rw [heq_fn, iteratedDeriv_sub h1_cd h2_cd, iteratedDeriv_add h3_cd h4_cd]

private lemma abs_iteratedDeriv_mul_le_sum {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (m : ℕ) (x : ℝ) :
    |iteratedDeriv m (u * v) x| ≤
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * |iteratedDeriv j u x| * |iteratedDeriv (m - j) v x| := by
  rw [iteratedDeriv_mul ((hu.of_le (by simp)).contDiffAt) ((hv.of_le (by simp)).contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [abs_mul, Nat.abs_cast, le_rfl]

private lemma exists_coeff_deriv_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (Q : ℕ) :
    ∃ M > 0, ∀ m ≤ Q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv m a x| ≤ M := by
  have hbnd : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv m a x| ≤ M := fun m ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      (contDiff_infty_iteratedDeriv m ha).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)⟩
  choose Mm hM_nn hM_le using hbnd
  refine ⟨1 + ∑ m ∈ Finset.range (Q + 1), Mm m, ?_, fun m hm x hx ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (Q + 1)) ↦ hM_nn m]
  · linarith [hM_le m x hx, Finset.single_le_sum (fun k _ ↦ hM_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]

private lemma remainder_c1_helper {γ Ma Mb Mg : ℝ} {a b g₀ : ℝ → ℝ}
    (hγ : 0 < γ) (hMa_pos : 0 < Ma) (hMb_pos : 0 < Mb) (hMg_pos : 0 < Mg)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg₀ : ContDiff ℝ ∞ g₀)
    (ha0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |a x| ≤ Ma) (hb0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |b x| ≤ Mb)
    (hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g₀ x| ≤ Mg)
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) (q : ℕ) :
    let K₀ : ℝ := Mg / Real.sqrt (4 * γ) + 1
    let K₁ : ℝ := (Ma + Mb) * K₀ + Mg
    ∀ {ε : ℝ} {r : ℝ → ℝ}, 0 < ε → ε ≤ 1 →
      IsClassicalBVPSolution ε a b (fun x ↦ ε ^ (q + 2) * g₀ x) r →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |r x| ≤ K₀ * ε ^ (q + 1)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv r x| ≤ K₁ * ε ^ q) := by
  intro K₀ K₁ ε r hε hε1 hr
  have hK₀_pos : 0 < K₀ := by positivity
  have hest := (hr.energy_estimates hγ (ha.of_le (by simp)) hb.continuous.continuousOn hcoerc).1
  have hg_int : (∫ t in (0 : ℝ)..1, (ε ^ (q + 2) * g₀ t) ^ 2) ≤ (ε ^ (q + 2) * Mg) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((((contDiff_const (c := ε ^ (q + 2))).mul hg₀).continuous.pow 2).intervalIntegrable 0 1)
      ((continuous_const : Continuous fun _ : ℝ ↦ (ε ^ (q + 2) * Mg) ^ 2).intervalIntegrable 0 1)
      fun t ht ↦ by
        dsimp
        have habs : |ε ^ (q + 2) * g₀ t| ≤ ε ^ (q + 2) * Mg := by
          rw [abs_mul, abs_of_pos (pow_pos hε _)]
          exact mul_le_mul_of_nonneg_left (hg0 t ht) (pow_nonneg hε.le _)
        nlinarith [abs_le.mp habs, pow_pos hε (q + 2)]
    simpa using h1
  let B : ℝ := K₀ * ε ^ (q + 1)
  have henergy : (∫ t in (0 : ℝ)..1, (deriv r t) ^ 2) ≤ B ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hε
    calc
      ε * (∫ t in (0 : ℝ)..1, (deriv r t) ^ 2)
          ≤ (1 / (4 * γ)) * (ε ^ (q + 2) * Mg) ^ 2 :=
        hest.trans (mul_le_mul_of_nonneg_left hg_int (by positivity))
      _ = ε * ((Mg / Real.sqrt (4 * γ)) ^ 2 * ε ^ (2 * q + 3)) := by
        rw [div_pow, Real.sq_sqrt (by positivity), pow_succ' ε (2 * q + 2)]; ring
      _ ≤ ε * ((Mg / Real.sqrt (4 * γ)) ^ 2 * (ε ^ (q + 1)) ^ 2) := by
        have hpow : ε ^ (2 * q + 3) ≤ (ε ^ (q + 1)) ^ 2 := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one hε.le hε1 (by omega)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hε.le
      _ ≤ ε * B ^ 2 := by
        dsimp [B]; rw [mul_pow]
        have hlt : Mg / Real.sqrt (4 * γ) ≤ K₀ := by dsimp [K₀]; linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hlt 2) (sq_nonneg _)) hε.le
  have hc1 := bvp_c1_bounds_of_energy hε (mul_pos hK₀_pos (pow_pos hε _)) ha0 hb0
    (Mg := ε ^ (q + 2) * Mg) (fun t ht ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hε _)]
      exact mul_le_mul_of_nonneg_left (hg0 t ht) (pow_nonneg hε.le _))
    hMa_pos.le hMb_pos.le ha.continuous hb.continuous
    ((contDiff_const (c := ε ^ (q + 2))).mul hg₀).continuous hr henergy
  refine ⟨hc1.1, fun x hx ↦ (hc1.2 x hx).trans ?_⟩
  rw [div_le_iff₀ hε]
  have hpow_le : ε ^ (q + 2) ≤ ε ^ (q + 1) := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have h1 : (Ma + Mb) * B = (Ma + Mb) * K₀ * ε ^ (q + 1) := by dsimp [B]; ring
  have h2 : ε ^ (q + 2) * Mg ≤ Mg * ε ^ (q + 1) := by nlinarith [hMg_pos]
  have h3 : K₁ * ε ^ q * ε = ((Ma + Mb) * K₀ + Mg) * ε ^ (q + 1) := by
    dsimp [K₁]; rw [pow_succ]; ring
  linarith

private lemma remainder_bvp_bounds {γ : ℝ} {a b g₀ : ℝ → ℝ} (hγ : 0 < γ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg₀ : ContDiff ℝ ∞ g₀)
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) (q : ℕ) :
    ∃ C_rem > 0, ∀ {ε : ℝ} {r : ℝ → ℝ}, 0 < ε → ε ≤ 1 → ContDiff ℝ ∞ r →
      IsClassicalBVPSolution ε a b (fun x ↦ ε ^ (q + 2) * g₀ x) r →
      ∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i r x| ≤ C_rem := by
  obtain ⟨Ma, hMa_pos, hMa⟩ := exists_coeff_deriv_bound ha (q + 1)
  obtain ⟨Mb, hMb_pos, hMb⟩ := exists_coeff_deriv_bound hb (q + 1)
  obtain ⟨Mg, hMg_pos, hMg⟩ := exists_coeff_deriv_bound hg₀ (q + 1)
  have hc1_all {ε : ℝ} {r : ℝ → ℝ} := @remainder_c1_helper γ Ma Mb Mg a b g₀
    hγ hMa_pos hMb_pos hMg_pos ha hb hg₀
    (fun x hx ↦ by simpa using hMa 0 (Nat.zero_le _) x hx)
    (fun x hx ↦ by simpa using hMb 0 (Nat.zero_le _) x hx)
    (fun x hx ↦ by simpa using hMg 0 (Nat.zero_le _) x hx) hcoerc q ε r
  have hstep_all : ∀ i : ℕ, i ≤ q + 1 → ∃ K > 0, ∀ {ε : ℝ} {r : ℝ → ℝ},
      0 < ε → ε ≤ 1 → ContDiff ℝ ∞ r →
      IsClassicalBVPSolution ε a b (fun x ↦ ε ^ (q + 2) * g₀ x) r →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i r x| ≤ K * ε ^ (q + 1 - i) := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; rcases i with _ | _ | m
      · exact ⟨Mg / Real.sqrt (4 * γ) + 1, by positivity, fun {ε r} hε hε1 _ hr x hx ↦ by
          simpa using (hc1_all hε hε1 hr).1 x hx⟩
      · refine ⟨(Ma + Mb) * (Mg / Real.sqrt (4 * γ) + 1) + Mg, by positivity,
          fun {ε r} hε hε1 _ hr x hx ↦ ?_⟩
        rw [iteratedDeriv_one, Nat.add_sub_cancel]
        exact (hc1_all hε hε1 hr).2 x hx
      · choose Kj hKj_pos hKj using fun j : Fin (m + 2) ↦ ih j.1 j.2 (by omega)
        let K_next : ℝ :=
          (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩) +
          (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩) + Mg
        have hKn_pos : 0 < K_next := by
          have hs1 : 0 ≤ ∑ j : Fin (m + 1),
              (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hKj_pos ⟨m - j.1 + 1, by omega⟩]
          have hs2 : 0 ≤ ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hKj_pos ⟨m - j.1, by omega⟩]
          dsimp [K_next]; linarith
        refine ⟨K_next, hKn_pos, fun {ε r} hε hε1 hr_cd hr x hx ↦ ?_⟩
        rw [iteratedDeriv_two_add_convDiff_eqOn_Icc hε ha hb
          ((contDiff_const (c := ε ^ (q + 2))).mul hg₀) hr_cd
          (fun y hy ↦ hr.eq_on_Icc hy) m x hx, abs_mul, abs_of_pos (inv_pos.mpr hε),
          inv_mul_le_iff₀ hε, show ε * (K_next * ε ^ (q + 1 - (m + 2))) = K_next * ε ^ (q - m) by
            rw [show q - m = (q + 1 - (m + 2)) + 1 by omega, pow_succ]; ring]
        have hterm1 : |iteratedDeriv m (a * deriv r) x| ≤
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩) *
              ε ^ (q - m) := by
          refine (abs_iteratedDeriv_mul_le_sum ha (contDiff_infty_deriv hr_cd) m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hda := hMa j.1 (by omega) x hx
          have hdr : |iteratedDeriv (m - j.1) (deriv r) x| ≤
              Kj ⟨m - j.1 + 1, by omega⟩ * ε ^ (q - m) := by
            rw [← iteratedDeriv_succ']
            exact (hKj ⟨m - j.1 + 1, by omega⟩ hε hε1 hr_cd hr x hx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by omega))
                (hKj_pos _).le)
          calc
            (m.choose j.1 : ℝ) * |iteratedDeriv j.1 a x| * |iteratedDeriv (m - j.1) (deriv r) x|
                ≤ (m.choose j.1 : ℝ) * Ma * (Kj ⟨m - j.1 + 1, by omega⟩ * ε ^ (q - m)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hda (Nat.cast_nonneg _)) hdr
                (abs_nonneg _) (by positivity)
            _ = (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩ * ε ^ (q - m) := by ring
        have hterm2 : |iteratedDeriv m (b * r) x| ≤
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩) *
              ε ^ (q - m) := by
          refine (abs_iteratedDeriv_mul_le_sum hb hr_cd m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdb := hMb j.1 (by omega) x hx
          have hr_j : |iteratedDeriv (m - j.1) r x| ≤ Kj ⟨m - j.1, by omega⟩ * ε ^ (q - m) :=
            (hKj ⟨m - j.1, by omega⟩ hε hε1 hr_cd hr x hx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by omega))
                (hKj_pos _).le)
          calc
            (m.choose j.1 : ℝ) * |iteratedDeriv j.1 b x| * |iteratedDeriv (m - j.1) r x|
                ≤ (m.choose j.1 : ℝ) * Mb * (Kj ⟨m - j.1, by omega⟩ * ε ^ (q - m)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg _)) hr_j
                (abs_nonneg _) (by positivity)
            _ = (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩ * ε ^ (q - m) := by ring
        have hterm3 : |iteratedDeriv m (fun y ↦ ε ^ (q + 2) * g₀ y) x| ≤ Mg * ε ^ (q - m) := by
          rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (pow_pos hε _)]
          calc
            ε ^ (q + 2) * |iteratedDeriv m g₀ x|
                ≤ ε ^ (q - m) * Mg :=
              mul_le_mul (pow_le_pow_of_le_one hε.le hε1 (by omega))
                (hMg m (by omega) x hx) (abs_nonneg _) (pow_nonneg hε.le _)
            _ = Mg * ε ^ (q - m) := mul_comm _ _
        have htri : |iteratedDeriv m (a * deriv r) x + iteratedDeriv m (b * r) x -
              iteratedDeriv m (fun y ↦ ε ^ (q + 2) * g₀ y) x| ≤
            |iteratedDeriv m (a * deriv r) x| + |iteratedDeriv m (b * r) x| +
              |iteratedDeriv m (fun y ↦ ε ^ (q + 2) * g₀ y) x| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        dsimp [K_next]; linarith
  choose Ki hKi_pos hKi using fun i : Fin (q + 1) ↦ hstep_all i.1 (by omega)
  refine ⟨∑ i : Fin (q + 1), Ki i, ?_, fun {ε r} hε hε1 hr_cd hr i hi x hx ↦ ?_⟩
  · have h0 : ⟨0, Nat.zero_lt_succ q⟩ ∈ (Finset.univ : Finset (Fin (q + 1))) := Finset.mem_univ _
    exact (hKi_pos ⟨0, Nat.zero_lt_succ q⟩).trans_le
      (Finset.single_le_sum (fun j _ ↦ (hKi_pos j).le) h0)
  · let idx : Fin (q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    calc
      |iteratedDeriv i r x| ≤ Ki idx * ε ^ (q + 1 - i) := hKi idx hε hε1 hr_cd hr x hx
      _ ≤ Ki idx * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) (hKi_pos idx).le
      _ = Ki idx := mul_one _
      _ ≤ ∑ j : Fin (q + 1), Ki j :=
        Finset.single_le_sum (fun j _ ↦ (hKi_pos j).le) (Finset.mem_univ idx)

private lemma large_eps_bvp_bounds {ε₀ γ : ℝ} {a b f : ℝ → ℝ} (hε₀ : 0 < ε₀) (hγ : 0 < γ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) (q : ℕ) :
    ∃ C_large > 0, ∀ {ε : ℝ} {u : ℝ → ℝ}, ε₀ ≤ ε → ContDiff ℝ ∞ u →
      IsClassicalBVPSolution ε a b f u →
      ∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i u x| ≤ C_large := by
  obtain ⟨Ma, hMa_pos, hMa⟩ := exists_coeff_deriv_bound ha q
  obtain ⟨Mb, hMb_pos, hMb⟩ := exists_coeff_deriv_bound hb q
  obtain ⟨Mf, hMf_pos, hMf⟩ := exists_coeff_deriv_bound hf q
  let B₀ : ℝ := Mf / Real.sqrt (4 * γ * ε₀) + 1
  have hB₀_pos : 0 < B₀ := by positivity
  have hc1_large : ∀ {ε : ℝ} {u : ℝ → ℝ}, ε₀ ≤ ε → IsClassicalBVPSolution ε a b f u →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B₀) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv u x| ≤ ((Ma + Mb) * B₀ + Mf) / ε₀) := by
    intro ε u hε_ge hu
    have hε : 0 < ε := hε₀.trans_le hε_ge
    have hest := (hu.energy_estimates hγ (ha.of_le (by simp)) hb.continuous.continuousOn hcoerc).1
    have hf_int : (∫ t in (0 : ℝ)..1, (f t) ^ 2) ≤ Mf ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((hf.continuous.pow 2).intervalIntegrable 0 1)
        ((continuous_const : Continuous fun _ : ℝ ↦ Mf ^ 2).intervalIntegrable 0 1) fun t ht ↦ by
          dsimp
          have habs := hMf 0 (Nat.zero_le _) t ht
          simp only [iteratedDeriv_zero] at habs
          nlinarith [abs_le.mp habs, hMf_pos]
      simpa using h1
    have henergy : (∫ t in (0 : ℝ)..1, (deriv u t) ^ 2) ≤ B₀ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hε
      calc
        ε * (∫ t in (0 : ℝ)..1, (deriv u t) ^ 2) ≤ (1 / (4 * γ)) * Mf ^ 2 :=
          hest.trans (mul_le_mul_of_nonneg_left hf_int (by positivity))
        _ = ε₀ * (Mf / Real.sqrt (4 * γ * ε₀)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hε₀.ne']
        _ ≤ ε * (Mf / Real.sqrt (4 * γ * ε₀)) ^ 2 :=
          mul_le_mul_of_nonneg_right hε_ge (sq_nonneg _)
        _ ≤ ε * B₀ ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [B₀]; linarith) 2) hε.le
    have hc1 := bvp_c1_bounds_of_energy hε hB₀_pos
      (fun x hx ↦ by simpa using hMa 0 (Nat.zero_le _) x hx)
      (fun x hx ↦ by simpa using hMb 0 (Nat.zero_le _) x hx)
      (fun x hx ↦ by simpa using hMf 0 (Nat.zero_le _) x hx)
      hMa_pos.le hMb_pos.le ha.continuous hb.continuous hf.continuous hu henergy
    exact ⟨hc1.1, fun x hx ↦ (hc1.2 x hx).trans
      (div_le_div_of_nonneg_left (by positivity) hε₀ hε_ge)⟩
  have hstep : ∀ i : ℕ, i ≤ q → ∃ L > 0, ∀ {ε : ℝ} {u : ℝ → ℝ}, ε₀ ≤ ε → ContDiff ℝ ∞ u →
      IsClassicalBVPSolution ε a b f u → ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i u x| ≤ L := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; rcases i with _ | _ | m
      · exact ⟨B₀, hB₀_pos, fun {ε u} hε_ge _ hu x hx ↦ by simpa using (hc1_large hε_ge hu).1 x hx⟩
      · exact ⟨((Ma + Mb) * B₀ + Mf) / ε₀, by positivity, fun {ε u} hε_ge _ hu x hx ↦ by
          simpa using (hc1_large hε_ge hu).2 x hx⟩
      · choose Lj hLj_pos hLj using fun j : Fin (m + 2) ↦ ih j.1 j.2 (by omega)
        let L_next : ℝ := ε₀⁻¹ *
          ((∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Lj ⟨m - j.1 + 1, by omega⟩) +
           (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Lj ⟨m - j.1, by omega⟩) + Mf)
        have hLn_pos : 0 < L_next := by
          have hs1 : 0 ≤ ∑ j : Fin (m + 1),
              (m.choose j.1 : ℝ) * Ma * Lj ⟨m - j.1 + 1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hLj_pos ⟨m - j.1 + 1, by omega⟩]
          have hs2 : 0 ≤ ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Lj ⟨m - j.1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hLj_pos ⟨m - j.1, by omega⟩]
          have hsum_pos : 0 <
              (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Lj ⟨m - j.1 + 1, by omega⟩) +
              (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Lj ⟨m - j.1, by omega⟩) + Mf := by
            linarith
          exact mul_pos (inv_pos.mpr hε₀) hsum_pos
        refine ⟨L_next, hLn_pos, fun {ε u} hε_ge hu_cd hu x hx ↦ ?_⟩
        have hε : 0 < ε := hε₀.trans_le hε_ge
        rw [iteratedDeriv_two_add_convDiff_eqOn_Icc hε ha hb hf hu_cd
          (fun y hy ↦ hu.eq_on_Icc hy) m x hx, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hinv : ε⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀ hε_ge
        have ht1 : |iteratedDeriv m (a * deriv u) x| ≤
            ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Lj ⟨m - j.1 + 1, by omega⟩ := by
          refine (abs_iteratedDeriv_mul_le_sum ha (contDiff_infty_deriv hu_cd) m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdu : |iteratedDeriv (m - j.1) (deriv u) x| ≤ Lj ⟨m - j.1 + 1, by omega⟩ := by
            rw [← iteratedDeriv_succ']; exact hLj ⟨m - j.1 + 1, by omega⟩ hε_ge hu_cd hu x hx
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hMa j.1 (by omega) x hx)
            (Nat.cast_nonneg _)) hdu (abs_nonneg _) (by positivity)
        have ht2 : |iteratedDeriv m (b * u) x| ≤
            ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Lj ⟨m - j.1, by omega⟩ := by
          refine (abs_iteratedDeriv_mul_le_sum hb hu_cd m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (hMb j.1 (by omega) x hx) (Nat.cast_nonneg _))
            (hLj ⟨m - j.1, by omega⟩ hε_ge hu_cd hu x hx) (abs_nonneg _) (by positivity)
        have ht3 : |iteratedDeriv m f x| ≤ Mf := hMf m (by omega) x hx
        have htri : |iteratedDeriv m (a * deriv u) x + iteratedDeriv m (b * u) x -
              iteratedDeriv m f x| ≤
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Lj ⟨m - j.1 + 1, by omega⟩) +
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Lj ⟨m - j.1, by omega⟩) + Mf := by
          have hsub := (abs_sub (iteratedDeriv m (a * deriv u) x + iteratedDeriv m (b * u) x)
            (iteratedDeriv m f x)).trans (add_le_add (abs_add_le _ _) le_rfl)
          linarith
        exact mul_le_mul hinv htri (abs_nonneg _) (inv_pos.mpr hε₀).le
  choose Li hLi_pos hLi using fun i : Fin (q + 1) ↦ hstep i.1 (by omega)
  refine ⟨∑ i : Fin (q + 1), Li i, ?_, fun {ε u} hε_ge hu_cd hu i hi x hx ↦ ?_⟩
  · exact (hLi_pos ⟨0, Nat.zero_lt_succ q⟩).trans_le
      (Finset.single_le_sum (fun j _ ↦ (hLi_pos j).le) (Finset.mem_univ _))
  · let idx : Fin (q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact (hLi idx hε_ge hu_cd hu x hx).trans
      (Finset.single_le_sum (fun j _ ↦ (hLi_pos j).le) (Finset.mem_univ idx))

/-! ### 4. Exponential Barrier and Boundary-Layer Bounds for Small `ε` -/

private lemma layer_bounds_small_eps {α : ℝ} {a b : ℝ → ℝ} (hα : 0 < α)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha_low : ∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) (C_bd : ℝ) (hC_bd : 0 < C_bd) (q : ℕ) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 2 ∧
      ∃ C_layer > 0, ∀ {ε : ℝ} {E : ℝ → ℝ}, 0 < ε → ε ≤ ε₀ → ContDiff ℝ ∞ E →
        E 0 = 0 → |E 1| ≤ C_bd → (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) →
        ∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDeriv i E x| ≤ C_layer * ε ^ (-(i : ℝ)) * Real.exp (-α * (1 - x) / ε) := by
  obtain ⟨Ma, hMa_pos, hMa⟩ := exists_coeff_deriv_bound ha q
  obtain ⟨Mb, hMb_pos, hMb⟩ := exists_coeff_deriv_bound hb q
  obtain ⟨ε_cmp, hε_cmp_pos, hcmp⟩ :=
    exists_comparison_threshold hα hb.continuous.continuousOn ha_low
  let M : ℝ := (Mb + 1) / α
  have hM_pos : 0 < M := div_pos (by positivity) hα
  let ε₀ : ℝ := min (min (1 / 2) ε_cmp) (min (α / (2 * M)) (1 / (2 * M ^ 2)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (by norm_num) hε_cmp_pos)
    (lt_min (by positivity) (by positivity))
  have hε₀_half : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨ε₀, hε₀_pos, hε₀_half, ?_⟩
  let K₀ : ℝ := C_bd * Real.exp M
  have hK₀_pos : 0 < K₀ := mul_pos hC_bd (Real.exp_pos M)
  let K₁ : ℝ := (2 + Mb) * K₀ * Real.exp Ma + Mb * K₀
  have hK₁_pos : 0 < K₁ := by positivity
  have h01_bounds : ∀ {ε : ℝ} {E : ℝ → ℝ}, 0 < ε → ε ≤ ε₀ → ContDiff ℝ ∞ E →
      E 0 = 0 → |E 1| ≤ C_bd → (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |E x| ≤ K₀ * Real.exp (-α * (1 - x) / ε)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          |deriv E x| ≤ K₁ * ε⁻¹ * Real.exp (-α * (1 - x) / ε)) := by
    intro ε E hε hε_le hE_cd hE0 hE1 hE_ode
    have hε_cmp : ε ≤ ε_cmp := hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hε_lam : ε ≤ α / (2 * M) := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_M2 : ε ≤ 1 / (2 * M ^ 2) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    let lam : ℝ := α / ε - M
    have hlam_pos : 0 < lam := by
      have h1 : 2 * M * ε ≤ α := (le_div_iff₀' (by positivity : 0 < 2 * M)).mp hε_lam
      have h2 : M < α / ε := by rw [lt_div_iff₀ hε]; linarith [mul_pos hM_pos hε]
      dsimp [lam]; linarith
    let B : ℝ → ℝ := fun x ↦ C_bd * Real.exp (-lam * (1 - x))
    have hB_cd : ContDiff ℝ 2 B :=
      contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    have hB_deriv1 : ∀ x : ℝ, HasDerivAt B (C_bd * lam * Real.exp (-lam * (1 - x))) x := fun x ↦ by
      have hin : HasDerivAt (fun y ↦ -lam * (1 - y)) lam x := by
        convert ((hasDerivAt_id' x).const_sub 1).const_mul (-lam) using 1; ring
      convert hin.exp.const_mul C_bd using 1; ring
    have hB_deriv2 : ∀ x : ℝ, HasDerivAt (deriv B)
        (C_bd * lam ^ 2 * Real.exp (-lam * (1 - x))) x := fun x ↦ by
      have hd1 : deriv B = fun y ↦ C_bd * lam * Real.exp (-lam * (1 - y)) :=
        funext fun y ↦ (hB_deriv1 y).deriv
      rw [hd1]
      have hin : HasDerivAt (fun y ↦ -lam * (1 - y)) lam x := by
        convert ((hasDerivAt_id' x).const_sub 1).const_mul (-lam) using 1; ring
      convert hin.exp.const_mul (C_bd * lam) using 1; ring
    have hLB_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ convDiffOp ε a b B x := fun x hx ↦ by
      have hx_icc := Set.Ioo_subset_Icc_self hx
      rw [convDiffOp_apply, (hB_deriv1 x).deriv, (hB_deriv2 x).deriv]
      have hrew : -ε * (C_bd * lam ^ 2 * Real.exp (-lam * (1 - x))) +
            a x * (C_bd * lam * Real.exp (-lam * (1 - x))) + b x * B x =
          C_bd * Real.exp (-lam * (1 - x)) * (-ε * lam ^ 2 + a x * lam + b x) := by dsimp [B]; ring
      rw [hrew]
      have hal : α * lam ≤ a x * lam := mul_le_mul_of_nonneg_right (ha_low x hx_icc) hlam_pos.le
      have halg : -ε * lam ^ 2 + α * lam = α * M - ε * M ^ 2 := by
        dsimp [lam]; field_simp [hε.ne']; ring
      have hαM : α * M = Mb + 1 := mul_div_cancel₀ _ hα.ne'
      have hεM : ε * M ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hε_M2 (sq_nonneg M)).trans_eq
        (by field_simp [hM_pos.ne'])
      have hb_x : -Mb ≤ b x := neg_le_of_abs_le (by simpa using hMb 0 (Nat.zero_le _) x hx_icc)
      exact mul_nonneg (by positivity) (by linarith)
    have hE_le_B : ∀ x ∈ Set.Icc (0 : ℝ) 1, |E x| ≤ B x :=
      abs_le_of_comparison (fun hv hv0 hv1 hLv ↦ hcmp hε hε_cmp hv hv0 hv1 hLv)
        (hE_cd.of_le (by simp)) hB_cd (by rw [hE0, abs_zero]; positivity)
        (by simpa [B] using hE1)
        (fun x hx ↦ by rw [hE_ode x (Set.Ioo_subset_Icc_self hx), abs_zero]; exact hLB_nonneg x hx)
    have hE0_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |E x| ≤ K₀ * Real.exp (-α * (1 - x) / ε) :=
      fun x hx ↦ (hE_le_B x hx).trans (by
        dsimp [B, K₀, lam]
        have hexp_split : Real.exp (-(α / ε - M) * (1 - x)) =
            Real.exp (M * (1 - x)) * Real.exp (-α * (1 - x) / ε) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hx.1])) hC_bd.le) (Real.exp_pos _).le)
    refine ⟨hE0_bd, fun x hx ↦ ?_⟩
    let J : ℝ → ℝ := fun y ↦ -∫ s in (1 : ℝ)..y, a s / ε
    have hJ_eq : ∀ y : ℝ, J y = ∫ s in y..1, a s / ε := fun y ↦
      (intervalIntegral.integral_symm 1 y).symm
    have hJ_d : ∀ y : ℝ, HasDerivAt J (-(a y / ε)) y := fun y ↦ by
      have hc : Continuous (fun s ↦ a s / ε) := ha.continuous.div_const ε
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).neg
    have hJ1 : J 1 = 0 := by simp [J]
    have hJ_diff_bounds : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
        α * (v - u) / ε ≤ J u - J v ∧ J u - J v ≤ Ma * (v - u) / ε := fun {u v} hu hv huv ↦ by
      have hc := ha.continuous.div_const ε
      have hadj : J u - J v = ∫ s in u..v, a s / ε := by
        rw [hJ_eq u, hJ_eq v]
        linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable u v) (hc.intervalIntegrable v 1)]
      rw [hadj]
      have hlow := intervalIntegral.integral_mono_on (μ := volume) huv
        (continuous_const.intervalIntegrable u v) (hc.intervalIntegrable u v) fun s hs ↦
          div_le_div_of_nonneg_right (ha_low s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩) hε.le
      have hhigh := intervalIntegral.integral_mono_on (μ := volume) huv
        (hc.intervalIntegrable u v) (continuous_const.intervalIntegrable u v) fun s hs ↦ by
          have ha_s : |a s| ≤ Ma := by
            simpa using hMa 0 (Nat.zero_le _) s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
          exact div_le_div_of_nonneg_right ((le_abs_self (a s)).trans ha_s) hε.le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlow hhigh
      have hr1 : (v - u) * (α / ε) = α * (v - u) / ε := by ring
      have hr2 : (v - u) * (Ma / ε) = Ma * (v - u) / ε := by ring
      rw [hr1] at hlow; rw [hr2] at hhigh
      exact ⟨hlow, hhigh⟩
    let H : ℝ → ℝ := fun t ↦ Real.exp (J t) * deriv E t
    have hE_d1 : Differentiable ℝ E := (hE_cd.of_le (m := 1) (by simp)).differentiable one_ne_zero
    have hE_d2 : Differentiable ℝ (deriv E) :=
      ((contDiff_infty_deriv hE_cd).of_le (m := 1) (by simp)).differentiable one_ne_zero
    have hH_ftc : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        deriv E 1 * Real.exp (-J y) - deriv E y =
          ∫ t in y..1, Real.exp (J t - J y) * ((b t / ε) * E t) := fun y hy ↦ by
      have hhd : ∀ t ∈ Set.uIcc y 1,
          HasDerivAt H (Real.exp (J t) * ((b t / ε) * E t)) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hy.2] at ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans ht.1, ht.2⟩
        have hexp : HasDerivAt (fun s ↦ Real.exp (J s)) (Real.exp (J t) * -(a t / ε)) t := by
          simpa [mul_comm] using (hJ_d t).exp
        have hode_t : deriv (deriv E) t - (a t / ε) * deriv E t = (b t / ε) * E t := by
          have h0 := hE_ode t ht_icc
          rw [convDiffOp_apply] at h0; field_simp [hε.ne']; linarith
        convert hexp.mul (hE_d2 t).hasDerivAt using 1
        rw [← hode_t]; ring
      have hc_int : Continuous (fun t ↦ Real.exp (J t) * ((b t / ε) * E t)) :=
        (Real.continuous_exp.comp (Differentiable.continuous fun t ↦ (hJ_d t).differentiableAt)).mul
          ((hb.continuous.div_const ε).mul hE_cd.continuous)
      have hsub :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hc_int.intervalIntegrable y 1)
      have hH1 : H 1 = deriv E 1 := by simp [H, hJ1]
      rw [hH1] at hsub
      have hmul := congrArg (fun v ↦ Real.exp (-J y) * v) hsub
      rw [← intervalIntegral.integral_const_mul] at hmul
      have hcongr : (∫ t in y..1, Real.exp (-J y) * (Real.exp (J t) * ((b t / ε) * E t))) =
          ∫ t in y..1, Real.exp (J t - J y) * ((b t / ε) * E t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg, add_comm]
      have hrhs_hy : Real.exp (-J y) * (deriv E 1 - H y) =
          deriv E 1 * Real.exp (-J y) - deriv E y := by
        dsimp [H]; rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_mul, mul_comm]
      linarith
    have htail_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |∫ t in y..1, Real.exp (J t - J y) * ((b t / ε) * E t)| ≤
          Mb * K₀ * ε⁻¹ * Real.exp (-α * (1 - y) / ε) := fun y hy ↦ by
      have hb_const : ‖∫ t in y..1, Real.exp (J t - J y) * ((b t / ε) * E t)‖ ≤
          (Mb * K₀ * ε⁻¹ * Real.exp (-α * (1 - y) / ε)) * |1 - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hy.2] at ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans ht.1.le, ht.2⟩
          have hJ_le : J t - J y ≤ -α * (t - y) / ε := by
            have h1 := (hJ_diff_bounds hy ht_icc ht.1.le).1
            rw [show -α * (t - y) / ε = -(α * (t - y) / ε) by ring]
            linarith
          have hbt : |b t / ε| ≤ Mb * ε⁻¹ := by
            rw [abs_div, abs_of_pos hε, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (by simpa using hMb 0 (Nat.zero_le _) t ht_icc)
              (inv_nonneg.mpr hε.le)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            Real.exp (J t - J y) * (|b t / ε| * |E t|)
                ≤ Real.exp (-α * (t - y) / ε) *
                    ((Mb * ε⁻¹) * (K₀ * Real.exp (-α * (1 - t) / ε))) :=
              mul_le_mul (Real.exp_le_exp.mpr hJ_le)
                (mul_le_mul hbt (hE0_bd t ht_icc) (abs_nonneg _) (by positivity))
                (by positivity) (Real.exp_pos _).le
            _ = Mb * K₀ * ε⁻¹ *
                  (Real.exp (-α * (t - y) / ε) * Real.exp (-α * (1 - t) / ε)) := by ring
            _ = Mb * K₀ * ε⁻¹ * Real.exp (-α * (1 - y) / ε) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [Real.norm_eq_abs] at hb_const
      have h1y : |1 - y| ≤ 1 := by rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1]
      exact hb_const.trans (mul_le_of_le_one_right (by positivity) h1y)
    have hε_half : ε ≤ 1 / 2 := hε_le.trans hε₀_half
    obtain ⟨z₀, hz₀_mem, hz₀_slope⟩ := exists_deriv_eq_slope E (by linarith : 1 - ε < 1)
      hE_d1.continuous.continuousOn hE_d1.differentiableOn
    have hz₀_icc : z₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz₀_mem.1], hz₀_mem.2.le⟩
    have h1_sub_eps : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hdz₀_bd : |deriv E z₀| ≤ 2 * K₀ * ε⁻¹ := by
      rw [hz₀_slope, show (1 : ℝ) - (1 - ε) = ε by ring, abs_div, abs_of_pos hε, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (inv_nonneg.mpr hε.le)
      have he1 : |E 1| ≤ K₀ := by simpa using hE0_bd 1 (Set.right_mem_Icc.mpr zero_le_one)
      have he2 : |E (1 - ε)| ≤ K₀ := (hE0_bd (1 - ε) h1_sub_eps).trans
        (mul_le_of_le_one_right hK₀_pos.le (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hε.le)))
      linarith
    have hJz₀_upper : J z₀ ≤ Ma := by
      have h := (hJ_diff_bounds hz₀_icc (Set.right_mem_Icc.mpr zero_le_one) hz₀_icc.2).2
      rw [hJ1, sub_zero] at h
      refine h.trans ?_
      rw [div_le_iff₀ hε]
      nlinarith [hz₀_mem.1, hMa_pos]
    have hdE1_bd : |deriv E 1| ≤ (2 + Mb) * K₀ * Real.exp Ma * ε⁻¹ := by
      have hftc_z₀ := hH_ftc z₀ hz₀_icc
      have hprod : |deriv E 1 * Real.exp (-J z₀)| ≤ (2 + Mb) * K₀ * ε⁻¹ := by
        have htri : |deriv E 1 * Real.exp (-J z₀)| ≤
            |deriv E z₀| + |deriv E 1 * Real.exp (-J z₀) - deriv E z₀| := by
          simpa using abs_add_le (deriv E z₀) (deriv E 1 * Real.exp (-J z₀) - deriv E z₀)
        rw [hftc_z₀] at htri
        have ht_z₀ : |∫ t in z₀..1, Real.exp (J t - J z₀) * ((b t / ε) * E t)| ≤
            Mb * K₀ * ε⁻¹ := (htail_bd z₀ hz₀_icc).trans
          (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hz₀_icc.2]) hε.le)))
        linarith
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hprod
      have hexp_ge : Real.exp (-Ma) ≤ Real.exp (-J z₀) := Real.exp_le_exp.mpr (by linarith)
      have h1 : |deriv E 1| * Real.exp (-Ma) ≤ (2 + Mb) * K₀ * ε⁻¹ :=
        (mul_le_mul_of_nonneg_left hexp_ge (abs_nonneg _)).trans hprod
      calc
        |deriv E 1| = (|deriv E 1| * Real.exp (-Ma)) * Real.exp Ma := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ ((2 + Mb) * K₀ * ε⁻¹) * Real.exp Ma :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos Ma).le
        _ = (2 + Mb) * K₀ * Real.exp Ma * ε⁻¹ := by ring
    have hftc_x := hH_ftc x hx
    have hJx_low : α * (1 - x) / ε ≤ J x := by
      have h := (hJ_diff_bounds hx (Set.right_mem_Icc.mpr zero_le_one) hx.2).1
      rwa [hJ1, sub_zero] at h
    have hexp_Jx : Real.exp (-J x) ≤ Real.exp (-α * (1 - x) / ε) :=
      Real.exp_le_exp.mpr (by rw [show -α * (1 - x) / ε = -(α * (1 - x) / ε) by ring]; linarith)
    have htri_x : |deriv E x| ≤
        |deriv E 1| * Real.exp (-J x) +
          |∫ t in x..1, Real.exp (J t - J x) * ((b t / ε) * E t)| := by
      have heq : deriv E x = deriv E 1 * Real.exp (-J x) -
          (deriv E 1 * Real.exp (-J x) - deriv E x) := by ring
      rw [heq, hftc_x]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |deriv E x|
          ≤ ((2 + Mb) * K₀ * Real.exp Ma * ε⁻¹) * Real.exp (-α * (1 - x) / ε) +
              Mb * K₀ * ε⁻¹ * Real.exp (-α * (1 - x) / ε) :=
        htri_x.trans (add_le_add
          (mul_le_mul hdE1_bd hexp_Jx (Real.exp_pos _).le (by positivity)) (htail_bd x hx))
      _ = K₁ * ε⁻¹ * Real.exp (-α * (1 - x) / ε) := by dsimp [K₁]; ring
  have hstep_i : ∀ i : ℕ, i ≤ q → ∃ Ki > 0, ∀ {ε : ℝ} {E : ℝ → ℝ},
      0 < ε → ε ≤ ε₀ → ContDiff ℝ ∞ E → E 0 = 0 → |E 1| ≤ C_bd →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv i E x| ≤ Ki * (ε ^ i)⁻¹ * Real.exp (-α * (1 - x) / ε) := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; rcases i with _ | _ | m
      · exact ⟨K₀, hK₀_pos, fun {ε E} hε hε_le hE_cd hE0 hE1 hE_ode x hx ↦ by
          simpa using (h01_bounds hε hε_le hE_cd hE0 hE1 hE_ode).1 x hx⟩
      · exact ⟨K₁, hK₁_pos, fun {ε E} hε hε_le hE_cd hE0 hE1 hE_ode x hx ↦ by
          simpa using (h01_bounds hε hε_le hE_cd hE0 hE1 hE_ode).2 x hx⟩
      · choose Kj hKj_pos hKj using fun j : Fin (m + 2) ↦ ih j.1 j.2 (by omega)
        let K_next : ℝ :=
          (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩) +
          (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩) + 1
        have hKn_pos : 0 < K_next := by
          have hs1 : 0 ≤ ∑ j : Fin (m + 1),
              (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hKj_pos ⟨m - j.1 + 1, by omega⟩]
          have hs2 : 0 ≤ ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ by positivity [hKj_pos ⟨m - j.1, by omega⟩]
          dsimp [K_next]; linarith
        refine ⟨K_next, hKn_pos, fun {ε E} hε hε_le hE_cd hE0 hE1 hE_ode x hx ↦ ?_⟩
        have hε1 : ε ≤ 1 := (hε_le.trans hε₀_half).trans (by norm_num)
        have hrec := iteratedDeriv_two_add_convDiff_eqOn_Icc hε ha hb contDiff_const hE_cd
          hE_ode m x hx
        have h0_it : iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp
        rw [h0_it, sub_zero] at hrec
        rw [hrec, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hpow_inv : ∀ k ≤ m + 1, (ε ^ k)⁻¹ ≤ (ε ^ (m + 1))⁻¹ := fun k hk ↦
          inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε1 hk)
        have ht1 : |iteratedDeriv m (a * deriv E) x| ≤
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩) *
              (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by
          refine (abs_iteratedDeriv_mul_le_sum ha (contDiff_infty_deriv hE_cd) m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdE : |iteratedDeriv (m - j.1) (deriv E) x| ≤
              Kj ⟨m - j.1 + 1, by omega⟩ * (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by
            rw [← iteratedDeriv_succ']
            exact (hKj ⟨m - j.1 + 1, by omega⟩ hε hε_le hE_cd hE0 hE1 hE_ode x hx).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hpow_inv (m - j.1 + 1) (by omega)) (hKj_pos _).le) (Real.exp_pos _).le)
          calc
            (m.choose j.1 : ℝ) * |iteratedDeriv j.1 a x| * |iteratedDeriv (m - j.1) (deriv E) x|
                ≤ (m.choose j.1 : ℝ) * Ma *
                    (Kj ⟨m - j.1 + 1, by omega⟩ * (ε ^ (m + 1))⁻¹ *
                      Real.exp (-α * (1 - x) / ε)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMa j.1 (by omega) x hx) (Nat.cast_nonneg _))
                hdE (abs_nonneg _) (by positivity)
            _ = (m.choose j.1 : ℝ) * Ma * Kj ⟨m - j.1 + 1, by omega⟩ *
                  (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by ring
        have ht2 : |iteratedDeriv m (b * E) x| ≤
            (∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩) *
              (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by
          refine (abs_iteratedDeriv_mul_le_sum hb hE_cd m x).trans ?_
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hEj : |iteratedDeriv (m - j.1) E x| ≤
              Kj ⟨m - j.1, by omega⟩ * (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) :=
            (hKj ⟨m - j.1, by omega⟩ hε hε_le hE_cd hE0 hE1 hE_ode x hx).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hpow_inv (m - j.1) (by omega)) (hKj_pos _).le) (Real.exp_pos _).le)
          calc
            (m.choose j.1 : ℝ) * |iteratedDeriv j.1 b x| * |iteratedDeriv (m - j.1) E x|
                ≤ (m.choose j.1 : ℝ) * Mb *
                    (Kj ⟨m - j.1, by omega⟩ * (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMb j.1 (by omega) x hx) (Nat.cast_nonneg _))
                hEj (abs_nonneg _) (by positivity)
            _ = (m.choose j.1 : ℝ) * Mb * Kj ⟨m - j.1, by omega⟩ *
                  (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by ring
        have hsum_le : |iteratedDeriv m (a * deriv E) x + iteratedDeriv m (b * E) x| ≤
            K_next * (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by
          have hpos_f : 0 ≤ (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε) := by positivity
          have hadd := (abs_add_le _ _).trans (add_le_add ht1 ht2)
          dsimp [K_next]
          linarith
        calc
          ε⁻¹ * |iteratedDeriv m (a * deriv E) x + iteratedDeriv m (b * E) x|
              ≤ ε⁻¹ * (K_next * (ε ^ (m + 1))⁻¹ * Real.exp (-α * (1 - x) / ε)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hε.le)
          _ = K_next * (ε ^ (m + 2))⁻¹ * Real.exp (-α * (1 - x) / ε) := by
            rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ, mul_inv]; ring
  choose Ki hKi_pos hKi using fun i : Fin (q + 1) ↦ hstep_i i.1 (by omega)
  refine ⟨∑ i : Fin (q + 1), Ki i, ?_, fun {ε E} hε hε_le hE_cd hE0 hE1 hE_ode i hi x hx ↦ ?_⟩
  · exact (hKi_pos ⟨0, Nat.zero_lt_succ q⟩).trans_le
      (Finset.single_le_sum (fun j _ ↦ (hKi_pos j).le) (Finset.mem_univ _))
  · let idx : Fin (q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hrpow : (ε ^ i)⁻¹ = ε ^ (-(i : ℝ)) := by
      rw [Real.rpow_neg hε.le, Real.rpow_natCast]
    rw [← hrpow]
    exact (hKi idx hε hε_le hE_cd hE0 hE1 hE_ode x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ (hKi_pos j).le) (Finset.mem_univ idx))
        (inv_nonneg.mpr (pow_nonneg hε.le i))) (Real.exp_pos _).le)

/-! ### 5. Main Shishkin Regularity Theorem and Specializations -/

/-- Uniform Shishkin smooth/boundary-layer regularity decomposition of arbitrary derivative order
`q : ℕ` for any smooth coercive singularly perturbed convection-diffusion BVP. -/
theorem exists_shishkinDecomposition {α γ : ℝ} {a b f : ℝ → ℝ}
    (hdata : IsCoerciveConvDiffData α γ a b)
    (hf : ContDiff ℝ ∞ f) (q : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ} {w : ℝ → ℝ}, 0 < ε → IsClassicalBVPSolution ε a b f w →
      ∃ S E : ℝ → ℝ, IsShishkinDecomposition ε α a b f w S E q C := by
  have ha := hdata.contDiff_a
  have hb := hdata.contDiff_b
  obtain ⟨hterm_cd, C_asymp, hC_asymp_pos, hasymp⟩ :=
    outerAsymp_properties hdata.alpha_pos ha hb hf (fun x hx ↦ hdata.le_convection hx) q
  let g₀ : ℝ → ℝ := deriv (deriv (outerTerm (posConvectionExt α a) b f (q + 1)))
  have hg₀_cd : ContDiff ℝ ∞ g₀ :=
    contDiff_infty_deriv (contDiff_infty_deriv (hterm_cd (q + 1)))
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ :=
    remainder_bvp_bounds hdata.gamma_pos ha hb hg₀_cd (fun x hx ↦ hdata.le_coercive hx) q
  let C_S : ℝ := C_asymp + C_rem
  have hCS_pos : 0 < C_S := add_pos hC_asymp_pos hC_rem_pos
  obtain ⟨ε₀, hε₀_pos, hε₀_half, C_layer, hC_layer_pos, hlayer⟩ :=
    layer_bounds_small_eps hdata.alpha_pos ha hb (fun x hx ↦ hdata.le_convection hx) C_S hCS_pos q
  obtain ⟨C_large, hC_large_pos, hlarge⟩ :=
    large_eps_bvp_bounds hε₀_pos hdata.gamma_pos ha hb hf (fun x hx ↦ hdata.le_coercive hx) q
  let C : ℝ := max (max C_S C_layer) C_large
  have hC_pos : 0 < C := lt_max_of_lt_left (lt_max_of_lt_left hCS_pos)
  refine ⟨C, hC_pos, fun {ε w} hε hw ↦ ?_⟩
  obtain ⟨w_sm, hw_sm_cd, hw_sm_sol, _⟩ :=
    exists_smooth_classicalBVPSolution hε hdata.gamma_pos ha hb hf
      (fun x hx ↦ hdata.le_coercive hx)
  have hw_eq : Set.EqOn w w_sm (Set.Icc 0 1) :=
    hw.eqOn_Icc hε hdata.gamma_pos (ha.of_le (by simp)) hb.continuous.continuousOn
      (fun x hx ↦ hdata.le_coercive hx) hw_sm_sol
  rcases le_or_gt ε ε₀ with hε_le | hε_gt
  · have hε1 : ε ≤ 1 := (hε_le.trans hε₀_half).trans (by norm_num)
    obtain ⟨hasymp_cd, hasymp_0, hasymp_ode, hasymp_bd⟩ := hasymp hε hε1
    obtain ⟨r_ε, hr_cd, hr_sol, _⟩ :=
      exists_smooth_classicalBVPSolution (f := fun x ↦ ε ^ (q + 2) * g₀ x)
        hε hdata.gamma_pos ha hb ((contDiff_const (c := ε ^ (q + 2))).mul hg₀_cd)
        (fun x hx ↦ hdata.le_coercive hx)
    let S : ℝ → ℝ := outerAsymp (posConvectionExt α a) b f q ε + r_ε
    let E : ℝ → ℝ := w_sm - S
    have hS_cd : ContDiff ℝ ∞ S := hasymp_cd.add hr_cd
    have hE_cd : ContDiff ℝ ∞ E := hw_sm_cd.sub hS_cd
    have hS_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b S x = f x := fun x hx ↦ by
      dsimp only [S]
      rw [convDiffOp_add ε a b (hasymp_cd.of_le (by simp)) (hr_cd.of_le (by simp)) x,
        hasymp_ode x hx, hr_sol.eq_on_Icc hx]
      dsimp only [g₀]; ring
    have hE_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b E x = 0 := fun x hx ↦ by
      dsimp only [E]
      rw [convDiffOp_sub ε a b (hw_sm_cd.of_le (by simp)) (hS_cd.of_le (by simp)) x,
        hw_sm_sol.eq_on_Icc hx, hS_ode x hx, sub_self]
    have hS_bd : ∀ i ≤ q, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv i S x| ≤ C_S :=
      fun i hi x hx ↦ by
        dsimp only [S]
        rw [iteratedDeriv_add ((hasymp_cd.of_le (by simp)).contDiffAt)
          ((hr_cd.of_le (by simp)).contDiffAt)]
        exact (abs_add_le _ _).trans (add_le_add (hasymp_bd i hi x hx)
          (hrem hε hε1 hr_cd hr_sol i hi x hx))
    have hE0 : E 0 = 0 := by simp [E, S, hw_sm_sol.eval_zero, hasymp_0, hr_sol.eval_zero]
    have hE1 : |E 1| ≤ C_S := by
      have he1 : E 1 = -S 1 := by simp [E, hw_sm_sol.eval_one]
      rw [he1, abs_neg]
      simpa using hS_bd 0 (Nat.zero_le q) 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hE_bd := hlayer hε hε_le hE_cd hE0 hE1 hE_ode
    refine ⟨S, E, hS_cd, hE_cd, fun x hx ↦ ?_, hS_ode, hE_ode,
      fun i hi x hx ↦ (hS_bd i hi x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun i hi x hx ↦ (hE_bd i hi x hx).trans ?_⟩
    · rw [hw_eq hx]; simp [E]
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (Real.rpow_nonneg hε.le _)) (Real.exp_pos _).le
  · refine ⟨w_sm, 0, hw_sm_cd, contDiff_const, fun x hx ↦ by rw [hw_eq hx]; simp,
      fun x hx ↦ hw_sm_sol.eq_on_Icc hx, fun x _ ↦ convDiffOp_zero ε a b x,
      fun i hi x hx ↦
        (hlarge hε_gt.le hw_sm_cd hw_sm_sol i hi x hx).trans (le_max_right _ _),
      fun i _ x _ ↦ ?_⟩
    have hz : iteratedDeriv i (0 : ℝ → ℝ) x = 0 := by
      change iteratedDeriv i (fun _ : ℝ ↦ (0 : ℝ)) x = 0; simp
    rw [hz, abs_zero]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hε.le _)) (Real.exp_pos _).le

/-- Specialization of `exists_shishkinDecomposition` to derivative order `k + 1`. -/
theorem exists_shishkinDecomposition_succ {α γ : ℝ} {a b f : ℝ → ℝ}
    (hdata : IsCoerciveConvDiffData α γ a b) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ} {w : ℝ → ℝ}, 0 < ε → IsClassicalBVPSolution ε a b f w →
      ∃ S E : ℝ → ℝ, IsShishkinDecomposition ε α a b f w S E (k + 1) C :=
  exists_shishkinDecomposition hdata hf (k + 1)

/-- Specialization of `exists_shishkinDecomposition` to derivative order `k + 2` required for the
fine-mesh Gauss–Lobatto supercloseness estimate. -/
theorem exists_shishkinDecomposition_add_two {α γ : ℝ} {a b f : ℝ → ℝ}
    (hdata : IsCoerciveConvDiffData α γ a b) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ} {w : ℝ → ℝ}, 0 < ε → IsClassicalBVPSolution ε a b f w →
      ∃ S E : ℝ → ℝ, IsShishkinDecomposition ε α a b f w S E (k + 2) C :=
  exists_shishkinDecomposition hdata hf (k + 2)

/-- Concrete non-vacuous Shishkin regularity decomposition for the benchmark coefficients
`a(x) = 3 - x`, `b(x) = 1`, and constant source `f = 1`: for every `0 < ε` and order `q : ℕ`,
there exists a non-degenerate smooth classical BVP solution admitting a Shishkin decomposition
with decay rate `α = 2`. -/
theorem exists_shishkinDecomposition_benchmark (q : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∃ w S E : ℝ → ℝ, IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction
        (fun _ ↦ 1) w ∧ (∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0) ∧
        IsShishkinDecomposition ε 2 benchmarkConvection benchmarkReaction
          (fun _ ↦ 1) w S E q C := by
  obtain ⟨C, hC_pos, hdecomp⟩ :=
    exists_shishkinDecomposition isCoerciveConvDiffData_benchmark contDiff_const q
  refine ⟨C, hC_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨w, _, hw_sol, _⟩ := exists_smooth_classicalBVPSolution hε (by norm_num : (0 : ℝ) < 3 / 2)
    isCoerciveConvDiffData_benchmark.contDiff_a isCoerciveConvDiffData_benchmark.contDiff_b
    contDiff_const (fun x hx ↦ isCoerciveConvDiffData_benchmark.le_coercive hx)
  obtain ⟨S, E, hSE⟩ := hdecomp hε hw_sol
  exact ⟨w, S, E, hw_sol, exists_ne_zero_of_benchmark_const_source hw_sol, hSE⟩

end Papers.arxiv_2402_08912
