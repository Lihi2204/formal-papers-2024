module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2411_17553.HomogeneousOperator

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 1D Dirichlet Differential Operator Realization of the Fredholm Alternative

This module constructs an explicit bounded-operator Fredholm realization of the 1D Dirichlet
advection--diffusion--reaction operator $L[d, b, c] = d\,\partial_{xx} + b\,\partial_x + c$ on
$D_0 = \ker \Lambda \subseteq \mathbb{R} \times C([0, \ell], \mathbb{R})$ ($\ell > 0$) into
$C([0, \ell], \mathbb{R})$ under standard Lean axioms, instantiating
`fredholmTrivialSet_subset_identifiableAuxSet` and `fredholmNontrivialSet_subset_auxKernelSet`:

1. **Boundary-vanishing Banach-space domain**: `dirichletFredholm1DBdryFunctional` ($\Lambda$),
   closed finite-codimension subspace `dirichletFredholm1DDomain` ($D_0$), and classical $C^2$
   integral embedding `dirichletFredholm1DEmb`.
2. **Concrete differential operator & Fredholm dichotomy**: `dirichletFredholm1DOp` is proved
   Fredholm via an exponentially weighted Neumann-series contraction whenever $d \neq 0$, proved
   non-Fredholm at $A = 0$ via polynomial linear independence in $D_0$, and verified against all
   lift/embedding hypotheses in `dirichlet1D_fredholm_instantiation`.

## Main declarations

* `Papers.«arxiv-2411.17553».dirichletFredholm1DBdryFunctional`,
  `Papers.«arxiv-2411.17553».dirichletFredholm1DDomain`,
  `Papers.«arxiv-2411.17553».dirichletFredholm1DEmb`,
  `Papers.«arxiv-2411.17553».dirichletFredholm1DOp`,
  `Papers.«arxiv-2411.17553».dirichlet1D_fredholm_instantiation`.

## Source correspondence

Supports Section 3.2 (Proposition 3.9, Corollary 3.11, lines 457--488) and Section 3.3
of `arXiv:2411.17553` (`main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Gradient Topology

private lemma hasDerivAt_rexp_mul_fr (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
  (((hasDerivAt_id' t).const_mul r).congr_deriv (mul_one r)).exp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_sin_mul_fr (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * x)) x :=
  (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).sin.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_cos_mul_fr (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * x))) x := by
  convert (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).cos using 1; ring

private def projExt1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) : ℝ → ℝ :=
  fun t ↦ w (Set.projIcc 0 ℓ hℓ.le t)

private lemma continuous_projExt1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) :
    Continuous (projExt1D hℓ w) :=
  w.continuous.comp continuous_projIcc

private lemma projExt1D_add {ℓ : ℝ} (hℓ : 0 < ℓ) (w₁ w₂ : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (t : ℝ) :
    projExt1D hℓ (w₁ + w₂) t = projExt1D hℓ w₁ t + projExt1D hℓ w₂ t := rfl

private lemma projExt1D_smul {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ))
    (t : ℝ) : projExt1D hℓ (r • w) t = r * projExt1D hℓ w t := rfl

private lemma abs_projExt1D_le {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (t : ℝ) :
    |projExt1D hℓ w t| ≤ ‖w‖ :=
  w.norm_coe_le_norm (Set.projIcc 0 ℓ hℓ.le t)

private def int1_1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, projExt1D hℓ w t

private def int2_1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, t * projExt1D hℓ w t

private def dblInt1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) : ℝ :=
  s * int1_1D hℓ w s - int2_1D hℓ w s

private lemma int1_1D_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) :
    int1_1D hℓ 0 s = 0 := by
  simp [int1_1D, projExt1D]

private lemma dblInt1D_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) :
    dblInt1D hℓ 0 s = 0 := by
  simp [dblInt1D, int1_1D, int2_1D, projExt1D]

private lemma dblInt1D_eq_integral {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    dblInt1D hℓ w s = ∫ t in (0 : ℝ)..s, (s - t) * projExt1D hℓ w t := by
  have hi1 : IntervalIntegrable (fun t ↦ s * projExt1D hℓ w t) MeasureTheory.volume 0 s :=
    (continuous_const.mul (continuous_projExt1D hℓ w)).intervalIntegrable 0 s
  have hi2 : IntervalIntegrable (fun t ↦ t * projExt1D hℓ w t) MeasureTheory.volume 0 s :=
    (continuous_id.mul (continuous_projExt1D hℓ w)).intervalIntegrable 0 s
  have hsub : (fun t : ℝ ↦ (s - t) * projExt1D hℓ w t) =
      fun t ↦ s * projExt1D hℓ w t - t * projExt1D hℓ w t := funext fun t ↦ by ring
  rw [dblInt1D, hsub, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, int1_1D, int2_1D]

private lemma hasDerivAt_int1_1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    HasDerivAt (int1_1D hℓ w) (projExt1D hℓ w s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_projExt1D hℓ w).intervalIntegrable 0 s)
    (continuous_projExt1D hℓ w).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_projExt1D hℓ w).continuousAt

private lemma hasDerivAt_int2_1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    HasDerivAt (int2_1D hℓ w) (s * projExt1D hℓ w s) s := by
  have hc : Continuous fun t : ℝ ↦ t * projExt1D hℓ w t :=
    continuous_id.mul (continuous_projExt1D hℓ w)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma hasDerivAt_dblInt1D {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    HasDerivAt (dblInt1D hℓ w) (int1_1D hℓ w s) s := by
  have hprod := ((hasDerivAt_id' s).fun_mul (hasDerivAt_int1_1D hℓ w s)).fun_sub
    (hasDerivAt_int2_1D hℓ w s)
  exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

private lemma int1_1D_add {ℓ : ℝ} (hℓ : 0 < ℓ) (w₁ w₂ : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    int1_1D hℓ (w₁ + w₂) s = int1_1D hℓ w₁ s + int1_1D hℓ w₂ s := by
  dsimp only [int1_1D]
  rw [← intervalIntegral.integral_add ((continuous_projExt1D hℓ w₁).intervalIntegrable 0 s)
    ((continuous_projExt1D hℓ w₂).intervalIntegrable 0 s)]
  rfl

private lemma int1_1D_smul {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    int1_1D hℓ (r • w) s = r * int1_1D hℓ w s := by
  dsimp only [int1_1D]
  simp_rw [projExt1D_smul, intervalIntegral.integral_const_mul]

private lemma dblInt1D_add {ℓ : ℝ} (hℓ : 0 < ℓ) (w₁ w₂ : C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    dblInt1D hℓ (w₁ + w₂) s = dblInt1D hℓ w₁ s + dblInt1D hℓ w₂ s := by
  dsimp only [dblInt1D]
  rw [int1_1D_add]
  have h2 : int2_1D hℓ (w₁ + w₂) s = int2_1D hℓ w₁ s + int2_1D hℓ w₂ s := by
    dsimp only [int2_1D]
    have hsum : (∫ t in (0 : ℝ)..s, t * projExt1D hℓ (w₁ + w₂) t) =
        ∫ t in (0 : ℝ)..s, (t * projExt1D hℓ w₁ t) + (t * projExt1D hℓ w₂ t) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        change t * (w₁ (Set.projIcc 0 ℓ hℓ.le t) + w₂ (Set.projIcc 0 ℓ hℓ.le t)) =
          t * w₁ (Set.projIcc 0 ℓ hℓ.le t) + t * w₂ (Set.projIcc 0 ℓ hℓ.le t)
        ring
    rw [hsum]
    exact intervalIntegral.integral_add
      ((continuous_id.mul (continuous_projExt1D hℓ w₁)).intervalIntegrable 0 s)
      ((continuous_id.mul (continuous_projExt1D hℓ w₂)).intervalIntegrable 0 s)
  rw [h2]; ring

private lemma dblInt1D_smul {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ))
    (s : ℝ) : dblInt1D hℓ (r • w) s = r * dblInt1D hℓ w s := by
  dsimp only [dblInt1D]
  rw [int1_1D_smul]
  have h2 : int2_1D hℓ (r • w) s = r * int2_1D hℓ w s := by
    dsimp only [int2_1D]
    have hfn : (fun t ↦ t * projExt1D hℓ (r • w) t) = fun t ↦ r * (t * projExt1D hℓ w t) :=
      funext fun t ↦ by rw [projExt1D_smul]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [h2]; ring

private lemma abs_int1_1D_le {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc 0 ℓ) : |int1_1D hℓ w s| ≤ ℓ * ‖w‖ := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
    (C := ‖w‖) fun t _ ↦ (Real.norm_eq_abs _).trans_le (abs_projExt1D_le hℓ w t)
  rw [Real.norm_eq_abs] at hb
  have hlen : |s - 0| ≤ ℓ := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  calc
    |int1_1D hℓ w s| ≤ ‖w‖ * |s - 0| := hb
    _ ≤ ‖w‖ * ℓ := mul_le_mul_of_nonneg_left hlen (norm_nonneg w)
    _ = ℓ * ‖w‖ := mul_comm _ _

private lemma abs_dblInt1D_le {ℓ : ℝ} (hℓ : 0 < ℓ) (w : C(Set.Icc (0 : ℝ) ℓ, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc 0 ℓ) : |dblInt1D hℓ w s| ≤ ℓ ^ 2 * ‖w‖ := by
  rw [dblInt1D_eq_integral]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
    (C := ℓ * ‖w‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs.1] at ht
      have hst : |s - t| ≤ ℓ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hst (abs_projExt1D_le hℓ w t) (abs_nonneg _) hℓ.le
  have hlen : |s - 0| ≤ ℓ := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  calc
    |∫ t in (0 : ℝ)..s, (s - t) * projExt1D hℓ w t| ≤ ℓ * ‖w‖ * |s - 0| := hb
    _ ≤ ℓ * ‖w‖ * ℓ := mul_le_mul_of_nonneg_left hlen (mul_nonneg hℓ.le (norm_nonneg w))
    _ = ℓ ^ 2 * ‖w‖ := by ring

private def liftDoubleInt1D {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) : ℝ :=
  v.1 * s + dblInt1D hℓ v.2 s

private lemma hasDerivAt_liftDoubleInt1D {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    HasDerivAt (liftDoubleInt1D hℓ v) (v.1 + int1_1D hℓ v.2 s) s := by
  have hsum := ((hasDerivAt_id' s).const_mul v.1).fun_add (hasDerivAt_dblInt1D hℓ v.2 s)
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

private lemma contDiff_liftDoubleInt1D {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) : ContDiff ℝ 2 (liftDoubleInt1D hℓ v) := by
  have hd1 : deriv (liftDoubleInt1D hℓ v) = fun s ↦ v.1 + int1_1D hℓ v.2 s :=
    funext fun s ↦ (hasDerivAt_liftDoubleInt1D hℓ v s).deriv
  have hdiff1 : Differentiable ℝ (liftDoubleInt1D hℓ v) :=
    fun s ↦ (hasDerivAt_liftDoubleInt1D hℓ v s).differentiableAt
  have hd2 : ∀ s : ℝ, HasDerivAt (fun t ↦ v.1 + int1_1D hℓ v.2 t) (projExt1D hℓ v.2 s) s :=
    fun s ↦ (hasDerivAt_int1_1D hℓ v.2 s).const_add v.1
  have hdiff2 : Differentiable ℝ (deriv (liftDoubleInt1D hℓ v)) := by
    rw [hd1]; exact fun s ↦ (hd2 s).differentiableAt
  have hcont2 : Continuous (deriv (deriv (liftDoubleInt1D hℓ v))) := by
    rw [hd1, show deriv (fun t ↦ v.1 + int1_1D hℓ v.2 t) = projExt1D hℓ v.2 from
      funext fun s ↦ (hd2 s).deriv]
    exact continuous_projExt1D hℓ v.2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff1, by simp, contDiff_one_iff_deriv.mpr ⟨hdiff2, hcont2⟩⟩

private lemma iteratedDeriv_two_liftDoubleInt1D {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) (s : ℝ) :
    iteratedDeriv 2 (liftDoubleInt1D hℓ v) s = projExt1D hℓ v.2 s := by
  have hd1 : deriv (liftDoubleInt1D hℓ v) = fun t ↦ v.1 + int1_1D hℓ v.2 t :=
    funext fun t ↦ (hasDerivAt_liftDoubleInt1D hℓ v t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact ((hasDerivAt_int1_1D hℓ v.2 s).const_add v.1).deriv

/-- Bounded linear Dirichlet right-endpoint functional
$\Lambda(a_1, w) = a_1 \ell + \int_0^\ell (\ell - t) w(t)\,\mathrm{d}t$ on
$\mathbb{R} \times C([0, \ell], \mathbb{R})$ ($\ell > 0$). -/
def dirichletFredholm1DBdryFunctional (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v.1 * ℓ + dblInt1D hℓ v.2 ℓ
      map_add' := fun v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, dblInt1D_add]; ring
      map_smul' := fun r v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, dblInt1D_smul]
        ring }
    (ℓ + ℓ ^ 2)
    fun v ↦ by
      have ha : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hw : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
      have hJ := abs_dblInt1D_le hℓ v.2 ⟨hℓ.le, le_rfl⟩
      calc
        |v.1 * ℓ + dblInt1D hℓ v.2 ℓ| ≤ |v.1 * ℓ| + |dblInt1D hℓ v.2 ℓ| := abs_add_le _ _
        _ ≤ ℓ * |v.1| + ℓ ^ 2 * ‖v.2‖ := by
              rw [abs_mul, abs_of_pos hℓ]; linarith
        _ ≤ ℓ * ‖v‖ + ℓ ^ 2 * ‖v‖ := by gcongr
        _ = (ℓ + ℓ ^ 2) * ‖v‖ := by ring

/-- Classical 1D Dirichlet Sobolev-type domain
$D_0 = \ker \Lambda \subseteq \mathbb{R} \times C([0, \ell], \mathbb{R})$ representing
$C^2([0, \ell]) \cap H_0^1([0, \ell])$ via $u(x) = a_1 x + \int_0^x (x - t) w(t)\,\mathrm{d}t$.
-/
def dirichletFredholm1DDomain (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Submodule ℝ (ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) :=
  LinearMap.ker (dirichletFredholm1DBdryFunctional ℓ hℓ).toLinearMap

/-- Canonical spatial embedding sending $v = (a_1, w) \in D_0$ to the lifted $C^2(\mathbb{R})$
profile $x \mapsto a_1 x_0 + \int_0^{x_0} (x_0 - t) w(t)\,\mathrm{d}t$. -/
def dirichletFredholm1DEmb (ℓ : ℝ) (hℓ : 0 < ℓ) (v : dirichletFredholm1DDomain ℓ hℓ) :
    EuclideanSpace ℝ (Fin 1) → ℝ :=
  lift1D (liftDoubleInt1D hℓ v.1)

private def dirichletFredholm1DAmbientOp (ℓ : ℝ) (hℓ : 0 < ℓ)
    (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)) →L[ℝ] C(Set.Icc (0 : ℝ) ℓ, ℝ) :=
  let d : ℝ := A.1; let b : ℝ := A.2.1 0; let c : ℝ := A.2.2
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun x ↦ d * v.2 x + b * (v.1 + int1_1D hℓ v.2 x.1) +
            c * (v.1 * x.1 + dblInt1D hℓ v.2 x.1), by
          have hint1 : Continuous fun x : Set.Icc (0 : ℝ) ℓ ↦ int1_1D hℓ v.2 x.1 :=
            (continuous_iff_continuousAt.mpr fun s ↦
              (hasDerivAt_int1_1D hℓ v.2 s).continuousAt).comp continuous_subtype_val
          have hdbl : Continuous fun x : Set.Icc (0 : ℝ) ℓ ↦ dblInt1D hℓ v.2 x.1 :=
            (continuous_iff_continuousAt.mpr fun s ↦
              (hasDerivAt_dblInt1D hℓ v.2 s).continuousAt).comp continuous_subtype_val
          exact ((continuous_const.mul v.2.continuous).add
            (continuous_const.mul (continuous_const.add hint1))).add
            (continuous_const.mul ((continuous_const.mul continuous_subtype_val).add hdbl))⟩
      map_add' := fun v₁ v₂ ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.fst_add,
          Prod.snd_add, int1_1D_add, dblInt1D_add]; ring
      map_smul' := fun r v ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, int1_1D_smul, dblInt1D_smul]; ring }
    (|d| + |b| * (1 + ℓ) + |c| * (ℓ + ℓ ^ 2))
    fun v ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      have ha : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hw : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
      have hwx : |v.2 x| ≤ ‖v.2‖ := v.2.norm_coe_le_norm x
      have hi1 := abs_int1_1D_le hℓ v.2 x.2
      have hdbl := abs_dblInt1D_le hℓ v.2 x.2
      have hx_le : |x.1| ≤ ℓ := by rw [abs_of_nonneg x.2.1]; exact x.2.2
      have h1 : |d * v.2 x| ≤ |d| * ‖v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hwx.trans hw) (abs_nonneg d)
      have h2 : |b * (v.1 + int1_1D hℓ v.2 x.1)| ≤ |b| * (1 + ℓ) * ‖v‖ := by
        rw [abs_mul]
        have hbnd : |v.1 + int1_1D hℓ v.2 x.1| ≤ (1 + ℓ) * ‖v‖ := by
          calc
            |v.1 + int1_1D hℓ v.2 x.1| ≤ |v.1| + |int1_1D hℓ v.2 x.1| := abs_add_le _ _
            _ ≤ ‖v‖ + ℓ * ‖v.2‖ := add_le_add ha hi1
            _ ≤ ‖v‖ + ℓ * ‖v‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hℓ.le)
            _ = (1 + ℓ) * ‖v‖ := by ring
        calc
          |b| * |v.1 + int1_1D hℓ v.2 x.1| ≤ |b| * ((1 + ℓ) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hbnd (abs_nonneg b)
          _ = |b| * (1 + ℓ) * ‖v‖ := by ring
      have h3 : |c * (v.1 * x.1 + dblInt1D hℓ v.2 x.1)| ≤ |c| * (ℓ + ℓ ^ 2) * ‖v‖ := by
        rw [abs_mul]
        have hbnd : |v.1 * x.1 + dblInt1D hℓ v.2 x.1| ≤ (ℓ + ℓ ^ 2) * ‖v‖ := by
          calc
            |v.1 * x.1 + dblInt1D hℓ v.2 x.1| ≤ |v.1 * x.1| + |dblInt1D hℓ v.2 x.1| :=
              abs_add_le _ _
            _ ≤ ℓ * ‖v‖ + ℓ ^ 2 * ‖v.2‖ := by
                  rw [abs_mul]
                  exact add_le_add (mul_le_mul ha hx_le (abs_nonneg _) (norm_nonneg v) |>.trans_eq
                    (mul_comm _ _)) hdbl
            _ ≤ ℓ * ‖v‖ + ℓ ^ 2 * ‖v‖ :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (sq_nonneg ℓ))
            _ = (ℓ + ℓ ^ 2) * ‖v‖ := by ring
        calc
          |c| * |v.1 * x.1 + dblInt1D hℓ v.2 x.1| ≤ |c| * ((ℓ + ℓ ^ 2) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hbnd (abs_nonneg c)
          _ = |c| * (ℓ + ℓ ^ 2) * ‖v‖ := by ring
      calc
        ‖d * v.2 x + b * (v.1 + int1_1D hℓ v.2 x.1) + c * (v.1 * x.1 + dblInt1D hℓ v.2 x.1)‖
            ≤ |d * v.2 x + b * (v.1 + int1_1D hℓ v.2 x.1)| +
                |c * (v.1 * x.1 + dblInt1D hℓ v.2 x.1)| := abs_add_le _ _
        _ ≤ (|d * v.2 x| + |b * (v.1 + int1_1D hℓ v.2 x.1)|) +
              |c * (v.1 * x.1 + dblInt1D hℓ v.2 x.1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|d| + |b| * (1 + ℓ) + |c| * (ℓ + ℓ ^ 2)) * ‖v‖ := by linarith

/-- Concrete 1D Dirichlet differential operator
$L(d, b, c) u = d\,u'' + b\,u' + c\,u : D_0 \to_L C([0, \ell], \mathbb{R})$ restricted to the
closed finite-codimension Dirichlet domain `dirichletFredholm1DDomain ℓ hℓ`. -/
def dirichletFredholm1DOp (ℓ : ℝ) (hℓ : 0 < ℓ) (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    dirichletFredholm1DDomain ℓ hℓ →L[ℝ] C(Set.Icc (0 : ℝ) ℓ, ℝ) :=
  (dirichletFredholm1DAmbientOp ℓ hℓ A).domRestrict (dirichletFredholm1DDomain ℓ hℓ)

private lemma isFredholm_dirichletFredholm1DOp {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : A.1 ≠ 0) :
    (dirichletFredholm1DOp ℓ hℓ A).IsFredholm := by
  let H := C(Set.Icc (0 : ℝ) ℓ, ℝ)
  let d : ℝ := A.1; let b : ℝ := A.2.1 0; let c : ℝ := A.2.2
  let α : ℝ := 2 * (|b / d| + |c / d| * ℓ) + 1
  have hα : 0 < α := by positivity
  let M_fwd : H →L[ℝ] H := LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun x ↦ Real.exp (-α * x.1) * w x,
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_subtype_val)).mul w.continuous)⟩
      map_add' := fun w₁ w₂ ↦ by
        ext x
        change Real.exp (-α * x.1) * (w₁ x + w₂ x) =
          Real.exp (-α * x.1) * w₁ x + Real.exp (-α * x.1) * w₂ x
        ring
      map_smul' := fun r w ↦ by
        ext x
        change Real.exp (-α * x.1) * (r * w x) = r * (Real.exp (-α * x.1) * w x)
        ring }
    1
    fun w ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg w)]
      intro x
      change |Real.exp (-α * x.1) * w x| ≤ ‖w‖
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-α * x.1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) x.2.1)
      exact (mul_le_of_le_one_left (abs_nonneg _) hexp1).trans (w.norm_coe_le_norm x)
  let M_bwd : H →L[ℝ] H := LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ Real.exp (α * x.1) * u x,
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_subtype_val)).mul u.continuous)⟩
      map_add' := fun u₁ u₂ ↦ by
        ext x
        change Real.exp (α * x.1) * (u₁ x + u₂ x) =
          Real.exp (α * x.1) * u₁ x + Real.exp (α * x.1) * u₂ x
        ring
      map_smul' := fun r u ↦ by
        ext x
        change Real.exp (α * x.1) * (r * u x) = r * (Real.exp (α * x.1) * u x)
        ring }
    (Real.exp (α * ℓ))
    fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))]
      intro x
      change |Real.exp (α * x.1) * u x| ≤ Real.exp (α * ℓ) * ‖u‖
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left x.2.2 hα.le))
        (u.norm_coe_le_norm x) (abs_nonneg _) (Real.exp_pos _).le
  let M : H ≃L[ℝ] H := ContinuousLinearEquiv.equivOfInverse M_fwd M_bwd
    (fun w ↦ by
      ext x
      change Real.exp (α * x.1) * (Real.exp (-α * x.1) * w x) = w x
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul])
    (fun u ↦ by
      ext x
      change Real.exp (-α * x.1) * (Real.exp (α * x.1) * u x) = u x
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul])
  let S : H →L[ℝ] H :=
    (dirichletFredholm1DAmbientOp ℓ hℓ A).comp (ContinuousLinearMap.inr ℝ ℝ H)
  let K : H →L[ℝ] H :=
    d⁻¹ • ((M : H →L[ℝ] H) ∘L S ∘L (M.symm : H →L[ℝ] H)) - ContinuousLinearMap.id ℝ H
  have hK_norm : ‖-K‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound K (by norm_num) fun u ↦ ?_)
      (by norm_num : (1 / 2 : ℝ) < 1)
    rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg u))]
    intro x
    have hexp_int : ∫ t in (0 : ℝ)..x.1, Real.exp (α * t) = (Real.exp (α * x.1) - 1) / α := by
      have hderiv : ∀ t ∈ Set.uIcc 0 x.1,
          HasDerivAt (fun r : ℝ ↦ Real.exp (α * r) / α) (Real.exp (α * t)) t := fun t _ ↦ by
        convert (hasDerivAt_rexp_mul_fr α t).div_const α using 1; field_simp [hα.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x.1),
        mul_zero, Real.exp_zero]
      ring
    have hproj_bound : ∀ t ∈ Set.Icc 0 x.1,
        ‖projExt1D hℓ (M.symm u) t‖ ≤ ‖u‖ * Real.exp (α * t) := fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc 0 ℓ := ⟨ht.1, ht.2.trans x.2.2⟩
      have hproj : Set.projIcc 0 ℓ hℓ.le t = ⟨t, ht_Icc⟩ := Set.projIcc_of_mem hℓ.le ht_Icc
      change |Real.exp (α * (Set.projIcc 0 ℓ hℓ.le t).1) * u (Set.projIcc 0 ℓ hℓ.le t)| ≤ _
      rw [hproj, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (‖u‖)]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm ⟨t, ht_Icc⟩) (Real.exp_pos _).le
    have hI1_bound :
        Real.exp (-α * x.1) * |int1_1D hℓ (M.symm u) x.1| ≤ (1 / α) * ‖u‖ := by
      have h1 : |int1_1D hℓ (M.symm u) x.1| ≤ ∫ t in (0 : ℝ)..x.1, ‖projExt1D hℓ (M.symm u) t‖ := by
        rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm x.2.1
      have h2 : (∫ t in (0 : ℝ)..x.1, ‖projExt1D hℓ (M.symm u) t‖) ≤
          ∫ t in (0 : ℝ)..x.1, ‖u‖ * Real.exp (α * t) := by
        refine intervalIntegral.integral_mono_on x.2.1
          ((continuous_projExt1D hℓ (M.symm u)).norm.intervalIntegrable 0 x.1)
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
            0 x.1)
          hproj_bound
      have h3 : ∫ t in (0 : ℝ)..x.1, ‖u‖ * Real.exp (α * t) =
          ‖u‖ * ((Real.exp (α * x.1) - 1) / α) := by
        rw [intervalIntegral.integral_const_mul, hexp_int]
      have hprod : Real.exp (-α * x.1) * |int1_1D hℓ (M.symm u) x.1| ≤
          ‖u‖ * ((1 - Real.exp (-α * x.1)) / α) := by
        calc
          Real.exp (-α * x.1) * |int1_1D hℓ (M.symm u) x.1|
              ≤ Real.exp (-α * x.1) * (‖u‖ * ((Real.exp (α * x.1) - 1) / α)) :=
                  mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (Real.exp_pos _).le
          _ = ‖u‖ * ((1 - Real.exp (-α * x.1)) / α) := by
                have hexp : Real.exp (-α * x.1) * Real.exp (α * x.1) = 1 := by
                  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
                linear_combination (‖u‖ / α) * hexp
      have hdiv : (1 - Real.exp (-α * x.1)) / α ≤ 1 / α :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * x.1)]) hα.le
      calc
        Real.exp (-α * x.1) * |int1_1D hℓ (M.symm u) x.1|
            ≤ ‖u‖ * ((1 - Real.exp (-α * x.1)) / α) := hprod
        _ ≤ ‖u‖ * (1 / α) := mul_le_mul_of_nonneg_left hdiv (norm_nonneg u)
        _ = (1 / α) * ‖u‖ := mul_comm _ _
    have hdbl_bound :
        Real.exp (-α * x.1) * |dblInt1D hℓ (M.symm u) x.1| ≤ (ℓ / α) * ‖u‖ := by
      rw [dblInt1D_eq_integral]
      have h1 : |∫ t in (0 : ℝ)..x.1, (x.1 - t) * projExt1D hℓ (M.symm u) t| ≤
          ∫ t in (0 : ℝ)..x.1, ‖(x.1 - t) * projExt1D hℓ (M.symm u) t‖ := by
        rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm x.2.1
      have h2 : (∫ t in (0 : ℝ)..x.1, ‖(x.1 - t) * projExt1D hℓ (M.symm u) t‖) ≤
          ∫ t in (0 : ℝ)..x.1, (ℓ * ‖u‖) * Real.exp (α * t) := by
        refine intervalIntegral.integral_mono_on x.2.1
          (((continuous_const.sub continuous_id).mul
            (continuous_projExt1D hℓ (M.symm u))).norm.intervalIntegrable 0 x.1)
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
            0 x.1)
          fun t ht ↦ ?_
        have hst : |x.1 - t| ≤ ℓ := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, x.2.1, x.2.2]
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |x.1 - t| * |projExt1D hℓ (M.symm u) t|
              ≤ ℓ * (‖u‖ * Real.exp (α * t)) :=
                  mul_le_mul hst (hproj_bound t ht) (abs_nonneg _) hℓ.le
          _ = (ℓ * ‖u‖) * Real.exp (α * t) := by ring
      have h3 : ∫ t in (0 : ℝ)..x.1, (ℓ * ‖u‖) * Real.exp (α * t) =
          (ℓ * ‖u‖) * ((Real.exp (α * x.1) - 1) / α) := by
        rw [intervalIntegral.integral_const_mul, hexp_int]
      have hprod : Real.exp (-α * x.1) *
          |∫ t in (0 : ℝ)..x.1, (x.1 - t) * projExt1D hℓ (M.symm u) t| ≤
          (ℓ * ‖u‖) * ((1 - Real.exp (-α * x.1)) / α) := by
        calc
          Real.exp (-α * x.1) *
              |∫ t in (0 : ℝ)..x.1, (x.1 - t) * projExt1D hℓ (M.symm u) t|
              ≤ Real.exp (-α * x.1) * ((ℓ * ‖u‖) * ((Real.exp (α * x.1) - 1) / α)) :=
                  mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (Real.exp_pos _).le
          _ = (ℓ * ‖u‖) * ((1 - Real.exp (-α * x.1)) / α) := by
                have hexp : Real.exp (-α * x.1) * Real.exp (α * x.1) = 1 := by
                  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
                linear_combination (ℓ * ‖u‖ / α) * hexp
      have hdiv : (1 - Real.exp (-α * x.1)) / α ≤ 1 / α :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * x.1)]) hα.le
      calc
        Real.exp (-α * x.1) * |∫ t in (0 : ℝ)..x.1, (x.1 - t) * projExt1D hℓ (M.symm u) t|
            ≤ (ℓ * ‖u‖) * ((1 - Real.exp (-α * x.1)) / α) := hprod
        _ ≤ (ℓ * ‖u‖) * (1 / α) :=
            mul_le_mul_of_nonneg_left hdiv (mul_nonneg hℓ.le (norm_nonneg u))
        _ = (ℓ / α) * ‖u‖ := by ring
    have hK_eval : K u x = Real.exp (-α * x.1) *
        ((b / d) * int1_1D hℓ (M.symm u) x.1 + (c / d) * dblInt1D hℓ (M.symm u) x.1) := by
      change d⁻¹ * (Real.exp (-α * x.1) *
          (d * (Real.exp (α * x.1) * u x) + b * (0 + int1_1D hℓ (M.symm u) x.1) +
            c * (0 * x.1 + dblInt1D hℓ (M.symm u) x.1))) - u x = _
      have hexp : Real.exp (-α * x.1) * Real.exp (α * x.1) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have hrew : d⁻¹ * (Real.exp (-α * x.1) *
          (d * (Real.exp (α * x.1) * u x) + b * (0 + int1_1D hℓ (M.symm u) x.1) +
            c * (0 * x.1 + dblInt1D hℓ (M.symm u) x.1))) - u x =
          (d⁻¹ * d) * (Real.exp (-α * x.1) * Real.exp (α * x.1)) * u x - u x +
            Real.exp (-α * x.1) *
              ((b / d) * int1_1D hℓ (M.symm u) x.1 + (c / d) * dblInt1D hℓ (M.symm u) x.1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hrew, inv_mul_cancel₀ hd, hexp, one_mul, one_mul, sub_self, zero_add]
    rw [Real.norm_eq_abs, hK_eval]
    calc
      |Real.exp (-α * x.1) *
          ((b / d) * int1_1D hℓ (M.symm u) x.1 + (c / d) * dblInt1D hℓ (M.symm u) x.1)|
          ≤ |b / d| * (Real.exp (-α * x.1) * |int1_1D hℓ (M.symm u) x.1|) +
              |c / d| * (Real.exp (-α * x.1) * |dblInt1D hℓ (M.symm u) x.1|) := by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                calc
                  Real.exp (-α * x.1) *
                      |(b / d) * int1_1D hℓ (M.symm u) x.1 +
                        (c / d) * dblInt1D hℓ (M.symm u) x.1|
                      ≤ Real.exp (-α * x.1) *
                          (|(b / d) * int1_1D hℓ (M.symm u) x.1| +
                            |(c / d) * dblInt1D hℓ (M.symm u) x.1|) :=
                          mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
                  _ = _ := by simp only [abs_mul]; ring
      _ ≤ |b / d| * ((1 / α) * ‖u‖) + |c / d| * ((ℓ / α) * ‖u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hI1_bound (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hdbl_bound (abs_nonneg _))
      _ = ((|b / d| + |c / d| * ℓ) / α) * ‖u‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
            rw [div_le_iff₀ hα]
            have hnn : 0 ≤ |b / d| + |c / d| * ℓ := by positivity
            dsimp only [α]; linarith
  have hunit : IsUnit (1 - (-K)) := isUnit_one_sub_of_norm_lt_one hK_norm
  obtain ⟨U, hU⟩ := hunit
  let oneSub : H ≃L[ℝ] H := ContinuousLinearEquiv.unitsEquiv ℝ H U
  have h1K_inv : (ContinuousLinearMap.id ℝ H + K).IsInvertible := by
    refine ⟨oneSub, ?_⟩
    change (U : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H + K
    rw [hU, sub_neg_eq_add]; rfl
  have hd_inv : (d • ContinuousLinearMap.id ℝ H).IsInvertible :=
    .of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ H)
      (by ext u x; change d * (d⁻¹ * u x) = u x; rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul])
      (by ext u x; change d⁻¹ * (d * u x) = u x; rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul])
  have hS_eq : S = (d • ContinuousLinearMap.id ℝ H) ∘L (M.symm : H →L[ℝ] H) ∘L
      (ContinuousLinearMap.id ℝ H + K) ∘L (M : H →L[ℝ] H) := by
    ext u x
    simp only [ContinuousLinearMap.comp_apply, K, add_sub_cancel]
    change S u x = d * (M.symm (d⁻¹ • M (S (M.symm (M u))))) x
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hS_inv : S.IsInvertible := by
    rw [hS_eq]
    exact hd_inv.comp (ContinuousLinearMap.isInvertible_equiv.comp
      (h1K_inv.comp ContinuousLinearMap.isInvertible_equiv))
  let E₁ : Submodule ℝ (ℝ × H) := LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ H).toLinearMap
  let F₁ : Submodule ℝ H := ⊤
  have hE₁_closed : IsClosed (E₁ : Set (ℝ × H)) := (ContinuousLinearMap.fst ℝ ℝ H).isClosed_ker
  have hF₁_closed : IsClosed (F₁ : Set H) := isClosed_univ
  have : E₁.CoFG := Submodule.CoFG.ker (ContinuousLinearMap.fst ℝ ℝ H).toLinearMap
  have : F₁.CoFG := Submodule.CoFG.top
  have hmaps : Set.MapsTo (dirichletFredholm1DAmbientOp ℓ hℓ A) E₁ F₁ := fun _ _ ↦ trivial
  let eE₁_fwd : E₁ →L[ℝ] H := (ContinuousLinearMap.snd ℝ ℝ H).comp E₁.subtypeL
  let eE₁_bwd : H →L[ℝ] E₁ := (ContinuousLinearMap.inr ℝ ℝ H).codRestrict E₁ fun _ ↦ rfl
  let eE₁ : E₁ ≃L[ℝ] H := ContinuousLinearEquiv.equivOfInverse eE₁_fwd eE₁_bwd
    (fun ⟨⟨a, w⟩, ha⟩ ↦ by
      have ha0 : a = 0 := ha
      exact Subtype.ext (Prod.ext ha0.symm rfl))
    (fun _ ↦ rfl)
  let eF₁ : H ≃L[ℝ] F₁ := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ H).codRestrict F₁ fun _ ↦ trivial) F₁.subtypeL
    (fun _ ↦ rfl) (fun ⟨_, _⟩ ↦ rfl)
  have hrest : (dirichletFredholm1DAmbientOp ℓ hℓ A).restrict hmaps =
      (eF₁ : H →L[ℝ] F₁) ∘L S ∘L (eE₁ : E₁ →L[ℝ] H) := by
    ext ⟨⟨a, w⟩, ha⟩ x
    have ha0 : a = 0 := ha
    subst ha0
    rfl
  have hT_fred : (dirichletFredholm1DAmbientOp ℓ hℓ A).IsFredholm :=
    .of_isInvertible_restrict hE₁_closed hF₁_closed hmaps
      (hrest ▸ ContinuousLinearMap.isInvertible_equiv.comp
        (hS_inv.comp ContinuousLinearMap.isInvertible_equiv))
  have hdom_closed :
      IsClosed ((dirichletFredholm1DDomain ℓ hℓ : Submodule ℝ (ℝ × H)) : Set (ℝ × H)) :=
    (dirichletFredholm1DBdryFunctional ℓ hℓ).isClosed_ker
  have : (dirichletFredholm1DDomain ℓ hℓ).CoFG :=
    Submodule.CoFG.ker (dirichletFredholm1DBdryFunctional ℓ hℓ).toLinearMap
  exact hT_fred.domRestrict hdom_closed

private lemma not_isFredholm_dirichletFredholm1DOp_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ¬ (dirichletFredholm1DOp ℓ hℓ 0).IsFredholm := by
  intro hfred
  have hker_eq : LinearMap.ker (dirichletFredholm1DOp ℓ hℓ 0).toLinearMap = ⊤ := by
    ext v; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    ext x
    change (0 : ℝ) * v.1.2 x + (0 : EuclideanSpace ℝ (Fin 1)) 0 * (v.1.1 + int1_1D hℓ v.1.2 x.1) +
      (0 : ℝ) * (v.1.1 * x.1 + dblInt1D hℓ v.1.2 x.1) = 0
    simp
  have hfin : FiniteDimensional ℝ (dirichletFredholm1DDomain ℓ hℓ) := by
    have := hfred.finite_ker
    rw [hker_eq] at this
    exact (Submodule.topEquiv : (⊤ : Submodule ℝ (dirichletFredholm1DDomain ℓ hℓ)) ≃ₗ[ℝ]
      dirichletFredholm1DDomain ℓ hℓ).finiteDimensional
  let wPoly : ℕ → C(Set.Icc (0 : ℝ) ℓ, ℝ) := fun k ↦
    ⟨fun x ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ℓ * x.1 ^ k -
        ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * x.1 ^ (k + 1),
      ((continuous_const.mul (continuous_subtype_val.pow k)).sub
        (continuous_const.mul (continuous_subtype_val.pow (k + 1))))⟩
  let pPoly : ℕ → ℝ → ℝ := fun k s ↦ ℓ * s ^ (k + 2) - s ^ (k + 3)
  have hp_d1 : ∀ (n : ℕ) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ ℓ * t ^ (n + 2) - t ^ (n + 3))
        (((n + 2 : ℕ) : ℝ) * ℓ * s ^ (n + 1) - ((n + 3 : ℕ) : ℝ) * s ^ (n + 2)) s := fun n s ↦ by
    have h1 := (hasDerivAt_pow (n + 2) s).const_mul ℓ
    have h2 := hasDerivAt_pow (n + 3) s
    convert h1.sub h2 using 1
    push_cast; ring
  have hp_d2 : ∀ (k : ℕ) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ ((k + 2 : ℕ) : ℝ) * ℓ * t ^ (k + 1) -
          ((k + 3 : ℕ) : ℝ) * t ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ℓ * s ^ k -
          ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) s := fun k s ↦ by
    have h1 := (hasDerivAt_pow (k + 1) s).const_mul (((k + 2 : ℕ) : ℝ) * ℓ)
    have h2 := (hasDerivAt_pow (k + 2) s).const_mul ((k + 3 : ℕ) : ℝ)
    convert h1.sub h2 using 1
    push_cast; ring
  have hp_eq_dbl : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Icc 0 ℓ →
      dblInt1D hℓ (wPoly k) s = pPoly k s := by
    intro k s hs
    have hi_eval : ∀ r ∈ Set.Icc 0 ℓ, int1_1D hℓ (wPoly k) r =
        ((k + 2 : ℕ) : ℝ) * ℓ * r ^ (k + 1) - ((k + 3 : ℕ) : ℝ) * r ^ (k + 2) := fun r hr ↦ by
      dsimp only [int1_1D]
      have hcongr : Set.EqOn (projExt1D hℓ (wPoly k))
          (fun t ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ℓ * t ^ k -
            ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * t ^ (k + 1)) (Set.uIcc 0 r) := fun t ht ↦ by
        rw [Set.uIcc_of_le hr.1] at ht
        have ht_Icc : t ∈ Set.Icc 0 ℓ := ⟨ht.1, ht.2.trans hr.2⟩
        simp [projExt1D, wPoly, Set.projIcc_of_mem hℓ.le ht_Icc]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp_d2 k t)
          (((continuous_const.mul (continuous_id.pow k)).sub
            (continuous_const.mul (continuous_id.pow (k + 1)))).intervalIntegrable 0 r)]
      simp
    have hp_d1_eval : ∀ t ∈ Set.uIcc 0 s, HasDerivAt (pPoly k) (int1_1D hℓ (wPoly k) t) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hs.1] at ht
        rw [hi_eval t ⟨ht.1, ht.2.trans hs.2⟩]
        exact hp_d1 k t
    have hint_c : Continuous (int1_1D hℓ (wPoly k)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_int1_1D hℓ (wPoly k) t).continuousAt
    have hi_dbl := intervalIntegral.integral_eq_sub_of_hasDerivAt hp_d1_eval
      (hint_c.intervalIntegrable 0 s)
    have hi_dbl2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_dblInt1D hℓ (wPoly k) t) (hint_c.intervalIntegrable 0 s)
    have hp0 : pPoly k 0 = 0 := by simp [pPoly]
    have hdbl0 : dblInt1D hℓ (wPoly k) 0 = 0 := by simp [dblInt1D, int1_1D, int2_1D]
    linarith
  let v : ℕ → dirichletFredholm1DDomain ℓ hℓ := fun k ↦
    ⟨(0, wPoly k), by
      change 0 * ℓ + dblInt1D hℓ (wPoly k) ℓ = 0
      rw [zero_mul, zero_add, hp_eq_dbl k ⟨hℓ.le, le_rfl⟩]
      simp [pPoly, pow_succ]; ring⟩
  have hlin : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    let P : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j
    have hP_zero : ∀ r ∈ Set.Ioo 0 ℓ, Polynomial.eval r P = 0 := fun r hr ↦ by
      have hemb_sum : liftDoubleInt1D hℓ (∑ j ∈ s, c j • (v j).1) r = 0 := by
        have hzero : (∑ j ∈ s, c j • v j).1 = 0 := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at hzero
        have hsum_val : ∑ j ∈ s, c j • (v j).1 = 0 := by
          simpa only [SetLike.val_smul] using hzero
        rw [hsum_val]
        simp [liftDoubleInt1D, dblInt1D_zero]
      have hlin_lift : liftDoubleInt1D hℓ (∑ j ∈ s, c j • (v j).1) r =
          ∑ j ∈ s, c j * pPoly j r := by
        have hfun : ∀ u : Finset ℕ,
            liftDoubleInt1D hℓ (∑ j ∈ u, c j • (v j).1) r =
              ∑ j ∈ u, c j * liftDoubleInt1D hℓ (v j).1 r := by
          intro u; induction u using Finset.induction_on with
          | empty => simp [liftDoubleInt1D, dblInt1D_zero]
          | @insert j u hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
            have hadd : ∀ a b : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ),
                liftDoubleInt1D hℓ (a + b) r = liftDoubleInt1D hℓ a r + liftDoubleInt1D hℓ b r :=
              fun a b ↦ by
                simp only [liftDoubleInt1D, Prod.fst_add, Prod.snd_add, dblInt1D_add]
                ring
            have hsmul : ∀ (m : ℝ) (a : ℝ × C(Set.Icc (0 : ℝ) ℓ, ℝ)),
                liftDoubleInt1D hℓ (m • a) r = m * liftDoubleInt1D hℓ a r := fun m a ↦ by
              simp only [liftDoubleInt1D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dblInt1D_smul]
              ring
            rw [hadd, hsmul]
        rw [hfun s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [v, liftDoubleInt1D]
        rw [zero_mul, zero_add, hp_eq_dbl j (Set.Ioo_subset_Icc_self hr)]
      rw [hlin_lift] at hemb_sum
      have hfac : r ^ 2 * (ℓ - r) * Polynomial.eval r P = ∑ j ∈ s, c j * pPoly j r := by
        have hP_eval : Polynomial.eval r P =
            ∑ j ∈ s, Polynomial.eval r (Polynomial.C (c j) * Polynomial.X ^ j) := by
          dsimp only [P]
          exact map_sum (Polynomial.evalRingHom r) _ s
        rw [hP_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          pPoly]
        ring
      rw [← hfac] at hemb_sum
      have hr2 : r ^ 2 * (ℓ - r) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hr.1.ne') (sub_ne_zero.mpr hr.2.ne')
      exact (mul_eq_zero.mp hemb_sum).resolve_left hr2
    have hinf : Set.Infinite {r : ℝ | Polynomial.IsRoot P r} := by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ ℓ / (m + 2))
        (fun m₁ m₂ h ↦ ?_) fun m ↦ ?_
      · have hpos₁ : (0 : ℝ) < m₁ + 2 := by positivity
        have hpos₂ : (0 : ℝ) < m₂ + 2 := by positivity
        have heq : ((m₁ : ℝ) + 2) = (m₂ + 2) := by
          have := mul_left_cancel₀ hℓ.ne' (by
            calc ℓ * ((m₁ : ℝ) + 2)⁻¹ = ℓ / (m₁ + 2) := by ring
              _ = ℓ / (m₂ + 2) := h
              _ = ℓ * ((m₂ : ℝ) + 2)⁻¹ := by ring)
          exact inv_injective this
        exact_mod_cast add_right_cancel heq
      · exact hP_zero (ℓ / (m + 2))
          ⟨div_pos hℓ (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
    have hcoeff : P.coeff k = c k := by
      have hP_coeff : P.coeff k = ∑ j ∈ s, (Polynomial.C (c j) * Polynomial.X ^ j).coeff k := by
        dsimp only [P]
        exact map_sum (Polynomial.lcoeff ℝ k) _ s
      rw [hP_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k
          (fun j _ hj ↦ ite_eq_right fun hjk ↦ False.elim (hj hjk.symm))
          (fun hnot ↦ False.elim (hnot hk))]
      split_ifs with heq
      · rfl
      · exact absurd rfl heq
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  let N := Module.finrank ℝ (dirichletFredholm1DDomain ℓ hℓ)
  have hle := (hlin.comp Fin.val Fin.val_injective :
    LinearIndependent ℝ (fun i : Fin (N + 1) ↦ v i.1)).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Concrete 1D Dirichlet differential operator instantiation of `fredholmTrivialSet` and
`fredholmNontrivialSet` on $D_0 \to_L C([0, \ell], \mathbb{R})$ ($\ell > 0$):
`dirichletFredholm1DOp ℓ hℓ A` is Fredholm whenever $d \neq 0$, fails to be Fredholm at $A = 0$,
satisfies all bridge hypotheses of `fredholmTrivialSet_subset_identifiableAuxSet` and
`fredholmNontrivialSet_subset_auxKernelSet`, and non-vacuously populates both sets. -/
theorem dirichlet1D_fredholm_instantiation {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let Ω := openInterval1D ℓ
    let bc := dirichletBC (boundary1D ℓ)
    let L := dirichletFredholm1DOp ℓ hℓ
    let emb := dirichletFredholm1DEmb ℓ hℓ
    (∀ A, A.1 ≠ 0 → (L A).IsFredholm) ∧
      ¬ (L 0).IsFredholm ∧
      (∀ x ∈ Ω, emb 0 x = 0) ∧
      (∀ A, (L A).IsFredholm → ∀ ψ, MemEllipticKer Ω bc A ψ →
        ∃ v, L A v = 0 ∧ ∀ x ∈ Ω, emb v x = ψ x) ∧
      (∀ A v, L A v = 0 → MemEllipticKer Ω bc A (emb v)) ∧
      (∀ v, v ≠ 0 → ∃ x ∈ Ω, emb v x ≠ 0) ∧
      fredholmTrivialSet L ⊆ identifiableAuxSet Ω bc ∧
      fredholmNontrivialSet L ⊆ auxKernelSet Ω bc ∧
      param1D 1 0 0 ∈ fredholmTrivialSet L ∧
      param1D 1 0 ((Real.pi / ℓ) ^ 2) ∈ fredholmNontrivialSet L := by
  intro Ω bc L emb
  have hfred : ∀ A, A.1 ≠ 0 → (L A).IsFredholm := fun _ hd ↦ isFredholm_dirichletFredholm1DOp hℓ hd
  have hnot0 : ¬ (L 0).IsFredholm := not_isFredholm_dirichletFredholm1DOp_zero hℓ
  have hemb0 : ∀ x ∈ Ω, emb 0 x = 0 := fun x _ ↦ by
    dsimp only [emb]
    rw [dirichletFredholm1DEmb, lift1D_apply]
    change liftDoubleInt1D hℓ (0, 0) (x 0) = 0
    simp [liftDoubleInt1D, dblInt1D_zero]
  have hlift : ∀ A, (L A).IsFredholm → ∀ ψ, MemEllipticKer Ω bc A ψ →
      ∃ v, L A v = 0 ∧ ∀ x ∈ Ω, emb v x = ψ x := by
    intro A hA_fred ψ hker
    have hAne : A ≠ 0 := fun h0 ↦ hnot0 (h0 ▸ hA_fred)
    have hcomp_ne : A.1 ≠ 0 ∨ A.2.1 0 ≠ 0 ∨ A.2.2 ≠ 0 := by
      by_contra! hall
      exact hAne (Prod.ext hall.1 (Prod.ext (by ext i; fin_cases i; exact hall.2.1) hall.2.2))
    have hA_eq : param1D A.1 (A.2.1 0) A.2.2 = A :=
      Prod.ext (param1D_fst _ _ _)
        (Prod.ext (by ext i; fin_cases i; exact param1D_drift_zero _ _ _ 0)
          (param1D_growth _ _ _))
    rw [← hA_eq] at hker
    obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ := memEllipticKer_openInterval1D_eqOn_contDiff hℓ hcomp_ne hker
    have hbc_ψ := (memEllipticKer_iff _ _ _ _).mp hker |>.2.2.1
    have hg0 : g 0 = 0 := by
      rw [← hg_eq ⟨le_rfl, hℓ.le⟩, unlift1D_apply]
      exact (dirichletBC_iff _ _).mp hbc_ψ (euclideanFin1EquivReal.symm 0) (by simp)
    have hgℓ : g ℓ = 0 := by
      rw [← hg_eq ⟨hℓ.le, le_rfl⟩, unlift1D_apply]
      exact (dirichletBC_iff _ _).mp hbc_ψ (euclideanFin1EquivReal.symm ℓ) (by simp)
    have hg2_cont : Continuous (iteratedDeriv 2 g) := by
      rw [show iteratedDeriv 2 g = deriv (deriv g) from by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact ((hg_cd.deriv' (n := 1)).deriv' (n := 0)).continuous
    let w : C(Set.Icc (0 : ℝ) ℓ, ℝ) :=
      ⟨fun x ↦ iteratedDeriv 2 g x.1, hg2_cont.comp continuous_subtype_val⟩
    let a₁ : ℝ := deriv g 0
    have hint1_eq : ∀ s ∈ Set.Icc 0 ℓ, a₁ + int1_1D hℓ w s = deriv g s := by
      intro s hs
      have hcongr : Set.EqOn (projExt1D hℓ w) (iteratedDeriv 2 g) (Set.uIcc 0 s) := fun t ht ↦ by
        rw [Set.uIcc_of_le hs.1] at ht
        have ht_Icc : t ∈ Set.Icc 0 ℓ := ⟨ht.1, ht.2.trans hs.2⟩
        simp [projExt1D, w, Set.projIcc_of_mem hℓ.le ht_Icc]
      have hd_g : ∀ t ∈ Set.uIcc 0 s, HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := fun t _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hg_cd.deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt
      rw [int1_1D, intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd_g (hg2_cont.intervalIntegrable 0 s)]
      dsimp only [a₁]; ring
    have hG_eq : ∀ s ∈ Set.Icc 0 ℓ, liftDoubleInt1D hℓ (a₁, w) s = g s := by
      intro s hs
      have hd_diff : ∀ t ∈ Set.uIcc 0 s,
          HasDerivAt (fun r ↦ liftDoubleInt1D hℓ (a₁, w) r - g r) 0 t := fun t ht ↦ by
        rw [Set.uIcc_of_le hs.1] at ht
        have ht_Icc : t ∈ Set.Icc 0 ℓ := ⟨ht.1, ht.2.trans hs.2⟩
        have hsub := (hasDerivAt_liftDoubleInt1D hℓ (a₁, w) t).sub
          ((hg_cd.differentiable (by norm_num) t).hasDerivAt)
        rwa [hint1_eq t ht_Icc, sub_self] at hsub
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_diff
        (continuous_const.intervalIntegrable 0 s)
      rw [intervalIntegral.integral_zero] at hint
      have h0 : liftDoubleInt1D hℓ (a₁, w) 0 - g 0 = 0 := by
        simp [liftDoubleInt1D, dblInt1D, int1_1D, int2_1D, hg0]
      linarith
    have hv_mem : (a₁, w) ∈ dirichletFredholm1DDomain ℓ hℓ := by
      change a₁ * ℓ + dblInt1D hℓ w ℓ = 0
      simpa [liftDoubleInt1D, hgℓ] using hG_eq ℓ ⟨hℓ.le, le_rfl⟩
    let v : dirichletFredholm1DDomain ℓ hℓ := ⟨(a₁, w), hv_mem⟩
    refine ⟨v, ?_, fun x hx ↦ ?_⟩
    · ext x
      simp only [ContinuousMap.coe_zero, Pi.zero_apply]
      have hx' : x.1 ∈ Set.Icc 0 ℓ := x.2
      change A.1 * w x + A.2.1 0 * (a₁ + int1_1D hℓ w x.1) +
          A.2.2 * (a₁ * x.1 + dblInt1D hℓ w x.1) = 0
      have h2 : w x = iteratedDeriv 2 g x.1 := rfl
      have h1 : a₁ + int1_1D hℓ w x.1 = deriv g x.1 := hint1_eq x.1 hx'
      have h0 : a₁ * x.1 + dblInt1D hℓ w x.1 = g x.1 := hG_eq x.1 hx'
      rw [h2, h1, h0]
      have hode := hg_ode x.1
      rwa [SturmLiouville.advDiffOp1D_apply] at hode
    · have hx0 : x 0 ∈ Set.Icc 0 ℓ := Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)
      dsimp only [emb]
      rw [dirichletFredholm1DEmb, lift1D_apply]
      change liftDoubleInt1D hℓ (a₁, w) (x 0) = ψ x
      rw [hG_eq (x 0) hx0, ← hg_eq hx0, unlift1D_apply, ← euclideanFin1EquivReal_apply x,
        euclideanFin1EquivReal.symm_apply_apply]
  have hemb_ker : ∀ A v, L A v = 0 → MemEllipticKer Ω bc A (emb v) := by
    intro A ⟨⟨a₁, w⟩, hv⟩ hLv
    let G := liftDoubleInt1D hℓ (a₁, w)
    have hG_cd : ContDiff ℝ 2 G := contDiff_liftDoubleInt1D hℓ (a₁, w)
    have hG0 : G 0 = 0 := by simp [G, liftDoubleInt1D, dblInt1D, int1_1D, int2_1D]
    have hGℓ : G ℓ = 0 := hv
    refine (memEllipticKer_iff _ _ _ _).mpr
      ⟨(contDiff_lift1D_iff.mpr hG_cd).continuous.continuousOn, contDiffOn_lift1D hG_cd Ω,
        (dirichletBC_lift1D_iff ℓ G).mpr ⟨hG0, hGℓ⟩, fun x hx ↦ ?_⟩
    have hx_Icc : x 0 ∈ Set.Icc 0 ℓ := Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)
    have hpt := congrArg (fun f : C(Set.Icc (0 : ℝ) ℓ, ℝ) ↦ f ⟨x 0, hx_Icc⟩) hLv
    simp only [ContinuousMap.coe_zero, Pi.zero_apply] at hpt
    dsimp only [emb]
    rw [dirichletFredholm1DEmb, lift1D_def, ellipticOp_oneDim_eq_advDiffOp1D,
      SturmLiouville.advDiffOp1D_apply, iteratedDeriv_two_liftDoubleInt1D,
      show deriv G (x 0) = a₁ + int1_1D hℓ w (x 0) from
        (hasDerivAt_liftDoubleInt1D hℓ (a₁, w) (x 0)).deriv]
    have hproj : projExt1D hℓ w (x 0) = w ⟨x 0, hx_Icc⟩ := by
      simp [projExt1D, Set.projIcc_of_mem hℓ.le hx_Icc]
    rw [hproj]
    exact hpt
  have hemb_nontriv : ∀ v, v ≠ 0 → ∃ x ∈ Ω, emb v x ≠ 0 := by
    intro ⟨⟨a₁, w⟩, hv⟩ hv_ne
    by_contra! hall
    have hG_zero : ∀ s ∈ Set.Ioo 0 ℓ, liftDoubleInt1D hℓ (a₁, w) s = 0 := fun s hs ↦ by
      have hx := hall (euclideanFin1EquivReal.symm s) (by simpa [Ω] using hs)
      simpa [emb, dirichletFredholm1DEmb] using hx
    have hG_deriv : ∀ s ∈ Set.Ioo 0 ℓ, a₁ + int1_1D hℓ w s = 0 := fun s hs ↦ by
      have hev : liftDoubleInt1D hℓ (a₁, w) =ᶠ[nhds s] 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hG_zero
      have hd0 : deriv (liftDoubleInt1D hℓ (a₁, w)) s = 0 := by
        rw [hev.deriv_eq]; simp
      rw [(hasDerivAt_liftDoubleInt1D hℓ (a₁, w) s).deriv] at hd0
      exact hd0
    have hG_d2 : ∀ s ∈ Set.Ioo 0 ℓ, projExt1D hℓ w s = 0 := fun s hs ↦ by
      have hev : (fun t ↦ a₁ + int1_1D hℓ w t) =ᶠ[nhds s] 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hG_deriv
      have hd0 : deriv (fun t ↦ a₁ + int1_1D hℓ w t) s = 0 := by
        rw [hev.deriv_eq]; simp
      rw [((hasDerivAt_int1_1D hℓ w s).const_add a₁).deriv] at hd0
      exact hd0
    have hG_d2_Icc : Set.EqOn (projExt1D hℓ w) 0 (Set.Icc 0 ℓ) :=
      Set.EqOn.of_subset_closure hG_d2 (continuous_projExt1D hℓ w).continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
    have hw0 : w = 0 := by
      ext x
      have hx := hG_d2_Icc x.2
      simp only [projExt1D, Set.projIcc_of_mem hℓ.le x.2, Subtype.coe_eta] at hx
      exact hx
    have ha0 : a₁ = 0 := by
      have hcont_d : Continuous fun s ↦ a₁ + int1_1D hℓ w s :=
        continuous_const.add
          (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_int1_1D hℓ w s).continuousAt)
      have h0 := Set.EqOn.of_subset_closure hG_deriv hcont_d.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge ⟨le_rfl, hℓ.le⟩
      simpa [int1_1D] using h0
    exact hv_ne (Subtype.ext (Prod.ext ha0 hw0))
  have hsub_R : fredholmTrivialSet L ⊆ identifiableAuxSet Ω bc :=
    fredholmTrivialSet_subset_identifiableAuxSet L emb hemb0 hlift
  have hsub_A : fredholmNontrivialSet L ⊆ auxKernelSet Ω bc :=
    fredholmNontrivialSet_subset_auxKernelSet L emb hemb_ker hemb_nontriv
  have hmem_R : param1D 1 0 0 ∈ fredholmTrivialSet L := by
    rw [mem_fredholmTrivialSet_iff]
    refine ⟨by simp, hfred _ (by simp), fun ⟨⟨a₁, w⟩, hv⟩ hLv ↦ ?_⟩
    have hw0 : w = 0 := by
      ext x
      have hpt := congrArg (fun f : C(Set.Icc (0 : ℝ) ℓ, ℝ) ↦ f x) hLv
      change (param1D 1 0 0).1 * w x +
          (param1D 1 0 0).2.1 0 * (a₁ + int1_1D hℓ w x.1) +
          (param1D 1 0 0).2.2 * (a₁ * x.1 + dblInt1D hℓ w x.1) = 0 at hpt
      rw [param1D_fst, param1D_drift_zero, param1D_growth, one_mul, zero_mul, zero_mul,
        add_zero, add_zero] at hpt
      exact hpt
    have ha0 : a₁ = 0 := by
      have hv' : a₁ * ℓ + dblInt1D hℓ w ℓ = 0 := hv
      rw [hw0, dblInt1D_zero, add_zero] at hv'
      exact (mul_eq_zero.mp hv').resolve_right hℓ.ne'
    exact Subtype.ext (Prod.ext ha0 hw0)
  have hmem_A : param1D 1 0 ((Real.pi / ℓ) ^ 2) ∈ fredholmNontrivialSet L := by
    let φ : ℝ → ℝ := fun s ↦ Real.sin (Real.pi * s / ℓ)
    have hφ_cd : ContDiff ℝ 2 φ :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ)
    have hφ_d1 : ∀ s : ℝ, deriv φ s = (Real.pi / ℓ) * Real.cos (Real.pi * s / ℓ) := fun s ↦ by
      have h := hasDerivAt_sin_mul_fr (Real.pi / ℓ) s
      have hfn : (fun t : ℝ ↦ Real.sin (Real.pi / ℓ * t)) = φ := funext fun t ↦ by
        dsimp [φ]; congr 1; ring
      rw [hfn] at h
      have hd := h.deriv
      rw [show Real.pi / ℓ * s = Real.pi * s / ℓ by ring] at hd
      exact hd
    have hφ_d2 : ∀ s : ℝ, iteratedDeriv 2 φ s = -((Real.pi / ℓ) ^ 2 * φ s) := fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hφ_d1]
      have h := (hasDerivAt_cos_mul_fr (Real.pi / ℓ) s).const_mul (Real.pi / ℓ)
      have hfn : (fun t : ℝ ↦ (Real.pi / ℓ) * Real.cos (Real.pi / ℓ * t)) =
          fun t ↦ (Real.pi / ℓ) * Real.cos (Real.pi * t / ℓ) := funext fun t ↦ by
        congr 2; ring
      rw [hfn] at h; rw [h.deriv]; dsimp [φ]; rw [show Real.pi / ℓ * s = Real.pi * s / ℓ by ring]
      ring
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := lift1D φ
    have hker_sin : MemEllipticKer Ω bc (param1D 1 0 ((Real.pi / ℓ) ^ 2)) ψ := by
      refine (memEllipticKer_iff _ _ _ _).mpr
        ⟨(contDiff_lift1D_iff.mpr hφ_cd).continuous.continuousOn, contDiffOn_lift1D hφ_cd Ω,
          (dirichletBC_lift1D_iff ℓ φ).mpr
            ⟨by simp [φ], by simp [φ, mul_div_cancel_right₀ _ hℓ.ne']⟩,
          fun x _ ↦ ?_⟩
      rw [show ψ = lift1D φ from rfl, ellipticOp_param1D_lift1D,
        SturmLiouville.advDiffOp1D_apply, hφ_d2 (x 0)]
      ring
    obtain ⟨v, hLv, hvψ⟩ := hlift _ (hfred _ (by simp)) ψ hker_sin
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hx_mem : euclideanFin1EquivReal.symm (ℓ / 2) ∈ Ω := by
        simp [Ω, half_pos hℓ, half_lt_self hℓ]
      have heq := hvψ _ hx_mem
      rw [hv0, hemb0 _ hx_mem] at heq
      have hsin1 : ψ (euclideanFin1EquivReal.symm (ℓ / 2)) = 1 := by
        simp [ψ, φ, show Real.pi * (ℓ / 2) / ℓ = Real.pi / 2 by field_simp [hℓ.ne']]
      linarith
    rw [mem_fredholmNontrivialSet_iff]
    exact ⟨by simp, hfred _ (by simp), v, hv_ne, hLv⟩
  exact ⟨hfred, hnot0, hemb0, hlift, hemb_ker, hemb_nontriv, hsub_R, hsub_A, hmem_R, hmem_A⟩

end Papers.arxiv_2411_17553
